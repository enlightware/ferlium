// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{mem, rc::Rc, sync::LazyLock};

use lalrpop_util::{ErrorRecovery, ParseError};
use regex::Regex;

use crate::{
    Location, SourceId, SourceTable,
    ast::{self, PExprArena, UnstableCollector, VisitExpr},
    compilation_error,
    compiler::{
        CompilationCapabilities, LintLevels, ModuleArtifacts,
        artifacts::ensure_mir_artifacts,
        diagnostics::{CompilationWarning, diagnostics_from_error, diagnostics_from_warnings},
        error::{CompilationError, LocatedError},
        lints,
        session::{
            AstInspectorCb, CompilationOutput, CompilationRevision, ModuleEntry, ModuleRevision,
            ModuleSrcInfo, Modules, SourceVersion,
        },
    },
    containers::b,
    execution::ExecutionTarget,
    format::FormatWith,
    graph,
    hir::{
        emit_expr::emit_expr_entry_with_capabilities,
        emit_hir::{EmitModuleFrom, emit_module_with_capabilities},
    },
    module::{
        Module, ModuleEnv, ModuleId, Path, Uses,
        id::{Id, IdVec},
    },
    parser::{self, Token, describe_parse_error, nesting::check_expr_nesting},
    types::coherence::check_module_coherence,
};

pub(crate) enum ModuleRef {
    /// Look the module up by path; insert a new entry if it does not yet exist.
    ByPath(Path),
    /// The module is known to already exist at this ID; skip the name lookup.
    Existing(ModuleId),
}

impl ModuleRef {
    pub fn into_path(self) -> Option<Path> {
        match self {
            ModuleRef::ByPath(path) => Some(path),
            ModuleRef::Existing(_) => None,
        }
    }
}

static MODULE_PARSER: LazyLock<parser::ModuleParser> = LazyLock::new(parser::ModuleParser::new);
static MODULE_AND_BLOCK_CONTENT_PARSER: LazyLock<parser::ModuleAndBlockContentParser> =
    LazyLock::new(parser::ModuleAndBlockContentParser::new);

/// Core compilation function, called once the source text has already been
/// registered in the [`SourceTable`]. Accepts a [`SourceId`] instead of raw
/// source strings so that cascade recompilations can skip the duplicate
/// [`SourceTable::add_source`] call and the associated string clones.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_with_source_id(
    source_id: SourceId,
    source_version: SourceVersion,
    source_table: &SourceTable,
    modules: &mut Modules,
    module_ref: ModuleRef,
    uses: Uses,
    capabilities: CompilationCapabilities,
    lint_levels: LintLevels,
    target: ExecutionTarget,
    ast_inspector: Option<AstInspectorCb<'_>>,
) -> Result<CompilationOutput, CompilationError> {
    // Retrieve the source text registered under this id.
    let src_code = source_table
        .get_source_text(source_id)
        .expect("source_id must point to a valid entry in the source table");

    // Locate (or prepare to create) the module entry and temporarily replace
    // its compiled module with a dummy so the new compilation cannot see the
    // old version of itself.
    let next_module_id = modules.next_id();
    let module_path = match &module_ref {
        ModuleRef::ByPath(path) => path.clone(),
        ModuleRef::Existing(id) => modules
            .get_name(*id)
            .unwrap_or_else(|| panic!("module {id} has no registered path"))
            .clone(),
    };
    let (module_id, old_revision, had_mir, compilation_revision) = match &module_ref {
        ModuleRef::ByPath(path) => {
            if let Some((id, entry)) = modules.get_mut_by_name(path) {
                let compilation_revision = entry.next_compilation_revision();
                let had_mir = entry.has_mir_artifacts_for_any_state();
                let old = entry.replace_revision_with_placeholder(Module::new(
                    next_module_id,
                    Path::single_str("$recompile_placeholder"),
                ));
                (id, old, had_mir, compilation_revision)
            } else {
                (
                    next_module_id,
                    None,
                    false,
                    CompilationRevision::from_index(0),
                )
            }
        }
        ModuleRef::Existing(id) => {
            let id = *id;
            let (old, had_mir, compilation_revision) = modules.get_mut(id).map_or(
                (None, false, CompilationRevision::from_index(0)),
                |e| {
                    let compilation_revision = e.next_compilation_revision();
                    let had_mir = e.has_mir_artifacts_for_any_state();
                    let old = e.replace_revision_with_placeholder(Module::new(
                        next_module_id,
                        Path::single_str("$recompile_placeholder"),
                    ));
                    (old, had_mir, compilation_revision)
                },
            );
            (id, old, had_mir, compilation_revision)
        }
    };
    let build_mir = target != ExecutionTarget::Hir || had_mir;
    let src_info = ModuleSrcInfo::new(source_id, source_version, uses.clone());
    let mut warnings = Vec::<CompilationWarning>::new();

    // A successful recompilation can change any exported definition while retaining the same
    // module id. Mark existing consumers stale now so that success rebuilds them against the new
    // revision and failure cannot leave them appearing fresh against the restored old revision.
    if old_revision.is_some() {
        mark_stale_transitively(modules, module_id);
    }

    // Closure called on every compilation failure, to restore the old module and mark dependencies.
    let process_compilation_failed =
        |modules: &mut Modules,
         path_for_new: Option<Path>,
         src_info: ModuleSrcInfo,
         old_revision: Option<Rc<ModuleRevision>>,
         error: &CompilationError,
         warnings: &[CompilationWarning],
         deps: Option<&[ModuleId]>| {
            let error = error.clone();
            let mut diagnostics = diagnostics_from_warnings(
                module_id,
                src_info.source_version,
                compilation_revision,
                src_info.source_id,
                lint_levels,
                warnings,
            );
            diagnostics.extend(diagnostics_from_error(
                module_id,
                src_info.source_version,
                compilation_revision,
                src_info.source_id,
                &error,
                source_table,
            ));
            if let Some(entry) = modules.get_mut(module_id) {
                entry.update_with_compilation_error(
                    src_info,
                    old_revision,
                    error,
                    compilation_revision,
                    diagnostics,
                );
                if let Some(deps) = deps {
                    entry.latest_deps = deps.to_vec();
                }
                mark_stale_transitively(modules, module_id)
            } else if let Some(path) = path_for_new {
                let mut entry =
                    ModuleEntry::new_with_error(src_info, error, compilation_revision, diagnostics);
                if let Some(deps) = deps {
                    entry.latest_deps = deps.to_vec();
                }
                modules.insert(path, entry);
            } else {
                panic!("Existing module not found — should never happen.");
            }
        };

    // Parse the source code.
    let (module_ast, expr_ast, arena) = match parse_module_and_expr(src_code, source_id, false) {
        Ok(result) => result,
        Err(error) => {
            let error = compilation_error!(ParsingFailed(error));
            let path_for_new = module_ref.into_path();
            process_compilation_failed(
                modules,
                path_for_new,
                src_info,
                old_revision,
                &error,
                &warnings,
                None,
            );
            return Err(error);
        }
    };
    if let Some(ast_inspector) = ast_inspector {
        ast_inspector(&module_ast, expr_ast, &arena, modules);
    }

    // Establish the environment without reading foreign definitions. A stale dependency's
    // trait/type indices must never be interpreted against a newer provider revision.
    let mut prepared = Module::from_uses(module_id, module_path.clone(), uses);
    let environment =
        super::environment::collect_environment(&prepared, Some(&module_ast), &arena, modules, []);
    let unavailable_dependency = environment.unavailable_dependency(modules);
    environment.install(&mut prepared);
    if let Some(cycle) =
        find_module_deps_cycle(modules, module_id, &prepared, old_revision.is_some())
    {
        let error = compilation_error!(CircularImportDependency {
            origin: module_path.to_string(),
            import_chain: cycle
                .into_iter()
                .map(|id| modules
                    .get_name(id)
                    .map(ToString::to_string)
                    .unwrap_or_else(|| module_path.to_string()))
                .collect(),
            span: Location::new_synthesized(),
        });
        process_compilation_failed(
            modules,
            module_ref.into_path(),
            src_info,
            old_revision,
            &error,
            &warnings,
            None,
        );
        return Err(error);
    }
    let deps: Vec<_> = prepared.deps().collect();
    if unavailable_dependency.is_some() {
        let diagnostics = diagnostics_from_warnings(
            module_id,
            source_version,
            compilation_revision,
            source_id,
            lint_levels,
            &warnings,
        );
        if let Some(entry) = modules.get_mut(module_id) {
            entry.update_with_stale(
                src_info,
                old_revision,
                deps,
                compilation_revision,
                diagnostics,
            );
            mark_stale_transitively(modules, module_id);
        } else {
            // Only reachable for ByPath when the module does not yet exist.
            if let Some(path) = module_ref.into_path() {
                modules.insert(
                    path,
                    ModuleEntry::new_stale(src_info, deps, compilation_revision, diagnostics),
                );
            }
        }

        return Ok(CompilationOutput {
            module_id,
            expr: None,
        });
    }

    lints::check_names(&module_ast, &arena, &mut warnings);
    // Emit HIR for the module.
    let emit_from = EmitModuleFrom::Prepared(b(prepared));
    let mut module = match emit_module_with_capabilities(
        module_ast,
        &arena,
        module_id,
        module_path.clone(),
        modules,
        emit_from,
        capabilities,
        &mut warnings,
    ) {
        Ok(result) => result,
        Err(failure) => {
            // Resolve types against the partially emitted module, which contains every name
            // registered before the failure.
            let env = ModuleEnv::new(&failure.module, modules);
            let error = CompilationError::resolve_types(failure.error, &env);
            let path_for_new = module_ref.into_path();
            process_compilation_failed(
                modules,
                path_for_new,
                src_info,
                old_revision,
                &error,
                &warnings,
                Some(&deps),
            );
            return Err(error);
        }
    };

    // Emit HIR for the expression, if any.
    let expr = if let Some(expr_ast) = expr_ast {
        let entry = match emit_expr_entry_with_capabilities(
            expr_ast,
            &arena,
            &mut module,
            modules,
            IdVec::new(),
            capabilities,
            &mut warnings,
        ) {
            Ok(result) => result,
            Err(error) => {
                // Resolve types in the error, to provide better error messages.
                let env = ModuleEnv::new(&module, modules);
                let error = CompilationError::resolve_types(error, &env);
                let path_for_new = module_ref.into_path();
                process_compilation_failed(
                    modules,
                    path_for_new,
                    src_info,
                    old_revision,
                    &error,
                    &warnings,
                    Some(&deps),
                );
                return Err(error);
            }
        };
        Some(entry)
    } else {
        None
    };

    if let Err(limit) = super::limits::check_module_result_limits(ModuleEnv::new(&module, modules))
    {
        let error = compilation_error!(CompilerLimitExceeded(limit));
        process_compilation_failed(
            modules,
            module_ref.into_path(),
            src_info,
            old_revision,
            &error,
            &warnings,
            Some(&deps),
        );
        return Err(error);
    }

    // Emission only adds edges to modules already reachable from the roots checked above,
    // so it cannot introduce a new dependency cycle.
    if let Some(dependency) = module.deps().find(|id| !module.environment.contains(id)) {
        let error = compilation_error!(Internal {
            span: Location::new_synthesized(),
            error: format!(
                "compilation discovered dependency {dependency} outside its fixed environment"
            ),
        });
        process_compilation_failed(
            modules,
            module_ref.into_path(),
            src_info,
            old_revision,
            &error,
            &warnings,
            Some(&deps),
        );
        return Err(error);
    }
    let deps: Vec<_> = module.deps().collect();
    if let Err(error) = lint_levels.apply(&mut warnings) {
        process_compilation_failed(
            modules,
            module_ref.into_path(),
            src_info,
            old_revision,
            &error,
            &warnings,
            Some(&deps),
        );
        return Err(error);
    }
    // No stale deps — store the fresh module.
    let artifacts = if build_mir {
        for dependency in &deps {
            ensure_mir_artifacts(modules, *dependency);
        }
        ModuleArtifacts::with_mir(&module, modules)
    } else {
        ModuleArtifacts::default()
    };
    let diagnostics = diagnostics_from_warnings(
        module_id,
        source_version,
        compilation_revision,
        source_id,
        lint_levels,
        &warnings,
    );
    // For ByPath: consume the path out of module_ref (no extra clone).
    // For Existing: write directly through the known ID.
    match module_ref {
        ModuleRef::ByPath(path) => {
            modules.replace(
                path,
                ModuleEntry::new_fresh_with_artifacts(
                    src_info,
                    module,
                    artifacts,
                    compilation_revision,
                    diagnostics,
                ),
            );
        }
        ModuleRef::Existing(id) => {
            *modules.get_mut(id).unwrap() = ModuleEntry::new_fresh_with_artifacts(
                src_info,
                module,
                artifacts,
                compilation_revision,
                diagnostics,
            );
        }
    }
    // Cascade-recompile every stale direct dependent that can be rebuilt from source.
    // Each successful recompilation recurses into its own dependents via the same
    // mechanism, so the entire reverse-dependency graph is eventually brought up to date.
    let to_recompile = stale_dependents_to_recompile(modules, module_id);
    for (dep_id, dep_source_id, dep_source_version, dep_uses) in to_recompile {
        let _ = compile_with_source_id(
            dep_source_id,
            dep_source_version,
            source_table,
            modules,
            ModuleRef::Existing(dep_id),
            dep_uses,
            capabilities,
            lint_levels,
            ExecutionTarget::Hir,
            None,
        );
    }

    Ok(CompilationOutput { module_id, expr })
}

fn direct_deps(modules: &Modules, target: ModuleId) -> Vec<ModuleId> {
    modules
        .enumerate()
        .filter_map(|(id, entry, _)| entry.latest_deps.contains(&target).then_some(id))
        .collect()
}

pub(super) fn mark_stale_transitively(modules: &mut Modules, root: ModuleId) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        for dep_id in direct_deps(modules, id) {
            let entry = match modules.get_mut(dep_id) {
                Some(entry) => entry,
                None => continue,
            };

            if !entry.stale {
                entry.stale = true;
                stack.push(dep_id);
            }
        }
    }
}

/// Collect the data needed to recompile every stale direct dependent of `target`
/// that was originally compiled from source (i.e. has a [`ModuleSrcInfo`]).
fn stale_dependents_to_recompile(
    modules: &mut Modules,
    target: ModuleId,
) -> Vec<(ModuleId, SourceId, SourceVersion, Uses)> {
    direct_deps(modules, target)
        .into_iter()
        .filter_map(|dep_id| {
            let entry = modules.get_mut(dep_id)?;
            if !entry.stale {
                return None;
            }
            let src_info = entry.src_info.as_mut()?;
            Some((
                dep_id,
                src_info.source_id,
                src_info.source_version,
                mem::take(&mut src_info.uses),
            ))
        })
        .collect()
}

/// Return whether there is a cycle in the module graph.
fn find_module_deps_cycle(
    modules: &Modules,
    module_id: ModuleId,
    module: &Module,
    has_old_module: bool,
) -> Option<Vec<ModuleId>> {
    struct ModuleNode(Vec<ModuleId>);
    impl graph::Node for ModuleNode {
        type Index = ModuleId;
        fn neighbors(&self) -> impl Iterator<Item = ModuleId> {
            self.0.iter().copied()
        }
    }

    // Build a graph node for every module that must participate in cycle detection.
    //
    // Two cases:
    //   • Re-compiling an existing module: its slot in `self.modules` currently holds
    //     a temporary dummy (placed at the start of `compile_to`).  We substitute the
    //     freshly-compiled `module`'s real deps so the cycle detector sees the truth.
    //   • Compiling a brand-new module: the slot does NOT exist in `self.modules` yet
    //     (the new `compile_to` no longer pre-inserts a placeholder).  We append the
    //     new module's node via `.chain(...)` so that `module_id.as_index()` is always
    //     a valid index into `module_graph`.
    let module_graph: Vec<_> = modules
        .enumerate()
        .map(|(id, entry, _name)| {
            let deps = if id == module_id {
                // Existing module being recompiled: use real deps, not the dummy's.
                module.deps().collect()
            } else {
                entry.latest_deps.clone()
            };
            ModuleNode(deps)
        })
        // New module case: `module_id` is not in `iter_ids()` yet, so append its node
        // at the end.  Its index will be exactly `module_id.as_index()`.
        .chain(if has_old_module {
            None
        } else {
            Some(ModuleNode(module.deps().collect()))
        })
        .collect();

    graph::find_cycle_from(&module_graph, module_id)
}

/// Parse a module from a source code and return the corresponding ASTs.
fn parse_module(
    src: &str,
    source_id: SourceId,
    accept_unstable: bool,
) -> Result<(ast::PModule, ast::PExprArena), Vec<LocatedError>> {
    let (module, arena) = parse_source(src, source_id, |input, errors, arena| {
        MODULE_PARSER.parse(source_id, errors, arena, input)
    })?;
    if !accept_unstable {
        validate_no_unstable(&module, [].iter(), &arena)?;
    }
    Ok((module, arena))
}

/// Parse a module and an expression (if any) from a source code and return the corresponding ASTs.
pub fn parse_module_and_expr(
    src: &str,
    source_id: SourceId,
    accept_unstable: bool,
) -> Result<(ast::PModule, Option<ast::PExprId>, ast::PExprArena), Vec<LocatedError>> {
    let (module_and_expr, arena) = parse_source(src, source_id, |input, errors, arena| {
        MODULE_AND_BLOCK_CONTENT_PARSER.parse(source_id, errors, arena, input)
    })?;
    if !accept_unstable {
        validate_no_unstable(&module_and_expr.0, module_and_expr.1.iter(), &arena)?;
    }
    Ok((module_and_expr.0, module_and_expr.1, arena))
}

/// Validate coherence of a module built by successive additions, once all of them are added.
///
/// Each addition is checked against the impls known so far; this check, run before the module is
/// published, revalidates non-overlap against the complete module.
pub(crate) fn check_extended_module_coherence(
    module: &Module,
    other_modules: &Modules,
) -> Result<(), CompilationError> {
    check_module_coherence(module, other_modules).map_err(|error| {
        let env = ModuleEnv::new(module, other_modules);
        CompilationError::resolve_types(error, &env)
    })
}

/// Compile source code into an existing module with explicit compiler capabilities.
#[allow(clippy::too_many_arguments)]
pub(crate) fn add_code_to_module_with_capabilities(
    source_name: &str,
    code: &str,
    to: Module,
    module_id: ModuleId,
    other_modules: &Modules,
    source_table: &mut SourceTable,
    capabilities: CompilationCapabilities,
    lint_levels: LintLevels,
) -> Result<Module, CompilationError> {
    // Parse the source code.
    let source_id = source_table.add_source(source_name.to_string(), code.to_string());
    let (module_ast, arena) = parse_module(code, source_id, true)
        .map_err(|error| compilation_error!(ParsingFailed(error)))?;
    assert_eq!(module_ast.errors(&arena), &[]);
    {
        let env = ModuleEnv::new(&to, other_modules);
        log::trace!(
            "Added module AST\n{}",
            ast::ModuleDisplay::new(&module_ast, &arena).format_with(&env)
        );
    }

    let mut warnings = Vec::new();
    lints::check_names(&module_ast, &arena, &mut warnings);
    let module_path = to.path().clone();
    let emit_from = EmitModuleFrom::Existing(b(to));
    let module = emit_module_with_capabilities(
        module_ast,
        &arena,
        module_id,
        module_path,
        other_modules,
        emit_from,
        capabilities,
        &mut warnings,
    )
    .map_err(|failure| {
        let env = ModuleEnv::new(&failure.module, other_modules);
        CompilationError::resolve_types(failure.error, &env)
    })?;

    lint_levels.apply(&mut warnings)?;
    Ok(module)
}

/// Create a new arena for src, estimating the number of nodes needed and pre-allocating the memory.
pub(crate) fn new_ast_arena_sized_from_source(src: &str) -> PExprArena {
    let estimated_node_count = src.len() / 8;
    ast::ExprArena::with_capacity(estimated_node_count)
}

type SyntaxError<'a> = ParseError<usize, Token<'a>, LocatedError>;
type Recovery<'a> = ErrorRecovery<usize, Token<'a>, LocatedError>;

fn parse_source<T>(
    src: &str,
    source_id: SourceId,
    parse: impl for<'a> Fn(
        &'a str,
        &mut Vec<Recovery<'a>>,
        &mut PExprArena,
    ) -> Result<T, SyntaxError<'a>>,
) -> Result<(T, PExprArena), Vec<LocatedError>> {
    let mut errors = Vec::new();
    let mut arena = new_ast_arena_sized_from_source(src);
    let result = parse(src, &mut errors, &mut arena);
    let first = errors
        .first()
        .map(|e| &e.error)
        .or_else(|| result.as_ref().err());
    // Try one repair at the first error. If it gets us past the unexpected
    // token, show just this hint and let the next edit reveal later errors.
    if let Some(ParseError::UnrecognizedToken { token, expected }) = first
        && expected.iter().any(|name| name == r#"";""#)
        && let Some(end) = preceding_brace_end(&src[..token.0])
    {
        let mut repaired = src.to_owned();
        repaired.insert(end, ';');
        let mut probe = new_ast_arena_sized_from_source(&repaired);
        let mut recovered = Vec::new();
        let trial = parse(&repaired, &mut recovered, &mut probe);
        let next_error = recovered
            .into_iter()
            .next()
            .map(|e| e.error)
            .or_else(|| trial.err());
        // The insertion shifts the original token's exclusive end by one byte.
        let advanced = next_error.is_none_or(|error| {
            let (_, span) = describe_parse_error(error, source_id, &repaired);
            span.start_usize() > token.2
        });
        if advanced {
            let brace = Location::new_usize(end - 1, end, source_id);
            return Err(vec![(
                "Insert `;` after this closing brace".to_owned(),
                brace,
            )]);
        }
    }
    let parsed = result.map_err(|error| vec![describe_parse_error(error, source_id, src)])?;
    if !errors.is_empty() {
        return Err(errors
            .into_iter()
            .map(|e| describe_parse_error(e.error, source_id, src))
            .collect());
    }
    check_expr_nesting(&arena)?;
    Ok((parsed, arena))
}

/// Find a candidate insertion point before trailing whitespace and comments.
/// A trial parse checks whether the separator advances past the unexpected token.
fn preceding_brace_end(prefix: &str) -> Option<usize> {
    static BRACE_AND_TRIVIA: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"\}(?:\s|//[^\n\r]*|/\*[^*]*\*+(?:[^/*][^*]*\*+)*/)*\z").unwrap()
    });
    BRACE_AND_TRIVIA.find(prefix).map(|m| m.start() + 1)
}

/// Validate that a module and some expressions do not use unstable features.
fn validate_no_unstable<'a>(
    module: &ast::PModule,
    exprs: impl Iterator<Item = &'a ast::ExprId<ast::Parsed>>,
    arena: &ast::PExprArena,
) -> Result<(), Vec<LocatedError>> {
    let mut unstables = module.visit_with(UnstableCollector::default(), arena);
    for expr in exprs {
        unstables = arena[*expr].visit_with(unstables, arena);
    }
    if unstables.0.is_empty() {
        Ok(())
    } else {
        Err(unstables
            .0
            .into_iter()
            .map(|span| ("Unstable feature not allowed".into(), span))
            .collect())
    }
}
