// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ::std::{
    cell::{OnceCell, RefCell},
    fmt,
    rc::Rc,
    sync::LazyLock,
};
use derive_new::new;
use itertools::Itertools;
use ustr::{Ustr, ustr};

use super::artifacts::{
    MirArtifacts, MirOptimization, ModuleArtifacts, ensure_mir_artifacts,
    ensure_optimized_mir_artifacts, ensure_physical_mir_artifacts,
};
#[cfg(feature = "std-snapshot")]
use super::snapshot::CacheChecksum;
#[cfg(all(
    feature = "std-cache",
    not(all(target_arch = "wasm32", target_os = "unknown"))
))]
use super::snapshot::load_or_build_std;
#[cfg(any(
    not(feature = "std-cache"),
    all(target_arch = "wasm32", target_os = "unknown")
))]
use crate::std::std_module;
use crate::{
    FxHashMap, FxHashSet, Location, SourceId, SourceTable, ast, compilation_error,
    compiler::{
        LintLevels,
        diagnostics::{ModuleDiagnostic, diagnostics_from_error},
        error::{CompilationError, InternalCompilationError, LocatedError},
        pipeline::{
            ModuleRef, compile_with_source_id, mark_stale_transitively,
            new_ast_arena_sized_from_source, parse_module_and_expr,
        },
    },
    define_id_type, emit_mir,
    eval::{EvalCtx, RuntimeError, ValOrMut},
    execution::{DEFAULT_INTERACTIVE_FUEL_LIMIT, ExecutionTarget, ReferenceInterpreterLimits},
    format::FormatWith,
    hir::interpreter::eval_function_with_ctx,
    hir::{
        self,
        elaboration::resolve_pending_parent_accessors,
        emit_expr::emit_expr_entry_with_private_impls,
        hir_syn::local,
        value::{Value, VariantPayloadStorage},
    },
    mir::{
        interpreter::Interpreter,
        pass::{
            known_callee::KnownCallees,
            report::{self, OptimizationReport},
        },
        physical::{
            interpreter as physical_interpreter,
            program::{ResolvedPhysicalProgram, resolve_physical_program},
        },
        profile::MirExecutionProfile,
        terminator::TerminatorKind,
    },
    module::{
        self, FunctionId, GenericScope, LocalDecls, LocalFunctionId, Module, ModuleEnv,
        ModuleFunction, ModuleId, Path, ResolvedValueLayout, Uses,
        id::{Id, NamedIndexed},
    },
    parser::{self, describe_parse_error},
    std::{
        STD_MODULE_ID, new_module_using_std, string::String as NativeString,
        value::value_layout_for_type,
    },
    types::{r#type::Type, type_properties::summarize_module_type_defs},
};

/// A compiled module and an expression (if any).
#[derive(Debug)]
pub struct CompilationOutput {
    pub module_id: ModuleId,
    pub expr: Option<LocalFunctionId>,
}

pub(crate) type AstInspectorCb<'a> =
    &'a dyn Fn(&ast::PModule, Option<ast::PExprId>, &ast::PExprArena, &Modules);

static FIRST_USER_MODULE_ID: ModuleId = ModuleId::new(3);

thread_local! {
    static INITIAL_SESSION_STATE_CACHE: RefCell<Option<InitialSessionState>> = const { RefCell::new(None) };
}

static DEFINED_TYPE_PARSER: LazyLock<parser::DefinedTypeParser> =
    LazyLock::new(parser::DefinedTypeParser::new);
static HOLED_TYPE_PARSER: LazyLock<parser::HoledTypeParser> =
    LazyLock::new(parser::HoledTypeParser::new);

define_id_type!(
    /// Source version of a source-backed module within a compiler session.
    SourceVersion
);

define_id_type!(
    /// Compilation attempt revision of a module within a compiler session.
    CompilationRevision
);

/// Latest source snapshot for a source-backed module.
#[derive(Debug, Clone, Copy)]
pub struct ModuleSource<'a> {
    pub source_id: SourceId,
    pub source_version: SourceVersion,
    pub source: &'a str,
}

/// All data needed to rebuild the module.
#[derive(Clone, Debug, new)]
pub struct ModuleSrcInfo {
    /// The source code used
    pub(crate) source_id: SourceId,
    /// The logical source version for the module.
    pub(crate) source_version: SourceVersion,
    /// The use directive used
    pub(crate) uses: Uses,
}

/// Immutable semantic and backend output for one successful module compilation.
#[derive(Debug)]
pub(crate) struct ModuleRevision {
    module: Module,
    artifacts: ModuleArtifacts,
}

impl ModuleRevision {
    fn new(module: Module) -> Self {
        #[cfg(feature = "std-snapshot")]
        return Self::with_semantic_cache_checksum(module, None);
        #[cfg(not(feature = "std-snapshot"))]
        Self {
            module,
            artifacts: ModuleArtifacts::default(),
        }
    }

    fn with_artifacts(module: Module, artifacts: ModuleArtifacts) -> Self {
        Self { module, artifacts }
    }

    #[cfg(feature = "std-snapshot")]
    fn with_semantic_cache_checksum(module: Module, checksum: Option<CacheChecksum>) -> Self {
        Self {
            module,
            artifacts: ModuleArtifacts::with_semantic_cache_checksum(checksum),
        }
    }
}

/// A module that has been attempted to be compiled at least once.
#[derive(Debug)]
pub struct ModuleEntry {
    /// Informations needed to rebuild the module, if it supports rebuilding (std doesn't).
    pub(crate) src_info: Option<ModuleSrcInfo>,
    /// Last good compiled module revision (without stale deps at that time).
    /// Must be non-`None` if `stale` is false.
    pub(crate) revision: Option<Rc<ModuleRevision>>,
    /// Compilation error, if last compilation failed.
    pub(crate) last_error: Option<CompilationError>,
    /// Dependencies from the latest attempt whose source roots could be collected and validated.
    pub(crate) latest_deps: Vec<ModuleId>,
    /// Latest compilation attempt revision.
    pub(crate) compilation_revision: CompilationRevision,
    /// Diagnostics from the latest compilation attempt.
    pub(crate) diagnostics: Vec<ModuleDiagnostic>,
    /// Whether this module or some of its dependencies failed to compile.
    pub(crate) stale: bool,
}

impl ModuleEntry {
    /// New fresh module that cannot be rebuilt (e.g. std).
    pub fn new_fresh_raw(module: Module) -> Self {
        Self::new_fresh_raw_revision(Rc::new(ModuleRevision::new(module)))
    }

    fn new_fresh_raw_revision(revision: Rc<ModuleRevision>) -> Self {
        let deps = revision.module.deps().collect();
        ModuleEntry {
            src_info: None,
            revision: Some(revision),
            last_error: None,
            latest_deps: deps,
            compilation_revision: CompilationRevision::from_index(0),
            diagnostics: Vec::new(),
            stale: false,
        }
    }

    /// New fresh module that can be rebuilt later.
    pub fn new_fresh(
        src_info: ModuleSrcInfo,
        module: Module,
        compilation_revision: CompilationRevision,
    ) -> Self {
        let deps = module.deps().collect();
        ModuleEntry {
            src_info: Some(src_info),
            revision: Some(Rc::new(ModuleRevision::new(module))),
            last_error: None,
            latest_deps: deps,
            compilation_revision,
            diagnostics: Vec::new(),
            stale: false,
        }
    }

    /// New module whose compilation is deferred until its dependencies are fresh.
    pub fn new_stale(
        src_info: ModuleSrcInfo,
        deps: Vec<ModuleId>,
        compilation_revision: CompilationRevision,
        diagnostics: Vec<ModuleDiagnostic>,
    ) -> Self {
        ModuleEntry {
            src_info: Some(src_info),
            revision: None,
            last_error: None,
            latest_deps: deps,
            compilation_revision,
            diagnostics,
            stale: true,
        }
    }

    /// New module that failed to compile but can be rebuilt later.
    pub fn new_with_error(
        src_info: ModuleSrcInfo,
        error: CompilationError,
        compilation_revision: CompilationRevision,
        diagnostics: Vec<ModuleDiagnostic>,
    ) -> Self {
        ModuleEntry {
            src_info: Some(src_info),
            revision: None,
            last_error: Some(error),
            latest_deps: vec![],
            compilation_revision,
            diagnostics,
            stale: true,
        }
    }

    /// Defer compilation because a dependency is stale, retaining the last good revision.
    pub(crate) fn update_with_stale(
        &mut self,
        src_info: ModuleSrcInfo,
        old_revision: Option<Rc<ModuleRevision>>,
        latest_deps: Vec<ModuleId>,
        compilation_revision: CompilationRevision,
        diagnostics: Vec<ModuleDiagnostic>,
    ) {
        self.src_info = Some(src_info);
        self.revision = old_revision;
        self.last_error = None;
        self.latest_deps = latest_deps;
        self.compilation_revision = compilation_revision;
        self.diagnostics = diagnostics;
        self.stale = true;
    }

    /// Our module failed to compile, but can be rebuilt later.
    pub(crate) fn update_with_compilation_error(
        &mut self,
        src_info: ModuleSrcInfo,
        old_revision: Option<Rc<ModuleRevision>>,
        error: CompilationError,
        compilation_revision: CompilationRevision,
        diagnostics: Vec<ModuleDiagnostic>,
    ) {
        self.src_info = Some(src_info);
        self.revision = old_revision;
        self.last_error = Some(error);
        self.compilation_revision = compilation_revision;
        self.diagnostics = diagnostics;
        self.stale = true;
    }

    pub fn module(&self) -> Option<&Module> {
        self.revision.as_deref().map(|revision| &revision.module)
    }

    pub(crate) fn artifacts(&self) -> &ModuleArtifacts {
        &self
            .revision
            .as_ref()
            .expect("module artifacts require a compiled revision")
            .artifacts
    }

    pub(crate) fn has_mir_artifacts_for_any_state(&self) -> bool {
        self.revision
            .as_ref()
            .is_some_and(|revision| revision.artifacts.has_mir())
    }

    pub(crate) fn replace_revision_with_placeholder(
        &mut self,
        placeholder: Module,
    ) -> Option<Rc<ModuleRevision>> {
        self.revision
            .replace(Rc::new(ModuleRevision::new(placeholder)))
    }

    /// The MIR the emitter produced for the current fresh revision, before optimization.
    pub(crate) fn raw_mir(&self) -> Option<&MirArtifacts> {
        if self.stale {
            return None;
        }
        self.revision.as_ref()?.artifacts.raw_mir()
    }

    /// The MIR of the current fresh revision to execute under `optimization`.
    pub(crate) fn mir(&self, optimization: MirOptimization) -> Option<&MirArtifacts> {
        if self.stale {
            return None;
        }
        self.revision.as_ref()?.artifacts.mir(optimization)
    }

    pub(crate) fn new_fresh_with_artifacts(
        src_info: ModuleSrcInfo,
        module: Module,
        artifacts: ModuleArtifacts,
        compilation_revision: CompilationRevision,
        diagnostics: Vec<ModuleDiagnostic>,
    ) -> Self {
        let deps = module.deps().collect();
        Self {
            src_info: Some(src_info),
            revision: Some(Rc::new(ModuleRevision::with_artifacts(module, artifacts))),
            last_error: None,
            latest_deps: deps,
            compilation_revision,
            diagnostics,
            stale: false,
        }
    }

    pub(crate) fn next_compilation_revision(&self) -> CompilationRevision {
        CompilationRevision::from_index(self.compilation_revision.as_index() + 1)
    }
}

/// Whether a module is current, and why it is not if compilation could not complete.
#[derive(Debug, Clone, Copy)]
pub enum ModuleStatus<'a> {
    /// The compiled module is current with its source and dependencies.
    Fresh,
    /// The latest compilation attempt failed. The error is also available as diagnostics.
    Failed { error: &'a CompilationError },
    /// Compilation waits for this direct dependency to become fresh.
    /// If several dependencies are unavailable, the one with the lowest module ID is reported.
    WaitingForDependency { dependency: ModuleId },
    /// A dependency changed and this module has not been rebuilt, although its dependencies
    /// are now fresh. Native modules have no source for automatic rebuilding.
    NeedsRebuild,
}

/// Read-only metadata view over a registered module entry.
#[derive(Clone, Copy)]
pub struct ModuleInfo<'a> {
    entry: &'a ModuleEntry,
    modules: &'a Modules,
}

impl fmt::Debug for ModuleInfo<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ModuleInfo")
            .field("source_version", &self.source_version())
            .field("compilation_revision", &self.compilation_revision())
            .field("diagnostics", &self.diagnostics())
            .field("latest_deps", &self.latest_deps())
            .field("stale", &self.is_stale())
            .field("has_compiled_module", &self.has_compiled_module())
            .field("has_mir_artifacts", &self.has_mir_artifacts())
            .finish()
    }
}

impl<'a> ModuleInfo<'a> {
    fn new(entry: &'a ModuleEntry, modules: &'a Modules) -> Self {
        Self { entry, modules }
    }

    /// Current compilation status, derived from this module and its dependencies.
    /// A failed attempt takes precedence over waiting on another dependency.
    pub fn status(&self) -> ModuleStatus<'a> {
        if !self.entry.stale {
            return ModuleStatus::Fresh;
        }
        if let Some(error) = &self.entry.last_error {
            return ModuleStatus::Failed { error };
        }
        if let Some(dependency) = self
            .entry
            .latest_deps
            .iter()
            .copied()
            .filter(|&id| {
                self.modules
                    .get(id)
                    .is_none_or(|entry| entry.stale || entry.module().is_none())
            })
            .min_by_key(|id| id.as_u32())
        {
            return ModuleStatus::WaitingForDependency { dependency };
        }
        ModuleStatus::NeedsRebuild
    }

    /// Latest source version for modules backed by Ferlium source.
    pub fn source_version(&self) -> Option<SourceVersion> {
        self.entry.src_info.as_ref().map(|info| info.source_version)
    }

    /// Latest compilation attempt revision.
    pub fn compilation_revision(&self) -> CompilationRevision {
        self.entry.compilation_revision
    }

    /// Diagnostics produced by the latest compilation attempt.
    pub fn diagnostics(&self) -> &'a [ModuleDiagnostic] {
        &self.entry.diagnostics
    }

    /// Dependencies from the latest attempt whose source roots could be collected and validated.
    pub fn latest_deps(&self) -> &'a [ModuleId] {
        &self.entry.latest_deps
    }

    /// Return whether this module or one of its dependencies is stale.
    pub fn is_stale(&self) -> bool {
        self.entry.stale
    }

    /// Return whether a compiled module is available for semantic fallback.
    pub fn has_compiled_module(&self) -> bool {
        self.entry.revision.is_some()
    }

    /// Return whether the current fresh module revision has complete MIR artifacts.
    pub fn has_mir_artifacts(&self) -> bool {
        self.entry.raw_mir().is_some()
    }
}

/// Internal module storage indexed both by path and by numeric ID.
pub(crate) type Modules = NamedIndexed<Path, ModuleId, ModuleEntry>;

/// Read-only view over the modules stored in a compilation session.
#[derive(Clone, Copy)]
pub struct ModuleRegistry<'a> {
    modules: &'a Modules,
}

impl<'a> ModuleRegistry<'a> {
    /// Create a registry view from internal module storage.
    pub(crate) fn new(modules: &'a Modules) -> Self {
        Self { modules }
    }

    /// Return the next module ID that would be assigned by this session.
    pub fn next_id(self) -> ModuleId {
        self.modules.next_id()
    }

    /// Return the compiled module for an ID, if one is available.
    pub fn get(self, module_id: ModuleId) -> Option<&'a Module> {
        self.modules.get(module_id)?.module()
    }

    /// Return read-only metadata for a registered module.
    pub fn info(self, module_id: ModuleId) -> Option<ModuleInfo<'a>> {
        Some(ModuleInfo::new(self.modules.get(module_id)?, self.modules))
    }

    /// Return whether a module ID is registered in this session.
    pub fn contains(self, module_id: ModuleId) -> bool {
        self.modules.get(module_id).is_some()
    }

    /// Return the path registered for a module ID, if any.
    pub fn path(self, module_id: ModuleId) -> Option<&'a Path> {
        self.modules.get_name(module_id)
    }

    /// Return the module ID currently associated with a path.
    pub fn id_by_path(self, path: &Path) -> Option<ModuleId> {
        self.modules.get_id_by_name(path)
    }

    /// Return the compiled module currently associated with a path.
    pub fn get_by_path(self, path: &Path) -> Option<(ModuleId, &'a Module)> {
        let (module_id, entry) = self.modules.get_by_name(path)?;
        Some((module_id, entry.module()?))
    }

    /// Iterate over all registered module paths.
    pub fn iter_paths(self) -> impl Iterator<Item = &'a Path> {
        self.modules.iter_names()
    }

    /// Iterate over named modules that currently have compiled module data.
    pub fn iter_named_modules(self) -> impl Iterator<Item = (&'a Path, &'a Module)> {
        self.modules
            .iter_named()
            .filter_map(|(path, entry)| entry.module().map(|module| (path, module)))
    }

    /// Iterate over all registered module entries with their IDs and optional paths.
    pub fn iter_entries(
        self,
    ) -> impl Iterator<Item = (ModuleId, Option<&'a Path>, ModuleInfo<'a>)> {
        self.modules
            .enumerate()
            .map(|(module_id, entry, path)| (module_id, path, ModuleInfo::new(entry, self.modules)))
    }

    /// Build a module environment for a compiled module in this registry.
    pub fn env_for(self, module: &'a Module) -> ModuleEnv<'a> {
        ModuleEnv::new(module, self.modules)
    }

    /// Return the raw internal module storage for crate internals.
    pub(crate) fn raw(self) -> &'a Modules {
        self.modules
    }
}

/// A compilation session, that contains a source table and the standard library.
///
/// # Stack
///
/// Compilation recurses over the source, whose nesting the language limits to
/// [`NESTING_LIMIT`](crate::parser::nesting::NESTING_LIMIT) levels, over types, whose height it
/// limits to [`TYPE_HEIGHT_LIMIT`](crate::types::r#type::TYPE_HEIGHT_LIMIT), and over the
/// representations of type definitions, whose height it limits to
/// [`REPRESENTATION_HEIGHT_LIMIT`](crate::types::r#type::REPRESENTATION_HEIGHT_LIMIT). A host should
/// compile on a thread with a generous stack, for instance 4 MiB in a release build and 32 MiB in
/// a debug build. Rust gives a spawned thread 2 MiB by default, and Windows gives a main thread
/// 1 MiB. The tests `nesting_at_the_limit_compiles` and `values_at_the_representation_limits_run`
/// check a stack size: run them with `RUST_MIN_STACK` set to it.
#[derive(Debug)]
pub struct CompilerSession {
    /// Source table for this compilation session.
    pub(crate) source_table: SourceTable,
    /// All compiled modules
    pub(crate) modules: Modules,
    /// Pre-created empty module just using the standard library, for debugging purposes.
    pub(crate) empty_std_user: ModuleId,
    /// Stable module slot used transiently by the fixed expression-evaluation helpers.
    scratch_module: ModuleId,
    /// Initial size of the source table, for reset().
    pub(crate) initial_source_table_size: usize,
    /// Explicit feature capabilities enabled for source compiled through this session.
    pub(crate) capabilities: CompilationCapabilities,
    pub(crate) lint_levels: LintLevels,
    /// Whether execution through this session runs optimized MIR.
    pub(crate) mir_optimization: MirOptimization,
    /// Whether execution through this session runs optimized physical MIR.
    physical_mir_optimization: MirOptimization,
    /// Standard-library callable identities shared by every MIR stage in this session.
    known_callees: OnceCell<KnownCallees>,
    /// Compact, session-local discriminants for symbolic variant tags.
    variant_tags: RefCell<VariantTags>,
}

// Physical execution resolves symbolic MIR tags through this session-local ABI table.
#[derive(Debug, Default)]
struct VariantTags {
    names: Vec<Ustr>,
    ids: FxHashMap<Ustr, u32>,
}

impl VariantTags {
    fn intern(&mut self, tag: Ustr) -> u32 {
        if let Some(id) = self.ids.get(&tag) {
            return *id;
        }
        let id = u32::try_from(self.names.len()).expect("too many distinct variant tags");
        assert_eq!(
            id & VariantPayloadStorage::INDIRECT_TAG_BIT,
            0,
            "too many distinct variant tags for the 31-bit ABI identity space"
        );
        self.names.push(tag);
        self.ids.insert(tag, id);
        id
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct CompilationCapabilities {
    pub allow_experimental: bool,
    /// Permit unsafe language features in trusted source; never enable for untrusted input.
    pub allow_unsafe: bool,
}

impl CompilationCapabilities {
    pub(crate) fn allows_unsafe(self, module: ModuleId) -> bool {
        module == STD_MODULE_ID || self.allow_unsafe
    }
}

/// Cached expensive portion of a pristine compiler session.
struct InitialSessionState {
    source_table: SourceTable,
    std_revision: Rc<ModuleRevision>,
}

impl InitialSessionState {
    fn build() -> Self {
        #[cfg(all(
            feature = "std-cache",
            not(all(target_arch = "wasm32", target_os = "unknown"))
        ))]
        let (source_table, std_module, semantic_cache_checksum) = load_or_build_std();
        #[cfg(all(
            feature = "std-cache",
            not(all(target_arch = "wasm32", target_os = "unknown"))
        ))]
        let std_revision = Rc::new(ModuleRevision::with_semantic_cache_checksum(
            std_module,
            semantic_cache_checksum,
        ));
        #[cfg(any(
            not(feature = "std-cache"),
            all(target_arch = "wasm32", target_os = "unknown")
        ))]
        let (source_table, std_revision) = {
            let mut source_table = SourceTable::default();
            let std_module = std_module(&mut source_table);
            (source_table, Rc::new(ModuleRevision::new(std_module)))
        };
        Self {
            source_table,
            std_revision,
        }
    }

    fn new_session(&self) -> CompilerSession {
        let source_table = self.source_table.clone();
        let initial_source_table_size = source_table.len();
        let mut modules = Modules::default();
        assert_eq!(modules.next_id(), STD_MODULE_ID);
        modules.insert(
            module::Path::single_str("std"),
            ModuleEntry::new_fresh_raw_revision(Rc::clone(&self.std_revision)),
        );

        let empty_std_user_path = module::Path::single_str("$empty_std_user");
        let empty_std_user = new_module_using_std(modules.next_id(), empty_std_user_path.clone());
        let empty_std_user = modules.insert(
            empty_std_user_path,
            ModuleEntry::new_fresh_raw(empty_std_user),
        );

        let scratch_path = module::Path::single_str("$scratch");
        let scratch_module = new_module_using_std(modules.next_id(), scratch_path.clone());
        let scratch_module =
            modules.insert(scratch_path, ModuleEntry::new_fresh_raw(scratch_module));
        assert_eq!(modules.next_id(), FIRST_USER_MODULE_ID);

        CompilerSession {
            source_table,
            modules,
            empty_std_user,
            scratch_module,
            initial_source_table_size,
            capabilities: CompilationCapabilities::default(),
            lint_levels: LintLevels::default(),
            mir_optimization: MirOptimization::default(),
            physical_mir_optimization: MirOptimization::Enabled,
            known_callees: OnceCell::new(),
            variant_tags: RefCell::default(),
        }
    }
}

/// Drop the cached pristine session state so the next [`CompilerSession::new`] rebuilds it.
///
/// Panics when a live session still shares the cached standard library, as it would keep alive the
/// artifacts the caller wants rebuilt.
pub fn reset_initial_session_state_cache() {
    INITIAL_SESSION_STATE_CACHE.with(|cache| {
        let state = cache.borrow_mut().take();
        if let Some(state) = state {
            assert_eq!(
                Rc::strong_count(&state.std_revision),
                1,
                "a live compiler session still shares the cached standard library"
            );
        }
    });
}

impl CompilerSession {
    /// Native adapter tests need an EvalCtx but no standard-library compilation or execution.
    #[cfg(test)]
    pub(crate) fn new_empty_for_tests() -> Self {
        InitialSessionState {
            source_table: SourceTable::default(),
            std_revision: Rc::new(ModuleRevision::new(Module::new(
                STD_MODULE_ID,
                module::Path::single_str("std"),
            ))),
        }
        .new_session()
    }

    /// Resolve the standard-library callable catalog once for this session.
    ///
    /// Its identities depend only on std and the target profile, never on subsequently registered
    /// modules. This is also required by the persisted std MIR cache; see
    /// `doc/compiled-std-cache.md`.
    pub(crate) fn known_callees(&self) -> &KnownCallees {
        self.known_callees
            .get_or_init(|| KnownCallees::new(&self.modules))
    }

    /// Resolve a symbolic variant tag to this compilation session's compact discriminant.
    pub(crate) fn variant_tag_id(&self, tag: Ustr) -> u32 {
        self.variant_tags.borrow_mut().intern(tag)
    }

    /// Resolve a compact discriminant back to its symbolic tag.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn variant_tag_name(&self, id: u32) -> Option<Ustr> {
        self.variant_tags.borrow().names.get(id as usize).copied()
    }

    /// Create a new compilation session with an empty source table and the standard library loaded.
    pub fn new() -> Self {
        INITIAL_SESSION_STATE_CACHE.with(|cache| {
            let mut cache = cache.borrow_mut();
            cache
                .get_or_insert_with(InitialSessionState::build)
                .new_session()
        })
    }

    /// Get the source table for this compilation session.
    pub fn source_table(&self) -> &SourceTable {
        &self.source_table
    }

    pub fn compilation_capabilities(&self) -> CompilationCapabilities {
        self.capabilities
    }

    /// Lint levels for source compiled by this session.
    pub fn lint_levels(&self) -> LintLevels {
        self.lint_levels
    }

    /// Apply these levels to subsequent compilations, including dependent recompilations.
    /// Already compiled modules retain their diagnostics until recompiled.
    pub fn set_lint_levels(&mut self, levels: LintLevels) {
        self.lint_levels = levels;
    }

    /// Whether execution through this session runs optimized MIR.
    pub fn mir_optimization(&self) -> MirOptimization {
        self.mir_optimization
    }

    /// Select post-expansion passes independently of semantic MIR optimization.
    pub fn set_physical_mir_optimization(&mut self, optimization: MirOptimization) {
        self.physical_mir_optimization = optimization;
    }

    pub fn physical_mir_optimization(&self) -> MirOptimization {
        self.physical_mir_optimization
    }

    /// Selects whether execution through this session runs optimized MIR.
    ///
    /// Optimization is off by default: it costs compilation time, so interactive hosts such as the
    /// IDE and the REPL leave it off. Enabling it does not invalidate anything already compiled —
    /// optimized bodies are built on demand beside the raw ones — and never affects another
    /// session, even one sharing the same standard-library revision.
    pub fn set_mir_optimization(&mut self, optimization: MirOptimization) {
        self.mir_optimization = optimization;
    }

    pub fn set_allow_experimental(&mut self, allow: bool) {
        self.capabilities.allow_experimental = allow;
    }

    /// Allow unsafe features in subsequent compilations of trusted source.
    /// Disabling this does not revoke previously compiled code.
    pub fn set_allow_unsafe(&mut self, allow: bool) {
        self.capabilities.allow_unsafe = allow;
    }

    /// Get a read-only view of modules in this compilation session.
    pub fn modules(&self) -> ModuleRegistry<'_> {
        ModuleRegistry::new(&self.modules)
    }

    /// Get the internal module storage for compiler internals.
    pub(crate) fn raw_modules(&self) -> &Modules {
        &self.modules
    }

    /// Get the latest source snapshot for a source-backed module.
    pub fn get_module_source(&self, module_id: ModuleId) -> Option<ModuleSource<'_>> {
        let src_info = self.modules.get(module_id)?.src_info.as_ref()?;
        let source = self.source_table.get_source_text(src_info.source_id)?;
        Some(ModuleSource {
            source_id: src_info.source_id,
            source_version: src_info.source_version,
            source,
        })
    }

    /// Get modules whose latest known dependencies include this module.
    pub fn get_module_reverse_deps(&self, module_id: ModuleId) -> Vec<ModuleId> {
        self.modules
            .enumerate()
            .filter_map(|(id, entry, _)| entry.latest_deps.contains(&module_id).then_some(id))
            .collect()
    }

    /// Get transitive reverse dependencies that may be affected if this module changes.
    pub fn get_modules_affected_by(&self, module_id: ModuleId) -> Vec<ModuleId> {
        let mut affected = Vec::new();
        let mut stack = self.get_module_reverse_deps(module_id);
        while let Some(id) = stack.pop() {
            if affected.contains(&id) {
                continue;
            }
            affected.push(id);
            stack.extend(self.get_module_reverse_deps(id));
        }
        affected
    }

    /// Replace a source-backed module's source and immediately compile it.
    ///
    /// The source version only changes when the source text changes. The
    /// compilation revision changes for every compilation attempt, including an
    /// update with identical source text. Query [`CompilerSession::modules`]
    /// after a successful update to inspect the resulting module metadata.
    pub fn update_module_source(
        &mut self,
        module_id: ModuleId,
        new_source: &str,
    ) -> Result<(), String> {
        let src_info = self
            .modules
            .get(module_id)
            .ok_or_else(|| format!("Module {module_id} not found"))?
            .src_info
            .as_ref()
            .ok_or_else(|| format!("Module {module_id} is not source-backed"))?
            .clone();
        let uses = src_info.uses.clone();
        let (source_id, source_version) =
            self.add_or_reuse_module_source(Some(&src_info), None, new_source);
        let _ = compile_with_source_id(
            source_id,
            source_version,
            &self.source_table,
            &mut self.modules,
            ModuleRef::Existing(module_id),
            uses,
            self.capabilities,
            self.lint_levels,
            ExecutionTarget::Hir,
            None,
        );
        Ok(())
    }

    /// Get a module environment, with an empty module including the standard library
    /// for debugging purposes.
    pub fn module_env(&self) -> ModuleEnv<'_> {
        ModuleEnv::new(self.expect_fresh_module(self.empty_std_user), &self.modules)
    }

    /// Get the standard library module.
    pub fn std_module(&self) -> &Module {
        self.expect_fresh_module(STD_MODULE_ID)
    }

    /// Lower the standard library to physical MIR without compiling any user module.
    pub fn prepare_std_artifacts(&self) -> Result<(), RuntimeError> {
        ensure_physical_mir_artifacts(self, STD_MODULE_ID)
            .map_err(|error| RuntimeError::Backend(error.to_string()))
    }

    fn pristine_scratch_entry(&self) -> ModuleEntry {
        ModuleEntry::new_fresh_raw(new_module_using_std(
            self.scratch_module,
            Path::single_str("$scratch"),
        ))
    }

    fn clear_scratch_entry(&mut self) {
        let pristine = self.pristine_scratch_entry();
        *self.modules.get_mut(self.scratch_module).unwrap() = pristine;
    }

    /// Compile and evaluate one of the fixed internal expressions as a client of `module_id`.
    fn eval_expr_using_module(
        &mut self,
        source_name: &str,
        source: &str,
        module_id: ModuleId,
        bindings: Vec<(&str, Type, Value)>,
        fuel_limit: Option<usize>,
    ) -> Result<Value, String> {
        assert_ne!(module_id, self.scratch_module);
        let target_path = self
            .modules
            .get_name(module_id)
            .unwrap_or_else(|| panic!("module {module_id} has no registered path"))
            .clone();
        self.expect_fresh_module(module_id);

        let (locals, values): (LocalDecls, Vec<_>) = bindings
            .into_iter()
            .map(|(name, ty, value)| (local(name, ty), value))
            .unzip();
        let discard_values = |values: Vec<Value>| {
            for value in values {
                value.discard_storage();
            }
        };

        let source_table_len = self.source_table.len();
        let source_id = self
            .source_table
            .add_source(source_name.to_string(), source.to_string());
        let (module_ast, expr_ast, arena) = match parse_module_and_expr(source, source_id, true) {
            Ok(parsed) => parsed,
            Err(error) => {
                let error = compilation_error!(ParsingFailed(error));
                let error = format!("{}", error.format_with(self.source_table()));
                discard_values(values);
                self.source_table.truncate(source_table_len);
                return Err(error);
            }
        };
        assert!(
            module_ast.is_empty(),
            "the private expression helper does not accept declarations"
        );
        let expr_ast = expr_ast.expect("internal expression source must contain an expression");

        let mut scratch = new_module_using_std(self.scratch_module, Path::single_str("$scratch"));
        scratch.add_wildcard_use(target_path, Location::new_synthesized());
        let environment = super::environment::collect_environment(
            &scratch,
            None,
            &arena,
            &self.modules,
            locals.iter().map(|local| local.ty),
        );
        assert!(
            environment.unavailable_dependency(&self.modules).is_none(),
            "scratch expressions require fresh modules"
        );
        environment.install(&mut scratch);
        let entry_id = match emit_expr_entry_with_private_impls(
            expr_ast,
            &arena,
            &mut scratch,
            &self.modules,
            locals,
            self.capabilities,
            module_id,
        ) {
            Ok(entry_id) => entry_id,
            Err(error) => {
                let env = ModuleEnv::new(&scratch, &self.modules);
                let error = CompilationError::resolve_types(error, &env);
                let error = format!("{}", error.format_with(self.source_table()));
                discard_values(values);
                self.source_table.truncate(source_table_len);
                return Err(error);
            }
        };
        *self.modules.get_mut(self.scratch_module).unwrap() = ModuleEntry::new_fresh_raw(scratch);

        let result = {
            let limits = ReferenceInterpreterLimits::default().with_fuel_limit(fuel_limit);
            let mut ctx = EvalCtx::with_limits(self.scratch_module, self, limits);
            match eval_function_with_ctx(
                self.scratch_module,
                entry_id,
                values.into_iter().map(ValOrMut::Val).collect(),
                &mut ctx,
            ) {
                Ok(value) => Ok(value),
                Err(error) => Err(format!(
                    "{}",
                    error.format_with(&(self.source_table(), self.raw_modules()))
                )),
            }
        };
        self.clear_scratch_entry();
        self.source_table.truncate(source_table_len);
        result
    }

    /// Render a value by evaluating Ferlium's `to_string(value)` in `module_id`.
    /// The module must be fresh: rendering a value of a stale module is a host error and panics.
    pub fn value_to_string(
        &mut self,
        module_id: ModuleId,
        value: Value,
        ty: Type,
    ) -> Result<String, String> {
        self.value_to_string_with_fuel(module_id, value, ty, Some(DEFAULT_INTERACTIVE_FUEL_LIMIT))
    }

    /// Render a value by evaluating Ferlium's `to_string(value)` with an optional fuel limit.
    pub fn value_to_string_with_fuel(
        &mut self,
        module_id: ModuleId,
        value: Value,
        ty: Type,
        fuel_limit: Option<usize>,
    ) -> Result<String, String> {
        match self.eval_expr_using_module(
            "<value_to_string>",
            "to_string(value)",
            module_id,
            vec![("value", ty, value)],
            fuel_limit,
        ) {
            Ok(rendered) => rendered
                .into_primitive_ty::<NativeString>()
                .map(|rendered| rendered.to_string())
                .ok_or_else(|| "to_string(value) did not return a string".to_string()),
            Err(error) => Err(error),
        }
    }

    /// Render a value for interactive inspection by evaluating `inspect(value)`.
    /// The module must be fresh: rendering a value of a stale module is a host error and panics.
    pub fn value_to_inspect_text(
        &mut self,
        module_id: ModuleId,
        value: Value,
        ty: Type,
    ) -> Result<String, String> {
        self.value_to_inspect_text_with_fuel(
            module_id,
            value,
            ty,
            Some(DEFAULT_INTERACTIVE_FUEL_LIMIT),
        )
    }

    /// Render a value for interactive inspection with an optional fuel limit.
    pub fn value_to_inspect_text_with_fuel(
        &mut self,
        module_id: ModuleId,
        value: Value,
        ty: Type,
        fuel_limit: Option<usize>,
    ) -> Result<String, String> {
        match self.eval_expr_using_module(
            "<value_to_inspect_text>",
            "inspect(value)",
            module_id,
            vec![("value", ty, value)],
            fuel_limit,
        ) {
            Ok(rendered) => rendered
                .into_primitive_ty::<NativeString>()
                .map(|rendered| rendered.to_string())
                .ok_or_else(|| "inspect(value) did not return a string".to_string()),
            Err(error) => Err(error),
        }
    }

    pub fn default_value_for_type(&mut self, ty: Type) -> Option<Value> {
        if ty.data().is_variable() {
            return None;
        }

        let module_env = self.module_env();
        let source = format!("(default(): {})", ty.format_with(&module_env));
        self.eval_expr_using_module(
            "<default_value_for_type>",
            &source,
            self.empty_std_user,
            vec![],
            None,
        )
        .ok()
    }

    /// Reset the compiler session to its initial state, without rebuilding std.
    pub fn reset(&mut self) {
        self.clear_scratch_entry();
        // We only keep std, $empty_std_user, and $scratch and drop the rest.
        self.modules.truncate(FIRST_USER_MODULE_ID.as_index());
        self.source_table.truncate(self.initial_source_table_size);
        // Std survives the truncation, so an initialized known-callee catalog remains valid.
        *self.variant_tags.borrow_mut() = VariantTags::default();
    }

    /// Register a module without Ferlium source in this compilation session and return its id.
    ///
    /// Modules supplying types or traits used by its interface must be registered first.
    /// Registration records those dependencies and validates native ABI contracts against their
    /// definitions.
    /// The host must register each module once and ensure its impls obey ownership and coherence
    /// with the rest of the program. Registration derives impl visibility from the declarations;
    /// it does not check host impls for overlap. Replacing a registered native module is unsupported.
    pub fn register_module(&mut self, path: module::Path, mut module: Module) -> ModuleId {
        log::trace!("Registering module {path}");
        assert!(
            self.modules.get_id_by_name(&path).is_none(),
            "native modules must be registered only once"
        );
        assert_eq!(
            module.module_id(),
            self.modules.next_id(),
            "native module must use the next available module id"
        );
        let environment = super::environment::collect_environment(
            &module,
            None,
            &ast::PExprArena::default(),
            self.raw_modules(),
            [],
        );
        assert!(
            environment
                .unavailable_dependency(self.raw_modules())
                .is_none(),
            "native registration requires fresh dependencies"
        );
        environment.install(&mut module);
        summarize_module_type_defs(&mut module, self.raw_modules());
        module.derive_impl_visibility(self.raw_modules());
        module.validate_native_optional_results(ModuleEnv::new(&module, self.raw_modules()));
        if let Err(error) = resolve_pending_parent_accessors(&mut module, self.raw_modules()) {
            panic!("native module {path} lacks a parent implementation: {error:?}");
        }
        let module_id = self
            .modules
            .insert(path, ModuleEntry::new_fresh_raw(module));
        log::trace!("Registered module received id {module_id}");
        module_id
    }

    /// Parse a type from a source code and return the corresponding fully-defined Type.
    pub fn parse_defined_type(
        &mut self,
        name: &str,
        src: &str,
    ) -> Result<(ast::PType, SourceId), LocatedError> {
        let mut errors = Vec::new();
        let mut arena = new_ast_arena_sized_from_source(src);
        let source_id = self
            .source_table
            .add_source(name.to_string(), src.to_string());
        let ty = DEFINED_TYPE_PARSER
            .parse(source_id, &mut errors, &mut arena, src)
            .map_err(|e| describe_parse_error(e, source_id))?;
        Ok((ty, source_id))
    }

    /// Resolve a fully-defined type from a source code and return the corresponding Type.
    pub fn resolve_defined_type_with_std(
        &mut self,
        name: &str,
        src: &str,
    ) -> Result<Type, CompilationError> {
        let (ast, source_id) = self
            .parse_defined_type(name, src)
            .map_err(|error| compilation_error!(ParsingFailed(vec![error])))?;
        let span = Location::new_usize(0, src.len(), source_id);
        let env = self.module_env();
        let mut modules_used = FxHashSet::default();
        ast.desugar(span, false, &env, &mut modules_used)
            .map_err(|error| CompilationError::resolve_types(error, &env))
    }

    /// Parse a type from a source code and return the corresponding Type,
    /// with placeholder filled with first generic variable.
    pub fn parse_holed_type(
        &mut self,
        name: &str,
        src: &str,
    ) -> Result<(ast::PType, SourceId), LocatedError> {
        let mut errors = Vec::new();
        let mut arena = new_ast_arena_sized_from_source(src);
        let source_id = self
            .source_table
            .add_source(name.to_string(), src.to_string());
        let ty = HOLED_TYPE_PARSER
            .parse(source_id, &mut errors, &mut arena, src)
            .map_err(|e| describe_parse_error(e, source_id))?;
        Ok((ty, source_id))
    }

    /// Resolve a generic type from a source code and return the corresponding Type,
    /// with placeholder filled with first generic variable.
    pub fn resolve_holed_type_with_std(
        &mut self,
        name: &str,
        src: &str,
    ) -> Result<Type, CompilationError> {
        let (ast, source_id) = self
            .parse_holed_type(name, src)
            .map_err(|error| compilation_error!(ParsingFailed(vec![error])))?;
        let span = Location::new_usize(0, src.len(), source_id);
        let env = self.module_env();
        let mut modules_used = FxHashSet::default();
        ast.desugar(span, false, &env, &mut modules_used)
            .map_err(|error| CompilationError::resolve_types(error, &env))
    }

    /// Compile source and return its module ID and expression (if any), or an error.
    /// If a dependency is stale, the source is saved for automatic retry and no expression is
    /// returned. Inspect `modules().info(module_id).status()` for the current compilation status.
    /// All spans are in byte offsets.
    pub fn compile(
        &mut self,
        src_code: &str,
        source_name: &str,
        module_path: Path,
    ) -> Result<CompilationOutput, CompilationError> {
        self.compile_for(ExecutionTarget::Hir, src_code, source_name, module_path)
    }

    /// Compile source code with the semantic artifacts required by `target`. Physical lowering
    /// and resolution happen on inspection or execution and can report backend errors separately.
    pub fn compile_for(
        &mut self,
        target: ExecutionTarget,
        src_code: &str,
        source_name: &str,
        module_path: Path,
    ) -> Result<CompilationOutput, CompilationError> {
        if log::log_enabled!(log::Level::Trace) {
            log::trace!(
                "Using other modules: {}",
                self.modules.iter_names().join(", ")
            );
        }
        if log::log_enabled!(log::Level::Trace) {
            log::trace!("Input: {src_code}");
        }

        // Compile the code.
        // If trace logging is enabled, prepare an AST inspector that logs the ASTs.
        let uses = Uses::new_with_std();
        let output = if log::log_enabled!(log::Level::Trace) {
            let dbg_module =
                new_module_using_std(self.modules.next_id(), Path::single_str("$debug"));
            let ast_inspector = |module_ast: &ast::PModule,
                                 expr_ast: Option<ast::PExprId>,
                                 arena: &ast::PExprArena,
                                 modules: &Modules| {
                let env = ModuleEnv::new(&dbg_module, modules);
                let ast = ast::ModuleDisplay::new(module_ast, arena);
                log::trace!("Module AST\n{}", ast.format_with(&env));
                if let Some(expr_ast) = expr_ast {
                    let ast = ast::ExprDisplay::new(expr_ast, arena);
                    log::trace!("Expr AST\n{}", ast.format_with(&env));
                }
            };
            self.compile_to_with_ast_inspector(
                src_code,
                source_name,
                module_path,
                uses,
                target,
                Some(&ast_inspector),
            )
        } else {
            self.compile_to_with_ast_inspector(
                src_code,
                source_name,
                module_path,
                uses,
                target,
                None,
            )
        }?;

        // If trace logging is enabled, display the final HIR after linking and finalizing pending functions.
        if log::log_enabled!(log::Level::Trace) {
            let entry = self.modules.get(output.module_id).unwrap();
            if let Some(module) = entry.module() {
                if !module.is_empty() {
                    log::trace!("Module HIR\n{}", module.format_with(&self.modules));
                }
                if let Some(expr) = output.expr {
                    let env = ModuleEnv::new(module, &self.modules);
                    let function = module.get_function_by_id(expr).unwrap();
                    let script = function.code.as_script().unwrap();
                    let scope = GenericScope::of_function(module, expr, &env);
                    log::trace!(
                        "Expr HIR\n{}",
                        hir::ExprDisplay::new(script.entry_node_id, &function.locals)
                            .format_with(&scope.type_display_env())
                    );
                }
            }
        }

        Ok(output)
    }

    /// Compile a source code and return the compiled module and an expression (if any), or an error.
    /// Merge with existing module.
    /// All spans are in byte offsets.
    pub fn compile_to(
        &mut self,
        src_code: &str,
        source_name: &str,
        module_path: Path,
        uses: Uses,
    ) -> Result<CompilationOutput, CompilationError> {
        self.compile_to_for(
            ExecutionTarget::Hir,
            src_code,
            source_name,
            module_path,
            uses,
        )
    }

    /// Compile source code with custom imports and the artifacts required by `target`.
    pub fn compile_to_for(
        &mut self,
        target: ExecutionTarget,
        src_code: &str,
        source_name: &str,
        module_path: Path,
        uses: Uses,
    ) -> Result<CompilationOutput, CompilationError> {
        self.compile_to_with_ast_inspector(src_code, source_name, module_path, uses, target, None)
    }

    pub(crate) fn compile_to_with_ast_inspector(
        &mut self,
        src_code: &str,
        source_name: &str,
        module_path: Path,
        uses: Uses,
        target: ExecutionTarget,
        ast_inspector: Option<AstInspectorCb<'_>>,
    ) -> Result<CompilationOutput, CompilationError> {
        let old_revision = self
            .modules
            .get_by_name(&module_path)
            .and_then(|(_, entry)| entry.revision.clone());
        let src_info = self
            .modules
            .get_by_name(&module_path)
            .and_then(|(_, entry)| entry.src_info.clone());
        let (source_id, source_version) =
            self.add_or_reuse_module_source(src_info.as_ref(), Some(source_name), src_code);

        let output = compile_with_source_id(
            source_id,
            source_version,
            &self.source_table,
            &mut self.modules,
            ModuleRef::ByPath(module_path),
            uses,
            self.capabilities,
            self.lint_levels,
            target,
            ast_inspector,
        )?;
        if let Err(error) = self.prepare_execution_target(target, output.module_id) {
            let entry = self.modules.get_mut(output.module_id).unwrap();
            let src_info = entry.src_info.clone().unwrap();
            let revision = entry.compilation_revision;
            let mut diagnostics = entry.diagnostics.clone();
            diagnostics.extend(diagnostics_from_error(
                output.module_id,
                source_version,
                revision,
                source_id,
                &error,
                &self.source_table,
            ));
            entry.update_with_compilation_error(
                src_info,
                old_revision,
                error.clone(),
                revision,
                diagnostics,
            );
            mark_stale_transitively(&mut self.modules, output.module_id);
            return Err(error);
        }
        Ok(output)
    }

    /// Compiles `src` with std-only uses and emits its MIR form. Panics on compilation failure;
    /// for source that is already compiled (e.g. with custom uses), use
    /// [`emit_mir_module`](Self::emit_mir_module) instead.
    pub fn emit_mir(&mut self, source_name: &str, src: &str) -> String {
        let p = module::Path::single_str(source_name);
        let i = self
            .compile_for(ExecutionTarget::Mir, src, source_name, p)
            .unwrap()
            .module_id;
        self.emit_mir_module(i)
    }

    /// Emits the MIR form of the already-compiled module `module_id`.
    pub fn emit_mir_module(&mut self, module_id: ModuleId) -> String {
        self.emit_mir_module_with_source_map(module_id).text
    }

    /// Emits the MIR form of an already-compiled module with source-link metadata for IDEs.
    pub(crate) fn emit_mir_module_with_source_map(
        &mut self,
        module_id: ModuleId,
    ) -> emit_mir::MirText {
        self.prepare_execution_target(ExecutionTarget::Mir, module_id)
            .expect("MIR preparation failed");
        let entry = self.expect_module_entry(module_id);
        let module = entry.module().unwrap();
        let artifacts = entry
            .mir(self.mir_optimization)
            .expect("MIR preparation must install complete artifacts");
        emit_mir::emit_mir_with_source_map(module, self.raw_modules(), artifacts)
    }

    /// Emits verified physical MIR, always derived from optimized MIR for the host ABI.
    pub fn emit_physical_mir_module(&self, module_id: ModuleId) -> Result<String, RuntimeError> {
        Ok(self
            .emit_physical_mir_module_with_source_map(module_id)?
            .text)
    }

    pub(crate) fn emit_physical_mir_module_with_source_map(
        &self,
        module_id: ModuleId,
    ) -> Result<emit_mir::MirText, RuntimeError> {
        let program = self.prepare_physical_program(module_id)?;
        Ok(emit_mir::emit_physical_mir_with_source_map(
            self.expect_fresh_module(module_id),
            self.raw_modules(),
            program
                .module(module_id)
                .expect("the requested module was assembled"),
        ))
    }

    /// Lower and resolve the fresh dependency closure of the requested module. Module artifacts
    /// are revision-cached; the resolved view is rebuilt so edits cannot retain stale imports.
    pub(crate) fn prepare_physical_program(
        &self,
        module_id: ModuleId,
    ) -> Result<ResolvedPhysicalProgram<'_>, RuntimeError> {
        let mut pending = vec![module_id];
        let mut seen = FxHashSet::default();
        let mut artifacts = Vec::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let entry = self.expect_module_entry(id);
            if entry.stale || entry.module().is_none() {
                return Err(RuntimeError::Backend(format!(
                    "Module {id} is stale or unavailable"
                )));
            }
            pending.extend(entry.module().unwrap().deps());
            ensure_physical_mir_artifacts(self, id)
                .map_err(|error| RuntimeError::Backend(error.to_string()))?;
            let physical = entry
                .artifacts()
                .physical_mir(self.physical_mir_optimization)
                .expect("physical MIR was just prepared");
            physical
                .validate_native_runtime(ModuleEnv::new(
                    entry.module().unwrap(),
                    self.raw_modules(),
                ))
                .map_err(|error| RuntimeError::Backend(error.to_string()))?;
            artifacts.push(physical);
        }
        resolve_physical_program(artifacts)
            .map_err(|error| RuntimeError::Backend(error.to_string()))
    }

    /// Lowers `src` to MIR and interprets its `fn main` entry, returning a textual rendering of the
    /// result. Used to check that the MIR lowering is semantically correct.
    ///
    /// The source must define a no-argument `fn main`; its lowered body (and the bodies of any
    /// script functions it calls) is run by the MIR interpreter, while native (std) callees are
    /// delegated to the HIR interpreter.
    pub fn eval_mir(&mut self, source_name: &str, src: &str) -> String {
        let p = module::Path::single_str(source_name);
        let module_id = self
            .compile_for(ExecutionTarget::Mir, src, source_name, p)
            .unwrap()
            .module_id;
        let (main_id, ret_ty) = {
            let module = self.expect_fresh_module(module_id);
            let main_id = module
                .get_local_function_id(ustr("main"))
                .expect("eval_mir requires a `fn main` entry");
            let ret_ty = module
                .get_function_by_id(main_id)
                .unwrap()
                .definition
                .ty_scheme
                .ty
                .ret;
            (main_id, ret_ty)
        };

        let value = {
            // Compilation installed raw MIR; this additionally installs the optimized bodies when
            // the session asks for them, exactly as `run_entry` does.
            self.prepare_execution_target(ExecutionTarget::Mir, module_id)
                .expect("MIR preparation failed");
            let mut interp = Interpreter::new(module_id, self);
            interp.run_main(module_id, main_id).unwrap_or_else(|error| {
                panic!("MIR interpretation raised a runtime error: {error:?}")
            })
        };

        if ret_ty == Type::unit() {
            value.discard_storage();
            return "()".to_string();
        }
        self.value_to_inspect_text(module_id, value, ret_ty)
            .unwrap_or_else(|error| panic!("rendering MIR result failed: {error}"))
    }

    /// Interpret an already-compiled entry through the selected reference backend.
    ///
    /// The entry must accept only caller-owned by-value arguments and cannot require hidden
    /// dictionary parameters. Argument count and representations must match the entry signature;
    /// invalid host setup may panic rather than produce a guest runtime error.
    pub fn run_entry(
        &mut self,
        target: ExecutionTarget,
        module_id: ModuleId,
        entry: LocalFunctionId,
        arguments: Vec<Value>,
    ) -> Result<Value, RuntimeError> {
        self.run_entry_with_limits(
            target,
            module_id,
            entry,
            arguments,
            ReferenceInterpreterLimits::default(),
        )
    }

    /// Interpret an already-compiled entry through the selected reference backend with explicit
    /// backend-independent execution limits.
    pub fn run_entry_with_limits(
        &mut self,
        target: ExecutionTarget,
        module_id: ModuleId,
        entry: LocalFunctionId,
        mut arguments: Vec<Value>,
        limits: ReferenceInterpreterLimits,
    ) -> Result<Value, RuntimeError> {
        if target == ExecutionTarget::PhysicalMir {
            let result = self
                .prepare_physical_program(module_id)
                .and_then(|program| {
                    // Preparation established a fresh dependency closure. The borrowed program
                    // prevents a revision change while execution resolves named types.
                    physical_interpreter::run_entry(
                        &program,
                        FunctionId::new(module_id, entry),
                        &mut arguments,
                        limits,
                        self,
                    )
                });
            // Reclaim argument storage not transferred into physical memory, including inputs
            // rejected during preparation. Transferred native values follow the runtime's policy.
            for argument in arguments {
                argument.discard_storage();
            }
            return result;
        }
        if let Err(error) = self.prepare_execution_target(target, module_id) {
            for argument in arguments {
                argument.discard_storage();
            }
            return Err(RuntimeError::Backend(
                error.format_with(&self.source_table).to_string(),
            ));
        }
        match target {
            ExecutionTarget::Hir => {
                let mut ctx = EvalCtx::with_limits(module_id, self, limits);
                eval_function_with_ctx(
                    module_id,
                    entry,
                    arguments.into_iter().map(ValOrMut::Val).collect(),
                    &mut ctx,
                )
            }
            ExecutionTarget::Mir => {
                let mut interp = Interpreter::with_limits(module_id, self, limits);
                interp.run_entry(module_id, entry, arguments)
            }
            ExecutionTarget::PhysicalMir => unreachable!("handled before starting an invocation"),
        }
    }

    /// Interpret an entry through MIR and return its unweighted dynamic instruction profile.
    ///
    /// The session's [`MirOptimization`] setting selects the raw or optimized artifact stage. This
    /// is intentionally separate from [`run_entry`](Self::run_entry): profiling is an analysis
    /// facility rather than an execution target, and ordinary execution should allocate no counter
    /// state.
    pub fn run_mir_entry_profiled(
        &mut self,
        module_id: ModuleId,
        entry: LocalFunctionId,
        arguments: Vec<Value>,
    ) -> Result<(Value, MirExecutionProfile), RuntimeError> {
        self.run_mir_entry_profiled_with_limits(
            module_id,
            entry,
            arguments,
            ReferenceInterpreterLimits::default(),
        )
    }

    /// Profiled MIR interpretation with explicit backend-independent execution limits.
    pub fn run_mir_entry_profiled_with_limits(
        &mut self,
        module_id: ModuleId,
        entry: LocalFunctionId,
        arguments: Vec<Value>,
        limits: ReferenceInterpreterLimits,
    ) -> Result<(Value, MirExecutionProfile), RuntimeError> {
        if let Err(error) = self.prepare_execution_target(ExecutionTarget::Mir, module_id) {
            for argument in arguments {
                argument.discard_storage();
            }
            return Err(RuntimeError::Backend(
                error.format_with(&self.source_table).to_string(),
            ));
        }
        let mut interpreter = Interpreter::with_profile(module_id, self, limits);
        let value = interpreter.run_entry(module_id, entry, arguments)?;
        let profile = interpreter
            .take_profile()
            .expect("a profiled MIR interpreter must carry a profile");
        Ok((value, profile))
    }

    /// Profile physical execution with the selected post-expansion optimization setting.
    pub fn run_physical_mir_entry_profiled(
        &mut self,
        module_id: ModuleId,
        entry: LocalFunctionId,
        mut arguments: Vec<Value>,
    ) -> Result<(Value, MirExecutionProfile), RuntimeError> {
        let mut profile = MirExecutionProfile::default();
        let result = self
            .prepare_physical_program(module_id)
            .and_then(|program| {
                physical_interpreter::run_entry_with_profile(
                    &program,
                    FunctionId::new(module_id, entry),
                    &mut arguments,
                    ReferenceInterpreterLimits::default(),
                    self,
                    Some(&mut profile),
                )
            });
        for argument in arguments {
            argument.discard_storage();
        }
        result.map(|value| (value, profile))
    }

    /// Static operations, including Invoke operations but not terminators, over the selected
    /// physical dependency closure. Includes uncalled bodies and helpers.
    pub fn physical_mir_operation_count(&self, module_id: ModuleId) -> Result<usize, RuntimeError> {
        let program = self.prepare_physical_program(module_id)?;
        Ok(program
            .modules()
            .iter()
            .map(|module| {
                (0..module.entry_count())
                    .filter_map(|index| module.get(LocalFunctionId::from_index(index)))
                    .map(|body| {
                        body.operation_count()
                            + body
                                .blocks()
                                .filter(|&block| {
                                    matches!(
                                        body.block(block).terminator().kind,
                                        TerminatorKind::Invoke { .. }
                                    )
                                })
                                .count()
                    })
                    .sum::<usize>()
            })
            .sum())
    }

    /// Ensure that `module_id` and its dependencies have the semantic artifacts needed by `target`.
    /// Physical targets always prepare optimized MIR; fallible physical lowering and resolution
    /// happen on inspection or execution. Compiler limits exposed by specialization are reported
    /// here. Existing artifacts for the same revision are reused.
    pub fn prepare_execution_target(
        &mut self,
        target: ExecutionTarget,
        module_id: ModuleId,
    ) -> Result<(), CompilationError> {
        if target == ExecutionTarget::Hir {
            return Ok(());
        }
        // Physical lowering is fallible and is performed by prepare_physical_program. This
        // preparation API ensures its optimized semantic input.
        if target == ExecutionTarget::PhysicalMir {
            ensure_optimized_mir_artifacts(&*self, module_id)
                .map_err(|error| compilation_error!(CompilerLimitExceeded(error)))?;
            return Ok(());
        }
        match self.mir_optimization {
            MirOptimization::Disabled => ensure_mir_artifacts(&self.modules, module_id),
            // Driven from the session rather than from `Modules`: the optimization passes
            // const-evaluate through the interpreter, which needs the whole session. Artifact
            // installation goes through `OnceCell`, so a shared borrow suffices.
            MirOptimization::Enabled => ensure_optimized_mir_artifacts(&*self, module_id)
                .map_err(|error| compilation_error!(CompilerLimitExceeded(error)))?,
        }
        Ok(())
    }

    /// The MIR bodies of `module_id` at an explicitly chosen stage.
    ///
    /// Const-evaluation pins the stage rather than following the session, because it runs *while*
    /// the optimized stage is being built.
    pub(crate) fn mir_artifacts_for(
        &self,
        module_id: ModuleId,
        optimization: MirOptimization,
    ) -> Option<&MirArtifacts> {
        self.expect_module_entry(module_id).mir(optimization)
    }

    /// The function whose HIR record describes `id`, following a specialization to its original.
    ///
    /// A specialization has no entry in the module's HIR function table — nothing in the source
    /// declared it — so everything outside its MIR body comes from the function it was specialized
    /// from: whether it is script or native, its return convention, its parameter passing, its
    /// name. This one indirection is the whole price of storing specializations past the end of the
    /// table. It stays answerable because a specialization keeps its original's *visible* signature:
    /// only the hidden evidence parameters are dropped, and no HIR record describes those.
    ///
    /// Takes the stage because a `FunctionId` past the HIR count only means anything in the
    /// optimized one; in the raw stage it is simply out of range.
    pub(crate) fn hir_identity_of(&self, id: FunctionId, stage: MirOptimization) -> FunctionId {
        self.mir_artifacts_for(id.module, stage)
            .and_then(|artifacts| artifacts.specialization(id.function))
            .map_or(id, |specialization| specialization.original)
    }

    /// What optimizing `module_id` achieved, and what it declined to do.
    ///
    /// Opt-in and almost entirely derived from the artifact stages. Passes retain only aggregate
    /// counts for rewrites whose deleted operations cannot be reconstructed from final MIR. Asking
    /// otherwise costs one analysis pass over the module's optimized bodies, plus preparing both
    /// artifact stages if they are not built yet.
    ///
    /// This is what lets a user check whether making a hot path concrete had the intended effect,
    /// and what tells us which refusal dominates — the number that sizes inlining against
    /// specialization. It is never a diagnostic: an unfolded call is ordinary.
    pub fn optimization_report(&mut self, module_id: ModuleId) -> OptimizationReport {
        ensure_mir_artifacts(&self.modules, module_id);
        ensure_optimized_mir_artifacts(&*self, module_id).expect("MIR preparation failed");
        let raw = self
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .expect("raw MIR must be prepared");
        let optimized = self
            .mir_artifacts_for(module_id, MirOptimization::Enabled)
            .expect("optimized MIR must be prepared");
        let module = self.expect_fresh_module(module_id);
        let env = ModuleEnv::new(module, self.raw_modules());
        report::build(self, module_id, raw, optimized, env)
    }

    /// Returns the entry for module_id, or panic if not found.
    pub(crate) fn expect_module_entry(&self, module_id: ModuleId) -> &ModuleEntry {
        self.raw_modules()
            .get(module_id)
            .unwrap_or_else(|| panic!("Module {module_id} not found"))
    }

    /// Returns a fresh module for module_id, or panic if none is available.
    pub fn expect_fresh_module(&self, module_id: ModuleId) -> &Module {
        let entry = self.expect_module_entry(module_id);
        if entry.stale {
            panic!("Module {module_id} is stale due to failed compilation, cannot access it");
        }
        entry.module().unwrap()
    }

    /// Compute the concrete value layout of `ty` in the environment of `module_id`.
    pub(crate) fn value_layout(
        &self,
        module_id: ModuleId,
        ty: Type,
        span: Location,
    ) -> Result<ResolvedValueLayout, InternalCompilationError> {
        let module = self.expect_fresh_module(module_id);
        let env = ModuleEnv::new(module, &self.modules);
        value_layout_for_type(ty, span, &env)
    }

    /// Returned the last good compiled module for module_id, or panic if none exists.
    pub fn expect_compiled_module(&self, module_id: ModuleId) -> &Module {
        let entry = self.expect_module_entry(module_id);
        entry
            .module()
            .unwrap_or_else(|| panic!("Module {module_id} does not have a compiled version"))
    }

    /// Run a function from a module, given its path and name, through a user-provided runner.
    pub fn run_fn<R>(
        &self,
        module_id: ModuleId,
        name: &str,
        runner: impl FnOnce(&ModuleFunction, &Module, ModuleRegistry<'_>) -> Result<R, String>,
    ) -> Result<R, String> {
        let entry = self
            .raw_modules()
            .get(module_id)
            .ok_or_else(|| format!("Module {module_id} not found"))?;
        if entry.stale {
            return Err(format!(
                "Module {module_id} is stale due to failed compilation, cannot run function {name}"
            ));
        }
        let module = entry.module().unwrap();
        match module.lookup_function(name, &self.modules) {
            Ok(Some(func)) => runner(func, module, self.modules()),
            Ok(None) => Err(format!("Function {name} not found in module {module_id}")),
            Err(e) => Err(format!("Lookup error for function {name}: {e:?}")),
        }
    }

    /// Run a named function through a runner that also receives its resolved function identity.
    pub fn run_fn_resolved<R>(
        &self,
        module_id: ModuleId,
        name: &str,
        runner: impl FnOnce(
            FunctionId,
            &ModuleFunction,
            &Module,
            ModuleRegistry<'_>,
        ) -> Result<R, String>,
    ) -> Result<R, String> {
        let entry = self
            .raw_modules()
            .get(module_id)
            .ok_or_else(|| format!("Module {module_id} not found"))?;
        if entry.stale {
            return Err(format!(
                "Module {module_id} is stale due to failed compilation, cannot run function {name}"
            ));
        }
        let module = entry.module().unwrap();
        match module.lookup_function_id(name, &self.modules) {
            Ok(Some((function, data))) => runner(function, data, module, self.modules()),
            Ok(None) => Err(format!("Function {name} not found in module {module_id}")),
            Err(e) => Err(format!("Lookup error for function {name}: {e:?}")),
        }
    }

    fn add_or_reuse_module_source(
        &mut self,
        current: Option<&ModuleSrcInfo>,
        source_name: Option<&str>,
        source: &str,
    ) -> (SourceId, SourceVersion) {
        if let Some(src_info) = current
            && self
                .source_table
                .get_source_text(src_info.source_id)
                .is_some_and(|old_source| old_source == source)
        {
            return (src_info.source_id, src_info.source_version);
        }

        let source_version = current.map_or(SourceVersion::from_index(0), |src_info| {
            SourceVersion::from_index(src_info.source_version.as_index() + 1)
        });
        let source_name = current
            .and_then(|src_info| self.source_table.get_source_name(src_info.source_id))
            .map_or_else(
                || source_name.unwrap_or("<source>").to_string(),
                ToString::to_string,
            );
        let source_id = self
            .source_table
            .add_source(source_name, source.to_string());
        (source_id, source_version)
    }
}

impl Default for CompilerSession {
    fn default() -> Self {
        CompilerSession::new()
    }
}

#[cfg(test)]
mod tests {
    use std::ptr;

    use super::*;
    use crate::{
        hir::native_functions::NativeOptionalFnN,
        module::{function::CallableOrigin, tests::optional_without_native_entry_fixture},
        std::{math::int_type, option::native_optional_payload_contract_with},
        types::{
            effects::no_effects,
            r#type::{TypeDef, TypeDefShapeDocs, TypeVar, variant_type},
            type_scheme::TypeScheme,
        },
    };

    #[test]
    fn native_interfaces_record_the_owners_of_exposed_types() {
        use crate::hir::native_functions::tests::native_member_fixture;

        let mut session = CompilerSession::new();
        let owner = session.modules().next_id();
        let std = session.expect_fresh_module(STD_MODULE_ID);
        let value = std.get_trait_id_str("Value").unwrap();
        let module = native_member_fixture(owner, std.trait_def(value), value);
        let make = module.get_function("make".into()).unwrap().clone();
        session.register_module(Path::single_str("owner"), module);

        let bridge = session.modules().next_id();
        let mut module = Module::new(bridge, Path::single_str("bridge"));
        module.add_function("make".into(), make);
        session.register_module(Path::single_str("bridge"), module);
        assert!(
            session
                .expect_fresh_module(bridge)
                .deps()
                .any(|id| id == owner)
        );
        session
            .compile(
                "pub fn display() -> string { to_string(bridge::make()) }",
                "consumer",
                Path::single_str("consumer"),
            )
            .unwrap();
    }

    #[test]
    fn native_registration_derives_impl_visibility_from_declarations() {
        use crate::{
            hir::function::Function,
            module::{BlanketTraitImplSubKey, Visibility},
            types::r#trait::Trait,
        };

        let mut session = CompilerSession::new();
        let path = Path::single_str("native_privacy");
        let id = session.modules().next_id();
        let mut module = Module::new(id, path.clone());
        for (name, visibility) in [
            ("Private", Visibility::Module),
            ("Public", Visibility::Public),
        ] {
            let tr = module.add_trait_with_visibility(
                Trait::new_with_self_input_type(name, "", [], []),
                visibility,
            );
            let tr = module::TraitId::new(id, tr);
            module.add_concrete_impl_no_locals(tr, [int_type()], [], [], Vec::<Function>::new());
            module.add_blanket_impl_no_locals(
                tr,
                BlanketTraitImplSubKey::new(
                    vec![Type::tuple([Type::variable_id(0)])],
                    1,
                    0,
                    vec![],
                ),
                [],
                [],
                Vec::<Function>::new(),
            );
        }
        // A host-defined nominal type follows the same owning-input rule as a source type.
        let definition = TypeDef {
            name: "Hidden".into(),
            doc: None,
            generic_params: vec![],
            generic_effect_params: vec![],
            shape: TypeScheme::new_infer_quantifiers(Type::unit()),
            shape_docs: TypeDefShapeDocs::Struct(crate::types::r#type::TypeDefProductDocs::Tuple(
                vec![],
            )),
            span: Location::new_synthesized(),
            attributes: vec![],
            default_variant: None,
            has_custom_value_impl: false,
            representation: Default::default(),
        };
        let hidden =
            module.add_type_def_with_visibility(definition.name, definition, Visibility::Module);
        let tr = module.get_trait_id_str("Public").unwrap();
        module.add_concrete_impl_no_locals(
            tr,
            [Type::named(hidden, vec![])],
            [],
            [],
            Vec::<Function>::new(),
        );
        session.register_module(path, module);
        let module = session.expect_fresh_module(id);
        for (key, &imp) in module.impls.concrete() {
            let expected =
                module.trait_def(key.trait_id).name == "Public" && key.input_tys == [int_type()];
            assert_eq!(module.impls.get_impl_by_local_id(imp).public, expected);
        }
        for (&trait_id, impls) in module.impls.blanket() {
            for &imp in impls.values() {
                assert_eq!(
                    module.impls.get_impl_by_local_id(imp).public,
                    module.trait_def(trait_id).name == "Public"
                );
            }
        }
    }

    #[test]
    fn physical_preparation_reuses_revisions_and_rejects_stale_dependencies() {
        let mut session = CompilerSession::new();
        let dep_path = Path::single_str("physical_dep");
        let dep = session
            .compile(
                "pub fn second(pair: (int, bool)) -> bool { pair.1 }",
                "physical_dep",
                dep_path.clone(),
            )
            .unwrap()
            .module_id;
        let user_path = Path::single_str("physical_user");
        let user_source = "physical_dep::second((42, true))";
        let user = session
            .compile(user_source, "physical_user", user_path.clone())
            .unwrap();
        session.set_mir_optimization(MirOptimization::Disabled);
        let first = session.prepare_physical_program(user.module_id).unwrap();
        let second = session.prepare_physical_program(user.module_id).unwrap();
        for artifact in first.modules() {
            assert!(ptr::eq(
                *artifact,
                second.module(artifact.module()).unwrap()
            ));
        }
        assert!(first.module(dep).is_some());
        assert!(first.module(STD_MODULE_ID).is_some());
        assert_eq!(session.mir_optimization, MirOptimization::Disabled);
        // Keep the old revisions alive only for the cache identity comparison after editing.
        // Resolved programs themselves borrow the session and cannot span a mutable edit.
        let previous_revisions = [dep, user.module_id, STD_MODULE_ID].map(|id| {
            (
                id,
                Rc::clone(session.expect_module_entry(id).revision.as_ref().unwrap()),
            )
        });
        let value = session
            .run_entry(
                ExecutionTarget::PhysicalMir,
                user.module_id,
                user.expr.unwrap(),
                vec![],
            )
            .unwrap();
        assert_eq!(value.as_primitive_ty::<bool>(), Some(&true));
        value.discard_storage();

        session
            .compile(
                "pub fn second(pair: (int, bool)) -> bool { false }",
                "physical_dep",
                dep_path,
            )
            .unwrap();
        // Successful dependency edits automatically rebuild affected source modules.
        let third = session.prepare_physical_program(user.module_id).unwrap();
        for (id, previous) in previous_revisions {
            assert_eq!(
                ptr::eq(
                    previous
                        .artifacts
                        .physical_mir(MirOptimization::Enabled)
                        .unwrap(),
                    third.module(id).unwrap()
                ),
                id == STD_MODULE_ID,
            );
        }
        assert!(
            session
                .compile("fn broken() -> bool { 1 }", "physical_user", user_path)
                .is_err()
        );
        assert!(matches!(
            session.prepare_physical_program(user.module_id),
            Err(RuntimeError::Backend(_))
        ));
    }

    #[test]
    fn ordinary_assignment_does_not_materialize_a_never_typed_local() {
        let mut session = CompilerSession::new();
        let path = Path::single_str("uninhabited");
        let mut module = Module::new(session.modules().next_id(), path.clone());
        // An explicit alias reaches a never-typed place without an earlier diverging statement
        // causing block inference to skip the assignment altogether.
        module.add_type_alias_str_with_doc("Bottom", Type::never(), "");
        session.register_module(path, module);
        for (name, destination) in [("local", "y"), ("indexed", "values[0]")] {
            let compiled = session
                .compile(
                    &format!(
                        "fn f(x: uninhabited::Bottom, y: &mut int, values: &mut [int]) {{
                            {destination} = x
                        }}"
                    ),
                    name,
                    Path::single_str(name),
                )
                .expect("a never-typed RHS must not require Value<never>");
            let module = session.expect_fresh_module(compiled.module_id);
            let function = module
                .get_function_by_id(module.get_local_function_id(ustr("f")).unwrap())
                .unwrap();
            assert!(
                function.definition.ty_scheme.constraints.is_empty(),
                "unexpected assignment constraints: {:?}",
                function.definition.ty_scheme.constraints
            );
        }
    }

    fn session_with_named_option() -> (CompilerSession, module::TypeDefId) {
        let mut session = CompilerSession::new();
        let module_id = session.modules().next_id();
        let path = Path::single_str("named_option_owner");
        let mut module = Module::new(module_id, path.clone());
        let name = ustr("NamedOption");
        let generic = Type::variable_id(0);
        let definition = TypeDef {
            name,
            doc: None,
            generic_params: vec![(ustr("T"), Location::new_synthesized())],
            generic_effect_params: Vec::new(),
            shape: TypeScheme {
                ty_quantifiers: vec![TypeVar::new(0)],
                eff_quantifiers: FxHashSet::default(),
                ty: variant_type([("None", Type::unit()), ("Some", Type::tuple([generic]))]),
                constraints: Vec::new(),
            },
            shape_docs: TypeDefShapeDocs::Enum(Vec::new()),
            span: Location::new_synthesized(),
            attributes: Vec::new(),
            default_variant: None,
            has_custom_value_impl: false,
            representation: Default::default(),
        };
        let definition = module.add_type_def(name, definition);
        assert_eq!(session.register_module(path, module), module_id);
        (session, definition)
    }

    #[test]
    fn every_published_std_callable_has_snapshot_provenance() {
        let session = CompilerSession::new();
        for (index, function) in session.std_module().functions.iter_enumerated() {
            match function.origin {
                CallableOrigin::Script
                | CallableOrigin::StructuralFieldAddressor { .. }
                | CallableOrigin::BufferPrimitive(_) => {}
                CallableOrigin::Native {
                    canonical_name: Some(_),
                } => {}
                CallableOrigin::Native {
                    canonical_name: None,
                } => panic!("std function {index:?} has no canonical native name"),
                CallableOrigin::Transient => {
                    panic!("std function {index:?} retained a transient body")
                }
            }
        }
    }

    #[test]
    fn every_std_native_option_repr_has_the_lower_optional_entry() {
        let session = CompilerSession::new();
        let module = session.std_module();
        let env = ModuleEnv::new(module, session.raw_modules());
        for function in &module.functions {
            if !matches!(function.origin, CallableOrigin::Native { .. }) {
                continue;
            }
            let result = native_optional_payload_contract_with(
                function.definition.ty_scheme.ty.ret,
                function.code.native_optional_payload_type(),
                |named| {
                    env.try_type_def(named.def).map(|definition| {
                        definition
                            .instantiated_shape_with_effects(&named.params, &named.effect_params)
                    })
                },
            );
            assert!(
                result.is_ok(),
                "native optional-result registration diverged for {:?}: {result:?}",
                function.origin
            );
        }
    }

    #[test]
    fn registration_accepts_a_native_option_with_a_cross_module_named_repr() {
        let (mut session, option) = session_with_named_option();
        let module_id = session.modules().next_id();
        let path = Path::single_str("named_option_consumer");
        let mut module = Module::new(module_id, path.clone());
        module.add_function(
            ustr("some_int"),
            NativeOptionalFnN::from_rust(Some::<isize>, Type::named(option, [int_type()]))
                .description(["value"], "test", no_effects()),
        );

        assert_eq!(session.register_module(path, module), module_id);
    }

    #[test]
    #[should_panic(expected = "Option-shaped result representation")]
    fn registration_rejects_a_boxed_cross_module_named_option() {
        let (mut session, option) = session_with_named_option();
        let module_id = session.modules().next_id();
        let path = Path::single_str("boxed_named_option_consumer");
        let mut module = Module::new(module_id, path.clone());
        module.add_function(
            ustr("boxed_option"),
            optional_without_native_entry_fixture(Type::named(option, [int_type()])),
        );
        // The session can look up the return type in its defining module and reject
        // this function's missing optional-result ABI adapter before adding the module.
        session.register_module(path, module);
    }

    #[test]
    fn variant_tags_are_compact_bidirectional_and_session_local() {
        let first = CompilerSession::new();
        let second = CompilerSession::new();
        let some = ustr("Some");
        let none = ustr("None");

        assert_eq!(first.variant_tag_id(some), 0);
        assert_eq!(first.variant_tag_id(none), 1);
        assert_eq!(first.variant_tag_id(some), 0);
        assert_eq!(first.variant_tag_name(0), Some(some));
        assert_eq!(first.variant_tag_name(1), Some(none));
        assert_eq!(second.variant_tag_id(none), 0);
        assert_eq!(second.variant_tag_name(1), None);
    }

    #[test]
    fn cached_initial_state_shares_std_and_isolates_session_state() {
        let mut first = CompilerSession::new();
        let second = CompilerSession::new();

        assert!(ptr::eq(first.std_module(), second.std_module()));
        assert!(Rc::ptr_eq(
            first
                .modules
                .get(STD_MODULE_ID)
                .unwrap()
                .revision
                .as_ref()
                .unwrap(),
            second
                .modules
                .get(STD_MODULE_ID)
                .unwrap()
                .revision
                .as_ref()
                .unwrap()
        ));
        assert_eq!(first.empty_std_user, ModuleId::new(1));
        assert_eq!(first.scratch_module, ModuleId::new(2));
        assert_eq!(first.modules.next_id(), FIRST_USER_MODULE_ID);
        assert_eq!(second.modules.next_id(), FIRST_USER_MODULE_ID);

        let path = Path::single_str("first_session_only");
        first
            .compile(
                "fn marker() -> int { 1 }",
                "<first_session_only>",
                path.clone(),
            )
            .unwrap();

        assert!(first.modules.get_id_by_name(&path).is_some());
        assert!(second.modules.get_id_by_name(&path).is_none());
        assert!(first.source_table.len() > second.source_table.len());

        first.reset();
        assert_eq!(first.modules.next_id(), FIRST_USER_MODULE_ID);
        assert_eq!(first.source_table.len(), first.initial_source_table_size);
    }

    #[test]
    fn std_mir_artifacts_are_shared_between_existing_and_future_sessions() {
        let mut first = CompilerSession::new();
        let second = CompilerSession::new();

        first
            .prepare_execution_target(ExecutionTarget::Mir, STD_MODULE_ID)
            .expect("MIR preparation failed");
        let third = CompilerSession::new();

        let first_mir = first.modules.get(STD_MODULE_ID).unwrap().raw_mir().unwrap();
        let second_mir = second
            .modules
            .get(STD_MODULE_ID)
            .unwrap()
            .raw_mir()
            .unwrap();
        let third_mir = third.modules.get(STD_MODULE_ID).unwrap().raw_mir().unwrap();
        assert!(ptr::eq(first_mir, second_mir));
        assert!(ptr::eq(first_mir, third_mir));
    }

    fn module_snapshot(
        session: &CompilerSession,
        module_id: ModuleId,
    ) -> (
        usize,
        Vec<usize>,
        Option<SourceVersion>,
        CompilationRevision,
    ) {
        let entry = session.modules.get(module_id).unwrap();
        let module = entry.module().unwrap();
        let mut deps = module.deps().map(ModuleId::as_index).collect::<Vec<_>>();
        deps.sort_unstable();
        (
            module.function_count(),
            deps,
            entry.src_info.as_ref().map(|info| info.source_version),
            entry.compilation_revision,
        )
    }

    #[test]
    fn repeated_rendering_restores_scratch_and_preserves_target_metadata() {
        let mut session = CompilerSession::new();
        let target = session
            .compile(
                "fn marker() -> int { 1 }",
                "<scratch_invariant_target>",
                Path::single_str("scratch_invariant_target"),
            )
            .unwrap()
            .module_id;
        let source_table_len = session.source_table.len();
        let scratch_before = module_snapshot(&session, session.scratch_module);
        let target_before = module_snapshot(&session, target);

        for value in [41isize, 42] {
            assert_eq!(
                session.value_to_string(target, Value::native(value), Type::primitive::<isize>()),
                Ok(value.to_string())
            );
            assert_eq!(session.source_table.len(), source_table_len);
            assert_eq!(
                module_snapshot(&session, session.scratch_module),
                scratch_before
            );
            assert_eq!(module_snapshot(&session, target), target_before);
        }

        assert!(
            session
                .eval_expr_using_module("<scratch_parse_error>", "(", target, vec![], None)
                .is_err()
        );
        assert_eq!(session.source_table.len(), source_table_len);
        assert_eq!(
            module_snapshot(&session, session.scratch_module),
            scratch_before
        );
        assert_eq!(module_snapshot(&session, target), target_before);

        assert!(
            session
                .eval_expr_using_module(
                    "<scratch_compilation_error>",
                    "1 + true",
                    target,
                    vec![],
                    None,
                )
                .is_err()
        );
        assert_eq!(session.source_table.len(), source_table_len);
        assert_eq!(
            module_snapshot(&session, session.scratch_module),
            scratch_before
        );
        assert_eq!(module_snapshot(&session, target), target_before);

        let runtime_error = session
            .eval_expr_using_module(
                "<scratch_runtime_error>",
                "loop {}",
                target,
                vec![],
                Some(0),
            )
            .unwrap_err();
        assert!(runtime_error.contains("Execution fuel exhausted"));
        assert_eq!(session.source_table.len(), source_table_len);
        assert_eq!(
            module_snapshot(&session, session.scratch_module),
            scratch_before
        );
        assert_eq!(module_snapshot(&session, target), target_before);
    }
}
