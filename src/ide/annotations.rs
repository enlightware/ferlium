// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::sync::LazyLock;

use crate::{FxHashMap, FxHashSet, Location};

use heck::ToSnakeCase;

use crate::{
    CompilationOutput, CompilerSession, SourceId, ast,
    format::{FormatWith, format_generic_param_list},
    hir::{ENode, ENodeArena, ENodeId, NodeKind},
    module::{
        ELocalDecl as LocalDecl, Module, ModuleEnv, SubscriptMemberKind, WrittenWhereClause, id::Id,
    },
    types::{
        effects::EffectVar,
        r#type::{
            FnType, SubscriptArgType, Type, TypeDisplayEnv, TypeVar,
            display_effect_binding_value_with_env,
        },
        type_scheme::TypeScheme,
        type_scheme_display::{TypeSchemeConstraintRenderMode, tells_more_than},
    },
};
use ustr::Ustr;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

/// An annotation to display at an absolute source position.
///
/// `pos` uses the [`PositionEncoding`](super::PositionEncoding) configured on the IDE compiler.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
pub struct AnnotationData {
    pub pos: usize,
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(getter_with_clone))]
    pub hint: String,
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl AnnotationData {
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(constructor))]
    pub fn new(pos: usize, hint: String) -> Self {
        Self { pos, hint }
    }
}

/// Type and other annotations for display in a IDE, for a given source file.
/// Returns a vector of positions in byte offsets and annotations.
pub(super) fn display_annotations(
    module_and_expr: &CompilationOutput,
    source_id: SourceId,
    src: &str,
    session: &CompilerSession,
    constraint_mode: TypeSchemeConstraintRenderMode,
) -> Vec<(usize, String)> {
    let entry = session.expect_module_entry(module_and_expr.module_id);
    let module = match entry.module() {
        None => return vec![],
        Some(module) => module,
    };
    let env = ModuleEnv::new(module, session.raw_modules());
    let mut annotations = vec![];

    let members = subscript_member_functions(module);

    // Function and expression bodies.
    let mut bodies = Vec::new();
    for (index, function) in module.iter_functions().enumerate() {
        let spans = match &function.spans {
            Some(spans) => spans,
            None => continue,
        };
        if spans.span.source_id != source_id {
            continue;
        }
        if let Some(script_fn) = function.code.as_script() {
            let ty_var_names = function
                .definition
                .ty_scheme
                .display_ty_var_names_with_source_params(&function.definition.generic_params);
            let eff_var_names = function
                .definition
                .ty_scheme
                .display_eff_var_names_with_source_params(
                    &function.definition.generic_effect_params,
                );
            let hidden_effect_vars =
                light_hidden_effect_vars(&function.definition.ty_scheme, constraint_mode);
            let type_env = annotation_type_display_env(
                &function.definition.ty_scheme,
                &env,
                &ty_var_names,
                &eff_var_names,
                constraint_mode,
                &hidden_effect_vars,
            );
            let mut hints = Vec::new();
            variable_type_annotations(
                &module.hir_arena,
                script_fn.entry_node_id,
                &mut hints,
                &function.locals,
                &type_env,
            );
            bodies.push(FunctionHints {
                source: spans.span,
                member: members.get(&index).map(|(kind, _)| *kind),
                hints,
                ret_end: spans.span.end_usize(),
                after_ret: [None, None],
                constraints: None,
                written_constraints: None,
            });
        }
    }
    merge_hints(bodies, src, &mut annotations);
    if let Some(expr) = &module_and_expr.expr {
        let function = module.get_function_by_id(*expr).unwrap();
        let script = function.code.as_script().unwrap();
        let root_span = module.hir_arena[script.entry_node_id].span;
        if root_span.source_id == source_id {
            variable_type_annotations(
                &module.hir_arena,
                script.entry_node_id,
                &mut annotations,
                &function.locals,
                &env,
            );
        }
    }

    // Trait default signatures are already declared in the trait. Their bodies still
    // receive local annotations above, but their hidden function contract is not source syntax.
    let default_functions = module
        .trait_iter()
        .flat_map(|(_, trait_def)| {
            trait_def
                .default_methods
                .iter()
                .flatten()
                .map(|default| default.function.function.as_index())
        })
        .collect::<FxHashSet<_>>();
    // Function signatures.
    let mut signatures = Vec::new();
    for (index, function) in module.iter_functions().enumerate() {
        if default_functions.contains(&index) {
            continue;
        }
        let spans = match &function.spans {
            Some(spans) => spans,
            None => continue,
        };
        if spans.span.source_id != source_id {
            continue;
        }
        let mut hints = Vec::new();
        let member = members.get(&index);
        let ty_scheme = &function.definition.ty_scheme;
        let ty_var_names =
            ty_scheme.display_ty_var_names_with_source_params(&function.definition.generic_params);
        let eff_var_names = ty_scheme
            .display_eff_var_names_with_source_params(&function.definition.generic_effect_params);
        let hidden_effect_vars = light_hidden_effect_vars(ty_scheme, constraint_mode);
        let type_env = annotation_type_display_env(
            ty_scheme,
            &env,
            &ty_var_names,
            &eff_var_names,
            constraint_mode,
            &hidden_effect_vars,
        );
        if !function.definition.ty_scheme.is_just_type() {
            let source_type_param_count = function.definition.generic_params.len();
            let source_effect_param_count = function.definition.generic_effect_params.len();
            let inserted_type_quantifiers = ty_scheme
                .display_ty_quantifiers_with_source_params(&function.definition.generic_params)
                .into_iter()
                .filter(|ty_var| ty_var.name() as usize >= source_type_param_count)
                .map(|ty_var| {
                    ty_var_names
                        .get(&ty_var)
                        .map_or_else(|| format!("{ty_var}"), ToString::to_string)
                })
                .collect::<Vec<_>>();
            let inserted_effect_quantifiers = ty_scheme
                .display_eff_quantifiers_with_source_params(
                    &function.definition.generic_effect_params,
                )
                .into_iter()
                .filter(|eff_var| eff_var.name() as usize >= source_effect_param_count)
                .filter(|eff_var| !type_env.hides_effect_var(*eff_var))
                .map(|eff_var| {
                    eff_var_names
                        .get(&eff_var)
                        .map_or_else(|| format!("{eff_var}"), ToString::to_string)
                })
                .collect::<Vec<_>>();
            add_generic_quantifier_annotations(
                &mut hints,
                src,
                spans.name,
                &function.definition.generic_params,
                &function.definition.generic_effect_params,
                &inserted_type_quantifiers,
                &inserted_effect_quantifiers,
            );
        }
        for (arg_index, ((name_span, ty_span), arg_ty)) in spans
            .args
            .iter()
            .zip(&function.definition.ty_scheme.ty.args)
            .enumerate()
        {
            if let Some((ty_span, ty_constant)) = ty_span {
                if !ty_constant {
                    let source = src[ty_span.as_range()].trim();
                    let mut rendered = arg_ty.format_with(&type_env).to_string();
                    // An argument that the members take according to the access is written so,
                    // unless it is `self`, whatever the function of one member takes.
                    if member.is_some_and(|(_, args)| args[arg_index].is_access()) {
                        if !source.starts_with('&') {
                            continue;
                        }
                        rendered = format!("&access {}", arg_ty.ty.format_with(&type_env));
                    }
                    if source != rendered {
                        hints.push((ty_span.end_usize(), format!(" ⇨ {rendered}")));
                    }
                }
            } else {
                hints.push((
                    name_span.end_usize(),
                    format!(": {}", arg_ty.format_with(&type_env)),
                ));
            }
        }
        let displayed_effect_set =
            type_env.displayed_effects(&function.definition.ty_scheme.ty.effects);
        let displayed_effects =
            display_effect_binding_value_with_env(&displayed_effect_set, &type_env);
        let ret_ty = function.definition.ty_scheme.ty.ret;
        let rendered_ret = ret_ty.format_with(&type_env).to_string();
        let ret = match spans.ret_ty {
            Some((_, true)) => None,
            Some((ret_span, false)) => (src[ret_span.as_range()].trim() != rendered_ret)
                .then(|| format!("⇨ {rendered_ret}")),
            None => Some(format!("-> {rendered_ret}")),
        };
        let effects = (!displayed_effect_set.is_empty()).then(|| format!("! {displayed_effects}"));
        // Written constraints are not repeated: the inferred ones follow them only where they tell
        // more, as an inferred type follows a written one. A hole asks for them.
        let written = spans.where_clause.as_ref();
        let tells_more = |written: &WrittenWhereClause| {
            written.has_hole
                || tells_more_than(
                    &ty_scheme.constraints,
                    &written.requirements,
                    &env,
                    constraint_mode,
                )
        };
        let constraints = (!ty_scheme.is_just_type_and_effects() && written.is_none_or(tells_more))
            .then(|| {
                ty_scheme
                    .display_constraints_with_mode(&type_env, constraint_mode)
                    .to_string()
            })
            .filter(|constraints| !constraints.is_empty());
        signatures.push(FunctionHints {
            source: spans.args_span,
            member: member.map(|(kind, _)| *kind),
            hints,
            ret_end: spans
                .ret_ty
                .map_or(spans.args_span, |(ret_span, _)| ret_span)
                .end_usize(),
            after_ret: [ret, effects],
            constraints,
            written_constraints: written.map(|written| written.span),
        });
    }
    merge_hints(signatures, src, &mut annotations);

    // Return type of the expression, if any.
    if let Some(expr) = &module_and_expr.expr {
        let function = module.get_function_by_id(*expr).unwrap();
        let script = function.code.as_script().unwrap();
        let root_span = module.hir_arena[script.entry_node_id].span;
        annotations.push((
            root_span.end_usize(),
            format!(
                ": {}",
                function.definition.ty_scheme.ty.ret.format_with(&env)
            ),
        ));
    }
    // FIXME: this need better behaviour to be useful.
    // For each end of line, we also show the type of the expression.
    // let newline_indices = newline_indices_of_non_empty_lines(src);
    // let mut i = 0;
    // for function in self.module.functions.values() {
    //     function.code.borrow_mut().apply_if_script(&mut |node| {
    //         while i < newline_indices.len() && newline_indices[i] <= node.span.end() {
    //             let pos = newline_indices[i];
    //             if let Some(ty) = crate::hir::type_at(arena, node, pos - 1) {
    //                 annotations.push((pos, format!(" {}", ty.format_with(&env))));
    //             }
    //             i += 1;
    //         }
    //     });
    // }
    // if let Some(expr) = &self.expr {
    //     while i < newline_indices.len() {
    //         let pos = newline_indices[i];
    //         if let Some(ty) = crate::hir::type_at(arena, expr.expr, pos - 1) {
    //             annotations.push((pos, format!(" {}", ty.format_with(&env))));
    //         }
    //         i += 1;
    //     }
    // }

    annotations
}

/// The functions of `module` that are one member of a subscript, by their index: the member, and
/// the arguments of the subscript.
fn subscript_member_functions(
    module: &Module,
) -> FxHashMap<usize, (SubscriptMemberKind, &[SubscriptArgType])> {
    let mut functions = FxHashMap::default();
    for index in 0..module.subscript_count() {
        let subscript = module
            .get_subscript_by_id(Id::from_index(index))
            .expect("a subscript of the module");
        let Some(signature) = subscript.resolved_signature() else {
            continue;
        };
        for (kind, member) in [
            (SubscriptMemberKind::Ref, &subscript.ref_member),
            (SubscriptMemberKind::Mut, &subscript.mut_member),
        ] {
            if let Some(member) = member {
                functions.insert(
                    member.function.as_index(),
                    (kind, signature.args.as_slice()),
                );
            }
        }
    }
    functions
}

/// The hints of a function for the part of it written at `source`.
struct FunctionHints {
    source: Location,
    /// The member of a subscript that the function is.
    member: Option<SubscriptMemberKind>,
    hints: Vec<(usize, String)>,
    /// The end of the return type, or of `source` if none is written.
    ret_end: usize,
    /// What follows the return type: the inferred type, and the effects.
    after_ret: [Option<String>; 2],
    /// The constraints, which follow `source`, or the written ones if they tell more.
    constraints: Option<String>,
    /// Where the constraints are written, if they are.
    written_constraints: Option<Location>,
}

/// Adds to `annotations` the hints of `functions`. Functions made of one source, as the members of
/// a subscript are, give the hints that they share once, and tell the others by their member.
fn merge_hints(functions: Vec<FunctionHints>, src: &str, annotations: &mut Vec<(usize, String)>) {
    let mut groups = Vec::<Vec<FunctionHints>>::new();
    let mut group_of = FxHashMap::default();
    for function in functions {
        let group = *group_of.entry(function.source).or_insert_with(|| {
            groups.push(Vec::new());
            groups.len() - 1
        });
        groups[group].push(function);
    }
    for mut group in groups {
        if let [function] = &mut group[..] {
            annotations.append(&mut function.hints);
        } else {
            merge_group_hints(&group, annotations);
        }
        let mut part = |hint: &dyn Fn(&mut FunctionHints) -> &mut Option<String>| {
            let hints = group.iter_mut().map(|f| hint(f).take().unwrap_or_default());
            let hints = hints.collect();
            merge_member_hints(&group, hints)
        };
        let after_ret = [0, 1].map(|index| part(&|function| &mut function.after_ret[index]));
        let constraints = part(&|function| &mut function.constraints);
        let (ret_end, end) = (group[0].ret_end, group[0].source.end_usize());
        let [ret, effects] = after_ret;
        if let Some(written) = group[0].written_constraints {
            push_hint_after(annotations, src, ret_end, &[ret, effects]);
            if !constraints.is_empty() {
                let inferred = format!("⇨ {constraints}");
                push_hint_after(annotations, src, written.end_usize(), &[inferred]);
            }
        } else if ret_end == end {
            push_hint_after(annotations, src, end, &[ret, effects, constraints]);
        } else {
            push_hint_after(annotations, src, ret_end, &[ret, effects]);
            push_hint_after(annotations, src, end, &[constraints]);
        }
    }
}

/// Adds the hints within the sources of the functions of `group`.
fn merge_group_hints(group: &[FunctionHints], annotations: &mut Vec<(usize, String)>) {
    let mut seen = FxHashSet::default();
    let positions = group.iter().flat_map(|function| &function.hints);
    for pos in positions.map(|hint| hint.0) {
        if !seen.insert(pos) {
            continue;
        }
        let hints = group
            .iter()
            .map(|function| {
                let hints = function.hints.iter().filter(|hint| hint.0 == pos);
                hints.map(|hint| hint.1.as_str()).collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        if hints.iter().all(|other| *other == hints[0]) {
            annotations.extend(hints[0].iter().map(|hint| (pos, hint.to_string())));
        } else {
            let hints = hints.iter().map(|hints| hints.concat()).collect();
            annotations.push((pos, merge_member_hints(group, hints)));
        }
    }
}

/// Adds the `parts` that are not empty as one hint at `pos`, set apart from what is around it.
fn push_hint_after(
    annotations: &mut Vec<(usize, String)>,
    src: &str,
    pos: usize,
    parts: &[String],
) {
    let parts = parts.iter().filter(|part| !part.is_empty());
    let hint = parts.map(String::as_str).collect::<Vec<_>>().join(" ");
    if hint.is_empty() {
        return;
    }
    let start = if src[..pos].ends_with(' ') { "" } else { " " };
    let end = if src[pos..].starts_with(char::is_whitespace) {
        ""
    } else {
        " "
    };
    annotations.push((pos, format!("{start}{hint}{end}")));
}

/// The hints of the functions of `group` at one position as one hint: told by their member where
/// they differ.
fn merge_member_hints(group: &[FunctionHints], hints: Vec<String>) -> String {
    if hints.iter().all(|hint| *hint == hints[0]) {
        return hints.into_iter().next().unwrap_or_default();
    }
    let start = if hints.iter().any(|hint| hint.starts_with([' ', ':'])) {
        " "
    } else {
        ""
    };
    let labelled = group
        .iter()
        .zip(&hints)
        .filter(|(_, hint)| !hint.is_empty())
        .map(|(function, hint)| {
            let hint = hint.trim();
            let space = if hint.starts_with(':') { "" } else { " " };
            match function.member {
                Some(member) => format!("{}{space}{hint}", member.keyword()),
                None => hint.to_string(),
            }
        })
        .collect::<Vec<_>>();
    format!("{start}{}", labelled.join(" "))
}

fn annotation_type_display_env<'a, 'm>(
    ty_scheme: &'a TypeScheme<FnType>,
    env: &'a ModuleEnv<'m>,
    ty_var_names: &'a FxHashMap<TypeVar, Ustr>,
    eff_var_names: &'a FxHashMap<EffectVar, Ustr>,
    constraint_mode: TypeSchemeConstraintRenderMode,
    hidden_effect_vars: &'a FxHashSet<EffectVar>,
) -> TypeDisplayEnv<'a, 'm> {
    let type_env = ty_scheme
        .type_display_env(env, ty_var_names)
        .with_eff_var_names(eff_var_names);
    match constraint_mode {
        TypeSchemeConstraintRenderMode::Full => type_env,
        TypeSchemeConstraintRenderMode::Light => {
            type_env.with_light_effect_display(hidden_effect_vars)
        }
    }
}

fn add_generic_quantifier_annotations(
    annotations: &mut Vec<(usize, String)>,
    src: &str,
    name_span: Location,
    source_type_params: &[ast::UstrSpan],
    source_effect_params: &[ast::UstrSpan],
    inserted_type_quantifiers: &[String],
    inserted_effect_quantifiers: &[String],
) {
    if inserted_type_quantifiers.is_empty() && inserted_effect_quantifiers.is_empty() {
        return;
    }

    if source_type_params.is_empty() && source_effect_params.is_empty() {
        if !name_span.is_synthesized()
            && let Some(generic_params) =
                format_generic_param_list(inserted_type_quantifiers, inserted_effect_quantifiers)
        {
            annotations.push((name_span.end_usize(), generic_params));
        }
        return;
    }

    if source_type_params.is_empty() && !source_effect_params.is_empty() {
        if !inserted_type_quantifiers.is_empty()
            && let Some(bang_pos) = find_effect_generic_bang(src, name_span, source_effect_params)
        {
            annotations.push((
                bang_pos,
                format!("{} ", inserted_type_quantifiers.join(", ")),
            ));
        }
        if !inserted_effect_quantifiers.is_empty()
            && let Some((_, last_source_effect_param_span)) = source_effect_params
                .iter()
                .max_by_key(|(_, span)| span.end_usize())
        {
            annotations.push((
                last_source_effect_param_span.end_usize(),
                format!(", {}", inserted_effect_quantifiers.join(", ")),
            ));
        }
        return;
    }

    if !inserted_effect_quantifiers.is_empty() {
        if let Some((_, last_source_effect_param_span)) = source_effect_params
            .iter()
            .max_by_key(|(_, span)| span.end_usize())
        {
            annotations.push((
                last_source_effect_param_span.end_usize(),
                format!(", {}", inserted_effect_quantifiers.join(", ")),
            ));
        } else if let Some((_, last_source_type_param_span)) = source_type_params
            .iter()
            .max_by_key(|(_, span)| span.end_usize())
        {
            let mut suffix = String::from(" !");
            if !inserted_type_quantifiers.is_empty() {
                suffix = format!(", {}{suffix}", inserted_type_quantifiers.join(", "));
            }
            suffix.push(' ');
            suffix.push_str(&inserted_effect_quantifiers.join(", "));
            annotations.push((last_source_type_param_span.end_usize(), suffix));
            return;
        }
    }

    if !inserted_type_quantifiers.is_empty()
        && let Some((_, last_source_type_param_span)) = source_type_params
            .iter()
            .max_by_key(|(_, span)| span.end_usize())
    {
        annotations.push((
            last_source_type_param_span.end_usize(),
            format!(", {}", inserted_type_quantifiers.join(", ")),
        ));
    }
}

fn find_effect_generic_bang(
    src: &str,
    name_span: Location,
    source_effect_params: &[ast::UstrSpan],
) -> Option<usize> {
    let (_, first_effect_param_span) = source_effect_params
        .iter()
        .min_by_key(|(_, span)| span.start_usize())?;
    let start = name_span.end_usize();
    let end = first_effect_param_span.start_usize();
    src.as_bytes()
        .get(start..end)?
        .iter()
        .rposition(|byte| *byte == b'!')
        .map(|offset| start + offset)
}

fn light_hidden_effect_vars(
    ty_scheme: &TypeScheme<FnType>,
    constraint_mode: TypeSchemeConstraintRenderMode,
) -> FxHashSet<EffectVar> {
    if matches!(constraint_mode, TypeSchemeConstraintRenderMode::Full) {
        return FxHashSet::default();
    }

    ty_scheme.eff_quantifiers.iter().copied().collect()
}

fn variable_type_annotations<Env>(
    arena: &ENodeArena,
    node_id: ENodeId,
    result: &mut Vec<(usize, String)>,
    locals: &[LocalDecl],
    env: &Env,
) where
    Type: FormatWith<Env>,
{
    node_variable_type_annotations(&arena[node_id], arena, result, locals, env)
}

fn node_variable_type_annotations<Env>(
    node: &ENode,
    arena: &ENodeArena,
    result: &mut Vec<(usize, String)>,
    locals: &[LocalDecl],
    env: &Env,
) where
    Type: FormatWith<Env>,
{
    use NodeKind::*;
    match &node.kind {
        Immediate(_) | Uninit => {}
        PendingAssignment(never) | PendingArgument(never) => match *never {},
        BuildClosure(build_closure) => {
            variable_type_annotations(arena, build_closure.function, result, locals, env);
            // We do not look into captures as they are generated code.
        }
        BuildSubscriptValue(build) => {
            variable_type_annotations(arena, build.subscript, result, locals, env);
            // We do not look into evidence captures as they are generated code.
        }
        FunctionApply(app) => {
            variable_type_annotations(arena, app.function, result, locals, env);
            for arg in &app.arguments {
                variable_type_annotations(arena, arg.value, result, locals, env);
            }
        }
        SubscriptApply(app) => {
            variable_type_annotations(arena, app.subscript, result, locals, env);
            for arg in &app.arguments {
                variable_type_annotations(arena, arg.value, result, locals, env);
            }
        }
        CloneClosureEnv(node) => {
            variable_type_annotations(arena, node.source, result, locals, env);
        }
        DropClosureEnv(node) => {
            variable_type_annotations(arena, node.target, result, locals, env);
        }
        CloneSubscriptValue(node) => {
            variable_type_annotations(arena, node.source, result, locals, env);
        }
        DropSubscriptValue(node) => {
            variable_type_annotations(arena, node.target, result, locals, env);
        }
        CloneValue(node) => {
            variable_type_annotations(arena, node.source, result, locals, env);
        }
        DropValue(node) => {
            variable_type_annotations(arena, node.target, result, locals, env);
        }
        StaticApply(app) => {
            let arity = app.argument_names.len();
            let argument_name_hints = app
                .argument_name_hint_policy
                .filter_args(&app.argument_names);
            let show_arg_name_hints = !app.function_span.is_empty();
            for (index, arg) in app.arguments.iter().enumerate() {
                if show_arg_name_hints
                    && let (Some(path), Some(arg_name)) =
                        (&app.function_path, argument_name_hints.get(index))
                    && !should_hide_arg_name_hint(arena, path, arity, arg_name, arg.value, locals)
                {
                    result.push((arena[arg.value].span.start_usize(), format!("{arg_name}: ")));
                }
                variable_type_annotations(arena, arg.value, result, locals, env);
            }
        }
        TraitMethodApply(_) => {
            // There is no TraitMethodApply left in the final HIR.
        }
        GetFunction(_) | GetSubscript(_) => {}
        GetTraitMethod(_) => {
            // There is no GetTraitMethod left in the final IR.
        }
        GetTraitAssociatedConst(_) => {
            // There is no GetTraitAssociatedConst left in the final IR.
        }
        GetVariantPayloadStorage(_) => {
            // There is no GetVariantPayloadStorage left in the final IR.
        }
        GetTraitDictionary(_) => {
            // There is no GetTraitDictionary left in the final IR.
        }
        GetDictionary(_) => {}
        LoadDictionary(_) | LoadSubscriptEvidence(_) | LoadVariantPayloadStorageEvidence(_) => {}
        GetDictionaryFunction(node) => {
            variable_type_annotations(arena, node.dictionary, result, locals, env);
        }
        CallDictionaryFunction(node) => {
            variable_type_annotations(arena, node.dictionary, result, locals, env);
            for arg in &node.arguments {
                variable_type_annotations(arena, arg.value, result, locals, env);
            }
        }
        StoreLocal(node) => {
            // Note: desugared string interpolation code have variable names starting with "@", so we ignore these.
            // Note: synthesized let nodes have empty name span, so we ignore these.
            let local = &locals[node.id.as_index()];
            let (name, name_span) = local.name;
            if !name.starts_with("@") && !name_span.is_synthesized() {
                // The type of the local, which what is written to it later can widen.
                let value_ty = local.ty;
                if let Some((ty_span, ty_constant)) = local.ty_span {
                    if !ty_constant {
                        result.push((
                            ty_span.end_usize(),
                            format!(" ⇨ {}", value_ty.format_with(env)),
                        ));
                    }
                } else {
                    result.push((
                        name_span.end_usize(),
                        format!(": {}", value_ty.format_with(env)),
                    ));
                }
            }
            variable_type_annotations(arena, node.value, result, locals, env);
        }
        TakeLocalValue(_) => {}
        LoadLocal(_) => {}
        Return(node) => variable_type_annotations(arena, *node, result, locals, env),
        Yield(node) => variable_type_annotations(arena, *node, result, locals, env),
        WithYielded(node) => {
            variable_type_annotations(arena, node.accessor, result, locals, env);
            variable_type_annotations(arena, node.body, result, locals, env);
        }
        WithPlace(node) => {
            variable_type_annotations(arena, node.place, result, locals, env);
            variable_type_annotations(arena, node.body, result, locals, env);
        }
        Block(block) => block
            .body
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, locals, env)),
        Assign(assignment) => {
            variable_type_annotations(arena, assignment.place, result, locals, env);
            variable_type_annotations(arena, assignment.value, result, locals, env);
        }
        Tuple(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, locals, env)),
        Project(project) => variable_type_annotations(arena, project.value, result, locals, env),
        Record(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, locals, env)),
        FieldAccess(_) => {}
        Variant(variant) => variable_type_annotations(arena, variant.payload, result, locals, env),
        Array(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, locals, env)),
        Case(case) => {
            variable_type_annotations(arena, case.value, result, locals, env);
            for &(_, alt_id) in &case.alternatives {
                variable_type_annotations(arena, alt_id, result, locals, env);
            }
            variable_type_annotations(arena, case.default, result, locals, env);
        }
        Loop(node) => variable_type_annotations(arena, node.body, result, locals, env),
        Break(node) => variable_type_annotations(arena, node.value, result, locals, env),
        CheckCallDepth | CheckFuel | Continue(_) => {}
    }
}

// Essentially implement a similar logic as rust-analyzer's "should_hide_param_name_hint" fn
fn should_hide_arg_name_hint(
    arena: &ENodeArena,
    function_path: &ast::Path,
    arity: usize,
    arg_name: &str,
    argument: ENodeId,
    locals: &[LocalDecl],
) -> bool {
    if function_path
        .segments
        .iter()
        .any(|segment| segment.0.starts_with('@'))
    {
        return true;
    }

    let arg_name = arg_name.trim_start_matches('_');
    if arg_name.is_empty() {
        return true;
    }

    static PATHS_TO_HIDE: LazyLock<FxHashSet<&'static str>> = LazyLock::new(|| {
        [
            "std::Value::ne",
            "std::Ord::le",
            "std::Ord::lt",
            "std::Ord::ge",
            "std::Ord::gt",
            "std::not",
            "std::Value::eq",
            "std::Num::neg",
            "std::Num::add",
            "std::Num::sub",
            "std::Num::mul",
            "std::Div::div",
            "std::rem",
            "std::array_index",
        ]
        .into_iter()
        .collect()
    });
    let joined_path = format!("{function_path}");
    if PATHS_TO_HIDE.contains(joined_path.as_str()) {
        return true;
    }

    let function_name = function_path.segments.last().unwrap().0;
    is_arg_name_suffix_of_unary_fn_name(&function_name, arity, arg_name)
        || is_argument_similar_to_arg_name(arena, argument, arg_name, locals)
        || (arity <= 2 && is_obvious_param(arg_name))
        || is_adt_constructor_similar_to_arg_name(arena, argument, arg_name)
}

fn is_arg_name_suffix_of_unary_fn_name(function_name: &str, arity: usize, arg_name: &str) -> bool {
    if arity != 1 {
        return false;
    }
    function_name == arg_name
        || function_name
            .len()
            .checked_sub(arg_name.len())
            .and_then(|at| {
                function_name
                    .is_char_boundary(at)
                    .then(|| function_name.split_at(at))
            })
            .is_some_and(|(prefix, suffix)| {
                suffix.eq_ignore_ascii_case(arg_name) && prefix.ends_with('_')
            })
}

fn is_argument_similar_to_arg_name(
    arena: &ENodeArena,
    argument: ENodeId,
    arg_name: &str,
    locals: &[LocalDecl],
) -> bool {
    use NodeKind::*;
    let argument = match arena[argument].kind {
        LoadLocal(ref load) => locals[load.id.as_index()].name.0.as_str(),
        _ => return false,
    };

    let str_split_at = |str: &str, at| str.is_char_boundary(at).then(|| argument.split_at(at));

    let arg_name = arg_name.trim_start_matches('_');
    let argument = argument.trim_start_matches('_');

    match str_split_at(argument, arg_name.len()) {
        Some((prefix, rest)) if prefix.eq_ignore_ascii_case(arg_name) => {
            return rest.is_empty() || rest.starts_with('_');
        }
        _ => (),
    }
    match argument
        .len()
        .checked_sub(arg_name.len())
        .and_then(|at| str_split_at(argument, at))
    {
        Some((rest, suffix)) if arg_name.eq_ignore_ascii_case(suffix) => {
            return rest.is_empty() || rest.ends_with('_');
        }
        _ => (),
    }
    false
}

fn is_obvious_param(arg_name: &str) -> bool {
    let is_obvious_param_name = matches!(
        arg_name,
        "self" | "left" | "right" | "value" | "pat" | "predicate" | "other"
    );
    arg_name.len() == 1 || is_obvious_param_name
}

fn is_adt_constructor_similar_to_arg_name(
    arena: &ENodeArena,
    argument: ENodeId,
    arg_name: &str,
) -> bool {
    use NodeKind::*;
    let node = &arena[argument];
    let tag = match &node.kind {
        Variant(variant) => variant.tag,
        _ => return false,
    };
    tag.to_snake_case() == arg_name
}
