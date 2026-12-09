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
        ELocalDecl as LocalDecl, GenericScope, LocalFunctionId, Module, ModuleEnv,
        SubscriptMemberKind, WrittenType, id::Id,
    },
    types::{
        effects::{EffType, EffectVar},
        r#type::{
            SubscriptArgType, Type, TypeDisplayEnv, TypeFormatEnv, TypeKind, TypeVar,
            display_effect_binding_value_with_env,
        },
        type_scheme_display::{
            TypeSchemeConstraintRenderMode, display_requirements_with_mode, tells_more_than,
        },
    },
};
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
            let id = LocalFunctionId::from_index(index);
            let generic_scope = GenericScope::of_function(module, id, &env);
            let hidden_effect_vars = light_hidden_effect_vars(&generic_scope, constraint_mode);
            let type_env =
                annotation_type_display_env(&generic_scope, constraint_mode, &hidden_effect_vars);
            let mut hints = Vec::new();
            let scope = BodyScope {
                source: spans.span,
                locals: &function.locals,
                generics: &generic_scope,
                env: &type_env,
            };
            variable_type_annotations(
                &module.hir_arena,
                script_fn.entry_node_id,
                &mut hints,
                &scope,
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
    // The type of the expression, if any, which ends the annotations.
    let mut expr_type = None;
    if let Some(expr) = &module_and_expr.expr {
        let function = module.get_function_by_id(*expr).unwrap();
        let script = function.code.as_script().unwrap();
        let root = &module.hir_arena[script.entry_node_id];
        let ty_scheme = &function.definition.ty_scheme;
        let generic_scope = GenericScope::of_function(module, *expr, &env);
        let hidden_effect_vars = light_hidden_effect_vars(&generic_scope, constraint_mode);
        let type_env =
            annotation_type_display_env(&generic_scope, constraint_mode, &hidden_effect_vars);
        if root.span.source_id == source_id {
            let scope = BodyScope {
                source: root.span,
                locals: &function.locals,
                generics: &generic_scope,
                env: &type_env,
            };
            variable_type_annotations(
                &module.hir_arena,
                script.entry_node_id,
                &mut annotations,
                &scope,
            );
        }
        let ty = ty_scheme.ty.ret.format_with(&type_env);
        expr_type = Some((root.span.end_usize(), format!(": {ty}")));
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
        // A lambda's head has no place for types: its type shows where it is held.
        if spans.span.source_id != source_id || spans.is_lambda() {
            continue;
        }
        let mut hints = Vec::new();
        let member = members.get(&index);
        let id = LocalFunctionId::from_index(index);
        let generic_scope = GenericScope::of_function(module, id, &env);
        let hidden_effect_vars = light_hidden_effect_vars(&generic_scope, constraint_mode);
        let type_env =
            annotation_type_display_env(&generic_scope, constraint_mode, &hidden_effect_vars);
        let definition = &function.definition;
        let (inserted_type_quantifiers, inserted_effect_quantifiers) = quantifier_names(
            &generic_scope,
            generic_scope.inferred_ty_quantifiers(),
            generic_scope.inferred_eff_quantifiers(),
            &type_env,
        );
        add_generic_quantifier_annotations(
            &mut hints,
            src,
            spans.name,
            &param_spans(&definition.generic_params),
            &param_spans(&definition.generic_effect_params),
            &inserted_type_quantifiers,
            &inserted_effect_quantifiers,
        );
        for (arg_index, ((name_span, ty_span), arg_ty)) in spans
            .args
            .iter()
            .zip(&function.definition.ty_scheme.ty.args)
            .enumerate()
        {
            // An argument that the members take according to the access is written so, whatever
            // the function of one member takes, or is `self`, of the type of the receiver.
            let access = member.is_some_and(|(_, args)| args[arg_index].is_access());
            match ty_span {
                Some((ty_span, written)) => {
                    if !tells_more(arg_ty.ty, written, &generic_scope, &type_env) {
                        continue;
                    }
                    let rendered = if access {
                        format!("&access {}", arg_ty.ty.format_with(&type_env))
                    } else {
                        arg_ty.format_with(&type_env).to_string()
                    };
                    hints.push((ty_span.end_usize(), format!(" ⇨ {rendered}")));
                }
                None if access => {}
                None => hints.push((
                    name_span.end_usize(),
                    format!(": {}", arg_ty.format_with(&type_env)),
                )),
            }
        }
        let displayed_effect_set =
            type_env.displayed_effects(&function.definition.ty_scheme.ty.effects);
        let displayed_effects =
            display_effect_binding_value_with_env(&displayed_effect_set, &type_env);
        let ret_ty = function.definition.ty_scheme.ty.ret;
        let rendered_ret = ret_ty.format_with(&type_env).to_string();
        let ret = match &spans.ret_ty {
            Some((_, written)) => tells_more(ret_ty, written, &generic_scope, &type_env)
                .then(|| format!("⇨ {rendered_ret}")),
            None => Some(format!("-> {rendered_ret}")),
        };
        let effects = (!displayed_effect_set.is_empty()).then(|| format!("! {displayed_effects}"));
        let written = generic_scope.written_where();
        let constraints = requirements_hint(&generic_scope, &type_env, constraint_mode);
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

    // Impl headers: what inference adds to their generics and to their requirements.
    for selectable in module.impls.selectable() {
        let Some(header) = selectable.imp.header.as_ref() else {
            continue;
        };
        if header.span.source_id != source_id {
            continue;
        }
        let generic_scope = selectable.generic_scope(&env);
        let hidden_effect_vars = light_hidden_effect_vars(&generic_scope, constraint_mode);
        let type_env =
            annotation_type_display_env(&generic_scope, constraint_mode, &hidden_effect_vars);
        let inferred = quantifier_names(
            &generic_scope,
            generic_scope.inferred_ty_quantifiers(),
            generic_scope.inferred_eff_quantifiers(),
            &type_env,
        );
        // A header that declares no generics names them where it uses them: the hint then
        // declares them all, as the source would have to in order to declare the inferred ones.
        // It declares none if inference fills or merges one that the header names: the source
        // would have to change what its header names too, which no insertion does.
        let declares = !header.type_params.is_empty() || !header.effect_params.is_empty();
        let (inserted_type_quantifiers, inserted_effect_quantifiers) =
            if declares || (inferred.0.is_empty() && inferred.1.is_empty()) {
                inferred
            } else if generic_scope.keeps_written_generics() {
                quantifier_names(
                    &generic_scope,
                    generic_scope.own_ty_quantifiers(),
                    generic_scope.own_eff_quantifiers(),
                    &type_env,
                )
            } else {
                Default::default()
            };
        add_generic_quantifier_annotations(
            &mut annotations,
            src,
            header.keyword,
            &header.type_params,
            &header.effect_params,
            &inserted_type_quantifiers,
            &inserted_effect_quantifiers,
        );
        let constraints = requirements_hint(&generic_scope, &type_env, constraint_mode);
        if let Some(constraints) = constraints {
            match generic_scope.written_where() {
                Some(written) => {
                    let (pos, inferred) = (written.span.end_usize(), format!("⇨ {constraints}"));
                    push_hint_after(&mut annotations, src, pos, &[inferred]);
                }
                None => push_hint_after(
                    &mut annotations,
                    src,
                    header.span.end_usize(),
                    &[constraints],
                ),
            }
        }
    }
    annotations.extend(expr_type);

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

/// The names that `scope` gives to the quantifiers `tys`, and to those of `effs` that `type_env`
/// shows.
fn quantifier_names(
    scope: &GenericScope<'_>,
    tys: &[TypeVar],
    effs: &[EffectVar],
    type_env: &TypeDisplayEnv<'_, '_>,
) -> (Vec<String>, Vec<String>) {
    let tys = tys.iter().map(|var| scope.ty_var_names()[var].to_string());
    let effs = effs.iter().filter(|var| !type_env.hides_effect_var(**var));
    let effs = effs.map(|var| scope.eff_var_names()[var].to_string());
    (tys.collect(), effs.collect())
}

fn param_spans(params: &[ast::UstrSpan]) -> Vec<Location> {
    params.iter().map(|(_, span)| *span).collect()
}

/// The hint that shows the requirements of `scope`, none if they tell no more than its written
/// `where` clause. Written requirements are not repeated: the inferred ones follow them only
/// where they tell more than the clause states or implies, as an inferred type follows a written
/// one. A hole asks for them.
fn requirements_hint(
    scope: &GenericScope<'_>,
    type_env: &TypeDisplayEnv<'_, '_>,
    constraint_mode: TypeSchemeConstraintRenderMode,
) -> Option<String> {
    let requirements = scope.own_requirements();
    let (stated, env) = (scope.stated_requirements(), type_env.module_env);
    let tells_more = scope.written_where().is_none_or(|written| {
        written.has_hole || tells_more_than(requirements, stated, env, constraint_mode)
    });
    (!requirements.is_empty() && tells_more)
        .then(|| {
            display_requirements_with_mode(requirements, type_env, constraint_mode).to_string()
        })
        .filter(|constraints| !constraints.is_empty())
}

fn annotation_type_display_env<'a, 'm>(
    scope: &'a GenericScope<'m>,
    constraint_mode: TypeSchemeConstraintRenderMode,
    hidden_effect_vars: &'a FxHashSet<EffectVar>,
) -> TypeDisplayEnv<'a, 'm> {
    let type_env = scope.type_display_env();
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
    source_type_params: &[Location],
    source_effect_params: &[Location],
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
            && let Some(last_source_effect_param_span) = source_effect_params
                .iter()
                .max_by_key(|span| span.end_usize())
        {
            annotations.push((
                last_source_effect_param_span.end_usize(),
                format!(", {}", inserted_effect_quantifiers.join(", ")),
            ));
        }
        return;
    }

    if !inserted_effect_quantifiers.is_empty() {
        if let Some(last_source_effect_param_span) = source_effect_params
            .iter()
            .max_by_key(|span| span.end_usize())
        {
            annotations.push((
                last_source_effect_param_span.end_usize(),
                format!(", {}", inserted_effect_quantifiers.join(", ")),
            ));
        } else if let Some(last_source_type_param_span) = source_type_params
            .iter()
            .max_by_key(|span| span.end_usize())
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
        && let Some(last_source_type_param_span) = source_type_params
            .iter()
            .max_by_key(|span| span.end_usize())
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
    source_effect_params: &[Location],
) -> Option<usize> {
    let first_effect_param_span = source_effect_params
        .iter()
        .min_by_key(|span| span.start_usize())?;
    let start = name_span.end_usize();
    let end = first_effect_param_span.start_usize();
    src.as_bytes()
        .get(start..end)?
        .iter()
        .rposition(|byte| *byte == b'!')
        .map(|offset| start + offset)
}

/// Whether the hint after the type written for `local` tells more than it.
fn tells_more_of_local(
    local: &LocalDecl,
    written: &WrittenType,
    generics: &GenericScope<'_>,
    env: &impl TypeFormatEnv,
) -> bool {
    match held_type(local) {
        Some(ty) => tells_more(ty, written, generics, env),
        // A hole still asks for what is inferred.
        None => written.has_hole,
    }
}

/// Whether the hint after the type `written` tells more than it, `inferred` being how inference
/// fills it. A hole asks for what fills it. A generic tells what fills it unless that is the
/// generic itself, as `generics` tells. An effect that a function type leaves unwritten reads as
/// none, so the hint tells it only where `env` shows it otherwise.
fn tells_more(
    inferred: Type,
    written: &WrittenType,
    generics: &GenericScope<'_>,
    env: &impl TypeFormatEnv,
) -> bool {
    if written.has_hole {
        return true;
    }
    let mut filling = Filling::new(written);
    !filling.fills(written.ty, inferred)
        || filling
            .generics
            .iter()
            .any(|(generic, filled)| !generics.is_written_generic(*generic, *filled))
        || filling
            .unwritten_effects
            .iter()
            .any(|effects| !env.displayed_effects(effects).is_empty())
}

/// The type of the values that `local` holds, none if it holds none, as its initializer diverges:
/// such a local, of type never, fills its written type with nothing.
fn held_type(local: &LocalDecl) -> Option<Type> {
    (local.ty != Type::never()).then_some(local.ty)
}

/// How an inferred type fills a written one.
struct Filling {
    /// The first variable of a `_`.
    first_type_hole: TypeVar,
    /// The first variable of an effect that a function type leaves unwritten.
    first_effect_hole: EffectVar,
    /// What fills the effects left unwritten.
    unwritten_effects: Vec<EffType>,
    /// What fills each generic, where it is met.
    generics: Vec<(TypeVar, Type)>,
    /// The pairs entered, to which a recursive type leads back.
    visited: FxHashSet<(Type, Type)>,
}

impl Filling {
    fn new(written: &WrittenType) -> Self {
        Self {
            first_type_hole: written.first_type_hole,
            first_effect_hole: written.first_effect_hole,
            unwritten_effects: Vec::new(),
            generics: Vec::new(),
            visited: FxHashSet::default(),
        }
    }

    /// Whether `inferred` has the shape of `written`, gathering what fills its generics and the
    /// effects it leaves unwritten.
    fn fills(&mut self, written: Type, inferred: Type) -> bool {
        use TypeKind::*;
        if !self.visited.insert((written, inferred)) {
            return true;
        }
        let pairs: Vec<(Type, Type)> = match (&*written.data(), &*inferred.data()) {
            (Variable(var), _) => {
                if var.name() < self.first_type_hole.name() {
                    self.generics.push((*var, inferred));
                }
                return true;
            }
            (Never, Never) => return true,
            (Native(written), Native(inferred))
                if written.bare_ty == inferred.bare_ty
                    && written.arguments.len() == inferred.arguments.len() =>
            {
                zip_types(&written.arguments, &inferred.arguments)
            }
            (Tuple(written), Tuple(inferred)) if written.len() == inferred.len() => {
                zip_types(written, inferred)
            }
            (Record(written), Record(inferred)) | (Variant(written), Variant(inferred))
                if written.len() == inferred.len()
                    && written
                        .iter()
                        .zip(inferred)
                        .all(|(written, inferred)| written.0 == inferred.0) =>
            {
                written
                    .iter()
                    .zip(inferred)
                    .map(|(written, inferred)| (written.1, inferred.1))
                    .collect()
            }
            (Function(written), Function(inferred))
                if written.args.len() == inferred.args.len() =>
            {
                self.effects_of(&written.effects, &inferred.effects);
                written
                    .args
                    .iter()
                    .zip(&inferred.args)
                    .map(|(written, inferred)| (written.ty, inferred.ty))
                    .chain([(written.ret, inferred.ret)])
                    .collect()
            }
            (Subscript(written), Subscript(inferred))
                if written.args.len() == inferred.args.len()
                    && written.ref_member.is_some() == inferred.ref_member.is_some()
                    && written.mut_member.is_some() == inferred.mut_member.is_some() =>
            {
                let members = [
                    (&written.ref_member, &inferred.ref_member),
                    (&written.mut_member, &inferred.mut_member),
                ];
                for (written, inferred) in members {
                    if let (Some(written), Some(inferred)) = (written, inferred) {
                        self.effects_of(&written.effects, &inferred.effects);
                    }
                }
                written
                    .args
                    .iter()
                    .zip(&inferred.args)
                    .map(|(written, inferred)| (written.ty, inferred.ty))
                    .chain([(written.ret, inferred.ret)])
                    .collect()
            }
            (Named(written), Named(inferred))
                if written.def == inferred.def
                    && written.params.len() == inferred.params.len()
                    && written.effect_params.len() == inferred.effect_params.len() =>
            {
                for (written, inferred) in written.effect_params.iter().zip(&inferred.effect_params)
                {
                    self.effects_of(written, inferred);
                }
                zip_types(&written.params, &inferred.params)
            }
            _ => return false,
        };
        // Every pair is entered, to gather all the generics.
        pairs.into_iter().fold(true, |fills, (written, inferred)| {
            self.fills(written, inferred) && fills
        })
    }

    /// Gathers `inferred` if `written` is an effect left unwritten.
    fn effects_of(&mut self, written: &EffType, inferred: &EffType) {
        let unwritten = written
            .to_single_variable()
            .is_some_and(|var| var.name() >= self.first_effect_hole.name());
        if unwritten {
            self.unwritten_effects.push(inferred.clone());
        }
    }
}

fn zip_types(written: &[Type], inferred: &[Type]) -> Vec<(Type, Type)> {
    written
        .iter()
        .copied()
        .zip(inferred.iter().copied())
        .collect()
}

/// The effect variables that light annotations hide: all those in `scope`.
fn light_hidden_effect_vars(
    scope: &GenericScope<'_>,
    constraint_mode: TypeSchemeConstraintRenderMode,
) -> FxHashSet<EffectVar> {
    match constraint_mode {
        TypeSchemeConstraintRenderMode::Full => FxHashSet::default(),
        TypeSchemeConstraintRenderMode::Light => scope.eff_var_names().keys().copied().collect(),
    }
}

/// What the annotations in a body of a function are checked against.
struct BodyScope<'a, Env> {
    /// Where the function is written. It declares the locals whose names are there: a lambda's
    /// copy of a variable that it captures is declared, and hinted, where the variable is.
    source: Location,
    /// The locals of the function.
    locals: &'a [LocalDecl],
    /// The generics that the function sees.
    generics: &'a GenericScope<'a>,
    /// How types are shown.
    env: &'a Env,
}

fn variable_type_annotations<Env>(
    arena: &ENodeArena,
    node_id: ENodeId,
    result: &mut Vec<(usize, String)>,
    scope: &BodyScope<'_, Env>,
) where
    Env: TypeFormatEnv,
    Type: FormatWith<Env>,
{
    node_variable_type_annotations(&arena[node_id], arena, result, scope)
}

fn node_variable_type_annotations<Env>(
    node: &ENode,
    arena: &ENodeArena,
    result: &mut Vec<(usize, String)>,
    scope: &BodyScope<'_, Env>,
) where
    Env: TypeFormatEnv,
    Type: FormatWith<Env>,
{
    let BodyScope {
        source,
        locals,
        generics,
        env,
    } = scope;
    use NodeKind::*;
    match &node.kind {
        Immediate(_) | Uninit => {}
        PendingAssignment(never) | PendingArgument(never) => match *never {},
        BuildClosure(build_closure) => {
            variable_type_annotations(arena, build_closure.function, result, scope);
            // We do not look into captures as they are generated code.
        }
        BuildSubscriptValue(build) => {
            variable_type_annotations(arena, build.subscript, result, scope);
            // We do not look into evidence captures as they are generated code.
        }
        FunctionApply(app) => {
            variable_type_annotations(arena, app.function, result, scope);
            for arg in &app.arguments {
                variable_type_annotations(arena, arg.value, result, scope);
            }
        }
        SubscriptApply(app) => {
            variable_type_annotations(arena, app.subscript, result, scope);
            for arg in &app.arguments {
                variable_type_annotations(arena, arg.value, result, scope);
            }
        }
        CloneClosureEnv(node) => {
            variable_type_annotations(arena, node.source, result, scope);
        }
        DropClosureEnv(node) => {
            variable_type_annotations(arena, node.target, result, scope);
        }
        CloneSubscriptValue(node) => {
            variable_type_annotations(arena, node.source, result, scope);
        }
        DropSubscriptValue(node) => {
            variable_type_annotations(arena, node.target, result, scope);
        }
        CloneValue(node) => {
            variable_type_annotations(arena, node.source, result, scope);
        }
        DropValue(node) => {
            variable_type_annotations(arena, node.target, result, scope);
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
                variable_type_annotations(arena, arg.value, result, scope);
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
            variable_type_annotations(arena, node.dictionary, result, scope);
        }
        CallDictionaryFunction(node) => {
            variable_type_annotations(arena, node.dictionary, result, scope);
            for arg in &node.arguments {
                variable_type_annotations(arena, arg.value, result, scope);
            }
        }
        StoreLocal(node) => {
            // Note: desugared string interpolation code have variable names starting with "@", so we ignore these.
            // Note: synthesized let nodes have empty name span, so we ignore these.
            let local = &locals[node.id.as_index()];
            let (name, name_span) = local.name;
            if !name.starts_with("@") && !name_span.is_synthesized() && source.contains(name_span) {
                // The type of the local, which what is written to it later can widen.
                let value_ty = local.ty;
                if let Some((ty_span, written)) = &local.ty_span {
                    if tells_more_of_local(local, written, generics, *env) {
                        result.push((
                            ty_span.end_usize(),
                            format!(" ⇨ {}", value_ty.format_with(*env)),
                        ));
                    }
                } else {
                    result.push((
                        name_span.end_usize(),
                        format!(": {}", value_ty.format_with(*env)),
                    ));
                }
            }
            variable_type_annotations(arena, node.value, result, scope);
        }
        TakeLocalValue(_) => {}
        LoadLocal(_) => {}
        Return(node) => variable_type_annotations(arena, *node, result, scope),
        Yield(node) => variable_type_annotations(arena, *node, result, scope),
        WithYielded(node) => {
            variable_type_annotations(arena, node.accessor, result, scope);
            variable_type_annotations(arena, node.body, result, scope);
        }
        WithPlace(node) => {
            variable_type_annotations(arena, node.place, result, scope);
            variable_type_annotations(arena, node.body, result, scope);
        }
        Block(block) => block
            .body
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, scope)),
        Assign(assignment) => {
            variable_type_annotations(arena, assignment.place, result, scope);
            variable_type_annotations(arena, assignment.value, result, scope);
        }
        Tuple(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, scope)),
        Project(project) => variable_type_annotations(arena, project.value, result, scope),
        Record(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, scope)),
        FieldAccess(_) => {}
        Variant(variant) => variable_type_annotations(arena, variant.payload, result, scope),
        Array(nodes) => nodes
            .iter()
            .for_each(|&node| variable_type_annotations(arena, node, result, scope)),
        Case(case) => {
            variable_type_annotations(arena, case.value, result, scope);
            for &(_, alt_id) in &case.alternatives {
                variable_type_annotations(arena, alt_id, result, scope);
            }
            variable_type_annotations(arena, case.default, result, scope);
        }
        Loop(node) => variable_type_annotations(arena, node.body, result, scope),
        Break(node) => variable_type_annotations(arena, node.value, result, scope),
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
