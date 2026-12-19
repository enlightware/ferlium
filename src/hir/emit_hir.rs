// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{borrow::Cow, iter::once, rc::Rc};

use crate::{
    FxHashMap, FxHashSet, Location, Modules,
    containers::B,
    hir::emit_associated_consts::{
        SourceAssociatedConstImpl, associated_const_getter, associated_const_values_for_source_impl,
    },
    module::{TraitId, Uses, id::IdVec},
    types::r#trait::TraitAssociatedConstIndex,
    types::r#trait::TraitMethodIndex,
};

pub(super) fn add_source_associated_const_getters(
    output: &mut Module,
    others: &Modules,
    values: &[hir::value::LiteralValue],
    tys: &[Type],
    names: &[Ustr],
    span: Location,
) -> Result<IdVec<TraitAssociatedConstIndex, LocalFunctionId>, InternalCompilationError> {
    assert_eq!(values.len(), names.len());
    assert!(values.len() <= tys.len());
    let getters = {
        let mut solver = trait_solver_from_module!(output, others);
        values
            .iter()
            .zip(tys.iter().copied())
            .map(|(value, ty)| associated_const_getter(value, ty, span, &mut solver))
            .collect::<Result<Vec<_>, _>>()?
    };
    let mut pending = PendingModuleFunctions::default();
    let ids = getters
        .into_iter()
        .map(|getter| add_pending_function_anonymous(output, &mut pending, getter))
        .collect::<IdVec<_, _>>();
    elaborate_generated_functions(output, others, &mut pending, ids.iter().copied())?;
    for (name, id) in names.iter().copied().zip(ids.iter().copied()) {
        output.name_function_with_visibility(id, name, Visibility::Module);
    }
    Ok(ids)
}

use log::log_enabled;
use ustr::Ustr;

use crate::{
    ast::{self, *},
    compiler::{
        CompilationCapabilities,
        diagnostics::CompilationWarning,
        error::{InternalCompilationError, UnsafeFeature},
    },
    containers::{b, iterable_to_string},
    format::FormatWith,
    hir::{
        self, UNodeArena,
        dictionary::{DictElaborationCtx, ExtraParameters, LateFunctionInstData, ModuleInstData},
        elaboration::{elaborate_generated_functions, resolve_pending_parent_accessors},
        emit_functions::{
            EmitFunctionInput, EmitFunctionKind, EmitTraitCtx, SubscriptMemberAttachment,
            emit_function_group, emit_impl_methods,
        },
        emit_subscripts::{
            predeclare_subscripts, subscript_member_function_kinds,
            synthetic_subscript_member_function,
        },
        emit_value_impl::{add_value_layout_getters, emit_auto_value_impls},
        impl_schedule::ImplSchedule,
    },
    internal_compilation_error,
    module::{
        ConcreteTraitImplKey, GenericNames, GenericScope, ImplHeaderSpans, LocalFunctionId,
        LocalImplId, LocalSubscriptId, Module, ModuleEnv, ModuleFunction, ModuleId,
        Path as ModulePath, PendingGeneratedStructuralProjectionSubscripts, PendingModuleFunction,
        ProjectionKey, QualifiedNameEnv, SubscriptMemberFunctionKind, TraitImpl, UModuleFunction,
        Visibility, build_capturing_dictionary_value, build_dictionary_value,
        check_public_signatures, dictionary_capture_plan, id::Id,
    },
    std::{
        STD_MODULE_ID,
        core_traits_names::VALUE_TRAIT_NAME,
        value::{
            generated_value_evidence_types, is_compiler_provided_value_trait_application,
            is_value_trait,
        },
    },
    types::{
        coherence::{check_module_coherence, check_trait_impl},
        effects::{EffType, EffectVar, EffectsInstSubst},
        trait_solver::{TraitSolver, trait_solver_from_module},
        r#type::{FnType, SubscriptMemberConvention, Type, TypeKind, TypeVar},
        type_inference::unify::UnifiedTypeInference,
        type_like::TypeLike,
        type_mapper::{BitmapInstantiationMapper, EffectErasingMapper, TypeMapper},
        type_scheme::PubTypeConstraint,
        type_visitor::{collect_effect_vars, collect_ty_vars},
    },
};

/// Record explicit ownership behavior on the named type constructor before any
/// function body or trait impl is elaborated. This makes structural properties
/// independent of impl materialization and source order.
fn mark_type_defs_with_custom_value_impls(module: &mut Module, input_tys: &[Type]) {
    let local_module = module.module_id();
    let defs = input_tys
        .iter()
        .filter_map(|ty| {
            let data = ty.data();
            let TypeKind::Named(named) = &*data else {
                return None;
            };
            (named.def.module == local_module).then_some(named.def)
        })
        .collect::<FxHashSet<_>>();
    for def in defs {
        module.type_def_mut(def).has_custom_value_impl = true;
    }
}

fn validate_name_uniqueness(source: &ast::PModule) -> Result<(), InternalCompilationError> {
    let mut names = FxHashMap::default();
    for (name, span) in source.own_symbols() {
        if let Some(first_occurrence) = names.insert(name, span) {
            return Err(internal_compilation_error!(NameDefinedMultipleTimes {
                name,
                first_occurrence,
                second_occurrence: span,
            }));
        }
    }
    Ok(())
}

pub(super) fn insert_inst_data_for_function_and_lambdas(
    module_inst_data: &mut ModuleInstData,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    id: LocalFunctionId,
    data: LateFunctionInstData,
) {
    for function_id in function_and_associated_lambdas(&id, associated_lambdas) {
        // A lambda is named inside its function alone, whose effects it shares.
        let effects_per_reference = data.effects_per_reference && function_id == id;
        module_inst_data.functions.insert(
            function_id,
            LateFunctionInstData {
                effects_per_reference,
                ..data.clone()
            },
        );
    }
}

pub(super) fn function_and_associated_lambdas<'a>(
    id: &'a LocalFunctionId,
    associated_lambdas: &'a FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
) -> impl Iterator<Item = LocalFunctionId> + 'a {
    once(*id).chain(associated_lambdas.get(id).into_iter().flatten().copied())
}

pub(super) type PendingModuleFunctions = FxHashMap<LocalFunctionId, PendingModuleFunction>;

pub(super) fn add_pending_function_anonymous(
    module: &mut Module,
    pending_functions: &mut PendingModuleFunctions,
    function: UModuleFunction,
) -> LocalFunctionId {
    let id = module.add_function_anonymous(function.placeholder());
    pending_functions.insert(id, function);
    id
}

pub(super) fn set_pending_function(
    module: &mut Module,
    pending_functions: &mut PendingModuleFunctions,
    id: LocalFunctionId,
    function: UModuleFunction,
) {
    module.functions[id] = function.placeholder();
    pending_functions.insert(id, function);
}

/// Data for a pre-registered stub implementation for `impl Trait for ConcreteType`.
pub(super) struct ImplStubData {
    pub(super) id: LocalImplId,
    pub(super) input_tys: Vec<Type>,
    pub(super) method_ids: IdVec<TraitMethodIndex, LocalFunctionId>,
}

pub(crate) fn instantiate_function_descr_in_place<M: TypeMapper>(
    descr: &mut UModuleFunction,
    mapper: &mut M,
) {
    descr.evidence_plan.instantiate_in_place(mapper);
    hir::instantiate_node_in_place(&mut descr.code.arena, descr.code.entry_node_id, mapper);
    for local in &mut descr.locals {
        local.ty = local.ty.map(mapper);
    }
}

/// Default effect variables that remain only in the pending HIR body after the public scheme is normalized.
pub(super) fn default_body_only_effects_in_function_descr(descr: &mut UModuleFunction) {
    let retained_effect_vars = &descr.definition.ty_scheme.eff_quantifiers;

    let mut body_effect_vars = FxHashSet::default();
    fill_node_effect_vars(
        &descr.code.arena,
        descr.code.entry_node_id,
        &mut body_effect_vars,
    );
    for local in &descr.locals {
        local.ty.fill_with_inner_effect_vars(&mut body_effect_vars);
    }

    let effect_subst = body_effect_vars
        .into_iter()
        .filter(|var| !retained_effect_vars.contains(var))
        .map(|var| (var, EffType::empty()))
        .collect::<FxHashMap<EffectVar, EffType>>();
    if effect_subst.is_empty() {
        return;
    }

    let subst = (FxHashMap::default(), effect_subst);
    let mut mapper = BitmapInstantiationMapper::new(&subst);
    instantiate_function_descr_in_place(descr, &mut mapper);
}

pub(super) fn fill_node_effect_vars(
    arena: &hir::NodeArena,
    node_id: hir::NodeId,
    vars: &mut FxHashSet<EffectVar>,
) {
    use hir::NodeKind::*;

    let node = &arena[node_id];
    node.ty.fill_with_inner_effect_vars(vars);
    node.effects.fill_with_inner_effect_vars(vars);
    match &node.kind {
        FunctionApply(app) => app.ty.fill_with_inner_effect_vars(vars),
        StaticApply(app) => {
            app.ty.fill_with_inner_effect_vars(vars);
            fill_fn_inst_data_effect_vars(&app.inst_data, vars);
        }
        TraitMethodApply(app) => {
            app.ty.fill_with_inner_effect_vars(vars);
            app.input_tys
                .iter()
                .chain(&app.output_tys)
                .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
            app.output_effs
                .iter()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
            fill_fn_inst_data_effect_vars(&app.inst_data, vars);
        }
        GetFunction(get_fn) => fill_fn_inst_data_effect_vars(&get_fn.inst_data, vars),
        GetSubscript(get_subscript) => {
            fill_fn_inst_data_effect_vars(&get_subscript.inst_data, vars)
        }
        GetTraitMethod(get_method) => {
            get_method
                .input_tys
                .iter()
                .chain(get_method.output_tys.iter())
                .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
            get_method
                .output_effs
                .iter()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
            fill_fn_inst_data_effect_vars(&get_method.inst_data, vars);
        }
        GetTraitAssociatedConst(get_const) => {
            get_const
                .input_tys
                .iter()
                .chain(get_const.output_tys.iter())
                .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
            get_const
                .output_effs
                .iter()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
        }
        GetTraitDictionary(get_dict) => {
            get_dict
                .input_tys
                .iter()
                .chain(get_dict.output_tys.iter())
                .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
            get_dict
                .output_effs
                .iter()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
        }
        CallDictionaryFunction(call) => {
            call.ty.fill_with_inner_effect_vars(vars);
            call.output_effs
                .iter()
                .flatten()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
        }
        _ => {}
    }

    for child in node.kind.child_node_ids() {
        fill_node_effect_vars(arena, child, vars);
    }
}

fn fill_elaborated_node_effect_vars(
    arena: &hir::ENodeArena,
    node_id: hir::ENodeId,
    vars: &mut FxHashSet<EffectVar>,
) {
    let node = &arena[node_id];
    node.ty.fill_with_inner_effect_vars(vars);
    node.effects.fill_with_inner_effect_vars(vars);
    use hir::ENodeKind;
    match &node.kind {
        ENodeKind::FunctionApply(app) => app.ty.fill_with_inner_effect_vars(vars),
        ENodeKind::StaticApply(app) => {
            app.ty.fill_with_inner_effect_vars(vars);
            fill_fn_inst_data_effect_vars(&app.inst_data, vars);
        }
        ENodeKind::GetFunction(get_function) => {
            fill_fn_inst_data_effect_vars(&get_function.inst_data, vars);
        }
        ENodeKind::GetSubscript(get_subscript) => {
            fill_fn_inst_data_effect_vars(&get_subscript.inst_data, vars);
        }
        ENodeKind::CallDictionaryFunction(call) => {
            call.ty.fill_with_inner_effect_vars(vars);
            call.output_effs
                .iter()
                .flatten()
                .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
        }
        ENodeKind::TraitMethodApply(value) => match *value {},
        ENodeKind::GetTraitMethod(value) => match *value {},
        ENodeKind::GetTraitAssociatedConst(value) => match *value {},
        ENodeKind::GetTraitDictionary(value) => match *value {},
        _ => {}
    }
    for child in hir::borrow_checker::elaborated_child_node_ids(&node.kind) {
        fill_elaborated_node_effect_vars(arena, child, vars);
    }
}

fn instantiate_elaborated_node_effects<M: TypeMapper>(
    arena: &mut hir::ENodeArena,
    node_id: hir::ENodeId,
    mapper: &mut M,
) {
    let children = hir::borrow_checker::elaborated_child_node_ids(&arena[node_id].kind);
    for child in children {
        instantiate_elaborated_node_effects(arena, child, mapper);
    }
    use hir::ENodeKind;
    match &mut arena[node_id].kind {
        ENodeKind::FunctionApply(app) => app.ty = app.ty.map(mapper),
        ENodeKind::StaticApply(app) => {
            app.ty = app.ty.map(mapper);
            app.inst_data.instantiate_in_place(mapper);
        }
        ENodeKind::GetFunction(get_function) => {
            get_function.inst_data.instantiate_in_place(mapper);
        }
        ENodeKind::GetSubscript(get_subscript) => {
            get_subscript.inst_data.instantiate_in_place(mapper);
        }
        ENodeKind::CallDictionaryFunction(call) => {
            call.ty = call.ty.map(mapper);
            if let Some(output_effs) = &mut call.output_effs {
                for eff in output_effs {
                    *eff = mapper.map_effect_type(eff);
                }
            }
        }
        ENodeKind::TraitMethodApply(value) => match *value {},
        ENodeKind::GetTraitMethod(value) => match *value {},
        ENodeKind::GetTraitAssociatedConst(value) => match *value {},
        ENodeKind::GetTraitDictionary(value) => match *value {},
        _ => {}
    }
    arena[node_id].ty = arena[node_id].ty.map(mapper);
    arena[node_id].effects = mapper.map_effect_type(&arena[node_id].effects);
}

/// Default effect rows introduced during dictionary elaboration but absent from the finalized
/// callable scheme.
///
/// Trait selection can materialize prerequisite dictionaries after the pending body has already
/// gone through its ordinary effect-defaulting pass. Their inferred output rows, and node/local
/// types unified with them, are implementation details of that selected evidence. Only variables
/// quantified by the public scheme may escape the function.
fn default_elaboration_only_effects(function: &mut ModuleFunction, arena: &mut hir::ENodeArena) {
    let Some(script) = function.code.as_script() else {
        return;
    };
    let root = script.entry_node_id;
    let yield_root = script.yield_node_id;
    let retained_effect_vars = &function.definition.ty_scheme.eff_quantifiers;
    let mut body_effect_vars = FxHashSet::default();
    fill_elaborated_node_effect_vars(arena, root, &mut body_effect_vars);
    if let Some(yield_root) = yield_root {
        fill_elaborated_node_effect_vars(arena, yield_root, &mut body_effect_vars);
    }
    for local in &function.locals {
        local.ty.fill_with_inner_effect_vars(&mut body_effect_vars);
    }
    for binding in &function.evidence_bindings {
        fill_dictionary_req_effect_vars(&binding.requirement, &mut body_effect_vars);
    }

    let effect_subst = body_effect_vars
        .into_iter()
        .filter(|var| !retained_effect_vars.contains(var))
        .map(|var| (var, EffType::empty()))
        .collect::<FxHashMap<EffectVar, EffType>>();
    if effect_subst.is_empty() {
        return;
    }

    let subst = (FxHashMap::default(), effect_subst);
    let mut mapper = BitmapInstantiationMapper::new(&subst);
    instantiate_elaborated_node_effects(arena, root, &mut mapper);
    if let Some(yield_root) = yield_root {
        instantiate_elaborated_node_effects(arena, yield_root, &mut mapper);
    }
    for local in &mut function.locals {
        local.ty = local.ty.map(&mut mapper);
    }
    for binding in &mut function.evidence_bindings {
        binding.requirement.instantiate_in_place(&mut mapper);
    }
}

fn fill_dictionary_req_effect_vars(
    requirement: &hir::dictionary::DictionaryReq,
    vars: &mut FxHashSet<EffectVar>,
) {
    use hir::dictionary::DictionaryReq;
    match requirement {
        DictionaryReq::ProjectionSubscript { subscript_ty, .. } => {
            subscript_ty.fill_with_inner_effect_vars(vars);
        }
        DictionaryReq::VariantPayloadIndirection {
            variant_ty,
            payload_ty,
            ..
        } => {
            variant_ty.fill_with_inner_effect_vars(vars);
            payload_ty.fill_with_inner_effect_vars(vars);
        }
        DictionaryReq::TraitImpl {
            input_tys,
            output_tys,
            output_effs,
            ..
        } => {
            input_tys
                .iter()
                .chain(output_tys)
                .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
            output_effs
                .iter()
                .for_each(|effect| effect.fill_with_inner_effect_vars(vars));
        }
    }
}

fn fill_fn_inst_data_effect_vars(inst_data: &hir::FnInstData, vars: &mut FxHashSet<EffectVar>) {
    for req in &inst_data.dicts_req {
        match req {
            hir::dictionary::DictionaryReq::ProjectionSubscript { subscript_ty, .. } => {
                subscript_ty.fill_with_inner_effect_vars(vars);
            }
            hir::dictionary::DictionaryReq::VariantPayloadIndirection {
                variant_ty,
                payload_ty,
                ..
            } => {
                variant_ty.fill_with_inner_effect_vars(vars);
                payload_ty.fill_with_inner_effect_vars(vars);
            }
            hir::dictionary::DictionaryReq::TraitImpl {
                input_tys,
                output_tys,
                output_effs,
                ..
            } => {
                input_tys
                    .iter()
                    .chain(output_tys.iter())
                    .for_each(|ty| ty.fill_with_inner_effect_vars(vars));
                output_effs
                    .iter()
                    .for_each(|eff| eff.fill_with_inner_effect_vars(vars));
            }
        }
    }
}

pub(super) fn borrow_check_and_elaborate_pending_function(
    function_slot: &mut ModuleFunction,
    dst_arena: &mut hir::ENodeArena,
    pending_functions: &mut PendingModuleFunctions,
    ctx: &mut DictElaborationCtx<'_, '_, '_>,
    id: LocalFunctionId,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<(), InternalCompilationError> {
    let mut function = pending_functions
        .remove(&id)
        .expect("expected pending function body");
    function.definition = function_slot.definition.clone();
    function.spans = function_slot.spans.clone();
    let mut elaborated =
        function.check_borrows_and_elaborate_hir_with_warnings(dst_arena, ctx, warnings)?;
    default_elaboration_only_effects(&mut elaborated, dst_arena);
    *function_slot = elaborated;
    Ok(())
}

pub(super) fn refresh_debug_info_for_functions(
    output: &mut Module,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    local_fns: &[LocalFunctionId],
) {
    for id in local_fns {
        for function_id in function_and_associated_lambdas(id, associated_lambdas) {
            output.functions[function_id].refresh_debug_info();
        }
    }
}

/// The effect variables of a signature that occur only in effects the function performs and
/// that nothing outside the function determines, each set to pure: their least solution is all
/// callers can see. The constraints are observable by callers, like the type, so the variables
/// they name are kept. Publication, and the contracts of a recursive group, which must match
/// what is published, both apply this rule.
pub(super) fn output_only_effects_to_pure(
    ty: &FnType,
    constraints: &[PubTypeConstraint],
) -> EffectsInstSubst {
    let mut retained_effect_vars = FxHashSet::default();
    for constraint in constraints {
        constraint.fill_with_inner_effect_vars(&mut retained_effect_vars);
    }
    ty.positive_only_effect_vars()
        .into_iter()
        .filter(|var| !retained_effect_vars.contains(var))
        .map(|var| (var, EffType::empty()))
        .collect()
}

/// Default to pure the effect variables that occur only in effects the function performs and
/// that nothing outside the function determines (see [`output_only_effects_to_pure`]).
pub(super) fn default_output_effects_in_functions(
    output: &mut Module,
    pending_functions: &mut PendingModuleFunctions,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    function_ids: &[LocalFunctionId],
) {
    for &id in function_ids {
        let effect_subst = {
            let scheme = &output.functions[id].definition.ty_scheme;
            output_only_effects_to_pure(&scheme.ty, &scheme.constraints)
        };
        if effect_subst.is_empty() {
            continue;
        }

        let subst = (FxHashMap::default(), effect_subst);
        let mut mapper = BitmapInstantiationMapper::new(&subst);
        for function_id in function_and_associated_lambdas(&id, associated_lambdas) {
            let descr = &mut output.functions[function_id];
            descr.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.map(&mut mapper);
            let pending = pending_functions
                .get_mut(&function_id)
                .expect("expected pending function body");
            pending.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.clone();
            instantiate_function_descr_in_place(pending, &mut mapper);
        }
    }
}

/// Give the functions of an inference, and their lambdas, the uses of declared fields that it
/// made, before their types are substituted: the uses then follow the types of the bodies. Each
/// function holds them all, as a use is found by its types and each body is elaborated on its
/// own.
pub(super) fn record_field_uses(
    pending_functions: &mut PendingModuleFunctions,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    local_fns: &[LocalFunctionId],
    ty_inf: &UnifiedTypeInference,
) {
    for id in local_fns.iter() {
        for function_id in function_and_associated_lambdas(id, associated_lambdas) {
            pending_functions
                .get_mut(&function_id)
                .expect("expected pending function body")
                .evidence_plan
                .record_field_uses(ty_inf);
        }
    }
}

pub(super) fn substitute_and_canonicalize_functions(
    output: &mut Module,
    pending_functions: &mut PendingModuleFunctions,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    local_fns: &[LocalFunctionId],
    ty_inf: &mut UnifiedTypeInference,
) -> Result<(), InternalCompilationError> {
    for id in local_fns.iter() {
        for function_id in function_and_associated_lambdas(id, associated_lambdas) {
            let descr = pending_functions
                .get_mut(&function_id)
                .expect("expected pending function body");
            ty_inf.substitute_in_pending_module_function(descr)?;
            output.functions[function_id].definition = descr.definition.clone();
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn borrow_check_and_elaborate_dict(
    output: &mut Module,
    others: &Modules,
    pending_functions: &mut PendingModuleFunctions,
    associated_lambdas: &FxHashMap<LocalFunctionId, Vec<LocalFunctionId>>,
    dicts: &ExtraParameters,
    module_inst_data: &ModuleInstData,
    id: &LocalFunctionId,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<(), InternalCompilationError> {
    let generated_projection_subscripts =
        PendingGeneratedStructuralProjectionSubscripts::new(output);
    let mut solver = trait_solver_from_module!(output, others);
    let mut ctx = DictElaborationCtx::new_with_generated_projection_subscripts(
        dicts,
        Some(module_inst_data),
        &mut solver,
        generated_projection_subscripts,
    );
    ctx.caller_inst_data = Some(&module_inst_data.functions[id]);
    for function_id in function_and_associated_lambdas(id, associated_lambdas) {
        let function_slot = &mut output.functions[function_id];
        borrow_check_and_elaborate_pending_function(
            function_slot,
            &mut output.hir_arena,
            pending_functions,
            &mut ctx,
            function_id,
            warnings,
        )?;
    }
    let generated_projection_subscripts = ctx.take_generated_projection_subscripts();
    let generated = solver.finish().commit(
        &mut output.functions,
        &mut output.def_table,
        pending_functions,
    );
    if let Some(generated_projection_subscripts) = generated_projection_subscripts {
        generated_projection_subscripts.commit(output, others);
    }
    elaborate_generated_functions(output, others, pending_functions, generated)?;
    Ok(())
}

/// Kinds existing data to be used when emitting a new module in [`emit_module`]
pub enum EmitModuleFrom {
    /// A fresh module with specific use-directives is created
    Uses(Uses),
    /// An existing module extended
    Existing(B<Module>),
    /// A complete source module whose environment was collected by the session.
    Prepared(B<Module>),
}

/// A failed module emission together with the module state available for diagnostics.
pub(crate) struct ModuleEmissionError {
    pub(crate) error: InternalCompilationError,
    pub(crate) module: Module,
}

enum ModuleImplementationEmission<'a> {
    Function {
        function: &'a ast::DModuleFunction,
        trait_default: Option<(TraitId, TraitMethodIndex)>,
    },
    SubscriptMember {
        subscript: &'a ast::DSubscriptDefinition,
        function: B<ast::DModuleFunction>,
        kind: EmitFunctionKind,
        attachments: Vec<SubscriptMemberAttachment>,
    },
}

impl<'a> ModuleImplementationEmission<'a> {
    fn input(&'a self) -> EmitFunctionInput<'a> {
        match self {
            ModuleImplementationEmission::Function {
                function,
                trait_default,
            } => {
                let mut input = EmitFunctionInput::normal(function);
                input.trait_default = *trait_default;
                input
            }
            ModuleImplementationEmission::SubscriptMember {
                subscript,
                function,
                kind,
                attachments,
            } => EmitFunctionInput {
                function,
                kind: *kind,
                trait_default: None,
                forward_default: None,
                subscript: Some(subscript),
                subscript_attachments: attachments,
            },
        }
    }

    fn function(&self) -> &ast::DModuleFunction {
        match self {
            ModuleImplementationEmission::Function { function, .. } => function,
            ModuleImplementationEmission::SubscriptMember { function, .. } => function,
        }
    }
}

fn subscript_member_attachments(
    subscript_id: LocalSubscriptId,
    kind: SubscriptMemberFunctionKind,
    provenance: SubscriptMemberConvention,
    span: Location,
) -> Vec<SubscriptMemberAttachment> {
    let members = match kind {
        SubscriptMemberFunctionKind::Ref => &[false][..],
        SubscriptMemberFunctionKind::Mut => &[true],
        SubscriptMemberFunctionKind::RefMut => &[false, true],
    };
    members
        .iter()
        .map(|&is_mut_member| SubscriptMemberAttachment {
            subscript_id,
            is_mut_member,
            provenance,
            span,
        })
        .collect()
}

/// The convention of a subscript member, from its body: without `yield`, it returns a place;
/// with one that nothing but leaving its blocks follows, it yields quietly; otherwise it yields.
fn subscript_member_provenance(
    member: &ast::SubscriptMember<ast::Desugared>,
    arena: &ast::DExprArena,
) -> SubscriptMemberConvention {
    if !subscript_member_body_contains_yield(member.body, arena) {
        SubscriptMemberConvention::AddressorPlace
    } else if code_after_yield(member.body, arena).is_none() {
        SubscriptMemberConvention::YieldedQuietly
    } else {
        SubscriptMemberConvention::YieldedOnce
    }
}

/// Where code that runs after the `yield` in `expr`, which contains it, starts, if any: the
/// first statement that follows it in the innermost block on its way that has one, or the
/// expression it is under if that is not a block. A unit literal and a block of such do nothing, such as the unit that a block
/// whose last statement ends with `;` ends with.
pub(super) fn code_after_yield(expr: ast::DExprId, arena: &ast::DExprArena) -> Option<Location> {
    fn does_nothing(expr: ast::DExprId, arena: &ast::DExprArena) -> bool {
        match &arena[expr].kind {
            ast::ExprKind::Literal(_, ty) => *ty == Type::unit(),
            ast::ExprKind::Block(exprs) => exprs.iter().all(|expr| does_nothing(*expr, arena)),
            _ => false,
        }
    }
    match &arena[expr].kind {
        ast::ExprKind::Yield(_) => None,
        ast::ExprKind::Block(exprs) => {
            let Some(index) = exprs
                .iter()
                .position(|expr| subscript_member_body_contains_yield(*expr, arena))
            else {
                unreachable!("a block on the way to a `yield` contains it");
            };
            // What follows the `yield` within the statement that holds it runs first.
            code_after_yield(exprs[index], arena).or_else(|| {
                exprs[index + 1..]
                    .iter()
                    .find(|expr| !does_nothing(**expr, arena))
                    .map(|next| arena[*next].span)
            })
        }
        _ => Some(arena[expr].span),
    }
}

pub(super) fn subscript_member_body_contains_yield(
    expr: ast::DExprId,
    arena: &ast::DExprArena,
) -> bool {
    use ast::ExprKind::*;

    match &arena[expr].kind {
        Yield(_) => true,
        Abstract(_) => false,
        Let(data) => subscript_member_body_contains_yield(data.expr, arena),
        Apply(data) => {
            subscript_member_body_contains_yield(data.func, arena)
                || data
                    .args
                    .iter()
                    .any(|arg| subscript_member_body_contains_yield(*arg, arena))
        }
        NamedSubscript(data) => {
            subscript_member_body_contains_yield(data.receiver, arena)
                || data
                    .args
                    .iter()
                    .any(|arg| subscript_member_body_contains_yield(*arg, arena))
        }
        Block(exprs) | Tuple(exprs) | Array(exprs) => exprs
            .iter()
            .any(|expr| subscript_member_body_contains_yield(*expr, arena)),
        Assign(data) => {
            subscript_member_body_contains_yield(data.place, arena)
                || subscript_member_body_contains_yield(data.value, arena)
        }
        AssignOp(data) => {
            subscript_member_body_contains_yield(data.place, arena)
                || subscript_member_body_contains_yield(data.value, arena)
        }
        Project(data) => subscript_member_body_contains_yield(data.expr, arena),
        StructLiteral(data) => data
            .fields
            .iter()
            .any(|(_, expr)| subscript_member_body_contains_yield(*expr, arena)),
        Record(fields) => fields
            .iter()
            .any(|(_, expr)| subscript_member_body_contains_yield(*expr, arena)),
        FieldAccess(data) => subscript_member_body_contains_yield(data.expr, arena),
        Index(data) => {
            subscript_member_body_contains_yield(data.array, arena)
                || subscript_member_body_contains_yield(data.index, arena)
        }
        EffectsUnsafe(expr) | Return(expr) => subscript_member_body_contains_yield(*expr, arena),
        TypeAscription(data) => subscript_member_body_contains_yield(data.expr, arena),
        Match(data) => {
            subscript_member_body_contains_yield(data.cond_expr, arena)
                || data
                    .alternatives
                    .iter()
                    .any(|(_, expr)| subscript_member_body_contains_yield(*expr, arena))
                || data
                    .default
                    .is_some_and(|expr| subscript_member_body_contains_yield(expr, arena))
        }
        Loop(data) => subscript_member_body_contains_yield(data.body, arena),
        Break(data) => data
            .value
            .is_some_and(|expr| subscript_member_body_contains_yield(expr, arena)),
        PatternConstraint(data) => subscript_member_body_contains_yield(data.expr, arena),
        Literal(_, _)
        | FormattedString(_)
        | Identifier(_)
        | PropertyPath(_)
        | TraitAssociatedConst(_)
        | SetLiteral(_)
        | MapLiteral(_)
        | ForLoop(_)
        | Continue(_)
        | Error => false,
    }
}

fn module_implementation_emissions<'a>(
    source: &'a ast::DModule,
    desugared_arena: &ast::DExprArena,
    subscript_ids: &[LocalSubscriptId],
    scc: &ast::ModuleImplementationScc,
    trait_defaults: &FxHashMap<FunctionAstIndex, (TraitId, TraitMethodIndex)>,
) -> Vec<ModuleImplementationEmission<'a>> {
    scc.implementations
        .iter()
        .flat_map(|implementation| match *implementation {
            ast::ModuleImplementationAstIndex::Function(index) => {
                vec![ModuleImplementationEmission::Function {
                    function: &source.functions[index],
                    trait_default: trait_defaults.get(&index).copied(),
                }]
            }
            ast::ModuleImplementationAstIndex::SubscriptMember { subscript, member } => {
                let subscript_def = &source.subscripts[subscript];
                let member_def = &subscript_def.members[member.as_index()];
                let subscript_id = subscript_ids[subscript.as_index()];
                let provenance = subscript_member_provenance(member_def, desugared_arena);
                let projection_key = subscript_def.projection_receiver.map(|(receiver_ty, _)| {
                    ProjectionKey::nominal_for_receiver_ty(receiver_ty, subscript_def.name.0)
                        .expect("projection subscript receiver should be a named type")
                });
                subscript_member_function_kinds(subscript_def, member_def)
                    .into_iter()
                    .map(|kind| ModuleImplementationEmission::SubscriptMember {
                        subscript: subscript_def,
                        function: b(synthetic_subscript_member_function(
                            subscript_def,
                            member_def,
                            kind,
                        )),
                        kind: EmitFunctionKind::SubscriptMember {
                            subscript_id,
                            subscript_name: subscript_def.name.0,
                            projection_key,
                            member_function_kind: kind,
                            provenance,
                            requires_mutable_yield: kind != SubscriptMemberFunctionKind::Ref,
                        },
                        attachments: subscript_member_attachments(
                            subscript_id,
                            kind,
                            provenance,
                            member_def.span,
                        ),
                    })
                    .collect()
            }
        })
        .collect()
}

/// Emit HIR for the given module.
/// Optionally merge with an existing module (when compiling std).
pub fn emit_module(
    source: ast::PModule,
    parsed_arena: &PExprArena,
    module_id: ModuleId,
    module_path: ModulePath,
    others: &Modules,
    emit_from: EmitModuleFrom,
) -> Result<Module, InternalCompilationError> {
    let mut warnings = Vec::new();
    emit_module_with_capabilities(
        source,
        parsed_arena,
        module_id,
        module_path,
        others,
        emit_from,
        CompilationCapabilities::default(),
        &mut warnings,
    )
    .map_err(|failure| failure.error)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_module_with_capabilities(
    source: ast::PModule,
    parsed_arena: &PExprArena,
    module_id: ModuleId,
    module_path: ModulePath,
    others: &Modules,
    emit_from: EmitModuleFrom,
    capabilities: CompilationCapabilities,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<Module, Box<ModuleEmissionError>> {
    // A module emitted from one source is complete here. An extended module is validated by
    // whoever extends it, once all its sources are added.
    let prepared = matches!(emit_from, EmitModuleFrom::Prepared(_));
    let complete = !matches!(emit_from, EmitModuleFrom::Existing(_));
    let mut output = match emit_from {
        EmitModuleFrom::Uses(uses) => Module::from_uses(module_id, module_path, uses),
        EmitModuleFrom::Existing(module) | EmitModuleFrom::Prepared(module) => *module,
    };

    if !prepared {
        // These entry points build std or extend an internal module. Session compilation
        // prepares its environment and handles stale dependencies before reaching HIR.
        let environment = crate::compiler::environment::collect_environment(
            &output,
            Some(&source),
            parsed_arena,
            others,
            [],
        );
        debug_assert!(environment.unavailable_dependency(others).is_none());
        environment.install(&mut output);
    }

    match emit_module_contents(
        source,
        parsed_arena,
        others,
        &mut output,
        capabilities,
        warnings,
    )
    .and_then(|()| {
        debug_assert!(output.impls.pending.is_empty());
        if complete {
            // Revalidate non-overlap against the complete module.
            check_module_coherence(&output, others)
        } else {
            Ok(())
        }
    }) {
        Ok(()) => {
            super::recursion::guard_module(&mut output, others);
            Ok(output)
        }
        Err(error) => Err(Box::new(ModuleEmissionError {
            error,
            module: output,
        })),
    }
}

fn emit_module_contents(
    source: ast::PModule,
    parsed_arena: &PExprArena,
    others: &Modules,
    output: &mut Module,
    capabilities: CompilationCapabilities,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<(), InternalCompilationError> {
    // Preliminary: Make sure no name is defined multiple times.
    validate_name_uniqueness(&source)?;

    // First desugar the module.
    let (source, mut desugared_arena, mut sorted_sccs, dependencies, trait_defaults) =
        source.desugar(output, others, parsed_arena, capabilities)?;

    // This gate applies only to explicit source impls, never compiler-derived ownership glue.
    if !capabilities.allows_unsafe(output.module_id()) {
        let env = ModuleEnv::new(output, others);
        for imp in &source.impls {
            if let Some((_, trait_id)) =
                env.trait_id_with_module(&Path::single_tuple(imp.trait_name))?
                && is_value_trait(trait_id, env.trait_def(trait_id))
            {
                return Err(
                    InternalCompilationError::new_unsafe_feature_use_not_allowed(
                        UnsafeFeature::TraitImplementation(VALUE_TRAIT_NAME.into()),
                        imp.span,
                    ),
                );
            }
        }
    }

    // Pre-registration pass: for trait impls with an explicit `for ConcreteType` annotation,
    // register a stub implementation before processing any function SCCs. This allows module
    // functions to use trait methods from these impls regardless of source order.
    let mut concrete_impl_stubs: FxHashMap<ImplAstIndex, ImplStubData> = FxHashMap::default();
    for (imp_idx, imp) in source.impls.iter().enumerate() {
        if let Some(for_trait) = &imp.for_trait {
            let input_tys = for_trait.input_tys();
            let output_tys = for_trait.output_tys();
            let output_effs = for_trait.output_effs();
            let Some((trait_module_id, trait_id, trait_def)) = ({
                let module_env = ModuleEnv::new(output, others);
                module_env
                    .trait_id_with_module(&Path::single_tuple(imp.trait_name))?
                    .map(|(trait_module_id, trait_id)| {
                        (
                            trait_module_id,
                            trait_id,
                            module_env.trait_def(trait_id).clone(),
                        )
                    })
            }) else {
                continue; // Trait not found; the error will be reported in the main impl loop
            };
            let trait_def = &trait_def;
            if trait_id.module == STD_MODULE_ID && trait_def.name == VALUE_TRAIT_NAME {
                mark_type_defs_with_custom_value_impls(output, &input_tys);
            }
            if input_tys.len() != trait_def.input_type_count() as usize {
                return Err(internal_compilation_error!(WrongNumberOfArguments {
                    expected: trait_def.input_type_count() as usize,
                    expected_span: imp.trait_name.1,
                    got: input_tys.len(),
                    got_span: imp.span,
                }));
            }
            let mut stub_tys = input_tys.clone();
            stub_tys.extend(output_tys.iter().copied());
            if !collect_ty_vars(&stub_tys).is_empty()
                || !collect_effect_vars(&stub_tys).is_empty()
                || output_effs.iter().any(EffType::has_variables)
            {
                continue;
            }
            if !output_tys.is_empty() && output_tys.len() != trait_def.output_type_count() as usize
            {
                return Err(internal_compilation_error!(WrongNumberOfArguments {
                    expected: trait_def.output_type_count() as usize,
                    expected_span: imp.trait_name.1,
                    got: output_tys.len(),
                    got_span: for_trait.span,
                }));
            }
            // A stub is the contract of the impl, published before its bodies are checked. An
            // output that the header leaves unwritten is inferred from the methods, so such an
            // impl has no contract yet.
            if output_tys.is_empty() && trait_def.output_type_count() != 0 {
                continue;
            }
            if output_effs.is_empty() && trait_def.output_effect_count() != 0 {
                continue;
            }
            check_trait_impl(
                output,
                others,
                trait_id,
                trait_module_id.is_none(),
                &input_tys,
                &output_tys,
                0,
                0,
                &[],
                &GenericNames::default(),
                imp.span,
            )?;
            // Pre-allocate placeholder functions for each trait method.
            let method_defs = trait_def.instantiate_for_tys(&input_tys, &output_tys, &output_effs);
            let mut method_ids = IdVec::with_capacity(method_defs.len());
            for def in method_defs {
                // Placeholder ModuleFunction that will be replaced later.
                let module_fn = ModuleFunction::placeholder(def, None);
                method_ids.push(output.add_function_anonymous(module_fn));
            }
            // Build the trait impl and fill it with placeholders.
            let public = output.is_trait_impl_exportable(trait_id, &input_tys, others);
            let associated_const_values = {
                let solver = trait_solver_from_module!(output, others);
                associated_const_values_for_source_impl(
                    trait_id,
                    trait_def,
                    SourceAssociatedConstImpl {
                        input_tys: &input_tys,
                        output_tys: &output_tys,
                        output_effs: &output_effs,
                        ty_var_count: 0,
                        associated_consts: &imp.associated_consts,
                        span: imp.span,
                    },
                    &solver,
                )?
            };
            let associated_const_tys = trait_def.instantiate_associated_const_tys_for_tys(
                &input_tys,
                &output_tys,
                &output_effs,
            );
            let mut associated_const_names = trait_solver_from_module!(output, others)
                .impl_associated_const_names(
                    trait_id,
                    &input_tys,
                    &output_tys,
                    &output_effs,
                    0,
                    0,
                    &[],
                );
            associated_const_names.truncate(associated_const_values.len());
            let associated_const_getters = add_source_associated_const_getters(
                output,
                others,
                &associated_const_values,
                &associated_const_tys,
                &associated_const_names,
                imp.span,
            )?;
            let parents = ModuleEnv::new(output, others)
                .trait_def(trait_id)
                .parent_slots(&input_tys, &output_tys, &output_effs);
            let dictionary_value = build_dictionary_value(&method_ids, &associated_const_getters)
                .with_parents(parents);
            let dictionary_ty = output.computer_dictionary_ty(
                method_ids.as_slice(),
                associated_const_tys.iter().copied(),
            );
            let stub = TraitImpl::new(
                trait_id,
                input_tys.clone(),
                output_tys,
                output_effs,
                method_ids.clone(),
                dictionary_value,
                dictionary_ty,
                public,
                Some(imp.span),
            )
            .with_associated_const_values(associated_const_values)
            .with_associated_const_getters(associated_const_getters);
            let key = ConcreteTraitImplKey::new(trait_id, input_tys.clone());
            let id = output.impls.add_concrete_struct(key, stub);
            concrete_impl_stubs.insert(
                ImplAstIndex::from_index(imp_idx),
                ImplStubData {
                    id,
                    method_ids,
                    input_tys,
                },
            );
        }
    }

    // Temporary unelaborated HIR arena used by trait solving/defaulting paths.
    let mut solver_arena = UNodeArena::default();

    let subscript_ids = predeclare_subscripts(output, &source, others)?;

    // Keep the existing deterministic intra-SCC order used as a compatibility workaround for
    // effect tracking. Mixed function/subscript-member SCCs are intentionally included here.
    for scc in &mut sorted_sccs {
        scc.implementations.sort();
    }
    let emission = ModuleEmission {
        source: &source,
        source_functions: source
            .functions
            .iter_enumerated()
            .filter(|(id, _)| !trait_defaults.contains_key(id))
            .map(|(_, f)| (f.name.0, (f.args.len(), f.name.1)))
            .collect(),
        sccs: &sorted_sccs,
        subscript_ids: &subscript_ids,
        trait_defaults: &trait_defaults,
        concrete_impl_stubs: &concrete_impl_stubs,
        others,
        capabilities,
    };

    // Impls, and the implementation SCCs they reach, are emitted in an order where no pending
    // impl of the module can change their inference. The other SCCs see every impl.
    let schedule = ImplSchedule::new(output, &emission, &dependencies);
    let mut ctx = EmissionCtx {
        output,
        solver_arena: &mut solver_arena,
        desugared_arena: &mut desugared_arena,
    };
    schedule.run(&mut ctx, &emission, warnings)?;
    // Source Value contracts must be available before publishing generated impls: a public
    // container may need to discharge the private custom Value evidence of one of its fields.
    emit_auto_value_impls(ctx.output, ctx.solver_arena, others, &source.impls)?;
    for scc_index in (0..sorted_sccs.len()).rev() {
        if !schedule.is_helper(scc_index) {
            emission.emit_scc(&mut ctx, scc_index, warnings)?;
        }
    }
    let public_functions = source
        .functions
        .iter_enumerated()
        .filter(|(index, function)| {
            function.visibility.is_public() && !trait_defaults.contains_key(index)
        })
        .map(|(_, function)| function.name);
    let public_subscripts = source
        .subscripts
        .iter()
        .zip(&subscript_ids)
        .filter(|(subscript, _)| subscript.visibility.is_public())
        .map(|(subscript, id)| (subscript.name, *id));
    check_public_signatures(ctx.output, others, public_functions, public_subscripts)?;
    // The module's implementations all exist: the static parents of its dictionaries can be
    // selected.
    resolve_pending_parent_accessors(ctx.output, others)?;

    Ok(())
}

/// What the emission of a module's items reads.
pub(super) struct ModuleEmission<'a> {
    pub(super) source: &'a ast::DModule,
    pub(super) sccs: &'a [ast::ModuleImplementationScc],
    subscript_ids: &'a [LocalSubscriptId],
    pub(super) trait_defaults: &'a FxHashMap<FunctionAstIndex, (TraitId, TraitMethodIndex)>,
    pub(super) concrete_impl_stubs: &'a FxHashMap<ImplAstIndex, ImplStubData>,
    pub(super) others: &'a Modules,
    pub(super) capabilities: CompilationCapabilities,
    /// A typo creates no dependency on the intended function. It may still await inference.
    pub(super) source_functions: FxHashMap<Ustr, (usize, Location)>,
}

/// What the emission of a module's items writes.
pub(super) struct EmissionCtx<'a> {
    pub(super) output: &'a mut Module,
    solver_arena: &'a mut UNodeArena,
    desugared_arena: &'a mut ast::DExprArena,
}

impl ModuleEmission<'_> {
    /// Infer and emit the implementation SCC at `scc_index`.
    pub(super) fn emit_scc(
        &self,
        ctx: &mut EmissionCtx<'_>,
        scc_index: usize,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<(), InternalCompilationError> {
        let scc = &self.sccs[scc_index];
        let emissions = module_implementation_emissions(
            self.source,
            ctx.desugared_arena,
            self.subscript_ids,
            scc,
            self.trait_defaults,
        );
        let recursive_function_names = if scc.recursive {
            emissions
                .iter()
                .map(|emission| emission.function().name.0)
                .collect()
        } else {
            FxHashSet::default()
        };
        if log_enabled!(log::Level::Trace) {
            let names = emissions
                .iter()
                .map(|emission| emission.function().name.0)
                .collect::<Vec<_>>();
            log::trace!(
                "Processing circularly dependent implementations: {}",
                iterable_to_string(names, ", ")
            );
        }

        // Emit the corresponding implementation bodies.
        emit_function_group(
            ctx.output,
            ctx.solver_arena,
            || emissions.iter().map(ModuleImplementationEmission::input),
            ctx.desugared_arena,
            self,
            &recursive_function_names,
            warnings,
        )
    }

    /// Infer and register the source impl at `imp_idx`.
    pub(super) fn emit_impl(
        &self,
        ctx: &mut EmissionCtx<'_>,
        imp_idx: ImplAstIndex,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<(), InternalCompilationError> {
        let imp = &self.source.impls[imp_idx];
        let output = &mut *ctx.output;
        let others = self.others;
        let concrete_impl_stubs = self.concrete_impl_stubs;
        let desugared_arena = &mut *ctx.desugared_arena;
        let solver_arena = &mut *ctx.solver_arena;
        // Validate the function mapping.
        let module_env = ModuleEnv::new(output, others);
        let (trait_module_id, trait_id) = module_env
            .trait_id_with_module(&Path::single_tuple(imp.trait_name))?
            .ok_or_else(|| internal_compilation_error!(TraitNotFound(imp.trait_name.1)))?;
        // Snapshot once per impl emission while later phases mutate the module.
        let trait_def = module_env.trait_def(trait_id).clone();
        let trait_def_for_consts = trait_def.clone();

        // Check that all methods in the impl are part of the trait.
        let mut extra_spans = vec![];
        for func in imp.functions.iter() {
            if trait_def.method_index(func.name.0).is_none() {
                extra_spans.push(func.name.1);
            }
        }
        if !extra_spans.is_empty() {
            return Err(internal_compilation_error!(MethodsNotPartOfTrait {
                trait_ref: trait_id,
                spans: extra_spans,
            }));
        }

        // Written methods and forwarding instances share the same signature and evidence
        // checking path. Only the default's call is emitted here; its body was checked once.
        let mut missings = vec![];
        let mut functions = Vec::with_capacity(trait_def.methods.len());
        let mut defaults = Vec::with_capacity(trait_def.methods.len());
        for (index, (name, definition)) in trait_def.methods.iter_enumerated() {
            if let Some(function) = imp
                .functions
                .iter()
                .find(|function| function.name.0 == *name)
            {
                functions.push(Cow::Borrowed(function));
                defaults.push(None);
            } else if let Some(default) = &trait_def.default_methods[index] {
                let body = desugared_arena.alloc(DExpr::new(ExprKind::Block(vec![]), imp.span));
                functions.push(Cow::Owned(DModuleFunction::new(
                    Visibility::Module,
                    (*name, imp.span),
                    GenericParams::default(),
                    definition
                        .arg_names
                        .iter()
                        .map(|name| DModuleFunctionArg {
                            name: (*name, imp.span),
                            ty: None,
                            mut_binding: false,
                            written: None,
                        })
                        .collect(),
                    imp.span,
                    None,
                    vec![],
                    WhereClauseKind::Partial,
                    None,
                    vec![],
                    body,
                    imp.span,
                    None,
                )));
                defaults.push(Some(default.function));
            } else {
                missings.push(*name);
            }
        }
        if !missings.is_empty() {
            return Err(internal_compilation_error!(TraitMethodImplsMissing {
                trait_ref: trait_id,
                impl_span: imp.span,
                missings,
            }));
        }
        let functions = || {
            functions.iter().zip(&defaults).map(|(function, default)| {
                let mut input = EmitFunctionInput::normal(function);
                input.forward_default = *default;
                input
            })
        };
        let trait_ctx = EmitTraitCtx {
            trait_id,
            trait_def,
            span: imp.span,
            stub_data: concrete_impl_stubs.get(&imp_idx),
            generic_type_params: imp.generic_params.type_params(),
            implicit_type_params: &imp.implicit_type_params,
            generic_effect_param_names: imp
                .generic_params
                .effect_params()
                .iter()
                .map(|(name, _)| *name)
                .collect(),
            for_trait: imp.for_trait.as_ref(),
            impl_constraints: &imp.where_clause,
            impl_where_kind: imp.where_kind,
            impl_where_span: imp.where_span,
            writes_associated_consts: !imp.associated_consts.is_empty(),
        };
        let recursive_function_names = imp
            .function_sccs
            .iter()
            .filter(|scc| scc.recursive)
            .flat_map(|scc| {
                scc.functions
                    .iter()
                    .map(|index| imp.functions[index.as_index()].name.0)
            })
            .collect::<FxHashSet<_>>();
        let mut emit_output = emit_impl_methods(
            output,
            solver_arena,
            functions,
            desugared_arena,
            self,
            trait_ctx,
            &recursive_function_names,
            warnings,
        )?;
        let spans = |params: &[UstrSpan]| params.iter().map(|(_, span)| *span).collect();
        let header = ImplHeaderSpans {
            keyword: imp.keyword_span,
            type_params: spans(imp.generic_params.type_params()),
            effect_params: spans(imp.generic_params.effect_params()),
            where_clause: emit_output.written_where.take(),
            span: imp.header_span,
        };

        // Register the implementation if no stub was present.
        let is_concrete = emit_output.ty_var_count == 0 && emit_output.eff_var_count == 0;
        let local_impl_id = if let Some(stub_data) = concrete_impl_stubs.get(&imp_idx) {
            // The stub's contract was published before its body was checked, and other code may
            // already rely on it: body checking validates the contract and cannot change it.
            let stub = &output.impls.data[stub_data.id];
            assert_eq!(emit_output.functions, stub.methods);
            assert_eq!(emit_output.input_tys, stub_data.input_tys);
            assert_eq!(emit_output.output_tys, stub.output_tys);
            let associated_const_tys = trait_def_for_consts
                .instantiate_associated_const_tys_for_tys(
                    &emit_output.input_tys,
                    &emit_output.output_tys,
                    &emit_output.output_effs,
                );
            let new_dictionary_ty = output
                .computer_dictionary_ty(emit_output.functions.as_slice(), associated_const_tys);
            let parents = ModuleEnv::new(output, others)
                .trait_def(trait_id)
                .parent_slots(
                    &emit_output.input_tys,
                    &emit_output.output_tys,
                    &emit_output.output_effs,
                );
            let impl_data = Rc::make_mut(&mut output.impls.data)
                .get_mut(stub_data.id)
                .unwrap();
            // A method may accept wider callbacks than the trait requires; the dictionary keeps
            // the trait's contract, which differs only in effects.
            assert_eq!(
                new_dictionary_ty.map(&mut EffectErasingMapper),
                impl_data.dictionary_ty.map(&mut EffectErasingMapper)
            );
            impl_data.generic_names = emit_output.generic_names;
            let requirements = emit_output.method_requirements;
            let (captures, mut mappings) =
                dictionary_capture_plan(trait_id, &emit_output.input_tys, &requirements);
            mappings.extend((0..impl_data.associated_const_getters.len()).map(|_| vec![]));
            impl_data.dictionary_value = build_capturing_dictionary_value(
                &emit_output.functions,
                &impl_data.associated_const_getters,
                captures,
                mappings,
            )
            .with_parents(parents);
            stub_data.id
        } else {
            check_trait_impl(
                output,
                others,
                trait_id,
                trait_module_id.is_none(),
                &emit_output.input_tys,
                &emit_output.output_tys,
                emit_output.ty_var_count,
                emit_output.eff_var_count,
                &emit_output.constraints,
                &emit_output.generic_names,
                imp.span,
            )?;
            let associated_const_values = associated_const_values_for_source_impl(
                trait_id,
                &trait_def_for_consts,
                SourceAssociatedConstImpl {
                    input_tys: &emit_output.input_tys,
                    output_tys: &emit_output.output_tys,
                    output_effs: &emit_output.output_effs,
                    ty_var_count: emit_output.ty_var_count,
                    associated_consts: &imp.associated_consts,
                    span: imp.span,
                },
                &trait_solver_from_module!(output, others),
            )
            .map_err(|error| error.with_written_names(|| emit_output.generic_names.written()))?;
            let public = output.is_trait_impl_exportable(trait_id, &emit_output.input_tys, others);
            let associated_const_tys = trait_def_for_consts
                .instantiate_associated_const_tys_for_tys(
                    &emit_output.input_tys,
                    &emit_output.output_tys,
                    &emit_output.output_effs,
                );
            let mut associated_const_names = {
                // Their names write the generics of the impl by their names.
                let env = ModuleEnv::new(output, others);
                let scope = GenericScope::of_impl_variables(
                    &emit_output.generic_names,
                    emit_output.ty_var_count,
                    emit_output.eff_var_count,
                    &env,
                );
                QualifiedNameEnv::new_from_module(output, others)
                    .naming_variables_of(&scope)
                    .impl_associated_const_names(
                        trait_id,
                        &trait_def_for_consts,
                        &emit_output.input_tys,
                        &emit_output.output_tys,
                        &emit_output.output_effs,
                        emit_output.ty_var_count,
                        emit_output.eff_var_count,
                        &emit_output.constraints,
                    )
            };
            let associated_const_getters = if associated_const_values.is_empty()
                && !associated_const_tys.is_empty()
                && is_value_trait(trait_id, &trait_def_for_consts)
            {
                add_value_layout_getters(
                    output,
                    others,
                    emit_output.input_tys[0],
                    &emit_output.constraints,
                    &emit_output.evidence_plan,
                    &associated_const_names,
                    imp.span,
                )?
            } else {
                associated_const_names.truncate(associated_const_values.len());
                add_source_associated_const_getters(
                    output,
                    others,
                    &associated_const_values,
                    &associated_const_tys,
                    &associated_const_names,
                    imp.span,
                )?
            };
            output.add_emitted_impl(
                trait_id,
                emit_output,
                associated_const_values,
                associated_const_getters,
                associated_const_tys,
                public,
                Some(imp.span),
                others,
            )
        };
        Rc::make_mut(&mut output.impls.data)[local_impl_id].header = Some(header);
        let module_env = ModuleEnv::new(output, others);
        let header = output
            .impls
            .impl_header_to_string_by_id(local_impl_id, module_env);
        let header = header.strip_suffix("\n").unwrap_or_else(|| &header);
        let impl_type = if is_concrete { "Concrete" } else { "Blanket" };
        log::trace!("Emitted {impl_type} {header}");
        Ok(())
    }
}

pub(super) type PubTypeConstraintPtr = *const PubTypeConstraint;

pub(super) fn constraint_ptr(c: &PubTypeConstraint) -> PubTypeConstraintPtr {
    c as *const PubTypeConstraint
}

/// Default to `never` the type variables of `bodies` that nothing determines, such as the type of
/// the parameter of a closure that is never called. The `protected` variables are those of the
/// inference unit's signatures.
pub(super) fn default_unconstrained_types_to_never<'a>(
    ty_inf: &mut UnifiedTypeInference,
    bodies: impl IntoIterator<Item = (&'a hir::NodeArena, hir::NodeId)>,
    protected: impl IntoIterator<Item = TypeVar>,
    module_env: ModuleEnv<'_>,
) -> Result<(), InternalCompilationError> {
    // The instance of a use of a declared field is held beside the bodies.
    let field_use_vars = ty_inf.field_use_ty_vars()?;
    ty_inf.default_unconstrained_to_never(
        hir::all_unbound_ty_vars(bodies)
            .into_iter()
            .map(|(var, ctxs)| (var, ctxs.first().1))
            .chain(field_use_vars),
        protected,
        |constraint| dependent_ty_vars(constraint, module_env),
    )
}

/// The type variables that `constraint` depends on. A `Value` dictionary that the compiler derives
/// depends only on the external evidence it is built from: a function type's on none.
fn dependent_ty_vars(constraint: &PubTypeConstraint, module_env: ModuleEnv<'_>) -> Vec<TypeVar> {
    if let PubTypeConstraint::HaveTrait {
        trait_id,
        input_tys,
        output_tys,
        ..
    } = constraint
        && let [input_ty] = input_tys.as_slice()
        && output_tys.is_empty()
        && is_value_trait(*trait_id, module_env.trait_def(*trait_id))
        && let Some(evidence) = generated_value_evidence_types(*input_ty, &module_env)
    {
        return evidence.iter().flat_map(|ty| ty.inner_ty_vars()).collect();
    }
    constraint.inner_ty_vars()
}

pub(super) fn is_compiler_provided_value_constraint(
    c: &PubTypeConstraint,
    module_env: ModuleEnv<'_>,
) -> bool {
    match c {
        PubTypeConstraint::VariantPayloadLayout { .. }
        | PubTypeConstraint::VariantPayloadStorage { .. } => true,
        PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            ..
        } => {
            let trait_def = module_env.trait_def(*trait_id);
            is_compiler_provided_value_trait_application(
                *trait_id,
                trait_def,
                input_tys,
                output_tys,
                &module_env,
            )
        }
        _ => false,
    }
}

pub(super) fn first_unbound_type_in_constraints<'a>(
    constraints: impl IntoIterator<Item = &'a PubTypeConstraint>,
) -> Option<(TypeVar, Type, Location)> {
    fn in_type(ty: Type, span: Location) -> Option<(TypeVar, Type, Location)> {
        ty.inner_ty_vars().first().map(|ty_var| (*ty_var, ty, span))
    }

    for constraint in constraints {
        let span = constraint.use_site();
        match constraint {
            PubTypeConstraint::TupleAtIndexIs {
                tuple_ty,
                element_ty,
                ..
            } => {
                if let Some(unbound) = in_type(*tuple_ty, span) {
                    return Some(unbound);
                }
                if let Some(unbound) = in_type(*element_ty, span) {
                    return Some(unbound);
                }
            }
            PubTypeConstraint::ProjectionSubscriptIs { subscript_ty, .. } => {
                if let Some(unbound) = subscript_ty
                    .inner_ty_vars()
                    .first()
                    .map(|ty_var| (*ty_var, Type::subscript_type(subscript_ty.clone()), span))
                {
                    return Some(unbound);
                }
            }
            PubTypeConstraint::TypeHasVariant {
                variant_ty,
                payload_ty,
                ..
            } => {
                if let Some(unbound) = in_type(*variant_ty, span) {
                    return Some(unbound);
                }
                if let Some(unbound) = in_type(*payload_ty, span) {
                    return Some(unbound);
                }
            }
            PubTypeConstraint::VariantPayloadLayout { payload_ty, .. } => {
                if let Some(unbound) = in_type(*payload_ty, span) {
                    return Some(unbound);
                }
            }
            PubTypeConstraint::VariantPayloadStorage { variant_ty, .. } => {
                if let Some(unbound) = in_type(*variant_ty, span) {
                    return Some(unbound);
                }
            }
            PubTypeConstraint::HaveTrait {
                input_tys,
                output_tys,
                ..
            } => {
                for ty in input_tys.iter().chain(output_tys) {
                    if let Some(unbound) = in_type(*ty, span) {
                        return Some(unbound);
                    }
                }
            }
        }
    }
    None
}

pub(super) fn log_dropped_constraints_expr(
    all: &[PubTypeConstraint],
    retained: &FxHashSet<PubTypeConstraintPtr>,
    module_env: ModuleEnv,
) {
    if !log::log_enabled!(log::Level::Trace) {
        return;
    }
    if retained.len() == all.len() {
        return;
    }
    let dropped = all
        .iter()
        .filter(|c| {
            let ptr = constraint_ptr(c);
            !retained.contains(&ptr)
        })
        .map(|c| c.format_with(&module_env));
    let dropped = iterable_to_string(dropped, " ∧ ");
    log::trace!("Dropped/resolved constraints in expr: {dropped}");
}

pub(super) fn log_dropped_constraints_module(
    ctx: Ustr,
    all: &[PubTypeConstraint],
    related: &FxHashSet<PubTypeConstraintPtr>,
    retained: &FxHashSet<PubTypeConstraintPtr>,
    module_env: ModuleEnv,
) {
    if !log::log_enabled!(log::Level::Trace) {
        return;
    }
    if retained.len() == related.len() {
        return;
    }
    let dropped = all
        .iter()
        .filter(|c| {
            let ptr = constraint_ptr(c);
            related.contains(&ptr) && !retained.contains(&ptr)
        })
        .map(|c| c.format_with(&module_env));
    let dropped = iterable_to_string(dropped, " ∧ ");
    log::trace!("Dropped/resolved constraints in {ctx}: {dropped}");
}
