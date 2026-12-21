// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{iter::once, mem};

use log::log_enabled;
use ustr::ustr;

use crate::{
    FxHashMap, FxHashSet, Location, Modules,
    ast::{PExprArena, PExprId},
    compiler::{
        CompilationCapabilities,
        diagnostics::CompilationWarning,
        error::{CompilationErrorImpl, InternalCompilationError},
    },
    desugar::desugar_expr_with_empty_ctx,
    hir::{
        self, Elaborated, NodeKind, StaticCalleeMetadata, UNodeArena, UNodeId,
        borrow_checker::{array_index_members, check_elaborated_borrows},
        dictionary::DictElaborationCtx,
        elaboration::{
            elaborate_generated_functions_with_private_impls, elaborate_hir_with_warnings,
        },
        emit_functions::check_unbounds,
        emit_hir::{
            PendingModuleFunctions, PubTypeConstraintPtr, add_pending_function_anonymous,
            borrow_check_and_elaborate_pending_function, constraint_ptr,
            default_unconstrained_types_to_never, fill_node_effect_vars,
            first_unbound_type_in_constraints, log_dropped_constraints_expr,
        },
    },
    internal_compilation_error,
    module::{
        ELocalDecl, EvidenceBindingId, GENERATED_LAMBDA_PREFIX, LocalDecl, LocalDecls,
        LocalFunctionId, Module, ModuleEnv, ModuleFunction, ModuleId,
        PendingGeneratedStructuralProjectionSubscripts, Visibility,
        id::{Id, IdVec},
    },
    std::core_traits_names::VALUE_TRAIT_NAME,
    types::{
        effect_polarity::EffectVarPolarities,
        effects::EffType,
        trait_solver::{EvidencePlan, TraitSolver, trait_solver_from_module},
        r#type::{CallResultConvention, FnType, Type, TypeInstSubst},
        type_inference::{
            defaulting::{DefaultingScope, SettlementStage},
            expr::TypeInference,
            unify::UnifiedTypeInference,
        },
        type_like::TypeLike,
        type_mapper::BitmapInstantiationMapper,
        type_scheme::TypeScheme,
        typing_env::TypingEnv,
    },
};

/// Expression HIR awaiting registration as a module function.
#[derive(Debug)]
struct PendingExprEntry {
    expr: hir::ENodeId,
    ty: TypeScheme<Type>,
    locals: LocalDecls<Elaborated>,
    evidence_bindings: IdVec<EvidenceBindingId, hir::dictionary::EvidenceBinding>,
}

#[derive(Debug, Clone, Copy)]
struct ExprEmissionOptions {
    capabilities: CompilationCapabilities,
    private_impl_module: Option<ModuleId>,
}

impl PendingExprEntry {
    /// Register this expression as a private function whose leading locals are runtime arguments.
    ///
    /// Expression emission still uses a small temporary result while inference and elaboration are
    /// in progress. Published compilation results expose only the returned function identity.
    fn into_entry_with_runtime_args(
        self,
        module: &mut Module,
        runtime_arg_count: usize,
    ) -> LocalFunctionId {
        use crate::{
            containers::b,
            hir::function::{ScriptFunction, arg_conventions},
        };

        let effects = module.hir_arena[self.expr].effects.clone();
        let argument_locals = &self.locals.as_slice()[..runtime_arg_count];
        let arguments = argument_locals
            .iter()
            .map(ELocalDecl::as_fn_arg_type)
            .collect::<Vec<_>>();
        let argument_names = argument_locals
            .iter()
            .map(|local| local.name.0)
            .collect::<Vec<_>>();
        let parameter_passing = arg_conventions(&arguments, CallResultConvention::Value);
        let definition = hir::function::CallableDefinition::new(
            TypeScheme::new_infer_quantifiers_with_constraints(
                FnType::new(arguments, self.ty.ty, effects),
                self.ty.constraints,
            ),
            argument_names,
            None,
        );
        let mut function = ModuleFunction::new_elaborated(
            definition,
            b(ScriptFunction::new(self.expr, runtime_arg_count)),
            parameter_passing,
            None,
            self.locals,
        );
        function.evidence_bindings = self.evidence_bindings;
        module.add_function_with_visibility(ustr("<expr>"), function, Visibility::Module)
    }
}

fn emit_expr_unsafe_with_options(
    source: PExprId,
    parsed_arena: &PExprArena,
    module: &mut Module,
    others: &Modules,
    locals: LocalDecls,
    options: ExprEmissionOptions,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<PendingExprEntry, InternalCompilationError> {
    let mut expr_arena = UNodeArena::default();
    let entry = emit_expr_unsafe_inner(
        source,
        parsed_arena,
        module,
        others,
        locals,
        &mut expr_arena,
        options,
        warnings,
    )?;
    // The expression may have generated dictionaries whose static parents are still to select.
    super::elaboration::resolve_pending_parent_accessors(module, others)?;
    Ok(entry)
}

#[allow(clippy::too_many_arguments)]
fn emit_expr_unsafe_inner(
    source: PExprId,
    parsed_arena: &PExprArena,
    module: &mut Module,
    others: &Modules,
    mut locals: LocalDecls,
    expr_arena: &mut UNodeArena,
    options: ExprEmissionOptions,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<PendingExprEntry, InternalCompilationError> {
    let ExprEmissionOptions {
        capabilities,
        private_impl_module,
    } = options;
    // Make sure that the locals' types have no type variables in them
    assert!(
        locals
            .iter()
            .all(|local| local.ty.inner_ty_vars().is_empty()),
        "Locals passed to expression compilation must not contain type variables"
    );

    // Create a list of all available trait implementations.
    let module_env = ModuleEnv::new(module, others).with_capabilities(capabilities);
    let expr_span = parsed_arena[source].span;

    // First desugar the expression.
    let mut modules_used = FxHashSet::default();
    let (source, desugared_arena) =
        desugar_expr_with_empty_ctx(source, parsed_arena, &module_env, &mut modules_used)?;

    // Infer the expression with the existing locals.
    let initial_local_count = locals.len();
    let mut new_deps = FxHashSet::default();
    let mut lambda_functions = vec![];
    let mut pending_functions = PendingModuleFunctions::default();
    LocalDecl::assign_sequential_slots(&mut locals);
    let cur_locals = locals.ids().collect();
    let mut ty_env = TypingEnv::new(
        &mut locals,
        cur_locals,
        &mut new_deps,
        module_env,
        None,
        CallResultConvention::Value,
        None,
        vec![],
        true,
        &mut lambda_functions,
        module.functions.len() as u32,
        &desugared_arena,
        expr_arena,
        warnings,
    );
    ty_env.compilation_capabilities = capabilities;
    let mut ty_inf = TypeInference::new_empty();
    let (node_id, _) = ty_inf.infer_expr(&mut ty_env, source)?;
    let mut held_values = mem::take(&mut ty_env.held_values);
    let mut locals = mem::take(&mut locals);
    ty_inf.log_debug_constraints(module_env);
    let lambda_functions = lambda_functions
        .drain(..)
        .map(|function| {
            let id = add_pending_function_anonymous(module, &mut pending_functions, function);
            module.name_function_with_visibility(
                id,
                format!("{GENERATED_LAMBDA_PREFIX}{}", id.as_index()).into(),
                Visibility::Module,
            );
            id
        })
        .collect::<Vec<_>>();
    module.deps.extend(new_deps);
    module.deps.extend(modules_used);

    // Perform the unification.
    let mut solver = trait_solver_from_module!(module, others);
    if let Some(module_id) = private_impl_module {
        solver.allow_private_impls_from(module_id);
    }
    let pattern_names = mem::take(&mut ty_inf.pattern_names);
    let mut ty_inf = ty_inf.unify(&mut solver, expr_arena)?;
    ty_inf.prepare_type_bounds()?;
    let generated = solver.finish().commit(
        &mut module.functions,
        &mut module.def_table,
        &mut pending_functions,
    );
    elaborate_generated_functions_with_private_impls(
        module,
        others,
        &mut pending_functions,
        generated,
        private_impl_module,
    )?;
    let module_env = ModuleEnv::new(module, others);
    ty_inf.log_debug_substitution_tables(module_env);
    ty_inf.log_debug_constraints(module_env);

    // Resolve local-storage decisions before defaulting so only finalized ownership semantics add `Value`.
    let value_trait_id = module_env.expect_std_trait_id(VALUE_TRAIT_NAME);
    for lambda_id in lambda_functions.iter() {
        let descr = pending_functions
            .get_mut(lambda_id)
            .expect("expected pending function body");
        ty_inf.resolve_body_and_activate_value_constraints(
            &mut descr.code.arena,
            descr.code.entry_node_id,
            &mut descr.locals,
            &mut descr.code.held_values,
            SettlementStage::BeforeDefaulting,
            value_trait_id,
            module_env,
        )?;
    }
    ty_inf.resolve_body_and_activate_value_constraints(
        expr_arena,
        node_id,
        &mut locals,
        &mut held_values,
        SettlementStage::BeforeDefaulting,
        value_trait_id,
        module_env,
    )?;

    // Default constraints into the unification tables (pre-substitution).
    // For expressions, iterate defaulting and re-solving to a fixed point.
    {
        let node_ty = ty_inf.substitute_in_type(expr_arena[node_id].ty)?;
        let mut solver = trait_solver_from_module!(module, others);
        if let Some(module_id) = private_impl_module {
            solver.allow_private_impls_from(module_id);
        }
        let orphan_constraints = ty_inf.remaining_constraints().to_vec();
        let unit_variant_seed_tys =
            UnifiedTypeInference::collect_unit_variant_seed_types(expr_arena, node_id);
        let scope = DefaultingScope::from_constraints(&orphan_constraints)
            .with_expr_root_ty(node_ty)
            .with_unit_variant_seed_tys(unit_variant_seed_tys);
        ty_inf.resolve_defaults_to_fixed_point(&scope, &mut solver, expr_arena)?;
        ty_inf.finalize_type_bounds(&mut solver, expr_arena)?;
        let generated = solver.finish().commit(
            &mut module.functions,
            &mut module.def_table,
            &mut pending_functions,
        );
        elaborate_generated_functions_with_private_impls(
            module,
            others,
            &mut pending_functions,
            generated,
            private_impl_module,
        )?;
        let module_env = ModuleEnv::new(module, others);
        for lambda_id in &lambda_functions {
            let descr = pending_functions
                .get_mut(lambda_id)
                .expect("pending lambda body");
            ty_inf.resolve_body_and_activate_value_constraints(
                &mut descr.code.arena,
                descr.code.entry_node_id,
                &mut descr.locals,
                &mut descr.code.held_values,
                SettlementStage::Published,
                value_trait_id,
                module_env,
            )?;
        }
        ty_inf.resolve_body_and_activate_value_constraints(
            expr_arena,
            node_id,
            &mut locals,
            &mut held_values,
            SettlementStage::Published,
            value_trait_id,
            module_env,
        )?;
        let mut solver = trait_solver_from_module!(module, others);
        if let Some(module_id) = private_impl_module {
            solver.allow_private_impls_from(module_id);
        }
        ty_inf.finalize_type_bounds(&mut solver, expr_arena)?;
        ty_inf.resolve_defaults_to_fixed_point(&scope, &mut solver, expr_arena)?;
        ty_inf.finish_type_bounds(&mut solver, expr_arena)?;
        let generated = solver.finish().commit(
            &mut module.functions,
            &mut module.def_table,
            &mut pending_functions,
        );
        elaborate_generated_functions_with_private_impls(
            module,
            others,
            &mut pending_functions,
            generated,
            private_impl_module,
        )?;
    }
    ty_inf.close_modes();
    pattern_names.check(&mut ty_inf, warnings);

    // A type variable of the body or its lambdas that nothing determines defaults to `never`; the
    // expression's own type stays checked, as it is the result.
    {
        let node_ty = ty_inf.substitute_in_type(expr_arena[node_id].ty)?;
        let bodies = once((&*expr_arena, node_id)).chain(lambda_functions.iter().map(|id| {
            let pending = &pending_functions[id];
            (&pending.code.arena, pending.code.entry_node_id)
        }));
        default_unconstrained_types_to_never(
            &mut ty_inf,
            bodies,
            node_ty.inner_ty_vars(),
            ModuleEnv::new(module, others),
        )?;
    }

    // An expression is not generalized over effects it only performs: they and the effects of
    // its body take their least solution.
    let node_ty = ty_inf.substitute_in_type(expr_arena[node_id].ty)?;
    let mut polarities = EffectVarPolarities::default();
    polarities.visit(node_ty, true);
    let positive_only_effect_vars = polarities.positive_only();
    let mut observable_effect_vars = node_ty.inner_effect_vars();
    observable_effect_vars.retain(|var| !positive_only_effect_vars.contains(var));
    ty_inf.minimize_unobservable_effects(observable_effect_vars)?;
    ty_inf.finalize_effects()?;

    // Substitute everything using ty_inf (single pass, includes all defaults).
    ty_inf.substitute_in_node(expr_arena, node_id)?;
    // The uses of declared fields that this inference made, for the expression and for each
    // of its lambdas: they follow the types of the nodes from here on.
    let mut evidence_plan = EvidencePlan::default();
    evidence_plan.record_field_uses(&ty_inf);
    evidence_plan.substitute(&mut ty_inf)?;
    for lambda_id in lambda_functions.iter() {
        let descr = pending_functions
            .get_mut(lambda_id)
            .expect("expected pending function body");
        descr.evidence_plan.record_field_uses(&ty_inf);
        ty_inf.substitute_in_pending_module_function(descr)?;
        module.functions[*lambda_id].definition = descr.definition.clone();
    }
    ty_inf.substitute_in_local_decls_in_place(&mut locals.as_mut_slice()[initial_local_count..])?;

    // Take final substituted constraints.
    let module_env = ModuleEnv::new(module, others);
    ty_inf.log_debug_constraints(module_env);
    ty_inf.normalize_remaining_constraints()?;
    let all_constraints = ty_inf.take_constraints();

    // Compute quantifiers from the node type and remaining constraints.
    let node_ty = expr_arena[node_id].ty;
    let mut quantifiers = TypeScheme::list_ty_vars(&node_ty, all_constraints.iter());

    // Check for unbound type variables, including in the lambdas.
    let unbound = hir::all_unbound_ty_vars(once((&*expr_arena, node_id)).chain(
        lambda_functions.iter().map(|id| {
            let pending = &pending_functions[id];
            (&pending.code.arena, pending.code.entry_node_id)
        }),
    ));
    let uninstantiated_unbound = check_unbounds(unbound, &quantifiers, &module_env)?;

    // Apply unbound→Never fixup if needed.
    let fixup_subst: (TypeInstSubst, FxHashMap<_, _>) = (
        uninstantiated_unbound
            .iter()
            .map(|v| (*v, Type::never()))
            .collect(),
        FxHashMap::default(),
    );
    if !fixup_subst.0.is_empty() {
        let mut mapper = BitmapInstantiationMapper::new(&fixup_subst);
        hir::instantiate_node_in_place(expr_arena, node_id, &mut mapper);
        evidence_plan.instantiate_in_place(&mut mapper);
        for lambda_id in lambda_functions.iter() {
            let descr = &mut module.functions[*lambda_id];
            descr.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.map(&mut mapper);
            let pending = pending_functions
                .get_mut(lambda_id)
                .expect("expected pending function body");
            pending.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.clone();
            hir::instantiate_node_in_place(
                &mut pending.code.arena,
                pending.code.entry_node_id,
                &mut mapper,
            );
            pending.evidence_plan.instantiate_in_place(&mut mapper);
            for local in &mut pending.locals {
                local.ty = local.ty.map(&mut mapper);
            }
        }
        for local in locals.iter_mut().skip(initial_local_count) {
            local.ty = local.ty.map(&mut mapper);
        }
        quantifiers.retain(|v| !uninstantiated_unbound.contains(v));
    }

    // Filter solved constraints.
    let mut solver = trait_solver_from_module!(module, others);
    if let Some(module_id) = private_impl_module {
        solver.allow_private_impls_from(module_id);
    }
    let mut drop_subst = fixup_subst;
    let mut constraints: Vec<_> = all_constraints
        .iter()
        .filter_map(|constraint| {
            constraint
                .instantiate_and_drop_if_solved(&mut drop_subst, &mut solver, expr_arena)
                .transpose()
        })
        .collect::<Result<_, _>>()?;
    // Loop to drop constraints that become solved due to output type resolution.
    let mut progress = true;
    while progress {
        progress = false;
        let mut new_constraints = Vec::new();
        for constraint in constraints.iter() {
            if let Some(new_constraint) = constraint.instantiate_and_drop_if_solved(
                &mut drop_subst,
                &mut solver,
                expr_arena,
            )? {
                new_constraints.push(new_constraint);
            } else {
                progress = true;
            }
        }
        constraints = new_constraints;
    }
    quantifiers.retain(|ty_var| !drop_subst.0.contains_key(ty_var));
    if !drop_subst.0.is_empty() {
        let mut mapper = BitmapInstantiationMapper::new(&drop_subst);
        hir::instantiate_node_in_place(expr_arena, node_id, &mut mapper);
        evidence_plan.instantiate_in_place(&mut mapper);
        for lambda_id in lambda_functions.iter() {
            let descr = &mut module.functions[*lambda_id];
            descr.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.map(&mut mapper);
            let pending = pending_functions
                .get_mut(lambda_id)
                .expect("expected pending function body");
            pending.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.clone();
            hir::instantiate_node_in_place(
                &mut pending.code.arena,
                pending.code.entry_node_id,
                &mut mapper,
            );
            pending.evidence_plan.instantiate_in_place(&mut mapper);
            for local in &mut pending.locals {
                local.ty = local.ty.map(&mut mapper);
            }
        }
        for local in locals.iter_mut().skip(initial_local_count) {
            local.ty = local.ty.map(&mut mapper);
        }
    }
    for lambda_id in lambda_functions.iter() {
        let descr = &mut module.functions[*lambda_id];
        descr.definition.ty_scheme.ty_quantifiers = quantifiers.clone();
        descr.definition.ty_scheme.eff_quantifiers =
            descr.definition.ty_scheme.ty.input_effect_vars();
        descr.definition.ty_scheme.constraints = constraints.clone();
        pending_functions
            .get_mut(lambda_id)
            .expect("expected pending function body")
            .definition = descr.definition.clone();
    }
    let generated = solver.finish().commit(
        &mut module.functions,
        &mut module.def_table,
        &mut pending_functions,
    );
    elaborate_generated_functions_with_private_impls(
        module,
        others,
        &mut pending_functions,
        generated,
        private_impl_module,
    )?;

    // Log dropped constraints.
    if log_enabled!(log::Level::Trace) {
        let module_env = ModuleEnv::new(module, others);
        let retained_ptrs: FxHashSet<PubTypeConstraintPtr> =
            constraints.iter().map(constraint_ptr).collect();
        log_dropped_constraints_expr(&all_constraints, &retained_ptrs, module_env);
    }

    // Normalize the type scheme.
    let node_ty = expr_arena[node_id].ty;
    // Effect variables that the value only performs take their least solution, as for functions.
    let mut polarities = EffectVarPolarities::default();
    polarities.visit(node_ty, true);
    let positive_only_effect_vars = polarities.positive_only();
    let mut effect_quantifiers = node_ty.inner_effect_vars();
    effect_quantifiers.retain(|var| !positive_only_effect_vars.contains(var));
    let mut scheme_effect_vars = effect_quantifiers.clone();
    for constraint in &constraints {
        constraint.fill_with_inner_effect_vars(&mut scheme_effect_vars);
    }
    let mut ty_scheme = TypeScheme {
        ty: node_ty,
        eff_quantifiers: effect_quantifiers,
        ty_quantifiers: quantifiers,
        constraints,
    };
    let mut subst = ty_scheme.normalize();

    // The other effect variables of the expression, including its own effects, are not
    // observable from its scheme: they take their least solution, the pure row.
    let mut body_effect_vars = FxHashSet::default();
    fill_node_effect_vars(expr_arena, node_id, &mut body_effect_vars);
    for local in locals.iter().skip(initial_local_count) {
        local.ty.fill_with_inner_effect_vars(&mut body_effect_vars);
    }
    for var in body_effect_vars {
        if !scheme_effect_vars.contains(&var) {
            subst.1.entry(var).or_insert_with(EffType::empty);
        }
    }

    // Substitute the normalized types in the node, effects and locals.
    let mut mapper = BitmapInstantiationMapper::new(&subst);
    hir::instantiate_node_in_place(expr_arena, node_id, &mut mapper);
    evidence_plan.instantiate_in_place(&mut mapper);
    for lambda_id in lambda_functions.iter() {
        let descr = &mut module.functions[*lambda_id];
        descr.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.map(&mut mapper);
        let pending = pending_functions
            .get_mut(lambda_id)
            .expect("expected pending function body");
        pending.definition.ty_scheme.ty = descr.definition.ty_scheme.ty.clone();
        hir::instantiate_node_in_place(
            &mut pending.code.arena,
            pending.code.entry_node_id,
            &mut mapper,
        );
        pending.evidence_plan.instantiate_in_place(&mut mapper);
        for local in &mut pending.locals {
            local.ty = local.ty.map(&mut mapper);
        }
    }
    ty_scheme.ty = ty_scheme.ty.map(&mut mapper);
    for local in locals.iter_mut().skip(initial_local_count) {
        local.ty = local.ty.map(&mut mapper);
    }
    drop(mapper);

    if let Err(error) = validate_safe_expr_type_scheme(&ty_scheme, expr_span) {
        if let CompilationErrorImpl::UnboundTypeVar { ty_var, .. } = &*error
            && let Some(span) =
                unresolved_index_span(expr_arena, node_id, Type::variable(*ty_var), others)
        {
            return Err(internal_compilation_error!(UnboundIndexElement { span }));
        }
        return Err(error);
    }

    // Do borrow checking and dictionary elaboration.
    let dicts = ty_scheme.extra_parameters(ModuleEnv::new(module, others));
    let generated_projection_subscripts =
        PendingGeneratedStructuralProjectionSubscripts::new(module);
    let mut solver = trait_solver_from_module!(module, &others);
    if let Some(module_id) = private_impl_module {
        solver.allow_private_impls_from(module_id);
    }
    let mut ctx = DictElaborationCtx::new_with_generated_projection_subscripts(
        &dicts,
        None,
        &mut solver,
        generated_projection_subscripts,
    );
    ctx.set_evidence_plan(evidence_plan);
    let elaborated = elaborate_hir_with_warnings(
        expr_arena,
        node_id,
        &mut module.hir_arena,
        &mut ctx,
        locals,
        warnings,
    )?;
    let evidence_bindings = ctx.evidence_bindings.clone();
    let expr = elaborated.root;
    check_elaborated_borrows(&module.hir_arena, expr, &elaborated.locals, others)?;
    for lambda_id in lambda_functions.iter() {
        let function_slot = &mut module.functions[*lambda_id];
        borrow_check_and_elaborate_pending_function(
            function_slot,
            &mut module.hir_arena,
            &mut pending_functions,
            &mut ctx,
            *lambda_id,
            warnings,
        )?;
    }
    let generated_projection_subscripts = ctx.take_generated_projection_subscripts();
    let generated = solver.finish().commit(
        &mut module.functions,
        &mut module.def_table,
        &mut pending_functions,
    );
    if let Some(generated_projection_subscripts) = generated_projection_subscripts {
        generated_projection_subscripts.commit(module, others);
    }
    elaborate_generated_functions_with_private_impls(
        module,
        others,
        &mut pending_functions,
        generated,
        private_impl_module,
    )?;
    for lambda_id in lambda_functions {
        module.functions[lambda_id].refresh_debug_info();
    }

    Ok(PendingExprEntry {
        expr,
        ty: ty_scheme,
        locals: elaborated.locals,
        evidence_bindings,
    })
}

/// Emit HIR for an expression, failing if there are any unbound type variables or constraints.
/// If the expression imports functions from the module graph, the module's imports are updated.
pub(crate) fn emit_expr_entry_with_capabilities(
    source: PExprId,
    parsed_arena: &PExprArena,
    module: &mut Module,
    others: &Modules,
    locals: LocalDecls,
    capabilities: CompilationCapabilities,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<LocalFunctionId, InternalCompilationError> {
    let first_function = module.function_count();
    let pending = emit_expr_with_options(
        source,
        parsed_arena,
        module,
        others,
        locals,
        ExprEmissionOptions {
            capabilities,
            private_impl_module: None,
        },
        warnings,
    )?;
    let entry = pending.into_entry_with_runtime_args(module, 0);
    super::recursion::guard_functions_from(module, others, first_function);
    Ok(entry)
}

/// Emit an expression with privileged access to one foreign module's private trait impls.
pub(crate) fn emit_expr_entry_with_private_impls(
    source: PExprId,
    parsed_arena: &PExprArena,
    module: &mut Module,
    others: &Modules,
    locals: LocalDecls,
    capabilities: CompilationCapabilities,
    private_impl_module: ModuleId,
) -> Result<LocalFunctionId, InternalCompilationError> {
    let runtime_arg_count = locals.len();
    let mut warnings = Vec::new();
    let first_function = module.function_count();
    let pending = emit_expr_with_options(
        source,
        parsed_arena,
        module,
        others,
        locals,
        ExprEmissionOptions {
            capabilities,
            private_impl_module: Some(private_impl_module),
        },
        &mut warnings,
    )?;
    let entry = pending.into_entry_with_runtime_args(module, runtime_arg_count);
    super::recursion::guard_functions_from(module, others, first_function);
    Ok(entry)
}

fn emit_expr_with_options(
    source: PExprId,
    parsed_arena: &PExprArena,
    module: &mut Module,
    others: &Modules,
    locals: LocalDecls,
    options: ExprEmissionOptions,
    warnings: &mut Vec<CompilationWarning>,
) -> Result<PendingExprEntry, InternalCompilationError> {
    let span = parsed_arena[source].span;
    let PendingExprEntry {
        ty,
        expr,
        locals,
        evidence_bindings,
    } = emit_expr_unsafe_with_options(
        source,
        parsed_arena,
        module,
        others,
        locals,
        options,
        warnings,
    )
    // A limit exceeded where no source span is known is reported at the expression.
    .map_err(|error| error.locate_limit(span))?;
    validate_safe_expr_type_scheme(&ty, span)?;
    Ok(PendingExprEntry {
        ty,
        expr,
        locals,
        evidence_bindings,
    })
}

/// The HIR and the expression scheme now use the same normalized variables.
/// Only point at a unique access whose entire element type is unresolved.
/// A variable inside a record or a function may have an unrelated origin.
fn unresolved_index_span(
    arena: &UNodeArena,
    root: UNodeId,
    unresolved: Type,
    modules: &Modules,
) -> Option<Location> {
    let members = array_index_members(modules);
    let mut pending = vec![root];
    let mut found = None;
    while let Some(id) = pending.pop() {
        let node = &arena[id];
        if node.ty == unresolved
            && let NodeKind::StaticApply(call) = &node.kind
            && call
                .function
                .functions()
                .any(|id| members.contains(&Some(id)))
        {
            if found.is_some_and(|span| span != node.span) {
                return None;
            }
            found = Some(node.span);
        }
        pending.extend(node.kind.child_node_ids());
    }
    found
}

fn validate_safe_expr_type_scheme(
    ty: &TypeScheme<Type>,
    span: Location,
) -> Result<(), InternalCompilationError> {
    let ty_vars = ty.ty.inner_ty_vars();
    if !ty_vars.is_empty() {
        return Err(internal_compilation_error!(UnboundTypeVar {
            ty_var: ty_vars[0],
            ty: ty.ty,
            span,
        }));
    }
    if let Some((ty_var, ty, span)) = first_unbound_type_in_constraints(ty.constraints.iter()) {
        return Err(internal_compilation_error!(UnboundTypeVar {
            ty_var,
            ty,
            span
        }));
    }
    if !ty.constraints.is_empty() {
        return Err(internal_compilation_error!(UnresolvedConstraints {
            constraints: ty.constraints.clone(),
            span,
        }));
    }
    Ok(())
}
