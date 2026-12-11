// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{borrow::Borrow, mem, slice::from_ref};

use itertools::Itertools;
use ustr::Ustr;

use super::{
    selection::SelectionPhase,
    substitution::InstSubst,
    unify::{FieldAnswer, UnifiedTypeInference},
};
use crate::{
    FxHashMap, FxHashSet,
    ast::UnnamedArg,
    compiler::error::InternalCompilationError,
    containers::b,
    hir::{
        self, FieldAccessTakes, FnInstData, NodeArena, NodeId, NodeKind, StaticCallee,
        borrow_checker::{
            BorrowContext, argument_snapshots, bound_place_needs_snapshot, call_arguments,
        },
        function::arg_convention,
    },
    module::{
        FunctionId, LocalDecl, LocalDeclId, ModuleEnv, PendingTakeLocalValueMode, ProjectionIndex,
        SubscriptMemberKind, TraitId, id::Id, subscript_result_convention,
    },
    parser::location::Location,
    std::{
        core_traits_names::{NUM_TRAIT_NAME, VALUE_TRAIT_NAME},
        value::{
            dynamic_product_member_layouts, generated_value_evidence_types,
            generated_value_storage_constraints, value_type_needs_layout_witness,
        },
    },
    types::{
        mutability::MutType,
        trait_solver::{DeclaredFieldUse, TraitSolver, TraitSolverProbe},
        r#type::{ArgumentId, CallImplType, CallResultConvention, FnType, Type, TypeKind, TypeVar},
        type_like::TypeLike,
        type_mapper::BitmapInstantiationMapper,
        type_scheme::PubTypeConstraint,
        typing_env::{HeldValue, LateFact, SlideFailure},
    },
};

/// When the bodies are settled: before defaults are taken, when some of what settlement waits
/// for may not be known yet, or once types are published, when all of it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SettlementStage {
    BeforeDefaulting,
    Published,
}

/// A transitive boundary over public constraints, defined by seed type variables.
#[derive(Debug, Clone, Default)]
pub struct ConstraintBoundary {
    seed_ty_vars: Vec<TypeVar>,
}

impl ConstraintBoundary {
    pub fn from_seed_ty_vars(seed_ty_vars: impl IntoIterator<Item = TypeVar>) -> Self {
        Self {
            seed_ty_vars: seed_ty_vars.into_iter().unique().collect(),
        }
    }

    pub fn from_constraints(constraints: &[PubTypeConstraint]) -> Self {
        Self::from_seed_ty_vars(
            constraints
                .iter()
                .flat_map(|constraint| constraint.inner_ty_vars()),
        )
    }

    fn accessible_constraint_indices<C: Borrow<PubTypeConstraint>>(
        &self,
        constraints: &[C],
    ) -> FxHashSet<usize> {
        if self.seed_ty_vars.is_empty() {
            return FxHashSet::default();
        }

        let mut reached: FxHashSet<_> = self.seed_ty_vars.iter().copied().collect();
        let mut ins = FxHashSet::default();
        loop {
            let count = ins.len();
            for (index, constraint) in constraints.iter().enumerate() {
                let constraint = constraint.borrow();
                if !ins.contains(&index)
                    && reaching_ty_vars(constraint)
                        .iter()
                        .any(|var| reached.contains(var))
                {
                    ins.insert(index);
                    reached.extend(constraint.inner_ty_vars());
                }
            }
            if ins.len() == count {
                return ins;
            }
        }
    }

    pub fn accessible_constraints<'a, C: Borrow<PubTypeConstraint>>(
        &self,
        constraints: &'a [C],
    ) -> Vec<&'a PubTypeConstraint> {
        let indices = self.accessible_constraint_indices(constraints);
        constraints
            .iter()
            .enumerate()
            .filter(|(index, _)| indices.contains(index))
            .map(|(_, constraint)| Borrow::<PubTypeConstraint>::borrow(constraint))
            .collect()
    }

    pub fn inaccessible_constraints<'a, C: Borrow<PubTypeConstraint>>(
        &self,
        constraints: &'a [C],
    ) -> Vec<&'a PubTypeConstraint> {
        let indices = self.accessible_constraint_indices(constraints);
        constraints
            .iter()
            .enumerate()
            .filter(|(index, _)| !indices.contains(index))
            .map(|(_, constraint)| Borrow::<PubTypeConstraint>::borrow(constraint))
            .collect()
    }

    fn owned_accessible_constraints<C: Borrow<PubTypeConstraint>>(
        &self,
        constraints: &[C],
    ) -> Vec<PubTypeConstraint> {
        self.accessible_constraints(constraints)
            .into_iter()
            .cloned()
            .collect()
    }

    pub fn owned_inaccessible_constraints<C: Borrow<PubTypeConstraint>>(
        &self,
        constraints: &[C],
    ) -> Vec<PubTypeConstraint> {
        self.inaccessible_constraints(constraints)
            .into_iter()
            .cloned()
            .collect()
    }
}

/// Semantic inputs for boundary-aware post-unification defaulting.
#[derive(Debug, Clone, Default)]
pub struct DefaultingScope {
    boundary: ConstraintBoundary,
    /// Whether the scope is the constraints that `boundary` does not reach, rather than those it
    /// reaches.
    beyond_boundary: bool,
    expr_root_ty: Option<Type>,
    unit_variant_seed_tys: Vec<Type>,
}

impl DefaultingScope {
    pub(crate) fn is_empty(&self) -> bool {
        !self.beyond_boundary
            && self.boundary.seed_ty_vars.is_empty()
            && self.expr_root_ty.is_none()
            && self.unit_variant_seed_tys.is_empty()
    }

    pub fn from_constraints(constraints: &[PubTypeConstraint]) -> Self {
        Self {
            boundary: ConstraintBoundary::from_constraints(constraints),
            ..Self::default()
        }
    }

    /// The constraints that the variables of a signature do not reach, at every round: as a
    /// constraint reaches its variables only from those that determine them, one that the
    /// signature does not reach can still hold some of its variables, which must not default.
    pub fn beyond_signature(sig_ty_vars: impl IntoIterator<Item = TypeVar>) -> Self {
        Self {
            boundary: ConstraintBoundary::from_seed_ty_vars(sig_ty_vars),
            beyond_boundary: true,
            ..Self::default()
        }
    }

    pub fn with_expr_root_ty(mut self, expr_root_ty: Type) -> Self {
        self.expr_root_ty = Some(expr_root_ty);
        self
    }

    pub fn with_unit_variant_seed_tys(
        mut self,
        unit_variant_seed_tys: impl IntoIterator<Item = Type>,
    ) -> Self {
        self.unit_variant_seed_tys = unit_variant_seed_tys.into_iter().unique().collect();
        self
    }

    fn boundary_constraints(
        &self,
        inference: &mut UnifiedTypeInference,
    ) -> Result<Vec<PubTypeConstraint>, InternalCompilationError> {
        let seeds = self
            .boundary
            .seed_ty_vars
            .iter()
            .flat_map(|var| inference.lookup_type_var(*var).inner_ty_vars())
            .collect::<Vec<_>>();
        let boundary = inference.constraint_boundary(seeds)?;
        let constraints = inference.linking_constraints()?;
        Ok(if self.beyond_boundary {
            boundary.owned_inaccessible_constraints(&constraints)
        } else {
            boundary.owned_accessible_constraints(&constraints)
        })
    }

    fn unit_default_constraints(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        boundary_constraints: &[PubTypeConstraint],
    ) -> Result<Vec<PubTypeConstraint>, InternalCompilationError> {
        let mut unit_variant_seed_ty_vars = Vec::new();
        for seed_ty in &self.unit_variant_seed_tys {
            unit_variant_seed_ty_vars.extend(ty_inf.substitute_in_type(*seed_ty)?.inner_ty_vars());
        }
        let unit_variant_seed_ty_vars: Vec<_> =
            unit_variant_seed_ty_vars.into_iter().unique().collect();
        if unit_variant_seed_ty_vars.is_empty() {
            return Ok(Vec::new());
        }

        let unit_boundary = ty_inf.constraint_boundary(unit_variant_seed_ty_vars)?;
        Ok(if boundary_constraints.is_empty() {
            unit_boundary.owned_accessible_constraints(&ty_inf.linking_constraints()?)
        } else {
            unit_boundary.owned_accessible_constraints(boundary_constraints)
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct DefaultingProgressKey {
    unresolved_expr_var_count: usize,
    boundary_constraint_var_count: usize,
    variable_solutions: Vec<Type>,
    retained_bound_count: usize,
}

/// The type variables of `constraint` that determine its other ones. A record's type determines
/// its fields' but not conversely, so `B: { mass: A }` does not tie `B` to a signature that holds
/// only `A`, and `A` is not free to default while `B` is unknown. The same holds for a tuple and
/// its elements and for a trait's inputs and outputs. All the variables of a variant constraint
/// determine each other, as variants have their own defaulting.
/// Whether how the call `kind` passes its arguments is decided once types are solved: a call
/// through a value, or of the member of a subscript that an access takes.
fn passing_waits_for_types(kind: &NodeKind) -> bool {
    match kind {
        NodeKind::FunctionApply(_) | NodeKind::SubscriptApply(_) => true,
        NodeKind::StaticApply(app) => matches!(app.function, StaticCallee::SubscriptMember(_)),
        _ => false,
    }
}

fn determining_ty_vars(constraint: &PubTypeConstraint) -> Vec<TypeVar> {
    match constraint {
        PubTypeConstraint::TupleAtIndexIs { tuple_ty, .. } => tuple_ty.inner_ty_vars(),
        PubTypeConstraint::ProjectionSubscriptIs { subscript_ty, .. } => {
            subscript_ty.receiver_ty().inner_ty_vars()
        }
        PubTypeConstraint::HaveTrait { input_tys, .. } => input_tys
            .iter()
            .flat_map(|ty| ty.inner_ty_vars())
            .unique()
            .collect(),
        PubTypeConstraint::TypeHasVariant { .. }
        | PubTypeConstraint::VariantPayloadLayout { .. }
        | PubTypeConstraint::VariantPayloadStorage { .. } => constraint.inner_ty_vars(),
    }
}

/// The type variables from which `constraint` reaches its other ones for defaulting: its
/// [`determining_ty_vars`], or all of them once its determining types are known.
fn reaching_ty_vars(constraint: &PubTypeConstraint) -> Vec<TypeVar> {
    let determining = determining_ty_vars(constraint);
    if determining.is_empty() {
        constraint.inner_ty_vars()
    } else {
        determining
    }
}

/// Whether `constraint` ties its type variables together for defaulting: it is not one of the
/// `derived` `Value` applications, which hold whenever their leaves do.
fn links(derived: &FxHashSet<(TraitId, Type)>, constraint: &PubTypeConstraint) -> bool {
    match constraint {
        PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            ..
        } if input_tys.len() == 1 => !derived.contains(&(*trait_id, input_tys[0])),
        _ => true,
    }
}

/// Whether every type that implements `trait_id` implements `implied` too, as one of its parents
/// or `where` requirements on the same `Self`, transitively.
fn trait_implies_on_self(trait_id: TraitId, implied: TraitId, solver: &TraitSolver<'_>) -> bool {
    if trait_id == implied {
        return true;
    }
    let trait_def = solver.trait_def(trait_id);
    if trait_def.parent_constraints.is_empty() && trait_def.constraints.is_empty() {
        return false;
    }
    let mut pending = vec![trait_id];
    let mut seen = FxHashSet::default();
    while let Some(trait_id) = pending.pop() {
        if trait_id == implied {
            return true;
        }
        if !seen.insert(trait_id) {
            continue;
        }
        let self_ty = Type::variable_id(0);
        let trait_def = solver.trait_def(trait_id);
        pending.extend(
            trait_def
                .parent_constraints
                .iter()
                .chain(&trait_def.constraints)
                .filter_map(|parent| match parent {
                    PubTypeConstraint::HaveTrait {
                        trait_id,
                        input_tys,
                        ..
                    } if input_tys.first() == Some(&self_ty) => Some(*trait_id),
                    _ => None,
                }),
        );
    }
    false
}

impl UnifiedTypeInference {
    /// The remaining constraints that tie their type variables together for defaulting: all but
    /// the compiler-derived `Value` applications whose leaves are requirements of their own, as
    /// `Value<(T, B)>` beside `Value<T>` and `Value<B>`. Such an application holds whenever its
    /// leaves do, so a variable that only it ties to another is free to default on its own.
    pub(crate) fn linking_constraints(
        &mut self,
    ) -> Result<Vec<&PubTypeConstraint>, InternalCompilationError> {
        let derived = self.derived_value_applications()?;
        Ok(self
            .remaining_ty_constraints
            .iter()
            .filter(|constraint| links(&derived, constraint))
            .collect())
    }

    /// The derived `Value` applications of [`Self::linking_constraints`], as they are now.
    fn derived_value_applications(
        &mut self,
    ) -> Result<FxHashSet<(TraitId, Type)>, InternalCompilationError> {
        (0..self.derived_value_applications.len())
            .map(|index| {
                let (trait_id, ty) = self.derived_value_applications[index];
                Ok((trait_id, self.normalize_type(ty)?))
            })
            .collect()
    }

    /// Signature reachability includes retained subtype relations as well as
    /// public obligations. Otherwise delaying publication makes a generic
    /// variable appear orphaned and eligible for numeric defaulting.
    ///
    /// A constraint reaches its variables only from its [`reaching_ty_vars`].
    pub(crate) fn constraint_boundary(
        &mut self,
        seeds: impl IntoIterator<Item = TypeVar>,
    ) -> Result<ConstraintBoundary, InternalCompilationError> {
        let derived = self.derived_value_applications()?;
        let groups: Vec<_> = self
            .remaining_ty_constraints
            .iter()
            .filter(|constraint| links(&derived, constraint))
            .map(|constraint| (reaching_ty_vars(constraint), constraint.inner_ty_vars()))
            .chain(self.bounds.relations().map(|bound| {
                let vars: Vec<_> = bound
                    .lower
                    .inner_ty_vars()
                    .into_iter()
                    .chain(bound.upper.inner_ty_vars())
                    .collect();
                (vars.clone(), vars)
            }))
            .collect();
        let mut groups_from = FxHashMap::<TypeVar, Vec<usize>>::default();
        for (index, (determining, _)) in groups.iter().enumerate() {
            for var in determining {
                groups_from.entry(*var).or_default().push(index);
            }
        }
        let mut reachable = FxHashSet::default();
        for var in seeds {
            reachable.extend(self.normalize_type(Type::variable(var))?.inner_ty_vars());
        }
        let mut queue: Vec<_> = reachable.iter().copied().collect();
        while let Some(var) = queue.pop() {
            for index in groups_from.get(&var).into_iter().flatten() {
                for next in &groups[*index].1 {
                    if reachable.insert(*next) {
                        queue.push(*next);
                    }
                }
            }
        }
        Ok(ConstraintBoundary::from_seed_ty_vars(reachable))
    }

    /// Resolves what the body under `root` leaves open until types are known, and activates
    /// the `Value` constraints that are still needed.
    ///
    /// Where modes are known, the pending arguments are placed, and the calls through values
    /// take their member and pass their arguments as their callee takes them: what follows sees
    /// them as elaboration will. The values of `held_values` whose slides are known to may fail
    /// get their `Value`. Modes are all known once types are published, at `stage`; before,
    /// what waits for one is left to the next call.
    #[allow(clippy::too_many_arguments)]
    pub fn resolve_body_and_activate_value_constraints(
        &mut self,
        arena: &mut NodeArena,
        root: NodeId,
        locals: &mut [LocalDecl],
        held_values: &mut Vec<HeldValue>,
        stage: SettlementStage,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        self.activate_compiler_derived_value_constraint_leaves(value_trait_id, env)?;
        self.substitute_in_local_decls_in_place(locals)?;
        let mut needs_value = Vec::new();
        hir::argument::place_arguments(arena, root, locals, &mut needs_value);
        for node in needs_value {
            let node = &arena[node];
            self.add_copied_value_constraint(value_trait_id, node.ty, node.span, env)?;
        }
        self.settle_held_values(arena, held_values, stage, value_trait_id, env)?;
        let mut calls = Vec::new();
        let binds_values = self.set_value_call_passing(arena, root, locals, &mut calls, env)?;
        for local in &mut *locals {
            // A local demands the `Value` witness for either of two independent reasons, and both
            // must be asked for here: it needs the *ownership* methods when a deferred storage
            // decision resolves to owned, and it needs the *layout* methods whenever it allocates
            // storage whose size is not statically known — lowering passes the dictionary as the
            // `alloca` operand supplying that size. A local that aliases existing storage allocates
            // nothing and needs neither, whatever its type.
            let deferred_storage_became_owned =
                hir::resolve_deferred_local_storage_shape(arena, local);
            let allocates_dynamically_sized_storage = local.owns_storage()
                && value_type_needs_layout_witness(self.substitute_in_type(local.ty)?);
            if (deferred_storage_became_owned || allocates_dynamically_sized_storage)
                && !local.ty.is_function()
            {
                self.add_activated_value_constraint(value_trait_id, local.ty, local.scope, env)?;
            }
        }
        self.activate_take_local_value_constraints(arena, root, locals, value_trait_id, env)?;
        self.activate_assignment_value_constraints(arena, root, locals, value_trait_id, env)?;
        self.activate_product_layout_constraints(arena, root, value_trait_id, env)?;
        self.activate_call_argument_value_constraints(
            arena,
            root,
            locals,
            calls,
            binds_values,
            value_trait_id,
            env,
        )?;
        Ok(())
    }

    /// Asks for the `Value` that the snapshots and temporaries of the arguments of `calls`
    /// need, those through values whose passing was just set, as elaboration will plan them.
    /// What one argument writes while it is evaluated depends on the calls within it, so their
    /// passing is set first, for all. `binds_values` tells that a place is bound for a body
    /// that only reads it.
    #[allow(clippy::too_many_arguments)]
    fn activate_call_argument_value_constraints(
        &mut self,
        arena: &NodeArena,
        root: NodeId,
        locals: &[LocalDecl],
        calls: Vec<NodeId>,
        binds_values: bool,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        if calls.is_empty() && !binds_values {
            return Ok(());
        }
        let calls = calls.into_iter().collect::<FxHashSet<_>>();
        let mut aliases = FxHashMap::default();
        self.add_call_argument_value_constraints(
            arena,
            root,
            locals,
            &calls,
            &mut aliases,
            value_trait_id,
            env,
        )?;
        Ok(())
    }

    /// Sets how the calls through a value under `node` whose modes are all known pass their
    /// arguments, and collects these calls. Returns whether a place is bound under `node` for
    /// a body that only reads it.
    ///
    /// An access through a subscript value takes its member, which tells how it gives its
    /// result: such an access also waits for what tells the member, the access asked and the
    /// type of the value. Its receiver, where it is bound before the access, is bound as that member
    /// takes it: as the storage that it names if the member returns a place, which is then
    /// within it, and else as the subscript takes its receiver.
    ///
    /// A field access takes the form of the answer to its requirement once it has one, as an
    /// access to a field of a type known where it is written is built: a projection of the
    /// field that the type stores, or a call of the member of the subscript that the type
    /// declares for it. An access built as one that yields, because what it takes might,
    /// binds the place that it takes once that is known to be one, as an access known at once
    /// does. A field access that stays in its form goes through evidence, which yields.
    fn set_value_call_passing(
        &mut self,
        arena: &mut NodeArena,
        node: NodeId,
        locals: &mut [LocalDecl],
        calls: &mut Vec<NodeId>,
        env: ModuleEnv<'_>,
    ) -> Result<bool, InternalCompilationError> {
        let mut binds_values = false;
        for child in arena[node].kind.child_node_ids() {
            binds_values |= self.set_value_call_passing(arena, child, locals, calls, env)?;
        }
        if let Some(kind) = self.answered_field_access(arena, node, env)? {
            arena[node].kind = kind;
        }
        if let NodeKind::WithYielded(with) = &arena[node].kind
            && !matches!(arena[with.accessor].kind, NodeKind::FieldAccess(_))
            && hir::node_is_place_reference(arena, with.accessor)
        {
            let with = with.clone();
            arena[node].kind = NodeKind::WithPlace(hir::WithPlace {
                place: with.accessor,
                binding: with.binding,
                body: with.body,
                access: with.access,
            });
        }
        let ty = match &arena[node].kind {
            NodeKind::FunctionApply(app) => &app.ty,
            NodeKind::SubscriptApply(app) => &app.ty,
            NodeKind::StaticApply(app) if passing_waits_for_types(&arena[node].kind) => &app.ty,
            NodeKind::WithPlace(with) => {
                return Ok(
                    binds_values || locals[with.binding.as_index()].mut_ty == MutType::constant()
                );
            }
            _ => return Ok(binds_values),
        };
        let modes = ty
            .fn_ty
            .args
            .iter()
            .map(|arg| self.substitute_in_mut_type(arg.mut_ty))
            .collect::<Vec<_>>();
        if modes.iter().any(|mode| mode.is_variable()) {
            return Ok(binds_values);
        }
        // An access takes the member that it asks, which tells how the call gives its result.
        let member_convention = match &arena[node].kind {
            NodeKind::SubscriptApply(app) => {
                let subscript_ty = self.substitute_in_type(arena[app.subscript].ty)?;
                let access = self.substitute_in_mut_type(app.mut_member);
                let Some(member) = SubscriptMemberKind::for_access(access) else {
                    return Ok(binds_values);
                };
                Some(match &*subscript_ty.data() {
                    TypeKind::Subscript(subscript) => subscript
                        .member(member)
                        .map(|member| member.result_convention),
                    TypeKind::Variable(_) => return Ok(binds_values),
                    _ => None,
                })
            }
            NodeKind::StaticApply(app) => {
                let StaticCallee::SubscriptMember(callee) = app.function else {
                    unreachable!("matched above");
                };
                let access = self.substitute_in_mut_type(callee.access);
                let Some(member) = SubscriptMemberKind::for_access(access) else {
                    return Ok(binds_values);
                };
                Some(callee.member(member).map(|member| member.result_convention))
            }
            _ => None,
        };
        if let Some(convention) = member_convention {
            let receiver = call_arguments(&arena[node].kind)
                .and_then(|arguments| arguments.first())
                .map(|argument| argument.value);
            let ty = match &mut arena[node].kind {
                NodeKind::SubscriptApply(app) => &mut app.ty,
                NodeKind::StaticApply(app) => &mut app.ty,
                _ => unreachable!("matched above"),
            };
            if let Some(convention) = convention {
                ty.result_convention = CallResultConvention::Subscript(convention);
            }
            let returns_place = ty.returns_place();
            if let Some(receiver) = receiver
                && let NodeKind::LoadLocal(load) = &arena[receiver].kind
            {
                let local = &mut locals[load.id.as_index()];
                if local
                    .driven_argument
                    .is_some_and(|argument| argument.index == ArgumentId::RECEIVER)
                {
                    local.mut_ty = if returns_place {
                        MutType::mutable()
                    } else {
                        modes[0]
                    };
                }
            }
        }
        let (arguments, result_convention) = match &mut arena[node].kind {
            NodeKind::FunctionApply(app) => (&mut app.arguments, app.ty.result_convention),
            NodeKind::SubscriptApply(app) => (&mut app.arguments, app.ty.result_convention),
            NodeKind::StaticApply(app) => (&mut app.arguments, app.ty.result_convention),
            _ => unreachable!("matched above"),
        };
        for (offset, (argument, mode)) in arguments.iter_mut().zip(modes).enumerate() {
            argument.passing = arg_convention(offset, mode.is_mutable(), result_convention);
        }
        calls.push(node);
        Ok(binds_values)
    }

    /// Asks for the `Value` of the values of `held_values` that are held while a slide that
    /// may fail runs, as far as the facts that tell it are known, and keeps the others for
    /// which they are not known yet. All are known once types are published.
    fn settle_held_values(
        &mut self,
        arena: &NodeArena,
        held_values: &mut Vec<HeldValue>,
        stage: SettlementStage,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        'held: for held in mem::take(held_values) {
            let mut known = true;
            for fact in &held.fails_if {
                match self.late_fact(*fact, stage, env)? {
                    Some(true) => {}
                    Some(false) => continue 'held,
                    None => known = false,
                }
            }
            if known {
                let node = &arena[held.value];
                self.add_copied_value_constraint(value_trait_id, node.ty, node.span, env)?;
            } else {
                held_values.push(held);
            }
        }
        debug_assert!(
            stage == SettlementStage::BeforeDefaulting || held_values.is_empty(),
            "what a held value waits for is known once types are published"
        );
        Ok(())
    }

    /// Whether `fact` holds, if it is known. A field access whose requirement is still not
    /// answered once types are published goes through evidence, whose slide may fail.
    fn late_fact(
        &mut self,
        fact: LateFact,
        stage: SettlementStage,
        env: ModuleEnv<'_>,
    ) -> Result<Option<bool>, InternalCompilationError> {
        Ok(match fact {
            LateFact::Mutable(mode) => {
                let mode = self.substitute_in_mut_type(mode);
                (!mode.is_variable()).then(|| mode.is_mutable())
            }
            LateFact::ByValue(mode) => {
                let mode = self.substitute_in_mut_type(mode);
                (!mode.is_variable()).then(|| !mode.is_mutable())
            }
            LateFact::FieldSlideMayFail {
                requirement,
                access_mode,
            } => match self.field_answer(requirement) {
                None => (stage == SettlementStage::Published).then_some(true),
                Some(FieldAnswer::Stored) => Some(false),
                Some(FieldAnswer::Declared(field_use)) => {
                    let subscript = field_use.subscript;
                    // The requirement waited for the mode of the access, which tells the member.
                    let member =
                        SubscriptMemberKind::for_access(self.substitute_in_mut_type(access_mode))
                            .expect("an access whose requirement is answered knows its mode");
                    let owner = env.subscript_owner_module(subscript);
                    let definition = owner
                        .get_subscript_by_id(subscript.subscript)
                        .expect("a declared field is used through a subscript");
                    Some(SlideFailure::of_declared(owner, definition).of(member))
                }
            },
        })
    }

    /// The form of the field access `node` once the type of its receiver is known and the
    /// requirement of the access is answered, if it is a field access and both are known.
    fn answered_field_access(
        &mut self,
        arena: &NodeArena,
        node: NodeId,
        env: ModuleEnv<'_>,
    ) -> Result<Option<NodeKind>, InternalCompilationError> {
        let NodeKind::FieldAccess(field) = &arena[node].kind else {
            return Ok(None);
        };
        let receiver_ty = self.substitute_in_type(arena[field.value].ty)?;
        if receiver_ty.data().is_variable() {
            return Ok(None);
        }
        let stored = || {
            let index = stored_field_index(receiver_ty, field.field, env)
                .expect("a field answered as stored is stored by the type");
            NodeKind::Project(hir::Project::new(
                field.value,
                ProjectionIndex::from_index(index),
            ))
        };
        let FieldAccessTakes::Answer(origin) = field.takes else {
            return Ok(Some(stored()));
        };
        Ok(match self.field_answer(origin) {
            None => None,
            Some(FieldAnswer::Stored) => Some(stored()),
            Some(FieldAnswer::Declared(field_use)) => {
                let mut field_use = field_use.clone();
                self.substitute_in_subscript_type_in_place(&mut field_use.required)?;
                // The requirement waited for the mode of the access, which tells the member.
                let member =
                    SubscriptMemberKind::for_access(self.substitute_in_mut_type(field.access_mode))
                        .expect("an access whose requirement is answered knows its mode");
                Some(declared_field_call(field, &field_use, member, env))
            }
        })
    }

    /// Asks for the `Value` of the arguments under `node` that need a snapshot or a temporary,
    /// and returns whether `node` holds one of `calls`, whose passing was just decided.
    ///
    /// Such a call gets all its requirements here, and a call through a value that is not
    /// decided yet gets none: a requirement is not taken back. A call of another kind had its
    /// own at the walk, but for the snapshots that a call within an argument now makes needed.
    #[allow(clippy::too_many_arguments)]
    fn add_call_argument_value_constraints(
        &mut self,
        arena: &NodeArena,
        node: NodeId,
        locals: &[LocalDecl],
        calls: &FxHashSet<NodeId>,
        aliases: &mut FxHashMap<LocalDeclId, NodeId>,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<bool, InternalCompilationError> {
        // A binding of an accessor stands for the place that the accessor gives, within its body.
        let mut binding = match &arena[node].kind {
            NodeKind::WithYielded(with) => Some((with.binding, with.accessor, with.body)),
            NodeKind::WithPlace(with) => Some((with.binding, with.place, with.body)),
            _ => None,
        };
        if let NodeKind::WithPlace(with) = &arena[node].kind
            && bound_place_needs_snapshot(
                arena,
                with,
                locals[with.binding.as_index()].mut_ty,
                &BorrowContext::new(env.modules, aliases),
            )
        {
            let ty = arena[with.place].ty;
            self.add_copied_value_constraint(value_trait_id, ty, arena[node].span, env)?;
            binding = None;
        }
        let mut holds_call = false;
        for child in arena[node].kind.child_node_ids() {
            let scoped = binding.filter(|(_, _, body)| *body == child);
            let previous = scoped.map(|(binding, source, _)| aliases.insert(binding, source));
            holds_call |= self.add_call_argument_value_constraints(
                arena,
                child,
                locals,
                calls,
                aliases,
                value_trait_id,
                env,
            )?;
            if let Some((binding, _, _)) = scoped {
                match previous.flatten() {
                    Some(previous) => aliases.insert(binding, previous),
                    None => aliases.remove(&binding),
                };
            }
        }
        let decided = calls.contains(&node);
        let Some(arguments) = call_arguments(&arena[node].kind) else {
            return Ok(holds_call);
        };
        if !decided && (passing_waits_for_types(&arena[node].kind) || !holds_call) {
            return Ok(holds_call);
        }
        let snapshots = argument_snapshots(
            arena,
            arguments,
            hir::node_is_place_reference(arena, node),
            &BorrowContext::new(env.modules, aliases),
        );
        let span = arena[node].span;
        for (argument, snapshot) in arguments.iter().zip(snapshots.needed) {
            if snapshot || decided && argument.needs_temporary(arena) {
                let ty = arena[argument.value].ty;
                self.add_copied_value_constraint(value_trait_id, ty, span, env)?;
            }
        }
        Ok(true)
    }

    /// Replace the public prerequisite of a compiler-derived `Value<X>` application with the
    /// external evidence leaves from which its closed dictionary is constructed. The original
    /// obligation remains available to type inference, but does not become a callable parameter.
    fn activate_compiler_derived_value_constraint_leaves(
        &mut self,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        let derived = self.remaining_ty_constraints.to_vec();
        for constraint in derived {
            let PubTypeConstraint::HaveTrait {
                origin: _,
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                span,
            } = constraint
            else {
                continue;
            };
            if trait_id != value_trait_id
                || input_tys.len() != 1
                || !output_tys.is_empty()
                || !output_effs.is_empty()
            {
                continue;
            }
            let ty = self.substitute_in_type(input_tys[0])?;
            if generated_value_evidence_types(ty, &env).is_some() {
                self.add_activated_value_constraint(value_trait_id, ty, span.use_site, env)?;
                self.derived_value_applications.push((value_trait_id, ty));
            }
        }
        Ok(())
    }

    /// Activate the direct member-layout evidence needed by generic product construction and
    /// projection. This runs after unification so products which became concrete add no evidence.
    fn activate_product_layout_constraints(
        &mut self,
        arena: &NodeArena,
        node_id: NodeId,
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        let node = &arena[node_id];
        let product_ty = match &node.kind {
            NodeKind::Tuple(_) | NodeKind::Record(_) | NodeKind::Array(_) => Some(node.ty),
            NodeKind::Project(project)
                if !project.variant_payload
                    && !matches!(
                        arena[project.value].kind,
                        NodeKind::GetDictionary(_) | NodeKind::LoadDictionary(_)
                    ) =>
            {
                Some(arena[project.value].ty)
            }
            NodeKind::FieldAccess(access) => Some(arena[access.value].ty),
            _ => None,
        };
        if let Some(product_ty) = product_ty {
            let product_ty = self.substitute_in_type(product_ty)?;
            for member_ty in dynamic_product_member_layouts(product_ty, node.span, &env) {
                self.add_activated_value_constraint(value_trait_id, member_ty, node.span, env)?;
            }
        }
        let variant_payload_ty = match &node.kind {
            NodeKind::Variant(variant) => Some(arena[variant.payload].ty),
            NodeKind::Project(project) if project.variant_payload => Some(node.ty),
            _ => None,
        };
        if let Some(payload_ty) = variant_payload_ty {
            self.add_activated_value_constraint(value_trait_id, payload_ty, node.span, env)?;
        }
        let inst_data = match &node.kind {
            NodeKind::GetFunction(get) => Some(&get.inst_data),
            NodeKind::GetSubscript(get) => Some(&get.inst_data),
            NodeKind::StaticApply(apply) => Some(&apply.inst_data),
            NodeKind::TraitMethodApply(apply) => Some(&apply.inst_data),
            NodeKind::GetTraitMethod(get) => Some(&get.inst_data),
            _ => None,
        };
        if let Some(inst_data) = inst_data {
            for requirement in &inst_data.dicts_req {
                if let hir::dictionary::DictionaryReq::ProjectionSubscript {
                    subscript_ty, ..
                } = requirement
                {
                    let receiver_ty = self.substitute_in_type(subscript_ty.receiver_ty())?;
                    for member_ty in dynamic_product_member_layouts(receiver_ty, node.span, &env) {
                        self.add_activated_value_constraint(
                            value_trait_id,
                            member_ty,
                            node.span,
                            env,
                        )?;
                    }
                }
            }
        }
        for child in node.kind.child_node_ids() {
            self.activate_product_layout_constraints(arena, child, value_trait_id, env)?;
        }
        Ok(())
    }

    fn activate_assignment_value_constraints(
        &mut self,
        arena: &NodeArena,
        node: NodeId,
        locals: &[LocalDecl],
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        if let NodeKind::PendingAssignment(plan) = &arena[node].kind {
            let captures = hir::assignment::captured_inputs(
                arena,
                plan,
                &mut |ty| self.substitute_in_mut_type(ty),
                locals,
            );
            for capture in captures {
                let node = &arena[capture];
                let ty = self.substitute_in_type(node.ty)?;
                if !hir::assignment::capture_needs_storage(node, ty, |id| {
                    self.substitute_in_mut_type(locals[id.as_index()].mut_ty)
                }) {
                    continue;
                }
                self.add_activated_value_constraint(value_trait_id, node.ty, node.span, env)?;
            }
        }
        for child in arena[node].kind.child_node_ids() {
            self.activate_assignment_value_constraints(arena, child, locals, value_trait_id, env)?;
        }
        Ok(())
    }

    fn activate_take_local_value_constraints(
        &mut self,
        arena: &NodeArena,
        node_id: NodeId,
        locals: &[LocalDecl],
        value_trait_id: TraitId,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        let node = &arena[node_id];
        if let NodeKind::TakeLocalValue(take) = &node.kind
            && matches!(take.mode, PendingTakeLocalValueMode::Unknown)
            && !locals[take.id.as_index()].may_own_storage()
        {
            self.add_activated_value_constraint(value_trait_id, node.ty, node.span, env)?;
        }
        for child in node.kind.child_node_ids() {
            self.activate_take_local_value_constraints(arena, child, locals, value_trait_id, env)?;
        }
        Ok(())
    }

    /// Asks for the `Value` of a type that a call copies or holds in a temporary. As where the
    /// callee is known and in elaboration, a concrete type that is copied trivially needs none.
    fn add_copied_value_constraint(
        &mut self,
        value_trait_id: TraitId,
        ty: Type,
        span: Location,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        let ty = self.substitute_in_type(ty)?;
        if ty.is_constant()
            && TraitSolverProbe::from_module(env.current, env.modules)
                .concrete_type_is_trivial_copy(ty)
        {
            return Ok(());
        }
        self.add_activated_value_constraint(value_trait_id, ty, span, env)
    }

    fn add_activated_value_constraint(
        &mut self,
        value_trait_id: TraitId,
        ty: Type,
        span: Location,
        env: ModuleEnv<'_>,
    ) -> Result<(), InternalCompilationError> {
        let ty = self.substitute_in_type(ty)?;
        if ty.is_function() {
            return Ok(());
        }
        let generated = generated_value_evidence_types(ty, &env);
        // The generated dictionary also reads where its open payloads are stored.
        if generated.is_some() {
            for constraint in generated_value_storage_constraints(ty, span, &env) {
                self.add_requirement(constraint);
            }
        }
        let evidence_tys = generated
            .map(|evidence| {
                evidence
                    .into_iter()
                    .filter(|evidence_ty| *evidence_ty != ty)
                    .collect::<Vec<_>>()
            })
            .unwrap_or_else(|| vec![ty]);
        for evidence_ty in evidence_tys {
            self.add_requirement(PubTypeConstraint::new_have_trait(
                value_trait_id,
                vec![evidence_ty],
                vec![],
                vec![],
                span,
            ));
        }
        Ok(())
    }

    /// Add a requirement, owned by the function whose constraints are being made, see
    /// [`Self::constraint_owner_scope`]. An equal requirement that is there already gets this
    /// owner too.
    pub(crate) fn add_requirement(&mut self, mut constraint: PubTypeConstraint) {
        constraint.set_origin(self.evidence_uses.fresh_origin());
        if let Some(owner) = self.evidence_uses.active_owner() {
            self.evidence_uses.register(constraint.origin(), owner);
        }
        if let Some(existing) = self
            .remaining_ty_constraints
            .iter()
            .find(|c| **c == constraint)
        {
            self.evidence_uses
                .merge(existing.origin(), constraint.origin());
        }
        if !self.remaining_ty_constraints.contains(&constraint) {
            self.remaining_ty_constraints.push(constraint);
        }
    }

    /// Solve the requirements again, after relations between types or requirements were added.
    pub(crate) fn solve_requirements(
        &mut self,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        self.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)
    }

    /// Re-solve remaining constraints after defaulting has added new information
    /// to the unification tables. Constraints that are now solvable are removed.
    pub(super) fn resolve_remaining_constraints_to_fixed_point(
        &mut self,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        loop {
            // Solving may have made requirements known to hold the same application: they
            // state its outputs together before anything reads them.
            self.normalize_given_outputs(&|id| trait_solver.output_effect_polarities(id))?;
            let contract_progress = self.improve_contract_by_impls(trait_solver)?;
            self.normalize_remaining_constraints()?;
            let constraints = self.remaining_ty_constraints.take();
            let old_remaining_constraints = constraints.iter().collect::<FxHashSet<_>>();
            self.asked_in_pass = constraints
                .iter()
                .filter(|asked| matches!(asked, PubTypeConstraint::HaveTrait { output_effs, .. } if !output_effs.is_empty()))
                .cloned()
                .collect();
            // Defaulting reuses the main constraint aggregation path so late
            // projection and ADT constraints are canonicalized consistently.
            let aggregation =
                self.aggregate_constraints_for_pass(constraints.iter(), None, &|id| {
                    trait_solver.output_effect_polarities(id)
                })?;
            let constraint_refs = aggregation
                .constraints
                .iter()
                .map(|constraint| constraint.as_ref())
                .collect::<Vec<_>>();
            let remaining = self.unify_constraint_pass(
                &constraint_refs,
                |ty| aggregation.is_ty_adt(ty),
                trait_solver,
                arena,
            )?;
            self.remaining_ty_constraints.replace(remaining);
            self.asked_in_pass.clear();
            // Normalize and deduplicate once against the pass's final bindings.
            self.normalize_remaining_constraints()?;
            let bounds_progress = self.release_write_backs()?
                | self.release_by_mode()?
                | self.propagate_type_bounds()?
                | self.select_lower_bounds(false, SelectionPhase::Inference)?;
            let new_remaining_constraints = self
                .remaining_ty_constraints
                .iter()
                .collect::<FxHashSet<_>>();
            if !contract_progress
                && !bounds_progress
                && new_remaining_constraints == old_remaining_constraints
            {
                break;
            }
        }
        Ok(())
    }

    pub(crate) fn collect_unit_variant_seed_types(arena: &NodeArena, node_id: NodeId) -> Vec<Type> {
        let mut tys = FxHashSet::default();
        Self::collect_unit_variant_seed_types_into(arena, node_id, &mut tys);
        tys.into_iter().collect()
    }

    fn collect_unit_variant_seed_types_into(
        arena: &NodeArena,
        node_id: NodeId,
        tys: &mut FxHashSet<Type>,
    ) {
        match &arena[node_id].kind {
            NodeKind::Variant(variant) if arena[variant.payload].ty == Type::unit() => {
                tys.insert(arena[node_id].ty);
            }
            kind => kind.child_node_ids().into_iter().for_each(|child_id| {
                Self::collect_unit_variant_seed_types_into(arena, child_id, tys)
            }),
        }
    }

    /// Default variant constraints in the provided boundary by unifying
    /// eligible type variables with minimalist variant types.
    pub fn default_orphan_variants_in_constraints(
        &mut self,
        constraints: &[PubTypeConstraint],
    ) -> Result<(), InternalCompilationError> {
        use crate::types::type_scheme::VariantConstraint;

        // First, collect the type variables that are themselves the subject of
        // a variant constraint: a payload reference to such a variable forms a
        // (possibly mutual) recursive variant group, which recursive-type
        // interning resolves during unification one equation at a time, so it
        // does not make the variable invalid.
        let mut variant_subject_vars = FxHashSet::<TypeVar>::default();
        for constraint in constraints {
            if let PubTypeConstraint::TypeHasVariant { variant_ty, .. } = constraint {
                if let Some(var) = variant_ty.data().as_variable() {
                    variant_subject_vars.insert(*var);
                }
            }
        }

        // Then, collect the type variables that are invalid for variant simplification.
        let mut invalid_ty_vars = self.pending_default_variables()?;
        for constraint in constraints {
            match constraint {
                PubTypeConstraint::TypeHasVariant { payload_ty, .. } => {
                    invalid_ty_vars.extend(
                        payload_ty
                            .inner_ty_vars()
                            .into_iter()
                            .filter(|var| !variant_subject_vars.contains(var)),
                    );
                }
                PubTypeConstraint::VariantPayloadLayout { .. }
                | PubTypeConstraint::VariantPayloadStorage { .. }
                | PubTypeConstraint::HaveTrait { .. } => {}
                _ => {
                    invalid_ty_vars.extend(constraint.inner_ty_vars());
                }
            }
        }

        // Collect variant constraints grouped by type variable.
        let mut variants: FxHashMap<TypeVar, VariantConstraint> = FxHashMap::default();
        let mut variant_spans: FxHashMap<TypeVar, Location> = FxHashMap::default();
        for constraint in constraints {
            if let PubTypeConstraint::TypeHasVariant {
                variant_ty,
                variant_span,
                tag,
                payload_ty,
                ..
            } = constraint
            {
                if let Some(ty_var) = variant_ty.data().as_variable() {
                    if !invalid_ty_vars.contains(ty_var) {
                        let existing = variants
                            .entry(*ty_var)
                            .or_default()
                            .insert(*tag, *payload_ty);
                        assert!(existing.is_none(), "Duplicate variant constraint for {tag}");
                        variant_spans
                            .entry(*ty_var)
                            .or_insert(variant_span.use_site);
                    }
                }
            }
        }

        // Unify each variable with its minimalist variant type.
        for (ty_var, variant) in variants {
            let variant_ty = Type::variant(variant.into_iter().collect::<Vec<_>>());
            let span = variant_spans[&ty_var];
            self.unify_same_type_with_sub_effects(Type::variable(ty_var), span, variant_ty, span)?;
        }
        Ok(())
    }

    /// Default Num-constrained type variables to int or float by unifying
    /// directly in the unification table.
    pub fn default_num_types_once(
        &mut self,
        constraints: &[PubTypeConstraint],
        trait_solver: &mut TraitSolver<'_>,
        _arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        if constraints.is_empty() {
            return Ok(());
        }

        use crate::{
            module::ConcreteTraitImplKey,
            std::math::{float_type, int_type},
        };

        let default_tys = [int_type(), float_type()];
        let num_trait_id = trait_solver.std_trait_id(NUM_TRAIT_NAME);

        // Re-substitute boundary constraints to see the current state of type variables.
        let subst_constraints = self.substitute_in_constraints(constraints)?;

        // First, collect invalid type variables and Num type variables.
        let mut invalid_ty_vars = self.pending_default_variables()?;
        let mut num_ty_vars = FxHashSet::<TypeVar>::default();
        for constraint in &subst_constraints {
            if let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                ..
            } = constraint
            {
                assert!(!input_tys.is_empty());
                // A trait that implies `Num` on its `Self`, as `Real`, makes a numeric variable
                // too: its dictionaries give that of `Num`, which is not a requirement of its own.
                let maybe_ty_var = input_tys[0].data().as_variable().cloned();
                if let Some(ty_var) = maybe_ty_var
                    && trait_implies_on_self(*trait_id, num_trait_id, trait_solver)
                {
                    num_ty_vars.insert(ty_var);
                }
            }
            // A variable that other ones determine is not free to default.
            let determining = determining_ty_vars(constraint);
            invalid_ty_vars.extend(
                constraint
                    .inner_ty_vars()
                    .into_iter()
                    .filter(|ty_var| !determining.contains(ty_var)),
            );
        }

        // Determine defaults for Num-constrained type variables.
        let mut defaulted_ty_vars = FxHashMap::<TypeVar, usize>::default();
        for constraint in &subst_constraints {
            if let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                ..
            } = constraint
            {
                if input_tys.len() > 1 || !output_tys.is_empty() {
                    continue;
                }
                let maybe_ty_var = input_tys[0].data().as_variable().cloned();
                if let Some(ty_var) = maybe_ty_var {
                    if invalid_ty_vars.contains(&ty_var) {
                        continue;
                    }
                    if !num_ty_vars.contains(&ty_var) {
                        continue;
                    }
                    let mut default_index = defaulted_ty_vars.get(&ty_var).copied().unwrap_or(0);
                    while default_index < default_tys.len() {
                        let default_ty = default_tys[default_index];
                        let key = ConcreteTraitImplKey::new(*trait_id, vec![default_ty]);
                        // An impl with effect parameters, such as `impl<! E> Run for int`, is a
                        // blanket one: it applies by structure.
                        if trait_solver.has_concrete_impl(&key)
                            || trait_solver.has_impl_by_structure(
                                *trait_id,
                                &[default_ty],
                                constraint.use_site(),
                            )?
                        {
                            break;
                        }
                        default_index += 1;
                    }
                    defaulted_ty_vars.insert(ty_var, default_index);
                }
            }
        }

        if defaulted_ty_vars.is_empty() {
            return Ok(());
        }

        // Unify each defaulted variable with its default type.
        let span = constraints[0].use_site();
        for (ty_var, default_index) in &defaulted_ty_vars {
            if let Some(default_ty) = default_tys.get(*default_index) {
                let current = self.lookup_type_var(*ty_var);
                if current.data().as_variable().is_some() {
                    self.unify_same_type_with_sub_effects(
                        Type::variable(*ty_var),
                        span,
                        *default_ty,
                        span,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Default orphan trait inputs from unit variant constructors to unit when they can be
    /// satisfied that way. This is a narrow fallback for cases like `s(None)`, where a unit
    /// variant constructor leaves only trait constraints involving its absent payload type,
    /// such as `A: Value`, `Option<A>: Value`, or `Option<(A,)>: Value`.
    pub fn default_unit_variant_trait_inputs_to_unit(
        &mut self,
        constraints: &[PubTypeConstraint],
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<bool, InternalCompilationError> {
        let constraints = self.substitute_in_constraints(constraints)?;
        let mut candidate_ty_vars = FxHashSet::<TypeVar>::default();

        for constraint in &constraints {
            match constraint {
                PubTypeConstraint::HaveTrait { input_tys, .. } => {
                    for input_ty in input_tys {
                        candidate_ty_vars.extend(input_ty.inner_ty_vars());
                    }
                }
                PubTypeConstraint::VariantPayloadLayout { payload_ty, .. } => {
                    candidate_ty_vars.extend(payload_ty.inner_ty_vars());
                }
                _ => {}
            }
        }

        let blocked = self.pending_default_variables()?;
        let mut progress = false;
        for ty_var in candidate_ty_vars {
            if blocked.contains(&ty_var) {
                continue;
            }
            if self.lookup_type_var(ty_var).data().as_variable().is_none() {
                continue;
            }

            let mut valid_candidate = false;
            let mut all_satisfied = true;
            let trial_subst: InstSubst = (
                FxHashMap::from_iter([(ty_var, Type::unit())]),
                FxHashMap::default(),
            );

            for constraint in &constraints {
                // Where a payload is stored holds for any type.
                if !constraint.contains_any_type_var(ty_var)
                    || matches!(constraint, PubTypeConstraint::VariantPayloadStorage { .. })
                {
                    continue;
                }

                let (trait_id, input_tys, output_tys, span) = match constraint {
                    PubTypeConstraint::HaveTrait {
                        trait_id,
                        input_tys,
                        output_tys,
                        span,
                        ..
                    } => (
                        *trait_id,
                        input_tys.as_slice(),
                        output_tys.as_slice(),
                        span.use_site,
                    ),
                    PubTypeConstraint::VariantPayloadLayout {
                        payload_ty,
                        payload_span,
                        ..
                    } => (
                        trait_solver.std_trait_id(VALUE_TRAIT_NAME),
                        from_ref(payload_ty),
                        &[] as &[Type],
                        payload_span.use_site,
                    ),
                    _ => {
                        all_satisfied = false;
                        break;
                    }
                };

                let occurs_in_inputs = input_tys
                    .iter()
                    .any(|input_ty| input_ty.contains_any_type_var(ty_var));
                let occurs_in_outputs = output_tys
                    .iter()
                    .any(|output_ty| output_ty.contains_any_type_var(ty_var));
                if !occurs_in_inputs || occurs_in_outputs {
                    all_satisfied = false;
                    break;
                }

                valid_candidate = true;
                let mut mapper = BitmapInstantiationMapper::new(&trial_subst);
                let inst_input_tys = input_tys
                    .iter()
                    .map(|input_ty| input_ty.map(&mut mapper))
                    .collect::<Vec<_>>();
                if inst_input_tys.iter().all(Type::is_constant)
                    && InternalCompilationError::attempt(trait_solver.solve_impl(
                        trait_id,
                        &inst_input_tys,
                        span,
                        arena,
                    ))
                    .map_err(|error| error.locate_limit(span))?
                    .is_none()
                {
                    all_satisfied = false;
                    break;
                }
            }

            if valid_candidate && all_satisfied {
                let span = constraints
                    .iter()
                    .find(|constraint| constraint.contains_any_type_var(ty_var))
                    .expect("candidate type variable must appear in constraints")
                    .use_site();
                self.unify_same_type_with_sub_effects(
                    Type::variable(ty_var),
                    span,
                    Type::unit(),
                    span,
                )?;
                progress = true;
            }
        }

        Ok(progress)
    }

    /// For expressions, try to default remaining unconstrained type variables to int.
    /// This handles cases like `concat([], [])` where the element type has no Num constraint
    /// but can be safely defaulted to int if all trait constraints are satisfiable.
    pub fn default_unconstrained_expr_ty_vars(
        &mut self,
        expr_ty: Type,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<bool, InternalCompilationError> {
        use crate::std::math::int_type;

        let mut progress = false;

        // Re-substitute the expression type through current tables.
        let substituted_ty = self.substitute_in_type(expr_ty)?;
        let remaining_vars: Vec<TypeVar> = substituted_ty
            .inner_ty_vars()
            .into_iter()
            .filter(|v| {
                // Only consider variables that are still unresolved.
                self.lookup_type_var(*v).data().as_variable().is_some()
            })
            .collect();

        // Get current normalized constraints.
        self.normalize_remaining_constraints()?;
        let subst_constraints = self.remaining_constraints().to_vec();

        let blocked = self.pending_default_variables()?;
        for ty_var in remaining_vars {
            if blocked.contains(&ty_var) {
                continue;
            }
            // Only default if this variable appears in at least one remaining constraint.
            let has_constraint = subst_constraints
                .iter()
                .any(|c| c.contains_any_type_var(ty_var));
            if !has_constraint {
                continue;
            }

            // Check if all constraints mentioning this variable are satisfied with int.
            let mut all_satisfied = true;
            let trial_subst: InstSubst = (
                FxHashMap::from_iter([(ty_var, int_type())]),
                FxHashMap::default(),
            );
            let mut mapper = BitmapInstantiationMapper::new(&trial_subst);
            for c in &subst_constraints {
                if !c.contains_any_type_var(ty_var) {
                    continue;
                }
                let inst_c = c.map(&mut mapper);
                if let PubTypeConstraint::HaveTrait {
                    trait_id,
                    input_tys,
                    span,
                    ..
                } = &inst_c
                {
                    if input_tys.iter().all(Type::is_constant)
                        && InternalCompilationError::attempt(trait_solver.solve_impl(
                            *trait_id,
                            input_tys,
                            span.use_site,
                            arena,
                        ))
                        .map_err(|error| error.locate_limit(span.use_site))?
                        .is_none()
                    {
                        all_satisfied = false;
                        break;
                    }
                } else {
                    all_satisfied = false;
                    break;
                }
            }

            if all_satisfied {
                let span = subst_constraints
                    .iter()
                    .find(|c| c.contains_any_type_var(ty_var))
                    .expect("there must be a relevant constraint for expr defaulting")
                    .use_site();
                if InternalCompilationError::attempt(self.unify_same_type_with_sub_effects(
                    Type::variable(ty_var),
                    span,
                    int_type(),
                    span,
                ))
                .map_err(|error| error.locate_limit(span))?
                .is_some()
                {
                    progress = true;
                }
            }
        }

        Ok(progress)
    }

    fn defaulting_progress_key(
        &mut self,
        scope: &DefaultingScope,
        boundary_constraints: &[PubTypeConstraint],
        observed_variable_count: usize,
    ) -> Result<DefaultingProgressKey, InternalCompilationError> {
        // Observe solutions of variables that existed at this boundary. Trait
        // probing can allocate fresh scratch variables on every pass without
        // changing any live type; allocation counts are not semantic progress.
        let unresolved_expr_var_count = match scope.expr_root_ty {
            Some(expr_root_ty) => self
                .substitute_in_type(expr_root_ty)?
                .inner_ty_vars()
                .into_iter()
                .filter(|v| self.lookup_type_var(*v).data().as_variable().is_some())
                .count(),
            None => 0,
        };
        let boundary_constraint_var_count = boundary_constraints
            .iter()
            .map(|constraint| constraint.inner_ty_vars().len())
            .sum();
        Ok(DefaultingProgressKey {
            unresolved_expr_var_count,
            boundary_constraint_var_count,
            variable_solutions: (0..observed_variable_count)
                .map(|index| self.normalize_type(Type::variable(TypeVar::new(index as u32))))
                .collect::<Result<_, _>>()?,
            retained_bound_count: self.bounds.relations().count() + self.bottom_sources.len(),
        })
    }

    /// Default to `never` the type variables in `candidates` that nothing determines, after every
    /// other defaulting. Such a variable is internal to the inference unit: it is not connected
    /// through remaining constraints to the `protected` variables of the unit's signatures, no
    /// remaining bound mentions it, and no remaining constraint depends on it, as told by
    /// `dependent_ty_vars`. The default is unified, so every obligation mentioning the variable is
    /// then solved with `never`.
    pub(crate) fn default_unconstrained_to_never(
        &mut self,
        candidates: impl IntoIterator<Item = (TypeVar, Location)>,
        protected: impl IntoIterator<Item = TypeVar>,
        dependent_ty_vars: impl Fn(&PubTypeConstraint) -> Vec<TypeVar>,
    ) -> Result<(), InternalCompilationError> {
        self.normalize_remaining_constraints()?;
        let mut protected_vars = Vec::new();
        for var in protected {
            protected_vars.extend(
                self.substitute_in_type(Type::variable(var))?
                    .inner_ty_vars(),
            );
        }
        let protected = protected_vars;
        let mut blocked: FxHashSet<TypeVar> = protected.iter().copied().collect();
        let constraints = self.remaining_constraints();
        for constraint in
            ConstraintBoundary::from_seed_ty_vars(protected).accessible_constraints(constraints)
        {
            blocked.extend(constraint.inner_ty_vars());
        }
        for constraint in constraints {
            blocked.extend(dependent_ty_vars(constraint));
        }
        let bound_tys = self
            .bounds
            .relations()
            .flat_map(|bound| [bound.lower, bound.upper])
            .collect::<Vec<_>>();
        for ty in bound_tys {
            blocked.extend(self.substitute_in_type(ty)?.inner_ty_vars());
        }
        let mut defaulted = FxHashSet::default();
        for (var, span) in candidates {
            for var in self
                .substitute_in_type(Type::variable(var))?
                .inner_ty_vars()
            {
                if !blocked.contains(&var) && defaulted.insert(var) {
                    self.unify_same_type(Type::variable(var), span, Type::never(), span)?;
                }
            }
        }
        Ok(())
    }

    /// Publication can make deferred public obligations concrete. Resolve and
    /// revalidate those consequences before exposing a scheme.
    pub(crate) fn finalize_type_bounds(
        &mut self,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        loop {
            self.publish_type_bounds()?;
            let before: FxHashSet<_> = self.remaining_ty_constraints.iter().cloned().collect();
            self.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)?;
            self.publish_type_bounds()?;
            let after: FxHashSet<_> = self.remaining_ty_constraints.iter().cloned().collect();
            // Publication is where solving has nothing left to do: a mode that nothing waiting
            // can decide has its default from here, which can let more be solved.
            if before == after {
                let modes_were_open = self.has_open_modes();
                if self.default_eligible_modes()? {
                    // What waited for these modes is solved before anything more is published:
                    // an application that they let answer can decide what publication would
                    // force.
                    self.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)?;
                } else if !modes_were_open {
                    return Ok(());
                }
                // Else the last mode is known: what publication kept back for it is published.
            }
        }
    }

    /// Finalize the type bounds for the last time, see [`Self::finalize_type_bounds`], and end
    /// the waits: of the requirements that may still become one of the contract, and of what
    /// they may still state together. Once defaults are chosen and publication has nothing
    /// left to do, they never will, so what waited is answered as anything else is. Every
    /// inference ends with this, whatever it infers.
    pub(crate) fn finish_type_bounds(
        &mut self,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        self.finalize_type_bounds(trait_solver, arena)?;
        if self.waits_ended {
            return Ok(());
        }
        self.waits_ended = true;
        if !self.waited {
            return Ok(());
        }
        self.finalize_type_bounds(trait_solver, arena)
    }

    /// Repeatedly default and re-solve remaining constraints within the given
    /// boundary scope until reaching a fixed point.
    pub fn resolve_defaults_to_fixed_point(
        &mut self,
        scope: &DefaultingScope,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        let observed_variable_count = self.ty_unification_table.len();
        loop {
            self.prepare_type_bounds()?;
            self.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)?;
            self.normalize_remaining_constraints()?;
            let boundary_constraints = scope.boundary_constraints(self)?;
            let old_progress_key = self.defaulting_progress_key(
                scope,
                &boundary_constraints,
                observed_variable_count,
            )?;

            self.default_orphan_variants_in_constraints(&boundary_constraints)?;
            self.default_num_types_once(&boundary_constraints, trait_solver, arena)?;
            self.propagate_type_bounds()?;

            let unit_default_constraints =
                scope.unit_default_constraints(self, &boundary_constraints)?;
            if !unit_default_constraints.is_empty() {
                self.default_unit_variant_trait_inputs_to_unit(
                    &unit_default_constraints,
                    trait_solver,
                    arena,
                )?;
            }

            self.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)?;
            self.prepare_type_bounds()?;
            while self.select_lower_bounds(true, SelectionPhase::Inference)? {}
            let unconstrained_progress = match scope.expr_root_ty {
                Some(expr_root_ty) => {
                    self.default_unconstrained_expr_ty_vars(expr_root_ty, trait_solver, arena)?
                }
                None => false,
            };

            self.normalize_remaining_constraints()?;
            let boundary_constraints = scope.boundary_constraints(self)?;
            let new_progress_key = self.defaulting_progress_key(
                scope,
                &boundary_constraints,
                observed_variable_count,
            )?;

            if !unconstrained_progress && new_progress_key == old_progress_key {
                break;
            }
        }

        self.normalize_remaining_constraints()?;

        self.log_bounds_stats();
        Ok(())
    }
}

/// The index of `field` among the fields that a value of type `ty` stores, if it stores it.
fn stored_field_index(ty: Type, field: Ustr, env: ModuleEnv<'_>) -> Option<usize> {
    let named = ty.data().as_named().cloned();
    let shape = match named {
        Some(named) => env
            .type_def(named.def)
            .instantiated_shape_with_effects(&named.params, &named.effect_params),
        None => ty,
    };
    match &*shape.data() {
        TypeKind::Tuple(fields) => field
            .as_str()
            .parse::<usize>()
            .ok()
            .filter(|index| *index < fields.len()),
        TypeKind::Record(fields) => fields.iter().position(|entry| entry.0 == field),
        _ => None,
    }
}

/// The call of the member `member` of the subscript that `field_use` uses for the access
/// `field`, as an access to a field of a type known where it is written calls it.
fn declared_field_call(
    field: &hir::FieldAccess,
    field_use: &DeclaredFieldUse,
    member: SubscriptMemberKind,
    env: ModuleEnv<'_>,
) -> NodeKind {
    let owner = env.subscript_owner_module(field_use.subscript);
    let definition = owner
        .get_subscript_by_id(field_use.subscript.subscript)
        .expect("a declared field is used through a subscript");
    let function = definition
        .member(member)
        .expect("the subscript has the member that the access takes, as its use checked");
    let required = &field_use.required;
    let required_member = required
        .member(member)
        .expect("the access asks for the member that it takes");
    let fn_ty = FnType::new(
        required.member_args(member),
        required.ret,
        required_member.effects.clone(),
    );
    let result_convention =
        CallResultConvention::Subscript(subscript_result_convention(function.provenance));
    let passing = arg_convention(0, fn_ty.args[0].mut_ty.is_mutable(), result_convention);
    // A use of a subscript of the group gets the instance of the member that it calls, as a
    // use by name does.
    let inst_data = if field_use.of_group {
        FnInstData::none()
    } else {
        definition
            .type_scheme(owner)
            .expect("the signature of a subscript used by another group is known")
            .instance_data(field_use.ty_args.clone(), field_use.eff_args.clone(), env)
    };
    NodeKind::StaticApply(b(hir::StaticApplication {
        function: FunctionId::new(field_use.subscript.module, function.function).into(),
        function_path: None,
        function_span: field.field_span,
        extra_arguments: Vec::new(),
        arguments: vec![hir::CallArgument {
            value: field.value,
            passing,
        }],
        argument_names: definition.argument_names(owner),
        argument_name_hint_policy: UnnamedArg::None,
        ty: CallImplType::new(fn_ty, result_convention),
        inst_data,
    }))
}
