// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Saturation and checked selection of ordinary subtype bounds.

use std::{collections::hash_map::Entry, mem};

use super::{
    ground_bounds::{
        BoundContext, BoundError, BoundOperation, Required, collapsed_meet, selected_bound,
    },
    type_bounds::TypeBound,
    unify::{SubOrSameType, UnifiedTypeInference},
};
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    parser::location::Location,
    types::{
        effects::EffType,
        mutability::MutType,
        r#type::{Type, TypeKind, TypeVar, store_types},
        type_like::TypeLike,
        type_scheme::PubTypeConstraint,
    },
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SelectionPhase {
    /// Propagation may still reveal structural or trait-produced contributors.
    Inference,
    /// Reconcile structure, but preserve pending trait-output dependencies.
    Preparation,
    /// Eligible defaults have settled; conservatively close residual bounds.
    Publication,
}

/// The join or meet of a group of bounds, see [`UnifiedTypeInference::reduce_bounds`].
#[derive(Clone, PartialEq, Eq)]
enum Reduced {
    /// The bound, once the relations it requires hold, see [`UnifiedTypeInference::adopt_bound`].
    Bound(Type, Vec<Required>),
    /// A constructor decision is unknown.
    Unresolved,
    /// Only answers that publication gives are unknown, see [`BoundError::AwaitsPublication`].
    AwaitsPublication,
}

/// A fold of bounds into one, see `fold_bounds`.
enum Fold {
    /// The bound; what the products along the way required beyond the relations assumed; and
    /// whether answers that publication gives wait, the bound being formed with them.
    Formed(Type, Vec<Required>, bool),
    /// There is no bound yet.
    Waits(Reduced),
}

#[derive(Debug, Default, Clone)]
pub(super) struct SelectionStats {
    normalizations: usize,
    performed_bounds_normalizations: usize,
    skipped_bounds_normalizations: usize,
    pub(super) performed_constraint_normalizations: usize,
    pub(super) skipped_constraint_normalizations: usize,
    scc_passes: usize,
    structural_comparisons: usize,
    products: usize,
    selections: usize,
}

impl UnifiedTypeInference {
    fn ordered_bounds(&self) -> Vec<TypeBound> {
        let mut relations: Vec<_> = self.bounds.relations().copied().collect();
        relations.extend(self.bottom_sources.iter().map(|(&upper, &span)| TypeBound {
            lower: Type::never(),
            lower_span: span,
            upper,
            upper_span: span,
        }));
        relations.sort_by_key(|bound| {
            (
                bound.lower_span.start(),
                bound.lower_span.end(),
                bound.upper_span.start(),
                bound.upper_span.end(),
            )
        });
        relations
    }
    pub(crate) fn set_publication_inputs(&mut self, inputs: impl IntoIterator<Item = Type>) {
        self.publication_inputs = inputs.into_iter().collect();
    }

    fn input_variables(&mut self) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        let mut vars = FxHashSet::default();
        for ty in self.publication_inputs.clone() {
            vars.extend(self.normalize_type(ty)?.inner_ty_vars());
        }
        Ok(vars)
    }

    /// Rebuild only after representatives or nested terms change. Structural
    /// decomposition adds semantic seeds, so normalization cannot lose them.
    pub(super) fn propagate_type_bounds(&mut self) -> Result<bool, InternalCompilationError> {
        let mut progress = false;
        loop {
            // On error, the sources and the bounds stay as they were, not normalized.
            let bottom_sources = self
                .bottom_sources
                .clone()
                .into_iter()
                .map(|(ty, span)| Ok((self.normalize_type(ty)?, span)))
                .collect::<Result<Vec<_>, InternalCompilationError>>()?;
            self.bottom_sources.clear();
            for (ty, span) in bottom_sources {
                if ty.data().as_variable().is_some() {
                    self.bottom_sources.entry(ty).or_insert(span);
                }
            }
            // The clone shares the graph, which normalization rebuilds rather than mutates.
            let mut bounds = self.bounds.clone();
            let revision = (
                self.ty_unification_table.revision(),
                self.mut_unification_table.revision(),
                self.effects.substitution_revision(),
            );
            // Normalization stops the inference at its first error, which is kept here.
            let mut error = None;
            let normalized = bounds.normalize_if_changed(revision, |ty| {
                if error.is_some() {
                    return ty;
                }
                self.normalize_type(ty).unwrap_or_else(|e| {
                    error = Some(e);
                    ty
                })
            });
            if let Some(error) = error {
                return Err(error);
            }
            self.bounds = bounds;
            match normalized {
                Some(changed) => {
                    self.selection_stats.performed_bounds_normalizations += 1;
                    self.selection_stats.normalizations += usize::from(changed);
                    progress |= changed;
                }
                None => self.selection_stats.skipped_bounds_normalizations += 1,
            }
            self.selection_stats.scc_passes += 1;
            let equalities = self.bounds.equalities();
            if !equalities.is_empty() {
                for (left, right) in equalities {
                    self.ty_unification_table
                        .unify_var_var(left, right)
                        .expect("normalized variable cycle");
                }
                progress = true;
                continue;
            }
            let work = self.bounds.take_structural();
            if work.is_empty() {
                return Ok(progress);
            }
            progress = true;
            for bound in &work {
                let pair = (bound.lower, bound.upper);
                if self.checked_bounds.contains(&pair) {
                    continue;
                }
                self.selection_stats.structural_comparisons += 1;
                self.unify_sub_type(bound.lower, bound.lower_span, bound.upper, bound.upper_span)?;
                if bound.lower.is_constant() && bound.upper.is_constant() {
                    self.checked_bounds.insert(pair);
                }
            }
            self.bounds.discharge_checked(&work);
        }
    }

    /// `pending` holds the requirements that the caller keeps pending itself, already
    /// substituted; they count as those of the inference do.
    fn pending_output_variables(
        &mut self,
        structural_outputs: bool,
        waiting_for_modes: bool,
        pending: &[PubTypeConstraint],
    ) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        use crate::types::type_scheme::PubTypeConstraint::*;
        self.normalize_remaining_constraints()?;
        let mut outputs = FxHashSet::default();
        // A requirement that waits for a mode is pending as one that waits for a type is.
        let waiting = self
            .requirements_waiting_for_modes()?
            .into_iter()
            .map(|(_, constraint)| constraint)
            .collect::<Vec<_>>();
        for constraint in self
            .remaining_ty_constraints
            .iter()
            .chain(pending)
            .chain(&waiting)
        {
            match constraint {
                HaveTrait {
                    input_tys,
                    output_tys,
                    ..
                } if !output_tys.is_empty()
                    && (!waiting_for_modes
                        || input_tys
                            .iter()
                            .any(|ty| !ty.summary().free_mut_vars.is_empty())) =>
                {
                    let inputs: FxHashSet<_> =
                        input_tys.iter().flat_map(|ty| ty.inner_ty_vars()).collect();
                    outputs.extend(
                        output_tys
                            .iter()
                            .flat_map(|ty| ty.inner_ty_vars())
                            .filter(|var| !inputs.contains(var)),
                    );
                }
                TupleAtIndexIs { element_ty, .. } if structural_outputs => {
                    outputs.extend(element_ty.inner_ty_vars())
                }
                ProjectionSubscriptIs { subscript_ty, .. } if structural_outputs => {
                    outputs.extend(subscript_ty.ret.inner_ty_vars())
                }
                TypeHasVariant { payload_ty, .. } if structural_outputs => {
                    outputs.extend(payload_ty.inner_ty_vars())
                }
                _ => {}
            }
        }
        Ok(outputs)
    }

    /// Pending outputs can constrain variables nested anywhere in a bound,
    /// including an upper constructor that cannot be decomposed yet. Preserve
    /// the whole connected component until its producer has been resolved.
    pub(super) fn pending_bound_variables(
        &mut self,
        structural_outputs: bool,
    ) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        self.pending_dependency_variables(structural_outputs, false, false, &[])
    }

    pub(super) fn pending_default_variables(
        &mut self,
    ) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        self.pending_dependency_variables(false, true, false, &[])
    }

    /// The variables that publication leaves for now: those that an application waiting for
    /// an open mode can still decide. Publication forces every other pending output, as nothing
    /// more can come for it, but an open mode is decided between two publications, see
    /// `finalize_type_bounds`.
    fn variables_waiting_for_modes(
        &mut self,
        pending: &[PubTypeConstraint],
    ) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        if !self.has_open_modes() {
            return Ok(FxHashSet::default());
        }
        self.pending_dependency_variables(false, false, true, pending)
    }

    fn pending_dependency_variables(
        &mut self,
        structural_outputs: bool,
        defaulting: bool,
        waiting_for_modes: bool,
        pending: &[PubTypeConstraint],
    ) -> Result<FxHashSet<TypeVar>, InternalCompilationError> {
        let mut blocked =
            self.pending_output_variables(structural_outputs, waiting_for_modes, pending)?;
        if defaulting {
            // What a constraint waiting for a mode relates is not known before the mode is:
            // no default may come first.
            for (_, tys, requirements) in self.constraints_waiting_for_modes() {
                for ty in tys {
                    blocked.extend(self.substitute_in_type(ty)?.inner_ty_vars());
                }
                for requirement in requirements {
                    blocked.extend(self.substitute_in_constraint(&requirement)?.inner_ty_vars());
                }
            }
        }
        if blocked.is_empty() {
            return Ok(blocked);
        }
        let mut neighbors = FxHashMap::<TypeVar, Vec<TypeVar>>::default();
        for bound in self.bounds.relations() {
            let vars: Vec<_> = bound
                .lower
                .inner_ty_vars()
                .into_iter()
                .chain(bound.upper.inner_ty_vars())
                .collect();
            if let Some(first) = vars.first() {
                for var in &vars[1..] {
                    neighbors.entry(*first).or_default().push(*var);
                    neighbors.entry(*var).or_default().push(*first);
                }
            }
        }
        // A pending aggregate can still determine its projected members. The
        // reverse edge is needed only for defaults: reconciling an aggregate's
        // existing shape may preserve unknown members, but defaulting its shape
        // would close a constructor before those members are known.
        use crate::types::type_scheme::PubTypeConstraint::*;
        let waiting = self
            .requirements_waiting_for_modes()?
            .into_iter()
            .map(|(_, constraint)| constraint)
            .collect::<Vec<_>>();
        for constraint in self
            .remaining_ty_constraints
            .iter()
            .chain(pending)
            .chain(&waiting)
        {
            // What decides an input of a pending application decides its outputs, through as
            // many applications as follow each other.
            if let HaveTrait {
                input_tys,
                output_tys,
                ..
            } = constraint
            {
                for input in input_tys.iter().flat_map(|ty| ty.inner_ty_vars()) {
                    for output in output_tys.iter().flat_map(|ty| ty.inner_ty_vars()) {
                        neighbors.entry(input).or_default().push(output);
                    }
                }
                continue;
            }
            let (subject, output) = match constraint {
                TupleAtIndexIs {
                    tuple_ty,
                    element_ty,
                    ..
                } => (*tuple_ty, *element_ty),
                ProjectionSubscriptIs { subscript_ty, .. } => {
                    (subscript_ty.receiver_ty(), subscript_ty.ret)
                }
                TypeHasVariant {
                    variant_ty,
                    payload_ty,
                    ..
                } => (*variant_ty, *payload_ty),
                _ => continue,
            };
            for input in subject.inner_ty_vars() {
                for output in output.inner_ty_vars() {
                    neighbors.entry(input).or_default().push(output);
                    if defaulting {
                        neighbors.entry(output).or_default().push(input);
                    }
                }
            }
        }
        let mut queue: Vec<_> = blocked.iter().copied().collect();
        while let Some(var) = queue.pop() {
            for next in neighbors.get(&var).into_iter().flatten() {
                if blocked.insert(*next) {
                    queue.push(*next);
                }
            }
        }
        Ok(blocked)
    }

    /// Give each type that pending bounds restrict from below by known types only the least
    /// type that satisfies them, as inference does between its passes. `pending` holds the
    /// requirements that the caller keeps pending itself, already substituted: a type that
    /// one of them may still bound is left, as for a pending requirement of the inference.
    /// With `among`, only these types are given one, the others being left to the inference
    /// that they are of.
    pub(crate) fn select_least_bounded_types(
        &mut self,
        pending: &[PubTypeConstraint],
        among: Option<&[Type]>,
    ) -> Result<bool, InternalCompilationError> {
        let among = match among {
            Some(tys) => {
                let mut vars = FxHashSet::default();
                for ty in tys {
                    vars.extend(self.normalize_type(*ty)?.data().as_variable().copied());
                }
                Some(vars)
            }
            None => None,
        };
        self.select_lower_bounds_with(false, SelectionPhase::Inference, pending, among.as_ref())
    }

    /// Select only after all currently available structural consequences have
    /// been propagated. Symbolic predecessors remain dependencies, not bottom.
    pub(super) fn select_lower_bounds(
        &mut self,
        bottom: bool,
        phase: SelectionPhase,
    ) -> Result<bool, InternalCompilationError> {
        self.select_lower_bounds_with(bottom, phase, &[], None)
    }

    fn select_lower_bounds_with(
        &mut self,
        bottom: bool,
        phase: SelectionPhase,
        pending: &[PubTypeConstraint],
        among: Option<&FxHashSet<TypeVar>>,
    ) -> Result<bool, InternalCompilationError> {
        self.propagate_type_bounds()?;
        let relations = self.ordered_bounds();
        let mut contributors = FxHashMap::<TypeVar, Vec<TypeBound>>::default();
        let mut dependents = FxHashMap::<TypeVar, Vec<TypeVar>>::default();
        let mut structural_dependents = FxHashSet::default();
        for bound in relations {
            if bound.lower.data().as_variable().is_some()
                && bound.upper.data().as_variable().is_none()
            {
                structural_dependents.extend(bound.upper.inner_ty_vars());
            }
            if let Some(root) = bound.upper.data().as_variable().copied() {
                if let Some(predecessor) = bound.lower.data().as_variable().copied() {
                    dependents.entry(predecessor).or_default().push(root);
                } else {
                    contributors.entry(root).or_default().push(bound);
                }
            }
        }
        // Saturation above is still required even when no root can be selected:
        // it checks structural pairs and collapses variable cycles. Once it has
        // finished, an empty contributor map needs no dependency or input scan.
        if contributors.is_empty() {
            return Ok(false);
        }
        let mut roots: Vec<_> = contributors
            .keys()
            .copied()
            .filter(|root| among.is_none_or(|among| among.contains(root)))
            .collect();
        roots.sort_by_key(|var| var.name());
        let mut choices = Vec::new();
        let inputs = self.input_variables()?;
        let publishing = phase != SelectionPhase::Inference;
        let pending_outputs = if phase == SelectionPhase::Publication {
            self.variables_waiting_for_modes(pending)?
        } else {
            self.pending_dependency_variables(
                phase == SelectionPhase::Inference,
                false,
                false,
                pending,
            )?
        };
        for root in roots {
            if pending_outputs.contains(&root)
                || (!publishing && structural_dependents.contains(&root))
            {
                continue;
            }
            let lowers = &contributors[&root];
            if lowers.iter().any(|b| {
                b.lower.contains_any_type_var(root)
                    || b.lower
                        .inner_ty_vars()
                        .iter()
                        .any(|var| pending_outputs.contains(var))
            }) {
                continue;
            }
            if (!bottom || inputs.contains(&root))
                && lowers.iter().all(|b| b.lower == Type::never())
            {
                continue;
            }
            if let Reduced::Bound(candidate, required) = self.reduce_bounds(
                lowers,
                BoundOperation::Join,
                phase == SelectionPhase::Publication,
            )? {
                choices.push((root, candidate, required, lowers.clone()));
            }
        }
        // Concrete contributors already propagate through every variable edge.
        // Select a closed group together, but never guess the value of an
        // unconstrained predecessor. Removing one blocked predecessor removes
        // its dependent choices transitively, in linear graph time.
        let mut eligible: FxHashSet<_> = choices.iter().map(|(root, ..)| *root).collect();
        let mut blocked: Vec<_> = dependents
            .keys()
            .filter(|root| !eligible.contains(root))
            .copied()
            .collect();
        while let Some(root) = blocked.pop() {
            for dependent in dependents.get(&root).into_iter().flatten() {
                if eligible.remove(dependent) {
                    blocked.push(*dependent);
                }
            }
        }
        choices.retain(|(root, ..)| eligible.contains(root));
        let progress = !choices.is_empty();
        self.selection_stats.selections += choices.len();
        // Choices are computed from the same saturated graph, then validated
        // together. Processing order cannot change their contributors.
        for (root, mut candidate, required, lowers) in choices {
            if inputs.contains(&root) {
                candidate = self.generalize_bottom_leaves(candidate);
                candidate = self
                    .effects
                    .generalize_effectful_callable_type(candidate, true);
            }
            self.adopt_bound(root, candidate, &required, &lowers, BoundOperation::Join)?;
        }
        self.propagate_type_bounds()?;
        Ok(progress)
    }

    /// At publication a parameter bounded below by a diverging callback can
    /// retain a universally quantified result. Memoize the finite signed graph;
    /// no unfolding or recursive single-contributor shape guess is involved.
    fn generalize_bottom_leaves(&mut self, ty: Type) -> Type {
        // Production callers normalize mutability before selection. Unknown
        // access is still invariant here; mutability is never generalized.
        let mut indices = FxHashMap::default();
        let mut states = vec![(ty, true)];
        indices.insert((ty, true), Type::new_local(0));
        let mut kinds = Vec::new();
        let mut cursor = 0;
        while cursor < states.len() {
            let (ty, positive) = states[cursor];
            let mut kind = ty.data().clone();
            let mut request = |ty: Type, positive: bool| {
                *indices.entry((ty, positive)).or_insert_with(|| {
                    let index = Type::new_local(states.len() as u32);
                    states.push((ty, positive));
                    index
                })
            };
            match &mut kind {
                TypeKind::Never if positive => kind = TypeKind::Variable(self.fresh_type_var()),
                TypeKind::Function(function) => {
                    for arg in &mut function.args {
                        if arg.mut_ty == MutType::constant() {
                            arg.ty = request(arg.ty, !positive);
                        }
                    }
                    function.ret = request(function.ret, positive);
                }
                // Nominal parameters and writable capabilities retain storage identity.
                TypeKind::Named(_) | TypeKind::Subscript(_) => {}
                _ => kind.for_each_inner_type_mut(|ty| *ty = request(*ty, positive)),
            }
            kinds.push(kind);
            cursor += 1;
        }
        store_types(&kinds)[0]
    }

    /// `ty` with a fresh effect variable for each callable and subscript member, except under
    /// named types, whose arguments keep their identity.
    pub(super) fn fresh_callable_effects(&mut self, ty: Type) -> Type {
        let mut indices = FxHashMap::from_iter([(ty, Type::new_local(0))]);
        let mut states = vec![ty];
        let mut kinds = Vec::new();
        let mut cursor = 0;
        while cursor < states.len() {
            let mut kind = states[cursor].data().clone();
            if !matches!(kind, TypeKind::Named(_)) {
                kind.for_each_inner_type_mut(|child| {
                    *child = *indices.entry(*child).or_insert_with(|| {
                        let index = Type::new_local(states.len() as u32);
                        states.push(*child);
                        index
                    });
                });
                match &mut kind {
                    TypeKind::Function(function) => {
                        function.effects = EffType::single_variable(self.fresh_effect_var())
                    }
                    TypeKind::Subscript(subscript) => {
                        for member in [&mut subscript.ref_member, &mut subscript.mut_member]
                            .into_iter()
                            .flatten()
                        {
                            member.effects = EffType::single_variable(self.fresh_effect_var());
                        }
                    }
                    _ => {}
                }
            }
            kinds.push(kind);
            cursor += 1;
        }
        store_types(&kinds)[0]
    }

    /// Equality publication concerns type structure, not independently tracked
    /// effect rows. When a component has a known common lower shape, give its
    /// roots separate effect rows and let the retained edges relate those rows.
    fn publish_component_shapes(
        &mut self,
        relations: &[TypeBound],
        publishing: bool,
    ) -> Result<bool, InternalCompilationError> {
        let mut neighbors: FxHashMap<TypeVar, Vec<TypeVar>> = FxHashMap::default();
        for bound in relations {
            if let (Some(left), Some(right)) = (
                bound.lower.data().as_variable().copied(),
                bound.upper.data().as_variable().copied(),
            ) {
                neighbors.entry(left).or_default().push(right);
                neighbors.entry(right).or_default().push(left);
            }
        }
        let mut roots: Vec<_> = neighbors.keys().copied().collect();
        roots.sort_by_key(|var| var.name());
        let mut component_indices = FxHashMap::default();
        let mut components = Vec::new();
        for root in roots {
            if component_indices.contains_key(&root) {
                continue;
            }
            let index = components.len();
            component_indices.insert(root, index);
            let mut component = vec![root];
            let mut cursor = 0;
            while cursor < component.len() {
                for next in &neighbors[&component[cursor]] {
                    if let Entry::Vacant(entry) = component_indices.entry(*next) {
                        entry.insert(index);
                        component.push(*next);
                    }
                }
                cursor += 1;
            }
            components.push(component);
        }
        if components.is_empty() {
            return Ok(false);
        }
        let inputs = self.input_variables()?;
        // Partition once instead of rescanning all relations for each component.
        // Preserve relation order within each group: products and diagnostics
        // use the first contributor. Component/BFS order is unchanged as well.
        let mut lowers = vec![Vec::new(); components.len()];
        let never = Type::never();
        for bound in relations {
            if bound.lower == never || bound.lower.data().as_variable().is_some() {
                continue;
            }
            if let Some(upper) = bound.upper.data().as_variable()
                && let Some(&index) = component_indices.get(upper)
            {
                lowers[index].push(*bound);
            }
        }
        let mut progress = false;
        for (component, lower) in components.into_iter().zip(lowers) {
            if lower
                .iter()
                .any(|b| b.lower.contains_any_ty_vars(&component))
            {
                continue;
            }
            let Reduced::Bound(mut shape, required) =
                self.reduce_bounds(&lower, BoundOperation::Join, publishing)?
            else {
                continue;
            };
            self.solve_required(&required, &lower)?;
            if component.iter().any(|v| inputs.contains(v)) {
                shape = self.generalize_bottom_leaves(shape);
            }
            for var in component {
                let ty = self.fresh_callable_effects(shape);
                self.unify_same_type(
                    Type::variable(var),
                    lower[0].upper_span,
                    ty,
                    lower[0].lower_span,
                )?;
            }
            progress = true;
        }
        Ok(progress)
    }

    /// Make `root` the bound `candidate` of `bounds`, after the relations that it requires.
    fn adopt_bound(
        &mut self,
        root: TypeVar,
        candidate: Type,
        required: &[Required],
        bounds: &[TypeBound],
        operation: BoundOperation,
    ) -> Result<(), InternalCompilationError> {
        let (root_span, candidate_span) = match operation {
            BoundOperation::Join => (bounds[0].upper_span, bounds[0].lower_span),
            BoundOperation::Meet => (bounds[0].lower_span, bounds[0].upper_span),
        };
        self.solve_required(required, bounds)?;
        self.unify_same_type(Type::variable(root), root_span, candidate, candidate_span)
    }

    /// Make the relations that a bound of `bounds` requires hold: the program needs them for the
    /// bound to exist, so they are solved together with the rest of inference, not asked about.
    fn solve_required(
        &mut self,
        required: &[Required],
        bounds: &[TypeBound],
    ) -> Result<(), InternalCompilationError> {
        let (left_span, right_span) = (bounds[0].lower_span, bounds[0].upper_span);
        for relation in required {
            match relation.relation {
                SubOrSameType::SubType => {
                    self.unify_sub_type(relation.left, left_span, relation.right, right_span)?
                }
                SubOrSameType::SameType => {
                    self.unify_same_type(relation.left, left_span, relation.right, right_span)?
                }
                other => unreachable!("a bound requires {other:?}"),
            }
        }
        Ok(())
    }

    /// The join or meet of `bounds`, taken as inference knows their types now: a choice made
    /// since they were collected may have told more about them. `publishing` tells that types are
    /// being published, see [`selected_bound`].
    fn reduce_bounds(
        &mut self,
        bounds: &[TypeBound],
        operation: BoundOperation,
        publishing: bool,
    ) -> Result<Reduced, InternalCompilationError> {
        let bounds = &bounds
            .iter()
            .map(|bound| {
                Ok(match operation {
                    BoundOperation::Join => TypeBound {
                        lower: self.normalize_type(bound.lower)?,
                        ..*bound
                    },
                    BoundOperation::Meet => TypeBound {
                        upper: self.normalize_type(bound.upper)?,
                        ..*bound
                    },
                })
            })
            .collect::<Result<Vec<_>, InternalCompilationError>>()?;
        if bounds.len() < 2
            || bounds.iter().all(|bound| match operation {
                BoundOperation::Join => bound.lower.is_constant(),
                BoundOperation::Meet => bound.upper.is_constant(),
            })
        {
            return self.reduce_bounds_inner(bounds, operation, publishing);
        }
        let snapshot = self.effects.snapshot();
        let result = self.reduce_bounds_inner(bounds, operation, publishing);
        if matches!(result, Ok(Reduced::Bound(..))) {
            self.effects.commit(snapshot);
        } else {
            self.effects.rollback_to(snapshot);
        }
        result
    }

    /// The bound of `bounds` and the relations that it requires. A required relation can let an
    /// optional decision of the same bound go the other way, such as keeping a writable member
    /// whose results it makes equal, so the bound is formed again assuming the relations that it
    /// requires, until it requires nothing more. They are those that the final bound needs from
    /// each contributor, as publication would form it, not those of the products along the way: a
    /// later contributor can make the bound need less.
    fn reduce_bounds_inner(
        &mut self,
        bounds: &[TypeBound],
        operation: BoundOperation,
        publishing: bool,
    ) -> Result<Reduced, InternalCompilationError> {
        let endpoint = |b: &TypeBound| match operation {
            BoundOperation::Join => b.lower,
            BoundOperation::Meet => b.upper,
        };
        let mut required = Vec::new();
        loop {
            let (candidate, along, awaits_publication) =
                match self.fold_bounds(bounds, operation, publishing, &required)? {
                    Fold::Formed(candidate, along, awaits_publication) => {
                        (candidate, along, awaits_publication)
                    }
                    Fold::Waits(reduced) => return Ok(reduced),
                };
            let mut more = Vec::new();
            if !along.is_empty() {
                for bound in bounds {
                    let _ = self.product(
                        candidate,
                        endpoint(bound),
                        operation,
                        true,
                        &required,
                        &mut more,
                    );
                }
                more.retain(|relation| !required.contains(relation));
            }
            if more.is_empty() {
                return Ok(if awaits_publication {
                    Reduced::AwaitsPublication
                } else {
                    Reduced::Bound(candidate, required)
                });
            }
            required.extend(more);
        }
    }

    /// Fold `bounds` into one bound, assuming that the relations `assumed` hold.
    fn fold_bounds(
        &mut self,
        bounds: &[TypeBound],
        operation: BoundOperation,
        publishing: bool,
        assumed: &[Required],
    ) -> Result<Fold, InternalCompilationError> {
        let endpoint = |b: &TypeBound| match operation {
            BoundOperation::Join => b.lower,
            BoundOperation::Meet => b.upper,
        };
        let Some(first) = bounds.first() else {
            return Ok(Fold::Waits(Reduced::Unresolved));
        };
        let mut candidate = endpoint(first);
        // The first pair whose meet collapsed, reported if no later bound justifies it.
        let mut collapse = None;
        // A contributor undecidable against the current candidate may become decidable once
        // other contributors refine it, for instance when a `Never` bound justifies a collapsed
        // meet. Defer it rather than give up, so the outcome does not depend on bound order.
        // Popped from the back, so reversed to keep span order for diagnostics.
        let mut pending: Vec<&TypeBound> = bounds[1..].iter().rev().collect();
        let mut deferred = Vec::new();
        // What the products along the way require beyond `assumed`.
        let mut along = Vec::new();
        // Whether a deferred contributor waits for more than what publication answers.
        let mut unresolved = false;
        let mut progress = false;
        while let Some(bound) = pending.pop().or_else(|| {
            if !mem::take(&mut progress) {
                return None;
            }
            pending = mem::take(&mut deferred);
            pending.reverse();
            unresolved = false;
            pending.pop()
        }) {
            let other = endpoint(bound);
            let result = self.product(candidate, other, operation, publishing, assumed, &mut along);
            match result {
                Ok(Some(ty)) => {
                    if collapse.is_none() && contains_collapsed_meet(ty) {
                        collapse = Some((other, bound.lower_span, candidate));
                    }
                    candidate = ty;
                    progress = true;
                }
                Err(BoundError::Unresolved) => {
                    unresolved = true;
                    deferred.push(bound);
                }
                Err(BoundError::AwaitsPublication) => deferred.push(bound),
                Err(BoundError::TooLarge(error)) => {
                    return Err(InternalCompilationError::type_limit_exceeded(error)
                        .locate_limit(bound.lower_span));
                }
                Ok(None) => {
                    if let (TypeKind::Named(current), TypeKind::Named(expected)) =
                        (&*other.data(), &*candidate.data())
                    {
                        if current.def != expected.def {
                            return Err(internal_compilation_error!(NamedTypeMismatch {
                                current_decl: current.def,
                                current_span: bound.lower_span,
                                expected_decl: expected.def,
                                expected_span: first.lower_span,
                            }));
                        }
                    }
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty: other,
                        current_span: bound.lower_span,
                        expected_ty: candidate,
                        expected_span: first.lower_span,
                        sub_or_same: SubOrSameType::SubType,
                    }));
                }
            }
        }
        if unresolved {
            return Ok(Fold::Waits(Reduced::Unresolved));
        }
        if !deferred.is_empty() {
            // Only answers that publication gives wait. Form the bound as publication would, to
            // learn what it requires: assuming that may settle them.
            for bound in deferred {
                match self.product(
                    candidate,
                    endpoint(bound),
                    operation,
                    true,
                    assumed,
                    &mut along,
                ) {
                    Ok(Some(ty)) => candidate = ty,
                    _ => return Ok(Fold::Waits(Reduced::AwaitsPublication)),
                }
            }
            return Ok(Fold::Formed(candidate, along, true));
        }
        if let Some((other, other_span, previous)) = collapse
            && contains_collapsed_meet(candidate)
        {
            return Err(internal_compilation_error!(TypeMismatch {
                current_ty: other,
                current_span: other_span,
                expected_ty: previous,
                expected_span: first.lower_span,
                sub_or_same: SubOrSameType::SubType,
            }));
        }
        Ok(Fold::Formed(candidate, along, false))
    }

    /// The join or meet of `left` and `right`, see [`selected_bound`].
    fn product(
        &mut self,
        left: Type,
        right: Type,
        operation: BoundOperation,
        publishing: bool,
        assumed: &[Required],
        required: &mut Vec<Required>,
    ) -> Result<Option<Type>, BoundError> {
        self.selection_stats.products += 1;
        if left.is_constant() && right.is_constant() {
            let context = BoundContext {
                effect_meet: None,
                publishing,
                assumed,
            };
            return selected_bound(left, right, operation, context, required);
        }
        let mut effect_meet = |left: &EffType, right: &EffType| {
            let result = EffType::single_variable(self.fresh_effect_var());
            let span = Location::new_synthesized();
            self.add_effect_inclusion(&result, span, left, span)
                .expect("fresh effect lower bound");
            self.add_effect_inclusion(&result, span, right, span)
                .expect("fresh effect lower bound");
            result
        };
        let context = BoundContext {
            effect_meet: Some(&mut effect_meet),
            publishing,
            assumed,
        };
        selected_bound(left, right, operation, context, required)
    }

    pub(super) fn log_bounds_stats(&self) {
        log::trace!(
            "type bounds: {} variables, {} retained relations, {:?}",
            self.ty_unification_table.len(),
            self.bounds.relations().count(),
            self.selection_stats
        );
    }

    /// Reconcile structure before defaulting without fixing pending outputs.
    pub(crate) fn prepare_type_bounds(&mut self) -> Result<(), InternalCompilationError> {
        self.solve_publication_bounds(false)
    }

    /// No subtype constraints are exported in schemes. Residual variable edges
    /// are strengthened simultaneously to equality, then all original seeds
    /// are checked again under that substitution. Call only after eligible
    /// defaults have reached a fixed point.
    pub(crate) fn publish_type_bounds(&mut self) -> Result<(), InternalCompilationError> {
        self.solve_publication_bounds(true)
    }

    fn solve_publication_bounds(
        &mut self,
        final_publication: bool,
    ) -> Result<(), InternalCompilationError> {
        let iteration_limit =
            100 + 16 * (self.ty_unification_table.len() + self.bounds.relations().count());
        self.solve_publication_bounds_with_limit(final_publication, iteration_limit)
    }

    fn solve_publication_bounds_with_limit(
        &mut self,
        final_publication: bool,
        iteration_limit: usize,
    ) -> Result<(), InternalCompilationError> {
        let mut iterations = 0;
        loop {
            // This is a robustness budget, not a proof of convergence. Keep it
            // active in release builds, including compilers hosted in Wasm.
            if iterations == iteration_limit {
                return Err(internal_compilation_error!(Internal {
                    span: self
                        .bounds
                        .relations()
                        .next()
                        .map_or(Location::new_synthesized(), |bound| bound.lower_span),
                    error: format!(
                        "type-bound publication failed to converge after {iteration_limit} rounds"
                    ),
                }));
            }
            iterations += 1;
            self.propagate_type_bounds()?;
            let phase = if final_publication {
                SelectionPhase::Publication
            } else {
                SelectionPhase::Preparation
            };
            if self.select_lower_bounds(false, phase)? {
                continue;
            }
            let blocked = if final_publication {
                self.variables_waiting_for_modes(&[])?
            } else {
                // Structural constraints describe the shape currently being
                // reconciled; they are not outputs awaiting an implementation.
                self.pending_bound_variables(false)?
            };
            let relations: Vec<_> = self
                .ordered_bounds()
                .into_iter()
                .filter(|bound| {
                    !bound
                        .lower
                        .inner_ty_vars()
                        .iter()
                        .chain(bound.upper.inner_ty_vars().iter())
                        .any(|var| blocked.contains(var))
                })
                .collect();
            if self.publish_component_shapes(&relations, final_publication)? {
                continue;
            }
            let mut merged = false;
            for bound in &relations {
                let left = bound.lower.data().as_variable().copied();
                let right = bound.upper.data().as_variable().copied();
                if let (Some(left), Some(right)) = (left, right) {
                    self.ty_unification_table
                        .unify_var_var(left, right)
                        .expect("normalized residual variables");
                    merged = true;
                }
            }
            if merged {
                continue;
            }
            // When a symbolic product is unresolved, retain expressible
            // relationships by strengthening its contributor group together.
            // This is deliberately not used by propagation.
            // Index once: scanning every relation for every root was quadratic
            // and repeatedly interned the same Type::variable inside filters.
            let mut lowers = FxHashMap::<TypeVar, Vec<TypeBound>>::default();
            let mut uppers = FxHashMap::<TypeVar, Vec<TypeBound>>::default();
            for bound in &relations {
                if let Some(root) = bound.upper.data().as_variable().copied() {
                    if bound.lower != Type::never() {
                        lowers.entry(root).or_default().push(*bound);
                    }
                }
                if let Some(root) = bound.lower.data().as_variable().copied() {
                    uppers.entry(root).or_default().push(*bound);
                }
            }
            let mut lower_roots: Vec<_> = lowers.keys().copied().collect();
            lower_roots.sort_by_key(|v| v.name());
            // Only a product that is unresolved is forced to one shape. Not one that waits for a
            // mode: the mode is decided first, see `finalize_type_bounds`, and the product is
            // computed then. Nor one that waits only for what publication answers: one shape
            // would decide what publication leaves generic.
            let modes_are_open = self.has_open_modes();
            let mut strengthened = false;
            for root in lower_roots {
                let lower = &lowers[&root];
                let recursive = lower
                    .iter()
                    .any(|bound| bound.lower.contains_any_type_var(root));
                if !recursive && (lower.len() < 2 || modes_are_open) {
                    continue;
                }
                let reduced = self.reduce_bounds(lower, BoundOperation::Join, final_publication)?;
                if recursive {
                    if let Reduced::Bound(candidate, required) = reduced {
                        self.adopt_bound(root, candidate, &required, lower, BoundOperation::Join)?;
                        strengthened = true;
                    }
                    continue;
                }
                if reduced != Reduced::Unresolved {
                    continue;
                }
                for bound in &lower[1..] {
                    self.unify_same_shape(
                        bound.lower,
                        bound.lower_span,
                        lower[0].lower,
                        lower[0].lower_span,
                    )?;
                }
                for b in lower.iter() {
                    if self.normalize_type(b.lower)? != b.lower {
                        strengthened = true;
                        break;
                    }
                }
            }
            if strengthened {
                continue;
            }
            let mut roots: Vec<_> = uppers.keys().copied().collect();
            roots.sort_by_key(|v| v.name());
            let mut progress = false;
            for root in roots {
                let upper = &uppers[&root];
                let reduced = self.reduce_bounds(upper, BoundOperation::Meet, final_publication)?;
                if let Reduced::Bound(candidate, required) = reduced {
                    self.adopt_bound(root, candidate, &required, upper, BoundOperation::Meet)?;
                    progress = true;
                } else if reduced == Reduced::Unresolved && upper.len() > 1 && !modes_are_open {
                    // Unknown leaves can prevent a shape-stable product. Strengthen this entire
                    // group to the same shape, then retry; no subtype bound escapes a scheme.
                    // What the product decides itself is not part of the shape.
                    for bound in &upper[1..] {
                        self.unify_same_shape(
                            bound.upper,
                            bound.upper_span,
                            upper[0].upper,
                            upper[0].upper_span,
                        )?;
                    }
                    if let Reduced::Bound(candidate, required) =
                        self.reduce_bounds(upper, BoundOperation::Meet, final_publication)?
                    {
                        self.adopt_bound(root, candidate, &required, upper, BoundOperation::Meet)?;
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
        self.propagate_type_bounds()?;
        self.normalize_remaining_constraints()?;
        if !final_publication || self.has_open_modes() {
            return Ok(());
        }
        // Never <: a is valid for every instantiation. All other residual
        // structural bounds must be discharged before a scheme can escape.
        let remaining: Vec<_> = self.bounds.relations().copied().collect();
        for bound in remaining {
            if bound.lower == Type::never() {
                continue;
            }
            if bound.lower.data().is_variable() || bound.upper.data().is_variable() {
                return Err(internal_compilation_error!(TypeMismatch {
                    current_ty: bound.lower,
                    current_span: bound.lower_span,
                    expected_ty: bound.upper,
                    expected_span: bound.upper_span,
                    sub_or_same: SubOrSameType::SubType,
                }));
            }
        }
        self.validate_type_coverage()
    }
}

/// Whether a selected bound still holds a meet of incompatible types.
fn contains_collapsed_meet(ty: Type) -> bool {
    let marker = collapsed_meet();
    let mut seen = FxHashSet::default();
    let mut pending = vec![ty];
    while let Some(ty) = pending.pop() {
        if ty == marker {
            return true;
        }
        if seen.insert(ty) {
            ty.data().for_each_inner_type(|child| pending.push(child));
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{super::unify::ObservableEffects, *};
    use itertools::Itertools;

    use crate::{
        SourceId,
        compiler::error::CompilationErrorImpl,
        module::id::Id,
        std::{logic::bool_type, math::int_type},
    };

    #[test]
    fn publication_budget_exhaustion_returns_an_internal_error() {
        for final_publication in [false, true] {
            let mut inference = UnifiedTypeInference::default();
            inference
                .solve_publication_bounds_with_limit(final_publication, 1)
                .unwrap();
            let error = inference
                .solve_publication_bounds_with_limit(final_publication, 0)
                .unwrap_err();
            assert!(matches!(
                error.into_inner(),
                CompilationErrorImpl::Internal { error, .. }
                    if error == "type-bound publication failed to converge after 0 rounds"
            ));

            let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
            let span = Location::new_synthesized();
            inference.bounds.insert(TypeBound {
                lower: int_type(),
                lower_span: span,
                upper: Type::variable_id(0),
                upper_span: span,
            });
            // Selecting the lower bound makes progress, but must not renew
            // the budget: another round is needed to establish convergence.
            let error = inference
                .solve_publication_bounds_with_limit(final_publication, 1)
                .unwrap_err();
            assert!(matches!(
                error.into_inner(),
                CompilationErrorImpl::Internal { error, .. }
                    if error == "type-bound publication failed to converge after 1 rounds"
            ));
            inference
                .solve_publication_bounds(final_publication)
                .unwrap();
            assert_eq!(
                inference.normalize_type(Type::variable_id(0)).unwrap(),
                int_type()
            );
        }
    }

    #[test]
    fn component_publication_keeps_disjoint_shapes_and_effect_rows_independent() {
        const COMPONENTS: u32 = 32;
        let mut inference = UnifiedTypeInference::new_with_ty_vars(2 * COMPONENTS + 5);
        let span = Location::new_synthesized();
        let edge = |lower, upper| TypeBound {
            lower,
            lower_span: span,
            upper,
            upper_span: span,
        };
        let variable = Type::variable_id;
        let bottom = Type::nullary_function_by_val(Type::never());
        let result = |index| {
            if index % 2 == 0 {
                int_type()
            } else {
                bool_type()
            }
        };
        let mut relations = Vec::new();
        for index in (0..COMPONENTS).rev() {
            relations.push(edge(variable(2 * index), variable(2 * index + 1)));
            relations.push(edge(bottom, variable(2 * index)));
        }
        for index in 0..COMPONENTS {
            relations.push(edge(
                Type::nullary_function_by_val(result(index)),
                variable(2 * index + 1),
            ));
            relations.push(edge(Type::never(), variable(2 * index)));
        }
        let empty = 2 * COMPONENTS;
        let recursive = empty + 2;
        let singleton = empty + 4;
        relations.extend([
            edge(variable(empty), variable(empty + 1)),
            edge(variable(recursive), variable(recursive + 1)),
            edge(
                Type::nullary_function_by_val(variable(recursive)),
                variable(recursive + 1),
            ),
            edge(bottom, variable(singleton)),
            edge(bottom, Type::nullary_function_by_val(int_type())),
        ]);
        assert!(
            inference
                .publish_component_shapes(&relations, false)
                .unwrap()
        );
        let mut effects = FxHashSet::default();
        for index in 0..COMPONENTS {
            for var in [2 * index, 2 * index + 1] {
                let ty = inference.normalize_type(variable(var)).unwrap();
                let data = ty.data();
                let function = data.as_function().unwrap();
                assert_eq!(function.ret, result(index));
                assert!(effects.insert(function.effects.to_single_variable().unwrap()));
            }
        }
        for var in empty..=singleton {
            assert_eq!(
                inference.normalize_type(variable(var)).unwrap(),
                variable(var)
            );
        }
    }

    #[test]
    fn component_publication_preserves_component_and_contributor_diagnostic_order() {
        use crate::compiler::error::CompilationErrorImpl;
        let mut inference = UnifiedTypeInference::new_with_ty_vars(4);
        let location =
            |offset| Location::new(offset, offset + 1, Location::new_synthesized().source_id);
        let edge = |lower, upper, offset| TypeBound {
            lower,
            lower_span: location(offset),
            upper,
            upper_span: location(offset),
        };
        let int = Type::nullary_function_by_val(int_type());
        let boolean = Type::nullary_function_by_val(bool_type());
        let variable = Type::variable_id;
        // Component 2 appears first, but component 0 must still publish first.
        // Its contributors retain input order, even with spans in reverse order.
        let relations = [
            edge(variable(2), variable(3), 0),
            edge(variable(0), variable(1), 1),
            edge(boolean, variable(2), 2),
            edge(int, variable(1), 50),
            edge(int, variable(3), 40),
            edge(boolean, variable(0), 5),
        ];
        let error = inference
            .publish_component_shapes(&relations, false)
            .unwrap_err();
        let CompilationErrorImpl::TypeMismatch {
            current_ty,
            current_span,
            expected_ty,
            expected_span,
            ..
        } = error.into_inner()
        else {
            panic!("expected callable mismatch");
        };
        assert_eq!((current_ty, current_span), (boolean, location(5)));
        assert_eq!((expected_ty, expected_span), (int, location(50)));
    }

    #[test]
    fn immutable_bound_comparisons_survive_rebuilds_and_rollback() {
        let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
        let span = Location::new_synthesized();
        let lower = Type::nullary_function_by_val(Type::never());
        let upper = Type::nullary_function_by_val(int_type());
        let a = Type::variable_id(0);
        let b = Type::variable_id(1);
        for (lower, upper) in [(lower, a), (a, upper), (b, a)] {
            inference.unify_sub_type(lower, span, upper, span).unwrap();
        }
        let snapshot = inference.snapshot();
        inference.propagate_type_bounds().unwrap();
        assert!(inference.checked_bounds.contains(&(lower, upper)));
        let comparisons = inference.selection_stats.structural_comparisons;
        inference.unify_same_type(b, span, lower, span).unwrap();
        inference.propagate_type_bounds().unwrap();
        assert_eq!(
            inference.selection_stats.structural_comparisons,
            comparisons
        );
        inference.rollback_to(snapshot);
        inference.propagate_type_bounds().unwrap();
        assert_eq!(
            inference.selection_stats.structural_comparisons,
            comparisons
        );
        inference
            .unify_same_type(b, span, Type::nullary_function_by_val(bool_type()), span)
            .unwrap();
        assert!(inference.propagate_type_bounds().is_err());
        assert_eq!(inference.checked_bounds.len(), 1);
    }

    #[test]
    fn symbolic_effect_comparisons_are_not_cached() {
        use crate::types::{effects::PrimitiveEffect, r#type::FnType};
        let mut inference = UnifiedTypeInference::default();
        let span = Location::new_synthesized();
        let effect = EffType::single_variable(inference.fresh_effect_var());
        let lower = Type::function_type(FnType::new(vec![], int_type(), effect.clone()));
        let upper = Type::nullary_function_by_val(int_type());
        inference.bounds.insert(TypeBound {
            lower,
            lower_span: span,
            upper,
            upper_span: span,
        });
        let snapshot = inference.snapshot();
        inference.propagate_type_bounds().unwrap();
        assert!(inference.checked_bounds.is_empty());
        inference.rollback_to(snapshot);
        inference
            .unify_same_effect(
                &effect,
                span,
                &EffType::single_primitive(PrimitiveEffect::Write),
                span,
            )
            .unwrap();
        assert!(inference.propagate_type_bounds().is_err());
    }

    #[test]
    fn discharged_bounds_are_restored_by_speculative_rollback() {
        let span = Location::new_synthesized();
        let var = Type::variable_id(0);
        let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
        inference
            .unify_sub_type(var, span, int_type(), span)
            .unwrap();
        let snapshot = inference.snapshot();
        inference
            .unify_same_type(var, span, Type::never(), span)
            .unwrap();
        inference.propagate_type_bounds().unwrap();
        assert_eq!(inference.bounds.relations().count(), 0);
        inference.rollback_to(snapshot);
        inference
            .unify_same_type(var, span, bool_type(), span)
            .unwrap();
        assert!(inference.propagate_type_bounds().is_err());
    }

    #[test]
    fn selected_bounds_hold_for_every_remaining_model_instantiation() {
        let domain = [
            (Type::never(), 0_u8),
            (int_type(), 1),
            (bool_type(), 2),
            (Type::nullary_function_by_val(Type::never()), 4),
            (Type::nullary_function_by_val(int_type()), 12),
        ];
        let terms: Vec<_> = [Type::variable_id(0), Type::variable_id(1)]
            .into_iter()
            .chain(domain.iter().map(|(ty, _)| *ty))
            .collect();
        let edges: Vec<_> = terms
            .iter()
            .flat_map(|a| terms.iter().map(move |b| (*a, *b)))
            .collect();
        let span = Location::new_synthesized();
        for (i, first) in edges.iter().enumerate() {
            for second in &edges[i..] {
                let mut accepted = None;
                for inputs in [[*first, *second], [*second, *first]] {
                    let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
                    let result = inputs
                        .iter()
                        .try_for_each(|(a, b)| inference.unify_sub_type(*a, span, *b, span))
                        .and_then(|()| inference.publish_type_bounds());
                    if let Some(previous) = accepted {
                        assert_eq!(previous, result.is_ok(), "{inputs:?}");
                    }
                    accepted = Some(result.is_ok());
                    if result.is_err() {
                        continue;
                    }
                    inference
                        .minimize_unobservable_effects(&ObservableEffects::default())
                        .unwrap();
                    inference.finalize_effects().unwrap();
                    for x in 0..domain.len() {
                        for y in 0..domain.len() {
                            let assignment = [x, y];
                            let mut value = |ty| {
                                let ty = inference.substitute_in_type(ty).unwrap();
                                if let Some(var) = ty.data().as_variable() {
                                    domain[assignment[var.name() as usize]].1
                                } else {
                                    domain
                                        .iter()
                                        .find(|(t, _)| *t == ty)
                                        .expect("model is closed")
                                        .1
                                }
                            };
                            for (a, b) in inputs {
                                let (a, b) = (value(a), value(b));
                                assert_eq!(a & b, a, "{inputs:?}, assignment {assignment:?}");
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_collapsed_meet_is_rejected_unless_a_bound_justifies_it_in_any_order() {
        // Selection folds bounds in span order, so spans set the order.
        let span = |position| Location::new_usize(position, position + 1, SourceId::from_index(1));
        let var = Type::variable_id(0);
        let unknown = Type::variable_id(1);
        let returning = |ty| Type::nullary_function_by_val(ty);
        let select = |uppers: Vec<Type>| {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
            for (position, upper) in uppers.into_iter().enumerate() {
                inference
                    .unify_sub_type(var, span(position), upper, span(position))
                    .unwrap();
            }
            inference
                .publish_type_bounds()
                .map(|()| inference.substitute_in_type(var).unwrap())
        };
        let int = returning(int_type());
        let bool = returning(bool_type());
        let never = returning(Type::never());
        let symbolic = returning(unknown);
        for (uppers, expected) in [
            (vec![int, bool], None),
            (vec![int, bool, never], Some(never)),
            // An unresolved contributor must not stop the fold before the justifying bound.
            (vec![int, bool, symbolic, never], Some(never)),
            (vec![int, bool, symbolic], None),
        ] {
            let count = uppers.len();
            for order in uppers.into_iter().permutations(count) {
                let result = select(order.clone());
                match expected {
                    Some(expected) => assert_eq!(result.unwrap(), expected, "{order:?}"),
                    None => assert!(result.is_err(), "{order:?}"),
                }
            }
        }
    }

    #[test]
    fn selection_waits_for_late_equalities_and_rolls_back_bounds() {
        let span = Location::new_synthesized();
        let result = Type::variable_id(0);
        let joined = Type::variable_id(1);
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
            let snapshot = inference.snapshot();
            for step in order {
                match step {
                    0 => inference
                        .unify_sub_type(Type::nullary_function_by_val(result), span, joined, span)
                        .unwrap(),
                    1 => inference
                        .unify_sub_type(
                            Type::nullary_function_by_val(int_type()),
                            span,
                            joined,
                            span,
                        )
                        .unwrap(),
                    _ => inference
                        .unify_same_type(result, span, Type::never(), span)
                        .unwrap(),
                }
            }
            inference.publish_type_bounds().unwrap();
            assert_eq!(
                inference.substitute_in_type(joined).unwrap(),
                Type::nullary_function_by_val(int_type())
            );
            inference.rollback_to(snapshot);
            assert_eq!(inference.substitute_in_type(result).unwrap(), result);
            assert_eq!(inference.substitute_in_type(joined).unwrap(), joined);
            assert_eq!(inference.bounds.relations().count(), 0);
            assert!(inference.bottom_sources.is_empty());
        }
    }

    #[test]
    fn dependent_recursive_selection_uses_equation_validation() {
        let span = Location::new_synthesized();
        let a = Type::variable_id(0);
        let b = Type::variable_id(1);
        for reversed in [false, true] {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
            let mut inputs = [(a, Type::tuple([b])), (b, Type::tuple([a]))];
            if reversed {
                inputs.reverse();
            }
            for (lower, upper) in inputs {
                inference.unify_sub_type(lower, span, upper, span).unwrap();
            }
            assert!(inference.publish_type_bounds().is_err());
            assert_eq!(inference.ty_unification_table.len(), 2);
        }
    }

    #[test_log::test]
    fn selection_batches_long_chains_and_dense_components() {
        let span = Location::new_synthesized();
        for (count, dense) in [(1024, false), (64, true)] {
            for reverse in [false, true] {
                let mut inference = UnifiedTypeInference::new_with_ty_vars(count);
                let mut edges = Vec::new();
                for i in 0..count - 1 {
                    for j in i + 1..if dense { count } else { i + 2 } {
                        edges.push((Type::variable_id(i), Type::variable_id(j)));
                    }
                }
                if reverse {
                    edges.reverse();
                }
                for (a, b) in edges {
                    inference.unify_sub_type(a, span, b, span).unwrap();
                }
                inference
                    .unify_sub_type(int_type(), span, Type::variable_id(0), span)
                    .unwrap();
                assert!(
                    inference
                        .select_lower_bounds(false, SelectionPhase::Inference)
                        .unwrap()
                );
                for i in 0..count {
                    assert_eq!(
                        inference.substitute_in_type(Type::variable_id(i)).unwrap(),
                        int_type()
                    );
                }
                // The first root is forced immediately by its maximal lower bound.
                assert_eq!(inference.selection_stats.selections, count as usize - 1);
                assert!(inference.selection_stats.normalizations <= 2);
                assert!(
                    !inference
                        .select_lower_bounds(false, SelectionPhase::Inference)
                        .unwrap()
                );
                inference.log_bounds_stats();
            }
        }
    }

    #[test]
    fn selection_waits_for_unconstrained_predecessors() {
        let span = Location::new_synthesized();
        let mut inference = UnifiedTypeInference::new_with_ty_vars(3);
        for (a, b) in [
            (Type::variable_id(0), Type::variable_id(1)),
            (Type::variable_id(1), Type::variable_id(2)),
            (
                Type::nullary_function_by_val(Type::never()),
                Type::variable_id(1),
            ),
        ] {
            inference.unify_sub_type(a, span, b, span).unwrap();
        }
        assert!(
            !inference
                .select_lower_bounds(false, SelectionPhase::Inference)
                .unwrap()
        );
        assert_eq!(
            inference.substitute_in_type(Type::variable_id(2)).unwrap(),
            Type::variable_id(2)
        );
    }

    #[test]
    fn selection_without_contributors_still_saturates_bounds() {
        let span = Location::new_synthesized();
        for phase in [
            SelectionPhase::Inference,
            SelectionPhase::Preparation,
            SelectionPhase::Publication,
        ] {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
            let a = Type::variable_id(0);
            let b = Type::variable_id(1);
            for (lower, upper) in [(a, b), (b, a)] {
                inference.unify_sub_type(lower, span, upper, span).unwrap();
            }
            // Neither variable has a concrete contributor, but the cycle must
            // still collapse before selection reports that it made no choice.
            assert!(!inference.select_lower_bounds(false, phase).unwrap());
            assert_eq!(
                inference.normalize_type(a).unwrap(),
                inference.normalize_type(b).unwrap()
            );
            assert_eq!(inference.selection_stats.selections, 0);

            // A structural pair also has no variable to select. Its queued
            // check must not disappear behind the empty-contributor return.
            inference.bounds.insert(TypeBound {
                lower: Type::nullary_function_by_val(int_type()),
                lower_span: span,
                upper: Type::nullary_function_by_val(bool_type()),
                upper_span: span,
            });
            assert!(inference.select_lower_bounds(false, phase).is_err());
        }
    }

    #[test]
    fn bottom_generalization_requires_known_read_only_access() {
        use crate::types::r#type::{FnArgType, FnType};
        let inner = Type::function_type(FnType::new_mut_resolved(
            [(Type::never(), false)],
            Type::unit(),
            Default::default(),
        ));
        for access in [
            MutType::constant(),
            MutType::mutable(),
            MutType::variable_id(0),
        ] {
            let mut inference = UnifiedTypeInference::default();
            let outer = Type::function_type(FnType::new(
                vec![FnArgType::new(inner, access)],
                Type::unit(),
                Default::default(),
            ));
            let generalized = inference.generalize_bottom_leaves(outer);
            if access == MutType::constant() {
                assert_eq!(generalized.inner_ty_vars().len(), 1);
            } else {
                assert_eq!(generalized, outer);
            }
        }
    }

    #[test]
    fn unsuccessful_reduction_rolls_back_all_effect_meets() {
        use crate::types::r#type::FnType;
        let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
        let first = EffType::single_variable(inference.fresh_effect_var());
        let second = EffType::single_variable(inference.fresh_effect_var());
        let function = |ret, effects| Type::function_type(FnType::new(vec![], ret, effects));
        let span = Location::new_synthesized();
        let bounds: Vec<_> = [
            function(int_type(), first),
            function(int_type(), second),
            function(Type::variable_id(0), Default::default()),
        ]
        .into_iter()
        .map(|upper| TypeBound {
            lower: Type::variable_id(0),
            lower_span: span,
            upper,
            upper_span: span,
        })
        .collect();
        let before = inference.effects.var_count();
        assert!(
            inference
                .reduce_bounds(&bounds, BoundOperation::Meet, false)
                .unwrap()
                == Reduced::Unresolved
        );
        assert_eq!(inference.effects.var_count(), before);
    }

    #[test]
    fn pending_trait_outputs_block_prepublication_selection() {
        use crate::{
            module::{LocalTraitId, ModuleId, TraitId},
            types::type_scheme::PubTypeConstraint,
        };
        let mut inference = UnifiedTypeInference::new_with_ty_vars(3);
        let input = Type::variable_id(0);
        let output = Type::variable_id(1);
        let nested = Type::variable_id(2);
        let span = Location::new_synthesized();
        inference
            .unify_sub_type(
                Type::nullary_function_by_val(Type::never()),
                span,
                output,
                span,
            )
            .unwrap();
        inference
            .remaining_ty_constraints
            .push(PubTypeConstraint::new_have_trait(
                TraitId::new(ModuleId::new(0), LocalTraitId::new(0)),
                vec![input],
                vec![output],
                vec![],
                span,
            ));
        inference
            .unify_sub_type(Type::nullary_function_by_val(output), span, nested, span)
            .unwrap();
        assert!(
            !inference
                .select_lower_bounds(false, SelectionPhase::Inference)
                .unwrap()
        );
        assert_eq!(inference.substitute_in_type(output).unwrap(), output);
        assert_eq!(inference.substitute_in_type(nested).unwrap(), nested);
        // A later implementation determines the exact output, which is wider
        // than the current lower contributor. Saturation must still accept it.
        let actual = Type::nullary_function_by_val(int_type());
        inference
            .unify_same_type(output, span, actual, span)
            .unwrap();
        inference.propagate_type_bounds().unwrap();
        assert_eq!(inference.substitute_in_type(output).unwrap(), actual);
    }
}
