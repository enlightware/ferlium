// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{borrow::Borrow, mem};

use ena::unify::{InPlace, InPlaceUnificationTable, NoError, Snapshot, UnifyValue};
use ustr::Ustr;

use super::{constraints::EffectConstraint, tables::Revision};
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    module::TraitId,
    parser::location::Location,
    types::{
        effects::{EffType, Effect, EffectNames, EffectVar, EffectVarKey},
        r#type::{FnType, SubscriptMemberType, SubscriptType, Type, TypeKind},
    },
};

/// Diagnostic origin for internal effect inclusion constraints.
#[derive(Debug, Clone)]
pub(crate) enum EffectConstraintOrigin {
    Inference,
    TraitMethodImpl {
        trait_id: TraitId,
        method_name: Ustr,
        impl_span: Location,
    },
    /// An output effect of a trait application, related to the one of its implementation.
    TraitOutput {
        trait_id: TraitId,
        output: Ustr,
        span: Location,
    },
}

impl EffectConstraintOrigin {
    fn is_trait_method_impl(&self) -> bool {
        matches!(self, Self::TraitMethodImpl { .. })
    }

    /// The origin to report a requirement that does not hold: an impl method check is the most
    /// useful diagnostic, wherever it took part, then the origin of the requirement itself.
    fn of_requirement<const N: usize>(requirement: &Self, others: [&Self; N]) -> Self {
        others
            .into_iter()
            .find(|origin| origin.is_trait_method_impl())
            .unwrap_or(requirement)
            .clone()
    }
}

/// An effect inclusion `lower ⊆ upper`, as stated.
#[derive(Debug, Clone)]
struct EffectInclusion {
    lower: EffType,
    lower_span: Location,
    upper: EffType,
    upper_span: Location,
    origin: EffectConstraintOrigin,
}

/// The constraint that brought an atom into a least solution, or a ceiling.
#[derive(Debug, Clone)]
struct BoundSource {
    span: Location,
    origin: EffectConstraintOrigin,
}

/// What the solver knows about an effect variable, see `EffectSolver::knowledge`.
#[derive(PartialEq, Eq)]
pub(super) struct EffectKnowledge {
    root: EffectVar,
    lower: EffType,
    ceiling: Option<EffType>,
    successors: FxHashSet<(EffectVar, EffType)>,
    predecessors: FxHashSet<(EffectVar, EffType)>,
    alias: Option<EffType>,
    deferred: usize,
}

#[derive(Debug, Clone)]
struct Ceiling {
    row: EffType,
    source: BoundSource,
}

/// What the solver knows about a class of equal effect variables.
///
/// Atoms are primitive effects and rigid variables: declared effect variables, which stand for
/// any row and are never solved. All bounds are kept exactly, as rows of atoms: `lower` is the
/// least solution, `ceiling` the intersection of the rows the class must fit in, and
/// `successors` the masked inclusions `self ⊆ (mask, var)`; `predecessors` mirrors them for
/// replay. A class equal to a row with several variables is an alias of that row: its own bounds
/// were replayed on the row.
#[derive(Debug, Clone, Default)]
pub struct EffectClass {
    rigid: bool,
    /// The smallest variable of the class, which names it.
    smallest: Option<EffectVar>,
    lower: EffType,
    lower_sources: Vec<(Effect, BoundSource)>,
    ceiling: Option<Ceiling>,
    successors: Vec<(EffectVar, EffType)>,
    predecessors: Vec<(EffectVar, EffType)>,
    alias: Option<EffType>,
}

impl EffectClass {
    fn with_lower(effect: Effect, source: BoundSource) -> Self {
        Self {
            lower: EffType::single(effect),
            lower_sources: vec![(effect, source)],
            ..Self::default()
        }
    }

    fn lower_source(&self, effect: Effect) -> BoundSource {
        self.lower_sources
            .iter()
            .find(|(atom, _)| *atom == effect)
            .map(|(_, source)| source.clone())
            .expect("every atom of a least solution has a source")
    }
}

/// Classes merge by joining their bounds; the solver checks the result.
impl UnifyValue for EffectClass {
    type Error = NoError;

    fn unify_values(a: &Self, b: &Self) -> Result<Self, Self::Error> {
        let mut lower_sources = a.lower_sources.clone();
        for (effect, source) in &b.lower_sources {
            if !a.lower.contains(*effect) {
                lower_sources.push((*effect, source.clone()));
            }
        }
        let ceiling = match (&a.ceiling, &b.ceiling) {
            (None, ceiling) | (ceiling, None) => ceiling.clone(),
            (Some(a), Some(b)) => {
                let row = a.row.intersection(&b.row);
                let source = if row == a.row { &a.source } else { &b.source };
                Some(Ceiling {
                    row,
                    source: source.clone(),
                })
            }
        };
        let mut successors = a.successors.clone();
        extend_edges(&mut successors, &b.successors);
        let mut predecessors = a.predecessors.clone();
        extend_edges(&mut predecessors, &b.predecessors);
        let smallest = match (a.smallest, b.smallest) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (smallest, None) | (None, smallest) => smallest,
        };
        Ok(Self {
            rigid: a.rigid || b.rigid,
            smallest,
            lower: a.lower.union(&b.lower),
            lower_sources,
            ceiling,
            successors,
            predecessors,
            alias: a.alias.clone().or_else(|| b.alias.clone()),
        })
    }
}

fn extend_edges(edges: &mut Vec<(EffectVar, EffType)>, new: &[(EffectVar, EffType)]) {
    for edge in new {
        if !edges.contains(edge) {
            edges.push(edge.clone());
        }
    }
}

pub(crate) struct EffectSolverSnapshot {
    table: Snapshot<InPlace<EffectVarKey>>,
    deferred_inclusions: Vec<EffectInclusion>,
    publishing: bool,
}

/// Which effect relations an [`EffectSolver`] makes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum EffectRelating {
    /// Every equality and inclusion.
    #[default]
    All,
    /// None: every equality and inclusion holds and leaves no trace.
    Nothing,
    /// Those of a trial, which answers a question and is rolled back. The variables made
    /// before `first` are atoms, as rigid variables are, so relating keeps every choice that
    /// they leave open. A variable of the trial is given no ceiling: its least solution then
    /// depends on no order, until the trial reads it there, see
    /// [`EffectSolver::read_at_least_solution`], and it is that row from then on. So a relation
    /// fails only between rows, which leaves nothing behind: it is left out rather than
    /// reported, as it may hold once the variables made before are solved.
    Trial { first: EffectVar },
}

/// Solver state for inferred effect variables and effect relations.
///
/// Every inclusion is split per solvable variable into lower bounds, ceilings and masked
/// inclusions over atoms (primitive effects and rigid variables), all kept exactly, so the least
/// solution and its checks do not depend on the order in which constraints arrive. Inclusions
/// into rows with several solvable variables are disjunctions: they are deferred, and
/// materialized conservatively when deferred inclusions are expanded. Equalities unify rows.
///
/// Readers see the solution through substitution. While constraints are added, a variable maps to
/// its least atoms and itself, or to its row once its bounds determine it. Once effects are
/// finalized, a variable bounded by a ceiling maps to the largest row its ceilings allow, and the
/// other variables are merged along their inclusions, each mapping to its least atoms and its
/// group's representative: the group's rigid variable if its least solution holds exactly one,
/// otherwise its smallest variable.
#[derive(Default, Debug, Clone)]
pub(crate) struct EffectSolver {
    table: InPlaceUnificationTable<EffectVarKey>,
    constraints: Vec<EffectConstraint>,
    deferred_inclusions: Vec<EffectInclusion>,
    publishing: bool,
    publication: Option<PublicationView>,
    substitution_revision: Revision,
    /// The declared names of rigid variables, for diagnostics.
    rigid_names: FxHashMap<EffectVar, Ustr>,
    /// Which effect relations are made, see [`EffectRelating`].
    relating: EffectRelating,
    /// Snapshots not yet rolled back or committed: ena records every change while one is open.
    open_snapshots: usize,
    /// Whether a relation of a trial is being made: what it is made of fails with it.
    in_trial_relation: bool,
}

/// The substitution of class roots once effects are finalized.
#[derive(Debug, Clone)]
struct PublicationView {
    roots: FxHashMap<EffectVar, EffType>,
}

impl EffectSolver {
    // Changes to existing classes or the substitution view invalidate both caches.
    // Fresh independent roots only require rebuilding the publication view.
    // The revision is monotonic across rollback; it is not solver progress.
    fn invalidate_publication(&mut self) {
        self.substitution_revision.advance();
        self.publication = None;
    }

    pub(super) fn substitution_revision(&self) -> Revision {
        self.substitution_revision
    }

    pub(crate) fn fresh_var(&mut self) -> EffectVar {
        // The publication view needs an entry for the new root, but allocating
        // an independent variable cannot change substitution of existing terms.
        self.publication = None;
        let var = self.table.new_key(EffectClass::default());
        self.table.union_value(
            var,
            EffectClass {
                smallest: Some(var),
                ..EffectClass::default()
            },
        );
        var
    }

    /// A declared effect variable: an atom, which stands for any row and is never solved.
    pub(crate) fn fresh_rigid_var(&mut self, name: Option<Ustr>) -> EffectVar {
        self.publication = None;
        let var = self.table.new_key(EffectClass {
            rigid: true,
            ..EffectClass::default()
        });
        if let Some(name) = name {
            self.rigid_names.insert(var, name);
        }
        var
    }

    /// Stop relating effects: every equality and inclusion asked from now on holds, and leaves
    /// no trace. This is for an inference that only seeks types, which effects do not decide.
    pub(crate) fn ignore_effects(&mut self) {
        self.relating = EffectRelating::Nothing;
    }

    /// Set which effect relations are made, and return which were before.
    pub(crate) fn set_relating(&mut self, relating: EffectRelating) -> EffectRelating {
        mem::replace(&mut self.relating, relating)
    }

    /// Whether the relations made are those of a trial, see [`EffectRelating::Trial`].
    pub(crate) fn in_trial(&self) -> bool {
        matches!(self.relating, EffectRelating::Trial { .. })
    }

    /// The written names of the variables in `rows`, for a diagnostic.
    fn effect_names(&self, rows: &[&EffType]) -> EffectNames {
        let mut names = Vec::new();
        for row in rows {
            for var in row.inner_vars() {
                if let Some(name) = self.rigid_names.get(&var)
                    && !names.iter().any(|(named, _)| *named == var)
                {
                    names.push((var, *name));
                }
            }
        }
        EffectNames(names)
    }

    fn invalid_effect_inclusion(
        &self,
        source: EffType,
        source_span: Location,
        target: EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> InternalCompilationError {
        let names = self.effect_names(&[&source, &target]);
        match origin {
            EffectConstraintOrigin::Inference => {
                internal_compilation_error!(InvalidEffectInclusion {
                    source,
                    source_span,
                    target,
                    target_span,
                    names,
                })
            }
            EffectConstraintOrigin::TraitMethodImpl {
                trait_id,
                method_name,
                impl_span,
            } => internal_compilation_error!(TraitMethodEffectMismatch {
                trait_ref: trait_id,
                method_name,
                expected: target,
                got: source,
                span: impl_span,
                names,
            }),
            EffectConstraintOrigin::TraitOutput {
                trait_id,
                output,
                span,
            } => internal_compilation_error!(TraitOutputEffectMismatch {
                trait_ref: trait_id,
                output,
                source,
                source_span,
                target,
                span,
                names,
            }),
        }
    }

    fn ensure_var(&mut self, var: EffectVar) {
        while self.table.len() <= var.name() as usize {
            self.fresh_var();
        }
    }

    pub(crate) fn fresh_var_ty(&mut self) -> EffType {
        EffType::single_variable(self.fresh_var())
    }

    pub(crate) fn snapshot(&mut self) -> EffectSolverSnapshot {
        self.open_snapshots += 1;
        EffectSolverSnapshot {
            table: self.table.snapshot(),
            deferred_inclusions: self.deferred_inclusions.clone(),
            publishing: self.publishing,
        }
    }

    /// Keep the changes since `snapshot`, which a snapshot further out can still undo.
    pub(crate) fn commit(&mut self, snapshot: EffectSolverSnapshot) {
        self.open_snapshots -= 1;
        self.table.commit(snapshot.table);
    }

    #[cfg(test)]
    pub(super) fn open_snapshots(&self) -> usize {
        self.open_snapshots
    }

    pub(crate) fn rollback_to(&mut self, snapshot: EffectSolverSnapshot) {
        self.open_snapshots -= 1;
        self.table.rollback_to(snapshot.table);
        self.deferred_inclusions = snapshot.deferred_inclusions;
        self.publishing = snapshot.publishing;
        self.invalidate_publication();
    }

    pub(super) fn add_same_constraint(
        &mut self,
        current: &EffType,
        current_span: Location,
        expected: &EffType,
        expected_span: Location,
    ) {
        if current == expected {
            return;
        }
        self.constraints.push(EffectConstraint::SameEffect {
            current: current.clone(),
            current_span,
            expected: expected.clone(),
            expected_span,
        });
    }

    pub(super) fn drain_constraints(&mut self) -> Vec<EffectConstraint> {
        mem::take(&mut self.constraints)
    }

    /// Return a row containing all of `deps`: a fresh variable bounded below by them, unless
    /// the union is already a row of primitives or a lone variable.
    pub(super) fn make_dependent_effect<T: Borrow<EffType> + Clone>(
        &mut self,
        deps: impl AsRef<[T]>,
    ) -> EffType {
        let deps = deps.as_ref();

        if deps.is_empty() {
            return EffType::empty();
        } else if deps.len() == 1 {
            return deps[0].borrow().clone();
        }

        let mut effects = deps[0].borrow().clone();
        for effect in &deps[1..] {
            effects.extend(effect.borrow());
        }

        if !effects.has_variables() || effects.to_single_variable().is_some() {
            return effects;
        }

        let effect_var = self.fresh_var_ty();
        let span = Location::new_synthesized();
        self.add_inclusion(
            effects,
            span,
            effect_var.clone(),
            span,
            EffectConstraintOrigin::Inference,
        )
        .expect("a fresh variable accepts any lower bound");
        effect_var
    }

    /// Make the two effects equal and return the resulting row.
    pub(super) fn unify_effects(
        &mut self,
        eff1: &EffType,
        eff2: &EffType,
        span: Location,
    ) -> Result<EffType, InternalCompilationError> {
        match (eff1.to_single_variable(), eff2.to_single_variable()) {
            (None, None) => Ok(eff1.union(eff2)),
            (var1, _) => {
                self.unify_same_effect(eff1, span, eff2, span)?;
                Ok(if var1.is_some() && eff2.to_single_variable().is_none() {
                    eff2.clone()
                } else {
                    eff1.clone()
                })
            }
        }
    }

    /// Give the top-level effects of a first-class callable-like type a fresh variable, bounded
    /// below by them if the type receives values (`widen`), above otherwise.
    ///
    /// Binding a type variable to a callable at a join point must not make the joined values
    /// share one effect variable: each relates to the fresh variable by inclusion.
    pub(crate) fn generalize_effectful_callable_type(&mut self, ty: Type, widen: bool) -> Type {
        use TypeKind::*;
        let ty_data = ty.data();
        match &*ty_data {
            Function(fn_ty) => {
                let fn_ty = fn_ty.clone();
                drop(ty_data);
                let effects = self.generalize_effect_type(&fn_ty.effects, widen);
                Type::function_type(FnType::new(fn_ty.args.clone(), fn_ty.ret, effects))
            }
            Subscript(subscript) => {
                let subscript = subscript.clone();
                drop(ty_data);
                let ref_member = subscript
                    .ref_member
                    .as_ref()
                    .map(|member| self.generalize_subscript_member(member, widen));
                let mut_member = subscript
                    .mut_member
                    .as_ref()
                    .map(|member| self.generalize_subscript_member(member, widen));
                Type::subscript_type(SubscriptType::new(
                    subscript.args.clone(),
                    subscript.ret,
                    ref_member,
                    mut_member,
                ))
            }
            _ => {
                drop(ty_data);
                ty
            }
        }
    }

    fn generalize_subscript_member(
        &mut self,
        member: &SubscriptMemberType,
        widen: bool,
    ) -> SubscriptMemberType {
        let effects = self.generalize_effect_type(&member.effects, widen);
        SubscriptMemberType::new(effects, member.result_convention)
    }

    fn generalize_effect_type(&mut self, effects: &EffType, widen: bool) -> EffType {
        let fresh = self.fresh_var_ty();
        let span = Location::new_synthesized();
        let (lower, upper) = if widen {
            (effects.clone(), fresh.clone())
        } else {
            (fresh.clone(), effects.clone())
        };
        self.add_inclusion(lower, span, upper, span, EffectConstraintOrigin::Inference)
            .expect("a fresh variable accepts any bound");
        fresh
    }

    /// Make current and target the same effect type.
    ///
    /// Equality unifies rows where that is exact, so that equal rows become the same row: two
    /// lone variables are merged, and a lone variable is aliased to the other row. Other
    /// equalities, such as `(read, a) = (read, b)`, which does not imply `a = b`, are kept as two
    /// inclusions.
    pub(crate) fn unify_same_effect(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_same_effect_with_origin(
            current,
            current_span,
            target,
            target_span,
            EffectConstraintOrigin::Inference,
        )
    }

    pub(crate) fn unify_same_effect_with_origin(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        if self.relating == EffectRelating::Nothing {
            return Ok(());
        }
        self.ensure_effect_vars(current);
        self.ensure_effect_vars(target);
        if !self.relates_in_trial() {
            return self.unify_same_effect_as_stated(
                current,
                current_span,
                target,
                target_span,
                origin,
            );
        }
        // In a trial, an equality that is not unified is two relations: each direction gives
        // what it can, and one that fails is left out alone, so what the other gives does not
        // depend on which relation came first.
        let mut unified = false;
        self.relate_in_trial(|solver| {
            unified = solver.unify_rows_where_exact(
                current,
                current_span,
                target,
                target_span,
                origin.clone(),
            )?;
            Ok(())
        })?;
        if unified {
            return Ok(());
        }
        self.add_effect_inclusion_with_origin(
            current,
            current_span,
            target,
            target_span,
            origin.clone(),
        )?;
        self.add_effect_inclusion_with_origin(target, target_span, current, current_span, origin)
    }

    /// Whether a relation asked now is one of a trial, rather than part of one being made.
    fn relates_in_trial(&self) -> bool {
        matches!(self.relating, EffectRelating::Trial { .. }) && !self.in_trial_relation
    }

    /// Make a relation in a trial: one that fails is left out, see [`EffectRelating::Trial`].
    fn relate_in_trial(
        &mut self,
        relation: impl FnOnce(&mut Self) -> Result<(), InternalCompilationError>,
    ) -> Result<(), InternalCompilationError> {
        self.in_trial_relation = true;
        let snapshot = self.snapshot();
        let related = relation(self);
        self.in_trial_relation = false;
        if related.is_ok() {
            self.commit(snapshot);
        } else {
            self.rollback_to(snapshot);
        }
        Ok(())
    }

    fn unify_same_effect_as_stated(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        log::trace!("effect equality: {current} = {target}");
        if self.unify_rows_where_exact(
            current,
            current_span,
            target,
            target_span,
            origin.clone(),
        )? {
            return Ok(());
        }
        self.add_effect_inclusion_with_origin(
            current,
            current_span,
            target,
            target_span,
            origin.clone(),
        )?;
        self.add_effect_inclusion_with_origin(target, target_span, current, current_span, origin)
    }

    /// Unify the rows of an equality where that is exact, see [`Self::unify_same_effect`];
    /// false if it is to be kept as two inclusions.
    fn unify_rows_where_exact(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<bool, InternalCompilationError> {
        let current_row = self.resolve(current);
        let target_row = self.resolve(target);
        let (current_atoms, current_vars) = self.split_atoms(&current_row);
        let (target_atoms, target_vars) = self.split_atoms(&target_row);
        match (current_vars.as_slice(), target_vars.as_slice()) {
            ([current_var], [target_var]) if current_var != target_var => {
                if current_atoms.is_empty() && target_atoms.is_empty() {
                    self.union_vars(*current_var, *target_var, current_span, origin)?;
                } else if current_atoms.is_empty() {
                    self.alias_var(*current_var, target_row, target_span, origin)?;
                } else if target_atoms.is_empty() {
                    self.alias_var(*target_var, current_row, current_span, origin)?;
                } else {
                    return Ok(false);
                }
            }
            ([var], [_, _, ..]) if current_atoms.is_empty() => {
                self.alias_var(*var, target_row, target_span, origin)?;
            }
            ([_, _, ..], [var]) if target_atoms.is_empty() => {
                self.alias_var(*var, current_row, current_span, origin)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(crate) fn add_effect_inclusion(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.add_effect_inclusion_with_origin(
            current,
            current_span,
            target,
            target_span,
            EffectConstraintOrigin::Inference,
        )
    }

    pub(crate) fn add_effect_inclusion_with_origin(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        self.add_inclusion(
            current.clone(),
            current_span,
            target.clone(),
            target_span,
            origin,
        )
    }

    /// Materialize the deferred inclusions that do not hold yet.
    pub(super) fn expand_deferred_inclusions(&mut self) -> Result<(), InternalCompilationError> {
        for inclusion in mem::take(&mut self.deferred_inclusions) {
            self.materialize_inclusion(inclusion)?;
        }
        Ok(())
    }

    /// Materialize the deferred inclusions and switch readers to the publication view.
    pub(super) fn finalize(&mut self) -> Result<(), InternalCompilationError> {
        self.expand_deferred_inclusions()?;
        self.publishing = true;
        self.invalidate_publication();
        self.validate_publication()
    }

    /// Check that every retained constraint holds once each variable is replaced by its
    /// published row, for all values of the remaining variables: the publication approximates
    /// the exact solution and must stay sound.
    fn validate_publication(&mut self) -> Result<(), InternalCompilationError> {
        let mut visited = FxHashSet::default();
        for index in 0..self.table.len() {
            let root = self.table.find(EffectVar::new(index as u32));
            if !visited.insert(root) {
                continue;
            }
            let class = self.class(root);
            if class.rigid || class.alias.is_some() {
                continue;
            }
            let row = self.substitute_var(root);
            let lower_span = class
                .lower_sources
                .first()
                .map_or_else(Location::new_synthesized, |(_, source)| source.span);
            let missing = class.lower.difference(&row);
            if !missing.is_empty() {
                return Err(self.invalid_effect_inclusion(
                    missing,
                    lower_span,
                    row,
                    Location::new_synthesized(),
                    EffectConstraintOrigin::Inference,
                ));
            }
            if let Some(ceiling) = &class.ceiling {
                let excess = row.difference(&ceiling.row);
                if !excess.is_empty() {
                    return Err(self.invalid_effect_inclusion(
                        excess,
                        lower_span,
                        ceiling.row.clone(),
                        ceiling.source.span,
                        ceiling.source.origin.clone(),
                    ));
                }
            }
            for (target, mask) in class.successors {
                let upper = mask.union(&self.substitute_var(target));
                let excess = row.difference(&upper);
                if !excess.is_empty() {
                    return Err(self.invalid_effect_inclusion(
                        excess,
                        lower_span,
                        upper,
                        Location::new_synthesized(),
                        EffectConstraintOrigin::Inference,
                    ));
                }
            }
        }
        Ok(())
    }

    /// The number of variables, which is the name of the next fresh one.
    pub(super) fn var_count(&self) -> u32 {
        self.table.len() as u32
    }

    /// Fix every solvable variable outside the classes of `observable` at its least solution,
    /// which is unobservable for them.
    pub(super) fn minimize_except(
        &mut self,
        observable: &FxHashSet<EffectVar>,
    ) -> Result<(), InternalCompilationError> {
        self.expand_deferred_inclusions()?;
        let observable_roots = observable
            .iter()
            .map(|var| {
                self.ensure_var(*var);
                self.table.find(*var)
            })
            .collect::<FxHashSet<_>>();
        // A variable's least solution is its least atoms only when everything flowing into it is
        // fixed too; one reached by a variable left solvable keeps that variable in its solution.
        let mut fixed = FxHashSet::default();
        for index in 0..self.table.len() {
            let root = self.table.find(EffectVar::new(index as u32));
            let class = self.class(root);
            if !observable_roots.contains(&root) && !class.rigid && class.alias.is_none() {
                fixed.insert(root);
            }
        }
        loop {
            let reached = fixed
                .iter()
                .copied()
                .filter(|&root| {
                    self.class(root)
                        .predecessors
                        .clone()
                        .into_iter()
                        .any(|(source, _)| !fixed.contains(&self.table.find(source)))
                })
                .collect::<Vec<_>>();
            if reached.is_empty() {
                break;
            }
            for root in reached {
                fixed.remove(&root);
            }
        }
        let mut fixed = fixed.into_iter().collect::<Vec<_>>();
        fixed.sort_by_key(|var| var.name());
        for root in fixed {
            let class = self.class(root);
            let source = BoundSource {
                span: Location::new_synthesized(),
                origin: EffectConstraintOrigin::Inference,
            };
            let ceiling = Ceiling {
                row: class.lower.clone(),
                source,
            };
            self.add_ceiling(root, ceiling, &EffectConstraintOrigin::Inference)?;
        }
        Ok(())
    }

    /// The variable that names the class of `var` whatever the view.
    pub(super) fn class_root(&mut self, var: EffectVar) -> EffectVar {
        self.ensure_var(var);
        self.table.find(var)
    }

    /// The written name of `var`, if it is a declared variable that has one.
    pub(super) fn rigid_name(&mut self, var: EffectVar) -> Option<Ustr> {
        if !self.is_rigid(var) {
            return None;
        }
        let root = self.class_root(var);
        self.rigid_names
            .get(&var)
            .or_else(|| self.rigid_names.get(&root))
            .copied()
    }

    /// The names of two declared variables that `row` combines, if any.
    pub(super) fn combined_declared_variables(&mut self, row: &EffType) -> Option<(Ustr, Ustr)> {
        let mut declared = Vec::new();
        for var in row.inner_vars() {
            self.ensure_var(var);
            let root = self.table.find(var);
            if self.class(root).rigid && !declared.contains(&var) {
                declared.push(var);
            }
        }
        let [first, second, ..] = declared.as_slice() else {
            return None;
        };
        let name = |var: &EffectVar| {
            self.rigid_names
                .get(var)
                .copied()
                .unwrap_or_else(|| ustr::ustr(&var.to_string()))
        };
        Some((name(first), name(second)))
    }

    pub(super) fn is_finalized(&self) -> bool {
        self.publishing
    }

    pub(super) fn set_finalized(&mut self, finalized: bool) {
        if self.publishing != finalized {
            self.publishing = finalized;
            self.invalidate_publication();
        }
    }

    fn ensure_effect_vars(&mut self, eff: &EffType) {
        for var in eff.inner_vars() {
            self.ensure_var(var);
        }
    }

    pub(super) fn is_rigid(&mut self, var: EffectVar) -> bool {
        self.ensure_var(var);
        let root = self.table.find(var);
        self.class(root).rigid
    }

    /// Whether inference gives no variable of `row`: they are all rigid.
    pub(super) fn all_rigid(&mut self, row: &EffType) -> bool {
        row.inner_vars().into_iter().all(|var| self.is_rigid(var))
    }

    /// Whether `var` is an atom where it is related: rigid, or made before a trial, see
    /// [`EffectRelating::Trial`].
    fn is_atom(&mut self, var: EffectVar) -> bool {
        if self.is_rigid(var) {
            return true;
        }
        let EffectRelating::Trial { first } = self.relating else {
            return false;
        };
        let root = self.table.find(var);
        self.class(root).smallest.unwrap_or(root) < first
    }

    /// Whether the bounds of `class` meet and make it a row. A class of a trial has a ceiling,
    /// and is a row, only once read.
    fn is_row(class: &EffectClass) -> bool {
        class
            .ceiling
            .as_ref()
            .is_some_and(|ceiling| ceiling.row == class.lower)
    }

    /// The classes that the variables `vars` stand for in a trial and that it may still solve:
    /// neither atoms, nor read.
    pub(crate) fn unread_classes(
        &mut self,
        vars: impl IntoIterator<Item = EffectVar>,
    ) -> FxHashSet<EffectVar> {
        let mut classes = FxHashSet::default();
        let mut work = vars.into_iter().collect::<Vec<_>>();
        while let Some(var) = work.pop() {
            self.ensure_var(var);
            if self.is_atom(var) {
                continue;
            }
            let root = self.table.find(var);
            let class = self.class(root);
            match class.alias {
                Some(alias) => work.extend(alias.inner_vars()),
                None if Self::is_row(&class) => {}
                None => {
                    classes.insert(root);
                }
            }
        }
        classes
    }

    /// The classes of a trial that can still give effects to `classes`, themselves included:
    /// those with an inclusion into them, as far as those that were read, which no longer
    /// change. `None` if an inclusion that is still a disjunction could give them more: their
    /// least solution is not known then.
    pub(crate) fn upstream_if_settled(
        &mut self,
        classes: &FxHashSet<EffectVar>,
    ) -> Option<FxHashSet<EffectVar>> {
        let mut upstream = FxHashSet::default();
        let mut work = classes.iter().copied().collect::<Vec<_>>();
        loop {
            while let Some(var) = work.pop() {
                for root in self.unread_classes([var]) {
                    if upstream.insert(root) {
                        let predecessors = self.class(root).predecessors;
                        work.extend(predecessors.into_iter().map(|(lower, _)| lower));
                    }
                }
            }
            // What a disjunction that reaches them holds below flows into them once it is
            // materialized; one that does not hold yet gives them more then.
            for inclusion in self.deferred_inclusions.clone() {
                let upper = self.resolve(&inclusion.upper);
                let (upper_atoms, upper_vars) = self.split_atoms(&upper);
                if !upper_vars.iter().any(|var| upstream.contains(var)) {
                    continue;
                }
                let lower = self.resolve(&inclusion.lower);
                let (lower_atoms, lower_vars) = self.split_atoms(&lower);
                let extra = lower_atoms.difference(&upper_atoms);
                let lower_vars = lower_vars
                    .into_iter()
                    .filter(|var| !upper_vars.contains(var))
                    .collect::<Vec<_>>();
                if !self.disjunction_holds(&extra, &lower_vars, &upper_atoms, &upper_vars) {
                    return None;
                }
                let below = self.unread_classes(lower_vars);
                work.extend(below.into_iter().filter(|class| !upstream.contains(class)));
            }
            if work.is_empty() {
                break;
            }
        }
        Some(upstream)
    }

    /// Read the classes `classes` of a trial: each is from now on the row of its least
    /// solution, which what is related after is checked against.
    pub(crate) fn read_at_least_solution(&mut self, classes: &FxHashSet<EffectVar>) {
        for &class in classes {
            let root = self.table.find(class);
            let lower = self.class(root).lower;
            let source = BoundSource {
                span: Location::new_synthesized(),
                origin: EffectConstraintOrigin::Inference,
            };
            self.update_class(
                root,
                EffectClass {
                    ceiling: Some(Ceiling { row: lower, source }),
                    ..EffectClass::default()
                },
            );
        }
    }

    /// Split a resolved row into its atoms and its solvable variables.
    fn split_atoms(&mut self, row: &EffType) -> (EffType, Vec<EffectVar>) {
        let mut atoms = row.primitive_effects();
        let mut vars = Vec::new();
        for var in row.inner_vars() {
            if self.is_atom(var) {
                atoms.insert(Effect::Variable(var));
            } else {
                vars.push(var);
            }
        }
        (atoms, vars)
    }

    fn class(&mut self, root: EffectVar) -> EffectClass {
        self.table.probe_value(root)
    }

    /// What the solver knows about `var`, compared before and after a relation to tell whether
    /// the relation decided anything about it.
    pub(super) fn knowledge(&mut self, var: EffectVar) -> EffectKnowledge {
        self.ensure_var(var);
        let root = self.table.find(var);
        let class = self.class(root);
        EffectKnowledge {
            root,
            lower: class.lower,
            ceiling: class.ceiling.map(|ceiling| ceiling.row),
            successors: class.successors.into_iter().collect(),
            predecessors: class.predecessors.into_iter().collect(),
            alias: class.alias,
            deferred: self.deferred_inclusions.len(),
        }
    }

    fn update_class(&mut self, root: EffectVar, delta: EffectClass) {
        self.invalidate_publication();
        self.table.union_value(root, delta);
    }

    /// `eff` with its variables replaced by their class roots, aliases by their rows, and
    /// variables whose bounds meet by their rows.
    fn resolve(&mut self, eff: &EffType) -> EffType {
        let mut resolved = eff.primitive_effects();
        for var in eff.inner_vars() {
            self.ensure_var(var);
            let root = self.table.find(var);
            let class = self.class(root);
            match &class.alias {
                Some(alias) => resolved.extend(&self.resolve(alias)),
                None if Self::is_row(&class) => resolved.extend(&class.lower),
                None => resolved.insert(Effect::Variable(root)),
            }
        }
        resolved
    }

    fn add_inclusion(
        &mut self,
        lower: EffType,
        lower_span: Location,
        upper: EffType,
        upper_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        if self.relating == EffectRelating::Nothing {
            return Ok(());
        }
        log::trace!("effect inclusion: {lower} ⊆ {upper}");
        if !self.relates_in_trial() {
            return self.add_inclusion_as_stated(lower, lower_span, upper, upper_span, origin);
        }
        self.ensure_effect_vars(&lower);
        self.ensure_effect_vars(&upper);
        self.relate_in_trial(|solver| {
            solver.add_inclusion_as_stated(lower, lower_span, upper, upper_span, origin)
        })
    }

    fn add_inclusion_as_stated(
        &mut self,
        lower: EffType,
        lower_span: Location,
        upper: EffType,
        upper_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let inclusion = EffectInclusion {
            lower,
            lower_span,
            upper,
            upper_span,
            origin,
        };
        if !self.try_add_inclusion(&inclusion)? {
            self.deferred_inclusions.push(inclusion);
        }
        Ok(())
    }

    /// Add `inclusion` as lower bounds, ceilings and masked inclusions; return false if it is
    /// a disjunction that does not hold yet.
    fn try_add_inclusion(
        &mut self,
        inclusion: &EffectInclusion,
    ) -> Result<bool, InternalCompilationError> {
        let lower = self.resolve(&inclusion.lower);
        let upper = self.resolve(&inclusion.upper);
        let (lower_atoms, lower_vars) = self.split_atoms(&lower);
        let (upper_atoms, upper_vars) = self.split_atoms(&upper);
        let extra = lower_atoms.difference(&upper_atoms);
        let lower_vars: Vec<_> = lower_vars
            .into_iter()
            .filter(|var| !upper_vars.contains(var))
            .collect();
        let source = BoundSource {
            span: inclusion.lower_span,
            origin: inclusion.origin.clone(),
        };
        match upper_vars.as_slice() {
            [] => {
                if !extra.is_empty() {
                    return Err(self.invalid_effect_inclusion(
                        lower_atoms,
                        inclusion.lower_span,
                        upper,
                        inclusion.upper_span,
                        inclusion.origin.clone(),
                    ));
                }
                let ceiling = Ceiling {
                    row: upper_atoms,
                    source: BoundSource {
                        span: inclusion.upper_span,
                        origin: inclusion.origin.clone(),
                    },
                };
                for var in lower_vars {
                    self.add_ceiling(var, ceiling.clone(), &inclusion.origin)?;
                }
                Ok(true)
            }
            [upper_var] => {
                self.add_lower(*upper_var, &extra, &source, &inclusion.origin)?;
                for var in lower_vars {
                    self.add_edge(var, *upper_var, &upper_atoms, &inclusion.origin)?;
                }
                Ok(true)
            }
            _ => Ok(self.disjunction_holds(&extra, &lower_vars, &upper_atoms, &upper_vars)),
        }
    }

    /// Whether `extra ⊆ (upper_atoms, upper_vars)` and each of `lower_vars` too already hold.
    fn disjunction_holds(
        &mut self,
        extra: &EffType,
        lower_vars: &[EffectVar],
        upper_atoms: &EffType,
        upper_vars: &[EffectVar],
    ) -> bool {
        let upper_lower = self.lower_union(upper_vars);
        if !extra.difference(&upper_lower).is_empty() {
            return false;
        }
        lower_vars
            .iter()
            .all(|var| self.has_edge_into(*var, upper_atoms, upper_vars))
    }

    fn lower_union(&mut self, vars: &[EffectVar]) -> EffType {
        let mut lower = EffType::empty();
        for var in vars {
            let root = self.table.find(*var);
            lower.extend(&self.class(root).lower);
        }
        lower
    }

    fn has_edge_into(
        &mut self,
        var: EffectVar,
        upper_atoms: &EffType,
        upper_vars: &[EffectVar],
    ) -> bool {
        let root = self.table.find(var);
        let successors = self.class(root).successors;
        successors.into_iter().any(|(target, mask)| {
            let target = self.table.find(target);
            upper_vars.contains(&target) && mask.difference(upper_atoms).is_empty()
        })
    }

    /// Satisfy a disjunction that does not hold by a sufficient Horn system: every missing
    /// atom and every lower variable flows into each upper variable.
    fn materialize_inclusion(
        &mut self,
        inclusion: EffectInclusion,
    ) -> Result<(), InternalCompilationError> {
        if self.try_add_inclusion(&inclusion)? {
            return Ok(());
        }
        let lower = self.resolve(&inclusion.lower);
        let upper = self.resolve(&inclusion.upper);
        let (lower_atoms, lower_vars) = self.split_atoms(&lower);
        let (upper_atoms, upper_vars) = self.split_atoms(&upper);
        let missing = lower_atoms
            .difference(&upper_atoms)
            .difference(&self.lower_union(&upper_vars));
        let source = BoundSource {
            span: inclusion.lower_span,
            origin: inclusion.origin.clone(),
        };
        for var in &upper_vars {
            self.add_lower(*var, &missing, &source, &inclusion.origin)?;
        }
        for var in lower_vars {
            if upper_vars.contains(&var) || self.has_edge_into(var, &upper_atoms, &upper_vars) {
                continue;
            }
            for upper_var in &upper_vars {
                self.add_edge(var, *upper_var, &upper_atoms, &inclusion.origin)?;
            }
        }
        Ok(())
    }

    /// Add `effects ⊆ var` and propagate it along masked inclusions.
    fn add_lower(
        &mut self,
        var: EffectVar,
        effects: &EffType,
        source: &BoundSource,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let mut work: Vec<_> = effects
            .iter()
            .map(|effect| (var, effect, source.clone()))
            .collect();
        while let Some((var, effect, source)) = work.pop() {
            let root = self.table.find(var);
            let class = self.class(root);
            // An aliased class's bounds were replayed on its row, this one included.
            if class.alias.is_some() || class.lower.contains(effect) {
                continue;
            }
            self.update_class(root, EffectClass::with_lower(effect, source.clone()));
            self.check_ceiling(root, origin)?;
            for (target, mask) in class.successors {
                if !mask.contains(effect) {
                    work.push((target, effect, source.clone()));
                }
            }
        }
        Ok(())
    }

    /// Add `lower ⊆ (mask, upper)`.
    fn add_edge(
        &mut self,
        lower: EffectVar,
        upper: EffectVar,
        mask: &EffType,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let lower = self.table.find(lower);
        let upper = self.table.find(upper);
        if lower == upper {
            return Ok(());
        }
        let class = self.class(lower);
        if class
            .successors
            .iter()
            .any(|(target, edge_mask)| edge_mask == mask && self.table.find(*target) == upper)
        {
            return Ok(());
        }
        self.update_class(
            lower,
            EffectClass {
                successors: vec![(upper, mask.clone())],
                ..EffectClass::default()
            },
        );
        self.update_class(
            upper,
            EffectClass {
                predecessors: vec![(lower, mask.clone())],
                ..EffectClass::default()
            },
        );
        self.propagate_lower(lower, &class.lower.difference(mask), upper, origin)
    }

    /// Propagate the atoms `effects` of class `from` into `to`, keeping their sources.
    fn propagate_lower(
        &mut self,
        from: EffectVar,
        effects: &EffType,
        to: EffectVar,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let class = self.class(from);
        for effect in effects.iter() {
            let source = class.lower_source(effect);
            self.add_lower(to, &EffType::single(effect), &source, origin)?;
        }
        Ok(())
    }

    fn add_ceiling(
        &mut self,
        var: EffectVar,
        ceiling: Ceiling,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        if matches!(self.relating, EffectRelating::Trial { .. }) {
            // What a variable of a trial must fit in is checked when its proof is built.
            return Ok(());
        }
        let root = self.table.find(var);
        self.update_class(
            root,
            EffectClass {
                ceiling: Some(ceiling),
                ..EffectClass::default()
            },
        );
        self.check_ceiling(root, origin)
    }

    /// Report the atoms of `root`'s least solution that its ceiling excludes.
    fn check_ceiling(
        &mut self,
        root: EffectVar,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let class = self.class(root);
        let Some(ceiling) = &class.ceiling else {
            return Ok(());
        };
        let excess = class.lower.difference(&ceiling.row);
        let Some(first) = excess.iter().next() else {
            return Ok(());
        };
        let source = class.lower_source(first);
        let origin = EffectConstraintOrigin::of_requirement(
            &ceiling.source.origin,
            [origin, &source.origin],
        );
        Err(self.invalid_effect_inclusion(
            excess,
            source.span,
            ceiling.row.clone(),
            ceiling.source.span,
            origin,
        ))
    }

    /// Make two variables equal by merging their classes.
    fn union_vars(
        &mut self,
        a: EffectVar,
        b: EffectVar,
        span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        self.ensure_var(a);
        self.ensure_var(b);
        let a_root = self.table.find(a);
        let b_root = self.table.find(b);
        if a_root == b_root {
            return Ok(());
        }
        let a_class = self.class(a_root);
        let b_class = self.class(b_root);
        if a_class.alias.is_some() || b_class.alias.is_some() {
            let a_row = EffType::single_variable(a_root);
            let b_row = EffType::single_variable(b_root);
            return self.unify_same_effect_with_origin(&a_row, span, &b_row, span, origin);
        }
        if a_class.rigid || b_class.rigid {
            // A rigid variable is an atom: the other one must be exactly that atom.
            let a_row = EffType::single_variable(a_root);
            let b_row = EffType::single_variable(b_root);
            self.add_inclusion(a_row.clone(), span, b_row.clone(), span, origin.clone())?;
            return self.add_inclusion(b_row, span, a_row, span, origin);
        }
        self.invalidate_publication();
        self.table.union(a_root, b_root);
        let root = self.table.find(a_root);
        self.check_ceiling(root, &origin)?;
        let class = self.class(root);
        for (target, mask) in class.successors {
            let effects = class.lower.difference(&mask);
            self.propagate_lower(root, &effects, target, &origin)?;
        }
        Ok(())
    }

    /// Make the variable `var` equal to `row`, by replaying its bounds on the row.
    fn alias_var(
        &mut self,
        var: EffectVar,
        row: EffType,
        span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let root = self.table.find(var);
        let var_row = EffType::single_variable(root);
        if let Some(other) = row.to_single_variable() {
            return self.union_vars(root, other, span, origin);
        }
        if self.class(root).rigid {
            self.add_inclusion(var_row.clone(), span, row.clone(), span, origin.clone())?;
            return self.add_inclusion(row, span, var_row, span, origin);
        }
        if row.contains(Effect::Variable(root)) {
            // `var = (rest, var)` only bounds `var` below.
            let mut rest = row.primitive_effects();
            for other in row.inner_vars() {
                if other != root {
                    rest.insert(Effect::Variable(other));
                }
            }
            return self.add_inclusion(rest, span, var_row, span, origin);
        }
        let class = self.class(root);
        log::trace!("effect alias: {root} := {row}");
        self.update_class(
            root,
            EffectClass {
                alias: Some(row.clone()),
                ..EffectClass::default()
            },
        );
        for effect in class.lower.iter() {
            let source = class.lower_source(effect);
            let origin = EffectConstraintOrigin::of_requirement(&origin, [&source.origin]);
            self.add_inclusion(
                EffType::single(effect),
                source.span,
                row.clone(),
                span,
                origin,
            )?;
        }
        if let Some(ceiling) = class.ceiling {
            let origin = EffectConstraintOrigin::of_requirement(&ceiling.source.origin, [&origin]);
            self.add_inclusion(row.clone(), span, ceiling.row, ceiling.source.span, origin)?;
        }
        for (target, mask) in class.successors {
            let mut upper = mask;
            upper.insert(Effect::Variable(target));
            self.add_inclusion(
                row.clone(),
                span,
                upper,
                span,
                EffectConstraintOrigin::Inference,
            )?;
        }
        for (source, mask) in class.predecessors {
            let upper = mask.union(&row);
            self.add_inclusion(
                EffType::single_variable(source),
                span,
                upper,
                span,
                EffectConstraintOrigin::Inference,
            )?;
        }
        Ok(())
    }

    /// The row `var` stands for in the current view.
    pub(super) fn substitute_var(&mut self, var: EffectVar) -> EffType {
        self.ensure_var(var);
        let root = self.table.find(var);
        let class = self.class(root);
        if let Some(alias) = class.alias {
            let mut row = alias.primitive_effects();
            for var in alias.inner_vars() {
                row.extend(&self.substitute_var(var));
            }
            return row;
        }
        if class.rigid {
            return EffType::single_variable(root);
        }
        if self.publishing {
            return self.publication_view().roots[&root].clone();
        }
        let representative = Self::representative(root, &class);
        if Self::is_row(&class) {
            class.lower
        } else {
            class.lower.union(&EffType::single_variable(representative))
        }
    }

    /// `eff` as the solver knows it exactly at any time: resolved, with each class named by its
    /// representative, whatever the order in which its variables were made equal. Rows that the
    /// solver holds equal by a class, an alias or bounds that meet become the same row, and a
    /// substituted row stays as it is. A row does not become its substituted one, which also
    /// holds the lower bound of a variable that may still grow.
    pub(super) fn normalize(&mut self, eff: &EffType) -> EffType {
        let resolved = self.resolve(eff);
        let mut normalized = resolved.primitive_effects();
        for root in resolved.inner_vars() {
            let class = self.class(root);
            normalized.insert(Effect::Variable(Self::representative(root, &class)));
        }
        normalized
    }

    /// The variable that names the class of `root` in types: the smallest variable of the class.
    /// A declared variable, whose class is itself alone, names itself.
    fn representative(root: EffectVar, class: &EffectClass) -> EffectVar {
        class.smallest.unwrap_or(root)
    }

    /// Whether [`Self::normalize`] changes `var`.
    pub(super) fn effect_var_affects_normalization(&mut self, var: EffectVar) -> bool {
        let row = EffType::single_variable(var);
        self.normalize(&row) != row
    }

    pub(super) fn effect_var_affects_substitution(&mut self, var: EffectVar) -> bool {
        self.substitute_var(var) != EffType::single_variable(var)
    }

    fn publication_view(&mut self) -> &PublicationView {
        if self.publication.is_none() {
            self.publication = Some(self.compute_publication_view());
        }
        self.publication.as_ref().unwrap()
    }

    fn compute_publication_view(&mut self) -> PublicationView {
        // Solvable classes, with their smallest variable.
        let mut visited = FxHashSet::default();
        let mut classes = FxHashMap::default();
        let mut smallest = FxHashMap::default();
        let mut order = Vec::new();
        for index in 0..self.table.len() {
            let var = EffectVar::new(index as u32);
            let root = self.table.find(var);
            if !visited.insert(root) {
                continue;
            }
            let class = self.class(root);
            if class.alias.is_none() && !class.rigid {
                classes.insert(root, class);
                smallest.insert(root, var);
                order.push(root);
            }
        }
        let successors: FxHashMap<EffectVar, Vec<(EffectVar, EffType)>> = order
            .iter()
            .map(|root| {
                let edges = classes[root]
                    .successors
                    .iter()
                    .map(|(target, mask)| (self.table.find(*target), mask.clone()))
                    .filter(|(target, _)| target != root && classes.contains_key(target))
                    .collect();
                (*root, edges)
            })
            .collect();

        // Greatest solution of the ceilings, derived backwards through masked inclusions.
        let mut ceilings: FxHashMap<EffectVar, EffType> = order
            .iter()
            .filter_map(|root| Some((*root, classes[root].ceiling.as_ref()?.row.clone())))
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for root in &order {
                for (target, mask) in &successors[root] {
                    let Some(target_ceiling) = ceilings.get(target) else {
                        continue;
                    };
                    let derived = mask.union(target_ceiling);
                    let narrowed = match ceilings.get(root) {
                        Some(ceiling) => ceiling.intersection(&derived),
                        None => derived,
                    };
                    if ceilings.get(root) != Some(&narrowed) {
                        ceilings.insert(*root, narrowed);
                        changed = true;
                    }
                }
            }
        }

        // Least atoms of the unbounded classes, with bounded ones at their ceilings.
        let mut least: FxHashMap<EffectVar, EffType> = order
            .iter()
            .map(|root| (*root, classes[root].lower.clone()))
            .collect();
        changed = true;
        while changed {
            changed = false;
            for root in &order {
                let value = ceilings
                    .get(root)
                    .cloned()
                    .unwrap_or_else(|| least[root].clone());
                for (target, mask) in &successors[root] {
                    if ceilings.contains_key(target) {
                        continue;
                    }
                    let flowing = value.difference(mask);
                    if !flowing.difference(&least[target]).is_empty() {
                        least.get_mut(target).unwrap().extend(&flowing);
                        changed = true;
                    }
                }
            }
        }

        // Unbounded classes related by inclusions merge into their smallest variable.
        let mut groups = InPlaceUnificationTable::<GroupKey>::default();
        let mut group_keys = FxHashMap::default();
        for root in &order {
            if !ceilings.contains_key(root) {
                group_keys.insert(*root, groups.new_key(smallest[root]));
            }
        }
        for root in &order {
            let Some(key) = group_keys.get(root) else {
                continue;
            };
            for (target, _) in &successors[root] {
                if let Some(target_key) = group_keys.get(target) {
                    groups.union(*key, *target_key);
                }
            }
        }

        // A group whose least solution holds declared variables merges into them instead.
        let mut group_rigid: FxHashMap<EffectVar, EffType> = FxHashMap::default();
        for (root, key) in &group_keys {
            let representative = groups.probe_value(*key);
            let rigid = EffType::multiple_variable(&least[root].inner_vars());
            group_rigid
                .entry(representative)
                .or_default()
                .extend(&rigid);
        }
        let mut roots = FxHashMap::default();
        for root in order {
            let row = match ceilings.get(&root) {
                Some(ceiling) => ceiling.clone(),
                None => {
                    let smallest = groups.probe_value(group_keys[&root]);
                    let rigid = &group_rigid[&smallest];
                    match rigid.inner_vars().as_slice() {
                        [] => least[&root].union(&EffType::single_variable(smallest)),
                        _ => least[&root].union(rigid),
                    }
                }
            };
            roots.insert(root, row);
        }
        PublicationView { roots }
    }

    pub(super) fn log_debug_constraints(&mut self) {
        if !log::log_enabled!(log::Level::Trace) {
            return;
        }
        log::trace!("Effect classes:");
        for i in 0..self.table.len() {
            let var = EffectVar::new(i as u32);
            let root = self.table.find(var);
            if root != var {
                log::trace!("  {var} = {root}");
                continue;
            }
            let class = self.class(root);
            if let Some(alias) = &class.alias {
                log::trace!("  {var} = {alias}");
                continue;
            }
            let ceiling = class
                .ceiling
                .as_ref()
                .map_or_else(|| "⊤".to_string(), |ceiling| ceiling.row.to_string());
            let successors = class
                .successors
                .iter()
                .map(|(target, mask)| format!("({mask}, {target})"))
                .collect::<Vec<_>>()
                .join(", ");
            log::trace!(
                "  {} ⊆ {var} ⊆ {ceiling}; {var} ⊆ [{successors}]",
                class.lower
            );
        }
        for inclusion in &self.deferred_inclusions {
            log::trace!("  deferred: {} ⊆ {}", inclusion.lower, inclusion.upper);
        }
    }
}

/// A group of effect classes merged for publication, valued by its smallest variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GroupKey(u32);

impl ena::unify::UnifyKey for GroupKey {
    type Value = EffectVar;

    fn index(&self) -> u32 {
        self.0
    }

    fn from_index(u: u32) -> Self {
        Self(u)
    }

    fn tag() -> &'static str {
        "GroupKey"
    }
}

impl UnifyValue for EffectVar {
    type Error = NoError;

    fn unify_values(a: &Self, b: &Self) -> Result<Self, Self::Error> {
        Ok(*a.min(b))
    }
}

#[cfg(test)]
mod tests {
    use ustr::ustr;

    use super::{EffectConstraintOrigin, EffectRelating, EffectSolver};
    use crate::{
        compiler::error::CompilationErrorImpl,
        module::{LocalTraitId, ModuleId, TraitId},
        parser::location::Location,
        types::effects::{EffType, Effect, EffectVar, PrimitiveEffect},
    };

    fn fallible() -> EffType {
        EffType::single_primitive(PrimitiveEffect::Fallible)
    }

    fn read() -> EffType {
        EffType::single_primitive(PrimitiveEffect::Read)
    }

    fn write() -> EffType {
        EffType::single_primitive(PrimitiveEffect::Write)
    }

    impl EffectSolver {
        fn substitute(&mut self, eff: &EffType) -> EffType {
            let mut row = EffType::multiple_primitive(&eff.inner_non_vars());
            for var in eff.inner_vars() {
                row.extend(&self.substitute_var(var));
            }
            row
        }
    }

    #[test]
    fn allocation_preserves_existing_substitution_in_both_effect_views() {
        let span = Location::new_synthesized();
        for finalized in [false, true] {
            let mut solver = EffectSolver::default();
            let existing = solver.fresh_var();
            solver
                .add_effect_inclusion(&EffType::single_variable(existing), span, &read(), span)
                .unwrap();
            if finalized {
                solver.finalize().unwrap();
            }
            let before = solver.substitute_var(existing);
            let revision = solver.substitution_revision();
            let fresh = solver.fresh_var();
            let rigid = solver.fresh_rigid_var(None);
            assert_eq!(solver.substitution_revision(), revision);
            assert_eq!(solver.substitute_var(existing), before);
            // Publication must include the new roots even though its semantic
            // revision did not advance for their allocation.
            assert_eq!(
                solver.substitute_var(fresh),
                EffType::single_variable(fresh)
            );
            assert_eq!(
                solver.substitute_var(rigid),
                EffType::single_variable(rigid)
            );
            solver
                .unify_same_effect(
                    &EffType::single_variable(fresh),
                    span,
                    &EffType::empty(),
                    span,
                )
                .unwrap();
            assert_ne!(solver.substitution_revision(), revision);
        }
    }

    #[test]
    fn pure_effect_bound_survives_an_inclusion_unified_with_its_target() {
        let mut solver = EffectSolver::default();
        let source = solver.fresh_var_ty();
        let target = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&source, span, &target, span)
            .unwrap();
        solver
            .unify_same_effect(&source, span, &target, span)
            .unwrap();
        solver
            .add_effect_inclusion(&source, span, &EffType::empty(), span)
            .unwrap();

        let result = solver
            .add_effect_inclusion(&fallible(), span, &source, span)
            .and_then(|()| solver.expand_deferred_inclusions());
        result.expect_err("a variable bounded by the pure row must reject fallible effects");
    }

    #[test]
    fn row_equality_with_shared_atoms_accepts_every_order() {
        // `(read, a) = (read, b)`, `a ⊆ ()` and `read ⊆ b` hold with `a = ()` and `b = read`.
        let span = Location::new_synthesized();
        for equality_first in [true, false] {
            let mut solver = EffectSolver::default();
            let a = solver.fresh_var_ty();
            let b = solver.fresh_var_ty();
            let equality = |solver: &mut EffectSolver| {
                solver
                    .unify_same_effect(&read().union(&a), span, &read().union(&b), span)
                    .unwrap();
            };
            if equality_first {
                equality(&mut solver);
            }
            solver
                .add_effect_inclusion(&a, span, &EffType::empty(), span)
                .unwrap();
            solver
                .add_effect_inclusion(&read(), span, &b, span)
                .unwrap();
            if !equality_first {
                equality(&mut solver);
            }
            solver.finalize().unwrap();
        }
    }

    #[test]
    fn accumulated_open_bounds_are_checked_once_one_closes() {
        let mut solver = EffectSolver::default();
        let source = solver.fresh_var_ty();
        let left = solver.fresh_var_ty();
        let right = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&source, span, &left, span)
            .unwrap();
        solver
            .add_effect_inclusion(&source, span, &right, span)
            .unwrap();
        solver
            .add_effect_inclusion(&right, span, &EffType::empty(), span)
            .unwrap();
        solver
            .add_effect_inclusion(&fallible(), span, &source, span)
            .unwrap_err();
    }

    #[test]
    fn pure_effect_bound_holds_for_the_variable_as_stated() {
        let mut solver = EffectSolver::default();
        let source = solver.fresh_var_ty();
        let dependency = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        // `source` stands for `dependency` when bounded, then gains an effect of its own.
        solver
            .add_effect_inclusion(&source, span, &dependency, span)
            .unwrap();
        solver
            .add_effect_inclusion(&source, span, &EffType::empty(), span)
            .unwrap();
        solver
            .unify_same_effect(&source, span, &fallible(), span)
            .unwrap_err();
    }

    #[test]
    fn pure_effect_bound_that_already_holds_is_kept() {
        let mut solver = EffectSolver::default();
        let source = solver.fresh_var_ty();
        let dependency = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&source, span, &dependency, span)
            .unwrap();
        solver
            .unify_same_effect(&dependency, span, &EffType::empty(), span)
            .unwrap();
        solver
            .add_effect_inclusion(&source, span, &EffType::empty(), span)
            .unwrap();
        solver
            .unify_same_effect(&source, span, &fallible(), span)
            .unwrap_err();
    }

    #[test]
    fn deferred_inclusion_is_retried_as_stated() {
        let mut solver = EffectSolver::default();
        let alias = solver.fresh_var();
        let target = solver.fresh_var_ty();
        let other = solver.fresh_var();
        let left = solver.fresh_var();
        let right = solver.fresh_var();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&EffType::single_variable(alias), span, &target, span)
            .unwrap();
        solver
            .add_effect_inclusion(
                &EffType::multiple_variable(&[alias, other]),
                span,
                &EffType::multiple_variable(&[left, right]),
                span,
            )
            .unwrap();
        for var in [left, right] {
            solver
                .add_effect_inclusion(
                    &EffType::single_variable(var),
                    span,
                    &EffType::empty(),
                    span,
                )
                .unwrap();
        }
        solver
            .unify_same_effect(&EffType::single_variable(alias), span, &fallible(), span)
            .unwrap();

        solver.expand_deferred_inclusions().unwrap_err();
    }

    #[test]
    fn effect_inclusion_cycles_propagate() {
        let mut solver = EffectSolver::default();
        let first = solver.fresh_var_ty();
        let second = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&first, span, &second, span)
            .unwrap();
        solver
            .add_effect_inclusion(&second, span, &first, span)
            .unwrap();
        solver
            .add_effect_inclusion(&write(), span, &first, span)
            .unwrap();

        assert!(
            solver
                .substitute(&second)
                .contains(Effect::Primitive(PrimitiveEffect::Write))
        );
    }

    #[test]
    fn effect_inclusion_preserves_trait_method_origin() {
        let mut solver = EffectSolver::default();
        let target = solver.fresh_var_ty();
        let span = Location::new_synthesized();
        let trait_id = TraitId::new(ModuleId::new(0), LocalTraitId::new(0));
        let method_name = ustr("pure");

        solver
            .add_effect_inclusion_with_origin(
                &read(),
                span,
                &target,
                span,
                EffectConstraintOrigin::TraitMethodImpl {
                    trait_id,
                    method_name,
                    impl_span: span,
                },
            )
            .unwrap();
        let error = solver
            .add_effect_inclusion(&target, span, &EffType::empty(), span)
            .unwrap_err();
        match &*error {
            CompilationErrorImpl::TraitMethodEffectMismatch {
                trait_ref,
                method_name: got_method_name,
                expected,
                got,
                span: got_span,
                ..
            } => {
                assert_eq!(*trait_ref, trait_id);
                assert_eq!(*got_method_name, method_name);
                assert_eq!(*expected, EffType::empty());
                assert_eq!(*got, read());
                assert_eq!(*got_span, span);
            }
            other => panic!("expected TraitMethodEffectMismatch, got {other:?}"),
        }
    }

    #[test]
    fn inclusion_into_pure_effect_bounds_unconstrained_variable() {
        let mut solver = EffectSolver::default();
        let var = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&var, span, &EffType::empty(), span)
            .unwrap();
        solver
            .add_effect_inclusion(&fallible(), span, &var, span)
            .unwrap_err();
    }

    #[test]
    fn inclusion_into_pure_effect_bounds_the_variables_a_variable_stands_for() {
        let mut solver = EffectSolver::default();
        let left = solver.fresh_var_ty();
        let right = solver.fresh_var_ty();
        let union = solver.make_dependent_effect([&left, &right]);
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&union, span, &EffType::empty(), span)
            .unwrap();
        solver.finalize().unwrap();
        assert_eq!(solver.substitute(&left), EffType::empty());
        assert_eq!(solver.substitute(&right), EffType::empty());
    }

    #[test]
    fn inclusion_into_pure_effect_rejects_concrete_effects_beside_variables() {
        let mut solver = EffectSolver::default();
        let var = solver.fresh_var_ty();
        let span = Location::new_synthesized();
        let lower = fallible().union(&var);

        solver
            .add_effect_inclusion(&lower, span, &EffType::empty(), span)
            .unwrap_err();
    }

    #[test]
    fn effect_equality_binds_union_to_single_variable() {
        let mut solver = EffectSolver::default();
        let left = solver.fresh_var();
        let right = solver.fresh_var();
        let output = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .unify_same_effect(
                &EffType::multiple_variable(&[left, right]),
                span,
                &output,
                span,
            )
            .unwrap();
        solver
            .unify_same_effect(&EffType::single_variable(left), span, &read(), span)
            .unwrap();
        solver
            .unify_same_effect(&EffType::single_variable(right), span, &write(), span)
            .unwrap();
        solver.finalize().unwrap();

        let output_effects = solver.substitute(&output);
        assert!(output_effects.contains(Effect::Primitive(PrimitiveEffect::Read)));
        assert!(output_effects.contains(Effect::Primitive(PrimitiveEffect::Write)));
    }

    #[test]
    fn effect_equality_defers_multi_variable_unions() {
        let mut solver = EffectSolver::default();
        let left_a = solver.fresh_var();
        let left_b = solver.fresh_var();
        let right_a = solver.fresh_var();
        let right_b = solver.fresh_var();
        let span = Location::new_synthesized();

        solver
            .unify_same_effect(
                &EffType::multiple_variable(&[left_a, left_b]),
                span,
                &EffType::multiple_variable(&[right_a, right_b]),
                span,
            )
            .unwrap();
        solver
            .unify_same_effect(&EffType::single_variable(right_a), span, &read(), span)
            .unwrap();
        solver
            .unify_same_effect(&EffType::single_variable(right_b), span, &write(), span)
            .unwrap();
        solver.finalize().unwrap();

        let left_effects = solver.substitute(&EffType::multiple_variable(&[left_a, left_b]));
        assert!(left_effects.contains(Effect::Primitive(PrimitiveEffect::Read)));
        assert!(left_effects.contains(Effect::Primitive(PrimitiveEffect::Write)));
    }

    #[test]
    fn residual_inclusion_is_materialized_conservatively() {
        let mut solver = EffectSolver::default();
        let left = solver.fresh_var_ty();
        let right = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&read(), span, &left.union(&right), span)
            .unwrap();
        solver.finalize().unwrap();

        assert!(
            solver
                .substitute(&left)
                .contains(Effect::Primitive(PrimitiveEffect::Read))
        );
        assert!(
            solver
                .substitute(&right)
                .contains(Effect::Primitive(PrimitiveEffect::Read))
        );
    }

    #[test]
    fn upper_and_lower_bounds_solve_in_any_order() {
        for upper_first in [false, true] {
            let mut solver = EffectSolver::default();
            let var = solver.fresh_var_ty();
            let span = Location::new_synthesized();
            type Constraint<'a> = Box<dyn Fn(&mut EffectSolver) + 'a>;
            let mut constraints: Vec<Constraint<'_>> = vec![
                Box::new(|solver| {
                    solver
                        .unify_same_effect(&fallible().union(&var), span, &fallible(), span)
                        .unwrap()
                }),
                Box::new(|solver| {
                    solver
                        .add_effect_inclusion(&fallible(), span, &var, span)
                        .unwrap()
                }),
            ];
            if !upper_first {
                constraints.reverse();
            }
            for constraint in constraints {
                constraint(&mut solver);
            }
            assert_eq!(solver.substitute(&var), fallible());
        }
    }

    #[test]
    fn ceilings_on_one_variable_intersect() {
        let mut solver = EffectSolver::default();
        let var = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&var, span, &fallible().union(&write()), span)
            .unwrap();
        solver
            .add_effect_inclusion(&var, span, &fallible().union(&read()), span)
            .unwrap();
        solver
            .add_effect_inclusion(&fallible(), span, &var, span)
            .unwrap();
        solver
            .add_effect_inclusion(&read(), span, &var, span)
            .unwrap_err();
    }

    #[test]
    fn declared_variable_beyond_masked_atoms_must_fit_ceilings() {
        // With `A` declared, `A ⊆ (read, write, v)`, `v ⊆ A` and `v ⊆ fallible` hold only when
        // `A` holds nothing but `read` and `write`; no published row expresses that.
        let mut solver = EffectSolver::default();
        let declared = EffType::single_variable(solver.fresh_rigid_var(None));
        let var = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&declared, span, &read().union(&write()).union(&var), span)
            .unwrap();
        solver
            .add_effect_inclusion(&var, span, &declared, span)
            .unwrap();
        solver
            .add_effect_inclusion(&var, span, &fallible(), span)
            .unwrap_err();
    }

    #[test]
    fn masked_inclusion_publishes_an_inclusion() {
        let mut solver = EffectSolver::default();
        let lower = solver.fresh_var_ty();
        let upper = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&lower, span, &read().union(&upper), span)
            .unwrap();
        solver.finalize().unwrap();

        let published_lower = solver.substitute(&lower);
        assert_eq!(published_lower.inner_vars().len(), 1);
        assert_eq!(solver.substitute(&upper), published_lower);
    }

    #[test]
    fn declared_variable_absorbs_the_inferred_ones_below_it() {
        let mut solver = EffectSolver::default();
        let declared = solver.fresh_rigid_var(None);
        let callback = solver.fresh_var_ty();
        let body = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&EffType::single_variable(declared), span, &body, span)
            .unwrap();
        solver
            .add_effect_inclusion(&callback, span, &body, span)
            .unwrap();
        solver.finalize().unwrap();

        assert_eq!(solver.substitute(&body), EffType::single_variable(declared));
        assert_eq!(
            solver.substitute(&callback),
            EffType::single_variable(declared)
        );
    }

    #[test]
    fn inclusion_between_variables_keeps_the_lower_one_minimal() {
        let mut solver = EffectSolver::default();
        let parameter = solver.fresh_var_ty();
        let result = solver.fresh_var_ty();
        let span = Location::new_synthesized();

        solver
            .add_effect_inclusion(&parameter, span, &result, span)
            .unwrap();
        solver
            .add_effect_inclusion(&fallible(), span, &result, span)
            .unwrap();
        solver.finalize().unwrap();

        let parameter_row = solver.substitute(&parameter);
        assert!(parameter_row.to_single_variable().is_some());
        assert_eq!(solver.substitute(&result), fallible().union(&parameter_row));
    }

    /// In a trial, the variables made before it are atoms, a variable of the trial has no
    /// ceiling, and one that is read is the row of its least solution from then on.
    #[test]
    fn a_trial_reads_variables_at_their_least_solution() {
        let mut solver = EffectSolver::default();
        let span = Location::new_synthesized();
        let old = solver.fresh_var_ty();
        let first = EffectVar::new(solver.var_count());
        let snapshot = solver.snapshot();
        let relating = solver.set_relating(EffectRelating::Trial { first });

        // A variable made before bounds one of the trial as an atom does: it is not narrowed.
        let own = solver.fresh_var();
        let own_row = EffType::single_variable(own);
        solver
            .add_effect_inclusion(&old, span, &own_row, span)
            .unwrap();
        solver
            .add_effect_inclusion(&fallible(), span, &own_row, span)
            .unwrap();
        let classes = solver.unread_classes([own]);
        assert_eq!(solver.upstream_if_settled(&classes), Some(classes.clone()));

        // What flows into a variable is read with it, and both keep their least solution.
        let below = solver.fresh_var();
        let below_row = EffType::single_variable(below);
        solver
            .add_effect_inclusion(&below_row, span, &own_row, span)
            .unwrap();
        let upstream = solver.upstream_if_settled(&classes).unwrap();
        assert_eq!(upstream.len(), 2);
        solver.read_at_least_solution(&upstream);
        assert_eq!(solver.resolve(&own_row), fallible().union(&old));
        assert_eq!(solver.resolve(&below_row), EffType::empty());
        assert!(solver.unread_classes([own, below]).is_empty());

        // What is given to a variable that was read is checked against it, and left out.
        solver
            .add_effect_inclusion(&read(), span, &below_row, span)
            .unwrap();
        assert_eq!(solver.resolve(&below_row), EffType::empty());

        // A variable that was not read has no ceiling: its least solution does not depend on
        // the order of what bounds it.
        for rows in [
            [EffType::empty(), fallible()],
            [fallible(), EffType::empty()],
        ] {
            let other = solver.fresh_var();
            let other_row = EffType::single_variable(other);
            for row in &rows {
                solver
                    .unify_same_effect(&other_row, span, row, span)
                    .unwrap();
            }
            let classes = solver.unread_classes([other]);
            solver.read_at_least_solution(&classes);
            assert_eq!(solver.resolve(&other_row), fallible());
        }

        solver.set_relating(relating);
        solver.rollback_to(snapshot);
        assert_eq!(
            solver.knowledge(old.to_single_variable().unwrap()).lower,
            EffType::empty()
        );
    }
}
