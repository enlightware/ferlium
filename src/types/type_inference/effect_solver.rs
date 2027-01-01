// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{borrow::Borrow, mem, rc::Rc};

use ena::unify::{InPlace, InPlaceUnificationTable, NoError, Snapshot, UnifyValue};
use ustr::Ustr;

use super::{
    constraints::EffectConstraint,
    effect_disjunctions::SplitInclusion,
    effect_trials::{StageId, TrialInclusion, TrialInclusionId, TrialStage},
    tables::Revision,
};
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    module::{TraitId, id::IdVec},
    parser::location::Location,
    types::{
        effects::{EffType, Effect, EffectNames, EffectVar, EffectVarKey, PrimitiveEffect},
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
pub(super) struct EffectInclusion {
    pub(super) lower: EffType,
    pub(super) lower_span: Location,
    pub(super) upper: EffType,
    pub(super) upper_span: Location,
    pub(super) origin: EffectConstraintOrigin,
}

/// The constraint that brought an atom into a least solution, or a ceiling.
#[derive(Debug, Clone)]
pub(super) struct BoundSource {
    pub(super) span: Location,
    pub(super) origin: EffectConstraintOrigin,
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
pub(super) struct Ceiling {
    pub(super) row: EffType,
    /// The limits that `row` is the intersection of, with what stated each.
    limits: Vec<(EffType, BoundSource)>,
}

impl Ceiling {
    pub(super) fn new(row: EffType, source: BoundSource) -> Self {
        let limits = vec![(row.clone(), source)];
        Self { row, limits }
    }

    /// The first limit that excludes one of `effects`.
    fn limit_excluding(&self, effects: &EffType) -> &(EffType, BoundSource) {
        let mut limits = self.limits.iter();
        limits
            .find(|(row, _)| !effects.difference(row).is_empty())
            .expect("a ceiling excludes what one of its limits does")
    }
}

/// What the solver knows about a class of equal effect variables.
///
/// Atoms are primitive effects and rigid variables: declared effect variables, which stand for
/// any row and are never solved. All bounds are kept exactly, as rows of atoms: `lower` is the
/// least solution, `ceiling` the intersection of the rows the class must fit in, and
/// `successors` the masked inclusions `self ⊆ (mask, var)`; `predecessors` mirrors them for
/// replay. A class equal to a row with several variables is an alias of that row: its own bounds
/// were replayed on the row.
#[derive(Debug, Default)]
pub struct EffectClass {
    pub(super) rigid: bool,
    /// The smallest variable of the class, which names it.
    smallest: Option<EffectVar>,
    pub(super) lower: EffType,
    lower_sources: Vec<(Effect, BoundSource)>,
    pub(super) ceiling: Option<Ceiling>,
    pub(super) successors: Vec<(EffectVar, EffType)>,
    pub(super) predecessors: Vec<(EffectVar, EffType)>,
    pub(super) alias: Option<EffType>,
}

impl EffectClass {
    fn with_lower(effect: Effect, source: BoundSource) -> Self {
        Self {
            lower: EffType::single(effect),
            lower_sources: vec![(effect, source)],
            ..Self::default()
        }
    }

    pub(super) fn lower_source(&self, effect: Effect) -> BoundSource {
        self.lower_sources
            .iter()
            .find(|(atom, _)| *atom == effect)
            .map(|(_, source)| source.clone())
            .expect("every atom of a least solution has a source")
    }
}

/// A class as the table stores it: reading one shares it, as most readers need few of its fields.
#[derive(Debug, Clone)]
pub struct SharedEffectClass(Rc<EffectClass>);

impl From<EffectClass> for SharedEffectClass {
    fn from(class: EffectClass) -> Self {
        Self(Rc::new(class))
    }
}

/// Classes merge by joining their bounds; the solver checks the result.
impl UnifyValue for SharedEffectClass {
    type Error = NoError;

    fn unify_values(Self(a): &Self, Self(b): &Self) -> Result<Self, Self::Error> {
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
                let limits = if row == a.row {
                    a.limits.clone()
                } else if row == b.row {
                    b.limits.clone()
                } else {
                    a.limits.iter().chain(&b.limits).cloned().collect()
                };
                Some(Ceiling { row, limits })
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
        let class = EffectClass {
            rigid: a.rigid || b.rigid,
            smallest,
            lower: a.lower.union(&b.lower),
            lower_sources,
            ceiling,
            successors,
            predecessors,
            alias: a.alias.clone().or_else(|| b.alias.clone()),
        };
        Ok(class.into())
    }
}

/// The variables that lack `atom` by `facts` if those of `start` do, or `None` if these cannot all
/// lack it. All that a fact names but the variables `inferred` is an atom.
fn lacking(
    facts: &[TrialInclusion],
    atom: Option<Effect>,
    inferred: &FxHashSet<EffectVar>,
    start: FxHashSet<EffectVar>,
) -> Option<FxHashSet<EffectVar>> {
    let mut lacking = start;
    loop {
        let before = lacking.len();
        for TrialInclusion { lower, upper } in facts {
            let lacks = |effect: Effect| match effect {
                Effect::Variable(var) if inferred.contains(&var) => lacking.contains(&var),
                other => Some(other) != atom,
            };
            if !upper.iter().all(lacks) {
                continue;
            }
            if atom.is_some_and(|atom| lower.contains(atom)) {
                return None;
            }
            let vars = lower.inner_vars().into_iter();
            lacking.extend(vars.filter(|var| inferred.contains(var)));
        }
        if lacking.len() == before {
            return Some(lacking);
        }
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
    trial_inclusions: TrialInclusionId,
    trial_stages: IdVec<StageId, TrialStage>,
    publishing: bool,
    projection: Rc<Projection>,
    full_rows: Rc<FxHashMap<EffType, EffType>>,
}

/// What publications committed, see [`EffectSolver::commit_projection`].
///
/// A variable that a publication froze denotes its row forever: atoms, declared variables, and
/// the parameter that names the generic of its group. A parameter, and a variable made after
/// the publication, stays live, an ordinary inference variable until the next publication,
/// which freezes it in turn. A relation reads a frozen variable as its row first, so a frozen
/// class never changes, and what inference learns afterwards reaches the published rows through
/// their parameters.
#[derive(Debug, Clone, Default)]
struct Projection {
    /// The row that each frozen variable denotes, over live variables only.
    rows: FxHashMap<EffectVar, EffType>,
}

/// Which effect relations an [`EffectSolver`] makes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum EffectRelating {
    /// Every equality and inclusion.
    #[default]
    All,
    /// None: every equality and inclusion holds and leaves no trace.
    Nothing,
    /// Those of a trial, which answers a question and is rolled back: they are recorded, and
    /// used when the trial reads an effect, see [`super::effect_trials`]. The variables made
    /// before `first` are given, and the others are solved.
    Trial { first: EffectVar },
}

/// Solver state for inferred effect variables and effect relations.
///
/// Every inclusion is split per solvable variable into lower bounds, ceilings and masked
/// inclusions over atoms (primitive effects and rigid variables), all kept exactly, so the least
/// solution and its checks do not depend on the order in which constraints arrive. Inclusions
/// into rows with several solvable variables are disjunctions: they are deferred, and what the
/// others leave open is chosen conservatively when effects are published, see [`disjunctions`].
/// Equalities unify rows.
///
/// Readers see the solution through substitution. While constraints are added, a variable maps to
/// its least atoms and itself, or to its row once its bounds determine it. Once effects are
/// finalized, a variable bounded by a ceiling maps to the largest row its ceilings allow, and the
/// other variables are merged along their inclusions, each mapping to its least atoms and its
/// group's generic: the group's rigid variables if its least solution holds some. A publication
/// freezes the variables to these rows, with a parameter for each group's generic, which
/// inference may still solve, see [`Projection`]; a reading in the middle of inference does not.
#[derive(Default, Debug, Clone)]
pub(crate) struct EffectSolver {
    pub(super) table: InPlaceUnificationTable<EffectVarKey>,
    constraints: Vec<EffectConstraint>,
    pub(super) deferred_inclusions: Vec<EffectInclusion>,
    publishing: bool,
    projection: Rc<Projection>,
    publication: Option<PublicationView>,
    substitution_revision: Revision,
    /// What [`Self::read_fully`] answered since what is known last changed.
    full_rows: Rc<FxHashMap<EffType, EffType>>,
    /// The declared names of rigid variables, for diagnostics.
    rigid_names: FxHashMap<EffectVar, Ustr>,
    /// Which effect relations are made, see [`EffectRelating`].
    pub(super) relating: EffectRelating,
    /// Snapshots not yet rolled back or committed: ena records every change while one is open.
    open_snapshots: usize,
    /// The inclusions that the current trial states, and its stages, see [`super::effect_trials`].
    pub(super) trial_inclusions: IdVec<TrialInclusionId, TrialInclusion>,
    pub(super) trial_stages: IdVec<StageId, TrialStage>,
}

/// The substitution of the roots of the live classes once effects are finalized.
#[derive(Debug, Clone)]
struct PublicationView {
    roots: FxHashMap<EffectVar, EffType>,
}

/// The live classes that a publication reads, see [`EffectSolver::publication_groups`].
struct PublicationGroups {
    /// The roots of the solvable classes, in the order of their smallest variable.
    order: Vec<EffectVar>,
    /// The smallest live variable of each.
    smallest: FxHashMap<EffectVar, EffectVar>,
    /// The greatest solution of the bounded ones.
    ceilings: FxHashMap<EffectVar, EffType>,
    /// The least atoms of each, through the inclusions that reach it.
    least: FxHashMap<EffectVar, EffType>,
    /// The group of each unbounded one: its smallest variable.
    group_of: FxHashMap<EffectVar, EffectVar>,
    /// The declared variables of the least solution of each group.
    group_rigid: FxHashMap<EffectVar, EffType>,
}

impl EffectSolver {
    // Changes to existing classes or the substitution view invalidate all caches.
    // Fresh independent roots only require rebuilding the publication view.
    // The revision is monotonic across rollback; it is not solver progress.
    fn invalidate_publication(&mut self) {
        self.substitution_revision.advance();
        self.publication = None;
        self.full_rows = Rc::default();
    }

    /// Replace the inclusions that are still a choice. They are part of what is known, but do not
    /// change how a row is substituted.
    pub(super) fn set_deferred_inclusions(&mut self, inclusions: Vec<EffectInclusion>) {
        self.deferred_inclusions = inclusions;
        self.full_rows = Rc::default();
    }

    pub(super) fn substitution_revision(&self) -> Revision {
        self.substitution_revision
    }

    pub(crate) fn fresh_var(&mut self) -> EffectVar {
        // The publication view needs an entry for the new root, but allocating
        // an independent variable cannot change substitution of existing terms.
        self.publication = None;
        self.new_named_var()
    }

    /// A variable that names a class of its own.
    fn new_named_var(&mut self) -> EffectVar {
        let var = self.table.new_key(EffectClass::default().into());
        let named = EffectClass {
            smallest: Some(var),
            ..EffectClass::default()
        };
        self.table.union_value(var, named.into());
        var
    }

    /// A declared effect variable: an atom, which stands for any row and is never solved.
    pub(crate) fn fresh_rigid_var(&mut self, name: Option<Ustr>) -> EffectVar {
        self.publication = None;
        let class = EffectClass {
            rigid: true,
            ..EffectClass::default()
        };
        let var = self.table.new_key(class.into());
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

    pub(super) fn invalid_effect_inclusion(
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
            trial_inclusions: self.trial_inclusions.next_id(),
            trial_stages: self.trial_stages.clone(),
            publishing: self.publishing,
            projection: self.projection.clone(),
            full_rows: self.full_rows.clone(),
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
        self.trial_inclusions.truncate(snapshot.trial_inclusions);
        self.trial_stages = snapshot.trial_stages;
        self.publishing = snapshot.publishing;
        self.projection = snapshot.projection;
        self.invalidate_publication();
        // The state is that of the snapshot again, so what was read of it holds.
        self.full_rows = snapshot.full_rows;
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
        if self.in_trial() {
            self.state_in_trial(current, target);
            self.state_in_trial(target, current);
            return Ok(());
        }
        self.unify_same_effect_as_stated(current, current_span, target, target_span, origin)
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
        let current_atoms = self.own_atoms(&current_atoms, &current_vars);
        let target_atoms = self.own_atoms(&target_atoms, &target_vars);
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

    /// Finalize effects to publish them: every live variable is frozen to its published row,
    /// see [`Self::commit_projection`], and the retained constraints are checked on these rows.
    pub(super) fn finalize(&mut self) -> Result<(), InternalCompilationError> {
        self.start_publishing()?;
        self.commit_projection();
        self.invalidate_publication();
        self.validate_publication()
    }

    /// Finalize effects to read them as published, without freezing anything: a variable that a
    /// publication did not freeze reads through the view of the live variables, see
    /// [`Self::compute_publication_view`]. This makes choices as a publication does, so it is
    /// for an inference that ends here.
    pub(super) fn finalize_for_reading(&mut self) -> Result<(), InternalCompilationError> {
        self.start_publishing()?;
        self.validate_publication()
    }

    /// Satisfy the deferred inclusions and switch readers to the publication view.
    fn start_publishing(&mut self) -> Result<(), InternalCompilationError> {
        self.materialize_disjunctions()?;
        self.publishing = true;
        self.invalidate_publication();
        Ok(())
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
            // A frozen variable reads as its committed row.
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
                    let (_, limit) = ceiling.limit_excluding(&excess);
                    return Err(self.invalid_effect_inclusion(
                        excess,
                        lower_span,
                        ceiling.row.clone(),
                        limit.span,
                        limit.origin.clone(),
                    ));
                }
            }
            for (target, mask) in &class.successors {
                let upper = mask.union(&self.substitute_var(*target));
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
        self.materialize_disjunctions()?;
        // A variable that equals a row is observed through the variables of that row.
        let mut observable_roots = FxHashSet::default();
        for var in observable {
            observable_roots.extend(self.live_vars(*var));
        }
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
                    let class = self.class(root);
                    class.predecessors.iter().any(|(source, mask)| {
                        let source = self.table.find(*source);
                        let source_class = self.class(source);
                        // The inclusions of an alias were replayed on its row.
                        if fixed.contains(&source) || source_class.alias.is_some() {
                            return false;
                        }
                        let own;
                        let ceiling = if source_class.rigid {
                            own = EffType::single_variable(source);
                            Some(&own)
                        } else {
                            source_class.ceiling.as_ref().map(|ceiling| &ceiling.row)
                        };
                        // An inclusion that cannot carry more than `root` holds relates nothing.
                        ceiling.is_none_or(|ceiling| {
                            let carried = ceiling.difference(mask);
                            !carried.difference(&class.lower).is_empty()
                        })
                    })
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
            let ceiling = Ceiling::new(class.lower.clone(), source);
            self.add_ceiling(root, ceiling, &EffectConstraintOrigin::Inference)?;
        }
        Ok(())
    }

    /// The classes that `var` is observed through.
    pub(super) fn live_vars(&mut self, var: EffectVar) -> Vec<EffectVar> {
        let row = self.resolve(&EffType::single_variable(var));
        row.inner_vars().into_iter().collect()
    }

    /// A variable that a publication froze is its row, not a class: an API that reads one
    /// variable's class must not be given it, see [`Projection`].
    fn assert_live(&self, var: EffectVar) {
        debug_assert!(
            !self.projection.rows.contains_key(&var),
            "{var} is frozen to {}",
            self.projection.rows[&var]
        );
    }

    /// The variable that names the class of `var` whatever the view.
    pub(super) fn class_root(&mut self, var: EffectVar) -> EffectVar {
        self.assert_live(var);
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

    /// Whether the bounds of `class` meet and make it a row.
    pub(super) fn is_row(class: &EffectClass) -> bool {
        class
            .ceiling
            .as_ref()
            .is_some_and(|ceiling| ceiling.row == class.lower)
    }

    /// What the solver knows of `root`, a variable of a resolved row, as inclusions between resolved
    /// rows. Those into rows that are still a choice are in `deferred_inclusions`.
    pub(super) fn facts_of(&mut self, root: EffectVar) -> Vec<TrialInclusion> {
        let class = self.class(root);
        let own = EffType::single_variable(root);
        let ceiling = class.ceiling.as_ref();
        let mut above = Vec::from_iter(ceiling.map(|ceiling| ceiling.row.clone()));
        for (target, mask) in &class.successors {
            above.push(self.resolve(&EffType::single_variable(*target)).union(mask));
        }
        let above = above.into_iter().map(|upper| (own.clone(), upper));
        let below = (class.lower.clone(), own.clone());
        above
            .chain([below])
            .map(|(lower, upper)| TrialInclusion { lower, upper })
            .collect()
    }

    /// The variables of resolved rows that flow into `root`, as far as the solver knows.
    pub(super) fn vars_flowing_into(&mut self, root: EffectVar) -> Vec<EffectVar> {
        let class = self.class(root);
        let sources = class.predecessors.iter();
        sources
            .flat_map(|(source, _)| self.live_vars(*source))
            .collect()
    }

    /// Split a resolved row into its atoms and its solvable variables.
    fn split_atoms(&mut self, row: &EffType) -> (EffType, Vec<EffectVar>) {
        let mut atoms = row.primitive_effects();
        let mut vars = Vec::new();
        for var in row.inner_vars() {
            if self.is_rigid(var) {
                atoms.insert(Effect::Variable(var));
            } else {
                vars.push(var);
            }
        }
        (atoms, vars)
    }

    pub(super) fn class(&mut self, root: EffectVar) -> Rc<EffectClass> {
        self.table.probe_value(root).0
    }

    /// What the solver knows about `var`, compared before and after a relation to tell whether
    /// the relation decided anything about it.
    pub(super) fn knowledge(&mut self, var: EffectVar) -> EffectKnowledge {
        self.assert_live(var);
        self.ensure_var(var);
        let root = self.table.find(var);
        let class = self.class(root);
        EffectKnowledge {
            root,
            lower: class.lower.clone(),
            ceiling: class.ceiling.as_ref().map(|ceiling| ceiling.row.clone()),
            successors: class.successors.iter().cloned().collect(),
            predecessors: class.predecessors.iter().cloned().collect(),
            alias: class.alias.clone(),
            deferred: self.deferred_inclusions.len(),
        }
    }

    fn update_class(&mut self, root: EffectVar, delta: EffectClass) {
        self.invalidate_publication();
        self.table.union_value(root, delta.into());
    }

    /// `eff` with its variables replaced by their class roots, aliases by their rows, and
    /// variables that can add nothing to the row by their least atoms.
    pub(super) fn resolve(&mut self, eff: &EffType) -> EffType {
        let mut resolved = eff.primitive_effects();
        for var in eff.inner_vars() {
            // A frozen variable is its row, whose variables are live.
            if let Some(row) = self.projection.rows.get(&var).cloned() {
                resolved.extend(&self.resolve(&row));
                continue;
            }
            self.ensure_var(var);
            let root = self.table.find(var);
            let class = self.class(root);
            match &class.alias {
                Some(alias) => resolved.extend(&self.resolve(alias)),
                None if Self::is_row(&class) => resolved.extend(&class.lower),
                None => resolved.insert(Effect::Variable(root)),
            }
        }
        self.reduce(resolved)
    }

    /// The resolved `row` without the variables whose ceiling is within what the row holds at
    /// least: they can add nothing to it, and become their least atoms.
    fn reduce(&mut self, row: EffType) -> EffType {
        let vars = row.inner_vars().into_iter();
        let classes = vars.map(|var| (var, self.class(var))).collect::<Vec<_>>();
        let mut held = row.clone();
        for (_, class) in &classes {
            held.extend(&class.lower);
        }
        let mut reduced = row;
        for (var, class) in classes {
            let ceiling = class.ceiling.as_ref();
            if ceiling.is_some_and(|ceiling| ceiling.row.difference(&held).is_empty()) {
                reduced = reduced.difference(&EffType::single_variable(var));
                reduced.extend(&class.lower);
            }
        }
        reduced
    }

    /// The one form of the rows that equal `eff`, with each class named by its root: it shows
    /// every atom that the row holds at least, and leaves out the variables that can add nothing
    /// to these.
    pub(super) fn read(&mut self, eff: &EffType) -> EffType {
        let resolved = self.resolve(eff);
        let mut held = resolved.clone();
        for var in resolved.inner_vars() {
            held.extend(&self.class(var).lower);
        }
        self.reduce(held)
    }

    /// The one form of the rows that are known to equal `eff`: all that is known to be within it,
    /// but for the variables that are within the atoms that it shows.
    ///
    /// [`Self::read`] gives a short form, which several equal rows can each have: `(read, a)` and
    /// `(read, b)` are equal if each variable is known to be within the other's row. What is within
    /// equal rows is the same.
    ///
    /// Effects do not interact, so each atom is looked at alone. If the row lacks it, so does all
    /// that flows into nothing else: what then lacks every atom that the row may lack is within it.
    pub(super) fn read_fully(&mut self, eff: &EffType) -> EffType {
        if let Some(full) = self.full_rows.get(eff).cloned() {
            if cfg!(debug_assertions) {
                assert_eq!(
                    full,
                    self.compute_full_row(eff),
                    "outdated reading of {eff}"
                );
            }
            return full;
        }
        let full = self.compute_full_row(eff);
        Rc::make_mut(&mut self.full_rows).insert(eff.clone(), full.clone());
        full
    }

    fn compute_full_row(&mut self, eff: &EffType) -> EffType {
        let row = self.read(eff);
        if self.all_rigid(&row) {
            return row;
        }
        let facts = self.facts_around(row.inner_vars());
        let named = facts.iter().flat_map(TrialInclusion::vars);
        let named = named.chain(row.inner_vars()).collect::<FxHashSet<_>>();
        let (declared, inferred) = named
            .into_iter()
            .partition::<FxHashSet<_>, _>(|var| self.is_rigid(*var));
        let mut of_row = FxHashSet::from_iter(row.inner_vars());
        of_row.retain(|var| inferred.contains(var));
        let mut full = EffType::empty();
        let mut within = inferred.clone();
        let mut within_atoms = inferred.clone();
        // What a row can hold beside the atoms that have a name is one more.
        let primitives = PrimitiveEffect::ALL.map(Effect::Primitive).into_iter();
        let declared = declared.into_iter().map(Effect::Variable);
        for atom in primitives.chain(declared).map(Some).chain([None]) {
            if let Some(atom) = atom
                && row.contains(atom)
            {
                full.insert(atom);
                continue;
            }
            match (lacking(&facts, atom, &inferred, of_row.clone()), atom) {
                (Some(lack), _) => {
                    within.retain(|var| lack.contains(var));
                    let lack = lacking(&facts, atom, &inferred, FxHashSet::default());
                    within_atoms.retain(|var| lack.as_ref().is_some_and(|lack| lack.contains(var)));
                }
                (None, Some(atom)) => full.insert(atom),
                (None, None) => unreachable!("no fact requires an atom without a name"),
            }
        }
        for var in within.difference(&within_atoms) {
            full.insert(Effect::Variable(*var));
        }
        full
    }

    /// A row that is known to equal `eff`, without the variables that are known to be within its rest.
    pub(super) fn read_shortly(&mut self, eff: &EffType) -> EffType {
        let full = self.read_fully(eff);
        let mut short = full.clone();
        for var in full.inner_vars() {
            let rest = short.difference(&EffType::single_variable(var));
            if self.read_fully(&rest) == full {
                short = rest;
            }
        }
        short
    }

    /// The atoms of a resolved row that none of its variables `vars` is known to hold.
    fn own_atoms(&mut self, atoms: &EffType, vars: &[EffectVar]) -> EffType {
        let mut own = atoms.clone();
        for var in vars {
            own = own.difference(&self.class(*var).lower);
        }
        own
    }

    /// The atoms that `eff` holds at least, as the solver knows now: its least solution without
    /// the variables that may still grow it, also the atoms that flow into its variables
    /// through the masked inclusions that reach them.
    pub(super) fn least_atoms(&mut self, eff: &EffType) -> EffType {
        let resolved = self.resolve(eff);
        let mut atoms = resolved.primitive_effects();
        for root in resolved.inner_vars() {
            if self.class(root).rigid {
                atoms.insert(Effect::Variable(root));
            } else {
                atoms.extend(&self.class(root).lower);
            }
        }
        atoms
    }

    /// The largest row that `eff` may be, as the solver knows now: the ceilings of its
    /// variables, also those that follow from the ceilings of the variables that they are
    /// included in, or `None` if one of them has none.
    pub(super) fn ceiling_of(&mut self, eff: &EffType) -> Option<EffType> {
        let resolved = self.resolve(eff);
        let mut ceiling = resolved.primitive_effects();
        for root in resolved.inner_vars() {
            if self.class(root).rigid {
                ceiling.insert(Effect::Variable(root));
                continue;
            }
            ceiling.extend(&self.class(root).ceiling.as_ref()?.row);
        }
        Some(ceiling)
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
        self.ensure_effect_vars(&lower);
        self.ensure_effect_vars(&upper);
        if self.in_trial() {
            self.state_in_trial(&lower, &upper);
            return Ok(());
        }
        self.add_inclusion_as_stated(lower, lower_span, upper, upper_span, origin)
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
            self.full_rows = Rc::default();
        }
        Ok(())
    }

    /// Add `inclusion` as lower bounds, ceilings and masked inclusions; return false if it is
    /// a disjunction.
    fn try_add_inclusion(
        &mut self,
        inclusion: &EffectInclusion,
    ) -> Result<bool, InternalCompilationError> {
        let split = self.split_inclusion(inclusion);
        let unstated = split.unstated_atoms();
        let source = BoundSource {
            span: inclusion.lower_span,
            origin: inclusion.origin.clone(),
        };
        match split.upper_vars.as_slice() {
            [] => {
                if !unstated.is_empty() {
                    return Err(self.invalid_effect_inclusion(
                        split.lower_atoms,
                        inclusion.lower_span,
                        split.upper_atoms,
                        inclusion.upper_span,
                        inclusion.origin.clone(),
                    ));
                }
                let source = BoundSource {
                    span: inclusion.upper_span,
                    origin: inclusion.origin.clone(),
                };
                let ceiling = Ceiling::new(split.upper_atoms, source);
                for var in split.lower_vars {
                    self.add_ceiling(var, ceiling.clone(), &inclusion.origin)?;
                }
                Ok(true)
            }
            [upper_var] => {
                self.add_lower(*upper_var, &unstated, &source, &inclusion.origin)?;
                for var in split.lower_vars {
                    self.add_edge(var, *upper_var, &split.upper_atoms, &inclusion.origin)?;
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn split_inclusion(&mut self, inclusion: &EffectInclusion) -> SplitInclusion {
        let lower = self.resolve(&inclusion.lower);
        let upper = self.resolve(&inclusion.upper);
        let (lower_atoms, mut lower_vars) = self.split_atoms(&lower);
        let (upper_atoms, upper_vars) = self.split_atoms(&upper);
        // What the variables hold comes with them, from the constraint that brought it.
        let lower_atoms = self.own_atoms(&lower_atoms, &lower_vars);
        lower_vars.retain(|var| !upper_vars.contains(var));
        SplitInclusion {
            lower_atoms,
            lower_vars,
            upper_atoms,
            upper_vars,
        }
    }

    /// Add `effects ⊆ var` and propagate it along masked inclusions.
    pub(super) fn add_lower(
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
            for (target, mask) in &class.successors {
                if !mask.contains(effect) {
                    work.push((*target, effect, source.clone()));
                }
            }
        }
        Ok(())
    }

    /// Add `lower ⊆ (mask, upper)`.
    pub(super) fn add_edge(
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
        self.propagate_lower(lower, &class.lower.difference(mask), upper, origin)?;
        self.propagate_ceiling(upper);
        Ok(())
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

    pub(super) fn add_ceiling(
        &mut self,
        var: EffectVar,
        ceiling: Ceiling,
        origin: &EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        let root = self.table.find(var);
        self.update_class(
            root,
            EffectClass {
                ceiling: Some(ceiling),
                ..EffectClass::default()
            },
        );
        self.check_ceiling(root, origin)?;
        self.propagate_ceiling(root);
        Ok(())
    }

    /// Bound what flows into the class `root` by its ceiling, backwards along the masked
    /// inclusions. Nothing is checked: least atoms were propagated along the same inclusions, so
    /// they fit the bounds of a source if they fit those of its targets.
    fn propagate_ceiling(&mut self, root: EffectVar) {
        let mut work = vec![root];
        while let Some(root) = work.pop() {
            let root = self.table.find(root);
            let class = self.class(root);
            let Some(ceiling) = &class.ceiling else {
                continue;
            };
            for (source, mask) in &class.predecessors {
                let source = self.table.find(*source);
                let source_class = self.class(source);
                if source == root || source_class.alias.is_some() {
                    continue;
                }
                let allowed = mask.union(&ceiling.row);
                if let Some(known) = &source_class.ceiling
                    && known.row.difference(&allowed).is_empty()
                {
                    continue;
                }
                let limits = ceiling.limits.iter();
                let ceiling = Ceiling {
                    row: allowed,
                    limits: limits
                        .map(|(row, source)| (mask.union(row), source.clone()))
                        .collect(),
                };
                self.update_class(
                    source,
                    EffectClass {
                        ceiling: Some(ceiling),
                        ..EffectClass::default()
                    },
                );
                work.push(source);
            }
        }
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
        let (limit_row, limit) = ceiling.limit_excluding(&EffType::single(first));
        let excess = class.lower.difference(limit_row);
        let origin =
            EffectConstraintOrigin::of_requirement(&limit.origin, [origin, &source.origin]);
        Err(self.invalid_effect_inclusion(
            excess,
            source.span,
            limit_row.clone(),
            limit.span,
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
        for (target, mask) in &class.successors {
            let effects = class.lower.difference(mask);
            self.propagate_lower(root, &effects, *target, &origin)?;
            self.propagate_ceiling(*target);
        }
        self.propagate_ceiling(root);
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
        if let Some(ceiling) = &class.ceiling {
            for (limit, source) in &ceiling.limits {
                let origin = EffectConstraintOrigin::of_requirement(&source.origin, [&origin]);
                self.add_inclusion(row.clone(), span, limit.clone(), source.span, origin)?;
            }
        }
        for (target, mask) in &class.successors {
            let mut upper = mask.clone();
            upper.insert(Effect::Variable(*target));
            self.add_inclusion(
                row.clone(),
                span,
                upper,
                span,
                EffectConstraintOrigin::Inference,
            )?;
        }
        for (source, mask) in &class.predecessors {
            let upper = mask.union(&row);
            self.add_inclusion(
                EffType::single_variable(*source),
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
        self.substitute(&EffType::single_variable(var))
    }

    /// `eff` in the current view: normalized, or as published.
    pub(super) fn substitute(&mut self, eff: &EffType) -> EffType {
        if !self.publishing {
            return self.normalize(eff);
        }
        let resolved = self.resolve(eff);
        let mut row = resolved.primitive_effects();
        for root in resolved.inner_vars() {
            if self.is_rigid(root) {
                row.insert(Effect::Variable(root));
            } else {
                row.extend(&self.publication_view().roots[&root]);
            }
        }
        row
    }

    /// `eff` as the solver knows it exactly at any time: resolved, with each class named by its
    /// representative, whatever the order in which its variables were made equal.
    pub(super) fn normalize(&mut self, eff: &EffType) -> EffType {
        let resolved = self.read(eff);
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
        self.may_be_covered(var) || self.normalize(&row) != row
    }

    /// Whether a row that names `var` may not need it.
    fn may_be_covered(&mut self, var: EffectVar) -> bool {
        self.ensure_var(var);
        let root = self.table.find(var);
        let class = self.class(root);
        !class.rigid && (class.ceiling.is_some() || !class.lower.is_empty())
    }

    pub(super) fn effect_var_affects_substitution(&mut self, var: EffectVar) -> bool {
        self.may_be_covered(var) || self.substitute_var(var) != EffType::single_variable(var)
    }

    fn publication_view(&mut self) -> &PublicationView {
        if self.publication.is_none() {
            self.publication = Some(self.compute_publication_view());
        }
        self.publication.as_ref().unwrap()
    }

    /// The live classes that a publication reads, with their bounds through their inclusions,
    /// merged into groups along them, see [`PublicationGroups`]. A variable that a publication
    /// froze is not of them: it is its row.
    fn publication_groups(&mut self) -> PublicationGroups {
        // Solvable classes, with their smallest live variable.
        let mut visited = FxHashSet::default();
        let mut classes = FxHashMap::default();
        let mut smallest = FxHashMap::default();
        let mut order = Vec::new();
        for index in 0..self.table.len() {
            let var = EffectVar::new(index as u32);
            if self.projection.rows.contains_key(&var) {
                continue;
            }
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
        let ceilings: FxHashMap<EffectVar, EffType> = order
            .iter()
            .filter_map(|root| Some((*root, classes[root].ceiling.as_ref()?.row.clone())))
            .collect();
        // Least atoms of the unbounded classes, with bounded ones at their ceilings.
        let mut least: FxHashMap<EffectVar, EffType> = order
            .iter()
            .map(|root| (*root, classes[root].lower.clone()))
            .collect();
        let mut changed = true;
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
        let group_of = group_keys
            .iter()
            .map(|(root, key)| (*root, groups.probe_value(*key)))
            .collect::<FxHashMap<_, _>>();

        // A group whose least solution holds declared variables merges into them instead.
        let mut group_rigid: FxHashMap<EffectVar, EffType> = FxHashMap::default();
        for (root, representative) in &group_of {
            let rigid = EffType::multiple_variable(&least[root].inner_vars());
            group_rigid
                .entry(*representative)
                .or_default()
                .extend(&rigid);
        }
        PublicationGroups {
            order,
            smallest,
            ceilings,
            least,
            group_of,
            group_rigid,
        }
    }

    /// The view of the live classes between publications: a bounded class reads as its
    /// ceiling, a group whose least solution holds declared variables as them, and each member
    /// of another group of unbounded ones as its own least atoms and the members that name the
    /// minimal least atoms of the group that it has. Each minimal set of least atoms is named by
    /// the smallest member that has it, which reads as these atoms and itself: a row reads as
    /// itself, and no member gains atoms, whatever the order in which variables were made. A
    /// group whose least atoms one member has, as most do, reads as one generic.
    fn compute_publication_view(&mut self) -> PublicationView {
        let groups = self.publication_groups();
        let mut members: FxHashMap<EffectVar, Vec<EffectVar>> = FxHashMap::default();
        for root in &groups.order {
            if let Some(group) = groups.group_of.get(root) {
                members.entry(*group).or_default().push(*root);
            }
        }
        // The minimal sets of least atoms of each group, with the member that names each.
        let mut names: FxHashMap<EffectVar, Vec<(EffType, EffectVar)>> = FxHashMap::default();
        for (group, roots) in &members {
            let named = names.entry(*group).or_default();
            for root in roots {
                let atoms = &groups.least[root];
                let minimal = roots.iter().all(|other| {
                    let other = &groups.least[other];
                    other == atoms || !other.difference(atoms).is_empty()
                });
                if !minimal {
                    continue;
                }
                let var = groups.smallest[root];
                match named.iter_mut().find(|(named, _)| named == atoms) {
                    Some((_, name)) => *name = (*name).min(var),
                    None => named.push((atoms.clone(), var)),
                }
            }
        }
        let mut roots = FxHashMap::default();
        for root in &groups.order {
            let row = match groups.ceilings.get(root) {
                Some(ceiling) => ceiling.clone(),
                None => {
                    let group = groups.group_of[root];
                    let rigid = &groups.group_rigid[&group];
                    if rigid.is_empty() {
                        let mut row = groups.least[root].clone();
                        for (atoms, name) in &names[&group] {
                            if atoms.difference(&row).is_empty() {
                                row.insert(Effect::Variable(*name));
                            }
                        }
                        row
                    } else {
                        groups.least[root].union(rigid)
                    }
                }
            };
            roots.insert(*root, row);
        }
        self.share_names(&groups, &mut roots);
        let view = PublicationView { roots };
        if cfg!(debug_assertions) {
            self.assert_idempotent(&view);
        }
        view
    }

    /// Make the rows of the members of each group hold what flows into them. A masked inclusion
    /// can relate members of which neither has the least atoms of the other, and so its names:
    /// the target then receives them, and a name brings its atoms.
    fn share_names(
        &mut self,
        groups: &PublicationGroups,
        roots: &mut FxHashMap<EffectVar, EffType>,
    ) {
        let members = groups.group_of.keys().copied().collect::<Vec<_>>();
        let mut work = members.clone();
        while let Some(root) = work.pop() {
            let mut row = roots[&root].clone();
            for name in row.inner_vars() {
                let named = self.table.find(name);
                if let Some(named) = roots.get(&named) {
                    row.extend(named);
                }
            }
            let mut grown = row != roots[&root];
            roots.insert(root, row.clone());
            for (target, mask) in &self.class(root).successors {
                let target = self.table.find(*target);
                let flowing = row.difference(mask);
                if groups.group_of.contains_key(&target)
                    && !flowing.difference(&roots[&target]).is_empty()
                {
                    roots.get_mut(&target).unwrap().extend(&flowing);
                    grown = true;
                }
            }
            if grown {
                work.clone_from(&members);
            }
        }
    }

    /// Freeze every live variable but declared ones, parameters of earlier publications
    /// included, each to its published row: a bounded class to its ceiling, a group whose least
    /// solution holds declared variables to its least atoms and these, and each other group of
    /// unbounded classes to the least atoms of each member and a new parameter that names the
    /// generic they share. Earlier rows then read through the new ones. See [`Projection`].
    fn commit_projection(&mut self) {
        let groups = self.publication_groups();
        let live = (0..self.table.len() as u32)
            .map(EffectVar::new)
            .filter(|var| !self.projection.rows.contains_key(var))
            .collect::<Vec<_>>();
        let mut names: FxHashMap<EffectVar, EffectVar> = FxHashMap::default();
        for root in &groups.order {
            let Some(group) = groups.group_of.get(root) else {
                continue;
            };
            if names.contains_key(group) || !groups.group_rigid[group].is_empty() {
                continue;
            }
            names.insert(*group, self.new_named_var());
        }
        // The row of each class.
        let mut rows: FxHashMap<EffectVar, EffType> = FxHashMap::default();
        for root in &groups.order {
            let row = match groups.ceilings.get(root) {
                Some(ceiling) => ceiling.clone(),
                None => {
                    let group = groups.group_of[root];
                    let mut row = groups.least[root].union(&groups.group_rigid[&group]);
                    if let Some(name) = names.get(&group) {
                        row.insert(Effect::Variable(*name));
                    }
                    row
                }
            };
            rows.insert(*root, row);
        }
        // Each live variable that is not declared takes the row of its class, or of the row
        // that its class is an alias of.
        let mut frozen: FxHashMap<EffectVar, EffType> = FxHashMap::default();
        for var in live {
            let root = self.table.find(var);
            let class = self.class(root);
            if class.rigid {
                continue;
            }
            let row = match &class.alias {
                None => rows[&root].clone(),
                Some(alias) => self.committed_row(alias, &rows),
            };
            frozen.insert(var, row);
        }
        let projection = Rc::make_mut(&mut self.projection);
        for row in projection.rows.values_mut() {
            if row.inner_vars().iter().any(|var| frozen.contains_key(var)) {
                let mut read = row.primitive_effects();
                for var in row.inner_vars() {
                    match frozen.get(&var) {
                        Some(new_row) => read.extend(new_row),
                        None => read.insert(Effect::Variable(var)),
                    }
                }
                *row = read;
            }
        }
        projection.rows.extend(frozen);
        if cfg!(debug_assertions) {
            for (var, row) in &self.projection.rows {
                for inner in row.inner_vars() {
                    assert!(
                        !self.projection.rows.contains_key(&inner),
                        "the row {row} of {var} names {inner}, which is frozen"
                    );
                }
            }
        }
    }

    /// `row` in the rows that a commit gives to the live classes, `rows`, through the aliases
    /// that it names: declared variables stay.
    fn committed_row(&mut self, row: &EffType, rows: &FxHashMap<EffectVar, EffType>) -> EffType {
        let mut committed = row.primitive_effects();
        for var in row.inner_vars() {
            let root = self.table.find(var);
            let class = self.class(root);
            match (rows.get(&root), &class.alias) {
                (Some(row), _) => committed.extend(row),
                (None, Some(alias)) => committed.extend(&self.committed_row(alias, rows)),
                (None, None) => committed.insert(Effect::Variable(var)),
            }
        }
        committed
    }

    /// Check that reading a published row again gives it: each variable of a row reads as a
    /// row that it already holds.
    fn assert_idempotent(&mut self, view: &PublicationView) {
        for (root, row) in &view.roots {
            for var in row.inner_vars() {
                let read = match view.roots.get(&self.table.find(var)) {
                    Some(read) => read.clone(),
                    None => EffType::single_variable(var),
                };
                assert!(
                    read.difference(row).is_empty(),
                    "published row {row} of {root} changes when read again: {var} reads as {read}"
                );
            }
        }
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

    use super::{EffectConstraintOrigin, EffectSolver};
    use crate::{
        compiler::error::CompilationErrorImpl,
        module::{LocalTraitId, ModuleId, TraitId, id::Id},
        parser::location::{Location, SourceId},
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
            // revision did not advance for their allocation: published, a fresh variable is a
            // generic of its own, which reads as itself.
            let published = solver.substitute_var(fresh);
            if finalized {
                let [name] = published.inner_vars()[..] else {
                    panic!("{published} is not one generic");
                };
                assert_eq!(published, EffType::single_variable(name));
                assert_eq!(solver.substitute_var(name), published);
            } else {
                assert_eq!(published, EffType::single_variable(fresh));
            }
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
            .and_then(|()| solver.materialize_disjunctions());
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

        solver.materialize_disjunctions().unwrap_err();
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

    /// `x` reads as `(read, x)` once it holds `read`: an error still points to what gave it `read`.
    #[test]
    fn an_effect_read_with_its_variable_keeps_its_source() {
        let at = |start| Location::new(start, start + 1, SourceId::from_index(0));
        for is_choice in [false, true] {
            let mut solver = EffectSolver::default();
            let [x, a, b] = [(); 3].map(|_| solver.fresh_var_ty());
            solver
                .add_effect_inclusion(&read(), at(1), &x, at(2))
                .unwrap();
            let lower = solver.normalize(&x);
            assert_eq!(lower, read().union(&x));
            let upper = if is_choice {
                a.union(&b)
            } else {
                EffType::empty()
            };
            let error = solver
                .add_effect_inclusion(&lower, at(3), &upper, at(4))
                .and_then(|_| solver.add_effect_inclusion(&upper, at(5), &EffType::empty(), at(6)))
                .and_then(|_| solver.settle_disjunctions())
                .unwrap_err();
            let CompilationErrorImpl::InvalidEffectInclusion { source_span, .. } = &*error else {
                panic!("expected InvalidEffectInclusion, got {error:?}");
            };
            assert_eq!(*source_span, at(1));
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

    /// `row` read through the current view.
    fn read_row(solver: &mut EffectSolver, row: &EffType) -> EffType {
        let mut read = row.primitive_effects();
        for var in row.inner_vars() {
            read.extend(&solver.substitute_var(var));
        }
        read
    }

    /// The published row of `var`, which must read as itself.
    fn published(solver: &mut EffectSolver, var: EffectVar) -> EffType {
        let row = solver.substitute_var(var);
        assert_eq!(
            read_row(solver, &row),
            row,
            "the row of {var} changes when read again"
        );
        row
    }

    /// After `relate`, each row in `before`, published for its variable, reads through the new
    /// view as that variable now does, and an unrelated allocation and relation change nothing.
    fn check_views(
        solver: &mut EffectSolver,
        before: &[(EffectVar, EffType)],
        relate: impl FnOnce(&mut EffectSolver),
    ) {
        let span = Location::new_synthesized();
        relate(solver);
        let now = before
            .iter()
            .map(|(var, old)| {
                let row = published(solver, *var);
                assert_eq!(
                    read_row(solver, old),
                    row,
                    "{old}, published for {var}, reads apart"
                );
                (*var, row)
            })
            .collect::<Vec<_>>();
        let unrelated = solver.fresh_var();
        solver
            .add_effect_inclusion(&read(), span, &EffType::single_variable(unrelated), span)
            .unwrap();
        for (var, row) in now {
            assert_eq!(
                published(solver, var),
                row,
                "an unrelated change moved {var}"
            );
        }
    }

    /// A published row stays a row of what it was published for: idempotent, stable under an
    /// unrelated change, and read through a later view as the variable is then.
    #[test]
    fn a_published_row_follows_later_solutions() {
        let span = Location::new_synthesized();
        let single = EffType::single_variable;
        // A name made a row of an atom and another variable, which keeps its own row.
        let mut solver = EffectSolver::default();
        let (a, q) = (solver.fresh_var(), solver.fresh_var());
        solver.finalize().unwrap();
        let (row_a, row_q) = (published(&mut solver, a), published(&mut solver, q));
        check_views(&mut solver, &[(a, row_a.clone()), (q, row_q)], |solver| {
            let wider = read().union(&single(q));
            solver
                .unify_same_effect(&row_a, span, &wider, span)
                .unwrap();
        });
        assert!(read().difference(&published(&mut solver, a)).is_empty());
        assert!(!published(&mut solver, q).contains(Effect::Primitive(PrimitiveEffect::Read)));
        // Two classes published apart, then their variables made one.
        let mut solver = EffectSolver::default();
        let (a, b) = (solver.fresh_var(), solver.fresh_var());
        solver.finalize().unwrap();
        let (row_a, row_b) = (published(&mut solver, a), published(&mut solver, b));
        assert_ne!(row_a, row_b);
        check_views(&mut solver, &[(a, row_a), (b, row_b)], |solver| {
            solver
                .unify_same_effect(&single(a), span, &single(b), span)
                .unwrap();
        });
        assert_eq!(published(&mut solver, a), published(&mut solver, b));
        // A name fixed to a row.
        let mut solver = EffectSolver::default();
        let a = solver.fresh_var();
        solver.finalize().unwrap();
        let row = published(&mut solver, a);
        check_views(&mut solver, &[(a, row.clone())], |solver| {
            solver
                .unify_same_effect(&row, span, &EffType::empty(), span)
                .unwrap();
        });
        assert_eq!(published(&mut solver, a), EffType::empty());
        // A variable made a declared one.
        let mut solver = EffectSolver::default();
        let (a, declared) = (solver.fresh_var(), solver.fresh_rigid_var(None));
        solver.finalize().unwrap();
        let row = published(&mut solver, a);
        check_views(&mut solver, &[(a, row)], |solver| {
            solver
                .unify_same_effect(&single(a), span, &single(declared), span)
                .unwrap();
        });
        assert_eq!(published(&mut solver, a), single(declared));
        // A variable that gains an atom through a later inclusion.
        let mut solver = EffectSolver::default();
        let (a, b) = (solver.fresh_var(), solver.fresh_var());
        solver
            .add_effect_inclusion(&single(a), span, &single(b), span)
            .unwrap();
        solver.finalize().unwrap();
        let (row_a, row_b) = (published(&mut solver, a), published(&mut solver, b));
        check_views(&mut solver, &[(a, row_a), (b, row_b)], |solver| {
            solver
                .add_effect_inclusion(&read(), span, &single(a), span)
                .unwrap();
        });
        assert!(read().difference(&published(&mut solver, b)).is_empty());
    }

    /// The parameter that a published variable reads as, alone.
    fn parameter_of(solver: &mut EffectSolver, var: EffectVar) -> EffectVar {
        let row = published(solver, var);
        assert!(
            row.primitive_effects().is_empty() && row.inner_vars().len() == 1,
            "{var} reads as {row}"
        );
        row.inner_vars()[0]
    }

    /// A second publication keeps the relations between the parameters of the first one and
    /// the variables made after it.
    #[test]
    fn a_second_publication_keeps_relations_to_earlier_parameters() {
        let span = Location::new_synthesized();
        let single = EffType::single_variable;
        // An inclusion into a parameter that has an atom.
        let mut solver = EffectSolver::default();
        let a = solver.fresh_var();
        solver.finalize().unwrap();
        let p = parameter_of(&mut solver, a);
        let x = solver.fresh_var();
        solver
            .add_effect_inclusion(&read(), span, &single(p), span)
            .unwrap();
        solver
            .add_effect_inclusion(&single(x), span, &single(p), span)
            .unwrap();
        solver.finalize().unwrap();
        let (row_a, row_x) = (published(&mut solver, a), published(&mut solver, x));
        assert!(read().difference(&row_a).is_empty(), "{a} reads as {row_a}");
        assert!(
            row_x.difference(&row_a).is_empty(),
            "{row_x} is not within {row_a}"
        );
        assert!(!row_x.contains(Effect::Primitive(PrimitiveEffect::Read)));
        // A parameter bounded through a later variable.
        let mut solver = EffectSolver::default();
        let a = solver.fresh_var();
        solver.finalize().unwrap();
        let p = parameter_of(&mut solver, a);
        let x = solver.fresh_var();
        solver
            .add_effect_inclusion(&single(p), span, &single(x), span)
            .unwrap();
        solver
            .add_effect_inclusion(&single(x), span, &read(), span)
            .unwrap();
        solver.finalize().unwrap();
        let (row_a, row_x) = (published(&mut solver, a), published(&mut solver, x));
        assert!(row_a.difference(&read()).is_empty(), "{a} reads as {row_a}");
        assert!(
            row_a.difference(&row_x).is_empty(),
            "{row_a} is not within {row_x}"
        );
    }

    /// Between publications, a parameter that is included in another does not gain its atoms,
    /// whichever was made first.
    #[test]
    fn the_view_between_publications_does_not_depend_on_allocation_order() {
        let span = Location::new_synthesized();
        let single = EffType::single_variable;
        for swap in [false, true] {
            let mut solver = EffectSolver::default();
            let (a, b) = (solver.fresh_var(), solver.fresh_var());
            solver.finalize().unwrap();
            let (mut x, mut y) = (parameter_of(&mut solver, a), parameter_of(&mut solver, b));
            if swap {
                std::mem::swap(&mut x, &mut y);
            }
            solver
                .add_effect_inclusion(&read(), span, &single(y), span)
                .unwrap();
            solver
                .add_effect_inclusion(&single(x), span, &single(y), span)
                .unwrap();
            let (row_x, row_y) = (published(&mut solver, x), published(&mut solver, y));
            assert!(
                !row_x.contains(Effect::Primitive(PrimitiveEffect::Read)),
                "{swap}: {row_x}"
            );
            assert!(read().difference(&row_y).is_empty(), "{swap}: {row_y}");
            assert!(
                row_x.difference(&row_y).is_empty(),
                "{swap}: {row_x} is not within {row_y}"
            );
        }
    }

    /// A group whose members have no least atoms in common reads, between publications, as a
    /// generic per minimal set of atoms: no member gains atoms, whatever the order in which
    /// variables were made.
    #[test]
    fn a_group_without_common_atoms_reads_alike_in_every_order() {
        let span = Location::new_synthesized();
        let single = EffType::single_variable;
        let has = |row: &EffType, effect| row.contains(Effect::Primitive(effect));
        let roles = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        for [x, y, z] in roles {
            let mut solver = EffectSolver::default();
            let vars = [solver.fresh_var(), solver.fresh_var(), solver.fresh_var()];
            let (x, y, z) = (vars[x], vars[y], vars[z]);
            let write = EffType::single(Effect::Primitive(PrimitiveEffect::Write));
            solver
                .add_effect_inclusion(&read(), span, &single(x), span)
                .unwrap();
            solver
                .add_effect_inclusion(&write, span, &single(y), span)
                .unwrap();
            solver
                .add_effect_inclusion(&single(x), span, &single(z), span)
                .unwrap();
            solver
                .add_effect_inclusion(&single(y), span, &single(z), span)
                .unwrap();
            solver.finalize_for_reading().unwrap();
            let (row_x, row_y, row_z) = (
                published(&mut solver, x),
                published(&mut solver, y),
                published(&mut solver, z),
            );
            assert!(!has(&row_x, PrimitiveEffect::Write), "{row_x}");
            assert!(!has(&row_y, PrimitiveEffect::Read), "{row_y}");
            assert!(
                row_x.difference(&row_z).is_empty(),
                "{row_x} is not within {row_z}"
            );
            assert!(
                row_y.difference(&row_z).is_empty(),
                "{row_y} is not within {row_z}"
            );
        }
    }

    /// A variable whose class is a row of another one that is a row in turn is frozen to the
    /// row of the last, see [`Projection`].
    #[test]
    fn nested_rows_are_frozen_to_live_variables() {
        let span = Location::new_synthesized();
        let single = EffType::single_variable;
        let mut solver = EffectSolver::default();
        let (a, b, c) = (solver.fresh_var(), solver.fresh_var(), solver.fresh_var());
        let write = EffType::single(Effect::Primitive(PrimitiveEffect::Write));
        solver
            .unify_same_effect(&single(a), span, &read().union(&single(b)), span)
            .unwrap();
        solver
            .unify_same_effect(&single(b), span, &write.union(&single(c)), span)
            .unwrap();
        solver.finalize().unwrap();
        let row_a = published(&mut solver, a);
        let row_c = published(&mut solver, c);
        assert_eq!(row_a, read().union(&write).union(&row_c));
        for var in solver.projection.rows[&a].inner_vars() {
            assert!(
                !solver.projection.rows.contains_key(&var),
                "{a} names frozen {var}"
            );
        }
    }
}
