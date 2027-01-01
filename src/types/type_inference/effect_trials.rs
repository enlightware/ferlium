// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! What a trial knows of effects.
//!
//! A trial asks a question and is rolled back. The variables made before it are *given*, as are the
//! effects that a signature declares: it must accept every value that their bounds allow. Its own
//! variables are *solved*. It only records the inclusions that it states, and decides nothing.
//!
//! It answers by trying all cases. Effects do not interact, so each is looked at alone: a variable
//! then holds it or not, and an inclusion says that if something on its left holds it, something on
//! its right does. A *case* is a value of the given variables that what the solver knows allows, see
//! [`Cases::given_values`].
//! In each case, the statements have solutions. The minimal ones count: an effect is no more than what
//! is stated of it. An answer is yes if it is in all of these, no if there is a case where it is in
//! none, and unknown otherwise.
//!
//! A trial solves in *stages*, each of which takes the variables of those before it as given: a trial
//! within a trial comes after it, and the prerequisites of a candidate after its head.

use std::mem;

use rustc_hash::{FxHashMap, FxHashSet};

use super::effect_solver::{EffectInclusion, EffectRelating, EffectSolver};
use crate::{
    define_id_type,
    module::id::{Id, IdVec},
    types::effects::{EffType, Effect, EffectVar, PrimitiveEffect},
};

/// A question that names more variables than this is not answered: each doubles the cases.
const MAX_CASE_VARIABLES: usize = 14;

/// A question is not answered if what is known of its variables becomes longer than this.
const MAX_FACTS: usize = 1_000;

/// An inclusion that a trial states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TrialInclusion {
    pub(super) lower: EffType,
    pub(super) upper: EffType,
}

impl TrialInclusion {
    pub(super) fn vars(&self) -> Vec<EffectVar> {
        self.lower.union(&self.upper).inner_vars()
    }
}

define_id_type!(
    /// The index of a [`TrialInclusion`] among those that the current trials state.
    TrialInclusionId
);

define_id_type!(
    /// The index of a [`TrialStage`] among those of the current trials.
    StageId
);

/// A part of what a trial states, which solves variables of its own.
#[derive(Clone, Debug)]
pub(super) struct TrialStage {
    /// The first variable of the trial.
    first: EffectVar,
    /// The first inclusion that it states.
    start: TrialInclusionId,
    /// The variables that it solves, once it ended: later stages solve the others of the trial.
    solved: Option<FxHashSet<EffectVar>>,
}

/// A set of places in [`Cases::vars`], with one more for the effect itself, see [`Cases::always`]. Small
/// enough to index a table of all sets.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct PlaceSet(u16);

const _: () = assert!(MAX_CASE_VARIABLES < u16::BITS as usize);

impl PlaceSet {
    fn single(place: usize) -> Self {
        Self(1 << place)
    }

    /// The first `count` places.
    fn first(count: usize) -> Self {
        Self((1 << count) - 1)
    }

    /// All sets of the first `count` places, by their index: each comes after all sets within it.
    fn all_of_first(count: usize) -> impl Iterator<Item = Self> {
        (0..1 << count).map(Self)
    }

    fn index(self) -> usize {
        self.0 as usize
    }

    fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    fn meets(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// The set with all places moved by `start`.
    fn moved_by(self, start: usize) -> Self {
        Self(self.0 << start)
    }

    /// The sets that have one place less.
    fn without_one(self) -> impl Iterator<Item = Self> {
        let places = (0..u16::BITS)
            .map(|place| 1 << place)
            .filter(move |place| self.0 & place != 0);
        places.map(move |place| Self(self.0 ^ place))
    }
}

/// `lower ⊆ upper` for one effect, by the places of what can hold it.
struct Clause {
    lower: PlaceSet,
    upper: PlaceSet,
}

impl Clause {
    /// Whether it holds if those at `holding` hold the effect.
    fn holds(&self, holding: PlaceSet) -> bool {
        !self.lower.meets(holding) || self.upper.meets(holding)
    }
}

/// What `facts` say of all variables but `hidden`: exactly the values of these that some values of
/// the hidden ones extend.
///
/// A hidden variable holds what must flow into it, and lies within all that it flows into, so
/// `L ⊆ (U, hidden)` and `hidden ⊆ W` say `L ⊆ (U, W)`, and there is a value for it if that holds for
/// all such pairs. `None` if they become more than `most`, as open choices can make them.
fn project(
    mut facts: Vec<TrialInclusion>,
    hidden: impl IntoIterator<Item = EffectVar>,
    most: usize,
) -> Option<Vec<TrialInclusion>> {
    for var in hidden {
        let own = EffType::single_variable(var);
        let names = |row: &EffType| row.contains(Effect::Variable(var));
        let (mut kept, mut into, mut within) = (Vec::new(), Vec::new(), Vec::new());
        for TrialInclusion { lower, upper } in facts {
            if names(&upper) {
                into.push((lower.difference(&own), upper.difference(&own)));
                continue;
            }
            if names(&lower) {
                within.push(upper.clone());
            }
            let lower = lower.difference(&own);
            kept.push(TrialInclusion { lower, upper });
        }
        for (lower, upper) in into {
            for row in &within {
                let upper = upper.union(row);
                let lower = lower.difference(&upper);
                kept.push(TrialInclusion { lower, upper });
            }
        }
        kept.retain(|fact| !fact.lower.is_empty());
        kept.sort_by(|a, b| (&a.lower, &a.upper).cmp(&(&b.lower, &b.upper)));
        kept.dedup();
        if kept.len() > most {
            return None;
        }
        facts = kept;
    }
    Some(facts)
}

/// All that a trial can use to answer a question. All rows are resolved.
struct Known {
    /// What the solver knows of the given variables that the question depends on.
    facts: Vec<TrialInclusion>,
    stated: Vec<Statement>,
    /// For each variable, those that it depends on: all that a fact names beside it, and all that a
    /// statement which solves it names.
    ///
    /// A statement says nothing of what is given to its stage: it has solutions whatever that is, or
    /// building the proof tells that it has none, see [`CasePart::limits`].
    needs: FxHashMap<EffectVar, Vec<EffectVar>>,
}

/// An inclusion that a trial states, and what it solves: the variables of its stage that it names.
struct Statement {
    stage: StageId,
    solves: Vec<EffectVar>,
    inclusion: TrialInclusion,
}

impl Statement {
    /// Whether it only limits the variables that it solves, none of them being on its right.
    fn is_limit(&self) -> bool {
        let upper = self.inclusion.upper.inner_vars();
        !upper.iter().any(|var| self.solves.contains(var))
    }
}

impl Known {
    fn new(facts: Vec<TrialInclusion>, stated: Vec<Statement>) -> Self {
        let mut needs = FxHashMap::<_, Vec<_>>::default();
        let of_facts = facts.iter().map(|fact| (fact.vars(), fact.vars()));
        let of_stated = stated
            .iter()
            .map(|stated| (stated.solves.clone(), stated.inclusion.vars()));
        for (vars, needed) in of_facts.chain(of_stated) {
            for var in vars {
                needs.entry(var).or_default().extend(&needed);
            }
        }
        Self {
            facts,
            stated,
            needs,
        }
    }

    /// All that `vars` depend on, and these.
    fn needed(&self, vars: impl IntoIterator<Item = EffectVar>) -> FxHashSet<EffectVar> {
        let mut needed = FxHashSet::default();
        let mut todo = Vec::from_iter(vars);
        while let Some(var) = todo.pop() {
            if needed.insert(var) {
                todo.extend(self.needs.get(&var).into_iter().flatten());
            }
        }
        needed
    }
}

/// What a question depends on. All rows are resolved.
struct Cases {
    /// The variables: the given ones that inference solves, those that are declared, then those of
    /// each stage.
    vars: Vec<EffectVar>,
    /// The number of the given ones that inference solves.
    inferred: usize,
    /// The number of all given ones, with those that are declared.
    given: usize,
    /// What the solver knows of the given variables, see [`project`].
    facts: Vec<TrialInclusion>,
    /// The declared effects that `facts` name.
    declared: Vec<EffectVar>,
    /// The independent parts of each stage, in the order of the stages.
    parts: Vec<CasePart>,
}

/// What a question depends on in a part of a stage that shares none of its variables with the rest:
/// it has the same solutions whatever else is asked.
struct CasePart {
    /// The number of its variables.
    count: usize,
    /// What it states that one of its variables can satisfy by holding more.
    stated: Vec<TrialInclusion>,
    /// What it states that only limits its variables. What is given to it may leave no solution within
    /// these limits. That is left to building the proof, and the case counts without them.
    limits: Vec<TrialInclusion>,
}

/// Join those of `groups` that share variables, with what comes with them.
fn joined<T>(
    groups: impl IntoIterator<Item = (FxHashSet<EffectVar>, Vec<T>)>,
) -> Vec<(FxHashSet<EffectVar>, Vec<T>)> {
    let mut apart = Vec::<(FxHashSet<_>, Vec<_>)>::new();
    for mut group in groups {
        for other in mem::take(&mut apart) {
            if group.0.is_disjoint(&other.0) {
                apart.push(other);
            } else {
                group.0.extend(other.0);
                group.1.extend(other.1);
            }
        }
        apart.push(group);
    }
    apart
}

/// An effect to look at on its own; `None` stands for each that nothing names, as a declared effect
/// may hold effects that the language does not have yet.
type Looked = Option<PrimitiveEffect>;

impl Cases {
    /// The place of the effect itself, which every solution has.
    fn always(&self) -> PlaceSet {
        PlaceSet::single(self.vars.len())
    }

    /// The places of the atoms of `row` that can hold `effect`.
    fn places(&self, row: &EffType, effect: Looked) -> PlaceSet {
        row.iter().fold(PlaceSet::default(), |places, atom| {
            places.union(match atom {
                Effect::Primitive(primitive) if Some(primitive) == effect => self.always(),
                Effect::Primitive(_) => PlaceSet::default(),
                Effect::Variable(var) => {
                    let at = self.vars.iter().position(|other| *other == var);
                    PlaceSet::single(at.expect("a question has all variables that it depends on"))
                }
            })
        })
    }

    fn clause(&self, inclusion: &TrialInclusion, effect: Looked) -> Clause {
        Clause {
            lower: self.places(&inclusion.lower, effect),
            upper: self.places(&inclusion.upper, effect),
        }
    }

    /// The minimal values of `count` variables from the one of index `start` that satisfy `stated` and
    /// `limits`, or only `stated` if none satisfies both, those before being as in `values`.
    fn extend(
        values: PlaceSet,
        (start, count): (usize, usize),
        stated: &[Clause],
        limits: &[Clause],
    ) -> Vec<PlaceSet> {
        let extended = |own: PlaceSet| values.union(own.moved_by(start));
        let satisfy = |clauses: &[Clause], own| {
            let mut clauses = clauses.iter();
            clauses.all(|clause| clause.holds(extended(own)))
        };
        let satisfies_stated = PlaceSet::all_of_first(count)
            .map(|own| satisfy(stated, own))
            .collect::<Vec<_>>();
        // Each holds if all variables of the part hold the effect.
        assert!(
            satisfies_stated[PlaceSet::first(count).index()],
            "a case has a solution"
        );
        let satisfies_both = PlaceSet::all_of_first(count)
            .map(|own| satisfies_stated[own.index()] && satisfy(limits, own))
            .collect::<Vec<_>>();
        let is_solution = match satisfies_both.contains(&true) {
            true => satisfies_both,
            false => satisfies_stated,
        };
        // Whether a value or a smaller one is a solution.
        let mut reaches = is_solution.clone();
        for own in PlaceSet::all_of_first(count) {
            reaches[own.index()] |= own.without_one().any(|smaller| reaches[smaller.index()]);
        }
        PlaceSet::all_of_first(count)
            .filter(|own| is_solution[own.index()])
            .filter(|own| !own.without_one().any(|smaller| reaches[smaller.index()]))
            .map(extended)
            .collect()
    }

    /// The values of the given variables that the facts allow for `effect`, or `None` if the facts
    /// contradict one another.
    ///
    /// Inference solves its variables to rows, which must be right whatever the declared effects
    /// are. So the facts are first about the atoms of these rows, a declared effect being one: with
    /// `a ⊆ (write, b)` and `a ⊆ G`, `a` is empty or `G`, and `b` holds `G` if `a` does. Then a
    /// variable has `effect` if its row has it, or a declared effect that turns out to have it.
    fn given_values(&self, effect: Looked) -> Option<Vec<PlaceSet>> {
        // Per set of variables, the largest set within it that can be those whose rows have an
        // atom. The union of two that can be can be too.
        let largest_within = |atom: Option<Effect>| {
            let places = |row: &EffType| {
                row.iter().fold(PlaceSet::default(), |places, other| {
                    let mut inferred = self.vars[..self.inferred].iter();
                    let at = inferred.position(|var| Effect::Variable(*var) == other);
                    places.union(match at {
                        Some(at) => PlaceSet::single(at),
                        None if Some(other) == atom => self.always(),
                        None => PlaceSet::default(),
                    })
                })
            };
            let clauses = self
                .facts
                .iter()
                .map(|fact| Clause {
                    lower: places(&fact.lower),
                    upper: places(&fact.upper),
                })
                .collect::<Vec<_>>();
            let mut largest = Vec::<Option<PlaceSet>>::new();
            for set in PlaceSet::all_of_first(self.inferred) {
                let holding = set.union(self.always());
                largest.push(if clauses.iter().all(|clause| clause.holds(holding)) {
                    Some(set)
                } else {
                    let smaller = set.without_one();
                    let smaller = smaller.filter_map(|smaller| largest[smaller.index()]);
                    smaller.reduce(PlaceSet::union)
                });
            }
            // If there is none within the set of all variables, there is none.
            largest.last().copied().flatten().map(|_| largest)
        };
        let own = largest_within(effect.map(Effect::Primitive))?;
        let mut declared = Vec::new();
        for var in &self.declared {
            let at = self.vars.iter().position(|other| other == var);
            declared.push((at, largest_within(Some(Effect::Variable(*var)))?));
        }
        let allowed = |values: PlaceSet| {
            let set = values.intersection(PlaceSet::first(self.inferred));
            let mut held = own[set.index()]?;
            for (at, largest) in &declared {
                match (at, largest[set.index()]) {
                    (Some(at), _) if !values.meets(PlaceSet::single(*at)) => {}
                    (_, Some(within)) => held = held.union(within),
                    // It would give the effect to more variables.
                    (Some(_), None) => return None,
                    (None, None) => {}
                }
            }
            (held == set).then_some(values.union(self.always()))
        };
        Some(
            PlaceSet::all_of_first(self.given)
                .filter_map(allowed)
                .collect(),
        )
    }

    /// Per effect and case, the values of the variables in the minimal solutions. `None` if
    /// what is known of the given variables contradicts itself, which inference reports later.
    fn solve(&self) -> Option<Vec<(Looked, Vec<PlaceSet>)>> {
        let mut found = Vec::new();
        for effect in PrimitiveEffect::ALL.map(Some).into_iter().chain([None]) {
            let clauses = |inclusions: &[TrialInclusion]| {
                let clauses = inclusions.iter().map(|stated| self.clause(stated, effect));
                clauses.collect::<Vec<_>>()
            };
            let parts = self.parts.iter().map(|part| {
                let (stated, limits) = (clauses(&part.stated), clauses(&part.limits));
                (part.count, stated, limits)
            });
            let parts = parts.collect::<Vec<_>>();
            for case in self.given_values(effect)? {
                let mut values = vec![case];
                let mut start = self.given;
                for (count, stated, limits) in &parts {
                    let own = (start, *count);
                    values = values
                        .into_iter()
                        .flat_map(|values| Self::extend(values, own, stated, limits))
                        .collect();
                    start += count;
                }
                found.push((effect, values));
            }
        }
        Some(found)
    }
}

impl EffectSolver {
    /// Set which effect relations are made, and return which were before.
    pub(crate) fn set_relating(&mut self, relating: EffectRelating) -> EffectRelating {
        if let EffectRelating::Trial { first } = relating {
            // An inner trial has ended if this goes back to an outer one.
            if let Some(inner) = self.trial_stages.position(|stage| stage.first > first) {
                self.trial_stages.truncate(inner);
            }
            if self
                .trial_stages
                .last()
                .is_none_or(|stage| stage.first < first)
            {
                self.start_trial_stage(first);
            }
        }
        mem::replace(&mut self.relating, relating)
    }

    fn start_trial_stage(&mut self, first: EffectVar) {
        self.trial_stages.push(TrialStage {
            first,
            start: self.trial_inclusions.next_id(),
            solved: None,
        });
    }

    /// Fix `vars` in the current trial, and what it stated of others so far: what it states later
    /// does not change them.
    pub(crate) fn fix_in_trial(&mut self, mut vars: FxHashSet<EffectVar>) {
        let stage = self.trial_stages.last().expect("a trial is running");
        let (first, start) = (stage.first, stage.start);
        for TrialInclusion { lower, upper } in self.trial_inclusions.starting_at(start) {
            vars.extend(lower.inner_vars());
            vars.extend(upper.inner_vars());
        }
        vars.retain(|var| self.is_open_in_trial(*var));
        self.trial_stages.last_mut().expect("as above").solved = Some(vars);
        self.start_trial_stage(first);
    }

    /// The index of the stage that solves `var`, or `None` if it is given to all.
    fn trial_stage_of(&mut self, var: EffectVar) -> Option<StageId> {
        if self.is_rigid(var) {
            return None;
        }
        let stages = &self.trial_stages;
        let ended = stages.position(|stage| {
            let mut solved = stage.solved.iter();
            solved.any(|solved| solved.contains(&var))
        });
        ended.or_else(|| stages.rposition(|stage| stage.solved.is_none() && stage.first <= var))
    }

    /// Whether what the current trial still states can change `var`.
    pub(crate) fn is_open_in_trial(&mut self, var: EffectVar) -> bool {
        let stage = self.trial_stage_of(var);
        stage.is_some() && stage == self.trial_stages.ids().next_back()
    }

    /// Whether the current trial solves `var`, rather than those around it.
    fn is_own_of_trial(&mut self, var: EffectVar) -> bool {
        let first = self.trial_stages.last().map(|stage| stage.first);
        first.is_some_and(|first| var >= first) && !self.is_rigid(var)
    }

    pub(super) fn state_in_trial(&mut self, lower: &EffType, upper: &EffType) {
        self.trial_inclusions.push(TrialInclusion {
            lower: lower.clone(),
            upper: upper.clone(),
        });
    }

    pub(super) fn trial_inclusions(&self) -> &[TrialInclusion] {
        self.trial_inclusions.as_slice()
    }

    /// The next inclusion that the trial states.
    pub(super) fn next_trial_inclusion(&self) -> TrialInclusionId {
        self.trial_inclusions.next_id()
    }

    /// Remove the inclusions that the trial stated from `first` on.
    pub(super) fn take_trial_inclusions_from(
        &mut self,
        first: TrialInclusionId,
    ) -> Vec<TrialInclusion> {
        self.trial_inclusions.split_off(first)
    }

    /// The row that `row` is in every case and every minimal solution of the trial, if there is one.
    /// It names no variable of the trial, only those that are given to it.
    pub(crate) fn read_in_trial(&mut self, row: &EffType) -> Option<EffType> {
        let row = self.resolve(row);
        let vars = row.inner_vars();
        if !vars.into_iter().any(|var| self.is_own_of_trial(var)) {
            return Some(self.read(&row));
        }
        let known = self.known_in_trial(row.inner_vars());
        let cases = self.cases_of(&known, row.inner_vars(), false);
        let read = cases
            .and_then(|cases| self.read_from(&cases, &row))
            .or_else(|| self.read_with_all_names(&row))?;
        Some(self.read(&read))
    }

    /// As [`Self::read_in_trial`], for a resolved row that no given variable says which it depends on by
    /// what is stated: one that is projected out still may, or one that an outer trial solves from the
    /// same given variables. That can be a part of an effect, which inference has no name for.
    fn read_with_all_names(&mut self, row: &EffType) -> Option<EffType> {
        let mut outer = Vec::new();
        for stated in self.trial_inclusions.clone() {
            outer.extend(self.resolve_inclusion(&stated).vars());
        }
        outer.retain(|var| self.trial_stage_of(*var).is_some() && !self.is_own_of_trial(*var));
        let known = self.known_in_trial(outer.iter().copied().chain(row.inner_vars()));
        let of_row = known.needed(row.inner_vars());
        outer.retain(|var| !known.needed([*var]).is_disjoint(&of_row));
        let vars = outer.into_iter().chain(row.inner_vars());
        let cases = self.cases_of(&known, vars, true)?;
        self.read_from(&cases, row)
    }

    /// The row of the variables of `cases` that are given to the trial that `row` is, if there is one.
    fn read_from(&mut self, cases: &Cases, row: &EffType) -> Option<EffType> {
        let solved = cases.solve()?;
        let is_row = |other: &EffType| {
            solved.iter().all(|(effect, values)| {
                let (row, other) = (cases.places(row, *effect), cases.places(other, *effect));
                values
                    .iter()
                    .all(|all| row.meets(*all) == other.meets(*all))
            })
        };
        // If a row is, the largest within it is: it holds all that any row within it does.
        let mut largest = EffType::empty();
        let given = cases
            .vars
            .iter()
            .copied()
            .filter(|var| !self.is_own_of_trial(*var));
        let atoms = given.map(Effect::Variable).collect::<Vec<_>>();
        let primitives = PrimitiveEffect::ALL.map(Effect::Primitive);
        for atom in primitives.into_iter().chain(atoms.iter().copied()) {
            let within = solved.iter().all(|(effect, values)| {
                let row = cases.places(row, *effect);
                let atom = cases.places(&EffType::single(atom), *effect);
                values
                    .iter()
                    .all(|all| !atom.meets(*all) || row.meets(*all))
            });
            if within {
                largest.insert(atom);
            }
        }
        if !is_row(&largest) {
            return None;
        }
        for atom in atoms.into_iter().rev() {
            let shorter = largest.difference(&EffType::single(atom));
            if is_row(&shorter) {
                largest = shorter;
            }
        }
        Some(largest)
    }

    /// Whether all of `inclusions` hold together in the trial, or `None` if it does not know.
    pub(super) fn holds_in_trial(&mut self, inclusions: &[TrialInclusion]) -> Option<bool> {
        let inclusions = inclusions
            .iter()
            .map(|asked| self.resolve_inclusion(asked))
            .collect::<Vec<_>>();
        let known = self.known_in_trial(inclusions.iter().flat_map(TrialInclusion::vars));
        // Those that depend on no solved variable together are apart in each case: they hold together
        // if each does, and one that holds in no solution of a case is enough for the answer to be no.
        let parts = joined(inclusions.into_iter().map(|asked| {
            let mut solved = known.needed(asked.vars());
            solved.retain(|var| self.trial_stage_of(*var).is_some());
            (solved, vec![asked])
        }));
        let mut answer = Some(true);
        for (_, part) in parts {
            match self.part_holds_in_trial(&known, &part) {
                Some(true) => {}
                Some(false) => return Some(false),
                None => answer = None,
            }
        }
        answer
    }

    fn part_holds_in_trial(
        &mut self,
        known: &Known,
        inclusions: &[TrialInclusion],
    ) -> Option<bool> {
        let vars = inclusions.iter().flat_map(TrialInclusion::vars);
        let cases = self.cases_of(known, vars, false)?;
        let mut always = true;
        for (effect, values) in cases.solve()? {
            let clauses = inclusions
                .iter()
                .map(|asked| cases.clause(asked, effect))
                .collect::<Vec<_>>();
            let holds = |all: &PlaceSet| clauses.iter().all(|clause| clause.holds(*all));
            if !values.iter().any(holds) {
                return Some(false);
            }
            always &= values.iter().all(holds);
        }
        always.then_some(true)
    }

    fn resolve_inclusion(
        &mut self,
        TrialInclusion { lower, upper }: &TrialInclusion,
    ) -> TrialInclusion {
        TrialInclusion {
            lower: self.resolve(lower),
            upper: self.resolve(upper),
        }
    }

    /// What a question about `vars` can depend on.
    ///
    /// What the solver knows is followed from these variables, and those that statements solve them
    /// with. A declared effect leads to nothing more: all that is known holds whatever it is, so what
    /// is only connected through it says nothing of the others.
    fn known_in_trial(&mut self, vars: impl IntoIterator<Item = EffectVar>) -> Known {
        let mut stated = Vec::new();
        for (id, inclusion) in self.trial_inclusions.clone().iter_enumerated() {
            let inclusion = self.resolve_inclusion(inclusion);
            let stages = &self.trial_stages;
            let stage = stages
                .rposition(|stage| stage.start.as_index() <= id.as_index())
                .expect("a trial states it");
            // What names no variable of its stage limits what is given to the stage: that is left to
            // building the proof.
            let mut solves = inclusion.vars();
            solves.retain(|var| self.trial_stage_of(*var) == Some(stage));
            if !solves.is_empty() {
                stated.push(Statement {
                    stage,
                    solves,
                    inclusion,
                });
            }
        }
        // Statements lead to what is given, of which the solver knows facts; it knows none of what a
        // trial solves, so these lead to no other statement.
        let stated = Known::new(Vec::new(), stated);
        let facts = self.facts_around(stated.needed(vars));
        Known::new(facts, stated.stated)
    }

    /// What the solver knows that concerns `vars`, or the variables that it connects to them.
    pub(super) fn facts_around(
        &mut self,
        vars: impl IntoIterator<Item = EffectVar>,
    ) -> Vec<TrialInclusion> {
        let mut choices = Vec::new();
        for EffectInclusion { lower, upper, .. } in self.deferred_inclusions.clone() {
            choices.push(self.resolve_inclusion(&TrialInclusion { lower, upper }));
        }
        let connecting = choices.iter().map(TrialInclusion::vars).collect::<Vec<_>>();
        let mut facts = Vec::new();
        let mut reached = FxHashSet::default();
        let mut todo = Vec::from_iter(vars);
        while let Some(var) = todo.pop() {
            if !reached.insert(var) {
                continue;
            }
            let known = self.facts_of(var);
            todo.extend(known.iter().flat_map(TrialInclusion::vars));
            facts.extend(known);
            todo.extend(self.vars_flowing_into(var));
            let connecting = connecting.iter().filter(|vars| vars.contains(&var));
            todo.extend(connecting.flatten());
        }
        facts.extend(choices);
        facts.retain(|fact| !fact.lower.is_empty());
        facts
    }

    /// What a question about `vars` depends on, see [`Known::needed`]. Given variables that
    /// neither the question nor a statement names are projected out, unless `keeps_given`. `None` if
    /// that is too much to try all cases.
    fn cases_of(
        &mut self,
        known: &Known,
        vars: impl IntoIterator<Item = EffectVar>,
        keeps_given: bool,
    ) -> Option<Cases> {
        let mut named = FxHashSet::from_iter(vars);
        let needed = known.needed(named.iter().copied());
        let is_needed = |vars: &[EffectVar]| vars.iter().any(|var| needed.contains(var));
        let stated = known.stated.iter();
        let stated = stated.filter(|stated| is_needed(&stated.solves));
        let stated = stated.collect::<Vec<_>>();
        named.extend(stated.iter().flat_map(|stated| stated.inclusion.vars()));
        if keeps_given {
            named.extend(&needed);
        }
        if named.len() > MAX_CASE_VARIABLES {
            return None;
        }
        let facts = known.facts.iter().filter(|fact| is_needed(&fact.vars()));
        // To what inference knows, a declared effect is an atom like the primitive ones.
        let hidden = needed.difference(&named).copied();
        let mut hidden = hidden
            .filter(|var| !self.is_rigid(*var))
            .collect::<Vec<_>>();
        hidden.sort();
        let facts = project(facts.cloned().collect(), hidden, MAX_FACTS)?;
        let mut declared = facts
            .iter()
            .flat_map(TrialInclusion::vars)
            .filter(|var| self.is_rigid(*var))
            .collect::<Vec<_>>();
        declared.sort();
        declared.dedup();
        let mut given = Vec::new();
        let mut solved = self
            .trial_stages
            .ids()
            .map(|_| Vec::new())
            .collect::<IdVec<StageId, _>>();
        for var in named {
            match self.trial_stage_of(var) {
                Some(stage) => solved[stage].push((FxHashSet::from_iter([var]), Vec::new())),
                None => given.push((self.is_rigid(var), var)),
            }
        }
        given.sort();
        let inferred = given.iter().filter(|(is_rigid, _)| !is_rigid).count();
        for stated in stated {
            let solves = stated.solves.iter().copied().collect();
            solved[stated.stage].push((solves, vec![stated]));
        }
        let mut vars = given.into_iter().map(|(_, var)| var).collect::<Vec<_>>();
        let given = vars.len();
        let mut parts = Vec::new();
        for groups in solved {
            for (own, stated) in joined(groups) {
                let (limits, stated) = stated.into_iter().partition::<Vec<_>, _>(|s| s.is_limit());
                let inclusions = |stated: Vec<&Statement>| {
                    let inclusions = stated.iter().map(|stated| stated.inclusion.clone());
                    inclusions.collect()
                };
                parts.push(CasePart {
                    count: own.len(),
                    stated: inclusions(stated),
                    limits: inclusions(limits),
                });
                vars.extend(own);
            }
        }
        Some(Cases {
            vars,
            inferred,
            given,
            parts,
            facts,
            declared,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use itertools::Itertools;

    use super::*;
    use crate::Location;

    /// A solver with some variables, given first, whose rows are written as strings: `R` and `W`
    /// are `read` and `write`, and the letters from `a` on the variables.
    struct Rows {
        solver: EffectSolver,
        vars: Vec<EffectVar>,
    }

    impl Rows {
        fn new(given: usize) -> Self {
            let mut solver = EffectSolver::default();
            let vars = (0..given).map(|_| solver.fresh_var()).collect();
            Self { solver, vars }
        }

        fn declare(&mut self) {
            self.vars.push(self.solver.fresh_rigid_var(None));
        }

        /// Start a trial, within the current one if there is one, which solves `count` more variables.
        fn trial(&mut self, count: usize) {
            let first = EffectVar::new(self.solver.var_count());
            self.solver.set_relating(EffectRelating::Trial { first });
            self.vars
                .extend((0..count).map(|_| self.solver.fresh_var()));
        }

        fn row(&self, row: &str) -> EffType {
            let mut effects = EffType::empty();
            for letter in row.chars() {
                effects.insert(match letter {
                    'R' => Effect::Primitive(PrimitiveEffect::Read),
                    'W' => Effect::Primitive(PrimitiveEffect::Write),
                    _ => Effect::Variable(self.vars[letter as usize - 'a' as usize]),
                });
            }
            effects
        }

        fn state(&mut self, inclusions: &[(&str, &str)]) {
            let span = Location::new_synthesized();
            for (lower, upper) in inclusions {
                let (lower, upper) = (self.row(lower), self.row(upper));
                self.solver
                    .add_effect_inclusion(&lower, span, &upper, span)
                    .unwrap();
            }
        }

        fn read(&mut self, row: &str) -> Option<EffType> {
            let row = self.row(row);
            self.solver.read_in_trial(&row)
        }

        fn same(&mut self, pairs: &[(&str, &str)]) -> Option<bool> {
            let both = pairs.iter().flat_map(|(a, b)| [(a, b), (b, a)]);
            let inclusions = both
                .map(|(lower, upper)| TrialInclusion {
                    lower: self.row(lower),
                    upper: self.row(upper),
                })
                .collect::<Vec<_>>();
            self.solver.holds_in_trial(&inclusions)
        }
    }

    #[test]
    fn a_trial_reads_whole_rows_that_it_knows_exactly() {
        // (given, stated, asked, answer)
        let cases = [
            // No row says `a` without `write`.
            (1, vec![("a", "Wb")], "b", None),
            (1, vec![("a", "Wb")], "Wb", Some("Wa")),
            // A choice is open, but not what both give together.
            (0, vec![("R", "ab")], "a", None),
            (0, vec![("R", "ab")], "ab", Some("R")),
            // It depends on `a`.
            (1, vec![("R", "ab")], "b", None),
            // It holds without `b`.
            (1, vec![("a", "ab")], "b", Some("")),
            // The second leaves no reason for `a` to hold `read`, and the last asks nothing of it.
            (
                0,
                vec![("R", "ab"), ("R", "b"), ("R", "cd"), ("c", "ca")],
                "a",
                Some(""),
            ),
            // Each pair holds `read` and lies in the third: all three hold it.
            (
                0,
                vec![
                    ("R", "ab"),
                    ("ab", "c"),
                    ("R", "bc"),
                    ("bc", "a"),
                    ("R", "ca"),
                    ("ca", "b"),
                ],
                "a",
                Some("R"),
            ),
        ];
        for (given, stated, asked, answer) in cases {
            let mut rows = Rows::new(given);
            rows.trial(4);
            rows.state(&stated);
            let answer = answer.map(|row| rows.row(row));
            assert_eq!(rows.read(asked), answer, "{asked} with {stated:?}");
        }
    }

    /// An effect that a signature declares can be any: it is given too.
    #[test]
    fn a_trial_takes_a_declared_effect_as_given() {
        let mut rows = Rows::new(0);
        rows.declare();
        rows.trial(1);
        rows.state(&[("a", "Rb")]);
        assert_eq!(rows.read("b"), None);
        assert_eq!(rows.read("Rb"), Some(rows.row("Ra")));
        // It is not `read`, nor all of `a`, though no row says it.
        for other in ["R", "a"] {
            assert_eq!(rows.same(&[("b", other)]), Some(false));
        }
    }

    /// What is known of the given variables counts, however it is known.
    #[test]
    fn a_trial_uses_all_that_is_known_of_what_is_given() {
        // `a ⊆ (read, b)` and `b ⊆ a`: they can differ by `read`, which nothing else names.
        let mut rows = Rows::new(2);
        rows.state(&[("a", "Rb"), ("b", "a")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("a", "b")]), Some(false));
        rows.state(&[("a", "bc")]);
        assert_eq!(rows.read("c"), None);
        // `a ⊆ b ⊆ c`, where the question does not name `b`.
        let mut rows = Rows::new(3);
        rows.state(&[("a", "b"), ("b", "c")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("ac", "c")]), Some(true));
        // A choice that is still open.
        let mut rows = Rows::new(3);
        rows.state(&[("a", "bc")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("abc", "bc")]), Some(true));
        assert_eq!(rows.same(&[("ab", "b")]), Some(false));
    }

    /// What inference knows holds whatever a declared effect is.
    #[test]
    fn a_trial_uses_what_is_known_around_a_declared_effect() {
        // `a ⊆ c ⊆ b`, where the question does not name `c`.
        let mut rows = Rows::new(2);
        rows.declare();
        rows.state(&[("a", "c"), ("c", "b")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("ab", "b")]), Some(true));
        // `a` is empty or `c`, so what it holds of `write` is not what lets it differ from `b`.
        let mut rows = Rows::new(2);
        rows.declare();
        rows.state(&[("a", "Wb"), ("a", "c")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("ab", "b")]), Some(true));
        // `c` is in `a` or `b`, but `a` is empty or `d`.
        let mut rows = Rows::new(2);
        rows.declare();
        rows.declare();
        rows.state(&[("a", "d"), ("c", "ab")]);
        rows.trial(1);
        assert_eq!(rows.same(&[("bc", "b")]), Some(true));
        // `b` flows into `c` through `a`.
        let mut rows = Rows::new(1);
        rows.declare();
        rows.state(&[("b", "a")]);
        rows.trial(1);
        rows.state(&[("a", "c")]);
        assert_eq!(rows.same(&[("bc", "c")]), Some(true));
    }

    /// A row may name a given variable that neither the question nor the trial does.
    #[test]
    fn a_trial_reads_a_row_of_a_variable_that_nothing_names() {
        let mut rows = Rows::new(2);
        rows.state(&[("b", "a"), ("a", "Rb"), ("b", "W")]);
        rows.trial(1);
        rows.state(&[("a", "Rc")]);
        assert_eq!(rows.read("c"), Some(rows.row("b")));
    }

    #[test]
    fn a_trial_reads_a_part_of_a_declared_effect_that_an_outer_one_made() {
        let mut rows = Rows::new(1);
        rows.declare();
        rows.state(&[("b", "a"), ("a", "Rb")]);
        rows.trial(1);
        rows.state(&[("a", "Rc")]);
        rows.trial(1);
        rows.state(&[("b", "Rd")]);
        assert_eq!(rows.same(&[("d", "c")]), Some(true));
        assert_eq!(rows.read("d"), Some(rows.row("c")));
    }

    /// Parts of a question that depend on no solved variable together do not make it larger.
    #[test]
    fn a_trial_answers_independent_parts_apart() {
        const PARTS: usize = MAX_CASE_VARIABLES;
        let mut rows = Rows::new(PARTS);
        rows.trial(PARTS);
        let name = |index: usize| ((b'a' + index as u8) as char).to_string();
        let pairs = (0..PARTS)
            .map(|part| (name(part), name(PARTS + part)))
            .collect::<Vec<_>>();
        for (given, solved) in &pairs {
            rows.state(&[(given, &format!("R{solved}"))]);
        }
        let read = pairs
            .iter()
            .map(|(_, solved)| (solved.as_str(), "R"))
            .collect::<Vec<_>>();
        assert_eq!(rows.same(&read), Some(false));
        let with_read = pairs
            .iter()
            .map(|(a, b)| (format!("R{a}"), format!("R{b}")))
            .collect::<Vec<_>>();
        let asked = with_read
            .iter()
            .map(|(a, b)| (a.as_str(), b.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(rows.same(&asked), Some(true));
        // One part that is open leaves the answer open.
        rows.vars.push(rows.solver.fresh_var());
        rows.vars.push(rows.solver.fresh_var());
        let (first, second) = (name(2 * PARTS), name(2 * PARTS + 1));
        rows.state(&[("R", &format!("{first}{second}"))]);
        let open = [asked, vec![(first.as_str(), "R")]].concat();
        assert_eq!(rows.same(&open), None);
    }

    #[test]
    fn a_trial_answers_parts_that_share_what_is_given_apart() {
        const PARTS: usize = MAX_CASE_VARIABLES;
        for is_declared in [false, true] {
            let mut rows = Rows::new(if is_declared { 0 } else { 1 });
            if is_declared {
                rows.declare();
            }
            rows.trial(PARTS);
            let solved = (1..=PARTS)
                .map(|part| ((b'a' + part as u8) as char).to_string())
                .collect::<Vec<_>>();
            for solved in &solved {
                rows.state(&[("a", &format!("R{solved}"))]);
            }
            let read = solved
                .iter()
                .map(|solved| (solved.as_str(), "R"))
                .collect::<Vec<_>>();
            assert_eq!(rows.same(&read), Some(false));
            let with_read = solved
                .iter()
                .map(|solved| format!("R{solved}"))
                .collect::<Vec<_>>();
            let asked = with_read
                .iter()
                .map(|row| (row.as_str(), "Ra"))
                .collect::<Vec<_>>();
            assert_eq!(rows.same(&asked), Some(true));
            let all = solved.concat();
            assert_eq!(rows.read(&format!("R{all}")), None, "it is one large row");
        }
    }

    /// Given variables that only pass effects on do not make a question larger.
    #[test]
    fn a_trial_answers_through_long_chains() {
        let mut rows = Rows::new(2);
        let span = Location::new_synthesized();
        let write = rows.row("W");
        let mut last = rows.row("a");
        for _ in 0..4 * MAX_CASE_VARIABLES {
            let next = rows.solver.fresh_var_ty();
            let upper = next.union(&write);
            rows.solver
                .add_effect_inclusion(&last, span, &upper, span)
                .unwrap();
            last = next;
        }
        let upper = rows.row("b");
        rows.solver
            .add_effect_inclusion(&last, span, &upper, span)
            .unwrap();
        rows.trial(1);
        rows.state(&[("a", "bc")]);
        assert_eq!(rows.same(&[("Wab", "Wb")]), Some(true));
        assert_eq!(rows.same(&[("ab", "b")]), Some(false));
        // `c` is `write`, if `a` holds it and `b` does not.
        assert_eq!(rows.read("c"), None);
        assert_eq!(rows.read("Wc"), Some(rows.row("W")));
    }

    /// `(a, b)` holds `read`, so not both are empty, but each can be.
    #[test]
    fn a_trial_compares_pairs_together() {
        let mut rows = Rows::new(0);
        rows.trial(2);
        rows.state(&[("R", "ab")]);
        assert_eq!(rows.same(&[("a", "")]), None);
        assert_eq!(rows.same(&[("a", ""), ("b", "")]), Some(false));
    }

    /// A limit that contradicts a case is left to building the proof: the case still counts.
    #[test]
    fn a_limit_removes_no_case_from_a_trial() {
        let mut rows = Rows::new(0);
        rows.declare();
        rows.trial(1);
        rows.state(&[("a", "b"), ("b", "")]);
        assert_eq!(rows.same(&[("b", "")]), Some(false));
        assert_eq!(rows.read("b"), Some(rows.row("a")));
    }

    /// A limit that some solution keeps counts: without it, an effect would seem to be open.
    #[test]
    fn a_limit_on_what_a_trial_solves_counts_where_it_can_be_kept() {
        let mut rows = Rows::new(0);
        rows.trial(2);
        rows.state(&[("R", "a"), ("a", "R"), ("b", "a"), ("a", "b")]);
        assert_eq!(rows.same(&[("a", "R")]), Some(true));
        rows.trial(1);
        rows.state(&[("b", "c"), ("c", "b")]);
        assert_eq!(rows.same(&[("c", "a")]), Some(true));
        // `a` holds nothing, so `b` holds `read`.
        let mut rows = Rows::new(0);
        rows.trial(2);
        rows.state(&[("R", "ab"), ("a", "")]);
        assert_eq!(rows.read("b"), Some(rows.row("R")));
    }

    /// Whether limits count does not depend on what else is asked, so what is the same as `a` is
    /// the same as each other.
    #[test]
    fn a_limit_that_cannot_be_kept_leaves_the_others() {
        for nested in [true, false] {
            let mut rows = Rows::new(0);
            rows.trial(if nested { 2 } else { 5 });
            rows.state(&[("R", "ab")]);
            if nested {
                rows.trial(3);
            } else {
                let head = FxHashSet::from_iter([rows.vars[0], rows.vars[1]]);
                rows.solver.fix_in_trial(head);
            }
            // If `a` holds `read`, `e` cannot keep its limit, and `c` can.
            rows.state(&[("a", "cd"), ("d", "a"), ("c", "")]);
            rows.state(&[("a", "e"), ("e", "a"), ("e", "")]);
            for pairs in [
                vec![("d", "a")],
                vec![("e", "a")],
                vec![("d", "e")],
                vec![("d", "a"), ("e", "a")],
            ] {
                assert_eq!(rows.same(&pairs), Some(true), "{pairs:?}");
            }
        }
    }

    /// What a trial solves is given to a trial within it, and the head of a candidate to its
    /// prerequisites.
    #[test]
    fn a_trial_solves_in_stages() {
        for nested in [true, false] {
            // `b` is empty of `read`, so `c` holds it.
            let mut rows = Rows::new(0);
            rows.declare();
            rows.trial(if nested { 1 } else { 2 });
            rows.state(&[("a", "Rb")]);
            if nested {
                rows.trial(1);
            } else {
                let head = FxHashSet::from_iter([rows.vars[1]]);
                rows.solver.fix_in_trial(head);
            }
            rows.state(&[("R", "bc"), ("W", "b")]);
            assert_eq!(rows.same(&[("Rc", "c")]), Some(true));
            assert_eq!(rows.read("c"), Some(rows.row("R")));
            assert_eq!(rows.same(&[("Wb", "b")]), Some(false));
        }
    }

    /// Pseudo-random numbers.
    struct Random(u64);

    impl Random {
        fn new(seed: usize) -> Self {
            Self(0x9E37_79B9_7F4A_7C15 ^ (seed as u64 + 1).wrapping_mul(0x1234_5678_9ABC_DEF1))
        }

        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 33) as usize % n
        }

        /// A row of up to two of the variables `vars`, sometimes with a primitive effect.
        fn row(&mut self, vars: &[usize]) -> String {
            let mut row = ["", "", "R", "W"][self.below(4)].to_owned();
            for _ in 0..self.below(3) {
                row.push((b'a' + vars[self.below(vars.len())] as u8) as char);
            }
            row
        }
    }

    fn setting(name: &str, default: usize) -> usize {
        std::env::var(name).map_or(default, |value| value.parse().unwrap())
    }

    /// The sets of effects that the variables hold: `read`, `write` and one that nothing names.
    type Sets = Vec<u8>;

    const SETS: usize = 8;

    fn set_of(row: &str, sets: &[u8]) -> u8 {
        row.chars().fold(0, |set, letter| {
            set | match letter {
                'R' => 1,
                'W' => 2,
                _ => sets[letter as usize - 'a' as usize],
            }
        })
    }

    fn all_hold<S: AsRef<str>>(inclusions: &[(S, S)], sets: &[u8]) -> bool {
        inclusions
            .iter()
            .all(|(lower, upper)| set_of(lower.as_ref(), sets) & !set_of(upper.as_ref(), sets) == 0)
    }

    /// All ways to give `count` more variables a set each.
    fn extensions(sets: &Sets, count: usize) -> Vec<Sets> {
        (0..SETS.pow(count as u32))
            .map(|mut index| {
                let mut extended = sets.clone();
                for _ in 0..count {
                    extended.push((index % SETS) as u8);
                    index /= SETS;
                }
                extended
            })
            .collect()
    }

    /// The values of the given variables, for the effect `letter`, that `stated` allows. Inference
    /// must satisfy it whatever the declared effects are, so to it each is an atom of its own: a
    /// variable holds a declared effect or not, and then all effects that this one turns out to be.
    fn allowed(
        stated: &[(String, String)],
        is_declared: &[bool],
        letter: char,
    ) -> FxHashSet<Vec<bool>> {
        let count = is_declared.len();
        let all = || (0..1usize << count).map(|set| (0..count).map(move |var| set >> var & 1 == 1));
        let index = |letter: char| letter as usize - 'a' as usize;
        // The variables that can hold one atom, which is an effect or a declared one.
        let holding = |atom: char| {
            let holds = |row: &str, holding: &[bool]| {
                let is_held = |letter: char| match letter {
                    'R' | 'W' => letter == atom,
                    _ => holding[index(letter)],
                };
                row.chars().any(is_held)
            };
            let mut found = all().map(Iterator::collect::<Vec<_>>).collect::<Vec<_>>();
            found.retain(|holding| {
                let own = |var: usize| atom.is_lowercase() && index(atom) == var;
                let fits = |var: usize| !is_declared[var] || holding[var] == own(var);
                (0..count).all(fits)
                    && stated
                        .iter()
                        .all(|(lower, upper)| !holds(lower, holding) || holds(upper, holding))
            });
            found
        };
        let mut allowed = FxHashSet::from_iter(holding(letter));
        for var in (0..count).filter(|var| is_declared[*var]) {
            let with = holding((b'a' + var as u8) as char);
            let extended = allowed.iter().flat_map(|values| {
                let both = |with: &Vec<bool>| {
                    let pairs = values.iter().zip(with);
                    pairs.map(|(a, b)| *a || *b).collect::<Vec<_>>()
                };
                let extended = with.iter().map(both).collect::<Vec<_>>();
                // It has the effect or not, if inference can satisfy what is stated at all.
                let without = (!with.is_empty()).then(|| values.clone());
                extended.into_iter().chain(without)
            });
            allowed = extended.collect();
        }
        allowed
    }

    /// What the solver tells a trial is what was stated of the given variables, no more and no less.
    #[test]
    fn a_trial_knows_all_that_was_stated_of_what_is_given() {
        const GIVEN: usize = 4;
        let mut random = Random::new(setting("SEED", 1));
        let mut checked = 0;
        for _ in 0..setting("COUNT", 1_000) {
            let stated = (0..1 + random.below(6))
                .map(|_| (random.row(&[0, 1, 2, 3]), random.row(&[0, 1, 2, 3])))
                .collect::<Vec<_>>();
            // Some are declared, and the question names some.
            let inferred = random.below(GIVEN + 1);
            let mut rows = Rows::new(inferred);
            (inferred..GIVEN).for_each(|_| rows.declare());
            let asked = 1 + random.below((1 << GIVEN) - 1);
            let span = Location::new_synthesized();
            let is_consistent = stated.iter().all(|(lower, upper)| {
                let (lower, upper) = (rows.row(lower), rows.row(upper));
                let settles = random.below(4) == 0;
                let added = rows.solver.add_effect_inclusion(&lower, span, &upper, span);
                added.is_ok() && (!settles || rows.solver.settle_disjunctions().is_ok())
            });
            if !is_consistent {
                continue;
            }
            rows.trial(0);
            let all = ["a", "b", "c", "d"].map(|var| rows.row(var));
            // The variables that are gone are equal to the rows that they resolve to.
            let resolved = all.map(|row| rows.solver.resolve(&row));
            let shown = (0..GIVEN)
                .filter(|var| asked >> var & 1 == 1)
                .collect::<Vec<_>>();
            let vars = shown.iter().flat_map(|var| resolved[*var].inner_vars());
            let facts = rows.solver.known_in_trial(vars.clone());
            let Some(cases) = rows.solver.cases_of(&facts, vars, false) else {
                unreachable!("it is small");
            };
            let known = cases.solve();
            let is_declared = [0, 1, 2, 3].map(|var| var >= inferred);
            let expected = ['R', 'W', '?'].map(|effect| allowed(&stated, &is_declared, effect));
            if expected.iter().any(FxHashSet::is_empty) {
                // Inference reports that they contradict one another, or will.
                continue;
            }
            let known = known.expect("what is known has a solution");
            let looked = [
                Some(PrimitiveEffect::Read),
                Some(PrimitiveEffect::Write),
                None,
            ];
            for (expected, looked) in expected.iter().zip(looked) {
                let shown_of = |values: &Vec<bool>| {
                    let values = shown.iter().map(|var| values[*var]);
                    values.collect::<Vec<_>>()
                };
                let expected = expected.iter().map(shown_of).collect::<FxHashSet<_>>();
                let known = known.iter().filter(|(effect, _)| *effect == looked);
                let known = known.map(|(_, values)| {
                    let [all] = values[..] else {
                        unreachable!("nothing is solved");
                    };
                    let places = shown
                        .iter()
                        .map(|var| cases.places(&resolved[*var], looked));
                    places.map(|places| places.meets(all)).collect::<Vec<_>>()
                });
                assert_eq!(known.collect::<FxHashSet<_>>(), expected, "{stated:?}");
            }
            checked += 1;
        }
        println!("CHECKED {checked}");
    }

    #[test]
    fn equal_rows_have_one_full_form() {
        const VARS: usize = 4;
        let mut random = Random::new(setting("SEED", 1));
        let (mut same, mut differ) = (0, 0);
        for _ in 0..setting("COUNT", 1_000) {
            let stated = (0..1 + random.below(6))
                .map(|_| (random.row(&[0, 1, 2, 3]), random.row(&[0, 1, 2, 3])))
                .collect::<Vec<_>>();
            let inferred = random.below(VARS + 1);
            let mut rows = Rows::new(inferred);
            (inferred..VARS).for_each(|_| rows.declare());
            let span = Location::new_synthesized();
            let is_consistent = stated.iter().all(|(lower, upper)| {
                let (lower, upper) = (rows.row(lower), rows.row(upper));
                let settles = random.below(4) == 0;
                let added = rows.solver.add_effect_inclusion(&lower, span, &upper, span);
                added.is_ok() && (!settles || rows.solver.settle_disjunctions().is_ok())
            });
            let is_declared = [0, 1, 2, 3].map(|var| var >= inferred);
            let allowed = ['R', 'W', '?'].map(|effect| allowed(&stated, &is_declared, effect));
            if !is_consistent || allowed.iter().any(FxHashSet::is_empty) {
                continue;
            }
            for _ in 0..8 {
                let [a, b] = [(); 2].map(|()| random.row(&[0, 1, 2, 3]));
                let is_same = ['R', 'W', '?']
                    .iter()
                    .zip(&allowed)
                    .all(|(effect, allowed)| {
                        let holds = |row: &str, values: &Vec<bool>| {
                            row.chars().any(|letter| match letter {
                                'R' | 'W' => letter == *effect,
                                var => values[var as usize - 'a' as usize],
                            })
                        };
                        let mut allowed = allowed.iter();
                        allowed.all(|values| holds(&a, values) == holds(&b, values))
                    });
                let full = [&a, &b].map(|row| {
                    let row = rows.row(row);
                    rows.solver.read_fully(&row)
                });
                assert_eq!(
                    full[0] == full[1],
                    is_same,
                    "{stated:?} {inferred} {a} {b} {full:?}"
                );
                let short = rows.solver.read_shortly(&full[0]);
                assert_eq!(rows.solver.read_fully(&short), full[0]);
                let of_short = short.inner_vars().into_iter();
                for rest in of_short.map(|var| short.difference(&EffType::single_variable(var))) {
                    assert_ne!(rows.solver.read_fully(&rest), full[0], "{short:?}");
                }
                let count = if is_same { &mut same } else { &mut differ };
                *count += 1;
            }
        }
        println!("CHECKED {same} {differ}");
    }

    /// Projecting facts keeps the values that some values of the hidden variables extend.
    #[test]
    fn projected_facts_allow_what_the_facts_do() {
        let mut random = Random::new(setting("SEED", 1));
        let rows = Rows::new(4);
        for _ in 0..setting("COUNT", 100) {
            let stated = (0..1 + random.below(7))
                .map(|_| (random.row(&[0, 1, 2, 3]), random.row(&[0, 1, 2, 3])))
                .collect::<Vec<_>>();
            let facts = stated.iter().map(|(lower, upper)| TrialInclusion {
                lower: rows.row(lower),
                upper: rows.row(upper),
            });
            let hidden = [rows.vars[2], rows.vars[3]];
            let projected = project(facts.collect(), hidden, 1_000).unwrap();
            for shown in extensions(&Vec::new(), 2) {
                let mut extended = extensions(&shown, 2).into_iter();
                let is_allowed = extended.any(|sets| all_hold(&stated, &sets));
                let set_of = |row: &EffType| {
                    row.iter().fold(0, |set, atom| {
                        set | match atom {
                            Effect::Primitive(PrimitiveEffect::Read) => 1,
                            Effect::Primitive(PrimitiveEffect::Write) => 2,
                            Effect::Primitive(_) => unreachable!("nothing names it"),
                            Effect::Variable(var) => {
                                let at = rows.vars.iter().position(|other| *other == var);
                                shown[at.unwrap()]
                            }
                        }
                    })
                };
                let mut projected = projected.iter();
                let holds = projected.all(|fact| set_of(&fact.lower) & !set_of(&fact.upper) == 0);
                assert_eq!(holds, is_allowed, "{shown:?} of {stated:?}");
            }
        }
    }

    /// As [`a_trial_answers_as_an_exhaustive_search_of_whole_sets`], with several variables in each
    /// stage and without facts: all answers are about one list of solutions, whatever is asked.
    #[test]
    fn all_questions_to_a_trial_are_about_the_same_solutions() {
        // `a` is given, `b` and `c` are solved by the first stage, and `d`, `e` and `f` by the second.
        let stages = [1..3, 3..6];
        let mut random = Random::new(setting("SEED", 1));
        let mut tally = BTreeMap::<Option<bool>, usize>::new();
        for _ in 0..setting("COUNT", 300) {
            let is_nested = random.below(2) == 0;
            let mut rows = Rows::new(1);
            rows.trial(if is_nested { 2 } else { 5 });
            let outer = (0..1 + random.below(3))
                .map(|_| (random.row(&[0, 1, 2]), random.row(&[1, 2, 2])))
                .collect::<Vec<_>>();
            let inner = (0..2 + random.below(6))
                .map(|_| (random.row(&[0, 1, 2, 3, 4, 5]), random.row(&[1, 3, 4, 5])))
                .collect::<Vec<_>>();
            let state = |rows: &mut Rows, stated: &[(String, String)]| {
                let stated = stated.iter().map(|(a, b)| (a.as_str(), b.as_str()));
                rows.state(&stated.collect::<Vec<_>>());
            };
            state(&mut rows, &outer);
            if is_nested {
                rows.trial(3);
            } else {
                let head = FxHashSet::from_iter([rows.vars[1], rows.vars[2]]);
                rows.solver.fix_in_trial(head);
            }
            state(&mut rows, &inner);

            // `?` is an effect that nothing names.
            let holds = |row: &str, effect: char, values: u32| {
                row.chars().any(|letter| {
                    letter == effect
                        || letter.is_ascii_lowercase()
                            && values >> (letter as u32 - 'a' as u32) & 1 == 1
                })
            };
            // The minimal solutions for `effect` if `a` is as in `case`, as bits.
            let solve = |case: u32, effect: char| {
                let holds = |row: &str, values| holds(row, effect, values);
                let mut solutions = vec![case];
                for (own, stated) in stages.iter().cloned().zip([&outer, &inner]) {
                    let names = |row: &str| {
                        let bits = row
                            .chars()
                            .filter(char::is_ascii_lowercase)
                            .map(|letter| letter as usize - 'a' as usize);
                        bits.filter(|at| own.contains(at))
                            .fold(0, |all, at| all | 1u32 << at)
                    };
                    // Each variable with those that statements connect it to.
                    let mut parts = own.clone().map(|at| 1u32 << at).collect::<Vec<_>>();
                    for (lower, upper) in stated {
                        let named = names(lower) | names(upper);
                        let (connected, apart) =
                            parts.into_iter().partition::<Vec<_>, _>(|p| p & named != 0);
                        parts = apart;
                        let connected = connected.into_iter().reduce(|a, b| a | b);
                        parts.extend(connected);
                    }
                    for part in parts {
                        let of_part = stated
                            .iter()
                            .filter(|(lower, upper)| (names(lower) | names(upper)) & part != 0);
                        let (raising, limits) =
                            of_part.partition::<Vec<_>, _>(|(_, upper)| names(upper) != 0);
                        let values_of = |before: u32| {
                            let all = (0..1u32 << 6)
                                .filter(|values| values & !part == 0)
                                .map(|values| before | values);
                            let keep = |kept: &[&(String, String)], values: u32| {
                                let mut kept = kept.iter();
                                kept.all(|(l, u)| !holds(l, values) || holds(u, values))
                            };
                            let all = all
                                .filter(|values| keep(&raising, *values))
                                .collect::<Vec<_>>();
                            let within = all
                                .iter()
                                .copied()
                                .filter(|values| keep(&limits, *values))
                                .collect::<Vec<_>>();
                            let found = if within.is_empty() { all } else { within };
                            let is_minimal = |values: &u32| {
                                let mut others = found.iter();
                                !others.any(|other| other != values && other & values == *other)
                            };
                            found.iter().copied().filter(is_minimal).collect::<Vec<_>>()
                        };
                        solutions = solutions.into_iter().flat_map(values_of).collect();
                    }
                }
                solutions
            };
            for _ in 0..6 {
                let pairs = (0..1 + random.below(3))
                    .map(|_| (random.row(&[1, 2, 3, 4, 5]), random.row(&[3, 4, 5])))
                    .collect::<Vec<_>>();
                let (mut always, mut never) = (true, false);
                for (case, effect) in [0, 1].into_iter().cartesian_product(['R', 'W', '?']) {
                    let found = solve(case, effect);
                    let same = |values: &u32| {
                        let mut pairs = pairs.iter();
                        pairs.all(|(a, b)| holds(a, effect, *values) == holds(b, effect, *values))
                    };
                    always &= found.iter().all(same);
                    never |= !found.iter().any(same);
                }
                let expected = match (always, never) {
                    (true, _) => Some(true),
                    (_, true) => Some(false),
                    _ => None,
                };
                let asked = pairs.iter().map(|(a, b)| (a.as_str(), b.as_str()));
                let same = rows.same(&asked.collect::<Vec<_>>());
                *tally.entry(same).or_default() += 1;
                assert_eq!(
                    same, expected,
                    "{pairs:?}: {outer:?} | {inner:?} nested {is_nested}"
                );
            }
        }
        println!("TALLY {tally:?}");
    }

    /// The answers of a trial agree with a search that knows nothing of how they are found: it
    /// tries whole sets of effects for all variables, one stage after the other.
    #[test]
    fn a_trial_answers_as_an_exhaustive_search_of_whole_sets() {
        let mut random = Random::new(setting("SEED", 1));
        let mut tally = BTreeMap::<&str, usize>::new();
        for _ in 0..setting("COUNT", 60) {
            // `a`, `b` and `c` are given, `d` is solved by an outer trial and `e` by one within it, or
            // each by a stage of one trial. `b` may be declared. Only what is known names `c`.
            let is_declared = random.below(4) == 0;
            let is_nested = random.below(2) == 0;
            let facts = (0..random.below(5))
                .map(|_| (random.row(&[0, 1, 2]), random.row(&[0, 1, 2])))
                .collect::<Vec<_>>();
            let outer = (0..random.below(4))
                .map(|_| (random.row(&[0, 1, 3]), random.row(&[0, 1, 3, 3])))
                .collect::<Vec<_>>();
            let inner = (0..random.below(4))
                .map(|_| (random.row(&[0, 1, 3, 4]), random.row(&[0, 3, 4, 4])))
                .collect::<Vec<_>>();
            let span = Location::new_synthesized();
            let mut rows = Rows::new(if is_declared { 1 } else { 2 });
            if is_declared {
                rows.declare();
            }
            rows.vars.push(rows.solver.fresh_var());
            let state = |rows: &mut Rows, stated: &[(String, String)]| {
                stated.iter().all(|(lower, upper)| {
                    let (lower, upper) = (rows.row(lower), rows.row(upper));
                    let stated = rows.solver.add_effect_inclusion(&lower, span, &upper, span);
                    stated.is_ok()
                })
            };
            if !state(&mut rows, &facts) {
                continue;
            }
            if is_nested {
                rows.trial(1);
                assert!(state(&mut rows, &outer));
                rows.trial(1);
            } else {
                rows.trial(2);
                assert!(state(&mut rows, &outer));
                rows.solver
                    .fix_in_trial(FxHashSet::from_iter([rows.vars[3]]));
            }
            assert!(state(&mut rows, &inner));

            // What has the variable of its stage only on its left is a limit: for each effect, it
            // counts if there is a value within all of them.
            let of_stage = |stated: &[(String, String)], own: char| {
                let named =
                    |(lower, upper): &&(String, String)| lower.contains(own) || upper.contains(own);
                let stated = stated.iter().filter(named).cloned();
                stated.partition::<Vec<_>, _>(|(_, upper)| upper.contains(own))
            };
            let stages = [of_stage(&outer, 'd'), of_stage(&inner, 'e')];
            let known =
                ['R', 'W', '?'].map(|effect| allowed(&facts, &[false, is_declared, false], effect));
            let mut cases = extensions(&Vec::new(), 3);
            cases.retain(|sets| {
                known.iter().enumerate().all(|(bit, known)| {
                    let values = sets.iter().map(|set| set >> bit & 1 == 1);
                    known.contains(&values.collect::<Vec<_>>())
                })
            });
            if cases.is_empty() {
                // Inference will report that the facts contradict one another.
                continue;
            }
            let minimal = {
                let solve = |case: &Sets| {
                    let mut solutions = vec![case.clone()];
                    for (stated, limits) in &stages {
                        let extended = solutions.iter().flat_map(|sets| {
                            let mut own = extensions(sets, 1);
                            own.retain(|sets| all_hold(stated, sets));
                            let beyond = |sets: &Sets| {
                                limits.iter().fold(0, |beyond, (lower, upper)| {
                                    beyond | set_of(lower, sets) & !set_of(upper, sets)
                                })
                            };
                            // The effects for which every value is beyond a limit.
                            let unlimited = own.iter().map(beyond).fold(!0, |all, one| all & one);
                            own.retain(|sets| beyond(sets) & !unlimited == 0);
                            let last = |sets: &Sets| *sets.last().unwrap();
                            let all = own.iter().map(last).collect::<Vec<_>>();
                            own.retain(|sets| {
                                let mut smaller = all.iter();
                                !smaller.any(|other| {
                                    *other != last(sets) && other & last(sets) == *other
                                })
                            });
                            own
                        });
                        solutions = extended.collect();
                    }
                    solutions
                };
                cases.iter().map(solve).collect::<Vec<_>>()
            };
            let describe = || {
                format!(
                    "{facts:?} | {outer:?} | {inner:?} declared {is_declared} nested {is_nested}"
                )
            };

            for asked in ["d", "e", "de", "Re", "Wd", "ae", "bde"] {
                // Within the inner trial, a row may name what the outer one solves.
                let names = if is_nested { "RWabcd" } else { "RWabc" };
                let rows_within = (0..1usize << names.len()).map(|chosen| {
                    let letters = names
                        .chars()
                        .enumerate()
                        .filter(|(at, _)| chosen >> at & 1 == 1);
                    letters.map(|(_, letter)| letter).collect::<String>()
                });
                let is_same = |row: &str| {
                    let mut sets = minimal.iter().flatten();
                    sets.all(|sets| set_of(row, sets) == set_of(asked, sets))
                };
                let has_row = { rows_within }.any(|row| is_same(&row));
                let read = rows.read(asked);
                let kind = match &read {
                    Some(read) => {
                        let letter = |atom: Effect| match atom {
                            Effect::Primitive(PrimitiveEffect::Read) => 'R',
                            Effect::Primitive(PrimitiveEffect::Write) => 'W',
                            Effect::Primitive(_) => unreachable!("nothing names it"),
                            Effect::Variable(var) => {
                                let at = rows.vars.iter().position(|other| *other == var);
                                (b'a' + at.unwrap() as u8) as char
                            }
                        };
                        let read = read.iter().map(letter).collect::<String>();
                        assert!(is_same(&read), "{asked} is not {read}: {}", describe());
                        "read"
                    }
                    None => {
                        assert!(!has_row, "{asked} is a row: {}", describe());
                        "no row"
                    }
                };
                *tally.entry(kind).or_default() += 1;
            }
            for _ in 0..8 {
                let pairs = (0..1 + random.below(2))
                    .map(|_| (random.row(&[0, 1, 3, 4]), random.row(&[3, 4, 4])))
                    .collect::<Vec<_>>();
                let is_same = |sets: &Sets| {
                    let mut pairs = pairs.iter();
                    pairs.all(|(a, b)| set_of(a, sets) == set_of(b, sets))
                };
                let expected = if minimal.iter().flatten().all(is_same) {
                    Some(true)
                } else if minimal.iter().any(|case| !case.iter().any(is_same)) {
                    Some(false)
                } else {
                    None
                };
                let asked = pairs.iter().map(|(a, b)| (a.as_str(), b.as_str()));
                let same = rows.same(&asked.collect::<Vec<_>>());
                assert_eq!(same, expected, "{pairs:?}: {}", describe());
                let kind = match same {
                    Some(true) => "same",
                    Some(false) => "different",
                    None => "cannot tell",
                };
                *tally.entry(kind).or_default() += 1;
            }
        }
        println!("TALLY {tally:?}");
    }
}
