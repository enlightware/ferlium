// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Inclusions into rows with several solvable variables.
//!
//! In `read ⊆ (a, b)`, either variable could take `read`, so no solution is the least one. Such
//! an inclusion is a disjunction, which the solver defers. It is broken down into needs, for one
//! effect at a time: an effect of its left side, and the variables on its right that could still
//! take it. A variable can take an effect if its ceiling allows it, where ceilings are derived
//! through all inclusions, the deferred ones included: they are the greatest solution. Each
//! effect then has a variable that can take it, unless the constraints have no solution at all.
//!
//! What to do with a need depends on its number of destinations:
//! - One: every solution gives it the effect, so this is a fact. Facts are added at any time, see
//!   [`EffectSolver::settle_disjunctions`].
//! - Several: giving it to all of them is sound, and a choice. Choices are made when effects are
//!   published or minimized, see [`EffectSolver::materialize_disjunctions`]. A constraint added
//!   after that can contradict one.
//!
//! Both only add what the greatest solution contains, so neither makes a system fail that has a
//! solution then. Both are computed from a state for all needs before any is met, so the result
//! does not depend on the order of the inclusions. A choice can still give a variable two
//! declared effects, a row that no signature can express.

use super::effect_solver::{
    BoundSource, Ceiling, EffectInclusion, EffectSolver, RowBound, narrow_ceilings,
};
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::InternalCompilationError,
    types::effects::{EffType, Effect, EffectVar},
};

/// An inclusion over atoms and solvable variables, as the solver knows its rows now.
pub(super) struct SplitInclusion {
    pub(super) lower_atoms: EffType,
    /// The variables of the lower row that are not in the upper one.
    pub(super) lower_vars: Vec<EffectVar>,
    pub(super) upper_atoms: EffType,
    /// The variables of the upper row. The inclusion is a disjunction if there are several.
    pub(super) upper_vars: Vec<EffectVar>,
}

impl SplitInclusion {
    /// The atoms of the lower row that the upper one does not state.
    pub(super) fn unstated_atoms(&self) -> EffType {
        self.lower_atoms.difference(&self.upper_atoms)
    }
}

/// What a need is about: one effect, as each effect is solved on its own.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    /// An atom that the system names.
    Atom(Effect),
    /// Any effect that it does not name: all of them behave alike.
    Other,
}

impl Part {
    /// Whether an inclusion masked by `mask` carries this part.
    fn passes(self, mask: &EffType) -> bool {
        match self {
            Self::Atom(atom) => !mask.contains(atom),
            Self::Other => true,
        }
    }
}

/// A part of the left side of a disjunction that its right side does not hold yet.
struct Need {
    /// The variable that may come to hold the part, or `None` if the left side holds it.
    from: Option<EffectVar>,
    part: Part,
    /// The variables that could take the part. None of them flows into another one, which would
    /// receive the part with it. If there is only one, every solution gives it the part.
    destinations: Vec<EffectVar>,
    source: BoundSource,
}

impl Need {
    fn is_fact(&self) -> bool {
        self.destinations.len() == 1
    }
}

/// The variables that the disjunctions name, and those that they flow into.
#[derive(Default)]
struct Flows {
    /// The masked inclusions that leave each variable.
    successors: FxHashMap<EffectVar, Vec<(EffectVar, EffType)>>,
    /// The greatest solution of the variables that have one.
    ceilings: FxHashMap<EffectVar, EffType>,
    /// The atoms that the inclusions name, and the bounds of all variables related to theirs.
    named: EffType,
}

impl Flows {
    fn can_take(&self, var: EffectVar, part: Part) -> bool {
        match (self.ceilings.get(&var), part) {
            (None, _) => true,
            (Some(ceiling), Part::Atom(atom)) => ceiling.contains(atom),
            (Some(_), Part::Other) => false,
        }
    }

    /// Whether what `from` holds of `part` flows into `to`.
    fn reaches(&self, from: EffectVar, part: Part, to: EffectVar) -> bool {
        let mut reached = vec![from];
        let mut index = 0;
        while let Some(var) = reached.get(index) {
            if *var == to {
                return true;
            }
            for (target, mask) in self.successors.get(var).into_iter().flatten() {
                if part.passes(mask) && !reached.contains(target) {
                    reached.push(*target);
                }
            }
            index += 1;
        }
        false
    }

    /// The variables of `upper_vars` that could take `part`, without those that flow into
    /// another one. Of variables that flow into one another, the first stands for all.
    fn destinations(&self, upper_vars: &[EffectVar], part: Part) -> Vec<EffectVar> {
        let able = upper_vars
            .iter()
            .copied()
            .filter(|var| self.can_take(*var, part))
            .collect::<Vec<_>>();
        let is_covered = |index: usize| {
            able.iter().enumerate().any(|(other, target)| {
                other != index
                    && self.reaches(able[index], part, *target)
                    && (other < index || !self.reaches(*target, part, able[index]))
            })
        };
        (0..able.len())
            .filter(|index| !is_covered(*index))
            .map(|index| able[index])
            .collect()
    }

    /// The needs to meet: meeting one also meets those that it implies.
    fn without_implied<'n>(&self, needs: &'n [Need]) -> Vec<&'n Need> {
        let is_implied = |need: &Need| {
            let mut others = needs.iter();
            others.any(|other| self.implies(other, need) && !self.implies(need, other))
        };
        needs.iter().filter(|need| !is_implied(need)).collect()
    }

    /// Whether `other` is met wherever `need` is.
    fn implies(&self, need: &Need, other: &Need) -> bool {
        let part = need.part;
        let holds_whenever_other_does = match (need.from, other.from) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(var), Some(other)) => self.reaches(other, part, var),
        };
        part == other.part
            && holds_whenever_other_does
            && need.destinations.iter().all(|var| {
                let mut others = other.destinations.iter();
                others.any(|other| self.reaches(*var, part, *other))
            })
    }
}

impl EffectSolver {
    /// Satisfy the deferred inclusions: add what follows from everything known, then give each
    /// part that has several destinations to all of them, as nothing says which one takes it.
    pub(super) fn materialize_disjunctions(&mut self) -> Result<(), InternalCompilationError> {
        loop {
            let (flows, needs) = self.settle_and_read_needs()?;
            if needs.is_empty() {
                return Ok(());
            }
            self.meet(&flows.without_implied(&needs), &flows)?;
        }
    }

    /// Add the facts that follow from the deferred inclusions, and drop those that hold.
    pub(in crate::types::type_inference) fn settle_disjunctions(
        &mut self,
    ) -> Result<(), InternalCompilationError> {
        self.settle_and_read_needs().map(|_| ())
    }

    /// The variables of a trial that a choice could give more, once the facts are added. A fact
    /// can contradict what the trial read. None is added then, and every variable that could take
    /// something is open, also where only a fact would exclude it.
    pub(super) fn open_destinations(&mut self) -> Vec<EffectVar> {
        let snapshot = self.snapshot();
        let settled = self.settle_and_read_needs();
        if let Ok((flows, needs)) = settled {
            self.commit(snapshot);
            let open = flows.without_implied(&needs).into_iter();
            return open
                .flat_map(|need| need.destinations.iter().copied())
                .collect();
        }
        self.rollback_to(snapshot);
        let undecided = self.deferred_inclusions.clone().into_iter();
        undecided
            .flat_map(|inclusion| self.split_inclusion(&inclusion).upper_vars)
            .collect()
    }

    /// Settle the deferred inclusions, and return the needs that remain, which all leave a
    /// choice.
    fn settle_and_read_needs(&mut self) -> Result<(Flows, Vec<Need>), InternalCompilationError> {
        loop {
            if self.deferred_inclusions.is_empty() {
                return Ok(Default::default());
            }
            let (flows, needs) = self.read_needs()?;
            let facts = needs.iter().filter(|need| need.is_fact());
            let facts = facts.collect::<Vec<_>>();
            if facts.is_empty() {
                return Ok((flows, needs));
            }
            self.meet(&facts, &flows)?;
        }
    }

    /// Make the destinations of `needs` take their parts.
    ///
    /// A variable gives them through one masked inclusion per destination. The one of an
    /// unbounded variable carries [`Part::Other`] whatever its mask is, so a bounded destination
    /// is left out: an unbounded one, which there always is, takes the part instead. If the need
    /// is a fact, its destination is unbounded, and other effects flow there too: each variable
    /// that could take them could take this part.
    fn meet(&mut self, needs: &[&Need], flows: &Flows) -> Result<(), InternalCompilationError> {
        // What each variable gives to each destination, in the order of the needs.
        let mut given: Vec<(EffectVar, EffectVar, EffType, &BoundSource)> = Vec::new();
        for need in needs {
            for to in &need.destinations {
                let Some(from) = need.from else {
                    let Part::Atom(atom) = need.part else {
                        unreachable!("only a variable holds effects without a name");
                    };
                    let origin = &need.source.origin;
                    self.add_lower(*to, &EffType::single(atom), &need.source, origin)?;
                    continue;
                };
                if !flows.ceilings.contains_key(&from) && flows.ceilings.contains_key(to) {
                    continue;
                }
                let atoms = match need.part {
                    Part::Atom(atom) => EffType::single(atom),
                    Part::Other => EffType::empty(),
                };
                let mut known = given.iter_mut();
                match known.find(|(source, target, ..)| *source == from && target == to) {
                    Some((_, _, given, _)) => given.extend(&atoms),
                    None => given.push((from, *to, atoms, &need.source)),
                }
            }
        }
        for (from, to, atoms, source) in given {
            let mask = flows.named.difference(&atoms);
            self.add_edge(from, to, &mask, &source.origin)?;
        }
        Ok(())
    }

    /// What the deferred inclusions need, from the current state. Those that need nothing are
    /// dropped, as they hold from now on.
    fn read_needs(&mut self) -> Result<(Flows, Vec<Need>), InternalCompilationError> {
        let mut inclusions = Vec::new();
        let mut kept = Vec::new();
        for inclusion in self.deferred_inclusions.clone() {
            let split = self.split_inclusion(&inclusion);
            // With only atoms on its right, an inclusion bounds from above, which a trial leaves
            // out. So it does if the variables were made before it, or were read.
            if self.in_trial() && split.upper_vars.is_empty() {
                kept.push(inclusion);
            } else {
                inclusions.push((inclusion, split));
            }
        }
        let flows = self.read_flows(&inclusions);
        let mut needs = Vec::new();
        for (inclusion, split) in inclusions {
            // A ceiling may follow from this inclusion only: it stays when the inclusion goes.
            for var in &split.lower_vars {
                let Some(row) = flows.ceilings.get(var) else {
                    continue;
                };
                let known = self.class(*var).ceiling;
                if known.is_some_and(|ceiling| ceiling.row == *row) {
                    continue;
                }
                let ceiling = Ceiling {
                    row: row.clone(),
                    source: BoundSource {
                        span: inclusion.upper_span,
                        origin: inclusion.origin.clone(),
                    },
                };
                self.add_ceiling(*var, ceiling, &inclusion.origin)?;
            }
            let count = needs.len();
            self.read_needs_of(&inclusion, &split, &flows, &mut needs)?;
            if needs.len() > count {
                kept.push(inclusion);
            }
        }
        self.deferred_inclusions = kept;
        Ok((flows, needs))
    }

    fn read_needs_of(
        &mut self,
        inclusion: &EffectInclusion,
        split: &SplitInclusion,
        flows: &Flows,
        needs: &mut Vec<Need>,
    ) -> Result<(), InternalCompilationError> {
        let mut held = split.upper_atoms.clone();
        for var in &split.upper_vars {
            held.extend(&self.class(*var).lower);
        }
        // What the left side holds.
        let source = BoundSource {
            span: inclusion.lower_span,
            origin: inclusion.origin.clone(),
        };
        let mut present = Vec::new();
        for atom in split.lower_atoms.iter() {
            present.push((atom, source.clone()));
        }
        for var in &split.lower_vars {
            let class = self.class(*var);
            for atom in class.lower.iter() {
                present.push((atom, class.lower_source(atom)));
            }
        }
        for (atom, source) in present {
            if held.contains(atom) {
                continue;
            }
            held.insert(atom);
            let part = Part::Atom(atom);
            let destinations = flows.destinations(&split.upper_vars, part);
            if destinations.is_empty() {
                let mut upper = split.upper_atoms.clone();
                for var in &split.upper_vars {
                    upper.extend(&flows.ceilings[var]);
                }
                return Err(self.invalid_effect_inclusion(
                    EffType::single(atom),
                    source.span,
                    upper,
                    inclusion.upper_span,
                    inclusion.origin.clone(),
                ));
            }
            needs.push(Need {
                from: None,
                part,
                destinations,
                source,
            });
        }
        // What its variables may come to hold.
        for var in &split.lower_vars {
            let atoms = flows.ceilings.get(var).unwrap_or(&flows.named);
            let mut parts = atoms
                .difference(&held)
                .iter()
                .map(Part::Atom)
                .collect::<Vec<_>>();
            parts.push(Part::Other);
            for part in parts {
                let mut upper_vars = split.upper_vars.iter();
                if !flows.can_take(*var, part)
                    || upper_vars.any(|upper| flows.reaches(*var, part, *upper))
                {
                    continue;
                }
                needs.push(Need {
                    from: Some(*var),
                    part,
                    destinations: flows.destinations(&split.upper_vars, part),
                    source: source.clone(),
                });
            }
        }
        Ok(())
    }

    /// Read what `inclusions` name and flow into, with the greatest solution of all inclusions.
    fn read_flows(&mut self, inclusions: &[(EffectInclusion, SplitInclusion)]) -> Flows {
        let mut bounds = Vec::new();
        let mut reached = Vec::new();
        let mut named = EffType::empty();
        for (_, split) in inclusions {
            named.extend(&split.lower_atoms);
            named.extend(&split.upper_atoms);
            reached.extend(split.lower_vars.iter().chain(&split.upper_vars).copied());
            for var in &split.lower_vars {
                bounds.push(RowBound {
                    var: *var,
                    atoms: split.upper_atoms.clone(),
                    targets: split.upper_vars.clone(),
                });
            }
        }
        let mut flows = Flows::default();
        while let Some(var) = reached.pop() {
            if flows.successors.contains_key(&var) {
                continue;
            }
            let class = self.class(var);
            if let Some(ceiling) = class.ceiling {
                flows.ceilings.insert(var, ceiling.row);
            }
            let mut successors = Vec::new();
            for (target, mask) in class.successors {
                let target = self.table.find(target);
                let target_class = self.class(target);
                // What flows into a variable that a trial read is left out, as it is a row then.
                let is_read = self.in_trial() && Self::is_row(&target_class);
                if !target_class.rigid && target_class.alias.is_none() && !is_read {
                    bounds.push(RowBound {
                        var,
                        atoms: mask.clone(),
                        targets: vec![target],
                    });
                    successors.push((target, mask));
                    reached.push(target);
                }
            }
            flows.successors.insert(var, successors);
        }

        // What flows into these variables can name more atoms, as can what limits that in turn.
        let mut related = flows.successors.keys().copied().collect::<Vec<_>>();
        let mut seen = FxHashSet::default();
        while let Some(var) = related.pop() {
            if !seen.insert(var) {
                continue;
            }
            let class = self.class(var);
            named.extend(&class.lower);
            if let Some(ceiling) = class.ceiling {
                named.extend(&ceiling.row);
            }
            for (other, mask) in class.predecessors.into_iter().chain(class.successors) {
                named.extend(&mask);
                related.push(self.table.find(other));
            }
        }
        flows.named = named;

        narrow_ceilings(&mut flows.ceilings, &bounds);
        flows
    }
}

#[cfg(test)]
mod tests {
    use itertools::Itertools;

    use super::*;
    use crate::{
        parser::location::Location,
        types::{effects::PrimitiveEffect, type_inference::effect_solver::EffectRelating},
    };

    /// A row of atoms and of variables, given by index.
    #[derive(Clone, Debug)]
    struct Row(EffType, Vec<usize>);

    #[derive(Clone, Debug)]
    enum Statement {
        Within(Row, Row),
        Equal(usize, Row),
        /// Add the facts known so far.
        Settle,
    }

    const PURE: [PrimitiveEffect; 0] = [];
    const READ: [PrimitiveEffect; 1] = [PrimitiveEffect::Read];
    const WRITE: [PrimitiveEffect; 1] = [PrimitiveEffect::Write];

    fn row<const N: usize, const M: usize>(
        atoms: [PrimitiveEffect; N],
        variables: [usize; M],
    ) -> Row {
        let mut effects = EffType::empty();
        for atom in atoms {
            effects.insert(Effect::Primitive(atom));
        }
        Row(effects, variables.to_vec())
    }

    fn within(lower: Row, upper: Row) -> Statement {
        Statement::Within(lower, upper)
    }

    /// The declared effect variable that [`solver_after`] makes first.
    fn declared() -> Effect {
        Effect::Variable(EffectVar::new(0))
    }

    /// The atoms of random rows.
    fn atoms_of_rows() -> [Effect; 3] {
        let primitives = [PrimitiveEffect::Read, PrimitiveEffect::Write];
        let [read, write] = primitives.map(Effect::Primitive);
        [read, write, declared()]
    }

    /// Add `statement` about `vars` to `solver`, or return `None` if it is refused.
    fn state(solver: &mut EffectSolver, vars: &[EffectVar], statement: &Statement) -> Option<()> {
        let span = Location::new_synthesized();
        let effects = |row: &Row| {
            let mut effects = row.0.clone();
            for index in &row.1 {
                effects.insert(Effect::Variable(vars[*index]));
            }
            effects
        };
        match statement {
            Statement::Within(lower, upper) => solver
                .add_effect_inclusion(&effects(lower), span, &effects(upper), span)
                .ok(),
            Statement::Equal(var, row) => {
                let var = EffType::single_variable(vars[*var]);
                solver
                    .unify_same_effect(&var, span, &effects(row), span)
                    .ok()
                    .map(|_| ())
            }
            Statement::Settle => solver.settle_disjunctions().ok(),
        }
    }

    /// A solver with a declared effect and `count` variables, after `statements`.
    fn solver_after(
        count: usize,
        statements: &[Statement],
    ) -> Option<(EffectSolver, Vec<EffectVar>)> {
        let mut solver = EffectSolver::default();
        solver.fresh_rigid_var(None);
        let vars = (0..count).map(|_| solver.fresh_var()).collect::<Vec<_>>();
        for statement in statements {
            state(&mut solver, &vars, statement)?;
        }
        Some((solver, vars))
    }

    /// The published rows of `count` variables, or `None` if a statement is refused.
    fn solve(count: usize, statements: &[Statement]) -> Option<Vec<EffType>> {
        solve_observing(count, (1 << count) - 1, statements)
    }

    /// As [`solve`], where only the variables whose bits are set in `observed` are observable.
    fn solve_observing(
        count: usize,
        observed: usize,
        statements: &[Statement],
    ) -> Option<Vec<EffType>> {
        let (mut solver, vars) = solver_after(count, statements)?;
        let observable = (0..count).filter(|index| observed >> index & 1 == 1);
        let observable = observable.map(|index| vars[index]).collect();
        solver.minimize_except(&observable).ok()?;
        solver.finalize().ok()?;
        Some(vars.iter().map(|var| solver.substitute_var(*var)).collect())
    }

    /// Whether each variable holds `read`, which must be the same in every order of `statements`.
    fn holders_of_read(count: usize, statements: &[Statement]) -> Vec<bool> {
        let rows = statements
            .iter()
            .cloned()
            .permutations(statements.len())
            .map(|statements| solve(count, &statements).expect("the system has a solution"))
            .dedup()
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 1, "the rows depend on the order: {rows:?}");
        let read = Effect::Primitive(PrimitiveEffect::Read);
        rows[0].iter().map(|row| row.contains(read)).collect()
    }

    #[test]
    fn each_destination_takes_what_nothing_decides() {
        // `read ⊆ (a, b)`, `read ⊆ (a, c)`
        let system = [
            within(row(READ, []), row(PURE, [0, 1])),
            within(row(READ, []), row(PURE, [0, 2])),
        ];
        assert_eq!(holders_of_read(3, &system), [true, true, true]);
    }

    #[test]
    fn facts_come_before_choices() {
        // `c ⊆ ()` leaves only `b` for `read ⊆ (b, c)`, so `read ⊆ (a, b)` leaves no choice.
        let system = [
            within(row(READ, []), row(PURE, [0, 1])),
            within(row(READ, []), row(PURE, [1, 2])),
            within(row(PURE, [2]), row(PURE, [])),
        ];
        assert_eq!(holders_of_read(3, &system), [false, true, false]);
    }

    #[test]
    fn a_variable_that_cannot_hold_an_effect_is_no_destination() {
        // `a ⊆ b` and `b ⊆ write`, so only `c` can take the effect of `read ⊆ (a, c)`.
        let system = [
            within(row(PURE, [0]), row(PURE, [1])),
            within(row(PURE, [1]), row(WRITE, [])),
            within(row(READ, []), row(PURE, [0, 2])),
        ];
        assert_eq!(holders_of_read(3, &system), [false, false, true]);
    }

    #[test]
    fn a_variable_bounded_through_a_disjunction_is_no_destination() {
        // `c ⊆ (a, b)`, `a ⊆ write` and `b ⊆ ()` keep `read` out of `c`, so `d` takes it.
        let system = [
            within(row(PURE, [2]), row(PURE, [0, 1])),
            within(row(PURE, [0]), row(WRITE, [])),
            within(row(PURE, [1]), row(PURE, [])),
            within(row(READ, []), row(PURE, [2, 3])),
        ];
        assert_eq!(holders_of_read(4, &system), [false, false, false, true]);
    }

    #[test]
    fn a_variable_flows_only_into_what_can_hold_its_effects() {
        // `c` is `read`, as `d` is pure, and `a` holds it: `c ⊆ (a, b)` asks nothing of `b`.
        let system = [
            within(row(READ, []), row(PURE, [2])),
            within(row(PURE, [2]), row(READ, [3])),
            within(row(PURE, [3]), row(PURE, [])),
            within(row(READ, []), row(PURE, [0])),
            within(row(PURE, [2]), row(PURE, [0, 1])),
            within(row(PURE, [1]), row(WRITE, [])),
        ];
        assert_eq!(holders_of_read(4, &system), [true, false, true, false]);
    }

    #[test]
    fn a_disjunction_that_another_implies_adds_nothing() {
        // `read ⊆ a` and `a = (c, d)` make `read ⊆ (c, d)`, which implies `read ⊆ (b, c, d)`.
        let system = [
            within(row(READ, []), row(PURE, [0])),
            within(row(READ, []), row(PURE, [0, 1])),
            Statement::Equal(0, row(PURE, [2, 3])),
            within(row(PURE, [1]), row(WRITE, [])),
        ];
        assert_eq!(holders_of_read(4, &system), [true, false, true, true]);
    }

    #[test]
    fn an_effect_that_the_right_side_holds_goes_nowhere_else() {
        // `b` is `read`, as `c` is pure, so `d ⊆ (a, b)` does not send the `read` of `d` into `a`.
        let system = [
            within(row(PURE, [1]), row(READ, [2])),
            within(row(PURE, [2]), row(PURE, [])),
            within(row(READ, []), row(PURE, [1])),
            within(row(READ, []), row(PURE, [3])),
            within(row(PURE, [3]), row(PURE, [0, 1])),
        ];
        assert_eq!(holders_of_read(4, &system), [false, true, false, true]);
    }

    #[test]
    fn a_variable_that_can_take_nothing_does_not_hide_a_fact() {
        // `d ⊆ c` and `c ⊆ ()` make `d` pure, so `b ⊆ (a, d)` is `b ⊆ a`. What `read ⊆ (a, b)`
        // needs then reaches `a` in any case.
        let system = [
            within(row(PURE, [3]), row(PURE, [2])),
            within(row(PURE, [2]), row(PURE, [])),
            within(row(PURE, [1]), row(PURE, [0, 3])),
            within(row(READ, []), row(PURE, [0, 1])),
        ];
        assert_eq!(holders_of_read(4, &system), [true, false, false, false]);
    }

    #[test]
    fn what_a_bounded_variable_cannot_take_goes_elsewhere() {
        // As `a ⊆ write`, `c ⊆ (a, b)` sends all but the `write` of `c` into `b`. What
        // `read ⊆ (b, c)` needs then reaches `b` in any case.
        let system = [
            within(row(PURE, [0]), row(WRITE, [])),
            within(row(PURE, [2]), row(PURE, [0, 1])),
            within(row(READ, []), row(PURE, [1, 2])),
        ];
        assert_eq!(holders_of_read(3, &system), [false, true, false]);
    }

    #[test]
    fn a_mask_does_not_hide_that_a_disjunction_is_implied() {
        // `d ⊆ (a, b)` implies `d ⊆ (write, a, b, c)`, which gives nothing to `c`.
        let system = [
            within(row(READ, []), row(PURE, [3])),
            within(row(PURE, [3]), row(PURE, [0, 1])),
            within(row(PURE, [3]), row(WRITE, [0, 1, 2])),
        ];
        assert_eq!(holders_of_read(4, &system), [true, true, false, true]);
    }

    #[test]
    fn reading_accepts_variables_related_through_a_mask() {
        // `a ⊆ (read, b)`, where `a` holds `read` and `b` holds `write`.
        let system = [
            within(row(PURE, [0]), row(READ, [1])),
            within(row(READ, []), row(PURE, [0])),
            within(row(WRITE, []), row(PURE, [1])),
        ];
        let (mut solver, _) = solver_after(2, &system).unwrap();
        solver.finalize_for_reading().unwrap();
    }

    #[test]
    fn a_disjunction_can_be_implied_by_the_parts_of_another() {
        // `(read, d) ⊆ (a, b)` implies `d ⊆ (a, b, c)`, which relates `c` to nothing.
        let first = within(row(READ, [3]), row(PURE, [0, 1]));
        let implied = within(row(PURE, [3]), row(PURE, [0, 1, 2]));
        let alone = solve(4, &[first.clone()]);
        assert_eq!(solve(4, &[first.clone(), implied.clone()]), alone);
        assert_eq!(solve(4, &[implied, first]), alone);
    }

    #[test]
    fn an_inclusion_that_carries_nothing_does_not_prevent_minimizing() {
        // `a` is at most `read`, so `a ⊆ (read, e)` gives nothing to `e`, which nothing observes:
        // it is pure, although it may be `write`, and so gives nothing to `c`.
        let [a, c, e] = [0, 1, 2];
        let system = [
            within(row(PURE, [a]), row(READ, [e])),
            within(row(PURE, [a]), row(READ, [])),
            within(row(PURE, [e]), row(WRITE, [])),
            within(row(PURE, [e]), row(PURE, [c])),
        ];
        let rows = solve_observing(3, 1 << a | 1 << c, &system).unwrap();
        assert_eq!(rows[e], EffType::empty());
        assert!(rows[c].primitive_effects().is_empty());
    }

    #[test]
    fn an_effect_that_flows_in_is_told_apart_from_the_others() {
        // `d ⊆ (a, b)` and `a ⊆ (E, b)`, with `E` declared: only `E` can stay in `a`. So the
        // `read` that `c ⊆ read` and `c ⊆ d` let into `d` flows into `b`, whether or not another
        // inclusion of `d` names it.
        let declared = Row(EffType::single(declared()), vec![1]);
        let system = [
            within(row(PURE, [2]), row(READ, [])),
            within(row(PURE, [2]), row(PURE, [3])),
            within(row(PURE, [0]), declared),
            within(row(PURE, [3]), row(PURE, [0, 1])),
        ];
        let rows = solve(4, &system).unwrap();
        assert!(!rows[0].contains(Effect::Primitive(PrimitiveEffect::Read)));
        let mut named = system.to_vec();
        named.push(within(row(PURE, [3]), row(READ, [0, 1])));
        assert_eq!(solve(4, &named), Some(rows));
    }

    #[test]
    fn an_effect_is_named_wherever_its_limit_comes_from() {
        // `c ⊆ (read, e)` and `e ⊆ ()` let only `read` into `d`, through `c ⊆ d`. As above, `read`
        // must be told apart from the `write` that can stay in `a`.
        let system = [
            within(row(PURE, [2]), row(READ, [4])),
            within(row(PURE, [4]), row(PURE, [])),
            within(row(PURE, [2]), row(PURE, [3])),
            within(row(PURE, [0]), row(WRITE, [1])),
            within(row(PURE, [3]), row(PURE, [0, 1])),
        ];
        assert_eq!(
            holders_of_read(5, &system),
            [false, true, true, true, false]
        );
    }

    #[test]
    fn a_contradiction_in_a_trial_hides_no_open_variable() {
        // `c ⊆ a` and `read ⊆ (c, a)` make `read ⊆ a` a fact, which contradicts that `a` was read
        // as pure. So it does not decide `read ⊆ (c, d)` either.
        let mut solver = EffectSolver::default();
        let first = EffectVar::new(solver.var_count());
        solver.set_relating(EffectRelating::Trial { first });
        let vars = (0..3).map(|_| solver.fresh_var()).collect::<Vec<_>>();
        let [a, c, d] = [0, 1, 2];
        for statement in [
            within(row(PURE, [c]), row(PURE, [a])),
            within(row(READ, []), row(PURE, [c, a])),
        ] {
            state(&mut solver, &vars, &statement).unwrap();
        }
        let read = solver.unread_classes([vars[a]]);
        solver.read_at_least_solution(&read);
        let last = within(row(READ, []), row(PURE, [c, d]));
        state(&mut solver, &vars, &last).unwrap();
        let classes = solver.unread_classes([vars[d]]);
        assert_eq!(solver.upstream_if_settled(&classes), None);
    }

    #[test]
    fn a_variable_that_became_a_row_does_not_prevent_minimizing() {
        // `b ⊆ e` is stated before `b = (read, d)`, where nothing observes `d`.
        let [b, c, d, e] = [0, 1, 2, 3];
        let system = [
            within(row(PURE, [b]), row(PURE, [e])),
            Statement::Equal(b, row(READ, [d])),
            within(
                row(PURE, [e]),
                Row(
                    atoms_of_rows()
                        .into_iter()
                        .fold(EffType::empty(), |mut effects, atom| {
                            effects.insert(atom);
                            effects
                        }),
                    vec![],
                ),
            ),
            within(row(PURE, [e]), row(PURE, [c])),
        ];
        let rows = solve_observing(4, 1 << c, &system).unwrap();
        assert_eq!(
            rows[e],
            EffType::single(Effect::Primitive(PrimitiveEffect::Read))
        );
    }

    #[test]
    fn an_observable_variable_is_observed_through_its_row() {
        // `c = (a, b)`: fixing `a` and `b`, as only `c` is observable, would make `c` pure.
        let [a, b, c] = [0, 1, 2];
        let system = [Statement::Equal(c, row(PURE, [a, b]))];
        let rows = solve_observing(3, 1 << c, &system).unwrap();
        assert!(!rows[c].is_empty());
    }

    #[test]
    fn settling_leaves_choices_open() {
        // `read ⊆ (a, b)`, settled before `b ⊆ ()` is known.
        let span = Location::new_synthesized();
        let read = EffType::single(Effect::Primitive(PrimitiveEffect::Read));
        let mut solver = EffectSolver::default();
        let (a, b) = (solver.fresh_var(), solver.fresh_var());
        let b_row = EffType::single_variable(b);
        let either = EffType::single_variable(a).union(&b_row);
        solver
            .add_effect_inclusion(&read, span, &either, span)
            .unwrap();
        solver.settle_disjunctions().unwrap();
        solver
            .add_effect_inclusion(&b_row, span, &EffType::empty(), span)
            .unwrap();
        solver.finalize().unwrap();
        assert!(read.difference(&solver.substitute_var(a)).is_empty());
        assert_eq!(solver.substitute_var(b), EffType::empty());
    }

    #[test]
    fn a_trial_settles_a_variable_that_no_choice_can_reach() {
        // `read ⊆ (a, b)`, `read ⊆ (b, c)` and `b = c`: `b` takes `read`, and `a` nothing.
        let span = Location::new_synthesized();
        let read = EffType::single(Effect::Primitive(PrimitiveEffect::Read));
        let mut solver = EffectSolver::default();
        let first = EffectVar::new(solver.var_count());
        solver.set_relating(EffectRelating::Trial { first });
        let a = solver.fresh_var();
        let (b, c) = (solver.fresh_var_ty(), solver.fresh_var_ty());
        let first_row = EffType::single_variable(a).union(&b);
        solver
            .add_effect_inclusion(&read, span, &first_row, span)
            .unwrap();
        solver
            .add_effect_inclusion(&read, span, &b.union(&c), span)
            .unwrap();
        let classes = solver.unread_classes([a]);
        assert_eq!(solver.upstream_if_settled(&classes), None);
        solver.unify_same_effect(&b, span, &c, span).unwrap();
        let classes = solver.unread_classes([a]);
        assert_eq!(solver.upstream_if_settled(&classes), Some(classes.clone()));
    }

    /// The solutions of `statements` for `atom`: each is the set of the variables that hold it.
    fn solutions(count: usize, statements: &[Statement], atom: Effect) -> Vec<usize> {
        let is_solution = |holders: &usize| {
            let holds = |var: usize| holders >> var & 1 == 1;
            let row_holds = |row: &Row| row.0.contains(atom) || row.1.iter().any(|var| holds(*var));
            statements.iter().all(|statement| match statement {
                Statement::Within(lower, upper) => !row_holds(lower) || row_holds(upper),
                Statement::Equal(var, row) => holds(*var) == row_holds(row),
                Statement::Settle => true,
            })
        };
        (0..1 << count).filter(is_solution).collect()
    }

    fn has_solution(count: usize, statements: &[Statement]) -> bool {
        let mut atoms = atoms_of_rows().into_iter();
        atoms.all(|atom| !solutions(count, statements, atom).is_empty())
    }

    const VARS: usize = 5;

    /// Random statements about [`VARS`] variables, the same in each run.
    struct Random {
        state: u64,
        /// The atoms of the current system: with fewer, its statements interact more.
        atoms: usize,
    }

    impl Random {
        fn new() -> Self {
            Self {
                state: 0x9E37_79B9_7F4A_7C15,
                atoms: 0,
            }
        }

        fn below(&mut self, bound: usize) -> usize {
            self.state ^= self.state << 13;
            self.state ^= self.state >> 7;
            self.state ^= self.state << 17;
            (self.state >> 11) as usize % bound
        }

        /// The row of the atoms and the variables whose bits are set.
        fn row(atoms: usize, variables: usize) -> Row {
            let mut effects = EffType::empty();
            for (bit, atom) in atoms_of_rows().into_iter().enumerate() {
                if atoms >> bit & 1 == 1 {
                    effects.insert(atom);
                }
            }
            let variables = (0..VARS).filter(|var| variables >> var & 1 == 1);
            Row(effects, variables.collect())
        }

        fn inclusion(&mut self) -> Statement {
            let few_atoms = self.atoms & self.below(8) & self.below(8);
            if self.below(4) == 0 {
                let lower = Self::row(0, 1 << self.below(VARS));
                return within(lower, Self::row(few_atoms, 0));
            }
            // Short rows, as they interact more: long ones mostly leave everything open.
            let (lower_atoms, lower_variables) = match self.below(6) {
                0 | 1 => (self.atoms & self.below(8), 0),
                2 => (self.atoms & self.below(8), 1 << self.below(VARS)),
                _ => (0, 1 << self.below(VARS)),
            };
            let upper_variables = 1 << self.below(VARS) | 1 << self.below(VARS);
            let lower = Self::row(lower_atoms, lower_variables);
            within(lower, Self::row(few_atoms, upper_variables))
        }

        fn inclusions(&mut self) -> Vec<Statement> {
            self.atoms = [0b011, 0b101, 0b110][self.below(3)];
            let count = 3 + self.below(5);
            let mut statements = (0..count).map(|_| self.inclusion()).collect::<Vec<_>>();
            // Without cycles, which merge variables, more of them stay distinct.
            if self.below(2) == 0 {
                for statement in &mut statements {
                    if let Statement::Within(lower, upper) = statement
                        && let [var] = lower.1[..]
                    {
                        upper.1.retain(|upper| *upper < var);
                    }
                }
            }
            statements
        }

        /// An equality of a variable and a row with at most one.
        fn simple_equality(&mut self) -> Statement {
            let Statement::Equal(var, mut row) = self.equality() else {
                unreachable!();
            };
            row.1.truncate(1);
            Statement::Equal(var, row)
        }

        fn equality(&mut self) -> Statement {
            let var = self.below(VARS);
            let others = self.below(1 << VARS) & !(1 << var);
            Statement::Equal(
                var,
                Self::row(self.atoms & self.below(8) & self.below(8), others),
            )
        }

        fn shuffle(&mut self, statements: &mut [Statement]) {
            for index in (1..statements.len()).rev() {
                statements.swap(index, self.below(index + 1));
            }
        }

        fn insert(&mut self, statements: &mut Vec<Statement>, statement: Statement) {
            let index = self.below(statements.len() + 1);
            statements.insert(index, statement);
        }

        /// An inclusion that `inclusion` implies: with less on its left or more on its right.
        fn implied_by(&mut self, inclusion: &Statement) -> Statement {
            let Statement::Within(mut lower, mut upper) = inclusion.clone() else {
                unreachable!("only inclusions are weakened");
            };
            lower.1.retain(|_| self.below(3) > 0);
            if self.below(2) == 0 {
                lower.0 = EffType::empty();
            }
            let more = Self::row(self.atoms & self.below(8), self.below(1 << VARS));
            upper.0.extend(&more.0);
            upper.1.extend(more.1);
            within(lower, upper)
        }
    }

    #[test]
    fn random_systems_publish_the_same_rows_in_any_order() {
        let mut random = Random::new();
        for _ in 0..2_000 {
            let mut statements = random.inclusions();
            let observed = random.below(1 << VARS);
            let rows = solve_observing(VARS, observed, &statements);
            assert_eq!(
                rows.is_some(),
                has_solution(VARS, &statements),
                "{statements:?}"
            );
            for _ in 0..6 {
                random.shuffle(&mut statements);
                let again = solve_observing(VARS, observed, &statements);
                assert_eq!(again, rows, "{statements:?}");
            }
        }
    }

    /// Rows without the names of their variables: a variable is the set of the rows that hold it.
    fn without_names(rows: &[EffType]) -> Vec<(EffType, Vec<Vec<bool>>)> {
        let is_name =
            |effect: &Effect| matches!(effect, Effect::Variable(_)) && *effect != declared();
        let unnamed = rows.iter().map(|row| {
            let mut atoms = EffType::empty();
            let mut names = Vec::new();
            for effect in row.iter() {
                if is_name(&effect) {
                    names.push(rows.iter().map(|row| row.contains(effect)).collect());
                } else {
                    atoms.insert(effect);
                }
            }
            names.sort();
            (atoms, names)
        });
        unnamed.collect()
    }

    /// A limit that follows from several statements is worth the same as one that is stated.
    #[test]
    fn stating_a_derived_limit_changes_nothing() {
        let unnamed_atom = Effect::Primitive(PrimitiveEffect::Fallible);
        let mut random = Random::new();
        for _ in 0..4_000 {
            let mut statements = random.inclusions();
            if !has_solution(VARS, &statements) {
                continue;
            }
            let observed = random.below(1 << VARS);
            let rows = solve_observing(VARS, observed, &statements);
            let greatest = |atom| {
                let solutions = solutions(VARS, &statements, atom).into_iter();
                solutions.fold(0, |all, holders| all | holders)
            };
            let unbounded = greatest(unnamed_atom);
            let holders = atoms_of_rows().map(|atom| (atom, greatest(atom)));
            for var in (0..VARS).filter(|var| unbounded >> var & 1 == 0) {
                let mut limit = EffType::empty();
                for (atom, holders) in &holders {
                    if holders >> var & 1 == 1 {
                        limit.insert(*atom);
                    }
                }
                let limit = within(row(PURE, [var]), Row(limit, vec![]));
                random.insert(&mut statements, limit);
            }
            let again = solve_observing(VARS, observed, &statements);
            assert_eq!(again, rows, "{statements:?}");
        }
    }

    /// The order can still matter if the row covers its variable, as `(read, x)` with `x ⊆ read`,
    /// see `doc/inference.md`. These systems contain no such case that shows it.
    #[test]
    fn equalities_of_one_variable_publish_the_same_rows_in_any_order() {
        let mut random = Random::new();
        for _ in 0..2_000 {
            let mut statements = random.inclusions();
            statements.push(random.simple_equality());
            statements.push(Statement::Settle);
            let observed = random.below(1 << VARS);
            let rows = solve_observing(VARS, observed, &statements);
            let rows = rows.map(|rows| without_names(&rows));
            for _ in 0..6 {
                random.shuffle(&mut statements);
                let again = solve_observing(VARS, observed, &statements);
                let again = again.map(|rows| without_names(&rows));
                assert_eq!(again, rows, "{statements:?}");
            }
        }
    }

    /// The rows are not compared: an equality with a row of several variables is not kept as one,
    /// so what it relates depends on when it is stated.
    #[test]
    fn random_systems_with_equalities_are_accepted_if_they_have_a_solution() {
        let mut random = Random::new();
        for _ in 0..2_000 {
            let mut statements = random.inclusions();
            for _ in 0..1 + random.below(2) {
                statements.push(random.equality());
            }
            let expected = has_solution(VARS, &statements);
            for _ in 0..4 {
                random.shuffle(&mut statements);
                assert_eq!(
                    solve(VARS, &statements).is_some(),
                    expected,
                    "{statements:?}"
                );
            }
        }
    }

    #[test]
    fn reading_accepts_what_publishing_does() {
        let mut random = Random::new();
        for _ in 0..2_000 {
            let statements = random.inclusions();
            if let Some((mut solver, _)) = solver_after(VARS, &statements) {
                let is_published = solver.clone().finalize().is_ok();
                assert_eq!(
                    solver.finalize_for_reading().is_ok(),
                    is_published,
                    "{statements:?}"
                );
            }
        }
    }

    #[test]
    fn an_implied_inclusion_changes_nothing() {
        let mut random = Random::new();
        for _ in 0..4_000 {
            let mut statements = random.inclusions();
            let observed = random.below(1 << VARS);
            let rows = solve_observing(VARS, observed, &statements);
            let index = random.below(statements.len());
            let implied = random.implied_by(&statements[index].clone());
            random.insert(&mut statements, implied);
            let again = solve_observing(VARS, observed, &statements);
            assert_eq!(again, rows, "{statements:?}");
        }
    }

    #[test]
    fn settling_early_changes_nothing() {
        let mut random = Random::new();
        for _ in 0..4_000 {
            let mut statements = random.inclusions();
            let observed = random.below(1 << VARS);
            let rows = solve_observing(VARS, observed, &statements);
            for _ in 0..2 {
                random.insert(&mut statements, Statement::Settle);
            }
            let again = solve_observing(VARS, observed, &statements);
            assert_eq!(again, rows, "{statements:?}");
        }
    }

    /// What a trial finds settled does not depend on what was stated about other variables
    /// before it, nor on having asked already.
    #[test]
    fn a_trial_is_isolated_from_what_precedes_it() {
        let mut random = Random::new();
        for _ in 0..2_000 {
            let before = random.inclusions();
            let statements = random.inclusions();
            let answers = [&before[..], &[]].map(|before| {
                let (mut solver, _) = solver_after(VARS, before)?;
                let first = EffectVar::new(solver.var_count());
                solver.set_relating(EffectRelating::Trial { first });
                // The declared effect is an atom of both.
                let vars = (0..VARS).map(|_| solver.fresh_var()).collect::<Vec<_>>();
                for statement in &statements {
                    state(&mut solver, &vars, statement)?;
                }
                let mut ask = || {
                    let settled = vars.iter().map(|var| {
                        let classes = solver.unread_classes([*var]);
                        let upstream = solver.upstream_if_settled(&classes)?;
                        Some(upstream.len())
                    });
                    settled.collect::<Vec<_>>()
                };
                let answer = ask();
                assert_eq!(ask(), answer);
                Some(answer)
            });
            if answers[0].is_some() {
                assert_eq!(answers[0], answers[1], "{before:?} before {statements:?}");
            }
        }
    }

    /// Settling adds facts only: each solution stays one.
    #[test]
    fn settling_keeps_every_solution() {
        let mut random = Random::new();
        for _ in 0..4_000 {
            let mut statements = random.inclusions();
            if !has_solution(VARS, &statements) {
                continue;
            }
            let mut rows = vec![EffType::empty(); VARS];
            for atom in atoms_of_rows() {
                let solutions = solutions(VARS, &statements, atom);
                let holders = solutions[random.below(solutions.len())];
                for (index, row) in rows.iter_mut().enumerate() {
                    if holders >> index & 1 == 1 {
                        row.insert(atom);
                    }
                }
            }
            statements.push(Statement::Settle);
            for (index, row) in rows.iter().enumerate() {
                statements.push(Statement::Equal(index, Row(row.clone(), vec![])));
            }
            assert_eq!(solve(VARS, &statements), Some(rows), "{statements:?}");
        }
    }

    /// Whatever a trial states and reads, a variable that nothing relates is settled.
    #[test]
    fn a_trial_settles_an_unrelated_variable() {
        let mut random = Random::new();
        for _ in 0..4_000 {
            let mut solver = EffectSolver::default();
            solver.fresh_rigid_var(None);
            let first = EffectVar::new(solver.var_count());
            solver.set_relating(EffectRelating::Trial { first });
            let vars = (0..VARS).map(|_| solver.fresh_var()).collect::<Vec<_>>();
            let unrelated = solver.fresh_var();
            let statements = random.inclusions();
            for statement in &statements {
                state(&mut solver, &vars, statement).unwrap();
                if random.below(3) == 0 {
                    let read = solver.unread_classes([vars[random.below(VARS)]]);
                    solver.read_at_least_solution(&read);
                }
                let classes = solver.unread_classes([unrelated]);
                let upstream = solver.upstream_if_settled(&classes);
                assert_eq!(upstream, Some(classes), "{statements:?}");
            }
        }
    }
}
