// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! What open modes are by default, and when.
//!
//! A mode that nothing requires to be mutable is by value, or mutable for the receiver of a
//! write (see `mode_default`), but only once nothing that still waits can decide it: a mode can
//! depend on a type that depends on another mode.

use std::collections::VecDeque;

use super::unify::UnifiedTypeInference;
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::InternalCompilationError,
    types::{
        mutability::{MutType, MutVar, MutVarKey},
        r#type::{Type, TypeVar},
        type_like::TypeLike,
        type_scheme::PubTypeConstraint,
        type_visitor::{AllVarsCollector, OncePerType},
    },
};

/// What a waiting relation ties together.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Type(TypeVar),
    Mode(MutVar),
    /// A relation that waits, by its number.
    Waiting(usize),
}

/// What each node can still decide.
#[derive(Default)]
struct Dependencies {
    decides: FxHashMap<Node, Vec<Node>>,
    waiting: usize,
}

impl Dependencies {
    fn waiting(&mut self) -> Node {
        self.waiting += 1;
        Node::Waiting(self.waiting)
    }

    fn decides(&mut self, from: Node, to: Node) {
        self.decides.entry(from).or_default().push(to);
    }

    fn tie(&mut self, a: Node, b: Node) {
        self.decides(a, b);
        self.decides(b, a);
    }

    /// A relation between `nodes`. One that waits for `mode` relates nothing before that mode is
    /// known, so until then only that mode can decide what it holds.
    fn relate(&mut self, mode: Option<MutVar>, nodes: Vec<Node>) {
        let waiting = self.waiting();
        match mode {
            Some(mode) => {
                self.decides(Node::Mode(mode), waiting);
                for node in nodes {
                    self.decides(waiting, node);
                }
            }
            None => {
                for node in nodes {
                    self.tie(node, waiting);
                }
            }
        }
    }

    /// The modes that `mode` can decide.
    fn decided_by(&self, mode: MutVar) -> FxHashSet<MutVar> {
        let mut seen = FxHashSet::from_iter([Node::Mode(mode)]);
        let mut queue = VecDeque::from([Node::Mode(mode)]);
        let mut modes = FxHashSet::default();
        while let Some(node) = queue.pop_front() {
            for next in self.decides.get(&node).into_iter().flatten() {
                if seen.insert(*next) {
                    if let Node::Mode(mode) = next {
                        modes.insert(*mode);
                    }
                    queue.push_back(*next);
                }
            }
        }
        modes
    }
}

/// The type and mode variables that `constraint` holds.
fn constraint_nodes(constraint: &PubTypeConstraint) -> impl Iterator<Item = Node> {
    let mut ty_vars = FxHashSet::default();
    let mut mut_vars = FxHashSet::default();
    let mut effect_vars = FxHashSet::default();
    constraint.visit(&mut AllVarsCollector {
        ty_vars: &mut ty_vars,
        mut_vars: &mut mut_vars,
        effect_vars: &mut effect_vars,
    });
    ty_vars
        .into_iter()
        .map(Node::Type)
        .chain(mut_vars.into_iter().map(Node::Mode))
}

impl UnifiedTypeInference {
    /// The mode variable that stands for `mode`, if it is open.
    fn open_root(&mut self, mode: MutVar) -> Option<MutVar> {
        match self.normalize_mut_type(MutType::Variable(mode)) {
            MutType::Variable(mode) => Some(mode),
            MutType::Resolved(_) => None,
        }
    }

    /// The variables of `tys` that are not known yet.
    fn unknowns(&mut self, tys: &[Type]) -> Result<Vec<Node>, InternalCompilationError> {
        let mut ty_vars = FxHashSet::default();
        let mut mut_vars = FxHashSet::default();
        let mut effect_vars = FxHashSet::default();
        for ty in tys {
            let ty = self.normalize_type(*ty)?;
            ty.visit(&mut OncePerType::new(AllVarsCollector {
                ty_vars: &mut ty_vars,
                mut_vars: &mut mut_vars,
                effect_vars: &mut effect_vars,
            }));
        }
        Ok(ty_vars
            .into_iter()
            .map(Node::Type)
            .chain(mut_vars.into_iter().map(Node::Mode))
            .collect())
    }

    /// What a relation between two types ties together: nothing once they are one type.
    fn unknowns_between(
        &mut self,
        a: Type,
        b: Type,
    ) -> Result<Vec<Node>, InternalCompilationError> {
        if self.normalize_type(a)? == self.normalize_type(b)? {
            return Ok(Vec::new());
        }
        self.unknowns(&[a, b])
    }

    /// Gives their default to the open modes that nothing waiting can decide, and returns whether
    /// any was: it returns false only once no mode is open. To call when solving has nothing left
    /// to do.
    ///
    /// A mode waits for the modes that can decide it. Modes that can only decide each other get
    /// their defaults together.
    pub(super) fn default_eligible_modes(&mut self) -> Result<bool, InternalCompilationError> {
        if !self.has_open_modes() {
            return Ok(false);
        }
        let open = (0..self.mut_unification_table.len())
            .map(|var| MutVarKey::new(var as u32))
            .filter(|var| {
                self.mut_unification_table.probe_value(*var).is_none()
                    && self.mut_unification_table.find(*var) == *var
            })
            .collect::<Vec<_>>();
        if open.is_empty() {
            self.forget_open_modes();
            return Ok(false);
        }

        let mut dependencies = Dependencies::default();
        // What is at least a mode is decided by it.
        for (current, target) in self.mut_inequality_roots() {
            dependencies.decides(Node::Mode(target), Node::Mode(current));
        }
        // A retained bound relates its two sides when either is known better.
        let bounds = self
            .bounds
            .relations()
            .map(|bound| (bound.lower, bound.upper))
            .collect::<Vec<_>>();
        for (lower, upper) in bounds {
            dependencies.relate(None, self.unknowns_between(lower, upper)?);
        }
        // The inputs of a trait application decide its outputs; any other requirement relates
        // all that it holds.
        self.normalize_remaining_constraints()?;
        for constraint in self.remaining_constraints().to_vec() {
            match &constraint {
                PubTypeConstraint::HaveTrait {
                    input_tys,
                    output_tys,
                    ..
                } => {
                    let waiting = dependencies.waiting();
                    for node in self.unknowns(input_tys)? {
                        dependencies.decides(node, waiting);
                    }
                    for node in self.unknowns(output_tys)? {
                        dependencies.decides(waiting, node);
                    }
                }
                _ => dependencies.relate(None, constraint_nodes(&constraint).collect()),
            }
        }
        // A write-back relates two types once its mode is known.
        for (mode, current, expected) in self.waiting_write_backs() {
            let mode = self.open_root(mode);
            dependencies.relate(mode, self.unknowns_between(current, expected)?);
        }

        // A constraint that waits for a mode relates what it holds once the mode is known.
        for (mode, tys, requirements) in self.constraints_waiting_for_modes() {
            let mode = self.open_root(mode);
            let mut nodes = self.unknowns(&tys)?;
            for requirement in requirements {
                nodes.extend(constraint_nodes(
                    &self.substitute_in_constraint(&requirement)?,
                ));
            }
            dependencies.relate(mode, nodes);
        }

        // A mode waits for those that can decide it, unless it can decide them too.
        let decides = open
            .iter()
            .map(|mode| (*mode, dependencies.decided_by(*mode)))
            .collect::<FxHashMap<_, _>>();
        let waits_for = |mode: MutVar, other: MutVar| {
            decides[&other].contains(&mode) && !decides[&mode].contains(&other)
        };
        let eligible = open
            .iter()
            .copied()
            .filter(|mode| !open.iter().any(|other| waits_for(*mode, *other)))
            .collect::<Vec<_>>();
        // Deciding is transitive, so waiting is too, and has no circle.
        assert!(!eligible.is_empty(), "some open mode waits for no other");
        let mut defaults = Vec::with_capacity(eligible.len());
        for mode in eligible {
            defaults.push((mode, self.mode_default(mode)?));
        }
        for (mode, default) in defaults {
            self.default_mode(mode, default);
        }
        self.propagate_mut_inequalities()?;
        Ok(true)
    }
}
