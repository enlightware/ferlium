// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Which open modes are by value, and when.
//!
//! A mode that nothing requires to be mutable is by value, but only once nothing that still
//! waits can decide it: a mode can depend on a type that depends on another mode.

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

    /// The modes that `from` can decide, through anything.
    fn reach(&self, from: MutVar) -> FxHashSet<MutVar> {
        let mut seen = FxHashSet::default();
        let mut modes = FxHashSet::default();
        let mut queue = VecDeque::from([Node::Mode(from)]);
        seen.insert(Node::Mode(from));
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

impl UnifiedTypeInference {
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

    /// Makes by value the open modes that nothing waiting can decide, and returns whether any
    /// was. To call when solving has nothing left to do.
    ///
    /// A mode waits for the modes that can decide it. Modes that can only decide each other are
    /// by value together.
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
            let waiting = dependencies.waiting();
            for node in self.unknowns(&[lower, upper])? {
                dependencies.tie(node, waiting);
            }
        }
        // The inputs of a trait application decide its outputs; any other requirement relates
        // all that it holds.
        self.normalize_remaining_constraints()?;
        for constraint in self.remaining_constraints().to_vec() {
            let waiting = dependencies.waiting();
            match &constraint {
                PubTypeConstraint::HaveTrait {
                    input_tys,
                    output_tys,
                    ..
                } => {
                    for node in self.unknowns(input_tys)? {
                        dependencies.decides(node, waiting);
                    }
                    for node in self.unknowns(output_tys)? {
                        dependencies.decides(waiting, node);
                    }
                }
                _ => {
                    let mut ty_vars = FxHashSet::default();
                    let mut mut_vars = FxHashSet::default();
                    let mut effect_vars = FxHashSet::default();
                    constraint.visit(&mut AllVarsCollector {
                        ty_vars: &mut ty_vars,
                        mut_vars: &mut mut_vars,
                        effect_vars: &mut effect_vars,
                    });
                    for node in ty_vars
                        .into_iter()
                        .map(Node::Type)
                        .chain(mut_vars.into_iter().map(Node::Mode))
                    {
                        dependencies.tie(node, waiting);
                    }
                }
            }
        }
        // A write-back relates two types once its mode is known.
        for (mode, current, expected) in self.waiting_write_backs() {
            let waiting = dependencies.waiting();
            if let MutType::Variable(mode) = self.normalize_mut_type(MutType::Variable(mode)) {
                dependencies.decides(Node::Mode(mode), waiting);
            }
            for node in self.unknowns(&[current, expected])? {
                dependencies.tie(node, waiting);
            }
        }

        // A requirement that waits for a mode relates what it holds once the mode is known.
        for (mode, constraint) in self.requirements_waiting_for_modes()? {
            let waiting = dependencies.waiting();
            if let MutType::Variable(mode) = self.normalize_mut_type(MutType::Variable(mode)) {
                dependencies.decides(Node::Mode(mode), waiting);
            }
            let mut ty_vars = FxHashSet::default();
            let mut mut_vars = FxHashSet::default();
            let mut effect_vars = FxHashSet::default();
            constraint.visit(&mut AllVarsCollector {
                ty_vars: &mut ty_vars,
                mut_vars: &mut mut_vars,
                effect_vars: &mut effect_vars,
            });
            for node in ty_vars
                .into_iter()
                .map(Node::Type)
                .chain(mut_vars.into_iter().map(Node::Mode))
            {
                dependencies.tie(node, waiting);
            }
        }

        let open_set = open.iter().copied().collect::<FxHashSet<_>>();
        let reach = open
            .iter()
            .map(|mode| {
                let mut reached = dependencies.reach(*mode);
                reached.retain(|other| open_set.contains(other));
                (*mode, reached)
            })
            .collect::<FxHashMap<_, _>>();
        let eligible = open
            .iter()
            .copied()
            .filter(|mode| {
                open.iter().all(|other| {
                    other == mode || !reach[other].contains(mode) || reach[mode].contains(other)
                })
            })
            .collect::<Vec<_>>();
        if eligible.is_empty() {
            return Ok(false);
        }
        for mode in eligible {
            self.default_mode(mode);
        }
        self.propagate_mut_inequalities()?;
        Ok(true)
    }
}
