// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Forwarding through single-assignment local cells.
//!
//! MIR has no φ: a value meeting a join, or leaving an inlined callee through its `@ret`, travels
//! through a cell, and its reader sees `store %v to %cell; …; %x = load %cell`. Inlining also
//! leaves copies between cells, `memcpy %a to %b` or, for a `TrivialCopy` value, `move %a to %b`,
//! where a callee's parameter or temporary received the caller's value.
//!
//! The cells are the [value cells](super::value_cells) defined by a store or a copy whose every
//! read only observes the value. Read-only call arguments keep their storage; other reads can
//! still be forwarded: a load, a comparison, a copy out or, for a bare function, a call through it,
//! its clone or its drop. Each forwarded read sees:
//! - the stored value, when the write stores a materialized register or a value parameter: a
//!   `load`'s uses are rewritten to it, a `comp_eq` scrutinee reads it, and a copy from the cell
//!   stores it;
//! - the stored constant, when the write stores one: a load's uses or a comparison name the
//!   constant, and a copy from the cell stores it;
//! - what another cell holds, when the write copies that cell and its own write dominates the copy:
//!   the read is forwarded to what that cell's reads are forwarded to, or reads it in place when it
//!   lives as long as the function.
//!
//! A cell of function type is also one when its single write stores a function constant, as a
//! non-capturing closure bound to a local lowers: it holds that function and no environment. A call
//! through it calls the function directly, which inlining and call-graph proofs can then see, its
//! clone stores the function, and its drop has nothing to release. A closure with captures is built by `build_closure` instead, so
//! a store of a bare function never drops an environment. A `build_closure` capturing no value,
//! such as a generic lambda capturing only its dictionaries, holds the function and that evidence:
//! a call through it calls the function directly with the evidence ahead of the arguments, as any
//! direct call to a generic function passes it. Its environment holds the evidence and its drop
//! releases it, so that drop goes only with the whole cell and the closure's construction.
//!
//! A cell whose every read was forwarded is removed with its write and loads; being `TrivialCopy`,
//! or holding a bare function, it holds no drop obligation, and a closure's goes with its
//! construction.
//!
//! Registers are defined once, so a store dominating a read also proves `%v` still holds the value
//! stored: `%v`'s definition dominates the store, and no path from it to the read avoids the store.
//! A value parameter holds one value for the whole call.
//! A cell written once reaches the same proof: if `%a`'s write dominates the copy to `%b`, and that
//! copy dominates a read of `%b`, every path from `%a`'s last write to the read passes the copy, so
//! `%a` still holds what `%b` received.

use std::cell::OnceCell;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    local_cells::{self, Access, LocalCells, Transfer},
    site::{OperationIndex, OperationSite},
    value_cells::{Definition, EvidenceClosure, ValueCell, ValueCells, operation_at},
};
use crate::{
    hir::function::ArgConvention,
    mir::{
        self, Function, OperationKind, ParameterKind,
        dominance::Dominance,
        edit::FunctionEdit,
        role::{ValueRole, ValueRoles},
        terminator::TerminatorKind,
        value::{ConstantId, ValueId},
    },
    module::{ModuleEnv, id::Id},
};

/// Rewrites reads of single-assignment cells to what they hold, returning `None` when there is
/// none.
pub(crate) fn forward_stored_values(func: &Function, env: ModuleEnv<'_>) -> Option<Function> {
    let local = LocalCells::of(func);
    if local.is_empty() {
        return None;
    }
    let dominance = OnceCell::new();
    // A read-only argument keeps its cell, but does not invalidate its other reads. The shared
    // value-cell proof already rejects mutation and aliases and checks every use is dominated.
    let values = ValueCells::of_matching(
        func,
        env,
        &local,
        |_| true,
        || {
            dominance.get_or_init(|| {
                let successors: Vec<Vec<usize>> = func
                    .blocks()
                    .map(|block| {
                        func.block(block)
                            .terminator()
                            .successors()
                            .map(|target| target.as_index())
                            .collect()
                    })
                    .collect();
                Dominance::of(&successors, func.entry().as_index())
            })
        },
    );
    if values.is_empty() {
        return None;
    }
    let census = Census {
        local: &local,
        values: &values,
    };
    let targets = targets(func, &census);
    if targets.is_empty() {
        return None;
    }

    // Which reads are forwarded, per cell, so that a cell with a read left keeps its storage.
    let mut forwarded_reads: FxHashMap<ValueId, usize> = FxHashMap::default();
    let mut loads: FxHashMap<ValueId, mir::Value> = FxHashMap::default();
    let mut rewrites: Vec<(OperationSite, &Target)> = Vec::new();
    // Drops of cells holding a function without an environment, by cell.
    let mut empty_drops: Vec<(ValueId, OperationSite)> = Vec::new();
    for (&cell, target) in &targets {
        let local_cell = local.get(cell).expect("a census cell is a local cell");
        for cell_use in local.uses(local_cell) {
            let at = cell_use.site;
            let forwardable = match (read_kind(cell_use.access), target) {
                // A bare function is not the ordinary materialized value a load produces, and a
                // copy of a function with evidence would need that evidence too.
                (Some(Read::Value), Target::Function(callable)) => {
                    callable.evidence.is_empty()
                        && matches!(
                            cell_use.access,
                            Access::Read(local_cells::Read::Copy | local_cells::Read::Clone)
                                | Access::MoveOut(Transfer::Sized)
                        )
                }
                // Only a bare function is cloned by copying it.
                (Some(Read::Value), _)
                    if cell_use.access == Access::Read(local_cells::Read::Clone) =>
                {
                    false
                }
                // Loads, comparisons, tag extractions and copies accept either a register or a
                // pool constant.
                (Some(Read::Value), _) => true,
                (Some(Read::Callee), Target::Function(..)) => true,
                // Only an operation in the block can be removed; an invoked drop stays.
                (Some(Read::Drop), Target::Function(..)) => !cell_use.in_terminator(func),
                _ => false,
            };
            if !forwardable {
                continue;
            }
            *forwarded_reads.entry(cell).or_default() += 1;
            match (cell_use.access, target) {
                (Access::Read(local_cells::Read::Load), Target::Value(_) | Target::Constant(_)) => {
                    if let Some(result) = operation_at(func, at).result_id() {
                        let stored = match target {
                            Target::Value(value) => value.clone(),
                            Target::Constant(id) => mir::Value::Constant(*id),
                            _ => unreachable!(),
                        };
                        loads.insert(result, stored);
                    }
                }
                (Access::Drop, _) => empty_drops.push((cell, at)),
                _ => rewrites.push((at, target)),
            }
        }
    }
    if loads.is_empty() && rewrites.is_empty() && empty_drops.is_empty() {
        return None;
    }
    // Resolve substitution chains once, including chains ending in a constant. Each edge is
    // visited at most once before its result is cached; uses then need only one map lookup.
    // Dominance makes the chains acyclic, even when the function's block order is arbitrary.
    let mut roots: FxHashMap<ValueId, mir::Value> = FxHashMap::default();
    let mut path = Vec::new();
    for &load in loads.keys() {
        path.clear();
        let mut value = mir::Value::Register(load);
        while let mir::Value::Register(id) = value {
            if let Some(root) = roots.get(&id) {
                value = root.clone();
                break;
            }
            let Some(stored) = loads.get(&id) else {
                break;
            };
            path.push(id);
            value = stored.clone();
        }
        for &id in &path {
            roots.insert(id, value.clone());
        }
    }
    let resolve = |id: ValueId| roots.get(&id).cloned().unwrap_or(mir::Value::Register(id));

    let removed_cells: FxHashSet<ValueId> = forwarded_reads
        .into_iter()
        .filter(|(cell, forwarded)| values.reads(census.cell(*cell)) == *forwarded)
        .map(|(cell, _)| cell)
        .collect();
    // A closure's construction goes with the cell its only read stores it to.
    let mut removed: FxHashSet<OperationSite> = removed_cells
        .iter()
        .flat_map(|cell| {
            let cell = census.cell(*cell);
            let build = match &cell.definition {
                Definition::Closure { build, .. } => Some(*build),
                _ => None,
            };
            std::iter::once(cell.site).chain(build)
        })
        .collect();
    // A bare function releases nothing. A closure's evidence lives in an environment its drop
    // releases, so that drop goes only with the cell, whose `build_closure` is then unread.
    removed.extend(
        empty_drops
            .into_iter()
            .filter(|(cell, _)| {
                removed_cells.contains(cell)
                    || matches!(&targets[cell], Target::Function(function) if function.evidence.is_empty())
            })
            .map(|(_, at)| at),
    );
    // Only retained closure drops: nothing changes.
    if loads.is_empty() && rewrites.is_empty() && removed.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    for (at, target) in rewrites {
        // The copy into a removed cell goes with it.
        if removed.contains(&at) {
            continue;
        }
        let block = edit.block_mut(at.block);
        let operation = match block.operations.get_mut(at.index.as_index()) {
            Some(operation) => operation,
            None => match &mut block.terminator.kind {
                TerminatorKind::Invoke { operation, .. } => operation,
                _ => unreachable!("a site past the operations is the invoked one"),
            },
        };
        let mut callable = None;
        let stored = match target {
            Target::Value(mir::Value::Register(stored)) => resolve(*stored),
            Target::Value(stored) => stored.clone(),
            Target::Function(function) => {
                callable = Some(function);
                mir::Value::Function(function.function)
            }
            Target::Constant(constant) => mir::Value::Constant(*constant),
            Target::Place(place) => {
                operation.operands[0] = place.clone();
                // The place forwarded to keeps its value: a transfer of a `TrivialCopy` value out
                // of it is a copy.
                if operation.kind == OperationKind::Move {
                    operation.kind = OperationKind::Memcpy;
                }
                continue;
            }
        };
        match operation.kind {
            OperationKind::CompareEqual | OperationKind::ExtractTag => {
                operation.operands[0] = stored;
            }
            // The callee read through the cell is called directly, its evidence ahead of the
            // visible arguments as a direct call to a generic function passes it.
            // It records the closure's instantiation, as a direct call to a generic function does.
            OperationKind::Call {
                ref mut metadata, ..
            } => {
                let callable = callable.expect("only a function is called through a cell");
                if let Some(instantiation) = &callable.instantiation {
                    metadata.get_or_insert_with(Default::default).instantiation =
                        Some(instantiation.clone());
                }
                let mut operands = std::mem::take(&mut operation.operands).into_vec();
                operands[0] = stored;
                operands.splice(1..1, callable.evidence.iter().cloned());
                operation.operands = operands.into_boxed_slice();
            }
            // A copy out of a cell holding a value stores that value, as does the clone of a bare
            // function.
            OperationKind::Memcpy | OperationKind::Move | OperationKind::Clone { .. } => {
                let destination = operation.operands[1].clone();
                operation.kind = OperationKind::Store;
                operation.operands = Box::new([stored, destination]);
            }
            _ => unreachable!("only reads are forwarded"),
        }
    }
    edit.visit_operands_mut(|operand| {
        if let mir::Value::Register(id) = operand
            && let Some(stored) = roots.get(id)
        {
            *operand = stored.clone();
        }
    });
    for block in func.blocks() {
        let mut index = 0;
        edit.block_mut(block).operations.retain(|operation| {
            let site = OperationSite {
                block,
                index: OperationIndex::from_index(index),
            };
            index += 1;
            let removed = match operation.kind {
                OperationKind::Load => operation
                    .result_id()
                    .is_some_and(|result| loads.contains_key(&result)),
                OperationKind::Alloca { .. } | OperationKind::AllocaPlace { .. } => operation
                    .result_id()
                    .is_some_and(|result| removed_cells.contains(&result)),
                _ => removed.contains(&site),
            };
            !removed
        });
    }
    Some(edit.finish_unverified())
}

/// What the reads of a cell are forwarded to.
#[derive(Clone)]
enum Target {
    /// The materialized register or value parameter the cell holds.
    Value(mir::Value),
    /// A place holding the same value for as long as the cell lives: another cell, or a `let`
    /// parameter, which the callee cannot mutate.
    Place(mir::Value),
    /// The function the cell holds, without an environment: a bare function has no evidence.
    Function(EvidenceClosure),
    /// The pool constant the cell holds.
    Constant(ConstantId),
}

/// How a forwardable access reads a cell named by its first operand.
enum Read {
    /// A load, a comparison, a tag extraction, a copy out of it or, for a bare function, its clone.
    Value,
    /// A call through the function the cell holds.
    Callee,
    /// The drop of what the cell holds.
    Drop,
}

/// The value cells whose reads this pass forwards.
struct Census<'a> {
    local: &'a LocalCells,
    values: &'a ValueCells<'a>,
}

impl Census<'_> {
    fn cell(&self, id: ValueId) -> &ValueCell {
        self.values
            .get(id)
            .expect("a forwarded cell is a value cell")
    }

    /// The allocation of `id`, if it is a census cell.
    fn allocation(&self, id: ValueId) -> Option<&local_cells::Cell> {
        self.values.get(id).and_then(|_| self.local.get(id))
    }

    /// Whether `place` holds its value while `cell` lives.
    fn outlives(&self, func: &Function, place: &mir::Value, cell: ValueId) -> bool {
        match place {
            mir::Value::Parameter(id) => {
                matches!(
                    func.parameters()[id.as_index()].kind,
                    ParameterKind::Place(ArgConvention::Let | ArgConvention::Base)
                )
            }
            mir::Value::Register(id) => {
                let (Some(place), Some(cell)) = (self.allocation(*id), self.allocation(cell))
                else {
                    return false;
                };
                // Allocated earlier in the same block, it is released no earlier than the cell.
                place.whole_function
                    || (place.site.block == cell.site.block
                        && place.site.index.as_index() < cell.site.index.as_index())
            }
            _ => false,
        }
    }
}

/// How `access` reads a cell, if in a way that can be forwarded.
fn read_kind(access: Access) -> Option<Read> {
    match access {
        Access::Read(
            local_cells::Read::Load
                | local_cells::Read::Compare
                | local_cells::Read::Tag
                | local_cells::Read::Copy
                | local_cells::Read::Clone,
        )
        // Without a layout witness, a `move` transfers a statically sized representation.
        | Access::MoveOut(Transfer::Sized) => Some(Read::Value),
        Access::Callee => Some(Read::Callee),
        Access::Drop => Some(Read::Drop),
        _ => None,
    }
}

/// What the reads of each forwardable cell are forwarded to.
fn targets(func: &Function, census: &Census<'_>) -> FxHashMap<ValueId, Target> {
    // A store bridges a place register to a pointer value, which the register itself is not.
    let stores_register = census
        .values
        .iter()
        .any(|cell| matches!(cell.definition, Definition::Value(_)));
    let roles = stores_register.then(|| ValueRoles::derive(func));
    let materialized = |stored: &mir::Value| {
        roles.as_ref().is_some_and(|roles| {
            roles
                .get(stored, func.constants())
                .is_some_and(|role| matches!(&*role, ValueRole::Materialized(_)))
        })
    };

    struct Resolver<'a, M> {
        func: &'a Function,
        census: &'a Census<'a>,
        materialized: M,
        targets: FxHashMap<ValueId, Option<Target>>,
    }
    impl<M> Resolver<'_, M>
    where
        M: Fn(&mir::Value) -> bool,
    {
        /// `cell`'s target, through the chain of copies it was written by. The chain is finite: a
        /// value cell's definition strictly dominates its copy into the next one.
        fn resolve(&mut self, cell: ValueId) -> Option<Target> {
            if let Some(target) = self.targets.get(&cell) {
                return target.clone();
            }
            // Provisional, so that a malformed cycle ends.
            self.targets.insert(cell, None);
            let this = self.census.cell(cell);
            let target = match &this.definition {
                Definition::Value(stored) => {
                    (self.materialized)(stored).then(|| Target::Value(stored.clone()))
                }
                Definition::Function(function) => Some(Target::Function(EvidenceClosure {
                    function: *function,
                    evidence: Box::new([]),
                    instantiation: None,
                })),
                Definition::Closure { closure, .. } => Some(Target::Function(closure.clone())),
                Definition::Constant(constant) => Some(Target::Constant(*constant)),
                Definition::Copy(source) => self.copied(cell, source),
            };
            self.targets.insert(cell, target.clone());
            target
        }

        /// The target of `cell`, written by a copy of `source`.
        fn copied(&mut self, cell: ValueId, source: &mir::Value) -> Option<Target> {
            let outlives = |place: &mir::Value| self.census.outlives(self.func, place, cell);
            let mir::Value::Register(source_id) = source else {
                // A `let` parameter holds its value for the whole call.
                return outlives(source).then(|| Target::Place(source.clone()));
            };
            self.census.values.get(*source_id)?;
            match self.resolve(*source_id) {
                Some(Target::Value(stored)) => Some(Target::Value(stored)),
                Some(Target::Constant(constant)) => Some(Target::Constant(constant)),
                // Copies are of representation-copyable values, never of a function value.
                Some(Target::Function(..)) => None,
                Some(Target::Place(place)) if self.census.outlives(self.func, &place, cell) => {
                    Some(Target::Place(place))
                }
                _ => self
                    .census
                    .outlives(self.func, source, cell)
                    .then(|| Target::Place(source.clone())),
            }
        }
    }

    let mut resolver = Resolver {
        func,
        census,
        materialized,
        targets: FxHashMap::default(),
    };
    for cell in census.values.iter() {
        resolver.resolve(cell.id);
    }
    resolver
        .targets
        .into_iter()
        .filter_map(|(cell, target)| Some((cell, target?)))
        .collect()
}

#[cfg(test)]
mod tests {
    use ustr::ustr;

    use super::forward_stored_values;
    use crate::{
        CompilerSession, ExecutionTarget, Location, MirOptimization, Path,
        containers::b,
        hir::{function::ArgConvention, value::LiteralValue},
        mir::{
            Function, Operation, OperationKind, ParameterKind, Value,
            builder::FunctionBuilder,
            terminator::{Terminator, TerminatorKind},
            verify::verify_function,
        },
        module::Module,
        std::{
            logic::bool_type,
            math::{Float, float_type, int_type},
        },
        types::{
            effects::no_effects,
            r#type::{CallImplType, FnType, Type, tuple_type},
        },
    };

    /// ```text
    /// %cell = alloca bool
    /// %c = comp_eq %argument false
    /// store %c to %cell
    /// [memcpy %cell to %other]
    /// %read = load %cell
    /// condbr %read, …
    /// ```
    fn stored_then_read(session: &CompilerSession, copied: bool) -> (Function, Value) {
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("stored_then_read".into(), Default::default());
        let argument = builder.add_parameter(bool_type(), ParameterKind::Value);
        let entry = builder.add_block();
        let exit = builder.add_block();
        let cell = builder
            .append_operation(entry, Operation::alloca(span, bool_type()))
            .unwrap();
        let computed = builder
            .append_operation(
                entry,
                Operation::compare_eq(
                    span,
                    Value::Parameter(argument),
                    Value::Pattern(b(LiteralValue::new_native(false))),
                ),
            )
            .unwrap();
        builder.append_operation(
            entry,
            Operation::store(span, computed.clone(), cell.clone()),
        );
        if copied {
            let other = builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap();
            builder.append_operation(entry, Operation::memcpy(span, cell.clone(), other));
        }
        let read = builder
            .append_operation(entry, Operation::load(span, cell))
            .unwrap();
        builder.set_terminator(entry, Terminator::cond_br(span, read, exit, exit));
        builder.set_terminator(exit, Terminator::ret(span));
        (builder.finish(env), computed)
    }

    #[test]
    fn a_dominated_read_takes_the_stored_register_and_the_cell_goes() {
        let session = CompilerSession::new();
        let (source, computed) = stored_then_read(&session, false);
        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the read must be forwarded");
        let entry = forwarded.block(forwarded.entry());
        assert!(
            matches!(&entry.terminator().kind, TerminatorKind::CondBr { condition, .. } if *condition == computed)
        );
        assert!(
            entry
                .operations()
                .iter()
                .all(|operation| matches!(operation.kind, OperationKind::CompareEqual)),
            "the cell, its store and its load must be gone"
        );
    }

    /// ```text
    /// %a = alloca bool; %b = alloca bool
    /// store %argument to %a; %x = load %a
    /// store %x to %b; %y = load %b
    /// condbr %y, …
    /// ```
    #[test]
    fn a_chain_of_cells_forwards_to_its_root() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("chain".into(), Default::default());
        let root = Value::Parameter(builder.add_parameter(bool_type(), ParameterKind::Value));
        let entry = builder.add_block();
        let exit = builder.add_block();
        let mut stored = root.clone();
        for _ in 0..2 {
            let cell = builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap();
            builder.append_operation(entry, Operation::store(span, stored, cell.clone()));
            stored = builder
                .append_operation(entry, Operation::load(span, cell))
                .unwrap();
        }
        builder.set_terminator(entry, Terminator::cond_br(span, stored, exit, exit));
        builder.set_terminator(exit, Terminator::ret(span));
        let source = builder.finish(env);

        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the chain must be forwarded");
        let entry = forwarded.block(forwarded.entry());
        assert!(
            matches!(&entry.terminator().kind, TerminatorKind::CondBr { condition, .. } if *condition == root)
        );
        assert!(entry.operations().is_empty(), "the cells must be gone");
    }

    #[test]
    fn constant_loads_forward_through_register_chains_and_across_blocks() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        // Preserve literal representations, including the sign of zero.
        for value in [0.75, 0.0, -0.0] {
            let mut builder = FunctionBuilder::new("constant_reads".into(), Default::default());
            let output = builder.add_parameter(float_type(), ParameterKind::Return);
            let entry = builder.add_block();
            let left = builder.add_block();
            let right = builder.add_block();
            let literal = Value::Constant(builder.add_constant(
                float_type(),
                LiteralValue::new_native(Float::new(value).unwrap()),
                &env,
            ));
            let cell = builder
                .append_operation(entry, Operation::alloca(span, float_type()))
                .unwrap();
            builder.append_operation(entry, Operation::store(span, literal.clone(), cell.clone()));
            let read = builder
                .append_operation(entry, Operation::load(span, cell.clone()))
                .unwrap();
            // A second cell stores a register which itself resolves to the literal.
            let other = builder
                .append_operation(entry, Operation::alloca(span, float_type()))
                .unwrap();
            builder.append_operation(entry, Operation::store(span, read, other.clone()));
            let condition = Value::Constant(builder.add_constant(
                bool_type(),
                LiteralValue::new_native(true),
                &env,
            ));
            builder.set_terminator(entry, Terminator::cond_br(span, condition, left, right));
            for (block, source) in [(left, cell), (right, other)] {
                let read = builder
                    .append_operation(block, Operation::load(span, source))
                    .unwrap();
                builder.append_operation(
                    block,
                    Operation::store(span, read, Value::Parameter(output)),
                );
                builder.set_terminator(block, Terminator::ret(span));
            }
            let source = builder.finish(env);
            let forwarded =
                forward_stored_values(&source, env).expect("constant reads must forward");
            assert!(forwarded.block(entry).operations().is_empty());
            for block in [left, right] {
                let operations = forwarded.block(block).operations();
                assert_eq!(operations.len(), 1);
                assert_eq!(operations[0].operands[0], literal);
                let Value::Constant(id) = operations[0].operands[0] else {
                    panic!("the stored value must be a constant");
                };
                let actual = forwarded
                    .constant(id)
                    .representation
                    .as_primitive_ty::<Float>()
                    .unwrap();
                assert_eq!(actual.into_inner().to_bits(), value.to_bits());
            }
            // Check operand roles and dominance after replacing registers with constants.
            verify_function(&forwarded, env);
            assert!(forward_stored_values(&forwarded, env).is_none());
        }
    }

    #[test]
    fn constant_forwarding_checks_dominance_and_escape() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        for case in [
            "multiple writes",
            "exposed",
            "read before write",
            "branch write",
            "loop",
        ] {
            let mut builder = FunctionBuilder::new(case.into(), Default::default());
            let entry = builder.add_block();
            let body = builder.add_block();
            let exit = builder.add_block();
            let literal = Value::Constant(builder.add_constant(
                bool_type(),
                LiteralValue::new_native(true),
                &env,
            ));
            let cell = builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap();
            let write_block = if case == "branch write" || case == "loop" {
                body
            } else {
                entry
            };
            if case == "read before write" {
                builder.append_operation(entry, Operation::load(span, cell.clone()));
            }
            builder.append_operation(
                write_block,
                Operation::store(span, literal.clone(), cell.clone()),
            );
            if case == "branch write" {
                builder.set_terminator(
                    entry,
                    Terminator::cond_br(span, literal.clone(), body, exit),
                );
            } else {
                builder.set_terminator(entry, Terminator::goto(span, body));
            }
            if case == "multiple writes" {
                builder
                    .append_operation(body, Operation::store(span, literal.clone(), cell.clone()));
            }
            if case == "exposed" {
                builder.append_operation(
                    body,
                    Operation::black_box(span, bool_type(), cell.clone(), None),
                );
            }
            // A write in the loop dominates the read on each iteration and is safe to forward.
            let read = builder
                .append_operation(body, Operation::load(span, cell.clone()))
                .unwrap();
            let then_target = if case == "loop" { body } else { exit };
            builder.set_terminator(body, Terminator::cond_br(span, read, then_target, exit));
            builder.append_operation(exit, Operation::load(span, cell));
            builder.set_terminator(exit, Terminator::ret(span));
            // The undominated cases intentionally model invalid/uninitialized reads. A cell with
            // such a read is not a value, so even its dominated reads stay.
            let source = builder.finish_unverified();
            let forwarded = forward_stored_values(&source, env);
            if case == "loop" {
                let forwarded = forwarded.expect("initialized loop reads must forward");
                assert!(forwarded.block(body).operations().is_empty());
                assert!(forwarded.block(exit).operations().is_empty());
                assert!(matches!(&forwarded.block(body).terminator().kind,
                    TerminatorKind::CondBr { condition, .. } if *condition == literal));
                verify_function(&forwarded, env);
            } else {
                assert!(forwarded.is_none(), "{case}");
            }
        }
    }

    #[test]
    fn comparisons_read_stored_constants_directly_or_through_chains() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        for chain in ["direct", "load", "copy"] {
            let mut builder = FunctionBuilder::new(chain.into(), Default::default());
            let entry = builder.add_block();
            let exit = builder.add_block();
            let literal = Value::Constant(builder.add_constant(
                bool_type(),
                LiteralValue::new_native(true),
                &env,
            ));
            let cell = builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap();
            builder.append_operation(entry, Operation::store(span, literal.clone(), cell.clone()));
            let source = if chain == "direct" {
                cell
            } else {
                let other = builder
                    .append_operation(entry, Operation::alloca(span, bool_type()))
                    .unwrap();
                if chain == "load" {
                    let read = builder
                        .append_operation(entry, Operation::load(span, cell))
                        .unwrap();
                    builder.append_operation(entry, Operation::store(span, read, other.clone()));
                } else {
                    builder.append_operation(entry, Operation::memcpy(span, cell, other.clone()));
                }
                other
            };
            let test = builder
                .append_operation(
                    entry,
                    Operation::compare_eq(
                        span,
                        source,
                        Value::Pattern(b(LiteralValue::new_native(false))),
                    ),
                )
                .unwrap();
            builder.set_terminator(entry, Terminator::cond_br(span, test, exit, exit));
            builder.set_terminator(exit, Terminator::ret(span));
            let source = builder.finish(env);
            let forwarded =
                forward_stored_values(&source, env).expect("the comparison must forward");
            let operations = forwarded.block(entry).operations();
            assert_eq!(
                operations.len(),
                1,
                "{chain}: only the comparison must remain"
            );
            assert!(operations[0].kind == OperationKind::CompareEqual);
            assert_eq!(operations[0].operands[0], literal);
            verify_function(&forwarded, env);
        }
    }

    /// A read-only argument needs the original cell, but does not invalidate the function
    /// identity. Mutable or escaped places and uses before initialization must stay indirect.
    #[test]
    fn callable_reads_forward_without_removing_read_only_argument_storage() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let (function, call_ty) = session.known_callees().int_neg();
        let callable_ty = Type::function_type(call_ty.fn_ty.clone());
        for case in ["read-only", "mutable", "escaped", "read before write"] {
            let mut builder = FunctionBuilder::new(case.into(), Default::default());
            let observer_ty = CallImplType::value(FnType::new_mut_resolved(
                [(callable_ty, case == "mutable")],
                int_type(),
                no_effects(),
            ));
            let observer = Value::Parameter(builder.add_parameter(
                Type::function_type(observer_ty.fn_ty.clone()),
                ParameterKind::Place(ArgConvention::Let),
            ));
            let entry = builder.add_block();
            let body = builder.add_block();
            let marker = builder
                .append_operation(entry, Operation::stack_save(span))
                .unwrap();
            let cell = builder
                .append_operation(entry, Operation::alloca(span, callable_ty))
                .unwrap();
            let argument = Value::Constant(builder.add_constant(
                int_type(),
                LiteralValue::new_native(3isize),
                &env,
            ));
            if case == "read before write" {
                builder.append_operation(
                    entry,
                    Operation::call(span, cell.clone(), [argument.clone()], call_ty.clone())
                        .with_value_result(),
                );
            }
            builder.append_operation(
                entry,
                Operation::store(span, Value::Function(function), cell.clone()),
            );
            builder.append_operation(
                entry,
                Operation::call(span, observer.clone(), [cell.clone()], observer_ty)
                    .with_value_result(),
            );
            if case == "escaped" {
                builder.append_operation(
                    entry,
                    Operation::black_box(span, callable_ty, cell.clone(), None),
                );
            }
            builder.set_terminator(entry, Terminator::goto(span, body));
            builder.append_operation(
                body,
                Operation::call(span, cell.clone(), [argument], call_ty.clone())
                    .with_value_result(),
            );
            builder.append_operation(body, Operation::stack_restore(span, marker));
            builder.set_terminator(body, Terminator::ret(span));
            // The read-before-write case deliberately contains an uninitialized use.
            let source = builder.finish_unverified();
            let forwarded = forward_stored_values(&source, env);
            if case != "read-only" {
                assert!(forwarded.is_none(), "{case}");
                continue;
            }
            verify_function(&source, env);
            let forwarded = forwarded.expect("read-only calls preserve the known function");
            verify_function(&forwarded, env);
            assert_eq!(
                forwarded.block(body).operations()[0].operands[0],
                Value::Function(function)
            );
            let operations = forwarded.block(entry).operations();
            assert!(
                operations
                    .iter()
                    .any(|operation| operation.kind == OperationKind::Store)
            );
            let call = operations
                .iter()
                .find(|operation| matches!(operation.kind, OperationKind::Call { .. }))
                .unwrap();
            assert_eq!(call.operands[0], observer);
            assert_eq!(
                call.operands[1], cell,
                "the argument still borrows the original storage"
            );
            assert!(forward_stored_values(&forwarded, env).is_none());
        }
    }

    #[test]
    fn a_stored_place_is_not_forwarded() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("stored_place".into(), Default::default());
        let entry = builder.add_block();
        let place = builder
            .append_operation(entry, Operation::alloca(span, bool_type()))
            .unwrap();
        let cell = builder
            .append_operation(entry, Operation::alloca(span, bool_type()))
            .unwrap();
        builder.append_operation(entry, Operation::store(span, place, cell.clone()));
        builder.append_operation(entry, Operation::load(span, cell));
        builder.set_terminator(entry, Terminator::ret(span));
        let source = builder.finish_unverified();
        assert!(forward_stored_values(&source, env).is_none());
    }

    #[test]
    fn a_copy_out_of_a_cell_stores_its_register() {
        let session = CompilerSession::new();
        let (source, computed) = stored_then_read(&session, true);
        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the copy and the read must be forwarded");
        let operations = forwarded.block(forwarded.entry()).operations();
        let kinds: Vec<_> = operations
            .iter()
            .map(|operation| operation.kind.clone())
            .collect();
        assert!(
            matches!(
                kinds.as_slice(),
                [
                    OperationKind::CompareEqual,
                    OperationKind::Alloca { .. },
                    OperationKind::Store
                ]
            ),
            "only the computation, the other cell and a store to it must remain"
        );
        assert_eq!(operations[2].operands[0], computed);
    }

    /// ```text
    /// b0: %a = alloca bool; %b = alloca bool; %c = alloca bool
    ///     store %argument_read to %a
    ///     br b1
    /// b1: memcpy %a to %b
    ///     move %b to %c
    ///     %y = load %c
    ///     condbr %y, …
    /// ```
    #[test]
    fn copies_between_cells_forward_to_the_stored_register_across_blocks() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("copies".into(), Default::default());
        let root = Value::Parameter(builder.add_parameter(bool_type(), ParameterKind::Value));
        let entry = builder.add_block();
        let body = builder.add_block();
        let exit = builder.add_block();
        let [a, b, c] = [(); 3].map(|()| {
            builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap()
        });
        builder.append_operation(entry, Operation::store(span, root.clone(), a.clone()));
        builder.set_terminator(entry, Terminator::goto(span, body));
        builder.append_operation(body, Operation::memcpy(span, a, b.clone()));
        builder.append_operation(body, Operation::move_value(span, b, c.clone()));
        let read = builder
            .append_operation(body, Operation::load(span, c))
            .unwrap();
        builder.set_terminator(body, Terminator::cond_br(span, read, exit, exit));
        builder.set_terminator(exit, Terminator::ret(span));
        let source = builder.finish(env);

        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the chain must be forwarded");
        let body = forwarded.block(body);
        assert!(
            matches!(&body.terminator().kind, TerminatorKind::CondBr { condition, .. } if *condition == root)
        );
        assert!(body.operations().is_empty(), "the copies must be gone");
    }

    /// ```text
    /// %a = alloca (int, int)
    /// memcpy %argument to %a
    /// %y = load %a
    /// store %y to %ret
    /// ```
    /// A `let` parameter passed as a place cannot change during the call, so the read reads it in
    /// place.
    #[test]
    fn a_copy_of_a_let_parameter_reads_the_parameter() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("parameter".into(), Default::default());
        let pair = tuple_type([int_type(), int_type()]);
        let argument = builder.add_parameter(pair, ParameterKind::Place(ArgConvention::Let));
        let output = builder.add_parameter(pair, ParameterKind::Return);
        let entry = builder.add_block();
        let cell = builder
            .append_operation(entry, Operation::alloca(span, pair))
            .unwrap();
        builder.append_operation(
            entry,
            Operation::memcpy(span, Value::Parameter(argument), cell.clone()),
        );
        let read = builder
            .append_operation(entry, Operation::load(span, cell))
            .unwrap();
        builder.append_operation(
            entry,
            Operation::store(span, read, Value::Parameter(output)),
        );
        builder.set_terminator(entry, Terminator::ret(span));
        let source = builder.finish(env);

        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the read must be forwarded");
        let operations = forwarded.block(forwarded.entry()).operations();
        assert_eq!(
            operations.len(),
            2,
            "only the load and its store must remain"
        );
        assert!(operations[0].kind == OperationKind::Load);
        assert_eq!(operations[0].operands[0], Value::Parameter(argument));
    }

    /// A copy from a cell that is written again later in a loop must not be forwarded: the read
    /// would see the later value.
    #[test]
    fn a_copy_of_a_cell_written_after_it_is_left_alone() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("late_write".into(), Default::default());
        let root = Value::Parameter(builder.add_parameter(bool_type(), ParameterKind::Value));
        let entry = builder.add_block();
        let body = builder.add_block();
        let exit = builder.add_block();
        let [a, b] = [(); 2].map(|()| {
            builder
                .append_operation(entry, Operation::alloca(span, bool_type()))
                .unwrap()
        });
        builder.set_terminator(entry, Terminator::goto(span, body));
        // The copy precedes the source's only write, which a later iteration would observe.
        builder.append_operation(body, Operation::memcpy(span, a.clone(), b.clone()));
        builder.append_operation(body, Operation::store(span, root, a));
        let read = builder
            .append_operation(body, Operation::load(span, b))
            .unwrap();
        builder.set_terminator(body, Terminator::cond_br(span, read, body, exit));
        builder.set_terminator(exit, Terminator::ret(span));
        let source = builder.finish_unverified();

        let forwarded = forward_stored_values(&source, env);
        let body = forwarded.as_ref().unwrap_or(&source).block(body);
        assert!(
            body.operations()
                .iter()
                .any(|operation| operation.kind == OperationKind::Memcpy),
            "the copy must stay"
        );
    }

    /// The unoptimized body of `name` in `src`.
    fn raw_body(session: &mut CompilerSession, src: &str, name: &str) -> Function {
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                src,
                "store_forward",
                Path::single_str("store_forward"),
            )
            .expect("test source must compile")
            .module_id;
        let function = session
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr(name))
            .unwrap_or_else(|| panic!("module has no `{name}`"));
        session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .expect("MIR must be prepared")
            .get(function)
            .expect("function must have a MIR body")
            .clone()
    }

    fn operations(function: &Function) -> impl Iterator<Item = &Operation> {
        function
            .blocks()
            .flat_map(|block| function.block(block).operations())
    }

    fn calls_through_a_place(function: &Function) -> usize {
        operations(function)
            .filter(|operation| {
                matches!(operation.kind, OperationKind::Call { .. })
                    && matches!(operation.operands[0], Value::Register(_))
            })
            .count()
    }

    /// A lambda capturing only its generic function's dictionaries is that function's evidence
    /// applied to it. The call through its cell calls the lambda directly at the closure's
    /// instantiation, and the cell, its drops and the closure's construction go.
    #[test]
    fn a_closure_of_evidence_alone_is_called_directly() {
        let mut session = CompilerSession::new();
        let source = raw_body(
            &mut session,
            "fn twice(x) { let add = |a, b| a + b; add(x, x) }",
            "twice",
        );
        assert_eq!(
            calls_through_a_place(&source),
            1,
            "the call through the closure"
        );
        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the call must be forwarded");
        verify_function(&forwarded, session.module_env());
        assert_eq!(calls_through_a_place(&forwarded), 0);
        let direct = operations(&forwarded)
            .find(|operation| match operation.operands.first() {
                Some(Value::Function(function)) => session
                    .expect_fresh_module(function.module)
                    .get_function_name_by_id(function.function)
                    .is_some_and(Module::is_generated_lambda_name),
                _ => false,
            })
            .expect("the lambda must be called directly");
        let OperationKind::Call { metadata, .. } = &direct.kind else {
            panic!("a direct call");
        };
        assert!(
            metadata
                .as_deref()
                .is_some_and(|metadata| metadata.instantiation.is_some()),
            "the call must record the closure's instantiation"
        );
        assert!(
            matches!(direct.operands[1], Value::Parameter(_)),
            "the evidence must precede the arguments"
        );
        assert!(
            operations(&forwarded).all(|operation| match operation.kind {
                OperationKind::BuildClosure { .. } => false,
                OperationKind::Drop { ty } => !ty.is_function(),
                _ => true,
            }),
            "the closure must be neither built nor dropped"
        );
    }

    /// A closure also passed on keeps its cell, which still owns its evidence: the call through it
    /// is direct, but its construction and drop stay, and forwarding again changes nothing.
    #[test]
    fn a_closure_of_evidence_alone_passed_on_keeps_its_drop() {
        let mut session = CompilerSession::new();
        let source = raw_body(
            &mut session,
            "fn apply(f, x) { f(x, x) } fn twice(x) { let add = |a, b| a + b; add(x, x) + apply(add, x) }",
            "twice",
        );
        let forwarded = forward_stored_values(&source, session.module_env())
            .expect("the call must be forwarded");
        verify_function(&forwarded, session.module_env());
        assert!(
            operations(&forwarded)
                .any(|operation| matches!(operation.kind, OperationKind::BuildClosure { .. })),
            "the closure must still be built"
        );
        assert!(
            operations(&forwarded).any(
                |operation| matches!(operation.kind, OperationKind::Drop { ty } if ty.is_function())
            ),
            "the closure must still be dropped"
        );
        assert!(
            forward_stored_values(&forwarded, session.module_env()).is_none(),
            "a retained drop alone is no progress"
        );
    }
}
