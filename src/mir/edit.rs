// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! The mutable form of a MIR function, in which a pass edits it.
//!
//! A canonical [`Function`] is immutable, and [`FunctionBuilder`](crate::mir::builder::FunctionBuilder)
//! builds one from nothing — the right shape for lowering, the wrong one for a pass, which starts
//! from a function that already exists and changes part of it. Rebuilding through the builder makes
//! a pass reconstruct what it did not touch, and renumbers every result identity in the process.
//!
//! [`FunctionEdit`] is the editable form instead: it owns a decomposed function, exposes its blocks
//! for mutation, and restores canonical form when it is finished. [`finish`](FunctionEdit::finish)
//! also verifies a body that crosses a trust boundary; the optimization pipeline uses
//! [`finish_unverified`](FunctionEdit::finish_unverified) between its own passes and verifies every
//! final artifact once before installation. In between, the function may be inconsistent — that is
//! the point of having a separate type for it.
//!
//! **Identities are stable across an edit.** A [`ValueId`](mir::ValueId) survives editing, and new
//! ones are allocated beyond the highest already in use, so an analysis keyed on value identity
//! stays valid from one pass to the next and an identity edit is genuinely the identity. That costs
//! nothing: the verifier and the interpreter only ever use a `ValueId` as a map key, never as an
//! index. [`BlockId`] is different — it indexes the block table — so blocks stay dense, and the
//! operations that renumber them
//! ([`remove_unreachable_blocks`](FunctionEdit::remove_unreachable_blocks),
//! [`reorder_blocks_in_reverse_postorder`](FunctionEdit::reorder_blocks_in_reverse_postorder) and
//! [`merge_blocks_into_predecessors`](FunctionEdit::merge_blocks_into_predecessors)) are explicit
//! and run on request.
//!
//! The optimization hook verifies every final body, including those no pass changed, which checks
//! the identity property at corpus scale without repeating whole-function verification after every
//! internal rewrite.
#![allow(dead_code)]

use std::{collections::VecDeque, iter::once, mem};

use rustc_hash::{FxHashMap, FxHashSet};
use ustr::Ustr;

#[cfg(any(debug_assertions, test))]
use crate::mir::verify::verify_function;
use crate::{
    hir::value::LiteralValue,
    mir::{
        self, BasicBlock, BlockId, DebugLocation, Function, Operation, OperationResult, Parameter,
        ParameterId, ParameterKind, ValueId,
        function::FunctionParts,
        role::ValueRoles,
        site::OperationSite,
        terminator::{Terminator, TerminatorKind},
        value::{Constant, ConstantId, ConstantPool},
    },
    module::{
        FunctionId, ModuleEnv,
        id::{Id, IdVec},
    },
    types::r#type::{CallResultConvention, Type},
};

/// A basic block being edited: the same content as a [`BasicBlock`], with its parts exposed.
pub(crate) struct EditBlock {
    pub operations: Vec<Operation>,
    pub terminator: Terminator,
}

/// A MIR function in editable form. See the module documentation.
pub(crate) struct FunctionEdit {
    name: Ustr,
    result_convention: CallResultConvention,
    direct_result_type: Option<Type>,
    parameters: IdVec<ParameterId, Parameter>,
    constants: ConstantPool,
    blocks: IdVec<BlockId, EditBlock>,
    /// One past the highest result identity in use, so fresh identities never collide with an
    /// existing one — including one whose defining operation has just been removed.
    next_value_index: usize,
}

impl FunctionEdit {
    pub(crate) fn name(&self) -> Ustr {
        self.name
    }

    /// Opens `func` for editing.
    pub(crate) fn new(func: Function) -> Self {
        let next_value_index = func
            .blocks()
            .flat_map(|block_id| {
                let block = func.block(block_id);
                let terminator_result = match &block.terminator().kind {
                    TerminatorKind::Invoke { operation, .. } => operation.result_id(),
                    _ => None,
                };
                block
                    .operations()
                    .iter()
                    .filter_map(Operation::result_id)
                    .chain(terminator_result)
                    .collect::<Vec<_>>()
            })
            .map(|id| id.as_index() + 1)
            .max()
            .unwrap_or(0);

        let FunctionParts {
            name,
            result_convention,
            direct_result_type,
            parameters,
            constants,
            blocks,
        } = func.into_parts();
        let blocks = blocks
            .into_iter()
            .map(|block| {
                let (operations, terminator) = block.into_parts();
                EditBlock {
                    operations,
                    terminator,
                }
            })
            .collect();
        Self {
            name,
            result_convention,
            direct_result_type,
            parameters,
            constants: ConstantPool::new(constants),
            blocks,
            next_value_index,
        }
    }

    pub(crate) fn parameters(&self) -> &IdVec<ParameterId, Parameter> {
        &self.parameters
    }

    /// Renames the function, for a pass that produces a new one from an existing body — a
    /// specialization, whose name says which original and which instantiation it came from.
    pub(crate) fn set_name(&mut self, name: Ustr) {
        self.name = name;
    }

    /// The parameters, for a pass that rewrites their types. Their count and kinds are the
    /// function's calling convention; changing those goes through [`Self::remove_parameters`],
    /// which renumbers the operands that name them.
    pub(crate) fn parameters_mut(&mut self) -> impl Iterator<Item = &mut Parameter> {
        self.parameters.iter_mut()
    }

    /// Removes the parameters `remove` selects, renumbering every remaining `Parameter` operand.
    ///
    /// **This narrows the function's calling convention**, so every call to it must lose the
    /// matching operands in the same edit round — a `Parameter` is bound positionally, and a caller
    /// that still passes a removed one would shift every argument after it. Nothing here can check
    /// that: a signature is edited one function at a time and the callers are other functions.
    ///
    /// Panics if a removed parameter is still named by an operand, which is what makes "this
    /// parameter is dead" a checked claim rather than the caller's assertion.
    pub(crate) fn remove_parameters(&mut self, mut remove: impl FnMut(&Parameter) -> bool) {
        let mut renumbered =
            IdVec::<ParameterId, Option<ParameterId>>::with_capacity(self.parameters.len());
        let mut retained = IdVec::with_capacity(self.parameters.len());
        for parameter in mem::take(&mut self.parameters) {
            let new_id = if remove(&parameter) {
                None
            } else {
                Some(retained.push(parameter))
            };
            renumbered.push(new_id);
        }
        self.parameters = retained;
        let name = self.name;
        self.visit_operands_mut(|operand| {
            if let mir::Value::Parameter(id) = operand {
                *id = renumbered[*id].unwrap_or_else(|| {
                    panic!(
                        "MIR function `{name}`: removed parameter @p{} is still used",
                        id.as_index()
                    )
                });
            }
        });
    }

    /// Makes a definition writing its result of type `ty` through its result parameter return it
    /// as a value instead: the parameter becomes a local, which each `return` reads and passes.
    pub(crate) fn return_result_as_value(&mut self, ty: Type) {
        let index = self
            .parameters
            .iter()
            .position(|parameter| parameter.kind == ParameterKind::Return)
            .expect("a definition returning through a place has a result parameter");
        let parameter = mir::Value::Parameter(ParameterId::from_index(index));
        let entry = self.entry();
        let span = self.blocks[entry].terminator.span;
        let mut alloca = Operation::alloca(span, ty);
        let slot = self
            .assign_new_result(&mut alloca)
            .expect("an alloca defines its place");
        self.visit_operands_mut(|operand| {
            if *operand == parameter {
                *operand = slot.clone();
            }
        });
        self.blocks[entry].operations.insert(0, alloca);
        self.remove_parameters(|parameter| parameter.kind == ParameterKind::Return);
        for index in self.blocks.ids() {
            let terminator = &self.blocks[index].terminator;
            if !matches!(terminator.kind, TerminatorKind::Return { value: None }) {
                continue;
            }
            let span = terminator.span;
            let mut load = Operation::load(span, slot.clone());
            let value = self
                .assign_new_result(&mut load)
                .expect("a load defines its value");
            let block = &mut self.blocks[index];
            block.operations.push(load);
            block.terminator = Terminator::ret_value(span, value);
        }
        self.direct_result_type = Some(ty);
    }

    /// Removes a zero-sized result parameter while preserving any body-local uses of its place.
    pub(crate) fn return_result_as_no_value(&mut self, ty: Type) {
        let Some(index) = self
            .parameters
            .iter()
            .position(|p| p.kind == ParameterKind::Return)
        else {
            return;
        };
        let parameter = mir::Value::Parameter(ParameterId::from_index(index));
        let span = self.blocks[self.entry()].terminator.span;
        let mut alloca = Operation::alloca(span, ty);
        let slot = self.assign_new_result(&mut alloca).unwrap();
        self.visit_operands_mut(|operand| {
            if *operand == parameter {
                *operand = slot.clone();
            }
        });
        self.remove_parameters(|p| p.kind == ParameterKind::Return);
        self.result_convention = CallResultConvention::NoValue;
        self.direct_result_type = Some(ty);
        let entry = self.entry();
        self.block_mut(entry).operations.insert(0, alloca);
    }

    /// The constant pool, for a pass that rewrites the *types* of existing entries. Adding one goes
    /// through [`Self::add_constant`], which dedups; removing one is [`Self::prune_constants`],
    /// which renumbers.
    pub(crate) fn constants_mut(&mut self) -> impl Iterator<Item = &mut Constant> {
        self.constants.table_mut().iter_mut()
    }

    pub(crate) fn constants(&self) -> &IdVec<ConstantId, Constant> {
        self.constants.table()
    }

    /// The roles of the body as it currently stands; see [`ValueRoles::derive`].
    pub(crate) fn value_roles(&self) -> ValueRoles {
        ValueRoles::derive_from_parts(
            &self.parameters,
            self.result_convention,
            self.constants.table(),
            self.blocks
                .iter()
                .map(|block| (block.operations.as_slice(), &block.terminator.kind)),
        )
    }

    pub(crate) fn constant(&self, id: ConstantId) -> &Constant {
        &self.constants.table()[id]
    }

    pub(crate) fn result_convention(&self) -> CallResultConvention {
        self.result_convention
    }

    pub(crate) fn set_result_convention(&mut self, convention: CallResultConvention) {
        self.result_convention = convention;
    }

    pub(crate) fn value_result(&self) -> Option<Type> {
        (self.result_convention == CallResultConvention::Value)
            .then_some(self.direct_result_type)
            .flatten()
    }

    pub(crate) fn blocks(&self) -> impl DoubleEndedIterator<Item = BlockId> + use<> {
        self.blocks.ids()
    }

    pub(crate) fn entry(&self) -> BlockId {
        assert!(!self.blocks.is_empty(), "an edited function has an entry");
        BlockId::from_index(0)
    }

    pub(crate) fn block(&self, block: BlockId) -> &EditBlock {
        &self.blocks[block]
    }

    pub(crate) fn block_mut(&mut self, block: BlockId) -> &mut EditBlock {
        &mut self.blocks[block]
    }

    /// The operation at `site`, an `invoke`'s operation taking the index past the block's
    /// operations.
    pub(crate) fn operation_mut(&mut self, site: OperationSite) -> &mut Operation {
        let block = self.block_mut(site.block);
        let index = site.index.as_index();
        if index < block.operations.len() {
            return &mut block.operations[index];
        }
        assert_eq!(
            index,
            block.operations.len(),
            "an operation site names an operation or the invoke terminator"
        );
        match &mut block.terminator.kind {
            TerminatorKind::Invoke { operation, .. } => operation,
            _ => unreachable!("an operation site past the operations is the invoked one"),
        }
    }

    /// Appends an empty block, terminated by `terminator`.
    pub(crate) fn add_block(&mut self, terminator: Terminator) -> BlockId {
        self.blocks.push(EditBlock {
            operations: Vec::new(),
            terminator,
        })
    }

    /// Allocates a result identity for an operation this pass introduces.
    ///
    /// The caller assigns it with [`Operation::assign_result_id`], as the builder does; an
    /// operation that produces no result must not be given one.
    pub(crate) fn new_value(&mut self) -> ValueId {
        let id = ValueId::from_index(self.next_value_index);
        self.next_value_index += 1;
        id
    }

    /// Assign a fresh identity to a newly inserted result-producing operation.
    pub(crate) fn assign_new_result(&mut self, operation: &mut Operation) -> Option<mir::Value> {
        (operation.result() != OperationResult::Nothing).then(|| {
            let id = self.new_value();
            operation.assign_result_id(Some(id));
            mir::Value::Register(id)
        })
    }

    /// Appends an operation, assigning a fresh result identity if it produces a value.
    pub(crate) fn append_operation(
        &mut self,
        block: BlockId,
        mut operation: Operation,
    ) -> Option<mir::Value> {
        let result = self.assign_new_result(&mut operation);
        self.block_mut(block).operations.push(operation);
        result
    }

    /// Replace one operation with an already-linked operation sequence.
    pub(crate) fn replace_operation_sequence(
        &mut self,
        block: BlockId,
        index: usize,
        operations: impl IntoIterator<Item = Operation>,
    ) {
        self.blocks[block]
            .operations
            .splice(index..=index, operations);
    }

    /// Interns a constant, reusing an identical existing entry. Mirrors the builder's pool, so a
    /// constant added by a pass is indistinguishable from one the emitter produced.
    pub(crate) fn add_constant(
        &mut self,
        ty: Type,
        representation: LiteralValue,
        env: &ModuleEnv<'_>,
    ) -> ConstantId {
        debug_assert!(
            representation.has_representation_type_in(ty, env),
            "MIR constant representation does not match its declared type"
        );
        self.constants.intern(Constant { ty, representation })
    }

    /// Drops every block unreachable from the entry and renumbers the rest.
    ///
    /// This is the only operation that moves a [`BlockId`], and it is explicit because folding a
    /// `condbr` to a `goto` is what strands blocks: a pass decides when its own edits have settled.
    /// Identities of *values* are untouched.
    pub(crate) fn remove_unreachable_blocks(&mut self) {
        let mut reachable = FxHashSet::default();
        let mut worklist = vec![self.entry()];
        while let Some(block) = worklist.pop() {
            if !reachable.insert(block) {
                continue;
            }
            worklist.extend(self.block(block).terminator.successors());
        }
        if reachable.len() == self.blocks.len() {
            return;
        }

        let mut renumbered = FxHashMap::default();
        let mut next = 0usize;
        for block in self.blocks() {
            if reachable.contains(&block) {
                renumbered.insert(block, BlockId::from_index(next));
                next += 1;
            }
        }
        let mut retained = IdVec::with_capacity(next);
        for (id, mut block) in mem::take(&mut self.blocks).into_iter_enumerated() {
            if !reachable.contains(&id) {
                continue;
            }
            for target in successors_mut(&mut block.terminator) {
                *target = renumbered[target];
            }
            retained.push(block);
        }
        self.blocks = retained;
    }

    /// Reorders blocks into reverse postorder, keeping any unreachable block after them.
    ///
    /// A pass that appends a block can leave a *use* before the *definition* it names in block
    /// order. Dominance still holds — the definition's block dominates the use's — but block order
    /// is what MIR's own consumers walk: the verifier resolves an operation's result role from the
    /// role of its operand (a `load`'s type is its pointer's pointee), so it needs the definition to
    /// come first. Reverse postorder gives that for free, since a dominator always precedes what it
    /// dominates in one.
    ///
    /// Like [`remove_unreachable_blocks`](Self::remove_unreachable_blocks) this moves every
    /// [`BlockId`] and is therefore explicit; unlike it, nothing is dropped — an unreachable block
    /// keeps its relative position at the end, because removing it is a separate decision.
    pub(crate) fn reorder_blocks_in_reverse_postorder(&mut self) {
        let mut order = Vec::with_capacity(self.blocks.len());
        let mut visited = FxHashSet::default();
        let mut stack = vec![(self.entry(), 0usize)];
        visited.insert(self.entry());
        while let Some((block, next)) = stack.pop() {
            match self.block(block).terminator.successors().nth(next) {
                Some(successor) => {
                    stack.push((block, next + 1));
                    if visited.insert(successor) {
                        stack.push((successor, 0));
                    }
                }
                None => order.push(block),
            }
        }
        order.reverse();
        order.extend(self.blocks().filter(|block| !visited.contains(block)));
        if order
            .iter()
            .enumerate()
            .all(|(index, block)| block.as_index() == index)
        {
            return;
        }

        let mut renumbered = FxHashMap::default();
        for (index, block) in order.iter().enumerate() {
            renumbered.insert(*block, BlockId::from_index(index));
        }
        let mut previous: Vec<Option<EditBlock>> =
            mem::take(&mut self.blocks).into_iter().map(Some).collect();
        self.blocks = order
            .iter()
            .map(|block| {
                previous[block.as_index()]
                    .take()
                    .expect("each block is placed exactly once")
            })
            .collect();
        for block in &mut self.blocks {
            for target in successors_mut(&mut block.terminator) {
                *target = renumbered[target];
            }
        }
    }

    /// Merges every block that has a single predecessor into it, when that predecessor ends in an
    /// unconditional jump.
    ///
    /// Inlining manufactures exactly this shape and nothing else removes it. Splicing a callee
    /// always splits the call site's block — the operations after the call become a continuation —
    /// and joins the pieces with jumps, so a callee of one block arrives as *three*: the call's
    /// block, the callee's body, and the continuation, each edge a jump to a block no one else
    /// reaches. Every later round then walks all three, and the dataflow analysis pays per block.
    ///
    /// **Block order stays correct, and the argument is worth stating** because the verifier depends
    /// on it: it resolves an operation's result role from the role of its operand while walking
    /// blocks in index order, so a definition must *precede* its uses there, not merely dominate
    /// them. Merging moves the successor's operations earlier, to the predecessor's position, which
    /// could in principle overtake a definition they name. It cannot: the successor's only path from
    /// entry runs through the predecessor, so anything dominating the successor dominates the
    /// predecessor too, and therefore already precedes it. Nothing the merged operations name can
    /// live between the two.
    ///
    /// Emptied blocks are left unreachable and dropped by
    /// [`remove_unreachable_blocks`](Self::remove_unreachable_blocks), which is also what renumbers.
    /// Like the other structural operations this moves every [`BlockId`], so it is explicit.
    pub(crate) fn merge_blocks_into_predecessors(&mut self) {
        // Incoming *edges*, not distinct predecessors: a `condbr` whose arms share a target counts
        // twice, which correctly disqualifies that target.
        let mut incoming = vec![0usize; self.blocks.len()];
        for block in self.blocks() {
            for target in self.block(block).terminator.successors() {
                incoming[target.as_index()] += 1;
            }
        }
        let mut pending: VecDeque<BlockId> = self
            .blocks()
            .filter(|&predecessor| self.mergeable_successor(predecessor, &incoming).is_some())
            .collect();
        let mut merged_any = false;
        // A merge can expose another — a chain of jumps collapses one link at a time — so the
        // predecessor is reconsidered with the terminator it inherits. A queued predecessor may
        // meanwhile have been emptied by an earlier merge, hence the recheck here.
        while let Some(predecessor) = pending.pop_front() {
            let Some(successor) = self.mergeable_successor(predecessor, &incoming) else {
                continue;
            };
            let operations = mem::take(&mut self.blocks[successor].operations);
            let span = self.blocks[successor].terminator.span;
            // Leave the emptied block terminal. The predecessor's old edge to the successor
            // disappears, while every outgoing edge of the successor is transferred one-for-one
            // to the predecessor, so no other incoming count changes.
            let terminator = mem::replace(
                &mut self.blocks[successor].terminator,
                Terminator::ret(span),
            );
            let block = &mut self.blocks[predecessor];
            block.operations.extend(operations);
            block.terminator = terminator;
            debug_assert_eq!(incoming[successor.as_index()], 1);
            incoming[successor.as_index()] = 0;
            pending.push_back(predecessor);
            merged_any = true;
        }
        if merged_any {
            self.remove_unreachable_blocks();
        }
    }

    /// The successor `predecessor` may collapse into itself under the maintained edge counts.
    fn mergeable_successor(&self, predecessor: BlockId, incoming: &[usize]) -> Option<BlockId> {
        let TerminatorKind::Goto { target } = self.block(predecessor).terminator.kind else {
            return None;
        };
        // The entry block keeps its identity as the function's start, and a self-loop is not a
        // merge.
        if target == self.entry() || target == predecessor {
            return None;
        }
        (incoming[target.as_index()] == 1).then_some(target)
    }

    /// Drops constants no operand names any more, renumbering the rest.
    ///
    /// Like [`remove_unreachable_blocks`](Self::remove_unreachable_blocks) this is explicit rather
    /// than automatic: it moves every [`ConstantId`], so a pass asks for it once its edits have
    /// settled. Value identities are untouched.
    pub(crate) fn prune_constants(&mut self) {
        let mut used = FxHashSet::default();
        self.visit_operands(|operand| {
            if let mir::Value::Constant(id) = operand {
                used.insert(*id);
            }
        });
        if used.len() == self.constants.len() {
            return;
        }

        let mut renumbered = FxHashMap::default();
        let mut retained = IdVec::with_capacity(used.len());
        for (id, constant) in mem::take(&mut self.constants)
            .into_table()
            .into_iter_enumerated()
        {
            if used.contains(&id) {
                renumbered.insert(id, retained.push(constant));
            }
        }
        self.constants = ConstantPool::new(retained);
        self.visit_operands_mut(|operand| {
            if let mir::Value::Constant(id) = operand {
                *id = renumbered[id];
            }
        });
    }

    fn visit_operands(&self, mut visit: impl FnMut(&mir::Value)) {
        for block in &self.blocks {
            for operation in &block.operations {
                operation.operands.iter().for_each(&mut visit);
            }
            visit_terminator_operands(&block.terminator, &mut visit);
        }
    }

    pub(crate) fn visit_operands_mut(&mut self, mut visit: impl FnMut(&mut mir::Value)) {
        for block in &mut self.blocks {
            for operation in &mut block.operations {
                operation.operands.iter_mut().for_each(&mut visit);
            }
            visit_terminator_operands_mut(&mut block.terminator, &mut visit);
        }
    }

    /// Visits the span of every operation and terminator.
    pub(crate) fn visit_spans_mut(&mut self, mut visit: impl FnMut(&mut DebugLocation)) {
        for block in &mut self.blocks {
            for operation in &mut block.operations {
                visit(&mut operation.span);
            }
            visit(&mut block.terminator.span);
            if let TerminatorKind::Invoke { operation, .. } = &mut block.terminator.kind {
                visit(&mut operation.span);
            }
        }
    }

    /// Visits every function the body names, wherever it names it.
    ///
    /// Both halves are needed and neither subsumes the other: a callee arrives as an operand, while
    /// `build_closure` carries its function in the operation *kind*. Renumbering a module's
    /// function table has to reach both.
    pub(crate) fn visit_function_ids_mut(&mut self, mut visit: impl FnMut(&mut FunctionId)) {
        let visit = &mut visit;
        self.visit_operands_mut(|operand| {
            if let mir::Value::Function(id) = operand {
                visit(id);
            }
        });
        for block in &mut self.blocks {
            for operation in &mut block.operations {
                operation.kind.visit_function_ids_mut(&mut *visit);
            }
            if let TerminatorKind::Invoke { operation, .. } = &mut block.terminator.kind {
                operation.kind.visit_function_ids_mut(&mut *visit);
            }
        }
    }

    /// Restores canonical form and verifies every MIR invariant in debug and test builds — the same
    /// boundary check [`FunctionBuilder::finish`](crate::mir::builder::FunctionBuilder::finish)
    /// performs.
    pub(crate) fn finish(self, env: ModuleEnv<'_>) -> Function {
        let function = self.finish_unverified();
        #[cfg(any(debug_assertions, test))]
        verify_function(&function, env);
        #[cfg(not(any(debug_assertions, test)))]
        let _ = env;
        function
    }

    /// Restores canonical form without verifying the result.
    ///
    /// This is only for transitions between trusted optimization passes. A body produced this way
    /// must not be installed or executed before a later artifact boundary verifies it. Keeping the
    /// unchecked operation explicit prevents an ordinary builder, emitter, or generated raw body
    /// from accidentally bypassing verification.
    pub(in crate::mir) fn finish_unverified(self) -> Function {
        assert!(
            !self.blocks.is_empty(),
            "an edited function has no entry block"
        );
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| BasicBlock::new(block.operations, block.terminator))
            .collect();
        Function::new(
            self.name,
            self.result_convention,
            self.direct_result_type,
            self.parameters,
            self.constants.into_table(),
            blocks,
        )
    }
}

impl EditBlock {
    /// Replaces the operation at `index`, keeping its result identity if the replacement produces
    /// one. Returns the operation that was there.
    pub(crate) fn replace_operation(
        &mut self,
        index: usize,
        mut operation: Operation,
    ) -> Operation {
        let previous = &self.operations[index];
        if operation.result() != OperationResult::Nothing {
            operation.assign_result_id(previous.result_id());
        }
        mem::replace(&mut self.operations[index], operation)
    }
}

fn visit_terminator_operands(terminator: &Terminator, visit: &mut impl FnMut(&mir::Value)) {
    match &terminator.kind {
        TerminatorKind::Invoke { operation, .. } => operation.operands.iter().for_each(visit),
        TerminatorKind::CondBr { condition, .. } => visit(condition),
        TerminatorKind::SwitchVariant { tag, .. } => visit(tag),
        TerminatorKind::Yield { place, .. } => visit(place),
        TerminatorKind::Return { value } => value.iter().for_each(visit),
        TerminatorKind::Goto { .. }
        | TerminatorKind::PropagateError
        | TerminatorKind::EffectViolation
        | TerminatorKind::FailureDuringCleanup
        | TerminatorKind::InvariantFailure { .. } => {}
    }
}

fn visit_terminator_operands_mut(
    terminator: &mut Terminator,
    visit: &mut impl FnMut(&mut mir::Value),
) {
    match &mut terminator.kind {
        TerminatorKind::Invoke { operation, .. } => operation.operands.iter_mut().for_each(visit),
        TerminatorKind::CondBr { condition, .. } => visit(condition),
        TerminatorKind::SwitchVariant { tag, .. } => visit(tag),
        TerminatorKind::Yield { place, .. } => visit(place),
        TerminatorKind::Return { value } => value.iter_mut().for_each(visit),
        TerminatorKind::Goto { .. }
        | TerminatorKind::PropagateError
        | TerminatorKind::EffectViolation
        | TerminatorKind::FailureDuringCleanup
        | TerminatorKind::InvariantFailure { .. } => {}
    }
}

fn successors_mut(terminator: &mut Terminator) -> Vec<&mut BlockId> {
    match &mut terminator.kind {
        TerminatorKind::Goto { target } => vec![target],
        TerminatorKind::CondBr {
            then_target,
            else_target,
            ..
        } => vec![then_target, else_target],
        TerminatorKind::SwitchVariant { cases, default, .. } => cases
            .iter_mut()
            .map(|(_, target)| target)
            .chain(once(default))
            .collect(),
        TerminatorKind::Invoke { normal, error, .. } => vec![normal, error],
        TerminatorKind::Yield { resume, .. } => vec![resume],
        TerminatorKind::Return { .. }
        | TerminatorKind::PropagateError
        | TerminatorKind::EffectViolation
        | TerminatorKind::FailureDuringCleanup
        | TerminatorKind::InvariantFailure { .. } => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CompilerSession, Location, format::FormatWith, mir::builder::FunctionBuilder,
        std::math::int_type,
    };

    /// Building a small function whose entry branches to a block that a later edit strands.
    fn conditional(session: &CompilerSession) -> Function {
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("conditional".into(), Default::default());
        let entry = builder.add_block();
        let then_block = builder.add_block();
        let else_block = builder.add_block();

        let flag = builder
            .append_operation(entry, Operation::alloca(span, Type::primitive::<bool>()))
            .unwrap();
        let constant = builder.add_constant(
            Type::primitive::<bool>(),
            LiteralValue::new_native(true),
            &session.module_env(),
        );
        builder.append_operation(
            entry,
            Operation::store(span, mir::Value::Constant(constant), flag.clone()),
        );
        let condition = builder
            .append_operation(entry, Operation::load(span, flag))
            .unwrap();
        builder.set_terminator(
            entry,
            Terminator::cond_br(span, condition, then_block, else_block),
        );
        for block in [then_block, else_block] {
            builder.append_operation(block, Operation::alloca(span, int_type()));
            builder.set_terminator(block, Terminator::ret(span));
        }
        builder.finish(session.module_env())
    }

    /// The invariant the editor exists for: editing nothing changes nothing, byte for byte.
    #[test]
    fn an_empty_edit_is_the_identity() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let source = conditional(&session);
        let rendered = source.format_with(&env).to_string();

        let edited = FunctionEdit::new(source).finish(env);
        assert_eq!(edited.format_with(&env).to_string(), rendered);
    }

    #[test]
    fn fresh_values_do_not_collide_with_existing_ones() {
        let session = CompilerSession::new();
        let source = conditional(&session);
        let highest = source
            .blocks()
            .flat_map(|block| source.block(block).operations().iter())
            .filter_map(Operation::result_id)
            .map(|id| id.as_index())
            .max()
            .expect("the function defines values");

        let mut edit = FunctionEdit::new(source);
        assert_eq!(edit.new_value().as_index(), highest + 1);
        assert_eq!(edit.new_value().as_index(), highest + 2);
    }

    /// Folding a `condbr` into a `goto` strands a block; removing it renumbers targets and leaves
    /// value identities alone.
    #[test]
    fn removing_unreachable_blocks_renumbers_targets_only() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let source = conditional(&session);
        let live_value = source
            .block(BlockId::from_index(2))
            .operations()
            .first()
            .and_then(Operation::result_id)
            .expect("the else block defines a value");

        let mut edit = FunctionEdit::new(source);
        // Take the else branch unconditionally, stranding the then block.
        edit.block_mut(edit.entry()).terminator = Terminator::goto(span, BlockId::from_index(2));
        edit.remove_unreachable_blocks();

        assert_eq!(edit.blocks().count(), 2);
        // The surviving block kept its operation, and so its value identity.
        assert_eq!(
            edit.block(BlockId::from_index(1))
                .operations
                .first()
                .and_then(Operation::result_id),
            Some(live_value)
        );
        let finished = edit.finish(env);
        assert_eq!(finished.blocks().count(), 2);
    }

    /// Every link in a jump chain is initially queued. Merging the first link empties a block whose
    /// own queued entry then becomes stale, while exposing the next link on the original
    /// predecessor. The worklist must tolerate the former and still discover the latter.
    #[test]
    fn merging_a_jump_chain_handles_stale_and_new_candidates() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("jump_chain".into(), Default::default());
        let first = builder.add_block();
        let second = builder.add_block();
        let third = builder.add_block();
        let fourth = builder.add_block();
        builder.set_terminator(first, Terminator::goto(span, second));
        builder.set_terminator(second, Terminator::goto(span, third));
        builder.set_terminator(third, Terminator::goto(span, fourth));
        builder.set_terminator(fourth, Terminator::ret(span));
        let source = builder.finish(env);

        let mut edit = FunctionEdit::new(source);
        edit.merge_blocks_into_predecessors();
        let finished = edit.finish(env);

        assert_eq!(finished.blocks().count(), 1);
        assert!(matches!(
            finished.block(finished.entry()).terminator().kind,
            TerminatorKind::Return { .. }
        ));
    }

    #[test]
    fn a_constant_added_by_a_pass_is_interned() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let mut edit = FunctionEdit::new(conditional(&session));
        let existing = edit.add_constant(
            Type::primitive::<bool>(),
            LiteralValue::new_native(true),
            &env,
        );
        assert_eq!(existing.as_index(), 0, "an identical constant is reused");
        let fresh = edit.add_constant(int_type(), LiteralValue::new_native(7isize), &env);
        assert_eq!(fresh.as_index(), 1);
    }
}
