// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Where an addressor's returned place is rooted.
//!
//! `AddressorPlace` promises the place a subscript hands back is *caller-rooted* — that it outlives
//! the call — but not **which** of the caller's objects it points into. So nothing can reason that a
//! write through `array_index(a, i)`'s result is a write into `a`, nor, which is what a
//! common-subexpression elimination needs, that such a write cannot move `a`'s other elements.
//!
//! The missing fact is one number: the parameter the result is rooted in. It is **derived, not
//! declared** — a returned place traces back through `subfield`, `load` and nested addressor calls
//! to exactly one root, and if that root is not a parameter the accessor was already broken, since
//! its own frame ends at the return. Being derived, it can be recomputed and checked rather than
//! trusted.
//!
//! Host addressors and compiler intrinsics are the exception: their address computations have no
//! semantic MIR body to analyze. For example, `buffer_slot` declares
//! [`CallableDefinition::result_rooted_in`] as part of its intrinsic contract.
//!
use rustc_hash::{FxHashMap, FxHashSet};

use super::dataflow::{CallOperands, Root, call_operands};
use crate::{
    mir::{
        self, Function, FunctionBodies, Operation, OperationKind, ParameterId, ParameterKind,
        ValueId, const_eval::effects_allow_const_eval, role::ValueRoles,
        terminator::TerminatorKind,
    },
    module::{
        FunctionId, LocalFunctionId, ModuleEnv, ModuleId,
        id::{Id, IdVec},
    },
    types::r#type::{ArgumentId, CallResultConvention},
};

/// Which of a function's parameters its returned place points into.
///
/// Only meaningful for a function returning through `AddressorPlace`; anything else has no place to
/// be rooted anywhere.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ResultProvenance {
    /// The result points into the pointee of this visible argument.
    Argument(ArgumentId),
    /// Not derivable. Always sound to assume, and what every consumer must fall back to.
    Unknown,
}

/// Which part of what a root owns a place is in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Region {
    /// The storage of the root itself: a field, or a field of a field.
    Own,
    /// Storage that the root leads to, such as the elements of an array.
    Behind,
    /// One or the other.
    Either,
}

impl Region {
    /// The region, in a root, of a place that is in `self` of something that is in `base` of it.
    fn within(self, base: Self) -> Self {
        match (self, base) {
            (Self::Own, base) => base,
            (Self::Behind, _) | (Self::Either, Self::Behind) => Self::Behind,
            (Self::Either, Self::Own | Self::Either) => Self::Either,
        }
    }

    fn or(self, other: Self) -> Self {
        if self == other { self } else { Self::Either }
    }
}

/// The properties of one addressor needed by callers reasoning about its returned place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct AddressorSummary {
    pub(crate) provenance: ResultProvenance,
    /// Where in that argument the result is.
    pub(crate) region: Region,
    /// The call only computes an address: it has no environmental effects and does not mutate a
    /// visible argument on the way to returning it, and identical inputs select the same place
    /// until the own storage of the argument that it is in is mutated. `Fallible` is allowed.
    pub(crate) repeatable: bool,
}

impl AddressorSummary {
    pub(crate) const UNKNOWN: Self = Self {
        provenance: ResultProvenance::Unknown,
        region: Region::Either,
        repeatable: false,
    };
}

/// One module's cached addressor summaries, indexed like its function table.
#[derive(Clone, Default)]
pub(crate) struct AddressorSummaries {
    of: Vec<AddressorSummary>,
}

impl AddressorSummaries {
    /// Derives the summary of every function in `bodies`, callees before callers as `components`
    /// lists them.
    ///
    /// A component of more than one function is a recursive group, and its members are iterated to
    /// a fixpoint from `UNKNOWN` — the *conservative* start, so that a cycle which never resolves
    /// stays `UNKNOWN` rather than inventing a root for itself.
    /// `external` answers for a callee in another module, whose summary was computed when *that*
    /// module's artifacts were built — dependencies are always built first, so the answer is there.
    pub(crate) fn of_module(
        bodies: &FunctionBodies,
        components: &[Vec<LocalFunctionId>],
        module: ModuleId,
        env: ModuleEnv<'_>,
        external: &dyn Fn(FunctionId) -> AddressorSummary,
    ) -> Self {
        let mut of = vec![AddressorSummary::UNKNOWN; bodies.len()];

        for component in components {
            // One pass is enough for a function alone in its component: if it calls itself, stopping
            // there only leaves its summary less precise.
            let mut changed = true;
            while changed {
                changed = false;
                for &id in component {
                    let summary = match &bodies[id] {
                        Some(body) => summarize(body, module, &of, external),
                        // No body: a native, which declares the facts instead.
                        None => declared(id, env),
                    };
                    if summary != of[id.as_index()] {
                        of[id.as_index()] = summary;
                        changed = true;
                    }
                }
                if component.len() == 1 {
                    break;
                }
            }
        }
        Self { of }
    }

    pub(crate) fn summary(&self, id: LocalFunctionId) -> AddressorSummary {
        self.of
            .get(id.as_index())
            .copied()
            .unwrap_or(AddressorSummary::UNKNOWN)
    }
}

/// Where a place points. A write in [`Region::Behind`] its root changes an element, and leaves what
/// is computed from the own storage of the root, such as the places of the elements.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct PlaceOrigin {
    pub(crate) root: Root,
    /// Whether the place is named by a path from its root, not by what an addressor returned.
    pub(crate) structural: bool,
    pub(crate) region: Region,
}

#[derive(Default)]
pub(crate) struct PlaceOrigins {
    registers: FxHashMap<ValueId, PlaceOrigin>,
    /// Out-slots an addressor call filled, before the following `load` materializes the place.
    returned: FxHashMap<ValueId, PlaceOrigin>,
    single_writer_slots: FxHashSet<ValueId>,
}

impl PlaceOrigins {
    pub(crate) fn of(
        func: &Function,
        summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    ) -> PlaceOrigins {
        let mut origins = PlaceOrigins {
            single_writer_slots: single_writer_addressor_slots(func),
            ..Self::default()
        };
        // Canonical block order normally defines every operand before it is seen. Iterating to a
        // fixpoint also covers a place flowing through an unusual loop-shaped body without making
        // that ordering an analysis contract.
        let mut changed = true;
        while changed {
            changed = false;
            for block_id in func.blocks() {
                let block = func.block(block_id);
                for operation in block
                    .operations()
                    .iter()
                    .chain(match &block.terminator().kind {
                        TerminatorKind::Invoke { operation, .. } => Some(operation),
                        _ => None,
                    })
                {
                    changed |= origins.learn(operation, summary_of);
                }
            }
        }
        origins
    }

    pub(crate) fn origin_of(&self, value: &mir::Value) -> Option<PlaceOrigin> {
        match value {
            mir::Value::Parameter(id) => Some(PlaceOrigin {
                root: Root::Parameter(*id),
                structural: true,
                region: Region::Own,
            }),
            mir::Value::Register(id) => self.registers.get(id).copied(),
            _ => None,
        }
    }

    /// The referent owner recorded for an addressor's parsed result slot.
    pub(crate) fn returned_origin(&self, slot: &mir::Value) -> Option<PlaceOrigin> {
        let mir::Value::Register(id) = slot else {
            return None;
        };
        self.returned.get(id).copied()
    }

    fn learn(
        &mut self,
        operation: &Operation,
        summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    ) -> bool {
        let Some(result) = operation.result_id() else {
            return self.learn_call_result(operation, summary_of);
        };
        let origin = match &operation.kind {
            OperationKind::Alloca { .. }
            | OperationKind::AllocaPlace { .. }
            | OperationKind::RuntimeAlloc { .. }
            | OperationKind::DictEntry { .. }
            | OperationKind::SubscriptMember { .. } => Some(PlaceOrigin {
                root: Root::Alloca(result),
                structural: true,
                region: Region::Own,
            }),
            OperationKind::Subfield { .. }
            | OperationKind::AddressOffset { .. }
            | OperationKind::AddressOffsetPlace { .. } => self.origin_of(&operation.operands[0]),
            // A capture lives in the closure's environment, which the closure owns: any change
            // to the closure changes it, and it is read-only, so not structural storage.
            OperationKind::ClosureCapture { .. } => {
                self.origin_of(&operation.operands[0])
                    .map(|origin| PlaceOrigin {
                        root: origin.root,
                        structural: false,
                        region: Region::Behind,
                    })
            }
            OperationKind::Load => {
                self.returned_origin(&operation.operands[0])
                    .map(|origin| PlaceOrigin {
                        structural: false,
                        ..origin
                    })
            }
            _ => None,
        };
        let mut changed = origin
            .is_some_and(|origin| self.registers.insert(result, origin).as_ref() != Some(&origin));
        changed |= self.learn_call_result(operation, summary_of);
        changed
    }

    fn learn_call_result(
        &mut self,
        operation: &Operation,
        summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    ) -> bool {
        let Some(call) = addressor_call(operation) else {
            return false;
        };
        let mir::Value::Function(callee) = call.callee else {
            return false;
        };
        let summary = summary_of(*callee);
        let ResultProvenance::Argument(index) = summary.provenance else {
            return false;
        };
        let Some((argument, _)) = call.arguments.get(index.as_index()) else {
            return false;
        };
        let Some(origin) = self.origin_of(argument) else {
            return false;
        };
        let origin = PlaceOrigin {
            region: summary.region.within(origin.region),
            ..origin
        };
        let Some(mir::Value::Register(output)) = call.result else {
            return false;
        };
        if !self.single_writer_slots.contains(output) {
            return false;
        }
        self.returned.insert(*output, origin).as_ref() != Some(&origin)
    }
}

/// Parse the same addressor call shape for writer discovery, use validation and origin learning.
fn addressor_call(operation: &Operation) -> Option<CallOperands<'_>> {
    let OperationKind::Call { ty, .. } = &operation.kind else {
        return None;
    };
    if ty.result_convention != CallResultConvention::ADDRESSOR_PLACE {
        return None;
    }
    call_operands(operation)
}

/// Only private, single-writer pointer slots can have a function-wide referent origin. A slot's
/// own storage is distinct from the object named by its contents. Other writes, projected aliases
/// or escapes would need a flow-sensitive pointer analysis and deliberately remain unknown.
fn single_writer_addressor_slots(func: &Function) -> FxHashSet<ValueId> {
    let operations = || {
        func.blocks().flat_map(|block| {
            let block = func.block(block);
            block
                .operations()
                .iter()
                .chain(match &block.terminator().kind {
                    TerminatorKind::Invoke { operation, .. } => Some(operation),
                    _ => None,
                })
        })
    };
    let mut slots = FxHashMap::<ValueId, usize>::default();
    for operation in operations() {
        if let Some(call) = addressor_call(operation)
            && let Some(mir::Value::Register(slot)) = call.result
        {
            *slots.entry(*slot).or_default() += 1;
        }
    }
    let mut valid: FxHashSet<_> = slots
        .into_iter()
        .filter_map(|(slot, writers)| (writers == 1).then_some(slot))
        .collect();
    if valid.is_empty() {
        return valid;
    }
    let mut allocated = FxHashSet::default();
    for operation in operations() {
        if matches!(
            operation.kind,
            OperationKind::Alloca { .. } | OperationKind::AllocaPlace { .. }
        ) && let Some(id) = operation.result_id()
            && valid.contains(&id)
        {
            allocated.insert(id);
        }
        for (index, operand) in operation.operands.iter().enumerate() {
            let mir::Value::Register(id) = operand else {
                continue;
            };
            if !valid.contains(id) {
                continue;
            }
            let allowed = match &operation.kind {
                OperationKind::Load | OperationKind::Clear => index == 0,
                OperationKind::Call { .. } => {
                    index + 1 == operation.operands.len()
                        && addressor_call(operation)
                            .is_some_and(|call| call.result == Some(operand))
                }
                _ => false,
            };
            if !allowed {
                valid.remove(id);
            }
        }
    }
    for block in func.blocks() {
        let terminator = func.block(block).terminator();
        if !matches!(terminator.kind, TerminatorKind::Invoke { .. }) {
            for operand in terminator.operands() {
                if let mir::Value::Register(id) = operand {
                    valid.remove(id);
                }
            }
        }
    }
    valid.retain(|slot| allocated.contains(slot));
    valid
}

/// What a native declares about where its result points.
fn declared(id: LocalFunctionId, env: ModuleEnv<'_>) -> AddressorSummary {
    let Some(function) = env.current.get_function_by_id(id) else {
        return AddressorSummary::UNKNOWN;
    };
    AddressorSummary {
        provenance: function
            .definition
            .result_rooted_in
            .map_or(ResultProvenance::Unknown, ResultProvenance::Argument),
        // A repeatable native returns a place that can be written without changing what it computes
        // places from. Another may return a place in its argument.
        region: if function.definition.repeatable_addressor {
            Region::Behind
        } else {
            Region::Either
        },
        repeatable: function.definition.repeatable_addressor,
    }
}

/// The visible argument that MIR parameter `id` carries by place, if it carries one.
///
/// Hidden evidence comes first and is not an argument, and neither is `@ret`. A place in an argument
/// that the callee owns does not outlive the call. A root landing on any of these stays unknown.
fn argument_of(
    parameters: &IdVec<ParameterId, mir::Parameter>,
    id: ParameterId,
) -> Option<ArgumentId> {
    matches!(parameters.get(id)?.kind, ParameterKind::Place(_)).then(|| {
        let visible = |parameter: &&mir::Parameter| parameter.kind.is_visible();
        let before = &parameters.as_slice()[..id.as_index()];
        ArgumentId::from_index(before.iter().filter(visible).count())
    })
}

fn known_summaries<'a>(
    module: ModuleId,
    known: &'a [AddressorSummary],
    external: &'a dyn Fn(FunctionId) -> AddressorSummary,
) -> impl Fn(FunctionId) -> AddressorSummary + 'a {
    move |id| {
        if id.module == module {
            known
                .get(id.function.as_index())
                .copied()
                .unwrap_or(AddressorSummary::UNKNOWN)
        } else {
            external(id)
        }
    }
}

/// What `body` tells its callers about the place that it returns.
///
/// `known` has the summaries of the callees in this module that are already settled; `external`
/// answers for those in other modules.
fn summarize(
    body: &Function,
    module: ModuleId,
    known: &[AddressorSummary],
    external: &dyn Fn(FunctionId) -> AddressorSummary,
) -> AddressorSummary {
    if body.result_convention() != CallResultConvention::ADDRESSOR_PLACE {
        return AddressorSummary::UNKNOWN;
    }
    let summary_of = known_summaries(module, known, external);
    let origins = PlaceOrigins::of(body, &summary_of);
    let Some(returned) = returned_places(body) else {
        return AddressorSummary::UNKNOWN;
    };
    let argument_and_region = |place: &&mir::Value| {
        let origin = origins.origin_of(place)?;
        let Root::Parameter(id) = origin.root else {
            return None;
        };
        Some((argument_of(body.parameters(), id)?, origin.region))
    };
    // Every returned place must be in the same argument.
    let mut found = returned.iter().map(argument_and_region);
    let Some(Some((argument, mut region))) = found.next() else {
        return AddressorSummary::UNKNOWN;
    };
    for place in found {
        match place {
            Some((other, its_region)) if other == argument => region = region.or(its_region),
            _ => return AddressorSummary::UNKNOWN,
        }
    }
    AddressorSummary {
        provenance: ResultProvenance::Argument(argument),
        region,
        repeatable: returned.len() == 1 && is_repeatable(body, argument, &origins, &summary_of),
    }
}

/// The places that `body` stores in its result slot, or `None` if it uses the slot in another way,
/// and so may return any place.
fn returned_places(body: &Function) -> Option<Vec<&mir::Value>> {
    let mut returned = Vec::new();
    for block in body.blocks() {
        let block = body.block(block);
        let terminator = block.terminator();
        let invoked = match &terminator.kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        };
        for operation in block.operations().iter().chain(invoked) {
            for (index, operand) in operation.operands.iter().enumerate() {
                if is_result_slot(body, operand) {
                    if operation.kind != OperationKind::Store || index != 1 {
                        return None;
                    }
                    returned.push(&operation.operands[0]);
                }
            }
        }
        let operands = terminator.operands();
        if invoked.is_none() && operands.iter().any(|operand| is_result_slot(body, operand)) {
            return None;
        }
    }
    Some(returned)
}

fn is_result_slot(body: &Function, operand: &mir::Value) -> bool {
    matches!(
        operand,
        mir::Value::Parameter(id)
            if matches!(body.parameters()[*id].kind, ParameterKind::Return)
    )
}

/// Whether `body`, which returns a place in `result_argument`, only computes an address, and reads,
/// of its arguments, only the own storage of `result_argument`.
///
/// Callers take a repeated call to return the same place until that storage is written. A place
/// that depends on anything else, such as an index read from an element or from another argument,
/// can change without such a write. What is not known to be harmless is refused.
fn is_repeatable(
    body: &Function,
    result_argument: ArgumentId,
    origins: &PlaceOrigins,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> bool {
    let parameters = body.parameters();
    let roles = ValueRoles::derive(body);
    // The origin of a place, `Err` if it is not known, and `Ok(None)` for what is not a place.
    let origin_of = |operand: &mir::Value| {
        if let mir::Value::Parameter(id) = operand {
            match parameters[*id].kind {
                ParameterKind::Place(_) => {}
                ParameterKind::Value | ParameterKind::Dictionary => return Ok(None),
                ParameterKind::Owned | ParameterKind::Return => return Err(()),
            }
        }
        match origins.origin_of(operand) {
            Some(origin) => Ok(Some(origin)),
            None => match roles.get(operand, body.constants()).as_deref() {
                Some(role) if role.place_pointee_type().is_none() => Ok(None),
                _ => Err(()),
            },
        }
    };
    // Whether only own storage is read through `operand`, and of no other argument.
    let may_read = |operand: &mir::Value| match origin_of(operand) {
        Ok(None) => true,
        Ok(Some(origin)) => {
            origin.region == Region::Own
                && match origin.root {
                    Root::Parameter(id) => argument_of(parameters, id) == Some(result_argument),
                    _ => true,
                }
        }
        Err(()) => false,
    };
    // Whether nothing of an argument can be reached through `operand`. No argument can be reached
    // through a local, as stores keep the addresses of arguments out of them.
    let leads_to_no_argument = |operand: &mir::Value| match origin_of(operand) {
        Ok(None) => true,
        Ok(Some(origin)) => {
            origin.region == Region::Own && !matches!(origin.root, Root::Parameter(_))
        }
        Err(()) => false,
    };
    let allowed = |operation: &Operation| match &operation.kind {
        // These compute an address, and read nothing through it.
        OperationKind::Subfield { .. }
        | OperationKind::AddressOffset { .. }
        | OperationKind::AddressOffsetPlace { .. } => true,
        // This returns the place.
        OperationKind::Store if is_result_slot(body, &operation.operands[1]) => true,
        OperationKind::Load
        | OperationKind::CompareEqual
        | OperationKind::ExtractTag
        | OperationKind::ExtractPayloadIndirection
        | OperationKind::IsInitialized => operation.operands.iter().all(may_read),
        OperationKind::Call { ty, .. } => {
            effects_allow_const_eval(ty.effects())
                && match addressor_call(operation) {
                    // A repeatable callee does not write, and reads only the own storage of the
                    // argument its result is in.
                    Some(call) => {
                        matches!(call.callee, mir::Value::Function(callee) if summary_of(*callee).repeatable)
                            && call
                                .result
                                .is_some_and(|slot| origins.returned_origin(slot).is_some())
                            && operation.operands.iter().all(may_read)
                    }
                    // Another callee could read or write anything that an argument leads to.
                    None => operation.operands.iter().all(leads_to_no_argument),
                }
        }
        // These work on locals only.
        OperationKind::Alloca { .. }
        | OperationKind::AllocaPlace { .. }
        | OperationKind::RuntimeAlloc { .. }
        | OperationKind::RuntimeDealloc
        | OperationKind::DictEntry { .. }
        | OperationKind::BuildDictionary { .. }
        | OperationKind::DictParent { .. }
        | OperationKind::SubscriptMember { .. }
        | OperationKind::BuildSubscriptEvidence { .. }
        | OperationKind::BuildSubscript { .. }
        | OperationKind::CloneSubscriptEnv { .. }
        | OperationKind::DropSubscriptEnv
        | OperationKind::BorrowSubscriptMember { .. }
        | OperationKind::Variant { .. }
        | OperationKind::BuildArray { .. }
        | OperationKind::PayloadStorageIsIndirect
        | OperationKind::Store
        | OperationKind::Clear
        | OperationKind::Memcpy
        | OperationKind::Move
        | OperationKind::Replace
        | OperationKind::MoveBytes { .. }
        | OperationKind::MoveRange { .. }
        | OperationKind::StackSave
        | OperationKind::StackRestore
        | OperationKind::CheckCallDepth
        | OperationKind::CheckFuel
        | OperationKind::Clone { .. }
        | OperationKind::Drop { .. }
        | OperationKind::DropInitialized { .. }
        | OperationKind::BuildClosure { .. }
        | OperationKind::CloneClosureEnv { .. }
        | OperationKind::DropClosureEnv
        | OperationKind::ClosureCapture { .. } => {
            operation.operands.iter().all(leads_to_no_argument)
        }
        OperationKind::Project { .. }
        | OperationKind::EndProject
        | OperationKind::BlackBox { .. } => false,
    };
    body.blocks().all(|block| {
        let block = body.block(block);
        let invoked = match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        };
        block.operations().iter().chain(invoked).all(allowed)
    })
}

#[cfg(test)]
mod tests {
    use ustr::ustr;

    use super::*;
    use crate::{
        CompilerSession, ExecutionTarget, Location, MirOptimization,
        compiler::ensure_mir_artifacts,
        hir::{function::ArgConvention, value::LiteralValue},
        mir::pass::call_graph::CallGraph,
        mir::{
            Operation, builder::FunctionBuilder, edit::FunctionEdit, terminator::Terminator,
            verify::verify_function,
        },
        module::{LocalSubscriptId, Path, SubscriptId},
        std::math::int_type,
        types::r#type::{SubscriptType, Type},
    };

    /// Compiles `src`, changes the body of its function `name` with `change`, and summarizes it.
    fn summary_of_changed(
        src: &str,
        name: &str,
        change: impl Fn(&Function, &mut FunctionEdit),
    ) -> AddressorSummary {
        let mut session = CompilerSession::new();
        session.set_allow_experimental(true);
        let module = session
            .compile_for(
                ExecutionTarget::Mir,
                src,
                "test",
                Path::single_str("changed"),
            )
            .expect("the test source must compile")
            .module_id;
        let fresh = session.expect_fresh_module(module);
        let function = fresh
            .def_table
            .iter()
            .find_map(|(def, defined)| {
                defined
                    .filter(|defined| defined.starts_with(name))
                    .and_then(|_| def.kind.as_function().copied())
            })
            .expect("the source defines the subscript");
        let summary_of = |id: FunctionId| {
            session
                .mir_artifacts_for(id.module, MirOptimization::Disabled)
                .expect("raw MIR must be prepared")
                .addressor_summary(id.module, id.function)
        };
        let body = session
            .mir_artifacts_for(module, MirOptimization::Disabled)
            .expect("raw MIR must be prepared")
            .get(function)
            .expect("the subscript has a body");
        let mut edit = FunctionEdit::new(body.clone());
        change(body, &mut edit);
        let changed = edit.finish_unverified();
        verify_function(&changed, session.modules().env_for(fresh));
        summarize(&changed, module, &[], &summary_of)
    }

    /// Adds to `edit` a local slot for the address of an `int`, and what stores `address` in it.
    fn spill(edit: &mut FunctionEdit, address: mir::Value) -> (mir::Value, [Operation; 2]) {
        let span = Location::new_synthesized();
        let mut alloca = Operation::alloca_place(span, int_type());
        let slot = edit
            .assign_new_result(&mut alloca)
            .expect("an allocation has a result");
        let store = Operation::store(span, address, slot.clone());
        (slot, [alloca, store])
    }

    /// Compiles `src`, keeps in a local slot the address that `operand_of` finds in an operation of
    /// its function `name`, and uses what is read back from that slot instead. The result tells
    /// whether the changed body is repeatable.
    fn spilled_is_repeatable(
        src: &str,
        name: &str,
        operand_of: impl Fn(&Function, &Operation) -> Option<usize>,
    ) -> bool {
        let summary = summary_of_changed(src, name, |body, edit| {
            let entry = body.entry();
            let operations = body.block(entry).operations();
            let (index, position) = operations
                .iter()
                .enumerate()
                .find_map(|(index, operation)| Some((index, operand_of(body, operation)?)))
                .expect("the body uses the address");
            let (slot, spilling) = spill(edit, operations[index].operands[position].clone());
            let mut load = Operation::load(Location::new_synthesized(), slot);
            let reloaded = edit
                .assign_new_result(&mut load)
                .expect("a load has a result");
            let operations = &mut edit.block_mut(entry).operations;
            operations[index].operands[position] = reloaded;
            operations.splice(index..index, spilling.into_iter().chain([load]));
        });
        assert_eq!(
            summary.provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER),
            "the result is in the array"
        );
        summary.repeatable
    }

    /// The address that a call wrote in a local slot may have been replaced.
    #[test]
    fn an_overwritten_address_slot_is_unknown() {
        let summary = |overwrite: bool| {
            summary_of_changed(
                "subscript pick(a: &mut [int], b: &mut int) -> int { ref mut { return a[0] } }",
                "pick::ref_mut",
                |body, edit| {
                    if !overwrite {
                        return;
                    }
                    let other =
                        mir::Value::Parameter(ParameterId::from_index(body.parameters().len() - 2));
                    let returned = returned_places(body).expect("the body only stores its result");
                    let (block, index, slot) = body
                        .blocks()
                        .find_map(|block| {
                            let operations = body.block(block).operations();
                            let index = operations.iter().position(|operation| {
                                operation.kind == OperationKind::Load
                                    && operation.result_id().map(mir::Value::Register).as_ref()
                                        == Some(returned[0])
                            })?;
                            Some((block, index, operations[index].operands[0].clone()))
                        })
                        .expect("the body loads the address that it returns");
                    let (other_slot, spilling) = spill(edit, other);
                    let copy = Operation::memcpy(Location::new_synthesized(), other_slot, slot);
                    edit.block_mut(block)
                        .operations
                        .splice(index..index, spilling.into_iter().chain([copy]));
                },
            )
        };
        assert!(summary(false).repeatable);
        assert_eq!(summary(true), AddressorSummary::UNKNOWN);
    }

    /// Builds an addressor of two arguments: `fill` gets its body, the two, a local slot for an
    /// address, and the result slot.
    fn summary_of_two(
        fill: impl Fn(&mut FunctionBuilder, mir::BlockId, [mir::Value; 4]),
    ) -> AddressorSummary {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let mut function =
            FunctionBuilder::new(ustr("pick"), CallResultConvention::ADDRESSOR_PLACE);
        let [first, second] = [(); 2].map(|()| {
            mir::Value::Parameter(
                function.add_parameter(int_type(), ParameterKind::Place(ArgConvention::MutableRef)),
            )
        });
        let result =
            mir::Value::Parameter(function.add_parameter(int_type(), ParameterKind::Return));
        let block = function.add_block();
        let slot = function
            .append_operation(block, Operation::alloca_place(span, int_type()))
            .unwrap();
        fill(&mut function, block, [first, second, slot, result]);
        function.set_terminator(block, Terminator::ret(span));
        let body = function.finish_unverified();
        verify_function(&body, session.module_env());
        summarize(&body, ModuleId::from_index(0), &[], &|_| {
            AddressorSummary::UNKNOWN
        })
    }

    /// The result slot, once stored to, can be changed by another operation.
    #[test]
    fn a_result_slot_that_is_not_only_stored_to_is_unknown() {
        let span = Location::new_synthesized();
        let summary = |overwrite: bool| {
            summary_of_two(|function, block, [first, second, slot, result]| {
                function.append_operation(block, Operation::store(span, first, result.clone()));
                if overwrite {
                    function.append_operation(block, Operation::store(span, second, slot.clone()));
                    function.append_operation(block, Operation::memcpy(span, slot, result));
                }
            })
        };
        assert_eq!(
            summary(false).provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER)
        );
        assert_eq!(summary(true), AddressorSummary::UNKNOWN);
    }

    /// An argument that the callee owns is counted, and a place in it is not returned to callers.
    #[test]
    fn an_owned_argument_is_counted_but_roots_nothing() {
        let summary = |return_owned: bool| {
            let session = CompilerSession::new();
            let span = Location::new_synthesized();
            let mut function =
                FunctionBuilder::new(ustr("pick"), CallResultConvention::ADDRESSOR_PLACE);
            let owned = function.add_parameter(int_type(), ParameterKind::Owned);
            let place =
                function.add_parameter(int_type(), ParameterKind::Place(ArgConvention::MutableRef));
            let result = function.add_parameter(int_type(), ParameterKind::Return);
            let block = function.add_block();
            let returned = if return_owned { owned } else { place };
            function.append_operation(
                block,
                Operation::store(
                    span,
                    mir::Value::Parameter(returned),
                    mir::Value::Parameter(result),
                ),
            );
            function.append_operation(block, Operation::clear(span, mir::Value::Parameter(owned)));
            function.set_terminator(block, Terminator::ret(span));
            let body = function.finish_unverified();
            verify_function(&body, session.module_env());
            summarize(&body, ModuleId::from_index(0), &[], &|_| {
                AddressorSummary::UNKNOWN
            })
        };
        assert_eq!(
            summary(false).provenance,
            ResultProvenance::Argument(ArgumentId::from_index(1))
        );
        assert_eq!(summary(true), AddressorSummary::UNKNOWN);
    }

    /// Something could reach the argument through the local that has its address.
    #[test]
    fn keeping_the_address_of_an_argument_is_not_repeatable() {
        let span = Location::new_synthesized();
        let repeatable = |keep: bool| {
            summary_of_two(|function, block, [first, second, slot, result]| {
                if keep {
                    function.append_operation(block, Operation::store(span, second, slot));
                }
                function.append_operation(block, Operation::store(span, first, result));
            })
            .repeatable
        };
        assert!(repeatable(false));
        assert!(!repeatable(true));
    }

    /// A read through a place of unknown origin could be of anything.
    #[test]
    fn a_read_through_a_place_of_unknown_origin_is_not_repeatable() {
        assert!(!spilled_is_repeatable(
            "subscript pick(a: &mut [int], i: &mut int) -> int { ref mut { return a[i] } }",
            "pick::ref_mut",
            |body, operation| {
                let index =
                    mir::Value::Parameter(ParameterId::from_index(body.parameters().len() - 2));
                (operation.kind == OperationKind::Load)
                    .then(|| {
                        operation
                            .operands
                            .iter()
                            .position(|operand| *operand == index)
                    })
                    .flatten()
            },
        ));
    }

    /// A write through a place of unknown origin could change what selects the result.
    #[test]
    fn a_write_through_a_place_of_unknown_origin_is_not_repeatable() {
        assert!(!spilled_is_repeatable(
            "struct S { values: [int], i: int }
             subscript toggle(s: &mut S) -> int { ref mut { s.i = 1 - s.i; return s.values[s.i] } }",
            "toggle::ref_mut",
            |_, operation| (operation.kind == OperationKind::Store).then_some(1),
        ));
    }

    #[test]
    fn pointer_slot_storage_and_referent_owners_stay_distinct() {
        use super::{AddressorSummary, PlaceOrigins};
        use crate::format::FormatWith;
        use crate::{
            mir::{self, OperationKind, edit::FunctionEdit, verify::verify_function},
            module::FunctionId,
            types::r#type::CallResultConvention,
        };
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                "fn view(xs: [string], ys: [string]) -> int { len(xs[0]) + len(ys[0]) }",
                "slot_origins",
                Path::single_str("slot_origins"),
            )
            .unwrap()
            .module_id;
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir_module(module_id);
        let module = session.expect_fresh_module(module_id);
        let id = module.get_local_function_id(ustr("view")).unwrap();
        let body = session
            .mir_artifacts_for(module_id, MirOptimization::Enabled)
            .unwrap()
            .get(id)
            .unwrap();
        let summary_of = |callee: FunctionId| {
            session
                .mir_artifacts_for(callee.module, MirOptimization::Disabled)
                .map_or(AddressorSummary::UNKNOWN, |artifacts| {
                    artifacts.addressor_summary(callee.module, callee.function)
                })
        };
        let mut calls = Vec::new();
        for block in body.blocks() {
            for (index, operation) in body.block(block).operations().iter().enumerate() {
                if matches!(&operation.kind, OperationKind::Call { ty, .. }
                    if ty.result_convention == CallResultConvention::ADDRESSOR_PLACE)
                {
                    calls.push((block, index, operation.operands.last().unwrap().clone()));
                }
            }
        }
        assert_eq!(
            calls.len(),
            2,
            "fixture needs two independently rooted addressors: {}",
            body.format_with(&session.modules().env_for(module))
        );
        let loads: Vec<_> = calls
            .iter()
            .map(|(_, _, slot)| {
                body.blocks()
                    .flat_map(|block| body.block(block).operations())
                    .find(|op| matches!(op.kind, OperationKind::Load) && op.operands[0] == *slot)
                    .unwrap()
                    .result_id()
                    .unwrap()
            })
            .collect();
        let origins = PlaceOrigins::of(body, &summary_of);
        for (index, ((_, _, slot), load)) in calls.iter().zip(&loads).enumerate() {
            assert!(matches!(
                origins.origin_of(slot).unwrap().root,
                Root::Alloca(_)
            ));
            let origin = origins.origin_of(&mir::Value::Register(*load)).unwrap();
            assert_eq!(
                origin.root,
                Root::Parameter(mir::ParameterId::from_index(index))
            );
            assert!(!origin.structural);
        }
        // Both calls can validly reuse one pointer slot. Its contents then have no single owner.
        let mut edit = FunctionEdit::new(body.clone());
        let (block, index, _) = &calls[1];
        *edit.block_mut(*block).operations[*index]
            .operands
            .last_mut()
            .unwrap() = calls[0].2.clone();
        for block in edit.blocks().collect::<Vec<_>>() {
            for op in &mut edit.block_mut(block).operations {
                if matches!(op.kind, OperationKind::Load) && op.operands[0] == calls[1].2 {
                    op.operands[0] = calls[0].2.clone();
                }
            }
        }
        let changed = edit.finish_unverified();
        verify_function(&changed, session.modules().env_for(module));
        let origins = PlaceOrigins::of(&changed, &summary_of);
        for load in loads {
            assert!(origins.origin_of(&mir::Value::Register(load)).is_none());
        }
    }

    /// Provenance over a compiled module, plus a lookup from source name to local id.
    fn provenance_of(src: &str) -> (AddressorSummaries, impl Fn(&str) -> LocalFunctionId) {
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                src,
                "test",
                Path::single_str("provenance"),
            )
            .expect("the test source must compile")
            .module_id;
        let provenances = {
            let modules = session.raw_modules();
            let module = session.expect_fresh_module(module_id);
            let artifacts = session
                .mir_artifacts_for(module_id, MirOptimization::Disabled)
                .expect("raw MIR must be prepared");
            let components =
                CallGraph::of_module(artifacts.bodies(), module).components_callees_first();
            AddressorSummaries::of_module(
                artifacts.bodies(),
                &components,
                module_id,
                ModuleEnv::new(module, modules),
                &|_| AddressorSummary::UNKNOWN,
            )
        };
        // Generated members carry a `#subscript:` hash, so a prefix match is what names them.
        let lookup = move |name: &str| {
            let module = session.expect_fresh_module(module_id);
            module
                .get_local_function_id(ustr(name))
                .or_else(|| {
                    module.def_table.iter().find_map(|(def, defined)| {
                        defined
                            .filter(|defined| defined.starts_with(name))
                            .and_then(|_| def.kind.as_function().copied())
                    })
                })
                .unwrap_or_else(|| panic!("no function named {name}"))
        };
        (provenances, lookup)
    }

    /// The base case: the accessor hands back a field of its receiver.
    #[test]
    fn an_addressor_is_rooted_in_its_receiver() {
        let (provenances, id) = provenance_of(
            "struct Pair { a: int, b: int }\n\
             subscript first(p: &mut Pair, i: int) -> int { ref mut { return p.a } }",
        );
        assert_eq!(
            provenances.summary(id("first::ref_mut")).provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER),
            "the place is a field of parameter 0"
        );
    }

    /// The case the whole analysis exists for, and the one that needs the call graph: over the
    /// standard library, the members of `array_index` root in their array — but only by way of
    /// `buffer_slot`, an intrinsic which *declares* its own root. One derived link on top of one
    /// declared one.
    #[test]
    fn a_nested_addressor_inherits_the_root_through_the_callee() {
        let session = CompilerSession::new();
        let (std_id, _) = session
            .modules()
            .get_by_path(&Path::single_str("std"))
            .expect("the standard library is always registered");
        ensure_mir_artifacts(session.raw_modules(), std_id);
        let modules = session.raw_modules();
        let module = session.expect_fresh_module(std_id);
        let artifacts = session
            .mir_artifacts_for(std_id, MirOptimization::Disabled)
            .expect("std raw MIR must be prepared");
        let components =
            CallGraph::of_module(artifacts.bodies(), module).components_callees_first();
        let provenances = AddressorSummaries::of_module(
            artifacts.bodies(),
            &components,
            std_id,
            ModuleEnv::new(module, modules),
            &|_| AddressorSummary::UNKNOWN,
        );

        let named = |name: &str| {
            module
                .def_table
                .iter()
                .find_map(|(def, defined)| {
                    defined
                        .filter(|defined| defined.starts_with(name))
                        .and_then(|_| def.kind.as_function().copied())
                })
                .unwrap_or_else(|| panic!("std has no `{name}`"))
        };
        assert_eq!(
            provenances
                .summary(named("buffer_slot::ref_mut"))
                .provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER),
            "the native declares its root"
        );
        assert!(
            provenances
                .summary(named("buffer_slot::ref_mut"))
                .repeatable,
            "the native also declares its stable address computation"
        );
        for member in ["array_index::ref#", "array_index::mut#"] {
            let summary = provenances.summary(named(member));
            assert_eq!(
                summary.provenance,
                ResultProvenance::Argument(ArgumentId::RECEIVER),
                "and the accessor above it derives the same root through it"
            );
            assert!(
                summary.repeatable,
                "array indexing inherits stable address computation through buffer_slot"
            );
        }
    }

    /// What storing the summaries buys: a user accessor wrapping `std`'s array indexing roots in
    /// its own array, which needs `std`'s answer read back rather than recomputed. Asked through
    /// `MirArtifacts`, the way a consumer will ask.
    #[test]
    fn an_accessor_over_a_dependency_inherits_its_root() {
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                "subscript first(a: &mut [int]) -> int { ref mut { return a[0] } }",
                "test",
                Path::single_str("provenance"),
            )
            .expect("the test source must compile")
            .module_id;
        let module = session.expect_fresh_module(module_id);
        let id = module
            .def_table
            .iter()
            .find_map(|(def, defined)| {
                defined
                    .filter(|defined| defined.starts_with("first::ref_mut"))
                    .and_then(|_| def.kind.as_function().copied())
            })
            .expect("the module defines `first`");
        let artifacts = session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .expect("raw MIR must be prepared");
        assert_eq!(
            artifacts.addressor_summary(module_id, id).provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER),
            "the root must come through std's `array_index`, whose summary is stored"
        );
    }

    /// A function that returns a value rather than a place has nowhere to be rooted.
    #[test]
    fn a_value_returning_function_has_no_provenance() {
        let (provenances, id) = provenance_of("fn double(x: int) -> int { x + x }");
        assert_eq!(
            provenances.summary(id("double")).provenance,
            ResultProvenance::Unknown
        );
    }

    #[test]
    fn an_addressor_that_mutates_its_receiver_is_not_repeatable() {
        let (provenances, id) = provenance_of(
            "struct Pair { flag: bool, a: int, b: int }\n\
             subscript chosen(p: &mut Pair) -> int {\n\
                 ref mut {\n\
                     p.flag = not p.flag;\n\
                     if p.flag { return p.a } else { return p.b }\n\
                 }\n\
             }",
        );
        let summary = provenances.summary(id("chosen::ref_mut"));
        assert_eq!(
            summary.provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER)
        );
        assert!(
            !summary.repeatable,
            "AddressorPlace permits mutation; repeatability must be proved separately"
        );
    }

    #[test]
    fn deallocating_through_an_argument_makes_an_addressor_nonrepeatable() {
        let build = |deallocate| {
            let session = CompilerSession::new();
            let env = session.module_env();
            let span = Location::new_synthesized();
            let mut function =
                FunctionBuilder::new(ustr("addressor"), CallResultConvention::ADDRESSOR_PLACE);
            let argument =
                function.add_parameter(int_type(), ParameterKind::Place(ArgConvention::MutableRef));
            let result = function.add_parameter(int_type(), ParameterKind::Return);
            let zero = function.add_constant(int_type(), LiteralValue::new_native(0isize), &env);
            let block = function.add_block();
            if deallocate {
                let slot = function
                    .append_operation(
                        block,
                        Operation::address_offset_place(
                            span,
                            mir::Value::Parameter(argument),
                            mir::Value::Constant(zero),
                            int_type(),
                        ),
                    )
                    .unwrap();
                let pointer = function
                    .append_operation(block, Operation::load(span, slot))
                    .unwrap();
                function.append_operation(block, Operation::runtime_dealloc(span, pointer));
            }
            function.append_operation(
                block,
                Operation::store(
                    span,
                    mir::Value::Parameter(argument),
                    mir::Value::Parameter(result),
                ),
            );
            function.set_terminator(block, Terminator::ret(span));
            function.finish_unverified()
        };

        let repeatable = |body: &Function| {
            summarize(body, ModuleId::from_index(0), &[], &|_| {
                AddressorSummary::UNKNOWN
            })
            .repeatable
        };
        assert!(repeatable(&build(false)));
        assert!(!repeatable(&build(true)));
    }

    #[test]
    fn capturing_an_argument_in_subscript_evidence_makes_an_addressor_nonrepeatable() {
        let span = Location::new_synthesized();
        let subscript_ty =
            Type::subscript_type(SubscriptType::new(vec![], Type::unit(), None, None));
        let mut function =
            FunctionBuilder::new(ustr("addressor"), CallResultConvention::ADDRESSOR_PLACE);
        let argument =
            function.add_parameter(int_type(), ParameterKind::Place(ArgConvention::MutableRef));
        let result = function.add_parameter(int_type(), ParameterKind::Return);
        let block = function.add_block();
        function.append_operation(
            block,
            Operation::build_subscript_evidence(
                span,
                mir::Value::Subscript(SubscriptId::new(
                    ModuleId::from_index(0),
                    LocalSubscriptId::from_index(0),
                )),
                vec![mir::Value::Parameter(argument)],
                subscript_ty,
            ),
        );
        function.append_operation(
            block,
            Operation::store(
                span,
                mir::Value::Parameter(argument),
                mir::Value::Parameter(result),
            ),
        );
        function.set_terminator(block, Terminator::ret(span));
        let body = function.finish_unverified();

        let summary = summarize(&body, ModuleId::from_index(0), &[], &|_| {
            AddressorSummary::UNKNOWN
        });
        assert!(!summary.repeatable);
    }

    #[test]
    fn a_conditional_addressor_is_not_assumed_stable_under_leaf_writes() {
        let (summaries, id) = provenance_of(
            "struct Pair { selector: bool, other: bool }\n\
             subscript chosen(p: &mut Pair) -> bool {\n\
                 ref mut {\n\
                     if p.selector { return p.selector } else { return p.other }\n\
                 }\n\
             }",
        );
        let summary = summaries.summary(id("chosen::ref_mut"));
        assert_eq!(
            summary.provenance,
            ResultProvenance::Argument(ArgumentId::RECEIVER)
        );
        assert!(
            !summary.repeatable,
            "writing the selected leaf can change which leaf the next call selects"
        );
    }
}
