// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Removal of dead proven-total calls and the storage scaffolding that folding leaves behind.
//!
//! Folding replaces `call f(a, b, ret)` with `store @cN to ret` or a constructive operation such as
//! `build_array`. That can leave the arguments' own construction and cleanup in place: correct,
//! since nothing reads them, but they still cost storage and writes at run time and bury the result
//! in noise when the MIR is read.
//!
//! This is **not** general dead-code elimination. Before storage cleanup, a backward use-count
//! worklist removes unused chains of concrete numeric calls explicitly classified as total and
//! speculatable, plus direct script calls whose raw-MIR summary proves they return. An empty effect
//! row is not sufficient: an arbitrary pure function may diverge.
//! The ordinary storage rule removes an `alloca` only when every use of it is as the destination of
//! a constant `store`. The wider cleanup additionally admits a non-owning operation result. Two
//! properties make those stores safe without a whole ownership analysis:
//!
//! - a constant is trivially copyable, so storing one creates no drop obligation;
//! - an admitted register's defining operation explicitly says its result requires no consuming
//!   use, excluding variants and owning closure construction. Deleting the store therefore cannot
//!   orphan a resource — which the verifier would reject, and which is the trap any wider rule
//!   falls into first.
//!
//! Unread `dict_entry` and `subfield` place derivations are also removed, as are unread
//! `build_dictionary` and `build_subscript_evidence`. They neither own a value nor have side
//! effects, and a linear use-count worklist handles chains such as an entry of a built dictionary.
//! After inlining, an unread concrete `TrivialCopy` result place and its complete write-only
//! subfield tree are removed together. Any observing use rejects the root, and an owned producer
//! is removed only when its declared consuming-use contract and representation make that safe.
//! A compiler-known `build_array`, bare function store, or semantic `clone` used only by its
//! matching drops is removed as one lifetime: deleting construction and cleanup together neither
//! leaks nor drops uninitialized storage. An exact same-block clone/drop pair is also removed when
//! the allocation has no observing or alias-producing use, even if later lifetimes reuse its cell.
//! This deliberately does not generalize to arbitrary resource producers.
//! Constants left unreferenced by removed stores are dropped from the pool with them.
//!
//! Any surviving use of an allocation — a `load`, a `subfield`, a call argument, or an unadmitted
//! register store — disqualifies that allocation. A drop is admitted only as part of one of the
//! complete lifetimes above. Widening the storage rule means proving the drop obligation is
//! discharged, and should happen only against the whole corpus.

#![allow(dead_code)]

use std::mem;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    dataflow::{self, ArgumentUse},
    known_callee::KnownCallees,
    site::OperationIndex,
};
use crate::{
    mir::{
        self, BlockId, Function, Operation, OperationKind,
        edit::FunctionEdit,
        role::{ValueRole, ValueRoles},
        terminator::TerminatorKind,
        value::ValueId,
    },
    module::{FunctionId, ModuleEnv, id::Id},
    types::{
        r#type::{CallResultConvention, Type},
        type_properties::concrete_type_is_trivial_copy,
    },
};

#[derive(Clone, Copy)]
struct DeadResultCandidate {
    block: BlockId,
    operation: OperationIndex,
}

/// Removes candidate operations once their result has only `dead_at(result)` remaining uses.
///
/// A direct result-producing operation, such as a call defining its result register, is dead at
/// zero uses. A call writing its result through an alloca operand has one self-use in the dead
/// state. In either case, removing one candidate
/// decrements its operands and can expose another candidate in the same backwards walk.
fn count_operands(uses: &mut FxHashMap<ValueId, usize>, operands: &[mir::Value]) {
    for operand in operands {
        if let mir::Value::Register(id) = operand {
            *uses.entry(*id).or_default() += 1;
        }
    }
}

fn remove_dead_results(
    func: &Function,
    candidates: FxHashMap<ValueId, DeadResultCandidate>,
    dead_at: impl Fn(&ValueId) -> usize,
    mut no_results: Vec<DeadResultCandidate>,
) -> Option<Function> {
    if candidates.is_empty() && no_results.is_empty() {
        return None;
    }

    let mut uses = FxHashMap::<ValueId, usize>::default();
    // A load's value passed to a removed call is read by nothing else once its count drops to
    // zero; removing the load then releases the place it read, which may be a candidate's result.
    let mut loads = FxHashMap::<ValueId, DeadResultCandidate>::default();
    for block in func.blocks() {
        let basic_block = func.block(block);
        for (index, operation) in basic_block.operations().iter().enumerate() {
            count_operands(&mut uses, &operation.operands);
            if matches!(operation.kind, OperationKind::Load)
                && let Some(result) = operation.result_id()
            {
                loads.insert(
                    result,
                    DeadResultCandidate {
                        block,
                        operation: OperationIndex::from_index(index),
                    },
                );
            }
        }
        count_operands(&mut uses, basic_block.terminator().operands());
    }
    // A load nothing reads is no read of the result it loads, and goes with it. A load that is a
    // candidate itself is released by the walk below instead, which releases its place once.
    let mut unread_loads = FxHashMap::<ValueId, Vec<DeadResultCandidate>>::default();
    for (load, site) in &loads {
        if !uses.contains_key(load)
            && !candidates.contains_key(load)
            && let mir::Value::Register(place) =
                &func.block(site.block).operations()[site.operation.as_index()].operands[0]
            && candidates.contains_key(place)
        {
            *uses.get_mut(place).expect("a load's place was counted") -= 1;
            unread_loads.entry(*place).or_default().push(*site);
        }
    }

    let remaining_uses =
        |uses: &FxHashMap<ValueId, usize>, result: &ValueId| uses.get(result).copied().unwrap_or(0);
    let mut pending: Vec<_> = candidates
        .keys()
        .copied()
        .filter(|result| remaining_uses(&uses, result) == dead_at(result))
        .map(Some)
        .chain((!no_results.is_empty()).then_some(None))
        .collect();
    let mut removed_results = FxHashSet::default();
    let mut removed = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
    while let Some(result) = pending.pop() {
        let mut released = if let Some(result) = result {
            if !removed_results.insert(result) || remaining_uses(&uses, &result) != dead_at(&result)
            {
                continue;
            }
            for load in unread_loads.remove(&result).into_iter().flatten() {
                removed
                    .entry(load.block)
                    .or_default()
                    .insert(load.operation);
            }
            vec![candidates[&result]]
        } else {
            mem::take(&mut no_results)
        };
        while let Some(definition) = released.pop() {
            removed
                .entry(definition.block)
                .or_default()
                .insert(definition.operation);
            for operand in
                &func.block(definition.block).operations()[definition.operation.as_index()].operands
            {
                let mir::Value::Register(operand) = operand else {
                    continue;
                };
                let count = uses
                    .get_mut(operand)
                    .expect("every register operand was counted");
                *count -= 1;
                if *count == 0 {
                    uses.remove(operand);
                    // Marked removed so that the walk over candidates, which a load also is,
                    // does not release it a second time.
                    if let Some(load) = loads.get(operand)
                        && removed_results.insert(*operand)
                    {
                        released.push(*load);
                    }
                }
                if candidates.contains_key(operand)
                    && remaining_uses(&uses, operand) == dead_at(operand)
                {
                    pending.push(Some(*operand));
                }
            }
        }
    }
    if removed.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    for (block, indices) in removed {
        let mut index = 0usize;
        edit.block_mut(block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    Some(edit.finish_unverified())
}

/// Removes unread results of representation-only operations.
///
/// An unread `stack_save` is only a discarded frontier snapshot, not a storage lifetime boundary:
/// any surviving restore would be a use and keep it alive. This also collects markers whose final
/// restores were removed by stack canonicalization or control-flow cleanup.
///
/// This is the narrow non-call half needed after tail merging makes a predicate dead. Calls require
/// the stronger total/speculatable contract below; stores and allocations are handled as complete
/// local-storage lifetimes by [`remove_dead_storage`]. A backwards use-count worklist removes a
/// chain in one scan without pretending that arbitrary effect-free operations are speculatable.
pub(crate) fn remove_dead_trivial_results(func: &Function) -> Option<Function> {
    let mut candidates = FxHashMap::<ValueId, DeadResultCandidate>::default();
    for block in func.blocks() {
        let basic_block = func.block(block);
        for (index, operation) in basic_block.operations().iter().enumerate() {
            // A complete variant shell is a tag, as pure as a constant.
            if (matches!(
                operation.kind,
                OperationKind::CompareEqual
                    | OperationKind::Load
                    | OperationKind::ExtractTag
                    | OperationKind::ExtractPayloadIndirection
                    | OperationKind::IsInitialized
                    | OperationKind::StackSave
            ) || operation.is_complete_variant())
                && let Some(result) = operation.result_id()
            {
                debug_assert!(!operation.result_requires_consuming_use());
                candidates.insert(
                    result,
                    DeadResultCandidate {
                        block,
                        operation: OperationIndex::from_index(index),
                    },
                );
            }
        }
    }
    remove_dead_results(func, candidates, |_| 0, Vec::new())
}

/// Whether `operation` is a call known to return without source-visible effects, so that not
/// running it changes nothing but its result. This is the eligibility rule of
/// [`remove_dead_proven_calls`], which documents it; `trivial_copy` caches the result-type test.
pub(super) fn is_proven_pure_call(
    operation: &Operation,
    env: ModuleEnv<'_>,
    known: &KnownCallees,
    original_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    will_return: &dyn Fn(FunctionId) -> bool,
    trivial_copy: &mut FxHashMap<Type, bool>,
) -> bool {
    let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
        return false;
    };
    if !ty.effects().is_empty()
        || !matches!(
            ty.result_convention,
            CallResultConvention::Value | CallResultConvention::NoValue
        )
    {
        return false;
    }
    let Some(mut call) = dataflow::call_operands(operation) else {
        return false;
    };
    let mir::Value::Function(callee) = *call.callee else {
        return false;
    };
    let known_callee = known.resolve(callee, original_of);
    if known_callee.is_some_and(|callee| callee.is_optimization_barrier()) {
        return false;
    }
    if known_callee.is_some_and(|callee| callee.is_total_and_speculatable()) {
        return true;
    }
    let Some(function) = env
        .module_by_id(callee.module)
        .and_then(|module| module.get_function_by_id(callee.function))
    else {
        return false;
    };
    if function.code.as_script().is_none()
        || function.parameter_passing.len() != call.arguments.len()
    {
        return false;
    }
    call.arguments = call
        .arguments
        .into_iter()
        .zip(&function.parameter_passing)
        .map(|((argument, _), convention)| (argument, ArgumentUse::new(*convention, ty)))
        .collect();
    !metadata
        .as_deref()
        // Vacuous in today's pipeline because whole-module owned-argument forwarding
        // runs after per-function DCE. Retain the guard so a future reordering cannot
        // delete an ownership transfer and its callee-side cleanup.
        .is_some_and(|metadata| !metadata.owned_arguments.is_empty())
        // Hidden evidence can carry semantic callbacks (for example `Value::drop`),
        // whose effects are not represented in the direct call type.
        && call.extras.is_empty()
        && call.captures.is_empty()
        && call
            .arguments
            .iter()
            // What is lent can only be written through the result, which is unused.
            .all(|(_, argument_use)| *argument_use != ArgumentUse::Written)
        && *trivial_copy
            .entry(ty.ret())
            .or_insert_with(|| concrete_type_is_trivial_copy(ty.ret(), &env))
        && will_return(callee)
}

/// Removes unused calls known to return without source-visible effects.
///
/// An empty effect row is intentionally insufficient: a pure script call may diverge, and deleting
/// it would change behaviour. A concrete native numeric operation uses [`KnownCallees`]' explicit
/// total/speculatable contract. Any other direct callee must be a module-table script body with a
/// raw-MIR `will_return` proof. Its authoritative parameter conventions must all be passive `Let`,
/// it may have no hidden evidence inputs, and its concrete result must be `TrivialCopy`; together
/// these conditions exclude mutation through an argument and a managed result's ownership
/// lifetime. Its result must be a local whole-place `alloca` or a register with no surviving read,
/// or absent (`NoValue`). A backwards
/// use-count worklist removes chains in one pass: deleting a dead consumer can make the total call
/// that produced one of its arguments dead in turn.
pub(crate) fn remove_dead_proven_calls(
    func: &Function,
    env: ModuleEnv<'_>,
    known: &KnownCallees,
    original_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    will_return: &dyn Fn(FunctionId) -> bool,
) -> Option<Function> {
    let mut allocas = FxHashSet::default();
    let mut value_results = FxHashSet::default();
    let mut no_results = Vec::new();
    let mut candidates = FxHashMap::<ValueId, DeadResultCandidate>::default();
    let mut trivial_copy = FxHashMap::default();
    for block in func.blocks() {
        for (index, operation) in func.block(block).operations().iter().enumerate() {
            if matches!(operation.kind, OperationKind::Alloca { .. })
                && let Some(result) = operation.result_id()
            {
                allocas.insert(result);
            }
            if !is_proven_pure_call(
                operation,
                env,
                known,
                original_of,
                will_return,
                &mut trivial_copy,
            ) {
                continue;
            }
            let (OperationKind::Call { ty, .. }, Some(call)) =
                (&operation.kind, dataflow::call_operands(operation))
            else {
                unreachable!("a proven pure call is a direct call");
            };
            if ty.result_convention == CallResultConvention::NoValue {
                no_results.push(DeadResultCandidate {
                    block,
                    operation: OperationIndex::from_index(index),
                });
                continue;
            }
            let result = match call.result {
                // A result register is dead once nothing reads it.
                None => match operation.result_id() {
                    Some(result) => {
                        value_results.insert(result);
                        result
                    }
                    None => continue,
                },
                Some(mir::Value::Register(result)) => *result,
                Some(_) => continue,
            };
            candidates.insert(
                result,
                DeadResultCandidate {
                    block,
                    operation: OperationIndex::from_index(index),
                },
            );
        }
    }
    candidates.retain(|result, _| allocas.contains(result) || value_results.contains(result));
    // The shared use census is the more expensive part and starts only after the semantic scan
    // above found an eligible call whose result is a register or local storage, which the call
    // itself uses.
    remove_dead_results(
        func,
        candidates,
        |result| usize::from(!value_results.contains(result)),
        no_results,
    )
}

#[derive(Clone)]
struct DiscardedTrivialAllocation {
    definition: DeadResultCandidate,
    removable_uses: FxHashMap<BlockId, FxHashSet<OperationIndex>>,
    /// The allocations this one is copied or moved into: those copies go only if they do.
    copied_into: Vec<ValueId>,
    invalid: bool,
}

#[derive(Clone, Copy)]
struct ConsumingDefinition {
    definition: DeadResultCandidate,
    removable: bool,
}

/// Removes an unread `TrivialCopy` result place together with the writes which initialize it.
///
/// Inlining substitutes a discarded call's throwaway result allocation for the callee's `@ret`.
/// A variant result then survives as a shell store followed by payload-place projections and
/// writes, even though the caller never reads it. This extends the ordinary storage cleanup with
/// one linear place-tree proof: an eligible allocation and every place derived from it may only be
/// used as a `store`, `memcpy` or move destination, be cleared, or derive another subfield. Those operations
/// can all disappear while the computations which produced their inputs remain. An allocation may
/// also be the source of a `memcpy` or a move into another one that is removed, so that a chain of
/// unread values, each copied into the next, goes in one edit.
///
/// The complete root type must be concrete `TrivialCopy`. That is what makes deleting a variant
/// shell store ownership-safe; variant producers whose every use disappears are removed in the
/// same edit. A read, call result, move, drop, terminator use, or any unknown role rejects the
/// complete root rather than approximating its lifetime.
pub(crate) fn remove_discarded_trivial_copy_results(
    func: &Function,
    env: ModuleEnv<'_>,
) -> Option<Function> {
    let mut candidates = FxHashMap::<ValueId, DiscardedTrivialAllocation>::default();
    let mut derived_bases = FxHashMap::<ValueId, ValueId>::default();
    let mut consuming_definitions = FxHashMap::<ValueId, ConsumingDefinition>::default();

    for block in func.blocks() {
        for (index, operation) in func.block(block).operations().iter().enumerate() {
            let site = DeadResultCandidate {
                block,
                operation: OperationIndex::from_index(index),
            };
            let Some(result) = operation.result_id() else {
                continue;
            };
            // A complete shell needs no consuming use, but goes with the stores it fed.
            if operation.result_requires_consuming_use() || operation.is_complete_variant() {
                let removable = matches!(
                    &operation.kind,
                    OperationKind::Variant { metadata, .. }
                        if concrete_type_is_trivial_copy(metadata.ty, &env)
                );
                consuming_definitions.insert(
                    result,
                    ConsumingDefinition {
                        definition: site,
                        removable,
                    },
                );
            }
            match &operation.kind {
                OperationKind::Alloca { ty } if concrete_type_is_trivial_copy(*ty, &env) => {
                    candidates.insert(
                        result,
                        DiscardedTrivialAllocation {
                            definition: site,
                            removable_uses: FxHashMap::default(),
                            copied_into: Vec::new(),
                            invalid: false,
                        },
                    );
                }
                OperationKind::Subfield { .. }
                | OperationKind::AddressOffset { .. }
                | OperationKind::AddressOffsetPlace { .. } => {
                    if let Some(mir::Value::Register(base)) = operation.operands.first() {
                        derived_bases.insert(result, *base);
                    }
                }
                _ => {}
            }
        }
    }
    if candidates.is_empty() {
        return None;
    }

    let root_of = |mut place: ValueId| {
        // MIR definitions are acyclic. The bound is a defensive refusal if malformed, unverified
        // input ever reaches this optimization entry point.
        for _ in 0..=derived_bases.len() {
            if candidates.contains_key(&place) {
                return Some(place);
            }
            place = *derived_bases.get(&place)?;
        }
        None
    };
    let derived_roots: FxHashMap<ValueId, ValueId> = derived_bases
        .keys()
        .filter_map(|derived| root_of(*derived).map(|root| (*derived, root)))
        .collect();

    let mut uses = FxHashMap::<ValueId, usize>::default();
    for block in func.blocks() {
        let basic = func.block(block);
        for (index, operation) in basic.operations().iter().enumerate() {
            let site = OperationIndex::from_index(index);
            for (position, operand) in operation.operands.iter().enumerate() {
                let mir::Value::Register(id) = operand else {
                    continue;
                };
                *uses.entry(*id).or_default() += 1;
                let root = candidates
                    .contains_key(id)
                    .then_some(*id)
                    .or_else(|| derived_roots.get(id).copied());
                let Some(root) = root else {
                    continue;
                };
                // A copy or a move out of a candidate into another one reads it only for that
                // one: it goes if its destination does, which is decided once all uses are known.
                let copy_destination = (position == 0
                    && matches!(
                        operation.kind,
                        OperationKind::Memcpy
                            | OperationKind::Move
                            | OperationKind::MoveBytes { .. }
                    ))
                .then(|| match operation.operands.get(1) {
                    Some(mir::Value::Register(destination)) => candidates
                        .contains_key(destination)
                        .then_some(*destination)
                        .or_else(|| derived_roots.get(destination).copied()),
                    _ => None,
                })
                .flatten();
                if let Some(destination) = copy_destination {
                    let candidate = candidates
                        .get_mut(&root)
                        .expect("a derived place root is a candidate allocation");
                    candidate.copied_into.push(destination);
                    candidate
                        .removable_uses
                        .entry(block)
                        .or_default()
                        .insert(site);
                    continue;
                }
                let removable = match operation.kind {
                    OperationKind::Subfield { .. }
                    | OperationKind::AddressOffset { .. }
                    | OperationKind::AddressOffsetPlace { .. } => position == 0,
                    // Moving a `TrivialCopy` value copies its bytes: the absent source it leaves owns
                    // nothing, so the move goes like a copy.
                    OperationKind::Store
                    | OperationKind::Memcpy
                    | OperationKind::Move
                    | OperationKind::MoveBytes { .. } => position == 1,
                    OperationKind::Clear => position == 0,
                    _ => false,
                };
                let candidate = candidates
                    .get_mut(&root)
                    .expect("a derived place root is a candidate allocation");
                let consumes_unremovable_result = removable
                    && operation.operands.iter().any(|operand| {
                        let mir::Value::Register(result) = operand else {
                            return false;
                        };
                        consuming_definitions
                            .get(result)
                            .is_some_and(|definition| !definition.removable)
                    });
                if removable && !consumes_unremovable_result {
                    candidate
                        .removable_uses
                        .entry(block)
                        .or_default()
                        .insert(site);
                } else {
                    candidate.invalid = true;
                }
            }
        }
        for operand in basic.terminator().operands() {
            let mir::Value::Register(id) = operand else {
                continue;
            };
            *uses.entry(*id).or_default() += 1;
            if let Some(root) = candidates
                .contains_key(id)
                .then_some(*id)
                .or_else(|| derived_roots.get(id).copied())
            {
                candidates
                    .get_mut(&root)
                    .expect("a derived place root is a candidate allocation")
                    .invalid = true;
            }
        }
    }

    // An allocation copied into one that stays is read, so it stays too, and so on up a chain of
    // copies. Allocations only copied into each other are read by nothing, and all go.
    let mut sources = FxHashMap::<ValueId, Vec<ValueId>>::default();
    for (source, candidate) in &candidates {
        for destination in &candidate.copied_into {
            sources.entry(*destination).or_default().push(*source);
        }
    }
    let mut kept: Vec<ValueId> = candidates
        .iter()
        .filter(|(_, candidate)| candidate.invalid)
        .map(|(root, _)| *root)
        .collect();
    while let Some(destination) = kept.pop() {
        for source in sources.get(&destination).into_iter().flatten() {
            let candidate = candidates
                .get_mut(source)
                .expect("a copy source is a candidate allocation");
            if !candidate.invalid {
                candidate.invalid = true;
                kept.push(*source);
            }
        }
    }

    let mut removed = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
    for candidate in candidates
        .values()
        .filter(|candidate| !candidate.invalid && !candidate.removable_uses.is_empty())
    {
        removed
            .entry(candidate.definition.block)
            .or_default()
            .insert(candidate.definition.operation);
        for (block, operations) in &candidate.removable_uses {
            removed
                .entry(*block)
                .or_default()
                .extend(operations.iter().copied());
        }
    }
    if removed.is_empty() {
        return None;
    }

    // Delete an owned producer exactly when its operation declares that the result needs a
    // consuming use, its representation permits removal, and every such use is already selected.
    // The earlier candidate scan rejects any write fed by another kind of owned producer; retain a
    // defensive whole-pass refusal here so a new MIR operation cannot orphan one silently.
    let mut removed_uses = FxHashMap::<ValueId, usize>::default();
    for (block, indices) in &removed {
        for index in indices {
            for operand in &func.block(*block).operations()[index.as_index()].operands {
                if let mir::Value::Register(id) = operand {
                    *removed_uses.entry(*id).or_default() += 1;
                }
            }
        }
    }
    for (result, definition) in consuming_definitions {
        let removed_count = removed_uses.get(&result).copied().unwrap_or(0);
        if removed_count != 0 && uses.get(&result).copied().unwrap_or(0) == removed_count {
            if !definition.removable {
                return None;
            }
            removed
                .entry(definition.definition.block)
                .or_default()
                .insert(definition.definition.operation);
        }
    }

    let mut edit = FunctionEdit::new(func.clone());
    for (block, indices) in removed {
        let mut index = 0usize;
        edit.block_mut(block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    edit.prune_constants();
    Some(edit.finish_unverified())
}

/// Removes dead storage scaffolding, returning a rewritten function if anything was removed.
pub(crate) fn remove_dead_storage(func: &Function) -> Option<Function> {
    remove_dead_storage_impl(func, false)
}

/// The storage cleanup for a cell a rewrite left holding a computed value nothing reads.
///
/// Unlike ordinary DCE, this admits stores of results whose defining operation declares that the
/// result needs no consuming use. Keeping the extra producer census behind its own entry point
/// means every unchanged function retains the cheaper constant-only scan. Tail merging and
/// [`negation`](super::negation) both strand such a cell: the first by making a predicate dead,
/// the second by forwarding a condition past the cell it was stored in.
pub(crate) fn remove_dead_nonconsuming_storage(func: &Function) -> Option<Function> {
    remove_dead_storage_impl(func, true)
}

fn remove_dead_storage_impl(
    func: &Function,
    admit_non_consuming_register_stores: bool,
) -> Option<Function> {
    let mut census = DceCensus::of(func, admit_non_consuming_register_stores);
    let constructed = census.dead_constructed_values();
    let clone_pairs = census.dead_same_block_clone_drop_pairs();
    let mut dead = census.dead_allocas();
    for (block, operations) in constructed {
        dead.operations.entry(block).or_default().extend(operations);
    }
    for pair in &clone_pairs {
        dead.operations
            .entry(pair.block)
            .or_default()
            .extend([pair.clone, pair.drop]);
    }
    let dead_places = census.unread_derived_places(func, &dead.operations);
    for (block, index) in dead_places {
        dead.operations.entry(block).or_default().insert(index);
    }
    remove_empty_local_stack_regions(func, &census.restore_uses, &mut dead.operations);
    if dead.operations.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    // Cancelling the displaced clone and its drop leaves the destination absent, so replacement
    // becomes a direct move.
    for pair in &clone_pairs {
        if let Some(replace) = pair.replace {
            edit.block_mut(pair.block).operations[replace.as_index()].kind = OperationKind::Move;
        }
    }
    for block in func.blocks() {
        let removed: &FxHashSet<OperationIndex> = match dead.operations.get(&block) {
            Some(indices) => indices,
            None => continue,
        };
        let mut index = 0;
        edit.block_mut(block).operations.retain(|_| {
            let keep = !removed.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    // The constants those stores named are usually the last reference to them; dropping the entries
    // keeps the pool an inventory of what the function actually uses.
    edit.prune_constants();
    Some(edit.finish_unverified())
}

/// Adds same-block stack regions that provably reclaim no storage to `removed`.
///
/// Inlining emits a `stack_save` before a copied body and a `stack_restore` at each exit. The
/// straight-line case has one restore in the same block after block merging. Once DCE has removed
/// every frame-growing operation between the two, both markers are no-ops.
///
/// This deliberately handles only properly nested, single-use regions within one basic block. A
/// marker restored on several exits or across blocks needs CFG reasoning; leaving it alone is safe.
/// The scan is linear in the function and handles nesting without revisiting an operation.
fn remove_empty_local_stack_regions(
    func: &Function,
    restore_uses: &FxHashMap<ValueId, usize>,
    removed: &mut FxHashMap<BlockId, FxHashSet<OperationIndex>>,
) {
    struct Region {
        marker: ValueId,
        save_index: OperationIndex,
        grows_frame: bool,
    }

    let roles = ValueRoles::derive(func);
    for block in func.blocks() {
        let already_removed = removed.get(&block).cloned().unwrap_or_default();
        let mut regions: Vec<Region> = Vec::new();
        let mut newly_removed = Vec::new();

        for (index, operation) in func.block(block).operations().iter().enumerate() {
            let index = OperationIndex::from_index(index);
            if already_removed.contains(&index) {
                continue;
            }
            match &operation.kind {
                OperationKind::StackSave => {
                    let Some(marker) = operation.result_id() else {
                        continue;
                    };
                    if restore_uses.get(&marker) == Some(&1) {
                        regions.push(Region {
                            marker,
                            save_index: index,
                            grows_frame: false,
                        });
                    }
                }
                OperationKind::StackRestore => {
                    let Some(mir::Value::Register(marker)) = operation.operands.first() else {
                        continue;
                    };
                    if let Some(region) = regions.pop_if(|region| region.marker == *marker) {
                        if !region.grows_frame {
                            newly_removed.push(region.save_index);
                            newly_removed.push(index);
                        }
                    }
                }
                _ if may_leave_frame_storage(operation, func, &roles) => {
                    if let Some(region) = regions.last_mut() {
                        region.grows_frame = true;
                    }
                }
                _ => {}
            }
        }

        if !newly_removed.is_empty() {
            removed.entry(block).or_default().extend(newly_removed);
        }
    }
}

/// Whether executing an operation may leave a cell allocated in the current MIR frame.
///
/// This is intentionally conservative. Several interpreter operations materialize temporary places
/// even though they are not spelled `alloca`; dictionary/subscript projection, semantic drop and a
/// call carrying symbolic subscript evidence can do so. False positives merely retain a bracket.
pub(super) fn may_leave_frame_storage(
    operation: &Operation,
    func: &Function,
    roles: &ValueRoles,
) -> bool {
    match &operation.kind {
        OperationKind::Alloca { .. }
        | OperationKind::AllocaPlace { .. }
        | OperationKind::Project { .. }
        | OperationKind::EndProject
        | OperationKind::DictEntry { .. }
        | OperationKind::SubscriptMember { .. }
        | OperationKind::Drop { .. }
        | OperationKind::DropInitialized { .. } => true,
        // A call reclaims its own script frame, and closure calls bracket their materialized
        // evidence and environment internally. The one caller-frame temporary is a symbolic
        // subscript passed as script evidence; retaining every such call is conservative because a
        // native call can marshal the same operand without allocating a cell.
        OperationKind::Call { ty, .. } => {
            let Some(visible_start) = operation
                .operands
                .len()
                .checked_sub(
                    ty.fn_ty.args.len() + usize::from(operation.kind.call_has_result_place()),
                )
                .filter(|start| *start >= 1)
            else {
                return true;
            };
            operation.operands[1..visible_start].iter().any(|operand| {
                roles.get(operand, func.constants()).is_none_or(|role| {
                    matches!(
                        &*role,
                        ValueRole::Subscript | ValueRole::VariantPayloadStorage
                    )
                })
            })
        }
        OperationKind::CompareEqual
        | OperationKind::BlackBox { .. }
        | OperationKind::Load
        | OperationKind::RuntimeAlloc { .. }
        | OperationKind::RuntimeDealloc
        | OperationKind::Subfield { .. }
        | OperationKind::ClosureCapture { .. }
        | OperationKind::AddressOffset { .. }
        | OperationKind::AddressOffsetPlace { .. }
        | OperationKind::BuildDictionary { .. }
        | OperationKind::DictParent { .. }
        | OperationKind::BuildSubscriptEvidence { .. }
        | OperationKind::BuildSubscript { .. }
        | OperationKind::CloneSubscriptEnv { .. }
        | OperationKind::DropSubscriptEnv
        | OperationKind::BorrowSubscriptMember { .. }
        | OperationKind::Variant { .. }
        | OperationKind::BuildArray { .. }
        | OperationKind::ExtractTag
        | OperationKind::ExtractPayloadIndirection
        | OperationKind::PayloadStorageIsIndirect
        | OperationKind::IsInitialized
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
        | OperationKind::BuildClosure { .. }
        | OperationKind::CloneClosureEnv { .. }
        | OperationKind::DropClosureEnv => false,
    }
}

/// Information shared by DCE's independent lifetime rules.
///
/// Definitions are collected first so the second pass can classify every use even when canonical
/// block order does not happen to visit a definition before its users. That one use pass replaces
/// the formerly separate censuses for constructed values, constant-only allocations, derived
/// places and stack-marker restores.
struct DceCensus {
    allocations: FxHashMap<ValueId, AllocationUses>,
    derived_definitions: FxHashMap<ValueId, (BlockId, OperationIndex)>,
    derived_uses: FxHashMap<ValueId, usize>,
    restore_uses: FxHashMap<ValueId, usize>,
    non_consuming_results: FxHashSet<ValueId>,
    same_block_clone_drop_pairs: Vec<CloneDropPair>,
}

/// The operations selected for removal, grouped by block.
struct Dead {
    operations: FxHashMap<BlockId, FxHashSet<OperationIndex>>,
}

#[derive(Default)]
struct AllocationUses {
    definition: (BlockId, OperationIndex),
    removable_stores: Vec<(BlockId, OperationIndex)>,
    storage_only_invalid: bool,
    /// The constructor/drop uses are allowed only if the complete lifetime is removable.
    has_deferred_construction_use: bool,
    constructor: Option<(BlockId, OperationIndex)>,
    drops: Vec<(BlockId, OperationIndex)>,
    invalid_construction: bool,
    /// Whether some use prevents exact same-block clone/drop lifetime cancellation.
    invalid_clone_pair_use: bool,
}

#[derive(Clone, Copy)]
struct CloneDropPair {
    allocation: ValueId,
    block: BlockId,
    clone: OperationIndex,
    drop: OperationIndex,
    replace: Option<OperationIndex>,
}

impl AllocationUses {
    fn has_removable_construction(&self) -> bool {
        !self.invalid_construction && !self.drops.is_empty() && self.constructor.is_some()
    }
}

impl DceCensus {
    fn of(func: &Function, census_non_consuming_results: bool) -> DceCensus {
        let mut census = DceCensus {
            allocations: FxHashMap::default(),
            derived_definitions: FxHashMap::default(),
            derived_uses: FxHashMap::default(),
            restore_uses: FxHashMap::default(),
            non_consuming_results: FxHashSet::default(),
            same_block_clone_drop_pairs: Vec::new(),
        };
        let mut has_clone = false;

        for block in func.blocks() {
            for (index, operation) in func.block(block).operations().iter().enumerate() {
                let index = OperationIndex::from_index(index);
                has_clone |= matches!(operation.kind, OperationKind::Clone { .. });
                let Some(result) = operation.result_id() else {
                    continue;
                };
                if census_non_consuming_results && !operation.result_requires_consuming_use() {
                    census.non_consuming_results.insert(result);
                }
                if matches!(operation.kind, OperationKind::Alloca { .. }) {
                    census.allocations.insert(
                        result,
                        AllocationUses {
                            definition: (block, index),
                            ..AllocationUses::default()
                        },
                    );
                } else if matches!(
                    operation.kind,
                    OperationKind::DictEntry { .. }
                        | OperationKind::BuildDictionary { .. }
                        | OperationKind::DictParent { .. }
                        | OperationKind::BuildSubscriptEvidence { .. }
                        | OperationKind::Subfield { .. }
                        | OperationKind::AddressOffset { .. }
                        | OperationKind::AddressOffsetPlace { .. }
                ) {
                    census.derived_definitions.insert(result, (block, index));
                }
            }
        }

        for block in func.blocks() {
            let basic_block = func.block(block);
            let mut pending_clones = FxHashMap::<ValueId, (OperationIndex, Type)>::default();
            for (index, operation) in basic_block.operations().iter().enumerate() {
                let index = OperationIndex::from_index(index);
                if has_clone {
                    if matches!(operation.kind, OperationKind::Replace)
                        && let mir::Value::Register(target) = &operation.operands[1]
                        && let Some(&(clone, ty)) = pending_clones.get(target)
                        && let Some(drop) = basic_block.operations().get(index.as_index() + 1)
                        && matches!(drop.kind, OperationKind::Drop { ty: dropped } | OperationKind::DropInitialized { ty: dropped } if dropped == ty)
                        && drop.operands.first() == operation.operands.first()
                    {
                        census.same_block_clone_drop_pairs.push(CloneDropPair {
                            allocation: *target,
                            block,
                            clone,
                            drop: OperationIndex::from_index(index.as_index() + 1),
                            replace: Some(index),
                        });
                    }
                    census.note_same_block_clone_drop_pair(
                        block,
                        index,
                        operation,
                        &mut pending_clones,
                    );
                }
                if matches!(operation.kind, OperationKind::StackRestore)
                    && let Some(mir::Value::Register(marker)) = operation.operands.first()
                {
                    *census.restore_uses.entry(*marker).or_default() += 1;
                }
                for (position, operand) in operation.operands.iter().enumerate() {
                    census
                        .note_operation_use(block, index, operation, position, operand, has_clone);
                }
            }
            census.note_terminator_uses(&basic_block.terminator().kind);
        }

        census
    }

    /// Records an exact local clone lifetime which starts and ends in this block without any
    /// intervening use of its destination.
    ///
    /// Candidates are filtered after the complete use census: an allocation which is ever read,
    /// projected or passed to a call may have an alias not named by the root at the candidate site.
    /// Whole-place initialization and cleanup roles are safe because they cannot expose such an
    /// alias. Keeping the ordered part block-local avoids a CFG fixed point; the complete-lifetime
    /// rule below independently handles clone/drop cleanup split across successor blocks.
    fn note_same_block_clone_drop_pair(
        &mut self,
        block: BlockId,
        index: OperationIndex,
        operation: &Operation,
        pending: &mut FxHashMap<ValueId, (OperationIndex, Type)>,
    ) {
        let remove_pending_operands = |pending: &mut FxHashMap<ValueId, _>| {
            if pending.is_empty() {
                return;
            }
            for operand in &operation.operands {
                if let mir::Value::Register(id) = operand {
                    pending.remove(id);
                }
            }
        };

        match &operation.kind {
            OperationKind::Clone { ty }
                if let Some(mir::Value::Register(destination)) = operation.operands.get(1)
                    && self.allocations.contains_key(destination)
                    && operation
                        .operands
                        .iter()
                        .enumerate()
                        .all(|(position, operand)| {
                            position == 1
                                || !matches!(operand, mir::Value::Register(id) if id == destination)
                        }) =>
            {
                remove_pending_operands(pending);
                pending.insert(*destination, (index, *ty));
            }
            OperationKind::Drop { ty } | OperationKind::DropInitialized { ty }
                if let Some(mir::Value::Register(target)) = operation.operands.first()
                    && operation
                        .operands
                        .iter()
                        .enumerate()
                        .all(|(position, operand)| {
                            position == 0
                                || !matches!(operand, mir::Value::Register(id) if id == target)
                        }) =>
            {
                let matched = pending
                    .get(target)
                    .copied()
                    .filter(|(_, clone_ty)| clone_ty == ty);
                remove_pending_operands(pending);
                if let Some((clone, _)) = matched {
                    self.same_block_clone_drop_pairs.push(CloneDropPair {
                        allocation: *target,
                        block,
                        clone,
                        drop: index,
                        replace: None,
                    });
                }
            }
            _ => {
                remove_pending_operands(pending);
            }
        }
    }

    fn note_operation_use(
        &mut self,
        block: BlockId,
        index: OperationIndex,
        operation: &Operation,
        position: usize,
        operand: &mir::Value,
        track_clone_pairs: bool,
    ) {
        let mir::Value::Register(id) = operand else {
            return;
        };
        if self.derived_definitions.contains_key(id) {
            *self.derived_uses.entry(*id).or_default() += 1;
        }
        let removable_store = matches!(operation.kind, OperationKind::Store)
            && position == 1
            && match operation.operands[0] {
                mir::Value::Constant(_) => true,
                mir::Value::Register(result) => self.non_consuming_results.contains(&result),
                _ => false,
            };
        let Some(allocation) = self.allocations.get_mut(id) else {
            return;
        };
        if removable_store {
            allocation.removable_stores.push((block, index));
        }

        let is_array_constructor = matches!(operation.kind, OperationKind::BuildArray { .. })
            && position + 1 == operation.operands.len();
        let is_bare_function_constructor = matches!(operation.kind, OperationKind::Store)
            && position == 1
            && matches!(operation.operands[0], mir::Value::Function(_));
        let is_clone_constructor =
            matches!(operation.kind, OperationKind::Clone { .. }) && position == 1;
        let is_drop = matches!(
            operation.kind,
            OperationKind::Drop { .. } | OperationKind::DropInitialized { .. }
        ) && position == 0;
        let is_construction_use =
            is_array_constructor || is_bare_function_constructor || is_clone_constructor || is_drop;
        if !removable_store {
            if is_construction_use {
                allocation.has_deferred_construction_use = true;
            } else {
                // Includes initialization queries and byte-address projections: these observe
                // storage state or expose aliases even when no stored value is read directly.
                allocation.storage_only_invalid = true;
            }
        }

        if is_array_constructor || is_bare_function_constructor || is_clone_constructor {
            if allocation.constructor.replace((block, index)).is_some() {
                allocation.invalid_construction = true;
            }
        } else if is_drop {
            allocation.drops.push((block, index));
        } else {
            allocation.invalid_construction = true;
        }

        if track_clone_pairs && !is_exact_clone_lifetime_role(operation, position) {
            allocation.invalid_clone_pair_use = true;
        }
    }

    fn note_terminator_uses(&mut self, terminator: &TerminatorKind) {
        let mut note = |operand: &mir::Value| {
            let mir::Value::Register(id) = operand else {
                return;
            };
            if self.derived_definitions.contains_key(id) {
                *self.derived_uses.entry(*id).or_default() += 1;
            }
            if let Some(allocation) = self.allocations.get_mut(id) {
                allocation.storage_only_invalid = true;
                allocation.invalid_construction = true;
                allocation.invalid_clone_pair_use = true;
            }
        };
        match terminator {
            TerminatorKind::Invoke { operation, .. } => {
                operation.operands.iter().for_each(&mut note);
            }
            TerminatorKind::CondBr { condition, .. } => note(condition),
            TerminatorKind::SwitchVariant { tag, .. } => note(tag),
            TerminatorKind::Yield { place, .. } => note(place),
            TerminatorKind::Return { value } => value.iter().for_each(&mut note),
            TerminatorKind::Goto { .. }
            | TerminatorKind::PropagateError
            | TerminatorKind::EffectViolation
            | TerminatorKind::FailureDuringCleanup
            | TerminatorKind::InvariantFailure { .. } => {}
        }
    }

    fn dead_constructed_values(&self) -> FxHashMap<BlockId, FxHashSet<OperationIndex>> {
        let mut removed = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
        for candidate in self.allocations.values() {
            if !candidate.has_removable_construction() {
                continue;
            }
            let Some((block, constructor)) = candidate.constructor else {
                continue;
            };
            removed.entry(block).or_default().insert(constructor);
            for (block, drop) in &candidate.drops {
                removed.entry(*block).or_default().insert(*drop);
            }
        }
        removed
    }

    fn dead_same_block_clone_drop_pairs(&self) -> Vec<CloneDropPair> {
        self.same_block_clone_drop_pairs
            .iter()
            .filter(|pair| !self.allocations[&pair.allocation].invalid_clone_pair_use)
            .cloned()
            .collect()
    }

    fn dead_allocas(&self) -> Dead {
        let mut operations = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
        for candidate in self.allocations.values() {
            // Constructor/drop uses cease to disqualify the alloca only when that complete resource
            // lifetime is itself selected for removal.
            if candidate.storage_only_invalid
                || (candidate.has_deferred_construction_use
                    && !candidate.has_removable_construction())
            {
                continue;
            }
            let (block, index) = candidate.definition;
            operations.entry(block).or_default().insert(index);
            for (block, index) in &candidate.removable_stores {
                operations.entry(*block).or_default().insert(*index);
            }
        }
        Dead { operations }
    }

    /// The pure place derivations nothing reads any more.
    ///
    /// **Devirtualization is what makes these dead.** It rewrites a call through a resolved
    /// dictionary entry to name the callee directly, which removes the only use the entry usually
    /// had — so a successful devirtualization leaves an operation computing a place no one reads.
    /// Over `sudoku.fer` that is 86 of the 88 entries taken from a constant dictionary.
    ///
    /// Removing one is safe without any of the analysis the `alloca` rule needs: `dict_entry` reads
    /// evidence and `subfield` only extends a place path. Neither has a side effect or yields an
    /// owned value, so an unread result discharges no drop obligation and consumes nothing.
    /// Evidence construction is the same: it closes a definition over borrowed evidence, and a
    /// backend releases only the evidence a body still builds. Specialization and inlining strand
    /// it when the layout witnesses that read it become static.
    ///
    /// `subfield`s can form chains, so use counts are retired through a worklist: deleting an
    /// unread leaf may make its base derivation unread too.
    fn unread_derived_places(
        &mut self,
        func: &Function,
        removed_operations: &FxHashMap<BlockId, FxHashSet<OperationIndex>>,
    ) -> Vec<(BlockId, OperationIndex)> {
        if self.derived_definitions.is_empty() {
            return Vec::new();
        }

        let mut uses = mem::take(&mut self.derived_uses);
        // A removed clone/drop lifetime can strand its dictionary-derived dispatch places. Retire
        // those uses before starting the existing derived-place worklist, avoiding a second DCE
        // traversal merely to collect the callees the lifetime removal made unread.
        for (block, indices) in removed_operations {
            for index in indices {
                for operand in &func.block(*block).operations()[index.as_index()].operands {
                    let mir::Value::Register(id) = operand else {
                        continue;
                    };
                    if self.derived_definitions.contains_key(id)
                        && let Some(count) = uses.get_mut(id)
                    {
                        *count -= 1;
                        if *count == 0 {
                            uses.remove(id);
                        }
                    }
                }
            }
        }
        let mut pending: Vec<ValueId> = self
            .derived_definitions
            .keys()
            .copied()
            .filter(|result| !uses.contains_key(result))
            .collect();
        let mut dead_results: FxHashSet<ValueId> = FxHashSet::default();
        while let Some(result) = pending.pop() {
            if !dead_results.insert(result) {
                continue;
            }
            let (block, index) = self.derived_definitions[&result];
            for operand in &func.block(block).operations()[index.as_index()].operands {
                let mir::Value::Register(operand) = operand else {
                    continue;
                };
                if let Some(count) = uses.get_mut(operand) {
                    *count -= 1;
                    if *count == 0 {
                        pending.push(*operand);
                    }
                }
            }
        }

        dead_results
            .into_iter()
            .map(|result| self.derived_definitions[&result])
            .collect()
    }
}

/// Whether this operand role permits exact clone-lifetime cancellation without retaining an alias.
///
/// The same-block rule removes only a clone and the drop ending that particular lifetime. Other
/// whole-place writes and drops may belong to later lifetimes in the same allocation and therefore
/// remain. A replacement needs the separately checked drop of its detached old value. Any other read,
/// projection, call argument, or unmodelled role rejects every pair for the root.
fn is_exact_clone_lifetime_role(operation: &Operation, position: usize) -> bool {
    match &operation.kind {
        OperationKind::MoveRange { .. } => false,
        OperationKind::Clone { .. } => position == 1,
        OperationKind::Drop { .. }
        | OperationKind::DropInitialized { .. }
        | OperationKind::Clear => position == 0,
        OperationKind::Store
        | OperationKind::Memcpy
        | OperationKind::Move
        | OperationKind::Replace
        | OperationKind::MoveBytes { .. } => position == 1,
        OperationKind::BuildArray { .. } => position + 1 == operation.operands.len(),
        OperationKind::Call { .. } => {
            dataflow::call_result_operand_index(operation) == Some(position)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use ustr::ustr;

    use super::{
        super::stack_region::remove_redundant_stack_markers, may_leave_frame_storage,
        remove_dead_storage, remove_dead_trivial_results, remove_discarded_trivial_copy_results,
    };
    use crate::{
        CompilerSession, ExecutionTarget, Location, MirOptimization, Path,
        containers::b,
        format::FormatWith,
        hir::value::LiteralValue,
        mir::{
            Operation, OperationKind, ParameterKind, ResultTransport, Value,
            builder::FunctionBuilder, edit::FunctionEdit, role::ValueRoles, terminator::Terminator,
        },
        module::{FunctionId, LocalFunctionId, LocalSubscriptId, ModuleId, SubscriptId, id::Id},
        std::{logic::bool_type, math::int_type},
        types::{
            effects::no_effects,
            r#type::{CallImplType, CallResultConvention, FnType, SubscriptType, Type},
        },
    };

    fn optimized(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir("dce", src)
    }

    fn raw(src: &str) -> String {
        CompilerSession::new().emit_mir("dce", src)
    }

    fn body_of<'a>(module: &'a str, name: &str) -> &'a str {
        module
            .split(&format!("fn {name}"))
            .nth(1)
            .unwrap_or_else(|| panic!("module has no `{name}`:\n{module}"))
            .split("\nfn ")
            .next()
            .unwrap()
    }

    /// The gate example, all the way down: after folding and cleanup, nothing is left but the store
    /// of the result into the return place.
    #[test]
    fn folded_arithmetic_leaves_only_its_result() {
        let module = optimized("fn main() -> int { let x = 2 + 3; x * 7 }");
        let main = body_of(&module, "main");

        assert!(
            !main.contains("alloca"),
            "every argument place is dead after folding:\n{main}"
        );
        assert!(
            !main.contains("store ") && main.contains("ret @c"),
            "only the returned result must remain:\n{main}"
        );
    }

    /// Devirtualization takes a dictionary entry's only reader, leaving an operation that computes
    /// a place nothing looks at. Over `sudoku.fer` that was 86 of the 88 entries read from a
    /// constant dictionary, which is what motivated the rule.
    #[test]
    fn a_dictionary_entry_nothing_reads_is_removed() {
        let module = optimized(
            "fn twice_it(x) { x + x }\n\
             fn use_it(n: int) -> int { twice_it(n) }",
        );
        let caller = body_of(&module, "use_it");

        assert!(
            caller.contains("call std::Num<std::int>::add"),
            "the call must have been devirtualized, or there is no dead entry to remove:\n{caller}"
        );
        assert!(
            !caller.contains("dict_entry"),
            "the entry it no longer reads must be gone:\n{caller}"
        );
    }

    /// Specialization makes a generic body's layout witnesses static, which strands the evidence
    /// it built only to witness layouts.
    #[test]
    fn specialization_leaves_no_unread_evidence_construction() {
        let module = optimized(
            "#[inline(never)] fn sum2(seq) { let mut sum = 0; for i in seq { sum += i * i }; sum }\n\
             fn range_sum2(start, end) { sum2(start..end) }",
        );
        let body = body_of(&module, "sum2#spec");

        assert!(
            !body.contains("build_dictionary"),
            "no specialized operation reads a built dictionary:\n{body}"
        );
    }

    /// An inlined generic body keeps the caller's evidence as a closed dictionary. Its concrete
    /// places still make every layout static, so the move needs no witness and the dictionary
    /// built for it goes, exactly as in a specialization.
    #[test]
    fn inlining_leaves_no_layout_witness_of_a_concrete_type() {
        let module = optimized(
            "#[inline(never)] fn flip(p) { (p.1, p.0) }\n\
             fn update(a) { a = flip(a) }\n\
             fn pairs(a: &mut (int, int)) { update(a) }",
        );
        let body = body_of(&module, "pairs");

        assert!(
            body.contains("move ") && !body.contains(" using "),
            "the concrete move must carry no layout witness:\n{body}"
        );
        assert!(
            !body.contains("build_dictionary"),
            "the dictionary built for the witness must be gone:\n{body}"
        );
    }

    /// Lowering a variant pattern projects the case payload and then its tuple field, even when the
    /// source-level binding is unused. The inner unread `subfield` must make the outer
    /// `variant_payload` projection dead through the worklist.
    #[test]
    fn an_unread_chain_of_subfields_is_removed() {
        let source = "fn has_value(x: None | Some(int)) -> bool { match x { Some(_n) => true, None => false } }";
        let raw_module = raw(source);
        let raw_body = body_of(&raw_module, "has_value");
        let raw_subfields = raw_body
            .lines()
            .filter(|line| line.contains("subfield") || line.contains("variant_payload"))
            .count();
        assert_eq!(
            raw_subfields, 2,
            "the test needs the nested lowering artifact it exercises:\n{raw_body}"
        );

        let module = optimized(source);
        let body = body_of(&module, "has_value");
        let optimized_subfields = body
            .lines()
            .filter(|line| line.contains("subfield") || line.contains("variant_payload"))
            .count();
        assert_eq!(
            optimized_subfields, 0,
            "both unread payload projections must be gone:\n{body}"
        );
    }

    /// Inlining a call whose result is discarded substitutes the caller's throwaway allocation for
    /// the callee's return place. The mutation in the `Some` arm remains observable, but neither
    /// arm needs to construct the unread `Option<int>` result.
    #[test]
    fn an_inlined_discarded_trivial_variant_result_is_not_constructed() {
        let source = "fn bump(current: Option<int>, count: &mut int) -> Option<int> {\
                 match current {\
                     Some(value) => { count += 1; Some(value) },\
                     None => None,\
                 }\
             }\
             fn discard(current: Option<int>, count: &mut int) { bump(current, count); }";
        let raw_module = raw(source);
        let raw_body = body_of(&raw_module, "discard");
        assert!(
            raw_body.contains("alloca Option<int>") && raw_body.contains("call dce::bump"),
            "the test needs a discarded call result before inlining:\n{raw_body}"
        );

        let module = optimized(source);
        let body = body_of(&module, "discard");
        assert!(
            !body.contains("call dce::bump"),
            "the result construction is exposed only after inlining:\n{body}"
        );
        assert!(
            !body.contains("alloca Option<int>")
                && !body.contains("variant Some")
                && !body.contains("variant None"),
            "the unread result place and its shells must be removed:\n{body}"
        );
        assert!(
            body.contains("call std::Num<std::int>::add"),
            "discarding the result must retain the conditional mutation:\n{body}"
        );
    }

    /// Reading the tag of a result tree rejects the complete root, even when the result
    /// representation itself is `TrivialCopy`.
    #[test]
    fn an_observed_trivial_variant_result_is_retained_by_discarded_result_dce() {
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                "fn has_value(flag: bool, value: int) -> bool {\
                     let result = if flag { Some(value) } else { None };\
                     match result { Some(ignored) => true, None => false }\
                 }",
                "dce_observed_variant",
                Path::single_str("dce_observed_variant"),
            )
            .unwrap()
            .module_id;
        let module = session.expect_fresh_module(module_id);
        let function_id = module.get_local_function_id(ustr("has_value")).unwrap();
        let env = session.modules().env_for(module);
        let raw = session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .unwrap()
            .get(function_id)
            .unwrap()
            .clone();
        let retained = remove_discarded_trivial_copy_results(&raw, env).unwrap_or(raw);
        let body = retained.format_with(&env).to_string();

        assert!(
            body.contains("alloca Option<int>")
                && (body.contains("variant Some") || body.contains("variant None")),
            "the discarded-result pass must retain observed storage:\n{body}"
        );
    }

    #[test]
    fn an_unused_managed_clone_lifetime_is_removed() {
        let source = "fn discard(x: [int]) { let mut copy = x; () }";
        let raw_module = raw(source);
        let raw_body = body_of(&raw_module, "discard");
        assert!(
            raw_body.contains("clone [int]") && raw_body.contains("drop [int]"),
            "the test needs the managed clone lifetime emitted by lowering:\n{raw_body}"
        );

        let module = optimized(source);
        let body = body_of(&module, "discard");
        assert!(
            !body.contains("clone ") && !body.contains("drop ") && !body.contains("alloca"),
            "the unused clone, its drop and its storage must be removed together:\n{body}"
        );
    }

    #[test]
    fn a_dead_managed_clone_before_an_overwrite_is_removed() {
        let source = "fn overwrite(x: [int]) { let mut copy = x; copy = []; () }";
        let raw_module = raw(source);
        let raw_body = body_of(&raw_module, "overwrite");
        assert!(
            raw_body.contains("clone [int]") && raw_body.matches("drop [int]").count() == 2,
            "the test needs one cloned and one replacement lifetime:\n{raw_body}"
        );

        let module = optimized(source);
        let body = body_of(&module, "overwrite");
        assert!(
            !body.contains("clone [int]") && body.matches("drop [int]").count() == 1,
            "only the replacement lifetime and its drop must remain:\n{body}"
        );
    }

    #[test]
    fn a_read_managed_clone_lifetime_is_retained() {
        let source = "fn first(x: [int]) -> int { let mut copy = x; copy[0] }";
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                source,
                "dce_read",
                Path::single_str("dce_read"),
            )
            .unwrap()
            .module_id;
        let module = session.expect_fresh_module(module_id);
        let id = module.get_local_function_id(ustr("first")).unwrap();
        let body = session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .unwrap()
            .get(id)
            .unwrap();
        // DCE must retain an observed clone. The later borrowing pass can separately prove that
        // its readers may share the original; testing the complete pipeline conflates the rules.
        let rewritten = remove_dead_storage(body);
        let body = rewritten
            .as_ref()
            .unwrap_or(body)
            .format_with(&session.modules().env_for(module))
            .to_string();
        assert!(
            body.contains("clone [int]") && body.contains("drop [int]"),
            "an observed clone is not a dead ownership lifetime:\n{body}"
        );
    }

    #[test]
    fn a_dead_generic_clone_drops_its_dispatch_places() {
        let source = "fn discard<T>(x: T) where nothing { let mut copy = x; () }";
        let raw_module = raw(source);
        let raw_body = body_of(&raw_module, "discard");
        assert!(
            raw_body.contains("clone ")
                && raw_body.contains("drop ")
                && raw_body.contains("dict_entry"),
            "the test needs dictionary-dispatched ownership operations:\n{raw_body}"
        );

        let module = optimized(source);
        let body = body_of(&module, "discard");
        assert!(
            !body.contains("clone ")
                && !body.contains("drop ")
                && !body.contains("dict_entry")
                && !body.contains("alloca"),
            "removing the lifetime must also collect its dispatch places:\n{body}"
        );
    }

    /// A straight-line inline of an allocation-free body receives a stack bracket from the
    /// inliner, but final cleanup can see that the bracket has nothing to reclaim.
    #[test]
    fn an_empty_inline_stack_region_is_removed() {
        let module = optimized(
            "fn identity(x: int) -> int { x }\n\
             fn use_it(n: int) -> int { identity(n) }",
        );
        let caller = body_of(&module, "use_it");

        assert!(
            !caller.contains("call dce::identity"),
            "identity must be inlined for the test to exercise its stack region:\n{caller}"
        );
        assert!(
            !caller.contains("stack_save") && !caller.contains("stack_restore"),
            "an allocation-free inline region needs no stack bracket:\n{caller}"
        );
    }

    #[test]
    fn unused_stack_snapshots_are_dead_but_live_restoration_is_preserved() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("stack_snapshots".into(), Default::default());
        let block = builder.add_block();
        let unused = builder
            .append_operation(block, Operation::stack_save(span))
            .unwrap();
        let live = builder
            .append_operation(block, Operation::stack_save(span))
            .unwrap();
        builder.append_operation(block, Operation::alloca(span, int_type()));
        builder.append_operation(block, Operation::stack_restore(span, live.clone()));
        builder.set_terminator(block, Terminator::ret(span));
        let function = builder.finish(env);
        let cleaned = remove_dead_trivial_results(&function).unwrap();
        let cleaned = FunctionEdit::new(cleaned).finish(env);
        let operations = cleaned.block(cleaned.entry()).operations();
        assert!(!operations.iter().any(|operation| operation.result_id().map(Value::Register) == Some(unused.clone())));
        assert!(
            operations
                .iter()
                .any(|operation| operation.result_id().map(Value::Register) == Some(live.clone()))
        );
        assert!(
            operations
                .iter()
                .any(|operation| operation.kind == OperationKind::StackRestore)
        );
        assert!(
            operations
                .iter()
                .any(|operation| matches!(operation.kind, OperationKind::Alloca { .. }))
        );
    }

    #[test]
    fn stack_canonicalization_can_leave_a_dead_snapshot() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("empty_snapshots".into(), Default::default());
        let block = builder.add_block();
        builder.append_operation(block, Operation::stack_save(span));
        let inner = builder
            .append_operation(block, Operation::stack_save(span))
            .unwrap();
        builder.append_operation(block, Operation::stack_restore(span, inner));
        builder.set_terminator(block, Terminator::ret(span));
        let function = builder.finish(env);
        let canonical = remove_redundant_stack_markers(&function).unwrap();
        let cleaned = remove_dead_trivial_results(&canonical).unwrap();
        let cleaned = FunctionEdit::new(cleaned).finish(env);
        assert!(cleaned.block(cleaned.entry()).operations().is_empty());
    }

    /// An unread load of a pointer that is itself loaded, and read elsewhere, releases that pointer
    /// once: the pointer stays.
    #[test]
    fn an_unread_load_releases_its_loaded_place_once() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("unread_load".into(), Default::default());
        let block = builder.add_block();
        let slot = builder
            .append_operation(block, Operation::alloca_place(span, int_type()))
            .unwrap();
        let pointer = builder
            .append_operation(block, Operation::load(span, slot))
            .unwrap();
        builder.append_operation(block, Operation::load(span, pointer.clone()));
        let copy = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        builder.append_operation(block, Operation::memcpy(span, pointer.clone(), copy));
        builder.set_terminator(block, Terminator::ret(span));
        let function = builder.finish(env);
        let cleaned = remove_dead_trivial_results(&function).unwrap();
        let cleaned = FunctionEdit::new(cleaned).finish(env);
        let operations = cleaned.block(cleaned.entry()).operations();
        assert_eq!(
            operations
                .iter()
                .filter(|operation| operation.kind == OperationKind::Load)
                .count(),
            1
        );
        assert!(
            operations.iter().any(
                |operation| operation.result_id().map(Value::Register) == Some(pointer.clone())
            )
        );
    }

    /// Removing an unused comparison leaves the load it read unused too. Both the release of that
    /// load and the walk over dead candidates reach it, and only one may remove it.
    #[test]
    fn a_load_released_by_a_removed_reader_is_removed_once() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("unused_comparison".into(), Default::default());
        let block = builder.add_block();
        let cell = builder
            .append_operation(block, Operation::alloca(span, bool_type()))
            .unwrap();
        let value = builder
            .append_operation(block, Operation::load(span, cell))
            .unwrap();
        builder.append_operation(
            block,
            Operation::compare_eq(
                span,
                value,
                Value::Pattern(b(LiteralValue::new_native(false))),
            ),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let function = builder.finish_unverified();
        let cleaned = remove_dead_trivial_results(&function).expect("the comparison is dead");
        let kinds = cleaned
            .block(cleaned.entry())
            .operations()
            .iter()
            .map(|operation| &operation.kind)
            .collect::<Vec<_>>();
        assert!(
            matches!(kinds.as_slice(), [OperationKind::Alloca { .. }]),
            "only the cell may remain:\n{}",
            cleaned.format_with(&env)
        );
    }

    /// A normal call owns and reclaims its own frame. It does not make an otherwise empty inline
    /// region necessary merely because the copied body delegates its result to a native callee.
    #[test]
    fn a_call_inside_an_otherwise_empty_inline_region_needs_no_bracket() {
        let module = optimized(
            "fn twice(x: int) -> int { x + x }\n\
             fn use_it(n: int) -> int { twice(n) }",
        );
        let caller = body_of(&module, "use_it");

        assert!(
            !caller.contains("call dce::twice") && caller.contains("call std::"),
            "the wrapper must be inlined while its delegated call survives:\n{caller}"
        );
        assert!(
            !caller.contains("stack_save") && !caller.contains("stack_restore"),
            "a self-reclaiming call does not make the inline region nonempty:\n{caller}"
        );
    }

    #[test]
    fn a_call_materializing_symbolic_subscript_evidence_grows_the_frame() {
        let span = Location::new_synthesized();
        let subscript_ty =
            Type::subscript_type(SubscriptType::new(vec![], Type::unit(), None, None));
        let mut builder = FunctionBuilder::new("caller".into(), Default::default());
        let capture = builder.add_parameter(int_type(), ParameterKind::Dictionary);
        let destination = builder.add_parameter(int_type(), ParameterKind::Return);
        let block = builder.add_block();
        let evidence = builder
            .append_operation(
                block,
                Operation::build_subscript_evidence(
                    span,
                    Value::Subscript(SubscriptId::new(
                        ModuleId::from_index(0),
                        LocalSubscriptId::from_index(0),
                    )),
                    vec![Value::Parameter(capture)],
                    subscript_ty,
                ),
            )
            .expect("build_subscript_evidence produces evidence");
        builder.append_operation(
            block,
            Operation::call(
                span,
                Value::Function(FunctionId::new(
                    ModuleId::from_index(0),
                    LocalFunctionId::from_index(0),
                )),
                [evidence, Value::Parameter(destination)],
                CallImplType::value(FnType::new_by_val([], int_type(), no_effects())),
            ),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let function = builder.finish_unverified();
        let roles = ValueRoles::derive(&function);
        let call = &function.block(block).operations()[1];

        assert!(may_leave_frame_storage(call, &function, &roles));

        let mut edit = FunctionEdit::new(function);
        let call = &mut edit.block_mut(block).operations[1];
        let OperationKind::Call {
            ty,
            result_transport,
            ..
        } = &mut call.kind
        else {
            unreachable!()
        };
        ty.result_convention = CallResultConvention::NoValue;
        *result_transport = ResultTransport::NoValue;
        ty.fn_ty.ret = Type::unit();
        call.operands = call.operands[..call.operands.len() - 1].into();
        let function = edit.finish_unverified();
        let roles = ValueRoles::derive(&function);
        let call = &function.block(block).operations()[1];
        assert!(may_leave_frame_storage(call, &function, &roles));
    }

    /// A local place in an inlined body belongs to the former callee frame. Its bracket must stay
    /// so repeated execution reclaims that place at the point where the call used to return.
    #[test]
    fn a_nonempty_inline_stack_region_is_retained() {
        let module = optimized(
            "fn keep(y: &mut int) {}\n\
             fn through_local(x: int) -> int { let mut y = x; keep(y); y = y + 1; y }\n\
             fn use_it(n: int) -> int { through_local(n) }",
        );
        let caller = body_of(&module, "use_it");

        assert!(
            !caller.contains("call dce::through_local"),
            "through_local must be inlined for the test to exercise its stack region:\n{caller}"
        );
        assert!(
            caller.contains("alloca")
                && caller.contains("stack_save")
                && caller.contains("stack_restore"),
            "a live local allocation must retain its stack bracket:\n{caller}"
        );
    }

    #[test]
    fn unused_total_integer_and_float_call_chains_are_removed() {
        let module = optimized(
            "fn discard_int(x: int) -> int {\n\
                 let first = x + 1; let second = first * 2; x\n\
             }\n\
             fn discard_float(x: float) -> float {\n\
                 let first = x + 1.5; let second = first * 2.5; x\n\
             }",
        );
        for name in ["discard_int", "discard_float"] {
            let body = body_of(&module, name);
            assert!(
                !body.contains("call "),
                "the dead total call chain and its scaffolding must disappear from {name}:\n{body}"
            );
            assert!(
                !body.contains("alloca"),
                "ordinary DCE must collect the dead calls' cells in {name}:\n{body}"
            );
        }
    }

    #[test]
    fn an_unused_proven_returning_script_call_is_removed() {
        let module = optimized(
            "#[inline(never)]\n\
             fn increment(x: int) -> int { x + 1 }\n\
             fn discard(x: int) -> int { let unused = increment(x); x }",
        );
        let caller = body_of(&module, "discard");
        assert!(
            !caller.contains("call dce::increment"),
            "the unused terminating script call must disappear:\n{caller}"
        );
    }

    /// An empty effect row says nothing about termination. The recursive call is pure, but removing
    /// it would turn a diverging function into one that returns, so only the explicitly classified
    /// native numeric calls above may use the dead-call rule.
    #[test]
    fn an_unused_arbitrary_pure_call_is_retained() {
        let module = optimized(
            "fn diverges(x: int) -> int { diverges(x) }\n\
             fn retain(x: int) -> int { let unused = diverges(x); x }",
        );
        let body = body_of(&module, "retain");
        assert!(
            body.contains("call dce::diverges"),
            "purity alone must not delete a possibly diverging call:\n{body}"
        );
    }

    #[test]
    fn an_unused_mutating_script_call_is_retained() {
        let module = optimized(
            "#[inline(never)]\n\
             fn overwrite(x: &mut int) -> int { x = 1; 0 }\n\
             fn retain() -> int { let mut x = 0; let unused = overwrite(x); x }",
        );
        let caller = body_of(&module, "retain");
        assert!(
            caller.contains("call dce::overwrite"),
            "a call with a mutable argument must retain its effect:\n{caller}"
        );
    }

    #[test]
    fn an_unused_managed_script_result_is_retained() {
        let module = optimized(
            "#[inline(never)]\n\
             fn preserve(x: string) -> string { x }\n\
             fn retain(x: string) -> string { let unused = preserve(x); x }",
        );
        let caller = body_of(&module, "retain");
        assert!(
            caller.contains("call dce::preserve"),
            "a managed result must retain its ownership lifetime:\n{caller}"
        );
    }
}
