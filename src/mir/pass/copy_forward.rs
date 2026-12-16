// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Forwarding of redundant local storage.
//!
//! Value-call CSE cannot replace a repeated call's out-slot directly: expression equivalence says
//! that the values are equal, not that two mutable places may be aliased. It therefore emits the
//! universally safe `%dst = alloca; memcpy %src to %dst`. This pass performs the separate storage
//! proof and, when `%dst` has no independent identity, rewrites its reads to `%src` and removes the
//! copy and destination allocation.
//!
//! Lowering can also initialize a fresh local immediately before transferring it into its real
//! destination: `producer ... %temporary; move %temporary to %destination`. When the temporary has
//! exactly those two uses, the producer can target the final destination directly and both the
//! transfer and temporary allocation can be removed. Producers with an explicit destination are
//! supported uniformly: `store`, `memcpy`, `move`, `clone` and `call`; the final transfer may be a
//! `move` or a `memcpy`.
//!
//! The result-slot proof is deliberately narrow and linear. Both places must be local `alloca`s in
//! the same block, with the source allocated first. Each must have exactly one whole-place write;
//! the destination's must be the candidate `memcpy`. Every other use must be a direct immutable
//! read. This excludes projections, mutable arguments, ownership transfers and other escaping uses,
//! so there is no alias through which either place can change. Allocating the source first also
//! proves it outlives the destination across every `stack_restore`.

use std::{cell::OnceCell, iter::once};

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    OptimizationStage,
    dataflow::field_index,
    local_cells::{Access, LocalCells},
    site::{OperationIndex, OperationSite},
};
use crate::{
    containers::SVec2,
    mir::{
        self, BlockId, Function, Operation, OperationKind,
        edit::FunctionEdit,
        role::{MirType, ValueRole, ValueRoles},
        terminator::TerminatorKind,
        value::{ConstantId, ParameterId, ValueId},
    },
    module::{ModuleEnv, ProjectionIndex, id::Id},
    types::type_properties::concrete_type_is_trivial_copy,
};

#[derive(Clone, Copy)]
struct Definition {
    site: OperationSite,
}

#[derive(Default)]
struct Uses {
    references: usize,
    writes: usize,
    sole_write: Option<OperationSite>,
    unsafe_use: bool,
}

impl Uses {
    /// Summarizes the direct uses of the local `id`. Ownership transfers and in-place changes are
    /// writes; a call through the cell and an unmodelled use are unsafe.
    fn of(cells: &LocalCells, id: ValueId) -> Self {
        let mut uses = Self::default();
        let cell = cells
            .get(id)
            .expect("a forwarding candidate is a local allocation");
        for cell_use in cells.uses(cell) {
            uses.references += 1;
            match cell_use.access {
                Access::Read(_) => {}
                Access::Write(_)
                | Access::MoveOut(_)
                | Access::MoveIn(_)
                | Access::Modify
                | Access::Drop => {
                    uses.writes += 1;
                    uses.sole_write = (uses.writes == 1).then_some(cell_use.site);
                }
                Access::Callee | Access::Opaque => uses.unsafe_use = true,
            }
        }
        uses
    }

    fn is_stable(&self) -> bool {
        self.writes == 1 && !self.unsafe_use
    }
}

#[derive(Clone, Copy)]
struct Copy {
    site: OperationSite,
    source: ValueId,
    destination: ValueId,
}

struct ForwardedInitialization {
    producer_site: OperationSite,
    transfer_site: OperationSite,
    temporary: ValueId,
    destination: mir::Value,
}

impl ForwardedInitialization {
    /// The operations between the producer and the transfer, in their block.
    fn between(&self) -> std::ops::Range<usize> {
        self.producer_site.index.as_index() + 1..self.transfer_site.index.as_index()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PlaceRoot {
    Constant(ConstantId),
    Parameter(ParameterId),
    Result(ValueId),
}

#[derive(Clone, PartialEq, Eq)]
struct PlaceIdentity {
    root: PlaceRoot,
    fields: SVec2<ProjectionIndex>,
}

#[derive(Clone)]
enum OperandStorage {
    None,
    Place(PlaceIdentity),
    Unknown,
}

/// Rewrites provably redundant local storage, returning `None` when there is none.
pub(crate) fn forward_redundant_storage(
    func: &Function,
    env: ModuleEnv<'_>,
    stage: OptimizationStage<'_>,
) -> Option<Function> {
    let hoisted = hoist_transfer_field_addresses(func);
    let func = hoisted.as_ref().unwrap_or(func);
    let mut definitions = FxHashMap::default();
    let mut copies = Vec::new();
    for block in func.blocks() {
        for (index, operation) in func.block(block).operations().iter().enumerate() {
            let site = OperationSite {
                block,
                index: OperationIndex::from_index(index),
            };
            if matches!(operation.kind, OperationKind::Alloca { .. })
                && let Some(result) = operation.result_id()
            {
                definitions.insert(result, Definition { site });
            } else if matches!(operation.kind, OperationKind::Memcpy)
                && let [
                    mir::Value::Register(source),
                    mir::Value::Register(destination),
                ] = operation.operands.as_ref()
            {
                copies.push(Copy {
                    site,
                    source: *source,
                    destination: *destination,
                });
            }
        }
    }
    let mut forwarded_initializations = Vec::new();
    for block in func.blocks() {
        let operations = func.block(block).operations();
        // The latest operation of this block referencing each register, so that a transfer finds
        // its temporary's producer in one forward sweep.
        let mut last_reference = FxHashMap::default();
        for (index, transfer) in operations.iter().enumerate() {
            let previous = match transfer.operands.first() {
                Some(mir::Value::Register(source)) => last_reference.get(source).copied(),
                _ => None,
            };
            for operand in transfer.operands.iter() {
                if let mir::Value::Register(id) = operand {
                    last_reference.insert(*id, index);
                }
            }
            if !matches!(
                transfer.kind,
                OperationKind::Move | OperationKind::MoveBytes { .. } | OperationKind::Memcpy
            ) {
                continue;
            }
            let [mir::Value::Register(transfer_source), destination, ..] =
                transfer.operands.as_ref()
            else {
                continue;
            };
            let Some(producer_index) = previous else {
                continue;
            };
            let producer = &operations[producer_index];
            let Some(destination_index) = initialization_destination_index(producer) else {
                continue;
            };
            let mir::Value::Register(temporary) = &producer.operands[destination_index] else {
                continue;
            };
            if temporary != transfer_source || !definitions.contains_key(temporary) {
                continue;
            }
            let producer_site = OperationSite {
                block,
                index: OperationIndex::from_index(producer_index),
            };
            // The alloca may be in a dominating block. The existing transfer proves its final
            // destination is available at this exact point; the use census below is what removes
            // any independent path-sensitive role for the temporary.
            forwarded_initializations.push(ForwardedInitialization {
                producer_site,
                transfer_site: OperationSite {
                    block,
                    index: OperationIndex::from_index(index),
                },
                temporary: *temporary,
                destination: destination.clone(),
            });
        }
    }
    // Keeping all three operations in one block makes allocation order a lifetime proof: the
    // earlier source cannot be popped while the later destination remains live.
    copies.retain(|copy| {
        let Some(source) = definitions.get(&copy.source) else {
            return false;
        };
        let Some(destination) = definitions.get(&copy.destination) else {
            return false;
        };
        source.site.block == copy.site.block
            && destination.site.block == copy.site.block
            && source.site.index.as_u32() < destination.site.index.as_u32()
            && destination.site.index.as_u32() < copy.site.index.as_u32()
    });
    if copies.is_empty() && forwarded_initializations.is_empty() {
        return None;
    }
    // Place identities are only needed by initialization retargeting. Avoid indexing every result
    // in rounds whose structural scan found only the original CSE-copy forwarding candidates.
    let operation_definitions: FxHashMap<_, _> = if forwarded_initializations.is_empty() {
        FxHashMap::default()
    } else {
        func.blocks()
            .flat_map(|block| func.block(block).operations())
            .filter_map(|operation| operation.result_id().map(|result| (result, operation)))
            .collect()
    };

    // Only places participating in a structurally viable copy need their uses summarized.
    let participants: FxHashSet<ValueId> = copies
        .iter()
        .flat_map(|copy| [copy.source, copy.destination])
        .chain(forwarded_initializations.iter().flat_map(|forwarded| {
            let destination = match forwarded.destination {
                mir::Value::Register(destination) if definitions.contains_key(&destination) => {
                    Some(destination)
                }
                _ => None,
            };
            once(forwarded.temporary).chain(destination)
        }))
        .collect();
    let cells = LocalCells::of_matching(func, |id, _| participants.contains(&id));
    let uses: FxHashMap<ValueId, Uses> = participants
        .iter()
        .map(|&id| (id, Uses::of(&cells, id)))
        .collect();

    let mut replacements: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let mut removed: FxHashMap<BlockId, FxHashSet<OperationIndex>> = FxHashMap::default();
    let mut retargeted = Vec::new();
    let forwarded_initializations: Vec<_> = forwarded_initializations
        .into_iter()
        .filter(|forwarded| {
            let temporary_uses = &uses[&forwarded.temporary];
            temporary_uses.references == 2 && !temporary_uses.unsafe_use
        })
        .collect();
    let producer_to_forwarding: FxHashMap<_, _> = forwarded_initializations
        .iter()
        .enumerate()
        .map(|(index, forwarded)| (forwarded.producer_site, index))
        .collect();
    let mut consumed = FxHashSet::default();
    let mut blocked = FxHashSet::default();
    let mut forwarded_temporaries = FxHashSet::default();
    let mut storage_cache = FxHashMap::default();
    if operation_definitions
        .values()
        .any(|operation| matches!(operation.kind, OperationKind::Load))
    {
        // Loaded place pointers alias existing storage in both stages. Seed only pointer-valued
        // loads, so ordinary loaded values remain eligible for forwarding.
        let roles = ValueRoles::derive(func);
        for (&id, operation) in &operation_definitions {
            if matches!(operation.kind, OperationKind::Load)
                && roles
                    .get(&mir::Value::Register(id), func.constants())
                    .is_some_and(|role| {
                        matches!(
                            &*role,
                            ValueRole::Place(_)
                                | ValueRole::Materialized(MirType::Pointer(_))
                                | ValueRole::OpenProjection { .. }
                        )
                    })
            {
                storage_cache.insert(id, OperandStorage::Unknown);
            }
        }
    }
    let private = OnceCell::new();
    for start in 0..forwarded_initializations.len() {
        if consumed.contains(&start) || blocked.contains(&start) {
            continue;
        }
        let first = &forwarded_initializations[start];
        let producer = operation_at(func, first.producer_site);
        let mut current = start;
        let mut last_safe = None;
        let mut chain = Vec::new();
        loop {
            let forwarded = &forwarded_initializations[current];
            chain.push(current);
            if !can_retarget_initialization(
                producer,
                &forwarded.destination,
                func,
                &operation_definitions,
                &mut storage_cache,
                &private,
                env,
                stage,
            ) || !initializing_early_is_unobserved(
                chain
                    .iter()
                    .flat_map(|&link| forwarded_initializations[link].between()),
                &forwarded.destination,
                first.producer_site,
                func,
                &operation_definitions,
                &mut storage_cache,
                &private,
            ) {
                break;
            }
            last_safe = Some(current);
            let Some(next) = producer_to_forwarding
                .get(&forwarded.transfer_site)
                .copied()
            else {
                break;
            };
            current = next;
        }
        let Some(last_safe) = last_safe else {
            continue;
        };

        retargeted.push((
            first.producer_site,
            forwarded_initializations[last_safe].destination.clone(),
        ));
        let mut current = start;
        loop {
            let forwarded = &forwarded_initializations[current];
            consumed.insert(current);
            forwarded_temporaries.insert(forwarded.temporary);
            removed
                .entry(forwarded.transfer_site.block)
                .or_default()
                .insert(forwarded.transfer_site.index);
            let definition = definitions[&forwarded.temporary];
            removed
                .entry(definition.site.block)
                .or_default()
                .insert(definition.site.index);
            if current == last_safe {
                if let Some(next) = producer_to_forwarding
                    .get(&forwarded.transfer_site)
                    .copied()
                {
                    // This producer operation is being removed as the transfer above. If the root
                    // producer could not safely target the following destination, that following
                    // candidate cannot be applied independently to the removed operation.
                    blocked.insert(next);
                }
                break;
            }
            current = producer_to_forwarding[&forwarded.transfer_site];
        }
    }
    // A destination allocated after the producer cannot be what the producer initializes. When
    // the transfer is its first use and its only whole write, the destination can instead be the
    // temporary, allocated before it and so released no earlier.
    for (index, forwarded) in forwarded_initializations.iter().enumerate() {
        let mir::Value::Register(destination) = forwarded.destination else {
            continue;
        };
        let transfer = forwarded.transfer_site;
        if consumed.contains(&index)
            || forwarded_temporaries.contains(&destination)
            || replacements.contains_key(&destination)
            // Its producer, a transfer coalesced above, is gone.
            || replacements.contains_key(&forwarded.temporary)
            || !definitions.get(&destination).is_some_and(|definition| {
                definition.site.block == transfer.block
                    && definition.site.index.as_index() > forwarded.producer_site.index.as_index()
            })
        {
            continue;
        }
        let cell = cells
            .get(destination)
            .expect("a transfer destination is a participant");
        let transferred_first = cells.uses(cell).iter().all(|cell_use| {
            if cell_use.site == transfer {
                return true;
            }
            let later = cell_use.site.block != transfer.block
                || cell_use.site.index.as_index() > transfer.index.as_index();
            later && !matches!(cell_use.access, Access::Write(_) | Access::MoveIn(_))
        });
        if !transferred_first {
            continue;
        }
        consumed.insert(index);
        forwarded_temporaries.insert(forwarded.temporary);
        replacements.insert(destination, forwarded.temporary);
        removed
            .entry(transfer.block)
            .or_default()
            .insert(transfer.index);
        let definition = definitions[&destination];
        removed
            .entry(definition.site.block)
            .or_default()
            .insert(definition.site.index);
    }
    for copy in copies {
        // Initialization forwarding may already have consumed this transfer and retargeted its
        // producer to the copy's destination. Its operands describe the old function at that
        // point, so applying the ordinary destination-to-source replacement too would undo the
        // retargeting after the source allocation has been removed.
        if removed
            .get(&copy.site.block)
            .is_some_and(|indices| indices.contains(&copy.site.index))
        {
            continue;
        }
        if forwarded_temporaries.contains(&copy.destination) {
            continue;
        }
        let destination_definition = definitions[&copy.destination];
        let source_uses = &uses[&copy.source];
        let destination_uses = &uses[&copy.destination];
        if !source_uses.is_stable()
            || !destination_uses.is_stable()
            || destination_uses.sole_write != Some(copy.site)
        {
            continue;
        }

        // Copies are encountered in execution order. A source already forwarded by an earlier
        // copy therefore names its final representative directly, keeping chains linear.
        let source = replacements
            .get(&copy.source)
            .copied()
            .unwrap_or(copy.source);
        replacements.insert(copy.destination, source);
        removed
            .entry(copy.site.block)
            .or_default()
            .insert(copy.site.index);
        removed
            .entry(destination_definition.site.block)
            .or_default()
            .insert(destination_definition.site.index);
    }
    if replacements.is_empty() && retargeted.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    for (site, destination) in retargeted {
        let producer = &mut edit.block_mut(site.block).operations[site.index.as_index()];
        let destination_index = initialization_destination_index(producer)
            .expect("a selected initialization producer must retain its destination");
        producer.operands[destination_index] = destination;
    }
    edit.visit_operands_mut(|operand| {
        if let mir::Value::Register(id) = operand
            && let Some(representative) = replacements.get(id)
        {
            *id = *representative;
        }
    });
    for (block, indices) in removed {
        let mut index = 0;
        edit.block_mut(block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    Some(edit.finish_unverified())
}

/// RHS-first assignment can put a fixed structural field address between a producer and its
/// transfer. Address computation reads no stored value, so move it before the producer to expose
/// the existing forwarding proof. Never do this for payload indirections or accessor calls.
/// The caller discards this speculative reorder when no storage can be forwarded.
fn hoist_transfer_field_addresses(func: &Function) -> Option<Function> {
    let mut sites = Vec::new();
    for block in func.blocks() {
        for (index, triple) in func.block(block).operations().windows(3).enumerate() {
            let [producer, address, transfer] = triple else {
                unreachable!()
            };
            if initialization_destination_index(producer).is_none()
                || producer.result_id().is_some()
                || !matches!(
                    address.kind,
                    OperationKind::Subfield {
                        variant_payload: false,
                        has_layout_witness: false,
                        ..
                    }
                )
                || address.operands.len() != 2
                || field_index(&address.operands[1], func).is_none()
                || !matches!(
                    transfer.kind,
                    OperationKind::Move | OperationKind::MoveBytes { .. } | OperationKind::Memcpy
                )
                || transfer.operands.get(1)
                    != address.result_id().map(mir::Value::Register).as_ref()
            {
                continue;
            }
            sites.push((block, index));
        }
    }
    if sites.is_empty() {
        return None;
    }
    let mut edit = FunctionEdit::new(func.clone());
    for (block, index) in sites {
        edit.block_mut(block).operations.swap(index, index + 1);
    }
    Some(edit.finish_unverified())
}

fn initialization_destination_index(operation: &Operation) -> Option<usize> {
    match operation.kind {
        OperationKind::Store
        | OperationKind::Memcpy
        | OperationKind::Move
        | OperationKind::MoveBytes { .. }
        | OperationKind::Clone { .. } => Some(1),
        OperationKind::Call { .. } => operation.operands.len().checked_sub(1),
        _ => None,
    }
}

fn operation_at(func: &Function, site: OperationSite) -> &Operation {
    &func.block(site.block).operations()[site.index.as_index()]
}

#[allow(clippy::too_many_arguments)]
fn can_retarget_initialization(
    producer: &Operation,
    destination: &mir::Value,
    func: &Function,
    definitions: &FxHashMap<ValueId, &Operation>,
    storage_cache: &mut FxHashMap<ValueId, OperandStorage>,
    private: &OnceCell<FxHashSet<ValueId>>,
    env: ModuleEnv<'_>,
    stage: OptimizationStage<'_>,
) -> bool {
    let Some(destination_index) = initialization_destination_index(producer) else {
        return false;
    };
    if matches!(
        producer.kind,
        OperationKind::Call { .. } | OperationKind::Clone { .. }
    ) {
        let callee_index = if matches!(producer.kind, OperationKind::Call { .. }) {
            0
        } else {
            2
        };
        if matches!(stage, OptimizationStage::Semantic { .. })
            && initialization_is_trivial_copy(producer, env)
            && resolved_callee_is_native(&producer.operands[callee_index], env)
        {
            // Native calls first compute an owned HIR result and only then store it through the MIR
            // return place. Retargeting therefore cannot clobber an aliased input while it is read.
            // Physical dispatch has no such blanket guarantee for aliased inputs and outputs.
            return true;
        }
    }

    producer
        .operands
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != destination_index)
        .all(|(_, input)| {
            operands_are_disjoint(
                input,
                destination,
                func,
                definitions,
                storage_cache,
                private,
            )
        })
}

/// Whether the operations at `between`, in the producer's block, can neither observe nor define
/// `destination`, which the producer would then initialize before them.
fn initializing_early_is_unobserved(
    mut between: impl Iterator<Item = usize>,
    destination: &mir::Value,
    producer: OperationSite,
    func: &Function,
    definitions: &FxHashMap<ValueId, &Operation>,
    storage_cache: &mut FxHashMap<ValueId, OperandStorage>,
    private: &OnceCell<FxHashSet<ValueId>>,
) -> bool {
    let operations = func.block(producer.block).operations();
    between.all(|index| {
        let operation = &operations[index];
        operation.result_id().map(mir::Value::Register).as_ref() != Some(destination)
            && operation.operands.iter().all(|operand| {
                operands_are_disjoint(
                    operand,
                    destination,
                    func,
                    definitions,
                    storage_cache,
                    private,
                )
            })
    })
}

fn initialization_is_trivial_copy(producer: &Operation, env: ModuleEnv<'_>) -> bool {
    let ty = match &producer.kind {
        OperationKind::Call { ty, .. } => ty.ret(),
        OperationKind::Clone { ty } => *ty,
        _ => return false,
    };
    concrete_type_is_trivial_copy(ty, &env)
}

fn resolved_callee_is_native(callee: &mir::Value, env: ModuleEnv<'_>) -> bool {
    let mir::Value::Function(id) = callee else {
        return false;
    };
    let module = if id.module == env.current.module_id() {
        Some(env.current)
    } else {
        env.modules.get(id.module).and_then(|entry| entry.module())
    };
    module
        .and_then(|module| module.get_function_by_id(id.function))
        .is_some_and(|function| function.code.as_script().is_none())
}

fn operands_are_disjoint(
    first: &mir::Value,
    second: &mir::Value,
    func: &Function,
    definitions: &FxHashMap<ValueId, &Operation>,
    storage_cache: &mut FxHashMap<ValueId, OperandStorage>,
    private: &OnceCell<FxHashSet<ValueId>>,
) -> bool {
    let is_private = |place: &PlaceIdentity| {
        matches!(place.root, PlaceRoot::Result(root) if private
            .get_or_init(|| private_allocas(func, definitions))
            .contains(&root))
    };
    match (
        operand_storage(first, func, definitions, storage_cache),
        operand_storage(second, func, definitions, storage_cache),
    ) {
        (OperandStorage::None, _) | (_, OperandStorage::None) => true,
        (OperandStorage::Place(first), OperandStorage::Place(second)) => {
            if first.root != second.root {
                return true;
            }
            first
                .fields
                .iter()
                .zip(&second.fields)
                .any(|(first, second)| first != second)
        }
        // No pointer this function obtains can reach a local whose address never escapes.
        (OperandStorage::Place(place), OperandStorage::Unknown)
        | (OperandStorage::Unknown, OperandStorage::Place(place)) => is_private(&place),
        (OperandStorage::Unknown, OperandStorage::Unknown) => false,
    }
}

/// The local `alloca`s whose address never escapes: every use of them, or of a field projected
/// from them, reads or writes the place itself, or passes it to a call returning a value.
///
/// A pointer the function loads, or an accessor returns, can only point into such a local if its
/// address was stored as a value or handed to a place-returning call, which both disqualify it.
fn private_allocas(
    func: &Function,
    definitions: &FxHashMap<ValueId, &Operation>,
) -> FxHashSet<ValueId> {
    // The local each field projection is rooted in.
    fn root(
        id: ValueId,
        definitions: &FxHashMap<ValueId, &Operation>,
        roots: &mut FxHashMap<ValueId, Option<ValueId>>,
    ) -> Option<ValueId> {
        if let Some(root) = roots.get(&id) {
            return *root;
        }
        let found = match definitions
            .get(&id)
            .map(|operation| (&operation.kind, *operation))
        {
            Some((OperationKind::Alloca { .. } | OperationKind::AllocaPlace { .. }, _)) => Some(id),
            Some((OperationKind::Subfield { .. }, operation)) => match &operation.operands[0] {
                mir::Value::Register(base) => root(*base, definitions, roots),
                _ => None,
            },
            _ => None,
        };
        roots.insert(id, found);
        found
    }

    let mut roots = FxHashMap::default();
    let mut locals = FxHashSet::default();
    let mut escaped = FxHashSet::default();
    for block in func.blocks() {
        let basic_block = func.block(block);
        let invoked = match &basic_block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        };
        for operation in basic_block.operations().iter().chain(invoked) {
            for (position, operand) in operation.operands.iter().enumerate() {
                let mir::Value::Register(id) = operand else {
                    continue;
                };
                let Some(local) = root(*id, definitions, &mut roots) else {
                    continue;
                };
                locals.insert(local);
                let in_place = match (&operation.kind, position) {
                    (OperationKind::Subfield { .. }, 0)
                    | (
                        OperationKind::Load
                        | OperationKind::CompareEqual
                        | OperationKind::ExtractTag
                        | OperationKind::ExtractPayloadIndirection
                        | OperationKind::IsInitialized
                        | OperationKind::Clear
                        | OperationKind::Drop { .. }
                        | OperationKind::DropInitialized { .. },
                        0,
                    )
                    | (OperationKind::Store, 1)
                    | (
                        OperationKind::Memcpy
                        | OperationKind::Move
                        | OperationKind::Replace
                        | OperationKind::MoveBytes { .. }
                        | OperationKind::Clone { .. },
                        0 | 1,
                    ) => true,
                    (OperationKind::Call { ty, .. }, 1..) => !ty.result_convention.returns_borrow(),
                    _ => false,
                };
                if !in_place {
                    escaped.insert(local);
                }
            }
        }
        if !matches!(basic_block.terminator().kind, TerminatorKind::Invoke { .. }) {
            for operand in basic_block.terminator().operands() {
                if let mir::Value::Register(id) = operand
                    && let Some(local) = root(*id, definitions, &mut roots)
                {
                    escaped.insert(local);
                }
            }
        }
    }
    locals.retain(|local| !escaped.contains(local));
    locals
}

fn operand_storage(
    operand: &mir::Value,
    func: &Function,
    definitions: &FxHashMap<ValueId, &Operation>,
    cache: &mut FxHashMap<ValueId, OperandStorage>,
) -> OperandStorage {
    match operand {
        mir::Value::Constant(id) => OperandStorage::Place(PlaceIdentity {
            root: PlaceRoot::Constant(*id),
            fields: SVec2::new(),
        }),
        mir::Value::Parameter(id) => OperandStorage::Place(PlaceIdentity {
            root: PlaceRoot::Parameter(*id),
            fields: SVec2::new(),
        }),
        mir::Value::Register(id) => {
            if let Some(storage) = cache.get(id) {
                return storage.clone();
            }
            let storage = match definitions.get(id).map(|operation| &operation.kind) {
                Some(OperationKind::Subfield { .. }) => {
                    let operation = definitions[id];
                    match (
                        operand_storage(&operation.operands[0], func, definitions, cache),
                        field_index(&operation.operands[1], func),
                    ) {
                        (OperandStorage::Place(mut place), Some(field)) => {
                            place.fields.push(field);
                            OperandStorage::Place(place)
                        }
                        _ => OperandStorage::Unknown,
                    }
                }
                // Projections and loaded pointers can alias existing storage. A new register is
                // not a new allocation; retain staging unless its provenance is known here.
                Some(
                    OperationKind::Project { .. }
                    | OperationKind::AddressOffset { .. }
                    | OperationKind::AddressOffsetPlace { .. },
                )
                | None => OperandStorage::Unknown,
                Some(_) => OperandStorage::Place(PlaceIdentity {
                    root: PlaceRoot::Result(*id),
                    fields: SVec2::new(),
                }),
            };
            cache.insert(*id, storage.clone());
            storage
        }
        mir::Value::Function(_)
        | mir::Value::Dictionary(_)
        | mir::Value::Subscript(_)
        | mir::Value::Evidence(_)
        | mir::Value::Pattern(_) => OperandStorage::None,
    }
}

#[cfg(test)]
mod tests {
    use ustr::ustr;

    use super::{OptimizationStage, hoist_transfer_field_addresses};
    use crate::mir::pass::SemanticCallees;
    use crate::{
        CompilerSession, ExecutionTarget, Location, MirOptimization, Path,
        compiler::MirArtifacts,
        format::FormatWith,
        hir::{
            function::ArgConvention,
            value::{LiteralValue, Value},
        },
        mir::{
            self, Function, FunctionBodies, Operation, ParameterKind, builder::FunctionBuilder,
            edit::FunctionEdit, pass::dce, profile::MirInstructionCounts, terminator::Terminator,
            verify::verify_physical_function,
        },
        module::ModuleEnv,
        std::{logic::bool_type, math::int_type, string::string_type},
        types::r#type::tuple_type,
    };

    fn optimized(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir("copy_forward", src)
    }

    fn forward_redundant_storage(
        func: &Function,
        env: ModuleEnv<'_>,
        session: &CompilerSession,
    ) -> Option<Function> {
        super::forward_redundant_storage(
            func,
            env,
            OptimizationStage::Semantic(SemanticCallees::new(session, None)),
        )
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

    /// The operands of the calls to `callee` in `body`, each value argument named by the place it
    /// was loaded from.
    fn call_places<'a>(body: &'a str, callee: &str) -> Vec<Vec<&'a str>> {
        let loaded_from = |operand: &'a str| {
            body.lines()
                .find_map(|line| {
                    line.trim()
                        .strip_prefix(&format!("{operand}: "))?
                        .split_once(" = load ")
                        .map(|(_, place)| place)
                })
                .unwrap_or(operand)
        };
        body.lines()
            .filter(|line| line.contains(callee))
            .map(|line| {
                line.split_once('(')
                    .unwrap()
                    .1
                    .trim_end_matches(')')
                    .split(", ")
                    .map(loaded_from)
                    .collect()
            })
            .collect()
    }

    fn profile_repeated(optimization: MirOptimization) -> MirInstructionCounts {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(optimization);
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                "fn repeated(x: int, y: int) -> int { (x - y) * (x - y) }",
                "copy_forward_profile",
                Path::single_str("copy_forward_profile"),
            )
            .unwrap()
            .module_id;
        let entry = session
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr("repeated"))
            .unwrap();
        let (result, profile) = session
            .run_mir_entry_profiled(
                module_id,
                entry,
                vec![Value::native(9isize), Value::native(4isize)],
            )
            .unwrap();
        assert_eq!(result.into_primitive_ty::<isize>().unwrap(), 25);
        profile.total().clone()
    }

    fn forwarded_move_chain(env: ModuleEnv<'_>) -> Function {
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("move_chain".into(), Default::default());
        let result = builder.add_parameter(int_type(), ParameterKind::Return);
        let block = builder.add_block();
        let source = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let first = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let second = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let constant = builder.add_constant(int_type(), LiteralValue::new_native(1isize), &env);
        builder.append_operation(
            block,
            Operation::store(span, mir::Value::Constant(constant), source.clone()),
        );
        builder.append_operation(block, Operation::move_value(span, source, first.clone()));
        builder.append_operation(block, Operation::move_value(span, first, second.clone()));
        builder.append_operation(
            block,
            Operation::move_value(span, second, mir::Value::Parameter(result)),
        );
        builder.set_terminator(block, Terminator::ret(span));
        builder.finish(env)
    }

    #[test]
    fn forwarding_preserves_aliased_call_and_transfer_inputs() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let semantic = MirArtifacts::build(env.current, env.modules);
        let stage = OptimizationStage::Physical {
            module: env.current.module_id(),
            bodies: &FunctionBodies::new(),
            semantic: &semantic,
        };
        let span = Location::new_synthesized();
        for native in [false, true] {
            for address_kind in ["direct", "offset", "loaded"] {
                let mut builder =
                    FunctionBuilder::new("aliased_physical_result".into(), Default::default());
                let base = mir::Value::Parameter(
                    builder
                        .add_parameter(int_type(), ParameterKind::Place(ArgConvention::MutableRef)),
                );
                let result =
                    mir::Value::Parameter(builder.add_parameter(int_type(), ParameterKind::Return));
                let block = builder.add_block();
                let (input, destination) = if address_kind == "offset" {
                    let zero =
                        builder.add_constant(int_type(), LiteralValue::new_native(0isize), &env);
                    let offset = mir::Value::Constant(zero);
                    let address = || {
                        Operation::address_offset(
                            span,
                            base.clone(),
                            offset.clone(),
                            int_type(),
                            None,
                        )
                    };
                    (
                        builder.append_operation(block, address()).unwrap(),
                        builder.append_operation(block, address()).unwrap(),
                    )
                } else if address_kind == "loaded" {
                    let slot = builder
                        .append_operation(block, Operation::alloca_place(span, int_type()))
                        .unwrap();
                    builder.append_operation(
                        block,
                        Operation::store(span, base.clone(), slot.clone()),
                    );
                    (
                        builder
                            .append_operation(block, Operation::load(span, slot.clone()))
                            .unwrap(),
                        builder
                            .append_operation(block, Operation::load(span, slot))
                            .unwrap(),
                    )
                } else {
                    (base.clone(), base.clone())
                };
                let temporary = builder
                    .append_operation(block, Operation::alloca(span, int_type()))
                    .unwrap();
                let producer = if native {
                    let (callee, ty) = session.known_callees().int_add();
                    Operation::call(
                        span,
                        mir::Value::Function(callee),
                        [input.clone(), input, temporary.clone()],
                        ty.clone(),
                    )
                } else {
                    Operation::memcpy(span, input, temporary.clone())
                };
                builder.append_operation(block, producer);
                builder
                    .append_operation(block, Operation::move_value(span, temporary, destination));
                builder.append_operation(block, Operation::memcpy(span, base, result));
                builder.set_terminator(block, Terminator::ret(span));
                let body = builder.finish_unverified();
                verify_physical_function(&body, env);
                assert!(
                    super::forward_redundant_storage(&body, env, stage).is_none(),
                    "native={native}, address_kind={address_kind}"
                );
                if address_kind != "offset" {
                    // Semantic MIR also loads place pointers. Transfers must preserve their
                    // aliasing; boxed scalar native calls retain their read-before-write shortcut.
                    assert_eq!(
                        forward_redundant_storage(&body, env, &session).is_some(),
                        native,
                        "semantic: native={native}, address_kind={address_kind}"
                    );
                }
            }
        }
    }

    #[test]
    fn initialization_observation_prevents_storage_forwarding_and_removal() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder =
            FunctionBuilder::new("observed_initialization".into(), Default::default());
        let result =
            mir::Value::Parameter(builder.add_parameter(bool_type(), ParameterKind::Return));
        let block = builder.add_block();
        let source = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let destination = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let one = builder.add_constant(int_type(), LiteralValue::new_native(1isize), &env);
        builder.append_operation(
            block,
            Operation::store(span, mir::Value::Constant(one), source.clone()),
        );
        let present = builder
            .append_operation(block, Operation::is_initialized(span, destination.clone()))
            .unwrap();
        builder.append_operation(block, Operation::store(span, present, result));
        builder.append_operation(
            block,
            Operation::memcpy(span, source.clone(), destination.clone()),
        );
        builder.append_operation(block, Operation::load(span, source));
        builder.append_operation(block, Operation::load(span, destination));
        builder.set_terminator(block, Terminator::ret(span));
        let body = builder.finish(env);
        verify_physical_function(&body, env);
        assert!(forward_redundant_storage(&body, env, &session).is_none());
        assert!(dce::remove_dead_storage(&body).is_none());
    }

    /// A pair `let` parameter is passed as a place, unlike an `int` one.
    fn staged_memcpy(env: ModuleEnv<'_>) -> Function {
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("staged_memcpy".into(), Default::default());
        let pair = tuple_type([int_type(), int_type()]);
        let source = builder.add_parameter(pair, ParameterKind::Place(ArgConvention::Let));
        let result = builder.add_parameter(pair, ParameterKind::Return);
        let block = builder.add_block();
        let temporary = builder
            .append_operation(block, Operation::alloca(span, pair))
            .unwrap();
        builder.append_operation(
            block,
            Operation::memcpy(span, mir::Value::Parameter(source), temporary.clone()),
        );
        builder.append_operation(
            block,
            Operation::memcpy(span, temporary, mir::Value::Parameter(result)),
        );
        builder.set_terminator(block, Terminator::ret(span));
        builder.finish(env)
    }

    #[test]
    fn a_repeated_trivial_call_reuses_the_first_result_place() {
        let module = optimized("fn repeated(x: int, y: int) -> int { (x - y) * (x - y) }");
        let body = body_of(&module, "repeated");

        assert_eq!(
            body.matches("Num<std::int>::sub").count(),
            1,
            "call CSE must compute the subtraction once:\n{body}"
        );
        assert!(
            !body.contains("memcpy"),
            "copy forwarding must reuse its result place directly:\n{body}"
        );
    }

    #[test]
    fn a_repeated_trivial_call_executes_less_optimized_mir() {
        let raw = profile_repeated(MirOptimization::Disabled);
        let optimized = profile_repeated(MirOptimization::Enabled);

        assert!(
            optimized.total() < raw.total(),
            "the optimized repeated call must execute less MIR: raw {}, optimized {}",
            raw.total(),
            optimized.total()
        );
    }

    #[test]
    fn a_copy_immediately_moved_to_its_destination_skips_staging_storage() {
        let module = optimized("[1] |> map(|x| x)");
        // The array clone's element loop transfers between two loaded element addresses, which
        // this pass cannot prove disjoint, so it keeps its staging slot.
        let lines: Vec<_> = module
            .split("\nfn ")
            .filter(|function| !function.starts_with("std::Value<[std::int]>::clone"))
            .flat_map(str::lines)
            .map(str::trim)
            .collect();
        let staged = lines.windows(2).any(|pair| {
            let Some((_, temporary)) = pair[0]
                .strip_prefix("memcpy ")
                .and_then(|copy| copy.split_once(" to "))
            else {
                return false;
            };
            pair[1]
                .strip_prefix("move ")
                .and_then(|moved| moved.split_once(" to "))
                .is_some_and(|(source, _)| source == temporary)
        });

        assert!(
            !staged,
            "a trivial copy must target the final move destination directly:\n{module}"
        );
    }

    #[test]
    fn a_native_call_result_is_stored_back_in_place() {
        let module = optimized(
            "fn keep(x: &mut int) {} fn increment(mut x: int) -> int { keep(x); x = x + 1; x }",
        );
        let body = body_of(&module, "increment");
        let [arguments] = call_places(body, "Num<std::int>::add")
            .try_into()
            .unwrap_or_else(|_| panic!("increment has one add call:\n{body}"));
        let result = body
            .lines()
            .find(|line| line.contains("Num<std::int>::add"))
            .and_then(|line| line.trim().split(':').next())
            .expect("the add call defines its result");

        assert!(
            body.contains(&format!("store {result} to {}", arguments[0])),
            "native add's result must be stored directly into the left-hand side:\n{body}"
        );
    }

    #[test]
    fn a_stored_value_is_written_directly_to_its_assignment_destination() {
        let module = optimized("fn replace(mut x: int) -> int { x = 1; x }");
        let body = body_of(&module, "replace");

        assert_eq!(body.matches("alloca int").count(), 0, "{body}");
        assert!(
            body.lines().any(|line| line.trim() == "ret @c0"),
            "the constant must be returned directly:\n{body}"
        );
    }

    #[test]
    fn a_chain_of_moves_is_collapsed_in_one_linear_sweep() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let source = forwarded_move_chain(env);
        let forwarded = forward_redundant_storage(&source, env, &session)
            .expect("the move chain must be forwarded");
        let body = forwarded.format_with(&env).to_string();

        assert_eq!(body.matches("alloca int").count(), 0, "{body}");
        assert_eq!(body.matches("move ").count(), 0, "{body}");
        assert!(body.contains("store @c0 to %p0"), "{body}");
    }

    #[test]
    fn a_memcpy_followed_by_a_final_memcpy_is_forwarded_once() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let source = staged_memcpy(env);
        let forwarded = forward_redundant_storage(&source, env, &session)
            .expect("the staging memcpy must be forwarded");
        let body = forwarded.format_with(&env).to_string();

        assert_eq!(body.matches("alloca (int, int)").count(), 0, "{body}");
        assert_eq!(body.matches("memcpy ").count(), 1, "{body}");
        assert!(body.contains("memcpy %p0 to %p1"), "{body}");
    }

    #[test]
    fn an_initialization_copy_is_not_forwarded_twice() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("initialization_copy".into(), Default::default());
        let result = builder.add_parameter(int_type(), ParameterKind::Return);
        let block = builder.add_block();
        let temporary = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let destination = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let initialized = builder.add_constant(int_type(), LiteralValue::new_native(1isize), &env);
        let returned = builder.add_constant(int_type(), LiteralValue::new_native(0isize), &env);
        builder.append_operation(
            block,
            Operation::store(span, mir::Value::Constant(initialized), temporary.clone()),
        );
        builder.append_operation(block, Operation::memcpy(span, temporary, destination));
        builder.append_operation(
            block,
            Operation::store(
                span,
                mir::Value::Constant(returned),
                mir::Value::Parameter(result),
            ),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let source = builder.finish(env);

        let forwarded = forward_redundant_storage(&source, env, &session)
            .expect("the initialization must target its destination directly");
        let roles = mir::role::check_function_operand_roles(&forwarded);
        mir::verify::verify_function_with_roles(&forwarded, env, roles);
        let body = forwarded.format_with(&env).to_string();

        assert_eq!(body.matches("alloca int").count(), 1, "{body}");
        assert!(!body.contains("memcpy"), "{body}");
    }

    #[test]
    fn a_clone_is_forwarded_to_its_final_destination() {
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                "fn copy(x: string) -> string { x }",
                "copy_forward_clone",
                Path::single_str("copy_forward_clone"),
            )
            .unwrap()
            .module_id;
        let module = session.expect_fresh_module(module_id);
        let copy = module.get_local_function_id(ustr("copy")).unwrap();
        let raw = session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .unwrap()
            .get(copy)
            .unwrap();
        let clone = raw
            .blocks()
            .flat_map(|block| raw.block(block).operations())
            .find(|operation| matches!(operation.kind, mir::OperationKind::Clone { .. }))
            .expect("copying a string must use Value::clone");
        let callee = clone.operands[2].clone();
        let env = session.modules().env_for(module);
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("staged_clone".into(), Default::default());
        let source = builder.add_parameter(string_type(), ParameterKind::Place(ArgConvention::Let));
        let result = builder.add_parameter(string_type(), ParameterKind::Return);
        let block = builder.add_block();
        let temporary = builder
            .append_operation(block, Operation::alloca(span, string_type()))
            .unwrap();
        builder.append_operation(
            block,
            Operation::clone_value(
                span,
                mir::Value::Parameter(source),
                temporary.clone(),
                callee,
                string_type(),
            ),
        );
        builder.append_operation(
            block,
            Operation::move_value(span, temporary, mir::Value::Parameter(result)),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let staged = builder.finish(env);
        let forwarded = forward_redundant_storage(&staged, env, &session)
            .expect("the staged clone must be forwarded");
        let body = forwarded.format_with(&env).to_string();

        assert_eq!(body.matches("alloca string").count(), 0, "{body}");
        assert_eq!(body.matches("move ").count(), 0, "{body}");
        assert!(body.contains("clone string %p0 to %p1"), "{body}");
    }

    #[test]
    fn a_script_call_result_does_not_overwrite_its_aliased_argument() {
        let module = optimized(
            "struct Pair { a: int, b: int }\n\
             fn recursive(x: Pair) -> Pair {\n\
                 if x.a == 0 { x } else { recursive(Pair { a: x.a - 1, b: x.b }) }\n\
             }\n\
             fn update(mut x: Pair) -> Pair { x = recursive(x); x }",
        );
        let body = body_of(&module, "update");
        let lines: Vec<_> = body.lines().map(str::trim).collect();

        assert!(
            lines.windows(2).any(|pair| {
                pair[0].contains("call copy_forward::recursive") && pair[1].starts_with("move ")
            }),
            "a script call must retain fresh result storage when its result aliases an input:\n{body}"
        );
    }

    #[test]
    fn a_script_call_can_write_to_a_sibling_field() {
        let module = optimized(
            "struct Pair { a: int, b: int }\n\
             fn recursive(x: int) -> int {\n\
                 if x == 0 { 0 } else { recursive(x - 1) }\n\
             }\n\
             fn update(mut pair: Pair) -> Pair {\n\
                 pair.b = recursive(pair.a);\n\
                 pair\n\
             }",
        );
        let body = body_of(&module, "update");
        let lines: Vec<_> = body.lines().map(str::trim).collect();
        let call = lines
            .iter()
            .position(|line| line.contains("call copy_forward::recursive"))
            .expect("update must retain its recursive call");

        assert!(
            !lines[call + 1].starts_with("move "),
            "different constant fields of one root are disjoint:\n{body}"
        );
        assert_eq!(body.matches("alloca int").count(), 0, "{body}");
    }

    #[test]
    fn an_unproductive_field_address_hoist_reports_no_change() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let tuple_ty = tuple_type([int_type()]);
        let mut builder = FunctionBuilder::new("overlapping_transfer".into(), Default::default());
        let tuple =
            builder.add_parameter(tuple_ty, ParameterKind::Place(ArgConvention::MutableRef));
        let block = builder.add_block();
        let index = builder.add_constant(int_type(), LiteralValue::new_native(0isize), &env);
        let address = || {
            Operation::product_subfield(
                span,
                mir::Value::Parameter(tuple),
                mir::Value::Constant(index),
                int_type(),
                tuple_ty,
                [],
            )
        };
        let source = builder.append_operation(block, address()).unwrap();
        let temporary = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        builder.append_operation(block, Operation::memcpy(span, source, temporary.clone()));
        let destination = builder.append_operation(block, address()).unwrap();
        builder.append_operation(block, Operation::move_value(span, temporary, destination));
        builder.set_terminator(block, Terminator::ret(span));
        let body = builder.finish(env);
        let hoisted = hoist_transfer_field_addresses(&body)
            .expect("the address must be a speculative hoist candidate");
        FunctionEdit::new(hoisted).finish(env);
        assert!(forward_redundant_storage(&body, env, &session).is_none());
    }

    #[test]
    fn storage_forwarding_preserves_an_overlapping_call_input() {
        let module = optimized(
            "struct Pair { a: int, b: int }\n\
             struct Nested { a: int, b: Pair }\n\
             fn recursive(x: Pair) -> Pair {\n\
                 if x.a == 0 { x } else { recursive(Pair { a: x.a - 1, b: x.b }) }\n\
             }\n\
             fn update(mut nested: Nested) -> Nested {\n\
                 nested.b = recursive(nested.b); nested\n\
             }",
        );
        let body = body_of(&module, "update");
        assert_eq!(body.matches("alloca Pair").count(), 1, "{body}");
        assert!(body.contains("move "), "{body}");
    }

    #[test]
    fn a_snapshot_is_not_forwarded_across_a_source_write() {
        let module = optimized(
            "struct Pair { a: int, b: int }\n\
             fn preserve(mut source: Pair, replacement: Pair) -> Pair {\n\
                 let snapshot = source;\n\
                 source = replacement;\n\
                 snapshot\n\
             }",
        );
        let body = body_of(&module, "preserve");
        let snapshot = body.find(" to %p2").expect("the snapshot is returned");
        let write = body.find("memcpy %p1").expect("the source is replaced");
        assert!(
            snapshot < write,
            "the snapshot must be copied out before the source is replaced:\n{body}"
        );
    }

    #[test]
    fn a_copy_with_an_independent_write_keeps_its_storage() {
        let module = optimized(
            "struct Pair { a: int, b: int }\n\
             fn change_copy(source: Pair, increment: int) -> int {\n\
                 let mut copy = source;\n\
                 copy.a = copy.a + increment;\n\
                 source.a + copy.a\n\
             }",
        );
        let body = body_of(&module, "change_copy");

        let copied_local = body
            .lines()
            .find_map(|line| line.trim().strip_prefix("memcpy %p0 to "))
            .expect("the source snapshot must remain");
        assert!(
            body.contains(&format!("subfield @c0 from {copied_local}"))
                && body.contains("subfield @c0 from %p0"),
            "an independently written copy must remain a distinct place:\n{body}"
        );
    }
}
