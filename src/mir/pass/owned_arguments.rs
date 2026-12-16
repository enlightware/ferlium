// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Forwarding last ownership into another place or a callee.
//!
//! Source-level `let` parameters borrow: a callee that retains an argument clones it, and the
//! caller later drops its own value. Once MIR proves that drop is the caller's last use, the
//! `Value` laws make the pair equivalent to a move. The rewrite crosses a call boundary, so it
//! creates a cached optimized-MIR ABI variant whose selected parameters are [`ParameterKind::Owned`].
//! A variant either replaces the parameter's sole `clone` with `move`, or forwards ownership to
//! another such variant. This is deliberately after ordinary optimization and specialization: the
//! concrete clone and the forwarding thunk are visible then, and no earlier pass needs to reason
//! about the narrowed ABI.
//!
//! The local form moves a private local into its final clone destination, including a returned
//! aggregate field. It shares the terminal-cleanup proof and rewrite with forwarding into owned
//! calls, and the alias/access proof with read-only clone borrowing. Earlier failure cleanup is
//! retained. Plain moves require statically sized source values, as for owned-ABI variants.
//! Uses and escapes are indexed once; each candidate walks the blocks reachable from it.

use std::{cell::OnceCell, iter::once};

use itertools::Itertools;
use rustc_hash::{FxHashMap, FxHashSet};
use ustr::ustr;

use super::{
    budget, clone_borrow,
    dataflow::{ArgumentUse, Root},
    dce,
    provenance::{AddressorSummary, PlaceOrigins},
    site::{OperationIndex, OperationSite},
    stack_region,
};
use crate::{
    compiler::Specialization,
    containers::{DenseBitSet, b},
    hir::function::ArgConvention,
    mir::{
        self, BlockId, CallMetadata, Function, Operation, OperationKind, ParameterId,
        ParameterKind, ValueId, dominance::Dominance, edit::FunctionEdit, role::ValueRoles,
        terminator::TerminatorKind,
    },
    module::{
        FunctionId, LocalFunctionId, ModuleEnv, ModuleId,
        id::{Id, IdVec},
        unique_generated_name,
    },
    std::value::type_has_static_layout,
};

#[derive(Clone, Copy)]
struct SourceBody<'a> {
    body: &'a Function,
    original: FunctionId,
    is_specialization: bool,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct VariantKey {
    callee: FunctionId,
    arguments: DenseBitSet,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Site {
    Operation {
        block: BlockId,
        index: OperationIndex,
    },
    Terminator {
        block: BlockId,
    },
}

struct VariantFactory<'a> {
    module: ModuleId,
    first_index: usize,
    sources: &'a [Option<SourceBody<'a>>],
    existing_specializations: &'a [Specialization],
    generated_specializations: Vec<Specialization>,
    /// Fixed from `sources` before generation starts, so output cannot fund more output.
    limit: usize,
    env: ModuleEnv<'a>,
    cache: FxHashMap<VariantKey, Option<LocalFunctionId>>,
    active: FxHashSet<VariantKey>,
}

/// Rewrites last-use direct calls and appends the owned-ABI variants they require.
///
/// `functions` and the initial prefix of `specializations` are already fully optimized. Variants
/// are derived from that stable snapshot; generated bodies are accumulated separately, so one
/// cannot change a later admission decision.
pub(crate) fn forward_owned_arguments(
    functions: &mut [Option<Function>],
    specializations: &mut Vec<Specialization>,
    module: ModuleId,
    env: ModuleEnv<'_>,
    original_summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) {
    // A specialization has the summary of its original.
    let first_specialization = functions.len();
    let originals = specializations
        .iter()
        .map(|specialization| specialization.original)
        .collect::<Vec<_>>();
    let summary_of = |id: FunctionId| {
        let specialization = (id.module == module)
            .then(|| id.function.as_index().checked_sub(first_specialization))
            .flatten();
        match specialization {
            // A variant generated below takes ownership of arguments, which its original does not.
            Some(index) => originals
                .get(index)
                .map_or(AddressorSummary::UNKNOWN, |original| {
                    original_summary_of(*original)
                }),
            None => original_summary_of(id),
        }
    };
    // Inlining a forwarding thunk can expose the clone directly beside the aggregate that an
    // already-owned call consumes. Preserve the same ownership win even though there is no longer
    // a call boundary at the clone itself.
    for body in functions.iter_mut().flatten() {
        if let Some(rewritten) = forward_clones_into_owned_invokes(body, &summary_of) {
            *body = rewritten;
        }
    }
    for specialization in specializations.iter_mut() {
        if let Some(rewritten) =
            forward_clones_into_owned_invokes(&specialization.body, &summary_of)
        {
            specialization.body = rewritten;
        }
    }

    let first_index = functions.len();
    let initial_specializations = specializations.len();
    // Keep the source population stable while variants recursively request other variants. New
    // bodies accumulate separately, so the table can borrow the existing bodies instead of deeply
    // cloning every one before finding out whether any caller changes.
    let (mut rewritten, generated_specializations) = {
        let mut sources = functions
            .iter()
            .enumerate()
            .map(|(index, body)| {
                body.as_ref().map(|body| SourceBody {
                    body,
                    original: FunctionId {
                        module,
                        function: LocalFunctionId::from_index(index),
                    },
                    is_specialization: false,
                })
            })
            .collect::<Vec<_>>();
        sources.extend(specializations.iter().map(|specialization| {
            Some(SourceBody {
                body: &specialization.body,
                original: specialization.original,
                is_specialization: true,
            })
        }));
        let limit = budget::owned_argument_variant_limit(sources.iter().flatten().count());

        let mut factory = VariantFactory {
            module,
            first_index,
            sources: &sources,
            existing_specializations: specializations,
            generated_specializations: Vec::new(),
            limit,
            env,
            cache: FxHashMap::default(),
            active: FxHashSet::default(),
        };
        let rewritten = sources
            .iter()
            .map(|source| {
                source
                    .as_ref()
                    .and_then(|source| rewrite_caller(source.body, &mut factory, &summary_of))
            })
            .collect::<Vec<_>>();
        (rewritten, factory.generated_specializations)
    };

    for (slot, body) in functions.iter_mut().zip(rewritten.drain(..first_index)) {
        if let Some(body) = body {
            *slot = Some(body);
        }
    }
    for (specialization, body) in specializations[..initial_specializations]
        .iter_mut()
        .zip(rewritten)
    {
        if let Some(body) = body {
            specialization.body = body;
        }
    }
    specializations.extend(generated_specializations);

    // Caller rewriting above may itself have made the consuming invoke owned, so expose local
    // clone-to-move forwarding once more on the settled call graph.
    for body in functions.iter_mut().flatten() {
        if let Some(rewritten) = forward_clones_into_owned_invokes(body, &summary_of) {
            *body = rewritten;
        }
    }
    for specialization in specializations.iter_mut() {
        if let Some(rewritten) =
            forward_clones_into_owned_invokes(&specialization.body, &summary_of)
        {
            specialization.body = rewritten;
        }
    }

    // Removing a clone strands its dispatch place/evidence; removing the caller's drop can do the
    // same. Cleanup every body once so variants and their callers finish in the same canonical form.
    for body in functions.iter_mut().flatten() {
        if let Some(cleaned) = cleanup(body) {
            *body = cleaned;
        }
    }
    for specialization in specializations {
        if let Some(cleaned) = cleanup(&specialization.body) {
            specialization.body = cleaned;
        }
    }

    fn cleanup(body: &Function) -> Option<Function> {
        let mut current = dce::remove_dead_storage(body);
        let source = current.as_ref().unwrap_or(body);
        if let Some(cleaned) = stack_region::remove_redundant_stack_markers(source) {
            current = Some(cleaned);
        }
        current
    }
}

/// Transfer a private local's last ownership into its clone destination, including a
/// returned aggregate field. The existing clone establishes destination initialization; only
/// the source lifetime changes. Earlier failure paths keep their cleanup unchanged.
///
/// On every path from the clone, the source may only be dropped, and the clone must dominate each
/// such drop, so that a removed drop cannot be reached without executing the clone, even when
/// earlier error exits bypass it. No exit-dominance requirement is needed. Whole-place-only
/// temporaries may be allocated afresh on a later loop iteration; derived aliases retain the
/// conservative rule. A stack restore that may release the source must follow its drop.
pub(crate) fn forward_terminal_clones(
    source: &Function,
    env: ModuleEnv<'_>,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> Option<Function> {
    let candidates = terminal_clone_candidates(source);
    if candidates.is_empty() {
        return None;
    }
    let candidate_roots: FxHashSet<_> = candidates.iter().map(|(_, root)| *root).collect();
    let LocalAliases {
        provenance,
        origins,
        escaped,
    } = LocalAliases::of(source, &candidate_roots, summary_of);
    let aliased: FxHashSet<_> = origins
        .iter()
        .filter_map(|(alias, root)| (alias != root).then_some(*root))
        .collect();
    let sites = allocation_and_mark_sites(source);
    let dominance = OnceCell::new();
    let mut rewrites = Vec::new();
    let mut removed = FxHashSet::default();
    for (site, root) in candidates {
        let Site::Operation { block, index } = site else {
            unreachable!()
        };
        let basic = source.block(block);
        let operation = &basic.operations()[index.as_index()];
        let OperationKind::Clone { ty } = operation.kind else {
            unreachable!()
        };
        // Plain moves need a static layout, as do owned-ABI variants below. Retained generic
        // values require a live layout witness; preserving that witness is a separate proof.
        if !type_has_static_layout(ty, operation.span.location, &env) {
            continue;
        }
        let operand = &operation.operands[0];
        if provenance.origin_of(operand).map(|origin| origin.root) != Some(Root::Alloca(root)) {
            continue;
        }
        let Some(destination) = provenance.origin_of(&operation.operands[1]) else {
            continue;
        };
        if destination.root == Root::Alloca(root) {
            continue;
        }
        // Unknown aliases and scoped accessors must not leave a hidden later reader.
        if escaped.contains(&root) {
            continue;
        }
        // A loop may allocate this temporary again. Only whole-place users can treat that
        // allocation as a new lifetime: a derived address might still name the old incarnation.
        let fresh_lifetimes = !aliased.contains(&root);
        let dominance = dominance.get_or_init(|| {
            let successors: Vec<Vec<usize>> = source
                .blocks()
                .map(|block| {
                    source
                        .block(block)
                        .terminator()
                        .successors()
                        .map(|target| target.as_index())
                        .collect()
                })
                .collect();
            Dominance::of(&successors, source.entry().as_index())
        });
        let precedes = |first: OperationSite, second: OperationSite| {
            if first.block == second.block {
                first.index.as_index() < second.index.as_index()
            } else {
                dominance.dominates(first.block.as_index(), second.block.as_index())
            }
        };
        // Stack discipline: a restore releases the source unless the source was allocated before
        // its marker was saved.
        let releases = |marker: &mir::Value| {
            let mir::Value::Register(marker) = marker else {
                return true;
            };
            match (sites.get(&root), sites.get(marker)) {
                (Some(&allocation), Some(&save)) => !precedes(allocation, save),
                _ => true,
            }
        };
        let Some(drops) = lifetime_ending_drops(
            source,
            block,
            index,
            operand,
            root,
            &origins,
            fresh_lifetimes,
            &releases,
        ) else {
            continue;
        };
        // A drop reached without running the clone still ends a value the source owns.
        if drops.iter().any(|drop| {
            let Site::Operation {
                block: drop_block, ..
            } = *drop
            else {
                unreachable!("a drop is an operation")
            };
            drop_block != block && !dominance.dominates(block.as_index(), drop_block.as_index())
        }) || drops.iter().any(|drop| removed.contains(drop))
        {
            continue;
        }
        removed.extend(drops.iter().copied());
        rewrites.push((site, operand.clone(), operation.operands[1].clone(), drops));
    }
    rewrite_clones_as_moves(source, rewrites)
}

/// The drops ending the lifetime that the clone at `index` of `block` reads, if they are the
/// source's only uses on every path from the clone: the source is dropped and never otherwise
/// used, until a fresh allocation of it when `fresh_lifetimes`. The caller checks that the clone
/// dominates them. A restore that `releases` the source's storage must follow a drop of it on its
/// path: each block is scanned with the source still live or already dropped on entry.
#[allow(clippy::too_many_arguments)]
fn lifetime_ending_drops(
    function: &Function,
    block: BlockId,
    index: OperationIndex,
    operand: &mir::Value,
    root: ValueId,
    origins: &FxHashMap<ValueId, ValueId>,
    fresh_lifetimes: bool,
    releases: &dyn Fn(&mir::Value) -> bool,
) -> Option<Vec<Site>> {
    let mut drops = Vec::new();
    // A block reached in both states is scanned twice; each drop is removed once.
    let mut found = FxHashSet::default();
    let mut visited = FxHashSet::default();
    let mut pending = Vec::new();
    // The clone's block is scanned after the clone; reached again, it is scanned whole, and its
    // clone is then a use.
    let mut next = Some((block, index.as_index() + 1, false));
    loop {
        let (block, start, mut dropped) = match next.take() {
            Some(start) => start,
            None => match pending.pop() {
                Some((block, dropped)) if visited.insert((block, dropped)) => (block, 0, dropped),
                Some(_) => continue,
                None => break,
            },
        };
        let basic = function.block(block);
        let terminator = basic.terminator();
        let invoked = match &terminator.kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        };
        let mut reallocated = false;
        for (index, operation) in basic
            .operations()
            .iter()
            .enumerate()
            .skip(start)
            .map(|(index, operation)| (Some(index), operation))
            .chain(invoked.map(|operation| (None, operation)))
        {
            if fresh_lifetimes
                && matches!(operation.kind, OperationKind::Alloca { .. })
                && operation.result_id() == Some(root)
            {
                reallocated = true;
                break;
            }
            if matches!(operation.kind, OperationKind::StackRestore)
                && !dropped
                && releases(&operation.operands[0])
            {
                return None;
            }
            if !operation
                .operands
                .iter()
                .any(|value| operand_root(value, origins) == Some(root))
            {
                continue;
            }
            match index {
                Some(index)
                    if matches!(operation.kind, OperationKind::Drop { .. })
                        && operation.operands[0] == *operand =>
                {
                    dropped = true;
                    let drop = Site::Operation {
                        block,
                        index: OperationIndex::from_index(index),
                    };
                    if found.insert(drop) {
                        drops.push(drop);
                    }
                }
                _ => return None,
            }
        }
        if reallocated {
            continue;
        }
        if invoked.is_none()
            && terminator
                .operands()
                .iter()
                .any(|value| operand_root(value, origins) == Some(root))
        {
            return None;
        }
        pending.extend(
            terminator
                .successors()
                .map(|successor| (successor, dropped)),
        );
    }
    (!drops.is_empty()).then_some(drops)
}

/// What names the storage of some local allocations.
struct LocalAliases {
    provenance: PlaceOrigins,
    /// The allocation that each register points into, including a place that a call returned.
    origins: FxHashMap<ValueId, ValueId>,
    /// The allocations that something else may name too.
    escaped: FxHashSet<ValueId>,
}

impl LocalAliases {
    /// Follows the allocations in `roots` only.
    fn of(
        source: &Function,
        roots: &FxHashSet<ValueId>,
        summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    ) -> Self {
        let provenance = PlaceOrigins::of(source, summary_of);
        let roles = ValueRoles::derive(source);
        let root_of = |operand: &mir::Value| match provenance.origin_of(operand)?.root {
            Root::Alloca(root) => roots.contains(&root).then_some(root),
            _ => None,
        };
        let mut origins = FxHashMap::default();
        let mut escaped = FxHashSet::default();
        for (_, operation) in all_operations(source) {
            for (position, operand) in operation.operands.iter().enumerate() {
                let (mir::Value::Register(id), Some(root)) = (operand, root_of(operand)) else {
                    continue;
                };
                origins.insert(*id, root);
                if !matches!(operation.kind, OperationKind::Move)
                    && clone_borrow::access(
                        operation,
                        position,
                        &roles,
                        source,
                        &provenance,
                        summary_of,
                    ) == clone_borrow::Access::Escape
                {
                    escaped.insert(root);
                }
            }
        }
        for block in source.blocks() {
            let terminator = source.block(block).terminator();
            if !matches!(terminator.kind, TerminatorKind::Invoke { .. }) {
                escaped.extend(terminator.operands().iter().filter_map(root_of));
            }
        }
        Self {
            provenance,
            origins,
            escaped,
        }
    }

    /// Follows every local allocation.
    fn of_all(source: &Function, summary_of: &dyn Fn(FunctionId) -> AddressorSummary) -> Self {
        let roots = all_operations(source)
            .filter(|(_, operation)| {
                matches!(
                    operation.kind,
                    OperationKind::Alloca { .. } | OperationKind::RuntimeAlloc { .. }
                )
            })
            .filter_map(|(_, operation)| operation.result_id())
            .collect();
        Self::of(source, &roots, summary_of)
    }
}

/// Where each local allocation and stack mark is made.
fn allocation_and_mark_sites(function: &Function) -> FxHashMap<ValueId, OperationSite> {
    let mut sites = FxHashMap::default();
    for block in function.blocks() {
        for (index, operation) in function.block(block).operations().iter().enumerate() {
            if matches!(
                operation.kind,
                OperationKind::Alloca { .. } | OperationKind::StackSave
            ) && let Some(result) = operation.result_id()
            {
                sites.insert(
                    result,
                    OperationSite {
                        block,
                        index: OperationIndex::from_index(index),
                    },
                );
            }
        }
    }
    sites
}

/// The registers that a `drop` names.
fn dropped_registers(source: &Function) -> FxHashSet<ValueId> {
    all_operations(source)
        .filter_map(
            |(_, operation)| match (&operation.kind, &operation.operands[..]) {
                (OperationKind::Drop { .. }, [mir::Value::Register(root), ..]) => Some(*root),
                _ => None,
            },
        )
        .collect()
}

/// Syntactic admission only: a whole alloca source must also be dropped whole. Bodies without
/// such a candidate never pay for provenance, roles or escape classification.
fn terminal_clone_candidates(source: &Function) -> Vec<(Site, ValueId)> {
    let dropped = dropped_registers(source);
    if dropped.is_empty() {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    for block in source.blocks() {
        for (index, operation) in source.block(block).operations().iter().enumerate() {
            if let (OperationKind::Clone { .. }, [mir::Value::Register(root), ..]) =
                (&operation.kind, &operation.operands[..])
                && dropped.contains(root)
            {
                candidates.push((
                    Site::Operation {
                        block,
                        index: OperationIndex::from_index(index),
                    },
                    *root,
                ));
            }
        }
    }
    if candidates.is_empty() {
        return candidates;
    }
    let allocas: FxHashSet<_> = all_operations(source)
        .filter(|(_, operation)| matches!(operation.kind, OperationKind::Alloca { .. }))
        .map(|(_, operation)| operation.result_id().unwrap())
        .collect();
    candidates.retain(|(_, root)| allocas.contains(root));
    candidates
}

/// Replace a clone with a move when its destination is part of an aggregate consumed by an owned
/// invoke and the source is otherwise only dropped on both successor paths.
///
/// This is the intraprocedural form of the ordinary caller/callee forwarding below. It appears
/// after inlining a small forwarding thunk: the callee's clone now initializes a subfield in the
/// caller, while the owned downstream call and the source's two cleanup drops remain explicit.
fn forward_clones_into_owned_invokes(
    source: &Function,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> Option<Function> {
    if !may_forward_clones_into_owned_invokes(source) {
        return None;
    }
    let LocalAliases {
        origins, escaped, ..
    } = LocalAliases::of_all(source, summary_of);
    let predecessors = predecessor_counts(source);
    let mut rewrites = Vec::new();
    let mut removed_drops = FxHashSet::default();

    for block in source.blocks() {
        let TerminatorKind::Invoke {
            operation: invoke, ..
        } = &source.block(block).terminator().kind
        else {
            continue;
        };
        let OperationKind::Call { metadata, .. } = &invoke.kind else {
            continue;
        };
        let Some(metadata) = metadata.as_deref() else {
            continue;
        };
        if metadata.owned_arguments.is_empty() {
            continue;
        }
        let visible_start = invoke.call_visible_start();

        for (index, operation) in source.block(block).operations().iter().enumerate() {
            let OperationKind::Clone { .. } = operation.kind else {
                continue;
            };
            let [clone_source, destination, ..] = operation.operands.as_ref() else {
                continue;
            };
            let Some(source_root) = operand_root(clone_source, &origins) else {
                continue;
            };
            let Some(destination_root) = operand_root(destination, &origins) else {
                continue;
            };
            let destination_is_consumed = metadata.owned_arguments.iter_ones().any(|argument| {
                operand_root(&invoke.operands[visible_start + argument], &origins)
                    == Some(destination_root)
            });
            let later_use = operations_use_root(
                source.block(block).operations()[index + 1..]
                    .iter()
                    .chain(once(invoke)),
                source_root,
                &origins,
            );
            if !destination_is_consumed || later_use || escaped.contains(&source_root) {
                continue;
            }
            let site = Site::Operation {
                block,
                index: OperationIndex::from_index(index),
            };
            if !site_dominates_exits(source, site) {
                continue;
            }
            let Some(drops) = terminal_drops(
                source,
                Site::Terminator { block },
                clone_source,
                source_root,
                &origins,
                &predecessors,
            ) else {
                continue;
            };
            if drops.iter().any(|drop| removed_drops.contains(drop)) {
                continue;
            }
            removed_drops.extend(drops.iter().copied());
            rewrites.push((site, clone_source.clone(), destination.clone(), drops));
        }
    }

    rewrite_clones_as_moves(source, rewrites)
}

/// Apply either local ownership proof through the same clone-to-move rewrite.
fn rewrite_clones_as_moves(
    source: &Function,
    rewrites: Vec<(Site, mir::Value, mir::Value, Vec<Site>)>,
) -> Option<Function> {
    if rewrites.is_empty() {
        return None;
    }
    let mut edit = FunctionEdit::new(source.clone());
    let mut drops_by_block: FxHashMap<BlockId, Vec<OperationIndex>> = FxHashMap::default();
    for (site, source, destination, drops) in rewrites {
        let operation = operation_at_mut(&mut edit, site);
        operation.operands = Box::new([source, destination]);
        operation.kind = OperationKind::Move;
        for drop in drops {
            let Site::Operation { block, index } = drop else {
                unreachable!("drop is always a non-terminating operation")
            };
            drops_by_block.entry(block).or_default().push(index);
        }
    }
    for (block, indices) in drops_by_block {
        let operations = &mut edit.block_mut(block).operations;
        for index in indices
            .into_iter()
            .sorted_by_key(|index| index.as_index())
            .rev()
        {
            operations.remove(index.as_index());
        }
    }
    Some(edit.finish_unverified())
}

/// Cheaply rejects the overwhelmingly common bodies for which the data-flow preparation below
/// cannot produce a rewrite. The clone and owned invoke need not be in the same block: allowing
/// that false positive keeps this prefilter purely syntactic and therefore unable to hide a valid
/// forwarding opportunity.
fn may_forward_clones_into_owned_invokes(source: &Function) -> bool {
    let mut has_clone = false;
    let mut has_owned_invoke = false;
    for block in source.blocks() {
        let block = source.block(block);
        has_clone |= block
            .operations()
            .iter()
            .any(|operation| matches!(operation.kind, OperationKind::Clone { .. }));
        has_owned_invoke |= match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => match &operation.kind {
                OperationKind::Call { metadata, .. } => metadata
                    .as_deref()
                    .is_some_and(|metadata| !metadata.owned_arguments.is_empty()),
                _ => false,
            },
            _ => false,
        };
        if has_clone && has_owned_invoke {
            return true;
        }
    }
    false
}

fn operations_use_root<'a>(
    operations: impl Iterator<Item = &'a Operation>,
    root: ValueId,
    origins: &FxHashMap<ValueId, ValueId>,
) -> bool {
    operations
        .flat_map(|operation| operation.operands.iter())
        .any(|operand| operand_root(operand, origins) == Some(root))
}

impl VariantFactory<'_> {
    fn variant_for(&mut self, callee: FunctionId, arguments: DenseBitSet) -> Option<FunctionId> {
        if arguments.is_empty() || callee.module != self.module {
            return None;
        }
        let key = VariantKey { callee, arguments };
        if let Some(cached) = self.cache.get(&key) {
            return cached.map(|function| FunctionId {
                module: self.module,
                function,
            });
        }
        if self.generated_specializations.len() >= self.limit || !self.active.insert(key.clone()) {
            return None;
        }

        let source = self
            .sources
            .get(callee.function.as_index())
            .and_then(Option::as_ref)
            .copied();
        let rewritten = source.and_then(|source| {
            // An ordinary generic body can still read its dictionaries. Specializations have had
            // them bound already; ordinary dictionary-free functions and generated thunks are safe.
            // Thunks are type-monomorphic wrappers whose evidence parameters stay positional and
            // unchanged in an owned-ABI variant.
            if !source.is_specialization
                && !source.body.name.as_str().ends_with("-thunk")
                && source
                    .body
                    .parameters()
                    .iter()
                    .any(|parameter| matches!(parameter.kind, ParameterKind::Dictionary))
            {
                return None;
            }
            self.rewrite_variant(source.body, &key.arguments)
                .map(|body| (source.original, body))
        });
        self.active.remove(&key);

        let Some((original, mut body)) = rewritten else {
            self.cache.insert(key, None);
            return None;
        };
        let suffix = key.arguments.iter_ones().join(",");
        let base = ustr(&format!("{}#owned:[{suffix}]", body.name));
        let name = unique_generated_name(base, |candidate| {
            self.existing_specializations
                .iter()
                .chain(&self.generated_specializations)
                .any(|specialization| specialization.name == candidate)
        });
        let mut edit = FunctionEdit::new(body);
        edit.set_name(name);
        body = edit.finish_unverified();

        let id = LocalFunctionId::from_index(
            self.first_index
                + self.existing_specializations.len()
                + self.generated_specializations.len(),
        );
        self.generated_specializations.push(Specialization {
            original,
            name,
            body,
        });
        self.cache.insert(key, Some(id));
        Some(FunctionId {
            module: self.module,
            function: id,
        })
    }

    fn rewrite_variant(&mut self, source: &Function, arguments: &DenseBitSet) -> Option<Function> {
        let visible = source
            .parameters()
            .iter()
            .enumerate()
            .filter_map(|(index, parameter)| match parameter.kind {
                ParameterKind::Place(convention) => {
                    Some((ParameterId::from_index(index), convention, parameter.ty))
                }
                ParameterKind::Value => Some((
                    ParameterId::from_index(index),
                    ArgConvention::Let,
                    parameter.ty,
                )),
                _ => None,
            })
            .collect::<Vec<_>>();
        if arguments
            .iter_ones()
            .any(|index| !matches!(visible.get(index), Some((_, ArgConvention::Let, _))))
        {
            return None;
        }

        let mut clone_sites = FxHashSet::default();
        let mut forwarding: FxHashMap<Site, DenseBitSet> = FxHashMap::default();
        for argument in arguments.iter_ones() {
            let parameter = mir::Value::Parameter(visible[argument].0);
            let (site, operand_index) = sole_use(source, &parameter)?;
            // The owned ABI promises consumption on every returning path. A single syntactic use
            // is insufficient when an earlier source failure or branch can bypass it.
            if !site_dominates_exits(source, site) {
                return None;
            }
            let operation = operation_at(source, site);
            match &operation.kind {
                OperationKind::Clone { ty }
                    if operand_index == 0
                        && type_has_static_layout(*ty, operation.span.location, &self.env) =>
                {
                    clone_sites.insert(site);
                }
                OperationKind::Call { ty, metadata, .. } => {
                    if metadata
                        .as_deref()
                        .is_some_and(|metadata| !metadata.owned_arguments.is_empty())
                    {
                        return None;
                    }
                    let visible_start = operation.call_visible_start();
                    if operand_index < visible_start
                        || operand_index >= visible_start + ty.fn_ty.args.len()
                    {
                        return None;
                    }
                    let forwarded = operand_index - visible_start;
                    if ArgumentUse::of(ty, forwarded) != ArgumentUse::Read {
                        return None;
                    }
                    forwarding.entry(site).or_default().insert(forwarded);
                }
                _ => return None,
            }
        }

        let mut forwarded_variants = Vec::with_capacity(forwarding.len());
        for (site, mask) in forwarding {
            let operation = operation_at(source, site);
            let mir::Value::Function(callee) = operation.operands[0] else {
                return None;
            };
            let variant = self.variant_for(callee, mask.clone())?;
            forwarded_variants.push((site, variant, mask));
        }

        let mut edit = FunctionEdit::new(source.clone());
        let mut visible_index = 0;
        for parameter in edit.parameters_mut() {
            if matches!(
                parameter.kind,
                ParameterKind::Place(_) | ParameterKind::Value
            ) {
                if arguments.contains(visible_index) {
                    parameter.kind = ParameterKind::Owned;
                }
                visible_index += 1;
            }
        }
        for site in clone_sites {
            let operation = operation_at_mut(&mut edit, site);
            let source = operation.operands[0].clone();
            let destination = operation.operands[1].clone();
            operation.operands = Box::new([source, destination]);
            operation.kind = OperationKind::Move;
        }
        for (site, variant, mask) in forwarded_variants {
            let operation = operation_at_mut(&mut edit, site);
            operation.operands[0] = mir::Value::Function(variant);
            let OperationKind::Call { metadata, .. } = &mut operation.kind else {
                unreachable!("a forwarding sink was classified as a call")
            };
            let metadata = metadata.get_or_insert_with(|| b(CallMetadata::default()));
            metadata.owned_arguments.union_with(&mask);
        }
        Some(edit.finish_unverified())
    }
}

#[derive(Clone)]
struct CallerRewrite {
    call: Site,
    callee: FunctionId,
    arguments: DenseBitSet,
    drops: Vec<Site>,
}

fn rewrite_caller(
    source: &Function,
    factory: &mut VariantFactory<'_>,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> Option<Function> {
    // Only a local that is dropped whole can be given away.
    let dropped = dropped_registers(source);
    if dropped.is_empty() {
        return None;
    }
    let aliases = OnceCell::new();
    let predecessors = predecessor_counts(source);
    let call_sites = all_operations(source)
        .filter_map(|(site, operation)| {
            matches!(operation.kind, OperationKind::Call { .. }).then_some(site)
        })
        .collect::<Vec<_>>();
    let mut rewrites = Vec::new();
    let mut removed_drops = FxHashSet::default();

    for call in call_sites {
        let operation = operation_at(source, call);
        let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
            unreachable!()
        };
        if metadata
            .as_deref()
            .is_some_and(|metadata| !metadata.owned_arguments.is_empty())
        {
            continue;
        }
        let mir::Value::Function(callee) = operation.operands[0] else {
            continue;
        };
        if callee.module != factory.module || callee.function.as_index() >= factory.sources.len() {
            continue;
        }
        let visible_start = operation.call_visible_start();
        let mut candidates = Vec::new();
        for argument in 0..ty.fn_ty.args.len() {
            if ArgumentUse::of(ty, argument) != ArgumentUse::Read {
                continue;
            }
            let operand_index = visible_start + argument;
            let operand = &operation.operands[operand_index];
            let mir::Value::Register(root) = operand else {
                continue;
            };
            if !dropped.contains(root) {
                continue;
            }
            let LocalAliases {
                origins, escaped, ..
            } = aliases.get_or_init(|| LocalAliases::of_all(source, summary_of));
            if origins.get(root) != Some(root)
                || escaped.contains(root)
                || operation.operands.iter().enumerate().any(|(index, other)| {
                    index != operand_index && operand_root(other, origins) == Some(*root)
                })
            {
                continue;
            }
            let Some(drops) = terminal_drops(source, call, operand, *root, origins, &predecessors)
            else {
                continue;
            };
            candidates.push((argument, drops));
        }
        if candidates.is_empty() {
            continue;
        }

        let mut mask = DenseBitSet::empty();
        for (argument, _) in &candidates {
            mask.insert(*argument);
        }
        let variant = match factory.variant_for(callee, mask.clone()) {
            Some(variant) => Some((variant, mask, candidates)),
            None => candidates
                .into_iter()
                .find_map(|candidate @ (argument, _)| {
                    let mut mask = DenseBitSet::empty();
                    mask.insert(argument);
                    factory
                        .variant_for(callee, mask.clone())
                        .map(|variant| (variant, mask, vec![candidate]))
                }),
        };
        let Some((callee, arguments, candidates)) = variant else {
            continue;
        };
        let drops = candidates
            .into_iter()
            .flat_map(|(_, drops)| drops)
            .collect::<Vec<_>>();
        if drops.iter().any(|drop| removed_drops.contains(drop)) {
            continue;
        }
        removed_drops.extend(drops.iter().copied());
        rewrites.push(CallerRewrite {
            call,
            callee,
            arguments,
            drops,
        });
    }

    if rewrites.is_empty() {
        return None;
    }
    let mut edit = FunctionEdit::new(source.clone());
    for rewrite in &rewrites {
        let operation = operation_at_mut(&mut edit, rewrite.call);
        operation.operands[0] = mir::Value::Function(rewrite.callee);
        let OperationKind::Call { metadata, .. } = &mut operation.kind else {
            unreachable!()
        };
        let metadata = metadata.get_or_insert_with(|| b(CallMetadata::default()));
        metadata.owned_arguments.union_with(&rewrite.arguments);
    }
    let mut drops_by_block: FxHashMap<BlockId, Vec<OperationIndex>> = FxHashMap::default();
    for rewrite in rewrites {
        for drop in rewrite.drops {
            let Site::Operation { block, index } = drop else {
                unreachable!("drop is always a non-terminating operation")
            };
            drops_by_block.entry(block).or_default().push(index);
        }
    }
    for (block, indices) in drops_by_block {
        let operations = &mut edit.block_mut(block).operations;
        for index in indices
            .into_iter()
            .sorted_by_key(|index| index.as_index())
            .rev()
        {
            operations.remove(index.as_index());
        }
    }
    Some(edit.finish_unverified())
}

fn terminal_drops(
    function: &Function,
    call: Site,
    operand: &mir::Value,
    root: ValueId,
    origins: &FxHashMap<ValueId, ValueId>,
    predecessors: &IdVec<BlockId, usize>,
) -> Option<Vec<Site>> {
    match call {
        Site::Operation { block, index } => {
            let drop = sole_drop_in_operations(
                function.block(block).operations(),
                index.as_index() + 1,
                operand,
                root,
                origins,
            )?;
            if !matches!(
                function.block(block).terminator().kind,
                TerminatorKind::Return { .. }
            ) && used_after(function, block, root, origins, false)
            {
                return None;
            }
            Some(vec![Site::Operation { block, index: drop }])
        }
        Site::Terminator { block } => {
            let TerminatorKind::Invoke { normal, error, .. } =
                function.block(block).terminator().kind
            else {
                return None;
            };
            let mut drops = Vec::with_capacity(2);
            for successor in [normal, error] {
                if predecessors[successor] != 1
                    || !matches!(
                        function.block(successor).terminator().kind,
                        TerminatorKind::Return { .. } | TerminatorKind::PropagateError
                    )
                {
                    return None;
                }
                let index = sole_drop_in_operations(
                    function.block(successor).operations(),
                    0,
                    operand,
                    root,
                    origins,
                )?;
                drops.push(Site::Operation {
                    block: successor,
                    index,
                });
            }
            Some(drops)
        }
    }
}

fn sole_drop_in_operations(
    operations: &[Operation],
    start: usize,
    operand: &mir::Value,
    root: ValueId,
    origins: &FxHashMap<ValueId, ValueId>,
) -> Option<OperationIndex> {
    let mut found = None;
    for (index, operation) in operations.iter().enumerate().skip(start) {
        if matches!(operation.kind, OperationKind::Drop { .. }) && operation.operands[0] == *operand
        {
            if found.replace(OperationIndex::from_index(index)).is_some() {
                return None;
            }
            continue;
        }
        if operation
            .operands
            .iter()
            .any(|value| operand_root(value, origins) == Some(root))
        {
            return None;
        }
    }
    found
}

/// Whether a successor uses the old source lifetime. A whole-place-only local can end the
/// search at reallocation; aliases require the conservative search across all loop iterations.
fn used_after(
    function: &Function,
    block: BlockId,
    root: ValueId,
    origins: &FxHashMap<ValueId, ValueId>,
    fresh_lifetimes: bool,
) -> bool {
    let mut visited = FxHashSet::default();
    let mut pending: Vec<_> = function.block(block).terminator().successors().collect();
    while let Some(block) = pending.pop() {
        if !visited.insert(block) {
            continue;
        }
        let basic = function.block(block);
        let terminator = basic.terminator();
        let operations = basic.operations().iter().chain(match &terminator.kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        });
        let mut reallocated = false;
        for operation in operations {
            if fresh_lifetimes
                && matches!(operation.kind, OperationKind::Alloca { .. })
                && operation.result_id() == Some(root)
            {
                reallocated = true;
                break;
            }
            if operation
                .operands
                .iter()
                .any(|operand| operand_root(operand, origins) == Some(root))
            {
                return true;
            }
        }
        if reallocated {
            continue;
        }
        if terminator
            .operands()
            .iter()
            .any(|operand| operand_root(operand, origins) == Some(root))
        {
            return true;
        }
        pending.extend(terminator.successors());
    }
    false
}

fn sole_use(function: &Function, value: &mir::Value) -> Option<(Site, usize)> {
    let mut found = None;
    for (site, operation) in all_operations(function) {
        for (index, operand) in operation.operands.iter().enumerate() {
            if operand == value {
                if found.replace((site, index)).is_some() {
                    return None;
                }
            }
        }
    }
    found
}

fn operand_root(operand: &mir::Value, origins: &FxHashMap<ValueId, ValueId>) -> Option<ValueId> {
    let mir::Value::Register(value) = operand else {
        return None;
    };
    origins.get(value).copied()
}

fn predecessor_counts(function: &Function) -> IdVec<BlockId, usize> {
    let mut predecessors = function.block_table(0);
    for block in function.blocks() {
        for successor in function.block(block).terminator().successors() {
            predecessors[successor] += 1;
        }
    }
    predecessors
}

/// Whether every ordinary or source-error exit reachable from entry passes through `site`.
///
/// Operations within a block are straight-line, and an invoked operation runs before either of
/// its successor edges, so reaching the site's block is enough to establish consumption. Paths
/// that never exit need no separate obligation; sandbox termination reclaims their frames.
fn site_dominates_exits(function: &Function, site: Site) -> bool {
    let sink = match site {
        Site::Operation { block, .. } | Site::Terminator { block } => block,
    };
    let mut pending = vec![function.entry()];
    let mut visited = DenseBitSet::empty();
    while let Some(block) = pending.pop() {
        if block == sink || visited.contains(block.as_index()) {
            continue;
        }
        visited.insert(block.as_index());
        match &function.block(block).terminator().kind {
            TerminatorKind::Return { .. } | TerminatorKind::PropagateError => return false,
            TerminatorKind::Goto { target } => pending.push(*target),
            TerminatorKind::CondBr {
                then_target,
                else_target,
                ..
            } => {
                pending.push(*then_target);
                pending.push(*else_target);
            }
            TerminatorKind::SwitchVariant { cases, default, .. } => {
                pending.extend(cases.iter().map(|(_, target)| *target));
                pending.push(*default);
            }
            TerminatorKind::Invoke { normal, error, .. } => {
                pending.push(*normal);
                pending.push(*error);
            }
            TerminatorKind::Yield { resume, .. } => pending.push(*resume),
            TerminatorKind::EffectViolation
            | TerminatorKind::FailureDuringCleanup
            | TerminatorKind::InvariantFailure { .. } => {}
        }
    }
    true
}

fn all_operations(function: &Function) -> impl Iterator<Item = (Site, &Operation)> {
    function.blocks().flat_map(|block| {
        function
            .block(block)
            .operations()
            .iter()
            .enumerate()
            .map(move |(index, operation)| {
                (
                    Site::Operation {
                        block,
                        index: OperationIndex::from_index(index),
                    },
                    operation,
                )
            })
            .chain(match &function.block(block).terminator().kind {
                TerminatorKind::Invoke { operation, .. } => {
                    Some((Site::Terminator { block }, operation))
                }
                _ => None,
            })
    })
}

fn operation_at(function: &Function, site: Site) -> &Operation {
    match site {
        Site::Operation { block, index } => &function.block(block).operations()[index.as_index()],
        Site::Terminator { block } => match &function.block(block).terminator().kind {
            TerminatorKind::Invoke { operation, .. } => operation,
            _ => unreachable!("terminator site must name an invoke"),
        },
    }
}

fn operation_at_mut(edit: &mut FunctionEdit, site: Site) -> &mut Operation {
    match site {
        Site::Operation { block, index } => &mut edit.block_mut(block).operations[index.as_index()],
        Site::Terminator { block } => match &mut edit.block_mut(block).terminator.kind {
            TerminatorKind::Invoke { operation, .. } => operation,
            _ => unreachable!("terminator site must name an invoke"),
        },
    }
}

#[cfg(test)]
mod tests {
    use std::iter::once;

    use rustc_hash::FxHashMap;

    use super::{OperationIndex, Site, operations_use_root, site_dominates_exits};
    use crate::{
        CompilerSession, Location, MirOptimization,
        mir::{BasicBlock, BlockId, Function, Operation, Value, ValueId, terminator::Terminator},
        module::{
            ModuleEnv,
            id::{Id, IdVec},
        },
    };

    #[test]
    fn an_invoke_operand_counts_as_a_later_use_for_clone_forwarding() {
        let span = Location::new_synthesized();
        let source_id = ValueId::new(0);
        let destination_id = ValueId::new(1);
        let source = Value::Register(source_id);
        let destination = Value::Register(destination_id);
        let invoke = Operation::move_value(span, source, destination);
        let origins =
            FxHashMap::from_iter([(source_id, source_id), (destination_id, destination_id)]);

        assert!(operations_use_root(once(&invoke), source_id, &origins,));
    }

    fn optimized(source: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir("owned_arguments", source)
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

    fn check_terminal_clone(source: &str, expected: bool) {
        check_terminal_clone_with(source, expected, |body, _| body.clone());
    }

    fn check_terminal_clone_with(
        source: &str,
        expected: bool,
        prepare: impl FnOnce(&Function, ModuleEnv<'_>) -> Function,
    ) {
        use super::{AddressorSummary, all_operations, forward_terminal_clones};
        use crate::{
            ExecutionTarget, Path,
            format::FormatWith,
            mir::{OperationKind, verify::verify_function},
            module::FunctionId,
        };
        use ustr::ustr;

        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                source,
                "terminal_clone",
                Path::single_str("terminal_clone"),
            )
            .unwrap()
            .module_id;
        let module = session.expect_fresh_module(module_id);
        let id = module.get_local_function_id(ustr("view")).unwrap();
        let body = session
            .mir_artifacts_for(module_id, MirOptimization::Disabled)
            .unwrap()
            .get(id)
            .unwrap();
        let env = session.modules().env_for(module);
        let summary_of = |callee: FunctionId| {
            session
                .mir_artifacts_for(callee.module, MirOptimization::Disabled)
                .map_or(AddressorSummary::UNKNOWN, |artifacts| {
                    artifacts.addressor_summary(callee.module, callee.function)
                })
        };
        let prepared = prepare(body, env);
        let body = &prepared;
        verify_function(body, env);
        if super::terminal_clone_candidates(body).is_empty() {
            assert!(
                forward_terminal_clones(body, env, &|_| panic!("prefilter must skip analysis"))
                    .is_none()
            );
        }
        let rewritten = forward_terminal_clones(body, env, &summary_of);
        assert_eq!(rewritten.is_some(), expected, "{}", body.format_with(&env));
        if let Some(rewritten) = rewritten {
            verify_function(&rewritten, env);
            let (_, root) = super::terminal_clone_candidates(body)[0];
            let drops = |function: &Function, of_root: bool| {
                all_operations(function)
                    .filter(|(_, operation)| {
                        matches!(operation.kind, OperationKind::Drop { .. })
                            && (operation.operands[0] == Value::Register(root)) == of_root
                    })
                    .count()
            };
            let removed = drops(body, true) - drops(&rewritten, true);
            assert!(removed > 0, "the terminal source cleanup is removed");
            assert_eq!(
                rewritten.operation_count() + removed,
                body.operation_count(),
                "only source drops are removed"
            );
        }
    }

    /// One arm drops the source and the join drops it again, which does nothing on that path: the
    /// join is reached with the source live and dropped, and its drop is removed once.
    #[test]
    fn terminal_clones_remove_a_drop_reached_in_both_states_once() {
        use crate::mir::{OperationKind, ParameterId, edit::FunctionEdit, terminator::Terminator};

        check_terminal_clone_with(
            "fn view(c: bool, n: int) -> ([int], int) { let mut a = [n]; (a, n) }",
            true,
            |body, _| {
                let candidates = super::terminal_clone_candidates(body);
                assert_eq!(candidates.len(), 1);
                let (Site::Operation { block, .. }, root) = candidates[0] else {
                    unreachable!()
                };
                let mut edit = FunctionEdit::new(body.clone());
                let span = Location::new_synthesized();
                let drop_index = edit
                    .block(block)
                    .operations
                    .iter()
                    .position(|op| {
                        matches!(op.kind, OperationKind::Drop { .. })
                            && op.operands[0] == Value::Register(root)
                    })
                    .unwrap();
                let drop = edit.block(block).operations[drop_index].clone();
                // The join starts at the drop, after everything its operands need.
                let tail = edit.block_mut(block).operations.split_off(drop_index);
                let terminator = edit.block(block).terminator.clone();
                let join = edit.add_block(terminator);
                edit.block_mut(join).operations = tail;
                let dropping = edit.add_block(Terminator::goto(span, join));
                edit.block_mut(dropping).operations.push(drop);
                let keeping = edit.add_block(Terminator::goto(span, join));
                edit.block_mut(block).terminator = Terminator::cond_br(
                    span,
                    Value::Parameter(ParameterId::from_index(0)),
                    dropping,
                    keeping,
                );
                edit.finish_unverified()
            },
        );
    }

    #[test]
    fn terminal_clones_move_owned_locals_into_nested_results() {
        check_terminal_clone(
            "fn view(n: int) -> ([int], int) { let mut a = [n]; (a, n) }",
            true,
        );
        check_terminal_clone(
            "fn view(n: int) -> (([int], int), int) { let mut a = [n]; ((a, n), n) }",
            true,
        );
        // Only the last copy can move; the first still owns independent storage.
        check_terminal_clone(
            "fn view(n: int) -> ([int], [int]) { let mut a = [n]; (a, a) }",
            true,
        );
        check_terminal_clone(
            "fn view(n: int) -> ([int], int) { let mut a = [n]; let m = idiv(12, n); (a, m) }",
            true,
        );
    }

    #[test]
    fn read_only_local_clones_borrow_before_terminal_forwarding() {
        let module = optimized("fn view(n: int) -> int { let mut a = [n]; let mut b = a; len(b) }");
        let body = body_of(&module, "view");
        assert!(!body.contains("clone [int]"), "{body}");
        assert_eq!(
            body.lines()
                .filter(|line| line.contains("= alloca [int]"))
                .count(),
            1,
            "borrowing must eliminate the destination storage: {body}"
        );
    }

    #[test]
    fn terminal_result_forwarding_keeps_earlier_failure_cleanup() {
        let module = optimized(
            "struct Result { values: [string], count: int }
             #[inline(never)] fn build(n: int, divisor: int) -> (Result, string) {
                 let mut values = [to_string(n)];
                 let count = idiv(12, divisor);
                 let text = to_string(n + 1);
                 (Result { values, count }, text)
             }",
        );
        let body = body_of(&module, "build");
        assert!(
            !body.contains("clone [string]") && !body.contains("clone string"),
            "{body}"
        );
        assert!(
            body.contains("drop [string]") && body.contains("propagate_error"),
            "earlier failures still own the array: {body}"
        );
    }

    #[test]
    fn terminal_clones_retain_borrowed_fields_and_later_reads() {
        check_terminal_clone("fn view(a: [int]) -> ([int], int) { (a, 1) }", false);
        check_terminal_clone(
            "fn view<T>(x: T) -> (T, int) { let mut a = x; (a, 1) }",
            false,
        );
        check_terminal_clone(
            "fn view(n: int) -> ([int], int) { let mut a = [n]; (a, len(a)) }",
            false,
        );
        check_terminal_clone(
            "fn view(n: int) -> ([int], int) { let mut a = ([n], n); (a.0, n) }",
            false,
        );
    }

    #[test]
    #[ignore = "the eager map pipeline is now inlined and still clones its input and mapper; restore once iteration clones are eliminated"]
    fn map_pipeline_moves_last_use_array_and_mapper_after_thunk_inlining() {
        // A fully constant array pipeline now folds to `build_array` before this pass. Make the
        // array depend on a parameter while constructing a fresh owned local, so this test keeps
        // exercising transfer of both the array and mapper rather than resource reification. The
        // mapper captures, as a bare function owns nothing to transfer.
        let module = optimized(
            "fn apply(xs: [int]) -> [int] { let n = len(xs); let mut ys = [n]; ys |> map(|x| x*n) }",
        );
        let entry = body_of(&module, "apply");
        assert!(
            entry.contains("#owned:[0,1]")
                && entry.contains("move %r0")
                && entry.contains("move %r1"),
            "the owned thunk call must consume both dead arguments:\n{entry}"
        );
        assert!(
            !entry.contains("drop (int) -> int %r1") && !entry.contains("drop [int] %r0"),
            "the transferred arguments must not retain drops after the call:\n{entry}"
        );
    }

    #[test]
    #[ignore = "the eager map pipeline is now inlined and still clones its input and mapper; restore once iteration clones are eliminated"]
    fn read_only_array_clone_keeps_the_input_borrowed_and_transfers_the_mapper() {
        // The mapper captures, as a bare function owns nothing to transfer.
        let module = optimized(
            "fn apply(xs: [int], n: int) -> [int] { let mut ys = xs; ys |> map(|x| x*n) }",
        );
        let entry = body_of(&module, "apply");
        assert!(
            !entry.contains("clone [int]") && !entry.contains("move %p0"),
            "the read-only input must remain borrowed:\n{entry}"
        );
        assert!(
            entry.contains("#owned:[1]") && !entry.contains("#owned:[0,1]"),
            "only the mapper may transfer ownership:\n{entry}"
        );
    }

    #[test]
    fn a_still_live_caller_value_keeps_the_borrowing_call_and_clone() {
        let module = optimized(
            "fn snapshot(value: [int]) -> [int] { let mut result = value; result }\n\
             let source = [1, 2];\n\
             let copied = snapshot(source);\n\
             concat(source, copied)",
        );
        assert!(
            !module.contains("snapshot#owned:"),
            "a source used after the call must not transfer ownership:\n{module}"
        );
        let snapshot = body_of(&module, "snapshot");
        assert!(
            snapshot.contains("clone [int] %p0"),
            "the borrowing implementation must retain its semantic clone:\n{snapshot}"
        );
    }

    #[test]
    fn optimized_owned_map_pipeline_executes() {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        assert_eq!(
            session.eval_mir(
                "owned_arguments_run",
                "fn main() -> [int] { [1, 2] |> concat([3, 4]) |> map(|x| x*x) }",
            ),
            "[1, 4, 9, 16]"
        );
    }

    #[test]
    fn filtered_acceptance_adds_no_clones_or_allocations() {
        use crate::{
            ExecutionTarget, Path,
            hir::value::Value,
            mir::{
                operation::OperationKindDiscriminant as Op, profile::MirInstructionKind as Kind,
            },
        };
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.set_physical_mir_optimization(MirOptimization::Enabled);
        for (ty, input) in [
            (
                "[int]",
                "let mut row = []; for j in 0..n { array_append(row, j) }; let mut rows = []; for i in 0..20 { array_append(rows, row) }; rows",
            ),
            (
                "string",
                "let mut row = \"\"; for j in 0..n { string_push_str(row, \"a\") }; let mut rows = []; for i in 0..20 { array_append(rows, row) }; rows",
            ),
        ] {
            let source = format!("fn input(n: int) -> [{ty}] {{ {input} }}
                fn accepted(rows: [{ty}]) -> int {{ let mut n = 0; for row in iter(rows) |> filter(|row| len(row) > 0) {{ n += len(row) }}; n }}
                fn rejected(rows: [{ty}]) -> int {{ let mut n = 0; for row in iter(rows) |> filter(|row| len(row) == 0) {{ n += len(row) }}; n }}");
            let module = session
                .compile(
                    &source,
                    "filtered_counts",
                    Path::single_str("filtered_counts"),
                )
                .unwrap()
                .module_id;
            let entry = |name| {
                session
                    .expect_fresh_module(module)
                    .get_local_function_id(ustr::ustr(name))
                    .unwrap()
            };
            let input = entry("input");
            let accepted = entry("accepted");
            let rejected = entry("rejected");
            for physical in [false, true] {
                for size in [8isize, 128] {
                    let mut counts = Vec::new();
                    for (function, expected) in [(accepted, 20 * size), (rejected, 0)] {
                        // Setup is outside the counters, including all input payload copies.
                        let rows = session
                            .run_entry(
                                ExecutionTarget::Mir,
                                module,
                                input,
                                vec![Value::native(size)],
                            )
                            .unwrap();
                        let (result, profile) = if physical {
                            session.run_physical_mir_entry_profiled(module, function, vec![rows])
                        } else {
                            session.run_mir_entry_profiled(module, function, vec![rows])
                        }
                        .unwrap();
                        assert_eq!(result.into_primitive_ty::<isize>().unwrap(), expected);
                        counts.push(
                            [Op::Clone, Op::RuntimeAlloc]
                                .map(|op| profile.total().get(Kind::Operation(op))),
                        );
                    }
                    // Both paths still copy the collection and each inspected element. Accepting
                    // an element must transfer it without another clone or allocation.
                    assert_eq!(
                        counts[0], counts[1],
                        "{ty}, physical={physical}, size={size}"
                    );
                }
            }
        }
    }

    #[test]
    fn filtered_iteration_borrows_accepted_payloads() {
        for ty in ["[int]", "string"] {
            let module = optimized(&format!(
                "fn view(rows: [{ty}]) -> int {{ let mut total = 0; for row in iter(rows) |> filter(|row| len(row) > 0) {{ total += len(row) }}; total }}"
            ));
            let body = body_of(&module, "view(");
            assert!(
                !body.contains(&format!("clone {ty} ")),
                "accepted elements should read the collection in place:\n{body}"
            );
        }
    }

    #[test]
    fn terminal_clones_forward_sources_no_intervening_restore_releases() {
        use crate::mir::{OperationKind, edit::FunctionEdit};

        // Allocated before the marker, the source outlives the restore either way.
        for restore_before_drop in [false, true] {
            check_terminal_clone_with(
                "fn view(n: int) -> ([int], int) { let mut a = [n]; (a, n) }",
                true,
                |body, _| {
                    let candidates = super::terminal_clone_candidates(body);
                    assert_eq!(candidates.len(), 1);
                    let (Site::Operation { block, index }, root) = candidates[0] else {
                        unreachable!()
                    };
                    let mut edit = FunctionEdit::new(body.clone());
                    let mut save = Operation::stack_save(Location::new_synthesized());
                    let marker = edit.assign_new_result(&mut save).unwrap();
                    let operations = &mut edit.block_mut(block).operations;
                    let drop_index = operations
                        .iter()
                        .position(|op| {
                            matches!(op.kind, OperationKind::Drop { .. })
                                && op.operands[0] == Value::Register(root)
                        })
                        .unwrap();
                    let restore = Operation::stack_restore(Location::new_synthesized(), marker);
                    operations.insert(drop_index + usize::from(!restore_before_drop), restore);
                    // The source was allocated before the marker, so either placement is valid.
                    operations.insert(index.as_index(), save);
                    edit.finish_unverified()
                },
            );
        }
    }

    #[test]
    fn terminal_clones_retain_aliased_loop_temporaries() {
        use crate::{
            hir::value::LiteralValue,
            mir::{OperationKind, edit::FunctionEdit},
            std::math::{Int, int_type},
        };

        for aliased in [false, true] {
            check_terminal_clone_with(
                "fn view(x: ([int], int)) -> (([int], int), int) { let mut a = x; (a, 1) }",
                !aliased,
                |body, env| {
                    let candidates = super::terminal_clone_candidates(body);
                    assert_eq!(candidates.len(), 1);
                    let (Site::Operation { block, index }, _) = candidates[0] else {
                        unreachable!()
                    };
                    let clone = &body.block(block).operations()[index.as_index()];
                    let OperationKind::Clone { ty } = clone.kind else {
                        unreachable!()
                    };
                    let mut edit = FunctionEdit::new(body.clone());
                    if aliased {
                        let field =
                            edit.add_constant(int_type(), LiteralValue::new_native(1 as Int), &env);
                        let mut project = Operation::product_subfield(
                            clone.span,
                            clone.operands[0].clone(),
                            Value::Constant(field),
                            int_type(),
                            ty,
                            [],
                        );
                        let alias = edit.assign_new_result(&mut project).unwrap();
                        let mut read = Operation::load(clone.span, alias);
                        edit.assign_new_result(&mut read);
                        // This fresh, read-only alias is deliberately conservative: it must disable
                        // the new-allocation stopping rule even though it is used before the clone.
                        edit.block_mut(block)
                            .operations
                            .splice(index.as_index()..index.as_index(), [project, read]);
                    }
                    let source_drop = body
                        .block(block)
                        .operations()
                        .iter()
                        .find(|op| {
                            matches!(op.kind, OperationKind::Drop { .. })
                                && op.operands[0] == clone.operands[0]
                        })
                        .unwrap();
                    // Consume the result before repeating the allocation and clone on the backedge.
                    edit.block_mut(block).operations.push(Operation::drop(
                        clone.span,
                        clone.operands[1].clone(),
                        source_drop.operands[1].clone(),
                        ty,
                    ));
                    edit.block_mut(block).terminator = Terminator::goto(clone.span, body.entry());
                    edit.finish_unverified()
                },
            );
        }
    }

    #[test]
    fn terminal_source_search_respects_allocation_lifetimes() {
        use crate::types::r#type::Type;
        let span = Location::new_synthesized();
        let root = ValueId::new(0);
        let entry = BlockId::new(0);
        let next = BlockId::new(1);
        let origins = FxHashMap::from_iter([(root, root)]);
        for read_before_allocation in [false, true] {
            let mut allocation = Operation::alloca(span, Type::unit());
            allocation.assign_result_id(Some(root));
            let read = Operation::load(span, Value::Register(root));
            let operations = if read_before_allocation {
                vec![read, allocation]
            } else {
                vec![allocation, read]
            };
            let function = Function::new(
                "source_lifetimes".into(),
                Default::default(),
                None,
                IdVec::new(),
                IdVec::new(),
                vec![
                    BasicBlock::new(vec![], Terminator::goto(span, next)),
                    BasicBlock::new(operations, Terminator::goto(span, entry)),
                ]
                .into(),
            );
            assert!(super::used_after(&function, entry, root, &origins, false));
            assert_eq!(
                super::used_after(&function, entry, root, &origins, true),
                read_before_allocation
            );
        }
    }

    #[test]
    fn an_earlier_error_exit_prevents_an_owned_variant() {
        let span = Location::new_synthesized();
        let entry = BlockId::new(0);
        let normal = BlockId::new(1);
        let error = BlockId::new(2);
        let function = Function::new(
            "fallible_before_sink".into(),
            Default::default(),
            None,
            IdVec::new(),
            IdVec::new(),
            vec![
                BasicBlock::new(
                    vec![],
                    Terminator::invoke(span, Operation::check_fuel(span), normal, error),
                ),
                BasicBlock::new(vec![Operation::check_fuel(span)], Terminator::ret(span)),
                BasicBlock::new(vec![], Terminator::propagate_error(span)),
            ]
            .into(),
        );

        assert!(!site_dominates_exits(
            &function,
            Site::Operation {
                block: normal,
                index: OperationIndex::new(0),
            }
        ));
        assert!(site_dominates_exits(
            &function,
            Site::Terminator { block: entry }
        ));
    }
}
