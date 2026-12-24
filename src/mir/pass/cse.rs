// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Common-subexpression elimination over the calls and address computations a body repeats.
//!
//! Three passes run at different points. At the start of each round, available-expression analysis
//! merges repeated loads of a place nothing wrote in between, so that a value read twice is one
//! register. Before inlining, the same analysis merges repeatable calls, copying the first result
//! into the duplicate's out-slot. This
//! covers both caller-rooted `AddressorPlace` calls and environment-independent `Value` calls whose
//! result is `TrivialCopy`. That is the economical point: `swap#spec:[int]` has four calls to
//! `array_index::ref` but only two distinct `(array, index)` pairs, so only two accessor bodies
//! are subsequently copied; `(x - y) * (x - y)` similarly computes the subtraction once. After
//! inlining, dominator-based value numbering merges repeated `subfield` chains which the remaining
//! accessor copies expose.
//!
//! **Addressor availability.** A call is eligible only when its effects permit reevaluation, its
//! callee's summary proves it repeatable, and provenance names the visible argument containing the
//! returned place. The expression key excludes only the out-slot. Calls which receive that storage
//! root mutably invalidate its available addresses; structural writes and stack restoration do too,
//! while writing a value through an addressor-produced leaf does not reallocate its containing
//! object. An `invoke` generates the expression only on its normal edge. Joins intersect available
//! expressions, so a reused pointer always comes from a call which succeeded on every path.
//!
//! **Value availability.** A value call is eligible only when it is statically known, its effects
//! permit compile-time evaluation, all visible arguments use `Let`, and its concrete result is
//! `TrivialCopy`. A value argument is keyed by itself: a register never changes, and merged loads
//! make equal reads one register. Its cached result depends on the contents of every place
//! argument's root and on the first result slot remaining live. Any write to one of those roots
//! invalidates it. Restricting the result to `TrivialCopy` makes the replacement an ordinary
//! `memcpy`; owned results would require explicit clone/drop accounting. A literal passed as a
//! place lives in a cell of its own; the call pass records call sites and constant stores together,
//! then runs the detailed proof only when a cheap over-approximation can find a duplicate. It
//! identifies cells initialized once from the same pooled constant and used only as `Let` call
//! arguments, and gives them the same expression-key operand. The cells themselves stay distinct,
//! so this changes neither their lifetime nor their address identity; replacing the repeated call
//! makes the later one dead for ordinary storage DCE.
//!
//! **Load availability.** A `load` is keyed by the place it reads and depends on that place's root,
//! which every write to it invalidates as it invalidates a call reading it. A repeatable addressor
//! writes only its out-slot, although it takes its storage mutably, so an element access does not
//! invalidate the loads of its array's length. A stack restore does
//! not: the loaded register outlives the storage it was read from, and only allocating that storage
//! again, as a loop does, makes a later load of it read something else. A later load of the same
//! place, available on every path from one earlier load, reads that load's register instead.
//!
//! **Fixpoint.** Each block's entry is the intersection of what its reached predecessors send,
//! recomputed whenever one of them changes rather than only shrunk. A loop header that loses an
//! expression makes the occurrence in the loop body the available one, which the blocks after it
//! must then see.
//!
//! **Dominator-based value numbering.** Each operation is keyed by its kind, its type metadata and
//! the *canonical* identity of each operand, so comparing two arbitrarily deep expressions is one
//! key comparison rather than a tree walk: operands are already canonicalized when an operation is
//! reached, which is what keeps this linear. The table is scoped to the dominator tree — entered on
//! the way down and undone on the way up — so a match is available exactly when its definition
//! dominates the use. That misses a value available on some paths only; catching those needs
//! available-expressions and lazy code motion, a much larger machine and not what these bodies want.
//!
//! **The numbering merges two place-producing operations, which differ in what keeps them valid.**
//! A `subfield` *derives* a place from its operand: the base's root and path with one index
//! appended, holding no storage of its own. It is valid exactly where its base is, and the base is
//! valid at the duplicate — that is what the duplicate reads too. Physical `address_offset` views
//! additionally depend on subobject lifetimes: replacing a variant can invalidate a view without
//! changing its base register. Those computations are reused only within a block and across
//! operations known not to change storage. A `dict_entry` instead
//! *materializes* the function value into a freshly allocated cell, so what it yields lives in the
//! current stack region: a `stack_restore` between two occurrences pops it, and a merged register
//! would name storage that is gone. That is not hypothetical — it is what `bank_account` did before
//! the kill existed. Popping a region therefore forgets every materialized place, and a scoped
//! accessor counts as one.
//!
//! Two classes remain out, each for its own reason:
//!
//! - **A memory reader** — `load`, `comp_eq`, `extract_tag` — needs an aliasing argument about the
//!   writes in between, which is what provenance is for; loads are merged by availability above.
//! - **An owned materialized value**, `build_subscript` among them, cannot be merged at all: such a
//!   register must have exactly one consuming use, and merging is precisely what gives it two.
//!   `subscript_member` is place-producing like `dict_entry` but is left out until its redundancy
//!   is measured rather than assumed.

use std::{
    cmp::Reverse,
    collections::BinaryHeap,
    hash::{Hash, Hasher},
    ptr,
};

use rustc_hash::{FxHashMap, FxHashSet, FxHasher};

use super::{
    dataflow::{ArgumentUse, CallOperands, Root, call_operands},
    provenance::{AddressorSummary, PlaceOrigins, Region, ResultProvenance},
    site::OperationIndex,
};
use crate::{
    define_id_type,
    graph::reverse_postorder,
    mir::{
        self, BlockId, DebugLocation, Function, Operation, OperationKind,
        const_eval::effects_allow_const_eval,
        dominance::Dominance,
        edit::FunctionEdit,
        operation::Instantiation,
        role::{MirType, ValueRole, ValueRoles},
        terminator::{Terminator, TerminatorKind},
        value::{ConstantId, ValueId},
    },
    module::{
        FunctionId, ModuleEnv, ProjectionIndex, TraitId,
        id::{Id, IdVec},
    },
    types::{
        r#trait::TraitDictionaryEntryIndex,
        r#type::{CallImplType, CallResultConvention, Type},
        type_properties::concrete_type_is_trivial_copy,
    },
};

/// An operand in a call-expression identity.
///
/// MIR calls take places even for by-value arguments. A fresh cell initialized once from a literal
/// and used only through `Let` arguments is observationally the literal value, not the cell's
/// address; keying it by the pooled constant lets two independently lowered occurrences compare
/// equal without rewriting either place.
#[derive(Clone, PartialEq, Eq, Hash)]
enum CallOperand {
    Mir(mir::Value),
    ImmutableConstant(ConstantId),
}

impl CallOperand {
    fn of(value: &mir::Value, constant_cells: &ImmutableConstantCells) -> Self {
        match value {
            mir::Value::Register(id) => constant_cells
                .get(id)
                .copied()
                .map_or_else(|| Self::Mir(value.clone()), Self::ImmutableConstant),
            _ => Self::Mir(value.clone()),
        }
    }
}

/// A call identity without its out-parameter. The out-parameter is only where the result is stored,
/// not an input to the computation.
#[derive(Clone, PartialEq, Eq, Hash)]
struct CallExpression {
    ty: CallImplType,
    instantiation: Option<Instantiation>,
    operands: Box<[CallOperand]>,
}

/// What an available-expression analysis compares: a call, or a `load` of the place it names.
#[derive(Clone, PartialEq, Eq, Hash)]
enum AvailableExpression {
    Call(CallExpression),
    Load(mir::Value),
}

type ImmutableConstantCells = FxHashMap<ValueId, ConstantId>;

#[derive(Default)]
struct ConstantCellCandidate {
    initialization: Option<ConstantId>,
    allocated: bool,
    read: bool,
    invalid: bool,
}

struct CallCseScan {
    constant_cells: ImmutableConstantCells,
    has_duplicate_calls: bool,
}

/// Collects the call sites and literal-cell facts needed by call CSE.
///
/// The proof is intentionally narrow: the cell must be a local static `alloca`, have exactly one
/// constant store, and every other use must be a visible `Let` call argument. `Let` is the
/// language-level by-value convention, so the callee can observe only the pointee's value and
/// cannot retain or mutate the cell. A second store, a return out-pointer, a reference argument, a
/// projection, or any ownership operation rejects the cell. The first walk records calls and
/// stores; the detailed use walk is gated by an over-approximate fingerprint check.
fn scan_call_cse_inputs(func: &Function, env: ModuleEnv<'_>) -> CallCseScan {
    let mut constant_stores = Vec::new();
    let mut seen_constants = FxHashSet::default();
    let mut repeated_constants = FxHashSet::default();
    let mut calls = Vec::new();

    for block in func.blocks() {
        let basic_block = func.block(block);
        for operation in basic_block.operations() {
            note_constant_store(
                operation,
                &mut constant_stores,
                &mut seen_constants,
                &mut repeated_constants,
            );
            if matches!(operation.kind, OperationKind::Call { .. }) {
                calls.push(operation);
            }
        }
        if let TerminatorKind::Invoke { operation, .. } = &basic_block.terminator().kind {
            note_constant_store(
                operation,
                &mut constant_stores,
                &mut seen_constants,
                &mut repeated_constants,
            );
            if matches!(operation.kind, OperationKind::Call { .. }) {
                calls.push(operation);
            }
        }
    }

    if repeated_constants.is_empty() {
        return CallCseScan {
            constant_cells: ImmutableConstantCells::default(),
            has_duplicate_calls: has_duplicate_call_fingerprints(&calls, &Default::default()),
        };
    }

    // Treat every constant store as a possible literal cell only for this cheap filter. The exact
    // use proof below remains mandatory before any rewrite, so an unsafe store can create extra
    // analysis work but cannot make CSE unsound. If even this over-approximation has no duplicate,
    // no proven subset can have one either.
    let provisional_constant_cells = constant_stores.iter().copied().collect();
    if !has_duplicate_call_fingerprints(&calls, &provisional_constant_cells) {
        return CallCseScan {
            constant_cells: ImmutableConstantCells::default(),
            has_duplicate_calls: false,
        };
    }

    let mut candidates = constant_stores
        .into_iter()
        .filter(|(_, constant)| repeated_constants.contains(constant))
        .map(|(destination, _)| (destination, ConstantCellCandidate::default()))
        .collect::<FxHashMap<_, _>>();
    for block in func.blocks() {
        let basic_block = func.block(block);
        for operation in basic_block.operations() {
            note_constant_cell_operation(&mut candidates, operation, env);
        }
        match &basic_block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => {
                note_constant_cell_operation(&mut candidates, operation, env)
            }
            _ => {
                for operand in basic_block.terminator().operands() {
                    if let mir::Value::Register(id) = operand
                        && let Some(candidate) = candidates.get_mut(id)
                    {
                        candidate.invalid = true;
                    }
                }
            }
        }
    }

    let constant_cells = candidates
        .into_iter()
        .filter_map(|(id, candidate)| {
            (candidate.allocated && !candidate.invalid && candidate.read)
                .then_some(candidate.initialization)
                .flatten()
                .map(|constant| (id, constant))
        })
        .collect();
    let has_duplicate_calls = has_duplicate_call_fingerprints(&calls, &constant_cells);
    CallCseScan {
        constant_cells,
        has_duplicate_calls,
    }
}

fn note_constant_store(
    operation: &Operation,
    stores: &mut Vec<(ValueId, ConstantId)>,
    seen: &mut FxHashSet<ConstantId>,
    repeated: &mut FxHashSet<ConstantId>,
) {
    let Some((destination, constant)) = constant_store(operation) else {
        return;
    };
    stores.push((destination, constant));
    if !seen.insert(constant) {
        repeated.insert(constant);
    }
}

fn constant_store(operation: &Operation) -> Option<(ValueId, ConstantId)> {
    if !matches!(operation.kind, OperationKind::Store) {
        return None;
    }
    let [
        mir::Value::Constant(constant),
        mir::Value::Register(destination),
    ] = operation.operands.as_ref()
    else {
        return None;
    };
    Some((*destination, *constant))
}

fn note_constant_cell_operation(
    candidates: &mut FxHashMap<ValueId, ConstantCellCandidate>,
    operation: &Operation,
    env: ModuleEnv<'_>,
) {
    let constant_store = constant_store(operation);
    let mut call = None;
    let mut call_is_known = false;
    if matches!(operation.kind, OperationKind::Alloca { .. })
        && let Some(result) = operation.result_id()
        && let Some(candidate) = candidates.get_mut(&result)
    {
        candidate.allocated = true;
    }
    if let Some((destination, constant)) = constant_store {
        if let Some(candidate) = candidates.get_mut(&destination) {
            if candidate.initialization.replace(constant).is_some() {
                candidate.invalid = true;
            }
        }
    }
    for (position, operand) in operation.operands.iter().enumerate() {
        let mir::Value::Register(id) = operand else {
            continue;
        };
        if constant_store.is_some() && position == 1 {
            continue;
        }
        if let Some(candidate) = candidates.get_mut(id) {
            if !call_is_known {
                call = call_operands_for_cse(operation, env);
                call_is_known = true;
            }
            if is_read_argument(call.as_ref(), operation, position) {
                candidate.read = true;
            } else {
                candidate.invalid = true;
            }
        }
    }
}

fn is_read_argument(
    call: Option<&CallOperands<'_>>,
    operation: &Operation,
    position: usize,
) -> bool {
    let Some(call) = call else {
        return false;
    };
    call.arguments.iter().any(|(argument, argument_use)| {
        *argument_use == ArgumentUse::Read && ptr::eq(*argument, &operation.operands[position])
    })
}

/// Reads visible argument conventions from the callee definition when it is available.
///
/// `CallImplType` normally carries the same mutability, but compiler-generated HIR can construct a
/// concrete call type from its operand types before consulting the target definition. The module
/// function's `parameter_passing` is the runtime/source contract and is therefore authoritative for
/// CSE's immutability and invalidation decisions. Optimized-only callees have no module-table entry;
/// their retained call type is the conservative fallback.
fn call_operands_for_cse<'a>(
    operation: &'a Operation,
    env: ModuleEnv<'_>,
) -> Option<CallOperands<'a>> {
    if !matches!(operation.kind, OperationKind::Call { .. }) {
        return None;
    }
    let mut call = call_operands(operation)?;
    let mir::Value::Function(callee) = call.callee else {
        return Some(call);
    };
    let Some(parameter_passing) = env
        .module_by_id(callee.module)
        .and_then(|module| module.get_function_by_id(callee.function))
        .map(|function| function.parameter_passing.as_slice())
    else {
        return Some(call);
    };
    if parameter_passing.len() != call.arguments.len() {
        return None;
    }
    call.arguments = call
        .arguments
        .into_iter()
        .zip(parameter_passing)
        .map(|((argument, _), convention)| (argument, ArgumentUse::new(*convention)))
        .collect();
    Some(call)
}

#[derive(Clone, PartialEq, Eq)]
enum AvailableCall {
    /// An addressor's result depends on the own storage of its base, which is in `region` of `root`.
    Addressor {
        output: mir::Value,
        root: Root,
        region: Region,
    },
    /// A value call's output is its result register, or its result slot with that slot's root.
    Value {
        output: mir::Value,
        dependencies: Box<[Root]>,
        output_root: Option<Root>,
    },
    /// A `load` whose register holds what `root` held when it ran.
    Load { output: mir::Value, root: Root },
}

impl AvailableCall {
    fn output(&self) -> &mir::Value {
        match self {
            AvailableCall::Addressor { output, .. }
            | AvailableCall::Value { output, .. }
            | AvailableCall::Load { output, .. } => output,
        }
    }
}

define_id_type!(
    /// An interned [`AvailableExpression`], so that a flow state is a map of plain words.
    ExpressionId
);

define_id_type!(
    /// A call site's [`AvailableCall`], by its index in [`CallSteps`].
    CallId
);

/// Each available expression, with the call that made it so.
type AvailableCalls = FxHashMap<ExpressionId, CallId>;

/// A call's part in the analysis. Nothing in it depends on the flow state, so each is derived once
/// per body rather than at every visit of its block.
enum CallStep<'a> {
    /// A repeatable call, which makes its expression available.
    Expression {
        expression: ExpressionId,
        call: CallId,
    },
    /// A call whose operands cannot be read, which may write anything.
    Opaque,
    /// Any other call: it writes its result slot, if it has one, and the roots it takes mutably,
    /// `None` for one whose origin is unknown.
    Writes {
        result: Option<&'a mir::Value>,
        mutable: Vec<Option<Root>>,
    },
}

/// Which operations an analysis run makes available.
enum Candidates<'x> {
    /// Repeatable calls. A value argument is keyed by itself; a place argument by its root's
    /// contents.
    Calls {
        constant_cells: &'x ImmutableConstantCells,
        is_value: &'x dyn Fn(&mir::Value) -> bool,
        summary_of: &'x dyn Fn(FunctionId) -> AddressorSummary,
        is_optimization_barrier: &'x dyn Fn(FunctionId) -> bool,
    },
    /// Loads of places of a known root that another load reads too: only those can repeat.
    Loads(&'x FxHashSet<&'x mir::Value>),
}

/// The [`CallStep`] of every call, and of every load when loads are the candidates, in a body.
struct CallSteps<'a> {
    /// By block, then by operation index; an `invoke`'s call takes the index past the last.
    steps: Vec<Vec<Option<CallStep<'a>>>>,
    available: Vec<AvailableCall>,
}

impl<'a> CallSteps<'a> {
    fn of(
        func: &'a Function,
        env: ModuleEnv<'_>,
        origins: &PlaceOrigins,
        summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
        candidates: &Candidates<'_>,
    ) -> Self {
        let mut expressions = FxHashMap::default();
        let mut available = Vec::new();
        let mut step_of = |operation: &'a Operation| {
            let candidate = match (&operation.kind, candidates) {
                (OperationKind::Load, Candidates::Loads(repeated))
                    if repeated.contains(&operation.operands[0]) =>
                {
                    load_expression(operation, origins)
                }
                (OperationKind::Load, _) => None,
                (
                    OperationKind::Call { .. },
                    Candidates::Calls {
                        constant_cells,
                        is_value,
                        summary_of,
                        is_optimization_barrier,
                    },
                ) => call_expression(
                    operation,
                    origins,
                    constant_cells,
                    is_value,
                    summary_of,
                    is_optimization_barrier,
                    env,
                ),
                (OperationKind::Call { .. }, Candidates::Loads(_)) => None,
                _ => return None,
            };
            if let Some((expression, call)) = candidate {
                let next = ExpressionId::from_index(expressions.len());
                let expression = *expressions.entry(expression).or_insert(next);
                available.push(call);
                let call = CallId::from_index(available.len() - 1);
                return Some(CallStep::Expression { expression, call });
            }
            if operation.kind == OperationKind::Load {
                return None;
            }
            let Some(call) = call_operands_for_cse(operation, env) else {
                return Some(CallStep::Opaque);
            };
            // A repeatable addressor takes its storage mutably only to address into it.
            let mutable = if only_addresses(operation, &call, summary_of) {
                Vec::new()
            } else {
                call.arguments
                    .iter()
                    .filter(|(_, argument_use)| *argument_use == ArgumentUse::Written)
                    .map(|(argument, _)| origins.origin_of(argument).map(|origin| origin.root))
                    .collect()
            };
            Some(CallStep::Writes {
                result: call.result,
                mutable,
            })
        };
        let steps = func
            .blocks()
            .map(|block| {
                let block = func.block(block);
                let invoked = match &block.terminator().kind {
                    TerminatorKind::Invoke { operation, .. } => Some(operation),
                    _ => None,
                };
                block
                    .operations()
                    .iter()
                    .chain(invoked)
                    .map(&mut step_of)
                    .collect()
            })
            .collect();
        CallSteps { steps, available }
    }

    fn step(&self, block: BlockId, index: usize) -> Option<&CallStep<'a>> {
        self.steps[block.as_index()].get(index)?.as_ref()
    }

    fn available(&self, call: CallId) -> &AvailableCall {
        &self.available[call.as_index()]
    }
}

#[derive(Clone)]
enum ReplacementSite {
    Operation {
        block: BlockId,
        index: OperationIndex,
    },
    Invoke {
        block: BlockId,
        normal: BlockId,
    },
}

#[derive(Clone)]
struct CallReplacement {
    site: ReplacementSite,
    source: mir::Value,
    destination: mir::Value,
    span: DebugLocation,
}

/// Eliminates repeated, statically known addressor and trivially-copyable value calls before the
/// inliner expands them.
///
/// The analysis is an available-expression intersection over CFG edges. A fallible call becomes
/// available only on its normal edge: replacing a later identical invoke is then both an address
/// reuse and proof that its failure edge is unreachable, because the first call already succeeded.
pub(crate) fn eliminate_common_calls(
    func: &Function,
    env: ModuleEnv<'_>,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    is_optimization_barrier: &dyn Fn(FunctionId) -> bool,
) -> Option<Function> {
    let scan = scan_call_cse_inputs(func, env);
    if !scan.has_duplicate_calls {
        return None;
    }
    let origins = PlaceOrigins::of(func, summary_of);
    let roles = ValueRoles::derive(func);
    let is_value = |operand: &mir::Value| {
        roles
            .get(operand, func.constants())
            .is_some_and(|role| matches!(*role, ValueRole::Materialized(MirType::Lowered(_))))
    };
    let calls = CallSteps::of(
        func,
        env,
        &origins,
        summary_of,
        &Candidates::Calls {
            constant_cells: &scan.constant_cells,
            is_value: &is_value,
            summary_of,
            is_optimization_barrier,
        },
    );
    let replacements = redundant_expressions(func, &calls, &origins);
    if replacements.is_empty() {
        return None;
    }

    // A redundant call's result register takes the earlier output: the earlier register directly,
    // or a load of the earlier result slot. A result slot takes a copy of the earlier output.
    let call_results: FxHashSet<ValueId> = func
        .blocks()
        .flat_map(|block| func.block(block).operations())
        .filter(|operation| matches!(operation.kind, OperationKind::Call { .. }))
        .filter_map(Operation::result_id)
        .collect();
    let defines =
        |value: &mir::Value| matches!(value, mir::Value::Register(id) if call_results.contains(id));
    let mut edit = FunctionEdit::new(func.clone());
    let mut merged = FxHashMap::default();
    let mut removed = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
    for replacement in replacements {
        let ReplacementSite::Operation { block, index } = replacement.site else {
            // A fallible call keeps its result slot, so an invoke's redundant copy is a copy.
            let ReplacementSite::Invoke { block, normal } = replacement.site else {
                unreachable!()
            };
            let copy = Operation::memcpy(
                replacement.span,
                replacement.source,
                replacement.destination,
            );
            let block = edit.block_mut(block);
            block.operations.push(copy);
            block.terminator = Terminator::goto(replacement.span, normal);
            continue;
        };
        // The output is the register the call defines, or a place it writes: a result slot or
        // a result parameter.
        let destination = replacement.destination;
        let source_is_value = defines(&replacement.source);
        let defined = match destination {
            mir::Value::Register(id) => func
                .block(block)
                .operations()
                .get(index.as_index())
                .is_some_and(|operation| operation.result_id() == Some(id))
                .then_some(id),
            _ => None,
        };
        match (source_is_value, defined) {
            (true, Some(defined)) => {
                removed.entry(block).or_default().insert(index);
                merged.insert(defined, replacement.source);
            }
            (false, Some(_)) => {
                edit.block_mut(block).replace_operation(
                    index.as_index(),
                    Operation::load(replacement.span, replacement.source),
                );
            }
            (true, None) => {
                edit.block_mut(block).replace_operation(
                    index.as_index(),
                    Operation::store(replacement.span, replacement.source, destination),
                );
            }
            (false, None) => {
                edit.block_mut(block).replace_operation(
                    index.as_index(),
                    Operation::memcpy(replacement.span, replacement.source, destination),
                );
            }
        }
    }
    for (block, indices) in &removed {
        let mut index = 0;
        edit.block_mut(*block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    if !merged.is_empty() {
        edit.visit_operands_mut(|operand| {
            if let mir::Value::Register(id) = operand
                && let Some(representative) = merged.get(id)
            {
                *operand = representative.clone();
            }
        });
    }
    edit.remove_unreachable_blocks();
    edit.merge_blocks_into_predecessors();
    Some(edit.finish_unverified())
}

/// Replaces each `load` of a place whose root nothing wrote since an earlier load of the same
/// place, on every path, by that earlier load's value.
///
/// Reading a scalar argument at its call makes each read explicit, so `x - x` reads `x` twice.
/// Merging the reads gives equal values one register, which folding's identities and call CSE
/// compare. The analysis is call CSE's, with loads as the expressions: a write to a load's root
/// invalidates it exactly as it invalidates a call reading that root.
pub(crate) fn eliminate_common_loads(
    func: &Function,
    env: ModuleEnv<'_>,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> Option<Function> {
    let repeated = repeated_loads(func);
    if repeated.is_empty() {
        return None;
    }
    let origins = PlaceOrigins::of(func, summary_of);
    let loads = CallSteps::of(
        func,
        env,
        &origins,
        summary_of,
        &Candidates::Loads(&repeated),
    );
    let replacements = redundant_expressions(func, &loads, &origins);
    if replacements.is_empty() {
        return None;
    }

    let mut merged = FxHashMap::default();
    let mut removed = FxHashMap::<BlockId, FxHashSet<OperationIndex>>::default();
    for replacement in replacements {
        let (ReplacementSite::Operation { block, index }, mir::Value::Register(load)) =
            (replacement.site, replacement.destination)
        else {
            unreachable!("a load is an operation defining a register");
        };
        removed.entry(block).or_default().insert(index);
        merged.insert(load, replacement.source);
    }
    let mut edit = FunctionEdit::new(func.clone());
    for (block, indices) in &removed {
        let mut index = 0;
        edit.block_mut(*block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    edit.visit_operands_mut(|operand| {
        if let mir::Value::Register(id) = operand
            && let Some(representative) = merged.get(id)
        {
            *operand = representative.clone();
        }
    });
    Some(edit.finish_unverified())
}

/// The place operands two loads read, the only ones a load can repeat.
fn repeated_loads(func: &Function) -> FxHashSet<&mir::Value> {
    let mut seen = FxHashSet::default();
    func.blocks()
        .flat_map(|block| func.block(block).operations())
        .filter(|operation| operation.kind == OperationKind::Load)
        .filter(|operation| !seen.insert(&operation.operands[0]))
        .map(|operation| &operation.operands[0])
        .collect()
}

/// The `load` of a known root as an available expression; `None` for one whose value has to be
/// consumed, or whose place has no known root.
fn load_expression(
    operation: &Operation,
    origins: &PlaceOrigins,
) -> Option<(AvailableExpression, AvailableCall)> {
    if operation.result_requires_consuming_use() {
        return None;
    }
    let output = mir::Value::Register(operation.result_id()?);
    let place = &operation.operands[0];
    let root = origins.origin_of(place)?.root;
    Some((
        AvailableExpression::Load(place.clone()),
        AvailableCall::Load { output, root },
    ))
}

/// Each operation whose expression is already available where it runs, with what replaces it.
fn redundant_expressions(
    func: &Function,
    calls: &CallSteps<'_>,
    origins: &PlaceOrigins,
) -> Vec<CallReplacement> {
    let entry_states = available_call_states(func, calls, origins);
    let mut replacements = Vec::new();
    for block_id in func.blocks() {
        let Some(mut state) = entry_states[block_id].clone() else {
            continue;
        };
        let block = func.block(block_id);
        for (index, operation) in block.operations().iter().enumerate() {
            let step = calls.step(block_id, index);
            if let Some((source, destination)) =
                transfer(operation, step, calls, origins, &mut state)
            {
                replacements.push(CallReplacement {
                    site: ReplacementSite::Operation {
                        block: block_id,
                        index: OperationIndex::from_index(index),
                    },
                    source,
                    destination,
                    span: operation.span,
                });
            }
        }
        if let TerminatorKind::Invoke {
            operation, normal, ..
        } = &block.terminator().kind
        {
            let step = calls.step(block_id, block.operations().len());
            if let Some((source, destination)) =
                transfer(operation, step, calls, origins, &mut state)
            {
                replacements.push(CallReplacement {
                    site: ReplacementSite::Invoke {
                        block: block_id,
                        normal: *normal,
                    },
                    source,
                    destination,
                    span: operation.span,
                });
            }
        }
    }
    replacements
}

/// Whether two recorded calls may have the same [`CallExpression`].
///
/// This is only a filter for the substantially more expensive provenance and available-expression
/// analyses. It hashes exactly the identity those analyses compare, but deliberately performs only
/// their cheap, provenance-independent eligibility checks. A hash collision therefore admits extra
/// analysis and can never suppress a rewrite; without a repeated hash, no expression can repeat.
fn has_duplicate_call_fingerprints(
    calls: &[&Operation],
    constant_cells: &ImmutableConstantCells,
) -> bool {
    let mut seen = FxHashSet::default();
    for &operation in calls {
        let Some(fingerprint) = call_fingerprint(operation, constant_cells) else {
            continue;
        };
        if !seen.insert(fingerprint) {
            return true;
        }
    }
    false
}

#[cfg(test)]
fn has_duplicate_call_fingerprint(
    func: &Function,
    constant_cells: &ImmutableConstantCells,
) -> bool {
    let mut calls = Vec::new();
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
            if matches!(operation.kind, OperationKind::Call { .. }) {
                calls.push(operation);
            }
        }
    }
    has_duplicate_call_fingerprints(&calls, constant_cells)
}

fn call_fingerprint(operation: &Operation, constant_cells: &ImmutableConstantCells) -> Option<u64> {
    let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
        return None;
    };
    if metadata
        .as_deref()
        .is_some_and(|metadata| !metadata.owned_arguments.is_empty())
        || !effects_allow_const_eval(ty.effects())
    {
        return None;
    }
    if !matches!(
        ty.result_convention,
        CallResultConvention::ADDRESSOR_PLACE | CallResultConvention::Value
    ) {
        return None;
    }

    let expression_operands = match operation.call_result_place_index() {
        Some(index) => &operation.operands[..index],
        None => &operation.operands[..],
    };
    if !matches!(expression_operands.first(), Some(mir::Value::Function(_))) {
        return None;
    }
    let mut state = FxHasher::default();
    ty.hash(&mut state);
    metadata
        .as_deref()
        .and_then(|metadata| metadata.instantiation.as_ref())
        .hash(&mut state);
    if ty.result_convention == CallResultConvention::Value && !constant_cells.is_empty() {
        for operand in expression_operands {
            CallOperand::of(operand, constant_cells).hash(&mut state);
        }
    } else {
        // An addressor returns the identity of a place rooted in one of its arguments. Two distinct
        // literal cells have equal contents but are not the same returned place. This is also the
        // common value-call path when the census found nothing to canonicalize.
        expression_operands.hash(&mut state);
    }
    Some(state.finish())
}

/// The calls available on entry to each block; `None` for a block no path reaches.
///
/// A must-analysis from the optimistic start: an unreached predecessor sends everything. A block's
/// entry is recomputed from what its reached predecessors currently send, rather than only shrunk:
/// a loop header that loses an expression makes the load or call in its body the available one,
/// which the blocks it dominates must then see. A worklist in reverse postorder revisits just the
/// blocks a changed exit reaches, so a body without loops is walked once.
fn available_call_states(
    func: &Function,
    calls: &CallSteps<'_>,
    origins: &PlaceOrigins,
) -> IdVec<BlockId, Option<AvailableCalls>> {
    let successors: Vec<Vec<usize>> = func
        .blocks()
        .map(|block| {
            let successors = func.block(block).terminator().successors();
            successors.map(|successor| successor.as_index()).collect()
        })
        .collect();
    // Each predecessor, with whether it reaches the block through an `invoke`'s error edge, on
    // which no call result is available. Empty is deliberately more conservative than preserving
    // expressions from before the invoke.
    let mut predecessors = func.block_table(Vec::new());
    for block in func.blocks() {
        match &func.block(block).terminator().kind {
            TerminatorKind::Invoke { normal, error, .. } => {
                predecessors[*normal].push((block, false));
                predecessors[*error].push((block, true));
            }
            terminator => {
                for successor in terminator.successors() {
                    predecessors[successor].push((block, false));
                }
            }
        }
    }
    let entry = func.entry();
    let mut priority = func.block_table(usize::MAX);
    for (order, block) in reverse_postorder(&successors, entry.as_index())
        .into_iter()
        .enumerate()
    {
        priority[BlockId::from_index(block)] = order;
    }

    let mut entries = func.block_table(None);
    let mut exits = func.block_table(None);
    let mut queued = func.block_table(false);
    queued[entry] = true;
    // The heap holds block positions, as ids have no order.
    let mut worklist = BinaryHeap::from([Reverse((priority[entry], entry.as_index()))]);
    while let Some(Reverse((_, block_index))) = worklist.pop() {
        let block_id = BlockId::from_index(block_index);
        queued[block_id] = false;
        let mut state = if block_id == entry {
            AvailableCalls::default()
        } else {
            let mut sent = predecessors[block_id]
                .iter()
                .filter_map(|&(predecessor, error)| {
                    let exit = exits[predecessor].as_ref()?;
                    Some(if error { None } else { Some(exit) })
                });
            let Some(first) = sent.next() else {
                continue;
            };
            let mut state = first.cloned().unwrap_or_default();
            for incoming in sent {
                meet_available(&mut state, incoming, calls);
            }
            state
        };
        entries[block_id] = Some(state.clone());
        let block = func.block(block_id);
        for (index, operation) in block.operations().iter().enumerate() {
            transfer(
                operation,
                calls.step(block_id, index),
                calls,
                origins,
                &mut state,
            );
        }
        match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => {
                let step = calls.step(block_id, block.operations().len());
                transfer(operation, step, calls, origins, &mut state);
            }
            // The caller can write through the yielded place before the member resumes.
            TerminatorKind::Yield { place, .. } => forget_write(&mut state, calls, origins, place),
            _ => {}
        }
        if exits[block_id].as_ref() == Some(&state) {
            continue;
        }
        exits[block_id] = Some(state);
        for successor in block.terminator().successors() {
            if !queued[successor] {
                queued[successor] = true;
                worklist.push(Reverse((priority[successor], successor.as_index())));
            }
        }
    }
    entries
}

/// Intersects `incoming` into `state`: an expression stays available only where both have it from
/// the same call, `None` sending nothing.
fn meet_available(
    state: &mut AvailableCalls,
    incoming: Option<&AvailableCalls>,
    calls: &CallSteps<'_>,
) {
    let Some(incoming) = incoming else {
        state.clear();
        return;
    };
    state.retain(|expression, call| {
        incoming
            .get(expression)
            .is_some_and(|theirs| calls.available(*theirs) == calls.available(*call))
    });
}

/// Applies one operation and returns the result copy which replaces it when it is redundant.
fn transfer(
    operation: &Operation,
    step: Option<&CallStep<'_>>,
    calls: &CallSteps<'_>,
    origins: &PlaceOrigins,
    state: &mut AvailableCalls,
) -> Option<(mir::Value, mir::Value)> {
    match step {
        Some(CallStep::Expression { expression, call }) => {
            let available = calls.available(*call);
            let output = available.output();
            // A call writes its out-slot, if it has one. This can invalidate another value
            // expression whose input or cached result occupies the same root, and overwrites an
            // addressor pointer cached in exactly that slot. A load, or a call defining its result
            // register, writes nothing but that register.
            if !matches!(
                available,
                AvailableCall::Load { .. }
                    | AvailableCall::Value {
                        output_root: None,
                        ..
                    }
            ) {
                forget_write(state, calls, origins, output);
                state.retain(|_, cached| calls.available(*cached).output() != output);
            }
            if let Some(previous) = state.get(expression) {
                return Some((calls.available(*previous).output().clone(), output.clone()));
            }
            state.insert(*expression, *call);
            return None;
        }
        Some(CallStep::Opaque) => {
            state.clear();
            return None;
        }
        Some(CallStep::Writes { result, mutable }) => {
            if let Some(result) = result {
                forget_write(state, calls, origins, result);
                state.retain(|_, cached| calls.available(*cached).output() != *result);
            }
            // An address computation declared repeatable is independent of environmental state,
            // so effects alone do not kill it. Mutable access to its storage root does.
            for root in mutable {
                match root {
                    Some(root) => forget_root(state, calls, *root),
                    None => state.clear(),
                }
            }
            return None;
        }
        None => {}
    }

    match &operation.kind {
        OperationKind::Store => forget_write(state, calls, origins, &operation.operands[1]),
        OperationKind::BuildArray { .. } => {
            forget_write(
                state,
                calls,
                origins,
                operation
                    .operands
                    .last()
                    .expect("build_array has a trailing destination"),
            );
        }
        OperationKind::MoveRange { .. } => {
            for operand in &operation.operands[..2] {
                forget_write(state, calls, origins, operand);
            }
        }
        OperationKind::Clear => forget_write(state, calls, origins, &operation.operands[0]),
        OperationKind::Memcpy
        | OperationKind::Move
        | OperationKind::Replace
        | OperationKind::MoveBytes { .. }
        | OperationKind::Clone { .. } => {
            if matches!(
                operation.kind,
                OperationKind::Move | OperationKind::MoveBytes { .. } | OperationKind::Replace
            ) {
                forget_write(state, calls, origins, &operation.operands[0]);
            }
            forget_write(state, calls, origins, &operation.operands[1]);
        }
        OperationKind::Drop { .. }
        | OperationKind::DropInitialized { .. }
        | OperationKind::DropSubscriptEnv
        | OperationKind::DropClosureEnv
        | OperationKind::CloneSubscriptEnv { .. }
        | OperationKind::CloneClosureEnv { .. } => {
            forget_write(state, calls, origins, &operation.operands[0]);
        }
        // Deallocation invalidates every cached place which may be rooted in the released region.
        OperationKind::RuntimeDealloc => state.clear(),
        // Allocation produces a fresh root and cannot change an existing cached value. Run again,
        // in a loop, it replaces what its root named: a value loaded from the old one is stale.
        OperationKind::Alloca { .. }
        | OperationKind::AllocaPlace { .. }
        | OperationKind::RuntimeAlloc { .. } => {
            if let Some(id) = operation.result_id() {
                forget_root(state, calls, Root::Alloca(id));
            }
        }
        // Restoring can pop the out-slot holding the cached pointer. A loaded value is a register,
        // which outlives the storage it was read from: only allocating that storage again can make
        // a later load of it read something else.
        OperationKind::StackRestore => {
            state.retain(|_, call| matches!(calls.available(*call), AvailableCall::Load { .. }))
        }
        // Scoped projections can run arbitrary setup/cleanup code and are outside the
        // AddressorPlace contract.
        OperationKind::Project { .. } | OperationKind::EndProject => state.clear(),
        _ => {}
    }
    None
}

/// Whether `operation` calls an addressor whose summary proves it mutates no visible argument, so
/// that it writes only its out-slot.
fn only_addresses(
    operation: &Operation,
    call: &CallOperands<'_>,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
) -> bool {
    let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
        return false;
    };
    ty.result_convention == CallResultConvention::ADDRESSOR_PLACE
        && metadata
            .as_deref()
            .is_none_or(|metadata| metadata.owned_arguments.is_empty())
        && matches!(call.callee, mir::Value::Function(callee) if summary_of(*callee).repeatable)
}

fn call_expression(
    operation: &Operation,
    origins: &PlaceOrigins,
    constant_cells: &ImmutableConstantCells,
    is_value: &dyn Fn(&mir::Value) -> bool,
    summary_of: &dyn Fn(FunctionId) -> AddressorSummary,
    is_optimization_barrier: &dyn Fn(FunctionId) -> bool,
    env: ModuleEnv<'_>,
) -> Option<(AvailableExpression, AvailableCall)> {
    let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
        return None;
    };
    if metadata
        .as_deref()
        .is_some_and(|metadata| !metadata.owned_arguments.is_empty())
    {
        return None;
    }
    if !effects_allow_const_eval(ty.effects()) {
        return None;
    }
    let call = call_operands_for_cse(operation, env)?;
    let expression_operands =
        &operation.operands[..operation.operands.len() - usize::from(call.result.is_some())];
    let mir::Value::Function(callee) = call.callee else {
        return None;
    };
    if is_optimization_barrier(*callee) {
        return None;
    }
    let available = match ty.result_convention {
        CallResultConvention::ADDRESSOR_PLACE => {
            let summary = summary_of(*callee);
            if !summary.repeatable {
                return None;
            }
            let ResultProvenance::Argument(index) = summary.provenance else {
                return None;
            };
            let (base, _) = call.arguments.get(index.as_index())?;
            let origin = origins.origin_of(base)?;
            AvailableCall::Addressor {
                output: call.result?.clone(),
                root: origin.root,
                region: origin.region,
            }
        }
        CallResultConvention::Value => {
            if !concrete_type_is_trivial_copy(ty.ret(), &env)
                || call
                    .arguments
                    .iter()
                    .any(|(_, argument_use)| *argument_use != ArgumentUse::Read)
            {
                return None;
            }
            // A value argument is its own key: only a place argument depends on storage.
            let dependencies: Box<[Root]> = call
                .arguments
                .iter()
                .filter(|(argument, _)| !is_value(argument))
                .map(|(argument, _)| origins.origin_of(argument).map(|origin| origin.root))
                .collect::<Option<Vec<_>>>()?
                .into_boxed_slice();
            let (output, output_root) = match call.result {
                Some(result) => (result.clone(), Some(origins.origin_of(result)?.root)),
                None => (mir::Value::Register(operation.result_id()?), None),
            };
            // The call reads its arguments before writing its result. Keeping those roots distinct
            // lets transfer invalidate the destination before looking up the old expression and is
            // also the ordinary MIR lowering shape.
            if output_root.is_some_and(|root| dependencies.contains(&root)) {
                return None;
            }
            AvailableCall::Value {
                output,
                dependencies,
                output_root,
            }
        }
        _ => return None,
    };
    Some((
        AvailableExpression::Call(CallExpression {
            ty: ty.as_ref().clone(),
            instantiation: metadata
                .as_deref()
                .and_then(|metadata| metadata.instantiation.clone()),
            operands: expression_operands
                .iter()
                .map(|operand| match ty.result_convention {
                    CallResultConvention::Value => CallOperand::of(operand, constant_cells),
                    // Preserve address identity for place-returning computations.
                    _ => CallOperand::Mir(operand.clone()),
                })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        }),
        available,
    ))
}

fn forget_write(
    state: &mut AvailableCalls,
    calls: &CallSteps<'_>,
    origins: &PlaceOrigins,
    destination: &mir::Value,
) {
    let Some(origin) = origins.origin_of(destination) else {
        // An unknown destination may be what any expression depends on.
        state.clear();
        return;
    };
    state.retain(|_, call| match calls.available(*call) {
        // What is behind a root can change without its own storage, not the other way round.
        AvailableCall::Addressor { root, region, .. } => {
            *root != origin.root || (origin.region == Region::Behind && *region == Region::Own)
        }
        AvailableCall::Value {
            dependencies,
            output_root,
            ..
        } => *output_root != Some(origin.root) && !dependencies.contains(&origin.root),
        AvailableCall::Load { root, .. } => *root != origin.root,
    });
}

fn forget_root(state: &mut AvailableCalls, calls: &CallSteps<'_>, root: Root) {
    state.retain(|_, call| match calls.available(*call) {
        AvailableCall::Addressor {
            root: available_root,
            ..
        } => *available_root != root,
        AvailableCall::Value {
            dependencies,
            output_root,
            ..
        } => *output_root != Some(root) && !dependencies.contains(&root),
        AvailableCall::Load {
            root: load_root, ..
        } => *load_root != root,
    });
}

/// What a place-producing operation computes, beside its operands.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Computation {
    /// A field address *derived* from its operand: the base's root and path with an index appended.
    Subfield {
        ty: Type,
        variant_payload: bool,
        has_layout_witness: bool,
        aggregate_ty: Option<Type>,
    },
    /// A byte-address projection derived from its base allocation.
    AddressOffset {
        ty: Type,
        member: Option<ProjectionIndex>,
    },
    /// A byte-address projection to a slot containing a place.
    AddressOffsetPlace { pointing_to: Type },
    /// A function place *materialized* from evidence into a freshly allocated cell.
    DictEntry {
        trait_id: TraitId,
        entry_index: TraitDictionaryEntryIndex,
        ty: Type,
    },
}

impl Computation {
    fn of(kind: &OperationKind) -> Option<Self> {
        match kind {
            OperationKind::Subfield {
                ty,
                variant_payload,
                has_layout_witness,
                product,
            } => Some(Self::Subfield {
                ty: *ty,
                variant_payload: *variant_payload,
                has_layout_witness: *has_layout_witness,
                aggregate_ty: product.as_deref().map(|product| product.aggregate_ty),
            }),
            OperationKind::AddressOffset { ty, member } => Some(Self::AddressOffset {
                ty: *ty,
                member: *member,
            }),
            OperationKind::AddressOffsetPlace { pointing_to } => Some(Self::AddressOffsetPlace {
                pointing_to: *pointing_to,
            }),
            OperationKind::DictEntry {
                trait_id,
                entry_index,
                ty,
            } => Some(Self::DictEntry {
                trait_id: *trait_id,
                entry_index: *entry_index,
                ty: *ty,
            }),
            _ => None,
        }
    }

    /// Whether the result lives in the current stack region rather than deriving from an operand's
    /// storage, and so dies when that region is popped.
    fn is_materialized(&self) -> bool {
        match self {
            Self::Subfield { .. }
            | Self::AddressOffset { .. }
            | Self::AddressOffsetPlace { .. } => false,
            Self::DictEntry { .. } => true,
        }
    }
}

/// The identity of a place-producing operation: what it computes, and its canonical operands. Two
/// operations sharing one yield the same place.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Expression {
    computation: Computation,
    operands: Box<[mir::Value]>,
}

/// The operation an expression was first computed by, and where.
#[derive(Clone, Copy)]
struct Available {
    result: ValueId,
    block: BlockId,
}

/// Replaces repeated address computations by their dominating first occurrence, returning a
/// rewritten function if anything was merged.
pub(crate) fn eliminate_common_subexpressions(func: &Function) -> Option<Function> {
    if !has_multiple_numberable_computations(func) {
        return None;
    }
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
    let dominance = Dominance::of(&successors, func.entry().as_index());

    let mut numbering = Numbering {
        func,
        dominance: &dominance,
        available: FxHashMap::default(),
        merged: FxHashMap::default(),
        removed: FxHashMap::default(),
        saw_physical_address: false,
    };
    numbering.walk(func.entry());
    let Numbering {
        merged, removed, ..
    } = numbering;
    if merged.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    for (block, indices) in &removed {
        let mut index = 0;
        edit.block_mut(*block).operations.retain(|_| {
            let keep = !indices.contains(&OperationIndex::from_index(index));
            index += 1;
            keep
        });
    }
    edit.visit_operands_mut(|operand| {
        if let mir::Value::Register(id) = operand
            && let Some(representative) = merged.get(id)
        {
            *id = *representative;
        }
    });
    // A merged operation is usually the last reference to the field index it named.
    edit.prune_constants();
    Some(edit.finish_unverified())
}

/// Whether dominance-based value numbering could possibly find a repeated computation.
///
/// This counts rather than comparing raw expressions: numbering may merge an operand first and
/// thereby make two later expressions equal even when their original register operands differed.
/// With fewer than two operations it understands, however, no rewrite is possible. Rejecting that
/// overwhelmingly common case before allocating the successor graph avoids paying for dominance
/// merely to discover an empty merge set.
fn has_multiple_numberable_computations(func: &Function) -> bool {
    let mut count = 0;
    for block in func.blocks() {
        for operation in func.block(block).operations() {
            if Computation::of(&operation.kind).is_some() {
                count += 1;
                if count == 2 {
                    return true;
                }
            }
        }
    }
    false
}

struct Numbering<'a> {
    func: &'a Function,
    dominance: &'a Dominance,
    /// The expressions computed by a dominator of the block being walked.
    available: FxHashMap<Expression, Available>,
    /// The result each merged operation is replaced by. A representative is never itself merged —
    /// an expression is looked up under already-canonical operands — so this needs no chasing.
    merged: FxHashMap<ValueId, ValueId>,
    removed: FxHashMap<BlockId, FxHashSet<OperationIndex>>,
    /// Semantic bodies need no physical lifetime invalidation scans.
    saw_physical_address: bool,
}

impl Numbering<'_> {
    /// Numbers `block`, then the subtree it dominates, undoing its own entries on the way back up.
    ///
    /// Iterative rather than recursive, for the same reason the dominator computation is: a body's
    /// block count must not be bounded by the host thread's stack.
    fn walk(&mut self, entry: BlockId) {
        // What each entry displaced, so leaving a subtree restores exactly what entering it found.
        let mut undo: Vec<(Expression, Option<Available>)> = Vec::new();
        let mut stack = vec![(entry, Enter::Down)];
        while let Some((block, direction)) = stack.pop() {
            match direction {
                Enter::Up { undo_depth } => {
                    while undo.len() > undo_depth {
                        let (expression, previous) =
                            undo.pop().expect("the log is longer than the depth");
                        match previous {
                            Some(available) => self.available.insert(expression, available),
                            None => self.available.remove(&expression),
                        };
                    }
                }
                Enter::Down => {
                    let depth = undo.len();
                    self.number_block(block, &mut undo);
                    stack.push((block, Enter::Up { undo_depth: depth }));
                    for &child in self.dominance.children(block.as_index()) {
                        stack.push((BlockId::from_index(child), Enter::Down));
                    }
                }
            }
        }
    }

    fn number_block(&mut self, block: BlockId, undo: &mut Vec<(Expression, Option<Available>)>) {
        // A dominating address may have been invalidated on a non-dominating predecessor. Until
        // physical lifetime availability is modelled, number physical views within blocks only.
        self.forget_physical_addresses(undo);
        for (index, operation) in self.func.block(block).operations().iter().enumerate() {
            if !matches!(
                operation.kind,
                OperationKind::Alloca { .. }
                    | OperationKind::AllocaPlace { .. }
                    | OperationKind::Load
                    | OperationKind::CompareEqual
                    | OperationKind::ExtractTag
                    | OperationKind::ExtractPayloadIndirection
                    | OperationKind::IsInitialized
                    | OperationKind::AddressOffset { .. }
                    | OperationKind::AddressOffsetPlace { .. }
                    | OperationKind::DictEntry { .. }
                    | OperationKind::BuildDictionary { .. }
                    | OperationKind::DictParent { .. }
                    | OperationKind::BuildSubscriptEvidence { .. }
                    | OperationKind::StackSave
                    | OperationKind::CheckCallDepth
                    | OperationKind::CheckFuel
            ) {
                self.forget_physical_addresses(undo);
            }
            // Popping a stack region frees every cell allocated inside it, so a materialized place
            // does not survive one. A scoped accessor is opaque enough to count as one too.
            if matches!(
                operation.kind,
                OperationKind::StackRestore
                    | OperationKind::Project { .. }
                    | OperationKind::EndProject
            ) {
                self.forget_materialized(undo);
                continue;
            }
            let Some(computation) = Computation::of(&operation.kind) else {
                continue;
            };
            self.saw_physical_address |= matches!(
                computation,
                Computation::AddressOffset { .. } | Computation::AddressOffsetPlace { .. }
            );
            let result = operation
                .result_id()
                .expect("a place-producing operation defines a result");
            let operands = operation
                .operands
                .iter()
                .map(|operand| match operand {
                    mir::Value::Register(id) => match self.merged.get(id) {
                        Some(representative) => mir::Value::Register(*representative),
                        None => operand.clone(),
                    },
                    _ => operand.clone(),
                })
                .collect();
            let expression = Expression {
                computation,
                operands,
            };
            match self.available.get(&expression) {
                // Dominance makes the merge *correct*; block order is what the verifier walks in
                // when it resolves an operand's role, so a representative must also precede its new
                // use there. Canonical MIR is ordered so that a dominator comes first, which makes
                // this a guard rather than a restriction.
                Some(&available) if available.block.as_index() <= block.as_index() => {
                    self.merged.insert(result, available.result);
                    self.removed
                        .entry(block)
                        .or_default()
                        .insert(OperationIndex::from_index(index));
                }
                _ => {
                    let key = expression.clone();
                    let previous = self
                        .available
                        .insert(expression, Available { result, block });
                    undo.push((key, previous));
                }
            }
        }
    }

    /// Drops every materialized place from the scope, through the undo log so that a sibling
    /// subtree — which did not pop the region — still sees them.
    fn forget_materialized(&mut self, undo: &mut Vec<(Expression, Option<Available>)>) {
        self.available.retain(|expression, available| {
            if expression.computation.is_materialized() {
                undo.push((expression.clone(), Some(*available)));
                false
            } else {
                true
            }
        });
    }

    fn forget_physical_addresses(&mut self, undo: &mut Vec<(Expression, Option<Available>)>) {
        if !self.saw_physical_address {
            return;
        }
        self.available.retain(|expression, available| {
            if matches!(
                expression.computation,
                Computation::AddressOffset { .. } | Computation::AddressOffsetPlace { .. }
            ) {
                undo.push((expression.clone(), Some(*available)));
                false
            } else {
                true
            }
        });
    }
}

#[derive(Clone, Copy)]
enum Enter {
    Down,
    Up { undo_depth: usize },
}

#[cfg(test)]
mod tests {
    use super::{
        eliminate_common_subexpressions, has_duplicate_call_fingerprint,
        has_multiple_numberable_computations,
    };
    use crate::{
        CompilerSession, ExecutionTarget, Location, MirOptimization,
        hir::function::ArgConvention,
        mir::{
            self, Function, Operation, OperationKind, ParameterKind, builder::FunctionBuilder,
            terminator::Terminator, verify::verify_physical_function,
        },
        module::{Path, ProjectionIndex, id::Id},
        std::math::int_type,
        types::r#type::Type,
        ustr,
    };

    #[test]
    fn physical_addresses_preserve_member_identity_and_lifetimes() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new(ustr("physical_addresses"), Default::default());
        let base = mir::Value::Parameter(builder.add_parameter(
            Type::tuple(vec![Type::unit(), Type::unit()]),
            ParameterKind::Place(ArgConvention::MutableRef),
        ));
        let offset = mir::Value::Parameter(builder.add_parameter(int_type(), ParameterKind::Value));
        let entry = builder.add_block();
        let next = builder.add_block();
        let offset = offset.clone();
        let address = |member| {
            Operation::address_offset(
                span,
                base.clone(),
                offset.clone(),
                Type::unit(),
                Some(ProjectionIndex::from_index(member)),
            )
        };
        builder.append_operation(entry, address(0));
        builder.append_operation(entry, address(0)); // The only reusable view.
        builder.append_operation(entry, address(1)); // Same bytes, different zero-sized field.
        builder.append_operation(entry, Operation::clear(span, base.clone()));
        builder.append_operation(entry, address(0)); // A storage change invalidates prior views.
        builder.set_terminator(entry, Terminator::goto(span, next));
        builder.append_operation(next, address(0)); // No cross-block lifetime proof yet.
        builder.set_terminator(next, Terminator::ret(span));
        let body = builder.finish_physical(env);
        let optimized = eliminate_common_subexpressions(&body).expect("one repeated address");
        verify_physical_function(&optimized, env);
        let addresses = |block| {
            optimized
                .block(block)
                .operations()
                .iter()
                .filter(|operation| matches!(operation.kind, OperationKind::AddressOffset { .. }))
                .count()
        };
        assert_eq!(addresses(entry), 3);
        assert_eq!(addresses(next), 1);
    }

    /// Indexing an array calls a repeatable addressor that takes the array's buffer mutably only to
    /// address into it, so it must not invalidate the load of the array's length: the second loop
    /// reads the length loaded before the first one.
    #[test]
    fn element_access_does_not_invalidate_the_length_load() {
        let body = body_of(
            "fn f(x: [int], y: [int]) -> int { let mut s = 0; \
             for i in 0..len(x) { s = s + x[i] * y[i] }; \
             for i in 0..len(x) { s = s + x[i] - y[i] }; s }",
            "f",
        );
        let fields = body.lines().filter_map(|line| {
            let (register, rest) = line.trim().split_once(": place int = subfield ")?;
            rest.ends_with(" from %p0").then_some(register)
        });
        for field in fields {
            assert!(
                body.matches(&format!("= load {field}\n")).count() <= 1,
                "{field} of the array must be loaded once:\n{body}"
            );
        }
    }

    fn optimized(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir("cse", src)
    }

    /// The body of `name`, up to the next function.
    fn body_of(src: &str, name: &str) -> String {
        let module = optimized(&format!("struct Pair {{ a: int, b: int }}\n{src}"));
        module
            .split(&format!("fn {name}("))
            .nth(1)
            .unwrap_or_else(|| panic!("module has no `{name}`:\n{module}"))
            .split("\nfn ")
            .next()
            .expect("a split always yields a first piece")
            .to_string()
    }

    fn subfields(body: &str) -> usize {
        body.matches("= subfield").count()
    }

    fn calls(body: &str, callee_fragment: &str) -> usize {
        body.lines()
            .filter(|line| line.contains("call ") && line.contains(callee_fragment))
            .count()
    }

    fn raw_body(src: &str, name: &str) -> Function {
        let mut session = CompilerSession::new();
        let module_id = session
            .compile_for(
                ExecutionTarget::Mir,
                src,
                "cse_fingerprint",
                Path::single_str("cse_fingerprint"),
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

    #[test]
    fn distinct_candidates_do_not_request_call_cse_analysis() {
        let body = raw_body(
            "fn distinct(x: int, y: int) -> int { (x - y) * (y - x) }",
            "distinct",
        );
        assert!(!has_duplicate_call_fingerprint(&body, &Default::default()));
    }

    #[test]
    fn calls_with_distinct_result_slots_have_the_same_fingerprint() {
        // Literal arguments: raw MIR reads a variable into a fresh value for each call.
        let body = raw_body("fn repeated() -> int { (3 - 2) * (3 - 2) }", "repeated");
        assert!(has_duplicate_call_fingerprint(&body, &Default::default()));
    }

    #[test]
    fn place_cse_requests_dominance_only_for_multiple_computations() {
        let none = raw_body("fn none(x: int) -> int { x }", "none");
        assert!(!has_multiple_numberable_computations(&none));

        let one = raw_body(
            "struct Pair { a: int, b: int }\nfn one(p: Pair) -> int { p.a }",
            "one",
        );
        assert!(!has_multiple_numberable_computations(&one));

        // The gate is deliberately conservative: distinct computations still request dominance,
        // which is the later analysis's job to distinguish.
        let multiple = raw_body(
            "struct Pair { a: int, b: int }\nfn multiple(p: Pair) -> int { p.a + p.b }",
            "multiple",
        );
        assert!(has_multiple_numberable_computations(&multiple));
    }

    #[test]
    fn repeated_integer_value_call_is_computed_once() {
        let body = body_of(
            "fn repeated_int(x: int, y: int) -> int { (x - y) * (x - y) }",
            "repeated_int",
        );
        assert_eq!(
            calls(&body, "Num<std::int>::sub"),
            1,
            "the repeated subtraction should be copied from its first result:\n{body}"
        );
    }

    #[test]
    fn repeated_float_value_call_is_computed_once() {
        let body = body_of(
            "fn repeated_float(x: float, y: float) -> float { (x - y) * (x - y) }",
            "repeated_float",
        );
        assert_eq!(
            calls(&body, "Num<std::float>::sub"),
            1,
            "the repeated subtraction should be copied from its first result:\n{body}"
        );
    }

    #[test]
    fn repeated_integer_call_with_literal_operand_is_computed_once() {
        let body = body_of(
            "fn repeated_literal_int(x: int) -> int { (x - 1) * (x - 1) }",
            "repeated_literal_int",
        );
        assert_eq!(
            calls(&body, "Num<std::int>::sub"),
            1,
            "the two immutable cells holding 1 denote the same call input:\n{body}"
        );
        assert!(
            !body.contains("store @c0") && body.contains(", @c0)"),
            "the literal is passed as a value, with no cell to duplicate:\n{body}"
        );
    }

    #[test]
    fn repeated_float_call_with_literal_operand_is_computed_once() {
        let body = body_of(
            "fn repeated_literal_float(x: float) -> float { (x - 1.0) * (x - 1.0) }",
            "repeated_literal_float",
        );
        assert_eq!(
            calls(&body, "Num<std::float>::sub"),
            1,
            "the two immutable cells holding 1.0 denote the same call input:\n{body}"
        );
    }

    #[test]
    fn a_reassigned_constant_cell_is_not_canonicalized() {
        let body = body_of(
            "fn reassigned(x: int) -> int {\n\
                 let mut y = 1;\n\
                 let before = x - y;\n\
                 y = 2;\n\
                 before * (x - y)\n\
             }",
            "reassigned",
        );
        assert_eq!(
            calls(&body, "Num<std::int>::sub"),
            2,
            "a second store makes the cell's value flow-dependent:\n{body}"
        );
    }

    #[test]
    fn repeated_boolean_value_call_is_computed_once() {
        let body = body_of(
            "fn repeated_bool(x: bool, y: bool) -> bool {\n\
                 bit_or(bit_and(x, y), bit_and(x, y))\n\
             }",
            "repeated_bool",
        );
        assert_eq!(
            calls(&body, "Bits<std::bool>::bit_and"),
            1,
            "the repeated boolean computation should be copied from its first result:\n{body}"
        );
    }

    #[test]
    fn a_repeated_call_into_the_result_parameter_copies_the_earlier_result() {
        let src = "#[inline(never)] fn pair(x: int) { (x, x) }\n\
             fn f(x: int) {\n\
                 let a = pair(x);\n\
                 if a.0 > 0 { pair(x) } else { (0, 0) }\n\
             }";
        let body = body_of(src, "f");
        assert_eq!(
            calls(&body, "cse::pair"),
            1,
            "the call writing the result parameter must reuse the earlier result:\n{body}"
        );
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        assert_eq!(
            session.eval_mir("cse", &format!("{src}\nfn main() {{ f(2) }}")),
            "(2, 2)"
        );
    }

    #[test]
    fn changing_a_value_argument_invalidates_the_cached_call() {
        let body = body_of(
            "fn changed(mut x: int, y: int) -> int {\n\
                 let before = x - y;\n\
                 x = x + 1;\n\
                 before * (x - y)\n\
             }",
            "changed",
        );
        assert_eq!(
            calls(&body, "Num<std::int>::sub"),
            2,
            "the subtraction after changing x must be recomputed:\n{body}"
        );
    }

    /// The unreachable recursive tail is what keeps the specialization observable: the inliner
    /// refuses a recursive callee, so the copy survives into the emitted module instead of being
    /// spliced into its only caller and then pruned as unreachable. It adds no subscript of its own.
    #[test]
    fn repeated_subscripts_are_merged_before_inlining_swap() {
        let body = body_of(
            "fn swap(a, i, j) { let temp = a[i]; a[i] = a[j]; a[j] = temp; \
             if i > 100 { swap(a, i - 1, j) } }\n\
             fn use_it(mut a: [int]) -> [int] { swap(a, 0, 1); a }",
            "swap#spec:[int]",
        );
        assert_eq!(
            body.matches("call std::array_index_out_of_bounds(").count(),
            2,
            "one bounds/index computation per distinct subscript:\n{body}"
        );
        assert_eq!(
            body.matches("call std::buffer_slot::ref_mut").count(),
            2,
            "one address computation per distinct subscript:\n{body}"
        );
    }

    #[test]
    fn a_mutating_call_invalidates_an_available_subscript() {
        let body = body_of(
            "fn around_append(a: &mut [int]) -> int {\n\
                 let before = a[0];\n\
                 array_append(a, 1);\n\
                 before + a[0]\n\
             }",
            "around_append",
        );
        assert_eq!(
            body.matches("call std::array_index_out_of_bounds(").count(),
            2,
            "append may reallocate the array, so the second address must be recomputed:\n{body}"
        );
    }

    /// A generic body reads the same dictionary entry once per use of the trait method; merging
    /// them is what makes this worth running before the inliner prices the body.
    #[test]
    fn a_repeated_dictionary_entry_is_read_once() {
        let body = body_of(
            "fn twice_clone(x) { let a = x; let b = x; (a, b) }\n\
             fn use_it(v: int) -> (int, int) { twice_clone(v) }",
            "twice_clone",
        );
        assert_eq!(
            body.matches("= dict_entry").count(),
            1,
            "one entry read, reused by both clones:\n{body}"
        );
    }

    /// The same scoping rule as for field addresses: neither arm dominates the other, so neither
    /// may name the other's cell. The live boolean result keeps the complete tails distinct, so
    /// the later tail-merging pass cannot erase the shape this test is about.
    #[test]
    fn a_dictionary_entry_is_not_shared_between_branch_arms() {
        let body = body_of(
            "fn arms(x, c: bool) { if c { (x, true) } else { (x, false) } }\n\
             fn use_it(v: int, c: bool) -> (int, bool) { arms(v, c) }",
            "arms",
        );
        assert_eq!(
            body.matches("= dict_entry").count(),
            2,
            "each arm reads its own entry:\n{body}"
        );
    }

    #[test]
    fn a_repeated_field_address_is_computed_once() {
        let body = body_of("fn twice(p: Pair) -> int { p.a + p.a }", "twice");
        assert_eq!(subfields(&body), 1, "one address, computed once:\n{body}");
    }

    #[test]
    fn addresses_of_different_fields_stay_distinct() {
        let body = body_of("fn both(p: Pair) -> int { p.a + p.b }", "both");
        assert_eq!(subfields(&body), 2, "two fields are two addresses:\n{body}");
    }

    /// The scope must be undone on the way back up the dominator tree: neither arm dominates the
    /// other, so neither may reuse the other's address. Merging them would not merely be
    /// unprofitable — the verifier rejects a use its definition does not dominate. The extra
    /// arithmetic keeps the tails distinct from the later tail-merging pass.
    #[test]
    fn a_field_address_is_not_shared_between_branch_arms() {
        let body = body_of(
            "fn arms(p: Pair, c: bool) -> int { if c { p.a } else { p.a + 1 } }",
            "arms",
        );
        assert_eq!(
            subfields(&body),
            2,
            "each arm computes its own address:\n{body}"
        );
    }

    /// A dominating definition is reused across blocks, which is the case the whole dominator walk
    /// exists for — a redundancy inside one block would not need it.
    #[test]
    fn a_dominating_field_address_is_reused_in_a_later_block() {
        let body = body_of(
            "fn guarded(p: Pair, c: bool) -> int { let x = p.a; if c { x + p.a } else { x } }",
            "guarded",
        );
        assert_eq!(
            subfields(&body),
            1,
            "the entry's address dominates the arm's:\n{body}"
        );
    }
}
