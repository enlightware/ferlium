// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Inlining: replacing a call with the callee's own operations.
//!
//! Inlining pays twice. It removes the call itself, which in an interpreter costs frame setup and
//! argument binding; and it hands folding a body whose arguments are known, since a callee's
//! parameters are opaque to the analysis until the caller's operands are substituted for them. It is
//! also what makes devirtualization possible: a dictionary parameter bound to a constant dictionary
//! turns the callee's `dict_entry`s into known functions, and its indirect calls into direct ones.
//!
//! A call site is either an ordinary `call` operation or an `invoke` terminator — the latter being
//! how a call to a source-fallible callee is represented. Both are inlined, and the callee may have
//! any control-flow shape:
//!
//! - **the call site's block is split.** For a `call` operation, the operations after it and the
//!   block's terminator move to a continuation block; for an `invoke`, the continuation already
//!   exists as the terminator's normal successor. The call's block then jumps into the callee's
//!   entry. Splitting is unconditional, so a callee that needed none arrives as three blocks joined
//!   by jumps; the driver's merge step collapses those again (see [`super::merge_function`]).
//! - **parameters are substituted by the caller's operands.** A call's operands are exactly the
//!   callee's parameters in signature order (`@extra`, `@arg`, `@ret`), so the substitution is
//!   positional. It is also why inlining hands folding known arguments: what was `%pN` becomes the
//!   caller's place or value. Where the two disagree, the argument is converted first: a value
//!   parameter given a place reads it, a place parameter given a value gets a fresh cell.
//! - **blocks and registers are renumbered** into the caller and **constants merged** into its pool.
//!   Both are allocated before anything is copied, because an operand may name a value or a block
//!   that does not precede its use in block order.
//! - **every exit of the callee is rewired.** A `return` becomes a jump to the continuation, and a
//!   `propagate_error` a jump to the call site's error successor — which exists precisely when the
//!   callee can propagate, since such a callee is called through an `invoke`.
//! - **the body is bracketed by `stack_save`/`stack_restore`**, because the callee's `alloca`s now
//!   live in the caller's frame and nothing else would reclaim them at the point its frame used to
//!   end. Each rewired exit restores; a `failure_during_cleanup` does not, because poisoning hands
//!   what is left to runtime reclamation.
//!
//! Two restrictions remain, both refusals rather than approximations: a callee whose types are not
//! all concrete (see [`check_inlinable`]), and a call site inside a cleanup path when the callee has
//! error flow of its own (see [`cleanup_blocks`]).

#![allow(dead_code)]

use std::borrow::Cow;

use rustc_hash::{FxHashMap, FxHashSet};

use super::{
    OptimizationStage, SemanticCallees, Specializations, budget,
    cost::{self, Growth, GrowthBase},
    monomorphize::{self, NotSubstituted},
    site::OperationIndex,
};
use crate::{
    CompilerSession, Location,
    containers::DenseBitSet,
    hir::{elaboration::bind_call_type_instantiation, function::ArgConvention},
    mir::{
        self, BlockId, DebugLocation, Function, InlineSites, Instantiation, Operation,
        OperationKind, ParameterKind, ValueId,
        debug_location::InlineRebase,
        edit::FunctionEdit,
        operation::accepts_value_argument,
        terminator::{Terminator, TerminatorKind},
    },
    module::{FunctionId, ModuleEnv, ModuleId, id::Id},
    types::{
        r#type::{CallResultConvention, Type},
        type_like::TypeLike,
        type_mapper::SimpleInstantiationMapper,
    },
};

/// Where the call to inline sits in the caller.
#[derive(Clone, Copy)]
enum Site {
    /// An ordinary `call` operation, at `index` in `block`.
    Operation {
        block: BlockId,
        index: OperationIndex,
    },
    /// The `invoke` terminator of `block`: a call to a source-fallible callee.
    Terminator { block: BlockId },
}

impl Site {
    fn block(self) -> BlockId {
        match self {
            Site::Operation { block, .. } | Site::Terminator { block } => block,
        }
    }

    /// Whether the site has an error successor for a callee's `propagate_error` to jump to.
    fn has_error_successor(self) -> bool {
        matches!(self, Site::Terminator { .. })
    }
}

/// A call site to replace with its callee's body.
///
/// The body is carried rather than re-read at splice time: for a generic callee it is a *substituted*
/// copy, and planning must check the same body the splice inserts.
struct Inlining<'a> {
    site: Site,
    callee: FunctionId,
    /// Borrowed whenever the callee needed no substitution, which is every non-generic one.
    body: Cow<'a, Function>,
}

/// A site that passed every check but the growth budget, which is spent once all are known.
struct Candidate<'a> {
    block: BlockId,
    in_loop: bool,
    /// The callee's whole cost, which replaces the call's.
    cost: usize,
    span: DebugLocation,
    inlining: Inlining<'a>,
}

/// Why one call site was not inlined.
///
/// Kept apart from [`NotFoldable`](crate::mir::const_eval::NotFoldable) rather than merged into it:
/// the two passes refuse for different reasons, and the report says which pass is speaking. The
/// overlap is real but small — a callee that is not statically known blocks both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NotInlinable {
    /// The callee is not statically known, so there is no body to copy.
    CalleeNotDirect,
    /// The callee is a native, or otherwise has no MIR body.
    NoBody,
    /// The callee returns through a scoped (`YieldedOnce`) convention, which suspends into a driver
    /// the caller's frame does not stand in for. Seen from the call site, where
    /// [`Self::UnsupportedShape`] sees the same thing in the callee's body.
    UnsupportedConvention,
    /// The callee is generic: its operations carry types written in its own type environment, and
    /// copying them without substituting the call site's instantiation would reinterpret them.
    /// Specialization is what would lift this.
    Generic,
    /// The callee belongs to a known call-graph cycle.
    Recursive,
    /// The source function explicitly forbids inlining.
    InlineNever,
    /// The callee contains a scoped accessor, which the caller's frame does not stand in for.
    UnsupportedShape,
    /// The site is inside a cleanup path and the callee has error flow of its own, so copying it
    /// would shift its failure states by one level.
    InCleanupPath,
    /// The site is on a failure path, which runs at most once and gains nothing from a copy.
    ColdCallSite,
    /// The callee's [hot cost](cost::hot_cost) exceeds [`budget::INLINE_CALLEE_COST`].
    CalleeTooLarge,
    /// Inlining here would grow this caller beyond [`budget::INLINE_LOOP_GROWTH`], or, for a site
    /// outside loops, its code outside loops beyond [`budget::INLINE_FUNCTION_GROWTH`].
    GrowthBudgetExhausted,
    /// The callee's body, instantiated at the call's type arguments, has a type or a signature
    /// beyond the limits that the front end enforces (see
    /// [`monomorphize::within_front_end_limits`]).
    InstantiationBeyondLimits,
}

impl NotInlinable {
    /// A short phrase naming the reason, for the optimization report.
    ///
    /// User-visible: prefer describing what is missing over naming an internal mechanism, and keep
    /// the wording stable — people grep for these.
    pub(crate) fn description(self) -> &'static str {
        match self {
            Self::CalleeNotDirect => "callee not statically known",
            Self::NoBody => "callee has no body to copy",
            Self::UnsupportedConvention => "result convention is not supported",
            Self::Generic => "callee is generic",
            Self::Recursive => "callee is recursive",
            Self::InlineNever => "callee is marked #[inline(never)]",
            Self::UnsupportedShape => "callee contains a scoped accessor",
            Self::InCleanupPath => "call site is on a cleanup path",
            Self::ColdCallSite => "call site is on a failure path",
            Self::CalleeTooLarge => "callee is over the size budget",
            Self::GrowthBudgetExhausted => "caller is at its growth budget",
            Self::InstantiationBeyondLimits => {
                "the instantiated body exceeds a type or representation limit"
            }
        }
    }
}

/// Why one call site was not inlined, and where it is.
pub(crate) struct Refusal {
    pub site: Location,
    pub callee: Option<FunctionId>,
    pub reason: NotInlinable,
}

/// Inlines what can be inlined in `func`, returning a rewritten function if anything was.
///
/// A call reading one of `deferred` is left for the next round: those places were just given a
/// compile-time value, and folding the call as a whole subsumes copying its body in.
pub(crate) fn inline_function(
    func: &Function,
    base: GrowthBase,
    env: ModuleEnv<'_>,
    stage: OptimizationStage<'_>,
    deferred: &FxHashSet<ValueId>,
) -> Option<Function> {
    let sites = plan_inlinings(func, base, env, stage, deferred, &mut None);
    if sites.is_empty() {
        return None;
    }

    let mut edit = FunctionEdit::new(func.clone());
    // Later sites first, so splicing one does not move the ones still to be done: within a block
    // that is the terminator before the operations, and the operations in decreasing index — which
    // is the reverse of the order they were planned in.
    for inlining in sites.into_iter().rev() {
        inline_at(
            &mut edit,
            &inlining.body,
            inlining.callee.module,
            inlining.site,
            env,
        );
    }
    // Splicing always splits the call site's block and joins the pieces with jumps, so a callee
    // that needed no split arrives as three blocks. Collapse them here, in this pass's own edit,
    // rather than in a separate driver step: the step costs an extra clone and an
    // extra verification per round, and measured worse than the merge saves.
    edit.merge_blocks_into_predecessors();
    // A splice appends the continuation and the callee's blocks, which can leave a block that uses
    // a value before the block defining it. Dominance is unaffected, but block order is what MIR's
    // consumers walk, so canonical order is restored before the function is closed.
    edit.reorder_blocks_in_reverse_postorder();
    Some(edit.finish_unverified())
}

/// Chooses the call sites to inline.
///
/// `base` is the function's [`cost`](cost::cost) before *any* round ran, so the growth budgets
/// bound the whole of optimization rather than each round — otherwise a function could grow by the
/// budgets again on every round, and the caps would only bound growth per round.
///
/// The growth budgets are spent by priority rather than in block order: sites in a loop first,
/// since they run once per iteration, then the cheapest, with position breaking ties. The whole
/// function may grow by [`budget::INLINE_LOOP_GROWTH`], its code outside loops by
/// [`budget::INLINE_FUNCTION_GROWTH`] (see [`Growth`]). Spent in block order, a large callee early
/// in a function would refuse the smaller or hotter sites after it.
///
/// `refusals`, when present, collects why each call site was left alone — the optimization report
/// runs this over an already-optimized body precisely so its answers cannot drift from the pass's.
fn plan_inlinings<'a>(
    func: &Function,
    base: GrowthBase,
    env: ModuleEnv<'_>,
    stage: OptimizationStage<'a>,
    deferred: &FxHashSet<ValueId>,
    refusals: &mut Option<&mut Vec<Refusal>>,
) -> Vec<Inlining<'a>> {
    let mut growth = Growth::new(base, func);
    let cleanup = cleanup_blocks(func);
    let hot = cost::hot_blocks(func);
    let mut admissible = Vec::new();

    for block in func.blocks() {
        let in_cleanup = cleanup.contains(&block);
        let basic = func.block(block);
        // Operations first and the terminator last, which is the order they occur in: the reverse
        // of this list is the order they can be spliced in without moving one another.
        let candidates = basic
            .operations()
            .iter()
            .enumerate()
            .map(|(index, operation)| (Some(index), operation))
            .chain(match &basic.terminator().kind {
                TerminatorKind::Invoke { operation, .. } => Some((None, operation)),
                _ => None,
            });

        for (operation_index, operation) in candidates {
            let OperationKind::Call { ty, metadata, .. } = &operation.kind else {
                continue;
            };
            // Keep the enumerator as an ephemeral `usize`; only an actual call site retained by
            // the planner becomes a typed block-operation coordinate.
            let site = match operation_index {
                Some(index) => Site::Operation {
                    block,
                    index: OperationIndex::from_index(index),
                },
                None => Site::Terminator { block },
            };
            let callee = match &operation.operands[0] {
                mir::Value::Function(callee) => Some(*callee),
                _ => None,
            };
            let mut refuse = |reason: NotInlinable| {
                if let Some(refusals) = refusals.as_mut() {
                    refusals.push(Refusal {
                        site: operation.span.location,
                        callee,
                        reason,
                    });
                }
            };

            // An `AddressorPlace` callee is an ordinary function that happens to return a pointer:
            // its `@ret` is `**T` rather than `*T`, which the splice never inspects, and it exits
            // through a plain `return`. Only a yield driver is beyond the splice.
            if operation.operands[1..]
                .iter()
                .any(|operand| matches!(operand, mir::Value::Register(id) if deferred.contains(id)))
            {
                continue;
            }
            if ty.result_convention.requires_yield_driver() {
                refuse(NotInlinable::UnsupportedConvention);
                continue;
            }
            let Some(callee) = callee else {
                refuse(NotInlinable::CalleeNotDirect);
                continue;
            };
            if !hot[block.as_index()] {
                refuse(NotInlinable::ColdCallSite);
                continue;
            }
            if stage.inline_never(callee, env) {
                refuse(NotInlinable::InlineNever);
                continue;
            }
            if stage.is_recursive(callee, env) {
                refuse(NotInlinable::Recursive);
                continue;
            }
            if !stage.permits_inlining(callee) {
                continue;
            }
            // Borrowed from this stage's immutable input, unless substitution replaces it: a
            // refused callee then costs a lookup rather than a copy of its whole body.
            let Some(body) = stage.body(callee) else {
                refuse(NotInlinable::NoBody);
                continue;
            };
            // Substitution never grows a body, so the generic cost bounds the concrete one. Asking
            // here keeps a callee that is too large either way from paying for a substitution whose
            // only use would be to refuse it.
            if cost::hot_cost_exceeds(body, budget::INLINE_CALLEE_COST) {
                refuse(NotInlinable::CalleeTooLarge);
                continue;
            }
            // Before substituting, not after: these checks read the body's *shape*, which
            // substitution does not change, and a body refused for its shape must not pay for a
            // substitution first. It must also not be handed to one — a scoped accessor's
            // `project`/`end_project` pair is exactly what substitution cannot keep consistent.
            if let Err(reason) = check_inlinable(body, site.has_error_successor(), in_cleanup) {
                refuse(reason);
                continue;
            }
            let body = match concrete_body_for_stage(
                body,
                callee,
                metadata
                    .as_deref()
                    .and_then(|metadata| metadata.instantiation.as_ref()),
                stage,
                env,
            ) {
                Ok(body) => body,
                Err(reason) => {
                    refuse(reason);
                    continue;
                }
            };
            // The callee's operations arrive and the call goes, whether an operation or an
            // `invoke`. The stack marks around the splice are free.
            admissible.push(Candidate {
                block,
                in_loop: growth.in_loop(block),
                cost: cost::cost(&body),
                span: operation.span,
                inlining: Inlining { site, callee, body },
            });
        }
    }

    let mut order: Vec<usize> = (0..admissible.len()).collect();
    order.sort_by_key(|&index| {
        let candidate = &admissible[index];
        (!candidate.in_loop, candidate.cost, index)
    });
    let mut admitted = vec![false; admissible.len()];
    for index in order {
        let candidate = &admissible[index];
        // The call itself costs one.
        if !growth.reserve(candidate.block, 1, candidate.cost) {
            if let Some(refusals) = refusals.as_mut() {
                refusals.push(Refusal {
                    site: candidate.span.location,
                    callee: Some(candidate.inlining.callee),
                    reason: NotInlinable::GrowthBudgetExhausted,
                });
            }
            continue;
        }
        admitted[index] = true;
    }
    // Back in position order, which reversed is the order they can be spliced in.
    admissible
        .into_iter()
        .zip(admitted)
        .filter_map(|(candidate, admitted)| admitted.then_some(candidate.inlining))
        .collect()
}

/// Classifies every call site of `func` that inlining left alone, for the optimization report.
pub(crate) fn refusals_of(
    func: &Function,
    env: ModuleEnv<'_>,
    session: &CompilerSession,
) -> Vec<Refusal> {
    let mut refusals = Vec::new();
    // Measured against the body as it stands: the question the report answers is whether *another*
    // round would inline this site, not what the budget was when optimization started.
    plan_inlinings(
        func,
        GrowthBase::of(func),
        env,
        OptimizationStage::Semantic(SemanticCallees::new(session, None)),
        &FxHashSet::default(),
        &mut Some(&mut refusals),
    );
    refusals
}

/// `body` with the call site's instantiation substituted into it, when it is generic and the call
/// records one.
///
/// **Inlining a generic callee needs no specialization.** A specialization is a whole extra body
/// kept forever, which is why it has to be worth it; a body that is about to be spliced into one
/// call site is neither. The inliner already substitutes the callee's *parameters* by the caller's
/// operands, and this is the same substitution one level down, on its types. That matters beyond
/// tidiness: `array_index` is generic and takes no dictionary, so `worth_specializing` refuses it and
/// it would otherwise stay uninlinable forever — every array access a call.
///
/// Left generic, and so refused, when the call records no instantiation, or one that still names the
/// caller's own quantifiers. Specializing the caller is what makes such a site concrete on a later
/// round.
/// Owns its result only when substitution actually produced a new body; an already-concrete callee
/// is borrowed straight from its stage and never copied.
fn concrete_body_for_stage<'a>(
    body: &'a Function,
    callee: FunctionId,
    instantiation: Option<&Instantiation>,
    stage: OptimizationStage<'_>,
    env: ModuleEnv<'_>,
) -> Result<Cow<'a, Function>, NotInlinable> {
    match stage {
        OptimizationStage::Semantic(callees) => concrete_body(
            body,
            callee,
            instantiation,
            callees.session(),
            callees.specializations(),
            env,
        ),
        // Semantic substitution can create operations requiring physical expansion. Keep generic
        // physical bodies shared; concrete helpers and specializations need no substitution.
        OptimizationStage::Physical { .. } => {
            if body
                .parameters()
                .iter()
                .any(|parameter| !parameter.ty.is_constant())
            {
                Err(NotInlinable::Generic)
            } else {
                Ok(Cow::Borrowed(body))
            }
        }
    }
}

fn concrete_body<'a>(
    body: &'a Function,
    callee: FunctionId,
    instantiation: Option<&Instantiation>,
    session: &CompilerSession,
    specializations: Option<&Specializations>,
    env: ModuleEnv<'_>,
) -> Result<Cow<'a, Function>, NotInlinable> {
    let mut has_open_dictionary = false;
    let mut has_open_visible_parameter = false;
    for parameter in body.parameters() {
        if !parameter.ty.is_constant() {
            if matches!(parameter.kind, ParameterKind::Dictionary) {
                has_open_dictionary = true;
            } else {
                has_open_visible_parameter = true;
            }
        }
        if has_open_dictionary && has_open_visible_parameter {
            break;
        }
    }
    if !has_open_dictionary && !has_open_visible_parameter {
        return Ok(Cow::Borrowed(body));
    }
    if !has_open_visible_parameter {
        let used = used_parameters(body);
        let every_open_dictionary_is_dead =
            body.parameters()
                .iter()
                .enumerate()
                .all(|(index, parameter)| {
                    parameter.ty.is_constant()
                        || (matches!(parameter.kind, ParameterKind::Dictionary)
                            && !used.contains(index))
                });
        if every_open_dictionary_is_dead {
            return Ok(Cow::Borrowed(body));
        }
    }
    let Some(instantiation) = instantiation else {
        return Err(NotInlinable::Generic);
    };
    if instantiation.ty_args.iter().any(Type::is_variable) {
        return Err(NotInlinable::Generic);
    }
    // The arguments themselves first, before the body is read.
    if !monomorphize::within_front_end_limits(instantiation.ty_args.iter().copied(), &env) {
        return Err(NotInlinable::InstantiationBeyondLimits);
    }
    let module = session.expect_fresh_module(callee.module);
    let Some(function) = module.get_function_by_id(callee.function) else {
        return Err(NotInlinable::Generic);
    };
    let scheme = &function.definition.ty_scheme;
    let substituted = match specializations {
        Some(specializations) => {
            specializations.substituted_body(callee, instantiation, scheme, body, env)
        }
        // The optimization report runs after the table is consumed, and makes one pass, so it has
        // nothing to memoize into and nothing to gain from it.
        None => monomorphize::substitute_body(body, scheme, instantiation, env),
    };
    substituted
        .map(Cow::Owned)
        .map_err(|refusal| match refusal {
            NotSubstituted::Limit(_) => NotInlinable::Generic,
            NotSubstituted::BeyondFrontEndLimits => NotInlinable::InstantiationBeyondLimits,
        })
}

/// Collects the parameters the executable body still reads in one linear scan.
///
/// A closed-evidence specialization deliberately keeps its original dictionary parameters until
/// whole-module dead-evidence cleanup. Once binding and devirtualization removed every read, their
/// types may still mention constraint-only effect variables without making the executable body
/// generic. Treat precisely those dead dictionary parameters as concrete for inlining; every
/// visible, return, or live evidence parameter retains the ordinary strict check above.
fn used_parameters(body: &Function) -> DenseBitSet {
    let mut used = DenseBitSet::with_capacity(body.parameters().len());
    for block in body.blocks() {
        let block = body.block(block);
        for parameter in block
            .operations()
            .iter()
            .chain(match &block.terminator().kind {
                TerminatorKind::Invoke { operation, .. } => Some(operation),
                _ => None,
            })
            .flat_map(|operation| &operation.operands)
            .filter_map(|operand| match operand {
                mir::Value::Parameter(parameter) => Some(parameter.as_index()),
                _ => None,
            })
        {
            used.insert(parameter);
        }
    }
    used
}

/// The blocks a source failure is already in flight in — everything reachable from an error edge.
///
/// A callee's body means something different there. Copied into a block that is already propagating,
/// the callee's own error edges would enter the caller one failure deeper than they were written
/// for: what the callee spells `propagate_error` would be reached after a second failure, where MIR
/// requires `failure_during_cleanup`. Rather than shift a body's failure states — a rewrite with no
/// measured demand behind it — a callee with error flow of its own is refused at such a site.
///
/// Normal and error flow never join (the verifier proves it), so plain reachability from the error
/// edges is exactly the set of blocks reached with a failure in flight.
fn cleanup_blocks(func: &Function) -> FxHashSet<BlockId> {
    let mut cleanup = FxHashSet::default();
    let mut worklist: Vec<BlockId> = func
        .blocks()
        .filter_map(|block| match &func.block(block).terminator().kind {
            TerminatorKind::Invoke { error, .. } => Some(*error),
            _ => None,
        })
        .collect();
    while let Some(block) = worklist.pop() {
        if !cleanup.insert(block) {
            continue;
        }
        worklist.extend(func.block(block).terminator().successors());
    }
    cleanup
}

/// Whether this callee can be copied into this call site, and what stops it if not.
///
/// Every check here reads the body's *shape*, never its types, which is why this runs before
/// [`concrete_body`] substitutes: a body refused for its shape should not pay for a substitution
/// first, and a scoped accessor must not be handed to one at all — substitution can demote an
/// infallible `project` while its `end_project` takes its fallibility from the projection and stays
/// an `invoke`, which the verifier rejects.
///
/// Recursion classification is checked separately through the source call graph. A conservative
/// guard on unresolved dispatch does not prevent inlining: the splice preserves that check.
/// Scoped accessors remain excluded: a `yield` suspends into a driver that resumes it, which the
/// caller's frame does not stand in for.
fn check_inlinable(
    body: &Function,
    has_error_successor: bool,
    in_cleanup: bool,
) -> Result<(), NotInlinable> {
    if body.blocks().next().is_none() {
        return Err(NotInlinable::UnsupportedShape);
    }
    for block in body.blocks() {
        let block = body.block(block);
        if matches!(block.terminator().kind, TerminatorKind::Yield { .. })
            || block.operations().iter().any(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::Project { .. } | OperationKind::EndProject
                )
            })
        {
            return Err(NotInlinable::UnsupportedShape);
        }
    }

    let error_flow = body.blocks().any(|block| {
        matches!(
            body.block(block).terminator().kind,
            TerminatorKind::Invoke { .. }
                | TerminatorKind::PropagateError
                | TerminatorKind::EffectViolation
                | TerminatorKind::FailureDuringCleanup
        )
    });
    if error_flow && in_cleanup {
        return Err(NotInlinable::InCleanupPath);
    }
    // A callee that propagates needs somewhere to propagate to. It always has one in practice — a
    // propagating callee is source-fallible, and so called through an `invoke` — but the rewrite
    // relies on it, so it is checked rather than assumed.
    let propagates = body.blocks().any(|block| {
        matches!(
            body.block(block).terminator().kind,
            TerminatorKind::PropagateError
        )
    });
    if propagates && !has_error_successor {
        return Err(NotInlinable::UnsupportedShape);
    }
    Ok(())
}

/// Replaces the call at `site` with `body`, rewired into the caller.
///
/// `body` was read from module `from`, whose table its inline chains index.
fn inline_at(
    edit: &mut FunctionEdit,
    body: &Function,
    from: ModuleId,
    site: Site,
    env: ModuleEnv<'_>,
) {
    // Take the call apart, and decide where the callee's exits lead.
    let (call, normal, error) = match site {
        Site::Operation { block, index } => {
            let caller = edit.block_mut(block);
            let mut tail = caller.operations.split_off(index.as_index());
            let call = tail.remove(0);
            let terminator = caller.terminator.clone();
            // What followed the call becomes the continuation the callee's `return`s jump to.
            let continuation = edit.add_block(terminator);
            edit.block_mut(continuation).operations = tail;
            (call, continuation, None)
        }
        Site::Terminator { block } => {
            let TerminatorKind::Invoke {
                operation,
                normal,
                error,
            } = &edit.block(block).terminator.kind
            else {
                unreachable!("an invoke site was planned on a block that no longer invokes")
            };
            (operation.clone(), *normal, Some(*error))
        }
    };

    let span = call.span;
    // A call defining its result register takes the value of the callee's only `return`
    // directly. Otherwise the callee's exits leave the result in a slot, which the continuation
    // reads; the slot precedes the inline marker so that the exits' restores keep it.
    let returns = body
        .blocks()
        .filter(|&block| {
            matches!(
                body.block(block).terminator().kind,
                TerminatorKind::Return { .. }
            )
        })
        .count();
    let result_slot = call
        .result_id()
        .and_then(|result| {
            if body.value_result().is_some() && returns == 1 {
                return None;
            }
            let OperationKind::Call { ty, .. } = &call.kind else {
                unreachable!("only a call defines a result register here");
            };
            let mut alloca = Operation::alloca(span, ty.ret());
            let slot = edit
                .assign_new_result(&mut alloca)
                .expect("an alloca defines its place");
            edit.block_mut(site.block()).operations.push(alloca);
            let mut load = Operation::load(span, slot.clone());
            load.assign_result_id(Some(result));
            edit.block_mut(normal).operations.insert(0, load);
            Some(slot)
        })
        // A NoValue call can reach a concrete body that keeps `@ret` because it takes hidden
        // evidence; that body's writes go to a private slot.
        .or_else(|| {
            if call.call_result_place().is_some()
                || !body
                    .parameters()
                    .iter()
                    .any(|p| p.kind == ParameterKind::Return)
            {
                return None;
            }
            let OperationKind::Call { ty, .. } = &call.kind else {
                unreachable!("only a call is inlined");
            };
            if ty.result_convention != CallResultConvention::NoValue {
                return None;
            }
            let mut alloca = Operation::alloca(span, ty.fn_ty.ret);
            let slot = edit
                .assign_new_result(&mut alloca)
                .expect("an alloca defines its place");
            edit.block_mut(site.block()).operations.push(alloca);
            Some(slot)
        });

    // The callee's `alloca`s land in the caller's frame; the bracket is what reclaims them where
    // the callee's own frame used to end.
    let marker_id = edit.new_value();
    let mut marker = Operation::stack_save(span);
    marker.assign_result_id(Some(marker_id));
    edit.block_mut(site.block()).operations.push(marker);

    let mut arguments = bind_arguments(edit, site.block(), &call, body, env);
    // Where a callee returning its result as a value leaves it: the call's result slot or its own
    // slot, or nowhere when the call's register takes it directly.
    let mut destination = None;
    match (
        call.call_result_place().is_some(),
        body.value_result().is_some(),
    ) {
        (true, true) => destination = arguments.pop(),
        (false, true) => destination = result_slot,
        (false, false) => arguments.extend(result_slot),
        (true, false) => {}
    }
    assert_eq!(
        arguments.len(),
        body.parameters().len(),
        "MIR function {} calls {} with {} arguments but it has {} parameters; operands: {:?}",
        edit.name(),
        body.name,
        arguments.len(),
        body.parameters().len(),
        call.operands,
    );
    // The copies keep their own sources, and gain this call as their outermost inline site.
    let module = env.current.module_id();
    let mut sites = env.inline_sites(module).borrow_mut();
    let source = (from != module).then(|| env.inline_sites(from).borrow());
    let mut copier = Copier {
        body,
        arguments,
        destination,
        returned: None,
        marker: mir::Value::Register(marker_id),
        normal,
        error,
        rebase: InlineRebase::inlined_at(span, &mut sites),
        source_sites: source.as_deref(),
        sites: &mut sites,
        blocks: FxHashMap::default(),
        registers: FxHashMap::default(),
        constants: FxHashMap::default(),
    };
    let entry = copier.copy_into(edit, env);
    edit.block_mut(site.block()).terminator = Terminator::goto(span, entry);
    if let (Some(result), Some(returned)) = (call.result_id(), copier.returned) {
        edit.visit_operands_mut(|operand| {
            if *operand == mir::Value::Register(result) {
                *operand = returned.clone();
            }
        });
    }
}

/// The call's arguments in the form the callee's parameters take. A place parameter given a value
/// gets the value stored into a fresh `alloca`; a value parameter given a place gets a `load` of
/// it. Both follow the inline marker, so the callee's exits reclaim the storage with its own.
///
/// Only a scalar `Let` argument can take either form, and it is a value exactly when the call-site
/// type says so (see [`accepts_value_argument`]), as the semantic verifier requires.
fn bind_arguments(
    edit: &mut FunctionEdit,
    block: BlockId,
    call: &Operation,
    body: &Function,
    env: ModuleEnv<'_>,
) -> Vec<mir::Value> {
    let mut arguments = call.operands[1..].to_vec();
    let OperationKind::Call { ty, metadata, .. } = &call.kind else {
        return arguments;
    };
    let visible_start =
        call.operands.len() - ty.fn_ty.args.len() - usize::from(call.kind.call_has_result_place());
    // Each operand to convert, whether it is a value, and the type of what it passes.
    let mut conversions = (0..ty.fn_ty.args.len())
        .filter_map(|offset| {
            let parameter = &body.parameters().as_slice()[visible_start + offset - 1];
            if !matches!(
                parameter.kind,
                ParameterKind::Value
                    | ParameterKind::Place(ArgConvention::Let | ArgConvention::Base)
            ) {
                return None;
            }
            let is_value = accepts_value_argument(ty, metadata.as_deref(), offset, &env);
            (is_value != parameter.is_value()).then_some((
                visible_start + offset,
                is_value,
                ty.fn_ty.args[offset].ty,
            ))
        })
        .collect::<Vec<_>>();
    // A capture follows the parameter of the callee it was passed to; substituting the callee
    // makes a `let` parameter a value once its type is a concrete scalar.
    let captures = call.call_captures();
    if captures != 0 {
        let roles = edit.value_roles();
        for index in visible_start - captures..visible_start {
            let parameter = &body.parameters().as_slice()[index - 1];
            let is_value = roles
                .get(&call.operands[index], edit.constants())
                .is_some_and(|role| role.is_materialized());
            if is_value != parameter.is_value() {
                conversions.push((index, is_value, parameter.ty));
            }
        }
    }
    for (index, is_value, ty) in conversions {
        let operand = call.operands[index].clone();
        let result = edit.new_value();
        let operations = &mut edit.block_mut(block).operations;
        if is_value {
            let mut alloca = Operation::alloca(call.span, ty);
            alloca.assign_result_id(Some(result));
            operations.push(alloca);
            operations.push(Operation::store(
                call.span,
                operand,
                mir::Value::Register(result),
            ));
        } else {
            let mut load = Operation::load(call.span, operand);
            load.assign_result_id(Some(result));
            operations.push(load);
        }
        arguments[index - 1] = mir::Value::Register(result);
    }
    arguments
}

/// Splice compiler-generated cleanup at an ordinary call site. Unlike optional inlining, this
/// expansion preserves the caller's partial-place identities for drop elaboration.
pub(crate) fn expand_cleanup(
    edit: &mut FunctionEdit,
    body: &Function,
    from: ModuleId,
    block: BlockId,
    index: usize,
    env: ModuleEnv<'_>,
) {
    assert!(body.blocks().all(|block| !matches!(
        body.block(block).terminator().kind,
        TerminatorKind::Invoke { .. }
            | TerminatorKind::PropagateError
            | TerminatorKind::EffectViolation
            | TerminatorKind::FailureDuringCleanup
            | TerminatorKind::Yield { .. }
    )));
    inline_at(
        edit,
        body,
        from,
        Site::Operation {
            block,
            index: OperationIndex::from_index(index),
        },
        env,
    );
}

/// The script destructor `source` instantiated for the dropped type `ty`, for [`expand_cleanup`].
///
/// `None` when `source` is not a semantic destructor template: its receiver does not match `ty`,
/// it already holds physical drops, or it has control flow cleanup cannot splice.
pub(crate) fn cleanup_template(
    source: &Function,
    ty: Type,
    env: ModuleEnv<'_>,
) -> Option<Function> {
    if source.blocks().any(|block| {
        let block = source.block(block);
        matches!(
            block.terminator().kind,
            TerminatorKind::Invoke { .. }
                | TerminatorKind::PropagateError
                | TerminatorKind::EffectViolation
                | TerminatorKind::FailureDuringCleanup
                | TerminatorKind::Yield { .. }
        ) || block
            .operations()
            .iter()
            .any(|op| matches!(op.kind, OperationKind::DropInitialized { .. }))
    }) {
        return None;
    }
    let receiver = source
        .parameters()
        .iter()
        .find(|p| matches!(p.kind, ParameterKind::Place(_) | ParameterKind::Value))?;
    // A named type's effect arguments are quantifiers of its `Value` impl too.
    let mut substitution = FxHashMap::default();
    let mut effects = FxHashMap::default();
    if !bind_call_type_instantiation(
        receiver.ty,
        ty,
        &mut substitution,
        &mut FxHashMap::default(),
        &mut FxHashSet::default(),
    ) || !monomorphize::bind_effect_variables(
        receiver.ty,
        ty,
        &mut effects,
        &mut FxHashSet::default(),
    ) {
        return None;
    }
    let mut template = FunctionEdit::new(source.clone());
    monomorphize::map_types(
        &mut template,
        &mut SimpleInstantiationMapper::new(&(substitution, effects)),
        env,
    )
    .ok()?;
    monomorphize::store_value_parameters(&mut template, source);
    monomorphize::drop_redundant_layout_witnesses(&mut template, env);
    Some(template.finish_unverified())
}

/// The state of one splice: what the callee's identities become in the caller.
struct Copier<'a> {
    body: &'a Function,
    /// The inline chains of `body`, unless they are in `sites` already.
    source_sites: Option<&'a InlineSites>,
    /// The caller's inline chains.
    sites: &'a mut InlineSites,
    rebase: InlineRebase,
    /// The call's operands, which are the callee's parameters in signature order.
    arguments: Vec<mir::Value>,
    /// Where a `return` of a value stores it, if anywhere.
    destination: Option<mir::Value>,
    /// The value a `return` returned, when it is stored nowhere.
    returned: Option<mir::Value>,
    /// The stack marker every rewired exit restores to.
    marker: mir::Value,
    /// Where a `return` continues.
    normal: BlockId,
    /// Where a `propagate_error` continues, when the site has an error successor.
    error: Option<BlockId>,
    blocks: FxHashMap<BlockId, BlockId>,
    registers: FxHashMap<ValueId, ValueId>,
    constants: FxHashMap<usize, mir::Value>,
}

impl Copier<'_> {
    fn span(&mut self, span: DebugLocation) -> DebugLocation {
        self.rebase.span(span, self.source_sites, self.sites)
    }

    /// Copies the whole body into `edit`, returning the caller's block that is its entry.
    fn copy_into(&mut self, edit: &mut FunctionEdit, env: ModuleEnv<'_>) -> BlockId {
        // Blocks and result identities are allocated up front: an operand may name a value defined
        // in a block that dominates its use without preceding it in block order, and a terminator
        // may target a block that has not been copied yet.
        for source in self.body.blocks() {
            let placeholder = Terminator::ret(self.body.block(source).terminator().span);
            let copy = edit.add_block(placeholder);
            self.blocks.insert(source, copy);
            let block = self.body.block(source);
            let invoked = match &block.terminator().kind {
                TerminatorKind::Invoke { operation, .. } => Some(operation),
                _ => None,
            };
            for operation in block.operations().iter().chain(invoked) {
                if let Some(result) = operation.result_id() {
                    let fresh = edit.new_value();
                    self.registers.insert(result, fresh);
                }
            }
        }

        // Built aside and installed afterwards, because copying an operation needs the editor
        // mutably — a constant of the callee's pool is interned into the caller's as it is met.
        let mut built = Vec::with_capacity(self.blocks.len());
        for source in self.body.blocks() {
            let block = self.body.block(source);
            let mut operations = Vec::with_capacity(block.operations().len() + 1);
            for operation in block.operations() {
                let copy = self.operation(edit, operation, &env);
                operations.push(copy);
            }
            let terminator = self.terminator(edit, block.terminator(), &mut operations, &env);
            built.push((self.blocks[&source], operations, terminator));
        }
        for (id, operations, terminator) in built {
            let block = edit.block_mut(id);
            block.operations = operations;
            block.terminator = terminator;
        }

        self.blocks[&self.body.entry()]
    }

    fn operand(
        &mut self,
        edit: &mut FunctionEdit,
        operand: &mir::Value,
        env: &ModuleEnv<'_>,
    ) -> mir::Value {
        match operand {
            mir::Value::Parameter(id) => self.arguments[id.as_index()].clone(),
            mir::Value::Register(id) => mir::Value::Register(self.registers[id]),
            mir::Value::Constant(id) => {
                if let Some(known) = self.constants.get(&id.as_index()) {
                    return known.clone();
                }
                let constant = self.body.constant(*id);
                let copy = mir::Value::Constant(edit.add_constant(
                    constant.ty,
                    constant.representation.clone(),
                    env,
                ));
                self.constants.insert(id.as_index(), copy.clone());
                copy
            }
            other => other.clone(),
        }
    }

    fn operation(
        &mut self,
        edit: &mut FunctionEdit,
        operation: &Operation,
        env: &ModuleEnv<'_>,
    ) -> Operation {
        let operands = operation
            .operands
            .iter()
            .map(|operand| self.operand(edit, operand, env))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let span = self.span(operation.span);
        let mut copy = Operation::from_parts(span, operands, operation.kind.clone());
        if let Some(result) = operation.result_id() {
            copy.assign_result_id(Some(self.registers[&result]));
        }
        copy
    }

    /// Copies a terminator, appending to `operations` whatever the rewired exit needs first.
    fn terminator(
        &mut self,
        edit: &mut FunctionEdit,
        terminator: &Terminator,
        operations: &mut Vec<Operation>,
        env: &ModuleEnv<'_>,
    ) -> Terminator {
        let span = self.span(terminator.span);
        match &terminator.kind {
            TerminatorKind::Goto { target } => Terminator::goto(span, self.blocks[target]),
            TerminatorKind::CondBr {
                condition,
                then_target,
                else_target,
            } => {
                let condition = self.operand(edit, condition, env);
                Terminator::cond_br(
                    span,
                    condition,
                    self.blocks[then_target],
                    self.blocks[else_target],
                )
            }
            TerminatorKind::SwitchVariant {
                tag,
                cases,
                default,
            } => Terminator::switch_variant(
                span,
                self.operand(edit, tag, env),
                cases
                    .iter()
                    .map(|(case, target)| (*case, self.blocks[target]))
                    .collect(),
                self.blocks[default],
            ),
            TerminatorKind::Invoke {
                operation,
                normal,
                error,
            } => {
                let operation = self.operation(edit, operation, env);
                Terminator::invoke(span, operation, self.blocks[normal], self.blocks[error])
            }
            // Both exits leave the callee's storage behind in the caller's frame, so both restore
            // before continuing where the call site did.
            TerminatorKind::Return { value } => {
                if let Some(value) = value {
                    let value = self.operand(edit, value, env);
                    match &self.destination {
                        Some(destination) => {
                            operations.push(Operation::store(span, value, destination.clone()))
                        }
                        None => self.returned = Some(value),
                    }
                }
                operations.push(Operation::stack_restore(span, self.marker.clone()));
                Terminator::goto(span, self.normal)
            }
            TerminatorKind::PropagateError => {
                operations.push(Operation::stack_restore(span, self.marker.clone()));
                let error = self
                    .error
                    .expect("a callee that propagates is inlined only at a site that can");
                Terminator::goto(span, error)
            }
            // Poisoning hands the frame to runtime reclamation, so there is nothing to restore.
            TerminatorKind::FailureDuringCleanup => Terminator::failure_during_cleanup(span),
            TerminatorKind::EffectViolation => Terminator::effect_violation(span),
            TerminatorKind::InvariantFailure { message } => {
                Terminator::invariant_failure(span, *message)
            }
            TerminatorKind::Yield { .. } => {
                unreachable!("a callee containing a yield is not inlined")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use crate::{CompilerSession, ExecutionTarget, Location, MirOptimization, module::Path};

    /// For each rendered range of `src`'s optimized MIR, its source links as `(inline depth, text)`.
    fn optimized_links(src: &str) -> Vec<Vec<(u32, String)>> {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        let module = session
            .compile_for(
                ExecutionTarget::Mir,
                src,
                "inline",
                Path::single_str("inline"),
            )
            .unwrap()
            .module_id;
        let text = session.emit_mir_module_with_source_map(module);
        let source = |span: Location| {
            session
                .source_table()
                .get_source_text(span.source_id())
                .unwrap()[span.start_usize()..span.end_usize()]
                .to_owned()
        };
        let mut ranges = BTreeMap::<_, Vec<_>>::new();
        for link in text.source_map {
            ranges
                .entry((link.from, link.to))
                .or_default()
                .push((link.inline_depth, source(link.span)));
        }
        ranges
            .into_values()
            .map(|mut links| {
                links.sort();
                links
            })
            .collect()
    }

    #[test]
    fn inlined_code_links_to_every_call_site_it_was_inlined_through() {
        let links = optimized_links(
            "fn inner(x: int) -> int { x * 7 }\n\
             fn middle(x: int) -> int { inner(x) + 1 }\n\
             fn outer(x: int) -> int { middle(x) }",
        );
        let own = |text: &str| links.contains(&vec![(0, text.to_owned())]);
        let chain = |chain: &[&str]| {
            let chain: Vec<_> = (0..)
                .zip(chain.iter().map(|text| text.to_string()))
                .collect();
            links.contains(&chain)
        };
        // In `inner` itself, and once inlined into `middle` and then into `outer`.
        assert!(own("x * 7"), "{links:#?}");
        assert!(chain(&["x * 7", "inner(x)"]), "{links:#?}");
        assert!(chain(&["x * 7", "inner(x)", "middle(x)"]), "{links:#?}");
        assert!(chain(&["inner(x) + 1", "middle(x)"]), "{links:#?}");
    }

    #[test]
    fn std_code_inlined_within_std_keeps_its_chain_in_the_caller() {
        // Indexing inlines std helpers that std itself built by inlining other helpers: their call
        // sites come from std's inline table, and the user's from this module's.
        let links = optimized_links("fn f(a: [int]) -> int { a[0] }");
        assert!(
            links.iter().any(|links| links.len() >= 3
                && links
                    .iter()
                    .map(|(depth, _)| *depth)
                    .eq(0..links.len() as u32)
                && links.last().is_some_and(|(_, text)| text == "a[0]")),
            "{links:#?}"
        );
    }

    fn optimized(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.emit_mir("inline", src)
    }

    /// Named subscript access is still experimental, so a subscript test has to ask for it.
    fn optimized_experimental(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        session.set_allow_experimental(true);
        session.emit_mir("inline", src)
    }

    fn body_of<'a>(module: &'a str, name: &str) -> &'a str {
        module
            .split(&format!("fn {name}"))
            .nth(1)
            .unwrap_or_else(|| panic!("module has no `{name}`:\n{module}"))
    }

    #[test]
    fn inlining_invariant_failure_discards_the_normal_continuation() {
        use super::*;
        use crate::{
            mir::{ParameterKind, builder::FunctionBuilder},
            module::LocalFunctionId,
            std::STD_MODULE_ID,
            types::{
                effects::no_effects,
                r#type::{CallImplType, FnType},
            },
        };
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut callee = FunctionBuilder::new("fatal".into(), Default::default());
        callee.add_parameter(Type::unit(), ParameterKind::Return);
        let block = callee.add_block();
        callee.set_terminator(
            block,
            Terminator::invariant_failure(span, "broken invariant".into()),
        );
        let callee = callee.finish(env);

        let mut caller = FunctionBuilder::new("caller".into(), Default::default());
        let result = caller.add_parameter(Type::unit(), ParameterKind::Return);
        let block = caller.add_block();
        caller.append_operation(
            block,
            Operation::call(
                span,
                mir::Value::Function(FunctionId::new(
                    STD_MODULE_ID,
                    LocalFunctionId::from_index(0),
                )),
                [mir::Value::Parameter(result)],
                CallImplType::value(FnType::new_by_val([], Type::unit(), no_effects())),
            ),
        );
        caller.set_terminator(block, Terminator::ret(span));
        let mut edit = FunctionEdit::new(caller.finish_unverified());
        inline_at(
            &mut edit,
            &callee,
            STD_MODULE_ID,
            Site::Operation {
                block,
                index: OperationIndex::from_index(0),
            },
            env,
        );
        edit.remove_unreachable_blocks();
        let body = edit.finish(env);
        assert!(body.blocks().any(|block| matches!(body.block(block).terminator().kind,
            TerminatorKind::InvariantFailure { message } if message.as_str() == "broken invariant"
        )));
        assert!(body.blocks().all(|block| !matches!(
            body.block(block).terminator().kind,
            TerminatorKind::Return { .. }
        )));
    }

    /// What inlining is for: the callee's body arrives with the caller's operands substituted in,
    /// so its argument becomes known and folding finishes the job.
    #[test]
    fn inlining_a_callee_makes_its_argument_known() {
        let module = optimized(
            "fn double(x: int) -> int { x + x }\nfn main() -> int { let n = 21; double(n) }",
        );
        let main = body_of(&module, "main");
        assert!(
            !main.contains("call "),
            "the call must be inlined and then folded away:\n{main}"
        );
        assert!(
            main.contains("= 42"),
            "the result must be constant:\n{main}"
        );
    }

    #[test]
    fn inline_never_keeps_the_call() {
        let module = optimized(
            "#[inline(never)]\n\
             fn add_one(x: int) -> int { x + 1 }\n\
             fn use_it(x: int) -> int { add_one(x) }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            caller.contains("call inline::add_one"),
            "#[inline(never)] must keep the direct call:\n{caller}"
        );
    }

    /// A generic callee *is* inlined when the call site says what it was instantiated at: the
    /// inliner substitutes the types itself rather than waiting for a specialization, which for a
    /// callee about to be spliced into one site would be a body created only to be erased.
    ///
    /// A generic accessor that carries no dictionary is the case that matters: `worth_specializing`
    /// returns early on an empty evidence list, so nothing else would ever make the callee
    /// concrete, and without this the access would stay a call forever. `at` below is exactly that
    /// shape — it projects a field and needs no `Value` witness to do it.
    #[test]
    fn a_generic_callee_is_inlined_at_a_concrete_call_site() {
        let module = optimized_experimental(
            "subscript at<A>(v: &mut (A, A), i: int) -> A { ref mut { return v.0 } }\n\
             fn use_it(p: &mut (int, int)) { p->[at](0) = 5 }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            !caller.contains("call inline::at"),
            "a generic accessor at a concrete call site must be inlined:\n{caller}"
        );
    }

    /// A generic callee is not inlined when nothing says what to substitute: the caller is generic
    /// too, so the call records a variable instantiation rather than a concrete one.
    #[test]
    fn a_generic_callee_is_not_inlined() {
        let module = optimized("fn identity(x) { x }\nfn use_it(n) { identity(n) }");
        let caller = body_of(&module, "use_it");
        assert!(
            caller.contains("call inline::identity"),
            "a generic callee must be left alone:\n{caller}"
        );
    }

    /// A callee with a branch needs its blocks copied and its several `return`s rewired to a
    /// continuation. With the argument unknown the branch survives folding, so what is left is the
    /// inlined control flow itself.
    #[test]
    fn a_branching_callee_is_inlined() {
        let module = optimized(
            "fn clamp(x: int) -> int { if x > 10 { 10 } else { x } }\n\
             fn use_it(n: int) -> int { clamp(n) + 1 }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            !caller.contains("call inline::clamp"),
            "the branching callee must be inlined:\n{caller}"
        );
        assert!(
            caller.contains("condbr"),
            "its branch must arrive in the caller:\n{caller}"
        );
    }

    /// A source-fallible callee is called through an `invoke`, and its `propagate_error` becomes a
    /// jump to that invoke's error successor.
    #[test]
    fn a_fallible_callee_is_inlined_at_its_invoke() {
        let module = optimized(
            "fn divide(x: int) -> int { idiv(2, x) }\nfn use_it(n: int) -> int { divide(n) }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            !caller.contains("call inline::divide"),
            "the fallible callee must be inlined:\n{caller}"
        );
        assert!(
            caller.contains("invoke"),
            "the callee's own fallible call keeps its invoke:\n{caller}"
        );
    }

    /// A loop is a callee like any other once blocks are copied: its back edge is a block target,
    /// remapped like the rest.
    #[test]
    fn a_looping_callee_is_inlined() {
        let module = optimized(
            "fn count_to(n: int) -> int { let mut sum = 0; for i in 0..n { sum = sum + i }; sum }\n\
             fn use_it(n: int) -> int { count_to(n) }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            !caller.contains("call inline::count_to"),
            "the looping callee must be inlined:\n{caller}"
        );
    }

    /// An addressor subscript is an ordinary function that returns a pointer: its `@ret` is `**T`
    /// rather than `*T`, which the positional parameter substitution never inspects, and it exits
    /// through a plain `return`. Nothing about the splice depends on the difference.
    #[test]
    fn an_addressor_accessor_is_inlined() {
        let module = optimized_experimental(
            "struct Pair { a: int, b: int }\n\
             subscript first(p: &mut Pair, i: int) -> int { ref mut { return p.a } }\n\
             fn use_it(q: &mut Pair) { q->[first](0) = 5 }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            !caller.contains("call inline::first"),
            "an addressor accessor must be inlined:\n{caller}"
        );
    }

    /// A scoped accessor is not: it suspends into a driver that resumes it, and the caller's frame
    /// does not stand in for that. The refusal is what separates it from the addressor above.
    #[test]
    fn a_scoped_accessor_is_not_inlined() {
        let module = optimized_experimental(
            "subscript cell(slot: &mut int) -> int \
             { ref mut { let mut local = slot; yield local; slot = local } }\n\
             fn use_it(s: &mut int) { s->[cell] = 5 }",
        );
        let caller = body_of(&module, "use_it");
        assert!(
            caller.contains("inline::cell"),
            "a scoped accessor must be left alone:\n{caller}"
        );
    }
}
