// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Decide how each operand is held once its mode and the members it calls are known.
//! The scope of a frame and the lifetime of the values used by the member are distinct.
//! In particular a quiet member may leave a frame open without retaining its arguments.

use std::mem;

use ustr::ustr;

use super::{
    LoopId, NodeArena, NodeId, NodeKind, PendingLocalDrop,
    borrow_checker::{BorrowContext, Path, call_arguments, do_paths_overlap, written_paths},
};
use crate::{
    FxHashMap, FxHashSet, Modules,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    module::{DeferredLocalStorage, LocalDeclId, LocalDecls, LocalStorage, PlaceHolding},
    types::{
        mutability::MutType,
        r#type::{CallResultConvention, Type},
    },
};

/// A member with an observable slide can still read its inputs after yielding.
/// A field without a concrete member is quiet only for a read.
fn retains_inputs(kind: &NodeKind) -> bool {
    let convention = match kind {
        NodeKind::StaticApply(app) => app.ty.result_convention,
        NodeKind::SubscriptApply(app) => app.ty.result_convention,
        _ => return false,
    };
    matches!(convention, CallResultConvention::Subscript(member) if !member.slide_is_quiet())
}

/// The inputs a call can use through its writes and, for a suspended
/// member, again during writeback.
fn input_bindings<'a>(
    arena: &'a NodeArena,
    kind: &'a NodeKind,
) -> impl Iterator<Item = LocalDeclId> + 'a {
    let receiver = match kind {
        NodeKind::SubscriptApply(app) => Some(app.subscript),
        NodeKind::FunctionApply(app) => Some(app.function),
        NodeKind::FieldAccess(field) => Some(field.value),
        _ => None,
    };
    call_arguments(kind)
        .unwrap_or_default()
        .iter()
        .map(|arg| arg.value)
        .chain(receiver)
        .filter_map(|input| match &arena[input].kind {
            NodeKind::LoadLocal(load) => Some(load.id),
            _ => None,
        })
}

pub(crate) fn settle_place_bindings(
    arena: &NodeArena,
    root: NodeId,
    locals: &mut LocalDecls,
    modules: &Modules,
    copied: &mut Vec<(LocalDeclId, NodeId)>,
) -> Result<(), InternalCompilationError> {
    let mut walk = PlaceBindings {
        arena,
        locals,
        modules,
        aliases: FxHashMap::default(),
        reads: Vec::new(),
        retained: Vec::new(),
        bindings: Vec::new(),
        forced: FxHashSet::default(),
        snapshots: FxHashSet::default(),
        yields: FxHashSet::default(),
        accessed: FxHashSet::default(),
        flow: Flow {
            reachable: true,
            ..Flow::default()
        },
        loops: FxHashMap::default(),
        loop_heads: FxHashMap::default(),
    };
    walk.visit(root, false)?;
    walk.settle(copied);
    Ok(())
}

/// A write matters only along a path that reaches another use of the binding.
/// A back edge carries the same facts as any other incoming edge.
#[derive(Clone, Default)]
struct Flow {
    reachable: bool,
    written: FxHashSet<LocalDeclId>,
}

impl Flow {
    fn join(&mut self, other: &Self) {
        if other.reachable {
            self.reachable = true;
            self.written.extend(&other.written);
        }
    }
}

#[derive(Default)]
struct LoopEdges {
    back: Flow,
    exit: Flow,
}

/// What remains open when the tip of an operand is reached.
#[derive(Default, Clone, Copy)]
struct Open {
    observable: bool,
}

struct PlaceBindings<'a> {
    arena: &'a NodeArena,
    locals: &'a mut LocalDecls,
    modules: &'a Modules,
    aliases: FxHashMap<LocalDeclId, NodeId>,
    // Bindings in scope, and the subset still read by suspended writeback.
    reads: Vec<LocalDeclId>,
    retained: Vec<LocalDeclId>,
    // Observation order, including operands nested inside initializers.
    bindings: Vec<LocalDeclId>,
    forced: FxHashSet<LocalDeclId>,
    snapshots: FxHashSet<LocalDeclId>,
    // Immutable bindings that the member yields, and what the accessors it opens yield to it.
    yields: FxHashSet<LocalDeclId>,
    accessed: FxHashSet<LocalDeclId>,
    flow: Flow,
    loops: FxHashMap<LoopId, LoopEdges>,
    loop_heads: FxHashMap<LoopId, FxHashSet<LocalDeclId>>,
}

impl PlaceBindings<'_> {
    /// A normal expression finishes its scopes here. A chain passes its open scopes
    /// to the binding of its tip. Only the tail of a block can do so.
    fn visit(&mut self, node: NodeId, chain: bool) -> Result<Open, InternalCompilationError> {
        let start = self.reads.len();
        let retained = self.retained.len();
        let arena = self.arena;
        let mut open = Open::default();
        match &arena[node].kind {
            NodeKind::WithYielded(with) => {
                let call = super::result_tail(arena, with.accessor);
                let observable = match &arena[call].kind {
                    NodeKind::FieldAccess(_) => {
                        self.locals[with.binding].mut_ty != MutType::constant()
                    }
                    kind => retains_inputs(kind),
                };
                self.visit(with.accessor, false)?;
                if observable {
                    self.retained
                        .extend(input_bindings(arena, &arena[call].kind));
                }
                self.consume(node);
                self.alias(with.binding, with.accessor);
                self.accessed.insert(with.binding);
                open = self.visit(with.body, chain)?;
                open.observable |= observable;
            }
            NodeKind::WithPlace(with) => {
                self.visit(with.place, false)?;
                self.consume(node);
                self.alias(with.binding, with.place);
                open = self.visit(with.body, chain)?;
            }
            NodeKind::WithChain(with) => {
                let binding = with.binding;
                let place = with.place(arena);
                let held = self.visit(with.chain, true)?;
                let mode = self.locals[binding].mut_ty;
                if mode.is_variable() {
                    return Err(internal_compilation_error!(Unsupported {
                        span: arena[place].span,
                        reason: "unresolved operand mode after type inference".into(),
                    }));
                }
                self.alias(binding, place);
                if mode == MutType::constant() {
                    // A value is observed at its tip. An observable release must
                    // happen now, before the next operand. Quiet frames may stay.
                    self.reads.truncate(start);
                    self.retained.truncate(retained);
                    self.observe(binding, held);
                }
                open = self.visit(with.body, chain)?;
                if mode.is_mutable() {
                    open.observable |= held.observable;
                }
            }
            NodeKind::StoreLocal(store)
                if matches!(
                    self.locals[store.id].storage,
                    LocalStorage::Deferred(DeferredLocalStorage::Place)
                ) =>
            {
                let held = self.visit(store.value, true)?;
                self.reads.truncate(start);
                self.retained.truncate(retained);
                self.alias(store.id, super::result_tail(arena, store.value));
                self.observe(store.id, held);
                // Unlike an operand, a let remains available to later statements.
                return Ok(open);
            }
            NodeKind::Block(block) => {
                if let Some((tail, prefix)) = block.body.split_last() {
                    for &child in prefix {
                        self.visit(child, false)?;
                    }
                    open = self.visit(*tail, chain)?;
                }
            }
            NodeKind::Case(case) => {
                self.visit(case.value, false)?;
                let incoming = self.flow.clone();
                let mut outgoing = Flow::default();
                for arm in case
                    .alternatives
                    .iter()
                    .map(|(_, arm)| *arm)
                    .chain([case.default])
                {
                    self.flow = incoming.clone();
                    self.visit(arm, false)?;
                    outgoing.join(&self.flow);
                }
                self.flow = outgoing;
            }
            NodeKind::Loop(repeat) => {
                // Outer passes can only add writes. Reuse the inner loop's
                // fixed point instead of rediscovering it on every pass.
                let mut head = self.flow.clone();
                if let Some(known) = self.loop_heads.get(&repeat.label) {
                    head.written.extend(known);
                }
                loop {
                    self.loops.insert(repeat.label, LoopEdges::default());
                    self.flow = head.clone();
                    self.visit(repeat.body, false)?;
                    let edges = self.loops.remove(&repeat.label).unwrap();
                    // Only bindings already live on entry survive a back edge.
                    let before = head.written.len();
                    head.written.extend(self.reads.iter().copied().filter(|id| {
                        edges.back.written.contains(id) || self.flow.written.contains(id)
                    }));
                    if head.written.len() == before {
                        self.loop_heads.insert(repeat.label, head.written);
                        self.flow = edges.exit;
                        break;
                    }
                }
            }
            NodeKind::Break(exit) => {
                self.visit(exit.value, false)?;
                self.loops
                    .get_mut(&exit.label)
                    .unwrap()
                    .exit
                    .join(&self.flow);
                self.flow = Flow::default();
            }
            NodeKind::Continue(next) => {
                self.loops
                    .get_mut(&next.label)
                    .unwrap()
                    .back
                    .join(&self.flow);
                self.flow = Flow::default();
            }
            NodeKind::Yield(value) => {
                self.visit(*value, false)?;
                let no_aliases = FxHashMap::default();
                self.yields.extend(self.root(*value, &no_aliases));
                // A yield resumes after the caller has used its place.
                self.consume(node);
            }
            kind => {
                for child in kind.child_node_ids() {
                    self.visit(child, false)?;
                }
                self.consume(node);
                if arena[node].ty == Type::never() {
                    self.flow = Flow::default();
                }
            }
        }
        if !chain {
            self.reads.truncate(start);
            self.retained.truncate(retained);
        }
        Ok(open)
    }

    fn alias(&mut self, binding: LocalDeclId, source: NodeId) {
        if self.aliases.insert(binding, source).is_none() {
            self.bindings.push(binding);
        }
    }

    fn observe(&mut self, binding: LocalDeclId, held: Open) {
        self.flow.written.remove(&binding);
        if held.observable {
            self.forced.insert(binding);
        } else {
            self.reads.push(binding);
        }
    }

    fn root(&self, place: NodeId, aliases: &FxHashMap<LocalDeclId, NodeId>) -> Option<LocalDeclId> {
        let context = BorrowContext::new(self.modules, aliases);
        Path::try_from_node(self.arena, place, &context)?.root()
    }

    fn read(&mut self, binding: LocalDeclId) {
        if self.flow.written.contains(&binding) {
            self.snapshots.insert(binding);
        }
    }

    fn consume(&mut self, node: NodeId) {
        if !self.flow.reachable || self.reads.is_empty() {
            return;
        }
        let arena = self.arena;
        let kind = &arena[node].kind;
        match kind {
            NodeKind::LoadLocal(load) => return self.read(load.id),
            NodeKind::TakeLocalValue(take) => self.read(take.id),
            _ => {}
        }
        let context = BorrowContext::new(self.modules, &self.aliases);
        let writes = written_paths(arena, node, &context);
        if !writes.is_empty() {
            for &binding in &self.reads {
                if !self.flow.written.contains(&binding)
                    && let Some(path) = Path::try_from_node(arena, self.aliases[&binding], &context)
                    && writes
                        .iter()
                        .any(|written| do_paths_overlap(written, &path))
                {
                    self.flow.written.insert(binding);
                }
            }
            // A suspended writeback reads even on a transfer out of its scope.
            for &binding in &self.retained {
                if self.flow.written.contains(&binding) {
                    self.snapshots.insert(binding);
                }
            }
        }
        // A call reads its inputs through its own writes. A quiet yield or
        // return ends those reads. The result has its own provenance.
        for input in input_bindings(arena, kind) {
            self.read(input);
        }
    }

    /// A snapshot starts a new immutable root. A later binding of part of
    /// that root no longer needs a copy for a write to the original storage.
    ///
    /// A member that serves reads yields a value, so an immutable binding can be yielded
    /// whatever it names. It holds a copy unless it names storage of the member: a caller
    /// protects only the first argument while it uses the yielded place, and the frame of
    /// an accessor that the member opens may own what the accessor yields.
    fn settle(mut self, copied: &mut Vec<(LocalDeclId, NodeId)>) {
        let mut in_member = FxHashMap::default();
        if !self.yields.is_empty() {
            in_member.extend(self.aliases.iter().filter_map(|(&binding, &source)| {
                (!self.accessed.contains(&binding)).then_some((binding, source))
            }));
        }
        for binding in mem::take(&mut self.bindings) {
            let source = self.aliases[&binding];
            let snapshot = self.forced.contains(&binding)
                || (self.snapshots.contains(&binding)
                    && !self
                        .root(source, &self.aliases)
                        .is_some_and(|root| self.locals[root].holding == PlaceHolding::Copied))
                || (self.yields.contains(&binding)
                    && !self
                        .root(source, &in_member)
                        .is_some_and(|root| self.locals[root].may_own_storage()));
            let local = &mut self.locals[binding];
            if snapshot {
                self.aliases.remove(&binding);
                in_member.remove(&binding);
                if !matches!(local.storage, LocalStorage::Deferred(_)) {
                    local.name.0 = ustr("$snapshot");
                }
                local.holding = PlaceHolding::Copied;
                local.set_owned_storage(PendingLocalDrop::Unknown);
                copied.push((binding, source));
            } else {
                local.holding = PlaceHolding::InPlace;
                local.set_non_owning_storage();
            }
        }
    }
}
