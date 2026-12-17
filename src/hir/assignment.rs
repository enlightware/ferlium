// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Expand source assignments after inference resolves accessor argument passing.
//! Captures precede the RHS; destination access scopes contain only the final update.

use ustr::ustr;

use super::{self as hir, Node, NodeArena, NodeId, NodeKind, PendingAssignment};
#[cfg(debug_assertions)]
use crate::FxHashSet;
use crate::{
    Location,
    containers::{SVec2, b},
    hir::function::ArgConvention,
    module::{LocalDecl, LocalDeclId, LocalDecls, PendingLocalClone, PendingLocalDrop},
    types::{
        effects::no_effects,
        mutability::MutType,
        r#type::{FnArgType, Type},
    },
};

/// The bindings that an assignment's `destination` opens around the place that it writes,
/// outermost first, each with the node that it stands for, and that place.
///
/// This is how lowering reads a destination: `AssignmentLowering::prepare` keeps the setup of a
/// block before the assignment and goes on with its tail, an argument whose mode is not known yet
/// binds what its chain gives, and `AssignmentLowering::open` puts the update inside the scopes
/// that remain. A walk that must agree with lowering on what the update writes, without lowering
/// first, binds these in the same order.
pub(crate) fn destination_scopes(
    arena: &NodeArena,
    destination: NodeId,
) -> (Vec<(LocalDeclId, NodeId)>, NodeId) {
    let mut scopes = Vec::new();
    let mut node = destination;
    loop {
        match &arena[node].kind {
            NodeKind::WithPlace(with) => scopes.push((with.binding, with.place)),
            NodeKind::WithYielded(with) => scopes.push((with.binding, with.accessor)),
            NodeKind::PendingArgument(argument) => {
                for opener in argument.openers(arena) {
                    match &arena[opener].kind {
                        NodeKind::WithPlace(with) => scopes.push((with.binding, with.place)),
                        NodeKind::WithYielded(with) => scopes.push((with.binding, with.accessor)),
                        _ => unreachable!("an opener binds a place"),
                    }
                }
                scopes.push((argument.binding, argument.place));
            }
            _ => {}
        }
        match hir::tail_child(arena, node) {
            Some(tail) => node = tail,
            None => return (scopes, node),
        }
    }
}

/// Recursively expand pending assignments into ordinary HIR after argument passing is resolved.
/// One is expanded before those within it, so that it reads its destination as `captured_inputs`
/// does.
pub(crate) fn lower_pending_assignments(
    arena: &mut NodeArena,
    root: NodeId,
    locals: &mut LocalDecls,
) {
    // Expanding one may leave another in its place.
    while let NodeKind::PendingAssignment(plan) = &arena[root].kind {
        let plan = plan.clone();
        lower_pending_assignment(arena, root, *plan, locals);
    }
    for child in arena[root].kind.child_node_ids() {
        lower_pending_assignments(arena, child, locals);
    }
}

/// Expands `plan`, the pending assignment at `root`, in place.
fn lower_pending_assignment(
    arena: &mut NodeArena,
    root: NodeId,
    plan: PendingAssignment,
    locals: &mut LocalDecls,
) {
    #[cfg(debug_assertions)]
    let expected_captures = captured_inputs(arena, &plan, &mut |ty| ty, locals)
        .into_iter()
        .filter(|id| capture_needs_storage(&arena[*id], arena[*id].ty, |id| locals[id].mut_ty))
        .collect();
    let mut lowering = AssignmentLowering {
        arena,
        locals,
        prefix: Vec::new(),
        cleanup: Vec::new(),
        #[cfg(debug_assertions)]
        expected_captures,
    };
    let tail = match plan {
        PendingAssignment::Update {
            destination,
            rhs,
            update,
            cleanup,
        } => {
            let destination = lowering.prepare(destination);
            lowering.cleanup.extend(cleanup);
            if let Some((binding, body)) = update {
                let NodeKind::Block(setup) = &lowering.arena[rhs].kind else {
                    unreachable!("live assignment RHS setup is a sequence");
                };
                lowering.prefix.extend_from_slice(&setup.body);
                Some(lowering.open(destination, binding, body))
            } else if lowering.arena[destination].ty == Type::never() {
                Some(destination)
            } else {
                Some(rhs)
            }
        }
        // One that `prepare` does not reach is not part of a destination, as within an
        // argument that turned out to be taken by value: it is evaluated as it is written.
        PendingAssignment::DivergingInputs {
            callee, arguments, ..
        } => {
            let inputs = callee.into_iter().chain(arguments);
            lowering.prefix = hir::evaluation_prefixes(lowering.arena, inputs);
            None
        }
    };
    if let Some(tail) = tail {
        lowering.prefix.push(tail);
    }
    if let Some(index) = lowering
        .prefix
        .iter()
        .position(|id| lowering.arena[*id].ty == Type::never())
    {
        lowering.prefix.truncate(index + 1);
    }
    // A pending node is expanded in place, preserving source IDs used by diagnostics and yields.
    lowering.arena[root].kind = if lowering.prefix.len() == 1 && lowering.cleanup.is_empty() {
        lowering.arena[lowering.prefix[0]].kind.clone()
    } else {
        NodeKind::Block(b(hir::Block::new(
            b(SVec2::from_vec(lowering.prefix)),
            lowering.cleanup,
        )))
    };
}

/// Builds one assignment's destination captures, deferred access, and cleanup scopes.
struct AssignmentLowering<'a> {
    arena: &'a mut NodeArena,
    locals: &'a mut LocalDecls,
    prefix: Vec<NodeId>,
    cleanup: Vec<LocalDeclId>,
    #[cfg(debug_assertions)]
    expected_captures: FxHashSet<NodeId>,
}

/// How `binding`, the binding of a place, is used: one that an argument opens is used as
/// that argument is taken.
fn binding_mode(binding: &LocalDecl) -> MutType {
    match binding.driven_argument {
        Some(argument) => argument.mode,
        None => binding.mut_ty,
    }
}

fn argument_is_place(index: usize, passing: ArgConvention, mut_ty: MutType) -> bool {
    index == 0 || passing == ArgConvention::MutableRef || mut_ty.is_mutable()
}

/// Shared by evidence activation and lowering: literals and immutable locals already retain
/// their values, while a diverging input never reaches its materialization.
pub(crate) fn capture_needs_storage(
    node: &Node,
    resolved_ty: Type,
    local_mut_ty: impl FnOnce(LocalDeclId) -> MutType,
) -> bool {
    resolved_ty != Type::never()
        && !matches!(node.kind, NodeKind::Immediate(_))
        && !matches!(node.kind, NodeKind::LoadLocal(load)
            if local_mut_ty(load.id) == MutType::constant())
}

impl AssignmentLowering<'_> {
    fn rebuild(&mut self, original: NodeId, kind: NodeKind) -> NodeId {
        let mut node = self.arena[original].clone();
        node.kind = kind;
        self.arena.alloc(node)
    }

    fn prepare(&mut self, place: NodeId) -> NodeId {
        let kind = match self.arena[place].kind.clone() {
            NodeKind::LoadLocal(_) => return place,
            NodeKind::Project(mut node) => {
                node.value = self.prepare(node.value);
                NodeKind::Project(node)
            }
            NodeKind::FieldAccess(mut node) => {
                node.value = self.prepare(node.value);
                NodeKind::FieldAccess(node)
            }
            NodeKind::WithPlace(mut node) if is_place_recipe(self.arena, place) => {
                let holds_value = self.holds_value(node.binding, node.place);
                node.place = self.prepare(node.place);
                if holds_value {
                    let value = materialize(self.arena, node.place);
                    self.capture_into(node.binding, value);
                    return self.prepare(node.body);
                }
                node.body = self.prepare(node.body);
                if self.is_written(node.binding) {
                    node.access = hir::PlaceAccess::Exclusive;
                }
                NodeKind::WithPlace(node)
            }
            NodeKind::WithYielded(mut node) if is_place_recipe(self.arena, place) => {
                node.accessor = self.prepare(node.accessor);
                node.body = self.prepare(node.body);
                if self.is_written(node.binding) {
                    node.access = hir::PlaceAccess::Exclusive;
                }
                NodeKind::WithYielded(node)
            }
            NodeKind::StaticApply(mut node) if node.ty.result_convention.returns_borrow() => {
                self.arguments(&mut node.arguments, &node.ty.fn_ty.args);
                NodeKind::StaticApply(node)
            }
            NodeKind::TraitMethodApply(mut node) if node.ty.result_convention.returns_borrow() => {
                self.arguments(&mut node.arguments, &node.ty.fn_ty.args);
                NodeKind::TraitMethodApply(node)
            }
            NodeKind::FunctionApply(mut node) if node.ty.result_convention.returns_borrow() => {
                node.function = self.capture(node.function);
                self.arguments(&mut node.arguments, &node.ty.fn_ty.args);
                NodeKind::FunctionApply(node)
            }
            NodeKind::SubscriptApply(mut node) if node.ty.result_convention.returns_borrow() => {
                node.subscript = self.capture(node.subscript);
                self.arguments(&mut node.arguments, &node.ty.fn_ty.args);
                NodeKind::SubscriptApply(node)
            }
            NodeKind::PendingAssignment(plan) if is_place_recipe(self.arena, place) => {
                self.diverging_inputs(*plan);
                return place;
            }
            NodeKind::Block(block) if is_place_recipe(self.arena, place) => {
                let (tail, setup) = block.body.split_last().expect("place block has a tail");
                self.prefix.extend_from_slice(setup);
                self.cleanup.extend(block.cleanup);
                return self.prepare(*tail);
            }
            _ => return self.capture(place),
        };
        self.rebuild(place, kind)
    }

    /// Captures the inputs of an access that the destination goes through, of which one diverges.
    fn diverging_inputs(&mut self, plan: PendingAssignment) {
        let PendingAssignment::DivergingInputs {
            callee,
            arguments,
            argument_types,
        } = plan
        else {
            unreachable!("an assignment is not a place");
        };
        if let Some(callee) = callee {
            self.capture(callee);
        }
        for (index, (argument, ty)) in arguments.into_iter().zip(argument_types).enumerate() {
            if argument_is_place(index, ArgConvention::Let, ty.mut_ty) {
                self.prepare(argument);
            } else {
                self.capture(argument);
            }
        }
    }

    /// Whether the destination may write through `binding`: one that is only read names a
    /// value that is retained already, and excludes no other access.
    fn is_written(&self, binding: LocalDeclId) -> bool {
        binding_mode(&self.locals[binding]) != MutType::constant()
    }

    /// Whether `binding`, which `source` opens, is to hold the value that it gives: it is
    /// only read, as what a call or an access goes through is, and that value is not
    /// retained already. A binding that an argument opens is not of these: it is a place,
    /// as `argument::place_arguments` left it.
    fn holds_value(&self, binding: LocalDeclId, source: NodeId) -> bool {
        let local = &self.locals[binding];
        let holds_value = local.driven_argument.is_none()
            && local.mut_ty == MutType::constant()
            && capture_needs_storage(&self.arena[source], self.arena[source].ty, |id| {
                self.locals[id].mut_ty
            });
        // Check the parallel evidence walk, before rebuilding nodes.
        #[cfg(debug_assertions)]
        debug_assert!(
            !holds_value || self.expected_captures.contains(&source),
            "assignment capture missing from evidence planning: {source:?}"
        );
        holds_value
    }

    /// Makes `binding` own `value`, taken before the right-hand side runs: what the
    /// destination reads through the binding is the value that its place had here.
    fn capture_into(&mut self, binding: LocalDeclId, value: NodeId) {
        self.cleanup.push(binding);
        let store = store_owned(self.arena, self.locals, binding, value);
        self.prefix.push(store);
    }

    fn arguments(&mut self, arguments: &mut [hir::CallArgument], types: &[FnArgType]) {
        for (index, (argument, ty)) in arguments.iter_mut().zip(types).enumerate() {
            // Inference may have recorded Let while mutability was unresolved. The resolved
            // signature now requires a mutable place; preserve any earlier explicit ABI override.
            if ty.mut_ty.is_mutable() {
                argument.passing = ArgConvention::MutableRef;
            }
            argument.value = if argument_is_place(index, argument.passing, ty.mut_ty) {
                self.prepare(argument.value)
            } else {
                self.capture(argument.value)
            };
        }
    }

    fn capture(&mut self, value: NodeId) -> NodeId {
        if self.arena[value].ty == Type::never() {
            self.prefix.push(value);
            return value;
        }
        if !capture_needs_storage(&self.arena[value], self.arena[value].ty, |id| {
            self.locals[id].mut_ty
        }) {
            return value;
        }
        // Check the parallel evidence walk at the materialization site, before rebuilding nodes.
        #[cfg(debug_assertions)]
        debug_assert!(
            self.expected_captures.contains(&value),
            "assignment capture missing from evidence planning: {value:?}"
        );
        let value = materialize(self.arena, value);
        let node = self.arena[value].clone();
        let mut local = LocalDecl::new(
            (ustr("$destination"), Location::new_synthesized()),
            MutType::constant(),
            node.ty,
            None,
            node.span,
        );
        local.set_owned_storage(PendingLocalDrop::Unknown);
        let id = LocalDecl::push_with_next_slot(self.locals, local);
        self.cleanup.push(id);
        self.prefix.push(self.arena.alloc(Node::new(
            NodeKind::StoreLocal(hir::StoreLocal { value, id }),
            Type::unit(),
            node.effects,
            node.span,
        )));
        self.arena.alloc(Node::new(
            NodeKind::LoadLocal(hir::LoadLocal { id }),
            node.ty,
            no_effects(),
            node.span,
        ))
    }

    fn open(&mut self, destination: NodeId, binding: LocalDeclId, body: NodeId) -> NodeId {
        let kind = match self.arena[destination].kind.clone() {
            NodeKind::WithPlace(mut node) => {
                node.body = self.open(node.body, binding, body);
                NodeKind::WithPlace(node)
            }
            NodeKind::WithYielded(mut node) => {
                node.body = self.open(node.body, binding, body);
                NodeKind::WithYielded(node)
            }
            _ => {
                // Inference builds the update against a placeholder binding. Substitute the
                // prepared place at its single opening, without adding another runtime scope.
                match self.arena[body].kind.clone() {
                    NodeKind::Assign(mut assignment)
                        if matches!(self.arena[assignment.place].kind,
                        NodeKind::LoadLocal(load) if load.id == binding) =>
                    {
                        assignment.place = destination;
                        NodeKind::Assign(assignment)
                    }
                    NodeKind::WithPlace(mut node)
                        if matches!(self.arena[node.place].kind,
                        NodeKind::LoadLocal(load) if load.id == binding) =>
                    {
                        node.place = destination;
                        NodeKind::WithPlace(node)
                    }
                    _ => unreachable!("assignment update must use its destination binding once"),
                }
            }
        };
        let effects = kind
            .child_node_ids()
            .iter()
            .flat_map(|id| self.arena[*id].effects.iter())
            .collect();
        self.arena.alloc(Node::new(
            kind,
            self.arena[body].ty,
            effects,
            self.arena[destination].span,
        ))
    }
}

/// Makes the binding of a place, `binding`, own `value` instead, and gives the store of
/// `value` into it. What ends the scope of the binding drops it.
pub(crate) fn store_owned(
    arena: &mut NodeArena,
    locals: &mut LocalDecls,
    binding: LocalDeclId,
    value: NodeId,
) -> NodeId {
    let local = &mut locals[binding];
    local.mut_ty = MutType::constant();
    local.driven_argument = None;
    local.set_owned_storage(PendingLocalDrop::Unknown);
    let node = &arena[value];
    let store = Node::new(
        NodeKind::StoreLocal(hir::StoreLocal { value, id: binding }),
        Type::unit(),
        node.effects.clone(),
        node.span,
    );
    arena.alloc(store)
}

/// Makes `value` give a value of its own: a place that it ends with is cloned, within what
/// opens on the way to it.
pub(crate) fn materialize(arena: &mut NodeArena, value: NodeId) -> NodeId {
    let mut kind = arena[value].kind.clone();
    if let Some(tail) = hir::tail_slot(&mut kind) {
        *tail = materialize(arena, *tail);
    } else if hir::node_is_place_reference(arena, value) {
        kind = NodeKind::CloneValue(hir::CloneValue {
            source: value,
            clone: PendingLocalClone::Unknown,
        });
    } else {
        return value;
    }
    let mut node = arena[value].clone();
    node.kind = kind;
    arena.alloc(node)
}

/// Whether `node` gives a place, through what it opens on the way, or would if its inputs did not
/// diverge. What is opened for a value is part of computing that value, which is captured whole.
fn is_place_recipe(arena: &NodeArena, node: NodeId) -> bool {
    match &arena[node].kind {
        NodeKind::WithYielded(with) => is_place_recipe(arena, with.body),
        NodeKind::WithPlace(with) => is_place_recipe(arena, with.body),
        NodeKind::PendingArgument(argument) => is_place_recipe(arena, argument.body),
        NodeKind::PendingAssignment(plan) => {
            matches!(**plan, PendingAssignment::DivergingInputs { .. })
        }
        NodeKind::StaticApply(call) => call.ty.result_convention.returns_borrow(),
        NodeKind::TraitMethodApply(call) => call.ty.result_convention.returns_borrow(),
        NodeKind::FunctionApply(call) => call.ty.result_convention.returns_borrow(),
        NodeKind::SubscriptApply(call) => call.ty.result_convention.returns_borrow(),
        NodeKind::Block(block) => block
            .tail_node()
            .is_some_and(|tail| is_place_recipe(arena, tail)),
        _ => hir::node_is_place_reference(arena, node),
    }
}

/// Inputs which will need retained values, using the current inference substitution. This is
/// also used before generalization so late materialization has the required `Value` evidence.
pub(crate) fn captured_inputs(
    arena: &NodeArena,
    plan: &PendingAssignment,
    resolve_mut: &mut impl FnMut(MutType) -> MutType,
    locals: &LocalDecls,
) -> Vec<NodeId> {
    fn walk(
        arena: &NodeArena,
        node: NodeId,
        resolve: &mut impl FnMut(MutType) -> MutType,
        locals: &LocalDecls,
        out: &mut Vec<NodeId>,
    ) {
        let arguments = match &arena[node].kind {
            NodeKind::LoadLocal(_) => return,
            NodeKind::Project(p) => return walk(arena, p.value, resolve, locals, out),
            NodeKind::FieldAccess(p) => return walk(arena, p.value, resolve, locals, out),
            NodeKind::WithPlace(with) if is_place_recipe(arena, node) => {
                walk(arena, with.place, resolve, locals, out);
                // What a call or an access goes through is only read.
                let local = &locals[with.binding];
                if local.driven_argument.is_none() && resolve(local.mut_ty) == MutType::constant() {
                    out.push(with.place);
                }
                return walk(arena, with.body, resolve, locals, out);
            }
            NodeKind::WithYielded(with) if is_place_recipe(arena, node) => {
                walk(arena, with.accessor, resolve, locals, out);
                return walk(arena, with.body, resolve, locals, out);
            }
            // Its mode is not known yet: once it is, the argument is placed, and what it
            // then reads is asked for there.
            NodeKind::PendingArgument(argument) if is_place_recipe(arena, node) => {
                walk(arena, argument.chain, resolve, locals, out);
                return walk(arena, argument.body, resolve, locals, out);
            }
            NodeKind::Block(block) if is_place_recipe(arena, node) => {
                return walk(arena, block.tail_node().unwrap(), resolve, locals, out);
            }
            NodeKind::PendingAssignment(plan) if is_place_recipe(arena, node) => {
                let PendingAssignment::DivergingInputs {
                    callee,
                    arguments,
                    argument_types,
                } = &**plan
                else {
                    unreachable!("an assignment is not a place");
                };
                out.extend(callee);
                for (index, (argument, ty)) in arguments.iter().zip(argument_types).enumerate() {
                    if argument_is_place(index, ArgConvention::Let, resolve(ty.mut_ty)) {
                        walk(arena, *argument, resolve, locals, out);
                    } else {
                        out.push(*argument);
                    }
                }
                return;
            }
            NodeKind::StaticApply(app) if app.ty.result_convention.returns_borrow() => {
                (&app.arguments, &app.ty.fn_ty.args)
            }
            NodeKind::TraitMethodApply(app) if app.ty.result_convention.returns_borrow() => {
                (&app.arguments, &app.ty.fn_ty.args)
            }
            NodeKind::FunctionApply(app) if app.ty.result_convention.returns_borrow() => {
                out.push(app.function);
                (&app.arguments, &app.ty.fn_ty.args)
            }
            NodeKind::SubscriptApply(app) if app.ty.result_convention.returns_borrow() => {
                out.push(app.subscript);
                (&app.arguments, &app.ty.fn_ty.args)
            }
            _ => {
                out.push(node);
                return;
            }
        };
        for (index, (argument, ty)) in arguments.0.iter().zip(arguments.1).enumerate() {
            if argument_is_place(index, argument.passing, resolve(ty.mut_ty)) {
                walk(arena, argument.value, resolve, locals, out);
            } else {
                out.push(argument.value);
            }
        }
    }
    let mut result = Vec::new();
    if let PendingAssignment::Update { destination, .. } = plan {
        walk(arena, *destination, resolve_mut, locals, &mut result);
    }
    result
}
