// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Place the access chain of an argument whose mode was not known where its access was built.
//!
//! An argument taken as a mutable place is that place: what its chain opens stays open
//! around the access and what uses it. An argument taken by value is read where it is
//! written: what its chain opens ends with that read, before the access.

use super::{self as hir, Node, NodeArena, NodeId, NodeKind, PendingArgument, assignment};
use crate::{
    containers::{SVec2, b},
    module::{LocalDecl, LocalDeclId, id::Id},
};

/// Places the pending arguments under `node` whose mode is known, and adds to `needs_value`
/// the nodes whose values need their `Value` for it: a chain that ends with a read, whose
/// value is cloned, and what is held while a chain that stays open closes.
pub(crate) fn place_arguments(
    arena: &mut NodeArena,
    node: NodeId,
    locals: &mut [LocalDecl],
    needs_value: &mut Vec<NodeId>,
) {
    for child in arena[node].kind.child_node_ids() {
        place_arguments(arena, child, locals, needs_value);
    }
    let NodeKind::PendingArgument(argument) = &arena[node].kind else {
        return;
    };
    let argument = (**argument).clone();
    let (chain, place, binding, body) = (
        argument.chain,
        argument.place,
        argument.binding,
        argument.body,
    );
    let local = &mut locals[binding.as_index()];
    if local.mut_ty.is_variable() {
        return;
    }
    let kind = if local.mut_ty.is_mutable() {
        needs_value.extend(&argument.held);
        // What is held while a chain around this one closes follows that chain: one that is
        // not placed yet is on the way to the place, and takes it there.
        let mut waiting = Vec::new();
        for (other, value) in argument.held_within {
            let mode = locals[other.as_index()].mut_ty;
            if mode.is_variable() {
                waiting.push((other, value));
            } else if mode.is_mutable() {
                needs_value.push(value);
            }
        }
        let bound = rebuilt(arena, with_place(place, binding, body), body, place);
        let chain = graft(arena, chain, place, bound, &waiting);
        arena[chain].kind.clone()
    } else {
        // What the chain opened is not open around the access.
        let opened_for = local.driven_argument.take();
        release(arena, &argument, locals, opened_for);
        if chain == place && hir::node_is_place_reference(arena, place) {
            // Nothing to end: the binding stands for the value that the place has here.
            with_place(place, binding, body)
        } else {
            needs_value.push(chain);
            let value = assignment::materialize(arena, chain);
            let store = assignment::store_owned(arena, locals, binding, value);
            NodeKind::Block(b(hir::Block::new(
                b(SVec2::from_vec(vec![store, body])),
                vec![binding],
            )))
        }
    };
    // A pending node is placed in place: its type and effects are those of what it becomes.
    arena[node].kind = kind;
}

/// Binds `place` to `binding` for `body`.
fn with_place(place: NodeId, binding: LocalDeclId, body: NodeId) -> NodeKind {
    NodeKind::WithPlace(hir::WithPlace {
        place,
        binding,
        body,
        access: hir::PlaceAccess::Alias,
    })
}

/// A node of `kind` that computes what `result` does, with the effects of its children.
fn rebuilt(arena: &mut NodeArena, kind: NodeKind, result: NodeId, at: NodeId) -> NodeId {
    let effects = kind
        .child_node_ids()
        .iter()
        .flat_map(|id| arena[*id].effects.iter())
        .collect();
    arena.alloc(Node::new(kind, arena[result].ty, effects, arena[at].span))
}

/// Rebuilds `chain` with `body` where its place `place` was: what the chain opens is then
/// open around `body`. An argument that is still pending on the way takes the values of
/// `held` that are held while its own chain closes.
fn graft(
    arena: &mut NodeArena,
    chain: NodeId,
    place: NodeId,
    body: NodeId,
    held: &[(LocalDeclId, NodeId)],
) -> NodeId {
    if chain == place {
        return body;
    }
    let mut kind = arena[chain].kind.clone();
    // An argument of an access that the chain goes through, whose mode is not known yet.
    if let NodeKind::PendingArgument(argument) = &mut kind {
        let own = held.iter().filter(|(other, _)| *other == argument.binding);
        argument.held.extend(own.map(|(_, value)| *value));
    }
    let tail = hir::tail_slot(&mut kind).expect("what an access chain opens is around its place");
    *tail = graft(arena, *tail, place, body, held);
    rebuilt(arena, kind, body, chain)
}

/// Unmarks the bindings that the chain of `pending` opens for `argument`: their accessors
/// do not stay suspended around the access.
fn release(
    arena: &NodeArena,
    pending: &PendingArgument,
    locals: &mut [LocalDecl],
    argument: Option<hir::DrivenArgument>,
) {
    let Some(argument) = argument else {
        return;
    };
    for opener in pending.openers(arena) {
        let binding = match &arena[opener].kind {
            NodeKind::WithPlace(opener) => opener.binding,
            NodeKind::WithYielded(opener) => opener.binding,
            _ => unreachable!("an opener binds a place"),
        };
        let opened_for = &mut locals[binding.as_index()].driven_argument;
        if opened_for
            .is_some_and(|other| other.call == argument.call && other.index == argument.index)
        {
            *opened_for = None;
        }
    }
}
