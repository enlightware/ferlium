// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Decide how each operand is held once its mode and the members it calls are known.
//! The scope of a frame and the lifetime of the values used by the member are distinct.
//! In particular a quiet member may leave a frame open without retaining its arguments.

use ustr::ustr;

use super::{
    NodeArena, NodeId, NodeKind, PendingLocalDrop,
    borrow_checker::{BorrowContext, Path, call_arguments, do_paths_overlap, written_paths},
};
use crate::{
    FxHashMap, Modules,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    module::{LocalDeclId, LocalDecls, PlaceHolding},
    types::{mutability::MutType, r#type::CallResultConvention},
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

pub(crate) fn settle_place_bindings(
    arena: &NodeArena,
    root: NodeId,
    locals: &mut LocalDecls,
    modules: &Modules,
    copied: &mut Vec<(LocalDeclId, NodeId)>,
) -> Result<(), InternalCompilationError> {
    PlaceBindings {
        arena,
        locals,
        modules,
        copied,
        aliases: FxHashMap::default(),
        reads: Vec::new(),
    }
    .visit(root, false)?;
    Ok(())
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
    copied: &'a mut Vec<(LocalDeclId, NodeId)>,
    // Local IDs are unique within a body. A copy has no alias and starts a new root.
    aliases: FxHashMap<LocalDeclId, NodeId>,
    // Scope boundaries are offsets into this stack. A member may finish using
    // an earlier input while later operands still have live scopes above it.
    reads: Vec<Option<LocalDeclId>>,
}

impl PlaceBindings<'_> {
    /// A normal expression finishes its scopes here. A chain passes its open scopes
    /// to the binding of its tip. Only the tail of a block can do so.
    fn visit(&mut self, node: NodeId, chain: bool) -> Result<Open, InternalCompilationError> {
        let start = self.reads.len();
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
                self.consume(node);
                self.alias(with.binding, with.accessor);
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
                    if held.observable {
                        self.copy(binding);
                    } else {
                        self.reads.push(Some(binding));
                    }
                }
                open = self.visit(with.body, chain)?;
                if mode.is_mutable() {
                    open.observable |= held.observable;
                }
            }
            NodeKind::Block(block) if chain => {
                if let Some((tail, prefix)) = block.body.split_last() {
                    for &child in prefix {
                        self.visit(child, false)?;
                    }
                    open = self.visit(*tail, true)?;
                }
            }
            kind => {
                for child in kind.child_node_ids() {
                    self.visit(child, false)?;
                }
                self.consume(node);
            }
        }
        if !chain {
            self.reads.truncate(start);
        }
        Ok(open)
    }

    fn alias(&mut self, binding: LocalDeclId, source: NodeId) {
        self.locals[binding].holding = PlaceHolding::InPlace;
        self.aliases.insert(binding, source);
    }

    fn finish_read(&mut self, node: NodeId) {
        if let NodeKind::LoadLocal(load) = &self.arena[node].kind
            && let Some(slot) = self
                .reads
                .iter_mut()
                .rev()
                .find(|slot| **slot == Some(load.id))
        {
            *slot = None;
        }
    }

    /// At each write, outstanding value operands that it could change must have
    /// been copied at their observation. Recording this on the binding preserves
    /// the original position, including bounds checks and effects.
    fn consume(&mut self, node: NodeId) {
        let arena = self.arena;
        if self.reads.is_empty() {
            return;
        }
        let context = BorrowContext::new(self.modules, &self.aliases);
        let writes = written_paths(arena, node, &context);
        let mut copies = Vec::new();
        if !writes.is_empty() {
            for slot in &mut self.reads {
                if let Some(binding) = *slot
                    && let Some(path) = Path::try_from_node(arena, self.aliases[&binding], &context)
                    && writes
                        .iter()
                        .any(|written| do_paths_overlap(written, &path))
                {
                    *slot = None;
                    copies.push(binding);
                }
            }
        }
        for binding in copies {
            self.copy(binding);
        }
        // A call uses the values through its writes. After it returns or yields
        // quietly, any storage still needed is reached through the result path.
        let kind = &arena[node].kind;
        if !retains_inputs(kind)
            && let Some(arguments) = call_arguments(kind)
        {
            for argument in arguments {
                self.finish_read(argument.value);
            }
            match kind {
                NodeKind::SubscriptApply(app) => self.finish_read(app.subscript),
                NodeKind::FunctionApply(app) => self.finish_read(app.function),
                _ => {}
            }
        }
    }

    fn copy(&mut self, binding: LocalDeclId) {
        let source = self.aliases.remove(&binding).expect("a copy has a source");
        let local = &mut self.locals[binding];
        local.holding = PlaceHolding::Copied;
        local.name.0 = ustr("$snapshot");
        local.set_owned_storage(PendingLocalDrop::Unknown);
        self.copied.push((binding, source));
    }
}
