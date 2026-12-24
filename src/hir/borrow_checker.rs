// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::iter::once;

use smallvec::smallvec;
use ustr::Ustr;

use crate::{
    FxHashMap, FxHashSet, Location, Modules,
    compiler::error::{
        InternalCompilationError, InvalidSubscriptDefinitionKind, InvalidYieldKind,
        SubscriptDefinitionSubject,
    },
    containers::SVec4,
    format::FormatWith,
    hir::{
        CallArgument, ENodeArena, ENodeId, Elaborated, HirPhase, NodeArena, NodeId, NodeKind,
        PlaceAccess, StaticCalleeMetadata, Unelaborated, addressor_place_base_argument_index,
        elaborated_node_is_place_reference, function::ArgConvention, node_is_place_reference,
        value::LiteralValue,
    },
    internal_compilation_error,
    module::{FunctionId, LocalDeclId, LocalDecls, LocalStorage, id::Id},
    std::{
        STD_MODULE_ID,
        string::{StaticStr, string_type},
    },
    types::{
        mutability::MutType,
        trait_solver::TraitSolver,
        r#type::{CallResultConvention, Type, TypeKind},
        type_like::TypeLike,
    },
};

enum PathPart {
    Projection(usize),
    IndexStatic(usize),
    /// An element of an array that its index does not tell: one element, which may be any.
    Element,
    /// What an accessor gives of the receiver: an unknown part of it, which may be all of it.
    /// Later fields cannot prove disjointness.
    OpaqueProjection,
}

/// Only the actual std array index member guarantees that distinct non-negative indices select
/// disjoint elements. Neither an addressor's argument values nor its result-root/repeatability
/// metadata establishes that law. In particular, custom and indirect addressors stay opaque.
pub(super) fn array_index_members(modules: &Modules) -> [Option<FunctionId>; 2] {
    let subscript = modules
        .get(STD_MODULE_ID)
        .and_then(|module| module.module()?.get_subscript(Ustr::from("array_index")));
    subscript.map_or([None; 2], |subscript| {
        [&subscript.ref_member, &subscript.mut_member].map(|member| {
            member
                .as_ref()
                .map(|member| FunctionId::new(STD_MODULE_ID, member.function))
        })
    })
}

/// Lexically active place bindings are aliases, not independent storage roots.
pub(crate) struct BorrowContext<'a, P: HirPhase = Unelaborated> {
    array_index_members: [Option<FunctionId>; 2],
    aliases: AliasScope<'a, P>,
    locals: &'a LocalDecls<P>,
}

/// Temporary scopes in the write-footprint walk overlay the active bindings without copying
/// their map. Dropping the overlay restores the previous scope automatically.
enum AliasScope<'a, P: HirPhase> {
    Active(&'a FxHashMap<LocalDeclId, NodeId<P>>),
    Binding {
        binding: LocalDeclId,
        source: NodeId<P>,
        parent: &'a AliasScope<'a, P>,
    },
}

impl<P: HirPhase> AliasScope<'_, P> {
    fn get(&self, id: LocalDeclId) -> Option<NodeId<P>> {
        let mut scope = self;
        loop {
            match scope {
                Self::Active(aliases) => return aliases.get(&id).copied(),
                Self::Binding {
                    binding,
                    source,
                    parent,
                } => {
                    if *binding == id {
                        return Some(*source);
                    }
                    scope = parent;
                }
            }
        }
    }
}

impl<'a, P: HirPhase> BorrowContext<'a, P> {
    pub fn new(
        modules: &Modules,
        aliases: &'a FxHashMap<LocalDeclId, NodeId<P>>,
        locals: &'a LocalDecls<P>,
    ) -> Self {
        Self {
            array_index_members: array_index_members(modules),
            aliases: AliasScope::Active(aliases),
            locals,
        }
    }

    fn is_array_index(&self, callee: &impl StaticCalleeMetadata) -> bool {
        callee
            .functions()
            .any(|function| self.array_index_members.contains(&Some(function)))
    }

    fn with_alias(&self, binding: LocalDeclId, source: NodeId<P>) -> BorrowContext<'_, P> {
        BorrowContext {
            array_index_members: self.array_index_members,
            locals: self.locals,
            aliases: AliasScope::Binding {
                binding,
                source,
                parent: &self.aliases,
            },
        }
    }
}

/// A path to a place in memory.
pub(super) struct Path {
    /// Unknown provenance overlaps every root, including other unknown places.
    variable: Option<LocalDeclId>,
    parts: Vec<PathPart>,
}

/// Where a place lives, as far as overlap with caller storage goes.
enum Provenance {
    /// Within a root: a local of the caller, or a binding that owns storage of its own.
    Path(Path),
    /// Storage that evaluating the node creates, which no caller path reaches.
    Fresh,
    /// Missing provenance, which overlaps every place.
    Unknown,
}

impl Provenance {
    /// The provenance of a part of this place: the same root, one part further.
    fn extend(self, part: PathPart) -> Self {
        match self {
            Self::Path(mut path) => {
                path.parts.push(part);
                Self::Path(path)
            }
            other => other,
        }
    }
}

/// A writable yield cannot be within a receiver taken by value. In all
/// other cases a named or indirect member may lend from its receiver.
fn frame_owns_yield<P: HirPhase<CallArgConvention = ArgConvention>>(
    arena: &NodeArena<P>,
    node: NodeId<P>,
    binding: LocalDeclId,
    locals: &LocalDecls<P>,
) -> bool {
    let (ty, arguments) = match &arena[node].kind {
        NodeKind::StaticApply(app) => (&app.ty, &app.arguments),
        NodeKind::SubscriptApply(app) => (&app.ty, &app.arguments),
        NodeKind::Block(block) => {
            return block
                .tail_node()
                .is_some_and(|tail| frame_owns_yield(arena, tail, binding, locals));
        }
        _ => return false,
    };
    ty.result_convention.requires_yield_driver()
        && locals[binding].mut_ty.is_mutable()
        && addressor_place_base_argument_index(arena, arguments)
            .is_some_and(|index| arguments[index].passing == ArgConvention::Let)
}

impl Path {
    pub(super) fn root(&self) -> Option<LocalDeclId> {
        self.variable
    }

    fn from_local(id: LocalDeclId) -> Self {
        Self {
            variable: Some(id),
            parts: Vec::new(),
        }
    }

    fn unknown() -> Self {
        Self {
            variable: None,
            parts: Vec::new(),
        }
    }

    /// The caller-storage path of the place that `node_id` gives: its path if it has one, an
    /// unknown root if its provenance is missing, which overlaps every caller path, and none if it
    /// is fresh storage, which no caller path reaches (see [`Provenance`]). These queries also
    /// run before mutability/type checking finishes.
    pub(super) fn try_from_node(
        arena: &NodeArena,
        node_id: NodeId,
        context: &BorrowContext<'_>,
    ) -> Option<Self> {
        match Self::provenance(arena, node_id, context) {
            Provenance::Path(path) => Some(path),
            Provenance::Unknown => Some(Self::unknown()),
            Provenance::Fresh => None,
        }
    }

    /// Where the place that `node_id` gives lives, in one traversal: through projections, the
    /// base of a call that returns a place, the tails of blocks and the bindings of places.
    fn provenance(arena: &NodeArena, node_id: NodeId, context: &BorrowContext<'_>) -> Provenance {
        let node = &arena[node_id];
        use NodeKind::*;
        match &node.kind {
            Project(project) => Self::provenance(arena, project.value, context)
                .extend(PathPart::Projection(project.index.as_index())),
            // Unresolved field evidence may select an arbitrary projection subscript. Concrete
            // structural fields use `Project` and retain field disjointness.
            FieldAccess(field_access) => Self::provenance(arena, field_access.value, context)
                .extend(PathPart::OpaqueProjection),
            StaticApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_addressor_place_arguments(
                    arena,
                    &app.arguments,
                    context,
                    context.is_array_index(&app.function),
                )
            }
            FunctionApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_addressor_place_arguments(arena, &app.arguments, context, false)
            }
            TraitMethodApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_addressor_place_arguments(arena, &app.arguments, context, false)
            }
            CallDictionaryFunction(call) if call.ty.result_convention.returns_borrow() => {
                Self::from_addressor_place_arguments(arena, &call.arguments, context, false)
            }
            SubscriptApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_addressor_place_arguments(arena, &app.arguments, context, false)
            }
            Block(block) => {
                let tail = block
                    .tail_node()
                    .expect("place block should have a tail expression");
                Self::provenance(arena, tail, context)
            }
            // The value of a scoped place binding is its body, in which the binding is an alias.
            WithPlace(node) => Self::provenance(
                arena,
                node.body,
                &context.with_alias(node.binding, node.place),
            ),
            // The same, under what its chain opens: its binding is the place that the chain
            // gives, or a copy, which is then storage of its own.
            WithChain(node) => {
                let place = node.place(arena);
                visit_at_end(arena, node.chain, place, context, &mut |context| {
                    Self::provenance(arena, node.body, &context.with_alias(node.binding, place))
                })
            }
            LoadLocal(node) => match context.aliases.get(node.id) {
                Some(source) if frame_owns_yield(arena, source, node.id, context.locals) => {
                    Provenance::Path(Self::from_local(node.id))
                }
                Some(source) => match Self::provenance(arena, source, context) {
                    // A binding of storage that its source creates, such as what an accessor
                    // gives of a temporary receiver, owns that storage, as lowering stores it in
                    // a local: it is a root of its own, which other uses of the binding overlap.
                    Provenance::Fresh => Provenance::Path(Self::from_local(node.id)),
                    provenance => provenance,
                },
                None => Provenance::Path(Self::from_local(node.id)),
            },
            // An immutable dictionary entry cannot be changed by a caller write.
            GetTraitMethod(_) => Provenance::Fresh,
            // Storage still to be initialized supplies no provenance.
            Uninit => Provenance::Unknown,
            // A place of a form that this traversal does not follow has missing provenance; any
            // other node is a value, which is fresh storage.
            _ if node_is_place_reference(arena, node_id) => Provenance::Unknown,
            _ => Provenance::Fresh,
        }
    }

    fn from_addressor_place_arguments(
        arena: &NodeArena,
        arguments: &[CallArgument],
        context: &BorrowContext<'_>,
        disjoint_indices: bool,
    ) -> Provenance {
        let Some(base_index) = addressor_place_base_argument_index(arena, arguments) else {
            // A yielded accessor need not have a receiver. Without caller provenance its
            // returned storage cannot establish disjointness.
            return Provenance::Unknown;
        };
        let part = match arguments.get(base_index + 1) {
            Some(index) if disjoint_indices => Self::index_part(arena, index.value),
            _ => PathPart::OpaqueProjection,
        };
        // What it gives of fresh storage is fresh storage, not a caller alias.
        Self::provenance(arena, arguments[base_index].value, context).extend(part)
    }

    /// A subscript index is static only when it is a non-negative integer literal. Any other
    /// immediate — a subscript may be indexed by any type — is dynamic, which overlaps everything
    /// and so stays conservative.
    fn index_part(arena: &NodeArena, node_id: NodeId) -> PathPart {
        if let NodeKind::Immediate(immediate) = &arena[node_id].kind
            && let Some(&index) = immediate.as_primitive_ty::<isize>()
            && index >= 0
        {
            return PathPart::IndexStatic(index as usize);
        }
        PathPart::Element
    }
}

pub(crate) fn call_arguments(kind: &NodeKind) -> Option<&[CallArgument]> {
    match kind {
        NodeKind::FunctionApply(app) => Some(&app.arguments),
        NodeKind::SubscriptApply(app) => Some(&app.arguments),
        NodeKind::StaticApply(app) => Some(&app.arguments),
        NodeKind::TraitMethodApply(app) => Some(&app.arguments),
        NodeKind::CallDictionaryFunction(call) => Some(&call.arguments),
        _ => None,
    }
}

/// Writes and exclusive accesses started by this operation. Calculate
/// each target once, before looking up any of the outstanding reads.
pub(super) fn written_paths(
    arena: &NodeArena,
    node_id: NodeId,
    context: &BorrowContext<'_>,
) -> SVec4<Path> {
    let place = |node| {
        node_is_place_reference(arena, node)
            .then(|| Path::try_from_node(arena, node, context))
            .flatten()
    };
    let kind = &arena[node_id].kind;
    let target = match kind {
        // The exclusive use of a destination starts when it opens, before
        // a compound operator consumes its right-hand operand (e.g. a += a).
        NodeKind::WithPlace(with) if with.access == PlaceAccess::Exclusive => {
            Path::try_from_node(arena, with.place, context)
        }
        NodeKind::WithYielded(with)
            if with.access == PlaceAccess::Exclusive
                && !frame_owns_yield(arena, with.accessor, with.binding, context.locals) =>
        {
            Path::try_from_node(arena, with.accessor, context)
        }
        NodeKind::Assign(assign) => place(assign.place),
        NodeKind::Yield(value) => place(*value),
        NodeKind::DropValue(drop) => place(drop.target),
        NodeKind::StoreLocal(store) => Some(Path::from_local(store.id)),
        NodeKind::TakeLocalValue(take) => Some(Path::from_local(take.id)),
        NodeKind::DropClosureEnv(drop) => place(drop.target),
        NodeKind::DropSubscriptValue(drop) => place(drop.target),
        // Indexing selects an element. A later write goes through the element.
        NodeKind::StaticApply(app) if context.is_array_index(&app.function) => None,
        _ => {
            return call_arguments(kind)
                .unwrap_or_default()
                .iter()
                .filter(|arg| arg.passing == ArgConvention::MutableRef)
                .filter_map(|arg| Path::try_from_node(arena, arg.value, context))
                .collect();
        }
    };
    target.into_iter().collect()
}

/// Calls `visit` with `context` under the bindings that are open on the way from `node` to
/// `end`, the node that gives its result.
fn visit_at_end<R>(
    arena: &NodeArena,
    node: NodeId,
    end: NodeId,
    context: &BorrowContext<'_>,
    visit: &mut dyn FnMut(&BorrowContext<'_>) -> R,
) -> R {
    if node == end {
        return visit(context);
    }
    match &arena[node].kind {
        NodeKind::WithYielded(with) => {
            let context = context.with_alias(with.binding, with.accessor);
            visit_at_end(arena, with.body, end, &context, visit)
        }
        NodeKind::WithPlace(with) => {
            let context = context.with_alias(with.binding, with.place);
            visit_at_end(arena, with.body, end, &context, visit)
        }
        NodeKind::WithChain(with) => {
            let place = with.place(arena);
            visit_at_end(arena, with.chain, place, context, &mut |context| {
                let context = context.with_alias(with.binding, place);
                visit_at_end(arena, with.body, end, &context, visit)
            })
        }
        NodeKind::Block(block) => {
            let tail = block
                .tail_node()
                .expect("a block on the way to a place gives it");
            visit_at_end(arena, tail, end, context, visit)
        }
        _ => unreachable!("what an access chain opens is around its place"),
    }
}

/// Returns whether the two nodes' path to memory are overlapping.
/// This assumes the nodes are path in the first place.
pub(super) fn do_paths_overlap(a: &Path, b: &Path) -> bool {
    if a.variable.is_none() || b.variable.is_none() {
        return true;
    }
    if a.variable != b.variable {
        return false;
    }
    for (a, b) in a.parts.iter().zip(b.parts.iter()) {
        use PathPart::*;
        match (a, b) {
            (Projection(a), Projection(b)) => {
                if a != b {
                    return false;
                }
            }
            (IndexStatic(a), IndexStatic(b)) => {
                if a != b {
                    return false;
                }
            }
            _ => return true,
        }
    }
    true
}

impl Path {
    fn from_enode(
        arena: &ENodeArena,
        node_id: ENodeId,
        context: &BorrowContext<'_, Elaborated>,
    ) -> Self {
        Self::try_from_enode(arena, node_id, context).unwrap_or_else(Self::unknown)
    }

    fn try_from_enode(
        arena: &ENodeArena,
        node_id: ENodeId,
        context: &BorrowContext<'_, Elaborated>,
    ) -> Option<Self> {
        let node = &arena[node_id];
        use NodeKind::*;
        match &node.kind {
            Project(project) => {
                let mut path = Self::try_from_enode(arena, project.value, context)?;
                path.parts
                    .push(PathPart::Projection(project.index.as_index()));
                Some(path)
            }
            StaticApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_enode_addressor_arguments(
                    arena,
                    &app.arguments,
                    context,
                    context.is_array_index(&app.function),
                )
            }
            FunctionApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_enode_addressor_arguments(arena, &app.arguments, context, false)
            }
            CallDictionaryFunction(call) if call.ty.result_convention.returns_borrow() => {
                Self::from_enode_addressor_arguments(arena, &call.arguments, context, false)
            }
            SubscriptApply(app) if app.ty.result_convention.returns_borrow() => {
                Self::from_enode_addressor_arguments(arena, &app.arguments, context, false)
            }
            Block(block) => block
                .tail_node()
                .and_then(|tail| Self::try_from_enode(arena, tail, context)),
            // The value of a scoped place binding is its body, in which the binding is an alias.
            WithPlace(node) => Self::try_from_enode(
                arena,
                node.body,
                &context.with_alias(node.binding, node.place),
            ),
            // For escape checks the binding is a root. Even if the accessor
            // could lend its receiver, the caller cannot assume it does.
            WithYielded(node) => Self::try_from_enode(arena, node.body, context),
            LoadLocal(node) => match context.aliases.get(node.id) {
                Some(source) if frame_owns_yield(arena, source, node.id, context.locals) => {
                    Some(Self::from_local(node.id))
                }
                Some(source) => Some(Self::try_from_enode(arena, source, context).unwrap_or_else(
                    || {
                        if elaborated_node_is_place_reference(arena, source) {
                            Self::unknown()
                        } else {
                            // A binding of storage that its source creates, such as what an
                            // accessor yields or gives of a temporary receiver, is a root of
                            // its own, as it is before elaboration (`Path::provenance`).
                            Self::from_local(node.id)
                        }
                    },
                )),
                None => Some(Self::from_local(node.id)),
            },
            FieldAccess(never)
            | TraitMethodApply(never)
            | GetTraitMethod(never)
            | GetTraitAssociatedConst(never)
            | GetTraitDictionary(never)
            | WithChain(never) => match *never {},
            _ => None,
        }
    }

    fn from_enode_addressor_arguments(
        arena: &ENodeArena,
        arguments: &[CallArgument<Elaborated>],
        context: &BorrowContext<'_, Elaborated>,
        disjoint_indices: bool,
    ) -> Option<Self> {
        let Some(base_index) = addressor_place_base_argument_index(arena, arguments) else {
            return Some(Self::unknown());
        };
        let base = arguments[base_index].value;
        let mut path = match Self::try_from_enode(arena, base, context) {
            Some(path) => path,
            None if elaborated_node_is_place_reference(arena, base) => Self::unknown(),
            // A value result is fresh storage, not a caller alias.
            None => return None,
        };
        if disjoint_indices && let Some(index) = arguments.get(base_index + 1) {
            path.parts.push(Self::enode_index_part(arena, index.value));
        } else {
            path.parts.push(PathPart::OpaqueProjection);
        }
        Some(path)
    }

    fn enode_index_part(arena: &ENodeArena, node_id: ENodeId) -> PathPart {
        if let NodeKind::Immediate(immediate) = &arena[node_id].kind
            && let Some(&index) = immediate.as_primitive_ty::<isize>()
            && index >= 0
        {
            return PathPart::IndexStatic(index as usize);
        }
        PathPart::Element
    }
}

fn check_elaborated_arguments(
    arguments: &[CallArgument<Elaborated>],
    arena: &ENodeArena,
    fn_span: Location,
    context: &BorrowContext<'_, Elaborated>,
) -> Result<(), InternalCompilationError> {
    let mutable_paths = arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| argument.passing == ArgConvention::MutableRef)
        .map(|(index, argument)| (index, Path::from_enode(arena, argument.value, context)))
        .collect::<Vec<_>>();
    for (index, left) in mutable_paths.iter().enumerate() {
        for right in mutable_paths.iter().skip(index + 1) {
            if do_paths_overlap(&left.1, &right.1) {
                return Err(internal_compilation_error!(MutablePathsOverlap {
                    a_span: arena[arguments[left.0].value].span,
                    b_span: arena[arguments[right.0].value].span,
                    fn_span,
                }));
            }
        }
    }
    // A mutable argument is a place that is selected where it is written and that the call
    // writes: what a later argument evaluates leaves it where it is.
    for (index, argument) in arguments.iter().enumerate() {
        if argument.passing != ArgConvention::MutableRef {
            continue;
        }
        let Some(selected) = Path::try_from_enode(arena, argument.value, context) else {
            continue;
        };
        let moved = arguments[index + 1..].iter().find_map(|later| {
            evaluation_moves_selection(arena, later.value, &selected, None, context)
        });
        if let Some(access_span) = moved {
            return Err(internal_compilation_error!(ExclusiveAccessOverlap {
                target_span: arena[argument.value].span,
                access_span,
                scope_span: fn_span,
            }));
        }
    }
    Ok(())
}

/// Whether writing the place `written` may move the place `selected`: it replaces what
/// `selected` is selected within, through an index or an accessor, so that the selection no
/// longer names what it did. A write of `selected` itself, of a part of it, or of what holds it
/// as a field leaves it where it is. What an accessor gives may be all of what it is given, or
/// any part: a write through one may replace what the rest of the selection is within, and
/// what is selected through one may be within what is written.
fn write_moves_selection(selected: &Path, written: &Path) -> bool {
    let is_selected = |part: &PathPart| !matches!(part, PathPart::Projection(_));
    let (Some(selected_root), Some(written_root)) = (selected.variable, written.variable) else {
        // Unknown provenance: only a place that nothing selects is sure to stay.
        return selected.variable.is_none() || selected.parts.iter().any(is_selected);
    };
    if selected_root != written_root {
        return false;
    }
    for (index, part) in selected.parts.iter().enumerate() {
        let Some(written) = written.parts.get(index) else {
            // The write replaces what the rest of the selection is within.
            return selected.parts[index..].iter().any(is_selected);
        };
        use PathPart::*;
        match (part, written) {
            (Projection(a), Projection(b)) | (IndexStatic(a), IndexStatic(b)) if a != b => {
                return false;
            }
            (OpaqueProjection, _) | (_, OpaqueProjection) => {
                return selected.parts[index..].iter().any(is_selected);
            }
            _ => {}
        }
    }
    false
}

/// A diverging argument can only invalidate an earlier selection if it
/// reaches its use, or transfers to a loop that can still reach the use.
fn may_reach_selection(arena: &ENodeArena, node: ENodeId, binding: Option<LocalDeclId>) -> bool {
    match &arena[node].kind {
        NodeKind::Break(_) | NodeKind::Continue(_) => true,
        NodeKind::LoadLocal(load) => Some(load.id) == binding,
        kind => elaborated_child_node_ids(kind)
            .into_iter()
            .any(|child| may_reach_selection(arena, child, binding)),
    }
}

/// The first write, while `node_id` is evaluated, that may move the place `selected`, which is
/// selected before `node_id` is evaluated and used after. `binding` is what stands for the
/// selection, if a binding does: the call that takes it is checked with its other arguments.
fn evaluation_moves_selection(
    arena: &ENodeArena,
    node_id: ENodeId,
    selected: &Path,
    binding: Option<LocalDeclId>,
    context: &BorrowContext<'_, Elaborated>,
) -> Option<Location> {
    let node = &arena[node_id];
    if node.ty == Type::never() && !may_reach_selection(arena, node_id, binding) {
        return None;
    }
    let is_selection = |place: ENodeId, context: &BorrowContext<'_, Elaborated>| {
        binding.is_some_and(|binding| place_is_rooted_in_binding(arena, place, binding, context))
    };
    let moves = |place: ENodeId, context: &BorrowContext<'_, Elaborated>| {
        (!is_selection(place, context)
            && Path::try_from_enode(arena, place, context)
                .is_some_and(|written| write_moves_selection(selected, &written)))
        .then_some(arena[place].span)
    };
    let children = |context: &BorrowContext<'_, Elaborated>| {
        elaborated_child_node_ids(&node.kind)
            .into_iter()
            .find_map(|child| evaluation_moves_selection(arena, child, selected, binding, context))
    };
    if let Some(arguments) = elaborated_call_arguments(&node.kind)
        && !arguments
            .iter()
            .any(|argument| is_selection(argument.value, context))
    {
        // The index of an array selects an element within its base, which it does not write.
        // Any other member runs code of its own with what it takes, whether it returns a
        // place or yields one.
        let indexes_array = matches!(&node.kind, NodeKind::StaticApply(app)
            if context.is_array_index(&app.function));
        let base = indexes_array
            .then(|| addressor_place_base_argument_index(arena, arguments))
            .flatten();
        let moved = arguments
            .iter()
            .enumerate()
            .filter(|(index, argument)| {
                Some(*index) != base && argument.passing == ArgConvention::MutableRef
            })
            .find_map(|(_, argument)| moves(argument.value, context));
        if moved.is_some() {
            return moved;
        }
    }
    let store = |id: LocalDeclId| {
        write_moves_selection(selected, &Path::from_local(id)).then_some(node.span)
    };
    match &node.kind {
        NodeKind::WithPlace(with) => {
            let source = with.place;
            let arguments = accessor_arguments(arena, source);
            // An addressor can return a place within its receiver only. Its
            // additional arguments have been consumed when it returns.
            let consumed =
                addressor_place_base_argument_index(arena, arguments).is_some_and(|base| {
                    arguments[base + 1..]
                        .iter()
                        .any(|arg| is_selection(arg.value, context))
                });
            evaluation_moves_selection(arena, source, selected, binding, context).or_else(|| {
                if consumed {
                    return None;
                }
                let context = context.with_alias(with.binding, source);
                evaluation_moves_selection(arena, with.body, selected, binding, &context)
            })
        }
        NodeKind::WithYielded(with) => {
            let arguments = accessor_arguments(arena, with.accessor);
            let retained_base =
                if frame_owns_yield(arena, with.accessor, with.binding, context.locals) {
                    None
                } else {
                    addressor_place_base_argument_index(arena, arguments)
                };
            let consumed = arguments.iter().enumerate().any(|(index, arg)| {
                Some(index) != retained_base && is_selection(arg.value, context)
            });
            evaluation_moves_selection(arena, with.accessor, selected, binding, context).or_else(
                || {
                    // The epilogue's exclusive inputs are checked separately.
                    if consumed {
                        return None;
                    }
                    let context = context.with_alias(with.binding, with.accessor);
                    evaluation_moves_selection(arena, with.body, selected, binding, &context)
                },
            )
        }
        NodeKind::Assign(assign) => moves(assign.place, context).or_else(|| children(context)),
        NodeKind::StoreLocal(store_local) => store(store_local.id).or_else(|| children(context)),
        NodeKind::TakeLocalValue(take) => store(take.id),
        NodeKind::DropClosureEnv(drop) => moves(drop.target, context),
        NodeKind::DropSubscriptValue(drop) => moves(drop.target, context),
        NodeKind::DropValue(drop) => moves(drop.target, context),
        _ => children(context),
    }
}

fn elaborated_borrow_call_arguments(
    kind: &NodeKind<Elaborated>,
) -> Option<&[CallArgument<Elaborated>]> {
    match kind {
        NodeKind::StaticApply(app) if app.ty.result_convention.returns_borrow() => {
            Some(&app.arguments)
        }
        NodeKind::FunctionApply(app) if app.ty.result_convention.returns_borrow() => {
            Some(&app.arguments)
        }
        NodeKind::CallDictionaryFunction(call) if call.ty.result_convention.returns_borrow() => {
            Some(&call.arguments)
        }
        NodeKind::SubscriptApply(app) if app.ty.result_convention.returns_borrow() => {
            Some(&app.arguments)
        }
        _ => None,
    }
}

fn elaborated_call_arguments(kind: &NodeKind<Elaborated>) -> Option<&[CallArgument<Elaborated>]> {
    match kind {
        NodeKind::StaticApply(app) => Some(&app.arguments),
        NodeKind::FunctionApply(app) => Some(&app.arguments),
        NodeKind::CallDictionaryFunction(call) => Some(&call.arguments),
        NodeKind::SubscriptApply(app) => Some(&app.arguments),
        _ => None,
    }
}

fn accessor_arguments(arena: &ENodeArena, node: ENodeId) -> &[CallArgument<Elaborated>] {
    if let NodeKind::Block(block) = &arena[node].kind {
        return block
            .tail_node()
            .map_or(&[], |tail| accessor_arguments(arena, tail));
    }
    elaborated_borrow_call_arguments(&arena[node].kind).unwrap_or(&[])
}

/// Whether the place expression is rooted in the compiler-only binding that is allowed to
/// perform the reserved operation's own access.
fn place_is_rooted_in_binding(
    arena: &ENodeArena,
    node_id: ENodeId,
    binding: LocalDeclId,
    context: &BorrowContext<'_, Elaborated>,
) -> bool {
    let node = &arena[node_id];
    if let Some(arguments) = elaborated_borrow_call_arguments(&node.kind) {
        return addressor_place_base_argument_index(arena, arguments).is_some_and(|index| {
            place_is_rooted_in_binding(arena, arguments[index].value, binding, context)
        });
    }
    match &node.kind {
        NodeKind::LoadLocal(load) => {
            load.id == binding
                || context.aliases.get(load.id).is_some_and(|source| {
                    place_is_rooted_in_binding(arena, source, binding, context)
                })
        }
        NodeKind::Project(project) => {
            place_is_rooted_in_binding(arena, project.value, binding, context)
        }
        NodeKind::Block(block) => block
            .tail_node()
            .is_some_and(|tail| place_is_rooted_in_binding(arena, tail, binding, context)),
        NodeKind::WithPlace(with) => {
            let context = context.with_alias(with.binding, with.place);
            place_is_rooted_in_binding(arena, with.body, binding, &context)
        }
        NodeKind::FieldAccess(never)
        | NodeKind::TraitMethodApply(never)
        | NodeKind::GetTraitMethod(never)
        | NodeKind::GetTraitAssociatedConst(never)
        | NodeKind::GetTraitDictionary(never) => match *never {},
        _ => false,
    }
}

fn mutable_argument_overlaps_reserved(
    arena: &ENodeArena,
    arguments: &[CallArgument<Elaborated>],
    place_base_index: Option<usize>,
    target: &Path,
    allowed_binding: LocalDeclId,
    context: &BorrowContext<'_, Elaborated>,
) -> Option<Location> {
    arguments.iter().enumerate().find_map(|(index, argument)| {
        (Some(index) != place_base_index
            && argument.passing == ArgConvention::MutableRef
            && !place_is_rooted_in_binding(arena, argument.value, allowed_binding, context)
            && Path::try_from_enode(arena, argument.value, context)
                .is_some_and(|access| do_paths_overlap(&access, target)))
        .then_some(arena[argument.value].span)
    })
}

fn place_selection_overlaps_reserved(
    arena: &ENodeArena,
    node_id: ENodeId,
    target: &Path,
    allowed_binding: LocalDeclId,
    context: &BorrowContext<'_, Elaborated>,
) -> Option<Location> {
    let node = &arena[node_id];
    match &node.kind {
        NodeKind::LoadLocal(_) => None,
        NodeKind::Project(project) => place_selection_overlaps_reserved(
            arena,
            project.value,
            target,
            allowed_binding,
            context,
        ),
        NodeKind::StaticApply(app) if app.ty.returns_place() => {
            call_place_selection_overlaps_reserved(
                arena,
                None,
                &app.arguments,
                target,
                allowed_binding,
                context,
            )
        }
        NodeKind::FunctionApply(app) if app.ty.returns_place() => {
            evaluation_overlaps_reserved(arena, app.function, target, allowed_binding, context)
                .or_else(|| {
                    call_place_selection_overlaps_reserved(
                        arena,
                        None,
                        &app.arguments,
                        target,
                        allowed_binding,
                        context,
                    )
                })
        }
        NodeKind::CallDictionaryFunction(call) if call.ty.returns_place() => {
            call_place_selection_overlaps_reserved(
                arena,
                Some(call.dictionary),
                &call.arguments,
                target,
                allowed_binding,
                context,
            )
        }
        NodeKind::SubscriptApply(app) if app.ty.returns_place() => {
            call_place_selection_overlaps_reserved(
                arena,
                None,
                &app.arguments,
                target,
                allowed_binding,
                context,
            )
        }
        NodeKind::Block(block) => {
            let (tail, prefix) = block.body.split_last()?;
            prefix
                .iter()
                .copied()
                .find_map(|child| {
                    evaluation_overlaps_reserved(arena, child, target, allowed_binding, context)
                })
                .or_else(|| {
                    place_selection_overlaps_reserved(
                        arena,
                        *tail,
                        target,
                        allowed_binding,
                        context,
                    )
                })
        }
        // This form is uncommon as a nested place, but treating its source and body as ordinary
        // evaluations is conservative and preserves alias scopes.
        NodeKind::WithPlace(with) => {
            evaluation_overlaps_reserved(arena, with.place, target, allowed_binding, context)
                .or_else(|| {
                    evaluation_overlaps_reserved(
                        arena,
                        with.body,
                        target,
                        allowed_binding,
                        &context.with_alias(with.binding, with.place),
                    )
                })
        }
        NodeKind::FieldAccess(never)
        | NodeKind::TraitMethodApply(never)
        | NodeKind::GetTraitMethod(never)
        | NodeKind::GetTraitAssociatedConst(never)
        | NodeKind::GetTraitDictionary(never) => match *never {},
        _ => elaborated_child_node_ids(&node.kind)
            .into_iter()
            .find_map(|child| {
                evaluation_overlaps_reserved(arena, child, target, allowed_binding, context)
            }),
    }
}

fn call_place_selection_overlaps_reserved(
    arena: &ENodeArena,
    callee: Option<ENodeId>,
    arguments: &[CallArgument<Elaborated>],
    target: &Path,
    allowed_binding: LocalDeclId,
    context: &BorrowContext<'_, Elaborated>,
) -> Option<Location> {
    if let Some(callee) = callee
        && let Some(span) =
            evaluation_overlaps_reserved(arena, callee, target, allowed_binding, context)
    {
        return Some(span);
    }
    let base_index = addressor_place_base_argument_index(arena, arguments);
    if let Some(span) = mutable_argument_overlaps_reserved(
        arena,
        arguments,
        base_index,
        target,
        allowed_binding,
        context,
    ) {
        return Some(span);
    }
    arguments.iter().enumerate().find_map(|(index, argument)| {
        if Some(index) == base_index && elaborated_node_is_place_reference(arena, argument.value) {
            place_selection_overlaps_reserved(
                arena,
                argument.value,
                target,
                allowed_binding,
                context,
            )
        } else {
            evaluation_overlaps_reserved(arena, argument.value, target, allowed_binding, context)
        }
    })
}

/// Find the first forbidden source-level access to a reserved assignment destination.
/// A place is checked as a whole, rather than recursively checking its storage root, so proven
/// disjoint fields and literal array indices remain usable.
fn evaluation_overlaps_reserved(
    arena: &ENodeArena,
    node_id: ENodeId,
    target: &Path,
    allowed_binding: LocalDeclId,
    context: &BorrowContext<'_, Elaborated>,
) -> Option<Location> {
    let node = &arena[node_id];

    if elaborated_node_is_place_reference(arena, node_id) {
        if !place_is_rooted_in_binding(arena, node_id, allowed_binding, context)
            && Path::try_from_enode(arena, node_id, context)
                .is_some_and(|access| do_paths_overlap(&access, target))
        {
            return Some(node.span);
        }
        return place_selection_overlaps_reserved(arena, node_id, target, allowed_binding, context);
    }

    if let Some(arguments) = elaborated_call_arguments(&node.kind)
        && let Some(span) = mutable_argument_overlaps_reserved(
            arena,
            arguments,
            None,
            target,
            allowed_binding,
            context,
        )
    {
        return Some(span);
    }

    match &node.kind {
        NodeKind::WithPlace(with) => {
            evaluation_overlaps_reserved(arena, with.place, target, allowed_binding, context)
                .or_else(|| {
                    evaluation_overlaps_reserved(
                        arena,
                        with.body,
                        target,
                        allowed_binding,
                        &context.with_alias(with.binding, with.place),
                    )
                })
        }
        NodeKind::WithYielded(with) => {
            evaluation_overlaps_reserved(arena, with.accessor, target, allowed_binding, context)
                .or_else(|| {
                    evaluation_overlaps_reserved(
                        arena,
                        with.body,
                        target,
                        allowed_binding,
                        &context.with_alias(with.binding, with.accessor),
                    )
                })
        }
        NodeKind::Assign(assign) => {
            let destination_overlap =
                !place_is_rooted_in_binding(arena, assign.place, allowed_binding, context)
                    && Path::try_from_enode(arena, assign.place, context)
                        .is_some_and(|access| do_paths_overlap(&access, target));
            if destination_overlap {
                Some(arena[assign.place].span)
            } else {
                place_selection_overlaps_reserved(
                    arena,
                    assign.place,
                    target,
                    allowed_binding,
                    context,
                )
                .or_else(|| {
                    evaluation_overlaps_reserved(
                        arena,
                        assign.value,
                        target,
                        allowed_binding,
                        context,
                    )
                })
            }
        }
        NodeKind::StoreLocal(store) => {
            if do_paths_overlap(&Path::from_local(store.id), target) {
                Some(node.span)
            } else {
                evaluation_overlaps_reserved(arena, store.value, target, allowed_binding, context)
            }
        }
        NodeKind::TakeLocalValue(take) => {
            do_paths_overlap(&Path::from_local(take.id), target).then_some(node.span)
        }
        NodeKind::DropClosureEnv(drop) => {
            (!place_is_rooted_in_binding(arena, drop.target, allowed_binding, context)
                && Path::try_from_enode(arena, drop.target, context)
                    .is_some_and(|access| do_paths_overlap(&access, target)))
            .then_some(arena[drop.target].span)
        }
        NodeKind::DropSubscriptValue(drop) => {
            (!place_is_rooted_in_binding(arena, drop.target, allowed_binding, context)
                && Path::try_from_enode(arena, drop.target, context)
                    .is_some_and(|access| do_paths_overlap(&access, target)))
            .then_some(arena[drop.target].span)
        }
        NodeKind::DropValue(drop) => {
            (!place_is_rooted_in_binding(arena, drop.target, allowed_binding, context)
                && Path::try_from_enode(arena, drop.target, context)
                    .is_some_and(|access| do_paths_overlap(&access, target)))
            .then_some(arena[drop.target].span)
        }
        _ => elaborated_child_node_ids(&node.kind)
            .into_iter()
            .find_map(|child| {
                evaluation_overlaps_reserved(arena, child, target, allowed_binding, context)
            }),
    }
}

enum AliasUse {
    WhileSuspended,
    ReturnRoot,
}

/// Yield and overlap checks follow a held accessor to its receiver while its
/// frame stays open. An addressor return must stop at the frame.
fn stored_aliases(
    arena: &ENodeArena,
    root: ENodeId,
    locals: &LocalDecls<Elaborated>,
    usage: AliasUse,
) -> FxHashMap<LocalDeclId, ENodeId> {
    let mut aliases = FxHashMap::default();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        let kind = &arena[node].kind;
        if let NodeKind::StoreLocal(store) = kind
            && (matches!(locals[store.id].storage, LocalStorage::NonOwning)
                || (matches!(usage, AliasUse::WhileSuspended)
                    && matches!(locals[store.id].storage, LocalStorage::Accessor)))
        {
            aliases.insert(store.id, store.value);
        }
        pending.extend(elaborated_child_node_ids(kind));
    }
    aliases
}

pub fn check_elaborated_borrows(
    arena: &ENodeArena,
    node_id: ENodeId,
    locals: &LocalDecls<Elaborated>,
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    check_borrows_with_aliases(
        arena,
        node_id,
        locals,
        array_index_members(modules),
        &mut stored_aliases(arena, node_id, locals, AliasUse::WhileSuspended),
    )
}

// This traversal owns its active map and restores it between siblings. Read-only path queries
// borrow that map through AliasScope; nested write-footprint queries use overlays instead.
fn check_borrows_with_aliases(
    arena: &ENodeArena,
    node_id: ENodeId,
    locals: &LocalDecls<Elaborated>,
    array_index_members: [Option<FunctionId>; 2],
    aliases: &mut FxHashMap<LocalDeclId, ENodeId>,
) -> Result<(), InternalCompilationError> {
    let node = &arena[node_id];
    let binding = match &node.kind {
        NodeKind::WithPlace(node) => Some((node.binding, node.place, node.body, node.access)),
        NodeKind::WithYielded(node) => Some((node.binding, node.accessor, node.body, node.access)),
        _ => None,
    };
    if let Some((binding, source, body, access)) = binding {
        check_borrows_with_aliases(arena, source, locals, array_index_members, aliases)?;
        // Report a conflict between the actual arguments before attributing it
        // to selection of a potentially overlapping part of their receiver.
        let previous = aliases.insert(binding, source);
        let result = check_borrows_with_aliases(arena, body, locals, array_index_members, aliases);
        if let Some(previous) = previous {
            aliases.insert(binding, previous);
        } else {
            aliases.remove(&binding);
        }
        result?;
        let context = BorrowContext {
            array_index_members,
            aliases: AliasScope::Active(aliases),
            locals,
        };
        let mut targets = smallvec::SmallVec::<[(Path, Location); 4]>::new();
        let frame_owned = frame_owns_yield(arena, source, binding, locals);
        if access == PlaceAccess::Exclusive && !frame_owned {
            // None denotes a fresh value-rooted destination with no caller alias to reserve.
            // Unresolved provenance of an existing place instead produces Some(Path::unknown()).
            targets.extend(
                Path::try_from_enode(arena, source, &context)
                    .map(|path| (path, arena[source].span)),
            );
        }
        if matches!(node.kind, NodeKind::WithYielded(_))
            && super::elaborated_final_call(arena, source)
                .is_none_or(|call| call.result_convention != CallResultConvention::YIELDED_QUIETLY)
        {
            // A suspended frame retains all its mutable arguments, not just the receiver that
            // roots its yielded place. Addressor calls have already returned and retain no such
            // extra borrows. Reborrowing through the yielded binding itself remains legal.
            for arg in accessor_arguments(arena, source) {
                if arg.passing == ArgConvention::MutableRef {
                    targets.push((
                        Path::from_enode(arena, arg.value, &context),
                        arena[arg.value].span,
                    ));
                }
            }
        }
        let body_context = context.with_alias(binding, source);
        // Only a mutable selection has to keep its identity. A value operand
        // has already been settled, including a copy at its observation if
        // needed. A later write need not preserve the place it was read from.
        // The exclusive inputs of suspended members are independent of this.
        // A quiet member can still select part of its receiver.
        if !frame_owned
            && locals[binding].mut_ty != MutType::constant()
            && let Some(selected) = Path::try_from_enode(arena, source, &context)
            && let Some(access_span) =
                evaluation_moves_selection(arena, body, &selected, Some(binding), &body_context)
        {
            return Err(internal_compilation_error!(ExclusiveAccessOverlap {
                target_span: arena[source].span,
                access_span,
                scope_span: node.span,
            }));
        }
        for (target, target_span) in targets {
            if let Some(access_span) =
                evaluation_overlaps_reserved(arena, body, &target, binding, &body_context)
            {
                return Err(internal_compilation_error!(ExclusiveAccessOverlap {
                    target_span,
                    access_span,
                    scope_span: node.span,
                }));
            }
        }
        return Ok(());
    }
    let context = BorrowContext {
        array_index_members,
        aliases: AliasScope::Active(aliases),
        locals,
    };
    match &node.kind {
        NodeKind::FunctionApply(app) => {
            check_elaborated_arguments(&app.arguments, arena, arena[app.function].span, &context)?;
        }
        NodeKind::SubscriptApply(app) => {
            check_elaborated_arguments(&app.arguments, arena, node.span, &context)?;
        }
        NodeKind::StaticApply(app) => {
            check_elaborated_arguments(&app.arguments, arena, app.function_span, &context)?;
        }
        NodeKind::CallDictionaryFunction(call) => {
            check_elaborated_arguments(
                &call.arguments,
                arena,
                arena[call.dictionary].span,
                &context,
            )?;
        }
        _ => {}
    }
    for child in elaborated_child_node_ids(&node.kind) {
        check_borrows_with_aliases(arena, child, locals, array_index_members, aliases)?;
    }
    Ok(())
}

/// Validate the representation boundary shared by immediates and literal
/// patterns after all types and dictionaries have been elaborated.
pub fn check_elaborated_literal_invariants(
    arena: &ENodeArena,
    node_id: ENodeId,
    solver: &TraitSolver<'_>,
) -> Result<(), InternalCompilationError> {
    fn visit(
        arena: &ENodeArena,
        node_id: ENodeId,
        solver: &TraitSolver<'_>,
        visited: &mut FxHashSet<ENodeId>,
    ) -> Result<(), InternalCompilationError> {
        if !visited.insert(node_id) {
            return Ok(());
        }
        let node = &arena[node_id];
        if let NodeKind::Immediate(value) = &node.kind {
            // `LiteralNativeValue` is sealed behind the Rust-side `TrivialCopy`
            // bound, which is sufficient for a same-type native immediate even
            // in compiler-internal contexts that deliberately build a partial
            // std module without its normal language impl table.
            let inherently_trivial_native = value.native_type() == Some(node.ty);
            if !node.ty.is_constant()
                || !(inherently_trivial_native || solver.concrete_type_is_trivial_copy(node.ty))
            {
                let env = solver.qualified_name_env();
                return Err(internal_compilation_error!(Internal {
                    error: format!(
                        "HIR immediate has non-TrivialCopy type `{}`",
                        node.ty.format_with(&env)
                    ),
                    span: node.span,
                }));
            }
            if !literal_value_compatible_with_type(value, node.ty, solver, false) {
                let env = solver.qualified_name_env();
                return Err(internal_compilation_error!(Internal {
                    error: format!(
                        "HIR immediate payload `{value}` is incompatible with type `{}`",
                        node.ty.format_with(&env)
                    ),
                    span: node.span,
                }));
            }
        }
        if let NodeKind::Case(case) = &node.kind {
            let scrutinee_ty = arena[case.value].ty;
            if let Some((first, _)) = case.alternatives.first() {
                let variant_tags = first.as_variant_tag().is_some();
                if case
                    .alternatives
                    .iter()
                    .any(|(value, _)| value.as_variant_tag().is_some() != variant_tags)
                {
                    return Err(internal_compilation_error!(Internal {
                        error: "case alternatives mix variant-tag and ordinary literal patterns"
                            .to_string(),
                        span: node.span,
                    }));
                }
            }
            for (value, _) in &case.alternatives {
                if !literal_value_compatible_with_type(value, scrutinee_ty, solver, true) {
                    let env = solver.qualified_name_env();
                    return Err(internal_compilation_error!(Internal {
                        error: format!(
                            "case literal payload `{value}` is incompatible with scrutinee type `{}`",
                            scrutinee_ty.format_with(&env),
                        ),
                        span: node.span,
                    }));
                }
            }
        }
        for child in elaborated_child_node_ids(&node.kind) {
            visit(arena, child, solver, visited)?;
        }
        Ok(())
    }

    visit(arena, node_id, solver, &mut FxHashSet::default())
}

fn literal_value_compatible_with_type(
    value: &LiteralValue,
    ty: Type,
    solver: &TraitSolver<'_>,
    pattern: bool,
) -> bool {
    fn inner(
        value: &LiteralValue,
        ty: Type,
        solver: &TraitSolver<'_>,
        pattern: bool,
        active: &mut FxHashSet<Type>,
    ) -> bool {
        // Generic source HIR can retain the scrutinee type variable even when
        // constraints guarantee the concrete literal domain at instantiation.
        // The interpreter's fallible shape comparison remains the runtime
        // tripwire for an inconsistent instantiation.
        let kind = ty.data().clone();
        if pattern && matches!(&kind, TypeKind::Variable(_)) {
            return true;
        }
        if let TypeKind::Named(named) = &kind {
            if !active.insert(ty) {
                return false;
            }
            let shape = solver
                .type_def(named.def)
                .instantiated_shape_with_effects(&named.params, &named.effect_params);
            let result = inner(value, shape, solver, pattern, active);
            active.remove(&ty);
            return result;
        }
        match value {
            LiteralValue::Native(_) => {
                if pattern && value.as_primitive_ty::<StaticStr>().is_some() {
                    ty == string_type()
                } else if value.as_primitive_ty::<()>().is_some() {
                    matches!(&kind, TypeKind::Tuple(fields) if fields.is_empty())
                        || matches!(&kind, TypeKind::Record(fields) if fields.is_empty())
                        || value.native_type() == Some(ty)
                } else {
                    value.native_type() == Some(ty)
                }
            }
            LiteralValue::Tuple(values) => {
                if !active.insert(ty) {
                    return false;
                }
                let result = match kind {
                    TypeKind::Tuple(member_tys) => {
                        values.len() == member_tys.len()
                            && values.iter().zip(member_tys).all(|(value, member_ty)| {
                                inner(value, member_ty, solver, pattern, active)
                            })
                    }
                    TypeKind::Record(fields) => {
                        values.len() == fields.len()
                            && values.iter().zip(fields).all(|(value, (_, field_ty))| {
                                inner(value, field_ty, solver, pattern, active)
                            })
                    }
                    _ => false,
                };
                active.remove(&ty);
                result
            }
            LiteralValue::VariantTag(tag) => {
                pattern
                    && match kind {
                        TypeKind::Variant(variants) => {
                            variants.iter().any(|(candidate, _)| candidate == tag)
                        }
                        _ => false,
                    }
            }
        }
    }

    inner(value, ty, solver, pattern, &mut FxHashSet::default())
}

pub fn check_elaborated_yield_roots(
    arena: &ENodeArena,
    node_id: ENodeId,
    locals: &LocalDecls<Elaborated>,
    base_parameter: Option<LocalDeclId>,
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    let aliases = stored_aliases(arena, node_id, locals, AliasUse::WhileSuspended);
    try_for_each_in_place_scopes(
        arena,
        node_id,
        &BorrowContext::new(modules, &aliases, locals),
        &mut |node_id, context| match &arena[node_id].kind {
            NodeKind::Yield(value) => {
                check_elaborated_yield_root(arena, *value, base_parameter, context)
            }
            _ => Ok(()),
        },
    )
}

/// Calls `check` on each node under `node_id`, with the places that the bindings around it
/// bind as their aliases.
fn try_for_each_in_place_scopes(
    arena: &ENodeArena,
    node_id: ENodeId,
    context: &BorrowContext<'_, Elaborated>,
    check: &mut impl FnMut(
        ENodeId,
        &BorrowContext<'_, Elaborated>,
    ) -> Result<(), InternalCompilationError>,
) -> Result<(), InternalCompilationError> {
    check(node_id, context)?;
    if let NodeKind::WithPlace(with) = &arena[node_id].kind {
        try_for_each_in_place_scopes(arena, with.place, context, check)?;
        return try_for_each_in_place_scopes(
            arena,
            with.body,
            &context.with_alias(with.binding, with.place),
            check,
        );
    }
    for child in elaborated_child_node_ids(&arena[node_id].kind) {
        try_for_each_in_place_scopes(arena, child, context, check)?;
    }
    Ok(())
}

fn check_elaborated_yield_root(
    arena: &ENodeArena,
    node_id: ENodeId,
    base_parameter: Option<LocalDeclId>,
    context: &BorrowContext<'_, Elaborated>,
) -> Result<(), InternalCompilationError> {
    if arena[node_id].ty == Type::never() {
        return Ok(());
    }
    // Inference already ruled out plain values. A place reached through a yielding
    // member becomes a value when elaboration closes that access.
    if !elaborated_node_is_place_reference(arena, node_id) {
        return Err(internal_compilation_error!(InvalidYield {
            kind: InvalidYieldKind::NestedWritableYield,
            span: arena[node_id].span,
        }));
    }
    // The caller protects the receiver. Everything else must live in the suspended frame.
    let root = match Path::try_from_enode(arena, node_id, context) {
        Some(Path {
            variable: Some(root),
            ..
        }) if Some(root) == base_parameter || context.locals[root].owns_storage() => root,
        _ => {
            return Err(internal_compilation_error!(InvalidYield {
                kind: InvalidYieldKind::NotAccessorOwned,
                span: arena[node_id].span,
            }));
        }
    };
    // A block of the operand passes on the place of its tail, but its own locals end with it.
    if elaborated_node_declares_local(arena, node_id, root) {
        return Err(internal_compilation_error!(InvalidYield {
            kind: InvalidYieldKind::RootDeclaredInOperand,
            span: arena[node_id].span,
        }));
    }
    Ok(())
}

/// The local that the place which the elaborated `node_id` gives is rooted in, if it is known:
/// the binding of an accessor that yields is such a root.
pub(crate) fn elaborated_place_root(
    arena: &ENodeArena,
    node_id: ENodeId,
    modules: &Modules,
) -> Option<LocalDeclId> {
    let aliases = FxHashMap::default();
    Path::try_from_enode(
        arena,
        node_id,
        &BorrowContext::new(modules, &aliases, &LocalDecls::default()),
    )?
    .variable
}

/// Whether a block within a node declares `local`.
pub(super) fn elaborated_node_declares_local(
    arena: &ENodeArena,
    node_id: ENodeId,
    local: LocalDeclId,
) -> bool {
    let kind = &arena[node_id].kind;
    if let NodeKind::Block(block) = kind
        && block.cleanup.contains(&local)
    {
        return true;
    }
    elaborated_child_node_ids(kind)
        .into_iter()
        .any(|child| elaborated_node_declares_local(arena, child, local))
}

pub fn check_elaborated_place_return_roots(
    arena: &ENodeArena,
    node_id: ENodeId,
    locals: &LocalDecls<Elaborated>,
    base_parameter: Option<LocalDeclId>,
    subject: SubscriptDefinitionSubject,
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    let aliases = stored_aliases(arena, node_id, locals, AliasUse::ReturnRoot);
    try_for_each_in_place_scopes(
        arena,
        node_id,
        &BorrowContext::new(modules, &aliases, locals),
        &mut |node_id, context| match &arena[node_id].kind {
            NodeKind::Return(value) => {
                check_elaborated_place_return_root(arena, *value, base_parameter, subject, context)
            }
            _ => Ok(()),
        },
    )
}

fn check_elaborated_place_return_root(
    arena: &ENodeArena,
    node_id: ENodeId,
    base_parameter: Option<LocalDeclId>,
    subject: SubscriptDefinitionSubject,
    context: &BorrowContext<'_, Elaborated>,
) -> Result<(), InternalCompilationError> {
    if arena[node_id].ty == Type::never() {
        return Ok(());
    }
    // Inference let a field through that might be a place; once resolved, it may be an accessor.
    if !elaborated_node_is_place_reference(arena, node_id) {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject,
            kind: InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
            span: arena[node_id].span,
        }));
    }
    let Some(Path {
        variable: Some(root),
        ..
    }) = Path::try_from_enode(arena, node_id, context)
    else {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject,
            kind: InvalidSubscriptDefinitionKind::AddressorReturnMustBeCallerRooted,
            span: arena[node_id].span,
        }));
    };
    // The base is in the caller's storage whatever its type, so the place may be the whole of it;
    // inference requires a place that is written through to be mutable.
    if Some(root) == base_parameter {
        return Ok(());
    }
    Err(internal_compilation_error!(InvalidSubscriptDefinition {
        subject,
        kind: InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
        span: arena[node_id].span,
    }))
}

pub(super) fn elaborated_child_node_ids(kind: &NodeKind<Elaborated>) -> SVec4<ENodeId> {
    use NodeKind::*;
    match kind {
        Immediate(_)
        | Uninit
        | GetFunction(_)
        | GetSubscript(_)
        | LoadDictionary(_)
        | LoadSubscriptEvidence(_)
        | LoadVariantPayloadStorageEvidence(_)
        | TakeLocalValue(_)
        | LoadLocal(_)
        | CheckCallDepth
        | CheckFuel
        | Continue(_) => smallvec![],
        GetDictionary(dictionary) => dictionary.captures.iter().copied().collect(),
        BuildClosure(build) => once(build.function)
            .chain(build.dictionary_captures.iter().copied())
            .chain(build.captures.iter().copied())
            .chain(build.captures_value_dictionary)
            .collect(),
        BuildSubscriptValue(build) => once(build.subscript)
            .chain(build.evidence_captures.iter().copied())
            .collect(),
        FunctionApply(app) => once(app.function)
            .chain(app.arguments.iter().map(|argument| argument.value))
            .collect(),
        SubscriptApply(app) => once(app.subscript)
            .chain(app.arguments.iter().map(|argument| argument.value))
            .collect(),
        StaticApply(app) => app
            .extra_arguments
            .iter()
            .copied()
            .chain(app.arguments.iter().map(|argument| argument.value))
            .collect(),
        CallDictionaryFunction(call) => once(call.dictionary)
            .chain(call.arguments.iter().map(|argument| argument.value))
            .collect(),
        CloneClosureEnv(operation) => smallvec![operation.source],
        DropClosureEnv(operation) => smallvec![operation.target],
        CloneSubscriptValue(operation) => smallvec![operation.source],
        DropSubscriptValue(operation) => smallvec![operation.target],
        CloneValue(operation) => smallvec![operation.source],
        DropValue(operation) => smallvec![operation.target],
        GetDictionaryFunction(operation) => smallvec![operation.dictionary],
        StoreLocal(store) => smallvec![store.value],
        Return(value) | Yield(value) => smallvec![*value],
        WithYielded(with) => smallvec![with.accessor, with.body],
        WithPlace(with) => smallvec![with.place, with.body],
        Block(block) => block.body.iter().copied().collect(),
        Assign(assign) => smallvec![assign.place, assign.value],
        Tuple(values) | Record(values) | Array(values) => values.iter().copied().collect(),
        Project(project) => smallvec![project.value],
        Variant(variant) => smallvec![variant.payload],
        Case(case) => once(case.value)
            .chain(case.alternatives.iter().map(|(_, value)| *value))
            .chain(once(case.default))
            .collect(),
        Loop(r#loop) => smallvec![r#loop.body],
        Break(r#break) => smallvec![r#break.value],
        WithChain(never) => match *never {},
        FieldAccess(never)
        | TraitMethodApply(never)
        | GetTraitMethod(never)
        | GetTraitAssociatedConst(never)
        | GetTraitDictionary(never)
        | GetVariantPayloadStorage(never) => match *never {},
    }
}

#[cfg(test)]
mod tests {
    use std::array::from_fn;

    use super::*;
    use crate::{
        FxHashMap,
        compiler::CompilerSession,
        containers::b,
        hir::{Case, ENode, GetDictionary, value::LiteralValue},
        module::{CurrentTypeItems, LocalImplId, ModuleId, PendingFunctionCollector, TraitImplId},
        std::string::{StaticStr, string_type},
        types::{
            effects::EffType,
            trait_solver::{CurrentProjectionSubscriptTypes, TraitSolver},
            r#type::Type,
        },
    };

    #[test]
    fn elaborated_dictionary_captures_are_child_nodes() {
        let mut arena = ENodeArena::default();
        let capture = arena.alloc(ENode::new(
            NodeKind::Uninit,
            Type::unit(),
            EffType::empty(),
            Location::new_synthesized(),
        ));
        let kind = NodeKind::GetDictionary(GetDictionary {
            dictionary: TraitImplId::new(ModuleId::new(0), LocalImplId::new(0)),
            ty_args: Box::new([]),
            captures: vec![capture],
        });

        assert_eq!(elaborated_child_node_ids(&kind).as_slice(), &[capture]);
    }

    #[test]
    fn receiverless_yielded_provenance_is_unknown_in_both_phases() {
        use crate::{
            hir::{CallArgument, FunctionApplication, LoadLocal, Node},
            types::r#type::{CallImplType, CallResultConvention, FnType},
        };

        fn exercise<P: HirPhase>() -> (NodeArena<P>, NodeId<P>) {
            let mut arena = NodeArena::default();
            let span = Location::new_synthesized();
            let ty = FnType::new_by_val([], Type::primitive::<isize>(), EffType::empty());
            let callee = arena.alloc(Node::new(
                NodeKind::LoadLocal(LoadLocal {
                    id: LocalDeclId::new(0),
                }),
                Type::function_type(ty.clone()),
                EffType::empty(),
                span,
            ));
            let call = arena.alloc(Node::new(
                NodeKind::FunctionApply(b(FunctionApplication {
                    function: callee,
                    arguments: Vec::new(),
                    ty: CallImplType::new(ty, CallResultConvention::YIELDED_ONCE),
                })),
                Type::primitive::<isize>(),
                EffType::empty(),
                span,
            ));
            (arena, call)
        }

        let modules = Modules::default();
        let aliases = FxHashMap::default();
        let locals = LocalDecls::default();
        let context = BorrowContext::new(&modules, &aliases, &locals);
        let (arena, call) = exercise::<Unelaborated>();
        let path = Path::try_from_node(&arena, call, &context).expect("borrow provenance");
        assert!(do_paths_overlap(
            &path,
            &Path::from_local(LocalDeclId::new(42))
        ));

        let (mut arena, call) = exercise::<Elaborated>();
        let binding = LocalDeclId::new(1);
        let load = arena.alloc(ENode::new(
            NodeKind::LoadLocal(LoadLocal { id: binding }),
            Type::primitive::<isize>(),
            EffType::empty(),
            Location::new_synthesized(),
        ));
        let aliases = FxHashMap::from_iter([(binding, call)]);
        let locals = LocalDecls::default();
        let context = BorrowContext::new(&modules, &aliases, &locals);
        let arguments: [_; 2] = from_fn(|_| CallArgument {
            value: load,
            passing: ArgConvention::MutableRef,
        });
        assert!(
            check_elaborated_arguments(&arguments, &arena, Location::new_synthesized(), &context)
                .is_err()
        );
    }

    #[test]
    fn an_alias_without_resolvable_provenance_is_not_an_independent_root() {
        use crate::hir::{CallArgument, ENode, LoadLocal, Node};
        let span = Location::new_synthesized();
        let modules = Modules::default();
        let binding = LocalDeclId::new(0);
        let mut arena = NodeArena::default();
        let temporary = arena.alloc(Node::new(
            NodeKind::Uninit,
            Type::unit(),
            EffType::empty(),
            span,
        ));
        let load = arena.alloc(Node::new(
            NodeKind::LoadLocal(LoadLocal { id: binding }),
            Type::unit(),
            EffType::empty(),
            span,
        ));
        let aliases = FxHashMap::from_iter([(binding, temporary)]);
        let locals = LocalDecls::default();
        let context = BorrowContext::new(&modules, &aliases, &locals);
        let path = Path::try_from_node(&arena, load, &context).expect("alias provenance");
        assert!(do_paths_overlap(
            &path,
            &Path::from_local(LocalDeclId::new(42))
        ));

        let mut arena = ENodeArena::default();
        let temporary = arena.alloc(ENode::new(
            NodeKind::Uninit,
            Type::unit(),
            EffType::empty(),
            span,
        ));
        let load = arena.alloc(ENode::new(
            NodeKind::LoadLocal(LoadLocal { id: binding }),
            Type::unit(),
            EffType::empty(),
            span,
        ));
        let aliases = FxHashMap::from_iter([(binding, temporary)]);
        let locals = LocalDecls::default();
        let context = BorrowContext::new(&modules, &aliases, &locals);
        // The checker neither asserts nor drops unknown paths from its mutable-argument census.
        let arguments: [_; 2] = from_fn(|_| CallArgument {
            value: load,
            passing: ArgConvention::MutableRef,
        });
        assert!(check_elaborated_arguments(&arguments, &arena, span, &context).is_err());
    }

    fn with_std_solver(result: impl FnOnce(&TraitSolver<'_>)) {
        let session = CompilerSession::new();
        let module = session.std_module();
        let module_env = session.module_env();
        let mut impls = module.impls.clone();
        let mut deps = FxHashSet::default();
        let current_def_table = Default::default();
        let solver = TraitSolver::new(
            CurrentTypeItems::new_from_module(module),
            &mut impls,
            &current_def_table,
            &mut deps,
            CurrentProjectionSubscriptTypes::empty(),
            PendingFunctionCollector::new(0),
            module_env.modules,
        );
        result(&solver);
    }

    #[test]
    fn final_hir_rejects_owned_string_immediate() {
        let span = Location::new_synthesized();
        let mut arena = ENodeArena::default();
        let root = arena.alloc(ENode::new(
            NodeKind::Immediate(LiteralValue::new_native(StaticStr::new("hello"))),
            string_type(),
            EffType::empty(),
            span,
        ));

        with_std_solver(|solver| {
            assert!(check_elaborated_literal_invariants(&arena, root, solver).is_err());
        });
    }

    #[test]
    fn final_hir_rejects_pattern_with_incompatible_representation() {
        let span = Location::new_synthesized();
        let mut arena = ENodeArena::default();
        let scrutinee = arena.alloc(ENode::new(
            NodeKind::Immediate(LiteralValue::new_native(1isize)),
            Type::primitive::<isize>(),
            EffType::empty(),
            span,
        ));
        let branch = arena.alloc(ENode::new(
            NodeKind::Immediate(LiteralValue::new_native(())),
            Type::unit(),
            EffType::empty(),
            span,
        ));
        let root = arena.alloc(ENode::new(
            NodeKind::Case(b(Case {
                value: scrutinee,
                alternatives: vec![(
                    LiteralValue::new_native(StaticStr::new("not an int")),
                    branch,
                )],
                default: branch,
            })),
            Type::unit(),
            EffType::empty(),
            span,
        ));

        with_std_solver(|solver| {
            assert!(check_elaborated_literal_invariants(&arena, root, solver).is_err());
        });
    }
}
