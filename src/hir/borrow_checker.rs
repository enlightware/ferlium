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
        PendingAssignment, PlaceAccess, StaticCalleeMetadata, Unelaborated, WithPlace,
        addressor_place_base_argument_index, assignment::destination_scopes,
        elaborated_node_is_place_reference, function::ArgConvention, node_is_place_reference,
        value::LiteralValue,
    },
    internal_compilation_error,
    module::{FunctionId, LocalDeclId, LocalDecls, id::Id},
    std::{
        STD_MODULE_ID,
        string::{StaticStr, string_type},
    },
    types::{
        mutability::MutType,
        trait_solver::TraitSolver,
        r#type::{Type, TypeKind},
        type_like::TypeLike,
    },
};

enum PathPart {
    Projection(usize),
    IndexStatic(usize),
    /// An unknown selection within the receiver; later fields cannot prove disjointness.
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
    pub fn new(modules: &Modules, aliases: &'a FxHashMap<LocalDeclId, NodeId<P>>) -> Self {
        Self {
            array_index_members: array_index_members(modules),
            aliases: AliasScope::Active(aliases),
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
            aliases: AliasScope::Binding {
                binding,
                source,
                parent: &self.aliases,
            },
        }
    }
}

/// A path to a place in memory.
struct Path {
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

impl Path {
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
    fn try_from_node(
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
            LoadLocal(node) => match context.aliases.get(node.id) {
                Some(source) => match Self::provenance(arena, source, context) {
                    // A binding of storage that its source creates, such as what an accessor
                    // gives of a temporary receiver, owns that storage, as lowering stores it in
                    // a local: it is a root of its own, which other uses of the binding overlap.
                    Provenance::Fresh => Provenance::Path(Self::from_local(node.id)),
                    provenance => provenance,
                },
                None => Provenance::Path(Self::from_local(node.id)),
            },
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
        PathPart::OpaqueProjection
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

/// Whether evaluating `node_id` may write a place overlapping `observed`.
///
/// Calls can only mutate caller storage through `MutableRef` arguments. Direct assignments and
/// ownership operations name their destination storage in HIR. Walking those operations gives
/// call-lifetime planning the local write footprint that ordinary effect types intentionally do
/// not carry. Keep this query on unelaborated HIR: both type inference and final HIR elaboration
/// need to make the same semantic snapshot decision from the original argument expressions.
///
/// It is [`node_writes_path`] over every node, each in the context that [`any_scoped_child`]
/// gives it; a walk that also follows evaluation order reuses both.
fn evaluation_may_write_path(
    arena: &NodeArena,
    node_id: NodeId,
    observed: &Path,
    context: &BorrowContext<'_>,
) -> bool {
    node_writes_path(arena, node_id, observed, context)
        || any_scoped_child(arena, node_id, context, &mut |child, context| {
            evaluation_may_write_path(arena, child, observed, context)
        })
}

/// Whether `node_id` itself, not one of its children, writes a place overlapping `observed`: the
/// one list of the forms that write.
fn node_writes_path(
    arena: &NodeArena,
    node_id: NodeId,
    observed: &Path,
    context: &BorrowContext<'_>,
) -> bool {
    let overlaps = |written: Option<Path>| {
        // A place-shaped target without a caller-storage path is rooted in a temporary and cannot
        // alias `observed`.
        written.is_some_and(|written| do_paths_overlap(&written, observed))
    };
    let kind = &arena[node_id].kind;
    let writes = match kind {
        // Yielded calls are not directly usable places; the `WithYielded` around them supplies the
        // scoped binding. Provenance analysis also understands their accessor source.
        NodeKind::Assign(assign) => {
            node_is_place_reference(arena, assign.place)
                && overlaps(Path::try_from_node(arena, assign.place, context))
        }
        NodeKind::StoreLocal(store) => overlaps(Some(Path::from_local(store.id))),
        NodeKind::TakeLocalValue(take) => overlaps(Some(Path::from_local(take.id))),
        NodeKind::DropClosureEnv(drop) => {
            node_is_place_reference(arena, drop.target)
                && overlaps(Path::try_from_node(arena, drop.target, context))
        }
        NodeKind::DropSubscriptValue(drop) => {
            node_is_place_reference(arena, drop.target)
                && overlaps(Path::try_from_node(arena, drop.target, context))
        }
        _ => false,
    };
    writes
        || call_arguments(kind).is_some_and(|arguments| {
            arguments.iter().any(|argument| {
                argument.passing == ArgConvention::MutableRef
                    && overlaps(Path::try_from_node(arena, argument.value, context))
            })
        })
}

/// Visits the children of `node_id` in evaluation order, each with the context of the bindings
/// under which it is evaluated, until `visit` returns true; returns whether it did.
///
/// A `WithPlace` or `WithYielded` evaluates its body under its binding. A source assignment that
/// inference has not lowered yet evaluates its destination, then, unless the destination
/// diverges, its right-hand side, then its update, which writes through a binding that stands for
/// the destination: lowering opens the update inside the scopes that the destination opens, so
/// there the binding stands for the place that they give, under their bindings
/// ([`destination_scopes`]). Within the destination, the inputs that lowering captures come
/// before the right-hand side and its opening after it.
fn any_scoped_child(
    arena: &NodeArena,
    node_id: NodeId,
    context: &BorrowContext<'_>,
    visit: &mut dyn FnMut(NodeId, &BorrowContext<'_>) -> bool,
) -> bool {
    match &arena[node_id].kind {
        NodeKind::WithPlace(node) => {
            visit(node.place, context)
                || visit(node.body, &context.with_alias(node.binding, node.place))
        }
        NodeKind::WithYielded(node) => {
            visit(node.accessor, context)
                || visit(node.body, &context.with_alias(node.binding, node.accessor))
        }
        NodeKind::PendingAssignment(plan) => match plan.as_ref() {
            PendingAssignment::Update {
                destination,
                rhs,
                update,
                ..
            } => {
                if visit(*destination, context) {
                    return true;
                }
                // A destination that diverges never reaches the right-hand side.
                if arena[*destination].ty == Type::never() {
                    return false;
                }
                if visit(*rhs, context) {
                    return true;
                }
                let Some((binding, body)) = update else {
                    return false;
                };
                let (scopes, place) = destination_scopes(arena, *destination);
                visit_under_scopes(&scopes, context, &mut |context| {
                    visit(*body, &context.with_alias(*binding, place))
                })
            }
            PendingAssignment::DivergingInputs { .. } => arena[node_id]
                .kind
                .child_node_ids()
                .into_iter()
                .any(|child| visit(child, context)),
        },
        kind => kind
            .child_node_ids()
            .into_iter()
            .any(|child| visit(child, context)),
    }
}

/// Calls `visit` with `context` under the bindings of `scopes`, outermost first.
fn visit_under_scopes(
    scopes: &[(LocalDeclId, NodeId)],
    context: &BorrowContext<'_>,
    visit: &mut dyn FnMut(&BorrowContext<'_>) -> bool,
) -> bool {
    match scopes.split_first() {
        Some(((binding, source), rest)) => {
            visit_under_scopes(rest, &context.with_alias(*binding, *source), visit)
        }
        None => visit(context),
    }
}

/// Whether the binding of `node` is a snapshot of its place, taken where it opens.
///
/// A binding that is only read stands for the value that its place has there. That is the place
/// itself, unless the body may write it. Type inference asks for the `Value` of the snapshots
/// that elaboration makes, so both decide here.
pub(crate) fn bound_place_needs_snapshot(
    arena: &NodeArena,
    node: &WithPlace,
    binding_mut_ty: MutType,
    context: &BorrowContext<'_>,
) -> bool {
    binding_mut_ty == MutType::constant()
        && Path::try_from_node(arena, node.place, context)
            .is_some_and(|observed| evaluation_may_write_path(arena, node.body, &observed, context))
}

/// Which arguments of a call are snapshotted where they are evaluated.
///
/// Type inference asks for the `Value` of the snapshots that elaboration makes, so both decide
/// here.
pub(crate) struct ArgumentSnapshots {
    /// For each argument, whether it is snapshotted.
    pub needed: Vec<bool>,
    /// The base of the returned place, if the call returns one: the argument that the place is
    /// within.
    pub base: Option<usize>,
    /// The base of the returned place and the mutable argument that it overlaps, if it does. The
    /// base stays rooted in the caller's storage, so it cannot be snapshotted: it is an error.
    pub base_overlap: Option<(usize, usize)>,
}

/// Decides which by-value arguments are snapshotted: those that a later argument may write while
/// it is evaluated, and those that overlap a mutable argument. `returns_place` tells that the
/// call returns a place, which is rooted in the caller's storage: its base is not snapshotted.
pub(crate) fn argument_snapshots(
    arena: &NodeArena,
    arguments: &[CallArgument],
    returns_place: bool,
    context: &BorrowContext<'_>,
) -> ArgumentSnapshots {
    let base = returns_place.then(|| {
        addressor_place_base_argument_index(arena, arguments)
            .expect("addressor-place application should have a base argument")
    });
    let mut needed = vec![false; arguments.len()];
    let mut base_overlap = None;
    for (let_index, mutable_index) in let_arguments_overlapping_mutable(arena, arguments, context) {
        if base == Some(let_index) {
            base_overlap.get_or_insert((let_index, mutable_index));
        } else {
            needed[let_index] = true;
        }
    }
    for (let_index, _) in let_arguments_overlapping_later_argument_writes(arena, arguments, context)
    {
        if base != Some(let_index) {
            needed[let_index] = true;
        }
    }
    ArgumentSnapshots {
        needed,
        base,
        base_overlap,
    }
}

/// Return each `Let` place whose observed value may be changed while a later argument is
/// evaluated.
///
/// The pair contains `(let_argument_index, writing_argument_index)`. This is distinct from the
/// simultaneous `Let`/`MutableRef` conflict checked below: the write happens before the outer call,
/// but after the earlier argument's source-level evaluation point. The earlier value therefore
/// needs a snapshot at that point.
fn let_arguments_overlapping_later_argument_writes(
    arena: &NodeArena,
    arguments: &[CallArgument],
    context: &BorrowContext<'_>,
) -> Vec<(usize, usize)> {
    arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| {
            argument.passing.is_read_only()
                && node_is_place_reference(arena, argument.value)
                && !matches!(arena[argument.value].kind, NodeKind::GetTraitMethod(_))
        })
        .filter_map(|(let_index, argument)| {
            Path::try_from_node(arena, argument.value, context)
                .map(|observed| (let_index, observed))
        })
        .flat_map(|(let_index, observed)| {
            arguments
                .iter()
                .enumerate()
                .skip(let_index + 1)
                .filter(move |(_, later)| {
                    evaluation_may_write_path(arena, later.value, &observed, context)
                })
                .map(move |(writing_index, _)| (let_index, writing_index))
        })
        .collect()
}

/// Whether evaluating or passing any argument may modify the function place observed before them.
///
/// A first-class callee follows the same left-to-right rule as a leading `Let` argument: its value
/// is selected before argument evaluation starts. If a later argument writes the same place, or is
/// passed as an overlapping `MutableRef`, elaboration must snapshot the function value at that
/// point rather than leave the call borrowing storage whose contents may change.
pub(crate) fn callee_overlaps_argument_writes(
    arena: &NodeArena,
    callee: NodeId,
    arguments: &[CallArgument],
    context: &BorrowContext<'_>,
) -> bool {
    // A yielded accessor is not a callable place until its WithYielded driver binds the result.
    if !node_is_place_reference(arena, callee) {
        return false;
    }
    let Some(observed) = Path::try_from_node(arena, callee, context) else {
        return false;
    };

    arguments.iter().any(|argument| {
        evaluation_may_write_path(arena, argument.value, &observed, context)
            || argument.passing == ArgConvention::MutableRef
                && Path::try_from_node(arena, argument.value, context)
                    .is_some_and(|written| do_paths_overlap(&written, &observed))
    })
}

/// Returns whether the two nodes' path to memory are overlapping.
/// This assumes the nodes are path in the first place.
fn do_paths_overlap(a: &Path, b: &Path) -> bool {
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

/// Return each immutable argument whose place overlaps an exclusive mutable argument.
///
/// The pair contains `(let_argument_index, mutable_argument_index)`. Multiple immutable
/// accesses may share a place; only immutable/mutable conflicts require a snapshot.
///
/// An argument that is not caller storage cannot overlap caller storage, and is skipped.
fn let_arguments_overlapping_mutable(
    arena: &NodeArena,
    arguments: &[CallArgument],
    context: &BorrowContext<'_>,
) -> Vec<(usize, usize)> {
    let mutable_paths = arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| argument.passing == ArgConvention::MutableRef)
        .filter_map(|(index, argument)| {
            Path::try_from_node(arena, argument.value, context).map(|path| (index, path))
        })
        .collect::<Vec<_>>();

    arguments
        .iter()
        .enumerate()
        .filter(|(_, argument)| {
            argument.passing.is_read_only()
                && node_is_place_reference(arena, argument.value)
                // A generic trait method is place-like for dictionary dispatch, but the
                // method value is metadata rather than aliasable source storage.
                && !matches!(arena[argument.value].kind, NodeKind::GetTraitMethod(_))
        })
        .filter_map(|(let_index, argument)| {
            Path::try_from_node(arena, argument.value, context).map(|path| (let_index, path))
        })
        .flat_map(|(let_index, let_path)| {
            mutable_paths
                .iter()
                .filter(move |(_, mutable_path)| do_paths_overlap(&let_path, mutable_path))
                .map(move |(mutable_index, _)| (let_index, *mutable_index))
        })
        .collect()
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
            LoadLocal(node) => match context.aliases.get(node.id) {
                Some(source) => {
                    Some(Self::try_from_enode(arena, source, context).unwrap_or_else(Self::unknown))
                }
                None => Some(Self::from_local(node.id)),
            },
            FieldAccess(never)
            | TraitMethodApply(never)
            | GetTraitMethod(never)
            | GetTraitAssociatedConst(never)
            | GetTraitDictionary(never)
            | PendingAssignment(never)
            | PendingArgument(never) => match *never {},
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
        PathPart::OpaqueProjection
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
    Ok(())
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

pub fn check_elaborated_borrows(
    arena: &ENodeArena,
    node_id: ENodeId,
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    check_borrows_with_aliases(
        arena,
        node_id,
        array_index_members(modules),
        &mut FxHashMap::default(),
    )
}

// This traversal owns its active map and restores it between siblings. Read-only path queries
// borrow that map through AliasScope; nested write-footprint queries use overlays instead.
fn check_borrows_with_aliases(
    arena: &ENodeArena,
    node_id: ENodeId,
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
        check_borrows_with_aliases(arena, source, array_index_members, aliases)?;
        let context = BorrowContext {
            array_index_members,
            aliases: AliasScope::Active(aliases),
        };
        let mut targets = smallvec::SmallVec::<[(Path, Location); 4]>::new();
        if access == PlaceAccess::Exclusive {
            // None denotes a fresh value-rooted destination with no caller alias to reserve.
            // Unresolved provenance of an existing place instead produces Some(Path::unknown()).
            targets.extend(
                Path::try_from_enode(arena, source, &context)
                    .map(|path| (path, arena[source].span)),
            );
        }
        if matches!(node.kind, NodeKind::WithYielded(_)) {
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
        let previous = aliases.insert(binding, source);
        let result = check_borrows_with_aliases(arena, body, array_index_members, aliases);
        if let Some(previous) = previous {
            aliases.insert(binding, previous);
        } else {
            aliases.remove(&binding);
        }
        return result;
    }
    let context = BorrowContext {
        array_index_members,
        aliases: AliasScope::Active(aliases),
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
        check_borrows_with_aliases(arena, child, array_index_members, aliases)?;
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
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    let aliases = FxHashMap::default();
    try_for_each_in_place_scopes(
        arena,
        node_id,
        &BorrowContext::new(modules, &aliases),
        &mut |node_id, context| match &arena[node_id].kind {
            NodeKind::Yield(value) => check_elaborated_yield_root(arena, *value, locals, context),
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
    locals: &LocalDecls<Elaborated>,
    context: &BorrowContext<'_, Elaborated>,
) -> Result<(), InternalCompilationError> {
    if arena[node_id].ty == Type::never() {
        return Ok(());
    }
    // Inference let a field through that might be a place; once resolved, it may be an accessor.
    if !elaborated_node_is_place_reference(arena, node_id) {
        return Err(internal_compilation_error!(InvalidYield {
            kind: InvalidYieldKind::NotAPlace,
            span: arena[node_id].span,
        }));
    }
    // A yielded place belongs to storage that the accessor owns: it is that storage or a place
    // within it, however it is reached.
    let root = match Path::try_from_enode(arena, node_id, context) {
        Some(Path {
            variable: Some(root),
            ..
        }) if locals.get(root).is_some_and(|local| local.owns_storage()) => root,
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

/// Whether a block within a node declares `local`.
fn elaborated_node_declares_local(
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
    base_parameter: Option<LocalDeclId>,
    subject: SubscriptDefinitionSubject,
    modules: &Modules,
) -> Result<(), InternalCompilationError> {
    let aliases = FxHashMap::default();
    try_for_each_in_place_scopes(
        arena,
        node_id,
        &BorrowContext::new(modules, &aliases),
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
        PendingAssignment(never) | PendingArgument(never) => match *never {},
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
        let context = BorrowContext::new(&modules, &aliases);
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
        let context = BorrowContext::new(&modules, &aliases);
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
        let context = BorrowContext::new(&modules, &aliases);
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
        let context = BorrowContext::new(&modules, &aliases);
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
