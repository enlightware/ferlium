// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

pub(crate) mod argument;
pub(crate) mod assignment;
pub(crate) mod borrow_checker;
pub(crate) mod dictionary;
pub(crate) mod elaboration;
pub(crate) mod emit_associated_consts;
pub(crate) mod emit_expr;
pub(crate) mod emit_functions;
pub(crate) mod emit_hir;
pub(crate) mod emit_subscripts;
pub(crate) mod emit_value_impl;
pub mod function;
pub(crate) mod hir_syn;
mod impl_schedule;
pub mod interpreter;
pub(crate) mod r#match;
mod native_addressors;
pub mod native_functions;
mod native_variants;
pub(crate) mod recursion;
pub(crate) mod trait_defaults;
pub mod value;
pub(crate) mod value_dispatch;

#[doc(hidden)]
pub mod test_support {
    pub use crate::hir::emit_hir::{EmitModuleFrom, emit_module};
}

use std::fmt;

use derive_new::new;
use enum_as_inner::EnumAsInner;
use indexmap::IndexMap;
use la_arena::{Arena, Idx};
use ustr::Ustr;

use crate::{
    Location,
    ast::{self, UnnamedArg},
    containers::{B, SVec2, SVec4},
    define_id_type,
    format::FormatWith,
    hir::{
        dictionary::DictionariesReq,
        function::{ArgConvention, CallArgConventionMetadata},
        value::{LiteralValue, VariantPayloadStorage},
    },
    module::{
        DeferredLocalStorage, EvidenceBindingId, FunctionId, LocalCloneMetadata, LocalDecl,
        LocalDeclId, LocalStorage, ModuleEnv, PendingLocalClone, PendingLocalDrop,
        PendingTakeLocalValueMode, ProjectionIndex, ResolvedLocalClone, ResolvedLocalDrop,
        ResolvedTakeLocalValueMode, SubscriptId, SubscriptMemberKind, TakeLocalValueModeMetadata,
        TraitId, TraitImplId, id::Id,
    },
    types::{
        effects::EffType,
        mutability::MutType,
        never::Never,
        r#trait::{TraitAssociatedConstIndex, TraitDictionaryEntryIndex, TraitMethodIndex},
        r#type::{
            ArgumentId, CallImplType, FnArgType, SubscriptResultConvention, Type, TypeDisplayEnv,
            TypeVar,
        },
        type_like::{
            CastableToType, TypeLike, instantiate_effect_types_in_place, instantiate_types_in_place,
        },
        type_mapper::TypeMapper,
        type_scheme::ConstraintOrigin,
    },
};

/// A phase of HIR compilation.
pub trait HirPhase: Sized + fmt::Debug + Clone {
    type PendingAssignment: HirPayload<Self>;
    type PendingArgument: HirPayload<Self>;
    type FieldAccess: HirPayload<Self>;
    type TraitMethodApplication: HirPayload<Self>;
    type GetTraitMethod: HirPayload<Self>;
    type GetTraitAssociatedConst: HirPayload<Self>;
    type GetTraitDictionary: HirPayload<Self>;
    type GetVariantPayloadStorage: HirPayload<Self>;
    /// Clone metadata carried by local declarations and clone nodes in this phase.
    type LocalClone: fmt::Debug + Clone + Copy + LocalCloneMetadata;
    /// Drop metadata carried by local declarations, assignment nodes, and explicit value drops in
    /// this phase.
    type LocalDrop: fmt::Debug + Clone + Copy;
    /// Take-local mode carried by `TakeLocalValue` nodes in this phase.
    type TakeLocalValueMode: fmt::Debug + Clone + Copy + TakeLocalValueModeMetadata;
    /// Argument-passing metadata carried by call arguments in this phase.
    type CallArgConvention: fmt::Debug + Clone + Copy + CallArgConventionMetadata;
    /// Deferred local-storage payload carried by local declarations in this phase.
    type DeferredLocalStorage: fmt::Debug + Clone + Copy;
    /// Which member a subscript application takes: before elaboration, the access asked of
    /// the subscript, which tells it once types are solved.
    type SubscriptMember: fmt::Debug + Clone + Copy;
    /// The function that a static application calls: before elaboration, it may be the member
    /// of a subscript that the access takes, which tells it once types are solved.
    type StaticCallee: fmt::Debug + Clone + Copy + StaticCalleeMetadata + From<FunctionId>;
    /// The argument that a binding of a place is opened for, carried by local declarations
    /// until elaboration knows whether what opens the binding is an accessor that yields.
    type DrivenArgument: fmt::Debug + Clone + Copy + Default;
    /// Whether a source statement discards this call, until elaboration checks its signature.
    type DiscardedCall: fmt::Debug + Clone + Copy + Default;
    /// The value that a local holds under another view of its type, carried by local declarations
    /// until elaboration has checked their representations.
    type ViewedValue: fmt::Debug + Clone + Copy + Default;
}

/// HIR before dictionary passing and final ownership/call elaboration.
#[derive(Debug, Clone, Default)]
pub struct Unelaborated;

/// HIR after dictionary passing and final ownership/call elaboration.
#[derive(Debug, Clone, Default)]
pub struct Elaborated;

impl HirPhase for Unelaborated {
    type PendingAssignment = B<PendingAssignment>;
    type PendingArgument = B<PendingArgument>;
    type FieldAccess = FieldAccess<Self>;
    type TraitMethodApplication = B<TraitMethodApplication<Self>>;
    type GetTraitMethod = B<GetTraitMethod>;
    type GetTraitAssociatedConst = B<GetTraitAssociatedConst>;
    type GetTraitDictionary = B<GetTraitDictionary>;
    type GetVariantPayloadStorage = GetVariantPayloadStorage;
    type LocalClone = PendingLocalClone;
    type LocalDrop = PendingLocalDrop;
    type TakeLocalValueMode = PendingTakeLocalValueMode;
    type CallArgConvention = ArgConvention;
    type DeferredLocalStorage = DeferredLocalStorage;
    type SubscriptMember = MutType;
    type StaticCallee = StaticCallee;
    type DrivenArgument = Option<DrivenArgument>;
    type DiscardedCall = bool;
    type ViewedValue = Option<UNodeId>;
}

impl HirPhase for Elaborated {
    type PendingAssignment = Never;
    type PendingArgument = Never;
    type FieldAccess = Never;
    type TraitMethodApplication = Never;
    type GetTraitMethod = Never;
    type GetTraitAssociatedConst = Never;
    type GetTraitDictionary = Never;
    type GetVariantPayloadStorage = Never;
    type LocalClone = ResolvedLocalClone;
    type LocalDrop = ResolvedLocalDrop;
    type TakeLocalValueMode = ResolvedTakeLocalValueMode;
    type CallArgConvention = ArgConvention;
    type DeferredLocalStorage = Never;
    type SubscriptMember = bool;
    type StaticCallee = FunctionId;
    type DrivenArgument = ();
    type DiscardedCall = ();
    type ViewedValue = ();
}

/// An index to a node in the HIR arena.
pub type NodeId<P = Unelaborated> = Idx<Node<P>>;

define_id_type!(
    /// A unique loop identifier within a function.
    LoopId
);

define_id_type!(
    /// A unique identifier, within a function, of a call that is built within what binds the
    /// places of its arguments.
    DrivenCallId
);

/// A compact ordered list of HIR node IDs.
pub type NodeIds<P = Unelaborated> = B<SVec2<NodeId<P>>>;

/// An arena of HIR nodes.
pub type NodeArena<P = Unelaborated> = Arena<Node<P>>;

/// A HIR node before elaboration.
pub type UNode = Node<Unelaborated>;

/// A HIR node after elaboration.
pub type ENode = Node<Elaborated>;

/// A HIR node kind before elaboration.
pub type UNodeKind = NodeKind<Unelaborated>;

/// A HIR node kind after elaboration.
pub type ENodeKind = NodeKind<Elaborated>;

/// A HIR node id before elaboration.
pub type UNodeId = NodeId<Unelaborated>;

/// A HIR node id after elaboration.
pub type ENodeId = NodeId<Elaborated>;

/// A HIR arena before elaboration.
pub type UNodeArena = NodeArena<Unelaborated>;

/// A HIR arena after elaboration.
pub type ENodeArena = NodeArena<Elaborated>;

/// What evaluating `node` without using its result runs: a place in storage runs nothing.
pub(crate) fn evaluation_prefix(arena: &UNodeArena, node: UNodeId) -> Vec<UNodeId> {
    match &arena[node].kind {
        NodeKind::LoadLocal(_) => Vec::new(),
        NodeKind::Project(project) => evaluation_prefix(arena, project.value),
        NodeKind::FieldAccess(access) => evaluation_prefix(arena, access.value),
        _ => vec![node],
    }
}

/// What evaluating `nodes` in order without using their results runs.
pub(crate) fn evaluation_prefixes(
    arena: &UNodeArena,
    nodes: impl IntoIterator<Item = UNodeId>,
) -> Vec<UNodeId> {
    nodes
        .into_iter()
        .flat_map(|node| evaluation_prefix(arena, node))
        .collect()
}

pub(crate) fn node_is_place_reference(arena: &NodeArena, node_id: NodeId) -> bool {
    use NodeKind::*;

    match &arena[node_id].kind {
        LoadLocal(_) => true,
        // Borrow-like only while still dispatched through a dictionary: a non-constant input
        // type means the method is resolved at runtime; a fully-constant receiver lowers to a
        // freshly produced static function value, which is not a place.
        GetTraitMethod(method) => !method.input_tys.iter().all(Type::is_constant),
        Project(_) | FieldAccess(_) => true,
        FunctionApply(app) => app.ty.returns_place(),
        SubscriptApply(app) => app.ty.returns_place(),
        StaticApply(app) => app.ty.returns_place(),
        TraitMethodApply(app) => app.ty.returns_place(),
        CallDictionaryFunction(call) => call.ty.returns_place(),
        WithPlace(node) => node_is_place_reference(arena, node.body),
        // As what it becomes if its chain stays open around its body.
        PendingArgument(argument) => {
            argument
                .openers(arena)
                .all(|opener| matches!(arena[opener].kind, WithPlace(_)))
                && node_is_place_reference(arena, argument.body)
        }
        Block(block) => block
            .tail_node()
            .is_some_and(|node| node_is_place_reference(arena, node)),
        _ => false,
    }
}

/// Whether a node is a place, or may become one once elaboration resolves its fields: a field
/// read through projection evidence, as is one of a receiver whose type inference does not know
/// yet, becomes a projection if the field is structural, and stays an accessor otherwise.
pub(crate) fn node_may_be_place_reference(arena: &NodeArena, node_id: NodeId) -> bool {
    use NodeKind::*;

    match &arena[node_id].kind {
        WithYielded(with) => {
            // What the accessor is, a place or an access that yields, is known once the
            // type of its receiver or of its subscript is.
            let receiver_may_be_place = match &arena[with.accessor].kind {
                FieldAccess(field) => node_may_be_place_reference(arena, field.value),
                SubscriptApply(app) => arena[app.subscript].ty.data().is_variable(),
                _ => false,
            };
            receiver_may_be_place && node_may_be_place_reference(arena, with.body)
        }
        WithPlace(node) => node_may_be_place_reference(arena, node.body),
        // If it is taken by value, its chain closes before its body.
        PendingArgument(argument) => node_may_be_place_reference(arena, argument.body),
        Block(block) => block
            .tail_node()
            .is_some_and(|node| node_may_be_place_reference(arena, node)),
        _ => node_is_place_reference(arena, node_id),
    }
}

/// The type of the call that an elaborated node makes last, if it ends with one: that of the
/// member which an accessor calls once it has evaluated its arguments.
pub(crate) fn elaborated_final_call(arena: &ENodeArena, node_id: ENodeId) -> Option<&CallImplType> {
    match &arena[node_id].kind {
        NodeKind::FunctionApply(app) => Some(&app.ty),
        NodeKind::SubscriptApply(app) => Some(&app.ty),
        NodeKind::StaticApply(app) => Some(&app.ty),
        NodeKind::CallDictionaryFunction(call) => Some(&call.ty),
        NodeKind::WithPlace(node) => elaborated_final_call(arena, node.body),
        NodeKind::Block(block) => block
            .tail_node()
            .and_then(|node| elaborated_final_call(arena, node)),
        _ => None,
    }
}

/// Whether an elaborated node evaluates to a place rather than an owned value.
pub(crate) fn elaborated_node_is_place_reference(arena: &ENodeArena, node_id: ENodeId) -> bool {
    match &arena[node_id].kind {
        NodeKind::LoadLocal(_) | NodeKind::Project(_) => true,
        NodeKind::FunctionApply(app) => app.ty.returns_place(),
        NodeKind::SubscriptApply(app) => app.ty.returns_place(),
        NodeKind::StaticApply(app) => app.ty.returns_place(),
        NodeKind::CallDictionaryFunction(call) => call.ty.returns_place(),
        NodeKind::WithPlace(node) => elaborated_node_is_place_reference(arena, node.body),
        NodeKind::Block(block) => block
            .tail_node()
            .is_some_and(|node| elaborated_node_is_place_reference(arena, node)),
        NodeKind::FieldAccess(never)
        | NodeKind::TraitMethodApply(never)
        | NodeKind::GetTraitMethod(never)
        | NodeKind::GetTraitAssociatedConst(never)
        | NodeKind::GetTraitDictionary(never)
        | NodeKind::GetVariantPayloadStorage(never) => match *never {},
        _ => false,
    }
}

/// Whether an elaborated place only names storage: a local, or a part of one that its type
/// gives. Evaluating it runs nothing, so it can stand wherever a binding of it would.
pub(crate) fn elaborated_place_names_storage(arena: &ENodeArena, node_id: ENodeId) -> bool {
    match &arena[node_id].kind {
        NodeKind::LoadLocal(_) => true,
        NodeKind::Project(project) => elaborated_place_names_storage(arena, project.value),
        _ => false,
    }
}

pub(crate) fn place_resolution_may_create_temp(arena: &NodeArena, node_id: NodeId) -> bool {
    use NodeKind::*;

    match &arena[node_id].kind {
        LoadLocal(_) => false,
        GetTraitMethod(_) => false,
        Project(project) => {
            !node_is_place_reference(arena, project.value)
                || place_resolution_may_create_temp(arena, project.value)
        }
        FieldAccess(field_access) => {
            !node_is_place_reference(arena, field_access.value)
                || place_resolution_may_create_temp(arena, field_access.value)
        }
        FunctionApply(app) if app.ty.returns_place() => {
            !node_is_place_reference(arena, app.function)
                || place_resolution_may_create_temp(arena, app.function)
                || addressor_place_base_argument_index(arena, &app.arguments).is_some_and(
                    |base_index| !node_is_place_reference(arena, app.arguments[base_index].value),
                )
                || app
                    .arguments
                    .iter()
                    .any(|arg| place_resolution_may_create_temp(arena, arg.value))
        }
        StaticApply(app) if app.ty.returns_place() => {
            addressor_place_base_argument_index(arena, &app.arguments).is_some_and(|base_index| {
                !node_is_place_reference(arena, app.arguments[base_index].value)
            }) || app
                .arguments
                .iter()
                .any(|arg| place_resolution_may_create_temp(arena, arg.value))
        }
        TraitMethodApply(app) if app.ty.returns_place() => {
            addressor_place_base_argument_index(arena, &app.arguments).is_some_and(|base_index| {
                !node_is_place_reference(arena, app.arguments[base_index].value)
            }) || app
                .arguments
                .iter()
                .any(|arg| place_resolution_may_create_temp(arena, arg.value))
        }
        CallDictionaryFunction(call) if call.ty.returns_place() => {
            addressor_place_base_argument_index(arena, &call.arguments).is_some_and(|base_index| {
                !node_is_place_reference(arena, call.arguments[base_index].value)
            }) || call
                .arguments
                .iter()
                .any(|arg| place_resolution_may_create_temp(arena, arg.value))
        }
        WithPlace(_) => true,
        Block(block) => {
            let tail = block.tail_node();
            !block.cleanup.is_empty()
                || block.body.iter().any(|node| {
                    place_resolution_may_create_temp(arena, *node)
                    // A non-tail place expression forces a temp: only the block tail
                    // can be exposed as the block's resulting place.
                    || node_is_place_reference(arena, *node)
                        && tail.is_some_and(|tail| tail != *node)
                })
        }
        _ => false,
    }
}

/// Whether `node_id` is a place reference whose evaluation can expose that
/// place directly, without prefix temporaries or cleanup scopes.
pub(crate) fn node_is_stable_place_reference(arena: &NodeArena, node_id: NodeId) -> bool {
    node_is_place_reference(arena, node_id) && !place_resolution_may_create_temp(arena, node_id)
}

/// Whether `node_id` is a stable place backed by ordinary storage.
///
/// Before dictionary elaboration, `GetTraitMethod` is place-like for method
/// dispatch but does not itself name storage that can be borrowed directly.
pub(crate) fn node_is_stable_storage_place_reference(arena: &NodeArena, node_id: NodeId) -> bool {
    node_is_stable_place_reference(arena, node_id)
        && !matches!(arena[node_id].kind, NodeKind::GetTraitMethod(_))
}

/// Resolve a deferred let-binding storage decision once the mutability of the binding and of
/// its initializer are known, and return whether the local then owns its storage.
pub(crate) fn resolve_deferred_local_storage_shape(
    arena: &NodeArena,
    local: &mut LocalDecl<Unelaborated>,
) -> bool {
    let LocalStorage::Deferred(deferred) = local.storage.clone() else {
        return false;
    };
    // A mode that is still open can change the decision, which is taken once it is known.
    if deferred.initializer_mut_ty.is_variable() || deferred.binding_mut_ty.is_variable() {
        return false;
    }

    let initializer_is_known_immutable = deferred
        .initializer_mut_ty
        .as_resolved()
        .is_some_and(|mut_ty| !mut_ty.is_mutable());
    let binding_is_mutable = deferred
        .binding_mut_ty
        .as_resolved()
        .is_some_and(|mut_ty| mut_ty.is_mutable());
    let can_alias_initializer = !binding_is_mutable
        && initializer_is_known_immutable
        && node_is_stable_place_reference(arena, deferred.initializer);

    if local.ty == Type::never() || can_alias_initializer {
        local.set_non_owning_storage();
        false
    } else {
        if node_is_stable_place_reference(arena, deferred.initializer) {
            local.clone = Some(PendingLocalClone::Unknown);
        }
        local.set_owned_storage(PendingLocalDrop::Unknown);
        true
    }
}

pub(crate) fn addressor_place_base_argument_index<P: HirPhase>(
    arena: &NodeArena<P>,
    arguments: &[CallArgument<P>],
) -> Option<usize> {
    let base = arguments
        .iter()
        .position(|argument| !is_evidence_node(&arena[argument.value].kind));
    // The place-producing receiver is the first non-evidence argument; this relies on hidden
    // evidence arguments forming a contiguous prefix of the argument list. Verify in debug builds.
    debug_assert!(
        base.map(|base| arguments[base..]
            .iter()
            .all(|argument| !is_evidence_node(&arena[argument.value].kind)))
            .unwrap_or(true),
        "evidence arguments must form a contiguous prefix of the argument list"
    );
    base
}

/// Whether `kind` is a hidden evidence argument rather than a value argument.
/// Evidence arguments are expected to form a contiguous prefix of a call's argument list; see [`addressor_place_base_argument_index`].
fn is_evidence_node<P: HirPhase>(kind: &NodeKind<P>) -> bool {
    matches!(
        kind,
        NodeKind::GetDictionary(_)
            | NodeKind::LoadDictionary(_)
            | NodeKind::LoadSubscriptEvidence(_)
            | NodeKind::LoadVariantPayloadStorageEvidence(_)
    )
}

/// How a generic callee was instantiated at one call site: the types its quantifiers stand for, and
/// the dictionaries satisfying its constraints at those types.
///
/// The arguments are positional against the callee's quantifiers, and are written in the type
/// environment of the function containing the call — so a generic caller records its own
/// quantifiers. See [generic-instantiation.md](../../doc/generic-instantiation.md).
#[derive(Debug, Clone, new)]
pub struct FnInstData {
    pub dicts_req: DictionariesReq,
    /// The type each type quantifier was instantiated at, in quantifier order.
    pub ty_args: Vec<Type>,
    /// The effects each effect quantifier was instantiated at, in sorted quantifier order.
    pub eff_args: Vec<EffType>,
}
impl FnInstData {
    pub fn none() -> Self {
        Self {
            dicts_req: vec![],
            ty_args: vec![],
            eff_args: vec![],
        }
    }
    pub fn any(&self) -> bool {
        !self.dicts_req.is_empty()
    }
    /// Instantiate the requirements and the arguments in place with the caller-supplied mapper.
    ///
    /// Mapping the arguments is what composes one instantiation with another.
    pub(crate) fn instantiate_in_place<M: TypeMapper>(&mut self, mapper: &mut M) {
        for req in &mut self.dicts_req {
            req.instantiate_in_place(mapper);
        }
        // The recursive traversals, not `mapper.map_type` directly: an argument like `Option<A>`
        // needs its *inner* variables rewritten, and a bare mapper call only sees the outermost
        // type. Getting this wrong leaves the arguments naming variables the call's own type no
        // longer uses.
        instantiate_types_in_place(&mut self.ty_args, mapper);
        instantiate_effect_types_in_place(&mut self.eff_args, mapper);
    }
}

/// A type variable that is not bound in the current scope
#[derive(Debug, Clone)]
pub(crate) struct UnboundTyCtx {
    pub ty: Type,
    pub span: Location,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct UnboundTyCtxs(Vec<UnboundTyCtx>);
impl UnboundTyCtxs {
    pub fn push(&mut self, ty: Type, span: Location) {
        self.0.push(UnboundTyCtx { ty, span });
    }

    pub fn first(&self) -> (Type, Location) {
        let ctx = &self.0[0];
        (ctx.ty, ctx.span)
    }

    pub fn seen_only_in_variants(&self, ty_var: TypeVar, env: &ModuleEnv<'_>) -> bool {
        self.0
            .iter()
            .all(|ctx| ctx.ty.data().is_ty_var_only_in_variants(ty_var, env))
    }
}

/// A map of unbound type variables to the context of their first appearance
pub(crate) type UnboundTyVars = IndexMap<TypeVar, UnboundTyCtxs>;

// Value construction payloads.

/// Build a runtime closure value from a function and captured values.
#[derive(Debug, Clone)]
pub struct BuildClosure<P: HirPhase = Unelaborated> {
    pub function: NodeId<P>,
    pub dictionary_captures: Vec<NodeId<P>>,
    pub captures: Vec<NodeId<P>>,
    pub captures_value_dictionary: Option<NodeId<P>>,
}

/// Build a first-class subscript value from a subscript and captured hidden evidence.
#[derive(Debug, Clone)]
pub struct BuildSubscriptValue<P: HirPhase = Unelaborated> {
    pub subscript: NodeId<P>,
    pub evidence_captures: Vec<NodeId<P>>,
}

/// Build a variant value with a tag and payload.
#[derive(Debug, Clone, Copy)]
pub struct Variant<P: HirPhase = Unelaborated> {
    pub tag: Ustr,
    pub payload: NodeId<P>,
    pub payload_storage: Option<VariantPayloadStorageSource>,
}

impl Variant<Unelaborated> {
    pub fn new(tag: Ustr, payload: NodeId<Unelaborated>) -> Self {
        Self {
            tag,
            payload,
            payload_storage: None,
        }
    }
}

/// Where an elaborated variant construction obtains its canonical payload-storage mode.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VariantPayloadStorageSource {
    Static(VariantPayloadStorage),
    Evidence(EvidenceBindingId),
}

// Value access payloads.

/// Project a tuple-like value at a statically known index.
#[derive(Debug, Clone, Copy)]
pub struct Project<P: HirPhase = Unelaborated> {
    pub value: NodeId<P>,
    pub index: ProjectionIndex,
    /// This projection selects the complete payload of an already established variant case.
    /// Physical lowering must use the stored tag's payload-storage bit and the payload's `Value`
    /// layout evidence rather than treating it as an ordinary product-field offset.
    pub variant_payload: bool,
}

impl<P: HirPhase> Project<P> {
    pub fn new(value: NodeId<P>, index: ProjectionIndex) -> Self {
        Self {
            value,
            index,
            variant_payload: false,
        }
    }

    pub fn variant_payload(value: NodeId<P>) -> Self {
        Self {
            value,
            index: ProjectionIndex::from_index(0),
            variant_payload: true,
        }
    }
}

/// Access a field of a value whose type was not known when the access was typed; tuple fields
/// use their decimal index as the field name. `takes` is what the access takes of that type.
#[derive(Debug, Clone, Copy, new)]
pub struct FieldAccess<P: HirPhase = Unelaborated> {
    pub value: NodeId<P>,
    pub field: Ustr,
    /// Where the field is named: the site of the requirement that the access makes.
    pub field_span: Location,
    /// The access asked of the field, which tells the member of a subscript to take. It is
    /// known for sure only once types are solved.
    pub access_mode: MutType,
    pub takes: FieldAccessTakes,
}

/// What a field access takes of the type of its receiver.
#[derive(Debug, Clone, Copy)]
pub enum FieldAccessTakes {
    /// The field that the type stores.
    Stored,
    /// What inference answers the requirement of the access with, which is identified by its
    /// origin: the subscript that the type declares for the field, or else the field that it
    /// stores.
    Answer(ConstraintOrigin),
}

// Local storage and ownership payloads.

/// Load a local as a place or borrowed value.
#[derive(Debug, Clone, Copy)]
pub struct LoadLocal {
    pub id: LocalDeclId,
}

/// Store a value into local storage.
#[derive(Debug, Clone, Copy)]
pub struct StoreLocal<P: HirPhase = Unelaborated> {
    pub value: NodeId<P>,
    pub id: LocalDeclId,
}

/// Take a local value as an owned result.
#[derive(Debug, Clone, Copy)]
pub struct TakeLocalValue<P: HirPhase = Unelaborated> {
    pub id: LocalDeclId,
    pub mode: P::TakeLocalValueMode,
}

/// Assign a new value into an existing place.
/// Evaluates the place before the value; source assignments capture the RHS before opening access.
#[derive(Debug, Clone, Copy)]
pub struct Assignment<P: HirPhase = Unelaborated> {
    pub place: NodeId<P>,
    pub value: NodeId<P>,
    /// Dispatch used to drop the displaced old value after installing its replacement.
    /// `None` is used only when the destination storage is uninitialized.
    pub drop: Option<P::LocalDrop>,
}

/// Source assignment awaiting resolved argument passing before destination preparation.
#[derive(Debug, Clone)]
pub enum PendingAssignment {
    Update {
        destination: UNodeId,
        /// RHS evaluation/capture, outside all destination access scopes.
        rhs: UNodeId,
        cleanup: Vec<LocalDeclId>,
        /// The type-checked update through a binding to the final destination.
        update: Option<(LocalDeclId, UNodeId)>,
    },
    /// Preserve input roles when an early exit prevents constructing the accessor call.
    DivergingInputs {
        callee: Option<UNodeId>,
        arguments: Vec<UNodeId>,
        argument_types: Vec<FnArgType>,
    },
}

impl PendingAssignment {
    fn children(&self) -> SVec4<UNodeId> {
        match self {
            Self::Update {
                destination,
                rhs,
                update,
                ..
            } => {
                let mut children = smallvec::smallvec![*destination, *rhs];
                children.extend(update.iter().map(|(_, body)| *body));
                children
            }
            Self::DivergingInputs {
                callee, arguments, ..
            } => callee
                .iter()
                .copied()
                .chain(arguments.iter().copied())
                .collect(),
        }
    }
}

/// Materialize a value as an owned result, using the cheapest valid copy mode.
#[derive(Debug, Clone, Copy)]
pub struct CloneValue<P: HirPhase = Unelaborated> {
    pub source: NodeId<P>,
    pub clone: P::LocalClone,
}

/// Conditionally drop the value stored at `target` if that place is initialized.
#[derive(Debug, Clone, Copy)]
pub struct DropValue<P: HirPhase = Unelaborated> {
    pub target: NodeId<P>,
    pub drop: P::LocalDrop,
}

/// Evaluate a sequence of nodes.
///
/// `cleanup` lists the block's cleanup obligations in declaration order.
/// Cleanup runs in reverse order on exits from the block, but an implementation
/// must only drop obligations whose storage is live and initialized at that exit.
#[derive(Debug, Clone)]
pub struct Block<P: HirPhase = Unelaborated> {
    pub body: NodeIds<P>,
    /// Locals in declaration order.
    pub cleanup: Vec<LocalDeclId>,
    /// Whether this block is the body of `effects_unsafe`, whose type hides its effects: a source
    /// failure raised within it is an effect violation where it is raised, without cleanup.
    pub effects_unsafe: bool,
}

impl<P: HirPhase> Block<P> {
    /// A block that is not the body of `effects_unsafe`.
    pub fn new(body: NodeIds<P>, cleanup: Vec<LocalDeclId>) -> Self {
        Self {
            body,
            cleanup,
            effects_unsafe: false,
        }
    }

    pub(crate) fn tail_node(&self) -> Option<NodeId<P>> {
        self.body.last().copied()
    }
}

/// A loop with an explicit label used as the target for loop control flow.
#[derive(Debug, Clone, Copy, new)]
pub struct Loop<P: HirPhase = Unelaborated> {
    pub label: LoopId,
    pub body: NodeId<P>,
}

/// A value-carrying break targeting a resolved loop label.
#[derive(Debug, Clone, Copy, new)]
pub struct Break<P: HirPhase = Unelaborated> {
    pub label: LoopId,
    pub value: NodeId<P>,
}

/// A continue targeting a resolved loop label.
#[derive(Debug, Clone, Copy, new)]
pub struct Continue {
    pub label: LoopId,
}

/// Clone the closure environment of `source` and return the cloned function value.
#[derive(Debug, Clone, Copy)]
pub struct CloneClosureEnv<P: HirPhase = Unelaborated> {
    pub source: NodeId<P>,
}

/// Drop the owned closure environment stored in `target`.
#[derive(Debug, Clone, Copy)]
pub struct DropClosureEnv<P: HirPhase = Unelaborated> {
    pub target: NodeId<P>,
}

/// Clone a first-class subscript value.
#[derive(Debug, Clone, Copy)]
pub struct CloneSubscriptValue<P: HirPhase = Unelaborated> {
    pub source: NodeId<P>,
}

/// Drop a first-class subscript value.
#[derive(Debug, Clone, Copy)]
pub struct DropSubscriptValue<P: HirPhase = Unelaborated> {
    pub target: NodeId<P>,
}

// Calls and function value payloads.

/// A visible call argument together with its resolved or deferred passing mode.
#[derive(Debug, Clone, Copy)]
pub struct CallArgument<P: HirPhase = Unelaborated> {
    pub value: NodeId<P>,
    pub passing: P::CallArgConvention,
}

impl<P: HirPhase> CallArgument<P> {
    pub(crate) fn from_values_and_passing(
        values: Vec<NodeId<P>>,
        passing: Vec<P::CallArgConvention>,
    ) -> Vec<Self> {
        assert_eq!(values.len(), passing.len());
        values
            .into_iter()
            .zip(passing)
            .map(|(value, passing)| Self { value, passing })
            .collect()
    }

    pub(crate) fn from_value_slice_and_passing(
        values: &[NodeId<P>],
        passing: Vec<P::CallArgConvention>,
    ) -> Vec<Self> {
        assert_eq!(values.len(), passing.len());
        values
            .iter()
            .copied()
            .zip(passing)
            .map(|(value, passing)| Self { value, passing })
            .collect()
    }
}

impl CallArgument {
    /// Whether type inference asks for the `Value` of this argument because the call holds it in
    /// a temporary: it is taken by value, and is not a place that the call reads directly.
    pub(crate) fn needs_temporary(&self, arena: &NodeArena) -> bool {
        self.passing.is_read_only() && !node_is_stable_place_reference(arena, self.value)
    }
}

/// Load a statically known function as a first-class value.
#[derive(Debug, Clone)]
pub struct GetFunction {
    pub function: FunctionId,
    pub function_path: ast::Path,
    pub function_span: Location,
    pub inst_data: FnInstData,
}

/// Load a statically known subscript as a first-class value.
#[derive(Debug, Clone)]
pub struct GetSubscript {
    pub subscript: SubscriptId,
    pub subscript_path: ast::Path,
    pub inst_data: FnInstData,
}

/// Call a first-class function value.
#[derive(Debug, Clone)]
pub struct FunctionApplication<P: HirPhase = Unelaborated> {
    pub function: NodeId<P>,
    pub arguments: Vec<CallArgument<P>>,
    pub ty: CallImplType,
}

/// Apply a first-class subscript bundle.
#[derive(Debug, Clone)]
pub struct SubscriptApplication<P: HirPhase = Unelaborated> {
    pub subscript: NodeId<P>,
    /// Whether the `mut` member is applied: before elaboration, the access asked of the
    /// subscript, which tells it once types are solved.
    pub mut_member: P::SubscriptMember,
    pub arguments: Vec<CallArgument<P>>,
    pub ty: CallImplType,
}

/// What tells the functions that a static application may call, in any phase.
pub trait StaticCalleeMetadata: for<'a> FormatWith<ModuleEnv<'a>> {
    /// The functions that the application may call: one once it is known.
    fn functions(&self) -> impl Iterator<Item = FunctionId>;
}

impl StaticCalleeMetadata for FunctionId {
    fn functions(&self) -> impl Iterator<Item = FunctionId> {
        std::iter::once(*self)
    }
}

/// The function that a static application calls, before elaboration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticCallee {
    Function(FunctionId),
    /// The member of a subscript named at an access, the one that the access takes.
    SubscriptMember(SubscriptMemberCallee),
}

impl StaticCalleeMetadata for StaticCallee {
    fn functions(&self) -> impl Iterator<Item = FunctionId> {
        let (function, members) = match self {
            Self::Function(function) => (Some(*function), [None; 2]),
            Self::SubscriptMember(callee) => (None, callee.members),
        };
        function
            .into_iter()
            .chain(members.into_iter().flatten().map(|member| member.function))
    }
}

impl FormatWith<ModuleEnv<'_>> for StaticCallee {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        match self {
            Self::Function(function) => function.fmt_with(f, env),
            Self::SubscriptMember(callee) => {
                write!(f, "member for access {} among", callee.access)?;
                for (index, member) in callee.members.iter().flatten().enumerate() {
                    let separator = if index == 0 { "" } else { "," };
                    write!(f, "{separator} {}", member.function.format_with(env))?;
                }
                Ok(())
            }
        }
    }
}

impl From<FunctionId> for StaticCallee {
    fn from(function: FunctionId) -> Self {
        Self::Function(function)
    }
}

/// The members of a subscript named at an access, of which the access calls the one it takes.
/// The members share their signature, so a call of either has the same arguments and
/// instantiation; only how it takes the arguments of mode `&access`, its effects and how it
/// gives its result depend on the member.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SubscriptMemberCallee {
    /// The access asked of the subscript, which tells the member once types are solved.
    pub access: MutType,
    /// The `ref` and the `mut` member, if the subscript has them.
    pub members: [Option<SubscriptMemberFunction>; 2],
}

impl SubscriptMemberCallee {
    /// The member `kind`, if the subscript has it.
    pub fn member(&self, kind: SubscriptMemberKind) -> Option<SubscriptMemberFunction> {
        self.members[kind.mut_member() as usize]
    }

    /// Whether the member that the access takes returns a place, or one may while the access is
    /// not known.
    pub fn may_return_place(&self) -> bool {
        let taken = SubscriptMemberKind::for_access(self.access);
        [SubscriptMemberKind::Ref, SubscriptMemberKind::Mut]
            .into_iter()
            .filter(|kind| taken.is_none_or(|taken| taken == *kind))
            .filter_map(|kind| self.member(kind))
            .any(|member| member.result_convention.returns_caller_rooted_place())
    }
}

/// A member function of a subscript, and how it gives its result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SubscriptMemberFunction {
    pub function: FunctionId,
    pub result_convention: SubscriptResultConvention,
}

/// Call a statically known function.
///
/// The function may be a source-level function, a resolved trait method
/// implementation, or a subscript member implementation.
#[derive(Debug, Clone)]
pub struct StaticApplication<P: HirPhase = Unelaborated> {
    pub function: P::StaticCallee,
    pub function_path: Option<ast::Path>,
    pub function_span: Location,
    pub extra_arguments: Vec<NodeId<P>>,
    pub arguments: Vec<CallArgument<P>>,
    /// Callee parameter names for visible arguments; same length as `arguments`.
    pub argument_names: Vec<Ustr>,
    /// Call-site policy for whether IDE argument-name hints should be shown.
    pub argument_name_hint_policy: UnnamedArg,
    pub ty: CallImplType,
    pub inst_data: FnInstData,
}

/// Call a trait method before dictionary passing resolves it.
#[derive(Debug, Clone)]
pub struct TraitMethodApplication<P: HirPhase = Unelaborated> {
    pub trait_id: TraitId,
    pub method_index: TraitMethodIndex,
    pub method_path: ast::Path,
    pub method_span: Location,
    pub arguments: Vec<CallArgument<P>>,
    pub arguments_unnamed: UnnamedArg,
    pub ty: CallImplType,
    pub input_tys: Vec<Type>,
    pub output_tys: Vec<Type>,
    /// The trait application's output effects, as instantiated at this call.
    pub output_effs: Vec<EffType>,
    pub inst_data: FnInstData,
}
impl<P: HirPhase> TraitMethodApplication<P> {
    pub fn argument_names<'a>(&self, env: &'a ModuleEnv<'_>) -> &'a [Ustr] {
        &env.trait_def(self.trait_id)
            .method(self.method_index)
            .1
            .arg_names
    }
}

// Trait and evidence operation payloads.

/// Load a trait method as a first-class value before dictionary passing.
#[derive(Debug, Clone)]
pub struct GetTraitMethod {
    pub trait_id: TraitId,
    pub method_index: TraitMethodIndex,
    pub method_path: ast::Path,
    pub method_span: Location,
    pub input_tys: Vec<Type>,
    pub output_tys: Vec<Type>,
    pub output_effs: Vec<EffType>,
    pub inst_data: FnInstData,
}

/// Load a trait associated const before dictionary passing resolves it.
#[derive(Debug, Clone)]
pub struct GetTraitAssociatedConst {
    pub trait_id: TraitId,
    pub associated_const_index: TraitAssociatedConstIndex,
    pub associated_const_name: Ustr,
    pub associated_const_span: Location,
    pub input_tys: Vec<Type>,
    pub output_tys: Vec<Type>,
    pub output_effs: Vec<EffType>,
}

/// Whether the payload of the case `tag` of `variant_ty` is behind a pointer, before dictionary
/// passing resolves it: a constant when no substitution can change it, otherwise the evidence
/// that the function is given (`doc/abi.md`, "Tagged unions").
#[derive(Debug, Clone, Copy)]
pub struct GetVariantPayloadStorage {
    pub variant_ty: Type,
    pub tag: Ustr,
    pub payload_ty: Type,
}

/// Load a trait dictionary before dictionary passing resolves it.
#[derive(Debug, Clone)]
pub struct GetTraitDictionary {
    pub trait_id: TraitId,
    pub input_tys: Vec<Type>,
    pub output_tys: Vec<Type>,
    pub output_effs: Vec<EffType>,
}

/// Get a trait dictionary selected by static trait resolution.
#[derive(Debug, Clone)]
pub struct GetDictionary<P: HirPhase = Unelaborated> {
    pub dictionary: TraitImplId,
    /// The arguments of the implementation's type parameters at this application
    /// ([`crate::module::TraitImpl::ty_args`]).
    pub ty_args: Box<[Type]>,
    pub captures: Vec<NodeId<P>>,
}

/// Load a trait dictionary from a function hidden argument.
#[derive(Debug, Clone, Copy)]
pub struct LoadDictionary {
    pub extra_parameter: EvidenceBindingId,
}

/// Load a first-class subscript capability from a function hidden argument.
#[derive(Debug, Clone, Copy)]
pub struct LoadSubscriptEvidence {
    pub extra_parameter: EvidenceBindingId,
}

/// Load a variant case's payload-storage mode from a function hidden argument.
#[derive(Debug, Clone, Copy)]
pub struct LoadVariantPayloadStorageEvidence {
    pub extra_parameter: EvidenceBindingId,
}

/// Look up a method function value from a trait dictionary.
#[derive(Debug, Clone, Copy)]
pub struct GetDictionaryFunction<P: HirPhase = Unelaborated> {
    pub dictionary: NodeId<P>,
    pub entry_index: TraitDictionaryEntryIndex,
}

/// Call a function entry through a trait dictionary.
#[derive(Debug, Clone)]
pub struct CallDictionaryFunction<P: HirPhase = Unelaborated> {
    pub dictionary: NodeId<P>,
    pub entry_index: TraitDictionaryEntryIndex,
    pub arguments: Vec<CallArgument<P>>,
    pub argument_names: Vec<Ustr>,
    pub ty: CallImplType,
    /// The trait application's output effects at this call, when known.
    ///
    /// A dictionary serves every instantiation of its trait's output effects, so an entry that
    /// stays generic over them takes its effect arguments from these.
    pub output_effs: Option<Vec<EffType>>,
}

// Control flow payloads.

/// Branch on a literal value with a default alternative.
#[derive(Debug, Clone)]
pub struct Case<P: HirPhase = Unelaborated> {
    pub value: NodeId<P>,
    pub alternatives: Vec<(LiteralValue, NodeId<P>)>,
    pub default: NodeId<P>,
}

/// An argument of a call that is built within what binds that argument's place: the
/// accessors of its access chain, and its place where it is bound before the call. An
/// accessor that yields among them stays suspended around the call, which may hold only one
/// such argument if one of them is mutable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DrivenArgument {
    pub call: DrivenCallId,
    /// The argument's position in the call.
    pub index: ArgumentId,
    /// How the argument is passed, which is known for sure only once types are solved.
    pub mode: MutType,
    pub span: Location,
}

/// Caller-side driver for a scoped yielded place.
#[derive(Debug, Clone, Copy)]
pub struct WithYielded<P: HirPhase = Unelaborated> {
    pub accessor: NodeId<P>,
    pub binding: LocalDeclId,
    pub body: NodeId<P>,
    pub access: PlaceAccess,
}

/// Access discipline attached to a scoped place binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum PlaceAccess {
    /// An implementation alias used to keep an accessor-produced place alive.
    Alias,
    /// An opened mutable destination; alternate overlapping access is forbidden until it closes.
    Exclusive,
}

/// Bind a place once for the dynamic extent of `body`.
#[derive(Debug, Clone, Copy)]
pub struct WithPlace<P: HirPhase = Unelaborated> {
    pub place: NodeId<P>,
    pub binding: LocalDeclId,
    pub body: NodeId<P>,
    pub access: PlaceAccess,
}

/// An argument of an access through a subscript whose mode is not known where the access is
/// built. Its access chain is built apart from what uses it, and `argument::place_arguments`
/// puts the two together once the mode is known: the chain stays open around `body` if the
/// argument is taken as a mutable place, and ends with a read before `body` if it is taken
/// by value.
#[derive(Debug, Clone)]
pub struct PendingArgument {
    /// The access chain: what it opens, around `place`.
    pub chain: UNodeId,
    /// The place that the chain gives, innermost in `chain`.
    pub place: UNodeId,
    /// What `body` uses the argument through. Its mutability is the mode of the argument.
    pub binding: LocalDeclId,
    /// What is left of the access, and what uses it.
    pub body: UNodeId,
}

impl PendingArgument {
    /// The nodes that bind a place on the way to the place of the argument, outermost first.
    /// An argument that is still pending on that way, as one of an access that the chain
    /// goes through, binds nothing yet.
    pub(crate) fn openers<'a>(
        &'a self,
        arena: &'a UNodeArena,
    ) -> impl Iterator<Item = UNodeId> + 'a {
        std::iter::successors(Some(self.chain), |node| {
            (*node != self.place).then(|| {
                tail_child(arena, *node).expect("what an access chain opens is around its place")
            })
        })
        .take_while(|node| *node != self.place)
        .filter(|node| {
            matches!(
                arena[*node].kind,
                NodeKind::WithPlace(_) | NodeKind::WithYielded(_)
            )
        })
    }
}

/// The child of `node` whose result is the result of `node`, if there is one: the body of
/// what binds a place for it, the tail of a block, or what uses an argument whose mode is not
/// known yet.
pub(crate) fn tail_child(arena: &UNodeArena, node: UNodeId) -> Option<UNodeId> {
    match &arena[node].kind {
        NodeKind::WithPlace(with) => Some(with.body),
        NodeKind::WithYielded(with) => Some(with.body),
        NodeKind::Block(block) => block.tail_node(),
        NodeKind::PendingArgument(argument) => Some(argument.body),
        _ => None,
    }
}

/// Where `tail_child` is in `kind`, to replace it.
pub(crate) fn tail_slot(kind: &mut NodeKind) -> Option<&mut UNodeId> {
    match kind {
        NodeKind::WithPlace(with) => Some(&mut with.body),
        NodeKind::WithYielded(with) => Some(&mut with.body),
        NodeKind::Block(block) => block.body.last_mut(),
        NodeKind::PendingArgument(argument) => Some(&mut argument.body),
        _ => None,
    }
}

/// The node that gives the result of `node`, following `tail_child`.
pub(crate) fn result_tail(arena: &UNodeArena, node: UNodeId) -> UNodeId {
    let mut node = node;
    while let Some(child) = tail_child(arena, node) {
        node = child;
    }
    node
}

/// The kind-specific part of the expression-based execution tree
#[derive(Debug, Clone, EnumAsInner)]
pub enum NodeKind<P: HirPhase = Unelaborated> {
    // Internal placeholders.
    /// Compiler-only uninitialized storage used while generated `Value::clone` code fills a target.
    Uninit,

    // Value construction.
    /// Return a literal value.
    Immediate(LiteralValue),
    /// Build a tuple value.
    Tuple(NodeIds<P>),
    /// Build a record value.
    Record(NodeIds<P>),
    /// Build an array value.
    Array(NodeIds<P>),
    /// Build a variant value with a tag and payload.
    Variant(Variant<P>),
    /// Build a runtime closure value from a function and captured values.
    BuildClosure(B<BuildClosure<P>>),

    // Value access.
    /// Project a tuple-like value at a statically known index.
    Project(Project<P>),
    /// Access a record-like value at a statically known field.
    FieldAccess(P::FieldAccess),

    // Local storage and ownership.
    /// Load a local as a place or borrowed value.
    LoadLocal(LoadLocal),
    /// Store a value into local storage.
    StoreLocal(StoreLocal<P>),
    /// Take a local value as an owned result.
    TakeLocalValue(TakeLocalValue<P>),
    /// Build a first-class subscript value with captured hidden evidence.
    BuildSubscriptValue(B<BuildSubscriptValue<P>>),
    /// Assign a new value into an existing place.
    Assign(Assignment<P>),
    /// Defer assignment preparation until inference resolves accessor argument passing.
    PendingAssignment(P::PendingAssignment),
    /// Defer where the access chain of an argument opens and closes until its mode is known.
    PendingArgument(P::PendingArgument),
    /// Materialize a value as an owned result, using the cheapest valid copy mode.
    CloneValue(CloneValue<P>),
    /// Conditionally drop the value stored at `target`.
    DropValue(DropValue<P>),
    /// Clone the closure environment of `source` into already allocated `target` storage.
    CloneClosureEnv(CloneClosureEnv<P>),
    /// Drop the owned closure environment stored in `target`.
    DropClosureEnv(DropClosureEnv<P>),
    /// Clone a first-class subscript value.
    CloneSubscriptValue(CloneSubscriptValue<P>),
    /// Drop a first-class subscript value.
    DropSubscriptValue(DropSubscriptValue<P>),

    // Calls and function values.
    /// Load a statically known function as a first-class value.
    GetFunction(B<GetFunction>),
    /// Load a statically known subscript as a first-class value.
    GetSubscript(B<GetSubscript>),
    /// Call a first-class function value.
    FunctionApply(B<FunctionApplication<P>>),
    /// Apply a first-class subscript bundle.
    SubscriptApply(B<SubscriptApplication<P>>),
    /// Call a statically known function.
    StaticApply(B<StaticApplication<P>>),
    /// Call a trait method before dictionary passing resolves it.
    TraitMethodApply(P::TraitMethodApplication),

    // Trait and evidence operations.
    /// Load a trait method as a first-class value before dictionary passing.
    GetTraitMethod(P::GetTraitMethod),
    /// Load a trait associated const before dictionary passing resolves it.
    GetTraitAssociatedConst(P::GetTraitAssociatedConst),
    /// Load a trait dictionary before dictionary passing resolves it.
    GetTraitDictionary(P::GetTraitDictionary),
    /// Load whether a variant case's payload is indirect before dictionary passing resolves it.
    GetVariantPayloadStorage(P::GetVariantPayloadStorage),
    /// Get a trait dictionary selected by static trait resolution.
    GetDictionary(GetDictionary<P>),
    /// Load a trait dictionary from a function hidden argument.
    LoadDictionary(LoadDictionary),
    /// Load a first-class subscript capability from a function hidden argument.
    LoadSubscriptEvidence(LoadSubscriptEvidence),
    /// Load a variant payload-storage mode from a function hidden argument.
    LoadVariantPayloadStorageEvidence(LoadVariantPayloadStorageEvidence),
    /// Look up a method function value from a trait dictionary.
    GetDictionaryFunction(GetDictionaryFunction<P>),
    /// Call a function entry through a trait dictionary.
    CallDictionaryFunction(B<CallDictionaryFunction<P>>),

    // Runtime checks.
    /// Check the current function call depth against the runtime limit.
    CheckCallDepth,
    /// Consume one unit of execution fuel from the runtime context.
    CheckFuel,

    // Control flow.
    /// Evaluate a sequence of nodes with optional cleanup on every exit path.
    Block(B<Block<P>>),
    /// Return from the current function.
    Return(NodeId<P>),
    /// Suspend an accessor member and expose a yielded place to its caller-side driver.
    Yield(NodeId<P>),
    /// Drive a scoped yielded projection for the dynamic extent of `body`.
    WithYielded(WithYielded<P>),
    /// Bind an already caller-rooted place once for the dynamic extent of `body`.
    WithPlace(WithPlace<P>),
    /// Branch on a literal value with a default alternative.
    Case(B<Case<P>>),
    /// Loop forever until a return or break targeting this loop is reached.
    Loop(Loop<P>),
    /// Break out of the targeted loop with a result value.
    Break(Break<P>),
    /// Continue the targeted loop.
    Continue(Continue),
}

impl<P: HirPhase> NodeKind<P> {
    pub fn child_node_ids(&self) -> SVec4<NodeId<P>> {
        use NodeKind::*;
        use smallvec::smallvec;
        match self {
            Immediate(_)
            | Uninit
            | GetFunction(_)
            | GetSubscript(_)
            | GetTraitMethod(_)
            | GetTraitAssociatedConst(_)
            | GetTraitDictionary(_)
            | GetVariantPayloadStorage(_)
            | LoadDictionary(_)
            | LoadSubscriptEvidence(_)
            | LoadVariantPayloadStorageEvidence(_)
            | TakeLocalValue(_)
            | LoadLocal(_)
            | CheckCallDepth
            | CheckFuel
            | Continue(_) => smallvec![],
            GetDictionary(dictionary) => dictionary.captures.iter().copied().collect(),
            BuildClosure(bc) => {
                let mut v: SVec4<NodeId<P>> = smallvec![bc.function];
                v.extend_from_slice(&bc.dictionary_captures);
                v.extend_from_slice(&bc.captures);
                if let Some(dict) = bc.captures_value_dictionary {
                    v.push(dict);
                }
                v
            }
            BuildSubscriptValue(build) => {
                let mut v: SVec4<NodeId<P>> = smallvec![build.subscript];
                v.extend_from_slice(&build.evidence_captures);
                v
            }
            FunctionApply(app) => {
                let mut v: SVec4<NodeId<P>> = smallvec![app.function];
                v.extend(app.arguments.iter().map(|arg| arg.value));
                v
            }
            SubscriptApply(app) => {
                let mut v: SVec4<NodeId<P>> = smallvec![app.subscript];
                v.extend(app.arguments.iter().map(|arg| arg.value));
                v
            }
            CloneClosureEnv(node) => smallvec![node.source],
            DropClosureEnv(node) => smallvec![node.target],
            CloneSubscriptValue(node) => smallvec![node.source],
            DropSubscriptValue(node) => smallvec![node.target],
            CloneValue(node) => smallvec![node.source],
            DropValue(node) => smallvec![node.target],
            StaticApply(app) => app
                .extra_arguments
                .iter()
                .copied()
                .chain(app.arguments.iter().map(|arg| arg.value))
                .collect(),
            GetDictionaryFunction(node) => smallvec![node.dictionary],
            CallDictionaryFunction(node) => {
                let mut v: SVec4<NodeId<P>> = smallvec![node.dictionary];
                v.extend(node.arguments.iter().map(|arg| arg.value));
                v
            }
            TraitMethodApply(app) => app.child_node_ids(),
            StoreLocal(store) => smallvec![store.value],
            Return(node) | Yield(node) => smallvec![*node],
            WithYielded(node) => smallvec![node.accessor, node.body],
            WithPlace(node) => smallvec![node.place, node.body],
            Loop(node) => smallvec![node.body],
            Break(node) => smallvec![node.value],
            Block(block) => block.body.iter().copied().collect(),
            Tuple(nodes) | Record(nodes) | Array(nodes) => nodes.iter().copied().collect(),
            Assign(a) => smallvec![a.place, a.value],
            PendingAssignment(plan) => plan.child_node_ids(),
            PendingArgument(argument) => argument.child_node_ids(),
            Project(node) => smallvec![node.value],
            FieldAccess(node) => node.child_node_ids(),
            Variant(node) => smallvec![node.payload],
            Case(case) => {
                let mut v: SVec4<NodeId<P>> = SVec4::with_capacity(2 + case.alternatives.len());
                v.push(case.value);
                v.extend(case.alternatives.iter().map(|(_, n)| *n));
                v.push(case.default);
                v
            }
        }
    }
}

/// A node of the expression-based execution tree
#[derive(Debug, Clone, new)]
pub struct Node<P: HirPhase = Unelaborated> {
    /// The actual content of this node
    pub kind: NodeKind<P>,
    /// The type of the returned value when this node is evaluated
    pub ty: Type,
    /// The effects of evaluating this node
    pub effects: EffType,
    /// The span of the source code that generated this node
    pub span: Location,
    #[new(default)]
    pub(crate) discarded_call: P::DiscardedCall,
}

pub trait HirPayload<P: HirPhase>: fmt::Debug + Clone {
    fn child_node_ids(&self) -> SVec4<NodeId<P>> {
        SVec4::new()
    }

    #[allow(clippy::too_many_arguments)]
    fn format_ind(
        &self,
        arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
        indent_str: &str,
    ) -> fmt::Result;

    fn type_at(&self, arena: &NodeArena<P>, pos: usize) -> Option<Type> {
        let _ = (arena, pos);
        None
    }
}

impl<P: HirPhase> HirPayload<P> for Never {
    fn format_ind(
        &self,
        _arena: &NodeArena<P>,
        _f: &mut fmt::Formatter,
        _locals: &[LocalDecl<P>],
        _env: &TypeDisplayEnv<'_, '_>,
        _spacing: usize,
        _indent: usize,
        _indent_str: &str,
    ) -> fmt::Result {
        match *self {}
    }

    fn type_at(&self, _arena: &NodeArena<P>, _pos: usize) -> Option<Type> {
        match *self {}
    }
}

impl HirPayload<Unelaborated> for B<PendingAssignment> {
    fn child_node_ids(&self) -> SVec4<UNodeId> {
        self.children()
    }

    fn format_ind(
        &self,
        arena: &UNodeArena,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        writeln!(f, "{indent_str}pending assignment")?;
        for child in self.children() {
            format_ind(arena, child, f, locals, env, spacing, indent + 1)?;
        }
        Ok(())
    }

    fn type_at(&self, arena: &UNodeArena, pos: usize) -> Option<Type> {
        self.children()
            .into_iter()
            .find_map(|child| type_at(arena, child, pos))
    }
}

impl HirPayload<Unelaborated> for B<PendingArgument> {
    fn child_node_ids(&self) -> SVec4<UNodeId> {
        smallvec::smallvec![self.chain, self.body]
    }

    fn format_ind(
        &self,
        arena: &UNodeArena,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        writeln!(f, "{indent_str}pending argument")?;
        format_ind(arena, self.chain, f, locals, env, spacing, indent + 1)?;
        let name = locals[self.binding.as_index()].name.0;
        writeln!(f, "{indent_str}as {name}#{} in", self.binding.as_index())?;
        format_ind(arena, self.body, f, locals, env, spacing, indent + 1)
    }

    fn type_at(&self, arena: &UNodeArena, pos: usize) -> Option<Type> {
        type_at(arena, self.chain, pos).or_else(|| type_at(arena, self.body, pos))
    }
}

#[allow(clippy::too_many_arguments)]
fn format_call_argument<P: HirPhase>(
    arena: &NodeArena<P>,
    f: &mut fmt::Formatter,
    locals: &[LocalDecl<P>],
    env: &TypeDisplayEnv<'_, '_>,
    spacing: usize,
    indent: usize,
    indent_str: &str,
    name: Option<Ustr>,
    arg: &CallArgument<P>,
) -> fmt::Result {
    let label = arg.passing.format_label();
    if let Some(name) = name.filter(|name| !name.is_empty()) {
        writeln!(f, "{indent_str}  {name} ({label}):")?;
    } else {
        writeln!(f, "{indent_str}  ({label}):")?;
    }
    format_ind(arena, arg.value, f, locals, env, spacing, indent + 2)
}

impl<P: HirPhase> HirPayload<P> for FieldAccess<P> {
    fn child_node_ids(&self) -> SVec4<NodeId<P>> {
        smallvec::smallvec![self.value]
    }

    fn format_ind(
        &self,
        arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        writeln!(f, "{indent_str}access")?;
        format_ind(arena, self.value, f, locals, env, spacing, indent + 1)?;
        writeln!(f, "{indent_str}at field {}", self.field)
    }

    fn type_at(&self, arena: &NodeArena<P>, pos: usize) -> Option<Type> {
        type_at(arena, self.value, pos)
    }
}

impl<P: HirPhase> HirPayload<P> for B<TraitMethodApplication<P>> {
    fn child_node_ids(&self) -> SVec4<NodeId<P>> {
        self.arguments.iter().map(|arg| arg.value).collect()
    }

    fn format_ind(
        &self,
        arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        let trait_def = env.module_env.trait_def(self.trait_id);
        let method_data = trait_def.method(self.method_index);
        let method_name = method_data.0;
        let method_def = &method_data.1;
        let trait_name = env.module_env.written_trait_name(self.trait_id);
        writeln!(
            f,
            "{indent_str}trait method apply {method_name} (from {trait_name})"
        )?;
        if self.arguments.is_empty() {
            writeln!(f, "{indent_str}to ()")?;
        } else {
            writeln!(f, "{indent_str}to (")?;
            for (name, arg) in method_def.arg_names.iter().zip(self.arguments.iter()) {
                format_call_argument(
                    arena,
                    f,
                    locals,
                    env,
                    spacing,
                    indent,
                    indent_str,
                    Some(*name),
                    arg,
                )?;
            }
            writeln!(f, "{indent_str})")?;
        }
        Ok(())
    }

    fn type_at(&self, arena: &NodeArena<P>, pos: usize) -> Option<Type> {
        for arg in &self.arguments {
            if let Some(ty) = type_at(arena, arg.value, pos) {
                return Some(ty);
            }
        }
        None
    }
}

impl<P: HirPhase> HirPayload<P> for B<GetTraitMethod> {
    fn format_ind(
        &self,
        _arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        _locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        _spacing: usize,
        _indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        let trait_def = env.module_env.trait_def(self.trait_id);
        let method_name = trait_def.method(self.method_index).0;
        let trait_name = env.module_env.written_trait_name(self.trait_id);
        writeln!(
            f,
            "{indent_str}get trait method {method_name} (from {trait_name})"
        )
    }
}

impl<P: HirPhase> HirPayload<P> for GetVariantPayloadStorage {
    fn format_ind(
        &self,
        _arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        _locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        _spacing: usize,
        _indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        writeln!(
            f,
            "{indent_str}get payload storage of case {} of {}",
            self.tag,
            self.variant_ty.format_with(env)
        )
    }
}

impl<P: HirPhase> HirPayload<P> for B<GetTraitAssociatedConst> {
    fn format_ind(
        &self,
        _arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        _locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        _spacing: usize,
        _indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        let trait_name = env.module_env.written_trait_name(self.trait_id);
        let const_name = self.associated_const_name;
        writeln!(
            f,
            "{indent_str}get trait associated const {const_name} (from {trait_name})"
        )
    }
}

impl<P: HirPhase> HirPayload<P> for B<GetTraitDictionary> {
    fn format_ind(
        &self,
        _arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        _locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        _spacing: usize,
        _indent: usize,
        indent_str: &str,
    ) -> fmt::Result {
        let trait_name = env.module_env.written_trait_name(self.trait_id);
        writeln!(f, "{indent_str}get trait dictionary (from {trait_name})")
    }
}

pub(crate) fn format_ind<P: HirPhase>(
    arena: &NodeArena<P>,
    node_id: NodeId<P>,
    f: &mut fmt::Formatter,
    locals: &[LocalDecl<P>],
    env: &TypeDisplayEnv<'_, '_>,
    spacing: usize,
    indent: usize,
) -> fmt::Result {
    arena[node_id].format_ind(arena, f, locals, env, spacing, indent)
}

pub(crate) fn type_at<P: HirPhase>(
    arena: &NodeArena<P>,
    node_id: NodeId<P>,
    pos: usize,
) -> Option<Type> {
    arena[node_id].type_at(arena, pos)
}

/// The type variables of the node types of `bodies`, with where they appear.
pub(crate) fn all_unbound_ty_vars<'a>(
    bodies: impl IntoIterator<Item = (&'a NodeArena, NodeId)>,
) -> UnboundTyVars {
    let mut unbound = IndexMap::new();
    for (arena, node_id) in bodies {
        unbound_ty_vars(arena, node_id, &mut unbound, &[]);
    }
    unbound
}

pub(crate) fn unbound_ty_vars(
    arena: &NodeArena,
    node_id: NodeId,
    result: &mut UnboundTyVars,
    ignore: &[TypeVar],
) {
    arena[node_id].unbound_ty_vars(arena, result, ignore)
}

impl<P: HirPhase> Node<P> {
    pub(crate) fn format_ind(
        &self,
        arena: &NodeArena<P>,
        f: &mut fmt::Formatter,
        locals: &[LocalDecl<P>],
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
    ) -> fmt::Result {
        let indent_str = format!("{}{}", "  ".repeat(spacing), "⎸ ".repeat(indent));
        use NodeKind::*;
        match &self.kind {
            Immediate(immediate) => {
                writeln!(f, "{indent_str}immediate")?;
                writeln!(f, "{indent_str}⎸ {immediate}")?
            }
            Uninit => {
                writeln!(f, "{indent_str}uninitialized")?;
            }
            BuildClosure(build_closure) => {
                writeln!(f, "{indent_str}build closure of")?;
                format_ind(
                    arena,
                    build_closure.function,
                    f,
                    locals,
                    env,
                    spacing,
                    indent + 1,
                )?;
                if !build_closure.dictionary_captures.is_empty() {
                    writeln!(f, "{indent_str}with dictionary/evidence captures [")?;
                    for &capture in &build_closure.dictionary_captures {
                        format_ind(arena, capture, f, locals, env, spacing, indent + 1)?;
                    }
                    writeln!(f, "{indent_str}]")?;
                }
                writeln!(f, "{indent_str}by capturing [")?;
                for &capture in &build_closure.captures {
                    format_ind(arena, capture, f, locals, env, spacing, indent + 1)?;
                }
                writeln!(f, "{indent_str}]")?;
                if let Some(dict) = build_closure.captures_value_dictionary {
                    writeln!(f, "{indent_str}using capture Value dictionary")?;
                    format_ind(arena, dict, f, locals, env, spacing, indent + 1)?;
                }
            }
            BuildSubscriptValue(build) => {
                writeln!(f, "{indent_str}build subscript value of")?;
                format_ind(arena, build.subscript, f, locals, env, spacing, indent + 1)?;
                if !build.evidence_captures.is_empty() {
                    writeln!(f, "{indent_str}with evidence captures [")?;
                    for &capture in &build.evidence_captures {
                        format_ind(arena, capture, f, locals, env, spacing, indent + 1)?;
                    }
                    writeln!(f, "{indent_str}]")?;
                }
            }
            FunctionApply(app) => {
                writeln!(f, "{indent_str}eval")?;
                format_ind(arena, app.function, f, locals, env, spacing, indent + 1)?;
                if app.arguments.is_empty() {
                    writeln!(f, "{indent_str}and apply to ()")?;
                } else {
                    writeln!(f, "{indent_str}and apply to (")?;
                    for arg in &app.arguments {
                        format_call_argument(
                            arena,
                            f,
                            locals,
                            env,
                            spacing,
                            indent,
                            &indent_str,
                            None,
                            arg,
                        )?;
                    }
                    writeln!(f, "{indent_str})")?;
                }
            }
            SubscriptApply(app) => {
                writeln!(f, "{indent_str}eval subscript")?;
                format_ind(arena, app.subscript, f, locals, env, spacing, indent + 1)?;
                if app.arguments.is_empty() {
                    writeln!(f, "{indent_str}and apply to ()")?;
                } else {
                    writeln!(f, "{indent_str}and apply to (")?;
                    for arg in &app.arguments {
                        format_call_argument(
                            arena,
                            f,
                            locals,
                            env,
                            spacing,
                            indent,
                            &indent_str,
                            None,
                            arg,
                        )?;
                    }
                    writeln!(f, "{indent_str})")?;
                }
            }
            CloneClosureEnv(node) => {
                writeln!(f, "{indent_str}clone closure env")?;
                format_ind(arena, node.source, f, locals, env, spacing, indent + 1)?;
            }
            DropClosureEnv(node) => {
                writeln!(f, "{indent_str}drop closure env")?;
                format_ind(arena, node.target, f, locals, env, spacing, indent + 1)?;
            }
            CloneSubscriptValue(node) => {
                writeln!(f, "{indent_str}clone subscript value")?;
                format_ind(arena, node.source, f, locals, env, spacing, indent + 1)?;
            }
            DropSubscriptValue(node) => {
                writeln!(f, "{indent_str}drop subscript value")?;
                format_ind(arena, node.target, f, locals, env, spacing, indent + 1)?;
            }
            CloneValue(node) => {
                writeln!(
                    f,
                    "{indent_str}clone value with {}",
                    node.clone.format_label()
                )?;
                format_ind(arena, node.source, f, locals, env, spacing, indent + 1)?;
            }
            DropValue(node) => {
                writeln!(f, "{indent_str}drop value")?;
                format_ind(arena, node.target, f, locals, env, spacing, indent + 1)?;
            }
            StaticApply(app) => {
                writeln!(f, "{indent_str}static apply")?;
                let ty = app.ty.format_with(env);
                writeln!(
                    f,
                    "{indent_str}  {}: {ty}",
                    app.function.format_with(env.module_env)
                )?;
                if !app.extra_arguments.is_empty() {
                    writeln!(f, "{indent_str}with dictionary/evidence (")?;
                    for &arg in &app.extra_arguments {
                        format_ind(arena, arg, f, locals, env, spacing, indent + 1)?;
                    }
                    writeln!(f, "{indent_str})")?;
                }
                if app.arguments.is_empty() {
                    writeln!(f, "{indent_str}to ()")?;
                } else {
                    writeln!(f, "{indent_str}to (")?;
                    for (index, arg) in app.arguments.iter().enumerate() {
                        format_call_argument(
                            arena,
                            f,
                            locals,
                            env,
                            spacing,
                            indent,
                            &indent_str,
                            app.argument_names.get(index).copied(),
                            arg,
                        )?;
                    }
                    writeln!(f, "{indent_str})")?;
                }
            }
            TraitMethodApply(app) => {
                app.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?
            }
            GetFunction(get_fn) => {
                writeln!(
                    f,
                    "{indent_str}get {}",
                    get_fn.function.format_with(env.module_env)
                )?;
            }
            GetSubscript(get_subscript) => {
                writeln!(
                    f,
                    "{indent_str}get subscript {}",
                    get_subscript.subscript_path
                )?;
            }
            GetTraitMethod(get_method) => {
                get_method.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?;
            }
            GetTraitAssociatedConst(get_const) => {
                get_const.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?;
            }
            GetVariantPayloadStorage(get_storage) => {
                get_storage.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?;
            }
            GetTraitDictionary(get_dict) => {
                get_dict.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?;
            }
            GetDictionary(get_dict) => {
                writeln!(
                    f,
                    "{indent_str}get {}",
                    get_dict.dictionary.format_with(env.module_env)
                )?;
            }
            LoadDictionary(load) => {
                writeln!(
                    f,
                    "{indent_str}load dictionary extra parameter {}",
                    load.extra_parameter.as_index()
                )?;
            }
            LoadSubscriptEvidence(load) => {
                writeln!(
                    f,
                    "{indent_str}load subscript extra parameter {}",
                    load.extra_parameter.as_index()
                )?;
            }
            LoadVariantPayloadStorageEvidence(load) => {
                writeln!(
                    f,
                    "{indent_str}load variant payload-storage extra parameter {}",
                    load.extra_parameter.as_index()
                )?;
            }
            GetDictionaryFunction(get_method) => {
                writeln!(
                    f,
                    "{indent_str}get dictionary function entry {}",
                    usize::from(get_method.entry_index)
                )?;
                format_ind(
                    arena,
                    get_method.dictionary,
                    f,
                    locals,
                    env,
                    spacing,
                    indent + 1,
                )?;
            }
            CallDictionaryFunction(call) => {
                writeln!(
                    f,
                    "{indent_str}call dictionary function entry {}",
                    usize::from(call.entry_index)
                )?;
                writeln!(f, "{indent_str}with dictionary")?;
                format_ind(arena, call.dictionary, f, locals, env, spacing, indent + 1)?;
                if call.arguments.is_empty() {
                    writeln!(f, "{indent_str}to ()")?;
                } else {
                    writeln!(f, "{indent_str}to (")?;
                    for (index, arg) in call.arguments.iter().enumerate() {
                        format_call_argument(
                            arena,
                            f,
                            locals,
                            env,
                            spacing,
                            indent,
                            &indent_str,
                            call.argument_names.get(index).copied(),
                            arg,
                        )?;
                    }
                    writeln!(f, "{indent_str})")?;
                }
            }
            StoreLocal(node) => {
                let local = &locals[node.id.as_index()];
                let name = local.name.0;
                let clone_suffix = if local.clone.is_some() {
                    " with Value::clone"
                } else {
                    ""
                };
                writeln!(
                    f,
                    "{indent_str}store {} at {} as \"{}\"{}",
                    arena[node.value].ty.format_with(env),
                    local.slot,
                    name,
                    clone_suffix,
                )?;
                format_ind(arena, node.value, f, locals, env, spacing, indent + 1)?;
            }
            TakeLocalValue(node) => {
                let local = &locals[node.id.as_index()];
                let mode = node.mode.format_label();
                writeln!(
                    f,
                    "{indent_str}take local {} as \"{}\" with {mode}",
                    local.slot, local.name.0
                )?;
            }
            LoadLocal(node) => {
                let local = &locals[node.id.as_index()];
                writeln!(f, "{indent_str}load {} as \"{}\"", local.slot, local.name.0)?;
            }
            Return(node) => {
                writeln!(f, "{indent_str}return")?;
                format_ind(arena, *node, f, locals, env, spacing, indent + 1)?;
            }
            Yield(node) => {
                writeln!(f, "{indent_str}yield")?;
                format_ind(arena, *node, f, locals, env, spacing, indent + 1)?;
            }
            WithYielded(node) => {
                let local = &locals[node.binding.as_index()];
                writeln!(
                    f,
                    "{indent_str}with {:?} yielded binding {} as \"{}\"",
                    node.access, local.slot, local.name.0
                )?;
                format_ind(arena, node.accessor, f, locals, env, spacing, indent + 1)?;
                format_ind(arena, node.body, f, locals, env, spacing, indent + 1)?;
            }
            WithPlace(node) => {
                let local = &locals[node.binding.as_index()];
                writeln!(
                    f,
                    "{indent_str}with {:?} place binding {} as \"{}\"",
                    node.access, local.slot, local.name.0
                )?;
                format_ind(arena, node.place, f, locals, env, spacing, indent + 1)?;
                format_ind(arena, node.body, f, locals, env, spacing, indent + 1)?;
            }
            Block(block) => {
                writeln!(f, "{indent_str}block {{")?;
                for &node in block.body.iter() {
                    format_ind(arena, node, f, locals, env, spacing, indent + 1)?;
                }
                if !block.cleanup.is_empty() {
                    writeln!(f, "{indent_str}cleanup [")?;
                    for id in &block.cleanup {
                        let local = &locals[id.as_index()];
                        writeln!(
                            f,
                            "{indent_str}⎸ drop {} at {} as \"{}\"",
                            local.ty.format_with(env),
                            local.slot,
                            local.name.0,
                        )?;
                    }
                    writeln!(f, "{indent_str}]")?;
                }
                writeln!(f, "{indent_str}}}")?;
            }
            Assign(assignment) => {
                writeln!(f, "{indent_str}assign")?;
                format_ind(arena, assignment.place, f, locals, env, spacing, indent + 1)?;
                format_ind(arena, assignment.value, f, locals, env, spacing, indent + 1)?;
            }
            PendingAssignment(plan) => {
                plan.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?
            }
            PendingArgument(argument) => {
                argument.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?
            }
            Tuple(nodes) => {
                writeln!(f, "{indent_str}build tuple (")?;
                for &node in nodes.iter() {
                    format_ind(arena, node, f, locals, env, spacing, indent + 1)?;
                }
                writeln!(f, "{indent_str})")?;
            }
            Project(node) => {
                writeln!(f, "{indent_str}project")?;
                format_ind(arena, node.value, f, locals, env, spacing, indent + 1)?;
                writeln!(f, "{indent_str}at {}", node.index.as_index())?;
            }
            Record(nodes) => {
                let ty_data = self.ty.data();
                let inner_ty = if ty_data.is_named() {
                    let named = ty_data.as_named().unwrap().clone();
                    drop(ty_data);
                    named.instantiated_shape(env.module_env)
                } else {
                    drop(ty_data);
                    self.ty
                };
                writeln!(f, "{indent_str}build record {{")?;
                let fields: Vec<_> = inner_ty
                    .data()
                    .as_record()
                    .unwrap()
                    .iter()
                    .map(|(name, _)| *name)
                    .collect();
                for (&node, field) in nodes.iter().zip(fields) {
                    writeln!(f, "{indent_str}⎸ {field}:")?;
                    format_ind(arena, node, f, locals, env, spacing, indent + 2)?;
                }
                writeln!(f, "{indent_str}}}")?;
            }
            FieldAccess(node) => {
                node.format_ind(arena, f, locals, env, spacing, indent, &indent_str)?;
            }
            Variant(node) => {
                writeln!(f, "{indent_str}variant with tag: {}", node.tag)?;
                format_ind(arena, node.payload, f, locals, env, spacing, indent + 1)?;
            }
            Array(nodes) => {
                writeln!(f, "{indent_str}build array [")?;
                for &node in nodes.iter() {
                    format_ind(arena, node, f, locals, env, spacing, indent + 1)?;
                }
                writeln!(f, "{indent_str}]")?;
            }
            Case(case) => {
                writeln!(f, "{indent_str}match")?;
                format_ind(arena, case.value, f, locals, env, spacing, indent + 1)?;
                for (alternative, node) in &case.alternatives {
                    write!(f, "{indent_str}case ",)?;
                    write!(f, "{alternative}")?;
                    writeln!(f)?;
                    format_ind(arena, *node, f, locals, env, spacing, indent + 1)?;
                }
                writeln!(f, "{indent_str}default")?;
                format_ind(arena, case.default, f, locals, env, spacing, indent + 1)?;
            }
            Loop(node) => {
                writeln!(f, "{indent_str}loop {}", node.label)?;
                format_ind(arena, node.body, f, locals, env, spacing, indent + 1)?;
            }
            Break(node) => {
                writeln!(f, "{indent_str}break {}", node.label)?;
                format_ind(arena, node.value, f, locals, env, spacing, indent + 1)?;
            }
            Continue(node) => {
                writeln!(f, "{indent_str}continue {}", node.label)?;
            }
            CheckCallDepth => {
                writeln!(f, "{indent_str}check call depth")?;
            }
            CheckFuel => {
                writeln!(f, "{indent_str}check fuel")?;
            }
        };
        write!(f, "{indent_str}↳ {}", self.ty.format_with(env))?;
        if !self.effects.is_empty() {
            write!(f, " ! {}", self.effects.format_with(env))?;
        }
        writeln!(f)
    }

    pub(crate) fn type_at(&self, arena: &NodeArena<P>, pos: usize) -> Option<Type> {
        // Early exit if the position is outside the node's span.
        if pos < self.span.start_usize() || pos >= self.span.end_usize() {
            return None;
        }

        // Look into children.
        use NodeKind::*;
        match &self.kind {
            Immediate(_) | Uninit => {}
            BuildClosure(build_closure) => {
                if let Some(ty) = type_at(arena, build_closure.function, pos) {
                    return Some(ty);
                }
                // We do not look into captures as they are generated code.
            }
            BuildSubscriptValue(build) => {
                if let Some(ty) = type_at(arena, build.subscript, pos) {
                    return Some(ty);
                }
                // We do not look into evidence captures as they are generated code.
            }
            FunctionApply(app) => {
                if let Some(ty) = type_at(arena, app.function, pos) {
                    return Some(ty);
                }
                for arg in &app.arguments {
                    if let Some(ty) = type_at(arena, arg.value, pos) {
                        return Some(ty);
                    }
                }
            }
            SubscriptApply(app) => {
                if let Some(ty) = type_at(arena, app.subscript, pos) {
                    return Some(ty);
                }
                for arg in &app.arguments {
                    if let Some(ty) = type_at(arena, arg.value, pos) {
                        return Some(ty);
                    }
                }
            }
            CloneClosureEnv(node) => {
                if let Some(ty) = type_at(arena, node.source, pos) {
                    return Some(ty);
                }
            }
            DropClosureEnv(node) => {
                if let Some(ty) = type_at(arena, node.target, pos) {
                    return Some(ty);
                }
            }
            CloneSubscriptValue(node) => {
                if let Some(ty) = type_at(arena, node.source, pos) {
                    return Some(ty);
                }
            }
            DropSubscriptValue(node) => {
                if let Some(ty) = type_at(arena, node.target, pos) {
                    return Some(ty);
                }
            }
            CloneValue(node) => {
                if let Some(ty) = type_at(arena, node.source, pos) {
                    return Some(ty);
                }
            }
            DropValue(node) => {
                if let Some(ty) = type_at(arena, node.target, pos) {
                    return Some(ty);
                }
            }
            StaticApply(app) => {
                for arg in &app.arguments {
                    if let Some(ty) = type_at(arena, arg.value, pos) {
                        return Some(ty);
                    }
                }
            }
            TraitMethodApply(app) => {
                if let Some(ty) = app.type_at(arena, pos) {
                    return Some(ty);
                }
            }
            GetFunction(_) | GetSubscript(_) => {
                // These nodes don't contain child expressions with types.
            }
            GetTraitMethod(_) => {
                // GetTraitMethod nodes don't contain child expressions with types
            }
            GetTraitAssociatedConst(_) => {
                // GetTraitAssociatedConst nodes don't contain child expressions with types
            }
            GetVariantPayloadStorage(_) => {
                // GetVariantPayloadStorage nodes don't contain child expressions with types
            }
            GetTraitDictionary(_) => {
                // GetTraitDictionary nodes don't contain child expressions with types
            }
            GetDictionary(_) => {
                // GetDictionary nodes don't contain child expressions with types
            }
            LoadDictionary(_) | LoadSubscriptEvidence(_) | LoadVariantPayloadStorageEvidence(_) => {
            }
            GetDictionaryFunction(node) => {
                if let Some(ty) = type_at(arena, node.dictionary, pos) {
                    return Some(ty);
                }
            }
            CallDictionaryFunction(node) => {
                if let Some(ty) = type_at(arena, node.dictionary, pos) {
                    return Some(ty);
                }
                for arg in &node.arguments {
                    if let Some(ty) = type_at(arena, arg.value, pos) {
                        return Some(ty);
                    }
                }
            }
            StoreLocal(store) => {
                if let Some(ty) = type_at(arena, store.value, pos) {
                    return Some(ty);
                }
            }
            TakeLocalValue(_) => {}
            LoadLocal(_) => {}
            Return(node) => {
                if let Some(ty) = type_at(arena, *node, pos) {
                    return Some(ty);
                }
            }
            Yield(node) => {
                if let Some(ty) = type_at(arena, *node, pos) {
                    return Some(ty);
                }
            }
            WithYielded(node) => {
                if let Some(ty) = type_at(arena, node.accessor, pos) {
                    return Some(ty);
                }
                if let Some(ty) = type_at(arena, node.body, pos) {
                    return Some(ty);
                }
            }
            WithPlace(node) => {
                if let Some(ty) = type_at(arena, node.place, pos) {
                    return Some(ty);
                }
                if let Some(ty) = type_at(arena, node.body, pos) {
                    return Some(ty);
                }
            }
            Block(block) => {
                for &child in block.body.iter() {
                    if let Some(ty) = type_at(arena, child, pos) {
                        return Some(ty);
                    }
                }
            }
            Assign(assignment) => {
                if let Some(ty) = type_at(arena, assignment.place, pos) {
                    return Some(ty);
                }
                if let Some(ty) = type_at(arena, assignment.value, pos) {
                    return Some(ty);
                }
            }
            Tuple(nodes) => {
                for &child in nodes.iter() {
                    if let Some(ty) = type_at(arena, child, pos) {
                        return Some(ty);
                    }
                }
            }
            Project(node) => {
                if let Some(ty) = type_at(arena, node.value, pos) {
                    return Some(ty);
                }
            }
            Record(nodes) => {
                for &child in nodes.iter() {
                    if let Some(ty) = type_at(arena, child, pos) {
                        return Some(ty);
                    }
                }
            }
            FieldAccess(node) => {
                if let Some(ty) = node.type_at(arena, pos) {
                    return Some(ty);
                }
            }
            PendingAssignment(plan) => {
                if let Some(ty) = plan.type_at(arena, pos) {
                    return Some(ty);
                }
            }
            PendingArgument(argument) => {
                if let Some(ty) = argument.type_at(arena, pos) {
                    return Some(ty);
                }
            }
            Variant(node) => {
                if let Some(ty) = type_at(arena, node.payload, pos) {
                    return Some(ty);
                }
            }
            Array(nodes) => {
                for &node in nodes.iter() {
                    if let Some(ty) = type_at(arena, node, pos) {
                        return Some(ty);
                    }
                }
            }
            Case(case) => {
                if let Some(ty) = type_at(arena, case.value, pos) {
                    return Some(ty);
                }
                for (_, node) in &case.alternatives {
                    if let Some(ty) = type_at(arena, *node, pos) {
                        return Some(ty);
                    }
                }
                if let Some(ty) = type_at(arena, case.default, pos) {
                    return Some(ty);
                }
            }
            Loop(node) => {
                if let Some(ty) = type_at(arena, node.body, pos) {
                    return Some(ty);
                }
            }
            Break(node) => {
                if let Some(ty) = type_at(arena, node.value, pos) {
                    return Some(ty);
                }
            }
            CheckCallDepth | CheckFuel | Continue(_) => {}
        }

        // No children has this position, return our type.
        Some(self.ty)
    }
}

impl Node {
    pub(crate) fn unbound_ty_vars(
        &self,
        arena: &NodeArena,
        result: &mut UnboundTyVars,
        ignore: &[TypeVar],
    ) {
        use NodeKind::*;
        // Add type variables for this node.
        self.unbound_ty_vars_in_ty(&self.ty, result, ignore);
        // Recurse.
        match &self.kind {
            Immediate(_) | Uninit => {} // no need to look into the value's type as it is already in this node's type
            BuildClosure(_) => {
                // no need to look into the value's type as it is already in this node's type
            }
            BuildSubscriptValue(_) => {
                // no need to look into the value's type as it is already in this node's type
            }
            FunctionApply(app) => {
                for arg in &app.arguments {
                    unbound_ty_vars(arena, arg.value, result, ignore);
                }
            }
            SubscriptApply(app) => {
                unbound_ty_vars(arena, app.subscript, result, ignore);
                for arg in &app.arguments {
                    unbound_ty_vars(arena, arg.value, result, ignore);
                }
            }
            CloneClosureEnv(node) => {
                unbound_ty_vars(arena, node.source, result, ignore);
            }
            DropClosureEnv(node) => unbound_ty_vars(arena, node.target, result, ignore),
            CloneSubscriptValue(node) => unbound_ty_vars(arena, node.source, result, ignore),
            DropSubscriptValue(node) => unbound_ty_vars(arena, node.target, result, ignore),
            CloneValue(node) => unbound_ty_vars(arena, node.source, result, ignore),
            DropValue(node) => unbound_ty_vars(arena, node.target, result, ignore),
            StaticApply(app) => {
                for arg in &app.arguments {
                    unbound_ty_vars(arena, arg.value, result, ignore);
                }
            }
            TraitMethodApply(app) => {
                for arg in &app.arguments {
                    unbound_ty_vars(arena, arg.value, result, ignore);
                }
            }
            GetFunction(_) | GetSubscript(_) => {
                // no need to look into the value's type as it is already in this node's type
            }
            GetTraitMethod(_) => {}
            GetTraitAssociatedConst(get_const) => {
                for ty in &get_const.input_tys {
                    self.unbound_ty_vars_in_ty(ty, result, ignore);
                }
                for ty in &get_const.output_tys {
                    self.unbound_ty_vars_in_ty(ty, result, ignore);
                }
            }
            GetVariantPayloadStorage(get_storage) => {
                self.unbound_ty_vars_in_ty(&get_storage.variant_ty, result, ignore);
                self.unbound_ty_vars_in_ty(&get_storage.payload_ty, result, ignore);
            }
            GetTraitDictionary(get_dict) => {
                for ty in &get_dict.input_tys {
                    self.unbound_ty_vars_in_ty(ty, result, ignore);
                }
                for ty in &get_dict.output_tys {
                    self.unbound_ty_vars_in_ty(ty, result, ignore);
                }
            }
            GetDictionary(_) => {
                // no need to look into the dictionary's type as it is already in this node's type
            }
            LoadDictionary(_) | LoadSubscriptEvidence(_) | LoadVariantPayloadStorageEvidence(_) => {
            }
            GetDictionaryFunction(node) => {
                unbound_ty_vars(arena, node.dictionary, result, ignore);
            }
            CallDictionaryFunction(node) => {
                unbound_ty_vars(arena, node.dictionary, result, ignore);
                for arg in &node.arguments {
                    unbound_ty_vars(arena, arg.value, result, ignore);
                }
            }
            StoreLocal(node) => unbound_ty_vars(arena, node.value, result, ignore),
            TakeLocalValue(_) => {}
            LoadLocal(_) => {}
            Return(node) => unbound_ty_vars(arena, *node, result, ignore),
            Yield(node) => unbound_ty_vars(arena, *node, result, ignore),
            WithYielded(node) => {
                unbound_ty_vars(arena, node.accessor, result, ignore);
                unbound_ty_vars(arena, node.body, result, ignore);
            }
            WithPlace(node) => {
                unbound_ty_vars(arena, node.place, result, ignore);
                unbound_ty_vars(arena, node.body, result, ignore);
            }
            Block(block) => block
                .body
                .iter()
                .for_each(|&node| unbound_ty_vars(arena, node, result, ignore)),
            Assign(assignment) => {
                unbound_ty_vars(arena, assignment.place, result, ignore);
                unbound_ty_vars(arena, assignment.value, result, ignore);
            }
            PendingAssignment(plan) => {
                for child in plan.children() {
                    unbound_ty_vars(arena, child, result, ignore);
                }
                if let self::PendingAssignment::DivergingInputs { argument_types, .. } = &**plan {
                    for arg in argument_types {
                        self.unbound_ty_vars_in_ty(&arg.ty, result, ignore);
                    }
                }
            }
            PendingArgument(argument) => {
                unbound_ty_vars(arena, argument.chain, result, ignore);
                unbound_ty_vars(arena, argument.body, result, ignore);
            }
            Tuple(nodes) => nodes
                .iter()
                .for_each(|&node| unbound_ty_vars(arena, node, result, ignore)),
            Project(node) => unbound_ty_vars(arena, node.value, result, ignore),
            Record(nodes) => nodes
                .iter()
                .for_each(|&node| unbound_ty_vars(arena, node, result, ignore)),
            FieldAccess(node) => unbound_ty_vars(arena, node.value, result, ignore),
            Variant(node) => unbound_ty_vars(arena, node.payload, result, ignore),
            Array(nodes) => nodes
                .iter()
                .for_each(|&node| unbound_ty_vars(arena, node, result, ignore)),
            Case(case) => {
                unbound_ty_vars(arena, case.value, result, ignore);
                case.alternatives.iter().for_each(|(_, node)| {
                    unbound_ty_vars(arena, *node, result, ignore);
                });
                unbound_ty_vars(arena, case.default, result, ignore);
            }
            Loop(node) => {
                unbound_ty_vars(arena, node.body, result, ignore);
            }
            Break(node) => {
                unbound_ty_vars(arena, node.value, result, ignore);
            }
            CheckCallDepth | CheckFuel | Continue(_) => {}
        }
    }

    pub(crate) fn unbound_ty_vars_in_ty(
        &self,
        ty: &impl CastableToType,
        result: &mut UnboundTyVars,
        ignore: &[TypeVar],
    ) {
        ty.inner_ty_vars().iter().for_each(|ty_var| {
            if !ignore.contains(ty_var) {
                result
                    .entry(*ty_var)
                    .or_default()
                    .push(ty.to_type(), self.span);
            }
        });
    }
}

/// Instantiate a node and its children in place with a type mapper.
pub(crate) fn instantiate_node_in_place<M: TypeMapper>(
    arena: &mut NodeArena,
    node_id: NodeId,
    mapper: &mut M,
) {
    use NodeKind::*;
    // Instantiate children first
    let children = arena[node_id].kind.child_node_ids();
    for child in children {
        instantiate_node_in_place(arena, child, mapper);
    }
    // Then modify this node's kind-specific data
    match &mut arena[node_id].kind {
        PendingAssignment(plan) => {
            if let self::PendingAssignment::DivergingInputs { argument_types, .. } = &mut **plan {
                for arg in argument_types {
                    arg.ty = arg.ty.map(mapper);
                    arg.mut_ty = mapper.map_mut_type(arg.mut_ty);
                }
            }
        }
        FunctionApply(app) => {
            app.ty = app.ty.map(mapper);
        }
        SubscriptApply(app) => {
            app.ty = app.ty.map(mapper);
        }
        StaticApply(app) => {
            app.ty = app.ty.map(mapper);
            app.inst_data.instantiate_in_place(mapper);
        }
        TraitMethodApply(app) => {
            app.ty = app.ty.map(mapper);
            instantiate_types_in_place(&mut app.input_tys, mapper);
            instantiate_types_in_place(&mut app.output_tys, mapper);
            instantiate_effect_types_in_place(&mut app.output_effs, mapper);
            app.inst_data.instantiate_in_place(mapper);
        }
        GetFunction(get_fn) => {
            get_fn.inst_data.instantiate_in_place(mapper);
        }
        GetSubscript(get_subscript) => {
            get_subscript.inst_data.instantiate_in_place(mapper);
        }
        GetTraitMethod(get_method) => {
            instantiate_types_in_place(&mut get_method.input_tys, mapper);
            instantiate_types_in_place(&mut get_method.output_tys, mapper);
            instantiate_effect_types_in_place(&mut get_method.output_effs, mapper);
            get_method.inst_data.instantiate_in_place(mapper);
        }
        GetTraitAssociatedConst(get_const) => {
            instantiate_types_in_place(&mut get_const.input_tys, mapper);
            instantiate_types_in_place(&mut get_const.output_tys, mapper);
            instantiate_effect_types_in_place(&mut get_const.output_effs, mapper);
        }
        GetVariantPayloadStorage(get_storage) => {
            get_storage.variant_ty = get_storage.variant_ty.map(mapper);
            get_storage.payload_ty = get_storage.payload_ty.map(mapper);
        }
        GetTraitDictionary(get_dict) => {
            instantiate_types_in_place(&mut get_dict.input_tys, mapper);
            instantiate_types_in_place(&mut get_dict.output_tys, mapper);
            instantiate_effect_types_in_place(&mut get_dict.output_effs, mapper);
        }
        CallDictionaryFunction(call) => {
            call.ty = call.ty.map(mapper);
            if let Some(output_effs) = &mut call.output_effs {
                instantiate_effect_types_in_place(output_effs, mapper);
            }
        }
        _ => {}
    }
    arena[node_id].ty = arena[node_id].ty.map(mapper);
    arena[node_id].effects = mapper.map_effect_type(&arena[node_id].effects);
}

#[derive(new)]
pub struct ExprDisplay<'a> {
    pub body: ENodeId,
    pub locals: &'a [LocalDecl<Elaborated>],
}

impl FormatWith<TypeDisplayEnv<'_, '_>> for ExprDisplay<'_> {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &TypeDisplayEnv<'_, '_>) -> fmt::Result {
        let arena = &env.module_env.current.hir_arena;
        format_ind(arena, self.body, f, self.locals, env, 0, 0)
    }
}
