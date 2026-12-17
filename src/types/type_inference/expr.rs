// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{borrow::Borrow, iter::once, mem};

use derive_new::new;
use ena::unify::InPlaceUnificationTable;
use smallvec::SmallVec;
use ustr::{Ustr, ustr};

use super::{
    effect_solver::EffectConstraintOrigin,
    substitution::InstSubst,
    written_generics::{WrittenGenerics, WrittenVariables},
};
use crate::{
    FxHashMap, FxHashSet,
    ast::{
        self, DExprArena, DExprId, Desugared, ExprKind, Pattern, PatternConstraintKind,
        PatternKind, PatternVar, Phase, PropertyAccess, RecordField, RecordFields, TypeSpan,
        UnnamedArg, UstrSpan,
    },
    compiler::{
        diagnostics::{CompilationWarning, NameKind},
        error::{
            ADTAccessType, CompilationErrorImpl, DuplicatedFieldContext, FieldAccessSite,
            FunctionCallSuggestion, InternalCompilationError, InvalidFieldCallKind,
            InvalidLoopControlKind, InvalidSubscriptDefinitionKind, InvalidSubscriptUseKind,
            InvalidYieldKind, LoopControlKind, ProductShape, SubscriptDefinitionSubject,
            UnsafeFeature, UnsupportedSubscriptFeatureKind, WhatIsNotAProductType,
        },
        lints::{PatternNames, check_name, report_needless_returns_in_tail},
    },
    containers::{SVec2, b, continuous_hashmap_to_vec},
    format::FormatWith,
    hir::{
        self, CallArgument, DrivenArgument, DrivenCallId, FieldAccess as HirFieldAccess,
        FieldAccessTakes, LoopId, NodeArena, NodeId, NodeKind, Project as HirProject, StaticCallee,
        StoreLocal, SubscriptMemberCallee, SubscriptMemberFunction, Variant as HirVariant,
        addressor_place_base_argument_index,
        borrow_checker::{BorrowContext, argument_snapshots},
        function::{ArgConvention, CallableDefinition, arg_convention},
        hir_syn,
        r#match::VariantMatch,
        node_is_place_reference, node_is_stable_place_reference,
        node_is_stable_storage_place_reference, node_may_be_place_reference,
        place_resolution_may_create_temp,
        value::LiteralValue,
    },
    internal_compilation_error,
    module::{
        DeferredLocalStorage, FunctionId, LocalAssignmentMode, LocalDecl, LocalDeclId, LocalDecls,
        LocalFunctionId, ModuleEnv, ModuleFunctionSpans, PendingFunctionBody, PendingLocalClone,
        PendingLocalDrop, PendingModuleFunction, PendingTakeLocalValueMode, ProjectionIndex,
        ProjectionKey, ResolvedLocalDrop, SubscriptDefinition, SubscriptId, SubscriptMemberKind,
        TraitId, TypeDefLookupResult,
        id::{Id, IdVec},
    },
    parser::location::Location,
    std::{
        array::array_type_def,
        core_traits_names::{REPR_TRAIT_NAME, VALUE_TRAIT_NAME},
        math::int_type,
        string::{STRING_FROM_STATIC_FUNCTION_NAME, StaticStr, static_str_type, string_type},
    },
    types::{
        effects::{
            EffType, Effect, EffectVar, EffectsInstSubst, PrimitiveEffect, effect, no_effects,
        },
        mutability::{MutType, MutVar, MutVarKey},
        never::reject_reserved_name,
        spelling,
        r#trait::{FreshVariables, Trait, TraitMethodIndex},
        trait_solver::{TraitSolver, TraitSolverProbe},
        r#type::{
            ArgumentId, CallImplType, CallResultConvention, FnArgType, FnType, NativeType,
            SubscriptArgType, SubscriptMemberConvention, SubscriptMemberType, SubscriptType,
            TyVarKey, Type, TypeInstSubst, TypeKind, TypeVar,
        },
        type_like::TypeLike,
        type_mapper::{BitmapInstantiationMapper, TypeMapper},
        type_scheme::{ConstraintOrigin, ProjectionRequirementKind, PubTypeConstraint, TypeScheme},
        typing_env::{
            HeldValue, LateFact, LocalScope, LoopFrame, OpenSlide, SlideFailure, TypingEnv,
            is_compiler_callable_only_method,
        },
    },
};

fn value_trait_id(env: &TypingEnv<'_>) -> TraitId {
    env.module_env.expect_std_trait_id(VALUE_TRAIT_NAME)
}

fn repr_trait_id(env: &TypingEnv<'_>) -> TraitId {
    env.module_env.expect_std_trait_id(REPR_TRAIT_NAME)
}

enum IdentifierUse {
    Value,
    Call(usize),
    AssignmentTarget { needs_mut: bool },
}

/// Only unresolved names used as values can introduce structural variants.
fn implicit_variant_tag(
    env: &mut TypingEnv,
    path: &ast::Path,
    path_span: Location,
    usage: IdentifierUse,
) -> Result<Ustr, InternalCompilationError> {
    let &[(name, span)] = path.segments.as_slice() else {
        return Err(internal_compilation_error!(InvalidVariantConstructor {
            span: path_span
        }));
    };
    reject_reserved_name(name, span)?;
    if let IdentifierUse::AssignmentTarget { needs_mut } = usage {
        return Err(internal_compilation_error!(UndeclaredAssignment {
            name,
            span,
            needs_mut,
        }));
    }
    let suggestion = match usage {
        IdentifierUse::Call(arity)
            if name.starts_with(char::is_lowercase) && !span.is_synthesized() =>
        {
            spelling::suggest_callable(env, name, arity)
        }
        _ => None,
    };
    check_name(
        (name, span),
        NameKind::ImplicitVariant { suggestion },
        env.warnings,
    );
    Ok(name)
}

fn split_inferred_trait_associated_const_path(path: &ast::Path) -> Option<(ast::Path, UstrSpan)> {
    let (associated_const, trait_segments) = path.segments.split_last()?;
    if trait_segments.is_empty() {
        return None;
    }
    Some((ast::Path::new(trait_segments.to_vec()), *associated_const))
}

use super::{
    constraints::{MutConstraint, TypeConstraint},
    effect_solver::EffectSolver,
    evidence_uses::{EvidenceUses, GivenId},
    unify::{AccessedSubscript, OpenMode, UnifiedTypeInference},
};

fn compiler_only_trait_method_use_error(
    trait_id: TraitId,
    trait_def: &Trait,
    method_index: TraitMethodIndex,
    span: Location,
) -> InternalCompilationError {
    internal_compilation_error!(CompilerOnlyTraitMethodUse {
        trait_ref: trait_id,
        method_name: trait_def.method(method_index).0,
        span,
    })
}

fn loop_control_error(
    control: LoopControlKind,
    kind: InvalidLoopControlKind,
    span: Location,
) -> InternalCompilationError {
    internal_compilation_error!(InvalidLoopControl {
        control,
        kind,
        span,
    })
}

/// A reference to a function of a recursive group, in a body of that group.
#[derive(Debug, Clone)]
pub(crate) struct GroupReference {
    pub(crate) function: FunctionId,
    /// The type of the function at this reference: the types of its group, and effects of
    /// this reference alone.
    pub(crate) fn_ty: FnType,
    pub(crate) span: Location,
}

/// The receiver and full expression of a built-in array access.
#[derive(Debug, Clone, Copy)]
pub(super) struct IndexAccess {
    pub receiver_span: Location,
    pub span: Location,
}

/// A field used as the callee of a call. Its lookup can fail either while
/// inferring the access chain or later when solving projection constraints.
#[derive(Debug, Clone)]
pub(super) struct FieldCall {
    suggestion: Option<FunctionCallSuggestion>,
    name: UstrSpan,
    callee_span: Location,
    call_span: Location,
}

impl FieldCall {
    pub(super) fn refine(
        error: &InternalCompilationError,
        calls: &[Self],
    ) -> Option<InternalCompilationError> {
        use ADTAccessType::{RecordAccess, Variant};
        use CompilationErrorImpl::*;
        let at = |span: &Location| calls.iter().find(|call| call.name.1 == *span);
        let (call, kind) = match &**error {
            InconsistentADT {
                a_type: RecordAccess,
                a_span: span,
                b_type: Variant,
                ..
            }
            | InconsistentADT {
                b_type: RecordAccess,
                b_span: span,
                a_type: Variant,
                ..
            } => {
                let call = at(span)?;
                (
                    call,
                    InvalidFieldCallKind::Variant(None, call.suggestion.clone()),
                )
            }
            InvalidRecordField {
                record_ty,
                site: FieldAccessSite::Access { field_span, .. },
                ..
            }
            | InvalidRecordFieldAccess {
                record_ty,
                site: FieldAccessSite::Access { field_span, .. },
                ..
            } => {
                let call = at(field_span)?;
                let receiver = if record_ty.data().is_variant() {
                    InvalidFieldCallKind::Variant(Some(*record_ty), call.suggestion.clone())
                } else {
                    InvalidFieldCallKind::MissingField(*record_ty, call.suggestion.clone())
                };
                (call, receiver)
            }
            PrivateReprAccess {
                type_def,
                access_span,
                ..
            } if *type_def == array_type_def() => {
                let call = at(access_span)?;
                (call, InvalidFieldCallKind::Array(call.suggestion.clone()))
            }
            // Only a failed relation between the callee and its call diagnoses
            // the field itself. A function can also have the wrong signature.
            TypeMismatch {
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                ..
            } if expected_ty.is_function()
                && !current_ty.is_function()
                && !current_ty.data().is_variable() =>
            {
                let call = calls.iter().find(|call| {
                    call.callee_span == *current_span && call.call_span == *expected_span
                })?;
                (call, InvalidFieldCallKind::NotFunction(*current_ty))
            }
            _ => return None,
        };
        let (field, span) = call.name;
        Some(internal_compilation_error!(InvalidFieldCall {
            field,
            span,
            kind
        }))
    }
}

/// The type inference status, containing the unification table and the constraints
#[derive(Default, Debug)]
pub struct TypeInference {
    pub(crate) pattern_names: PatternNames,
    pub(crate) variant_matches: Vec<VariantMatch>,
    pub(super) indices: Vec<IndexAccess>,
    pub(super) field_calls: Vec<FieldCall>,
    /// Evidence supplied by the enclosing checked declaration, not obligations to select an impl.
    pub(super) given_constraints: Vec<PubTypeConstraint>,
    /// The givens that are the implementation being inferred, given to its methods; or for a
    /// default method, its trait and the parents that the trait requires, as it serves any
    /// implementation. Each is its own answer: another implementation that applies to it is
    /// not asked, as coherence relates them.
    pub(super) own_impls: Vec<GivenId>,
    /// Requirements known to hold, for which the declaration supplies no evidence, such as one
    /// that a written requirement implies but whose dictionary does not hold: each gives its
    /// outputs to an application equal to it, which the definition answers if it mentions
    /// nothing of the contract, and the caller otherwise.
    pub(super) derived_constraints: Vec<PubTypeConstraint>,
    /// The written requirements that the derived constraints follow from. With the written
    /// generics, their types are the contract, which the caller chooses.
    pub(super) contract_constraints: Vec<PubTypeConstraint>,
    /// Requirements of the contract that inference publishes rather than holds, those of each
    /// declaration together: those that a partial clause writes, and those that written
    /// requirements imply when they are not given. A prerequisite of an implementation holds
    /// through them, as through the others. Each is with the function that it is of, where
    /// the functions of a group each have their contract.
    pub(super) published_contract: Vec<(Option<LocalFunctionId>, Vec<PubTypeConstraint>)>,
    /// The type variables standing for generic parameters written by the enclosing declaration.
    pub(super) declared_generics: Vec<Type>,
    /// The declared generics that the inputs of the declaration determine: those that the header
    /// of an implementation writes only in its outputs. An implementation that applies to a
    /// requirement of the contract may fix them, as their requirements determine them.
    pub(super) determined_generics: Vec<Type>,
    /// The generics that the declarations write, which name the variables of an error.
    pub(super) written_generics: WrittenGenerics,
    /// For each function of a recursive group whose bodies are inferred together against their
    /// shapes, the types that its type quantifiers take: the group keeps one type instance, only
    /// effects vary.
    group_type_instances: FxHashMap<FunctionId, Vec<Type>>,
    /// The member functions of each subscript of that group.
    pub(super) group_subscripts: FxHashMap<SubscriptId, Vec<FunctionId>>,
    /// The references to the functions of that group, in the order the bodies make them.
    group_references: Vec<GroupReference>,
    /// Whether equal trait applications share their outputs only within one function.
    pub(super) applications_per_function: bool,
    pub(super) evidence_uses: EvidenceUses,
    pub(super) ty_unification_table: InPlaceUnificationTable<TyVarKey>,
    pub(super) ty_constraints: Vec<TypeConstraint>,
    pub(super) mut_unification_table: InPlaceUnificationTable<MutVarKey>,
    pub(super) mut_constraints: Vec<MutConstraint>,
    /// The modes of the parameters of callees whose type is not known where they are called:
    /// solving types decides them, where every other mutability is decided before.
    pub(super) open_modes: Vec<OpenMode>,
    pub(super) ty_coverage_constraints: Vec<(Location, Type, Vec<LiteralValue>)>,
    pub(super) effects: EffectSolver,
    /// Memoised results of `TrivialCopy` solver probes keyed by the queried concrete type.
    trivial_copy_cache: FxHashMap<Type, bool>,
    projection_subscript_miss_cache: FxHashSet<ProjectionKey>,
    next_loop_id: LoopId,
    /// The bindings of the accessors whose bodies are being inferred, innermost last.
    accessor_bindings: Vec<LocalDeclId>,
    /// The number of the next call whose access-chain arguments are built within their
    /// accessors, as `DrivenArgument` names it.
    next_driven_call: DrivenCallId,
    /// The places of the arguments whose access chain is built apart, while that chain and
    /// what uses the argument are: such a place stands for what will use the argument, which
    /// is not known yet, so nothing is asked of a body that ends with it as of a value.
    pending_places: FxHashSet<NodeId>,
}

struct PreparedPlace {
    prefix: Vec<NodeId>,
    place: NodeId,
}

struct StaticCallFromCheckedArgs {
    callee: CheckedStaticCallee,
    inst_fn_ty: FnType,
    result_convention: CallResultConvention,
    inst_data: hir::FnInstData,
    args_node_ids: Vec<NodeId>,
    abi_arg_tys: Vec<FnArgType>,
    visible_arg_passing: Option<Vec<ArgConvention>>,
    result_mut_ty: MutType,
}

#[derive(Clone)]
enum CheckedStaticCallee {
    Function {
        function: FunctionId,
        function_path: Option<ast::Path>,
        function_span: Location,
        argument_names: Vec<Ustr>,
        argument_name_hint_policy: UnnamedArg,
    },
    TraitMethod {
        trait_id: TraitId,
        method_index: TraitMethodIndex,
        method_path: ast::Path,
        method_span: Location,
        arguments_unnamed: UnnamedArg,
        input_tys: Vec<Type>,
        output_tys: Vec<Type>,
        output_effs: Vec<EffType>,
    },
}

struct BuiltStaticCall {
    node: NodeKind,
    ty: Type,
    mut_ty: MutType,
    effects: EffType,
}

#[derive(Clone)]
struct PreparedStaticCallTarget {
    callee: CheckedStaticCallee,
    inst_fn_ty: FnType,
    result_convention: CallResultConvention,
    inst_data: hir::FnInstData,
    abi_arg_tys: Vec<FnArgType>,
    visible_arg_passing: Option<Vec<ArgConvention>>,
    result_mut_ty: MutType,
    have_trait_constraint: Option<PubTypeConstraint>,
}

#[derive(Clone)]
struct DrivenAccessChainArg {
    index: ArgumentId,
    access_chain: AccessChain,
    /// The access that the parameter asks, which is not known yet if a variable.
    mode: MutType,
}

/// What is left to check of an argument that is prepared before its call is built.
#[derive(Clone, Copy)]
enum PreparedCheck {
    /// Nothing: it was checked where it was evaluated, before the accessors of a later
    /// argument.
    Done,
    /// That its type fits its parameter: it is the place of an access chain built with the
    /// mode of that parameter.
    Type,
    /// That its type fits its parameter, and that it is as mutable as the parameter asks: it
    /// is the receiver of an access, inferred before the access is.
    TypeAndMutability(MutType),
}

/// An argument that is prepared before its call is built.
#[derive(Clone, Copy)]
struct PreparedDrivenArg {
    index: ArgumentId,
    node: NodeId,
    ty: Type,
    check: PreparedCheck,
}

/// The receiver of an access through a subscript, inferred before the access: the place, or
/// the value, that the access chain gives so far.
#[derive(Clone, Copy)]
struct SubscriptReceiver {
    node: NodeId,
    ty: Type,
    mut_ty: MutType,
    /// The access that the steps giving the receiver take: at least the one that the subscript
    /// asks of its receiver.
    access: MutType,
}

impl SubscriptReceiver {
    /// The receiver as the first argument of its access.
    fn prepared(self) -> PreparedDrivenArg {
        PreparedDrivenArg {
            index: ArgumentId::RECEIVER,
            node: self.node,
            ty: self.ty,
            check: PreparedCheck::TypeAndMutability(self.mut_ty),
        }
    }
}

#[derive(Clone, Debug)]
enum AccessChainStep {
    Field {
        name: UstrSpan,
        base_span: Location,
        expr_span: Location,
    },
    Index {
        index: DExprId,
        array_span: Location,
        expr_span: Location,
    },
    NamedSubscript {
        data: ast::NamedSubscriptData<Desugared>,
    },
    Project {
        index: (usize, Location),
        base_span: Location,
        expr_span: Location,
    },
}

#[derive(Clone, Debug)]
struct AccessChain {
    root: DExprId,
    steps: Vec<AccessChainStep>,
}

struct AccessChainPlan {
    chain: AccessChain,
    contains_named_subscript: bool,
}

type WithYieldedBodyBuilder<'a> = Box<
    dyn FnOnce(
            &mut TypeInference,
            &mut TypingEnv,
            NodeId,
            Type,
            bool,
        ) -> Result<(NodeId, Type), InternalCompilationError>
        + 'a,
>;

/// What an access chain is built for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AccessChainUse {
    /// Anything but the two others: what the chain opens, opens where the chain is written.
    Ordinary,
    /// The destination of an assignment, which opens once its inputs are evaluated.
    Destination,
    /// An argument of an access that a destination goes through. If it is taken as a place, it
    /// opens with the destination.
    DestinationArgument,
}

impl AccessChainUse {
    fn access(self) -> hir::PlaceAccess {
        match self {
            Self::Destination => hir::PlaceAccess::Exclusive,
            Self::Ordinary | Self::DestinationArgument => hir::PlaceAccess::Alias,
        }
    }

    /// Whether the chain belongs to a destination: the inputs of an access that diverges are
    /// then kept apart from what opens before it.
    fn prepares_assignment(self) -> bool {
        self != Self::Ordinary
    }

    /// The use of the chain of an argument of an access that this chain goes through.
    fn of_argument(self, mode: MutType) -> Self {
        if self.prepares_assignment() && mode != MutType::constant() {
            Self::DestinationArgument
        } else {
            Self::Ordinary
        }
    }
}

/// What a call that is built within the accessors of its access-chain arguments is.
#[derive(Clone, Copy)]
enum DrivenCallKind {
    /// A call of a function that is named where it is written. A place that it returns is
    /// rooted in its first argument.
    Static { returns_place: bool },
    /// A call through a function value, which is evaluated before the arguments.
    Value,
    /// An access through a subscript. Its receiver, the first argument, is evaluated first,
    /// then the subscript value if the access goes through one, then the other arguments.
    /// `rooted_receiver` tells that the place that the access gives is within the receiver, or
    /// may be, as long as the member that it takes is not known.
    Subscript { rooted_receiver: bool },
}

impl DrivenCallKind {
    /// Whether an argument taken by value is read where it is written, what its chain opens
    /// ending there: so for an access through a subscript. A call keeps what the chains of
    /// its arguments open around it, however it takes them.
    fn reads_values_first(self) -> bool {
        matches!(self, Self::Subscript { .. })
    }

    /// The argument that a returned place stays rooted in, if the call returns one: it names
    /// storage, whatever the call reads of it.
    fn rooted_base(self) -> Option<ArgumentId> {
        match self {
            Self::Static { returns_place } => returns_place.then_some(ArgumentId::RECEIVER),
            Self::Subscript { rooted_receiver } => rooted_receiver.then_some(ArgumentId::RECEIVER),
            Self::Value => None,
        }
    }
}

/// A call that is built within the accessors of its access-chain arguments.
#[derive(Clone, Copy)]
struct DrivenCall<'a> {
    id: DrivenCallId,
    kind: DrivenCallKind,
    args: &'a [DExprId],
    arg_tys: &'a [FnArgType],
    callee_span: Location,
    /// The access-chain arguments, in the order they are written.
    drivers: &'a [DrivenAccessChainArg],
    /// The last of them whose chain may run code where it opens, or is placed once its mode
    /// is known, which binds its place where it is written: what is written before it is
    /// evaluated before it.
    last_running: Option<ArgumentId>,
    /// What the chain that the call is an access of is built for.
    chain_use: AccessChainUse,
    expr_span: Location,
}

impl DrivenCall<'_> {
    /// Whether the chain of an argument may run code where it opens: what is evaluated before
    /// the arguments, a function value, a receiver or a subscript value, is evaluated before.
    fn runs_code(&self) -> bool {
        self.last_running.is_some()
    }

    /// Whether the argument `index` is evaluated before the call is built.
    fn evaluates_first(&self, index: ArgumentId) -> bool {
        self.last_running.is_some_and(|last| index < last)
    }

    /// How the binding of the place of the argument `index`, taken with `mode`, is used.
    /// Storage that a returned place is rooted in is bound as that storage, never as its
    /// value.
    fn binding_mode(&self, index: ArgumentId, mode: MutType) -> MutType {
        if self.kind.rooted_base() == Some(index) {
            MutType::mutable()
        } else {
            mode
        }
    }
}

/// Builds a call once the access-chain arguments that it is built within are prepared.
type DrivenCallBuilder<'a> = Box<
    dyn FnOnce(
            &mut TypeInference,
            &mut TypingEnv,
            Vec<PreparedDrivenArg>,
        ) -> Result<(NodeId, MutType), InternalCompilationError>
        + 'a,
>;

/// Builds an access through a subscript, and what uses it, once its arguments are checked:
/// the subscript value if the access goes through one, then the nodes of the arguments and
/// their effects, and whether one of them diverges.
type CheckedSubscriptArgsBuilder<'a> = Box<
    dyn FnOnce(
            &mut TypeInference,
            &mut TypingEnv,
            Option<NodeId>,
            (Vec<NodeId>, EffType, bool),
        ) -> Result<(NodeId, MutType), InternalCompilationError>
        + 'a,
>;

/// Builds what uses an access through a subscript, once that access is prepared.
type SubscriptAccessBuilder<'a> = Box<
    dyn FnOnce(
            &mut TypeInference,
            &mut TypingEnv,
            PreparedNamedSubscriptAccessor,
        ) -> Result<(NodeId, MutType), InternalCompilationError>
        + 'a,
>;

/// The call that an access makes through a subscript: its type, and how it gives its result.
struct SubscriptAccessCallType {
    fn_ty: FnType,
    result_convention: CallResultConvention,
    provenance: SubscriptMemberConvention,
    /// Whether what runs after the member yielded may fail, as far as is known here.
    slide_failure: SlideFailure,
}

/// The call of the member of a subscript named at an access, before its arguments.
struct SubscriptMemberCall {
    callee: SubscriptMemberCallee,
    call_ty: SubscriptAccessCallType,
    inst_data: hir::FnInstData,
    function_path: Option<ast::Path>,
    function_span: Location,
    argument_names: Vec<Ustr>,
    argument_name_hint_policy: UnnamedArg,
}

/// Inferred accessor call data for a named subscript projection.
struct NamedSubscriptCall {
    node: NodeId,
    ty: Type,
    effects: EffType,
    provenance: SubscriptMemberConvention,
    /// Whether what runs after the accessor yielded may fail, as far as is known here: whether
    /// its member may. What the accessor evaluates before calling it does not count. Nothing is
    /// known here for an access through a field of a type not known yet: whether it takes a
    /// subscript is known once its requirement is answered.
    slide_failure: Option<SlideFailure>,
}

/// Prepared named subscript accessor, or the pre-yield divergence that prevents one.
enum PreparedNamedSubscriptAccessor {
    /// The accessor call was emitted and can be driven by `WithYielded`.
    Ready(NamedSubscriptCall),
    /// Accessor argument evaluation diverges before any yielded place can exist.
    DivergedBeforeYield(NodeId),
}

impl FreshVariables for TypeInference {
    fn fresh_type(&mut self) -> Type {
        self.fresh_type_var_ty()
    }

    fn fresh_effect(&mut self) -> EffType {
        self.fresh_effect_var_ty()
    }
}

impl TypeInference {
    pub fn new_empty() -> Self {
        Self::default()
    }

    // TODO: improve error reporting by storing the span of the expression triggering the fresh variable creation
    pub fn fresh_type_var(&mut self) -> TypeVar {
        self.ty_unification_table.new_key(None)
    }

    pub fn fresh_type_var_ty(&mut self) -> Type {
        Type::variable(self.fresh_type_var())
    }

    pub fn fresh_type_var_tys(&mut self, count: usize) -> Vec<Type> {
        (0..count).map(|_| self.fresh_type_var_ty()).collect()
    }

    fn fresh_loop_id(&mut self) -> LoopId {
        let label = self.next_loop_id;
        self.next_loop_id = LoopId::from_index(label.as_index() + 1);
        label
    }

    fn resolve_loop_frame(
        loop_frames: &[LoopFrame],
        source_label: Option<UstrSpan>,
        span: Location,
        control: LoopControlKind,
    ) -> Result<usize, InternalCompilationError> {
        match source_label {
            Some(label) => loop_frames
                .iter()
                .rposition(|frame| {
                    frame
                        .source_label
                        .is_some_and(|frame_label| frame_label.0 == label.0)
                })
                .ok_or_else(|| {
                    loop_control_error(
                        control,
                        InvalidLoopControlKind::UnknownLabel { label: label.0 },
                        label.1,
                    )
                }),
            None => loop_frames.len().checked_sub(1).ok_or_else(|| {
                loop_control_error(control, InvalidLoopControlKind::OutsideLoop, span)
            }),
        }
    }

    /// Add the instantiated trait and parent constraints implied by a trait expression.
    fn add_instantiated_trait_assumptions(
        &mut self,
        env: &TypingEnv<'_>,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        span: Location,
    ) {
        let trait_def = env.module_env.trait_def(trait_id);
        let inst_subst = trait_def.param_subst_for(input_tys, output_tys, output_effs);
        let mut mapper = BitmapInstantiationMapper::new(&inst_subst);
        for constraint in trait_def
            .parent_constraints
            .iter()
            .chain(trait_def.constraints.iter())
        {
            let mut constraint = constraint.map(&mut mapper);
            constraint.instantiate_location(span);
            let parent = constraint.as_have_trait().map(
                |(_, trait_id, input_tys, output_tys, output_effs, _)| {
                    (
                        *trait_id,
                        input_tys.to_vec(),
                        output_tys.to_vec(),
                        output_effs.to_vec(),
                    )
                },
            );
            self.add_pub_constraint(constraint);
            if let Some((
                parent_trait_id,
                parent_input_tys,
                parent_output_tys,
                parent_output_effs,
            )) = parent
            {
                self.add_instantiated_trait_assumptions(
                    env,
                    parent_trait_id,
                    &parent_input_tys,
                    &parent_output_tys,
                    &parent_output_effs,
                    span,
                );
            }
        }
    }

    /// Infer a `Trait::CONST` or `Trait::<T>::CONST` expression.
    fn infer_trait_associated_const(
        &mut self,
        env: &mut TypingEnv,
        trait_id: TraitId,
        associated_const_name: UstrSpan,
        explicit_input_tys: Option<&[TypeSpan<Desugared>]>,
        expr_span: Location,
    ) -> Result<(NodeKind, Type, MutType, EffType), InternalCompilationError> {
        let trait_def = env.module_env.trait_def(trait_id);
        let Some(associated_const_index) =
            trait_def.associated_const_index(associated_const_name.0)
        else {
            return Err(internal_compilation_error!(InvalidVariantConstructor {
                span: associated_const_name.1,
            }));
        };
        let input_tys = if let Some(input_tys) = explicit_input_tys {
            if input_tys.len() != trait_def.input_type_count() as usize {
                return Err(internal_compilation_error!(WrongNumberOfArguments {
                    expected: trait_def.input_type_count() as usize,
                    expected_span: associated_const_name.1,
                    got: input_tys.len(),
                    got_span: expr_span,
                }));
            }
            input_tys
                .iter()
                .map(|(ty, _)| ty.map(&mut AnnotationTypeMapper::new(self, env.annotation_subst)))
                .collect::<Vec<_>>()
        } else {
            self.fresh_type_var_tys(trait_def.input_type_count() as usize)
        };
        let output_tys = self.fresh_type_var_tys(trait_def.output_type_count() as usize);
        let output_effs = (0..trait_def.output_effect_count())
            .map(|_| self.fresh_effect_var_ty())
            .collect::<Vec<_>>();
        self.add_pub_constraint(PubTypeConstraint::new_have_trait(
            trait_id,
            input_tys.clone(),
            output_tys.clone(),
            output_effs.clone(),
            expr_span,
        ));
        self.add_instantiated_trait_assumptions(
            env,
            trait_id,
            &input_tys,
            &output_tys,
            &output_effs,
            expr_span,
        );
        let associated_const_tys = trait_def.instantiate_associated_const_tys_for_tys(
            &input_tys,
            &output_tys,
            &output_effs,
        );
        let ty = associated_const_tys[associated_const_index.as_index()];
        let node = NodeKind::GetTraitAssociatedConst(b(hir::GetTraitAssociatedConst {
            trait_id,
            associated_const_index,
            associated_const_name: associated_const_name.0,
            associated_const_span: associated_const_name.1,
            input_tys,
            output_tys,
            output_effs,
        }));
        Ok((node, ty, MutType::constant(), no_effects()))
    }

    pub fn fresh_mut_var(&mut self) -> MutVar {
        self.mut_unification_table.new_key(None)
    }

    pub fn fresh_mut_var_ty(&mut self) -> MutType {
        MutType::Variable(self.fresh_mut_var())
    }

    pub fn fresh_effect_var(&mut self) -> EffectVar {
        self.effects.fresh_var()
    }

    pub fn fresh_effect_var_ty(&mut self) -> EffType {
        self.effects.fresh_var_ty()
    }

    /// A fresh variable for a declared effect parameter, which the body may not constrain.
    pub fn fresh_rigid_effect_var_ty(&mut self, name: Option<Ustr>) -> EffType {
        EffType::single_variable(self.effects.fresh_rigid_var(name))
    }

    /// Stop relating effects, for an inference that only seeks types.
    pub(crate) fn ignore_effects(&mut self) {
        self.effects.ignore_effects();
    }

    pub fn fresh_fn_arg(&mut self) -> FnArgType {
        FnArgType::new(self.fresh_type_var_ty(), self.fresh_mut_var_ty())
    }

    pub fn fresh_type_var_subst(&mut self, source: &[TypeVar]) -> TypeInstSubst {
        source
            .iter()
            .map(|&ty_var| (ty_var, self.fresh_type_var_ty()))
            .collect()
    }

    pub fn fresh_effect_var_subst(&mut self, source: &FxHashSet<EffectVar>) -> EffectsInstSubst {
        source
            .iter()
            .map(|&eff_var| (eff_var, self.fresh_effect_var_ty()))
            .collect()
    }

    /// Declare `generics` as written generic parameters: selecting an impl will not narrow them.
    pub(crate) fn add_declared_generics(&mut self, generics: impl IntoIterator<Item = Type>) {
        self.declared_generics.extend(generics);
    }

    /// Declare that the inputs of the declaration determine the declared generics `generics`,
    /// see [`Self::determined_generics`].
    pub(crate) fn add_determined_generics(&mut self, generics: impl IntoIterator<Item = Type>) {
        self.determined_generics.extend(generics);
    }

    /// Record that the declaration at `scope`, or each one of the inference if none, writes the
    /// type generics `tys` and the effect generics `effs`, by the variables that stand for them.
    pub(crate) fn add_written_generics(
        &mut self,
        scope: Option<Location>,
        tys: impl IntoIterator<Item = (Ustr, Type)>,
        effs: impl IntoIterator<Item = (Ustr, EffectVar)>,
    ) {
        self.written_generics.add(scope, tys, effs);
    }

    /// `error`, with the variables of its types named by the generics written where it is found.
    pub(crate) fn name_error(
        &mut self,
        error: InternalCompilationError,
    ) -> InternalCompilationError {
        self.name_error_in(error, None)
    }

    fn name_error_in(
        &mut self,
        error: InternalCompilationError,
        at: Option<Location>,
    ) -> InternalCompilationError {
        let written = mem::take(&mut self.written_generics);
        let error = written.name_error(error, at, self);
        self.written_generics = written;
        error
    }

    /// Give the functions of a recursive group one instance of their type quantifiers each, in
    /// quantifier order.
    pub(crate) fn set_group_type_instances(&mut self, instances: FxHashMap<FunctionId, Vec<Type>>) {
        self.group_type_instances = instances;
    }

    /// Give the member functions of each subscript of the recursive group, in the order of the
    /// members of its type.
    pub(crate) fn set_group_subscripts(
        &mut self,
        subscripts: FxHashMap<SubscriptId, Vec<FunctionId>>,
    ) {
        self.group_subscripts = subscripts;
    }

    /// Make the trait applications of each function of the recursive group its own: an output
    /// effect is of one function, also when another has the same application on the same types.
    pub(crate) fn set_applications_per_function(&mut self) {
        self.applications_per_function = true;
    }

    /// The references to the functions of the recursive group made so far.
    pub(crate) fn group_references(&self) -> &[GroupReference] {
        &self.group_references
    }

    /// Record which function makes each requirement, also when no evidence is given.
    pub(crate) fn track_requirement_owners(&mut self) {
        self.evidence_uses.enable();
    }

    pub(crate) fn add_same_type_constraint(
        &mut self,
        current: Type,
        expected: Type,
        span: Location,
    ) {
        if current != expected {
            self.ty_constraints.push(TypeConstraint::SameType {
                current,
                current_span: span,
                expected,
                expected_span: span,
            });
        }
    }

    /// A reference to a function of the group takes the group's instance of its types, and is
    /// recorded with the type `fn_ty` that the function has there. Returns whether `function`
    /// is of the group: its reference then records no instantiation here, as the group's contract
    /// is settled later; elaboration gives it the instantiation and what the function needs.
    fn share_group_type_instance(
        &mut self,
        function: FunctionId,
        ty_quantifiers: &[TypeVar],
        subst: &InstSubst,
        fn_ty: &FnType,
        span: Location,
    ) -> bool {
        let Some(instance) = self.group_type_instances.get(&function) else {
            return false;
        };
        self.group_references.push(GroupReference {
            function,
            fn_ty: fn_ty.clone(),
            span,
        });
        for (var, expected) in ty_quantifiers.iter().zip(instance.clone()) {
            self.ty_constraints.push(TypeConstraint::SameType {
                current: subst.0[var],
                current_span: span,
                expected,
                expected_span: span,
            });
        }
        true
    }

    /// A use of a subscript of the group as a value, of type `subscript_ty` there, is a
    /// reference to each of its members: what takes the value can call either.
    fn record_group_subscript_reference(
        &mut self,
        subscript: SubscriptId,
        subscript_ty: &SubscriptType,
        span: Location,
    ) {
        let Some(members) = self.group_subscripts.get(&subscript) else {
            return;
        };
        let member_tys = [
            (SubscriptMemberKind::Ref, &subscript_ty.ref_member),
            (SubscriptMemberKind::Mut, &subscript_ty.mut_member),
        ];
        let member_tys = member_tys
            .into_iter()
            .filter_map(|(kind, member_ty)| Some((kind, member_ty.as_ref()?)));
        for (function, (kind, member_ty)) in members.iter().zip(member_tys) {
            self.group_references.push(GroupReference {
                function: *function,
                fn_ty: FnType::new(
                    subscript_ty.member_args(kind),
                    subscript_ty.ret,
                    member_ty.effects.clone(),
                ),
                span,
            });
        }
    }

    /// A call of the member `function` of a subscript of the group, through the type of the
    /// subscript, is a reference to that member, of type `fn_ty` there.
    fn record_group_member_reference(
        &mut self,
        subscript: SubscriptId,
        function: FunctionId,
        fn_ty: &FnType,
        span: Location,
    ) {
        if self.group_subscripts.contains_key(&subscript) {
            self.group_references.push(GroupReference {
                function,
                fn_ty: fn_ty.clone(),
                span,
            });
        }
    }

    pub(crate) fn add_given_constraint(&mut self, constraint: PubTypeConstraint) -> GivenId {
        self.evidence_uses.enable();
        let id = GivenId(self.given_constraints.len());
        self.given_constraints.push(constraint);
        id
    }

    /// Give the implementation being inferred to its methods, see [`Self::own_impls`].
    pub(crate) fn add_own_impl_given(&mut self, constraint: PubTypeConstraint) -> GivenId {
        let id = self.add_given_constraint(constraint);
        self.own_impls.push(id);
        id
    }

    /// Adds the requirements that `contract`, written requirements, imply but give no evidence
    /// for: see [`TypeInference::derived_constraints`].
    pub(crate) fn add_derived_constraints(
        &mut self,
        contract: &[PubTypeConstraint],
        derived: impl IntoIterator<Item = PubTypeConstraint>,
    ) {
        self.contract_constraints.extend(contract.iter().cloned());
        self.derived_constraints.extend(derived);
    }

    /// Record the requirements of the contract of one declaration that are published, see
    /// [`Self::published_contract`].
    pub(crate) fn add_published_contract(
        &mut self,
        requirements: impl IntoIterator<Item = PubTypeConstraint>,
    ) {
        self.published_contract
            .push((None, requirements.into_iter().collect()));
    }

    pub(crate) fn published_contract_scope_start(&self) -> usize {
        self.published_contract.len()
    }

    /// The contracts published since `start` are of the function `owner`, as the requirements
    /// declared with them are, see [`Self::own_constraints_since`].
    pub(crate) fn own_published_contracts_since(&mut self, start: usize, owner: LocalFunctionId) {
        for (function, _) in &mut self.published_contract[start..] {
            *function = Some(owner);
        }
    }

    pub(crate) fn constraint_scope_start(&self) -> usize {
        self.ty_constraints.len()
    }

    pub(crate) fn own_constraints_since(&mut self, start: usize, owner: LocalFunctionId) {
        for constraint in &mut self.ty_constraints[start..] {
            // The two requirements of an access whose mode is not known are one use, which
            // either of them tells.
            let constraint = match constraint {
                TypeConstraint::ByMode { by_value, .. } => &mut **by_value,
                constraint => constraint,
            };
            if let TypeConstraint::Pub(constraint) = constraint {
                if constraint.origin().index().is_none() {
                    constraint.set_origin(self.evidence_uses.fresh_origin());
                }
                self.evidence_uses.register(constraint.origin(), owner);
            }
        }
    }

    /// Adds `pub_constraint` as a new obligation, and returns its identity.
    pub fn add_pub_constraint(
        &mut self,
        mut pub_constraint: PubTypeConstraint,
    ) -> ConstraintOrigin {
        // A scheme obligation becomes a new inference obligation at each use.
        let origin = self.evidence_uses.fresh_origin();
        pub_constraint.set_origin(origin);
        self.ty_constraints
            .push(TypeConstraint::Pub(pub_constraint));
        origin
    }

    pub(crate) fn add_variant_payload_value_constraint(
        &mut self,
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        payload_span: Location,
    ) {
        if payload_ty == Type::unit() {
            return;
        }
        self.add_pub_constraint(PubTypeConstraint::new_variant_payload_layout(
            variant_ty,
            tag,
            payload_ty,
            payload_span,
        ));
    }

    /// Add what building the case `tag` of `variant_ty` requires: the layout of its payload, and
    /// where the payload is stored, which a construction has no stored tag to read.
    fn add_variant_construction_constraints(
        &mut self,
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        payload_span: Location,
    ) {
        if payload_ty == Type::unit() {
            return;
        }
        self.add_variant_payload_value_constraint(variant_ty, tag, payload_ty, payload_span);
        self.add_pub_constraint(PubTypeConstraint::new_variant_payload_storage(
            variant_ty,
            tag,
            payload_ty,
            payload_span,
        ));
    }

    pub fn add_ty_coverage_constraint(
        &mut self,
        span: Location,
        ty: Type,
        values: Vec<LiteralValue>,
    ) {
        self.ty_coverage_constraints.push((span, ty, values));
    }

    fn instantiate_type_def(
        &mut self,
        type_def_lookup: TypeDefLookupResult,
        use_site: Location,
        module_env: &ModuleEnv<'_>,
    ) -> (Type, Type, Option<Ustr>) {
        let (named, tag) = match type_def_lookup {
            TypeDefLookupResult::Struct(id) => (id, None),
            TypeDefLookupResult::Enum(id, tag) => (id, Some(tag)),
            TypeDefLookupResult::VariantAlias(alias, tag) => {
                // Instantiate the whole alias once so every occurrence of a parameter,
                // including those in other alternatives, shares the payload's unknowns.
                let ty = alias.ty.map(&mut AnnotationTypeMapper::new(self, None));
                let payload = ty.variant_payload(tag).expect("resolved alias variant");
                return (payload, ty, Some(tag));
            }
        };
        let type_def_data = module_env.type_def(named.def);
        let (payload_ty, _inst_data, subst) = type_def_data
            .payload_scheme(tag)
            .instantiate_with_fresh_vars(self, use_site, None, *module_env);
        let params: Vec<_> = type_def_data
            .shape
            .ty_quantifiers
            .iter()
            .map(|quantifier| quantifier.instantiate(&subst.0))
            .collect();
        let effect_params: Vec<_> = type_def_data
            .generic_effect_params
            .iter()
            .enumerate()
            .map(|(index, _)| EffType::single_variable(EffectVar::new(index as u32)))
            .map(|effect| effect.instantiate(&subst.1))
            .collect();
        let named_ty = Type::named_with_effects(named.def, params, effect_params);
        if let Some(alias) = named.alias {
            // Keep the declaration's payload and obligations, specializing its
            // parameters to the arguments of this fresh use of the alias.
            let ty = alias.ty.map(&mut AnnotationTypeMapper::new(self, None));
            self.add_same_type_constraint(named_ty, ty, use_site);
            return (payload_ty, ty, tag);
        }
        (payload_ty, named_ty, tag)
    }

    fn infer_abstract(
        &mut self,
        env: &mut TypingEnv,
        args: &[(Ustr, Location)],
        body: DExprId,
        expected_fn_ty: Option<FnType>,
        span: Location,
    ) -> Result<(NodeId, Type, MutType, EffType), InternalCompilationError> {
        use hir::{Node as N, NodeKind as K};

        // 1. Collect free variables in the body.
        let mut free_vars = FxHashSet::default();
        let mut bound_vars = vec![FxHashSet::default()];
        for (arg, _) in args {
            bound_vars[0].insert(*arg);
        }
        collect_free_variables(body, env.ast_arena, &mut bound_vars, &mut free_vars);

        // 2. Identify captures from the current environment.
        let mut capture_node_ids = Vec::new();
        let mut capture_tys = Vec::new();
        let mut capture_args = Vec::new(); // inner Ids

        // Sort for deterministic order.
        let mut sorted_free_vars: Vec<_> = free_vars.into_iter().collect();
        sorted_free_vars.sort();

        let mut fn_all_locals = IdVec::new();
        // The call lends the environment, so the body names a capture of a mutable variable through
        // a copy of its own, initialized from the environment slot on entry: each call starts from
        // the captured value. The copy is mutable only where the body mutates it, which only a
        // mutable variable allows; otherwise it aliases the slot.
        let mut copied_captures = Vec::new();
        for var_name in sorted_free_vars {
            let found = env.get_variable_id(&var_name);
            if let Some(outer_id) = found {
                // It is a local variable in the current environment, capture it.
                let local = &env.all_locals[outer_id];
                let capture_id = env.ir_arena.alloc(N::new(
                    K::LoadLocal(hir::LoadLocal { id: outer_id }),
                    local.ty,
                    no_effects(),
                    span,
                ));
                capture_node_ids.push(capture_id);
                capture_tys.push(local.ty);
                let mut inner_local = local.clone();
                inner_local.scope = span; // the local's scope is the whole lambda
                if inner_local.mut_ty != MutType::constant() {
                    let mut copy = inner_local.clone();
                    copy.mut_ty = self.fresh_mut_var_ty();
                    self.add_mut_be_at_least_constraint(local.mut_ty, span, copy.mut_ty, span);
                    copied_captures.push((capture_args.len(), copy));
                    inner_local.mut_ty = MutType::constant();
                }
                inner_local.set_non_owning_storage();
                let inner_id = LocalDecl::push_with_next_slot(&mut fn_all_locals, inner_local);
                capture_args.push(inner_id);
            }
        }

        // 3. Determine explicit arguments types and return type.
        // Local ids are inner to the lambda.
        let (explicit_locals, ret_ty) = if let Some(fn_ty) = &expected_fn_ty {
            let explicit_locals = args
                .iter()
                .zip(&fn_ty.args)
                .map(|(name, arg_ty)| {
                    let local = LocalDecl::new(*name, arg_ty.mut_ty, arg_ty.ty, None, span);
                    LocalDecl::push_with_next_slot(&mut fn_all_locals, local)
                })
                .collect::<Vec<_>>();
            (explicit_locals, fn_ty.ret)
        } else {
            let explicit_locals = args
                .iter()
                .map(|name| {
                    let local = LocalDecl::new(
                        *name,
                        self.fresh_mut_var_ty(),
                        self.fresh_type_var_ty(),
                        None,
                        span,
                    );
                    LocalDecl::push_with_next_slot(&mut fn_all_locals, local)
                })
                .collect::<Vec<_>>();
            (explicit_locals, self.fresh_type_var_ty())
        };

        let args_ty: Vec<FnArgType> = explicit_locals
            .iter()
            .map(|id| fn_all_locals[*id].as_fn_arg_type())
            .collect();

        // 4. Build environment for typing the function's body. The body names a copied capture's
        // copy, which follows the runtime arguments.
        let runtime_arg_count = capture_args.len() + explicit_locals.len();
        let copies: Vec<_> = copied_captures
            .into_iter()
            .map(|(index, copy)| {
                let slot = capture_args[index];
                let copy = LocalDecl::push_with_next_slot(&mut fn_all_locals, copy);
                (index, slot, copy)
            })
            .collect();
        let mut body_captures = capture_args.clone();
        for &(index, _, copy) in &copies {
            body_captures[index] = copy;
        }
        let fn_cur_locals = body_captures.into_iter().chain(explicit_locals).collect();
        let mut fn_arena = NodeArena::default();
        // A copy's storage is decided once its mutability is known, so the body's uses of it, such
        // as returning it, must already see it as deferred.
        let copies: Vec<_> = copies
            .into_iter()
            .map(|(_, slot, copy)| {
                let initializer =
                    Self::defer_capture_copy(&mut fn_arena, &mut fn_all_locals, slot, copy, span);
                (initializer, copy)
            })
            .collect();
        let mut inner_env = TypingEnv::new(
            &mut fn_all_locals,
            fn_cur_locals,
            env.new_deps,
            env.module_env,
            Some((ret_ty, env.ast_arena[body].span)),
            CallResultConvention::Value,
            env.annotation_subst,
            vec![],
            env.fuel_checks_enabled,
            env.lambda_functions,
            env.base_local_function_index,
            env.ast_arena,
            &mut fn_arena,
            env.warnings,
        );
        let outer_scope = LocalScope {
            locals: env.all_locals,
            visible: &env.cur_locals,
            parent: env.outer_scope,
        };
        inner_env.outer_scope = Some(&outer_scope);
        inner_env.source_functions = env.source_functions;
        inner_env.compilation_capabilities = env.compilation_capabilities;
        inner_env.subscript_member = env.subscript_member;
        inner_env.function_id = env.function_id;

        // 5. Infer the body's type.
        let mut code_id = self.check_expr(
            &mut inner_env,
            body,
            ret_ty,
            MutType::constant(),
            env.ast_arena[body].span,
        )?;
        if inner_env.ir_arena[code_id].ty != Type::never() {
            code_id =
                self.materialize_owned_value(&mut inner_env, code_id, env.ast_arena[body].span);
        }
        if !copies.is_empty() {
            code_id = self.copy_captures(&mut inner_env, &copies, code_id, span);
        }
        report_needless_returns_in_tail(inner_env.ast_arena, body, inner_env.warnings);

        let code = &inner_env.ir_arena[code_id];
        let effects = code.effects.clone();
        let held_values = mem::take(&mut inner_env.held_values);
        drop(inner_env);

        // 6. Store and return the function's type.
        let fn_ty = FnType::new(args_ty, ret_ty, effects);
        let fn_ty_wrapper = Type::function_type(fn_ty.clone());
        let arg_names: Vec<_> = args.iter().map(|(name, _)| *name).collect();
        let ty_scheme = TypeScheme::new_just_type(fn_ty);
        let body_span = env.ast_arena[body].span;
        let spans = ModuleFunctionSpans {
            name: Location::new_synthesized(),
            args: args.iter().map(|(_, span)| (*span, None)).collect(),
            args_span: Location::new(span.start(), body_span.start(), span.source_id()),
            ret_ty: None,
            where_clause: None,
            enclosing: env.function_id,
            span,
        };
        let function = PendingModuleFunction::from_body(
            CallableDefinition::new(ty_scheme, arg_names, None),
            PendingFunctionBody::new(fn_arena, code_id).with_held_values(held_values),
            runtime_arg_count,
            Some(spans),
            fn_all_locals,
        );
        let function_id = env.collect_lambda_module_function(function);
        let fn_node_id = env.ir_arena.alloc(N::new(
            K::GetFunction(b(hir::GetFunction {
                function: FunctionId::new(env.current_module_id(), function_id),
                function_path: ast::Path::single(ustr("<lambda>"), span),
                function_span: span,
                inst_data: hir::FnInstData::none(),
            })),
            fn_ty_wrapper,
            no_effects(),
            span,
        ));

        let capture_node_ids = self.materialize_owned_values(env, capture_node_ids, span);
        let node_id = if capture_node_ids.is_empty() {
            fn_node_id
        } else {
            let capture_env_ty = Type::tuple(capture_tys);
            let value_trait_id = value_trait_id(env);
            self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                value_trait_id,
                vec![capture_env_ty],
                vec![],
                vec![],
                span,
            ));
            let captures_value_dictionary = env.ir_arena.alloc(N::new(
                K::GetTraitDictionary(b(hir::GetTraitDictionary {
                    trait_id: value_trait_id,
                    input_tys: vec![capture_env_ty],
                    output_tys: vec![],
                    output_effs: vec![],
                })),
                env.module_env
                    .trait_def(value_trait_id)
                    .get_dictionary_type_for_tys(&[capture_env_ty], &[], &[]),
                no_effects(),
                span,
            ));
            let node = K::BuildClosure(b(hir::BuildClosure {
                function: fn_node_id,
                dictionary_captures: Vec::new(),
                captures: capture_node_ids,
                captures_value_dictionary: Some(captures_value_dictionary),
            }));
            env.ir_arena
                .alloc(N::new(node, fn_ty_wrapper, no_effects(), span))
        };

        Ok((node_id, fn_ty_wrapper, MutType::constant(), no_effects()))
    }

    /// Gives the capture copy `copy` deferred storage initialized from the environment slot `slot`:
    /// a clone if the body mutates the copy, an alias of the slot otherwise. Returns the initializer.
    fn defer_capture_copy(
        arena: &mut NodeArena,
        locals: &mut LocalDecls,
        slot: LocalDeclId,
        copy: LocalDeclId,
        span: Location,
    ) -> NodeId {
        let initializer = arena.alloc(hir::Node::new(
            NodeKind::LoadLocal(hir::LoadLocal { id: slot }),
            locals[slot].ty,
            no_effects(),
            span,
        ));
        let copy = &mut locals[copy];
        let binding_mut_ty = copy.mut_ty;
        copy.set_deferred_storage(DeferredLocalStorage {
            initializer,
            initializer_mut_ty: MutType::constant(),
            binding_mut_ty,
        });
        initializer
    }

    /// Wraps a lambda `body` in a block that first initializes each capture copy `(initializer,
    /// copy)` (see `defer_capture_copy`), and drops the copies that own storage on exit.
    fn copy_captures(
        &mut self,
        env: &mut TypingEnv,
        copies: &[(NodeId, LocalDeclId)],
        body: NodeId,
        span: Location,
    ) -> NodeId {
        use hir::{Node as N, NodeKind as K};
        let mut statements = Vec::with_capacity(copies.len() + 1);
        for &(value, id) in copies {
            statements.push(env.ir_arena.alloc(N::new(
                K::StoreLocal(StoreLocal { value, id }),
                Type::unit(),
                no_effects(),
                span,
            )));
        }
        statements.push(body);
        let body = &env.ir_arena[body];
        let (ty, effects) = (body.ty, body.effects.clone());
        env.ir_arena.alloc(N::new(
            K::Block(b(hir::Block::new(
                b(SVec2::from_vec(statements)),
                copies.iter().map(|&(_, copy)| copy).collect(),
            ))),
            ty,
            effects,
            span,
        ))
    }

    /// Lower one source literal to HIR. Most literal representations already
    /// have their source type and become immediates directly. A string literal
    /// instead materializes an owned `string` from a `StaticStr` immediate.
    ///
    /// A literal that already asks for `StaticStr` keeps the immediate: it is destined for a
    /// consumer that takes the constant data itself, such as the f-string desugaring's
    /// `string_push_static_str`. The parser never produces one — it types string literals `string`
    /// — so this reaches only compiler-generated literals.
    fn infer_literal_expr(
        &mut self,
        env: &mut TypingEnv,
        value: LiteralValue,
        source_ty: Type,
        span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        use hir::Node as N;

        if value.as_primitive_ty::<StaticStr>().is_none() || source_ty == static_str_type() {
            let node = env.ir_arena.alloc(N::new(
                hir::hir_syn::immediate(value),
                source_ty,
                no_effects(),
                span,
            ));
            return Ok((node, MutType::constant()));
        }

        debug_assert_eq!(source_ty, string_type());
        let representation = env.ir_arena.alloc(N::new(
            hir::hir_syn::immediate(value),
            static_str_type(),
            no_effects(),
            span,
        ));
        let (function_path, definition, function, runtime_arg_passing) = {
            let (path, (definition, function, _module, runtime_arg_passing)) =
                env.get_std_function(ustr(STRING_FROM_STATIC_FUNCTION_NAME), span)?;
            (path, definition.clone(), function, runtime_arg_passing)
        };
        let (inst_fn_ty, inst_data, _subst) =
            definition
                .ty_scheme
                .instantiate_with_fresh_vars(self, span, None, env.module_env);
        debug_assert_eq!(inst_fn_ty.args.len(), 1);
        debug_assert_eq!(inst_fn_ty.args[0].ty, static_str_type());
        debug_assert_eq!(inst_fn_ty.ret, string_type());
        let visible_arg_passing =
            visible_arg_passing_from_runtime(runtime_arg_passing.as_deref(), &inst_data, 1)
                .map(<[_]>::to_vec);
        let call = self.build_static_call_from_checked_args(
            env,
            StaticCallFromCheckedArgs {
                callee: CheckedStaticCallee::Function {
                    function,
                    function_path: Some(function_path),
                    function_span: span,
                    argument_names: definition.arg_names.clone(),
                    argument_name_hint_policy: UnnamedArg::All,
                },
                abi_arg_tys: definition.ty_scheme.ty.args.clone(),
                inst_fn_ty,
                result_convention: definition.result_convention,
                inst_data,
                args_node_ids: vec![representation],
                visible_arg_passing,
                result_mut_ty: MutType::constant(),
            },
            span,
        );
        debug_assert_eq!(call.ty, source_ty);
        let node = env
            .ir_arena
            .alloc(N::new(call.node, call.ty, call.effects, span));
        Ok((node, call.mut_ty))
    }

    pub fn infer_expr(
        &mut self,
        env: &mut TypingEnv,
        expr_id: DExprId,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        self.infer_expr_for_use(env, expr_id, IdentifierUse::Value)
    }

    fn infer_expr_for_use(
        &mut self,
        env: &mut TypingEnv,
        expr_id: DExprId,
        usage: IdentifierUse,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        use ExprKind::*;
        use hir::{Node as N, NodeKind as K};
        let expr = &env.ast_arena[expr_id];
        let expr_span = expr.span;
        if let ExprKind::Literal(value, ty) = &expr.kind {
            return self.infer_literal_expr(env, value.clone(), *ty, expr_span);
        }
        let sp = |id: DExprId| env.ast_arena[id].span;
        if Self::is_access_chain_expr(&expr.kind) {
            let plan = self.access_chain_plan_for_expr(env, expr_id);
            return self.infer_access_chain_read(env, plan.chain, expr_span);
        }
        let (node, ty, mut_ty, effects) = match &expr.kind {
            Literal(_, _) => unreachable!("literal expressions return before general inference"),
            FormattedString(_s) => {
                unreachable!("this cannot happen as payload is never")
            }
            Identifier(path) => {
                // Retrieve the index and the type of the variable from the environment, if it exists
                if let [(name, _)] = &path.segments[..]
                    && let Some(id) = env.get_variable_id(name)
                {
                    let local = &env.all_locals[id];
                    let node = K::LoadLocal(hir::LoadLocal { id });
                    (node, local.ty, local.mut_ty, no_effects())
                }
                // Retrieve the function from the environment, if it exists
                else if let Some((definition, function, _module_id, _runtime_arg_passing)) = env
                    .get_function(path)?
                    .map(|(definition, function, module_id, runtime_arg_passing)| {
                        (definition.clone(), function, module_id, runtime_arg_passing)
                    })
                {
                    let (fn_ty, mut inst_data, subst) = definition
                        .ty_scheme
                        .instantiate_with_fresh_vars(self, expr_span, None, env.module_env);
                    if self.share_group_type_instance(
                        function,
                        &definition.ty_scheme.ty_quantifiers,
                        &subst,
                        &fn_ty,
                        expr_span,
                    ) {
                        inst_data = hir::FnInstData::none();
                    }
                    let node = K::GetFunction(b(hir::GetFunction {
                        function,
                        function_path: path.clone(),
                        function_span: expr_span,
                        inst_data,
                    }));
                    (
                        node,
                        Type::function_type(fn_ty),
                        MutType::constant(),
                        no_effects(),
                    )
                }
                // Retrieve the subscript from the environment, if it exists.
                else if let Some((subscript, subscript_id, _module_id)) = env
                    .get_subscript(path)?
                    .map(|(subscript, subscript_id, module_id)| {
                        (subscript.clone(), subscript_id, module_id)
                    })
                {
                    Self::ensure_named_subscript_access_allowed(
                        env,
                        path.segments.last().expect("non-empty subscript path").0,
                        expr_span,
                    )?;
                    let (node, ty) = self.get_subscript_node(
                        env,
                        &subscript,
                        subscript_id,
                        path.clone(),
                        expr_span,
                    );
                    (node, ty, MutType::constant(), no_effects())
                }
                // Retrieve the trait method from the environment, if it exists
                else if let Some((_module_name, trait_descr)) =
                    env.module_env.get_trait_method(path)?
                {
                    let (trait_id, method_index, definition) = trait_descr;
                    let trait_def = env.module_env.trait_def(trait_id);
                    if is_compiler_callable_only_method(trait_id, trait_def, method_index) {
                        return Err(compiler_only_trait_method_use_error(
                            trait_id,
                            trait_def,
                            method_index,
                            expr_span,
                        ));
                    }
                    let trait_ty_var_count = trait_def.type_var_count();
                    let trait_input_type_count = trait_def.input_type_count();
                    let trait_eff_var_count = trait_def.output_effect_count();
                    let trait_constraints = trait_def.constraints.clone();
                    let (inst_fn_ty, inst_data, subst) =
                        definition.ty_scheme.instantiate_with_fresh_vars(
                            self,
                            expr_span,
                            Some((trait_ty_var_count, trait_eff_var_count)),
                            env.module_env,
                        );
                    assert!(
                        inst_data.dicts_req.is_empty(),
                        "Instantiation data for trait method is not supported yet."
                    );
                    let mut mapper = BitmapInstantiationMapper::new(&subst);
                    trait_constraints.iter().for_each(|constraint| {
                        let mut constraint = constraint.map(&mut mapper);
                        constraint.instantiate_location(expr_span);
                        self.add_pub_constraint(constraint);
                    });
                    let output_effs = (0..trait_eff_var_count)
                        .map(|i| subst.1.get(&EffectVar::new(i)).cloned().unwrap())
                        .collect::<Vec<_>>();
                    let mut trait_tys = continuous_hashmap_to_vec(subst.0).unwrap();
                    assert_eq!(trait_tys.len(), trait_ty_var_count as usize);
                    let output_tys = trait_tys.split_off(trait_input_type_count as usize);
                    let input_tys = trait_tys;
                    self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                        trait_id,
                        input_tys.clone(),
                        output_tys.clone(),
                        output_effs.clone(),
                        expr_span,
                    ));
                    let node = K::GetTraitMethod(b(hir::GetTraitMethod {
                        trait_id,
                        method_index,
                        method_path: path.clone(),
                        method_span: expr_span,
                        input_tys,
                        output_tys,
                        output_effs,
                        inst_data,
                    }));
                    (
                        node,
                        Type::function_type(inst_fn_ty),
                        MutType::constant(),
                        no_effects(),
                    )
                }
                // Retrieve a unit constructor, if it exists
                else if let Some(type_def) = env.get_type_def(path)? {
                    // Retrieve the payload type and the tag, if any.
                    let (payload_ty, ty, tag) =
                        self.instantiate_type_def(type_def, expr_span, &env.module_env);
                    if payload_ty != Type::unit() {
                        return Err(internal_compilation_error!(IsNotCorrectProductType {
                            expected: ProductShape::of(payload_ty),
                            supplied: ProductShape::Unit,
                            type_def,
                            what: WhatIsNotAProductType::from_tag(tag),
                            instantiation_span: expr_span,
                        }));
                    }
                    let node = if let Some(tag) = tag {
                        let payload = env.ir_arena.alloc(N::new(
                            K::Immediate(LiteralValue::new_native(())),
                            Type::unit(),
                            no_effects(),
                            expr_span,
                        ));
                        K::Variant(HirVariant::new(tag, payload))
                    } else {
                        Self::unit_struct_constructor(env.ir_arena, expr_span)
                    };
                    (node, ty, MutType::constant(), EffType::empty())
                }
                // Retrieve an inferred trait associated const such as `Real::PI`.
                else if let Some((trait_name, associated_const_name)) =
                    split_inferred_trait_associated_const_path(path)
                    && let Some((_, trait_id)) = env.module_env.trait_id_with_module(&trait_name)?
                {
                    self.infer_trait_associated_const(
                        env,
                        trait_id,
                        associated_const_name,
                        None,
                        expr_span,
                    )?
                }
                // Otherwise, the name is neither a known variable or function, assume it to be a variant constructor
                else {
                    let tag = implicit_variant_tag(env, path, expr_span, usage)?;
                    // Create a fresh type and add a constraint for that type to include this variant.
                    let variant_ty = self.fresh_type_var_ty();
                    let payload_ty = Type::unit();
                    self.ty_constraints.push(TypeConstraint::Pub(
                        PubTypeConstraint::new_type_has_variant(
                            variant_ty, expr_span, tag, payload_ty, expr_span,
                        ),
                    ));
                    let payload = env.ir_arena.alloc(N::new(
                        K::Immediate(LiteralValue::new_native(())),
                        Type::unit(),
                        no_effects(),
                        expr_span,
                    ));
                    let node = K::Variant(HirVariant::new(tag, payload));
                    (node, variant_ty, MutType::constant(), no_effects())
                }
            }
            TraitAssociatedConst(data) => {
                let Some((_, trait_id)) = env.module_env.trait_id_with_module(&data.trait_name)?
                else {
                    return Err(internal_compilation_error!(InvalidVariantConstructor {
                        span: expr_span,
                    }));
                };
                self.infer_trait_associated_const(
                    env,
                    trait_id,
                    data.name,
                    Some(&data.input_tys),
                    expr_span,
                )?
            }
            Let(data) => {
                let name = data.pattern.kind.name;
                let mut_val = data.pattern.kind.mut_val;
                let (node_id, initializer_mut_ty) = self.infer_expr(env, data.expr)?;
                let node_ty = env.ir_arena[node_id].ty;
                let initializer_is_scoped_place_value =
                    Self::node_is_scoped_place_value(env.ir_arena, node_id);
                let initializer_is_borrow = node_is_place_reference(env.ir_arena, node_id)
                    || initializer_is_scoped_place_value;
                let initializer_place_needs_temp = initializer_is_scoped_place_value
                    || place_resolution_may_create_temp(env.ir_arena, node_id);
                let initializer_depends_on_addressor_place =
                    place_evaluation_depends_on_addressor_place(env.ir_arena, node_id);
                let initializer_depends_on_projection_place =
                    place_evaluation_depends_on_projection_place(env.ir_arena, node_id);
                let initializer_is_known_immutable = matches!(
                    initializer_mut_ty,
                    MutType::Resolved(mut_ty) if !mut_ty.is_mutable()
                );
                let initializer_is_known_mutable = matches!(
                    initializer_mut_ty,
                    MutType::Resolved(mut_ty) if mut_ty.is_mutable()
                );
                let initializer_is_known_trivial_copy =
                    self.type_has_concrete_trivial_copy_impl(env, node_ty);
                let defer_storage = node_ty != Type::never()
                    && initializer_is_borrow
                    && !initializer_place_needs_temp
                    && !mut_val.is_mutable()
                    && !initializer_is_known_immutable
                    && !initializer_is_known_mutable
                    && !initializer_depends_on_projection_place
                    && !initializer_is_known_trivial_copy;
                let needs_owned_snapshot = initializer_place_needs_temp
                    || mut_val.is_mutable()
                    || initializer_is_known_mutable
                    || initializer_is_known_trivial_copy
                    || initializer_depends_on_projection_place
                    || initializer_depends_on_addressor_place;
                let needs_clone = needs_owned_snapshot
                    && node_ty != Type::never()
                    && initializer_is_borrow
                    && !initializer_is_known_trivial_copy;
                if needs_clone && !node_ty.is_function() {
                    self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                        value_trait_id(env),
                        vec![node_ty],
                        vec![],
                        vec![],
                        expr_span,
                    ));
                }
                let owns_storage = node_ty != Type::never()
                    && !defer_storage
                    && (needs_clone || !initializer_is_borrow || initializer_is_known_trivial_copy);
                // A mutable local keeps the shape of its initializer, and each callable in it
                // has the least type that fits everything written there.
                let local_ty = if !mut_val.is_mutable() || data.ty_ascription.is_some() {
                    node_ty
                } else {
                    let local_ty = self.open_callables(node_ty);
                    if local_ty != node_ty {
                        self.add_sub_type_constraint(node_ty, sp(data.expr), local_ty, expr_span);
                    }
                    local_ty
                };
                let mut local = LocalDecl::new(
                    name,
                    MutType::resolved(mut_val),
                    local_ty,
                    data.ty_ascription,
                    expr_span,
                );
                if owns_storage {
                    local.set_owned_storage(self.unresolved_or_skipped_drop_for_value(
                        env,
                        node_id,
                        node_ty,
                        mut_val.is_mutable(),
                        expr_span,
                    ));
                }
                if defer_storage {
                    local.set_deferred_storage(DeferredLocalStorage {
                        initializer: node_id,
                        initializer_mut_ty,
                        binding_mut_ty: MutType::resolved(mut_val),
                    });
                }
                if needs_clone && !initializer_place_needs_temp {
                    local.clone = Some(PendingLocalClone::Unknown);
                }
                let store_clones_stable_place = needs_clone && !initializer_place_needs_temp;
                let value_id = if node_ty != Type::never()
                    && initializer_is_borrow
                    && needs_owned_snapshot
                    && !store_clones_stable_place
                {
                    self.materialize_owned_value(env, node_id, expr_span)
                } else {
                    node_id
                };
                let node_effects = env.ir_arena[value_id].effects.clone();
                let id = env.push_local(local);
                let node = K::StoreLocal(StoreLocal {
                    value: value_id,
                    id,
                });
                let ty = if node_ty == Type::never() {
                    Type::never()
                } else {
                    Type::unit()
                };
                (node, ty, MutType::constant(), node_effects)
            }
            PatternConstraint(data) => {
                let (node_id, mut_type) = self.infer_expr(env, data.expr)?;
                // Destructuring never starts if evaluating its operand diverges.
                if env.ir_arena[node_id].ty == Type::never() {
                    return Ok((node_id, mut_type));
                }
                match &data.constraint {
                    PatternConstraintKind::ExactTuple(element_count) => {
                        let expected_ty = if *element_count == 0 {
                            Type::unit()
                        } else {
                            Type::tuple(self.fresh_type_var_tys(*element_count))
                        };
                        self.add_same_type_with_sub_effects_constraint(
                            env.ir_arena[node_id].ty,
                            sp(data.expr),
                            expected_ty,
                            data.span,
                        );
                    }
                    PatternConstraintKind::NamedType(type_def) => {
                        let (_payload_ty, named_ty, _tag) = self.instantiate_type_def(
                            TypeDefLookupResult::Struct(*type_def),
                            data.span,
                            &env.module_env,
                        );
                        self.add_same_type_with_sub_effects_constraint(
                            env.ir_arena[node_id].ty,
                            sp(data.expr),
                            named_ty,
                            data.span,
                        );
                    }
                }
                return Ok((node_id, mut_type));
            }
            Return(expr) => {
                let (outer_ty, outer_span) = match env.expected_return_ty {
                    Some(ret_ty) => ret_ty,
                    None => {
                        return Err(internal_compilation_error!(ReturnOutsideFunction {
                            span: expr_span,
                        }));
                    }
                };
                let node_id = if env.return_requires_place() {
                    self.infer_expr_as_place_return(env, *expr)?
                } else {
                    self.infer_expr_drop_mut(env, *expr)?
                };
                let ty = env.ir_arena[node_id].ty;
                if env.return_requires_place() {
                    if ty != Type::never() {
                        let mutable = env
                            .subscript_member
                            .is_some_and(|member| member.requires_mutable_place);
                        self.add_given_place_constraint(
                            ty,
                            sp(*expr),
                            outer_ty,
                            outer_span,
                            mutable,
                        );
                    }
                } else {
                    self.add_sub_type_constraint(ty, sp(*expr), outer_ty, outer_span);
                }
                let effects = env.ir_arena[node_id].effects.clone();
                let return_value = if env.return_requires_place() {
                    // Whether a field is a place is only known once it is resolved: elaboration
                    // checks it again.
                    if ty != Type::never() && !node_may_be_place_reference(env.ir_arena, node_id) {
                        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                            subject: env.subscript_member.map_or(
                                SubscriptDefinitionSubject::AddressorFunction(env.function_name),
                                |subscript_member| {
                                    SubscriptDefinitionSubject::SubscriptMember(
                                        subscript_member.name,
                                    )
                                },
                            ),
                            kind: InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
                            span: sp(*expr),
                        }));
                    }
                    node_id
                } else {
                    // Return cleanup is represented by the lexical `Block.cleanup` scopes that the
                    // transfer exits. Function-entry locals are non-owning views governed by their
                    // `ArgConvention`, so they are not wrapped in an extra cleanup scope here.
                    self.require_drop_of_value_leaving(env, node_id, 0, expr_span);
                    self.prepare_value_for_exit(env, node_id, 0, expr_span)
                };
                let node = K::Return(return_value);
                (node, Type::never(), MutType::constant(), effects)
            }
            Yield(expr) => {
                if !env.loop_frames.is_empty() {
                    return Err(internal_compilation_error!(UnsupportedSubscriptFeature {
                        kind: UnsupportedSubscriptFeatureKind::YieldInsideLoop,
                        span: expr_span,
                    }));
                }
                let Some(yield_context) = &env.yield_context else {
                    return Err(internal_compilation_error!(InvalidYield {
                        kind: InvalidYieldKind::OutsideSubscriptMember,
                        span: expr_span,
                    }));
                };
                let expected_ty = yield_context.expected_ty;
                let expected_span = yield_context.expected_span;
                let requires_mutable_place = yield_context.requires_mutable_place;
                // Yielded as a place, not read, as an addressor's return.
                let (node_id, mut_ty) =
                    self.infer_expr_as_place(env, *expr, requires_mutable_place)?;
                let ty = env.ir_arena[node_id].ty;
                let operand_span = env.ir_arena[node_id].span;
                // Whether a field is a place is only known once it is resolved: elaboration
                // checks it again.
                if ty != Type::never() && !node_may_be_place_reference(env.ir_arena, node_id) {
                    return Err(internal_compilation_error!(InvalidYield {
                        kind: InvalidYieldKind::NotAPlace,
                        span: operand_span,
                    }));
                }
                if ty != Type::never() {
                    self.add_given_place_constraint(
                        ty,
                        operand_span,
                        expected_ty,
                        expected_span,
                        requires_mutable_place,
                    );
                }
                if requires_mutable_place {
                    self.add_mut_be_at_least_constraint(
                        mut_ty,
                        operand_span,
                        MutType::mutable(),
                        expr_span,
                    );
                }
                let effects = env.ir_arena[node_id].effects.clone();
                let node = env.ir_arena.alloc(hir::Node::new(
                    K::Yield(node_id),
                    Type::never(),
                    effects.clone(),
                    expr_span,
                ));
                env.yield_context
                    .as_mut()
                    .expect("yield context disappeared")
                    .yielded_nodes
                    .push(node);
                return Ok((node, MutType::constant()));
            }
            Abstract(data) => {
                let (node_id, _ty, mut_ty, _effects) =
                    self.infer_abstract(env, &data.args, data.body, None, expr_span)?;
                return Ok((node_id, mut_ty));
            }
            Apply(data) => {
                // A compiler builtin is recognized before anything else, because it is not a
                // function and must never reach function resolution: see `Builtin`.
                if let Identifier(path) = &env.ast_arena[data.func].kind
                    && let Some(builtin) = builtin_for_path(path)
                {
                    let path_span = sp(data.func);
                    let args: Vec<DExprId> = data.args.to_vec();
                    return self.infer_builtin(env, builtin, path_span, &args, expr_span);
                }
                // Do we have a global function or variant?
                if let Identifier(path) = &env.ast_arena[data.func].kind {
                    let is_variable = match &path.segments[..] {
                        [(name, _)] => env.has_variable_name(*name),
                        _ => false,
                    };
                    if !is_variable {
                        let (node, ty, mut_ty, effects) = self.infer_static_apply(
                            env,
                            path,
                            sp(data.func),
                            &data.args,
                            expr_span,
                            data.unnamed_arg,
                        )?;
                        let node_id = env.ir_arena.alloc(N::new(node, ty, effects, expr_span));
                        return Ok((node_id, mut_ty));
                    }
                }
                self.infer_value_apply(env, data.func, &data.args, expr_span)?
            }
            NamedSubscript(_) => {
                unreachable!("named subscript reads are handled by access-chain interception")
            }
            Block(exprs) => {
                assert!(!exprs.is_empty());
                let env_size = env.cur_locals.len();
                let local_decl_count = env.all_locals.len();
                let (mut nodes, types, effects, diverges) =
                    self.infer_exprs_drop_mut_until_never(env, exprs)?;
                // Statements before the block result are discarded and must run their drop glue.
                // This holds even when the block diverges: a `return` (or other never-typed tail)
                // abandons the preceding temporaries, whose `Value::drop` would otherwise be
                // skipped on the early-exit path (the diverging node is the last one and is left
                // untouched). Only the block *result* handling below is gated on `!diverges`.
                let last_index = nodes.len().saturating_sub(1);
                for (node, &expr) in nodes.iter_mut().take(last_index).zip(exprs.iter()) {
                    let contains_yield = env.yield_context.as_ref().is_some_and(|ctx| {
                        node_contains_any_yield(env.ir_arena, *node, &ctx.yielded_nodes)
                    });
                    if contains_yield {
                        continue;
                    };
                    *node = self.discard_statement(env, expr, *node, expr_span);
                }
                if !diverges {
                    let _taken_local = nodes.last_mut().and_then(|last| {
                        let (taken_node, taken_local) =
                            self.take_local_value_result(env, *last, local_decl_count, expr_span);
                        if taken_local.is_some() {
                            *last = taken_node;
                        } else {
                            *last = self.materialize_owned_value(env, *last, expr_span);
                        }
                        taken_local
                    });
                }
                // Adjust the lexical scope of the variables declared in the block to end at the end of the block.
                Self::extend_local_scopes_to_span_end(env, env_size, expr_span);
                let ty = types.last().copied().unwrap_or(Type::unit());
                let node = self.close_block_scope(env, env_size, nodes);
                (node, ty, MutType::constant(), effects)
            }
            Assign(data) => {
                if let Some(pp_data) = env.ast_arena[data.place].kind.as_property_path() {
                    let fn_path = property_to_fn_path(
                        &pp_data.path,
                        &pp_data.name,
                        PropertyAccess::Set,
                        expr_span,
                        env,
                    )?;
                    let (node, ty, mut_ty, effects) = self.infer_static_apply(
                        env,
                        &fn_path,
                        sp(data.place),
                        &[data.value],
                        expr_span,
                        UnnamedArg::All,
                    )?;
                    let node_id = env.ir_arena.alloc(N::new(node, ty, effects, expr_span));
                    return Ok((node_id, mut_ty));
                }
                return self.infer_assignment(
                    env,
                    data.place,
                    data.value,
                    data.sign_span,
                    expr_span,
                );
            }
            AssignOp(data) => {
                return self.infer_prepared_assignment(
                    env,
                    data.place,
                    data.value,
                    Some(&data.op_path),
                    data.sign_span,
                    expr_span,
                );
            }
            Tuple(exprs) => {
                let (nodes, types, effects, diverges) =
                    self.infer_exprs_drop_mut_until_never(env, exprs)?;
                if diverges {
                    self.diverging_prefix_result(env, nodes, effects)
                } else {
                    let nodes = self.materialize_owned_values(env, nodes, expr_span);
                    let ty = Type::tuple(types);
                    let node = K::Tuple(b(SVec2::from_vec(nodes)));
                    (node, ty, MutType::constant(), effects)
                }
            }
            Project(data) => {
                // Generates the following constraints:
                // Project(tuple_expr: T, index) -> V
                //     where T: Coercible<Target = U>, TupleHasField(U, V, index)
                let (tuple_node_id, tuple_mut) = self.infer_expr(env, data.expr)?;
                let effects = env.ir_arena[tuple_node_id].effects.clone();
                // Note: tuple_node.ty is T
                let tuple_node_ty = env.ir_arena[tuple_node_id].ty;
                if tuple_node_ty == Type::never() {
                    self.diverging_prefix_result(env, [tuple_node_id], effects)
                } else {
                    let tuple_ty = self.fresh_type_var_ty(); // U
                    let (index, index_span) = data.index;
                    self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                        repr_trait_id(env),
                        vec![tuple_node_ty],
                        vec![tuple_ty],
                        vec![],
                        index_span,
                    ));
                    let element_ty = self.fresh_type_var_ty(); // V
                    self.add_pub_constraint(PubTypeConstraint::new_tuple_at_index_is(
                        tuple_ty,
                        sp(data.expr),
                        index,
                        index_span,
                        element_ty,
                    ));
                    let node = if tuple_node_ty.data().as_tuple().is_some() {
                        K::Project(HirProject::new(
                            tuple_node_id,
                            ProjectionIndex::from_index(index),
                        ))
                    } else {
                        K::FieldAccess(HirFieldAccess::new(
                            tuple_node_id,
                            ustr(&index.to_string()),
                            index_span,
                            MutType::constant(),
                            FieldAccessTakes::Stored,
                        ))
                    };
                    (node, element_ty, tuple_mut, effects)
                }
            }
            Record(fields) => {
                // Check that all fields are unique and collect their expressions and names.
                let fields = Self::check_and_sort_record_fields(
                    fields,
                    expr_span,
                    DuplicatedFieldContext::Record,
                )?;
                // Infer the types of the nodes.
                let (node, ty, effects) = self.infer_record(env, &fields)?;
                (node, ty, MutType::constant(), effects)
            }
            StructLiteral(data) => {
                // Check that all fields are unique and collect their expressions and names.
                let fields = Self::check_and_sort_record_fields(
                    &data.fields,
                    expr_span,
                    DuplicatedFieldContext::Struct,
                )?;
                // First check if the path is a known type definition.
                if let Some(type_def) = env.get_type_def(&data.path)? {
                    // Then resolve the layout of the struct.
                    let (payload_ty, ty, tag) =
                        self.instantiate_type_def(type_def, expr_span, &env.module_env);
                    // Check that it is a record.
                    if !payload_ty.data().is_record() {
                        return Err(internal_compilation_error!(IsNotCorrectProductType {
                            expected: ProductShape::of(payload_ty),
                            supplied: ProductShape::Record,
                            type_def,
                            what: WhatIsNotAProductType::from_tag(tag),
                            instantiation_span: expr_span,
                        }));
                    }
                    // Validate the fields towards the record layout.
                    let layout = payload_ty.data().clone().into_record().unwrap();
                    let layout_size = layout.len();
                    let layout_iter = layout.iter();
                    let fields_size = fields.len();
                    let field_iter = fields.iter();
                    for (layout_field, field) in layout_iter.zip(field_iter) {
                        let layout_field_name = layout_field.0;
                        let (field_name, field_span) = &field.0;
                        if &layout_field_name < field_name {
                            // Missing record entry
                            return Err(internal_compilation_error!(MissingStructField {
                                type_def,
                                field_name: layout_field.0,
                                instantiation_span: expr_span,
                            }));
                        } else if &layout_field_name > field_name {
                            // Extra record entry
                            return Err(internal_compilation_error!(InvalidStructField {
                                type_def,
                                field_name: *field_name,
                                field_span: *field_span,
                                instantiation_span: expr_span,
                            }));
                        }
                    }
                    if layout_size > fields_size {
                        // Layout still has entries: Missing record entry
                        let layout_field = layout[fields_size];
                        return Err(internal_compilation_error!(MissingStructField {
                            type_def,
                            field_name: layout_field.0,
                            instantiation_span: expr_span,
                        }));
                    } else if layout_size < fields_size {
                        // Record still has entries: Extra record entry
                        let field = fields[layout_size];
                        return Err(internal_compilation_error!(InvalidStructField {
                            type_def,
                            field_name: field.0.0,
                            field_span: field.0.1,
                            instantiation_span: expr_span,
                        }));
                    }
                    // Here we know that we have the right fields, validate the types.
                    let expected_tys = layout
                        .iter()
                        .map(|(_, ty)| FnArgType::new(*ty, MutType::constant()))
                        .collect::<Vec<_>>();
                    let exprs = fields.iter().map(|(_, expr)| *expr).collect::<Vec<_>>();
                    let (nodes, effects, diverges) = self.check_args_until_never(
                        env,
                        &exprs,
                        &expected_tys,
                        &[],
                        expr_span,
                        AccessChainUse::Ordinary,
                    )?;
                    if diverges {
                        self.diverging_prefix_result(env, nodes, effects)
                    } else {
                        let nodes = self.materialize_owned_values(env, nodes, expr_span);
                        let node = if let Some(tag) = tag {
                            self.add_variant_construction_constraints(
                                ty, tag, payload_ty, expr_span,
                            );
                            let record_node_id = env.ir_arena.alloc(N::new(
                                K::Record(b(SVec2::from_vec(nodes))),
                                payload_ty,
                                effects.clone(),
                                expr_span,
                            ));
                            K::Variant(HirVariant::new(tag, record_node_id))
                        } else {
                            K::Record(b(SVec2::from_vec(nodes)))
                        };
                        (node, ty, MutType::constant(), effects)
                    }
                } else {
                    let tag = implicit_variant_tag(
                        env,
                        &data.path,
                        data.path.segments[0].1,
                        IdentifierUse::Value,
                    )?;
                    // If it is not a known type def, assume it to be a variant constructor.
                    let (record_node, record_ty, effects) = self.infer_record(env, &fields)?;
                    let record_span =
                        Location::fuse(fields.iter().map(|(n, _)| n.1)).unwrap_or(expr_span);
                    let payload_node_id = env.ir_arena.alloc(N::new(
                        record_node,
                        record_ty,
                        effects.clone(),
                        record_span,
                    ));
                    // Create a fresh type and add a constraint for that type to include this variant.
                    let variant_ty = self.fresh_type_var_ty();
                    let payload_span = env.ir_arena[payload_node_id].span;
                    self.add_variant_construction_constraints(
                        variant_ty,
                        tag,
                        record_ty,
                        payload_span,
                    );
                    self.ty_constraints.push(TypeConstraint::Pub(
                        PubTypeConstraint::new_type_has_variant(
                            variant_ty,
                            expr_span,
                            tag,
                            record_ty,
                            payload_span,
                        ),
                    ));
                    let node = K::Variant(HirVariant::new(tag, payload_node_id));
                    (node, variant_ty, MutType::constant(), effects)
                }
            }
            FieldAccess(data) => {
                let place = AccessChain {
                    root: data.expr,
                    steps: vec![AccessChainStep::Field {
                        name: data.name,
                        base_span: sp(data.expr),
                        expr_span,
                    }],
                };
                return self.infer_access_chain_read(env, place, expr_span);
            }
            Array(exprs) => {
                if exprs.is_empty() {
                    // The element type is a fresh type variable
                    let element_ty = self.fresh_type_var_ty();
                    // Build an empty array node and return it
                    let node = K::Array(b(SVec2::from_vec(Vec::new())));
                    (
                        node,
                        env.array_type(element_ty),
                        MutType::constant(),
                        no_effects(),
                    )
                } else {
                    let (nodes, types, effects, diverges) =
                        self.infer_exprs_drop_mut_until_never(env, exprs)?;
                    if diverges {
                        self.diverging_prefix_result(env, nodes, effects)
                    } else {
                        let nodes = self.materialize_owned_values(env, nodes, expr_span);
                        // The element type joins the elements' types: each element is of a
                        // subtype of it, so that their effects are kept apart.
                        let element_ty = self.fresh_type_var_ty();
                        for (ty, expr) in types.into_iter().zip(exprs.iter()) {
                            self.add_sub_type_constraint(ty, sp(*expr), element_ty, expr_span);
                        }
                        // A non-empty array literal allocates physical Buffer slots. Keep the
                        // obligation inferred rather than exposing a source-level `where` clause;
                        // MIR uses the resulting witness to pass the element ABI layout to the
                        // Buffer primitives.
                        self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                            value_trait_id(env),
                            vec![element_ty],
                            vec![],
                            vec![],
                            expr_span,
                        ));
                        // Build the array node and return it
                        let element_nodes = SVec2::from_vec(nodes);
                        let ty = env.array_type(element_ty);
                        let node = K::Array(b(element_nodes));
                        (node, ty, MutType::constant(), effects)
                    }
                }
            }
            SetLiteral(_) | MapLiteral(_) => {
                unreachable!("collection literals should be desugared before type inference")
            }
            Index(data) => {
                let (array_node_id, array_expr_mut) = self.infer_expr(env, data.array)?;
                let (node, _mut_ty) = self.infer_index_node_from_array_node(
                    env,
                    array_node_id,
                    array_expr_mut,
                    sp(data.array),
                    data.index,
                    MutType::constant(),
                    expr_span,
                    AccessChainUse::Ordinary,
                )?;
                let node_id = env.ir_arena.alloc(node);
                let value_id = self.materialize_owned_value(env, node_id, expr_span);
                return Ok((value_id, MutType::constant()));
            }
            EffectsUnsafe(expr) => {
                if !env.module_env.allows_unsafe() {
                    return Err(
                        InternalCompilationError::new_unsafe_feature_use_not_allowed(
                            UnsafeFeature::EffectsUnsafe,
                            expr_span,
                        ),
                    );
                }

                let (inner_node_id, inner_mut_ty) = self.infer_expr(env, *expr)?;
                return Ok((
                    self.effects_unsafe_node(env, inner_node_id, expr_span),
                    inner_mut_ty,
                ));
            }
            Match(data) => {
                let (node, ty, mut_ty, effects) = self.infer_match(
                    env,
                    expr_span,
                    data.cond_expr,
                    &data.alternatives,
                    &data.default,
                )?;
                (node, ty, mut_ty, effects)
            }
            ForLoop(_for_loop) => {
                unreachable!("this cannot happen as payload is never")
            }
            Loop(data) => {
                let label = self.fresh_loop_id();
                let result_ty = self.fresh_type_var();
                let local_scope_start = env.cur_locals.len();
                env.loop_frames.push(LoopFrame::new(
                    label,
                    data.label,
                    result_ty,
                    local_scope_start,
                    false,
                    env.open_slides.len(),
                ));
                let mut body_id = self.check_expr(
                    env,
                    data.body,
                    Type::unit(),
                    MutType::constant(),
                    sp(data.body),
                )?;
                let loop_frame = env.loop_frames.pop().unwrap();
                if env.fuel_checks_enabled {
                    let check_id = env.ir_arena.alloc(N::new(
                        K::CheckFuel,
                        Type::unit(),
                        EffType::empty(),
                        expr_span,
                    ));
                    let body_effects = env.ir_arena[body_id].effects.clone();
                    let effects = self
                        .make_dependent_effect([&env.ir_arena[check_id].effects, &body_effects]);
                    body_id = env.ir_arena.alloc(N::new(
                        Self::block(vec![check_id, body_id], Vec::new()),
                        Type::unit(),
                        effects,
                        expr_span,
                    ));
                }
                let effects = env.ir_arena[body_id].effects.clone();
                let ty = if loop_frame.saw_break {
                    Type::variable(loop_frame.result_ty)
                } else {
                    Type::never()
                };
                (
                    K::Loop(hir::Loop {
                        label,
                        body: body_id,
                    }),
                    ty,
                    MutType::constant(),
                    effects,
                )
            }
            Break(data) => {
                let loop_frame_index = Self::resolve_loop_frame(
                    &env.loop_frames,
                    data.label,
                    expr_span,
                    LoopControlKind::Break,
                )?;
                let loop_frame = &mut env.loop_frames[loop_frame_index];
                let label = loop_frame.label;
                let result_ty = loop_frame.result_ty;
                let local_scope_start = loop_frame.local_scope_start;
                let open_slides = loop_frame.open_slides;
                loop_frame.saw_break = true;
                let value = if let Some(value) = data.value {
                    let value = self.check_expr(
                        env,
                        value,
                        Type::variable(result_ty),
                        MutType::constant(),
                        sp(value),
                    )?;
                    self.require_drop_of_value_leaving(env, value, open_slides, expr_span);
                    self.prepare_value_for_exit(env, value, local_scope_start, expr_span)
                } else {
                    let value = env.ir_arena.alloc(N::new(
                        K::Immediate(LiteralValue::new_native(())),
                        Type::unit(),
                        no_effects(),
                        expr_span,
                    ));
                    self.add_same_type_with_sub_effects_constraint(
                        Type::variable(result_ty),
                        expr_span,
                        Type::unit(),
                        expr_span,
                    );
                    value
                };
                let effects = env.ir_arena[value].effects.clone();
                (
                    K::Break(hir::Break { label, value }),
                    Type::never(),
                    MutType::constant(),
                    effects,
                )
            }
            Continue(data) => {
                let loop_frame_index = Self::resolve_loop_frame(
                    &env.loop_frames,
                    data.label,
                    expr_span,
                    LoopControlKind::Continue,
                )?;
                let label = env.loop_frames[loop_frame_index].label;
                (
                    K::Continue(hir::Continue { label }),
                    Type::never(),
                    MutType::constant(),
                    no_effects(),
                )
            }
            PropertyPath(data) => {
                let fn_path = property_to_fn_path(
                    &data.path,
                    &data.name,
                    PropertyAccess::Get,
                    expr_span,
                    env,
                )?;
                self.infer_static_apply(
                    env,
                    &fn_path,
                    expr_span,
                    &[] as &[DExprId],
                    expr_span,
                    UnnamedArg::All,
                )?
            }
            TypeAscription(data) => {
                let (node_id, mut_type) = self.infer_expr(env, data.expr)?;
                let ty = data
                    .ty
                    .map(&mut AnnotationTypeMapper::new(self, env.annotation_subst));
                let actual = env.ir_arena[node_id].ty;
                if node_is_place_reference(env.ir_arena, node_id) {
                    self.ty_constraints.push(TypeConstraint::SameType {
                        current: actual,
                        current_span: sp(data.expr),
                        expected: ty,
                        expected_span: data.span,
                    });
                } else {
                    self.add_sub_type_constraint(actual, sp(data.expr), ty, data.span);
                    if actual != Type::never() {
                        env.ir_arena[node_id].ty = ty;
                    }
                }
                return Ok((node_id, mut_type));
            }
            Error => {
                panic!("attempted to infer type for error node");
            }
        };
        Ok((
            env.ir_arena
                .alloc(N::new(node, ty, effects.clone(), expr_span)),
            mut_ty,
        ))
    }

    fn infer_expr_drop_mut(
        &mut self,
        env: &mut TypingEnv,
        expr: DExprId,
    ) -> Result<NodeId, InternalCompilationError> {
        Ok(self.infer_expr(env, expr)?.0)
    }

    /// Infers the expression that an addressor returns, as a place (see
    /// [`Self::infer_expr_as_place`]).
    fn infer_expr_as_place_return(
        &mut self,
        env: &mut TypingEnv,
        expr: DExprId,
    ) -> Result<NodeId, InternalCompilationError> {
        let requires_mutable_place = env
            .subscript_member
            .is_some_and(|subscript_member| subscript_member.requires_mutable_place);
        let (node, mut_ty) = self.infer_expr_as_place(env, expr, requires_mutable_place)?;
        // The place is written through, also when it is a whole parameter, as a yielded one is.
        // An expression that diverges gives no place: its own returns give theirs.
        if requires_mutable_place && env.ir_arena[node].ty != Type::never() {
            let span = env.ir_arena[node].span;
            self.add_mut_be_at_least_constraint(mut_ty, span, MutType::mutable(), span);
        }
        Ok(node)
    }

    /// Infers an expression that must be a place, as an addressor returns and an accessor yields,
    /// keeping a place where ordinary inference would read it: an access chain keeps the place of
    /// each of its fields, requiring each to be mutable with `requires_mutable_place`, and a
    /// block, including an `effects_unsafe` one, gives its tail the same treatment. Returns the
    /// node and the mutability with which it gives the place.
    fn infer_expr_as_place(
        &mut self,
        env: &mut TypingEnv,
        expr: DExprId,
        requires_mutable_place: bool,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let expr_span = env.ast_arena[expr].span;
        if Self::is_access_chain_expr(&env.ast_arena[expr].kind) {
            let chain = self.access_chain_for_expr(env, expr);
            let mode = if requires_mutable_place {
                MutType::mutable()
            } else {
                MutType::constant()
            };
            // The chain requires each of its places to be as mutable as `mode`. The mutability
            // that it returns is not the place's when a field is read through projection
            // evidence, which wraps the place.
            let (node, _) = self.infer_access_chain_with_body(
                env,
                chain,
                mode,
                expr_span,
                |_, _, place, place_ty, _inside_yielded| Ok((place, place_ty)),
            )?;
            return Ok((node, mode));
        }
        match env.ast_arena[expr].kind.clone() {
            ExprKind::EffectsUnsafe(inner) => {
                if !env.module_env.allows_unsafe() {
                    return Err(
                        InternalCompilationError::new_unsafe_feature_use_not_allowed(
                            UnsafeFeature::EffectsUnsafe,
                            expr_span,
                        ),
                    );
                }

                let (inner_node_id, mut_ty) =
                    self.infer_expr_as_place(env, inner, requires_mutable_place)?;
                Ok((
                    self.effects_unsafe_node(env, inner_node_id, expr_span),
                    mut_ty,
                ))
            }
            ExprKind::Block(exprs) => {
                assert!(!exprs.is_empty());
                let env_size = env.cur_locals.len();
                let tail_expr = *exprs.last().expect("non-empty block should have a tail");
                let mut nodes = Vec::with_capacity(exprs.len());
                for expr in &exprs[..exprs.len() - 1] {
                    let node = self.infer_expr_drop_mut(env, *expr)?;
                    let diverges = env.ir_arena[node].ty == Type::never();
                    let node = if diverges {
                        node
                    } else {
                        self.discard_statement(env, *expr, node, expr_span)
                    };
                    nodes.push(node);
                    if diverges {
                        break;
                    }
                }
                // A block that diverges before its tail is no place to write through.
                let mut mut_ty = MutType::constant();
                if nodes
                    .last()
                    .is_none_or(|node| env.ir_arena[*node].ty != Type::never())
                {
                    let (tail, tail_mut_ty) =
                        self.infer_expr_as_place(env, tail_expr, requires_mutable_place)?;
                    nodes.push(tail);
                    mut_ty = tail_mut_ty;
                }

                Self::extend_local_scopes_to_span_end(env, env_size, expr_span);
                let ty = nodes
                    .last()
                    .map_or(Type::unit(), |node| env.ir_arena[*node].ty);
                let effects = self.make_dependent_effect(
                    nodes
                        .iter()
                        .map(|node| env.ir_arena[*node].effects.clone())
                        .collect::<Vec<_>>(),
                );
                let kind = self.close_block_scope(env, env_size, nodes);
                let node = env
                    .ir_arena
                    .alloc(hir::Node::new(kind, ty, effects, expr_span));
                Ok((node, mut_ty))
            }
            _ => self.infer_expr(env, expr),
        }
    }

    pub(crate) fn check_implicit_addressor_return_expr(
        &mut self,
        env: &mut TypingEnv,
        expr: DExprId,
        expected_ty: Type,
        expected_span: Location,
    ) -> Result<NodeId, InternalCompilationError> {
        let expr_span = env.ast_arena[expr].span;
        let node_id = self.infer_expr_as_place_return(env, expr)?;
        let ty = env.ir_arena[node_id].ty;
        if ty == Type::never() {
            return Ok(node_id);
        }
        let mutable = env
            .subscript_member
            .is_some_and(|member| member.requires_mutable_place);
        self.add_given_place_constraint(ty, expr_span, expected_ty, expected_span, mutable);
        // Whether a field is a place is only known once it is resolved: elaboration checks it
        // again.
        if !node_may_be_place_reference(env.ir_arena, node_id) {
            return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                subject: env.subscript_member.map_or(
                    SubscriptDefinitionSubject::AddressorFunction(env.function_name),
                    |subscript_member| {
                        SubscriptDefinitionSubject::SubscriptMember(subscript_member.name)
                    },
                ),
                kind: InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
                span: expr_span,
            }));
        }
        let effects = env.ir_arena[node_id].effects.clone();
        Ok(env.ir_arena.alloc(hir::Node::new(
            NodeKind::Return(node_id),
            Type::never(),
            effects,
            expr_span,
        )))
    }

    fn ensure_named_subscript_access_allowed(
        env: &TypingEnv,
        name: Ustr,
        span: Location,
    ) -> Result<(), InternalCompilationError> {
        if !env.compilation_capabilities.allow_experimental {
            return Err(internal_compilation_error!(InvalidSubscriptUse {
                name,
                kind: InvalidSubscriptUseKind::ExperimentalFeatureNotEnabled,
                span,
            }));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_index_from_array_node(
        &mut self,
        env: &mut TypingEnv,
        array_node_id: NodeId,
        array_expr_mut: MutType,
        array_span: Location,
        index: DExprId,
        mode: MutType,
        expr_span: Location,
        chain_use: AccessChainUse,
    ) -> Result<(NodeId, Type, MutType), InternalCompilationError> {
        let (node, mut_ty) = self.infer_index_node_from_array_node(
            env,
            array_node_id,
            array_expr_mut,
            array_span,
            index,
            mode,
            expr_span,
            chain_use,
        )?;
        let ty = node.ty;
        let node_id = env.ir_arena.alloc(node);
        Ok((node_id, ty, mut_ty))
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_index_node_from_array_node(
        &mut self,
        env: &mut TypingEnv,
        array_node_id: NodeId,
        array_expr_mut: MutType,
        array_span: Location,
        index: DExprId,
        mode: MutType,
        expr_span: Location,
        chain_use: AccessChainUse,
    ) -> Result<(hir::Node, MutType), InternalCompilationError> {
        let element_ty = self.fresh_type_var_ty();
        let array_ty = env.array_type(element_ty);
        let array_effects = env.ir_arena[array_node_id].effects.clone();
        if env.ir_arena[array_node_id].ty == Type::never() {
            let effects = self.make_dependent_effect([&array_effects]);
            let node = hir::Node::new(
                Self::block(vec![array_node_id], Vec::new()),
                Type::never(),
                effects,
                expr_span,
            );
            return Ok((node, MutType::constant()));
        }

        let receiver = env.ir_arena[array_node_id].ty;
        self.indices.push(IndexAccess {
            receiver_span: array_span,
            span: expr_span,
        });
        self.add_sub_type_constraint(receiver, array_span, array_ty, array_span);
        let index_node_id = self.check_expr(
            env,
            index,
            int_type(),
            MutType::constant(),
            env.ast_arena[index].span,
        )?;
        let index_effects = env.ir_arena[index_node_id].effects.clone();
        if env.ir_arena[index_node_id].ty == Type::never() {
            if !node_is_place_reference(env.ir_arena, array_node_id) {
                let effects = self.make_dependent_effect([&array_effects, &index_effects]);
                return Ok((
                    hir::Node::new(
                        Self::block(vec![array_node_id, index_node_id], Vec::new()),
                        Type::never(),
                        effects,
                        expr_span,
                    ),
                    MutType::constant(),
                ));
            }
            // Keep the place/selector boundary even on a diverging path. Assignment preparation
            // must evaluate this selector without activating an earlier accessor in the chain.
            let node = self.sequence_place_before_body(
                env,
                array_node_id,
                expr_span,
                |this, env, array| {
                    if !chain_use.prepares_assignment() {
                        return index_node_id;
                    }
                    this.prepare_diverging_assignment_arguments(
                        env,
                        None,
                        &[array, index_node_id],
                        &[
                            FnArgType::new_by_val(array_ty),
                            FnArgType::new_by_val(int_type()),
                        ],
                        expr_span,
                    )
                },
            );
            return Ok((env.ir_arena[node].clone(), MutType::constant()));
        }

        let (path, subscript_id, definition) =
            env.get_std_subscript(ustr("array_index"), expr_span);
        let name = (ustr("array_index"), expr_span);
        let (callee, call_ty, inst_data) =
            self.subscript_member_call_type(env, subscript_id, &definition, mode, name, 2)?;
        debug_assert!(callee.members.iter().flatten().all(|member| {
            member.result_convention == SubscriptMemberConvention::AddressorPlace
        }));
        self.add_same_type_with_sub_effects_constraint(
            call_ty.fn_ty.ret,
            expr_span,
            element_ty,
            expr_span,
        );
        let combined_effects = self.make_dependent_effect([
            &effect(PrimitiveEffect::Fallible),
            &array_effects,
            &index_effects,
            &call_ty.fn_ty.effects,
        ]);
        let call = self.build_subscript_member_call(
            env,
            SubscriptMemberCall {
                callee,
                call_ty,
                inst_data,
                function_path: Some(path),
                function_span: expr_span,
                argument_names: vec![ustr("array"), ustr("index")],
                argument_name_hint_policy: UnnamedArg::All,
            },
            vec![array_node_id, index_node_id],
            combined_effects,
            expr_span,
        );
        Ok((env.ir_arena[call.node].clone(), array_expr_mut))
    }

    fn missing_subscript_member_error(
        name: UstrSpan,
        mode: SubscriptMemberKind,
    ) -> InternalCompilationError {
        internal_compilation_error!(InvalidSubscriptUse {
            name: name.0,
            kind: InvalidSubscriptUseKind::MissingMember(mode),
            span: name.1,
        })
    }

    fn select_subscript_member_type(
        subscript_ty: &SubscriptType,
        mode: SubscriptMemberKind,
        name: UstrSpan,
    ) -> Result<&SubscriptMemberType, InternalCompilationError> {
        subscript_ty
            .member(mode)
            .ok_or_else(|| Self::missing_subscript_member_error(name, mode))
    }

    fn named_subscript_args(data: &ast::NamedSubscriptData<Desugared>) -> Vec<DExprId> {
        once(data.receiver)
            .chain(data.args.iter().copied())
            .collect()
    }

    fn find_explicit_projection_subscript(
        &mut self,
        env: &mut TypingEnv,
        key: ProjectionKey,
        track_dependency: bool,
    ) -> Option<SubscriptId> {
        if self.projection_subscript_miss_cache.contains(&key) {
            return None;
        }
        let subscript = env.module_env.projection_subscript(key);
        let Some(subscript) = subscript else {
            self.projection_subscript_miss_cache.insert(key);
            return None;
        };
        if track_dependency && subscript.module != env.current_module_id() {
            env.new_deps.insert(subscript.module);
        }
        Some(subscript)
    }

    fn explicit_projection_subscript(
        &mut self,
        env: &mut TypingEnv,
        receiver_ty: Type,
        field: Ustr,
    ) -> Option<SubscriptId> {
        let key = ProjectionKey::explicit_for_receiver_ty(receiver_ty, field)?;
        self.find_explicit_projection_subscript(env, key, true)
    }

    /// Whether the slide of each member of `subscript` may fail, as far as its signature tells.
    fn declared_subscript_slide_failure(
        &self,
        env: &TypingEnv,
        subscript: SubscriptId,
    ) -> SlideFailure {
        let owner = env.subscript_owner_module(subscript);
        owner
            .get_subscript_by_id(subscript.subscript)
            .map_or(SlideFailure::uniform(true), |subscript| {
                SlideFailure::of_declared(owner, subscript)
            })
    }

    fn is_access_chain_expr(expr: &ExprKind<Desugared>) -> bool {
        matches!(
            expr,
            ExprKind::FieldAccess(_)
                | ExprKind::Index(_)
                | ExprKind::NamedSubscript(_)
                | ExprKind::Project(_)
        )
    }

    /// Whether an access-chain argument must be driven even before its final passing is known.
    /// Named subscripts force driving; explicit `.field` projections wait for resolved passing.
    fn access_chain_plan_may_need_projection_driver(plan: &AccessChainPlan) -> bool {
        plan.contains_named_subscript
    }

    fn access_chain_root_is_stable_place(env: &TypingEnv, chain: &AccessChain) -> bool {
        let ExprKind::Identifier(path) = &env.ast_arena[chain.root].kind else {
            return false;
        };
        let [(name, _)] = &path.segments[..] else {
            return false;
        };
        env.get_variable_id(name).is_some()
    }

    fn access_chain_for_expr(&self, env: &TypingEnv, expr: DExprId) -> AccessChain {
        self.access_chain_plan_for_expr(env, expr).chain
    }

    fn access_chain_plan_for_expr(&self, env: &TypingEnv, expr: DExprId) -> AccessChainPlan {
        let mut steps = Vec::new();
        let mut contains_named_subscript = false;
        let root =
            self.collect_access_chain_steps(env, expr, &mut steps, &mut contains_named_subscript);
        let chain = AccessChain { root, steps };
        AccessChainPlan {
            chain,
            contains_named_subscript,
        }
    }

    fn collect_access_chain_steps(
        &self,
        env: &TypingEnv,
        expr: DExprId,
        steps: &mut Vec<AccessChainStep>,
        contains_named_subscript: &mut bool,
    ) -> DExprId {
        match &env.ast_arena[expr].kind {
            ExprKind::FieldAccess(data) => {
                let root = self.collect_access_chain_steps(
                    env,
                    data.expr,
                    steps,
                    contains_named_subscript,
                );
                steps.push(AccessChainStep::Field {
                    name: data.name,
                    base_span: env.ast_arena[data.expr].span,
                    expr_span: env.ast_arena[expr].span,
                });
                root
            }
            ExprKind::Index(data) => {
                let root = self.collect_access_chain_steps(
                    env,
                    data.array,
                    steps,
                    contains_named_subscript,
                );
                steps.push(AccessChainStep::Index {
                    index: data.index,
                    array_span: env.ast_arena[data.array].span,
                    expr_span: env.ast_arena[expr].span,
                });
                root
            }
            ExprKind::NamedSubscript(data) => {
                let root = self.collect_access_chain_steps(
                    env,
                    data.receiver,
                    steps,
                    contains_named_subscript,
                );
                *contains_named_subscript = true;
                steps.push(AccessChainStep::NamedSubscript {
                    data: (**data).clone(),
                });
                root
            }
            ExprKind::Project(data) => {
                let root = self.collect_access_chain_steps(
                    env,
                    data.expr,
                    steps,
                    contains_named_subscript,
                );
                steps.push(AccessChainStep::Project {
                    index: data.index,
                    base_span: env.ast_arena[data.expr].span,
                    expr_span: env.ast_arena[expr].span,
                });
                root
            }
            _ => expr,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_named_subscript_accessor_call(
        &mut self,
        env: &mut TypingEnv,
        data: &ast::NamedSubscriptData<Desugared>,
        mode: MutType,
        expr_span: Location,
        receiver: SubscriptReceiver,
        chain_use: AccessChainUse,
        then: SubscriptAccessBuilder<'_>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        Self::ensure_named_subscript_access_allowed(env, data.name.0, expr_span)?;
        // A local that holds a subscript is used as a value.
        if let Some(local_id) = env.get_variable_id(data.name.0.as_ref()) {
            let ty = env.all_locals[local_id].ty;
            let subscript_node = env.ir_arena.alloc(hir::Node::new(
                NodeKind::LoadLocal(hir::LoadLocal { id: local_id }),
                ty,
                no_effects(),
                data.name.1,
            ));
            return self.infer_subscript_value_accessor_call(
                env,
                subscript_node,
                data,
                mode,
                expr_span,
                receiver,
                chain_use,
                then,
            );
        }
        let path = ast::Path::new(vec![data.name]);
        let Some((definition, subscript_id)) = env
            .get_subscript(&path)?
            .map(|(definition, subscript_id, _)| (definition.clone(), subscript_id))
        else {
            return Err(internal_compilation_error!(InvalidSubscriptUse {
                name: data.name.0,
                kind: InvalidSubscriptUseKind::UnknownSubscript,
                span: data.name.1,
            }));
        };
        let args = Self::named_subscript_args(data);
        let (callee, call_ty, inst_data) = self.subscript_member_call_type(
            env,
            subscript_id,
            &definition,
            mode,
            data.name,
            args.len(),
        )?;
        Self::check_subscript_argument_count(env, &call_ty.fn_ty, &args, data.name, expr_span)?;
        let argument_names = definition.argument_names(env.subscript_owner_module(subscript_id));
        let arg_tys = call_ty.fn_ty.args.clone();
        self.with_named_subscript_args(
            env,
            &args,
            &arg_tys,
            receiver,
            None,
            callee.may_return_place(),
            chain_use,
            data.name.1,
            expr_span,
            Box::new(
                move |this, env, _, (args_node_ids, args_effects, args_diverge)| {
                    if args_diverge {
                        if chain_use.prepares_assignment() {
                            let node = this.prepare_diverging_assignment_arguments(
                                env,
                                None,
                                &args_node_ids,
                                &call_ty.fn_ty.args,
                                expr_span,
                            );
                            return then(
                                this,
                                env,
                                PreparedNamedSubscriptAccessor::DivergedBeforeYield(node),
                            );
                        }
                        // The member is not reached.
                        let nodes = hir::evaluation_prefixes(env.ir_arena, args_node_ids);
                        let node =
                            this.alloc_diverging_prefix_node(env, nodes, args_effects, expr_span);
                        return then(
                            this,
                            env,
                            PreparedNamedSubscriptAccessor::DivergedBeforeYield(node),
                        );
                    }
                    let combined_effects =
                        this.make_dependent_effect([&args_effects, &call_ty.fn_ty.effects]);
                    let accessor = this.build_subscript_member_call(
                        env,
                        SubscriptMemberCall {
                            callee,
                            call_ty,
                            inst_data,
                            function_path: None,
                            function_span: data.name.1,
                            argument_names,
                            argument_name_hint_policy: UnnamedArg::None,
                        },
                        args_node_ids,
                        combined_effects,
                        expr_span,
                    );
                    then(this, env, PreparedNamedSubscriptAccessor::Ready(accessor))
                },
            ),
        )
    }

    /// The call of the member that the access `mode` takes of the subscript `subscript_id`,
    /// `definition`, named at the access, with `arg_count` arguments. Its members share their
    /// signature, so the call has the instantiation of the subscript whichever member it takes.
    fn subscript_member_call_type(
        &mut self,
        env: &mut TypingEnv,
        subscript_id: SubscriptId,
        definition: &SubscriptDefinition,
        mode: MutType,
        name: UstrSpan,
        arg_count: usize,
    ) -> Result<
        (
            SubscriptMemberCallee,
            SubscriptAccessCallType,
            hir::FnInstData,
        ),
        InternalCompilationError,
    > {
        let owner = env.subscript_owner_module(subscript_id);
        let (subscript_ty, inst_data, _subst) = definition
            .type_scheme(owner)
            .expect("named subscript signature should be resolved before use")
            .instantiate_with_fresh_vars(self, name.1, None, env.module_env);
        let members = [SubscriptMemberKind::Ref, SubscriptMemberKind::Mut].map(|kind| {
            definition
                .member(kind)
                .map(|member| SubscriptMemberFunction {
                    function: FunctionId::new(subscript_id.module, member.function),
                    result_convention: member.provenance,
                })
        });
        let callee = SubscriptMemberCallee {
            access: mode,
            members,
        };
        let call_ty = self.subscript_access_call_type(
            Type::subscript_type(subscript_ty.clone()),
            Some(subscript_ty.clone()),
            mode,
            name,
            arg_count,
        )?;
        // The call refers to each member that it may take.
        match SubscriptMemberKind::for_access(mode).and_then(|kind| callee.member(kind)) {
            Some(member) => {
                self.record_group_member_reference(
                    subscript_id,
                    member.function,
                    &call_ty.fn_ty,
                    name.1,
                );
            }
            None => self.record_group_subscript_reference(subscript_id, &subscript_ty, name.1),
        }
        // A reference inside the group records no instantiation: elaboration gives it the one of
        // the member that it calls.
        let inst_data = if self.group_subscripts.contains_key(&subscript_id) {
            hir::FnInstData::none()
        } else {
            inst_data
        };
        Ok((callee, call_ty, inst_data))
    }

    /// Builds the call of the member of a subscript named at an access, with `args` prepared as
    /// the arguments of an access through a value are: how the member that it takes passes the
    /// arguments that it takes by access is known with that member, once types are solved.
    fn build_subscript_member_call(
        &mut self,
        env: &mut TypingEnv,
        call: SubscriptMemberCall,
        mut args: Vec<NodeId>,
        combined_effects: EffType,
        expr_span: Location,
    ) -> NamedSubscriptCall {
        let SubscriptAccessCallType {
            fn_ty,
            result_convention,
            provenance,
            slide_failure,
        } = call.call_ty;
        let ret_ty = fn_ty.ret;
        let temp_start_index = env.cur_locals.len();
        let arguments =
            self.prepare_value_call_arguments(env, &mut args, &fn_ty.args, &fn_ty.args, expr_span);
        let node = NodeKind::StaticApply(b(hir::StaticApplication {
            function: StaticCallee::SubscriptMember(call.callee),
            function_path: call.function_path,
            function_span: call.function_span,
            extra_arguments: Vec::new(),
            arguments,
            argument_names: call.argument_names,
            argument_name_hint_policy: call.argument_name_hint_policy,
            ty: CallImplType::new(fn_ty, result_convention),
            inst_data: call.inst_data,
        }));
        let node = hir::Node::new(node, ret_ty, combined_effects.clone(), expr_span);
        let node = self.wrap_call_with_temp_drops(env, temp_start_index, node);
        let node = env.ir_arena.alloc(hir::Node::new(
            node,
            ret_ty,
            combined_effects.clone(),
            expr_span,
        ));
        NamedSubscriptCall {
            node,
            ty: ret_ty,
            effects: combined_effects,
            provenance,
            slide_failure: Some(slide_failure),
        }
    }

    /// Replaces by a fresh variable each part of `ty` that a value of another type can fit:
    /// an unknown type, a function or a subscript, outside of a named type.
    fn open_callables(&mut self, ty: Type) -> Type {
        use TypeKind::*;
        if ty.is_global_recursive() {
            return ty;
        }
        // The parts are taken out first, as building types needs the type universe.
        let kind = match &*ty.data() {
            Variable(_) | Function(_) | Subscript(_) => None,
            kind @ (Tuple(_) | Record(_) | Variant(_) | Native(_)) => Some(kind.clone()),
            _ => return ty,
        };
        let Some(kind) = kind else {
            return self.fresh_type_var_ty();
        };
        match kind {
            Tuple(elements) => Type::tuple(
                elements
                    .into_iter()
                    .map(|element| self.open_callables(element))
                    .collect::<Vec<_>>(),
            ),
            Record(fields) => Type::record(
                fields
                    .into_iter()
                    .map(|(name, field)| (name, self.open_callables(field)))
                    .collect::<Vec<_>>(),
            ),
            Variant(alternatives) => Type::variant(
                alternatives
                    .into_iter()
                    .map(|(tag, payload)| (tag, self.open_callables(payload)))
                    .collect::<Vec<_>>(),
            ),
            Native(native) if !native.arguments.is_empty() => {
                let arguments = native
                    .arguments
                    .iter()
                    .map(|argument| self.open_callables(*argument))
                    .collect();
                Type::native_type(NativeType {
                    bare_ty: native.bare_ty.clone(),
                    arguments,
                })
            }
            _ => ty,
        }
    }

    /// The node that gives the subscript `subscript_id` as a value, and its type.
    fn get_subscript_node(
        &mut self,
        env: &mut TypingEnv,
        subscript: &SubscriptDefinition,
        subscript_id: SubscriptId,
        path: ast::Path,
        span: Location,
    ) -> (NodeKind, Type) {
        let owner = env.subscript_owner_module(subscript_id);
        let (subscript_ty, inst_data, _subst) = subscript
            .type_scheme(owner)
            .expect("named subscript signature should be resolved before use")
            .instantiate_with_fresh_vars(self, span, None, env.module_env);
        self.record_group_subscript_reference(subscript_id, &subscript_ty, span);
        let node = NodeKind::GetSubscript(b(hir::GetSubscript {
            subscript: subscript_id,
            subscript_path: path,
            inst_data,
        }));
        (node, Type::subscript_type(subscript_ty))
    }

    /// The call that the access `mode` makes through a subscript of type `subscript_ty`, which
    /// is `known_ty` if that is known, with `arg_count` arguments.
    ///
    /// The type of the subscript tells its member if the access is known. If it is not, the use
    /// asks the subscript to have the member that the access takes, which solving types decides:
    /// an argument that the members take differently has an open mode, which that member
    /// decides, and the effects are those of that member.
    fn subscript_access_call_type(
        &mut self,
        subscript_ty: Type,
        known_ty: Option<SubscriptType>,
        mode: MutType,
        name: UstrSpan,
        arg_count: usize,
    ) -> Result<SubscriptAccessCallType, InternalCompilationError> {
        let member_kind = SubscriptMemberKind::for_access(mode);
        if let (Some(subscript), Some(member_kind)) = (&known_ty, member_kind) {
            // The type tells the member, and how it gives its result.
            let member = Self::select_subscript_member_type(subscript, member_kind, name)?;
            let convention = member.result_convention;
            return Ok(SubscriptAccessCallType {
                fn_ty: FnType::new(
                    subscript.member_args(member_kind),
                    subscript.ret,
                    member.effects.clone(),
                ),
                result_convention: CallResultConvention::Subscript(convention.call_convention()),
                provenance: convention,
                slide_failure: SlideFailure::uniform(SlideFailure::member_may_fail(member)),
            });
        }
        // A value of known type tells which members it has, and how they give their result. A
        // use takes a member of a subscript of unknown type as one that yields, which any member
        // satisfies, until that member is known.
        let declared = |kind| {
            known_ty.as_ref().is_none_or(|subscript| {
                Self::select_subscript_member_type(subscript, kind, name).is_ok()
            })
        };
        let declared =
            [SubscriptMemberKind::Ref, SubscriptMemberKind::Mut].map(|kind| (kind, declared(kind)));
        let (subscript_args, ret, convention, members_failure) = match known_ty {
            Some(subscript) => {
                // An argument that the members of a known type take differently has an open
                // mode, which the member that the access takes decides.
                let subscript_args = subscript
                    .args
                    .iter()
                    .enumerate()
                    .map(|(argument, arg)| {
                        if arg.ref_mut_ty == arg.mut_mut_ty {
                            *arg
                        } else {
                            let argument = ArgumentId::from_index(argument);
                            let accessed = AccessedSubscript {
                                ty: subscript_ty,
                                access: mode,
                            };
                            let receiver_of =
                                (argument == ArgumentId::RECEIVER).then_some(accessed);
                            let mode = self.open_mode(argument, name.1, receiver_of);
                            SubscriptArgType::uniform(arg.ty, mode)
                        }
                    })
                    .collect::<Vec<_>>();
                let members = [&subscript.ref_member, &subscript.mut_member]
                    .into_iter()
                    .flatten();
                let convention = members
                    .map(|member| member.result_convention)
                    .reduce(SubscriptMemberConvention::join)
                    .unwrap_or(SubscriptMemberConvention::YieldedOnce);
                let failure = SlideFailure::of_members(&subscript);
                (subscript_args, subscript.ret, convention, Some(failure))
            }
            // A subscript of unknown type takes each argument, its receiver too, by value
            // unless something requires it mutable, which solving types decides.
            None => {
                let accessed = AccessedSubscript {
                    ty: subscript_ty,
                    access: mode,
                };
                let params = self.open_params(arg_count, name.1, Some(accessed));
                let subscript_args = params.into_iter().map(From::from).collect();
                (
                    subscript_args,
                    self.fresh_type_var_ty(),
                    SubscriptMemberConvention::YieldedOnce,
                    None,
                )
            }
        };
        // Both members take each argument alike here.
        let params = subscript_args
            .iter()
            .map(|arg| arg.member(SubscriptMemberKind::Ref))
            .collect();
        let member_effects = self.fresh_effect_var_ty();
        let member = SubscriptMemberType::new(member_effects.clone(), convention);
        let [by_value, mutable] = declared.map(|(kind, declared)| {
            if !declared {
                return TypeConstraint::Fail(Self::missing_subscript_member_error(name, kind));
            }
            let (ref_member, mut_member) = match kind {
                SubscriptMemberKind::Ref => (Some(member.clone()), None),
                SubscriptMemberKind::Mut => (None, Some(member.clone())),
            };
            TypeConstraint::SubType {
                current: subscript_ty,
                current_span: name.1,
                expected: Type::subscript_type(SubscriptType::new(
                    subscript_args.clone(),
                    ret,
                    ref_member,
                    mut_member,
                )),
                expected_span: name.1,
            }
        });
        self.ty_constraints.push(match member_kind {
            Some(SubscriptMemberKind::Ref) => by_value,
            Some(SubscriptMemberKind::Mut) => mutable,
            None => TypeConstraint::ByMode {
                mode,
                by_value: b(by_value),
                mutable: b(mutable),
            },
        });
        // The effects of the member to take are a variable until that member is known, but
        // those of each member of a known type are known.
        let slide_failure =
            members_failure.unwrap_or_else(|| SlideFailure::uniform(!member_effects.cannot_fail()));
        Ok(SubscriptAccessCallType {
            fn_ty: FnType::new(params, ret, member_effects),
            result_convention: CallResultConvention::Subscript(convention.call_convention()),
            provenance: convention,
            slide_failure,
        })
    }

    /// Checks that an access passes `args` to a subscript whose member has the type `fn_ty`.
    fn check_subscript_argument_count(
        env: &TypingEnv,
        fn_ty: &FnType,
        args: &[DExprId],
        name: UstrSpan,
        expr_span: Location,
    ) -> Result<(), InternalCompilationError> {
        if fn_ty.args.len() == args.len() {
            return Ok(());
        }
        Err(internal_compilation_error!(WrongNumberOfArguments {
            expected: fn_ty.args.len(),
            expected_span: name.1,
            got: args.len(),
            got_span: Location::fuse(args.iter().map(|arg| env.ast_arena[*arg].span))
                .unwrap_or(expr_span),
        }))
    }

    /// Infers the access through the subscript value `subscript_node`.
    ///
    /// Keep this path aligned with `infer_named_subscript_accessor_call`: both prepare the
    /// same receiver-first accessor shape, but this one starts from a first-class subscript
    /// value instead of a statically resolved member function.
    #[allow(clippy::too_many_arguments)]
    fn infer_subscript_value_accessor_call(
        &mut self,
        env: &mut TypingEnv,
        subscript_node: NodeId,
        data: &ast::NamedSubscriptData<Desugared>,
        mode: MutType,
        expr_span: Location,
        receiver: SubscriptReceiver,
        chain_use: AccessChainUse,
        then: SubscriptAccessBuilder<'_>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let subscript_value_ty = env.ir_arena[subscript_node].ty;
        let args = Self::named_subscript_args(data);
        let known_ty = match &*subscript_value_ty.data() {
            TypeKind::Subscript(subscript_ty) => Some((**subscript_ty).clone()),
            TypeKind::Variable(_) => None,
            _ => {
                return Err(internal_compilation_error!(InvalidSubscriptUse {
                    name: data.name.0,
                    kind: InvalidSubscriptUseKind::ValueIsNotSubscript,
                    span: data.name.1,
                }));
            }
        };
        let call_ty = self.subscript_access_call_type(
            subscript_value_ty,
            known_ty,
            mode,
            data.name,
            args.len(),
        )?;
        Self::check_subscript_argument_count(env, &call_ty.fn_ty, &args, data.name, expr_span)?;
        let SubscriptAccessCallType {
            fn_ty: inst_fn_ty,
            result_convention,
            provenance,
            slide_failure,
        } = call_ty;
        let member_effects = inst_fn_ty.effects.clone();

        let arg_tys = inst_fn_ty.args.clone();
        self.with_named_subscript_args(
            env,
            &args,
            &arg_tys,
            receiver,
            Some(subscript_node),
            // Whether the member that is taken returns a place is known with that member, and
            // it may until then.
            true,
            chain_use,
            data.name.1,
            expr_span,
            Box::new(
                move |this, env, subscript_node, (args_node_ids, args_effects, args_diverge)| {
                    let subscript_node =
                        subscript_node.expect("an access through a subscript value has that value");
                    let subscript_effects = env.ir_arena[subscript_node].effects.clone();
                    if args_diverge {
                        if chain_use.prepares_assignment() {
                            let node = this.prepare_diverging_assignment_arguments(
                                env,
                                Some(subscript_node),
                                &args_node_ids,
                                &inst_fn_ty.args,
                                expr_span,
                            );
                            return then(
                                this,
                                env,
                                PreparedNamedSubscriptAccessor::DivergedBeforeYield(node),
                            );
                        }
                        // The member is not reached.
                        let nodes = hir::evaluation_prefix(env.ir_arena, subscript_node)
                            .into_iter()
                            .chain(hir::evaluation_prefixes(env.ir_arena, args_node_ids))
                            .collect::<Vec<_>>();
                        let effects =
                            this.make_dependent_effect([&subscript_effects, &args_effects]);
                        let node = this.alloc_diverging_prefix_node(env, nodes, effects, expr_span);
                        return then(
                            this,
                            env,
                            PreparedNamedSubscriptAccessor::DivergedBeforeYield(node),
                        );
                    }

                    let combined_effects = this.make_dependent_effect([
                        &subscript_effects,
                        &args_effects,
                        &member_effects,
                    ]);
                    let call = this.build_subscript_apply_call(
                        env,
                        subscript_node,
                        args_node_ids,
                        inst_fn_ty,
                        result_convention,
                        mode,
                        combined_effects,
                        expr_span,
                        provenance,
                        slide_failure,
                    );
                    then(this, env, PreparedNamedSubscriptAccessor::Ready(call))
                },
            ),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_subscript_apply_call(
        &mut self,
        env: &mut TypingEnv,
        subscript_node: NodeId,
        mut args_node_ids: Vec<NodeId>,
        inst_fn_ty: FnType,
        result_convention: CallResultConvention,
        mode: MutType,
        combined_effects: EffType,
        expr_span: Location,
        provenance: SubscriptMemberConvention,
        slide_failure: SlideFailure,
    ) -> NamedSubscriptCall {
        let ret_ty = inst_fn_ty.ret;
        let temp_start_index = env.cur_locals.len();
        let mut temp_stores = Vec::new();
        let subscript = if node_is_place_reference(env.ir_arena, subscript_node) {
            let prepared = self.prepare_place_for_consumer(env, subscript_node, expr_span);
            temp_stores.extend(prepared.prefix);
            prepared.place
        } else {
            let (store, load) = self.store_owned_temp(
                env,
                subscript_node,
                env.ir_arena[subscript_node].ty,
                expr_span,
                ustr("$subscript"),
            );
            temp_stores.push(store);
            load
        };
        let prepared_arguments = self.prepare_value_call_arguments(
            env,
            &mut args_node_ids,
            &inst_fn_ty.args,
            &inst_fn_ty.args,
            expr_span,
        );
        let call = NodeKind::SubscriptApply(b(hir::SubscriptApplication {
            subscript,
            mut_member: mode,
            arguments: prepared_arguments,
            ty: CallImplType::new(inst_fn_ty, result_convention),
        }));
        let call = hir::Node::new(call, ret_ty, combined_effects.clone(), expr_span);
        let node =
            self.wrap_call_with_prefix_and_temp_drops(env, temp_start_index, temp_stores, call);
        let node = env.ir_arena.alloc(hir::Node::new(
            node,
            ret_ty,
            combined_effects.clone(),
            expr_span,
        ));
        NamedSubscriptCall {
            node,
            ty: ret_ty,
            effects: combined_effects,
            provenance,
            slide_failure: Some(slide_failure),
        }
    }

    fn infer_projection_subscript_accessor_call(
        &mut self,
        env: &mut TypingEnv,
        subscript_id: SubscriptId,
        field: UstrSpan,
        mode: SubscriptMemberKind,
        expr_span: Location,
        receiver: SubscriptReceiver,
    ) -> Result<PreparedNamedSubscriptAccessor, InternalCompilationError> {
        let (subscript_ty, inst_data, argument_names, function, provenance) = {
            let owner = env.subscript_owner_module(subscript_id);
            let subscript = owner
                .get_subscript_by_id(subscript_id.subscript)
                .expect("projection subscript id should resolve");
            let selected_member = match mode {
                SubscriptMemberKind::Ref => subscript.ref_member.as_ref(),
                SubscriptMemberKind::Mut => subscript.mut_member.as_ref(),
            }
            .ok_or_else(|| Self::missing_subscript_member_error(field, mode))?;
            let function_data = owner
                .get_function_by_id(selected_member.function)
                .expect("subscript member function should exist");
            let (subscript_ty, inst_data, _subst) = subscript
                .type_scheme(owner)
                .expect("projection subscript signature should be resolved before use")
                .instantiate_with_fresh_vars(self, field.1, None, env.module_env);
            (
                subscript_ty,
                inst_data,
                function_data.definition.arg_names.clone(),
                FunctionId::new(subscript_id.module, selected_member.function),
                selected_member.provenance,
            )
        };
        if subscript_ty.args.len() != 1 {
            return Err(internal_compilation_error!(WrongNumberOfArguments {
                expected: subscript_ty.args.len(),
                expected_span: field.1,
                got: 1,
                got_span: env.ir_arena[receiver.node].span,
            }));
        }
        let member_ty = Self::select_subscript_member_type(&subscript_ty, mode, field)?;

        let inst_fn_args = subscript_ty.member_args(mode);
        let arg_ty = inst_fn_args[0];
        self.add_argument_type_constraint(
            receiver.ty,
            env.ir_arena[receiver.node].span,
            arg_ty.ty,
            arg_ty.mut_ty,
            field.1,
        );
        self.add_mut_be_at_least_constraint(
            receiver.mut_ty,
            env.ir_arena[receiver.node].span,
            arg_ty.mut_ty,
            field.1,
        );

        let mut args_node_ids = vec![receiver.node];
        let inst_fn_ty = FnType::new(inst_fn_args, subscript_ty.ret, member_ty.effects.clone());
        self.record_group_member_reference(subscript_id, function, &inst_fn_ty, field.1);
        let receiver_effects = env.ir_arena[receiver.node].effects.clone();
        let combined_effects = self.make_dependent_effect([&receiver_effects, &inst_fn_ty.effects]);
        let ret_ty = inst_fn_ty.ret;
        let temp_start_index = env.cur_locals.len();
        let prepared_arguments = self.prepare_call_arguments(
            env,
            &mut args_node_ids,
            &inst_fn_ty.args,
            &inst_fn_ty.args,
            CallResultConvention::Subscript(member_ty.result_convention.call_convention()),
            expr_span,
            None,
        );
        let call = NodeKind::StaticApply(b(hir::StaticApplication {
            function: function.into(),
            function_path: None,
            function_span: field.1,
            extra_arguments: Vec::new(),
            arguments: prepared_arguments,
            argument_names,
            argument_name_hint_policy: UnnamedArg::None,
            ty: CallImplType::new(
                inst_fn_ty,
                CallResultConvention::Subscript(member_ty.result_convention.call_convention()),
            ),
            inst_data,
        }));
        let call = hir::Node::new(call, ret_ty, combined_effects.clone(), expr_span);
        let node = self.wrap_call_with_temp_drops(env, temp_start_index, call);
        let node = env.ir_arena.alloc(hir::Node::new(
            node,
            ret_ty,
            combined_effects.clone(),
            expr_span,
        ));
        let call = NamedSubscriptCall {
            node,
            ty: ret_ty,
            effects: combined_effects,
            provenance,
            slide_failure: Some(SlideFailure::uniform(SlideFailure::member_may_fail(
                member_ty,
            ))),
        };
        Ok(PreparedNamedSubscriptAccessor::Ready(call))
    }

    /// Checks the arguments of an access through a subscript, and gives them to `build`,
    /// which builds the access and what uses it. An access-chain argument after the receiver
    /// that the subscript does not take by value, or may not, has all this built within its
    /// accessors, as a call is: the member on its way follows how the subscript takes it.
    ///
    /// What is written is evaluated in that order: the receiver, then `subscript`, the value
    /// that the access goes through if it is one, then the other arguments. So the receiver
    /// is evaluated first where what follows it runs code, or reads the subscript from a
    /// place: a value into a temporary, and a place by binding it. `rooted_receiver` tells
    /// that the place that the access gives is, or may be, within the receiver, which then
    /// stays the storage that it names, however the subscript takes it. For an access through
    /// a subscript value, how the receiver is bound is decided with how that access passes its
    /// arguments, once the member that it takes is known: until then it asks no `Value`.
    #[allow(clippy::too_many_arguments)]
    fn with_named_subscript_args<'a>(
        &mut self,
        env: &mut TypingEnv,
        args: &'a [DExprId],
        arg_tys: &'a [FnArgType],
        receiver: SubscriptReceiver,
        subscript: Option<NodeId>,
        rooted_receiver: bool,
        chain_use: AccessChainUse,
        expected_span: Location,
        expr_span: Location,
        build: CheckedSubscriptArgsBuilder<'a>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        if receiver.ty == Type::never() {
            // A receiver that diverges ends the access.
            let checked = self.check_args_until_never(
                env,
                args,
                arg_tys,
                &[receiver.prepared()],
                expected_span,
                chain_use,
            )?;
            return build(self, env, subscript, checked);
        }
        let modes = arg_tys
            .iter()
            .map(|arg_ty| arg_ty.mut_ty)
            .collect::<Vec<_>>();
        // The steps that give the receiver take at least the access that the subscript asks of
        // it: a member on the way is chosen by that access.
        let receiver_span = env.ir_arena[receiver.node].span;
        self.add_mut_be_at_least_constraint(
            receiver.access,
            receiver_span,
            arg_tys[0].mut_ty,
            expected_span,
        );
        let mut drivers = self.driven_access_chain_args(env, args, modes);
        // The access evaluates its receiver itself, and reads an argument that it takes by
        // value where it is written.
        drivers.retain(|driver| {
            driver.index != ArgumentId::RECEIVER && driver.mode != MutType::constant()
        });
        let kind = DrivenCallKind::Subscript { rooted_receiver };
        let call = DrivenCall {
            chain_use,
            ..self.driven_call(env, kind, args, arg_tys, expected_span, &drivers, expr_span)
        };
        let subscript_is_place =
            subscript.is_some_and(|subscript| node_is_place_reference(env.ir_arena, subscript));
        // What follows the receiver: the subscript value, read before an accessor of an
        // argument that runs code, then the other arguments.
        let after_receiver =
            move |this: &mut Self, env: &mut TypingEnv, receiver: SubscriptReceiver| {
                let within_arguments =
                    move |this: &mut Self, env: &mut TypingEnv, subscript: Option<NodeId>| {
                        this.infer_driven_call_from(
                            env,
                            call,
                            1,
                            vec![receiver.prepared()],
                            Box::new(move |this: &mut Self, env: &mut TypingEnv, prepared| {
                                let checked = this.check_args_until_never(
                                    env,
                                    args,
                                    arg_tys,
                                    &prepared,
                                    expected_span,
                                    call.chain_use,
                                )?;
                                build(this, env, subscript, checked)
                            }),
                        )
                    };
                match subscript {
                    Some(subscript) if call.runs_code() && subscript_is_place => this
                        .bind_place_before_call(
                            env,
                            subscript,
                            MutType::constant(),
                            expected_span,
                            |this, env, subscript| within_arguments(this, env, Some(subscript)),
                        ),
                    subscript => within_arguments(this, env, subscript),
                }
            };
        if !(call.runs_code() || subscript_is_place) {
            return after_receiver(self, env, receiver);
        }
        let span = env.ir_arena[receiver.node].span;
        let mode = arg_tys[0].mut_ty;
        let argument = DrivenArgument {
            call: call.id,
            index: ArgumentId::RECEIVER,
            mode,
            span,
        };
        self.evaluate_before_accessors(
            env,
            receiver.node,
            call.binding_mode(ArgumentId::RECEIVER, mode),
            Some(argument),
            span,
            expr_span,
            |this, env, node| after_receiver(this, env, SubscriptReceiver { node, ..receiver }),
        )
    }

    fn alloc_diverging_prefix_node(
        &mut self,
        env: &mut TypingEnv,
        nodes: Vec<NodeId>,
        effects: EffType,
        span: Location,
    ) -> NodeId {
        env.ir_arena.alloc(hir::Node::new(
            Self::block(nodes, Vec::new()),
            Type::never(),
            effects,
            span,
        ))
    }

    fn push_yielded_binding(
        &mut self,
        env: &mut TypingEnv,
        ty: Type,
        span: Location,
    ) -> (usize, LocalDeclId) {
        let env_size = env.cur_locals.len();
        let mut local =
            LocalDecl::new((ustr("$yielded"), span), MutType::mutable(), ty, None, span);
        local.set_non_owning_storage();
        let id = env.push_local(local);
        (env_size, id)
    }

    fn binding_load(
        &mut self,
        env: &mut TypingEnv,
        binding: LocalDeclId,
        ty: Type,
        span: Location,
    ) -> NodeId {
        env.ir_arena.alloc(hir::Node::new(
            NodeKind::LoadLocal(hir::LoadLocal { id: binding }),
            ty,
            no_effects(),
            span,
        ))
    }

    fn close_binding_scope(env: &mut TypingEnv, env_size: usize, span: Location) {
        Self::extend_local_scopes_to_span_end(env, env_size, span);
        env.cur_locals.truncate(env_size);
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_prepared_accessor_with_body(
        &mut self,
        env: &mut TypingEnv,
        accessor: NamedSubscriptCall,
        mode: MutType,
        access: hir::PlaceAccess,
        inside_yielded: bool,
        expr_span: Location,
        build_body: WithYieldedBodyBuilder<'_>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        if accessor.provenance.returns_caller_rooted_place() {
            let (env_size, binding) = self.push_yielded_binding(env, accessor.ty, expr_span);
            let place = self.binding_load(env, binding, accessor.ty, expr_span);
            let previous = env.place_aliases.insert(binding, accessor.node);
            self.accessor_bindings.push(binding);
            let result = build_body(self, env, place, accessor.ty, inside_yielded);
            self.accessor_bindings.pop();
            if let Some(previous) = previous {
                env.place_aliases.insert(binding, previous);
            } else {
                env.place_aliases.remove(&binding);
            }
            let (body, result_ty) = result?;
            let body_effects = env.ir_arena[body].effects.clone();
            let effects = self.make_dependent_effect([&accessor.effects, &body_effects]);
            // The place that the accessor returns is as mutable as the access asked of it.
            let result_mut = if node_is_place_reference(env.ir_arena, body) {
                mode
            } else {
                MutType::constant()
            };
            Self::close_binding_scope(env, env_size, expr_span);
            let node = NodeKind::WithPlace(hir::WithPlace {
                place: accessor.node,
                binding,
                body,
                access,
            });
            let node = env
                .ir_arena
                .alloc(hir::Node::new(node, result_ty, effects, expr_span));
            return Ok((node, result_mut));
        }
        let (env_size, binding) = self.push_yielded_binding(env, accessor.ty, expr_span);
        let place = self.binding_load(env, binding, accessor.ty, expr_span);
        let previous = env.place_aliases.insert(binding, accessor.node);
        // If the accessor's slide may fail, elaboration holds the values leaving the body, as its
        // result or through a transfer, in locals until the slide has run, which drop them if it
        // fails. Effects are not final here, so this is a superset of the projections it holds:
        // deciding exactly would need a "slide may fail" fact settled after effect minimization.
        // The extra `Value` requirements are sound and, in std, never reach a published scheme.
        // If the access is not known yet, which member it takes decides whether the slide may
        // fail, and the requirements wait for it. If it is through a field of a type not known
        // yet, what it takes decides, which is known once its requirement is answered.
        let slide = match accessor.slide_failure {
            Some(failure) => failure.any().then_some(OpenSlide::MayFail {
                failure,
                access: mode,
            }),
            None => {
                let NodeKind::FieldAccess(field) = &env.ir_arena[accessor.node].kind else {
                    unreachable!("an accessor whose slide is not known is a field access");
                };
                let FieldAccessTakes::Answer(requirement) = field.takes else {
                    unreachable!(
                        "an access through a field of a type not known makes a requirement"
                    );
                };
                Some(OpenSlide::Late {
                    fails_if: vec![LateFact::FieldSlideMayFail {
                        requirement,
                        access_mode: field.access_mode,
                    }],
                })
            }
        };
        let open_slides = env.open_slides.len();
        env.open_slides.extend(slide);
        self.accessor_bindings.push(binding);
        let result = build_body(self, env, place, accessor.ty, true);
        self.accessor_bindings.pop();
        let slide = env.open_slides.split_off(open_slides);
        if let Some(previous) = previous {
            env.place_aliases.insert(binding, previous);
        } else {
            env.place_aliases.remove(&binding);
        }
        let (body, result_ty) = result?;
        if !self.ends_with_pending_place(env, body) {
            self.hold_across(env, body, &slide, expr_span);
        }
        let body_effects = env.ir_arena[body].effects.clone();
        let effects = self.make_dependent_effect([&accessor.effects, &body_effects]);
        Self::close_binding_scope(env, env_size, expr_span);
        let node = NodeKind::WithYielded(hir::WithYielded {
            accessor: accessor.node,
            binding,
            body,
            access,
        });
        let node = env
            .ir_arena
            .alloc(hir::Node::new(node, result_ty, effects, expr_span));
        Ok((node, MutType::constant()))
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_projection_subscript_with_yielded_body(
        &mut self,
        env: &mut TypingEnv,
        subscript_id: SubscriptId,
        field: UstrSpan,
        mode: SubscriptMemberKind,
        access: hir::PlaceAccess,
        inside_yielded: bool,
        expr_span: Location,
        receiver: SubscriptReceiver,
        build_body: WithYieldedBodyBuilder<'_>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let accessor = match self.infer_projection_subscript_accessor_call(
            env,
            subscript_id,
            field,
            mode,
            expr_span,
            receiver,
        )? {
            PreparedNamedSubscriptAccessor::Ready(call) => call,
            PreparedNamedSubscriptAccessor::DivergedBeforeYield(node) => {
                return Ok((node, MutType::constant()));
            }
        };
        self.infer_prepared_accessor_with_body(
            env,
            accessor,
            mode.access(),
            access,
            inside_yielded,
            expr_span,
            build_body,
        )
    }

    /// Adds the requirement that depends on how `mode` takes something: `by_value` if it is by
    /// value and `mutable` if it is mutable. While `mode` is not known, the requirement waits
    /// for it. Returns the identity of the requirement.
    fn add_pub_constraint_by_mode(
        &mut self,
        mode: MutType,
        mut by_value: PubTypeConstraint,
        mut mutable: PubTypeConstraint,
    ) -> ConstraintOrigin {
        // The two are one use of evidence, whichever holds.
        let origin = self.evidence_uses.fresh_origin();
        by_value.set_origin(origin);
        mutable.set_origin(origin);
        self.ty_constraints.push(match mode {
            MutType::Resolved(value) if value.is_mutable() => TypeConstraint::Pub(mutable),
            MutType::Resolved(_) => TypeConstraint::Pub(by_value),
            MutType::Variable(_) => TypeConstraint::ByMode {
                mode,
                by_value: b(TypeConstraint::Pub(by_value)),
                mutable: b(TypeConstraint::Pub(mutable)),
            },
        });
        origin
    }

    /// Infers the access of field `name` of the record node. With `declared`, the type of the
    /// record declares a subscript for the field, which the access asks for as a receiver of
    /// unknown type does: the member that it takes is known only with `mode`. Also tells whether
    /// the access goes through projection evidence.
    #[allow(clippy::too_many_arguments)]
    fn infer_field_from_record_node(
        &mut self,
        env: &mut TypingEnv,
        record_node_id: NodeId,
        record_node_ty: Type,
        record_mut: MutType,
        mode: MutType,
        declared: bool,
        base_span: Location,
        name: UstrSpan,
        expr_span: Location,
    ) -> Result<(NodeId, Type, MutType, bool), InternalCompilationError> {
        let effects = env.ir_arena[record_node_id].effects.clone();
        if record_node_ty == Type::never() {
            let node =
                self.alloc_diverging_prefix_node(env, vec![record_node_id], effects, expr_span);
            return Ok((node, Type::never(), MutType::constant(), false));
        }

        let (field, field_span) = name;
        let field_receiver_ty = if declared {
            record_node_ty
        } else {
            let record_data = record_node_ty.data();
            match &*record_data {
                TypeKind::Variable(_) | TypeKind::Record(_) => record_node_ty,
                TypeKind::Named(named) => {
                    let named = named.clone();
                    drop(record_data);
                    if named.def.module != env.current_module_id()
                        && env.module_env.type_def(named.def).has_private_repr()
                    {
                        return Err(internal_compilation_error!(PrivateReprAccess {
                            type_def: named.def,
                            alias: None,
                            access_span: field_span,
                        }));
                    }
                    env.module_env
                        .type_def(named.def)
                        .instantiated_shape_with_effects(&named.params, &named.effect_params)
                }
                _ => {
                    drop(record_data);
                    let structural_ty = self.fresh_type_var_ty();
                    self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                        repr_trait_id(env),
                        vec![record_node_ty],
                        vec![structural_ty],
                        vec![],
                        field_span,
                    ));
                    structural_ty
                }
            }
        };
        // A field of a known record has the type that the record gives it.
        let known_field_ty = field_receiver_ty.data().as_record().and_then(|fields| {
            fields
                .iter()
                .find(|entry| entry.0 == field)
                .map(|entry| entry.1)
        });
        let element_ty = known_field_ty.unwrap_or_else(|| self.fresh_type_var_ty());
        let uses_projection_evidence =
            declared || matches!(&*field_receiver_ty.data(), TypeKind::Variable(_));
        let mut projection_effects = None;
        let takes = if uses_projection_evidence {
            let member_effects = self.fresh_effect_var_ty();
            projection_effects = Some(member_effects.clone());
            // A field reads like a stored one: its `ref` member does nothing observable once the
            // reader is done with the place. Its `mut` member may write back after its `yield`.
            let member = |convention| SubscriptMemberType::new(member_effects.clone(), convention);
            let requirement = |ref_member, mut_member| {
                PubTypeConstraint::new_projection_subscript_is(
                    ProjectionRequirementKind::All,
                    base_span,
                    field,
                    field_span,
                    SubscriptType::new(
                        vec![SubscriptArgType::access(field_receiver_ty)],
                        element_ty,
                        ref_member,
                        mut_member,
                    ),
                )
            };
            FieldAccessTakes::Answer(self.add_pub_constraint_by_mode(
                mode,
                requirement(
                    Some(member(SubscriptMemberConvention::YieldedQuietly)),
                    None,
                ),
                requirement(None, Some(member(SubscriptMemberConvention::YieldedOnce))),
            ))
        } else {
            self.add_pub_constraint(PubTypeConstraint::new_structural_projection_subscript_is(
                field_receiver_ty,
                base_span,
                field,
                field_span,
                element_ty,
            ));
            FieldAccessTakes::Stored
        };
        let effects = projection_effects
            .as_ref()
            .map(|projection_effects| self.make_dependent_effect([&effects, projection_effects]))
            .unwrap_or(effects);
        // Preserve an already-known structural field identity during borrow/snapshot planning.
        // Deferred projection evidence stays a FieldAccess: its member need not be disjoint from
        // another named projection. Keep the constraint above for field type/error resolution.
        let structural_index = field_receiver_ty
            .data()
            .as_record()
            .and_then(|fields| fields.iter().position(|entry| entry.0 == field));
        let kind = match structural_index {
            Some(index) => NodeKind::Project(HirProject::new(
                record_node_id,
                ProjectionIndex::from_index(index),
            )),
            None => NodeKind::FieldAccess(HirFieldAccess::new(
                record_node_id,
                field,
                field_span,
                mode,
                takes,
            )),
        };
        let node = env
            .ir_arena
            .alloc(hir::Node::new(kind, element_ty, effects, expr_span));
        Ok((node, element_ty, record_mut, uses_projection_evidence))
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_project_from_tuple_node(
        &mut self,
        env: &mut TypingEnv,
        tuple_node_id: NodeId,
        tuple_mut: MutType,
        mode: MutType,
        base_span: Location,
        index: (usize, Location),
        expr_span: Location,
    ) -> Result<(NodeId, Type, MutType), InternalCompilationError> {
        let effects = env.ir_arena[tuple_node_id].effects.clone();
        let tuple_node_ty = env.ir_arena[tuple_node_id].ty;
        if tuple_node_ty == Type::never() {
            let node =
                self.alloc_diverging_prefix_node(env, vec![tuple_node_id], effects, expr_span);
            return Ok((node, Type::never(), MutType::constant()));
        }

        let tuple_ty = self.fresh_type_var_ty();
        let (index, index_span) = index;
        self.add_pub_constraint(PubTypeConstraint::new_have_trait(
            repr_trait_id(env),
            vec![tuple_node_ty],
            vec![tuple_ty],
            vec![],
            index_span,
        ));
        // An element of a known tuple has the type that the tuple gives it. The constraints
        // above still check the access, such as to a representation that is private.
        let named = tuple_node_ty.data().as_named().cloned();
        let known_tuple_ty = match named {
            Some(named)
                if named.def.module == env.current_module_id()
                    || !env.module_env.type_def(named.def).has_private_repr() =>
            {
                env.module_env
                    .type_def(named.def)
                    .instantiated_shape_with_effects(&named.params, &named.effect_params)
            }
            _ => tuple_node_ty,
        };
        let known_element_ty = known_tuple_ty
            .data()
            .as_tuple()
            .and_then(|elements| elements.get(index).copied());
        let element_ty = known_element_ty.unwrap_or_else(|| self.fresh_type_var_ty());
        self.add_pub_constraint(PubTypeConstraint::new_tuple_at_index_is(
            tuple_ty, base_span, index, index_span, element_ty,
        ));
        let kind = if tuple_node_ty.data().as_tuple().is_some() {
            NodeKind::Project(HirProject::new(
                tuple_node_id,
                ProjectionIndex::from_index(index),
            ))
        } else {
            NodeKind::FieldAccess(HirFieldAccess::new(
                tuple_node_id,
                ustr(&index.to_string()),
                index_span,
                mode,
                FieldAccessTakes::Stored,
            ))
        };
        let node = env
            .ir_arena
            .alloc(hir::Node::new(kind, element_ty, effects, expr_span));
        Ok((node, element_ty, tuple_mut))
    }

    fn infer_access_chain_with_body(
        &mut self,
        env: &mut TypingEnv,
        place: AccessChain,
        mode: MutType,
        expr_span: Location,
        build_body: impl FnOnce(
            &mut Self,
            &mut TypingEnv,
            NodeId,
            Type,
            bool,
        ) -> Result<(NodeId, Type), InternalCompilationError>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        self.infer_access_chain_for_use(
            env,
            place,
            mode,
            AccessChainUse::Ordinary,
            expr_span,
            build_body,
        )
    }

    fn infer_access_chain_for_use(
        &mut self,
        env: &mut TypingEnv,
        place: AccessChain,
        mode: MutType,
        chain_use: AccessChainUse,
        expr_span: Location,
        build_body: impl FnOnce(
            &mut Self,
            &mut TypingEnv,
            NodeId,
            Type,
            bool,
        ) -> Result<(NodeId, Type), InternalCompilationError>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        // A named subscript can take its receiver by value. Only ordinary field,
        // tuple and index assignments require a mutable binding at the root.
        let usage = match (chain_use, place.steps.first()) {
            (
                AccessChainUse::Destination,
                Some(
                    AccessChainStep::Field { .. }
                    | AccessChainStep::Project { .. }
                    | AccessChainStep::Index { .. },
                ),
            ) => IdentifierUse::AssignmentTarget { needs_mut: true },
            _ => IdentifierUse::Value,
        };
        let (root_node, root_mut) = self.infer_expr_for_use(env, place.root, usage)?;
        let root_ty = env.ir_arena[root_node].ty;
        let first_mode = self.segment_access(&place.steps, 0, mode);
        self.infer_access_chain_steps_with_body(
            env,
            &place.steps,
            0,
            root_node,
            root_ty,
            root_mut,
            first_mode,
            mode,
            chain_use,
            false,
            expr_span,
            Box::new(build_body),
        )
    }

    /// The access asked of the steps of a chain from `from` up to its next named subscript:
    /// the one that the subscript asks of its receiver, which is known once types are solved, or
    /// `chain_mode`, the access asked of the chain, if no named subscript follows.
    fn segment_access(
        &mut self,
        steps: &[AccessChainStep],
        from: usize,
        chain_mode: MutType,
    ) -> MutType {
        if steps[from..]
            .iter()
            .any(|step| matches!(step, AccessChainStep::NamedSubscript { .. }))
        {
            MutType::variable(self.fresh_mut_var())
        } else {
            chain_mode
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_access_chain_steps_with_body<'a>(
        &mut self,
        env: &mut TypingEnv,
        steps: &'a [AccessChainStep],
        step_index: usize,
        place_node: NodeId,
        place_ty: Type,
        place_mut: MutType,
        mode: MutType,
        chain_mode: MutType,
        chain_use: AccessChainUse,
        inside_yielded: bool,
        expr_span: Location,
        build_body: WithYieldedBodyBuilder<'a>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        // The member of a subscript on the way, where the access asked is known.
        let member_kind = SubscriptMemberKind::for_access(mode);
        if step_index == steps.len() {
            // The place supplies the access asked of it, whatever that turns out to be.
            if mode != MutType::constant() && place_ty != Type::never() {
                self.add_mut_be_at_least_constraint(
                    place_mut,
                    env.ir_arena[place_node].span,
                    mode,
                    expr_span,
                );
            }
            let (node, _ty) = build_body(self, env, place_node, place_ty, inside_yielded)?;
            let mut_ty = if node == place_node {
                place_mut
            } else {
                MutType::constant()
            };
            return Ok((node, mut_ty));
        }

        match &steps[step_index] {
            AccessChainStep::Field {
                name,
                base_span,
                expr_span: step_span,
            } => {
                // An explicit projection subscript is an accessor, and so is projection evidence
                // once lowered. Its receiver must therefore be a place even when an earlier
                // access-chain step produced an owned value (for example `array[i].field`).
                // Keep that value in an explicit owned temporary for the dynamic extent of the
                // remaining chain. A receiver that is a place within an owned value (for example
                // `call().0.field`) keeps that value the same way: nothing else would own it.
                let explicit_subscript = self.explicit_projection_subscript(env, place_ty, name.0);
                let receiver_is_open = matches!(&*place_ty.data(), TypeKind::Variable(_));
                let receiver_span = env.ir_arena[place_node].span;
                let temp_start_index = env.cur_locals.len();
                let mut temp_stores = Vec::new();
                let place_node = if explicit_subscript.is_none() && !receiver_is_open {
                    place_node
                } else if !node_is_place_reference(env.ir_arena, place_node) {
                    let (store, load) = self.store_owned_temp(
                        env,
                        place_node,
                        place_ty,
                        receiver_span,
                        ustr("$place"),
                    );
                    temp_stores.push(store);
                    load
                } else if place_resolution_may_create_temp(env.ir_arena, place_node) {
                    let prepared = self.prepare_place_for_consumer(env, place_node, expr_span);
                    temp_stores.extend(prepared.prefix);
                    prepared.place
                } else {
                    place_node
                };
                let result = if let (Some(subscript_id), Some(member_kind)) =
                    (explicit_subscript, member_kind)
                {
                    self.infer_projection_subscript_with_yielded_body(
                        env,
                        subscript_id,
                        *name,
                        member_kind,
                        chain_use.access(),
                        inside_yielded,
                        expr_span,
                        SubscriptReceiver {
                            node: place_node,
                            ty: place_ty,
                            mut_ty: place_mut,
                            access: mode,
                        },
                        Box::new(move |this, env, place, place_ty, inside_yielded| {
                            let (node, _) = this.infer_access_chain_steps_with_body(
                                env,
                                steps,
                                step_index + 1,
                                place,
                                place_ty,
                                MutType::mutable(),
                                mode,
                                chain_mode,
                                chain_use,
                                inside_yielded,
                                expr_span,
                                build_body,
                            )?;
                            Ok((node, env.ir_arena[node].ty))
                        }),
                    )
                } else {
                    // A subscript that the type declares, of which the member to take is not
                    // known here, is asked for as that of a receiver of unknown type is.
                    let (next_node, next_ty, next_mut, through_evidence) = self
                        .infer_field_from_record_node(
                            env,
                            place_node,
                            place_ty,
                            place_mut,
                            mode,
                            explicit_subscript.is_some(),
                            *base_span,
                            *name,
                            *step_span,
                        )?;
                    if through_evidence {
                        // The accessor's mutable member needs a mutable receiver, as a
                        // structural field does.
                        if mode != MutType::constant() {
                            self.add_mut_be_at_least_constraint(
                                next_mut,
                                receiver_span,
                                mode,
                                expr_span,
                            );
                        }
                        // The effects of a subscript that the type declares are known whatever
                        // member the access takes. Whether a receiver of unknown type has one
                        // is known once the requirement of the access is answered.
                        let slide_failure = explicit_subscript
                            .map(|subscript| self.declared_subscript_slide_failure(env, subscript));
                        self.infer_prepared_accessor_with_body(
                            env,
                            NamedSubscriptCall {
                                node: next_node,
                                ty: next_ty,
                                effects: env.ir_arena[next_node].effects.clone(),
                                provenance: SubscriptMemberConvention::YieldedOnce,
                                slide_failure,
                            },
                            mode,
                            chain_use.access(),
                            inside_yielded,
                            expr_span,
                            Box::new(move |this, env, place, place_ty, inside_yielded| {
                                let (node, _) = this.infer_access_chain_steps_with_body(
                                    env,
                                    steps,
                                    step_index + 1,
                                    place,
                                    place_ty,
                                    MutType::mutable(),
                                    mode,
                                    chain_mode,
                                    chain_use,
                                    inside_yielded,
                                    expr_span,
                                    build_body,
                                )?;
                                Ok((node, env.ir_arena[node].ty))
                            }),
                        )
                    } else {
                        self.infer_access_chain_steps_with_body(
                            env,
                            steps,
                            step_index + 1,
                            next_node,
                            next_ty,
                            next_mut,
                            mode,
                            chain_mode,
                            chain_use,
                            inside_yielded,
                            expr_span,
                            build_body,
                        )
                    }
                }?;
                if temp_stores.is_empty() {
                    return Ok(result);
                }
                // The temporary ends with this chain: what the chain gives is a value of its
                // own, not a place within the temporary.
                let (node, _) = result;
                let node = self.materialize_owned_value(env, node, expr_span);
                let ty = env.ir_arena[node].ty;
                let effects = env.ir_arena[node].effects.clone();
                let node = self.wrap_owned_value_with_temp_drops(
                    env,
                    temp_start_index,
                    temp_stores,
                    node,
                    ty,
                    effects,
                    expr_span,
                );
                Ok((node, MutType::constant()))
            }
            AccessChainStep::Index {
                index,
                array_span,
                expr_span: step_span,
            } => {
                let (next_node, next_ty, next_mut) = self.infer_index_from_array_node(
                    env,
                    place_node,
                    place_mut,
                    *array_span,
                    *index,
                    mode,
                    *step_span,
                    chain_use,
                )?;
                self.infer_access_chain_steps_with_body(
                    env,
                    steps,
                    step_index + 1,
                    next_node,
                    next_ty,
                    next_mut,
                    mode,
                    chain_mode,
                    chain_use,
                    inside_yielded,
                    expr_span,
                    build_body,
                )
            }
            AccessChainStep::Project {
                index,
                base_span,
                expr_span: step_span,
            } => {
                let (next_node, next_ty, next_mut) = self.infer_project_from_tuple_node(
                    env, place_node, place_mut, mode, *base_span, *index, *step_span,
                )?;
                self.infer_access_chain_steps_with_body(
                    env,
                    steps,
                    step_index + 1,
                    next_node,
                    next_ty,
                    next_mut,
                    mode,
                    chain_mode,
                    chain_use,
                    inside_yielded,
                    expr_span,
                    build_body,
                )
            }
            AccessChainStep::NamedSubscript { data } => {
                // The steps before take the access that the subscript asks of its receiver,
                // and the subscript the one asked of the steps after it.
                let next_mode = self.segment_access(steps, step_index + 1, chain_mode);
                self.infer_named_subscript_accessor_call(
                    env,
                    data,
                    next_mode,
                    expr_span,
                    SubscriptReceiver {
                        node: place_node,
                        ty: place_ty,
                        mut_ty: place_mut,
                        access: mode,
                    },
                    chain_use,
                    Box::new(move |this, env, accessor| {
                        let accessor = match accessor {
                            PreparedNamedSubscriptAccessor::Ready(call) => call,
                            PreparedNamedSubscriptAccessor::DivergedBeforeYield(node) => {
                                return Ok((node, MutType::constant()));
                            }
                        };
                        this.infer_prepared_accessor_with_body(
                            env,
                            accessor,
                            next_mode,
                            chain_use.access(),
                            inside_yielded,
                            expr_span,
                            Box::new(move |this, env, place, place_ty, inside_yielded| {
                                let (node, _) = this.infer_access_chain_steps_with_body(
                                    env,
                                    steps,
                                    step_index + 1,
                                    place,
                                    place_ty,
                                    // The accessor member selection above has already enforced
                                    // `next_mode`. The internal binding must be mutable so subsequent
                                    // direct field/index/project steps can describe the consumer's
                                    // final place.
                                    MutType::mutable(),
                                    next_mode,
                                    chain_mode,
                                    chain_use,
                                    inside_yielded,
                                    expr_span,
                                    build_body,
                                )?;
                                Ok((node, env.ir_arena[node].ty))
                            }),
                        )
                    }),
                )
            }
        }
    }

    fn infer_access_chain_read(
        &mut self,
        env: &mut TypingEnv,
        place: AccessChain,
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        self.infer_access_chain_with_body(
            env,
            place,
            MutType::constant(),
            expr_span,
            |this, env, place, place_ty, _inside_yielded| {
                Ok((
                    this.materialize_owned_value(env, place, expr_span),
                    place_ty,
                ))
            },
        )
    }

    /// Prepares an access-chain function expression for `FunctionApply`.
    ///
    /// A direct projection, index, or addressor-place result remains a place, so the call can read
    /// the function value by reference. A yielded-once accessor cannot let its yielded place escape
    /// the suspended frame; snapshot the final function value inside that frame, allowing the
    /// accessor epilogue to run before the call starts evaluating its arguments.
    fn infer_access_chain_callee(
        &mut self,
        env: &mut TypingEnv,
        place: AccessChain,
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        self.infer_access_chain_with_body(
            env,
            place,
            MutType::constant(),
            expr_span,
            |this, env, place, place_ty, inside_yielded| {
                let callee = if inside_yielded {
                    this.materialize_owned_value(env, place, expr_span)
                } else {
                    place
                };
                Ok((callee, place_ty))
            },
        )
    }

    fn infer_assignment(
        &mut self,
        env: &mut TypingEnv,
        place: DExprId,
        value: DExprId,
        sign_span: Location,
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        self.infer_prepared_assignment(env, place, value, None, sign_span, expr_span)
    }

    /// Type-check the destination and update, retaining a phase-specific plan until argument
    /// passing is resolved. Both expressions are checked even when either one diverges.
    #[allow(clippy::too_many_arguments)]
    fn infer_prepared_assignment(
        &mut self,
        env: &mut TypingEnv,
        place: DExprId,
        value: DExprId,
        operator: Option<&ast::Path>,
        sign_span: Location,
        span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let access_chain = Self::is_access_chain_expr(&env.ast_arena[place].kind);
        let (place, place_mut) = if access_chain {
            let chain = self.access_chain_for_expr(env, place);
            self.infer_access_chain_for_use(
                env,
                chain,
                MutType::mutable(),
                AccessChainUse::Destination,
                span,
                |_, _, place, ty, _| Ok((place, ty)),
            )?
        } else {
            self.infer_expr_for_use(
                env,
                place,
                IdentifierUse::AssignmentTarget {
                    needs_mut: operator.is_some(),
                },
            )?
        };
        let place_ty = env.ir_arena[place].ty;
        if !access_chain && place_ty != Type::never() {
            self.add_mut_be_at_least_constraint(
                place_mut,
                env.ir_arena[place].span,
                MutType::mutable(),
                sign_span,
            );
        }
        let temp_start = env.cur_locals.len();
        let mut prefix = Vec::new();
        let value = self.infer_expr_drop_mut(env, value)?;
        let value_ty = env.ir_arena[value].ty;
        let operator = operator
            .map(|path| {
                self.prepare_assignment_operator(env, place_ty, path, sign_span, value, span)
            })
            .transpose()?;
        // A diverging destination never produces a place to write. Still check
        // the RHS itself, but do not require its value to inhabit Never.
        if operator.is_none() && place_ty != Type::never() {
            self.add_sub_type_constraint(value_ty, env.ir_arena[value].span, place_ty, sign_span);
        }
        let diverges = place_ty == Type::never() || value_ty == Type::never();
        let update = if diverges {
            None
        } else {
            let rhs = if operator.is_some() {
                self.capture_assignment_value(env, value, &mut prefix)
            } else {
                let value = self.materialize_owned_value(env, value, span);
                if matches!(env.ir_arena[value].kind, NodeKind::Immediate(_))
                    || matches!(env.ir_arena[place].kind, NodeKind::LoadLocal(_))
                {
                    value
                } else {
                    let (store, load) =
                        self.store_owned_temp(env, value, value_ty, span, ustr("$assignment"));
                    prefix.push(store);
                    self.take_local_value_result(env, load, 0, span).0
                }
            };
            let drop_old =
                access_chain || !assignment_initializes_storage(env.ir_arena, place, env);
            let (env_size, binding) = self.push_yielded_binding(env, place_ty, span);
            let bound = self.binding_load(env, binding, place_ty, span);
            let body =
                self.open_assignment_destination(env, bound, rhs, operator, span, drop_old)?;
            Self::close_binding_scope(env, env_size, span);
            Some((binding, body))
        };
        let rhs = if diverges {
            value
        } else {
            let effects = self.make_dependent_effect(
                prefix
                    .iter()
                    .map(|id| &env.ir_arena[*id].effects)
                    .collect::<Vec<_>>(),
            );
            env.ir_arena.alloc(hir::Node::new(
                Self::block(prefix, Vec::new()),
                Type::unit(),
                effects,
                span,
            ))
        };
        let ty = if diverges {
            Type::never()
        } else {
            Type::unit()
        };
        let mut dependencies = vec![&env.ir_arena[place].effects, &env.ir_arena[rhs].effects];
        if let Some((_, body)) = update {
            dependencies.push(&env.ir_arena[body].effects);
        }
        let effects = self.make_dependent_effect(dependencies);
        let cleanup = self.cleanup_locals_for_locals(env, temp_start);
        env.cur_locals.truncate(temp_start);
        let node = env.ir_arena.alloc(hir::Node::new(
            NodeKind::PendingAssignment(b(hir::PendingAssignment::Update {
                destination: place,
                rhs,
                update,
                cleanup,
            })),
            ty,
            effects.clone(),
            span,
        ));
        Ok((node, MutType::constant()))
    }

    /// Preserve argument roles until inference can distinguish retained values from mutable places.
    fn prepare_diverging_assignment_arguments(
        &mut self,
        env: &mut TypingEnv,
        callee: Option<NodeId>,
        arguments: &[NodeId],
        arg_types: &[FnArgType],
        span: Location,
    ) -> NodeId {
        let effects = self.make_dependent_effect(
            callee
                .iter()
                .chain(arguments)
                .map(|id| &env.ir_arena[*id].effects)
                .collect::<Vec<_>>(),
        );
        env.ir_arena.alloc(hir::Node::new(
            NodeKind::PendingAssignment(b(hir::PendingAssignment::DivergingInputs {
                callee,
                arguments: arguments.to_vec(),
                argument_types: arg_types.to_vec(),
            })),
            Type::never(),
            effects,
            span,
        ))
    }

    fn capture_assignment_value(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        prefix: &mut Vec<NodeId>,
    ) -> NodeId {
        if env.ir_arena[value].ty == Type::never() {
            prefix.push(value);
            return value;
        }
        if matches!(env.ir_arena[value].kind, NodeKind::Immediate(_)) {
            return value;
        }
        // An immutable binding already is a retained value. Reuse it so selector capture does
        // not obscure identical addressor inputs or introduce unnecessary managed clones.
        if let NodeKind::LoadLocal(load) = env.ir_arena[value].kind
            && env.all_locals[load.id].mut_ty == MutType::constant()
        {
            return value;
        }
        let span = env.ir_arena[value].span;
        if let NodeKind::LoadLocal(load) = env.ir_arena[value].kind
            && env.all_locals[load.id].mut_ty.is_variable()
        {
            // Use the same deferred storage decision as `let`: once inference resolves the
            // source's mutability this becomes either an immutable alias or an owned snapshot.
            let ty = env.ir_arena[value].ty;
            let mut local = LocalDecl::new(
                (ustr("$destination"), Location::new_synthesized()),
                MutType::constant(),
                ty,
                None,
                span,
            );
            local.set_deferred_storage(DeferredLocalStorage {
                initializer: value,
                initializer_mut_ty: env.all_locals[load.id].mut_ty,
                binding_mut_ty: MutType::constant(),
            });
            let id = env.push_local(local);
            prefix.push(env.ir_arena.alloc(hir::Node::new(
                NodeKind::StoreLocal(hir::StoreLocal { value, id }),
                Type::unit(),
                no_effects(),
                span,
            )));
            return env.ir_arena.alloc(hir::Node::new(
                NodeKind::LoadLocal(hir::LoadLocal { id }),
                ty,
                no_effects(),
                span,
            ));
        }
        let value = self.materialize_owned_value(env, value, span);
        let (store, load) = self.store_owned_temp(
            env,
            value,
            env.ir_arena[value].ty,
            span,
            ustr("$destination"),
        );
        prefix.push(store);
        load
    }

    #[allow(clippy::too_many_arguments)]
    // `AssignmentLowering::open` substitutes the pending destination binding at the outer
    // Assign or WithPlace produced here. Preserve that shape when changing update construction.
    fn open_assignment_destination(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        rhs: NodeId,
        operator: Option<PreparedStaticCallTarget>,
        span: Location,
        drop_old: bool,
    ) -> Result<NodeId, InternalCompilationError> {
        let kind = match env.ir_arena[place].kind.clone() {
            NodeKind::WithPlace(mut node) => {
                node.body = self
                    .open_assignment_destination(env, node.body, rhs, operator, span, drop_old)?;
                NodeKind::WithPlace(node)
            }
            NodeKind::WithYielded(mut node) => {
                node.body = self
                    .open_assignment_destination(env, node.body, rhs, operator, span, drop_old)?;
                NodeKind::WithYielded(node)
            }
            _ => {
                let place_ty = env.ir_arena[place].ty;
                if let Some(operator) = operator {
                    let (env_size, binding) = self.push_yielded_binding(env, place_ty, span);
                    let bound = self.binding_load(env, binding, place_ty, span);
                    let call = self.build_static_call_from_checked_args(
                        env,
                        StaticCallFromCheckedArgs {
                            callee: operator.callee,
                            abi_arg_tys: operator.abi_arg_tys,
                            inst_fn_ty: operator.inst_fn_ty,
                            result_convention: operator.result_convention,
                            inst_data: operator.inst_data,
                            args_node_ids: vec![bound, rhs],
                            visible_arg_passing: operator.visible_arg_passing,
                            result_mut_ty: MutType::constant(),
                        },
                        span,
                    );
                    let value =
                        env.ir_arena
                            .alloc(hir::Node::new(call.node, call.ty, call.effects, span));
                    let body = self
                        .assign_value_node_to_place(env, bound, place_ty, value, span, drop_old);
                    Self::close_binding_scope(env, env_size, span);
                    NodeKind::WithPlace(hir::WithPlace {
                        place,
                        binding,
                        body,
                        access: hir::PlaceAccess::Exclusive,
                    })
                } else {
                    return Ok(
                        self.assign_value_node_to_place(env, place, place_ty, rhs, span, drop_old)
                    );
                }
            }
        };
        let effects = self.make_dependent_effect(
            kind.child_node_ids()
                .iter()
                .map(|id| &env.ir_arena[*id].effects)
                .collect::<Vec<_>>(),
        );
        Ok(env
            .ir_arena
            .alloc(hir::Node::new(kind, Type::unit(), effects, span)))
    }

    /// Opens `place` before the body that `build_body` makes, which gets a reference to it: this
    /// preserves the place/body boundary for assignment preparation.
    fn sequence_place_before_body(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        expr_span: Location,
        build_body: impl FnOnce(&mut Self, &mut TypingEnv, NodeId) -> NodeId,
    ) -> NodeId {
        let place_ty = env.ir_arena[place].ty;
        let (env_size, binding) = self.push_yielded_binding(env, place_ty, expr_span);
        let load = self.binding_load(env, binding, place_ty, expr_span);
        let body = build_body(self, env, load);
        Self::close_binding_scope(env, env_size, expr_span);
        let effects =
            self.make_dependent_effect([&env.ir_arena[place].effects, &env.ir_arena[body].effects]);
        let ty = env.ir_arena[body].ty;
        env.ir_arena.alloc(hir::Node::new(
            NodeKind::WithPlace(hir::WithPlace {
                place,
                binding,
                body,
                access: hir::PlaceAccess::Alias,
            }),
            ty,
            effects,
            expr_span,
        ))
    }

    /// Infers a write of `value` into the already-inferred place `place`.
    ///
    /// `drop_old` is false only for `builtin::init_place`, whose destination holds no value to drop.
    #[allow(clippy::too_many_arguments)]
    fn infer_assign_to_place(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        place_ty: Type,
        value: DExprId,
        sign_span: Location,
        expr_span: Location,
        drop_old: bool,
    ) -> Result<NodeId, InternalCompilationError> {
        let value_id = self.infer_expr_drop_mut(env, value)?;
        self.add_sub_type_constraint(
            env.ir_arena[value_id].ty,
            env.ir_arena[value_id].span,
            place_ty,
            sign_span,
        );
        if env.ir_arena[value_id].ty == Type::never() {
            return Ok(self.sequence_place_before_body(env, place, expr_span, |_, _, _| value_id));
        }
        Ok(self.assign_value_node_to_place(env, place, place_ty, value_id, expr_span, drop_old))
    }

    /// Builds the `Assign` node writing `value` into `place`.
    ///
    /// `drop_old` false yields `hir::Assignment`'s `drop: None`, which the whole pipeline already
    /// reads as "the destination storage is uninitialized" — no drop is emitted, and no `Value`
    /// evidence is demanded for one. That is the entirety of `builtin::init_place`.
    fn assign_value_node_to_place(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        place_ty: Type,
        value: NodeId,
        expr_span: Location,
        drop_old: bool,
    ) -> NodeId {
        let value_ty = env.ir_arena[value].ty;
        if value_ty == Type::never() {
            return value;
        }
        let value = self.materialize_owned_value(env, value, expr_span);
        let value_effects = env.ir_arena[value].effects.clone();
        let place_effects = env.ir_arena[place].effects.clone();
        let effects = self.make_dependent_effect([&value_effects, &place_effects]);
        if drop_old && self.type_needs_semantic_drop(env, place_ty) && !place_ty.is_function() {
            self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                value_trait_id(env),
                vec![place_ty],
                vec![],
                vec![],
                expr_span,
            ));
        }
        env.ir_arena.alloc(hir::Node::new(
            NodeKind::Assign(hir::Assignment {
                place,
                value,
                drop: drop_old.then_some(PendingLocalDrop::Unknown),
            }),
            Type::unit(),
            effects,
            expr_span,
        ))
    }

    fn prepare_static_call_target(
        &mut self,
        env: &mut TypingEnv,
        path: &ast::Path,
        path_span: Location,
        arg_count: usize,
        got_span: Location,
        arguments_unnamed: UnnamedArg,
    ) -> Result<Option<PreparedStaticCallTarget>, InternalCompilationError> {
        if let Some((definition, function, _module_id, runtime_arg_passing)) = env
            .get_function(path)?
            .map(|(definition, function, module_id, runtime_arg_passing)| {
                (definition.clone(), function, module_id, runtime_arg_passing)
            })
        {
            if definition.ty_scheme.ty.args.len() != arg_count {
                return Err(internal_compilation_error!(WrongNumberOfArguments {
                    expected: definition.ty_scheme.ty.args.len(),
                    expected_span: path_span,
                    got: arg_count,
                    got_span,
                }));
            }

            let (inst_fn_ty, mut inst_data, subst) = definition
                .ty_scheme
                .instantiate_with_fresh_vars(self, path_span, None, env.module_env);
            if self.share_group_type_instance(
                function,
                &definition.ty_scheme.ty_quantifiers,
                &subst,
                &inst_fn_ty,
                path_span,
            ) {
                inst_data = hir::FnInstData::none();
            }
            let visible_arg_passing = visible_arg_passing_from_runtime(
                runtime_arg_passing.as_deref(),
                &inst_data,
                arg_count,
            )
            .map(<[_]>::to_vec);
            let result_mut_ty = if definition.result_convention.returns_place() {
                MutType::mutable()
            } else {
                MutType::constant()
            };
            return Ok(Some(PreparedStaticCallTarget {
                callee: CheckedStaticCallee::Function {
                    function,
                    function_path: Some(path.clone()),
                    function_span: path_span,
                    argument_names: definition.arg_names.clone(),
                    argument_name_hint_policy: arguments_unnamed,
                },
                abi_arg_tys: definition.ty_scheme.ty.args.clone(),
                inst_fn_ty,
                result_convention: definition.result_convention,
                inst_data,
                visible_arg_passing,
                result_mut_ty,
                have_trait_constraint: None,
            }));
        }

        if let Some((_module_name, trait_descr)) = env.module_env.get_trait_method(path)? {
            let (trait_id, method_index, definition) = trait_descr;
            let trait_def = env.module_env.trait_def(trait_id);
            if is_compiler_callable_only_method(trait_id, trait_def, method_index) {
                return Err(compiler_only_trait_method_use_error(
                    trait_id,
                    trait_def,
                    method_index,
                    path_span,
                ));
            }
            if definition.ty_scheme.ty.args.len() != arg_count {
                return Err(internal_compilation_error!(WrongNumberOfArguments {
                    expected: definition.ty_scheme.ty.args.len(),
                    expected_span: path_span,
                    got: arg_count,
                    got_span,
                }));
            }

            let trait_ty_var_count = trait_def.type_var_count();
            let trait_input_type_count = trait_def.input_type_count();
            let trait_eff_var_count = trait_def.output_effect_count();
            let (inst_fn_ty, inst_data, subst) = definition.ty_scheme.instantiate_with_fresh_vars(
                self,
                path_span,
                Some((trait_ty_var_count, trait_eff_var_count)),
                env.module_env,
            );
            assert!(
                inst_data.dicts_req.is_empty(),
                "Instantiation data for trait method is not supported yet."
            );

            let mut mapper = BitmapInstantiationMapper::new(&subst);
            for constraint in &trait_def.constraints {
                let mut constraint = constraint.map(&mut mapper);
                constraint.instantiate_location(path_span);
                self.add_pub_constraint(constraint);
            }

            let output_effs = (0..trait_eff_var_count)
                .map(|i| subst.1.get(&EffectVar::new(i)).cloned().unwrap())
                .collect::<Vec<_>>();
            let mut trait_tys = continuous_hashmap_to_vec(subst.0).unwrap();
            assert_eq!(trait_tys.len(), trait_ty_var_count as usize);
            let output_tys = trait_tys.split_off(trait_input_type_count as usize);
            let input_tys = trait_tys;
            let have_trait_constraint = PubTypeConstraint::new_have_trait(
                trait_id,
                input_tys.clone(),
                output_tys.clone(),
                output_effs.clone(),
                path_span,
            );

            return Ok(Some(PreparedStaticCallTarget {
                callee: CheckedStaticCallee::TraitMethod {
                    trait_id,
                    method_index,
                    method_path: path.clone(),
                    method_span: path_span,
                    arguments_unnamed,
                    input_tys,
                    output_tys,
                    output_effs,
                },
                abi_arg_tys: inst_fn_ty.args.clone(),
                inst_fn_ty,
                result_convention: definition.result_convention,
                inst_data,
                visible_arg_passing: None,
                result_mut_ty: if definition.result_convention.returns_place() {
                    MutType::mutable()
                } else {
                    MutType::constant()
                },
                have_trait_constraint: Some(have_trait_constraint),
            }));
        }

        Ok(None)
    }

    fn build_static_call_from_checked_args(
        &mut self,
        env: &mut TypingEnv,
        mut call: StaticCallFromCheckedArgs,
        expr_span: Location,
    ) -> BuiltStaticCall {
        let args_effects = self.make_dependent_effect(
            call.args_node_ids
                .iter()
                .map(|node| env.ir_arena[*node].effects.clone())
                .collect::<Vec<_>>(),
        );
        if call
            .args_node_ids
            .iter()
            .any(|node| env.ir_arena[*node].ty == Type::never())
        {
            let nodes = hir::evaluation_prefixes(env.ir_arena, call.args_node_ids);
            let effects = self.make_dependent_effect([&args_effects, &call.inst_fn_ty.effects]);
            return BuiltStaticCall {
                node: self.diverging_prefix_node(env, nodes),
                ty: Type::never(),
                mut_ty: MutType::constant(),
                effects,
            };
        }

        let ret_ty = call.inst_fn_ty.ret;
        let effects = self.make_dependent_effect([&args_effects, &call.inst_fn_ty.effects]);
        let temp_start_index = env.cur_locals.len();
        let prepared_arguments = self.prepare_call_arguments(
            env,
            &mut call.args_node_ids,
            &call.inst_fn_ty.args,
            &call.abi_arg_tys,
            call.result_convention,
            expr_span,
            call.visible_arg_passing.as_deref(),
        );
        let node = match call.callee {
            CheckedStaticCallee::Function {
                function,
                function_path,
                function_span,
                argument_names,
                argument_name_hint_policy,
            } => NodeKind::StaticApply(b(hir::StaticApplication {
                function: function.into(),
                function_path,
                function_span,
                extra_arguments: Vec::new(),
                arguments: prepared_arguments,
                argument_names,
                argument_name_hint_policy,
                ty: CallImplType::new(call.inst_fn_ty, call.result_convention),
                inst_data: call.inst_data,
            })),
            CheckedStaticCallee::TraitMethod {
                trait_id,
                method_index,
                method_path,
                method_span,
                arguments_unnamed,
                input_tys,
                output_tys,
                output_effs,
            } => NodeKind::TraitMethodApply(b(hir::TraitMethodApplication {
                trait_id,
                method_index,
                method_path,
                method_span,
                arguments: prepared_arguments,
                arguments_unnamed,
                ty: CallImplType::new(call.inst_fn_ty, call.result_convention),
                input_tys,
                output_tys,
                output_effs,
                inst_data: call.inst_data,
            })),
        };
        let call_node = hir::Node::new(node, ret_ty, effects.clone(), expr_span);
        let node = self.wrap_call_with_temp_drops(env, temp_start_index, call_node);
        BuiltStaticCall {
            node,
            ty: ret_ty,
            mut_ty: call.result_mut_ty,
            effects,
        }
    }

    fn driven_access_chain_static_call_args(
        &mut self,
        env: &mut TypingEnv,
        args: &[DExprId],
        target: &PreparedStaticCallTarget,
    ) -> Vec<DrivenAccessChainArg> {
        let arg_passing = self.argument_passing_for_args(
            &target.inst_fn_ty.args,
            &target.abi_arg_tys,
            target.result_convention,
            target.visible_arg_passing.as_deref(),
        );
        // A function of the group being inferred may not know yet how it takes an argument.
        let modes = arg_passing
            .into_iter()
            .zip(&target.inst_fn_ty.args)
            .map(|(passing, arg_ty)| match passing {
                ArgConvention::MutableRef => MutType::mutable(),
                ArgConvention::Let | ArgConvention::Base if arg_ty.mut_ty.is_variable() => {
                    arg_ty.mut_ty
                }
                ArgConvention::Let | ArgConvention::Base => MutType::constant(),
            })
            .collect::<Vec<_>>();
        self.driven_access_chain_args(env, args, modes)
    }

    /// The access-chain arguments that their call is built within, each with the access that
    /// its parameter asks: a call sits inside the accessors of such an argument, so that one
    /// that yields can stay suspended around it.
    fn driven_access_chain_args(
        &mut self,
        env: &mut TypingEnv,
        args: &[DExprId],
        modes: impl IntoIterator<Item = MutType>,
    ) -> Vec<DrivenAccessChainArg> {
        let mut found: Vec<DrivenAccessChainArg> = Vec::new();
        for (index, (arg, mode)) in args.iter().zip(modes).enumerate() {
            if !Self::is_access_chain_expr(&env.ast_arena[*arg].kind) {
                continue;
            }
            let plan = self.access_chain_plan_for_expr(env, *arg);
            let needs_scoped_projection_driver =
                Self::access_chain_plan_may_need_projection_driver(&plan);
            let place = plan.chain;
            if !needs_scoped_projection_driver
                && !Self::access_chain_root_is_stable_place(env, &place)
            {
                continue;
            }
            found.push(DrivenAccessChainArg {
                index: ArgumentId::from_index(index),
                access_chain: place,
                mode,
            });
        }
        found
    }

    fn infer_static_apply_with_driven_access_chain_args(
        &mut self,
        env: &mut TypingEnv,
        target: PreparedStaticCallTarget,
        args: &[DExprId],
        drivers: Vec<DrivenAccessChainArg>,
        path_span: Location,
        expr_span: Location,
    ) -> Result<(NodeKind, Type, MutType, EffType), InternalCompilationError> {
        let arg_tys = target.inst_fn_ty.args.clone();
        let kind = DrivenCallKind::Static {
            returns_place: target.result_convention.returns_place(),
        };
        let call = self.driven_call(env, kind, args, &arg_tys, path_span, &drivers, expr_span);
        let (node_id, mut_ty) = self.infer_driven_call_from(
            env,
            call,
            0,
            Vec::new(),
            Box::new(move |this, env, prepared| {
                this.infer_static_apply_with_prepared_driven_args(
                    env, target, args, prepared, path_span, expr_span,
                )
            }),
        )?;
        let node = env.ir_arena[node_id].clone();
        Ok((node.kind, node.ty, mut_ty, node.effects))
    }

    /// The call of `kind` that is built within the accessors of its access-chain arguments
    /// `drivers`, see `infer_driven_call_from`.
    ///
    /// Arguments are evaluated in the order they are written. So before an accessor that may
    /// run code opens, each argument written before it is evaluated, as is what the call
    /// evaluates before its arguments.
    #[allow(clippy::too_many_arguments)]
    fn driven_call<'a>(
        &mut self,
        env: &mut TypingEnv,
        kind: DrivenCallKind,
        args: &'a [DExprId],
        arg_tys: &'a [FnArgType],
        callee_span: Location,
        drivers: &'a [DrivenAccessChainArg],
        expr_span: Location,
    ) -> DrivenCall<'a> {
        let id = self.next_driven_call;
        self.next_driven_call = DrivenCallId::from_index(id.as_index() + 1);
        let last_running = drivers
            .iter()
            .rev()
            .find(|driver| {
                kind.reads_values_first() && driver.mode.is_variable()
                    || self.access_chain_may_run_before_call(env, &driver.access_chain)
            })
            .map(|driver| driver.index);
        DrivenCall {
            id,
            kind,
            args,
            arg_tys,
            callee_span,
            drivers,
            last_running,
            chain_use: AccessChainUse::Ordinary,
            expr_span,
        }
    }

    /// Whether opening `chain` may run code before the call that is built within it: an
    /// accessor, or what is held for one, as a receiver whose type is not known here. A chain
    /// of stored fields, tuple elements and indexes of known types is only a place, read when
    /// the call is made.
    fn access_chain_may_run_before_call(
        &mut self,
        env: &mut TypingEnv,
        chain: &AccessChain,
    ) -> bool {
        let ExprKind::Identifier(path) = &env.ast_arena[chain.root].kind else {
            return true;
        };
        let [(name, _)] = &path.segments[..] else {
            return true;
        };
        let Some(local) = env.get_variable_id(name) else {
            return true;
        };
        // The type of the place so far, where it is known.
        let mut place_ty = Some(env.all_locals[local].ty);
        // The type is copied out: giving the shape its arguments may make new types.
        let shape = |env: &TypingEnv, ty: Type| {
            let named = ty.data().as_named().cloned();
            match named {
                Some(named) => env
                    .module_env
                    .type_def(named.def)
                    .instantiated_shape_with_effects(&named.params, &named.effect_params),
                None => ty,
            }
        };
        for step in &chain.steps {
            place_ty = match step {
                AccessChainStep::NamedSubscript { .. } => return true,
                AccessChainStep::Index { .. } => None,
                AccessChainStep::Project { index, .. } => place_ty.and_then(|ty| {
                    shape(env, ty)
                        .data()
                        .as_tuple()
                        .and_then(|elements| elements.get(index.0).copied())
                }),
                AccessChainStep::Field { name, .. } => {
                    let Some(ty) = place_ty else {
                        return true;
                    };
                    if self
                        .explicit_projection_subscript(env, ty, name.0)
                        .is_some()
                    {
                        return true;
                    }
                    let shape = shape(env, ty);
                    let field = shape.data().as_record().and_then(|fields| {
                        fields
                            .iter()
                            .find(|field| field.0 == name.0)
                            .map(|field| field.1)
                    });
                    match field {
                        Some(field) => Some(field),
                        None => return true,
                    }
                }
            };
        }
        false
    }

    /// Evaluates `node` here, before the accessors of the arguments that follow it, which may
    /// run code, and gives `build_rest` what then stands for it. A place is bound, as `mode`
    /// uses it, and marked as the place of `argument` if one is given. A value is held in a
    /// temporary that lives through the rest. An immediate stands for itself.
    #[allow(clippy::too_many_arguments)]
    fn evaluate_before_accessors(
        &mut self,
        env: &mut TypingEnv,
        node: NodeId,
        mode: MutType,
        argument: Option<DrivenArgument>,
        span: Location,
        expr_span: Location,
        build_rest: impl FnOnce(
            &mut Self,
            &mut TypingEnv,
            NodeId,
        ) -> Result<(NodeId, MutType), InternalCompilationError>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        if matches!(env.ir_arena[node].kind, NodeKind::Immediate(_)) {
            return build_rest(self, env, node);
        }
        if Self::is_bindable_place(env, node) {
            return self.bind_place_before_call(env, node, mode, span, |this, env, load| {
                if let Some(argument) = argument {
                    Self::mark_bound_argument(env, load, argument);
                }
                build_rest(this, env, load)
            });
        }
        let ty = env.ir_arena[node].ty;
        let temp_start_index = env.cur_locals.len();
        let value = self.materialize_owned_value(env, node, span);
        let (store, load) = self.store_owned_temp(env, value, ty, span, ustr("$argument"));
        let (rest, _) = build_rest(self, env, load)?;
        // The temporary lives through the rest.
        let rest = env.ir_arena[rest].clone();
        let store_effects = env.ir_arena[store].effects.clone();
        let effects = self.make_dependent_effect([&store_effects, &rest.effects]);
        let rest_ty = rest.ty;
        let rest = hir::Node::new(rest.kind, rest_ty, effects.clone(), expr_span);
        let kind =
            self.wrap_call_with_prefix_and_temp_drops(env, temp_start_index, vec![store], rest);
        let node = env
            .ir_arena
            .alloc(hir::Node::new(kind, rest_ty, effects, expr_span));
        Ok((node, MutType::constant()))
    }

    /// Whether `node` is a place that a binding can stand for: a method of a trait is read as
    /// a value.
    fn is_bindable_place(env: &TypingEnv, node: NodeId) -> bool {
        node_is_place_reference(env.ir_arena, node)
            && !matches!(env.ir_arena[node].kind, NodeKind::GetTraitMethod(_))
    }

    /// Binds `place` for `build_body`, which gets a reference to the binding: the place is
    /// evaluated here, and read or written through the binding later. `mode` is how the body
    /// uses it. A binding that is only read stands for the value that the place has here:
    /// elaboration makes it a snapshot if the body may write the place, and the `Value` that
    /// this needs is asked for once modes are known, with that of the calls through values.
    fn bind_place_before_call(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        mode: MutType,
        span: Location,
        build_body: impl FnOnce(
            &mut Self,
            &mut TypingEnv,
            NodeId,
        ) -> Result<(NodeId, MutType), InternalCompilationError>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let ty = env.ir_arena[place].ty;
        let place_span = env.ir_arena[place].span;
        let env_size = env.cur_locals.len();
        let mut local = LocalDecl::new((ustr("$bound"), place_span), mode, ty, None, span);
        local.set_non_owning_storage();
        let binding = env.push_local(local);
        let load = self.binding_load(env, binding, ty, place_span);
        let previous = env.place_aliases.insert(binding, place);
        let result = build_body(self, env, load);
        match previous {
            Some(previous) => env.place_aliases.insert(binding, previous),
            None => env.place_aliases.remove(&binding),
        };
        let (body, body_mut) = result?;
        let body_ty = env.ir_arena[body].ty;
        let place_effects = env.ir_arena[place].effects.clone();
        let body_effects = env.ir_arena[body].effects.clone();
        let effects = self.make_dependent_effect([&place_effects, &body_effects]);
        Self::close_binding_scope(env, env_size, span);
        let node = NodeKind::WithPlace(hir::WithPlace {
            place,
            binding,
            body,
            access: hir::PlaceAccess::Alias,
        });
        let node = env
            .ir_arena
            .alloc(hir::Node::new(node, body_ty, effects, span));
        Ok((node, body_mut))
    }

    /// Marks the binding that `load` reads as opened for `argument`, as the bindings of the
    /// accessors of that argument's chain are.
    fn mark_bound_argument(env: &mut TypingEnv, load: NodeId, argument: DrivenArgument) {
        let NodeKind::LoadLocal(load) = &env.ir_arena[load].kind else {
            unreachable!("a bound place is read through its binding");
        };
        env.all_locals[load.id].driven_argument = Some(argument);
    }

    /// Marks the bindings of the accessors opened since `first_binding` as opened for
    /// `argument`: its call is built within them.
    fn mark_opened_bindings(
        &self,
        env: &mut TypingEnv,
        first_binding: usize,
        argument: DrivenArgument,
    ) {
        for binding in &self.accessor_bindings[first_binding..] {
            env.all_locals[*binding].driven_argument = Some(argument);
        }
    }

    /// Builds what is left of `call` from the argument `next` on, within the accessors of
    /// its access-chain arguments, outermost first: `build_call` makes the call itself, given
    /// the arguments that are prepared before it is built, those before `next` in `prepared`.
    fn infer_driven_call_from<'a>(
        &mut self,
        env: &mut TypingEnv,
        call: DrivenCall<'a>,
        mut next: usize,
        mut prepared: Vec<PreparedDrivenArg>,
        build_call: DrivenCallBuilder<'a>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        // The arguments after the last accessor that runs code are evaluated by the call.
        let driver = loop {
            if next == call.args.len() {
                return build_call(self, env, prepared);
            }
            let index = ArgumentId::from_index(next);
            let driver = call.drivers.iter().find(|driver| driver.index == index);
            if driver.is_some() || call.evaluates_first(index) {
                break driver;
            }
            next += 1;
        };
        let index = ArgumentId::from_index(next);
        let arg_ty = call.arg_tys[next];
        let arg_span = env.ast_arena[call.args[next]].span;

        let Some(driver) = driver else {
            // An argument written before an accessor that runs code: it is evaluated here.
            let node = self.check_argument(
                env,
                call.args[next],
                arg_ty,
                call.callee_span,
                call.chain_use,
            )?;
            let ty = env.ir_arena[node].ty;
            let argument = PreparedDrivenArg {
                index,
                node,
                ty,
                check: PreparedCheck::Done,
            };
            if ty == Type::never() {
                // It diverges: the call is what is written before it, which ends here.
                prepared.push(argument);
                return build_call(self, env, prepared);
            }
            if call.kind.rooted_base() == Some(index) && !Self::is_bindable_place(env, node) {
                // A value that the call roots its result in.
                prepared.push(argument);
                return self.infer_driven_call_from(env, call, next + 1, prepared, build_call);
            }
            return self.evaluate_before_accessors(
                env,
                node,
                call.binding_mode(index, arg_ty.mut_ty),
                None,
                arg_span,
                call.expr_span,
                |this, env, node| {
                    prepared.push(PreparedDrivenArg { node, ..argument });
                    this.infer_driven_call_from(env, call, next + 1, prepared, build_call)
                },
            );
        };
        if call.kind.reads_values_first() && driver.mode.is_variable() {
            return self.infer_pending_argument(env, call, driver, prepared, build_call);
        }

        let mode = driver.mode;
        let bound = call.evaluates_first(index);
        let first_binding = self.accessor_bindings.len();
        // What is left of the call, until it is built within the chain.
        let mut rest = Some((prepared, build_call));
        let (chain, chain_mut) = self.infer_access_chain_for_use(
            env,
            driver.access_chain.clone(),
            mode,
            call.chain_use.of_argument(mode),
            call.expr_span,
            |this: &mut TypeInference,
             env: &mut TypingEnv,
             place: NodeId,
             place_ty: Type,
             _inside_yielded: bool| {
                let (mut prepared, build_call) = rest.take().expect("a chain ends once");
                // An accessor was opened only where one was expected.
                debug_assert!(
                    this.accessor_bindings.len() == first_binding
                        || call.last_running.is_some_and(|last| index <= last)
                );
                let argument = PreparedDrivenArg {
                    index,
                    node: place,
                    ty: place_ty,
                    check: PreparedCheck::Type,
                };
                if place_ty == Type::never() {
                    // The chain diverges: no later accessor opens, and the call is what is
                    // written before it, which ends here.
                    prepared.push(argument);
                    let (node, _) = build_call(this, env, prepared)?;
                    return Ok((node, env.ir_arena[node].ty));
                }
                // The call is built here, within the accessors of this argument's chain.
                // Whether one of the yielded ones stays suspended around it is known only
                // once projections are resolved: mark the bindings that the chain opens for
                // elaboration to decide. Accessors of sub-expressions are done by now.
                let driven = DrivenArgument {
                    call: call.id,
                    index,
                    mode,
                    span: arg_span,
                };
                this.mark_opened_bindings(env, first_binding, driven);
                let (node, _) = if bound && node_is_place_reference(env.ir_arena, place) {
                    // A later accessor runs code: the place is evaluated before it.
                    this.bind_place_before_call(
                        env,
                        place,
                        call.binding_mode(index, mode),
                        arg_span,
                        |this, env, load| {
                            Self::mark_bound_argument(env, load, driven);
                            prepared.push(PreparedDrivenArg {
                                node: load,
                                ..argument
                            });
                            this.infer_driven_call_from(env, call, next + 1, prepared, build_call)
                        },
                    )?
                } else {
                    prepared.push(argument);
                    this.infer_driven_call_from(env, call, next + 1, prepared, build_call)?
                };
                Ok((node, env.ir_arena[node].ty))
            },
        )?;
        let Some((mut prepared, build_call)) = rest else {
            return Ok((chain, chain_mut));
        };
        // The chain diverges before its end.
        prepared.push(PreparedDrivenArg {
            index,
            node: chain,
            ty: env.ir_arena[chain].ty,
            check: PreparedCheck::Type,
        });
        build_call(self, env, prepared)
    }

    /// Builds what is left of `call` from its argument `driver` on, whose mode is not known.
    /// Where the access chain of that argument closes depends on its mode: the chain is built
    /// apart from what uses the argument, the two are kept in a `PendingArgument`, and
    /// `argument::place_arguments` puts them together once the mode is known.
    fn infer_pending_argument<'a>(
        &mut self,
        env: &mut TypingEnv,
        call: DrivenCall<'a>,
        driver: &DrivenAccessChainArg,
        mut prepared: Vec<PreparedDrivenArg>,
        build_call: DrivenCallBuilder<'a>,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let index = driver.index;
        let mode = driver.mode;
        let span = env.ast_arena[call.args[index.as_index()]].span;
        let driven = DrivenArgument {
            call: call.id,
            index,
            mode,
            span,
        };
        let first_binding = self.accessor_bindings.len();
        let outer_slides = env.open_slides.len();
        // The place of the argument, and what is known where it is: the places that the
        // chain binds, the arguments within the chain whose own chain is pending, and whether
        // the chain opens a slide that may fail.
        let mut opened = None;
        let chain = self.infer_access_chain_for_use(
            env,
            driver.access_chain.clone(),
            mode,
            call.chain_use.of_argument(mode),
            call.expr_span,
            |this: &mut TypeInference,
             env: &mut TypingEnv,
             place: NodeId,
             place_ty: Type,
             _inside_yielded: bool| {
                this.mark_opened_bindings(env, first_binding, driven);
                this.pending_places.insert(place);
                // The chain stays open only if the argument is a mutable place. What may fail
                // then is what may fail for the member that each access on the way takes, which
                // its own access tells: a step before a named subscript takes the access that
                // the subscript asks of its receiver.
                let mut fails_if = env.open_slides[outer_slides..]
                    .iter()
                    .filter_map(|slide| match slide {
                        OpenSlide::MayFail { failure, access } => {
                            Self::slide_fails_if(*failure, *access)
                        }
                        OpenSlide::Late { fails_if } => Some(fails_if.clone()),
                    })
                    .collect::<Vec<_>>();
                if fails_if.iter().any(Vec::is_empty) {
                    fails_if = vec![Vec::new()];
                }
                opened = Some((place, env.place_aliases.clone(), fails_if));
                Ok((place, place_ty))
            },
        );
        // Nothing built from here on ends with the place of the argument.
        if let Some((place, ..)) = &opened {
            self.pending_places.remove(place);
        }
        let (chain, _) = chain?;
        let ty = env.ir_arena[chain].ty;
        let mut argument = PreparedDrivenArg {
            index,
            node: chain,
            ty,
            check: PreparedCheck::Type,
        };
        let Some((place, aliases, fails_if)) = opened.filter(|_| ty != Type::never()) else {
            // The chain diverges: the call is what is written before it, which ends here.
            prepared.push(argument);
            return build_call(self, env, prepared);
        };
        // What uses the argument does so through a binding, which the placement makes the
        // place of the argument or its value.
        let env_size = env.cur_locals.len();
        let mut local = LocalDecl::new((ustr("$bound"), span), mode, ty, None, span);
        local.set_non_owning_storage();
        local.driven_argument = Some(driven);
        let binding = env.push_local(local);
        argument.node = self.binding_load(env, binding, ty, span);
        prepared.push(argument);
        // What uses the argument is built where the place is: within the places that the
        // chain binds, and within the slides that it opens if it stays open, which a value
        // that leaves crosses.
        let outer_aliases = mem::replace(&mut env.place_aliases, aliases);
        env.place_aliases.insert(binding, place);
        env.open_slides.extend(fails_if.into_iter().map(|fails_if| {
            OpenSlide::Late {
                fails_if: [LateFact::Mutable(mode)]
                    .into_iter()
                    .chain(fails_if)
                    .collect(),
            }
        }));
        let rest =
            self.infer_driven_call_from(env, call, index.as_index() + 1, prepared, build_call);
        env.place_aliases = outer_aliases;
        let around = env.open_slides.split_off(outer_slides);
        let (body, body_mut) = rest?;
        // The rest gives a value of its own, unless it ends with the place of an argument
        // that this one is within the chain of.
        if !self.ends_with_pending_place(env, body) {
            self.hold_across(env, body, &around, call.expr_span);
        }
        Self::close_binding_scope(env, env_size, span);
        let chain_effects = env.ir_arena[chain].effects.clone();
        let body_effects = env.ir_arena[body].effects.clone();
        let effects = self.make_dependent_effect([&chain_effects, &body_effects]);
        let node = NodeKind::PendingArgument(b(hir::PendingArgument {
            chain,
            place,
            binding,
            body,
        }));
        let node = env.ir_arena.alloc(hir::Node::new(
            node,
            env.ir_arena[body].ty,
            effects,
            call.expr_span,
        ));
        Ok((node, body_mut))
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_static_apply_with_prepared_driven_args(
        &mut self,
        env: &mut TypingEnv,
        target: PreparedStaticCallTarget,
        args: &[DExprId],
        prepared: Vec<PreparedDrivenArg>,
        path_span: Location,
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        let (args_node_ids, args_effects, diverges) = self.check_args_until_never(
            env,
            args,
            &target.inst_fn_ty.args,
            &prepared,
            path_span,
            AccessChainUse::Ordinary,
        )?;
        if diverges {
            let nodes = hir::evaluation_prefixes(env.ir_arena, args_node_ids);
            let node = self.alloc_diverging_prefix_node(env, nodes, args_effects, expr_span);
            return Ok((node, MutType::constant()));
        }

        if let Some(constraint) = target.have_trait_constraint {
            self.add_pub_constraint(constraint);
        }
        let call = self.build_static_call_from_checked_args(
            env,
            StaticCallFromCheckedArgs {
                callee: target.callee,
                abi_arg_tys: target.abi_arg_tys,
                inst_fn_ty: target.inst_fn_ty,
                result_convention: target.result_convention,
                inst_data: target.inst_data,
                args_node_ids,
                visible_arg_passing: target.visible_arg_passing,
                result_mut_ty: target.result_mut_ty,
            },
            expr_span,
        );
        let node = env
            .ir_arena
            .alloc(hir::Node::new(call.node, call.ty, call.effects, expr_span));
        Ok((node, call.mut_ty))
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_assignment_operator(
        &mut self,
        env: &mut TypingEnv,
        lhs_ty: Type,
        path: &ast::Path,
        path_span: Location,
        rhs: NodeId,
        expr_span: Location,
    ) -> Result<PreparedStaticCallTarget, InternalCompilationError> {
        let Some(mut target) =
            self.prepare_static_call_target(env, path, path_span, 2, expr_span, UnnamedArg::All)?
        else {
            return Err(internal_compilation_error!(Unsupported {
                span: path_span,
                reason: format!("unknown compound-assignment operator `{path}`"),
            }));
        };
        let lhs_arg = target.inst_fn_ty.args[0];
        let rhs_arg = target.inst_fn_ty.args[1];
        self.add_sub_type_constraint(
            env.ir_arena[rhs].ty,
            env.ir_arena[rhs].span,
            rhs_arg.ty,
            path_span,
        );
        self.add_mut_be_at_least_constraint(
            MutType::constant(),
            env.ir_arena[rhs].span,
            rhs_arg.mut_ty,
            path_span,
        );
        self.add_argument_type_constraint(lhs_ty, expr_span, lhs_arg.ty, lhs_arg.mut_ty, path_span);
        self.add_mut_be_at_least_constraint(
            MutType::mutable(),
            expr_span,
            lhs_arg.mut_ty,
            path_span,
        );
        if let Some(constraint) = target.have_trait_constraint.take() {
            self.add_pub_constraint(constraint);
        }
        Ok(target)
    }

    fn store_owned_temp(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        ty: Type,
        span: Location,
        name: Ustr,
    ) -> (NodeId, NodeId) {
        let value_span = env.ir_arena[value].span;
        let mut local = LocalDecl::new(
            (name, Location::new_synthesized()),
            MutType::constant(),
            ty,
            None,
            span,
        );
        local.set_owned_storage(
            self.unresolved_or_skipped_drop_for_value(env, value, ty, false, span),
        );
        let id = env.push_local(local);

        let value_effects = env.ir_arena[value].effects.clone();
        let store = env.ir_arena.alloc(hir::Node::new(
            NodeKind::StoreLocal(hir::StoreLocal { value, id }),
            Type::unit(),
            value_effects,
            span,
        ));
        let load = env.ir_arena.alloc(hir::Node::new(
            NodeKind::LoadLocal(hir::LoadLocal { id }),
            ty,
            no_effects(),
            value_span,
        ));
        (store, load)
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_call_arguments(
        &mut self,
        env: &mut TypingEnv,
        args: &mut [NodeId],
        arg_tys: &[FnArgType],
        abi_arg_tys: &[FnArgType],
        result_convention: CallResultConvention,
        span: Location,
        visible_arg_passing_override: Option<&[ArgConvention]>,
    ) -> Vec<CallArgument> {
        let arg_passing = self.argument_passing_for_args(
            arg_tys,
            abi_arg_tys,
            result_convention,
            visible_arg_passing_override,
        );
        for (arg, passing) in args.iter_mut().zip(&arg_passing) {
            match passing {
                ArgConvention::MutableRef => {
                    if node_is_place_reference(env.ir_arena, *arg) {
                        let prepared = self.prepare_place_for_consumer(env, *arg, span);
                        *arg = self.wrap_prepared_call_place(env, prepared, *arg);
                    }
                }
                ArgConvention::Let | ArgConvention::Base => {
                    if Self::node_is_scoped_place_value(env.ir_arena, *arg) {
                        let prepared = self.prepare_scoped_place_value_for_consumer(env, *arg);
                        *arg = self.wrap_prepared_call_place(env, prepared, *arg);
                    }
                    if node_is_place_reference(env.ir_arena, *arg)
                        && !node_is_stable_place_reference(env.ir_arena, *arg)
                    {
                        let prepared = self.prepare_place_for_consumer(env, *arg, span);
                        *arg = self.wrap_prepared_call_place(env, prepared, *arg);
                    }
                }
            }
        }
        let arguments = CallArgument::from_value_slice_and_passing(args, arg_passing);
        // Elaboration decides on the arguments as they are now prepared, and reports an overlap
        // of the base of a returned place.
        let snapshots = argument_snapshots(
            env.ir_arena,
            &arguments,
            result_convention.returns_place(),
            &BorrowContext::new(env.module_env.modules, &env.place_aliases),
        );
        for ((argument, arg_ty), snapshot) in arguments.iter().zip(arg_tys).zip(snapshots.needed) {
            if snapshot || argument.needs_temporary(env.ir_arena) {
                self.add_call_argument_value_constraint(env, arg_ty.ty, span);
            }
        }
        arguments
    }

    /// Prepares the arguments of a call through a value, a function or a subscript. How its
    /// callee takes each of them is known for sure only once types are solved, and decides
    /// which need `Value` for a snapshot or a temporary: see
    /// `activate_call_argument_value_constraints`. Here a place is prepared as its mode asks,
    /// and as both modes ask while the mode is open.
    fn prepare_value_call_arguments(
        &mut self,
        env: &mut TypingEnv,
        args: &mut [NodeId],
        arg_tys: &[FnArgType],
        abi_arg_tys: &[FnArgType],
        span: Location,
    ) -> Vec<CallArgument> {
        // How the callee gives its result is known with its modes, which set the passing then:
        // see `set_value_call_passing`.
        let arg_passing =
            self.argument_passing_for_args(arg_tys, abi_arg_tys, CallResultConvention::Value, None);
        for ((arg, arg_ty), passing) in args.iter_mut().zip(arg_tys).zip(&arg_passing) {
            let open = arg_ty.mut_ty.is_variable();
            let by_value = open || passing.is_read_only();
            let mutable = open || *passing == ArgConvention::MutableRef;
            if by_value && Self::node_is_scoped_place_value(env.ir_arena, *arg) {
                let prepared = self.prepare_scoped_place_value_for_consumer(env, *arg);
                *arg = self.wrap_prepared_call_place(env, prepared, *arg);
            }
            if node_is_place_reference(env.ir_arena, *arg)
                && (mutable || !node_is_stable_place_reference(env.ir_arena, *arg))
            {
                let prepared = self.prepare_place_for_consumer(env, *arg, span);
                *arg = self.wrap_prepared_call_place(env, prepared, *arg);
            }
        }
        CallArgument::from_value_slice_and_passing(args, arg_passing)
    }

    /// Keep place-normalization work at the argument's source evaluation position.
    /// Generated locals are cleaned by the call's enclosing scope, so this inner block owns no
    /// cleanup itself. In particular, writes in the prefix remain visible to final call-lifetime
    /// planning instead of being hoisted ahead of earlier arguments.
    fn wrap_prepared_call_place(
        &mut self,
        env: &mut TypingEnv,
        mut prepared: PreparedPlace,
        original: NodeId,
    ) -> NodeId {
        if prepared.prefix.is_empty() {
            return prepared.place;
        }
        prepared.prefix.push(prepared.place);
        env.ir_arena.alloc(hir::Node::new(
            Self::block(prepared.prefix, Vec::new()),
            env.ir_arena[original].ty,
            env.ir_arena[original].effects.clone(),
            env.ir_arena[original].span,
        ))
    }

    /// Asks for the `Value` of an argument that its call copies or holds in a temporary. A type
    /// that is copied trivially needs none.
    fn add_call_argument_value_constraint(
        &mut self,
        env: &mut TypingEnv,
        ty: Type,
        span: Location,
    ) {
        if !self.type_has_concrete_trivial_copy_impl(env, ty) && !ty.is_function() {
            self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                value_trait_id(env),
                vec![ty],
                vec![],
                vec![],
                span,
            ));
        }
    }

    /// How a callee whose result has `result_convention` takes `arg_tys`, as far as their modes
    /// are known: a mode not known yet is taken as immutable.
    fn argument_passing_for_args(
        &self,
        arg_tys: &[FnArgType],
        abi_arg_tys: &[FnArgType],
        result_convention: CallResultConvention,
        visible_arg_passing_override: Option<&[ArgConvention]>,
    ) -> Vec<ArgConvention> {
        assert_eq!(arg_tys.len(), abi_arg_tys.len());
        if let Some(visible_arg_passing_override) = visible_arg_passing_override {
            assert_eq!(arg_tys.len(), visible_arg_passing_override.len());
            return visible_arg_passing_override.to_vec();
        }

        arg_tys
            .iter()
            .zip(abi_arg_tys)
            .enumerate()
            .map(|(offset, (arg_ty, abi_arg_ty))| {
                let mutable = [abi_arg_ty, arg_ty].iter().any(|arg| {
                    arg.mut_ty
                        .as_resolved()
                        .is_some_and(|mut_ty| mut_ty.is_mutable())
                });
                arg_convention(offset, mutable, result_convention)
            })
            .collect()
    }

    fn wrap_call_with_temp_drops(
        &mut self,
        env: &mut TypingEnv,
        temp_start_index: usize,
        call: hir::Node,
    ) -> NodeKind {
        self.wrap_call_with_prefix_and_temp_drops(env, temp_start_index, Vec::new(), call)
    }

    /// Evaluate target-setup operations before a call and keep their temporaries alive through it.
    ///
    /// Use this when the callable target must be stabilized before argument evaluation, such as
    /// storing a dynamic function or first-class subscript value in a temporary. Compiler-generated
    /// consumers may also use it when they explicitly materialize their input before the consumer.
    ///
    /// `prefix` runs before the entire call, including its arguments. Locals created since
    /// `temp_start_index` remain alive through the call and are cleaned on every exit afterward.
    ///
    /// Do not use this for source-argument preparation: argument-local work must remain at the
    /// argument's position to preserve left-to-right evaluation.
    fn wrap_call_with_prefix_and_temp_drops(
        &mut self,
        env: &mut TypingEnv,
        temp_start_index: usize,
        mut prefix: Vec<NodeId>,
        call: hir::Node,
    ) -> NodeKind {
        let drops = self.cleanup_locals_for_locals(env, temp_start_index);
        if prefix.is_empty() && drops.is_empty() {
            return call.kind;
        }

        let call = env.ir_arena.alloc(call);
        prefix.push(call);
        env.cur_locals.truncate(temp_start_index);
        self.block_or_cleanup_scope(prefix, drops)
    }

    /// Builds a consumer that reads `value` through shared storage. A non-place `value` needing a
    /// semantic drop is first bound to an owned `name` temporary dropped after the consumer (so it
    /// acquires a `Value` obligation, like an indirect `Let` argument); a place or
    /// trivially-copyable `value` is consumed in place. `build_consumer` receives the node to
    /// consume — `value` or the `LoadLocal` of its temporary — and returns its `(kind, type,
    /// effects)`.
    pub(crate) fn consume_value_by_shared_ref(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        ty: Type,
        span: Location,
        name: Ustr,
        build_consumer: impl FnOnce(&mut Self, &mut TypingEnv, NodeId) -> (NodeKind, Type, EffType),
    ) -> (NodeKind, Type, EffType) {
        let is_stable_place = node_is_stable_storage_place_reference(env.ir_arena, value);
        if is_stable_place || !self.node_value_needs_semantic_drop(env, value, ty) {
            return build_consumer(self, env, value);
        }
        let temp_start = env.cur_locals.len();
        let (store, load) = self.store_owned_temp(env, value, ty, span, name);
        let (kind, consumer_ty, consumer_effects) = build_consumer(self, env, load);
        let consumer = hir::Node::new(kind, consumer_ty, consumer_effects.clone(), span);
        let block =
            self.wrap_call_with_prefix_and_temp_drops(env, temp_start, vec![store], consumer);
        (block, consumer_ty, consumer_effects)
    }

    #[allow(clippy::too_many_arguments)]
    fn wrap_owned_value_with_temp_drops(
        &mut self,
        env: &mut TypingEnv,
        temp_start_index: usize,
        mut prefix: Vec<NodeId>,
        value: NodeId,
        ty: Type,
        value_effects: EffType,
        span: Location,
    ) -> NodeId {
        if prefix.is_empty() {
            return value;
        }

        let mut effect_deps = prefix
            .iter()
            .map(|node| &env.ir_arena[*node].effects)
            .collect::<Vec<_>>();
        effect_deps.push(&value_effects);
        let effects = self.make_dependent_effect(effect_deps);

        let (store_result, result_load) =
            self.store_owned_temp(env, value, ty, span, ustr("$result"));
        let result_id = match &env.ir_arena[result_load].kind {
            NodeKind::LoadLocal(load) => load.id,
            _ => panic!("store_owned_temp should return a LoadLocal"),
        };
        let result_move = env.ir_arena.alloc(hir::Node::new(
            NodeKind::TakeLocalValue(hir::TakeLocalValue {
                id: result_id,
                mode: PendingTakeLocalValueMode::MoveOwned,
            }),
            ty,
            no_effects(),
            span,
        ));

        prefix.push(store_result);
        prefix.push(result_move);
        let drops = self.cleanup_locals_for_locals(env, temp_start_index);
        env.cur_locals.truncate(temp_start_index);
        let kind = self.block_or_cleanup_scope(prefix, drops);

        env.ir_arena.alloc(hir::Node::new(kind, ty, effects, span))
    }

    fn cleanup_locals_for_locals(
        &mut self,
        env: &mut TypingEnv,
        start_index: usize,
    ) -> Vec<LocalDeclId> {
        env.cur_locals
            .iter()
            .copied()
            .enumerate()
            .skip(start_index)
            .filter(|(_, local_id)| {
                let local = &env.all_locals[*local_id];
                local.may_own_storage()
            })
            .map(|(_, id)| id)
            .collect()
    }

    fn close_block_scope(
        &mut self,
        env: &mut TypingEnv,
        env_size: usize,
        nodes: Vec<NodeId>,
    ) -> NodeKind {
        let drops = self.cleanup_locals_for_locals(env, env_size);
        env.cur_locals.truncate(env_size);
        self.block_or_cleanup_scope(nodes, drops)
    }

    fn extend_local_scopes_to_span_end(env: &mut TypingEnv, start_index: usize, span: Location) {
        let local_ids = env
            .cur_locals
            .iter()
            .copied()
            .skip(start_index)
            .collect::<Vec<_>>();
        for local_id in local_ids {
            let local = &mut env.all_locals[local_id];
            assert_eq!(local.scope.source_id(), span.source_id());
            assert!(local.scope.end() <= span.end());
            local.scope = Location::new(local.scope.start(), span.end(), local.scope.source_id());
        }
    }

    /// Builds `effects_unsafe { .. }` from its body: the body's block, typed without effects and
    /// marked so that a source failure raised within it is an effect violation.
    fn effects_unsafe_node(
        &mut self,
        env: &mut TypingEnv,
        node_id: NodeId,
        span: Location,
    ) -> NodeId {
        let kind = match env.ir_arena[node_id].kind.clone() {
            NodeKind::Block(mut block) => {
                block.effects_unsafe = true;
                NodeKind::Block(block)
            }
            _ => NodeKind::Block(b(hir::Block {
                body: b(SVec2::from_vec(vec![node_id])),
                cleanup: Vec::new(),
                effects_unsafe: true,
            })),
        };
        let ty = env.ir_arena[node_id].ty;
        env.ir_arena
            .alloc(hir::Node::new(kind, ty, no_effects(), span))
    }

    fn block_or_cleanup_scope(
        &mut self,
        nodes: Vec<NodeId>,
        cleanup: Vec<LocalDeclId>,
    ) -> NodeKind {
        Self::block(nodes, cleanup)
    }

    /// Construct the unit representation inside the nominally typed expression. The named type
    /// may be generic or have custom `Value` behavior, so it cannot itself type an immediate.
    fn unit_struct_constructor(arena: &mut NodeArena, span: Location) -> NodeKind {
        let unit = arena.alloc(hir::Node::new(
            NodeKind::Immediate(LiteralValue::new_native(())),
            Type::unit(),
            no_effects(),
            span,
        ));
        hir_syn::block([unit])
    }

    fn block(nodes: Vec<NodeId>, cleanup: Vec<LocalDeclId>) -> NodeKind {
        NodeKind::Block(b(hir::Block::new(b(SVec2::from_vec(nodes)), cleanup)))
    }

    fn prepare_value_for_exit(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        exit_local_scope_start: usize,
        span: Location,
    ) -> NodeId {
        let (value, taken_local) =
            self.take_local_value_result(env, value, exit_local_scope_start, span);
        if taken_local.is_some() {
            value
        } else {
            self.materialize_owned_value(env, value, span)
        }
    }

    fn take_local_value_result(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        min_local_decl_index: usize,
        span: Location,
    ) -> (NodeId, Option<LocalDeclId>) {
        let id = match &env.ir_arena[value].kind {
            NodeKind::LoadLocal(load) => load.id,
            _ => return (value, None),
        };
        if id.as_index() < min_local_decl_index {
            return (value, None);
        }
        let local = &env.all_locals[id];
        if !local.owns_storage() && !local.may_own_storage() {
            return (value, None);
        }
        let ty = env.ir_arena[value].ty;
        let effects = env.ir_arena[value].effects.clone();
        let mode = if local.owns_storage() {
            PendingTakeLocalValueMode::MoveOwned
        } else {
            PendingTakeLocalValueMode::Unknown
        };
        let take_node = env.ir_arena.alloc(hir::Node::new(
            NodeKind::TakeLocalValue(hir::TakeLocalValue { id, mode }),
            ty,
            effects,
            span,
        ));
        (take_node, Some(id))
    }

    pub(crate) fn materialize_owned_value(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        span: Location,
    ) -> NodeId {
        // A place an accessor yields, at any depth, is read while that accessor's owner lives.
        // So is one reached through an addressor's place, unless that is a place itself.
        match env.ir_arena[value].kind.clone() {
            NodeKind::WithYielded(mut node) if Self::yields_place(env.ir_arena, node.body) => {
                node.body = self.materialize_owned_value(env, node.body, span);
                let ty = env.ir_arena[value].ty;
                let accessor_effects = env.ir_arena[node.accessor].effects.clone();
                let body_effects = env.ir_arena[node.body].effects.clone();
                let effects = self.make_dependent_effect([&accessor_effects, &body_effects]);
                return env.ir_arena.alloc(hir::Node::new(
                    NodeKind::WithYielded(node),
                    ty,
                    effects,
                    span,
                ));
            }
            NodeKind::WithPlace(mut node)
                if !node_is_place_reference(env.ir_arena, node.body)
                    && Self::yields_place(env.ir_arena, node.body) =>
            {
                node.body = self.materialize_owned_value(env, node.body, span);
                let ty = env.ir_arena[value].ty;
                let place_effects = env.ir_arena[node.place].effects.clone();
                let body_effects = env.ir_arena[node.body].effects.clone();
                let effects = self.make_dependent_effect([&place_effects, &body_effects]);
                return env.ir_arena.alloc(hir::Node::new(
                    NodeKind::WithPlace(node),
                    ty,
                    effects,
                    span,
                ));
            }
            // What its chain opens may be an accessor, once its mode is known.
            NodeKind::PendingArgument(mut node)
                if !node_is_place_reference(env.ir_arena, value)
                    && Self::yields_place(env.ir_arena, node.body) =>
            {
                node.body = self.materialize_owned_value(env, node.body, span);
                let ty = env.ir_arena[value].ty;
                let chain_effects = env.ir_arena[node.chain].effects.clone();
                let body_effects = env.ir_arena[node.body].effects.clone();
                let effects = self.make_dependent_effect([&chain_effects, &body_effects]);
                return env.ir_arena.alloc(hir::Node::new(
                    NodeKind::PendingArgument(node),
                    ty,
                    effects,
                    span,
                ));
            }
            _ => {}
        }

        if !node_is_place_reference(env.ir_arena, value) {
            return value;
        }

        if place_resolution_may_create_temp(env.ir_arena, value) {
            let temp_start_index = env.cur_locals.len();
            let prepared = self.prepare_place_for_consumer(env, value, span);
            let value = self.materialize_owned_stable_place(env, prepared.place, span);
            let ty = env.ir_arena[value].ty;
            let effects = env.ir_arena[value].effects.clone();
            return self.wrap_owned_value_with_temp_drops(
                env,
                temp_start_index,
                prepared.prefix,
                value,
                ty,
                effects,
                span,
            );
        }

        self.materialize_owned_stable_place(env, value, span)
    }

    /// Whether `node_id` gives a place: a place reference, or accessors and addressors around one.
    fn yields_place(arena: &NodeArena, node_id: NodeId) -> bool {
        match &arena[node_id].kind {
            NodeKind::WithYielded(node) => Self::yields_place(arena, node.body),
            NodeKind::WithPlace(node) => Self::yields_place(arena, node.body),
            NodeKind::PendingArgument(node) => Self::yields_place(arena, node.body),
            _ => node_is_place_reference(arena, node_id),
        }
    }

    fn node_is_scoped_place_value(arena: &NodeArena, node_id: NodeId) -> bool {
        match &arena[node_id].kind {
            NodeKind::WithYielded(node) => node_is_place_reference(arena, node.body),
            NodeKind::Block(block) => block
                .tail_node()
                .is_some_and(|node| Self::node_is_scoped_place_value(arena, node)),
            _ => false,
        }
    }

    fn materialize_owned_stable_place(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        span: Location,
    ) -> NodeId {
        let ty = env.ir_arena[value].ty;
        if !ty.is_function() {
            self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                value_trait_id(env),
                vec![ty],
                vec![],
                vec![],
                span,
            ));
        }
        let effects = env.ir_arena[value].effects.clone();
        env.ir_arena.alloc(hir::Node::new(
            NodeKind::CloneValue(hir::CloneValue {
                source: value,
                clone: PendingLocalClone::Unknown,
            }),
            ty,
            effects,
            span,
        ))
    }

    fn prepare_scoped_place_value_for_consumer(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
    ) -> PreparedPlace {
        match &env.ir_arena[place].kind {
            NodeKind::Block(block)
                if block
                    .tail_node()
                    .is_some_and(|tail| Self::node_is_scoped_place_value(env.ir_arena, tail)) =>
            {
                let tail = block.tail_node().expect("checked above");
                let mut prefix = block.body.iter().copied().collect::<Vec<_>>();
                assert_eq!(prefix.pop(), Some(tail));
                for local in block.cleanup.iter().copied() {
                    if !env.cur_locals.contains(&local) {
                        env.cur_locals.push(local);
                    }
                }
                PreparedPlace {
                    prefix,
                    place: tail,
                }
            }
            _ => PreparedPlace {
                prefix: Vec::new(),
                place,
            },
        }
    }

    fn prepare_place_for_consumer(
        &mut self,
        env: &mut TypingEnv,
        place: NodeId,
        span: Location,
    ) -> PreparedPlace {
        match env.ir_arena[place].kind.clone() {
            NodeKind::Project(project) => {
                self.prepare_projection_place(env, place, project.value, span, |value| {
                    NodeKind::Project(HirProject::new(value, project.index))
                })
            }
            NodeKind::FieldAccess(field_access) => {
                self.prepare_projection_place(env, place, field_access.value, span, |value| {
                    NodeKind::FieldAccess(HirFieldAccess::new(
                        value,
                        field_access.field,
                        field_access.field_span,
                        field_access.access_mode,
                        field_access.takes,
                    ))
                })
            }
            NodeKind::StaticApply(mut app) if app.ty.returns_place() => {
                if let Some(base_index) =
                    addressor_place_base_argument_index(env.ir_arena, &app.arguments)
                {
                    let mut prepared = self.prepare_place_base_for_projection(
                        env,
                        app.arguments[base_index].value,
                        span,
                    );
                    app.arguments[base_index].value = prepared.place;
                    prepared.place =
                        self.rebuild_place_node(env, place, NodeKind::StaticApply(app));
                    prepared
                } else {
                    PreparedPlace {
                        prefix: Vec::new(),
                        place,
                    }
                }
            }
            NodeKind::TraitMethodApply(mut app) if app.ty.returns_place() => {
                if let Some(base_index) =
                    addressor_place_base_argument_index(env.ir_arena, &app.arguments)
                {
                    let mut prepared = self.prepare_place_base_for_projection(
                        env,
                        app.arguments[base_index].value,
                        span,
                    );
                    app.arguments[base_index].value = prepared.place;
                    prepared.place =
                        self.rebuild_place_node(env, place, NodeKind::TraitMethodApply(app));
                    prepared
                } else {
                    PreparedPlace {
                        prefix: Vec::new(),
                        place,
                    }
                }
            }
            NodeKind::CallDictionaryFunction(mut call) if call.ty.returns_place() => {
                if let Some(base_index) =
                    addressor_place_base_argument_index(env.ir_arena, &call.arguments)
                {
                    let mut prepared = self.prepare_place_base_for_projection(
                        env,
                        call.arguments[base_index].value,
                        span,
                    );
                    call.arguments[base_index].value = prepared.place;
                    prepared.place =
                        self.rebuild_place_node(env, place, NodeKind::CallDictionaryFunction(call));
                    prepared
                } else {
                    PreparedPlace {
                        prefix: Vec::new(),
                        place,
                    }
                }
            }
            NodeKind::FunctionApply(mut app) if app.ty.returns_place() => {
                if let Some(base_index) =
                    addressor_place_base_argument_index(env.ir_arena, &app.arguments)
                {
                    let mut prepared = self.prepare_place_base_for_projection(
                        env,
                        app.arguments[base_index].value,
                        span,
                    );
                    app.arguments[base_index].value = prepared.place;
                    prepared.place =
                        self.rebuild_place_node(env, place, NodeKind::FunctionApply(app));
                    prepared
                } else {
                    PreparedPlace {
                        prefix: Vec::new(),
                        place,
                    }
                }
            }
            NodeKind::Block(block)
                if block
                    .tail_node()
                    .is_some_and(|tail| node_is_place_reference(env.ir_arena, tail)) =>
            {
                let tail = block.tail_node().expect("checked above");
                let mut prefix = block.body.iter().copied().collect::<Vec<_>>();
                assert_eq!(prefix.pop(), Some(tail));
                for local in block.cleanup {
                    if !env.cur_locals.contains(&local) {
                        env.cur_locals.push(local);
                    }
                }
                PreparedPlace {
                    prefix,
                    place: tail,
                }
            }
            _ => PreparedPlace {
                prefix: Vec::new(),
                place,
            },
        }
    }

    fn prepare_projection_place(
        &mut self,
        env: &mut TypingEnv,
        original: NodeId,
        base: NodeId,
        span: Location,
        make_kind: impl FnOnce(NodeId) -> NodeKind,
    ) -> PreparedPlace {
        let mut prepared = self.prepare_place_base_for_projection(env, base, span);
        prepared.place = self.rebuild_place_node(env, original, make_kind(prepared.place));
        prepared
    }
    fn prepare_place_base_for_projection(
        &mut self,
        env: &mut TypingEnv,
        base: NodeId,
        span: Location,
    ) -> PreparedPlace {
        if node_is_place_reference(env.ir_arena, base) {
            self.prepare_place_for_consumer(env, base, span)
        } else {
            let ty = env.ir_arena[base].ty;
            let (store, load) = self.store_owned_temp(env, base, ty, span, ustr("$place"));
            PreparedPlace {
                prefix: vec![store],
                place: load,
            }
        }
    }

    fn rebuild_place_node(
        &mut self,
        env: &mut TypingEnv,
        original: NodeId,
        kind: NodeKind,
    ) -> NodeId {
        env.ir_arena.alloc(hir::Node::new(
            kind,
            env.ir_arena[original].ty,
            env.ir_arena[original].effects.clone(),
            env.ir_arena[original].span,
        ))
    }

    fn type_needs_semantic_drop(&mut self, env: &mut TypingEnv, ty: Type) -> bool {
        !self.type_has_concrete_trivial_copy_impl(env, ty)
    }

    /// Resolves the scope-exit drop of an owned binding initialized with `value`.
    ///
    /// An immutable binding holds its initializer for its whole lifetime, so drop necessity is
    /// decided from the initializer value (e.g. a literal needs no drop even when its type is not
    /// trivially copyable). A mutable binding can be reassigned an owned value, so its drop is
    /// resolved from its type alone.
    fn unresolved_or_skipped_drop_for_value(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        ty: Type,
        binding_mutable: bool,
        span: Location,
    ) -> PendingLocalDrop {
        let needs_drop = if binding_mutable {
            self.type_needs_semantic_drop(env, ty)
        } else {
            self.node_value_needs_semantic_drop(env, value, ty)
        };
        if needs_drop {
            self.add_value_constraint_for_unknown_drop(value_trait_id(env), ty, span);
            PendingLocalDrop::Unknown
        } else {
            PendingLocalDrop::Resolved(ResolvedLocalDrop::Skip)
        }
    }

    pub(crate) fn set_local_owned_storage_from_value(
        &mut self,
        env: &mut TypingEnv,
        local_id: LocalDeclId,
        value: NodeId,
        ty: Type,
        span: Location,
    ) {
        let owns_storage = !node_is_place_reference(env.ir_arena, value);
        let binding_mutable = env.all_locals[local_id].mut_ty.is_mutable();
        let drop = owns_storage.then(|| {
            self.unresolved_or_skipped_drop_for_value(env, value, ty, binding_mutable, span)
        });

        let local = &mut env.all_locals[local_id];
        if let Some(drop) = drop {
            local.set_owned_storage(drop);
        } else {
            local.set_non_owning_storage();
        }
    }

    /// Requires `Value` for `value`, which leaves what it is in, crossing the open slides from
    /// `from` on, if it needs a drop and is held while a slide that may fail runs.
    fn require_drop_of_value_leaving(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        from: usize,
        span: Location,
    ) {
        let slides = env.open_slides[from..].to_vec();
        self.hold_across(env, value, &slides, span);
    }

    /// Requires `Value` for `value`, which crosses `slides`, if it needs a drop and is held while
    /// one of them that may fail runs. If that is known only once types are solved, the
    /// requirement waits for the facts that tell it, as a value held across that slide.
    fn hold_across(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        slides: &[OpenSlide],
        span: Location,
    ) {
        let fails_if = slides
            .iter()
            .filter_map(|slide| match slide {
                OpenSlide::MayFail { failure, access } => Self::slide_fails_if(*failure, *access),
                OpenSlide::Late { fails_if } => Some(fails_if.clone()),
            })
            .collect::<Vec<_>>();
        if fails_if.is_empty() || !self.value_is_dropped(env, value) {
            return;
        }
        if fails_if.iter().any(Vec::is_empty) {
            let ty = env.ir_arena[value].ty;
            self.add_value_constraint_for_unknown_drop(value_trait_id(env), ty, span);
        } else {
            env.held_values.extend(
                fails_if
                    .into_iter()
                    .map(|fails_if| HeldValue { value, fails_if }),
            );
        }
    }

    /// The facts that tell that the slide of an accessor that `failure` tells may fail for the
    /// member that `access` takes does fail: none if it may whatever member it takes, and
    /// `None` if it cannot.
    fn slide_fails_if(failure: SlideFailure, access: MutType) -> Option<Vec<LateFact>> {
        if failure.by_value == failure.mutable {
            return failure.any().then(Vec::new);
        }
        match access {
            MutType::Resolved(mode) if mode.is_mutable() => failure.mutable.then(Vec::new),
            MutType::Resolved(_) => failure.by_value.then(Vec::new),
            MutType::Variable(_) if failure.mutable => Some(vec![LateFact::Mutable(access)]),
            MutType::Variable(_) => Some(vec![LateFact::ByValue(access)]),
        }
    }

    /// Whether `value` has a value that needs a drop.
    fn value_is_dropped(&mut self, env: &mut TypingEnv, value: NodeId) -> bool {
        let ty = env.ir_arena[value].ty;
        ty != Type::never() && self.node_value_needs_semantic_drop(env, value, ty)
    }

    /// Whether `body` ends with the place of an argument whose access chain is built apart.
    fn ends_with_pending_place(&self, env: &TypingEnv, body: NodeId) -> bool {
        self.pending_places
            .contains(&hir::result_tail(env.ir_arena, body))
    }

    fn add_value_constraint_for_unknown_drop(
        &mut self,
        value_trait_id: TraitId,
        ty: Type,
        span: Location,
    ) {
        if !ty.is_function() {
            self.add_pub_constraint(PubTypeConstraint::new_have_trait(
                value_trait_id,
                vec![ty],
                vec![],
                vec![],
                span,
            ));
        }
    }

    fn node_value_needs_semantic_drop(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        ty: Type,
    ) -> bool {
        use NodeKind::*;

        // A named type may have an explicit `Value` impl whose `drop` is not memberwise,
        // so the structural shortcut below does not apply to it.
        if ty.data().is_named() {
            return self.type_needs_semantic_drop(env, ty);
        }

        // Pre-extract the children we need to recurse into so we can drop the borrow on the arena before the recursive call.
        // Avoids cloning the whole `NodeKind` just to satisfy the borrow checker.
        let children: SmallVec<[NodeId; 4]> = match &env.ir_arena[value].kind {
            Immediate(_) => return false,
            // First-class values can acquire hidden evidence during elaboration. Even when all
            // source captures are trivial, their owned environment still needs reclamation.
            GetFunction(_)
            | GetSubscript(_)
            | GetTraitMethod(_)
            | BuildClosure(_)
            | BuildSubscriptValue(_) => return true,
            // Even a payload made only of trivial leaves can own recursive backing storage.
            Variant(_) => return self.type_needs_semantic_drop(env, ty),
            Block(block) => block.tail_node().into_iter().collect(),
            Tuple(nodes) | Record(nodes) => nodes.iter().copied().collect(),
            _ => return self.type_needs_semantic_drop(env, ty),
        };
        children
            .iter()
            .any(|node| self.node_value_needs_semantic_drop(env, *node, env.ir_arena[*node].ty))
    }

    fn materialize_owned_values(
        &mut self,
        env: &mut TypingEnv,
        values: impl IntoIterator<Item = NodeId>,
        span: Location,
    ) -> Vec<NodeId> {
        values
            .into_iter()
            .map(|value| self.materialize_owned_value(env, value, span))
            .collect()
    }

    fn discard_statement(
        &mut self,
        env: &mut TypingEnv,
        expr: DExprId,
        value: NodeId,
        span: Location,
    ) -> NodeId {
        // Mark the call before drop glue can wrap it in a temporary binding.
        let statement = &env.ast_arena[expr];
        // A written callee or operator has its own span. Implicit calls such as
        // Num::from_int for an integer literal use the whole expression as the callee span.
        if let ExprKind::Apply(call) = &statement.kind
            && !statement.span.is_synthesized()
            && env.ast_arena[call.func].span != statement.span
        {
            env.ir_arena[value].discarded_call = true;
        }
        self.discard_unused_value(env, value, span)
    }

    fn discard_unused_value(
        &mut self,
        env: &mut TypingEnv,
        value: NodeId,
        span: Location,
    ) -> NodeId {
        if !node_is_place_reference(env.ir_arena, value) {
            let ty = env.ir_arena[value].ty;
            if self.node_value_needs_semantic_drop(env, value, ty) {
                let temp_start_index = env.cur_locals.len();
                let (store, _) = self.store_owned_temp(env, value, ty, span, ustr("$discard"));
                let nodes = vec![store];
                let drops = self.cleanup_locals_for_locals(env, temp_start_index);
                env.cur_locals.truncate(temp_start_index);
                let effects = env.ir_arena[value].effects.clone();
                let kind = self.block_or_cleanup_scope(nodes, drops);
                return env
                    .ir_arena
                    .alloc(hir::Node::new(kind, Type::unit(), effects, span));
            }
            return value;
        }

        if place_evaluation_depends_on_addressor_place(env.ir_arena, value) {
            return value;
        }

        let prefix = hir::evaluation_prefix(env.ir_arena, value);
        match prefix.len() {
            0 => env.ir_arena.alloc(hir::Node::new(
                NodeKind::Immediate(LiteralValue::new_native(())),
                Type::unit(),
                no_effects(),
                span,
            )),
            1 => prefix[0],
            _ => {
                let prefix_effects = prefix
                    .iter()
                    .map(|node| &env.ir_arena[*node].effects)
                    .collect::<Vec<_>>();
                let effects = self.make_dependent_effect(prefix_effects);
                env.ir_arena.alloc(hir::Node::new(
                    Self::block(prefix, Vec::new()),
                    Type::unit(),
                    effects,
                    span,
                ))
            }
        }
    }

    pub(crate) fn diverging_prefix_node(
        &mut self,
        env: &mut TypingEnv,
        node_ids: impl IntoIterator<Item = NodeId>,
    ) -> NodeKind {
        // The sequence never completes, so every already-evaluated sub-expression is abandoned.
        // Discard each so owned temporaries run their drop glue before the divergence; the
        // diverging (never-typed) node itself produces no value and is left untouched.
        let nodes = node_ids
            .into_iter()
            .map(|node_id| {
                if env.ir_arena[node_id].ty == Type::never() {
                    node_id
                } else {
                    let span = env.ir_arena[node_id].span;
                    self.discard_unused_value(env, node_id, span)
                }
            })
            .collect();
        Self::block(nodes, Vec::new())
    }

    pub(crate) fn diverging_prefix_result(
        &mut self,
        env: &mut TypingEnv,
        node_ids: impl IntoIterator<Item = NodeId>,
        effects: EffType,
    ) -> (NodeKind, Type, MutType, EffType) {
        (
            self.diverging_prefix_node(env, node_ids),
            Type::never(),
            MutType::constant(),
            effects,
        )
    }

    /// Infers a call to a compiler builtin.
    ///
    /// Requires trusted-source permission independently of `effects_unsafe`.
    fn infer_builtin(
        &mut self,
        env: &mut TypingEnv,
        builtin: Builtin,
        path_span: Location,
        args: &[DExprId],
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        if !env.module_env.allows_unsafe() {
            return Err(
                InternalCompilationError::new_unsafe_feature_use_not_allowed(
                    UnsafeFeature::Function(ustr(builtin.name())),
                    path_span,
                ),
            );
        }
        if args.len() != builtin.arity() {
            return Err(internal_compilation_error!(WrongNumberOfArguments {
                expected: builtin.arity(),
                expected_span: path_span,
                got: args.len(),
                got_span: expr_span,
            }));
        }
        match builtin {
            Builtin::InitPlace => {
                self.infer_init_place(env, args[0], args[1], path_span, expr_span)
            }
        }
    }

    /// Infers `builtin::init_place(place, value)`.
    ///
    /// The destination is an access chain in every intended use — a subscript place such as
    /// `buffer.data->[buffer_slot](i)` — and it must be resolved through the same path an ordinary
    /// assignment uses, with `SubscriptMemberKind::Mut`. Inferring it as a plain expression selects
    /// the subscript's `ref` member instead and the write is then rejected as immutable.
    ///
    /// This builtin retains place-first call-argument evaluation. Its `drop_old: false` becomes
    /// `hir::Assignment`'s `drop: None`. Ordinary access-chain assignment assumes initialized storage;
    /// only its plain-place path consults `assignment_initializes_storage`. This builtin bypasses
    /// destruction even for a dynamically indexed slot, whose initialization state the compiler
    /// cannot establish. That unchecked initialization contract restricts it to std.
    fn infer_init_place(
        &mut self,
        env: &mut TypingEnv,
        place: DExprId,
        value: DExprId,
        sign_span: Location,
        expr_span: Location,
    ) -> Result<(NodeId, MutType), InternalCompilationError> {
        if !Self::is_access_chain_expr(&env.ast_arena[place].kind) {
            // A plain place — a local, or a field of one. Not the intended use, but meaningful and
            // cheaper to support than to reject, and it keeps the builtin's meaning independent of
            // the shape of its destination.
            let (place_id, place_mut) = self.infer_expr(env, place)?;
            let place_span = env.ir_arena[place_id].span;
            self.add_mut_be_at_least_constraint(
                place_mut,
                place_span,
                MutType::mutable(),
                sign_span,
            );
            let place_ty = env.ir_arena[place_id].ty;
            let node_id = self.infer_assign_to_place(
                env, place_id, place_ty, value, sign_span, expr_span, false,
            )?;
            return Ok((node_id, MutType::constant()));
        }
        let chain = self.access_chain_for_expr(env, place);
        self.infer_access_chain_with_body(
            env,
            chain,
            MutType::mutable(),
            expr_span,
            |this, env, place, place_ty, _inside_yielded| {
                Ok((
                    this.infer_assign_to_place(
                        env, place, place_ty, value, sign_span, expr_span, false,
                    )?,
                    Type::unit(),
                ))
            },
        )
    }

    /// Infers a call through a function value.
    ///
    /// An access-chain callee is a place consumer rather than an ordinary read: direct and
    /// addressor-place chains stay borrowed through the call, while a yielded-once chain
    /// materializes its function value before the suspended accessor resumes. In either case
    /// the complete function expression is evaluated before the arguments.
    fn infer_value_apply(
        &mut self,
        env: &mut TypingEnv,
        func: DExprId,
        args: &[DExprId],
        expr_span: Location,
    ) -> Result<(NodeKind, Type, MutType, EffType), InternalCompilationError> {
        let func_span = env.ast_arena[func].span;
        let func_node_id = if Self::is_access_chain_expr(&env.ast_arena[func].kind) {
            let plan = self.access_chain_plan_for_expr(env, func);
            if let ExprKind::FieldAccess(data) = &env.ast_arena[func].kind {
                // Resolve while the lexical scope is available. Projection solving may fail later.
                let suggestion = spelling::callable_definition(env, data.name.0, args.len() + 1)
                    .map(|definition| FunctionCallSuggestion {
                        definition,
                        // A piped argument precedes the receiver in the source.
                        arguments: once(data.expr)
                            .chain(args.iter().copied())
                            .map(|arg| env.ast_arena[arg].span)
                            .collect(),
                    });
                self.field_calls.push(FieldCall {
                    suggestion,
                    name: data.name,
                    callee_span: func_span,
                    call_span: expr_span,
                });
            }
            self.infer_access_chain_callee(env, plan.chain, func_span)
                .map_err(|error| FieldCall::refine(&error, &self.field_calls).unwrap_or(error))?
                .0
        } else {
            self.infer_expr_drop_mut(env, func)?
        };
        let func_effects = env.ir_arena[func_node_id].effects.clone();
        let func_ty = env.ir_arena[func_node_id].ty;
        if func_ty == Type::never() {
            let effects = self.make_dependent_effect([&func_effects]);
            return Ok(self.diverging_prefix_result(env, [func_node_id], effects));
        }
        // A callee of known type tells how it takes each argument. Else each parameter gets
        // a type and a mode of its own, which solving types decides from what the callee
        // turns out to be: an argument tells what it can supply, not how it is taken.
        let known_params = match &*func_ty.data() {
            TypeKind::Function(fn_ty) if fn_ty.args.len() == args.len() => Some(fn_ty.args.clone()),
            _ => None,
        };
        let args_tys =
            known_params.unwrap_or_else(|| self.open_params(args.len(), expr_span, None));
        let modes = args_tys
            .iter()
            .map(|arg_ty| arg_ty.mut_ty)
            .collect::<Vec<_>>();
        let drivers = self.driven_access_chain_args(env, args, modes);
        if drivers.is_empty() {
            let (args_nodes, args_effects, args_diverge) = self.check_args_until_never(
                env,
                args,
                &args_tys,
                &[],
                func_span,
                AccessChainUse::Ordinary,
            )?;
            if args_diverge {
                let nodes = hir::evaluation_prefix(env.ir_arena, func_node_id)
                    .into_iter()
                    .chain(hir::evaluation_prefixes(env.ir_arena, args_nodes))
                    .collect::<Vec<_>>();
                let effects = self.make_dependent_effect([&func_effects, &args_effects]);
                return Ok(self.diverging_prefix_result(env, nodes, effects));
            }
            let temp_start_index = env.cur_locals.len();
            let (function, temp_stores) = self.prepare_function_value(env, func_node_id, expr_span);
            let call = self.build_value_call(
                env,
                func_ty,
                function,
                &func_effects,
                args_nodes,
                args_tys,
                func_span,
                expr_span,
            );
            let (ty, effects) = (call.ty, call.effects.clone());
            let node =
                self.wrap_call_with_prefix_and_temp_drops(env, temp_start_index, temp_stores, call);
            return Ok((node, ty, MutType::constant(), effects));
        }

        // The call is built within the accessors of its access-chain arguments, as a static
        // call is. The function value is evaluated before them: where one of them runs code,
        // a place is bound first, as an argument written before it is.
        let arg_tys = args_tys.clone();
        let call = self.driven_call(
            env,
            DrivenCallKind::Value,
            args,
            &arg_tys,
            func_span,
            &drivers,
            expr_span,
        );
        let build_call = |function: NodeId| -> DrivenCallBuilder<'_> {
            let func_effects = func_effects.clone();
            Box::new(move |this, env, prepared| {
                let (args_nodes, args_effects, diverges) = this.check_args_until_never(
                    env,
                    args,
                    &args_tys,
                    &prepared,
                    func_span,
                    AccessChainUse::Ordinary,
                )?;
                if diverges {
                    let nodes = hir::evaluation_prefixes(env.ir_arena, args_nodes);
                    let node =
                        this.alloc_diverging_prefix_node(env, nodes, args_effects, expr_span);
                    return Ok((node, MutType::constant()));
                }
                let temp_start_index = env.cur_locals.len();
                let call = this.build_value_call(
                    env,
                    func_ty,
                    function,
                    &func_effects,
                    args_nodes,
                    args_tys,
                    func_span,
                    expr_span,
                );
                let (ty, effects) = (call.ty, call.effects.clone());
                let node = this.wrap_call_with_temp_drops(env, temp_start_index, call);
                let node = env
                    .ir_arena
                    .alloc(hir::Node::new(node, ty, effects, expr_span));
                Ok((node, MutType::constant()))
            })
        };
        if call.runs_code() && node_is_place_reference(env.ir_arena, func_node_id) {
            let (node_id, _) = self.bind_place_before_call(
                env,
                func_node_id,
                MutType::constant(),
                func_span,
                |this, env, function| {
                    this.infer_driven_call_from(env, call, 0, Vec::new(), build_call(function))
                },
            )?;
            let node = env.ir_arena[node_id].clone();
            return Ok((node.kind, node.ty, MutType::constant(), node.effects));
        }
        let temp_start_index = env.cur_locals.len();
        let (function, temp_stores) = self.prepare_function_value(env, func_node_id, expr_span);
        let (node_id, _) =
            self.infer_driven_call_from(env, call, 0, Vec::new(), build_call(function))?;
        // The function value is evaluated whatever its arguments do.
        let call = env.ir_arena[node_id].clone();
        let ty = call.ty;
        let effects = self.make_dependent_effect([&func_effects, &call.effects]);
        let call = hir::Node::new(call.kind, ty, effects.clone(), expr_span);
        let node =
            self.wrap_call_with_prefix_and_temp_drops(env, temp_start_index, temp_stores, call);
        Ok((node, ty, MutType::constant(), effects))
    }

    /// Makes the function value of a call usable through the call: a place stays one, and a
    /// value is held in a temporary. What is returned beside it runs before the arguments.
    fn prepare_function_value(
        &mut self,
        env: &mut TypingEnv,
        func_node_id: NodeId,
        span: Location,
    ) -> (NodeId, Vec<NodeId>) {
        if node_is_place_reference(env.ir_arena, func_node_id) {
            let prepared = self.prepare_place_for_consumer(env, func_node_id, span);
            (prepared.place, prepared.prefix)
        } else {
            let (store, load) = self.store_owned_temp(
                env,
                func_node_id,
                env.ir_arena[func_node_id].ty,
                span,
                ustr("$function"),
            );
            (load, vec![store])
        }
    }

    /// Builds the application of the function value `function`, of type `func_ty` and whose
    /// evaluation has `func_effects`, to arguments checked against `args_tys`.
    #[allow(clippy::too_many_arguments)]
    fn build_value_call(
        &mut self,
        env: &mut TypingEnv,
        func_ty: Type,
        function: NodeId,
        func_effects: &EffType,
        mut args_nodes: Vec<NodeId>,
        args_tys: Vec<FnArgType>,
        func_span: Location,
        expr_span: Location,
    ) -> hir::Node {
        let args_effects = self.make_dependent_effect(
            args_nodes
                .iter()
                .map(|node| env.ir_arena[*node].effects.clone())
                .collect::<Vec<_>>(),
        );
        // Preserve known divergence. A fresh supertype of Never would leave an unconstrained
        // result for a call that cannot return. Other results keep their own inference
        // variable, including independent effects for returned callables.
        let (returns_never, abi_args) = match &*func_ty.data() {
            TypeKind::Function(fn_ty) => (fn_ty.ret == Type::never(), Some(fn_ty.args.clone())),
            _ => (false, None),
        };
        let ret_ty = if returns_never {
            Type::never()
        } else {
            self.fresh_type_var_ty()
        };
        let call_effects = self.fresh_effect_var_ty();
        let app_ty = FnType::new(args_tys.clone(), ret_ty, call_effects.clone());
        self.add_sub_type_constraint(
            func_ty,
            func_span,
            Type::function_type(app_ty.clone()),
            expr_span,
        );
        let effects = self.make_dependent_effect([func_effects, &args_effects, &call_effects]);
        let abi_arg_tys = abi_args
            .as_deref()
            .filter(|abi_args| abi_args.len() == args_tys.len())
            .unwrap_or(&args_tys);
        let arguments = self.prepare_value_call_arguments(
            env,
            &mut args_nodes,
            &args_tys,
            abi_arg_tys,
            expr_span,
        );
        let call = NodeKind::FunctionApply(b(hir::FunctionApplication {
            function,
            arguments,
            ty: CallImplType::value(app_ty),
        }));
        hir::Node::new(call, ret_ty, effects, expr_span)
    }

    fn infer_static_apply(
        &mut self,
        env: &mut TypingEnv,
        path: &ast::Path,
        path_span: Location,
        args: &[DExprId],
        expr_span: Location,
        arguments_unnamed: UnnamedArg,
    ) -> Result<(NodeKind, Type, MutType, EffType), InternalCompilationError> {
        use hir::{Node as N, NodeKind as K};
        let args_span =
            || Location::fuse(args.iter().map(|arg| env.ast_arena[*arg].span)).unwrap_or(path_span);
        // Get the function and its type from the environment.
        Ok(
            if let Some(target) = self.prepare_static_call_target(
                env,
                path,
                path_span,
                args.len(),
                args_span(),
                arguments_unnamed,
            )? {
                let drivers = self.driven_access_chain_static_call_args(env, args, &target);
                if !drivers.is_empty() {
                    return self.infer_static_apply_with_driven_access_chain_args(
                        env, target, args, drivers, path_span, expr_span,
                    );
                }
                let (args_node_ids, args_effects, args_diverge) = self.check_args_until_never(
                    env,
                    args,
                    &target.inst_fn_ty.args,
                    &[],
                    path_span,
                    AccessChainUse::Ordinary,
                )?;
                if args_diverge {
                    let nodes = hir::evaluation_prefixes(env.ir_arena, args_node_ids);
                    self.diverging_prefix_result(env, nodes, args_effects)
                } else {
                    if let Some(constraint) = target.have_trait_constraint {
                        self.add_pub_constraint(constraint);
                    }
                    let call = self.build_static_call_from_checked_args(
                        env,
                        StaticCallFromCheckedArgs {
                            callee: target.callee,
                            abi_arg_tys: target.abi_arg_tys,
                            inst_fn_ty: target.inst_fn_ty,
                            result_convention: target.result_convention,
                            inst_data: target.inst_data,
                            args_node_ids,
                            visible_arg_passing: target.visible_arg_passing,
                            result_mut_ty: target.result_mut_ty,
                        },
                        expr_span,
                    );
                    (call.node, call.ty, call.mut_ty, call.effects)
                }
            } else if let Some(type_def) = env.get_type_def(path)? {
                // Retrieve the payload type and the tag, if any.
                let (payload_ty, ty, tag) =
                    self.instantiate_type_def(type_def, expr_span, &env.module_env);
                // Compute the arity from the payload type.
                let payload_tys = if payload_ty == Type::unit() {
                    vec![]
                } else {
                    match &*payload_ty.data() {
                        TypeKind::Tuple(tuple) => tuple.clone(),
                        TypeKind::Record(_) => {
                            return Err(internal_compilation_error!(IsNotCorrectProductType {
                                expected: ProductShape::Record,
                                supplied: ProductShape::Tuple,
                                type_def,
                                what: WhatIsNotAProductType::from_tag(tag),
                                instantiation_span: expr_span,
                            }));
                        }
                        _ => vec![payload_ty],
                    }
                };
                // Validate the number of arguments.
                let arity = payload_tys.len();
                let arg_count = args.len();
                if arity != arg_count {
                    return Err(internal_compilation_error!(WrongNumberOfArguments {
                        expected: arity,
                        expected_span: path_span,
                        got: arg_count,
                        got_span: args_span(),
                    }));
                }
                // Here we know that we have the right number of arguments, validate the types.
                let expected_tys = payload_tys
                    .iter()
                    .map(|ty| FnArgType::new(*ty, MutType::constant()))
                    .collect::<Vec<_>>();
                let (node_ids, effects, diverges) = self.check_args_until_never(
                    env,
                    args,
                    &expected_tys,
                    &[],
                    expr_span,
                    AccessChainUse::Ordinary,
                )?;
                if diverges {
                    self.diverging_prefix_result(env, node_ids, effects)
                } else {
                    let node_ids = self.materialize_owned_values(env, node_ids, expr_span);
                    let inner_kind = if node_ids.is_empty() {
                        if tag.is_some() {
                            K::Immediate(LiteralValue::new_native(()))
                        } else {
                            Self::unit_struct_constructor(env.ir_arena, expr_span)
                        }
                    } else {
                        K::Tuple(b(SVec2::from_vec(node_ids)))
                    };
                    let node = if let Some(tag) = tag {
                        self.add_variant_construction_constraints(ty, tag, payload_ty, expr_span);
                        let inner_node_id = env.ir_arena.alloc(N::new(
                            inner_kind,
                            payload_ty,
                            effects.clone(),
                            expr_span,
                        ));
                        K::Variant(HirVariant::new(tag, inner_node_id))
                    } else {
                        inner_kind
                    };
                    (node, ty, MutType::constant(), effects)
                }
            } else {
                let tag =
                    implicit_variant_tag(env, path, path_span, IdentifierUse::Call(args.len()))?;
                // If it is not a known function or trait or type def, assume it to be a variant constructor.
                let (payload_node_ids, payload_types, effects, diverges) =
                    self.infer_exprs_drop_mut_until_never(env, args)?;
                if diverges {
                    self.diverging_prefix_result(env, payload_node_ids, effects)
                } else {
                    let payload_node_ids =
                        self.materialize_owned_values(env, payload_node_ids, expr_span);
                    let (payload_ty, payload_node_id) = match payload_node_ids.len() {
                        0 => (
                            Type::unit(),
                            env.ir_arena.alloc(N::new(
                                K::Immediate(LiteralValue::new_native(())),
                                Type::unit(),
                                no_effects(),
                                path_span,
                            )),
                        ),
                        _ => {
                            let payload_ty = Type::tuple(payload_types);
                            let payload_span = Location::fuse(
                                payload_node_ids.iter().map(|id| env.ir_arena[*id].span),
                            )
                            .unwrap();
                            let node = K::Tuple(b(SVec2::from_vec(payload_node_ids)));
                            let payload_node_id = env.ir_arena.alloc(N::new(
                                node,
                                payload_ty,
                                effects.clone(),
                                payload_span,
                            ));
                            (payload_ty, payload_node_id)
                        }
                    };
                    // Create a fresh type and add a constraint for that type to include this variant.
                    let variant_ty = self.fresh_type_var_ty();
                    let payload_span = env.ir_arena[payload_node_id].span;
                    self.add_variant_construction_constraints(
                        variant_ty,
                        tag,
                        payload_ty,
                        payload_span,
                    );
                    self.ty_constraints.push(TypeConstraint::Pub(
                        PubTypeConstraint::new_type_has_variant(
                            variant_ty,
                            expr_span,
                            tag,
                            payload_ty,
                            payload_span,
                        ),
                    ));
                    let node = K::Variant(HirVariant::new(tag, payload_node_id));
                    (node, variant_ty, MutType::constant(), effects)
                }
            },
        )
    }

    fn infer_exprs_drop_mut_until_never(
        &mut self,
        env: &mut TypingEnv,
        exprs: &[DExprId],
    ) -> Result<(Vec<NodeId>, Vec<Type>, EffType, bool), InternalCompilationError> {
        let mut nodes = Vec::with_capacity(exprs.len());
        let mut tys = Vec::with_capacity(exprs.len());
        let mut effects = Vec::with_capacity(exprs.len());
        let mut diverges = false;
        for (index, expr) in exprs.iter().enumerate() {
            let yield_count_before = env
                .yield_context
                .as_ref()
                .map_or(0, |ctx| ctx.yielded_nodes.len());
            let node_id = self.infer_expr_drop_mut(env, *expr)?;
            let ty = env.ir_arena[node_id].ty;
            let expr_effects = env.ir_arena[node_id].effects.clone();
            nodes.push(node_id);
            tys.push(ty);
            effects.push(expr_effects);
            if ty == Type::never() {
                let contains_new_yield = env
                    .yield_context
                    .as_ref()
                    .is_some_and(|ctx| ctx.yielded_nodes.len() > yield_count_before);
                if contains_new_yield {
                    continue;
                }
                diverges = true;
                if let Some(location) = Location::fuse(
                    exprs
                        .iter()
                        .skip(index + 1)
                        .map(|expr| env.ast_arena[*expr].span)
                        .filter(|location| !location.is_synthesized()),
                ) {
                    env.warnings
                        .push(CompilationWarning::unreachable_code(location));
                }
                break;
            }
        }
        let combined_effects = self.make_dependent_effect(&effects);
        Ok((nodes, tys, combined_effects, diverges))
    }

    fn infer_record(
        &mut self,
        env: &mut TypingEnv,
        fields: &[&RecordField<Desugared>],
    ) -> Result<(NodeKind, Type, EffType), InternalCompilationError> {
        // Anonymous records and structural variant payloads introduce their own fields.
        for (name, _) in fields {
            check_name(*name, NameKind::Field, env.warnings);
        }
        let exprs = fields.iter().map(|(_, expr)| *expr).collect::<Vec<_>>();
        let (node_ids, types, effects, diverges) =
            self.infer_exprs_drop_mut_until_never(env, &exprs)?;
        if diverges {
            let payload_node = self.diverging_prefix_node(env, node_ids);
            Ok((payload_node, Type::never(), effects))
        } else {
            let span = Location::fuse(fields.iter().map(|(_, expr)| env.ast_arena[*expr].span))
                .unwrap_or_else(Location::new_synthesized);
            let node_ids = self.materialize_owned_values(env, node_ids, span);
            let payload_ty = fields_to_record_type(fields, types);
            let payload_node = NodeKind::Record(b(SVec2::from_vec(node_ids)));
            Ok((payload_node, payload_ty, effects))
        }
    }

    // fn infer_exprs_drop_mut_zipped(
    //     &mut self,
    //     env: &mut TypingEnv,
    //     exprs: &[DExprId],
    // ) -> Result<(Vec<(hir::Node, Type)>, EffType), InternalCompilationError> {
    //     let mut effects = Vec::with_capacity(exprs.len());
    //     let nodes_and_tys = exprs
    //         .iter()
    //         .map(|arg| {
    //             let node = self.infer_expr_drop_mut(env, *arg)?;
    //             let ty = node.ty;
    //             effects.push(node.effects.clone());
    //             Ok::<(hir::Node, Type), InternalCompilationError>((node, ty))
    //         })
    //         .collect::<Result<Vec<_>, _>>()?;

    //     let combined_effects = self.make_dependent_effect(&effects);
    //     Ok((nodes_and_tys, combined_effects))
    // }

    fn check_and_sort_record_fields(
        fields: &RecordFields<Desugared>,
        constructor_span: Location,
        ctx: DuplicatedFieldContext,
    ) -> Result<Vec<&RecordField<Desugared>>, InternalCompilationError> {
        // Check that all fields are unique.
        let mut names_seen = FxHashMap::default();
        for ((name, span), _) in fields.iter() {
            if let Some(prev_span) = names_seen.insert(name, span) {
                return Err(internal_compilation_error!(DuplicatedField {
                    first_occurrence: *prev_span,
                    second_occurrence: *span,
                    constructor_span,
                    ctx,
                }));
            }
        }
        // Reorder the names, the types and the nodes to have fields sorted by name.
        let mut fields = fields.iter().collect::<Vec<_>>();
        fields.sort_by_key(|(name_a, _)| name_a.0);
        Ok(fields)
    }

    /// Checks the arguments `args` against `arg_tys`, in order, until one diverges. Those in
    /// `prepared` were inferred before: what is left of their check is done here. Gives the
    /// nodes of the arguments, their effects, and whether one diverges. `chain_use` is that of
    /// the chain that they are the arguments of an access of.
    fn check_args_until_never(
        &mut self,
        env: &mut TypingEnv,
        args: &[DExprId],
        arg_tys: &[FnArgType],
        prepared: &[PreparedDrivenArg],
        expected_span: Location,
        chain_use: AccessChainUse,
    ) -> Result<(Vec<NodeId>, EffType, bool), InternalCompilationError> {
        let mut node_ids = Vec::with_capacity(args.len());
        let mut effects = Vec::with_capacity(args.len());
        let mut diverges = false;
        for (index, (arg, arg_ty)) in args.iter().zip(arg_tys).enumerate() {
            let node_id = match prepared
                .iter()
                .find(|prepared| prepared.index.as_index() == index)
            {
                Some(prepared) => {
                    let span = env.ir_arena[prepared.node].span;
                    if let PreparedCheck::Type | PreparedCheck::TypeAndMutability(_) =
                        prepared.check
                    {
                        self.add_argument_type_constraint(
                            prepared.ty,
                            span,
                            arg_ty.ty,
                            arg_ty.mut_ty,
                            expected_span,
                        );
                    }
                    if let PreparedCheck::TypeAndMutability(mut_ty) = prepared.check {
                        self.add_mut_be_at_least_constraint(
                            mut_ty,
                            span,
                            arg_ty.mut_ty,
                            expected_span,
                        );
                    }
                    prepared.node
                }
                None => self.check_argument(env, *arg, *arg_ty, expected_span, chain_use)?,
            };
            let ty = env.ir_arena[node_id].ty;
            let expr_effects = env.ir_arena[node_id].effects.clone();
            node_ids.push(node_id);
            effects.push(expr_effects);
            if ty == Type::never() {
                diverges = true;
                break;
            }
        }
        let combined_effects = self.make_dependent_effect(&effects);
        Ok((node_ids, combined_effects, diverges))
    }

    /// Checks `arg`, an argument of a call or of an access of a chain built for `chain_use`.
    fn check_argument(
        &mut self,
        env: &mut TypingEnv,
        arg: DExprId,
        arg_ty: FnArgType,
        expected_span: Location,
        chain_use: AccessChainUse,
    ) -> Result<NodeId, InternalCompilationError> {
        if Self::is_access_chain_expr(&env.ast_arena[arg].kind) {
            return self.check_access_chain(
                env,
                arg,
                arg_ty.ty,
                arg_ty.mut_ty,
                expected_span,
                chain_use.of_argument(arg_ty.mut_ty),
            );
        }
        self.check_expr(env, arg, arg_ty.ty, arg_ty.mut_ty, expected_span)
    }

    fn check_access_chain(
        &mut self,
        env: &mut TypingEnv,
        expr_id: DExprId,
        expected_ty: Type,
        expected_mut: MutType,
        expected_span: Location,
        chain_use: AccessChainUse,
    ) -> Result<NodeId, InternalCompilationError> {
        let expr_span = env.ast_arena[expr_id].span;
        let chain = self.access_chain_for_expr(env, expr_id);
        let (node_id, actual_mut) = self.infer_access_chain_for_use(
            env,
            chain,
            expected_mut,
            chain_use,
            expr_span,
            |_, _, place, place_ty, _inside_yielded| Ok((place, place_ty)),
        )?;
        let node_ty = env.ir_arena[node_id].ty;
        self.add_argument_type_constraint(
            node_ty,
            expr_span,
            expected_ty,
            expected_mut,
            expected_span,
        );
        self.add_mut_be_at_least_constraint(actual_mut, expr_span, expected_mut, expected_span);
        Ok(node_id)
    }

    pub fn check_expr(
        &mut self,
        env: &mut TypingEnv,
        expr_id: DExprId,
        expected_ty: Type,
        expected_mut: MutType,
        expected_span: Location,
    ) -> Result<NodeId, InternalCompilationError> {
        let expr = &env.ast_arena[expr_id];
        let expr_span = expr.span;
        use ExprKind::*;

        // Literal of correct type, we are good
        if let Literal(value, ty) = &expr.kind
            && *ty == expected_ty
        {
            let (node, actual_mut) = self.infer_literal_expr(env, value.clone(), *ty, expr_span)?;
            self.add_mut_be_at_least_constraint(actual_mut, expr_span, expected_mut, expected_span);
            return Ok(node);
        }

        // Functions abstraction
        if let Abstract(data) = &expr.kind {
            let ty_data = expected_ty.data();
            if let TypeKind::Function(fn_ty) = &*ty_data {
                let fn_ty = fn_ty.clone();
                drop(ty_data);
                let (node_id, node_ty, actual_mut, _) =
                    self.infer_abstract(env, &data.args, data.body, Some(*fn_ty), expr_span)?;
                self.add_argument_type_constraint(
                    node_ty,
                    expr_span,
                    expected_ty,
                    expected_mut,
                    expected_span,
                );
                self.add_mut_be_at_least_constraint(
                    actual_mut,
                    expr_span,
                    expected_mut,
                    expected_span,
                );
                return Ok(node_id);
            }
        }

        if Self::is_access_chain_expr(&expr.kind) {
            return self.check_access_chain(
                env,
                expr_id,
                expected_ty,
                expected_mut,
                expected_span,
                AccessChainUse::Ordinary,
            );
        }

        // Other cases, infer and add constraints
        let (node_id, actual_mut) = self.infer_expr(env, expr_id)?;
        let node_ty = env.ir_arena[node_id].ty;
        self.add_argument_type_constraint(
            node_ty,
            expr_span,
            expected_ty,
            expected_mut,
            expected_span,
        );
        self.add_mut_be_at_least_constraint(actual_mut, expr_span, expected_mut, expected_span);
        Ok(node_id)
    }

    pub fn log_debug_constraints(&self, module_env: ModuleEnv) {
        if !log::log_enabled!(log::Level::Trace) {
            return;
        }
        if self.ty_constraints.is_empty() {
            log::trace!("No type constraints before unification.");
        } else {
            log::trace!("Type constraints before unification:");
            for constraint in &self.ty_constraints {
                log::trace!("  {}", constraint.format_with(&module_env));
            }
        }
        if self.mut_constraints.is_empty() {
            log::trace!("No mutability constraints before unification.");
        } else {
            log::trace!("Mutability constraints before unification:");
            for constraint in &self.mut_constraints {
                log::trace!("  {constraint}");
            }
        }
    }

    #[allow(dead_code)]
    fn log_debug_effect_constraints(&mut self) {
        self.effects.log_debug_constraints();
    }

    /// Constrains the type `ty` of the place that a subscript member gives, by `yield` or by
    /// returning it, to the member's result type `expected`. Through a `mutable` place, the
    /// caller may replace the stored value, so its type must be exactly the result type, the
    /// conventions and effects of nested subscripts and callables included; a read-only place
    /// may only differ in the effects of the callables it holds, which may be fewer.
    fn add_given_place_constraint(
        &mut self,
        ty: Type,
        span: Location,
        expected: Type,
        expected_span: Location,
        mutable: bool,
    ) {
        if !mutable {
            self.add_same_type_with_sub_effects_constraint(ty, span, expected, expected_span);
        } else if ty != expected {
            self.ty_constraints.push(TypeConstraint::SameType {
                current: ty,
                current_span: span,
                expected,
                expected_span,
            });
        }
    }

    pub(crate) fn add_same_type_with_sub_effects_constraint(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) {
        if current == expected {
            return;
        }
        self.ty_constraints
            .push(TypeConstraint::SameTypeWithSubEffects {
                current,
                current_span,
                expected,
                expected_span,
            });
    }

    /// An argument may be read by the callee, and may be replaced when its
    /// parameter is mutable. Express that read/write contract using the existing
    /// function relation so unresolved mutability is decided by its own solver.
    fn add_argument_type_constraint(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_mut: MutType,
        expected_span: Location,
    ) {
        if current == Type::never() {
            return;
        }
        if expected_mut == MutType::constant() {
            self.add_sub_type_constraint(current, current_span, expected, expected_span);
        } else {
            let consumer = Type::function_type(FnType::new(
                vec![FnArgType::new(expected, expected_mut)],
                Type::unit(),
                no_effects(),
            ));
            let place = Type::function_type(FnType::new(
                vec![FnArgType::new(current, MutType::mutable())],
                Type::unit(),
                no_effects(),
            ));
            self.add_sub_type_constraint(consumer, expected_span, place, current_span);
        }
    }

    pub(crate) fn add_sub_type_constraint(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) {
        if current == expected {
            return;
        }
        self.ty_constraints.push(TypeConstraint::SubType {
            current,
            current_span,
            expected,
            expected_span,
        });
    }

    fn add_same_mut_constraint(
        &mut self,
        current: MutType,
        current_span: Location,
        expected: MutType,
        expected_span: Location,
    ) {
        if current == expected {
            return;
        }
        self.mut_constraints.push(MutConstraint::SameMut {
            current,
            current_span,
            expected,
            expected_span,
        });
    }

    /// The parameters of a callee whose type is not known where it is called with `count`
    /// arguments, at `call_span`: each has a type and a mode of its own, which solving types
    /// decides from what the callee turns out to be.
    fn open_params(
        &mut self,
        count: usize,
        call_span: Location,
        subscript: Option<AccessedSubscript>,
    ) -> Vec<FnArgType> {
        (0..count)
            .map(|argument| {
                let argument = ArgumentId::from_index(argument);
                let receiver_of = subscript.filter(|_| argument == ArgumentId::RECEIVER);
                let mode = self.open_mode(argument, call_span, receiver_of);
                FnArgType::new(self.fresh_type_var_ty(), mode)
            })
            .collect()
    }

    /// The open mode of the argument `argument` of the call at `call_span`, the receiver of
    /// `receiver_of` if given, see [`Self::open_modes`].
    fn open_mode(
        &mut self,
        argument: ArgumentId,
        call_span: Location,
        receiver_of: Option<AccessedSubscript>,
    ) -> MutType {
        let mode = self.fresh_mut_var();
        self.open_modes.push(OpenMode {
            mode,
            call_span,
            argument,
            receiver_of,
        });
        MutType::variable(mode)
    }

    fn add_mut_be_at_least_constraint(
        &mut self,
        current: MutType,
        current_span: Location,
        target: MutType,
        reason_span: Location,
    ) {
        if target == MutType::constant() {
            // everything has at least constant mutability
            return;
        }
        if current == MutType::mutable() {
            // mutable can be used for all cases
            return;
        }
        self.mut_constraints.push(MutConstraint::MutBeAtLeast {
            current,
            current_span,
            target,
            reason_span,
        });
    }

    pub(crate) fn add_same_effect_constraint(
        &mut self,
        current: &EffType,
        current_span: Location,
        expected: &EffType,
        expected_span: Location,
    ) {
        if current == expected {
            return;
        }
        self.effects
            .add_same_constraint(current, current_span, expected, expected_span);
    }

    pub(crate) fn add_effect_inclusion_constraint_with_origin(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        self.effects.add_effect_inclusion_with_origin(
            current,
            current_span,
            target,
            target_span,
            origin,
        )
    }

    /// Add a constraint that the function type `current` is a subtype of `expected`, except for
    /// their own effects, which the caller relates: parameters are contravariant and the return
    /// type covariant. They must have the same number of arguments.
    pub(crate) fn add_fn_subtype_constraint_without_effects(
        &mut self,
        current: &FnType,
        current_span: Location,
        expected: &FnType,
        expected_span: Location,
    ) {
        for (current_arg, expected_arg) in current.args.iter().zip(expected.args.iter()) {
            self.add_sub_type_constraint(
                expected_arg.ty,
                expected_span,
                current_arg.ty,
                current_span,
            );
            // A mutable argument is also written back, so its type is invariant. One of the two
            // signatures is declared, so its mutability is known; the same-mutability constraint
            // below makes the other one match it.
            debug_assert!(
                !expected_arg.mut_ty.is_variable() || !current_arg.mut_ty.is_variable(),
                "neither signature declares the mutability of an argument"
            );
            if expected_arg.mut_ty.is_mutable() || current_arg.mut_ty.is_mutable() {
                self.add_sub_type_constraint(
                    current_arg.ty,
                    current_span,
                    expected_arg.ty,
                    expected_span,
                );
            }
            self.add_same_mut_constraint(
                current_arg.mut_ty,
                current_span,
                expected_arg.mut_ty,
                expected_span,
            );
        }
        self.add_sub_type_constraint(current.ret, current_span, expected.ret, expected_span);
    }

    /// Make a new effect depending on the given effects
    pub fn make_dependent_effect<T: Borrow<EffType> + Clone>(
        &mut self,
        deps: impl AsRef<[T]>,
    ) -> EffType {
        self.effects.make_dependent_effect(deps)
    }

    /// Make the two effects equal and fuse their dependencies
    pub fn unify_effects(
        &mut self,
        eff1: &EffType,
        eff2: &EffType,
        span: Location,
    ) -> Result<EffType, InternalCompilationError> {
        self.effects.unify_effects(eff1, eff2, span)
    }

    pub fn unify(
        self,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<UnifiedTypeInference, InternalCompilationError> {
        UnifiedTypeInference::unify_type_inference(self, trait_solver, arena)
    }
}

/// Instantiates written types: a generic by `explicit_subst`, and each hole by an unknown of its
/// own, which is one unknown wherever the written types mapped by this mapper repeat the hole.
#[derive(new)]
pub struct AnnotationTypeMapper<'a, 'b> {
    ty_inf: &'a mut TypeInference,
    explicit_subst: Option<&'b InstSubst>,
    #[new(default)]
    holes: FxHashMap<TypeVar, Type>,
    #[new(default)]
    effect_holes: FxHashMap<EffectVar, EffectVar>,
}
impl TypeMapper for AnnotationTypeMapper<'_, '_> {
    fn map_type(&mut self, ty: Type) -> Type {
        let var = { ty.data().as_variable().copied() };
        if let Some(var) = var {
            if let Some(ty) = self
                .explicit_subst
                .and_then(|explicit_subst| explicit_subst.0.get(&var))
            {
                *ty
            } else {
                let ty_inf = &mut *self.ty_inf;
                *self
                    .holes
                    .entry(var)
                    .or_insert_with(|| ty_inf.fresh_type_var_ty())
            }
        } else {
            ty
        }
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        if mut_ty.is_variable() {
            self.ty_inf.fresh_mut_var_ty()
        } else {
            mut_ty
        }
    }

    fn map_effect_type(&mut self, eff_ty: &EffType) -> EffType {
        let mut result = EffType::empty();
        for effect in eff_ty.iter() {
            if let Effect::Variable(var) = effect {
                if let Some(eff) = self
                    .explicit_subst
                    .and_then(|explicit_subst| explicit_subst.1.get(&var))
                {
                    result.extend(eff);
                } else {
                    let ty_inf = &mut *self.ty_inf;
                    let fresh = *self
                        .effect_holes
                        .entry(var)
                        .or_insert_with(|| ty_inf.fresh_effect_var());
                    result.insert(Effect::Variable(fresh));
                }
            } else {
                result.insert(effect);
            }
        }
        result
    }

    fn affects_type(&mut self, ty: Type) -> bool {
        // The mapper only acts on variables (type, mutability, or effect),
        // so a fully concrete type is unchanged.
        !ty.is_constant()
    }
}

fn node_contains_any_yield(arena: &NodeArena, node_id: NodeId, yield_nodes: &[NodeId]) -> bool {
    yield_nodes.contains(&node_id)
        || arena[node_id]
            .kind
            .child_node_ids()
            .into_iter()
            .any(|child| node_contains_any_yield(arena, child, yield_nodes))
}

fn collect_free_variables(
    expr_id: DExprId,
    arena: &DExprArena,
    bound: &mut Vec<FxHashSet<ustr::Ustr>>,
    free: &mut FxHashSet<ustr::Ustr>,
) {
    let expr = &arena[expr_id];
    use ExprKind::*;
    match &expr.kind {
        Identifier(path) => {
            if let [(name, _)] = &path.segments[..] {
                let is_bound = bound.iter().rev().any(|scope| scope.contains(name));
                if !is_bound {
                    free.insert(*name);
                }
            }
        }
        Let(data) => {
            collect_free_variables(data.expr, arena, bound, free);
            if let Some(scope) = bound.last_mut() {
                scope.insert(data.pattern.kind.name.0);
            }
        }
        PatternConstraint(data) => collect_free_variables(data.expr, arena, bound, free),
        EffectsUnsafe(expr) => collect_free_variables(*expr, arena, bound, free),
        Abstract(data) => {
            let mut scope = FxHashSet::default();
            for (arg, _) in &data.args {
                scope.insert(*arg);
            }
            bound.push(scope);
            collect_free_variables(data.body, arena, bound, free);
            bound.pop();
        }
        Block(exprs) => {
            bound.push(FxHashSet::default());
            for expr in exprs {
                collect_free_variables(*expr, arena, bound, free);
            }
            bound.pop();
        }
        Match(data) => {
            collect_free_variables(data.cond_expr, arena, bound, free);
            for (pattern, body) in &data.alternatives {
                let mut scope = FxHashSet::default();
                collect_pattern_vars(pattern, &mut scope);
                bound.push(scope);
                collect_free_variables(*body, arena, bound, free);
                bound.pop();
            }
            if let Some(default) = &data.default {
                collect_free_variables(*default, arena, bound, free);
            }
        }
        ForLoop(_) => {
            // For loops are desugared before type inference
            unreachable!("ForLoop should be desugared")
        }
        Apply(data) => {
            collect_free_variables(data.func, arena, bound, free);
            for arg in &data.args {
                collect_free_variables(*arg, arena, bound, free);
            }
        }
        NamedSubscript(data) => {
            collect_free_variables(data.receiver, arena, bound, free);
            for arg in &data.args {
                collect_free_variables(*arg, arena, bound, free);
            }
        }
        Assign(data) => {
            collect_free_variables(data.place, arena, bound, free);
            collect_free_variables(data.value, arena, bound, free);
        }
        AssignOp(data) => {
            collect_free_variables(data.place, arena, bound, free);
            collect_free_variables(data.value, arena, bound, free);
        }
        Tuple(args) | Array(args) => {
            for arg in args {
                collect_free_variables(*arg, arena, bound, free);
            }
        }
        SetLiteral(_) | MapLiteral(_) => {
            unreachable!("collection literals should be desugared before free-variable analysis")
        }
        Project(data) => collect_free_variables(data.expr, arena, bound, free),
        FieldAccess(data) => collect_free_variables(data.expr, arena, bound, free),
        TypeAscription(data) => collect_free_variables(data.expr, arena, bound, free),
        Return(expr) => {
            collect_free_variables(*expr, arena, bound, free);
        }
        Yield(expr) => {
            collect_free_variables(*expr, arena, bound, free);
        }
        Loop(data) => {
            collect_free_variables(data.body, arena, bound, free);
        }
        Break(data) => {
            if let Some(value) = data.value {
                collect_free_variables(value, arena, bound, free);
            }
        }
        Record(fields) => {
            for (_, expr) in fields {
                collect_free_variables(*expr, arena, bound, free);
            }
        }
        StructLiteral(data) => {
            for (_, expr) in &data.fields {
                collect_free_variables(*expr, arena, bound, free);
            }
        }
        Index(data) => {
            collect_free_variables(data.array, arena, bound, free);
            collect_free_variables(data.index, arena, bound, free);
        }
        Literal(_, _)
        | FormattedString(_)
        | PropertyPath(_)
        | TraitAssociatedConst(_)
        | Continue(_)
        | Error => {}
    }
}

fn place_evaluation_depends_on_addressor_place(arena: &NodeArena, node_id: NodeId) -> bool {
    use NodeKind::*;

    match &arena[node_id].kind {
        FunctionApply(app) => app.ty.returns_place(),
        StaticApply(app) => app.ty.returns_place(),
        TraitMethodApply(app) => app.ty.returns_place(),
        CallDictionaryFunction(call) => call.ty.returns_place(),
        Project(project) => place_evaluation_depends_on_addressor_place(arena, project.value),
        FieldAccess(field_access) => {
            place_evaluation_depends_on_addressor_place(arena, field_access.value)
        }
        Block(block) => block
            .body
            .last()
            .is_some_and(|node| place_evaluation_depends_on_addressor_place(arena, *node)),
        _ => false,
    }
}

fn place_evaluation_depends_on_projection_place(arena: &NodeArena, node_id: NodeId) -> bool {
    use NodeKind::*;

    match &arena[node_id].kind {
        Project(_) | FieldAccess(_) => true,
        Block(block) => block
            .body
            .last()
            .is_some_and(|node| place_evaluation_depends_on_projection_place(arena, *node)),
        WithPlace(node) => place_evaluation_depends_on_projection_place(arena, node.body),
        _ => false,
    }
}

/// A compiler builtin: recognized by path, ahead of ordinary function resolution.
///
/// **A builtin is not a function.** It has no declared signature, no body, and no entry in any
/// module's table, and that is the point rather than a shortcut. `init_place`'s destination is
/// storage holding no value yet, and no argument type we can write down means that: `&mut T`
/// promises an initialized `T`, which is exactly the promise the caller is breaking, so a signature
/// would be a lie the optimizer is entitled to believe. Rust takes `*mut T` in `ptr::write` for this
/// reason, and needs `MaybeUninit<T>` besides; Zig's `@memcpy` has no Zig-expressible type at all.
/// Checking a builtin ad hoc costs nothing, because there is no signature to reconcile.
///
/// They live under a reserved path rather than behind a keyword so that adding one burns no
/// identifier and needs no grammar change — `std` is already reserved, so `builtin` is a name inside
/// it. Bare `init` would not have been available anyway: std's own `fold(seq, init, f)` takes it as a
/// parameter name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Builtin {
    /// `builtin::init_place(place, value)` — clone `value` into `place`, whose storage holds nothing.
    ///
    /// Assignment minus the drop of the old value, which is the whole of it: `hir::Assignment`
    /// already carries a `drop` that is `None` "only when the destination storage is uninitialized",
    /// and `emit_mir` already skips the drop in that case. So this needs no node of its own, and
    /// both the HIR and the MIR paths execute it without knowing it exists.
    ///
    /// It exists so that a container can initialize a slot it just allocated **in MIR** rather than
    /// inside a native holding a runtime dictionary. A native that clones through a dictionary is
    /// opaque to substitution, so specializing its caller cannot turn the clone into a `memcpy`;
    /// with the clone expressed here, it can. Hence the invariant this serves: a native may take a
    /// dictionary to dispatch, never to clone or drop.
    InitPlace,
}

impl Builtin {
    /// The name to report it by, which is the path a user would have written.
    fn name(self) -> &'static str {
        match self {
            Self::InitPlace => "builtin::init_place",
        }
    }

    /// How many arguments it takes.
    fn arity(self) -> usize {
        match self {
            Self::InitPlace => 2,
        }
    }
}

/// The builtin `path` names, if it names one.
///
/// Matched on the whole path rather than the last segment, so an ordinary function called
/// `init_place` is unaffected, and a `builtin` module a user happens to define shadows nothing —
/// there is no such module for it to collide with.
fn builtin_for_path(path: &ast::Path) -> Option<Builtin> {
    match &path.segments[..] {
        [(namespace, _), (name, _)] if namespace.as_str() == "builtin" => match name.as_str() {
            "init_place" => Some(Builtin::InitPlace),
            _ => None,
        },
        _ => None,
    }
}

// No compiler path currently sets InitializeStorage: source assignments overwrite. Retain this
// hook for the reserved public/serialized local metadata; builtin::init_place bypasses it.
fn assignment_initializes_storage(
    arena: &NodeArena,
    place_id: NodeId,
    env: &TypingEnv<'_>,
) -> bool {
    use NodeKind::*;

    match &arena[place_id].kind {
        LoadLocal(load) => {
            env.all_locals[load.id].assignment_mode == LocalAssignmentMode::InitializeStorage
        }
        Project(project) => assignment_initializes_storage(arena, project.value, env),
        FieldAccess(field_access) => assignment_initializes_storage(arena, field_access.value, env),
        _ => false,
    }
}

impl TypeInference {
    /// Whether the concrete `ty` is structurally `TrivialCopy`. Cached per
    /// inference pass to avoid recloning module metadata on every probe.
    pub(super) fn type_has_concrete_trivial_copy_impl(
        &mut self,
        env: &mut TypingEnv<'_>,
        ty: Type,
    ) -> bool {
        if !ty.is_constant() {
            return false;
        }
        if let Some(&cached) = self.trivial_copy_cache.get(&ty) {
            return cached;
        }
        let mut trait_solver =
            TraitSolverProbe::from_module(env.module_env.current, env.module_env.modules);
        let result = trait_solver.concrete_type_is_trivial_copy(ty);
        self.trivial_copy_cache.insert(ty, result);
        result
    }
}

fn visible_arg_passing_from_runtime<'a>(
    runtime_arg_passing: Option<&'a [ArgConvention]>,
    inst_data: &hir::FnInstData,
    visible_arg_count: usize,
) -> Option<&'a [ArgConvention]> {
    let runtime_arg_passing = runtime_arg_passing?;
    let hidden_dict_arg_count = inst_data.dicts_req.len();
    if hidden_dict_arg_count == 0 {
        Some(runtime_arg_passing)
    } else {
        assert_eq!(
            runtime_arg_passing.len(),
            hidden_dict_arg_count + visible_arg_count,
            "runtime argument passing should contain hidden evidence followed by visible arguments"
        );
        Some(&runtime_arg_passing[hidden_dict_arg_count..])
    }
}

fn collect_pattern_vars(pattern: &Pattern, bound: &mut FxHashSet<ustr::Ustr>) {
    use PatternKind::*;
    if let Variant { vars, .. } = &pattern.kind {
        for var in vars {
            if let PatternVar::Named((name, _)) = var {
                bound.insert(*name);
            }
        }
    }
}

fn property_to_fn_path(
    path: &ast::Path,
    variable: &str,
    access: PropertyAccess,
    span: Location,
    env: &TypingEnv,
) -> Result<ast::Path, InternalCompilationError> {
    let (scope, mod_path) = path.segments.split_last().unwrap();
    let fn_name = format!("@{} {}.{}", access.as_prefix(), scope.0, variable);
    let mut fn_path = ast::Path::new(mod_path.to_vec());
    fn_path.segments.push((ustr(&fn_name), span));
    if env.module_env.get_function(&fn_path.segments)?.is_none() {
        Err(internal_compilation_error!(UnknownProperty {
            scope: path.clone(),
            variable: ustr(variable),
            cause: access,
            span,
        }))
    } else {
        Ok(fn_path)
    }
}

fn fields_to_record_type<P: Phase>(fields: &[&RecordField<P>], types: Vec<Type>) -> Type {
    Type::record(
        fields
            .iter()
            .map(|field| field.0.0)
            .zip(types)
            .collect::<Vec<_>>(),
    )
}

impl WrittenVariables for TypeInference {
    fn type_variable(&mut self, ty: Type) -> Option<TypeVar> {
        // Types are only made the same when the inference is unified.
        ty.data().as_variable().copied()
    }

    fn effect_class(&mut self, var: EffectVar) -> EffectVar {
        self.effects.class_root(var)
    }
}
