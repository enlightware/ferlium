// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Functions within a module

use std::{
    fmt,
    mem::{align_of, size_of},
};

use derive_new::new;
use ustr::Ustr;

use crate::{
    Location,
    ast::UstrSpan,
    compiler::{
        diagnostics::CompilationWarning,
        error::{
            InternalCompilationError, InvalidSubscriptDefinitionKind, SubscriptDefinitionSubject,
        },
    },
    containers::b,
    define_id_type,
    format::FormatWith,
    hir::{
        ENodeArena, ENodeId, Elaborated, HirPhase, UNodeArena, UNodeId, Unelaborated,
        borrow_checker::{
            check_elaborated_borrows, check_elaborated_literal_invariants,
            check_elaborated_place_return_roots, check_elaborated_yield_roots,
        },
        dictionary::{DictElaborationCtx, EvidenceBinding},
        elaboration::elaborate_hir_with_warnings,
        function::{
            ArgConvention, CallableDefinition, Function, PendingScriptFunction, ScriptFunction,
            StructuralFieldAddressor, VoidFunction, arg_conventions,
        },
    },
    internal_compilation_error,
    module::{
        FunctionDebugInfo, GenericScope, ModuleEnv, ModuleId,
        id::{Id, IdVec},
    },
    primitive::BufferPrimitive,
    types::{
        effects::EffectVar,
        mutability::MutType,
        trait_solver::EvidencePlan,
        r#type::{FnArgType, Type, TypeDisplayEnv, TypeVar},
        type_like::TypeLike,
        type_scheme::PubTypeConstraint,
        typing_env::HeldValue,
    },
};

define_id_type!(
    /// Local function ID within a module
    LocalFunctionId
);

define_id_type!(
    /// Slot offset within a function call's local runtime frame.
    LocalFrameSlot
);

/// An identifier for a function
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct FunctionId {
    /// Module owning the function.
    pub module: ModuleId,
    /// Function index within the owning module.
    pub function: LocalFunctionId,
}

impl FormatWith<ModuleEnv<'_>> for FunctionId {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        let module = if self.module == env.current.module_id() {
            env.current
        } else {
            env.modules
                .get(self.module)
                .and_then(|entry| entry.module())
                .expect("function module not found")
        };
        let name = module
            .get_function_name_by_id(self.function)
            .unwrap_or_else(|| Ustr::from("<anonymous>"));
        let module_name = env
            .modules
            .get_name(self.module)
            .map(ToString::to_string)
            .unwrap_or_else(|| format!("#{}", self.module));
        write!(f, "function {module_name}::{name} (#{})", self.function)
    }
}

/// A module function argument span, with the span of the optional type ascription.
/// The span of the name of an argument, and of its type with the type, if one is written.
pub type ModuleFunctionArgSpan = (Location, Option<(Location, WrittenType)>);

/// If the module function is from code, this struct contains the spans of the function.
#[derive(Debug, Clone)]
pub struct ModuleFunctionSpans {
    pub name: Location,
    pub args: Vec<ModuleFunctionArgSpan>,
    /// From the arguments to the return type, if one is written.
    pub args_span: Location,
    pub ret_ty: Option<(Location, WrittenType)>,
    /// The `where` clause, if one is written.
    pub where_clause: Option<WrittenWhereClause>,
    /// The function of the module in whose body this one, a lambda, is written: the generics of
    /// that function are in scope in its annotations. None for a function written on its own,
    /// or a lambda of an expression outside any function, where no generic is.
    pub enclosing: Option<LocalFunctionId>,
    pub span: Location,
}

impl ModuleFunctionSpans {
    /// Whether these are the spans of a lambda, which has no name, and whose head writes no type.
    pub fn is_lambda(&self) -> bool {
        self.name.is_synthesized()
    }
}

/// A `where` clause as written.
#[derive(Debug, Clone)]
pub struct WrittenWhereClause {
    pub span: Location,
    /// The written requirements, numbered as what is published once it is.
    pub requirements: Vec<PubTypeConstraint>,
    /// Whether a requirement has a hole, which asks for what is inferred.
    pub has_hole: bool,
}

impl WrittenWhereClause {
    /// Whether one of `requirements` has a hole. They are numbered as their source, which
    /// declares or names `type_count` type generics and `effect_count` effect generics: a hole is
    /// a variable above them.
    pub(crate) fn has_hole_in(
        requirements: &[PubTypeConstraint],
        type_count: usize,
        effect_count: usize,
    ) -> bool {
        requirements.iter().any(|requirement| {
            let inner_ty_vars = requirement.inner_ty_vars();
            let inner_effect_vars = requirement.inner_effect_vars();
            inner_ty_vars
                .iter()
                .any(|var| var.name() as usize >= type_count)
                || inner_effect_vars
                    .iter()
                    .any(|var| var.name() as usize >= effect_count)
        })
    }
}

/// A type as written in an annotation, which inference fills: its holes, and the generics that are
/// not rigid, as those of an impl without generic parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WrittenType {
    /// The type, numbered as the source.
    pub ty: Type,
    /// Whether it is written with a `_` or a `&?`, which asks for what is inferred.
    pub has_hole: bool,
    /// The first type variable that is not a generic: those above are its `_`.
    pub first_type_hole: TypeVar,
    /// The first effect variable that is not a generic: those above are the effects that its
    /// function types leave unwritten, holes that read as none.
    pub first_effect_hole: EffectVar,
}

/// Local variable declaration within a function.
#[derive(Debug, Clone, new)]
pub struct LocalDecl<P: HirPhase = Unelaborated> {
    pub name: UstrSpan,
    pub mut_ty: MutType,
    pub ty: Type,
    /// Span of the type ascription (only for let), if any, and the type as written.
    pub ty_span: Option<(Location, WrittenType)>,
    pub scope: Location,
    /// Whether this local aliases existing storage or owns storage with lexical cleanup.
    #[new(default)]
    pub storage: LocalStorage<P>,
    /// Slot offset within this function call's local runtime frame.
    #[new(default)]
    pub slot: LocalFrameSlot,
    /// How assignment through this local should treat the previous destination storage.
    #[new(default)]
    pub assignment_mode: LocalAssignmentMode,
    /// Clone dispatch used when initializing owned mutable-binding storage.
    #[new(default)]
    pub clone: Option<P::LocalClone>,
    /// For a local holding a value under another view of its type, such as a match's condition
    /// under the cases of its enum, the node of that value: the local has its representation.
    #[new(default)]
    pub viewed_value: P::ViewedValue,
    /// For a binding of a place, how it holds that place.
    #[new(default)]
    pub holding: P::PlaceHolding,
}

/// A local declaration before local ownership/value elaboration.
pub type ULocalDecl = LocalDecl<Unelaborated>;

/// A local declaration after local ownership/value elaboration.
pub type ELocalDecl = LocalDecl<Elaborated>;

/// The local declarations of a function, by their ids.
pub type LocalDecls<P = Unelaborated> = IdVec<LocalDeclId, LocalDecl<P>>;
impl<P: HirPhase> LocalDecl<P> {
    pub fn as_fn_arg_type(&self) -> FnArgType {
        FnArgType::new(self.ty, self.mut_ty)
    }

    pub fn push_with_next_slot(locals: &mut LocalDecls<P>, mut local: LocalDecl<P>) -> LocalDeclId {
        // A local's slot is its position, as in `assign_sequential_slots`.
        local.slot = LocalFrameSlot::from_index(locals.len());
        locals.push(local)
    }

    pub fn assign_sequential_slots(locals: &mut LocalDecls<P>) {
        Self::assign_slots_with_prefix(locals, 0);
    }

    /// Assign slots `[prefix_count, prefix_count + locals.len())` to `locals`.
    pub fn assign_slots_with_prefix(locals: &mut LocalDecls<P>, prefix_count: usize) {
        for (index, local) in locals.iter_mut().enumerate() {
            local.slot = LocalFrameSlot::from_index(prefix_count + index);
        }
    }

    pub fn owns_storage(&self) -> bool {
        matches!(self.storage, LocalStorage::Owned { .. })
    }

    pub fn may_own_storage(&self) -> bool {
        matches!(
            self.storage,
            LocalStorage::Owned { .. } | LocalStorage::Deferred(_)
        )
    }

    pub fn local_drop(&self) -> Option<&P::LocalDrop> {
        match &self.storage {
            LocalStorage::Owned { drop } => Some(drop),
            LocalStorage::NonOwning | LocalStorage::Accessor | LocalStorage::Deferred(_) => None,
        }
    }

    pub fn local_drop_mut(&mut self) -> Option<&mut P::LocalDrop> {
        match &mut self.storage {
            LocalStorage::Owned { drop } => Some(drop),
            LocalStorage::NonOwning | LocalStorage::Accessor | LocalStorage::Deferred(_) => None,
        }
    }

    pub fn set_non_owning_storage(&mut self) {
        self.storage = LocalStorage::NonOwning;
        self.clone = None;
    }

    pub fn set_owned_storage(&mut self, drop: P::LocalDrop) {
        self.storage = LocalStorage::Owned { drop };
    }

    pub fn set_deferred_storage(&mut self, deferred: P::DeferredLocalStorage) {
        self.storage = LocalStorage::Deferred(deferred);
    }
}

impl LocalDecl<Unelaborated> {
    pub fn into_elaborated(self) -> LocalDecl<Elaborated> {
        LocalDecl {
            name: self.name,
            mut_ty: self.mut_ty,
            ty: self.ty,
            ty_span: self.ty_span,
            scope: self.scope,
            storage: self.storage.into_elaborated(),
            slot: self.slot,
            assignment_mode: self.assignment_mode,
            clone: self.clone.map(PendingLocalClone::into_elaborated),
            viewed_value: (),
            holding: (),
        }
    }
}

/// How a binding of a place holds it.
///
/// A binding that is only read stands for the value that its place has where the binding is
/// written. Inference decides once, when types are published and all that tells it is known,
/// whether the binding can be the place itself or must be a copy, which needs the `Value` of
/// what is copied. Elaboration follows the decision and takes none of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PlaceHolding {
    /// Not decided: types are not published yet, or the local does not bind a place.
    #[default]
    Undecided,
    /// The binding is the place: what opened on the way to it stays open while it is used.
    InPlace,
    /// The binding owns a copy of the value that the place had where the binding is written,
    /// and what opened on the way to the place ended there.
    Copied,
}

/// Whether a local aliases existing storage, owns storage, or must wait for final inference facts.
#[derive(Debug, Clone, Default)]
pub enum LocalStorage<P: HirPhase = Unelaborated> {
    /// The local aliases existing storage and does not need lexical cleanup.
    #[default]
    NonOwning,
    /// A non-owning place whose quiet accessor ends at lexical cleanup.
    Accessor,
    /// The local owns storage that is released with the given drop mode.
    Owned { drop: P::LocalDrop },
    /// Inference has not yet decided whether this local needs a copy.
    Deferred(P::DeferredLocalStorage),
}

impl LocalStorage<Unelaborated> {
    pub fn into_elaborated(self) -> LocalStorage<Elaborated> {
        match self {
            LocalStorage::NonOwning => LocalStorage::NonOwning,
            LocalStorage::Accessor => LocalStorage::Accessor,
            LocalStorage::Owned { drop } => LocalStorage::Owned {
                drop: drop.into_elaborated(),
            },
            LocalStorage::Deferred(_) => {
                panic!("deferred local storage should have been resolved before elaboration")
            }
        }
    }
}

/// Deferred storage decision for a `let` binding initialized from a place.
#[derive(Debug, Clone, Copy)]
pub enum DeferredLocalStorage {
    /// An immutable binding borrows its initializer until a use requires a snapshot.
    Place,
    /// A closure needs a private copy of a captured slot only if it mutates it.
    Capture,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LocalAssignmentMode {
    #[default]
    Overwrite,
    InitializeStorage,
}

define_id_type!(
    /// Hidden extra parameter ID within a lowered function frame.
    ExtraParameterId
);

define_id_type!(
    /// Immutable hidden-evidence binding within an elaborated function.
    EvidenceBindingId
);

impl EvidenceBindingId {
    /// The binding of a hidden parameter: the evidence of a function starts with one binding
    /// per parameter, in their order.
    pub fn of_parameter(parameter: ExtraParameterId) -> Self {
        Self::from_index(parameter.as_index())
    }
}

define_id_type!(
    /// Known projection index into a tuple-like runtime value.
    ProjectionIndex
);

/// Clone dispatch before local ownership/value elaboration.
#[derive(Debug, Clone, Copy)]
pub enum PendingLocalClone {
    /// Clone mode must be selected after type inference has finished.
    Unknown,
    /// Clone mode has been resolved.
    Resolved(ResolvedLocalClone),
}

impl PendingLocalClone {
    pub fn into_elaborated(self) -> ResolvedLocalClone {
        match self {
            Self::Unknown => panic!("local clone should have been resolved before elaboration"),
            Self::Resolved(clone) => clone,
        }
    }
}

/// Formatting behavior shared by pending and elaborated clone metadata.
pub trait LocalCloneMetadata: Copy {
    fn format_label(self) -> &'static str;
}

impl LocalCloneMetadata for PendingLocalClone {
    fn format_label(self) -> &'static str {
        match self {
            Self::Unknown => "unknown mode",
            Self::Resolved(ResolvedLocalClone::TrivialCopy) => "trivial copy",
            Self::Resolved(ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_)) => {
                "Value::clone"
            }
        }
    }
}

impl LocalCloneMetadata for ResolvedLocalClone {
    fn format_label(self) -> &'static str {
        match self {
            Self::TrivialCopy => "trivial copy",
            Self::Static(_) | Self::Dictionary(_) => "Value::clone",
        }
    }
}

/// Take mode before local ownership/value elaboration.
#[derive(Debug, Clone, Copy)]
pub enum PendingTakeLocalValueMode {
    /// Decide after local storage resolution whether taking this local moves or clones.
    Unknown,
    /// Move out of an owned local.
    MoveOwned,
    /// Clone or copy from a non-owning local alias.
    CloneBorrowed(ResolvedLocalClone),
}

impl PendingTakeLocalValueMode {
    pub fn into_elaborated(self) -> ResolvedTakeLocalValueMode {
        match self {
            Self::Unknown => panic!("take-local mode should have been resolved before elaboration"),
            Self::MoveOwned => ResolvedTakeLocalValueMode::MoveOwned,
            Self::CloneBorrowed(clone) => ResolvedTakeLocalValueMode::CloneBorrowed(clone),
        }
    }
}

/// Formatting behavior shared by pending and elaborated take-local metadata.
pub trait TakeLocalValueModeMetadata: Copy {
    fn format_label(self) -> &'static str;
}

impl TakeLocalValueModeMetadata for PendingTakeLocalValueMode {
    fn format_label(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::MoveOwned => "move",
            Self::CloneBorrowed(ResolvedLocalClone::TrivialCopy) => "trivial copy",
            Self::CloneBorrowed(
                ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_),
            ) => "Value::clone",
        }
    }
}

impl TakeLocalValueModeMetadata for ResolvedTakeLocalValueMode {
    fn format_label(self) -> &'static str {
        match self {
            Self::MoveOwned => "move",
            Self::CloneBorrowed(ResolvedLocalClone::TrivialCopy) => "trivial copy",
            Self::CloneBorrowed(
                ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_),
            ) => "Value::clone",
        }
    }
}

/// How an elaborated local should be taken when an owned result is required.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedTakeLocalValueMode {
    /// Move out of an owned local.
    MoveOwned,
    /// Clone or copy from a non-owning local alias.
    CloneBorrowed(ResolvedLocalClone),
}

/// Resolved implementation for a local clone/copy operation.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedLocalClone {
    /// Copy a concrete `TrivialCopy` value.
    TrivialCopy,
    /// Call this concrete `Value` implementation.
    Static(FunctionId),
    /// Load the `Value` method from this function-scoped evidence binding.
    Dictionary(EvidenceBindingId),
}

/// Concrete runtime layout needed to copy a value by representation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResolvedValueLayout {
    pub size: u32,
    pub align: u32,
}

impl ResolvedValueLayout {
    pub const fn native<T>() -> Self {
        Self {
            size: size_of::<T>() as u32,
            align: align_of::<T>() as u32,
        }
    }
}

/// Drop dispatch before local ownership/value elaboration.
#[derive(Debug, Clone, Copy)]
pub enum PendingLocalDrop {
    /// Drop mode must be selected after type inference has finished.
    Unknown,
    /// Drop mode has been resolved.
    Resolved(ResolvedLocalDrop),
}

impl PendingLocalDrop {
    pub fn into_elaborated(self) -> ResolvedLocalDrop {
        match self {
            Self::Unknown => panic!("local drop should have been resolved before elaboration"),
            Self::Resolved(drop) => drop,
        }
    }
}

/// Resolved implementation for a local drop operation.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedLocalDrop {
    /// No semantic `Value::drop` is needed.
    Skip,
    /// Call this concrete `Value` implementation.
    Static(FunctionId),
    /// Load the `Value` method from this function-scoped evidence binding.
    Dictionary(EvidenceBindingId),
}

define_id_type!(
    /// Local variable ID within a function
    LocalDeclId
);

/// A local function whose body has not yet been elaborated into final HIR.
#[derive(Debug, Clone)]
pub struct PendingModuleFunction {
    pub(crate) evidence_plan: EvidencePlan,
    pub name: Option<Ustr>,
    pub subscript_member_name: Option<Ustr>,
    pub definition: CallableDefinition,
    pub code: PendingScriptFunction,
    pub spans: Option<ModuleFunctionSpans>,
    /// Local variable declarations for the function body, including arguments and any variables declared within the function.
    pub locals: LocalDecls,
}

/// A module function before HIR elaboration.
pub type UModuleFunction = PendingModuleFunction;

/// Unelaborated HIR owned by one pending function body.
#[derive(Debug, Clone)]
pub(crate) struct PendingFunctionBody {
    pub(crate) arena: UNodeArena,
    pub(crate) entry_node_id: UNodeId,
    pub(crate) yield_node_id: Option<UNodeId>,
    pub(crate) held_values: Vec<HeldValue>,
}

impl PendingFunctionBody {
    pub(crate) fn new(arena: UNodeArena, entry_node_id: UNodeId) -> Self {
        Self {
            arena,
            entry_node_id,
            yield_node_id: None,
            held_values: Vec::new(),
        }
    }

    pub(crate) fn with_yield_node_id(mut self, yield_node_id: Option<UNodeId>) -> Self {
        self.yield_node_id = yield_node_id;
        self
    }

    pub(crate) fn with_held_values(mut self, held_values: Vec<HeldValue>) -> Self {
        self.held_values = held_values;
        self
    }

    pub(crate) fn into_script_function(self, runtime_arg_count: usize) -> PendingScriptFunction {
        let mut function =
            PendingScriptFunction::new(self.arena, self.entry_node_id, runtime_arg_count);
        function.yield_node_id = self.yield_node_id;
        function.held_values = self.held_values;
        function
    }
}

/// A local function inside a module after HIR elaboration.
///
/// # Native function contract
///
/// A native [`Function`] must terminate for every valid input. Native functions have no MIR body,
/// so the optimizer cannot prove this property and relies on the embedder's guarantee when it
/// speculates an otherwise pure native call.
#[derive(Debug, Clone)]
pub struct ModuleFunction {
    pub definition: CallableDefinition,
    pub code: Function,
    /// Stable description of how this function's executable body is reconstructed.
    pub(crate) origin: CallableOrigin,
    /// High-level argument passing requirements for each visible parameter.
    ///
    /// HIR bodies set this during elaboration with the trait solver. Native/interpreter-only
    /// bodies provide it through `Callable::visible_parameter_passing`.
    pub parameter_passing: Vec<ArgConvention>,
    /// Immutable hidden evidence available throughout this function, in dependency order.
    pub evidence_bindings: IdVec<EvidenceBindingId, EvidenceBinding>,
    pub spans: Option<ModuleFunctionSpans>,
    /// Local variable declarations for the function body, including arguments and any variables declared within the function.
    pub locals: LocalDecls<Elaborated>,
    pub debug_info: FunctionDebugInfo,
}

/// Persistence provenance for a finalized module function body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallableOrigin {
    Script,
    Native { canonical_name: Option<Ustr> },
    StructuralFieldAddressor { field_index: ProjectionIndex },
    BufferPrimitive(BufferPrimitive),
    Transient,
}

/// A module function after HIR elaboration.
pub type EModuleFunction = ModuleFunction;

fn parameter_passing_from_code(
    definition: &CallableDefinition,
    code: &Function,
) -> Vec<ArgConvention> {
    let parameter_passing = code
        .visible_parameter_passing()
        .expect("module function code should expose visible parameter passing")
        .to_vec();
    check_parameter_passing_len(definition, &parameter_passing);
    parameter_passing
}

fn check_parameter_passing_len(
    definition: &CallableDefinition,
    parameter_passing: &[ArgConvention],
) {
    let expected = definition.arg_names.len();
    assert_eq!(
        parameter_passing.len(),
        expected,
        "function has {} visible parameters but {} parameter-passing entries",
        expected,
        parameter_passing.len()
    );
}

impl PendingModuleFunction {
    pub fn new(
        definition: CallableDefinition,
        code: PendingScriptFunction,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        Self::new_with_name(None, definition, code, spans, locals)
    }

    pub fn new_with_name(
        name: Option<Ustr>,
        definition: CallableDefinition,
        code: PendingScriptFunction,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        Self {
            name,
            subscript_member_name: None,
            evidence_plan: Default::default(),
            definition,
            code,
            spans,
            locals,
        }
    }

    pub(crate) fn from_body(
        definition: CallableDefinition,
        body: PendingFunctionBody,
        runtime_arg_count: usize,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        Self::from_body_with_name(None, definition, body, runtime_arg_count, spans, locals)
    }

    pub(crate) fn from_body_with_name(
        name: Option<Ustr>,
        definition: CallableDefinition,
        body: PendingFunctionBody,
        runtime_arg_count: usize,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        Self::new_with_name(
            name,
            definition,
            body.into_script_function(runtime_arg_count),
            spans,
            locals,
        )
    }

    pub(crate) fn with_subscript_member_name(mut self, subscript_name: Ustr) -> Self {
        self.subscript_member_name = Some(subscript_name);
        self
    }

    pub fn assign_local_slots(&mut self) {
        LocalDecl::assign_sequential_slots(&mut self.locals);
    }

    pub fn placeholder(&self) -> EModuleFunction {
        ModuleFunction::placeholder(self.definition.clone(), self.spans.clone())
    }

    pub fn check_borrows_and_elaborate_hir(
        self,
        dst_arena: &mut ENodeArena,
        ctx: &mut DictElaborationCtx<'_, '_, '_>,
    ) -> Result<EModuleFunction, InternalCompilationError> {
        let mut warnings = Vec::new();
        self.check_borrows_and_elaborate_hir_with_warnings(dst_arena, ctx, &mut warnings)
    }

    pub(crate) fn check_borrows_and_elaborate_hir_with_warnings(
        mut self,
        dst_arena: &mut ENodeArena,
        ctx: &mut DictElaborationCtx<'_, '_, '_>,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<EModuleFunction, InternalCompilationError> {
        let root = self.code.entry_node_id;
        ctx.set_retained_effect_vars(self.definition.ty_scheme.eff_quantifiers.clone());
        ctx.reset_evidence_bindings();
        ctx.set_evidence_plan(std::mem::take(&mut self.evidence_plan));
        LocalDecl::assign_sequential_slots(&mut self.locals);
        // Record the source-level conventions of visible parameters for later
        // elaboration and lowering.
        let arg_count = self.definition.arg_names.len();
        let parameter_passing = arg_conventions(
            &self.definition.ty_scheme.ty.args[..arg_count],
            self.definition.result_convention,
        );
        let place_return_check = if self.definition.returns_place() {
            if self.code.arena[root].ty != Type::never() {
                return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                    subject: self.subscript_definition_subject(),
                    kind: InvalidSubscriptDefinitionKind::AddressorMustReturnExplicitly,
                    span: self.code.arena[root].span,
                }));
            }
            let visible_arg_count = self.definition.arg_names.len();
            let base_parameter = if visible_arg_count == 0 {
                None
            } else {
                // This assumes runtime_arg_count includes every hidden runtime
                // local allocated before visible parameters. Dictionary/bound
                // evidence is not stored in this locals prefix today.
                Some(LocalDeclId::from_index(
                    self.code
                        .runtime_arg_count
                        .checked_sub(visible_arg_count)
                        .expect("runtime argument count should include visible arguments"),
                ))
            };
            Some((base_parameter, self.subscript_definition_subject()))
        } else {
            None
        };
        let elaborated = elaborate_hir_with_warnings(
            &mut self.code.arena,
            root,
            dst_arena,
            ctx,
            self.locals,
            warnings,
        )?;
        if self.code.yield_node_id.is_some() {
            check_elaborated_yield_roots(
                dst_arena,
                elaborated.root,
                &elaborated.locals,
                ctx.trait_solver.others,
            )?;
        }
        if let Some((base_parameter, subject)) = place_return_check {
            check_elaborated_place_return_roots(
                dst_arena,
                elaborated.root,
                &elaborated.locals,
                base_parameter,
                subject,
                ctx.trait_solver.others,
            )?;
        }
        check_elaborated_literal_invariants(dst_arena, elaborated.root, ctx.trait_solver)?;
        check_elaborated_borrows(
            dst_arena,
            elaborated.root,
            &elaborated.locals,
            ctx.trait_solver.others,
        )?;
        ctx.assert_evidence_bindings_valid();
        let mut function = ModuleFunction::new_elaborated(
            self.definition,
            b(ScriptFunction {
                recursive: false,
                entry_node_id: elaborated.root,
                yield_node_id: self.code.yield_node_id.map(|node| elaborated.remap[&node]),
                runtime_arg_count: self.code.runtime_arg_count,
            }),
            parameter_passing,
            self.spans,
            elaborated.locals,
        );
        function.evidence_bindings = ctx.evidence_bindings.clone();
        Ok(function)
    }

    fn subscript_definition_subject(&self) -> SubscriptDefinitionSubject {
        self.subscript_member_name.map_or(
            SubscriptDefinitionSubject::AddressorFunction(self.name),
            SubscriptDefinitionSubject::SubscriptMember,
        )
    }
}

impl ModuleFunction {
    pub fn new_elaborated(
        definition: CallableDefinition,
        code: Function,
        parameter_passing: Vec<ArgConvention>,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls<Elaborated>,
    ) -> Self {
        check_parameter_passing_len(&definition, &parameter_passing);
        let debug_info = FunctionDebugInfo::from_locals(&locals);
        Self {
            definition,
            code,
            origin: CallableOrigin::Script,
            parameter_passing,
            evidence_bindings: IdVec::new(),
            spans,
            locals,
            debug_info,
        }
    }

    pub fn new(
        definition: CallableDefinition,
        code: Function,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        let locals = locals
            .into_iter()
            .map(ULocalDecl::into_elaborated)
            .collect::<LocalDecls<Elaborated>>();
        let parameter_passing = parameter_passing_from_code(&definition, &code);
        let debug_info = FunctionDebugInfo::from_locals(&locals);
        Self {
            definition,
            code,
            origin: CallableOrigin::Native {
                canonical_name: None,
            },
            parameter_passing,
            evidence_bindings: IdVec::new(),
            spans,
            locals,
            debug_info,
        }
    }

    /// Constructs a function whose debug info will be populated by a later `refresh_debug_info` call after locals have reached their final form.
    pub fn new_without_debug_info(
        definition: CallableDefinition,
        code: Function,
        spans: Option<ModuleFunctionSpans>,
        locals: LocalDecls,
    ) -> Self {
        let locals = locals
            .into_iter()
            .map(ULocalDecl::into_elaborated)
            .collect::<LocalDecls<Elaborated>>();
        let parameter_passing = parameter_passing_from_code(&definition, &code);
        Self {
            definition,
            code,
            origin: CallableOrigin::Native {
                canonical_name: None,
            },
            parameter_passing,
            evidence_bindings: IdVec::new(),
            spans,
            locals,
            debug_info: FunctionDebugInfo::default(),
        }
    }

    pub fn new_without_spans_nor_locals(definition: CallableDefinition, code: Function) -> Self {
        Self::new_without_debug_info(definition, code, None, IdVec::new())
    }

    pub fn placeholder(definition: CallableDefinition, spans: Option<ModuleFunctionSpans>) -> Self {
        Self {
            definition,
            code: b(VoidFunction),
            origin: CallableOrigin::Transient,
            // Placeholders are transient module slots installed before their
            // pending function body is elaborated and replaced.
            parameter_passing: Vec::new(),
            evidence_bindings: IdVec::new(),
            spans,
            locals: IdVec::new(),
            debug_info: FunctionDebugInfo::default(),
        }
    }

    /// Construct a compiler-generated structural field addressor.
    pub(crate) fn new_structural_field_addressor(
        definition: CallableDefinition,
        field_index: ProjectionIndex,
        hidden_argument_count: usize,
    ) -> Self {
        let code = b(StructuralFieldAddressor::new(
            field_index,
            hidden_argument_count,
        )) as Function;
        let mut function = Self::new(definition, code, None, IdVec::new());
        function.origin = CallableOrigin::StructuralFieldAddressor { field_index };
        function
    }

    /// Assign the canonical semantic name used to rebind a native body after snapshot loading.
    pub(crate) fn assign_canonical_name(&mut self, name: Ustr) {
        if let CallableOrigin::Native { canonical_name } = &mut self.origin
            && canonical_name.is_none()
        {
            *canonical_name = Some(name);
        }
    }

    pub fn refresh_debug_info(&mut self) {
        self.debug_info = FunctionDebugInfo::from_locals(&self.locals);
    }

    pub(crate) fn assign_local_slots(&mut self) {
        LocalDecl::assign_sequential_slots(&mut self.locals);
    }

    pub fn get_code_entry(&self) -> Option<ENodeId> {
        self.code.as_script().map(|s| s.entry_node_id)
    }

    /// Span of the function definition, or synthesized if not available.
    pub fn function_span(&self) -> Location {
        self.spans
            .as_ref()
            .map_or_else(Location::new_synthesized, |s| s.span)
    }

    /// Generate, from the definition and the spans, the local variable declarations for the function arguments.
    pub fn gen_locals_no_bounds(&self) -> LocalDecls {
        let (arg_locations, scope): (Box<dyn Iterator<Item = Location>>, Location) =
            if let Some(spans) = &self.spans {
                (b(spans.args.iter().map(|&(span, _)| span)), spans.span)
            } else {
                (
                    b(self
                        .definition
                        .arg_names
                        .iter()
                        .map(|_| Location::new_synthesized())),
                    Location::new_synthesized(),
                )
            };
        self.definition.gen_locals_no_bounds(arg_locations, scope)
    }

    /// Its code, with the dictionaries that it takes first, its types named as `env` names them.
    pub(crate) fn fmt_code(
        &self,
        f: &mut fmt::Formatter,
        env: &TypeDisplayEnv<'_, '_>,
    ) -> fmt::Result {
        let scheme = &self.definition.ty_scheme;
        let requirements = scheme.extra_parameters(*env.module_env).requirements;
        let requirement_count = requirements.len();
        if requirement_count > 0 {
            writeln!(
                f,
                "⎸ {requirement_count} extra argument{} for dictionaries: {}",
                if requirement_count == 1 { "" } else { "s" },
                requirements.format_with(env)
            )?;
        }
        self.fmt_code_ind(f, env, 0, 1)
    }

    pub(crate) fn fmt_code_ind(
        &self,
        f: &mut fmt::Formatter,
        env: &TypeDisplayEnv<'_, '_>,
        spacing: usize,
        indent: usize,
    ) -> fmt::Result {
        self.code.format_ind(f, &self.locals, env, spacing, indent)
    }
}

/// The function of this id in the current module, with this name.
impl FormatWith<ModuleEnv<'_>> for (LocalFunctionId, Ustr) {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        let (id, name) = *self;
        let function = &env.current.functions[id];
        let scope = GenericScope::of_function(env.current, id, env);
        function
            .definition
            .fmt_with_name_and_scope(f, name, "", &scope)?;
        writeln!(f)?;
        function.fmt_code(f, &scope.type_display_env())
    }
}
