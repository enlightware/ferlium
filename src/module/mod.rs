// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Module bundle system for incremental rebuilds and leak-free hot reloads
//!
//! This module implements the following architecture where:
//! - Each compiler-session entry directly owns its compiled `Module`.
//! - Published modules are immutable semantic snapshots.
//! - Cross-module references carry the owning module ID with the local item ID.

pub mod debug_info;
pub mod function;
mod generated_projection;
mod generic_scope;
pub mod id;
pub mod module_env;
pub mod path;
mod pending_impls;
mod public_contract;
pub mod trait_impl;
mod type_alias_name;
pub mod uses;

pub(crate) use public_contract::{check_public_declarations, check_public_signatures};

use std::{fmt, hash::Hash, mem, ops, rc::Rc};

pub use debug_info::*;
use derive_new::new;
use enum_as_inner::EnumAsInner;
pub use function::*;
pub(crate) use generated_projection::*;
pub use generic_scope::GenericNames;
pub(crate) use generic_scope::GenericScope;
use itertools::Itertools;
pub use module_env::*;
pub use path::*;
pub(crate) use pending_impls::*;
pub use trait_impl::*;
pub use uses::*;
use ustr::{Ustr, ustr};

use crate::{
    FxHashMap, FxHashSet, Location, ModuleRegistry, Modules,
    ast::UstrSpan,
    compiler::error::{ImportKind, ImportSite, InternalCompilationError, PrivateNameKind},
    containers::B,
    define_id_type,
    format::{FormatWith, write_identifier},
    hir::{
        self, ENodeArena,
        emit_functions::EmitTraitOutput,
        function::{CallableDefinition, Function},
        value::LiteralValue,
    },
    internal_compilation_error,
    module::id::{Id, NamedIndexed},
    std::{
        STD_MODULE_ID,
        core_traits_names::{TRIVIAL_COPY_TRAIT_NAME, VALUE_TRAIT_NAME},
        option::{
            NativeOptionalContractError, ReprResolutionError, native_optional_payload_contract_with,
        },
    },
    types::{
        effects::EffType,
        mutability::MutType,
        r#trait::{Trait, TraitDefaultMethod},
        trait_solver::application_key,
        r#type::{
            ArgumentId, BareNativeType, CallResultConvention, FnArgType, LocalTypeAliasId,
            NativeType, SubscriptArgType, SubscriptMemberType, SubscriptResultConvention,
            SubscriptType, Type, TypeAliasEntry, TypeAliases, TypeDef, TypeDefSlot, TypeKind,
            TypeVar,
        },
        type_like::TypeLike,
        type_scheme::{PubTypeConstraint, TypeScheme, extra_parameters_from_constraints},
        type_visitor::{OncePerType, TypeInnerVisitor},
    },
};

pub(crate) const GENERATED_LAMBDA_PREFIX: &str = "$lambda$";

macro_rules! qualified_name_env_from_module_fields {
    ($module:expr, $modules:expr) => {
        QualifiedNameEnv::new(
            CurrentTypeItems::new(
                ModuleIdentity {
                    id: $module.module_id(),
                    path: &$module.path,
                },
                &$module.type_aliases,
                $module.type_defs.as_slice(),
                $module.traits.as_slice(),
                &$module.projection_subscripts,
                &$module.environment,
            ),
            $modules,
        )
    };
}

pub(crate) fn unique_generated_name(base_name: Ustr, mut exists: impl FnMut(Ustr) -> bool) -> Ustr {
    let base_name = base_name.to_string();
    let mut suffix = 0;
    loop {
        let candidate = if suffix == 0 {
            base_name.clone()
        } else {
            format!("{base_name}-{suffix}")
        };
        let candidate = Ustr::from(&candidate);
        if !exists(candidate) {
            return candidate;
        }
        suffix += 1;
    }
}

pub(crate) fn stable_generated_name_hash(input: &str) -> u32 {
    const FNV_OFFSET: u64 = 0xcbf29ce484222325;
    const FNV_PRIME: u64 = 0x100000001b3;

    let mut hash = FNV_OFFSET;
    for byte in input.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash as u32
}

pub(crate) fn disambiguated_subscript_member_function_name(
    readable_subscript_name: &str,
    member_kind: SubscriptMemberFunctionKind,
    canonical_identity: &str,
) -> String {
    format!(
        "{readable_subscript_name}::{}#subscript:{:08x}",
        member_kind.keyword(),
        stable_generated_name_hash(canonical_identity)
    )
}

define_id_type!(
    /// ID of a module within a CompilerSession
    ModuleId
);

define_id_type!(
    /// ID of a definition within a module
    LocalDefId
);

define_id_type!(
    /// ID of a subscript bundle within a module
    LocalSubscriptId
);

/// A fully-qualified reference to a subscript bundle.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct SubscriptId {
    /// Module owning the subscript.
    pub module: ModuleId,
    /// Subscript index within the owning module.
    pub subscript: LocalSubscriptId,
}

/// Provenance class for a subscript member's place-producing function.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum YieldProvenance {
    /// The member yields a caller-scoped place through a yielded-once accessor body.
    YieldedOnce,
    /// The member returns a place rooted in one of its caller-provided arguments.
    AddressorPlace,
}

/// Callable implementation and metadata for one access mode of a subscript.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscriptMember {
    pub function: LocalFunctionId,
    pub provenance: YieldProvenance,
}

/// Selected member slot of a subscript bundle.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubscriptMemberKind {
    Ref,
    Mut,
}

impl SubscriptMemberKind {
    pub fn mut_member(self) -> bool {
        matches!(self, Self::Mut)
    }

    /// The member that an access takes: the `mut` one if the access is mutable and the `ref`
    /// one if it is by value. None while the access is not known.
    pub fn for_access(access: MutType) -> Option<Self> {
        match access {
            MutType::Resolved(value) if value.is_mutable() => Some(Self::Mut),
            MutType::Resolved(_) => Some(Self::Ref),
            MutType::Variable(_) => None,
        }
    }

    /// The access that takes this member.
    pub fn access(self) -> MutType {
        match self {
            Self::Ref => MutType::constant(),
            Self::Mut => MutType::mutable(),
        }
    }

    pub fn keyword(self) -> &'static str {
        match self {
            Self::Ref => "ref",
            Self::Mut => "mut",
        }
    }
}

/// Function implementation kind backing one source subscript member body.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubscriptMemberFunctionKind {
    Ref,
    Mut,
    RefMut,
}

impl SubscriptMemberFunctionKind {
    pub fn from_mode(ref_member: bool, mut_member: bool) -> Self {
        match (ref_member, mut_member) {
            (true, true) => Self::RefMut,
            (true, false) => Self::Ref,
            (false, true) => Self::Mut,
            (false, false) => panic!("subscript member function must implement ref or mut"),
        }
    }

    pub fn keyword(self) -> &'static str {
        match self {
            Self::Ref => "ref",
            Self::Mut => "mut",
            Self::RefMut => "ref_mut",
        }
    }

    /// The member whose passing of the arguments the function takes: a function of both
    /// members takes that of the `mut` one, as both take each argument alike then.
    pub fn passing_member(self) -> SubscriptMemberKind {
        match self {
            Self::Ref => SubscriptMemberKind::Ref,
            Self::Mut | Self::RefMut => SubscriptMemberKind::Mut,
        }
    }
}

/// Shared, effect-free signature for a subscript bundle.
#[derive(Debug, Clone)]
pub struct SubscriptSignature {
    pub args: Vec<SubscriptArgType>,
    pub ret: Type,
    pub generic_params: Vec<UstrSpan>,
    pub generic_effect_params: Vec<UstrSpan>,
    pub arg_names: Vec<Ustr>,
    pub constraints: Vec<PubTypeConstraint>,
    pub doc: Option<String>,
}

/// Signature state for a subscript bundle during module emission.
#[derive(Debug, Clone)]
pub(crate) enum SubscriptSignatureState {
    /// Source-predeclared bundle whose member SCC has not emitted its real signature yet.
    Pending,
    /// The signature while the members are inferred: its variables are those of that inference,
    /// so a use by the group that the members are of takes it as it is, as it takes the type of
    /// a function of the group.
    Inferring(SubscriptSignature),
    /// The scheme through which a use by the group takes the subscript while the members are
    /// inferred against the shapes of the group: the types are those of the group, and each use
    /// has effects of its own, as a reference to a function of the group has.
    Shaped(TypeScheme<SubscriptType>),
    /// Fully inferred shared bundle signature.
    Resolved(SubscriptSignature),
}

impl SubscriptSignature {
    /// Build the shared subscript signature from a concrete member definition, see
    /// [`Self::args_from_member`].
    pub fn from_callable_definition(
        definition: &CallableDefinition,
        takes_by_access: impl Fn(usize) -> bool,
    ) -> Self {
        Self {
            args: Self::args_from_member(&definition.ty_scheme.ty.args, takes_by_access),
            ret: definition.ty_scheme.ty.ret,
            generic_params: definition.generic_params.clone(),
            generic_effect_params: definition.generic_effect_params.clone(),
            arg_names: definition.arg_names.clone(),
            constraints: definition.ty_scheme.constraints.clone(),
            doc: definition.doc.clone(),
        }
    }

    /// The arguments of a subscript from those of one of its members: both members take each
    /// argument as that member does, but those that `takes_by_access` tells, which they take
    /// according to the access.
    pub fn args_from_member(
        args: &[FnArgType],
        takes_by_access: impl Fn(usize) -> bool,
    ) -> Vec<SubscriptArgType> {
        args.iter()
            .enumerate()
            .map(|(index, arg)| {
                if takes_by_access(index) {
                    SubscriptArgType::access(arg.ty)
                } else {
                    SubscriptArgType::from(*arg)
                }
            })
            .collect()
    }

    /// The arguments as the member `kind` takes them.
    pub fn member_args(&self, kind: SubscriptMemberKind) -> Vec<FnArgType> {
        self.args.iter().map(|arg| arg.member(kind)).collect()
    }
}

/// A named subscript bundle with optional read/write members.
///
/// This is intentionally not a `CallableDefinition`: ref and mut members are
/// separate implementations with independent effects. First-class projection
/// capabilities are represented by the distinct `SubscriptType`.
#[derive(Debug, Clone)]
pub struct SubscriptDefinition {
    pub(crate) signature: SubscriptSignatureState,
    pub ref_member: Option<SubscriptMember>,
    pub mut_member: Option<SubscriptMember>,
}

/// Registered projection implementation backed by a subscript bundle.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProjectionEntry {
    pub subscript: LocalSubscriptId,
    pub visibility: Visibility,
    pub origin: ProjectionOrigin,
}

/// Origin of a registered projection implementation.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectionOrigin {
    /// Projection was declared explicitly in source.
    Explicit,
    /// Projection was generated by the compiler for structural generic evidence.
    GeneratedStructural,
}

impl SubscriptDefinition {
    /// Create a source-predeclared bundle whose signature will be resolved during member emission.
    pub fn pending() -> Self {
        Self {
            signature: SubscriptSignatureState::Pending,
            ref_member: None,
            mut_member: None,
        }
    }

    /// Create a bundle with a fully known shared signature.
    pub fn resolved(signature: SubscriptSignature) -> Self {
        Self {
            signature: SubscriptSignatureState::Resolved(signature),
            ref_member: None,
            mut_member: None,
        }
    }

    /// The member `kind`, if the bundle has it.
    pub fn member(&self, kind: SubscriptMemberKind) -> Option<&SubscriptMember> {
        match kind {
            SubscriptMemberKind::Ref => self.ref_member.as_ref(),
            SubscriptMemberKind::Mut => self.mut_member.as_ref(),
        }
    }

    /// Return the resolved shared signature, if this bundle has emitted its members.
    pub fn resolved_signature(&self) -> Option<&SubscriptSignature> {
        match &self.signature {
            SubscriptSignatureState::Pending
            | SubscriptSignatureState::Inferring(_)
            | SubscriptSignatureState::Shaped(_) => None,
            SubscriptSignatureState::Resolved(signature) => Some(signature),
        }
    }

    /// Return the resolved shared signature, panicking on an internal emission-order violation.
    pub fn expect_resolved_signature(&self) -> &SubscriptSignature {
        self.resolved_signature()
            .expect("subscript signature should be resolved before semantic consumption")
    }

    /// Replace the pending signature state with the inferred shared signature.
    pub fn set_resolved_signature(&mut self, signature: SubscriptSignature) {
        self.signature = SubscriptSignatureState::Resolved(signature);
    }

    /// Give the signature that the members are inferred against.
    pub(crate) fn set_inferring_signature(&mut self, signature: SubscriptSignature) {
        self.signature = SubscriptSignatureState::Inferring(signature);
    }

    /// Give the signature that the members are inferred against when the types of their group
    /// are known: `args` and `ret`, and for each member the effect that `member_effects` gives
    /// for its function. A use by the group takes these types as they are, and every effect
    /// anew.
    pub(crate) fn set_shaped_signature(
        &mut self,
        args: Vec<SubscriptArgType>,
        ret: Type,
        member_effects: impl Fn(LocalFunctionId) -> EffType,
    ) {
        let member = |member: Option<&SubscriptMember>| {
            let member = member?;
            Some(SubscriptMemberType::new(
                member_effects(member.function),
                subscript_result_convention(member.provenance),
            ))
        };
        let ty = SubscriptType::new(
            args,
            ret,
            member(self.ref_member.as_ref()),
            member(self.mut_member.as_ref()),
        );
        let no_constraints: [PubTypeConstraint; 0] = [];
        self.signature = SubscriptSignatureState::Shaped(TypeScheme {
            ty_quantifiers: Vec::new(),
            eff_quantifiers: TypeScheme::list_eff_vars(&ty, no_constraints.iter()),
            ty,
            constraints: Vec::new(),
        });
    }

    /// Derive the first-class capability type scheme for this subscript bundle.
    ///
    /// While the members are inferred, it quantifies no type: the group that uses the subscript
    /// then has one instance of its types, and finds what it requires once the group is final.
    /// Once the group has its shapes, it quantifies the effects.
    pub fn type_scheme(&self, owner: &Module) -> Option<TypeScheme<SubscriptType>> {
        let (signature, inferring) = match &self.signature {
            SubscriptSignatureState::Pending => return None,
            SubscriptSignatureState::Shaped(scheme) => return Some(scheme.clone()),
            SubscriptSignatureState::Inferring(signature) => (signature, true),
            SubscriptSignatureState::Resolved(signature) => (signature, false),
        };
        let ty = SubscriptType::new(
            signature.args.clone(),
            signature.ret,
            subscript_member_type(owner, self.ref_member.as_ref()),
            subscript_member_type(owner, self.mut_member.as_ref()),
        );
        if inferring {
            return Some(TypeScheme::new_just_type(ty));
        }
        // The members have the same quantifiers, in an order of their own: the subscript takes
        // them, so that an instantiation of the subscript is one of the member that an access
        // takes.
        let member = &self.first_member_definition(owner).ty_scheme;
        Some(TypeScheme {
            ty_quantifiers: member.ty_quantifiers.clone(),
            eff_quantifiers: member.eff_quantifiers.clone(),
            ty,
            constraints: signature.constraints.clone(),
        })
    }

    /// The names of the arguments of the members, which they share.
    pub fn argument_names(&self, owner: &Module) -> Vec<Ustr> {
        self.first_member_definition(owner).arg_names.clone()
    }

    /// The definition of the first member, which shares its signature with the other.
    fn first_member_definition<'m>(&self, owner: &'m Module) -> &'m CallableDefinition {
        let member = self
            .ref_member
            .as_ref()
            .or(self.mut_member.as_ref())
            .expect("a subscript has a member");
        &owner
            .get_function_by_id(member.function)
            .expect("subscript member function should exist")
            .definition
    }
}

fn subscript_member_type(
    owner: &Module,
    member: Option<&SubscriptMember>,
) -> Option<SubscriptMemberType> {
    let member = member?;
    let function = owner
        .get_function_by_id(member.function)
        .expect("subscript member function should exist");
    Some(SubscriptMemberType::new(
        function.definition.ty_scheme.ty.effects.clone(),
        subscript_result_convention(member.provenance),
    ))
}

impl From<SubscriptResultConvention> for YieldProvenance {
    fn from(convention: SubscriptResultConvention) -> Self {
        match convention {
            SubscriptResultConvention::YieldedOnce => Self::YieldedOnce,
            SubscriptResultConvention::AddressorPlace => Self::AddressorPlace,
        }
    }
}

pub(crate) fn subscript_result_convention(
    provenance: YieldProvenance,
) -> SubscriptResultConvention {
    match provenance {
        YieldProvenance::YieldedOnce => SubscriptResultConvention::YieldedOnce,
        YieldProvenance::AddressorPlace => SubscriptResultConvention::AddressorPlace,
    }
}

/// A reference to a definition, consisting of the module ID and the definition index within that module.
pub type DefId = (ModuleId, LocalDefId);

/// Item visibility
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Visibility {
    #[default]
    Module,
    Public,
}

impl Visibility {
    pub fn is_public(self) -> bool {
        matches!(self, Self::Public)
    }
}

define_id_type!(
    /// ID of a type definition within a module
    LocalTypeDefId
);

/// A fully-qualified reference to a type definition.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct TypeDefId {
    pub module: ModuleId,
    pub index: LocalTypeDefId,
}

impl FormatWith<ModuleEnv<'_>> for TypeDefId {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, env: &ModuleEnv<'_>) -> fmt::Result {
        let type_name = env
            .try_type_def_name(*self)
            .map(|name| name.to_string())
            .unwrap_or_else(|| format!("#{}", self.index));

        if self.module == env.current.module_id() {
            write!(f, "{type_name}")
        } else if let Some(module_name) = env.modules.get_name(self.module) {
            write!(f, "{module_name}::{type_name}")
        } else {
            write!(f, "#{}::{type_name}", self.module)
        }
    }
}

define_id_type!(
    /// ID of a trait definition within a module
    LocalTraitId
);

/// A fully-qualified reference to a trait definition.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct TraitId {
    pub module: ModuleId,
    pub index: LocalTraitId,
}

impl FormatWith<ModuleEnv<'_>> for TraitId {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, env: &ModuleEnv<'_>) -> fmt::Result {
        let trait_name = env
            .try_trait_name(*self)
            .map(|name| name.to_string())
            .unwrap_or_else(|| format!("#{}", self.index));

        if self.module == env.current.module_id() {
            write!(f, "{trait_name}")
        } else if let Some(module_name) = env.modules.get_name(self.module) {
            write!(f, "{module_name}::{trait_name}")
        } else {
            write!(f, "#{}::{trait_name}", self.module)
        }
    }
}

/// All possible kinds of definitions within a module
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, EnumAsInner)]
pub enum DefKind {
    Function(LocalFunctionId),
    Subscript(LocalSubscriptId),
    TypeDef(LocalTypeDefId),
    TypeAlias(LocalTypeAliasId),
    BareNativeTypeAlias,
    Trait(LocalTraitId),
    // Impl(LocalImplId), currently not accessed by name, if we want to add it, we must take care in trait solver to register the ones it adds
}

/// A symbol definition along with its visibility
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, new)]
pub struct Def {
    pub kind: DefKind,
    pub visibility: Visibility,
}

impl Def {
    pub fn public(kind: DefKind) -> Self {
        Self::new(kind, Visibility::Public)
    }
}

/// The symbol definition table
pub type DefTable = NamedIndexed<Ustr, LocalDefId, Def>;

#[derive(Debug, Clone, Default)]
pub(crate) struct TypeDefSlots(Vec<TypeDefSlot>);

impl TypeDefSlots {
    pub(crate) fn push(&mut self, slot: TypeDefSlot) {
        self.0.push(slot);
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn get(&self, index: usize) -> Option<&TypeDefSlot> {
        self.0.get(index)
    }

    fn iter(&self) -> impl Iterator<Item = &TypeDefSlot> {
        self.0.iter()
    }

    pub(crate) fn as_slice(&self) -> &[TypeDefSlot] {
        &self.0
    }
}

impl ops::Index<usize> for TypeDefSlots {
    type Output = TypeDefSlot;

    fn index(&self, index: usize) -> &Self::Output {
        &self.0[index]
    }
}

impl ops::IndexMut<usize> for TypeDefSlots {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        &mut self.0[index]
    }
}

// Module itself

/// Once-built immutable module bundle containing all compiled module data
/// Items are conceptually private, but some are pub(crate) for lifetime constraints.
/// These are only accessed directly by emit_hir and trait_solver, other users should go through accessors,
/// with the exception of uses which is also accessed directly by desugar.
#[derive(Debug)]
pub struct Module {
    pub(crate) path: Path,
    /// Modules referenced by source or compiled data, including unused imported roots.
    pub(crate) deps: FxHashSet<ModuleId>,
    /// Fixed lookup environment established before source inference.
    pub(crate) environment: FxHashSet<ModuleId>,

    pub(crate) uses: Uses,

    /// All symbols defined in this module
    pub(crate) def_table: DefTable,

    /// Names of unsafe implementation details. Access policy is enforced during lookup.
    unsafe_items: FxHashSet<Ustr>,

    // Functions, including methods of trait implementations.
    pub(crate) functions: Vec<ModuleFunction>,
    pub(crate) subscripts: Vec<SubscriptDefinition>,
    pub(crate) projection_subscripts: FxHashMap<ProjectionKey, ProjectionEntry>,

    // Type system content
    pub(crate) type_aliases: TypeAliases,
    pub(crate) type_defs: TypeDefSlots,
    pub(crate) traits: Traits,
    pub(crate) impls: TraitImpls,

    /// Arena holding all HIR nodes for all functions in this module.
    pub hir_arena: ENodeArena,
}

/// The parts of a module that emitting an item may change, to undo that emission.
///
/// Emitting an item only appends functions and HIR nodes, except that it may replace the
/// functions it was given slots for, such as the methods of a pre-registered impl. Restoring
/// truncates the appended ones; the other parts are small enough to copy.
pub(crate) struct ModuleCheckpoint {
    deps: FxHashSet<ModuleId>,
    def_table: DefTable,
    unsafe_items: FxHashSet<Ustr>,
    function_count: usize,
    replaced_functions: Vec<(LocalFunctionId, ModuleFunction)>,
    subscripts: Vec<SubscriptDefinition>,
    projection_subscripts: FxHashMap<ProjectionKey, ProjectionEntry>,
    type_defs: TypeDefSlots,
    trait_default_methods: Vec<Vec<Option<TraitDefaultMethod>>>,
    impls: TraitImpls,
    hir_node_count: usize,
}

impl Module {
    /// Record the state of the module before emitting an item that may replace the functions
    /// `replaced_functions`.
    pub(crate) fn checkpoint(&self, replaced_functions: &[LocalFunctionId]) -> ModuleCheckpoint {
        ModuleCheckpoint {
            deps: self.deps.clone(),
            def_table: self.def_table.clone(),
            unsafe_items: self.unsafe_items.clone(),
            function_count: self.functions.len(),
            replaced_functions: replaced_functions
                .iter()
                .map(|id| (*id, self.functions[id.as_index()].clone()))
                .collect(),
            subscripts: self.subscripts.clone(),
            projection_subscripts: self.projection_subscripts.clone(),
            type_defs: self.type_defs.clone(),
            trait_default_methods: self
                .traits
                .iter()
                .map(|trait_def| trait_def.default_methods.clone())
                .collect(),
            impls: self.impls.clone(),
            hir_node_count: self.hir_arena.len(),
        }
    }

    /// Undo everything done to the module since `checkpoint` was recorded.
    pub(crate) fn restore(&mut self, checkpoint: ModuleCheckpoint) {
        self.deps = checkpoint.deps;
        self.def_table = checkpoint.def_table;
        self.unsafe_items = checkpoint.unsafe_items;
        self.functions.truncate(checkpoint.function_count);
        for (id, function) in checkpoint.replaced_functions {
            self.functions[id.as_index()] = function;
        }
        self.subscripts = checkpoint.subscripts;
        self.projection_subscripts = checkpoint.projection_subscripts;
        self.type_defs = checkpoint.type_defs;
        debug_assert_eq!(self.traits.len(), checkpoint.trait_default_methods.len());
        for (trait_def, default_methods) in
            self.traits.iter_mut().zip(checkpoint.trait_default_methods)
        {
            trait_def.default_methods = default_methods;
        }
        self.impls = checkpoint.impls;
        if self.hir_arena.len() > checkpoint.hir_node_count {
            self.hir_arena = mem::take(&mut self.hir_arena)
                .into_iter()
                .take(checkpoint.hir_node_count)
                .map(|(_, node)| node)
                .collect();
        }
    }

    fn mark_custom_value_impl_for_inputs(&mut self, is_value: bool, input_tys: &[Type]) {
        if !is_value {
            return;
        }
        debug_assert!(
            input_tys.iter().all(|ty| {
                !matches!(
                    &*ty.data(),
                    TypeKind::Tuple(_)
                        | TypeKind::Record(_)
                        | TypeKind::Variant(_)
                        | TypeKind::Function(_)
                )
            }),
            "native code must not register Value impls for anonymous structural types"
        );
        let module_id = self.module_id();
        let defs = input_tys
            .iter()
            .filter_map(|ty| {
                let data = ty.data();
                let named = data.as_named()?;
                debug_assert_eq!(
                    named.def.module, module_id,
                    "native Value impls for named types must be registered by the type's owning module"
                );
                (named.def.module == module_id).then_some(named.def)
            })
            .collect::<FxHashSet<_>>();
        for def in defs {
            self.type_def_mut(def).has_custom_value_impl = true;
        }
    }

    /// Create a new empty module with the given ID, store the id in impls for later use.
    pub fn new(module_id: ModuleId, path: Path) -> Self {
        Self {
            path,
            deps: FxHashSet::default(),
            environment: [STD_MODULE_ID]
                .into_iter()
                .filter(|id| *id != module_id)
                .collect(),
            uses: Uses::default(),
            def_table: DefTable::new(),
            unsafe_items: FxHashSet::default(),
            functions: Vec::new(),
            subscripts: Vec::new(),
            projection_subscripts: FxHashMap::default(),
            type_aliases: TypeAliases::default(),
            type_defs: TypeDefSlots::default(),
            traits: Traits::new(),
            impls: TraitImpls::new(module_id),
            hir_arena: ENodeArena::default(),
        }
    }

    /// Create a new empty module with the given ID and specified uses, store the id in impls for later use.
    pub fn from_uses(module_id: ModuleId, path: Path, uses: Uses) -> Self {
        Self {
            path,
            deps: FxHashSet::default(),
            environment: [STD_MODULE_ID]
                .into_iter()
                .filter(|id| *id != module_id)
                .collect(),
            uses,
            def_table: DefTable::new(),
            unsafe_items: FxHashSet::default(),
            functions: Vec::new(),
            subscripts: Vec::new(),
            projection_subscripts: FxHashMap::default(),
            type_aliases: TypeAliases::default(),
            type_defs: TypeDefSlots::default(),
            traits: Traits::new(),
            impls: TraitImpls::new(module_id),
            hir_arena: ENodeArena::default(),
        }
    }

    /// Get this module's ID.
    pub fn module_id(&self) -> ModuleId {
        self.impls.module_id
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Modules this module depends on
    pub fn deps(&self) -> impl Iterator<Item = ModuleId> {
        self.deps.iter().copied()
    }

    // Uses

    /// Add an explicit use of a symbol from another module.
    pub fn add_explicit_use(&mut self, sym_name: Ustr, module: Path, span: Location) {
        self.uses
            .explicits
            .insert(sym_name, UseData::new(module, span));
    }

    /// Add a wildcard use of another module.
    pub fn add_wildcard_use(&mut self, module: Path, span: Location) {
        self.uses.wildcards.push(UseData::new(module, span));
    }

    /// Return whether this module uses sym_name from mod_name.
    pub fn uses(&self, mod_path: &Path, sym_name: Ustr) -> bool {
        self.uses
            .explicits
            .get(&sym_name)
            .is_some_and(|use_data| use_data.module == *mod_path)
            || self.uses.wildcards.iter().any(|u| u.module == *mod_path)
    }

    // Functions

    /// Add a function to this module, returning its ID.
    pub fn add_function(&mut self, name: Ustr, function: ModuleFunction) -> LocalFunctionId {
        self.add_function_with_visibility(name, function, Visibility::Public)
    }

    /// Add a function to this module with explicit source visibility.
    pub fn add_function_with_visibility(
        &mut self,
        name: Ustr,
        mut function: ModuleFunction,
        visibility: Visibility,
    ) -> LocalFunctionId {
        function.assign_canonical_name(name);
        let id = self.add_function_anonymous(function);
        self.def_table
            .insert(name, Def::new(DefKind::Function(id), visibility));
        id
    }

    fn validate_native_optional_result(&self, function: &ModuleFunction) {
        if !matches!(function.origin, CallableOrigin::Native { .. }) {
            return;
        }
        let result = native_optional_payload_contract_with(
            function.definition.ty_scheme.ty.ret,
            function.code.native_optional_payload_type(),
            |named| {
                self.try_type_def(named.def).map(|definition| {
                    definition.instantiated_shape_with_effects(&named.params, &named.effect_params)
                })
            },
        );
        if matches!(
            result,
            Err(NativeOptionalContractError::ReprResolution(
                ReprResolutionError::Unavailable(definition)
            )) if definition.module != self.module_id()
        ) {
            // This standalone module cannot inspect a dependency module's type definitions.
            // CompilerSession::register_module validates their representations using a complete
            // ModuleEnv before inserting this module.
            return;
        }
        self.assert_native_optional_result(function, result);
    }

    pub(crate) fn validate_native_optional_results(&self, env: ModuleEnv<'_>) {
        assert_eq!(env.current.module_id(), self.module_id());
        for function in &self.functions {
            if !matches!(function.origin, CallableOrigin::Native { .. }) {
                continue;
            }
            let result = native_optional_payload_contract_with(
                function.definition.ty_scheme.ty.ret,
                function.code.native_optional_payload_type(),
                |named| {
                    env.try_type_def(named.def).map(|definition| {
                        definition
                            .instantiated_shape_with_effects(&named.params, &named.effect_params)
                    })
                },
            );
            self.assert_native_optional_result(function, result);
        }
    }

    fn assert_native_optional_result(
        &self,
        function: &ModuleFunction,
        result: Result<Option<Type>, NativeOptionalContractError>,
    ) {
        let name = match function.origin {
            CallableOrigin::Native {
                canonical_name: Some(name),
            } => name,
            _ => ustr("<anonymous>"),
        };
        match result {
            Ok(None) => {}
            Ok(Some(_)) => assert!(
                function.definition.ty_scheme.ty.is_constant(),
                "native function `{name}` has a generic optional-result signature; native signatures must be closed"
            ),
            Err(NativeOptionalContractError::MissingLowerEntry) => panic!(
                "native function `{name}` has an Option-shaped result representation but does not expose an output-last optional entry"
            ),
            Err(NativeOptionalContractError::UnexpectedLowerEntry) => panic!(
                "native function `{name}` exposes an output-last optional entry but its result representation is not None(()) | Some((T,))"
            ),
            Err(NativeOptionalContractError::PayloadMismatch { ferlium, rust }) => panic!(
                "native function `{name}` Rust Option payload does not match the Ferlium result representation: Rust {rust:?}, Ferlium {ferlium:?}"
            ),
            Err(NativeOptionalContractError::ReprResolution(error)) => panic!(
                "native function `{name}` has an unresolved optional-result representation: {error:?}"
            ),
        }
    }

    /// Add a private unsafe function whose use is controlled by compiler policy.
    pub(crate) fn add_private_unsafe_function(
        &mut self,
        name: Ustr,
        function: ModuleFunction,
    ) -> LocalFunctionId {
        let id = self.add_function_with_visibility(name, function, Visibility::Module);
        self.unsafe_items.insert(name);
        id
    }

    /// Expose a Rust-native field through independently typed shared and mutable addressors.
    /// The entries' unsafe registration establishes pointer rooting and Rust invariants.
    pub fn add_native_member(
        &mut self,
        field: Ustr,
        shared: Option<ModuleFunction>,
        mutable: Option<ModuleFunction>,
    ) -> LocalSubscriptId {
        use crate::hir::native_functions::NativeResult;
        let first = shared
            .as_ref()
            .or(mutable.as_ref())
            .expect("native member needs an entry");
        assert_eq!(
            first.definition.ty_scheme.ty.args.len(),
            1,
            "native members take one receiver"
        );
        // The receiver is taken according to the access.
        let signature = SubscriptSignature::from_callable_definition(&first.definition, |_| true);
        let receiver = signature.args[0].ty;
        assert!(
            matches!(&*receiver.data(), TypeKind::Native(native) if native.arguments.is_empty()),
            "native members need a closed Rust-native receiver"
        );
        assert!(
            receiver
                .data()
                .as_native()
                .is_some_and(|native| self.owns_native_type(native)),
            "declare the native receiver type in this module before registering its members"
        );
        let key = ProjectionKey::structural(receiver, field);
        assert!(
            !self.projection_subscripts.contains_key(&key),
            "duplicate native member"
        );
        // Validate the complete pair before registering either member.
        for (function, mutable) in [(shared.as_ref(), false), (mutable.as_ref(), true)] {
            if let Some(function) = function {
                let entry = function
                    .code
                    .native_entry()
                    .expect("native member needs a typed entry");
                entry
                    .signature()
                    .validate(&function.definition)
                    .expect("invalid native member entry");
                assert!(
                    matches!(entry.signature().result, NativeResult::Addressor { root, mutable: access, .. } if root == ArgumentId::RECEIVER && access == mutable),
                    "native member access mismatch"
                );
                let ty = &function.definition.ty_scheme.ty;
                assert!(
                    ty.args.len() == 1 && ty.args[0].ty == receiver && ty.ret == signature.ret,
                    "native member type mismatch"
                );
            }
        }
        let mut subscript = SubscriptDefinition::resolved(signature);
        for (function, mutable) in [(shared, false), (mutable, true)] {
            if let Some(function) = function {
                let name = format!(
                    "#native_member:{receiver:?}:{field}:{}",
                    if mutable { "mut" } else { "ref" }
                );
                let function = self.add_function_anonymous(function);
                self.name_function_with_visibility(function, name.into(), Visibility::Module);
                let member = Some(SubscriptMember {
                    function,
                    provenance: YieldProvenance::AddressorPlace,
                });
                if mutable {
                    subscript.mut_member = member;
                } else {
                    subscript.ref_member = member;
                }
            }
        }
        let id = self.add_subscript_anonymous(subscript);
        self.add_projection_subscript(key, id, Visibility::Public, ProjectionOrigin::Explicit);
        id
    }

    /// Add a private unsafe native addressor as a shared ref/mut subscript member.
    pub(crate) fn add_private_unsafe_addressor_subscript(
        &mut self,
        name: Ustr,
        function: ModuleFunction,
    ) -> LocalSubscriptId {
        assert_eq!(
            function.definition.result_convention,
            CallResultConvention::ADDRESSOR_PLACE
        );
        let signature =
            SubscriptSignature::from_callable_definition(&function.definition, |_| false);
        let canonical_identity = format!(
            "subscript={}; member={}; args={:?}; return={:?}; effects={:?}; result={:?}; provenance={:?}",
            name,
            SubscriptMemberFunctionKind::RefMut.keyword(),
            function.definition.ty_scheme.ty.args,
            function.definition.ty_scheme.ty.ret,
            function.definition.ty_scheme.ty.effects,
            function.definition.result_convention,
            YieldProvenance::AddressorPlace,
        );
        let function_name = disambiguated_subscript_member_function_name(
            name.as_str(),
            SubscriptMemberFunctionKind::RefMut,
            &canonical_identity,
        );
        let function = self.add_function_anonymous(function);
        self.name_function_with_visibility(function, function_name.into(), Visibility::Module);
        let member = SubscriptMember {
            function,
            provenance: YieldProvenance::AddressorPlace,
        };
        let mut subscript = SubscriptDefinition::resolved(signature);
        subscript.ref_member = Some(member.clone());
        subscript.mut_member = Some(member);
        let id = self.add_subscript(name, subscript, Visibility::Module);
        self.unsafe_items.insert(name);
        id
    }

    /// Add an anonymous function to this module, returning its ID.
    /// The function can be named later using `name_function`.
    pub(crate) fn add_function_anonymous(&mut self, function: ModuleFunction) -> LocalFunctionId {
        if let Some(entry) = function.code.native_entry() {
            entry
                .signature()
                .validate(&function.definition)
                .unwrap_or_else(|error| {
                    panic!(
                        "invalid typed native registration: {error}: {:?}",
                        function.definition.ty_scheme.ty
                    )
                });
        }
        self.validate_native_optional_result(&function);
        let id = LocalFunctionId::from_index(self.functions.len());
        self.functions.push(function);
        id
    }

    pub(crate) fn add_subscript(
        &mut self,
        name: Ustr,
        subscript: SubscriptDefinition,
        visibility: Visibility,
    ) -> LocalSubscriptId {
        let id = self.add_subscript_anonymous(subscript);
        self.def_table
            .insert(name, Def::new(DefKind::Subscript(id), visibility));
        id
    }

    pub(crate) fn add_subscript_anonymous(
        &mut self,
        subscript: SubscriptDefinition,
    ) -> LocalSubscriptId {
        let id = LocalSubscriptId::from_index(self.subscripts.len());
        self.subscripts.push(subscript);
        id
    }

    /// Register a projection implementation backed by an existing subscript.
    pub(crate) fn add_projection_subscript(
        &mut self,
        key: ProjectionKey,
        subscript: LocalSubscriptId,
        visibility: Visibility,
        origin: ProjectionOrigin,
    ) {
        self.projection_subscripts.insert(
            key,
            ProjectionEntry {
                subscript,
                visibility,
                origin,
            },
        );
    }

    /// Get a projection implementation registered in this module.
    pub fn get_projection_subscript(&self, key: ProjectionKey) -> Option<ProjectionEntry> {
        self.projection_subscripts.get(&key).copied()
    }

    pub fn get_subscript_by_id(&self, id: LocalSubscriptId) -> Option<&SubscriptDefinition> {
        self.subscripts.get(id.as_index())
    }

    /// Get the number of subscript definitions in this module.
    pub(crate) fn subscript_count(&self) -> usize {
        self.subscripts.len()
    }

    /// Get a local subscript ID by name.
    pub fn get_local_subscript_id(&self, name: Ustr) -> Option<LocalSubscriptId> {
        self.get_definition(name)
            .and_then(|def_kind| def_kind.as_subscript().copied())
    }

    /// Get a local subscript by name.
    pub fn get_subscript(&self, name: Ustr) -> Option<&SubscriptDefinition> {
        let id = self.get_local_subscript_id(name)?;
        self.get_subscript_by_id(id)
    }

    /// Name a previously added anonymous function.
    pub(crate) fn name_function(&mut self, id: LocalFunctionId, new_name: Ustr) {
        self.name_function_with_visibility(id, new_name, Visibility::Public);
    }

    /// Name a previously added anonymous function with explicit visibility.
    pub(crate) fn name_function_with_visibility(
        &mut self,
        id: LocalFunctionId,
        new_name: Ustr,
        visibility: Visibility,
    ) {
        let new_name =
            unique_generated_name(new_name, |name| self.def_table.get_by_name(&name).is_some());
        self.functions[id.as_index()].assign_canonical_name(new_name);
        self.def_table
            .insert(new_name, Def::new(DefKind::Function(id), visibility));
    }

    /// Add collected final functions from a FunctionCollector to this module.
    pub fn add_collected_functions(&mut self, collector: FunctionCollector) {
        for (name, function) in collector.new_elements {
            self.add_function(name, function);
        }
    }

    /// Check if a local function name is unique in this module.
    pub fn is_non_trait_local_function(&self, name: Ustr) -> bool {
        !name.contains(">::")
    }

    /// Get a local function ID by name
    pub fn get_local_function_id(&self, name: Ustr) -> Option<LocalFunctionId> {
        self.get_definition(name)
            .and_then(|def_kind| def_kind.as_function().copied())
    }

    /// Get a local function by name
    pub fn get_function(&self, name: Ustr) -> Option<&ModuleFunction> {
        let id = self.get_local_function_id(name)?;
        self.functions.get(id.as_index())
    }

    /// Get a mutable local function by name
    pub fn get_function_mut(&mut self, name: Ustr) -> Option<&mut ModuleFunction> {
        self.get_function_id_mut(name).map(|(_, f)| f)
    }

    /// Get a mutable local function and its ID by name
    pub fn get_function_id_mut(
        &mut self,
        name: Ustr,
    ) -> Option<(LocalFunctionId, &mut ModuleFunction)> {
        let id = self.get_local_function_id(name)?;
        self.functions.get_mut(id.as_index()).map(|f| (id, f))
    }

    /// Get a local function name by ID (slow, iterates over the def table)
    pub fn get_function_name_by_id(&self, id: LocalFunctionId) -> Option<Ustr> {
        if let Some(name) = self
            .def_table
            .iter()
            .find(|(def, _)| {
                def.kind
                    .as_function()
                    .is_some_and(|function_id| *function_id == id)
            })
            .and_then(|(_, name)| *name)
        {
            return Some(name);
        }

        self.def_table.iter().find_map(|(def, name)| {
            let subscript = self.get_subscript_by_id(*def.kind.as_subscript()?)?;
            let member_matches = subscript
                .ref_member
                .as_ref()
                .is_some_and(|member| member.function == id)
                || subscript
                    .mut_member
                    .as_ref()
                    .is_some_and(|member| member.function == id);
            member_matches.then_some(*name).flatten()
        })
    }

    /// Get a local subscript name by ID (slow, iterates over the def table).
    pub fn get_subscript_name_by_id(&self, id: LocalSubscriptId) -> Option<Ustr> {
        self.def_table
            .iter()
            .find(|(def, _)| {
                def.kind
                    .as_subscript()
                    .is_some_and(|subscript| *subscript == id)
            })
            .and_then(|(_, name)| *name)
    }

    /// Get the projection key backed by a local subscript ID.
    pub fn get_projection_key_by_subscript_id(
        &self,
        id: LocalSubscriptId,
    ) -> Option<ProjectionKey> {
        self.projection_subscripts
            .iter()
            .find_map(|(key, entry)| (entry.subscript == id).then_some(*key))
    }

    /// Get a local function by ID
    pub fn get_function_by_id(&self, id: LocalFunctionId) -> Option<&ModuleFunction> {
        self.functions.get(id.as_index())
    }

    /// Get a mutable local function by ID
    pub fn get_function_by_id_mut(&mut self, id: LocalFunctionId) -> Option<&mut ModuleFunction> {
        self.functions.get_mut(id.as_index())
    }

    /// Iterate over all local functions in this module.
    pub fn iter_functions(&self) -> impl Iterator<Item = &ModuleFunction> {
        self.functions.iter()
    }

    /// Iterate over all named local functions in this module, returning their name and data.
    pub fn iter_named_functions(&self) -> impl Iterator<Item = (Ustr, &ModuleFunction)> {
        self.iter_named_function_ids()
            .map(|(name, id)| (name, &self.functions[id.as_index()]))
    }

    /// Iterate over all named local functions in this module, returning their name and id.
    pub fn iter_named_function_ids(&self) -> impl Iterator<Item = (Ustr, LocalFunctionId)> {
        self.def_table.iter().filter_map(|(def, name_opt)| {
            let name = (*name_opt)?;
            def.kind
                .as_function()
                .map(|function_id| (name, *function_id))
        })
    }

    /// Get the number of functions in this module.
    pub fn function_count(&self) -> usize {
        self.functions.len()
    }

    /// Look-up a function by name in this module or in any of the modules this module uses.
    pub(crate) fn lookup_function<'a>(
        &'a self,
        name: &'a str,
        others: &'a Modules,
    ) -> Result<Option<&'a ModuleFunction>, InternalCompilationError> {
        self.get_member(name, others, &|name, module| {
            module.get_function(ustr(name))
        })
        .map(|opt| opt.map(|(_, f)| f))
    }

    /// Look up a function together with the module-qualified identity needed to invoke it.
    pub(crate) fn lookup_function_id<'a>(
        &'a self,
        name: &'a str,
        others: &'a Modules,
    ) -> Result<Option<(FunctionId, &'a ModuleFunction)>, InternalCompilationError> {
        self.get_member(name, others, &|name, module| {
            let function = module.get_local_function_id(ustr(name))?;
            Some((function, module.get_function_by_id(function)?))
        })
        .map(|resolved| {
            resolved.map(|(module, (function, data))| {
                (
                    FunctionId::new(module.unwrap_or_else(|| self.module_id()), function),
                    data,
                )
            })
        })
    }

    // Type aliases

    /// Declare a closed Rust-native type in its defining Ferlium module.
    ///
    /// The host must declare a Rust type in only one module. Other modules may reference it
    /// in signatures, but its native member projections must be registered here.
    pub fn add_native_type<T: 'static>(
        &mut self,
        name: &str,
        doc: impl Into<String>,
    ) -> LocalTypeAliasId {
        self.add_type_alias_str_with_doc(name, Type::primitive::<T>(), doc)
    }

    /// Whether this module declares the native receiver, rather than merely mentioning it in
    /// a function signature. Native declarations are host-owned; duplicate declarations across
    /// modules are a host setup error.
    pub(crate) fn owns_native_type(&self, native: &NativeType) -> bool {
        self.type_aliases.get_native_name(native).is_some()
            || self
                .type_aliases
                .get_bare_native_name(&native.bare_ty)
                .is_some()
    }

    /// Add a documented non-generic type alias to this module (by &str), returning its ID.
    pub(crate) fn add_type_alias_str_with_doc(
        &mut self,
        name: &str,
        ty: Type,
        doc: impl Into<String>,
    ) -> LocalTypeAliasId {
        self.add_type_alias_with_param_spans_and_visibility(
            ustr(name),
            vec![],
            0,
            ty,
            Visibility::Public,
            Some(doc.into()),
        )
    }

    pub(crate) fn add_type_alias_with_param_spans_and_visibility(
        &mut self,
        name: Ustr,
        generic_params: Vec<UstrSpan>,
        ty_var_count: u32,
        ty: Type,
        visibility: Visibility,
        doc: Option<String>,
    ) -> LocalTypeAliasId {
        let id = LocalTypeAliasId::from_index(self.type_aliases.type_len());
        self.type_aliases
            .set(name, generic_params, ty_var_count, ty, doc);
        self.def_table
            .insert(name, Def::new(DefKind::TypeAlias(id), visibility));
        id
    }

    /// Look-up a type alias by name in this module, returning the full entry.
    pub fn get_type_alias(&self, name: Ustr) -> Option<&TypeAliasEntry> {
        self.get_definition(name).and_then(|def_kind| {
            def_kind
                .as_type_alias()
                .map(|type_alias_id| self.type_aliases.get_entry(*type_alias_id))
        })
    }

    /// Look-up a bare native type alias by name in this module.
    pub fn get_bare_native_type_alias(&self, name: Ustr) -> Option<B<dyn BareNativeType>> {
        self.type_aliases.get_bare_native_by_name(name).cloned()
    }

    /// Add an unsafe bare native type alias whose use is controlled by compiler policy.
    pub(crate) fn add_unsafe_bare_native_type_alias_str(
        &mut self,
        name: &str,
        native: Box<dyn BareNativeType>,
    ) {
        self.add_bare_native_type_alias_with_visibility(ustr(name), native, Visibility::Module);
        self.unsafe_items.insert(ustr(name));
    }

    /// Registers a compiler-owned native representation name that is visible only within this
    /// module. Unlike an unsafe native alias, this does not expose a source-level escape hatch; it
    /// merely gives internal HIR/MIR types a stable qualified name for diagnostics and formatting.
    pub(crate) fn add_private_bare_native_type_alias_str(
        &mut self,
        name: &str,
        native: Box<dyn BareNativeType>,
    ) {
        self.add_bare_native_type_alias_with_visibility(ustr(name), native, Visibility::Module);
    }

    fn add_bare_native_type_alias_with_visibility(
        &mut self,
        name: Ustr,
        native: Box<dyn BareNativeType>,
        visibility: Visibility,
    ) {
        self.type_aliases.set_bare_native(name, native);
        self.def_table
            .insert(name, Def::new(DefKind::BareNativeTypeAlias, visibility));
    }

    /// Return whether a named item is an unsafe implementation detail.
    pub fn is_unsafe_item(&self, name: Ustr) -> bool {
        self.unsafe_items.contains(&name)
    }

    // Type definitions

    /// Add a type definition to this module, returning its ID.
    pub fn reserve_type_def(
        &mut self,
        name: Ustr,
        generic_params: Vec<UstrSpan>,
        span: Location,
    ) -> TypeDefId {
        self.reserve_type_def_with_visibility(name, generic_params, span, Visibility::Public)
    }

    pub fn reserve_type_def_with_visibility(
        &mut self,
        name: Ustr,
        generic_params: Vec<UstrSpan>,
        span: Location,
        visibility: Visibility,
    ) -> TypeDefId {
        self.reserve_type_def_with_effect_params_and_visibility(
            name,
            generic_params,
            Vec::new(),
            span,
            visibility,
        )
    }

    pub fn reserve_type_def_with_effect_params_and_visibility(
        &mut self,
        name: Ustr,
        generic_params: Vec<UstrSpan>,
        generic_effect_params: Vec<UstrSpan>,
        span: Location,
        visibility: Visibility,
    ) -> TypeDefId {
        let id = LocalTypeDefId::from_index(self.type_defs.len());
        self.type_defs.push(TypeDefSlot::reserved(
            name,
            generic_params,
            generic_effect_params,
            span,
        ));
        self.def_table
            .insert(name, Def::new(DefKind::TypeDef(id), visibility));
        TypeDefId::new(self.module_id(), id)
    }

    /// Add a type definition to this module, returning its ID.
    pub fn add_type_def(&mut self, name: Ustr, type_def: TypeDef) -> TypeDefId {
        self.add_type_def_with_visibility(name, type_def, Visibility::Public)
    }

    pub fn add_type_def_with_visibility(
        &mut self,
        name: Ustr,
        type_def: TypeDef,
        visibility: Visibility,
    ) -> TypeDefId {
        let id = LocalTypeDefId::from_index(self.type_defs.len());
        self.type_defs.push(TypeDefSlot::resolved(type_def));
        self.def_table
            .insert(name, Def::new(DefKind::TypeDef(id), visibility));
        TypeDefId::new(self.module_id(), id)
    }

    /// Fill a reserved type definition slot.
    pub fn fill_type_def(&mut self, id: TypeDefId, type_def: TypeDef) {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].fill(type_def);
    }

    /// Return a mutable resolved type definition owned by this module.
    pub(crate) fn type_def_mut(&mut self, id: TypeDefId) -> &mut TypeDef {
        assert_eq!(id.module, self.module_id());
        match &mut self.type_defs[id.index.as_index()] {
            TypeDefSlot::Resolved(def) => def,
            TypeDefSlot::Reserved(_) => {
                panic!("type definition should be resolved before mutation")
            }
        }
    }

    pub fn type_def_name(&self, id: TypeDefId) -> Ustr {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].name()
    }

    pub fn try_type_def_name(&self, id: TypeDefId) -> Option<Ustr> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::name)
        } else {
            None
        }
    }

    pub fn type_def_param_names(&self, id: TypeDefId) -> impl ExactSizeIterator<Item = Ustr> + '_ {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].param_names()
    }

    pub fn try_type_def_param_names(
        &self,
        id: TypeDefId,
    ) -> Option<impl ExactSizeIterator<Item = Ustr> + '_> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::param_names)
        } else {
            None
        }
    }

    pub fn type_def_param_spans(
        &self,
        id: TypeDefId,
    ) -> impl ExactSizeIterator<Item = Location> + '_ {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].param_spans()
    }

    pub fn try_type_def_param_spans(
        &self,
        id: TypeDefId,
    ) -> Option<impl ExactSizeIterator<Item = Location> + '_> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::param_spans)
        } else {
            None
        }
    }

    pub fn type_def_effect_param_count(&self, id: TypeDefId) -> usize {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].effect_param_count()
    }

    pub fn try_type_def_effect_param_count(&self, id: TypeDefId) -> Option<usize> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::effect_param_count)
        } else {
            None
        }
    }

    pub fn type_def_span(&self, id: TypeDefId) -> Location {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].span()
    }

    pub fn try_type_def_span(&self, id: TypeDefId) -> Option<Location> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::span)
        } else {
            None
        }
    }

    /// Return a resolved type definition by ID.
    pub fn type_def(&self, id: TypeDefId) -> &TypeDef {
        assert_eq!(id.module, self.module_id());
        self.type_defs[id.index.as_index()].def()
    }

    pub fn try_type_def(&self, id: TypeDefId) -> Option<&TypeDef> {
        if id.module == self.module_id() {
            self.type_defs
                .get(id.index.as_index())
                .map(TypeDefSlot::def)
        } else {
            None
        }
    }

    /// Iterate over type definition IDs in declaration order.
    pub(crate) fn type_def_ids(&self) -> impl Iterator<Item = TypeDefId> + '_ {
        (0..self.type_defs.len())
            .map(|index| TypeDefId::new(self.module_id(), LocalTypeDefId::from_index(index)))
    }

    /// Look-up a type definition ID by name in this module.
    pub fn get_type_def_id(&self, name: Ustr) -> Option<TypeDefId> {
        self.get_definition(name).and_then(|def_kind| {
            def_kind
                .as_type_def()
                .map(|type_def_id| TypeDefId::new(self.module_id(), *type_def_id))
        })
    }

    /// Look-up a resolved type definition by name in this module.
    pub fn get_type_def(&self, name: Ustr) -> Option<&TypeDef> {
        self.get_type_def_id(name).map(|id| self.type_def(id))
    }

    pub(crate) fn owns_type_def(&self, type_def: TypeDefId) -> bool {
        type_def.module == self.module_id()
            && type_def.index.as_index() < self.type_defs.len()
            && self
                .get_definition(self.type_def_name(type_def))
                .is_some_and(|def| def.as_type_def() == Some(&type_def.index))
    }

    // Trait definitions and implementations

    /// Add a native trait definition to this module, returning its ID. Its parent slots are the
    /// requirements on traits of this module that it implies; see [`Trait::set_parent_slots`].
    pub fn add_trait(&mut self, mut trait_def: Trait) -> LocalTraitId {
        let module_id = self.module_id();
        trait_def.set_parent_slots(|id| {
            (id.module == module_id).then(|| &self.traits[id.index.as_index()])
        });
        self.add_trait_with_visibility(trait_def, Visibility::Public)
    }

    pub fn add_trait_with_visibility(
        &mut self,
        trait_def: Trait,
        visibility: Visibility,
    ) -> LocalTraitId {
        // Native code may build a trait field by field: what the compiler relies on is checked
        // where every trait is registered.
        trait_def.validate();
        let id = LocalTraitId::from_index(self.traits.len());
        let trait_name = trait_def.name;
        self.traits.push(trait_def);
        // Trait names are module-level symbols, so they must remain unique.
        assert!(self.def_table.get_by_name(&trait_name).is_none());
        self.def_table
            .insert(trait_name, Def::new(DefKind::Trait(id), visibility));
        id
    }

    /// Iterate over all traits defined in this module.
    pub fn trait_iter(&self) -> impl Iterator<Item = (TraitId, &Trait)> + '_ {
        self.traits.iter().enumerate().map(|(index, trait_def)| {
            (
                TraitId::new(self.module_id(), LocalTraitId::from_index(index)),
                trait_def,
            )
        })
    }

    /// Look-up a trait definition by name in this module.
    pub fn get_trait_id(&self, name: Ustr) -> Option<TraitId> {
        self.get_definition(name).and_then(|def_kind| {
            def_kind
                .as_trait()
                .map(|trait_id| TraitId::new(self.module_id(), *trait_id))
        })
    }

    /// Look-up a trait definition by string name in this module.
    pub fn get_trait_id_str(&self, name: &str) -> Option<TraitId> {
        self.get_trait_id(ustr(name))
    }

    /// Look-up a trait definition by string name in this module, panicking if it is missing.
    pub fn expect_trait_id_str(&self, name: &str) -> TraitId {
        self.get_trait_id_str(name)
            .unwrap_or_else(|| panic!("trait `{name}` not found in module #{}", self.module_id()))
    }

    /// Look-up a std trait while building the std module.
    pub fn expect_std_trait_id_in_current_module(&self, name: &str) -> TraitId {
        assert_eq!(
            self.module_id(),
            STD_MODULE_ID,
            "std trait lookup in current module requires the std module"
        );
        self.expect_trait_id_str(name)
    }

    /// Look-up a trait by string name in another module.
    pub(crate) fn expect_trait_id_str_in_module(
        module_id: ModuleId,
        modules: &Modules,
        name: &str,
    ) -> TraitId {
        modules
            .get(module_id)
            .and_then(|entry| entry.module())
            .and_then(|module| module.get_trait_id_str(name))
            .unwrap_or_else(|| panic!("trait `{name}` not found in module #{module_id}"))
    }

    /// Look-up a std trait in the registered std module.
    pub(crate) fn expect_std_trait_id(modules: &Modules, name: &str) -> TraitId {
        Self::expect_trait_id_str_in_module(STD_MODULE_ID, modules, name)
    }

    /// Look-up a trait definition by name in this module.
    pub fn get_trait(&self, name: Ustr) -> Option<&Trait> {
        self.get_trait_id(name).map(|id| self.trait_def(id))
    }

    /// Look-up a trait definition by name in this module, using &str.
    pub fn get_trait_str(&self, name: &str) -> Option<&Trait> {
        self.get_trait(ustr(name))
    }

    /// Return the trait definition for a trait id owned by this module.
    pub fn trait_def(&self, id: TraitId) -> &Trait {
        assert_eq!(id.module, self.module_id());
        &self.traits[id.index.as_index()]
    }

    /// Return the trait definition for a trait id owned by this module, if the id is valid.
    pub fn try_trait_def(&self, id: TraitId) -> Option<&Trait> {
        (id.module == self.module_id())
            .then(|| self.traits.get(id.index.as_index()))
            .flatten()
    }

    /// Return the trait name for a trait id owned by this module, if the id is valid.
    pub fn try_trait_name(&self, id: TraitId) -> Option<Ustr> {
        (id.module == self.module_id())
            .then(|| {
                self.traits
                    .get(id.index.as_index())
                    .map(|trait_def| trait_def.name)
            })
            .flatten()
    }

    // Trait implementations

    /// Add a native concrete trait implementation with no associated const values.
    pub(crate) fn add_native_concrete_impl(
        &mut self,
        trait_id: TraitId,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        functions: impl Into<Vec<Function>>,
    ) {
        self.add_concrete_impl_no_locals(trait_id, input_tys, output_tys, [], functions);
    }

    /// Add a concrete trait implementation with explicit output effects, raw functions and no local variables.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types and effects.
    /// The caller is responsible to ensure that the input/output types and output effects match the trait definition
    /// and that the constraints are satisfied.
    pub fn add_concrete_impl_with_effects_no_locals(
        &mut self,
        trait_id: TraitId,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        output_effs: impl Into<Vec<EffType>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<Function>>,
    ) {
        assert_eq!(trait_id.module, self.module_id());
        let input_tys = input_tys.into();
        let is_value = self.traits[trait_id.index.as_index()].name == VALUE_TRAIT_NAME;
        self.mark_custom_value_impl_for_inputs(is_value, &input_tys);
        let trait_def = &self.traits[trait_id.index.as_index()];
        let functions: Vec<_> = functions
            .into()
            .into_iter()
            .map(|f| (f, Vec::new()))
            .collect();
        let mut fn_collector = FunctionCollector::new(self.functions.len());
        let modules = Modules::new();
        let qualified_name_env = qualified_name_env_from_module_fields!(self, &modules);
        self.impls.add_concrete_raw(
            trait_id,
            trait_def,
            input_tys,
            output_tys,
            output_effs,
            associated_const_values,
            functions,
            &mut self.hir_arena,
            &mut fn_collector,
            &qualified_name_env,
        );
        self.add_collected_functions(fn_collector);
    }

    /// Add a blanket trait implementation with explicit output effects, raw functions and no local variables.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types and effects.
    /// The caller is responsible to ensure that the input/output types and output effects match the trait definition
    /// and that the provided constraints are consistent with the trait definition.
    pub fn add_blanket_impl_with_effects_no_locals(
        &mut self,
        trait_id: TraitId,
        sub_key: BlanketTraitImplSubKey,
        output_tys: impl Into<Vec<Type>>,
        output_effs: impl Into<Vec<EffType>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<Function>>,
    ) {
        assert_eq!(trait_id.module, self.module_id());
        let is_value = self.traits[trait_id.index.as_index()].name == VALUE_TRAIT_NAME;
        self.mark_custom_value_impl_for_inputs(is_value, &sub_key.input_tys);
        let trait_def = &self.traits[trait_id.index.as_index()];
        let functions: Vec<_> = functions
            .into()
            .into_iter()
            .map(|f| (f, Vec::new()))
            .collect();
        let mut fn_collector = FunctionCollector::new(self.functions.len());
        let modules = Modules::new();
        let default_prerequisites = if trait_def.default_methods.iter().any(Option::is_some) {
            extra_parameters_from_constraints(&sub_key.constraints, ModuleEnv::new(self, &modules))
                .requirements
        } else {
            Vec::new()
        };
        let qualified_name_env = qualified_name_env_from_module_fields!(self, &modules);
        self.impls.add_blanket_raw(
            trait_id,
            trait_def,
            sub_key,
            &default_prerequisites,
            output_tys,
            output_effs,
            associated_const_values,
            functions,
            &mut self.hir_arena,
            &mut fn_collector,
            &qualified_name_env,
        );
        self.add_collected_functions(fn_collector);
    }

    /// Add a concrete trait implementation to this module, with raw functions and no local variables.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the constraints are satisfied.
    pub fn add_concrete_impl_no_locals(
        &mut self,
        trait_id: TraitId,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<Function>>,
    ) {
        let functions: Vec<_> = functions
            .into()
            .into_iter()
            .map(|f| (f, Vec::new()))
            .collect();
        self.add_concrete_impl(
            trait_id,
            input_tys,
            output_tys,
            associated_const_values,
            functions,
        );
    }

    /// Add a concrete trait implementation with an explicit trait definition and no local variables.
    pub fn add_concrete_impl_for_trait_def_no_locals(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<Function>>,
    ) -> LocalImplId {
        let functions: Vec<_> = functions
            .into()
            .into_iter()
            .map(|f| (f, Vec::new()))
            .collect();
        self.add_concrete_impl_for_trait_def(
            trait_id,
            trait_def,
            input_tys,
            output_tys,
            associated_const_values,
            functions,
        )
    }

    /// Add a concrete trait implementation to this module, with raw functions.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the constraints are satisfied.
    pub fn add_concrete_impl(
        &mut self,
        trait_id: TraitId,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<(Function, Vec<LocalDecl>)>>,
    ) {
        assert_eq!(trait_id.module, self.module_id());
        let input_tys = input_tys.into();
        let trait_name = self.traits[trait_id.index.as_index()].name;
        debug_assert!(
            trait_name != TRIVIAL_COPY_TRAIT_NAME || trait_id.module == self.module_id(),
            "native TrivialCopy opt-ins must be registered in the trait's canonical module"
        );
        self.mark_custom_value_impl_for_inputs(trait_name == VALUE_TRAIT_NAME, &input_tys);
        let trait_def = &self.traits[trait_id.index.as_index()];
        // Add the impl, collecting new functions
        let mut fn_collector = FunctionCollector::new(self.functions.len());
        let modules = Modules::new();
        let qualified_name_env = qualified_name_env_from_module_fields!(self, &modules);
        self.impls.add_concrete_raw(
            trait_id,
            trait_def,
            input_tys,
            output_tys,
            [],
            associated_const_values,
            functions,
            &mut self.hir_arena,
            &mut fn_collector,
            &qualified_name_env,
        );
        self.add_collected_functions(fn_collector);
    }

    /// Add a concrete trait implementation using an explicit trait definition.
    ///
    /// This is needed for tests and setup code that add an implementation of a
    /// trait owned by another module while constructing a module directly.
    pub fn add_concrete_impl_for_trait_def(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<(Function, Vec<LocalDecl>)>>,
    ) -> LocalImplId {
        let input_tys = input_tys.into();
        debug_assert!(
            trait_def.name != TRIVIAL_COPY_TRAIT_NAME || trait_id.module == self.module_id(),
            "native TrivialCopy opt-ins must be registered in the trait's canonical module"
        );
        self.mark_custom_value_impl_for_inputs(trait_def.name == VALUE_TRAIT_NAME, &input_tys);
        // Add the impl, collecting new functions
        let mut fn_collector = FunctionCollector::new(self.functions.len());
        let modules = Modules::new();
        let qualified_name_env = qualified_name_env_from_module_fields!(self, &modules);
        let impl_id = self.impls.add_concrete_raw(
            trait_id,
            trait_def,
            input_tys,
            output_tys,
            [],
            associated_const_values,
            functions,
            &mut self.hir_arena,
            &mut fn_collector,
            &qualified_name_env,
        );
        self.add_collected_functions(fn_collector);
        impl_id
    }

    /// Add a blanket trait implementation to this module, with raw functions and no local variables.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the provided constraints are consistent with the trait definition.
    pub fn add_blanket_impl_no_locals(
        &mut self,
        trait_id: TraitId,
        sub_key: BlanketTraitImplSubKey,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<Function>>,
    ) {
        let functions: Vec<_> = functions
            .into()
            .into_iter()
            .map(|f| (f, Vec::new()))
            .collect();
        self.add_blanket_impl(
            trait_id,
            sub_key,
            output_tys,
            associated_const_values,
            functions,
        );
    }

    /// Add a blanket trait implementation to this module, with raw functions.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the provided constraints are consistent with the trait definition.
    pub fn add_blanket_impl(
        &mut self,
        trait_id: TraitId,
        sub_key: BlanketTraitImplSubKey,
        output_tys: impl Into<Vec<Type>>,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        functions: impl Into<Vec<(Function, Vec<LocalDecl>)>>,
    ) {
        assert_eq!(trait_id.module, self.module_id());
        let is_value = self.traits[trait_id.index.as_index()].name == VALUE_TRAIT_NAME;
        self.mark_custom_value_impl_for_inputs(is_value, &sub_key.input_tys);
        let trait_def = &self.traits[trait_id.index.as_index()];
        // Add the impl, collecting new functions
        let mut fn_collector = FunctionCollector::new(self.functions.len());
        let modules = Modules::new();
        let default_prerequisites = if trait_def.default_methods.iter().any(Option::is_some) {
            extra_parameters_from_constraints(&sub_key.constraints, ModuleEnv::new(self, &modules))
                .requirements
        } else {
            Vec::new()
        };
        let qualified_name_env = qualified_name_env_from_module_fields!(self, &modules);
        self.impls.add_blanket_raw(
            trait_id,
            trait_def,
            sub_key,
            &default_prerequisites,
            output_tys,
            [],
            associated_const_values,
            functions,
            &mut self.hir_arena,
            &mut fn_collector,
            &qualified_name_env,
        );
        self.add_collected_functions(fn_collector);
    }

    /// Add a concrete or blanket trait implementation to this module, using already-added local functions.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_emitted_impl(
        &mut self,
        trait_id: TraitId,
        emit_output: EmitTraitOutput,
        associated_const_values: impl Into<Vec<LiteralValue>>,
        associated_const_getters: impl Into<Vec<LocalFunctionId>>,
        associated_const_tys: impl IntoIterator<Item = Type>,
        public: bool,
        source_span: Option<Location>,
        others: &Modules,
    ) -> LocalImplId {
        let associated_const_values = associated_const_values.into();
        let associated_const_getters = associated_const_getters.into();
        let is_blanket = emit_output.ty_var_count != 0 || emit_output.eff_var_count != 0;
        if is_blanket {
            let expected = (0..emit_output.ty_var_count)
                .map(TypeVar::new)
                .collect::<Vec<_>>();
            for id in &emit_output.functions {
                assert_eq!(
                    self.functions[id.as_index()]
                        .definition
                        .ty_scheme
                        .ty_quantifiers,
                    expected,
                    "blanket methods must quantify every impl type variable in canonical order"
                );
            }
        }
        let dictionary_ty =
            self.computer_dictionary_ty(&emit_output.functions, associated_const_tys);
        let mut entry_requirements = emit_output.method_requirements;
        entry_requirements.extend(associated_const_getters.iter().map(|id| {
            DictionaryEntryRequirements::from_callable(
                self.functions[id.as_index()]
                    .definition
                    .ty_scheme
                    .extra_parameters(ModuleEnv::new(self, others))
                    .requirements,
            )
        }));
        let (captures, mappings) =
            dictionary_capture_plan(trait_id, &emit_output.input_tys, &entry_requirements);
        let parents = ModuleEnv::new(self, others)
            .trait_def(trait_id)
            .parent_slots(
                &emit_output.input_tys,
                &emit_output.output_tys,
                &emit_output.output_effs,
            );
        let dictionary_value = build_capturing_dictionary_value(
            &emit_output.functions,
            &associated_const_getters,
            captures,
            mappings,
        )
        .with_parents(parents);
        let mut imp = TraitImpl::new(
            trait_id,
            emit_output.input_tys.to_vec(),
            emit_output.output_tys,
            emit_output.output_effs,
            emit_output.functions,
            dictionary_value,
            dictionary_ty,
            public,
            source_span,
        )
        .with_associated_const_values(associated_const_values)
        .with_associated_const_getters(associated_const_getters);
        imp.generic_names = emit_output.generic_names;
        if !is_blanket {
            let key = ConcreteTraitImplKey::new(trait_id, emit_output.input_tys);
            self.impls.add_concrete_struct(key, imp)
        } else {
            let sub_key = BlanketTraitImplSubKey::new(
                emit_output.input_tys,
                emit_output.ty_var_count,
                emit_output.eff_var_count,
                emit_output.constraints,
            );
            self.impls
                .add_blanket_struct(BlanketTraitImplKey::new(trait_id, sub_key), imp)
        }
    }

    /// Return a concrete implementation id by its key, if it exists in this module.
    pub fn get_concrete_impl_by_key(&self, key: &ConcreteTraitImplKey) -> Option<&LocalImplId> {
        self.impls.concrete().get(key)
    }

    /// Return the dictionary generated in this module from a blanket implementation for the given
    /// application, if one exists.
    pub fn get_generated_impl(
        &self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Option<&LocalImplId> {
        self.impls.application_key_to_id.get(&application_key(
            trait_id,
            input_tys,
            Some(output_tys),
            Some(output_effs),
        ))
    }

    /// Return a set of blanket implementations by their trait id, if any exist in this module.
    pub fn get_blanket_impl_by_key(&self, key: &TraitId) -> Option<&BlanketTraitImpls> {
        self.impls.blanket().get(key)
    }

    /// Return a trait implementation's data by ID.
    pub fn get_impl_data(&self, impl_id: LocalImplId) -> Option<&TraitImpl> {
        self.impls.data.get(impl_id.as_index())
    }

    /// Return a trait implementation's data by trait key.
    pub fn get_impl_data_by_trait_key(&self, key: &TraitKey) -> Option<&TraitImpl> {
        self.impls.get_impl_by_key(key)
    }

    /// Return a trait implementation's local ID by trait key.
    pub fn get_impl_id_by_trait_key(&self, key: &TraitKey) -> Option<LocalImplId> {
        self.impls.get_impl_id_by_key(key)
    }

    /// Return a trait trait by implementation ID.
    pub fn get_impl_trait_key_by_id(&self, impl_id: LocalImplId) -> Option<TraitKey> {
        self.impls.get_key_by_local_id(impl_id)
    }

    /// Get the number of trait implementations in this module.
    pub fn impl_count(&self) -> usize {
        self.impls.data.len()
    }

    // General module queries

    /// Check if this module is "empty" (has no meaningful content)
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
            && self.type_aliases.is_empty()
            && self.type_defs.is_empty()
            && self.traits.is_empty()
            && self.impls.is_empty()
    }

    /// Return an iterator over the names of all own symbols in this module.
    pub fn own_symbols(&self) -> impl Iterator<Item = Ustr> + use<'_> {
        self.def_table.iter_names().copied()
    }

    /// Return an iterator over public own symbols in this module.
    pub fn public_symbols(&self) -> impl Iterator<Item = Ustr> + use<'_> {
        self.def_table
            .iter_named()
            .filter_map(|(name, def)| def.visibility.is_public().then_some(*name))
    }

    /// Return the declared visibility for a module-level symbol.
    pub fn symbol_visibility(&self, name: Ustr) -> Option<Visibility> {
        self.def_table
            .get_by_name(&name)
            .map(|(_, def)| def.visibility)
    }

    /// Return whether a symbol can be named from the given module.
    pub fn is_symbol_accessible_from(&self, name: Ustr, from_module: ModuleId) -> bool {
        self.symbol_visibility(name)
            .is_some_and(|visibility| self.module_id() == from_module || visibility.is_public())
    }

    /// Return whether a type definition owned by this module is accessible from the given module.
    pub fn is_type_def_accessible_from(&self, id: TypeDefId, from_module: ModuleId) -> bool {
        if id.module != self.module_id() {
            return false;
        }
        self.try_type_def_name(id)
            .is_some_and(|name| self.is_symbol_accessible_from(name, from_module))
    }

    fn module_for<'a>(&'a self, module_id: ModuleId, others: &'a Modules) -> Option<&'a Module> {
        if module_id == self.module_id() {
            return Some(self);
        }
        others.get(module_id).and_then(|entry| entry.module())
    }

    fn is_type_visible_by(
        &self,
        ty: Type,
        others: &Modules,
        is_named_type_visible: impl Fn(&Module, TypeDefId) -> bool + Copy,
    ) -> bool {
        use TypeKind::*;
        match &*ty.data() {
            Variable(_) | Native(_) | Never => true,
            Variant(fields) | Record(fields) => fields
                .iter()
                .all(|(_, ty)| self.is_type_visible_by(*ty, others, is_named_type_visible)),
            Tuple(fields) => fields
                .iter()
                .all(|ty| self.is_type_visible_by(*ty, others, is_named_type_visible)),
            Function(function) => {
                function
                    .args
                    .iter()
                    .all(|arg| self.is_type_visible_by(arg.ty, others, is_named_type_visible))
                    && self.is_type_visible_by(function.ret, others, is_named_type_visible)
            }
            Subscript(subscript) => {
                subscript
                    .args
                    .iter()
                    .all(|arg| self.is_type_visible_by(arg.ty, others, is_named_type_visible))
                    && self.is_type_visible_by(subscript.ret, others, is_named_type_visible)
            }
            Named(named) => {
                self.is_type_def_ref_visible_by(named.def, others, is_named_type_visible)
                    && named
                        .params
                        .iter()
                        .all(|ty| self.is_type_visible_by(*ty, others, is_named_type_visible))
            }
        }
    }

    fn is_type_def_ref_visible_by(
        &self,
        id: TypeDefId,
        others: &Modules,
        is_named_type_visible: impl Fn(&Module, TypeDefId) -> bool + Copy,
    ) -> bool {
        self.module_for(id.module, others)
            .is_some_and(|module| is_named_type_visible(module, id))
    }

    /// Return whether a trait can be named from the given module.
    pub(crate) fn is_trait_accessible_from(
        &self,
        trait_id: TraitId,
        from_module: ModuleId,
        others: &Modules,
    ) -> bool {
        self.is_trait_visible_by(trait_id, others, |module, trait_name| {
            module.is_symbol_accessible_from(trait_name, from_module)
        })
    }

    pub(crate) fn is_type_public(&self, ty: Type, others: &Modules) -> bool {
        self.is_type_visible_by(ty, others, Module::is_type_def_public)
    }

    /// The first private type that `item` names, in visiting order.
    pub(crate) fn first_private_type(
        &self,
        item: &impl TypeLike,
        others: &Modules,
    ) -> Option<(PrivateNameKind, Ustr)> {
        struct Find<'a> {
            module: &'a Module,
            others: &'a Modules,
            found: Option<(PrivateNameKind, Ustr)>,
        }
        impl TypeInnerVisitor for Find<'_> {
            fn visit_ty_kind_start(&mut self, ty: &TypeKind) {
                if self.found.is_none()
                    && let TypeKind::Named(named) = ty
                    && !self.module.is_type_def_ref_visible_by(
                        named.def,
                        self.others,
                        Module::is_type_def_public,
                    )
                {
                    self.found = self
                        .module
                        .module_for(named.def.module, self.others)
                        .and_then(|module| module.try_type_def_name(named.def))
                        .map(|name| (PrivateNameKind::TypeDef, name));
                }
            }
        }
        let mut find = OncePerType::new(Find {
            module: self,
            others,
            found: None,
        });
        item.visit(&mut find);
        find.visitor.found
    }

    /// The first private trait or type that `requirement` names: its trait, then its types.
    pub(crate) fn first_private_name_in_requirement(
        &self,
        requirement: &PubTypeConstraint,
        others: &Modules,
    ) -> Option<(PrivateNameKind, Ustr)> {
        if let PubTypeConstraint::HaveTrait { trait_id, .. } = requirement
            && !self.is_trait_public(*trait_id, others)
        {
            return self
                .module_for(trait_id.module, others)
                .and_then(|module| module.try_trait_name(*trait_id))
                .map(|name| (PrivateNameKind::Trait, name));
        }
        self.first_private_type(requirement, others)
    }

    fn is_type_def_public(&self, id: TypeDefId) -> bool {
        self.try_type_def_name(id)
            .is_some_and(|name| self.is_symbol_public(name))
    }

    fn is_symbol_public(&self, name: Ustr) -> bool {
        self.symbol_visibility(name)
            .is_some_and(Visibility::is_public)
    }

    fn is_trait_public(&self, trait_id: TraitId, others: &Modules) -> bool {
        self.is_trait_visible_by(trait_id, others, Module::is_symbol_public)
    }

    fn is_trait_visible_by(
        &self,
        trait_id: TraitId,
        others: &Modules,
        is_named_trait_visible: impl Fn(&Module, Ustr) -> bool + Copy,
    ) -> bool {
        self.module_for(trait_id.module, others)
            .is_some_and(|module| {
                module
                    .try_trait_name(trait_id)
                    .is_some_and(|name| is_named_trait_visible(module, name))
            })
    }

    /// The owning input of an implementation in this module: its first input whose outermost
    /// type is defined in this module, with no bare type parameter among the inputs before it.
    /// It owns every application the implementation matches.
    pub(crate) fn owning_input(&self, input_tys: &[Type]) -> Option<Type> {
        for &ty in input_tys {
            let data = ty.data();
            if data
                .as_named()
                .is_some_and(|named| self.owns_type_def(named.def))
            {
                return Some(ty);
            }
            if data.as_variable().is_some() {
                return None;
            }
        }
        None
    }

    /// Return whether a trait implementation can be exported outside this module: unless its
    /// trait is private, it is private exactly when its owning input is a private type, so that
    /// no other module can implement or reach the applications it matches.
    pub(crate) fn is_trait_impl_exportable(
        &self,
        trait_id: TraitId,
        input_tys: &[Type],
        others: &Modules,
    ) -> bool {
        self.is_trait_public(trait_id, others)
            && self.owning_input(input_tys).is_none_or(|ty| {
                let def = ty.data().as_named().expect("an owning input is named").def;
                self.is_type_def_public(def)
            })
    }

    /// Host-built impls acquire the same declaration-derived visibility as source impls once
    /// their foreign trait definitions are available at registration.
    pub(crate) fn derive_impl_visibility(&mut self, others: &Modules) {
        let current = &*self;
        let visibility: Vec<_> = current
            .impls
            .concrete()
            .iter()
            .map(|(key, &id)| {
                (
                    id,
                    current.is_trait_impl_exportable(key.trait_id, &key.input_tys, others),
                )
            })
            .chain(
                current
                    .impls
                    .blanket()
                    .iter()
                    .flat_map(|(&trait_id, entries)| {
                        entries.iter().map(move |(key, &id)| {
                            (
                                id,
                                current.is_trait_impl_exportable(trait_id, &key.input_tys, others),
                            )
                        })
                    }),
            )
            .collect();
        let impls = Rc::make_mut(&mut self.impls.data);
        for (id, public) in visibility {
            impls[id.as_index()].public = public;
        }
    }

    /// Return all own definitions in this module.
    pub fn iter_definitions(
        &self,
    ) -> impl Iterator<Item = (LocalDefId, Option<Ustr>, DefKind)> + '_ {
        self.def_table
            .enumerates()
            .map(|(id, def, name)| (id, *name, def.kind))
    }

    /// Return the type for the source pos, if any.
    pub fn type_at(&self, pos: usize) -> Option<Type> {
        for function in self.functions.iter() {
            let ty = function
                .code
                .as_script()
                .and_then(|script_fn| hir::type_at(&self.hir_arena, script_fn.entry_node_id, pos));
            if ty.is_some() {
                return ty;
            }
        }
        None
    }

    /// Look-up a definition by name in this module.
    pub fn get_definition(&self, name: Ustr) -> Option<DefKind> {
        self.def_table.get_by_name(&name).map(|(_, def)| def.kind)
    }

    /// Look-up a member by name in this module or in any of the modules this module uses.
    /// Returns the module name if the member is from another module.
    /// The getter function is used to get the member from a module.
    pub(crate) fn get_member<'a, T>(
        &'a self,
        name: &'a str,
        others: &'a Modules,
        getter: &impl Fn(&'a str, &'a Self) -> Option<T>,
    ) -> Result<Option<(Option<ModuleId>, T)>, InternalCompilationError> {
        self.find_member(name, others, &|name, module, require_accessible| {
            if require_accessible && !module.is_symbol_accessible_from(ustr(name), self.module_id())
            {
                return None;
            }
            getter(name, module)
        })
    }

    /// Look up an unqualified local or imported member, letting the getter enforce item visibility.
    pub(crate) fn find_member<'a, T>(
        &'a self,
        name: &'a str,
        others: &'a Modules,
        getter: &impl Fn(&'a str, &'a Self, bool) -> Option<T>,
    ) -> Result<Option<(Option<ModuleId>, T)>, InternalCompilationError> {
        if let Some(t) = getter(name, self, false) {
            return Ok(Some((None, t)));
        }

        let u_name = ustr(name);
        if let Some(use_data) = self.uses.explicits.get(&u_name)
            && let Some((module_id, entry)) = others.get_by_name(&use_data.module)
            && let Some(module) = entry.module()
            && let Some(t) = getter(name, module, true)
        {
            return Ok(Some((Some(module_id), t)));
        }

        let mut matches = Vec::new();
        for wildcard_use in &self.uses.wildcards {
            if let Some((module_id, entry)) = others.get_by_name(&wildcard_use.module)
                && let Some(module) = entry.module()
                && let Some(t) = getter(name, module, true)
            {
                matches.push((wildcard_use, module_id, t));
            }
        }

        match matches.len() {
            0 => Ok(None),
            1 => {
                let (_, module_id, t) = matches.pop().unwrap();
                Ok(Some((Some(module_id), t)))
            }
            _ => {
                let occurrences = matches
                    .iter()
                    .map(|(w, _, _)| ImportSite {
                        module: w.module.clone(),
                        span: w.span,
                        kind: ImportKind::Module,
                    })
                    .collect();
                Err(internal_compilation_error!(NameImportedMultipleTimes {
                    name: u_name,
                    occurrences,
                }))
            }
        }
    }

    pub fn list_stats(&self) -> String {
        let mut stats = String::new();
        if !self.uses.explicits.is_empty() || !self.uses.wildcards.is_empty() {
            stats.push_str(&format!(
                "use directives: {} explicit, {} wildcards",
                self.uses.explicits.len(),
                self.uses.wildcards.len()
            ));
        }
        if !self.type_aliases.is_empty() {
            if !stats.is_empty() {
                stats.push_str(", ");
            }
            stats.push_str(&format!("type aliases: {}", self.type_aliases.type_len()));
        }
        if !self.type_defs.is_empty() {
            if !stats.is_empty() {
                stats.push_str(", ");
            }
            stats.push_str(&format!("new types: {}", self.type_defs.len()));
        }
        if !self.traits.is_empty() {
            if !stats.is_empty() {
                stats.push_str(", ");
            }
            stats.push_str(&format!("traits: {}", self.traits.len()));
        }
        if !self.impls.is_empty() {
            if !stats.is_empty() {
                stats.push_str(", ");
            }
            stats.push_str(&format!("trait implementations: {}", self.impls.len()));
        }
        if !self.functions.is_empty() {
            if !stats.is_empty() {
                stats.push_str(", ");
            }
            let named_count = self
                .def_table
                .iter()
                .filter(|(def, name)| {
                    if !def.kind.is_function() {
                        false
                    } else {
                        name.is_some_and(|name| self.is_non_trait_local_function(name))
                    }
                })
                .count();
            stats.push_str(&format!("named functions: {}", named_count));
            if self.functions.len() > named_count {
                let unnamed_count = self.functions.len() - named_count;
                stats.push_str(&format!(", trait impl functions: {}", unnamed_count));
            }
        }
        stats
    }

    /*
    /// Check if this module's interface is compatible with another (i.e., no dependents need recompilation).
    /// Uses hash collision detection and looks up actual function data when hashes match.
    pub fn is_interface_compatible_with(&self, other: &Self) -> bool {
        // 1. Functions: Check if all functions that existed before are still compatible.
        for other_fn in &other.functions {
            match self
                .functions
                .iter()
                .find(|this_fn| this_fn.name == other_fn.name)
            {
                Some(this_fn) => {
                    if this_fn.interface_hash != other_fn.interface_hash {
                        return false; // Interface definitely changed
                    }
                    // Hash collision detection: if hashes match, verify actual signatures
                    if this_fn.function.definition.signature()
                        != other_fn.function.definition.signature()
                    {
                        return false; // Hash collision - signatures actually differ
                    }
                }
                None => return false, // Symbol was removed
            }
        }

        // 2. Concrete trait implementations: ensure previously exported impls remain compatible.
        for (other_key, other_impl_id) in other.impls.concrete().iter() {
            // Find matching impl by trait name and TraitReq value, as currently it is stable.
            let maybe_this = self
                .impls
                .concrete()
                .iter()
                .find(|(this_key, _)| *this_key == other_key);

            let Some((_, this_impl_id)) = maybe_this else {
                return false; // Previously available impl no longer exists
            };

            // Compare method interface hashes (same order as functions)
            let this_impl = &self.impls.data[this_impl_id.as_index()];
            let other_impl = &other.impls.data[other_impl_id.as_index()];
            if this_impl.interface_hash != other_impl.interface_hash {
                return false; // Method interfaces changed
            }
            // Has hash matches, verify actual signatures
            for (this_f_id, other_f_id) in this_impl.methods.iter().zip(other_impl.methods.iter()) {
                let this_f = &self.functions[this_f_id.as_index()];
                let other_f = &other.functions[other_f_id.as_index()];
                if this_f.function.definition.signature() != other_f.function.definition.signature()
                {
                    return false; // Hash collision - signatures actually differ
                }
            }

            // Compare output types (associated/derived outputs)
            if this_impl.output_tys != other_impl.output_tys {
                return false; // Output types changed
            }
        }

        // 3. Blanket trait implementations: ensure previously exported impls remain compatible.
        todo!("check blanket impls");

        true // All existing symbols and impls are compatible (new ones are OK)
    }
    */

    pub(crate) fn computer_dictionary_ty(
        &self,
        function_ids: &[LocalFunctionId],
        associated_const_tys: impl IntoIterator<Item = Type>,
    ) -> Type {
        let tys: Vec<_> = function_ids
            .iter()
            .map(|id| {
                let function = &self
                    .functions
                    .get(id.as_index())
                    .expect("Invalid function ID");
                Type::function_type(function.definition.ty_scheme.ty.clone())
            })
            .collect();
        TraitImpls::dictionary_ty(tys, associated_const_tys)
    }

    fn should_show_symbol(&self, name: Ustr, show_private_items: bool) -> bool {
        show_private_items
            || self
                .symbol_visibility(name)
                .is_some_and(Visibility::is_public)
    }

    pub fn is_generated_lambda_name(name: Ustr) -> bool {
        name.as_str().starts_with(GENERATED_LAMBDA_PREFIX)
    }

    fn should_show_named_function(
        &self,
        name: Ustr,
        show_all_functions: bool,
        show_private_items: bool,
    ) -> bool {
        if !self.should_show_symbol(name, show_private_items) {
            return false;
        }
        if Self::is_generated_lambda_name(name) {
            return show_all_functions;
        }
        show_all_functions || self.is_non_trait_local_function(name)
    }

    fn format_with_modules(
        &self,
        f: &mut fmt::Formatter,
        modules: &Modules,
        show_details: bool,
        show_all_functions: bool,
        show_private_items: bool,
    ) -> fmt::Result {
        let env = ModuleEnv::new(self, modules);
        if !self.uses.explicits.is_empty() {
            writeln!(
                f,
                "Explicit use directives ({}):",
                self.uses.explicits.len()
            )?;
            for (symbol, use_data) in self.uses.explicits.iter() {
                writeln!(f, "  {}: {}", use_data.module, symbol)?;
            }
            writeln!(f, "\n")?;
        }
        if !self.uses.wildcards.is_empty() {
            writeln!(
                f,
                "Wildcard use directives ({}):",
                self.uses.wildcards.len()
            )?;
            for wildcard_use in self.uses.wildcards.iter() {
                writeln!(f, "  {}: *", wildcard_use.module)?;
            }
            writeln!(f, "\n")?;
        }
        let type_aliases = self
            .type_aliases
            .type_entries()
            .filter(|alias| self.should_show_symbol(alias.name, show_private_items))
            .collect::<Vec<_>>();
        if !type_aliases.is_empty() {
            writeln!(f, "Type aliases ({}):\n", type_aliases.len())?;
            for alias in type_aliases {
                if let Some(doc) = alias.doc_with_fallback(&env) {
                    for line in doc.split('\n') {
                        writeln!(f, "/// {line}")?;
                    }
                }
                write_identifier(f, alias.name.as_str())?;
                let names = GenericNames::declared(&alias.generic_params, &[]);
                let ty_vars = (0..alias.ty_var_count).map(TypeVar::new).collect_vec();
                let scope = GenericScope::of_binder(&names, &ty_vars, &[], &[], &env);
                if let Some(generic_params) = scope.own_generic_param_list() {
                    write!(f, "{generic_params}")?;
                }
                let type_env = scope.type_display_env();
                // The definition spells out its type, which an alias of this module, this one
                // first, would name: by an alias of a used module, as `int`, or by its constructor.
                let used_alias =
                    env.used_type_alias_name_with(alias.ty, |ty| type_env.format_type(ty));
                match used_alias {
                    Some(name) => writeln!(f, ": {name}")?,
                    None => writeln!(f, ": {}", alias.ty.data().format_with(&type_env))?,
                }
            }
            writeln!(f, "\n")?;
        }
        let bare_native_aliases = self
            .type_aliases
            .bare_native_iter()
            .filter(|(name, _)| self.should_show_symbol(*name, show_private_items))
            .collect::<Vec<_>>();
        if !bare_native_aliases.is_empty() {
            writeln!(
                f,
                "Bare native type aliases ({}):\n",
                bare_native_aliases.len()
            )?;
            for (name, native) in bare_native_aliases {
                writeln!(f, "{}: {}", name, native.type_name())?;
            }
            writeln!(f, "\n")?;
        }
        let type_defs = self
            .type_defs
            .iter()
            .filter(|decl| self.should_show_symbol(decl.name(), show_private_items))
            .collect::<Vec<_>>();
        if !type_defs.is_empty() {
            writeln!(f, "New types ({}):\n", type_defs.len())?;
            for decl in type_defs {
                decl.def().format_details(&env, f)?;
                writeln!(f)?;
            }
            writeln!(f, "\n")?;
        }
        let traits = self
            .traits
            .iter()
            .filter(|trait_def| self.should_show_symbol(trait_def.name, show_private_items))
            .collect::<Vec<_>>();
        if !traits.is_empty() {
            writeln!(f, "Traits ({}):\n", traits.len())?;
            for trait_def in traits {
                writeln!(f, "{}", trait_def.format_with(&env))?;
            }
            writeln!(f)?;
        }
        let shown_impl_count = self
            .impls
            .data
            .iter()
            .filter(|imp| show_private_items || imp.public)
            .count();
        if shown_impl_count > 0 {
            writeln!(f, "Trait implementations ({}):\n", shown_impl_count)?;
            let level = if show_details {
                DisplayFilter::MethodCode
            } else {
                DisplayFilter::MethodDefinitions
            };
            let filter = |_: TraitId, id: LocalImplId| {
                if show_private_items || self.impls.get_impl_by_local_id(id).public {
                    level
                } else {
                    DisplayFilter::Hide
                }
            };
            self.impls.fmt_with_filter(f, &env, filter)?;
        }
        if !self.functions.is_empty() {
            let named_count = self
                .iter_named_functions()
                .filter(|&(name, _)| {
                    self.should_show_named_function(name, show_all_functions, show_private_items)
                })
                .count();
            writeln!(f, "Non-trait impl functions ({}):\n", named_count)?;
            for (i, (name, id)) in self.iter_named_function_ids().enumerate() {
                if !self.should_show_named_function(name, show_all_functions, show_private_items) {
                    continue;
                }
                let function = &self.functions[id.as_index()];
                let scope = GenericScope::of_function(self, id, &env);
                function
                    .definition
                    .fmt_with_name_and_scope(f, name, "", &scope)?;
                writeln!(f, " (#{i})")?;
                if show_details {
                    function.fmt_code(f, &scope.type_display_env())?;
                    writeln!(f)?;
                }
            }
            let mut hidden_trait_functions = 0;
            let mut hidden_lambdas = 0;
            let mut hidden_private_functions = 0;
            let mut hidden_anonymous_functions = self.functions.len();
            for (name, _) in self.iter_named_functions() {
                hidden_anonymous_functions -= 1;
                if self.should_show_named_function(name, show_all_functions, show_private_items) {
                    continue;
                }
                if Self::is_generated_lambda_name(name) {
                    hidden_lambdas += 1;
                } else if !self.is_non_trait_local_function(name) {
                    hidden_trait_functions += 1;
                } else if !self.should_show_symbol(name, show_private_items) {
                    hidden_private_functions += 1;
                }
            }
            let hidden_private_items = if show_private_items {
                0
            } else {
                self.def_table
                    .iter_named()
                    .filter(|(_, def)| !def.kind.is_function() && !def.visibility.is_public())
                    .count()
            };
            let hidden = [
                (hidden_trait_functions, "trait impl functions"),
                (hidden_lambdas, "generated lambda functions"),
                (hidden_private_functions, "private functions"),
                (hidden_private_items, "private items"),
                (hidden_anonymous_functions, "anonymous functions"),
            ]
            .into_iter()
            .filter(|(count, _)| *count > 0)
            .map(|(count, label)| format!("{count} {label}"))
            .join(", ");
            if !hidden.is_empty() {
                writeln!(f, "\nNot showing {hidden}.")?;
            }
        }
        Ok(())
    }
}

impl FormatWith<Modules> for Module {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &Modules) -> fmt::Result {
        self.format_with_modules(f, data, false, false, true)
    }
}

impl FormatWith<ModuleRegistry<'_>> for Module {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &ModuleRegistry<'_>) -> fmt::Result {
        self.format_with_modules(f, data.raw(), false, false, true)
    }
}

pub struct ShowModuleWithOptions<'a> {
    pub modules: ModuleRegistry<'a>,
    pub show_details: bool,
    pub show_all_functions: bool,
    pub show_private_items: bool,
}

impl<'a> ShowModuleWithOptions<'a> {
    pub fn new(modules: ModuleRegistry<'a>, show_details: bool, show_all_functions: bool) -> Self {
        Self {
            modules,
            show_details,
            show_all_functions,
            show_private_items: show_details,
        }
    }

    pub fn public(modules: ModuleRegistry<'a>) -> Self {
        Self {
            modules,
            show_details: false,
            show_all_functions: false,
            show_private_items: false,
        }
    }
}

impl FormatWith<ShowModuleWithOptions<'_>> for Module {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, options: &ShowModuleWithOptions) -> fmt::Result {
        self.format_with_modules(
            f,
            options.modules.raw(),
            options.show_details,
            options.show_all_functions,
            options.show_private_items,
        )
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{
        eval::{EvalCtx, EvalResult, ValOrMut},
        hir::{
            function::{ArgConvention, Callable},
            native_functions::NativeOptionalFnN,
            value::Value,
        },
        std::{logic::bool_type, math::int_type, option::option_type},
        types::{
            effects::no_effects,
            r#type::{FnType, TypeDisplayEnv},
        },
    };

    /// Deliberately lacks the optional C protocol: registration must reject its boxed result.
    #[derive(Clone)]
    struct OptionalWithoutNativeEntry;

    impl Callable for OptionalWithoutNativeEntry {
        fn call(&self, args: Vec<ValOrMut>, _: &mut EvalCtx) -> EvalResult {
            for arg in args {
                arg.discard_storage();
            }
            Ok(Value::unit_variant(ustr("None")))
        }
        fn runtime_argument_passing(&self) -> Option<&[ArgConvention]> {
            Some(&[])
        }
        fn format_ind(
            &self,
            f: &mut fmt::Formatter,
            _: &[ELocalDecl],
            _: &TypeDisplayEnv,
            _: usize,
            _: usize,
        ) -> fmt::Result {
            f.write_str("OptionalWithoutNativeEntry")
        }
    }

    pub(crate) fn optional_without_native_entry_fixture(result: Type) -> ModuleFunction {
        ModuleFunction::new(
            CallableDefinition::new_infer_quantifiers(
                FnType::new_by_val([], result, no_effects()),
                [],
                "test",
            ),
            Box::new(OptionalWithoutNativeEntry),
            None,
            vec![],
        )
    }

    #[test]
    #[should_panic(expected = "Option-shaped result representation")]
    fn registration_rejects_boxed_native_option_construction() {
        let mut module = Module::new(ModuleId::new(91), Path::single_str("boxed-option"));
        module.add_function(
            ustr("boxed_option"),
            optional_without_native_entry_fixture(option_type(int_type())),
        );
    }

    #[test]
    #[should_panic(expected = "Option-shaped result representation")]
    fn anonymous_registration_rejects_boxed_native_option_construction() {
        let mut module = Module::new(ModuleId::new(94), Path::single_str("anonymous-option"));
        module.add_function_anonymous(optional_without_native_entry_fixture(option_type(
            int_type(),
        )));
    }

    #[test]
    fn unique_generated_name_adds_collision_suffixes() {
        let existing = FxHashSet::from_iter([
            ustr("generated#impl:12345678"),
            ustr("generated#impl:12345678-1"),
        ]);

        assert_eq!(
            unique_generated_name(ustr("fresh#impl:12345678"), |name| existing.contains(&name)),
            ustr("fresh#impl:12345678")
        );
        assert_eq!(
            unique_generated_name(ustr("generated#impl:12345678"), |name| existing
                .contains(&name)),
            ustr("generated#impl:12345678-2")
        );
    }

    #[test]
    #[should_panic(expected = "result representation is not None(()) | Some((T,))")]
    fn registration_rejects_optional_entry_for_a_non_option_result() {
        let mut module = Module::new(ModuleId::new(92), Path::single_str("not-option"));
        module.add_function(
            ustr("not_option"),
            NativeOptionalFnN::from_rust(Some::<isize>, int_type()).description(
                ["value"],
                "test",
                no_effects(),
            ),
        );
    }

    #[test]
    #[should_panic(expected = "Rust Option payload does not match")]
    fn registration_rejects_a_mismatched_optional_payload() {
        let mut module = Module::new(ModuleId::new(93), Path::single_str("wrong-option"));
        module.add_function(
            ustr("wrong_option"),
            NativeOptionalFnN::from_rust(Some::<isize>, option_type(bool_type())).description(
                ["value"],
                "test",
                no_effects(),
            ),
        );
    }
}

// impl FormatWith<ModuleEnv<'_>> for LocalFunction {
//     fn fmt_with(&self, f: &mut std::fmt::Formatter, env: &ModuleEnv<'_>) -> std::fmt::Result {
//         self.function
//             .definition
//             .fmt_with_name_and_module_env(f, self.name, "", env)?;
//         self.function.code.borrow().format_ind(f, env, 1, 1)
//     }
// }
