// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{fmt, hash::Hash, mem, rc::Rc};

use derive_new::new;
use enum_as_inner::EnumAsInner;
use indexmap::IndexMap;
use itertools::Itertools;
use rustc_hash::{FxBuildHasher, FxHashSet};
use ustr::Ustr;

use crate::{
    FxHashMap,
    containers::b,
    define_id_type,
    format::{FormatWith, write_with_separator_and_format_fn},
    hir::{
        ENodeArena, NodeArena,
        dictionary::{DictionaryReq, StaticEvidence},
        function::{CallableDefinition, Function, PendingScriptFunction, ScriptFunction},
        hir_syn,
        value::LiteralValue,
    },
    module::{
        Def, DefKind, DefTable, ExtraParameterId, GenericNames, GenericScope, LocalDecls,
        LocalFunctionId, LocalTraitId, ModuleEnv, ModuleFunction, ModuleId, PendingImpls,
        PendingModuleFunction, QualifiedNameEnv, TraitId, Visibility, WrittenWhereClause,
        id::{Id, IdVec},
        unique_generated_name,
    },
    parser::location::Location,
    std::value::{
        is_function_surface_only_value_trait_application, is_value_trait,
        is_value_trait_for_function_type,
    },
    types::{
        effects::{EffType, EffectVar},
        r#trait::{Trait, TraitAssociatedConstIndex, TraitDictionaryEntryIndex, TraitMethodIndex},
        trait_solver::UniformDictionaryKey,
        r#type::{
            FnType, Type, TypeKind, TypeVar, fmt_fn_type_with_arg_names,
            format_effect_binding_value_with_env,
        },
        type_inference::substitution::InstSubst,
        type_like::TypeLike,
        type_mapper::SimpleInstantiationMapper,
        type_matching::{erase_type_effects, match_erased_type},
        type_scheme::PubTypeConstraint,
        type_scheme_display::format_constraints_consolidated,
    },
};

fn associated_const_getter_definition(ty: Type) -> CallableDefinition {
    CallableDefinition::new_infer_quantifiers(
        FnType::new_by_val([], ty, EffType::empty()),
        [],
        "Compiler-generated associated constant getter.",
    )
}

fn trivial_associated_const_getter(
    value: LiteralValue,
    ty: Type,
    arena: &mut ENodeArena,
) -> ModuleFunction {
    debug_assert!(
        value.has_representation_type(ty),
        "managed associated constants require an explicit HIR materializer getter"
    );
    let root = hir_syn::alloc_synth(arena, hir_syn::immediate(value), ty);
    ModuleFunction::new_elaborated(
        associated_const_getter_definition(ty),
        b(ScriptFunction::new(root, 0)) as Function,
        Vec::new(),
        None,
        IdVec::new(),
    )
}

fn pending_trivial_associated_const_getter(value: LiteralValue, ty: Type) -> PendingModuleFunction {
    debug_assert!(
        value.has_representation_type(ty),
        "managed associated constants require an explicit HIR materializer getter"
    );
    let mut arena = NodeArena::default();
    let root = hir_syn::alloc_synth(&mut arena, hir_syn::immediate(value), ty);
    PendingModuleFunction::new(
        associated_const_getter_definition(ty),
        PendingScriptFunction::new(arena, root, 0),
        None,
        IdVec::new(),
    )
}

define_id_type!(
    /// Local trait implementation ID within a module
    LocalImplId
);

/// An identifier for a trait implementation
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct TraitImplId {
    /// Module owning the implementation.
    pub module: ModuleId,
    /// Implementation index within the owning module.
    pub impl_id: LocalImplId,
}

/// Canonical runtime handle to a trait dictionary body owned by a compiled module.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, new)]
pub struct TraitDictionaryId {
    pub module_id: ModuleId,
    pub impl_id: LocalImplId,
}

impl FormatWith<ModuleEnv<'_>> for TraitImplId {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        let module = if self.module == env.current.module_id() {
            env.current
        } else {
            env.modules
                .get(self.module)
                .and_then(|entry| entry.module())
                .unwrap_or_else(|| panic!("dictionary module {} not found", self.module))
        };
        let imp = module.get_impl_data(self.impl_id).unwrap();
        let module_name = env
            .modules
            .get_name(self.module)
            .unwrap_or_else(|| panic!("dictionary module {} has no path", self.module));
        if let Some(key) = module.get_impl_trait_key_by_id(self.impl_id) {
            write!(f, "dictionary {module_name}::")?;
            format_impl_header_by_key(f, &key, imp, env)?;
            write!(f, " (#{})", self.impl_id)
        } else {
            write!(f, "anonymous dictionary {module_name}::#{}", self.impl_id)
        }
    }
}

/// A vector of trait definitions.
pub type Traits = IdVec<LocalTraitId, Trait>;

/// A pair of a trait id and a list of input types forming a key for a concrete trait implementations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, new)]
pub struct ConcreteTraitImplKey {
    /// The trait being implemented.
    pub trait_id: TraitId,
    /// The input types of the trait implementation.
    pub input_tys: Vec<Type>,
}

/// A sub-key for looking up blanket implementations for a given trait.
#[derive(Debug, Clone, PartialEq, Eq, Hash, new)]
pub struct BlanketTraitImplSubKey {
    /// The input types of the trait implementation.
    pub input_tys: Vec<Type>,
    /// Number of type variables in this blanket implementation.
    pub ty_var_count: u32,
    /// Number of effect variables in this blanket implementation.
    pub eff_var_count: u32,
    /// The generic constraints necessary to implement the trait.
    pub constraints: Vec<PubTypeConstraint>,
}

/// All necessary information to form a key for a blanket trait implementations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, new)]
pub struct BlanketTraitImplKey {
    /// The trait being implemented.
    pub trait_id: TraitId,
    /// The information to distinguish different blanket implementations for the same trait.
    pub sub_key: BlanketTraitImplSubKey,
}

/// An abstraction of trait key for either concrete or blanket implementations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, EnumAsInner)]
pub enum TraitKey {
    /// A concrete implementation for specific input types
    Concrete(ConcreteTraitImplKey),
    /// A blanket implementation with constraints
    Blanket(BlanketTraitImplKey),
}
impl TraitKey {
    /// Get the input types of this key.
    pub fn input_tys(&self) -> &[Type] {
        match self {
            TraitKey::Concrete(key) => &key.input_tys,
            TraitKey::Blanket(key) => &key.sub_key.input_tys,
        }
    }
    /// Get the trait id of this key.
    pub fn trait_id(&self) -> TraitId {
        match self {
            TraitKey::Concrete(key) => key.trait_id,
            TraitKey::Blanket(key) => key.trait_id,
        }
    }
}

/// Runtime metadata for a trait dictionary.
///
/// Dictionary bodies are module-owned metadata, not Ferlium values. Runtime
/// code passes `TraitDictionaryId` handles around; every projected entry is a
/// callable function. Associated constants use zero-argument getter functions.
#[derive(Debug, Clone)]
pub struct TraitDictionary {
    functions: Vec<LocalFunctionId>,
    capture_schema: Vec<DictionaryReq>,
    entry_capture_mappings: Vec<Vec<DictionaryEntryEvidence>>,
    /// How the dictionary gives the dictionaries of its trait's parent slots, in slot order.
    parents: Vec<ParentAccessor>,
}

/// How a dictionary gives the dictionary of one of its trait's parent slots, from the enclosing
/// dictionary, as an owned evidence reference.
#[derive(Debug, Clone)]
pub enum ParentAccessor {
    /// The slot's requirement is this capture of the dictionary, resolved where the dictionary
    /// is built.
    Capture(DictionaryCaptureIndex),
    /// The slot's requirement is closed, without type or effect variable: its module resolves it
    /// to [`Self::Static`] once its implementations exist.
    Pending(DictionaryReq),
    /// The static dictionary of the slot's requirement. It is stored in the definition rather
    /// than in the dictionary's value, so it may capture that dictionary.
    Static(StaticEvidence),
}

impl ParentAccessor {
    /// The static dictionary of this accessor, which must have been resolved.
    pub fn static_evidence(&self) -> Option<&StaticEvidence> {
        match self {
            Self::Capture(_) => None,
            Self::Pending(requirement) => {
                panic!("parent accessor for {requirement:?} read before its module resolved it")
            }
            Self::Static(evidence) => Some(evidence),
        }
    }
}

define_id_type!(
    /// Index into the capture schema of a dictionary.
    DictionaryCaptureIndex
);

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DictionaryEntryEvidence {
    Capture(DictionaryCaptureIndex),
    SelfDictionary,
}

/// Ordered hidden dictionary arguments of one callable dictionary entry.
/// This is the entry ABI, distinct from the dictionary's shared capture schema:
/// an argument may map to a capture or to the enclosing dictionary itself.
#[derive(Clone, Debug, Default)]
pub(crate) struct DictionaryEntryRequirements(Vec<DictionaryReq>);

impl DictionaryEntryRequirements {
    /// Requirements already computed from a callable's extra parameters.
    pub(crate) fn from_callable(requirements: IdVec<ExtraParameterId, DictionaryReq>) -> Self {
        Self(requirements.into_iter().collect())
    }

    /// Erase compile-time-only evidence and deduplicate while preserving ABI order.
    pub(crate) fn canonical<'a, 'r>(
        requirements: impl IntoIterator<Item = &'r DictionaryReq>,
        trait_def: impl Fn(TraitId) -> &'a Trait,
    ) -> Self {
        let mut canonical = Vec::new();
        for requirement in requirements {
            if let DictionaryReq::TraitImpl {
                trait_id,
                input_tys,
                output_tys,
                ..
            } = requirement
            {
                let definition = trait_def(*trait_id);
                if !definition.has_runtime_dictionary()
                    || is_value_trait_for_function_type(
                        *trait_id, definition, input_tys, output_tys,
                    )
                    || is_function_surface_only_value_trait_application(
                        *trait_id, definition, input_tys, output_tys,
                    )
                {
                    continue;
                }
            }
            if !canonical.contains(requirement) {
                canonical.push(requirement.clone());
            }
        }
        Self(canonical)
    }

    pub(crate) fn as_slice(&self) -> &[DictionaryReq] {
        &self.0
    }
}

/// Build one closed dictionary's canonical capture schema and per-entry mappings.
///
/// A requirement for the dictionary being defined maps to `SelfDictionary`; all other evidence is
/// deduplicated in first-use order across entries. Methods and associated-constant getters use the
/// same planner so an executable getter is not a special dictionary representation.
pub(crate) fn dictionary_capture_plan<'a>(
    trait_id: TraitId,
    input_tys: &[Type],
    entry_requirements: impl IntoIterator<Item = &'a DictionaryEntryRequirements>,
) -> (Vec<DictionaryReq>, Vec<Vec<DictionaryEntryEvidence>>) {
    let mut schema = Vec::new();
    let mappings = entry_requirements
        .into_iter()
        .map(|requirements| {
            requirements
                .as_slice()
                .iter()
                .map(|requirement| match requirement {
                    DictionaryReq::TraitImpl {
                        trait_id: requirement_trait,
                        input_tys: requirement_inputs,
                        ..
                    } if *requirement_trait == trait_id && requirement_inputs == input_tys => {
                        DictionaryEntryEvidence::SelfDictionary
                    }
                    _ => {
                        let index = schema
                            .iter()
                            .position(|existing: &DictionaryReq| {
                                existing.same_capture_schema_entry(requirement)
                            })
                            .unwrap_or_else(|| {
                                let index = schema.len();
                                schema.push(requirement.clone());
                                index
                            });
                        DictionaryEntryEvidence::Capture(DictionaryCaptureIndex::from_index(index))
                    }
                })
                .collect()
        })
        .collect();
    (schema, mappings)
}

/// A projected entry from a runtime trait dictionary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraitDictionaryEntry {
    Function(LocalFunctionId),
}

impl TraitDictionary {
    /// A dictionary holds the methods, then the associated const getters, in their orders.
    pub fn new(
        methods: &IdVec<TraitMethodIndex, LocalFunctionId>,
        associated_const_getters: &IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
    ) -> Self {
        let entry_count = methods.len() + associated_const_getters.len();
        Self {
            functions: methods
                .iter()
                .chain(associated_const_getters)
                .copied()
                .collect(),
            capture_schema: Vec::new(),
            entry_capture_mappings: vec![Vec::new(); entry_count],
            parents: Vec::new(),
        }
    }

    pub fn with_captures(
        mut self,
        capture_schema: Vec<DictionaryReq>,
        entry_capture_mappings: Vec<Vec<DictionaryEntryEvidence>>,
    ) -> Self {
        assert_eq!(entry_capture_mappings.len(), self.functions.len());
        assert!(
            entry_capture_mappings
                .iter()
                .flatten()
                .all(|evidence| match evidence {
                    DictionaryEntryEvidence::Capture(index) => {
                        index.as_index() < capture_schema.len()
                    }
                    DictionaryEntryEvidence::SelfDictionary => true,
                })
        );
        self.capture_schema = capture_schema;
        self.entry_capture_mappings = entry_capture_mappings;
        self
    }

    /// Gives this dictionary the accessors of its trait's parent slots, `parents`, at its
    /// types: a closed slot is static, to be resolved by the module of the dictionary once its
    /// implementations are known; another is a capture, shared with an entry that captures the
    /// same requirement.
    pub(crate) fn with_parents(mut self, parents: Vec<DictionaryReq>) -> Self {
        self.parents = parents
            .into_iter()
            .map(|slot| {
                if slot.is_closed() {
                    return ParentAccessor::Pending(slot);
                }
                let index = self
                    .capture_schema
                    .iter()
                    .position(|capture| capture.same_capture_schema_entry(&slot))
                    .unwrap_or_else(|| {
                        self.capture_schema.push(slot);
                        self.capture_schema.len() - 1
                    });
                ParentAccessor::Capture(DictionaryCaptureIndex::from_index(index))
            })
            .collect();
        self
    }

    /// Gives this dictionary `parents`, accessors that its captures already provide.
    pub(crate) fn with_parent_accessors(mut self, parents: Vec<ParentAccessor>) -> Self {
        assert!(parents.iter().all(|parent| match parent {
            ParentAccessor::Capture(index) => index.as_index() < self.capture_schema.len(),
            ParentAccessor::Pending(_) | ParentAccessor::Static(_) => true,
        }));
        self.parents = parents;
        self
    }

    /// The accessors of the parent slots of this dictionary's trait.
    pub fn parents(&self) -> &[ParentAccessor] {
        &self.parents
    }

    /// The parent accessors that wait for their module to resolve them.
    pub(crate) fn parents_mut(&mut self) -> &mut [ParentAccessor] {
        &mut self.parents
    }

    /// Takes the parent accessors out of this dictionary, leaving none.
    pub(crate) fn take_parents(&mut self) -> Vec<ParentAccessor> {
        mem::take(&mut self.parents)
    }

    pub fn capture_schema(&self) -> &[DictionaryReq] {
        &self.capture_schema
    }

    pub fn entry_count(&self) -> usize {
        self.functions.len()
    }

    pub fn entry_capture_mappings(&self) -> &[Vec<DictionaryEntryEvidence>] {
        &self.entry_capture_mappings
    }

    pub fn entry(&self, index: TraitDictionaryEntryIndex) -> TraitDictionaryEntry {
        TraitDictionaryEntry::Function(self.functions[index.as_index()])
    }

    pub fn entry_uses_self_dictionary(&self, index: TraitDictionaryEntryIndex) -> bool {
        self.entry_capture_mapping(index)
            .contains(&DictionaryEntryEvidence::SelfDictionary)
    }

    pub fn entry_capture_mapping(
        &self,
        index: TraitDictionaryEntryIndex,
    ) -> &[DictionaryEntryEvidence] {
        &self.entry_capture_mappings[index.as_index()]
    }

    /// Project one entry's hidden evidence from a closed dictionary's captures.
    ///
    /// Keeping this beside the canonical mapping prevents the boxed interpreters, MIR lowering,
    /// and optimizer from implementing the `SelfDictionary` rule independently. `self_evidence`
    /// is lazy because almost every mapping contains captures only.
    pub fn project_entry_captures<E: Clone>(
        &self,
        index: TraitDictionaryEntryIndex,
        captures: &[E],
        self_evidence: impl FnMut() -> E,
    ) -> Option<Vec<E>> {
        self.project_entry_captures_with(
            index,
            |capture| captures.get(capture.as_index()).cloned(),
            self_evidence,
        )
    }

    /// As [`Self::project_entry_captures`], reading each projected capture with `capture`, for
    /// callers whose captures are not a slice of evidence.
    pub fn project_entry_captures_with<E>(
        &self,
        index: TraitDictionaryEntryIndex,
        mut capture: impl FnMut(DictionaryCaptureIndex) -> Option<E>,
        mut self_evidence: impl FnMut() -> E,
    ) -> Option<Vec<E>> {
        self.entry_capture_mapping(index)
            .iter()
            .map(|mapping| match mapping {
                DictionaryEntryEvidence::Capture(index) => capture(*index),
                DictionaryEntryEvidence::SelfDictionary => Some(self_evidence()),
            })
            .collect()
    }
}

pub fn build_dictionary_value(
    methods: &IdVec<TraitMethodIndex, LocalFunctionId>,
    associated_const_getters: &IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
) -> TraitDictionary {
    TraitDictionary::new(methods, associated_const_getters)
}

pub fn build_capturing_dictionary_value(
    methods: &IdVec<TraitMethodIndex, LocalFunctionId>,
    associated_const_getters: &IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
    capture_schema: Vec<DictionaryReq>,
    entry_capture_mappings: Vec<Vec<DictionaryEntryEvidence>>,
) -> TraitDictionary {
    TraitDictionary::new(methods, associated_const_getters)
        .with_captures(capture_schema, entry_capture_mappings)
}

/// Where the header of an impl writes what hints add to: its generics and its `where` clause.
#[derive(Debug, Clone)]
pub struct ImplHeaderSpans {
    /// The `impl` keyword.
    pub keyword: Location,
    /// The type generics that it declares.
    pub type_params: Vec<Location>,
    /// The effect generics that it declares.
    pub effect_params: Vec<Location>,
    /// The `where` clause, if one is written.
    pub where_clause: Option<WrittenWhereClause>,
    /// From `impl` to the end of the header, its `where` clause included.
    pub span: Location,
}

/// An implementation of a trait.
#[allow(clippy::too_many_arguments)]
#[derive(Debug, Clone, new)]
pub struct TraitImpl {
    /// The trait implemented by this dictionary.
    pub trait_id: TraitId,
    /// The input types of the trait, in the implementation's own type variables.
    pub input_tys: Vec<Type>,
    /// The output types of the trait.
    pub output_tys: Vec<Type>,
    /// The output effects of the trait.
    pub output_effs: Vec<EffType>,
    /// The implemented methods in the module.
    pub methods: IdVec<TraitMethodIndex, LocalFunctionId>,
    /// Values for associated consts, in trait declaration order.
    #[new(default)]
    pub associated_const_values: IdVec<TraitAssociatedConstIndex, LiteralValue>,
    /// Runtime getter functions for associated consts, in declaration order.
    #[new(default)]
    pub associated_const_getters: IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
    /// The runtime dictionary, with methods first and associated const getters after them.
    pub dictionary_value: TraitDictionary,
    /// The type of the runtime dictionary.
    /// If the implementation is a blanket one, the key contains the rest of the type scheme.
    pub dictionary_ty: Type,
    /// Whether modules other than the owner may select this implementation.
    pub public: bool,
    /// Location of the source implementation when it comes from Ferlium code.
    pub source_span: Option<Location>,
    /// The generics that the source of the impl names, as publication numbers them.
    #[new(default)]
    pub generic_names: GenericNames,
    /// Where its header is written, if it comes from Ferlium code.
    #[new(default)]
    pub header: Option<ImplHeaderSpans>,
}

impl TraitImpl {
    /// Whether `requirement` is the implementation itself: its trait, of its input types.
    pub(crate) fn is_head(&self, requirement: &PubTypeConstraint) -> bool {
        matches!(
            requirement,
            PubTypeConstraint::HaveTrait { trait_id, input_tys, .. }
                if *trait_id == self.trait_id && *input_tys == self.input_tys
        )
    }

    /// The implementation's type parameters, in the order static evidence lists their arguments:
    /// the type variables of its dictionary type, on which its run-time behaviour can depend.
    pub(crate) fn ty_params(&self) -> Vec<TypeVar> {
        let mut params = self.dictionary_ty.inner_ty_vars();
        params.sort_unstable();
        params
    }

    /// The arguments of [`Self::ty_params`] at an application of the trait, with effects erased.
    /// A parameter the application does not determine stays itself.
    pub(crate) fn ty_args(&self, input_tys: &[Type], output_tys: &[Type]) -> Box<[Type]> {
        let pairs = self
            .input_tys
            .iter()
            .zip(input_tys)
            .chain(self.output_tys.iter().zip(output_tys));
        self.match_ty_args(pairs)
    }

    /// The arguments of [`Self::ty_params`] for the dictionary type `ty` at an application.
    pub(crate) fn ty_args_of_dictionary_ty(&self, ty: Type) -> Box<[Type]> {
        self.match_ty_args([(&self.dictionary_ty, &ty)])
    }

    /// The arguments of [`Self::ty_params`] that leave them as they are, as for the dictionary at
    /// the implementation's own type.
    pub(crate) fn declared_ty_args(&self) -> Box<[Type]> {
        self.ty_params().into_iter().map(Type::variable).collect()
    }

    /// `ty`, written in the implementation's type variables, at the application `ty_args` gives.
    pub(crate) fn instantiate(&self, ty: Type, ty_args: &[Type]) -> Type {
        let subst: InstSubst = (
            self.ty_params()
                .into_iter()
                .zip(ty_args.iter().copied())
                .collect(),
            Default::default(),
        );
        ty.map(&mut SimpleInstantiationMapper::new(&subst))
    }

    fn match_ty_args<'t>(
        &self,
        pairs: impl IntoIterator<Item = (&'t Type, &'t Type)>,
    ) -> Box<[Type]> {
        let params = self.ty_params();
        if params.is_empty() {
            return Box::new([]);
        }
        let mut bindings = FxHashMap::default();
        for (pattern, ty) in pairs {
            // A pair that does not match binds what it can; the rest stay parameters.
            match_erased_type(
                erase_type_effects(*pattern),
                erase_type_effects(*ty),
                &mut bindings,
            );
        }
        params
            .into_iter()
            .map(|param| {
                bindings
                    .get(&param)
                    .copied()
                    .unwrap_or_else(|| Type::variable(param))
            })
            .collect()
    }

    /// Whether captures determine every runtime type in this dictionary. Otherwise a generic
    /// construction also needs its use-site type and cannot become untyped static evidence.
    pub(crate) fn captures_determine_type(&self, env: ModuleEnv<'_>) -> bool {
        let variables = self.dictionary_ty.inner_ty_vars();
        if variables.is_empty() {
            return true;
        }
        let captured = self
            .dictionary_value
            .capture_schema()
            .iter()
            .flat_map(|req| req.to_dict_type_in_env(&env).inner_ty_vars())
            .collect::<FxHashSet<_>>();
        variables.iter().all(|var| captured.contains(var))
    }

    pub fn with_associated_const_values(
        mut self,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
    ) -> Self {
        self.associated_const_values = associated_const_values.into();
        self
    }

    pub fn associated_const_value(&self, index: TraitAssociatedConstIndex) -> Option<LiteralValue> {
        self.associated_const_values.get(index).cloned()
    }

    pub fn with_associated_const_getters(
        mut self,
        associated_const_getters: impl Into<IdVec<TraitAssociatedConstIndex, LocalFunctionId>>,
    ) -> Self {
        self.associated_const_getters = associated_const_getters.into();
        self
    }

    pub fn associated_const_getter(
        &self,
        index: TraitAssociatedConstIndex,
    ) -> Option<LocalFunctionId> {
        self.associated_const_getters.get(index).copied()
    }
}

/// Collects final local functions to be added to a module when adding trait implementations.
#[derive(Clone, Debug, new)]
pub struct FunctionCollector {
    pub initial_count: usize,
    #[new(default)]
    pub new_elements: Vec<(Ustr, ModuleFunction)>,
}

/// Collects generated HIR functions that must still be elaborated before they are stored in a module.
#[derive(Clone, Debug, new)]
pub struct PendingFunctionCollector {
    pub initial_count: usize,
    /// `None` marks a reserved slot whose body will be supplied by `replace`.
    #[new(default)]
    pub new_elements: Vec<(Ustr, Option<PendingModuleFunction>, Visibility)>,
}

impl FunctionCollector {
    fn existing_index_for_name(&self, name: Ustr) -> Option<usize> {
        self.new_elements
            .iter()
            .position(|&(fn_name, _)| fn_name == name)
    }

    pub(crate) fn unique_generated_name(&self, base_name: Ustr) -> Ustr {
        unique_generated_name(base_name, |name| {
            self.existing_index_for_name(name).is_some()
        })
    }

    pub fn next_id(&self) -> LocalFunctionId {
        LocalFunctionId::from_index(self.initial_count + self.new_elements.len())
    }

    pub fn push(&mut self, name: Ustr, mut function: ModuleFunction) {
        let name = self.unique_generated_name(name);
        function.assign_canonical_name(name);
        function.assign_local_slots();
        self.new_elements.push((name, function));
    }

    pub fn get_function(&self, name: Ustr) -> Option<LocalFunctionId> {
        self.existing_index_for_name(name)
            .map(|i| LocalFunctionId::from_index(self.initial_count + i))
    }
}

impl PendingFunctionCollector {
    /// Commit newly created pending functions as module placeholders.
    pub fn commit(
        mut self,
        functions: &mut IdVec<LocalFunctionId, ModuleFunction>,
        def_table: &mut DefTable,
        pending_functions: &mut FxHashMap<LocalFunctionId, PendingModuleFunction>,
    ) -> Vec<LocalFunctionId> {
        let mut ids = Vec::with_capacity(self.new_elements.len());
        for (name, function, visibility) in self.new_elements.drain(..) {
            let id = functions.next_id();
            let name = unique_generated_name(name, |name| def_table.get_by_name(&name).is_some());
            def_table.insert(name, Def::new(DefKind::Function(id), visibility));
            let function = function.expect("committing a reserved generated function without code");
            functions.push(function.placeholder());
            pending_functions.insert(id, function);
            ids.push(id);
        }
        ids
    }

    fn existing_index_for_name(&self, name: Ustr) -> Option<usize> {
        self.new_elements
            .iter()
            .position(|(fn_name, _, _)| *fn_name == name)
    }

    pub(crate) fn unique_generated_name(&self, base_name: Ustr) -> Ustr {
        unique_generated_name(base_name, |name| {
            self.existing_index_for_name(name).is_some()
        })
    }

    pub fn next_id(&self) -> LocalFunctionId {
        LocalFunctionId::from_index(self.initial_count + self.new_elements.len())
    }

    pub fn push(&mut self, name: Ustr, function: PendingModuleFunction) {
        self.push_with_visibility(name, function, Visibility::Public);
    }

    pub fn push_with_visibility(
        &mut self,
        name: Ustr,
        mut function: PendingModuleFunction,
        visibility: Visibility,
    ) {
        let name = self.unique_generated_name(name);
        function.assign_local_slots();
        self.new_elements.push((name, Some(function), visibility));
    }

    pub fn reserve(&mut self, name: Ustr) {
        self.reserve_with_visibility(name, Visibility::Public);
    }

    pub fn reserve_with_visibility(&mut self, name: Ustr, visibility: Visibility) {
        let name = self.unique_generated_name(name);
        self.new_elements.push((name, None, visibility));
    }

    pub(crate) fn replace(&mut self, id: LocalFunctionId, mut function: PendingModuleFunction) {
        function.assign_local_slots();
        let index = id
            .as_index()
            .checked_sub(self.initial_count)
            .expect("cannot replace an already committed function");
        self.new_elements[index].1 = Some(function);
    }

    pub fn get_function(&self, name: Ustr) -> Option<LocalFunctionId> {
        self.existing_index_for_name(name)
            .map(|i| LocalFunctionId::from_index(self.initial_count + i))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DisplayFilter {
    Hide,
    ImplSignature,
    MethodDefinitions,
    MethodCode,
}

// Searches stop at the first matching impl, so these tables keep their registration order: a
// hash order would depend on the numbering of the types in their keys, making the cost of a
// search and the first error it reports change with unrelated code.
pub(crate) type ConcreteImpls = IndexMap<ConcreteTraitImplKey, LocalImplId, FxBuildHasher>;

/// Where a generated dictionary comes from, which decides where it may serve.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GeneratedImplSource {
    /// Materialized from an impl of another module, `private` or not.
    Impl { module: ModuleId, private: bool },
    /// Derived as no impl applied, while the private impls of its trait of `scope`, another
    /// module, were visible, if any: elsewhere, more or fewer impls may apply.
    Derived { scope: Option<ModuleId> },
}
pub(crate) type BlanketTraitImpls = IndexMap<BlanketTraitImplSubKey, LocalImplId, FxBuildHasher>;
pub(crate) type BlanketImpls = IndexMap<TraitId, BlanketTraitImpls, FxBuildHasher>;

/// All trait implementations in a module or in a given context.
/// Tables are shared by speculative solvers and copied only on mutation. Keep the
/// indexes separate from the data so filtering visibility does not copy dictionaries.
#[derive(Clone, Debug, new)]
pub struct TraitImpls {
    /// Materialized definition-site evidence; rolled back with the impl table.
    #[new(default)]
    pub(crate) uniform_dictionaries: Rc<FxHashMap<UniformDictionaryKey, LocalImplId>>,
    /// The ID of the module this TraitImpls belongs to, used to construct dictionary values.
    pub(crate) module_id: ModuleId,
    #[new(default)]
    pub(crate) concrete_key_to_id: Rc<ConcreteImpls>,
    #[new(default)]
    pub(crate) blanket_key_to_id: Rc<BlanketImpls>,
    /// Compiler-provided `Value` dictionaries for open function-surface types, keyed modulo the
    /// identities of their quantified variables. Kept separate from selectable trait impls so
    /// alpha-canonicalization cannot change ordinary semantic trait lookup.
    #[new(default)]
    pub(crate) generated_value_key_to_id: Rc<FxHashMap<Vec<Type>, LocalImplId>>,
    /// Dictionaries materialized from blanket impls, keyed by their full application, outputs
    /// included, separately from selectable concrete impls: a generated dictionary serves only the
    /// application it denotes.
    #[new(default)]
    pub(crate) application_key_to_id: Rc<ConcreteImpls>,
    /// Where dictionaries generated from an impl of another module, or derived, come from: their
    /// prerequisites are solved in the private scope they were made for, a dictionary from a
    /// private impl serves only where that impl is visible, and a derived one only in the scope
    /// it was derived in. Only meaningful while this module is compiled, so not part of its
    /// snapshot.
    #[new(default)]
    pub(crate) generated_sources: Rc<FxHashMap<LocalImplId, GeneratedImplSource>>,
    #[new(default)]
    pub(crate) data: Rc<IdVec<LocalImplId, TraitImpl>>,
    /// Same-module impls not emitted yet, empty once the module is complete.
    #[new(default)]
    pub(crate) pending: Rc<PendingImpls>,
    /// Whether every application is decided by structure, with effects ignored: set while an
    /// inference seeks types alone, which effects do not decide. Only meaningful while this
    /// module is compiled, so not part of its snapshot.
    #[new(default)]
    pub(crate) ignores_effects: bool,
}

impl TraitImpls {
    /// Add a concrete trait implementation to this module, with final raw functions.
    /// The definition will be retrieved by instantiating the trait method definitions with the given types.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the constraints are satisfied.
    /// An empty `output_effs` defaults to all-empty output effects.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_concrete_raw(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: impl Into<Vec<Type>>,
        output_tys: impl Into<Vec<Type>>,
        output_effs: impl Into<Vec<EffType>>,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
        functions: impl Into<Vec<(Function, LocalDecls)>>,
        hir_arena: &mut ENodeArena,
        fn_collector: &mut FunctionCollector,
        qualified_name_env: &QualifiedNameEnv<'_>,
    ) -> LocalImplId {
        let input_tys = input_tys.into();
        let output_tys = output_tys.into();
        let output_effs = trait_def.impl_output_effs_or_pure_defaults(output_effs.into());
        let associated_const_values = associated_const_values.into();
        debug_assert!(
            !is_value_trait(trait_id, trait_def)
                || input_tys.iter().all(|ty| !matches!(
                    &*ty.data(),
                    TypeKind::Tuple(_)
                        | TypeKind::Record(_)
                        | TypeKind::Variant(_)
                        | TypeKind::Function(_)
                )),
            "native code must not register Value impls for anonymous structural types"
        );

        // Recover the definitions from the trait by instantiating the trait method definitions with the given types.
        let definitions = trait_def.instantiate_for_tys(&input_tys, &output_tys, &output_effs);

        let functions = complete_native_methods(
            trait_id,
            trait_def,
            &input_tys,
            &output_tys,
            &output_effs,
            definitions,
            functions.into(),
            &[],
            &IdVec::new(),
            hir_arena,
        );

        // Add the impl, collecting new functions.
        self.add_concrete(
            trait_id,
            trait_def,
            input_tys,
            output_tys,
            output_effs,
            associated_const_values,
            functions,
            hir_arena,
            fn_collector,
            qualified_name_env,
        )
    }

    /// Add a concrete trait implementation, with module functions.
    /// The caller is responsible to ensure that the input and output types match the trait definition
    /// and that the constraints are satisfied.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_concrete(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: Vec<Type>,
        output_tys: Vec<Type>,
        output_effs: Vec<EffType>,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
        functions: Vec<ModuleFunction>,
        hir_arena: &mut ENodeArena,
        fn_collector: &mut FunctionCollector,
        qualified_name_env: &QualifiedNameEnv<'_>,
    ) -> LocalImplId {
        let output_effs = trait_def.impl_output_effs_or_pure_defaults(output_effs);
        let associated_const_values = associated_const_values.into();
        // Minimal validation
        trait_def.validate_impl_shape(
            &input_tys,
            &output_tys,
            &output_effs,
            associated_const_values.len(),
            functions.len(),
        );

        // Add to local functions, collect their IDs and build the overall interface hash.
        let namer = |method_index: usize| {
            qualified_name_env
                .disambiguated_impl_method_name(
                    trait_id,
                    trait_def,
                    TraitMethodIndex::from_index(method_index),
                    &input_tys,
                    &output_tys,
                    &output_effs,
                    0,
                    0,
                    &[],
                )
                .into()
        };
        let self_entries = functions.iter().map(|function| function.evidence_bindings.iter().any(|binding| {
            matches!(&binding.requirement, DictionaryReq::TraitImpl { trait_id: id, input_tys: inputs, .. }
                if *id == trait_id && inputs == &input_tys)
        })).collect::<Vec<_>>();
        let (methods, method_tys) = Self::bundle_module_functions(functions, fn_collector, namer);

        // Build and insert the implementation.
        let associated_const_tys = trait_def.instantiate_associated_const_tys_for_tys(
            &input_tys,
            &output_tys,
            &output_effs,
        );
        let associated_const_getters = Self::bundle_trivial_associated_const_getters(
            &associated_const_values,
            &associated_const_tys,
            hir_arena,
            fn_collector,
            |index| {
                qualified_name_env
                    .disambiguated_impl_associated_const_name(
                        trait_id,
                        trait_def,
                        TraitAssociatedConstIndex::from_index(index),
                        &input_tys,
                        &output_tys,
                        &output_effs,
                        0,
                        0,
                        &[],
                    )
                    .into()
            },
        );
        let dictionary_type = Self::dictionary_ty(method_tys, associated_const_tys);
        let parents = trait_def.parent_slots(&input_tys, &output_tys, &output_effs);
        let dictionary_value =
            dictionary_with_default_entries(&methods, &associated_const_getters, &self_entries)
                .with_parents(parents);
        let imp = TraitImpl::new(
            trait_id,
            input_tys.to_vec(),
            output_tys,
            output_effs,
            methods,
            dictionary_value,
            dictionary_type,
            true,
            None,
        )
        .with_associated_const_values(associated_const_values)
        .with_associated_const_getters(associated_const_getters);
        let key = ConcreteTraitImplKey::new(trait_id, input_tys);
        self.add_concrete_struct(key, imp)
    }

    /// Add a concrete trait implementation whose methods still need HIR elaboration.
    /// The caller is responsible to provide functions whose definitions match the trait instance.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_concrete_pending(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: Vec<Type>,
        output_tys: Vec<Type>,
        output_effs: Vec<EffType>,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
        functions: Vec<PendingModuleFunction>,
        fn_collector: &mut PendingFunctionCollector,
        qualified_name_env: &QualifiedNameEnv<'_>,
    ) -> LocalImplId {
        let output_effs = trait_def.impl_output_effs_or_pure_defaults(output_effs);
        let associated_const_values = associated_const_values.into();
        trait_def.validate_impl_shape(
            &input_tys,
            &output_tys,
            &output_effs,
            associated_const_values.len(),
            functions.len(),
        );

        let namer = |method_index: usize| {
            qualified_name_env
                .disambiguated_impl_method_name(
                    trait_id,
                    trait_def,
                    TraitMethodIndex::from_index(method_index),
                    &input_tys,
                    &output_tys,
                    &output_effs,
                    0,
                    0,
                    &[],
                )
                .into()
        };
        let (methods, method_tys) =
            Self::bundle_pending_module_functions(functions, fn_collector, namer);

        let associated_const_tys = trait_def.instantiate_associated_const_tys_for_tys(
            &input_tys,
            &output_tys,
            &output_effs,
        );
        let associated_const_getters = Self::bundle_pending_trivial_associated_const_getters(
            &associated_const_values,
            &associated_const_tys,
            fn_collector,
            |index| {
                qualified_name_env
                    .disambiguated_impl_associated_const_name(
                        trait_id,
                        trait_def,
                        TraitAssociatedConstIndex::from_index(index),
                        &input_tys,
                        &output_tys,
                        &output_effs,
                        0,
                        0,
                        &[],
                    )
                    .into()
            },
        );
        let dictionary_type = Self::dictionary_ty(method_tys, associated_const_tys);
        let parents = trait_def.parent_slots(&input_tys, &output_tys, &output_effs);
        let dictionary_value =
            build_dictionary_value(&methods, &associated_const_getters).with_parents(parents);
        let imp = TraitImpl::new(
            trait_id,
            input_tys.to_vec(),
            output_tys,
            output_effs,
            methods,
            dictionary_value,
            dictionary_type,
            true,
            None,
        )
        .with_associated_const_values(associated_const_values)
        .with_associated_const_getters(associated_const_getters);
        let key = ConcreteTraitImplKey::new(trait_id, input_tys);
        self.add_concrete_struct(key, imp)
    }

    /// Add a concrete trait implementation structure, returning its local id.
    pub fn add_concrete_struct(
        &mut self,
        key: ConcreteTraitImplKey,
        imp: TraitImpl,
    ) -> LocalImplId {
        assert_eq!(imp.trait_id, key.trait_id);
        let id = Rc::make_mut(&mut self.data).push(imp);
        Rc::make_mut(&mut self.concrete_key_to_id).insert(key, id);
        id
    }

    /// Add a module-owned runtime dictionary that is not a selectable trait impl.
    pub fn add_anonymous_dictionary_struct(&mut self, imp: TraitImpl) -> LocalImplId {
        Rc::make_mut(&mut self.data).push(imp)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_blanket_raw(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        sub_key: BlanketTraitImplSubKey,
        default_prerequisites: &IdVec<ExtraParameterId, DictionaryReq>,
        output_tys: impl Into<Vec<Type>>,
        output_effs: impl Into<Vec<EffType>>,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
        functions: impl Into<Vec<(Function, LocalDecls)>>,
        hir_arena: &mut ENodeArena,
        fn_collector: &mut FunctionCollector,
        qualified_name_env: &QualifiedNameEnv<'_>,
    ) -> LocalImplId {
        let output_tys = output_tys.into();
        let output_effs = trait_def.impl_output_effs_or_pure_defaults(output_effs.into());
        let associated_const_values = associated_const_values.into();

        // Recover the definitions from the trait by instantiating the trait method definitions with the given types.
        let definitions =
            trait_def.instantiate_for_tys(&sub_key.input_tys, &output_tys, &output_effs);

        let functions = complete_native_methods(
            trait_id,
            trait_def,
            &sub_key.input_tys,
            &output_tys,
            &output_effs,
            definitions,
            functions.into(),
            &sub_key.constraints,
            default_prerequisites,
            hir_arena,
        );

        // Add the impl, collecting new functions.
        self.add_blanket(
            trait_id,
            trait_def,
            sub_key,
            output_tys,
            output_effs,
            associated_const_values,
            functions,
            hir_arena,
            fn_collector,
            qualified_name_env,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn add_blanket(
        &mut self,
        trait_id: TraitId,
        trait_def: &Trait,
        sub_key: BlanketTraitImplSubKey,
        output_tys: Vec<Type>,
        output_effs: Vec<EffType>,
        associated_const_values: impl Into<IdVec<TraitAssociatedConstIndex, LiteralValue>>,
        mut functions: Vec<ModuleFunction>,
        hir_arena: &mut ENodeArena,
        fn_collector: &mut FunctionCollector,
        qualified_name_env: &QualifiedNameEnv<'_>,
    ) -> LocalImplId {
        let output_effs = trait_def.impl_output_effs_or_pure_defaults(output_effs);
        let associated_const_values = associated_const_values.into();
        // Minimal validation
        trait_def.validate_impl_shape(
            &sub_key.input_tys,
            &output_tys,
            &output_effs,
            associated_const_values.len(),
            functions.len(),
        );

        // Every method callable in a blanket implementation quantifies all of that
        // implementation's type and effect variables, in their canonical numeric order. Some
        // variables are introduced only through impl constraints and cannot be recovered from the
        // trait method signature alone.
        let method_ty_quantifiers = (0..sub_key.ty_var_count)
            .map(TypeVar::new)
            .collect::<Vec<_>>();
        let method_eff_quantifiers = (0..sub_key.eff_var_count)
            .map(EffectVar::new)
            .collect::<FxHashSet<_>>();
        for function in &mut functions {
            function.definition.ty_scheme.ty_quantifiers = method_ty_quantifiers.clone();
            function.definition.ty_scheme.eff_quantifiers = method_eff_quantifiers.clone();
        }

        // Add to local functions, collect their IDs and build the overall interface hash.
        let namer = |method_index: usize| {
            qualified_name_env
                .disambiguated_impl_method_name(
                    trait_id,
                    trait_def,
                    TraitMethodIndex::from_index(method_index),
                    &sub_key.input_tys,
                    &output_tys,
                    &output_effs,
                    sub_key.ty_var_count,
                    sub_key.eff_var_count,
                    &sub_key.constraints,
                )
                .into()
        };
        let self_entries = functions.iter().map(|function| function.evidence_bindings.iter().any(|binding| {
            matches!(&binding.requirement, DictionaryReq::TraitImpl { trait_id: id, input_tys: inputs, .. }
                if *id == trait_id && inputs == &sub_key.input_tys)
        })).collect::<Vec<_>>();
        let (methods, method_tys) = Self::bundle_module_functions(functions, fn_collector, namer);

        // Build and insert the implementation.
        let associated_const_tys = trait_def.instantiate_associated_const_tys_for_tys(
            &sub_key.input_tys,
            &output_tys,
            &output_effs,
        );
        let associated_const_getters = Self::bundle_trivial_associated_const_getters(
            &associated_const_values,
            &associated_const_tys,
            hir_arena,
            fn_collector,
            |index| {
                qualified_name_env
                    .disambiguated_impl_associated_const_name(
                        trait_id,
                        trait_def,
                        TraitAssociatedConstIndex::from_index(index),
                        &sub_key.input_tys,
                        &output_tys,
                        &output_effs,
                        sub_key.ty_var_count,
                        sub_key.eff_var_count,
                        &sub_key.constraints,
                    )
                    .into()
            },
        );
        let dictionary_type = Self::dictionary_ty(method_tys, associated_const_tys);
        let parents = trait_def.parent_slots(&sub_key.input_tys, &output_tys, &output_effs);
        let dictionary_value =
            dictionary_with_default_entries(&methods, &associated_const_getters, &self_entries)
                .with_parents(parents);
        let imp = TraitImpl::new(
            trait_id,
            sub_key.input_tys.to_vec(),
            output_tys,
            output_effs,
            methods,
            dictionary_value,
            dictionary_type,
            true,
            None,
        )
        .with_associated_const_values(associated_const_values)
        .with_associated_const_getters(associated_const_getters);
        let key = BlanketTraitImplKey::new(trait_id, sub_key);
        self.add_blanket_struct(key, imp)
    }

    /// Add a blanket trait implementation structure, returning its local id.
    pub fn add_blanket_struct(&mut self, key: BlanketTraitImplKey, imp: TraitImpl) -> LocalImplId {
        assert_eq!(imp.trait_id, key.trait_id);
        let id = Rc::make_mut(&mut self.data).push(imp);
        Rc::make_mut(&mut self.blanket_key_to_id)
            .entry(key.trait_id)
            .or_default()
            .insert(key.sub_key, id);
        id
    }

    /// Bundle a set of module functions into a local functions,
    /// a cached dictionary value, and the overall interface hash.
    fn bundle_module_functions(
        functions: Vec<ModuleFunction>,
        fn_collector: &mut FunctionCollector,
        namer: impl Fn(usize) -> Ustr,
    ) -> (IdVec<TraitMethodIndex, LocalFunctionId>, Vec<Type>) {
        let (methods, tys): (IdVec<_, _>, Vec<_>) = functions
            .into_iter()
            .enumerate()
            .map(|(index, function)| {
                let id = fn_collector.next_id();
                let fn_ty = Type::function_type(function.definition.ty_scheme.ty.clone());
                fn_collector.push(namer(index), function);
                (id, fn_ty)
            })
            .multiunzip();
        (methods, tys)
    }

    /// Bundle a set of pending module functions into local function IDs and interface types.
    fn bundle_pending_module_functions(
        functions: Vec<PendingModuleFunction>,
        fn_collector: &mut PendingFunctionCollector,
        namer: impl Fn(usize) -> Ustr,
    ) -> (IdVec<TraitMethodIndex, LocalFunctionId>, Vec<Type>) {
        let (methods, tys): (IdVec<_, _>, Vec<_>) = functions
            .into_iter()
            .enumerate()
            .map(|(index, function)| {
                let id = fn_collector.next_id();
                let fn_ty = Type::function_type(function.definition.ty_scheme.ty.clone());
                fn_collector.push_with_visibility(namer(index), function, Visibility::Module);
                (id, fn_ty)
            })
            .multiunzip();
        (methods, tys)
    }

    pub(crate) fn bundle_trivial_associated_const_getters(
        values: &IdVec<TraitAssociatedConstIndex, LiteralValue>,
        tys: &[Type],
        hir_arena: &mut ENodeArena,
        fn_collector: &mut FunctionCollector,
        namer: impl Fn(usize) -> Ustr,
    ) -> IdVec<TraitAssociatedConstIndex, LocalFunctionId> {
        values
            .iter()
            .cloned()
            .zip(tys.iter().copied())
            .enumerate()
            .map(|(index, (value, ty))| {
                let id = fn_collector.next_id();
                fn_collector.push(
                    namer(index),
                    trivial_associated_const_getter(value, ty, hir_arena),
                );
                id
            })
            .collect()
    }

    pub(crate) fn bundle_pending_trivial_associated_const_getters(
        values: &IdVec<TraitAssociatedConstIndex, LiteralValue>,
        tys: &[Type],
        fn_collector: &mut PendingFunctionCollector,
        namer: impl Fn(usize) -> Ustr,
    ) -> IdVec<TraitAssociatedConstIndex, LocalFunctionId> {
        values
            .iter()
            .cloned()
            .zip(tys.iter().copied())
            .enumerate()
            .map(|(index, (value, ty))| {
                let id = fn_collector.next_id();
                fn_collector.push_with_visibility(
                    namer(index),
                    pending_trivial_associated_const_getter(value, ty),
                    Visibility::Module,
                );
                id
            })
            .collect()
    }

    pub fn dictionary_ty(
        method_tys: Vec<Type>,
        associated_const_tys: impl IntoIterator<Item = Type>,
    ) -> Type {
        Type::tuple(
            method_tys
                .into_iter()
                .chain(
                    associated_const_tys.into_iter().map(|ty| {
                        Type::function_type(FnType::new_by_val([], ty, EffType::empty()))
                    }),
                )
                .collect::<Vec<_>>(),
        )
    }

    pub fn concrete(&self) -> &ConcreteImpls {
        &self.concrete_key_to_id
    }

    pub fn blanket(&self) -> &BlanketImpls {
        &self.blanket_key_to_id
    }

    pub fn get_impl_by_key(&self, key: &TraitKey) -> Option<&TraitImpl> {
        self.get_impl_id_by_key(key)
            .map(|id| self.get_impl_by_local_id(id))
    }

    pub fn get_impl_id_by_key(&self, key: &TraitKey) -> Option<LocalImplId> {
        use TraitKey::*;
        match key {
            Concrete(key) => self.concrete_key_to_id.get(key).copied(),
            Blanket(key) => self
                .blanket_key_to_id
                .get(&key.trait_id)
                .and_then(|m| m.get(&key.sub_key))
                .copied(),
        }
    }

    pub fn get_impl_by_local_id(&self, id: LocalImplId) -> &TraitImpl {
        &self.data[id]
    }

    /// The impls that the solver selects by a key: the concrete ones, then the blanket ones.
    pub(crate) fn selectable(&self) -> impl Iterator<Item = SelectableImpl<'_>> {
        let concrete = self.concrete_key_to_id.iter();
        let concrete = concrete.map(|(key, id)| (key.trait_id, &key.input_tys, None, *id));
        let blanket = self.blanket_key_to_id.iter().flat_map(|(trait_id, impls)| {
            let impls = impls.iter();
            impls.map(|(key, id)| (*trait_id, &key.input_tys, Some(key), *id))
        });
        concrete
            .chain(blanket)
            .map(|(trait_id, input_tys, blanket, id)| SelectableImpl {
                id,
                trait_id,
                input_tys,
                blanket,
                imp: self.get_impl_by_local_id(id),
            })
    }

    pub fn get_key_by_local_id(&self, id: LocalImplId) -> Option<TraitKey> {
        self.concrete_key_to_id
            .iter()
            .find_map(|(key, &val)| {
                if val == id {
                    Some(TraitKey::Concrete(key.clone()))
                } else {
                    None
                }
            })
            .or_else(|| {
                self.blanket_key_to_id.iter().find_map(|(trait_id, map)| {
                    map.iter().find_map(|(sub_key, &val)| {
                        if val == id {
                            Some(TraitKey::Blanket(BlanketTraitImplKey::new(
                                *trait_id,
                                sub_key.clone(),
                            )))
                        } else {
                            None
                        }
                    })
                })
            })
    }

    pub fn is_empty(&self) -> bool {
        self.concrete_key_to_id.is_empty() && self.blanket_key_to_id.is_empty()
    }

    pub fn len(&self) -> usize {
        self.data.len()
    }

    pub(crate) fn fmt_with_filter(
        &self,
        f: &mut fmt::Formatter,
        env: &ModuleEnv<'_>,
        filter: impl Fn(TraitId, LocalImplId) -> DisplayFilter,
    ) -> fmt::Result {
        for selectable in self.selectable() {
            let level = filter(selectable.trait_id, selectable.id);
            if level == DisplayFilter::Hide {
                continue;
            }
            selectable.format_header(f, env)?;
            write!(f, " (#{})", selectable.id)?;
            if level != DisplayFilter::ImplSignature {
                selectable.format_methods(level == DisplayFilter::MethodCode, f, env)?;
            }
            writeln!(f)?;
        }
        Ok(())
    }

    pub fn format_impl_header_by_id(
        &self,
        id: LocalImplId,
        f: &mut fmt::Formatter,
        env: &ModuleEnv<'_>,
    ) -> fmt::Result {
        let key = &self
            .get_key_by_local_id(id)
            .expect("local impl id not found");
        let imp = self.get_impl_by_local_id(id);
        format_impl_header_by_key(f, key, imp, env)?;
        Ok(())
    }

    pub fn log_debug_impls_headers(&self, trait_id: TraitId, module_env: ModuleEnv<'_>) {
        let filter = |id: TraitId, _| {
            if id == trait_id {
                DisplayFilter::ImplSignature
            } else {
                DisplayFilter::Hide
            }
        };
        log::trace!("{}", self.format_with(&(module_env, filter)));
    }

    pub fn impl_header_to_string_by_id(
        &self,
        id: LocalImplId,
        module_env: ModuleEnv<'_>,
    ) -> String {
        let filter = |_: TraitId, impl_id| {
            if impl_id == id {
                DisplayFilter::ImplSignature
            } else {
                DisplayFilter::Hide
            }
        };
        format!("{}", self.format_with(&(module_env, filter)))
    }
}

impl FormatWith<ModuleEnv<'_>> for TraitImpls {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        self.fmt_with_filter(f, env, |_, _| DisplayFilter::MethodDefinitions)
    }
}

impl<F> FormatWith<(ModuleEnv<'_>, F)> for TraitImpls
where
    F: Fn(TraitId, LocalImplId) -> DisplayFilter,
{
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &(ModuleEnv<'_>, F)) -> fmt::Result {
        self.fmt_with_filter(f, &data.0, &data.1)
    }
}

/// Writes the header of the impl `imp`, which the solver selects by `key`.
pub fn format_impl_header_by_key(
    f: &mut fmt::Formatter,
    key: &TraitKey,
    imp: &TraitImpl,
    env: &ModuleEnv,
) -> fmt::Result {
    let header = ImplHeader {
        trait_id: key.trait_id(),
        input_tys: key.input_tys(),
        output_tys: &imp.output_tys,
        output_effs: &imp.output_effs,
        scope: GenericScope::of_impl(imp, key.as_blanket().map(|key| &key.sub_key), env),
    };
    write!(f, "{header}")
}

/// An impl that the solver selects by a key.
pub(crate) struct SelectableImpl<'a> {
    pub(crate) id: LocalImplId,
    pub(crate) trait_id: TraitId,
    pub(crate) input_tys: &'a [Type],
    /// Its key, if it is a blanket impl.
    pub(crate) blanket: Option<&'a BlanketTraitImplSubKey>,
    pub(crate) imp: &'a TraitImpl,
}

impl<'a> SelectableImpl<'a> {
    /// The generics that the impl sees, and its requirements, read in `env`.
    pub(crate) fn generic_scope(&self, env: &ModuleEnv<'a>) -> GenericScope<'a> {
        GenericScope::of_impl(self.imp, self.blanket, env)
    }

    /// Writes the header of the impl.
    fn format_header(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        let header = ImplHeader {
            trait_id: self.trait_id,
            input_tys: self.input_tys,
            output_tys: &self.imp.output_tys,
            output_effs: &self.imp.output_effs,
            scope: self.generic_scope(env),
        };
        write!(f, "{header}")
    }

    /// Writes the methods of the impl, in its generics: a method that the impl defines has none
    /// of its own, nor requirements.
    fn format_methods(
        &self,
        show_code: bool,
        f: &mut fmt::Formatter,
        env: &ModuleEnv<'_>,
    ) -> fmt::Result {
        let imp = self.imp;
        let trait_def = env.trait_def(self.trait_id);
        let scope = self.generic_scope(env);
        let type_env = scope.type_display_env();
        // A concrete impl may share a method with others: a function generic over the parameters
        // of the trait, which the impl applies to its own.
        let shared = trait_def.param_subst_for(self.input_tys, &imp.output_tys, &imp.output_effs);
        writeln!(f, " {{")?;
        for ((name, _), id) in trait_def.methods.iter().zip(&imp.methods) {
            let function = env.current.get_function_by_id(*id).unwrap();
            let def = &function.definition;
            let ty = match self.blanket {
                Some(_) => def.ty_scheme.ty.clone(),
                None => def.ty_scheme.ty.instantiate_simple(&shared),
            };
            write!(f, "    fn {name}")?;
            fmt_fn_type_with_arg_names(&ty, &def.arg_names, f, &type_env)?;
            writeln!(f, " (#{id})")?;
            if show_code {
                let scope = GenericScope::of_function(env.current, *id, env);
                function.fmt_code_ind(f, &scope.type_display_env(), 2, 1)?;
            }
        }
        writeln!(f, "}}")
    }
}

/// The header of an impl of the trait `trait_id` for `input_tys`, which gives the outputs
/// `output_tys` and `output_effs`, shown with the generics and the requirements of `scope`, its
/// own.
pub(crate) struct ImplHeader<'a> {
    pub(crate) trait_id: TraitId,
    pub(crate) input_tys: &'a [Type],
    pub(crate) output_tys: &'a [Type],
    pub(crate) output_effs: &'a [EffType],
    pub(crate) scope: GenericScope<'a>,
}

impl fmt::Display for ImplHeader<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            scope,
        } = self;
        let type_env = scope.type_display_env();
        let trait_def = type_env.module_env.trait_def(*trait_id);
        let trait_name = type_env.module_env.written_trait_name(*trait_id);
        write!(f, "impl")?;
        if let Some(generic_params) = scope.own_generic_param_list() {
            write!(f, "{generic_params}")?;
        }
        if input_tys.len() == 1 && output_tys.is_empty() && output_effs.is_empty() {
            write!(
                f,
                " {trait_name} for {}",
                input_tys[0].format_with(&type_env)
            )?;
        } else {
            write!(f, " {trait_name} for <")?;
            write_with_separator_and_format_fn(
                input_tys.iter().zip(trait_def.input_type_names.iter()),
                ", ",
                |(ty, name), f| write!(f, "{} = {}", name, ty.format_with(&type_env)),
                f,
            )?;
            if !output_tys.is_empty() {
                write!(f, " |-> ")?;
                write_with_separator_and_format_fn(
                    output_tys.iter().zip(trait_def.output_type_names.iter()),
                    ", ",
                    |(ty, name), f| write!(f, "{} = {}", name, ty.format_with(&type_env)),
                    f,
                )?;
            }
            if !output_effs.is_empty() {
                write!(f, " ! ")?;
                write_with_separator_and_format_fn(
                    output_effs.iter().zip(trait_def.output_effect_names.iter()),
                    ", ",
                    |(eff, name), f| {
                        write!(f, "{name} = ")?;
                        format_effect_binding_value_with_env(eff, f, &type_env)
                    },
                    f,
                )?;
            }
            write!(f, ">")?;
        }
        let requirements = scope.own_requirements();
        if !requirements.is_empty() {
            write!(f, " where ")?;
            format_constraints_consolidated(requirements, f, &type_env)?;
        }
        Ok(())
    }
}

/// Positional native registrations may omit trailing defaulted methods.
#[allow(clippy::too_many_arguments)]
fn complete_native_methods(
    trait_id: TraitId,
    trait_def: &Trait,
    input_tys: &[Type],
    output_tys: &[Type],
    output_effs: &[EffType],
    definitions: Vec<CallableDefinition>,
    functions: Vec<(Function, LocalDecls)>,
    prerequisites: &[PubTypeConstraint],
    runtime_prerequisites: &IdVec<ExtraParameterId, DictionaryReq>,
    arena: &mut ENodeArena,
) -> Vec<ModuleFunction> {
    assert!(
        functions.len() <= definitions.len(),
        "too many native impl methods"
    );
    let mut supplied = functions.into_iter();
    // The definitions are the trait's methods, in order.
    trait_def
        .methods
        .ids()
        .zip(definitions)
        .map(|(index, mut definition)| {
            if let Some((function, locals)) = supplied.next() {
                return ModuleFunction::new_without_debug_info(definition, function, None, locals);
            }
            let default = trait_def.default_methods[index]
                .as_ref()
                .expect("missing required native impl method");
            // Native defaults currently use their enclosing trait evidence. Source defaults with
            // additional contracts need a registration path that resolves those contracts too.
            assert!(trait_def.parent_constraints.is_empty() && trait_def.constraints.is_empty());
            definition.ty_scheme.constraints = prerequisites.to_vec();
            crate::hir::trait_defaults::native_default_call(
                default.function,
                definition,
                DictionaryReq::new_trait_impl(
                    trait_id,
                    input_tys.to_vec(),
                    output_tys.to_vec(),
                    output_effs.to_vec(),
                ),
                runtime_prerequisites.clone(),
                trait_def.get_dictionary_type_for_tys(input_tys, output_tys, output_effs),
                arena,
            )
        })
        .collect()
}

pub(crate) fn dictionary_with_default_entries(
    methods: &IdVec<TraitMethodIndex, LocalFunctionId>,
    getters: &IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
    self_entries: &[bool],
) -> TraitDictionary {
    let mappings = self_entries
        .iter()
        .map(|uses_self| {
            if *uses_self {
                vec![DictionaryEntryEvidence::SelfDictionary]
            } else {
                vec![]
            }
        })
        .chain(getters.iter().map(|_| vec![]))
        .collect();
    build_capturing_dictionary_value(methods, getters, vec![], mappings)
}
