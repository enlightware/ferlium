// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Debug};

use dyn_clone::DynClone;
use itertools::Itertools;
use ustr::{Ustr, ustr};

use crate::{
    FxHashMap, FxHashSet, Location,
    compiler::error::{
        InternalCompilationError, InvalidTraitDefinitionKind, UnsupportedTraitDefinitionKind,
    },
    define_id_type,
    format::{FormatWith, write_identifier, write_with_separator_and_format_fn},
    hir::{NodeArena, dictionary::DictionaryReq, function::CallableDefinition},
    module::{
        FunctionId, GenericNames, GenericScope, ModuleEnv, TraitId, TraitImplId,
        id::{Id, IdVec},
    },
    types::{
        effect_polarity::trait_output_effect_polarities,
        effects::{EffType, EffectVar, EffectsInstSubst},
        trait_solver::TraitSolver,
        r#type::{FnType, Type, TypeDisplayEnv, TypeInstSubst, TypeKind, TypeVar},
        type_inference::{substitution::InstSubst, unify::UnifiedTypeInference},
        type_like::TypeLike,
        type_mapper::BitmapInstantiationMapper,
        type_scheme::{PubTypeConstraint, TypeScheme},
        type_scheme_display::{TypeConstraintRenderStyle, format_pub_type_constraint_with_style},
        type_visitor::{OncePerType, TyVarsCollector},
    },
};

/// What the derivation of an application requires, as selection checks it before building.
#[derive(Debug)]
pub struct DerivedRequirements {
    /// The types whose impls of the same trait the derivation asks for while it builds.
    pub members: Vec<Type>,
    /// Whether the derivation installs its impl before asking for those of its members, so that
    /// a member may require the application itself, in a circle.
    pub reserves: bool,
}

impl DerivedRequirements {
    /// A derivation that asks for no impl while it builds.
    pub fn none() -> Self {
        Self {
            members: Vec::new(),
            reserves: true,
        }
    }
}

/// Help deriving implementations of traits.
///
/// Deriving is in two steps, as for any impl: [`Self::requirements`] tells whether the deriver
/// serves an application, building nothing, and [`Self::derive_impl`] builds the impl of an
/// application that it serves, once the requirements hold.
pub trait Deriver: Debug + DynClone + Sync + Send {
    /// Whether this deriver serves the application of `trait_id` to `input_types`, which are
    /// constant, and what its derivation requires; `None` if it does not serve it.
    fn requirements(
        &self,
        trait_id: TraitId,
        input_types: &[Type],
        solver: &TraitSolver,
    ) -> Option<DerivedRequirements>;

    /// Build the implementation of an application that [`Self::requirements`] serves.
    fn derive_impl(
        &self,
        trait_id: TraitId,
        input_types: &[Type],
        span: Location,
        arena: &mut NodeArena,
        solver: &mut TraitSolver,
    ) -> Result<Option<TraitImplId>, InternalCompilationError>;

    /// The types for which a derivation for `ty` needs the same trait.
    fn derived_members(&self, ty: Type, solver: &TraitSolver) -> Vec<Type>;
}

dyn_clone::clone_trait_object!(Deriver);

/// The direct parts of a type: the shape of a named type, or the members of a structural type.
pub(crate) fn structural_members(ty: Type, solver: &TraitSolver) -> Vec<Type> {
    let kind = ty.data().clone();
    match kind {
        TypeKind::Named(named) => vec![
            solver
                .type_def(named.def)
                .instantiated_shape_with_effects(&named.params, &named.effect_params),
        ],
        TypeKind::Tuple(members) => members,
        TypeKind::Record(fields) | TypeKind::Variant(fields) => {
            fields.into_iter().map(|(_, ty)| ty).collect()
        }
        _ => vec![],
    }
}

/// A trait method argument span, storing the spans of the argument name and its type.
pub type TraitMethodArgSpan = (Location, Location);

define_id_type!(
    /// Index into a trait's method list.
    TraitMethodIndex
);

define_id_type!(
    /// Index into a trait's associated const list.
    TraitAssociatedConstIndex
);

define_id_type!(
    /// Index into a runtime trait dictionary tuple.
    TraitDictionaryEntryIndex
);

/// The member of a trait that an entry of its runtime dictionaries holds: the methods come first,
/// then the associated consts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraitDictionaryMember {
    Method(TraitMethodIndex),
    AssociatedConst(TraitAssociatedConstIndex),
}

define_id_type!(
    /// Index of a parent slot among those of a trait, the same in all its dictionaries.
    TraitParentSlotIndex
);

/// If the trait method is from code, this struct contains the spans of the method.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone)]
pub struct TraitMethodSpans {
    pub name: Location,
    pub args: Vec<TraitMethodArgSpan>,
    pub ret_ty: Option<Location>,
    pub span: Location,
}

/// If the trait is from code, this struct contains the spans of the trait definition.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone)]
pub struct TraitSpans {
    pub name: Location,
    pub input_type_names: Vec<Location>,
    pub output_type_names: Vec<Location>,
    pub output_effect_names: Vec<Location>,
    pub parent_constraints: Vec<Location>,
    pub constraints: Vec<Location>,
    pub methods: Vec<TraitMethodSpans>,
    pub span: Location,
}

/// An associated const declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitAssociatedConst {
    pub name: Ustr,
    pub ty: Type,
    pub doc: Option<String>,
}

impl TraitAssociatedConst {
    pub fn new(name: &str, ty: Type, doc: &str) -> Self {
        Self {
            name: ustr(name),
            ty,
            doc: (!doc.is_empty()).then(|| doc.to_string()),
        }
    }
}

/// A default body checked once in its defining module.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitDefaultMethod {
    pub function: FunctionId,
}

/// The attribute that restricts the impls of a trait to its module.
pub const SEALED_ATTRIBUTE: &str = "sealed";

/// Who may implement a trait.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraitImplPolicy {
    /// Any module may implement the trait, within the orphan rule.
    UserImplementable,
    /// Only the module of the trait may implement it, as `#[sealed]` asks.
    Sealed,
    /// Only trusted native code may implement the trait.
    NativeOnly,
}

/// A trait, equivalent to a multi-parameter type class in Haskell, with output types.
#[derive(Debug, Clone)]
pub struct Trait {
    /// Name of the trait, for debugging purposes.
    pub name: Ustr,
    /// Optional documentation for the trait.
    pub doc: Option<String>,
    /// Number of input types, by convention, the first type variables correspond to input types.
    pub input_type_names: Vec<Ustr>,
    /// Name of the output types.
    /// By convention, the type variables just after input types correspond to output types.
    pub output_type_names: Vec<Ustr>,
    /// Name of the output effects, determined by the input types like output types.
    /// By convention, the first effect variables correspond to output effects.
    pub output_effect_names: Vec<Ustr>,
    /// Trait constraints required to implement this trait.
    pub parent_constraints: Vec<PubTypeConstraint>,
    /// The constraints on the trait, for example related to the associated types.
    pub constraints: Vec<PubTypeConstraint>,
    /// The parent slots of the dictionaries of this trait: the requirements, among its parent
    /// constraints followed by its constraints, whose dictionaries these dictionaries give, on
    /// the trait's own parameters. Set once, when the trait is defined, by
    /// [`Trait::set_parent_slots`].
    pub parent_slots: Vec<PubTypeConstraint>,
    /// The methods provided by the trait.
    pub methods: IdVec<TraitMethodIndex, (Ustr, CallableDefinition)>,
    /// Compiled default bodies, in method order. Native traits have no defaults.
    pub default_methods: IdVec<TraitMethodIndex, Option<TraitDefaultMethod>>,
    /// Compiler-defined associated consts provided by implementations.
    pub associated_consts: IdVec<TraitAssociatedConstIndex, TraitAssociatedConst>,
    /// The trait derivers
    pub derivers: Vec<Box<dyn Deriver>>,
    /// Whether Ferlium source code is allowed to implement this trait.
    pub impl_policy: TraitImplPolicy,
    /// If the trait is from code, this contains the source spans of the definition.
    pub spans: Option<TraitSpans>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraitValidationError {
    Invalid {
        trait_name: Ustr,
        kind: InvalidTraitDefinitionKind,
    },
    Unsupported {
        trait_name: Ustr,
        kind: UnsupportedTraitDefinitionKind,
    },
}

impl TraitValidationError {
    pub fn message(&self) -> String {
        match self {
            Self::Invalid { trait_name, kind } => kind.message(*trait_name),
            Self::Unsupported { trait_name, kind } => kind.message(*trait_name),
        }
    }
}

/// A source of fresh type and effect variables.
pub(crate) trait FreshVariables {
    fn fresh_type(&mut self) -> Type;
    fn fresh_effect(&mut self) -> EffType;
}

/// Pushes `constraint` to `constraints`, with the requirements that it implies: the parent and
/// the `where` constraints of its trait, transitively, at its types. A type or an effect that the
/// constraints of a trait name besides its parameters gets a fresh variable for each use of the
/// trait. A constraint already in `constraints` is not pushed again.
pub(crate) fn push_with_implied<'a>(
    constraint: PubTypeConstraint,
    trait_def: &dyn Fn(TraitId) -> &'a Trait,
    constraints: &mut Vec<PubTypeConstraint>,
    fresh: &mut impl FreshVariables,
) {
    if constraints.contains(&constraint) {
        return;
    }
    constraints.push(constraint.clone());
    push_implied(&constraint, trait_def, constraints, fresh);
}

/// The types and effects implied by a call, including those reached through traits
/// without outputs of their own.
pub(crate) fn implied_outputs<'a>(
    constraint: &PubTypeConstraint,
    trait_def: &dyn Fn(TraitId) -> &'a Trait,
    fresh: &mut impl FreshVariables,
) -> Vec<PubTypeConstraint> {
    let mut implied = Vec::new();
    push_implied(constraint, trait_def, &mut implied, fresh);
    implied.retain(|c| c.trait_with_output_types().is_some() || c.has_output_effects());
    for requirement in &mut implied {
        requirement.instantiate_location(constraint.use_site());
    }
    implied
}

fn push_implied<'a>(
    constraint: &PubTypeConstraint,
    trait_def: &dyn Fn(TraitId) -> &'a Trait,
    constraints: &mut Vec<PubTypeConstraint>,
    fresh: &mut impl FreshVariables,
) {
    if let PubTypeConstraint::HaveTrait {
        trait_id,
        input_tys,
        output_tys,
        output_effs,
        ..
    } = constraint
    {
        let def = trait_def(*trait_id);
        if def.parent_constraints.is_empty() && def.constraints.is_empty() {
            return;
        }
        let mut subst = def.param_subst_for(input_tys, output_tys, output_effs);
        // Each declaration owns the variables omitted from its named parameters.
        // Rename those before expansion, so ancestors cannot reuse local indices.
        for parent in def.parent_constraints.iter().chain(&def.constraints) {
            for var in parent.inner_ty_vars() {
                subst.0.entry(var).or_insert_with(|| fresh.fresh_type());
            }
            for var in parent.inner_effect_vars().into_iter().sorted() {
                subst.1.entry(var).or_insert_with(|| fresh.fresh_effect());
            }
        }
        for parent in def.parent_constraints.iter().chain(&def.constraints) {
            push_with_implied(
                parent.instantiate_simple(&subst),
                trait_def,
                constraints,
                fresh,
            );
        }
    }
}

impl Trait {
    /// The evidence available while checking a default body. Parent constraints are
    /// explicit hidden arguments, just as they are for ordinary generic functions.
    pub(crate) fn default_method_scheme(
        &self,
        trait_id: TraitId,
        index: TraitMethodIndex,
        env: ModuleEnv<'_>,
        span: Location,
    ) -> Result<TypeScheme<FnType>, InternalCompilationError> {
        struct Counters {
            next_type: u32,
            next_effect: u32,
        }
        impl FreshVariables for Counters {
            fn fresh_type(&mut self) -> Type {
                self.next_type += 1;
                Type::variable_id(self.next_type - 1)
            }
            fn fresh_effect(&mut self) -> EffType {
                self.next_effect += 1;
                EffType::single_variable_id(self.next_effect - 1)
            }
        }
        let inputs = (0..self.input_type_count())
            .map(Type::variable_id)
            .collect();
        let outputs = (self.input_type_count()..self.input_type_count() + self.output_type_count())
            .map(Type::variable_id)
            .collect();
        let effects = (0..self.output_effect_count())
            .map(EffType::single_variable_id)
            .collect();
        let mut constraints = Vec::new();
        let mut counters = Counters {
            next_type: self.input_type_count() + self.output_type_count(),
            next_effect: self.output_effect_count(),
        };
        push_with_implied(
            PubTypeConstraint::new_have_trait(trait_id, inputs, outputs, effects, span),
            &|id| env.trait_def(id),
            &mut constraints,
            &mut counters,
        );
        // Use the same functional-dependency unification as ordinary inference:
        // do not silently choose one branch when explicit outputs disagree.
        let mut inference = UnifiedTypeInference::new_with_ty_vars(counters.next_type);
        for _ in 0..counters.next_effect {
            inference.fresh_effect_var();
        }
        inference.coalesce_constraint_outputs(&mut constraints, None, &|id| {
            trait_output_effect_polarities(id, &|id| env.trait_def(id))
        })?;
        Ok(TypeScheme::new_infer_quantifiers_with_constraints(
            inference.substitute_in_fn_type(&self.method(index).1.ty_scheme.ty)?,
            constraints,
        ))
    }

    pub fn from_trait_data(trait_data: Trait) -> Result<Self, TraitValidationError> {
        if trait_data.input_type_names.is_empty() {
            return Err(TraitValidationError::Invalid {
                trait_name: trait_data.name,
                kind: InvalidTraitDefinitionKind::MissingInputTypes,
            });
        }
        trait_data.try_validate()?;
        Ok(trait_data)
    }

    pub fn new<'a>(
        name: &str,
        doc: &str,
        input_type_names: impl Into<Vec<&'a str>>,
        output_type_names: impl Into<Vec<&'a str>>,
        methods: impl Into<Vec<(&'a str, CallableDefinition)>>,
    ) -> Self {
        let input_type_names = input_type_names.into();
        assert!(
            !input_type_names.is_empty(),
            "A trait must have at least one input type."
        );
        let methods = methods
            .into()
            .into_iter()
            .map(|(name, def)| (ustr(name), def))
            .collect::<IdVec<_, _>>();
        let trait_data = Trait {
            name: ustr(name),
            doc: Some(doc.to_string()),
            input_type_names: input_type_names.into_iter().map(ustr).collect(),
            output_type_names: output_type_names.into().into_iter().map(ustr).collect(),
            output_effect_names: Vec::new(),
            parent_constraints: Vec::new(),
            constraints: Vec::new(),
            parent_slots: Vec::new(),
            default_methods: IdVec::from_elem(None, methods.len()),
            methods,
            associated_consts: IdVec::new(),
            derivers: Vec::new(),
            impl_policy: TraitImplPolicy::UserImplementable,
            spans: None,
        };
        Self::from_trait_data(trait_data).unwrap()
    }

    /// Add output effect slots to this trait, re-validating the methods against them.
    pub fn with_output_effects<'a>(mut self, output_effect_names: impl Into<Vec<&'a str>>) -> Self {
        self.output_effect_names = output_effect_names.into().into_iter().map(ustr).collect();
        self.validate();
        self
    }

    pub fn new_with_self_input_type<'a>(
        name: &str,
        doc: &str,
        output_type_names: impl Into<Vec<&'a str>>,
        methods: impl Into<Vec<(&'a str, CallableDefinition)>>,
    ) -> Self {
        Self::new(name, doc, ["Self"], output_type_names, methods)
    }

    pub fn new_with_constraints<'a>(
        name: &str,
        doc: &str,
        input_type_names: impl Into<Vec<&'a str>>,
        output_type_names: impl Into<Vec<&'a str>>,
        constraints: impl Into<Vec<PubTypeConstraint>>,
        methods: impl Into<Vec<(&'a str, CallableDefinition)>>,
    ) -> Self {
        let input_type_names = input_type_names.into();
        assert!(
            !input_type_names.is_empty(),
            "A trait must have at least one input type."
        );
        let methods = methods
            .into()
            .into_iter()
            .map(|(name, def)| (ustr(name), def))
            .collect::<IdVec<_, _>>();
        let trait_data = Trait {
            name: ustr(name),
            doc: Some(doc.to_string()),
            input_type_names: input_type_names.into_iter().map(ustr).collect(),
            output_type_names: output_type_names.into().into_iter().map(ustr).collect(),
            output_effect_names: Vec::new(),
            parent_constraints: Vec::new(),
            constraints: constraints.into(),
            parent_slots: Vec::new(),
            default_methods: IdVec::from_elem(None, methods.len()),
            methods,
            associated_consts: IdVec::new(),
            derivers: Vec::new(),
            impl_policy: TraitImplPolicy::UserImplementable,
            spans: None,
        };
        Self::from_trait_data(trait_data).unwrap()
    }

    pub fn with_associated_consts(
        mut self,
        associated_consts: impl Into<IdVec<TraitAssociatedConstIndex, TraitAssociatedConst>>,
    ) -> Self {
        self.associated_consts = associated_consts.into();
        self.validate();
        self
    }

    pub fn with_native_impl_only(mut self) -> Self {
        self.impl_policy = TraitImplPolicy::NativeOnly;
        self
    }

    /// Add a deriver. Only a trait without outputs has derivers, see [`Self::try_validate`].
    pub fn with_deriver(mut self, deriver: impl Deriver + 'static) -> Self {
        self.derivers.push(Box::new(deriver));
        self.validate();
        self
    }

    /// Set the derivers, see [`Self::with_deriver`].
    pub fn with_derivers(mut self, derivers: Vec<Box<dyn Deriver + 'static>>) -> Self {
        self.derivers = derivers;
        self.validate();
        self
    }

    /// Return the number of input types in this trait.
    pub fn input_type_count(&self) -> u32 {
        self.input_type_names.len() as u32
    }
    /// Return the number of output types in this trait.
    pub fn output_type_count(&self) -> u32 {
        self.output_type_names.len() as u32
    }

    /// Return the number of type variables in this trait.
    pub fn type_var_count(&self) -> u32 {
        self.input_type_count() + self.output_type_count()
    }

    /// Return the number of output effects in this trait.
    pub fn output_effect_count(&self) -> u32 {
        self.output_effect_names.len() as u32
    }

    /// Return impl output effects, defaulting omitted slots to empty effects.
    /// Panics if a non-empty list of the wrong length is given.
    pub fn impl_output_effs_or_pure_defaults(&self, output_effs: Vec<EffType>) -> Vec<EffType> {
        if output_effs.is_empty() {
            vec![EffType::empty(); self.output_effect_count() as usize]
        } else {
            assert_eq!(
                output_effs.len(),
                self.output_effect_count() as usize,
                "Mismatched output effect count when implementing trait {}.",
                self.name,
            );
            output_effs
        }
    }

    /// Return the number of methods in this trait.
    pub fn method_count(&self) -> usize {
        self.methods.len()
    }

    /// Return the number of associated consts in this trait.
    pub fn associated_const_count(&self) -> usize {
        self.associated_consts.len()
    }

    /// Return the number of runtime dictionary entries for this trait.
    pub fn runtime_dictionary_entry_count(&self) -> usize {
        self.method_count() + self.associated_const_count()
    }

    /// Return whether this trait needs a runtime dictionary: it has entries, or parent slots.
    pub fn has_runtime_dictionary(&self) -> bool {
        self.runtime_dictionary_entry_count() > 0 || !self.parent_slots.is_empty()
    }

    /// Whether impls of this trait may require one another in a circle. A prerequisite that asks
    /// for an application already being selected then holds if that selection does, which is all
    /// there is to know of it: the trait has no outputs that the circle would have to give, and
    /// a dictionary is only used once all of the circle exist, by its methods.
    pub fn allows_recursive_impls(&self) -> bool {
        self.output_type_names.is_empty() && self.output_effect_names.is_empty()
    }

    /// Compute the parent slots of this trait, once its requirements are known: those of its
    /// parent constraints and constraints that are trait requirements whose types and effects
    /// are all parameters of this trait, so that an application of the trait determines them,
    /// and whose trait has a runtime dictionary. A requirement that leaves an output to the
    /// implementations, as `D<Self>` for `D<Self |-> ! E>`, has none. `trait_def` gives the
    /// traits that this one implies, which are defined before it; one that it does not give has
    /// no slot.
    pub fn set_parent_slots<'a>(&mut self, trait_def: impl Fn(TraitId) -> Option<&'a Trait>) {
        let type_count = self.input_type_count() + self.output_type_count();
        let effect_count = self.output_effect_count();
        self.parent_slots = self
            .parent_constraints
            .iter()
            .chain(&self.constraints)
            .filter(|constraint| match constraint {
                PubTypeConstraint::HaveTrait { trait_id, .. } => {
                    constraint
                        .inner_ty_vars()
                        .iter()
                        .all(|var| var.name() < type_count)
                        && constraint
                            .inner_effect_vars()
                            .iter()
                            .all(|var| var.name() < effect_count)
                        && trait_def(*trait_id).is_some_and(Trait::has_runtime_dictionary)
                }
                _ => false,
            })
            .cloned()
            .collect();
    }

    /// The parent slots of a dictionary of this trait for an application: the dictionaries of the
    /// requirements in [`Trait::parent_slots`], at the application's types. A slot has the same
    /// index in every dictionary of the trait.
    pub(crate) fn parent_slots(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Vec<DictionaryReq> {
        let subst = self.param_subst_for(input_tys, output_tys, output_effs);
        self.parent_slots
            .iter()
            .map(|constraint| {
                let PubTypeConstraint::HaveTrait {
                    trait_id,
                    input_tys,
                    output_tys,
                    output_effs,
                    ..
                } = constraint.instantiate_simple(&subst)
                else {
                    unreachable!("parent slots are trait requirements")
                };
                DictionaryReq::new_trait_impl(trait_id, input_tys, output_tys, output_effs)
            })
            .collect()
    }

    /// Return the runtime dictionary index for a method.
    pub fn dictionary_method_index(
        &self,
        method_index: TraitMethodIndex,
    ) -> TraitDictionaryEntryIndex {
        assert!(method_index.as_index() < self.method_count());
        TraitDictionaryEntryIndex::from_index(method_index.as_index())
    }

    /// The member of the trait at a runtime dictionary index, the inverse of
    /// [`Self::dictionary_method_index`] and [`Self::dictionary_associated_const_index`].
    pub fn dictionary_entry_member(
        &self,
        entry: TraitDictionaryEntryIndex,
    ) -> Option<TraitDictionaryMember> {
        let index = entry.as_index();
        if index < self.method_count() {
            Some(TraitDictionaryMember::Method(TraitMethodIndex::from_index(
                index,
            )))
        } else if index < self.method_count() + self.associated_const_count() {
            Some(TraitDictionaryMember::AssociatedConst(
                TraitAssociatedConstIndex::from_index(index - self.method_count()),
            ))
        } else {
            None
        }
    }

    /// Return the runtime dictionary index for an associated const.
    pub fn dictionary_associated_const_index(
        &self,
        associated_const_index: TraitAssociatedConstIndex,
    ) -> TraitDictionaryEntryIndex {
        assert!(associated_const_index.as_index() < self.associated_const_count());
        TraitDictionaryEntryIndex::from_index(
            self.method_count() + associated_const_index.as_index(),
        )
    }

    /// Return the index of the associated const with the given name, if it exists.
    pub fn associated_const_index(&self, name: Ustr) -> Option<TraitAssociatedConstIndex> {
        self.associated_consts
            .position(|associated_const| associated_const.name == name)
    }

    /// Return the index of the method with the given name, if it exists.
    pub fn method_index(&self, name: Ustr) -> Option<TraitMethodIndex> {
        self.methods.position(|(fn_name, _)| *fn_name == name)
    }

    /// Return the method at the given trait method index.
    pub fn method(&self, index: TraitMethodIndex) -> &(Ustr, CallableDefinition) {
        &self.methods[index]
    }

    /// Return the associated const at the given trait associated const index.
    pub fn associated_const(&self, index: TraitAssociatedConstIndex) -> &TraitAssociatedConst {
        &self.associated_consts[index]
    }

    /// Validate the trait, ensuring that its method signatures adhere to the limitations of the current implementation.
    pub fn validate(&self) {
        self.try_validate()
            .unwrap_or_else(|error| panic!("{}", error.message()));
    }

    /// Validate the trait and return a descriptive error instead of panicking.
    pub fn try_validate(&self) -> Result<(), TraitValidationError> {
        // Selection takes a derived application to have no outputs, and the effect checks through
        // a derivation rely on it.
        if !self.derivers.is_empty()
            && (!self.output_type_names.is_empty() || !self.output_effect_names.is_empty())
        {
            return Err(TraitValidationError::Unsupported {
                trait_name: self.name,
                kind: UnsupportedTraitDefinitionKind::DerivedOutputs,
            });
        }

        let mut item_names = FxHashSet::default();
        for name in self
            .methods
            .iter()
            .map(|(name, _)| *name)
            .chain(self.associated_consts.iter().map(|item| item.name))
        {
            if !item_names.insert(name) {
                return Err(TraitValidationError::Invalid {
                    trait_name: self.name,
                    kind: InvalidTraitDefinitionKind::DuplicateItem { name },
                });
            }
        }

        // Make sure that parent constraints only refer to the input or the output type variables.
        let trait_type_count = self.type_var_count();
        for constraint in &self.parent_constraints {
            for ty_var in constraint.inner_ty_vars() {
                if ty_var.name() >= trait_type_count {
                    return Err(TraitValidationError::Invalid {
                        trait_name: self.name,
                        kind: InvalidTraitDefinitionKind::InvalidConstraintTypeVar { ty_var },
                    });
                }
            }
        }

        // Make sure that constraints only refer to the input or the output type variables.
        for constraint in &self.constraints {
            for ty_var in constraint.inner_ty_vars() {
                if ty_var.name() >= trait_type_count {
                    return Err(TraitValidationError::Invalid {
                        trait_name: self.name,
                        kind: InvalidTraitDefinitionKind::InvalidConstraintTypeVar { ty_var },
                    });
                }
            }
        }

        // Make sure that associated const types only refer to the input or output type variables.
        for associated_const in &self.associated_consts {
            for ty_var in associated_const.ty.inner_ty_vars() {
                if ty_var.name() >= trait_type_count {
                    return Err(TraitValidationError::Invalid {
                        trait_name: self.name,
                        kind: InvalidTraitDefinitionKind::InvalidConstraintTypeVar { ty_var },
                    });
                }
            }
        }

        // Collect the effect variables that methods are allowed to mention:
        // the trait's output effect slots plus the effect variables bound as
        // outputs of the trait's constraints.
        let mut allowed_effect_vars: FxHashSet<EffectVar> = (0..self.output_effect_count())
            .map(EffectVar::new)
            .collect();
        for constraint in &self.constraints {
            if let Some((_, _, _, _, output_effs, _)) = constraint.as_have_trait() {
                for eff in output_effs {
                    eff.fill_with_inner_effect_vars(&mut allowed_effect_vars);
                }
            }
        }

        // Make sure that all method definitions are valid and refer to the correct type variables.
        for (name, method) in &self.methods {
            for quantifier in &method.ty_scheme.ty_quantifiers {
                if quantifier.name() >= trait_type_count {
                    return Err(TraitValidationError::Unsupported {
                        trait_name: self.name,
                        kind: UnsupportedTraitDefinitionKind::GenericMethod {
                            method_name: *name,
                            quantifier: *quantifier,
                        },
                    });
                }
            }
            let foreign_effect_vars: Vec<_> = method
                .ty_scheme
                .eff_quantifiers
                .iter()
                .filter(|eff_var| !allowed_effect_vars.contains(eff_var))
                .copied()
                .sorted()
                .collect();
            if !foreign_effect_vars.is_empty() {
                return Err(TraitValidationError::Unsupported {
                    trait_name: self.name,
                    kind: UnsupportedTraitDefinitionKind::GenericEffect {
                        method_name: *name,
                        effect_vars: foreign_effect_vars,
                    },
                });
            }
            if !method.ty_scheme.constraints.is_empty() {
                return Err(TraitValidationError::Unsupported {
                    trait_name: self.name,
                    kind: UnsupportedTraitDefinitionKind::GenericConstraints {
                        method_name: *name,
                        constraint_count: method.ty_scheme.constraints.len(),
                    },
                });
            }
            for input_ty_var in 0..self.input_type_count() {
                let ty_var = TypeVar::new(input_ty_var);
                if !method.ty_scheme.ty_quantifiers.contains(&ty_var) {
                    return Err(TraitValidationError::Invalid {
                        trait_name: self.name,
                        kind: InvalidTraitDefinitionKind::MissingInputTypeVarInMethod {
                            method_name: *name,
                            ty_var,
                        },
                    });
                }
            }
            // Make sure that all constraints have their input type variables reachable from
            // the method type, in a single pass.
            // The single pass is important because in TraitImpls::get_impl()
            // we assume that we can get all output type variables in a single pass over the constraints.
            let mut quantifiers: FxHashSet<_> =
                method.ty_scheme.ty_quantifiers.iter().copied().collect();
            for (i, constraint) in self.constraints.iter().enumerate() {
                let (_, _, input_tys, output_tys, _, _) = constraint
                    .as_have_trait()
                    .expect("Only HaveTrait constraints are supported in traits.");
                if !input_tys
                    .iter()
                    .flat_map(TypeLike::inner_ty_vars)
                    .all(|ty_var| quantifiers.contains(&ty_var))
                {
                    return Err(TraitValidationError::Invalid {
                        trait_name: self.name,
                        kind: InvalidTraitDefinitionKind::UnreachableConstraintInputTypeVar {
                            method_name: *name,
                            constraint_index: i,
                        },
                    });
                }
                let mut additional_ty_vars = FxHashSet::default();
                let mut collector = OncePerType::new(TyVarsCollector(&mut additional_ty_vars));
                output_tys.iter().for_each(|ty| ty.visit(&mut collector));
                quantifiers.extend(additional_ty_vars);
            }
        }
        Ok(())
    }

    /// Instantiate all method definitions of this trait for the given input and output types and output effects.
    pub fn instantiate_for_tys(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Vec<CallableDefinition> {
        let inst_subst = self.param_subst_for(input_tys, output_tys, output_effs);
        let mut mapper = BitmapInstantiationMapper::new(&inst_subst);
        self.methods
            .iter()
            .map(|(_, def)| CallableDefinition {
                ty_scheme: def.ty_scheme.map_simplified(&mut mapper),
                result_convention: def.result_convention,
                result_rooted_in: def.result_rooted_in,
                repeatable_addressor: def.repeatable_addressor,
                generic_params: def.generic_params.clone(),
                generic_effect_params: def.generic_effect_params.clone(),
                arg_names: def.arg_names.clone(),
                doc: def.doc.clone(),
                attributes: def.attributes.clone(),
            })
            .collect::<Vec<_>>()
    }

    /// Instantiate all associated const types of this trait for the given input and output types.
    pub fn instantiate_associated_const_tys_for_tys(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Vec<Type> {
        let inst_subst = self.param_subst_for(input_tys, output_tys, output_effs);
        let mut mapper = BitmapInstantiationMapper::new(&inst_subst);
        self.associated_consts
            .iter()
            .map(|associated_const| associated_const.ty.map(&mut mapper))
            .collect()
    }

    /// Get the type of the dictionary for this trait for the given input and output types.
    /// Only the types are substituted, the constraints are not considered.
    pub fn get_dictionary_type_for_tys(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Type {
        let inst_subst = self.param_subst_for(input_tys, output_tys, output_effs);
        let mut mapper = BitmapInstantiationMapper::new(&inst_subst);
        let method_tys = self
            .methods
            .iter()
            .map(|(_, def)| Type::function_type(def.ty_scheme.ty.map(&mut mapper)))
            .collect::<Vec<_>>();
        let associated_const_tys = self
            .associated_consts
            .iter()
            .map(|associated_const| {
                Type::function_type(FnType::new_by_val(
                    [],
                    associated_const.ty.map(&mut mapper),
                    EffType::empty(),
                ))
            })
            .collect::<Vec<_>>();
        Type::tuple(
            method_tys
                .into_iter()
                .chain(associated_const_tys)
                .collect::<Vec<_>>(),
        )
    }

    /// Build the type-variable substitution for this trait applied to the given input and output types.
    pub fn type_param_subst_for_tys(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
    ) -> TypeInstSubst {
        debug_assert_eq!(input_tys.len(), self.input_type_count() as usize);
        debug_assert_eq!(output_tys.len(), self.output_type_count() as usize);
        input_tys
            .iter()
            .chain(output_tys.iter())
            .enumerate()
            .map(|(i, ty)| (TypeVar::new(i as u32), *ty))
            .collect::<FxHashMap<_, _>>()
    }

    /// Build the effect-variable substitution for this trait applied to the given output effects.
    pub fn effect_param_subst_for_effs(&self, output_effs: &[EffType]) -> EffectsInstSubst {
        debug_assert_eq!(output_effs.len(), self.output_effect_count() as usize);
        output_effs
            .iter()
            .enumerate()
            .map(|(i, eff)| (EffectVar::new(i as u32), eff.clone()))
            .collect::<FxHashMap<_, _>>()
    }

    /// Build the full instantiation substitution for this trait applied to the
    /// given input/output types and output effects.
    pub fn param_subst_for(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> InstSubst {
        (
            self.type_param_subst_for_tys(input_tys, output_tys),
            self.effect_param_subst_for_effs(output_effs),
        )
    }
}

impl FormatWith<ModuleEnv<'_>> for Trait {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv) -> fmt::Result {
        if let Some(doc) = &self.doc {
            for line in doc.split("\n") {
                writeln!(f, "/// {line}")?;
            }
        }
        if self.impl_policy == TraitImplPolicy::Sealed {
            writeln!(f, "#[{SEALED_ATTRIBUTE}]")?;
        }
        // The trait's variables are named as its definition writes them.
        let names = GenericNames::of_trait(self);
        let (ty_var_names, eff_var_names) = (names.ty_var_names([], env), names.eff_var_names([]));
        let type_env = TypeDisplayEnv::new(env, &ty_var_names).with_eff_var_names(&eff_var_names);
        write!(f, "trait ")?;
        write_identifier(f, self.name.as_str())?;
        write!(f, " <")?;
        write_with_separator_and_format_fn(
            &self.input_type_names,
            ", ",
            |name, f| write!(f, "{name}"),
            f,
        )?;
        if self.output_type_count() > 0 {
            write!(f, " ↦ ")?;
            write_with_separator_and_format_fn(
                &self.output_type_names,
                ", ",
                |name, f| write!(f, "{name}"),
                f,
            )?;
        }
        if self.output_effect_count() > 0 {
            write!(f, " ! ")?;
            write_with_separator_and_format_fn(
                &self.output_effect_names,
                ", ",
                |name, f| write!(f, "{name}"),
                f,
            )?;
        }
        if !self.parent_constraints.is_empty() {
            write!(f, ">: ")?;
            write_with_separator_and_format_fn(
                &self.parent_constraints,
                ", ",
                |constraint, f| {
                    format_pub_type_constraint_with_style(
                        constraint,
                        f,
                        &type_env,
                        TypeConstraintRenderStyle::ParentList,
                    )
                },
                f,
            )?;
        } else {
            write!(f, ">")?;
        }
        if self.constraints.is_empty() {
            writeln!(f, " {{")?;
        } else {
            write!(f, "\nwhere")?;
            for constraint in &self.constraints {
                write!(f, "\n    ")?;
                constraint.fmt_with(f, &type_env)?;
            }
            writeln!(f, "\n{{")?;
        }
        let mut first = true;
        for (index, (name, def)) in self.methods.iter_enumerated() {
            if first {
                first = false;
            } else {
                writeln!(f)?;
            }
            let scope = GenericScope::of_trait_method(self, def, env);
            def.fmt_with_name_and_scope(f, *name, "    ", &scope)?;
            if self.default_methods[index].is_some() {
                write!(f, " {{ … }}")?;
            } else {
                write!(f, ";")?;
            }
        }
        writeln!(f, "\n}}")?;
        Ok(())
    }
}

impl Trait {
    pub fn validate_impl_size(&self, input_tys: &[Type], output_tys: &[Type], method_count: usize) {
        self.validate_impl_shape(input_tys, output_tys, &[], 0, method_count)
    }

    pub fn validate_impl_shape(
        &self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        associated_const_count: usize,
        method_count: usize,
    ) {
        assert_eq!(
            self.input_type_count(),
            input_tys.len() as u32,
            "Mismatched input type count when implementing trait {}.",
            self.name,
        );
        assert_eq!(
            self.output_type_count(),
            output_tys.len() as u32,
            "Mismatched output type count when implementing trait {}.",
            self.name,
        );
        assert_eq!(
            self.output_effect_count(),
            output_effs.len() as u32,
            "Mismatched output effect count when implementing trait {}.",
            self.name,
        );
        assert_eq!(
            self.associated_consts.len(),
            associated_const_count,
            "Mismatched associated const count when implementing trait {}.",
            self.name,
        );
        assert_eq!(
            self.methods.len(),
            method_count,
            "Mismatched method count when implementing trait {}.",
            self.name,
        );
    }

    /// Span of the trait definition, or synthesized if not available.
    pub fn trait_span(&self) -> Location {
        self.spans
            .as_ref()
            .map_or_else(Location::new_synthesized, |spans| spans.span)
    }
}

#[cfg(test)]
mod tests {
    use std::slice::from_ref;

    use super::*;
    use crate::{
        types::{
            effects::{EffType, PrimitiveEffect},
            r#type::{FnType, Type},
        },
        ustr,
    };

    #[test]
    fn construct_multi_parameter_trait() {
        let fn_ty = FnType::new_by_val(
            [
                Type::variable_id(0),
                Type::variable_id(1),
                Type::variable_id(2),
            ],
            Type::variable_id(3),
            EffType::empty(),
        );
        let trait_def = Trait::new(
            "Add",
            "Addition.",
            ["Lhs", "Rhs", "Output"],
            ["Result"],
            [(
                "add",
                CallableDefinition::new_infer_quantifiers(
                    fn_ty,
                    ["lhs", "rhs", "output"],
                    "Add values.",
                ),
            )],
        );

        assert_eq!(trait_def.name, ustr("Add"));
        assert_eq!(trait_def.input_type_count(), 3);
        assert_eq!(trait_def.output_type_count(), 1);
        assert_eq!(
            trait_def.method_index(ustr("add")),
            Some(TraitMethodIndex::new(0))
        );
    }

    #[test]
    fn construct_trait_with_output_effect() {
        let fn_ty = FnType::new_by_val(
            [Type::variable_id(0)],
            Type::variable_id(1),
            EffType::single_variable_id(0),
        );
        let trait_def = Trait::new(
            "EffProject",
            "Projection with a trait-determined effect.",
            ["Self"],
            ["Output"],
            [(
                "project",
                CallableDefinition::new_infer_quantifiers(fn_ty, ["value"], "Project a value."),
            )],
        )
        .with_output_effects(["E"]);

        assert_eq!(trait_def.output_effect_count(), 1);
        assert_eq!(trait_def.output_effect_names, vec![ustr("E")]);

        // Instantiating the trait substitutes the effect slot in the method signature.
        let read = EffType::single_primitive(PrimitiveEffect::Read);
        let defs = trait_def.instantiate_for_tys(&[Type::unit()], &[Type::unit()], from_ref(&read));
        assert_eq!(defs[0].ty_scheme.ty.effects, read);

        // An empty effect list pads to all-empty effects, a wrong length panics.
        assert_eq!(
            trait_def.impl_output_effs_or_pure_defaults(vec![]),
            vec![EffType::empty()]
        );
    }
}
