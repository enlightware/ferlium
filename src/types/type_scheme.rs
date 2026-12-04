// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    borrow::Borrow,
    collections::BTreeMap,
    hash::{Hash, Hasher},
    num::NonZeroUsize,
};

use enum_as_inner::EnumAsInner;
use itertools::Itertools;
use ustr::Ustr;

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::UstrSpan,
    compiler::error::InternalCompilationError,
    format::{type_variable_index_to_string_latin, type_variable_subscript},
    hir::{
        FnInstData, NodeArena,
        dictionary::{DictionaryReq, ExtraParameters, instantiate_dictionary_requirements},
    },
    module::{ModuleEnv, TraitId},
    parser::location::InstantiableLocation,
    std::{
        STD_MODULE_ID,
        core_traits_names::{REPR_TRAIT_NAME, VALUE_TRAIT_NAME},
        value::{
            is_compiler_provided_value_trait_application,
            is_function_surface_only_value_trait_application, is_value_trait_for_function_type,
            normalize_variant_payload_storage,
        },
    },
    types::{
        effects::{EffType, EffectVar, EffectsInstSubst, no_effects},
        r#trait::Trait,
        trait_solver::TraitSolver,
        r#type::{
            SubscriptArgType, SubscriptMemberType, SubscriptResultConvention, SubscriptType, Type,
            TypeDisplayEnv, TypeInstSubst, TypeVar,
        },
        type_inference::{
            expr::TypeInference, substitution::InstSubst, unify::UnifiedTypeInference,
        },
        type_like::{TypeLike, instantiate_types_in_place},
        type_mapper::{BitmapInstantiationMapper, TypeMapper},
        type_visitor::TypeInnerVisitor,
    },
};

/// Which projection implementations may satisfy projection evidence.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ProjectionRequirementKind {
    /// Only compiler-known structural record-field projection is acceptable.
    Structural,
    /// Any valid projection subscript is acceptable, including structural ones.
    All,
}

impl ProjectionRequirementKind {
    pub fn merge(self, other: Self) -> Self {
        self.min(other)
    }

    pub fn accepts_user_defined_projection(self) -> bool {
        matches!(self, Self::All)
    }

    pub fn is_structural_only(self) -> bool {
        matches!(self, Self::Structural)
    }
}

/// Identity of an obligation within one inference context. Diagnostic locations
/// are deliberately independent of this identity. Published schemes and snapshots
/// carry no origin; entering inference assigns a fresh one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct ConstraintOrigin(Option<NonZeroUsize>);

impl ConstraintOrigin {
    pub(crate) fn new(index: usize) -> Self {
        Self(NonZeroUsize::new(index + 1))
    }

    pub(crate) fn index(self) -> Option<usize> {
        self.0.map(|index| index.get() - 1)
    }
}

/// A constraint that can be part of a type scheme.
/// This corresponds to a solved constraint in HM(X).
#[derive(Debug, Clone, Eq, EnumAsInner)]
pub enum PubTypeConstraint {
    /// Tuple projection constraint: tuple_ty.index = element_ty
    TupleAtIndexIs {
        origin: ConstraintOrigin,
        tuple_ty: Type,
        tuple_span: InstantiableLocation,
        index: usize,
        index_span: InstantiableLocation,
        element_ty: Type,
    },
    /// Runtime projection evidence needed for generic field access.
    ///
    /// The receiver type is the first argument of `subscript_ty`; it is not
    /// stored separately because the evidence is the subscript value itself.
    ProjectionSubscriptIs {
        origin: ConstraintOrigin,
        requirement: ProjectionRequirementKind,
        receiver_span: InstantiableLocation,
        field: Ustr,
        field_span: InstantiableLocation,
        subscript_ty: SubscriptType,
    },
    /// Variant for type: variant_ty ⊇ tag(payload_ty)
    TypeHasVariant {
        origin: ConstraintOrigin,
        variant_ty: Type,
        variant_span: InstantiableLocation,
        tag: Ustr,
        payload_ty: Type,
        payload_span: InstantiableLocation,
    },
    /// The complete `Value<B>` dictionary needed to address one variant case payload.
    ///
    /// This is an ABI evidence obligation, not a trait query: it has no outputs and cannot improve
    /// inference. Keeping it separate also avoids enlarging every ordinary `HaveTrait` constraint
    /// with case-provenance storage.
    VariantPayloadLayout {
        origin: ConstraintOrigin,
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        payload_span: InstantiableLocation,
    },
    /// Where the payload of one variant case is stored, inline or behind a pointer, when
    /// substitution may still change it (`doc/abi.md`, "Tagged unions"). The decision depends on
    /// the whole variant type, so code that has no stored tag to read it from, as a construction
    /// or the layout of the variant, receives it as evidence. Inference keeps this obligation
    /// only while the decision is open, in the canonical form of
    /// [`variant_payload_storage_decision`](crate::std::value::variant_payload_storage_decision).
    VariantPayloadStorage {
        origin: ConstraintOrigin,
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        span: InstantiableLocation,
    },
    /// Types have trait
    HaveTrait {
        origin: ConstraintOrigin,
        trait_id: TraitId,
        input_tys: Vec<Type>,
        /// The known output types of the trait application. This list is full
        /// arity for the trait; traits with no output types use an empty list.
        output_tys: Vec<Type>,
        /// The known output effects of the trait application. This list is full
        /// arity for the trait; traits with no output effects use an empty list.
        output_effs: Vec<EffType>,
        span: InstantiableLocation,
    },
}

impl PubTypeConstraint {
    pub(crate) fn origin(&self) -> ConstraintOrigin {
        match self {
            Self::TupleAtIndexIs { origin, .. }
            | Self::ProjectionSubscriptIs { origin, .. }
            | Self::TypeHasVariant { origin, .. }
            | Self::VariantPayloadLayout { origin, .. }
            | Self::VariantPayloadStorage { origin, .. }
            | Self::HaveTrait { origin, .. } => *origin,
        }
    }

    pub(crate) fn set_origin(&mut self, value: ConstraintOrigin) {
        match self {
            Self::TupleAtIndexIs { origin, .. }
            | Self::ProjectionSubscriptIs { origin, .. }
            | Self::TypeHasVariant { origin, .. }
            | Self::VariantPayloadLayout { origin, .. }
            | Self::VariantPayloadStorage { origin, .. }
            | Self::HaveTrait { origin, .. } => *origin = value,
        }
    }

    /// The dictionary requirement of this constraint if it is a trait requirement.
    pub(crate) fn trait_requirement(&self) -> Option<DictionaryReq> {
        match self {
            Self::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } => Some(DictionaryReq::new_trait_impl(
                *trait_id,
                input_tys.clone(),
                output_tys.clone(),
                output_effs.clone(),
            )),
            _ => None,
        }
    }

    /// Return the canonical dictionary key represented by this constraint before filtering marker
    /// traits or compiler-provided evidence. Variant layout provenance deliberately maps to the
    /// ordinary `Value<payload_ty>` key used by the physical ABI.
    pub(crate) fn dictionary_requirement_key(
        &self,
        value_trait_id: TraitId,
    ) -> Option<DictionaryReq> {
        match self {
            Self::VariantPayloadLayout { payload_ty, .. } => Some(DictionaryReq::new_trait_impl(
                value_trait_id,
                vec![*payload_ty],
                Vec::new(),
                Vec::new(),
            )),
            Self::HaveTrait { .. } => self.trait_requirement(),
            Self::VariantPayloadStorage {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => Some(DictionaryReq::new_variant_payload_indirection(
                *variant_ty,
                *tag,
                *payload_ty,
            )),
            Self::ProjectionSubscriptIs { .. }
            | Self::TypeHasVariant { .. }
            | Self::TupleAtIndexIs { .. } => self.structural_requirement_key(),
        }
    }

    /// The dictionary key of a constraint on the structure of a type: a field or an element of a
    /// tuple, which is the field of its index. None for another constraint, including a variant,
    /// which code reads from the stored tag: where a payload is stored is a requirement of its own,
    /// [`Self::VariantPayloadStorage`].
    pub(crate) fn structural_requirement_key(&self) -> Option<DictionaryReq> {
        match self {
            Self::ProjectionSubscriptIs {
                requirement,
                field,
                subscript_ty,
                ..
            } => Some(DictionaryReq::new_projection_subscript(
                *requirement,
                *field,
                subscript_ty.clone(),
            )),
            Self::TupleAtIndexIs {
                origin: _,
                tuple_ty,
                tuple_span,
                index,
                index_span,
                element_ty,
            } => Self::new_structural_projection_subscript_is(
                *tuple_ty,
                tuple_span.use_site,
                Ustr::from(index.to_string().as_str()),
                index_span.use_site,
                *element_ty,
            )
            .structural_requirement_key(),
            Self::TypeHasVariant { .. }
            | Self::VariantPayloadLayout { .. }
            | Self::VariantPayloadStorage { .. }
            | Self::HaveTrait { .. } => None,
        }
    }

    pub fn new_tuple_at_index_is(
        tuple_ty: Type,
        tuple_span: Location,
        index: usize,
        index_span: Location,
        element_ty: Type,
    ) -> Self {
        Self::TupleAtIndexIs {
            origin: ConstraintOrigin::default(),
            tuple_ty,
            tuple_span: InstantiableLocation::new(tuple_span),
            index,
            index_span: InstantiableLocation::new(index_span),
            element_ty,
        }
    }

    pub fn new_structural_projection_subscript_is(
        receiver_ty: Type,
        receiver_span: Location,
        field: Ustr,
        field_span: Location,
        ret_ty: Type,
    ) -> Self {
        let member =
            SubscriptMemberType::new(no_effects(), SubscriptResultConvention::AddressorPlace);
        Self::ProjectionSubscriptIs {
            origin: ConstraintOrigin::default(),
            requirement: ProjectionRequirementKind::Structural,
            receiver_span: InstantiableLocation::new(receiver_span),
            field,
            field_span: InstantiableLocation::new(field_span),
            subscript_ty: SubscriptType::new(
                vec![SubscriptArgType::access(receiver_ty)],
                ret_ty,
                Some(member.clone()),
                Some(member),
            ),
        }
    }

    pub fn new_projection_subscript_is(
        requirement: ProjectionRequirementKind,
        receiver_span: Location,
        field: Ustr,
        field_span: Location,
        subscript_ty: SubscriptType,
    ) -> Self {
        Self::ProjectionSubscriptIs {
            origin: ConstraintOrigin::default(),
            requirement,
            receiver_span: InstantiableLocation::new(receiver_span),
            field,
            field_span: InstantiableLocation::new(field_span),
            subscript_ty,
        }
    }

    pub fn new_type_has_variant(
        variant_ty: Type,
        variant_span: Location,
        tag: Ustr,
        payload_ty: Type,
        payload_span: Location,
    ) -> Self {
        Self::TypeHasVariant {
            origin: ConstraintOrigin::default(),
            variant_ty,
            variant_span: InstantiableLocation::new(variant_span),
            tag,
            payload_ty,
            payload_span: InstantiableLocation::new(payload_span),
        }
    }

    pub fn new_have_trait(
        trait_id: TraitId,
        input_tys: Vec<Type>,
        output_tys: Vec<Type>,
        output_effs: Vec<EffType>,
        span: Location,
    ) -> Self {
        Self::HaveTrait {
            origin: ConstraintOrigin::default(),
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            span: InstantiableLocation::new(span),
        }
    }

    pub fn new_variant_payload_layout(
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        payload_span: Location,
    ) -> Self {
        Self::VariantPayloadLayout {
            origin: ConstraintOrigin::default(),
            variant_ty,
            tag,
            payload_ty,
            payload_span: InstantiableLocation::new(payload_span),
        }
    }

    pub fn new_variant_payload_storage(
        variant_ty: Type,
        tag: Ustr,
        payload_ty: Type,
        span: Location,
    ) -> Self {
        Self::VariantPayloadStorage {
            origin: ConstraintOrigin::default(),
            variant_ty,
            tag,
            payload_ty,
            span: InstantiableLocation::new(span),
        }
    }

    pub fn use_site(&self) -> Location {
        use PubTypeConstraint::*;
        match self {
            TupleAtIndexIs { tuple_span, .. } => tuple_span.use_site,
            ProjectionSubscriptIs { receiver_span, .. } => receiver_span.use_site,
            TypeHasVariant { variant_span, .. } => variant_span.use_site,
            VariantPayloadLayout { payload_span, .. } => payload_span.use_site,
            VariantPayloadStorage { span, .. } => span.use_site,
            HaveTrait { span, .. } => span.use_site,
        }
    }

    pub fn instantiate_location(&mut self, use_site: Location) {
        use PubTypeConstraint::*;
        match self {
            TupleAtIndexIs {
                tuple_span,
                index_span,
                ..
            } => {
                tuple_span.instantiate(use_site);
                index_span.instantiate(use_site);
            }
            ProjectionSubscriptIs {
                receiver_span,
                field_span,
                ..
            } => {
                receiver_span.instantiate(use_site);
                field_span.instantiate(use_site);
            }
            TypeHasVariant {
                payload_span: span, ..
            }
            | VariantPayloadLayout {
                payload_span: span, ..
            }
            | VariantPayloadStorage { span, .. } => {
                span.instantiate(use_site);
            }
            HaveTrait { span, .. } => {
                span.instantiate(use_site);
            }
        }
    }

    pub fn instantiate_location_cloned(&self, use_site: Location) -> Self {
        let mut constraint = self.clone();
        constraint.instantiate_location(use_site);
        constraint
    }

    pub fn instantiate_and_drop_if_solved(
        &self,
        subst: &mut InstSubst,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Option<Self>, InternalCompilationError> {
        let constraint = self.instantiate_simple(subst);
        use PubTypeConstraint::*;
        Ok(match &constraint {
            TupleAtIndexIs {
                tuple_ty,
                index,
                element_ty,
                ..
            } => {
                if tuple_ty.is_constant() && element_ty.is_constant() {
                    let tuple_ty_data = tuple_ty.data();
                    let tuple_data = tuple_ty_data.as_tuple().unwrap();
                    assert!(tuple_data.get(*index).unwrap() == element_ty);
                    None
                } else {
                    Some(constraint)
                }
            }
            ProjectionSubscriptIs { .. } => Some(constraint),
            TypeHasVariant {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => {
                if variant_ty.is_constant() && payload_ty.is_constant() {
                    let variant_ty_data = variant_ty.data();
                    let variant_data = variant_ty_data.as_variant().unwrap();
                    assert!(variant_data.iter().find(|t| t.0 == *tag).unwrap().1 == *payload_ty);
                    None
                } else {
                    Some(constraint)
                }
            }
            VariantPayloadLayout { .. } => Some(constraint),
            // Instantiation may close the storage; the code that it applies to resolves the
            // evidence then, from the instantiated type.
            VariantPayloadStorage { .. } => {
                normalize_variant_payload_storage(&constraint, &*trait_solver)?
            }
            HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                span,
                ..
            } => {
                let trait_def = trait_solver.trait_def(*trait_id);
                if is_compiler_provided_value_trait_application(
                    *trait_id,
                    trait_def,
                    input_tys,
                    output_tys,
                    trait_solver,
                ) {
                    return Ok(None);
                }
                if input_tys.iter().all(|ty| ty.is_trait_input_resolved()) {
                    let (got_output_tys, got_output_effs) =
                        trait_solver.solve_outputs(*trait_id, input_tys, span.use_site, arena)?;
                    assert_eq!(got_output_tys.len(), output_tys.len());
                    for (got_output_ty, output_ty) in got_output_tys.iter().zip(output_tys.iter()) {
                        let inner_ty_vars = output_ty.inner_ty_vars();
                        if inner_ty_vars.is_empty() {
                            assert_eq!(got_output_ty, output_ty);
                        } else {
                            // Unify the two types and get back the substitution
                            let ty_var_count = inner_ty_vars.len() as u32;
                            let ty_subst = (0..ty_var_count)
                                .map(|ty_var| {
                                    (inner_ty_vars[ty_var as usize], Type::variable_id(ty_var))
                                })
                                .collect::<TypeInstSubst>();
                            let local_subst = (ty_subst, EffectsInstSubst::default());
                            let mut ty_inf = UnifiedTypeInference::new_with_ty_vars(ty_var_count);
                            let output_ty = output_ty.instantiate_simple(&local_subst);
                            ty_inf
                                .unify_same_type_with_sub_effects(
                                    *got_output_ty,
                                    span.use_site,
                                    output_ty,
                                    span.use_site,
                                )
                                .unwrap();
                            for (index, inner_ty_var) in inner_ty_vars.iter().enumerate() {
                                let ty = ty_inf.lookup_type_var(TypeVar::new(index as u32));
                                assert!(ty.is_constant());
                                subst.0.insert(*inner_ty_var, ty);
                            }
                        }
                    }
                    for (got_output_eff, output_eff) in
                        got_output_effs.iter().zip(output_effs.iter())
                    {
                        let inner_eff_vars = output_eff.inner_vars();
                        if inner_eff_vars.is_empty() {
                            assert_eq!(got_output_eff, output_eff);
                        } else if let Some(eff_var) = output_eff.to_single_variable() {
                            subst.1.insert(eff_var, got_output_eff.clone());
                        } else {
                            // The constraint's output effect mixes variables and primitives;
                            // bind each variable to the whole solved effect, which is a
                            // conservative upper bound and keeps the scheme instantiable.
                            for eff_var in inner_eff_vars {
                                subst.1.insert(eff_var, got_output_eff.clone());
                            }
                        }
                    }
                    None
                } else {
                    Some(constraint)
                }
            }
        })
    }
}

impl TypeLike for PubTypeConstraint {
    fn map(&self, f: &mut impl TypeMapper) -> Self {
        use PubTypeConstraint::*;
        match self {
            TupleAtIndexIs {
                origin,
                tuple_ty,
                tuple_span,
                index,
                index_span,
                element_ty,
            } => TupleAtIndexIs {
                origin: *origin,
                tuple_ty: tuple_ty.map(f),
                tuple_span: tuple_span.clone(),
                index: *index,
                index_span: index_span.clone(),
                element_ty: element_ty.map(f),
            },
            ProjectionSubscriptIs {
                origin,
                requirement,
                receiver_span,
                field,
                field_span,
                subscript_ty,
            } => ProjectionSubscriptIs {
                origin: *origin,
                requirement: *requirement,
                receiver_span: receiver_span.clone(),
                field: *field,
                field_span: field_span.clone(),
                subscript_ty: subscript_ty.map(f),
            },
            TypeHasVariant {
                origin,
                variant_ty,
                variant_span,
                tag,
                payload_ty,
                payload_span,
            } => TypeHasVariant {
                origin: *origin,
                variant_ty: variant_ty.map(f),
                variant_span: variant_span.clone(),
                tag: *tag,
                payload_ty: payload_ty.map(f),
                payload_span: payload_span.clone(),
            },
            VariantPayloadLayout {
                origin,
                variant_ty,
                tag,
                payload_ty,
                payload_span,
            } => VariantPayloadLayout {
                origin: *origin,
                variant_ty: variant_ty.map(f),
                tag: *tag,
                payload_ty: payload_ty.map(f),
                payload_span: payload_span.clone(),
            },
            VariantPayloadStorage {
                origin,
                variant_ty,
                tag,
                payload_ty,
                span,
            } => VariantPayloadStorage {
                origin: *origin,
                variant_ty: variant_ty.map(f),
                tag: *tag,
                payload_ty: payload_ty.map(f),
                span: span.clone(),
            },
            HaveTrait {
                origin,
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                span,
            } => HaveTrait {
                origin: *origin,
                trait_id: *trait_id,
                input_tys: input_tys.iter().map(|ty| ty.map(f)).collect(),
                output_tys: output_tys.iter().map(|ty| ty.map(f)).collect(),
                output_effs: output_effs
                    .iter()
                    .map(|eff| f.map_effect_type(eff))
                    .collect(),
                span: span.clone(),
            },
        }
    }

    fn visit(&self, visitor: &mut impl TypeInnerVisitor) {
        use PubTypeConstraint::*;
        match self {
            TupleAtIndexIs {
                tuple_ty,
                element_ty,
                ..
            } => {
                tuple_ty.visit(visitor);
                element_ty.visit(visitor);
            }
            ProjectionSubscriptIs { subscript_ty, .. } => {
                subscript_ty.visit(visitor);
            }
            TypeHasVariant {
                variant_ty,
                payload_ty,
                ..
            } => {
                variant_ty.visit(visitor);
                payload_ty.visit(visitor);
            }
            VariantPayloadLayout { payload_ty, .. } => {
                // The enclosing variant is provenance, not another semantic type obligation. Its
                // graph is mapped above to keep evidence identity current, while only `payload_ty`
                // determines accessibility and quantification, exactly like the `Value<B>` this
                // requirement supplies at runtime.
                payload_ty.visit(visitor);
            }
            VariantPayloadStorage {
                variant_ty,
                payload_ty,
                ..
            } => {
                // The whole variant type decides the storage, so its variables are those of
                // the obligation.
                variant_ty.visit(visitor);
                payload_ty.visit(visitor);
            }
            HaveTrait {
                input_tys,
                output_tys,
                output_effs,
                ..
            } => {
                for ty in input_tys {
                    ty.visit(visitor);
                }
                for ty in output_tys {
                    ty.visit(visitor);
                }
                for eff in output_effs {
                    visitor.visit_eff_ty(eff);
                }
            }
        }
    }
}

impl TypeLike for Vec<PubTypeConstraint> {
    fn map(&self, f: &mut impl TypeMapper) -> Self {
        self.iter().map(|c| c.map(f)).collect()
    }

    fn visit(&self, visitor: &mut impl TypeInnerVisitor) {
        for c in self {
            c.visit(visitor);
        }
    }
}

impl PartialEq for PubTypeConstraint {
    fn eq(&self, other: &Self) -> bool {
        use PubTypeConstraint::*;
        match (self, other) {
            (
                TupleAtIndexIs {
                    tuple_ty: t_ty1,
                    index: idx1,
                    element_ty: e_ty1,
                    ..
                },
                TupleAtIndexIs {
                    tuple_ty: t_ty2,
                    index: idx2,
                    element_ty: e_ty2,
                    ..
                },
            ) => t_ty1 == t_ty2 && idx1 == idx2 && e_ty1 == e_ty2,
            (
                ProjectionSubscriptIs {
                    requirement: r1,
                    field: f1,
                    subscript_ty: s_ty1,
                    ..
                },
                ProjectionSubscriptIs {
                    requirement: r2,
                    field: f2,
                    subscript_ty: s_ty2,
                    ..
                },
            ) => r1 == r2 && f1 == f2 && s_ty1 == s_ty2,
            (
                TypeHasVariant {
                    variant_ty: v_ty1,
                    tag: tag1,
                    payload_ty: p_ty1,
                    ..
                },
                TypeHasVariant {
                    variant_ty: v_ty2,
                    tag: tag2,
                    payload_ty: p_ty2,
                    ..
                },
            ) => v_ty1 == v_ty2 && tag1 == tag2 && p_ty1 == p_ty2,
            (
                VariantPayloadLayout {
                    variant_ty: v_ty1,
                    tag: tag1,
                    payload_ty: p_ty1,
                    ..
                },
                VariantPayloadLayout {
                    variant_ty: v_ty2,
                    tag: tag2,
                    payload_ty: p_ty2,
                    ..
                },
            ) => v_ty1 == v_ty2 && tag1 == tag2 && p_ty1 == p_ty2,
            (
                VariantPayloadStorage {
                    variant_ty: v_ty1,
                    tag: tag1,
                    payload_ty: p_ty1,
                    ..
                },
                VariantPayloadStorage {
                    variant_ty: v_ty2,
                    tag: tag2,
                    payload_ty: p_ty2,
                    ..
                },
            ) => v_ty1 == v_ty2 && tag1 == tag2 && p_ty1 == p_ty2,
            (
                HaveTrait {
                    trait_id: t1,
                    input_tys: i1,
                    output_tys: o1,
                    output_effs: e1,
                    ..
                },
                HaveTrait {
                    trait_id: t2,
                    input_tys: i2,
                    output_tys: o2,
                    output_effs: e2,
                    ..
                },
            ) => t1 == t2 && i1 == i2 && o1 == o2 && e1 == e2,
            _ => false,
        }
    }
}

impl Hash for PubTypeConstraint {
    fn hash<H: Hasher>(&self, state: &mut H) {
        use PubTypeConstraint::*;
        match self {
            TupleAtIndexIs {
                tuple_ty,
                index,
                element_ty,
                ..
            } => {
                tuple_ty.hash(state);
                index.hash(state);
                element_ty.hash(state);
            }
            ProjectionSubscriptIs {
                requirement,
                field,
                subscript_ty,
                ..
            } => {
                requirement.hash(state);
                field.hash(state);
                subscript_ty.hash(state);
            }
            TypeHasVariant {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => {
                variant_ty.hash(state);
                tag.hash(state);
                payload_ty.hash(state);
            }
            VariantPayloadLayout {
                variant_ty,
                tag,
                payload_ty,
                ..
            }
            | VariantPayloadStorage {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => {
                variant_ty.hash(state);
                tag.hash(state);
                payload_ty.hash(state);
            }
            HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } => {
                trait_id.hash(state);
                for ty in input_tys {
                    ty.hash(state);
                }
                for ty in output_tys {
                    ty.hash(state);
                }
                for eff in output_effs {
                    eff.hash(state);
                }
            }
        }
    }
}

/// Aggregated TypeHasVariant constraints.
pub type VariantConstraint = BTreeMap<Ustr, Type>;
/// Aggregated TupleAtIndexIs constraints.
pub type TupleConstraint = BTreeMap<usize, Type>;

/// A type, with quantified type variables and associated constraints.
#[derive(Clone, Debug)]
pub struct TypeScheme<Ty: TypeLike> {
    // for a compiled module, quantifiers should be equal to the type variables in the type
    // and the constraints.
    pub ty_quantifiers: Vec<TypeVar>,
    pub eff_quantifiers: FxHashSet<EffectVar>,
    pub ty: Ty,
    pub constraints: Vec<PubTypeConstraint>,
}

impl<Ty: TypeLike + PartialEq> PartialEq for TypeScheme<Ty> {
    fn eq(&self, other: &Self) -> bool {
        self.ty_quantifiers == other.ty_quantifiers
            && self.eff_quantifiers == other.eff_quantifiers
            && self.ty == other.ty
            && self.constraints == other.constraints
    }
}

impl<Ty: TypeLike + Eq> Eq for TypeScheme<Ty> {}

impl<Ty: TypeLike> TypeScheme<Ty> {
    /// Creates a new type scheme with no quantifier nor constraints.
    pub fn new_just_type(ty: Ty) -> Self {
        Self {
            ty_quantifiers: vec![],
            eff_quantifiers: FxHashSet::default(),
            ty,
            constraints: vec![],
        }
    }

    /// Creates a new type scheme by inferring quantifiers from the type, and no constraints.
    pub fn new_infer_quantifiers(ty: Ty) -> Self {
        let ty_quantifiers = ty.inner_ty_vars();
        let eff_quantifiers = ty.input_effect_vars();
        Self {
            ty_quantifiers,
            eff_quantifiers,
            ty,
            constraints: vec![],
        }
    }

    /// Creates a new type scheme by inferring quantifiers from the type, and some constraints.
    pub fn new_infer_quantifiers_with_constraints(
        ty: Ty,
        constraints: Vec<PubTypeConstraint>,
    ) -> Self {
        let ty_quantifiers = Self::list_ty_vars(&ty, constraints.iter());
        let eff_quantifiers = Self::list_eff_vars(&ty, constraints.iter());
        Self {
            ty_quantifiers,
            eff_quantifiers,
            ty,
            constraints,
        }
    }

    pub(crate) fn display_ty_var_names(&self) -> FxHashMap<TypeVar, Ustr> {
        self.display_ty_var_names_with_source_params(&[])
    }

    pub(crate) fn display_ty_var_names_with_source_params(
        &self,
        source_generic_params: &[UstrSpan],
    ) -> FxHashMap<TypeVar, Ustr> {
        let mut names = FxHashMap::default();
        let mut used = FxHashSet::default();
        for (index, (name, _)) in source_generic_params.iter().enumerate() {
            let ty_var = TypeVar::new(index as u32);
            used.insert(*name);
            if self.ty_quantifiers.contains(&ty_var) {
                names.insert(ty_var, *name);
            }
        }
        for quantifier in self.ty_quantifiers.iter().sorted() {
            if names.contains_key(quantifier) {
                continue;
            }
            let mut index = quantifier.name();
            loop {
                let candidate = Ustr::from(&type_variable_index_to_string_latin(index));
                if !used.contains(&candidate) {
                    names.insert(*quantifier, candidate);
                    used.insert(candidate);
                    break;
                }
                index += 1;
            }
        }
        names
    }

    pub(crate) fn display_ty_quantifiers_with_source_params(
        &self,
        source_generic_params: &[UstrSpan],
    ) -> Vec<TypeVar> {
        (0..source_generic_params.len())
            .map(|index| TypeVar::new(index as u32))
            .filter(|ty_var| self.ty_quantifiers.contains(ty_var))
            .chain(
                self.ty_quantifiers
                    .iter()
                    .copied()
                    .sorted()
                    .filter(|ty_var| ty_var.name() as usize >= source_generic_params.len()),
            )
            .unique()
            .collect()
    }

    pub(crate) fn display_eff_var_names_with_source_params(
        &self,
        source_generic_params: &[UstrSpan],
    ) -> FxHashMap<EffectVar, Ustr> {
        let mut names = FxHashMap::default();
        let mut used = FxHashSet::default();
        for (index, (name, _)) in source_generic_params.iter().enumerate() {
            let eff_var = EffectVar::new(index as u32);
            used.insert(*name);
            names.insert(eff_var, *name);
        }
        for quantifier in self.eff_quantifiers.iter().sorted() {
            if names.contains_key(quantifier) {
                continue;
            }
            let mut index = quantifier.name();
            loop {
                let candidate = Ustr::from(&format!("e{}", type_variable_subscript(index)));
                if !used.contains(&candidate) {
                    names.insert(*quantifier, candidate);
                    used.insert(candidate);
                    break;
                }
                index += 1;
            }
        }
        names
    }

    pub(crate) fn display_eff_quantifiers_with_source_params(
        &self,
        source_generic_params: &[UstrSpan],
    ) -> Vec<EffectVar> {
        (0..source_generic_params.len())
            .map(|index| EffectVar::new(index as u32))
            .filter(|eff_var| self.eff_quantifiers.contains(eff_var))
            .chain(
                self.eff_quantifiers
                    .iter()
                    .copied()
                    .sorted()
                    .filter(|eff_var| eff_var.name() as usize >= source_generic_params.len()),
            )
            .unique()
            .collect()
    }

    pub(crate) fn type_display_env<'a, 'm>(
        &'a self,
        env: &'a ModuleEnv<'m>,
        ty_var_names: &'a FxHashMap<TypeVar, Ustr>,
    ) -> TypeDisplayEnv<'a, 'm> {
        TypeDisplayEnv::new(env, ty_var_names)
    }

    /// Returns the type quantifiers of this type scheme.
    #[allow(dead_code)]
    pub(crate) fn ty_quantifiers_from_signature(&self) -> Vec<TypeVar> {
        Self::list_ty_vars(&self.ty, self.constraints.iter())
    }

    /// Returns whether there are no quantifiers nor constraints nor effects.
    pub fn is_just_type(&self) -> bool {
        self.is_just_type_and_effects() && self.eff_quantifiers.is_empty()
    }

    /// Returns whether there are no quantifiers nor constraints.
    pub fn is_just_type_and_effects(&self) -> bool {
        self.ty_quantifiers.is_empty() && self.constraints.is_empty()
    }

    /// Returns the type of this type scheme.
    pub fn ty(&self) -> &Ty {
        &self.ty
    }

    /// Returns the constraints of this type scheme.
    pub fn constraints(&self) -> &[PubTypeConstraint] {
        &self.constraints
    }

    /// Instantiates this type scheme with fresh type variables in ty_inf.
    /// If trait_var_counts is not None, it will ensure having fresh type variables
    /// from 0 to the type count-1 and fresh effect variables from 0 to the effect count-1.
    pub(crate) fn instantiate_with_fresh_vars(
        &self,
        ty_inf: &mut TypeInference,
        use_site: Location,
        trait_var_counts: Option<(u32, u32)>,
        env: ModuleEnv<'_>,
    ) -> (Ty, FnInstData, InstSubst) {
        let mut ty_subst = ty_inf.fresh_type_var_subst(&self.ty_quantifiers);
        let mut eff_subst = ty_inf.fresh_effect_var_subst(&self.eff_quantifiers);
        if let Some((ty_var_count, eff_var_count)) = trait_var_counts {
            let mut ext_subst = FxHashMap::default();
            for ty_var_index in 0..ty_var_count {
                let ty_var = TypeVar::new(ty_var_index);
                if !ty_subst.contains_key(&ty_var) {
                    ext_subst.insert(ty_var, Type::variable(ty_inf.fresh_type_var()));
                }
            }
            ty_subst.extend(ext_subst);
            for eff_var_index in 0..eff_var_count {
                let eff_var = EffectVar::new(eff_var_index);
                eff_subst
                    .entry(eff_var)
                    .or_insert_with(|| ty_inf.fresh_effect_var_ty());
            }
        }
        let subst = (ty_subst, eff_subst);
        let mut mapper = BitmapInstantiationMapper::new(&subst);
        for constraint in &self.constraints {
            let mut constraint = constraint.map(&mut mapper);
            constraint.instantiate_location(use_site);
            ty_inf.add_pub_constraint(constraint);
        }
        let ty = self.ty.map(&mut mapper);
        let dict_req = instantiate_dictionary_requirements(
            &self.extra_parameters(env).requirements,
            &mut mapper,
        );
        // Record the instantiation positionally (see doc/generic-instantiation.md). Built from the
        // quantifiers rather than from `subst`, which the `trait_var_counts` path above extends with
        // entries beyond them.
        let ty_args = self
            .ty_quantifiers
            .iter()
            .map(|quantifier| {
                *subst
                    .0
                    .get(quantifier)
                    .expect("every type quantifier is instantiated")
            })
            .collect();
        // `eff_quantifiers` is a set; sorting matches this scheme's `Hash` impl, so there is one
        // canonical order rather than two.
        let eff_args = self
            .eff_quantifiers
            .iter()
            .sorted()
            .map(|quantifier| {
                subst
                    .1
                    .get(quantifier)
                    .expect("every effect quantifier is instantiated")
                    .clone()
            })
            .collect();
        (ty, FnInstData::new(dict_req, ty_args, eff_args), subst)
    }

    /// The instance data of the instance of this scheme that gives `ty_args` to its type
    /// quantifiers, in their order, and `eff_args` to its effect quantifiers, sorted.
    pub(crate) fn instance_data(
        &self,
        ty_args: Vec<Type>,
        eff_args: Vec<EffType>,
        env: ModuleEnv<'_>,
    ) -> FnInstData {
        let subst: InstSubst = (
            self.ty_quantifiers
                .iter()
                .copied()
                .zip(ty_args.iter().copied())
                .collect(),
            self.eff_quantifiers
                .iter()
                .sorted()
                .copied()
                .zip(eff_args.iter().cloned())
                .collect(),
        );
        let dict_req = instantiate_dictionary_requirements(
            &self.extra_parameters(env).requirements,
            &mut BitmapInstantiationMapper::new(&subst),
        );
        FnInstData::new(dict_req, ty_args, eff_args)
    }

    /// Helper function to list free type variables in a type and its constraints.
    pub(crate) fn list_ty_vars(
        ty: &Ty,
        constraints: impl Iterator<Item = impl Borrow<PubTypeConstraint>>,
    ) -> Vec<TypeVar> {
        ty.inner_ty_vars()
            .into_iter()
            .chain(constraints.flat_map(|constraint| constraint.borrow().inner_ty_vars()))
            .unique()
            .collect()
    }

    /// Helper function to list free effect variables in a type and its constraints.
    pub(crate) fn list_eff_vars(
        ty: &Ty,
        constraints: impl Iterator<Item = impl Borrow<PubTypeConstraint>>,
    ) -> FxHashSet<EffectVar> {
        ty.inner_effect_vars()
            .into_iter()
            .chain(constraints.flat_map(|constraint| constraint.borrow().inner_effect_vars()))
            .unique()
            .collect()
    }

    pub(crate) fn normalize(&mut self) -> InstSubst {
        self.normalize_with_leading_effects(&[])
    }

    /// As [`Self::normalize`], numbering the retained variables of `leading` first, in their
    /// order: written generics, which keep their names by position.
    pub(crate) fn normalize_with_leading_effects(&mut self, leading: &[EffectVar]) -> InstSubst {
        // Build a substitution that maps each type quantifier to a fresh type variable from 0.
        let ty_subst = normalize_types(&mut self.ty_quantifiers);

        // Build a substitution that maps each retained effect quantifier to a fresh effect variable from 0.
        // Note: in case of recursive functions, we might have output-only effects.
        // In this case, replace them with empty effects.
        let mut eff_subst = EffectsInstSubst::default();
        let input_effect_vars = self.ty.input_effect_vars();
        let mut retained_effect_vars = input_effect_vars.clone();
        self.constraints
            .fill_with_inner_effect_vars(&mut retained_effect_vars);
        self.ty.output_effect_vars().iter().for_each(|var| {
            if !retained_effect_vars.contains(var) {
                eff_subst.insert(*var, EffType::empty());
            }
        });
        self.eff_quantifiers = leading
            .iter()
            .copied()
            .filter(|var| retained_effect_vars.contains(var))
            .chain(
                retained_effect_vars
                    .iter()
                    .copied()
                    .sorted()
                    .filter(|var| !leading.contains(var)),
            )
            .enumerate()
            .map(|(i, var)| {
                let new_var = EffectVar::new(i as u32);
                eff_subst.insert(var, EffType::single_variable(new_var));
                new_var
            })
            .collect();

        // Apply to type and constraints
        let subst = (ty_subst, eff_subst);
        let mut mapper = BitmapInstantiationMapper::new(&subst);
        self.ty = self.ty.map(&mut mapper);
        instantiate_types_in_place(&mut self.constraints, &mut mapper);

        // Return
        subst
    }

    /// Map this type scheme and drop solved constant constraints before recomputing quantifiers.
    pub(crate) fn map_simplified(&self, f: &mut impl TypeMapper) -> Self {
        let ty = self.ty.map(f);
        let constraints = self
            .constraints
            .map(f)
            .into_iter()
            .filter(|c| !c.is_constant())
            .collect::<Vec<_>>();
        let ty_quantifiers = Self::list_ty_vars(&ty, constraints.iter());
        let eff_quantifiers = Self::list_eff_vars(&ty, constraints.iter());
        Self {
            ty_quantifiers,
            eff_quantifiers,
            ty,
            constraints,
        }
    }

    /// Extra functions parameters that must be passed to resolve polymorphism.
    pub(crate) fn extra_parameters(&self, env: ModuleEnv<'_>) -> ExtraParameters {
        extra_parameters_from_constraints(&self.constraints, env)
    }
}

impl<Ty: TypeLike + Hash> Hash for TypeScheme<Ty> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.ty_quantifiers.hash(state);
        let eff_quantifiers: Vec<_> = self.eff_quantifiers.iter().sorted().collect();
        eff_quantifiers.hash(state);
        self.ty.hash(state);
        self.constraints.hash(state);
    }
}

impl<Ty: TypeLike> TypeLike for TypeScheme<Ty> {
    fn map(&self, f: &mut impl TypeMapper) -> Self {
        let ty = self.ty.map(f);
        let constraints = self.constraints.map(f);
        let ty_quantifiers = Self::list_ty_vars(&ty, constraints.iter());
        let eff_quantifiers = Self::list_eff_vars(&ty, constraints.iter());
        Self {
            ty_quantifiers,
            eff_quantifiers,
            ty,
            constraints,
        }
    }

    fn visit(&self, visitor: &mut impl TypeInnerVisitor) {
        self.ty.visit(visitor);
        self.constraints.visit(visitor);
    }
}

// Build a substitution that maps each type variable to a fresh type variable from 0.
pub(crate) fn normalize_types(tys: &mut [TypeVar]) -> TypeInstSubst {
    let mut ty_subst: FxHashMap<TypeVar, Type> = TypeInstSubst::default();
    tys.iter_mut().enumerate().for_each(|(i, quantifier)| {
        let new_var = TypeVar::new(i as u32);
        ty_subst.insert(*quantifier, Type::variable(new_var));
        *quantifier = new_var;
    });
    ty_subst
}

/// Extra functions parameters that must be passed to resolve polymorphism for a list of constraints.
pub(crate) fn extra_parameters_from_constraints(
    constraints: &[PubTypeConstraint],
    env: ModuleEnv<'_>,
) -> ExtraParameters {
    extra_parameters_from_constraints_with(
        constraints,
        env.expect_std_trait_id(VALUE_TRAIT_NAME),
        &|id| env.trait_def(id),
    )
}

/// As [`extra_parameters_from_constraints`], where no module environment is at hand: with the
/// `Value` trait and the definitions of the traits.
pub(crate) fn extra_parameters_from_constraints_with<'t>(
    constraints: &[PubTypeConstraint],
    value_trait_id: TraitId,
    trait_def: &dyn Fn(TraitId) -> &'t Trait,
) -> ExtraParameters {
    use PubTypeConstraint::*;

    // Build a map from input type variables to their next representation type.
    let mut repr_map_shallow = FxHashMap::default();
    for constraint in constraints {
        if let HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            ..
        } = constraint
        {
            if trait_id.module == STD_MODULE_ID && trait_def(*trait_id).name == REPR_TRAIT_NAME {
                let input_ty = input_tys.first().unwrap();
                let output_ty = output_tys.first().unwrap();
                let in_var = input_ty.data().as_variable().copied();
                let out_var = output_ty.data().as_variable().copied();
                if let Some(in_var) = in_var {
                    if let Some(out_var) = out_var {
                        let prev = repr_map_shallow.insert(in_var, out_var);
                        assert!(prev.is_none());
                    }
                }
            }
        }
    }

    // Resolve for each input type variable their deepest representation type.
    let mut repr_map = FxHashMap::default();
    for (in_var, out_var) in repr_map_shallow.iter() {
        let mut next = *out_var;
        while let Some(next_out_var) = repr_map_shallow.get(&next) {
            next = *next_out_var;
        }
        repr_map.insert(*in_var, next);
    }

    // Process other constraints needing runtime evidence. Variant payload layout obligations are
    // case-qualified uses of ordinary `Value<B>` evidence, not additional runtime parameters.
    let mut requirements = Vec::new();
    for constraint in constraints {
        let requirement = match constraint {
            TupleAtIndexIs { .. } | ProjectionSubscriptIs { .. } | VariantPayloadStorage { .. } => {
                constraint.dictionary_requirement_key(value_trait_id)
            }
            // A variant is read from the stored tag; where a payload is stored, when that is
            // still open, is a requirement of its own.
            TypeHasVariant { .. } => None,
            // This inference-only obligation activates the external `Value` leaves of the payload.
            // Elaboration constructs the closed payload dictionary from those leaves, so the
            // case-qualified constraint itself has no calling-convention slot.
            VariantPayloadLayout { .. } => None,
            HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                ..
            } => {
                let trait_def = trait_def(*trait_id);
                if !trait_def.has_runtime_dictionary()
                    || is_value_trait_for_function_type(*trait_id, trait_def, input_tys, output_tys)
                    || is_function_surface_only_value_trait_application(
                        *trait_id, trait_def, input_tys, output_tys,
                    )
                {
                    // Marker traits and compiler-provided function `Value` applications have no
                    // hidden runtime argument.
                    None
                } else {
                    let requirement = constraint
                        .dictionary_requirement_key(value_trait_id)
                        .expect("a trait obligation always has a dictionary key");
                    // A preceding case-qualified layout obligation may already have interned the
                    // same `Value<B>` parameter.
                    (!requirements.contains(&requirement)).then_some(requirement)
                }
            }
        };
        if let Some(requirement) = requirement {
            requirements.push(requirement);
        }
    }

    ExtraParameters {
        requirements,
        repr_map,
    }
}
