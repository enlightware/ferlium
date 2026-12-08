// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{collections::BTreeMap, fmt};

use enum_as_inner::EnumAsInner;
use itertools::Itertools;
use ustr::Ustr;

use crate::{
    FxHashMap, FxHashSet,
    format::{FormatWith, FormatWithData, write_with_separator_and_format_fn},
    module::{ModuleEnv, TraitId},
    std::{
        STD_MODULE_ID,
        core_traits_names::{REPR_TRAIT_NAME, VALUE_TRAIT_NAME},
    },
    types::{
        effects::{EffType, EffectsInstSubst},
        r#trait::Trait,
        r#type::{
            Type, TypeDisplayEnv, TypeFormatEnv, TypeInstSubst, TypeVar,
            format_effect_binding_value_with_env,
        },
        type_inference::substitution::InstSubst,
        type_like::TypeLike,
        type_scheme::{PubTypeConstraint, TupleConstraint, TypeScheme, VariantConstraint},
    },
};

impl FormatWith<ModuleEnv<'_>> for PubTypeConstraint {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        format_pub_type_constraint(self, f, env)
    }
}

impl FormatWith<TypeDisplayEnv<'_, '_>> for PubTypeConstraint {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &TypeDisplayEnv<'_, '_>) -> fmt::Result {
        format_pub_type_constraint(self, f, env)
    }
}

#[derive(Clone, Copy)]
pub(crate) enum TypeConstraintRenderStyle {
    WhereClause,
    ParentList,
}

#[derive(Clone, Copy)]
pub(crate) enum TypeSchemeConstraintRenderMode {
    Full,
    Light,
}

fn format_pub_type_constraint<Env>(
    constraint: &PubTypeConstraint,
    f: &mut fmt::Formatter,
    env: &Env,
) -> fmt::Result
where
    Type: FormatWith<Env>,
    Env: TypeFormatEnv,
{
    format_pub_type_constraint_with_style(
        constraint,
        f,
        env,
        TypeConstraintRenderStyle::WhereClause,
    )
}

pub(crate) fn format_pub_type_constraint_with_style<Env>(
    constraint: &PubTypeConstraint,
    f: &mut fmt::Formatter,
    env: &Env,
    style: TypeConstraintRenderStyle,
) -> fmt::Result
where
    Type: FormatWith<Env>,
    Env: TypeFormatEnv,
{
    use PubTypeConstraint::*;
    match constraint {
        TupleAtIndexIs {
            tuple_ty,
            index,
            element_ty,
            ..
        } => write!(
            f,
            "{}.{} = {}",
            tuple_ty.format_with(env),
            index,
            element_ty.format_with(env)
        ),
        ProjectionSubscriptIs {
            requirement,
            field,
            subscript_ty,
            ..
        } => {
            if requirement.is_structural_only() {
                write!(
                    f,
                    "{}.{} = {}",
                    subscript_ty.receiver_ty().format_with(env),
                    field,
                    subscript_ty.ret.format_with(env)
                )
            } else {
                write!(
                    f,
                    "{} projection {} uses {}",
                    subscript_ty.receiver_ty().format_with(env),
                    field,
                    Type::subscript_type(subscript_ty.clone()).format_with(env)
                )
            }
        }
        TypeHasVariant {
            variant_ty,
            tag,
            payload_ty,
            ..
        } => {
            if *payload_ty == Type::unit() {
                write!(f, "{} ⊇ {}", variant_ty.format_with(env), tag,)
            } else {
                write!(
                    f,
                    "{} ⊇ {} {}",
                    variant_ty.format_with(env),
                    tag,
                    payload_ty.format_with(env)
                )
            }
        }
        VariantPayloadLayout {
            variant_ty,
            tag,
            payload_ty,
            ..
        } => write!(
            f,
            "{} case {} payload layout Value<{}>",
            variant_ty.format_with(env),
            tag,
            payload_ty.format_with(env)
        ),
        VariantPayloadStorage {
            variant_ty, tag, ..
        } => write!(
            f,
            "{} case {} payload storage",
            variant_ty.format_with(env),
            tag,
        ),
        HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            ..
        } => {
            format_have_trait_with_env(*trait_id, input_tys, output_tys, output_effs, f, env, style)
        }
    }
}

/// Aggregated constraint for display.
#[derive(Clone, EnumAsInner)]
enum AggregatedConstraint {
    Tuple(TupleConstraint),
    Record(RecordConstraint),
    Variant(VariantConstraint),
}

type RecordConstraint = BTreeMap<Ustr, AggregatedRecordField>;

#[derive(Clone)]
struct AggregatedRecordField {
    ty: Type,
    projection: Option<AggregatedProjectionField>,
}

#[derive(Clone, Default)]
struct AggregatedProjectionField {
    ref_effects: Option<EffType>,
    mut_effects: Option<EffType>,
}

fn collect_aggregated_constraint(
    aggregated: &mut BTreeMap<Type, AggregatedConstraint>,
    constraint: &PubTypeConstraint,
) {
    use PubTypeConstraint::*;
    match constraint {
        TupleAtIndexIs {
            tuple_ty,
            index,
            element_ty,
            ..
        } => {
            aggregated
                .entry(*tuple_ty)
                .or_insert_with(|| AggregatedConstraint::Tuple(TupleConstraint::new()))
                .as_tuple_mut()
                .unwrap()
                .insert(*index, *element_ty);
        }
        ProjectionSubscriptIs {
            requirement,
            field,
            subscript_ty,
            ..
        } => {
            let field_entry = aggregated
                .entry(subscript_ty.receiver_ty())
                .or_insert_with(|| AggregatedConstraint::Record(RecordConstraint::new()))
                .as_record_mut()
                .unwrap()
                .entry(*field)
                .or_insert_with(|| AggregatedRecordField {
                    ty: subscript_ty.ret,
                    projection: None,
                });
            if !requirement.is_structural_only() {
                let projection = field_entry
                    .projection
                    .get_or_insert_with(AggregatedProjectionField::default);
                if let Some(member) = &subscript_ty.ref_member {
                    projection.ref_effects = Some(member.effects.clone());
                }
                if let Some(member) = &subscript_ty.mut_member {
                    projection.mut_effects = Some(member.effects.clone());
                }
            }
        }
        TypeHasVariant {
            variant_ty,
            tag,
            payload_ty,
            ..
        } => {
            aggregated
                .entry(*variant_ty)
                .or_insert_with(|| AggregatedConstraint::Variant(VariantConstraint::new()))
                .as_variant_mut()
                .unwrap()
                .insert(*tag, *payload_ty);
        }
        VariantPayloadLayout { .. } | VariantPayloadStorage { .. } | HaveTrait { .. } => {}
    }
}

fn write_constraint_separator(f: &mut fmt::Formatter, first: &mut bool) -> fmt::Result {
    if *first {
        *first = false;
    } else {
        f.write_str(", ")?;
    }
    Ok(())
}

fn write_aggregated_constraint<Env>(
    ty: Type,
    constraint: AggregatedConstraint,
    f: &mut fmt::Formatter,
    env: &Env,
) -> fmt::Result
where
    Type: FormatWith<Env>,
    Env: TypeFormatEnv,
{
    write!(f, "{}: ", ty.format_with(env))?;
    match constraint {
        AggregatedConstraint::Tuple(tuple) => {
            f.write_str("(")?;
            let mut last_index = 0;
            for (index, element_ty) in tuple {
                while last_index < index {
                    write!(f, "_, ")?;
                    last_index += 1;
                }
                write!(f, "{}, ", element_ty.format_with(env))?;
                last_index += 1;
            }
            f.write_str("…)")?;
        }
        AggregatedConstraint::Record(record) => {
            f.write_str("{ ")?;
            for (field, field_constraint) in record {
                write!(f, "{}: {}", field, field_constraint.ty.format_with(env))?;
                if let Some(projection) = field_constraint.projection {
                    if env.is_light_effect_display() {
                        if let Some(effects) = light_projection_effects(projection, env) {
                            write!(f, " ! ")?;
                            format_effect_binding_value_with_env(&effects, f, env)?;
                        }
                    } else {
                        write_projection_member_effects(projection, f, env)?;
                    }
                }
                f.write_str(", ")?;
            }
            f.write_str("… }")?;
        }
        AggregatedConstraint::Variant(variant) => {
            for (tag, payload_ty) in variant {
                if payload_ty == Type::unit() {
                    write!(f, "{tag} | ")?;
                } else if payload_ty.data().is_tuple() {
                    write!(f, "{} {} | ", tag, payload_ty.format_with(env))?;
                } else {
                    write!(f, "{} ({}) | ", tag, payload_ty.format_with(env))?;
                }
            }
            f.write_str("…")?;
        }
    }
    Ok(())
}

fn write_projection_member_effects<Env>(
    projection: AggregatedProjectionField,
    f: &mut fmt::Formatter,
    env: &Env,
) -> fmt::Result
where
    Env: TypeFormatEnv,
{
    let mut parts = Vec::new();
    if let Some(effects) = projection.ref_effects {
        parts.push(("ref", effects));
    }
    if let Some(effects) = projection.mut_effects {
        parts.push(("mut", effects));
    }
    if parts.is_empty() {
        return Ok(());
    }
    f.write_str(" (")?;
    let mut first = true;
    for (role, effects) in parts {
        write_constraint_separator(f, &mut first)?;
        write!(f, "{role}")?;
        let effects = env.displayed_effects(&effects);
        if !effects.is_empty() {
            write!(f, " ! ")?;
            format_effect_binding_value_with_env(&effects, f, env)?;
        }
    }
    f.write_str(")")
}

fn light_projection_effects<Env>(
    projection: AggregatedProjectionField,
    env: &Env,
) -> Option<EffType>
where
    Env: TypeFormatEnv,
{
    let mut effects = EffType::empty();
    if let Some(ref_effects) = projection.ref_effects {
        effects.extend(&env.displayed_effects(&ref_effects));
    }
    if let Some(mut_effects) = projection.mut_effects {
        effects.extend(&env.displayed_effects(&mut_effects));
    }
    (!effects.is_empty()).then_some(effects)
}

#[derive(Default)]
struct DisplayConstraints<'a> {
    simple_trait_constraints: FxHashMap<Type, Vec<TraitId>>,
    other_trait_constraints: Vec<NonUnaryTraitConstraint<'a>>,
    structural_constraints: BTreeMap<Type, AggregatedConstraint>,
    other_constraints: Vec<&'a PubTypeConstraint>,
}

#[derive(Clone, Copy)]
struct NonUnaryTraitConstraint<'a> {
    trait_id: TraitId,
    input_tys: &'a [Type],
    output_tys: &'a [Type],
    output_effs: &'a [EffType],
}

#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
struct ConstraintSortKey {
    category: u8,
    primary_rank: u32,
    primary_ty: String,
    secondary: String,
}

enum ConstraintDisplayItem<'a> {
    UnaryTraitGroup {
        input_ty: Type,
        trait_ids: Vec<TraitId>,
    },
    NonUnaryTraitConstraint(NonUnaryTraitConstraint<'a>),
    StructuralConstraint {
        ty: Type,
        constraint: AggregatedConstraint,
    },
    OtherConstraint(&'a PubTypeConstraint),
}

impl<'a> DisplayConstraints<'a> {
    fn new(constraints: impl IntoIterator<Item = &'a PubTypeConstraint>) -> Self {
        let mut display_constraints = Self::default();
        for constraint in constraints {
            display_constraints.push(constraint);
        }
        display_constraints
    }

    fn push(&mut self, constraint: &'a PubTypeConstraint) {
        match constraint {
            PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } if input_tys.len() == 1 && output_tys.is_empty() && output_effs.is_empty() => {
                self.simple_trait_constraints
                    .entry(input_tys[0])
                    .or_default()
                    .push(*trait_id);
            }
            PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } => {
                self.other_trait_constraints.push(NonUnaryTraitConstraint {
                    trait_id: *trait_id,
                    input_tys,
                    output_tys,
                    output_effs,
                });
            }
            PubTypeConstraint::TupleAtIndexIs { .. }
            | PubTypeConstraint::TypeHasVariant { .. }
            | PubTypeConstraint::ProjectionSubscriptIs { .. } => {
                collect_aggregated_constraint(&mut self.structural_constraints, constraint);
            }
            PubTypeConstraint::VariantPayloadLayout { .. }
            | PubTypeConstraint::VariantPayloadStorage { .. } => {
                unreachable!("the evidence of variant payloads is not shown")
            }
        }
    }

    fn is_empty(&self) -> bool {
        self.simple_trait_constraints.is_empty()
            && self.other_trait_constraints.is_empty()
            && self.structural_constraints.is_empty()
            && self.other_constraints.is_empty()
    }

    fn format<Env>(&self, f: &mut fmt::Formatter, env: &Env) -> fmt::Result
    where
        Type: FormatWith<Env>,
        Env: TypeFormatEnv,
    {
        let mut items = self
            .simple_trait_constraints
            .iter()
            .map(|(ty, trait_ids)| {
                let mut trait_ids = trait_ids.clone();
                trait_ids.sort_by_key(|trait_id| env.module_env().trait_name(*trait_id));
                trait_ids.dedup_by_key(|trait_id| env.module_env().trait_name(*trait_id));
                ConstraintDisplayItem::UnaryTraitGroup {
                    input_ty: *ty,
                    trait_ids,
                }
            })
            .collect::<Vec<_>>();
        items.extend(
            self.other_trait_constraints
                .iter()
                .copied()
                .map(ConstraintDisplayItem::NonUnaryTraitConstraint),
        );
        items.extend(self.structural_constraints.iter().map(|(ty, constraint)| {
            ConstraintDisplayItem::StructuralConstraint {
                ty: *ty,
                constraint: constraint.clone(),
            }
        }));
        items.extend(
            self.other_constraints
                .iter()
                .copied()
                .map(ConstraintDisplayItem::OtherConstraint),
        );
        items.sort_by_key(|item| item.sort_key(env));

        let mut first = true;
        for item in items {
            write_constraint_separator(f, &mut first)?;
            item.format(f, env)?;
        }

        Ok(())
    }
}

impl ConstraintDisplayItem<'_> {
    fn sort_key<Env>(&self, env: &Env) -> ConstraintSortKey
    where
        Type: FormatWith<Env>,
        Env: TypeFormatEnv,
    {
        match self {
            Self::UnaryTraitGroup {
                input_ty,
                trait_ids,
            } => constraint_sort_key(
                0,
                Some(*input_ty),
                trait_ids
                    .iter()
                    .map(|trait_id| env.module_env().trait_name(*trait_id).as_str())
                    .join(" + "),
                env,
            ),
            Self::NonUnaryTraitConstraint(constraint) => {
                let category = if is_repr_trait(env.module_env(), constraint.trait_id) {
                    1
                } else {
                    0
                };
                constraint_sort_key(
                    category,
                    constraint.input_tys.first().copied(),
                    env.module_env().trait_name(constraint.trait_id).to_string(),
                    env,
                )
            }
            Self::StructuralConstraint { ty, constraint } => constraint_sort_key(
                2,
                Some(*ty),
                aggregated_constraint_sort_name(constraint),
                env,
            ),
            Self::OtherConstraint(constraint) => {
                let primary_ty = match constraint {
                    PubTypeConstraint::ProjectionSubscriptIs { subscript_ty, .. } => {
                        Some(subscript_ty.receiver_ty())
                    }
                    _ => None,
                };
                constraint_sort_key(3, primary_ty, "projection".to_string(), env)
            }
        }
    }

    fn format<Env>(&self, f: &mut fmt::Formatter, env: &Env) -> fmt::Result
    where
        Type: FormatWith<Env>,
        Env: TypeFormatEnv,
    {
        match self {
            Self::UnaryTraitGroup {
                input_ty,
                trait_ids,
            } => {
                write!(f, "{}: ", input_ty.format_with(env))?;
                write_with_separator_and_format_fn(
                    trait_ids,
                    " + ",
                    |trait_id, f| write!(f, "{}", env.module_env().trait_name(*trait_id)),
                    f,
                )
            }
            Self::NonUnaryTraitConstraint(constraint) => format_have_trait_with_env(
                constraint.trait_id,
                constraint.input_tys,
                constraint.output_tys,
                constraint.output_effs,
                f,
                env,
                TypeConstraintRenderStyle::WhereClause,
            ),
            Self::StructuralConstraint { ty, constraint } => {
                write_aggregated_constraint(*ty, constraint.clone(), f, env)
            }
            Self::OtherConstraint(constraint) => format_pub_type_constraint_with_style(
                constraint,
                f,
                env,
                TypeConstraintRenderStyle::WhereClause,
            ),
        }
    }
}

/// The constraints that `mode` shows. Neither mode shows the evidence of variant payloads; the
/// light one also hides `Value` and the constraints that a shown one implies as a parent.
pub(crate) fn shown_constraints<'a>(
    constraints: &'a [PubTypeConstraint],
    env: &ModuleEnv<'_>,
    mode: TypeSchemeConstraintRenderMode,
) -> Vec<&'a PubTypeConstraint> {
    match mode {
        TypeSchemeConstraintRenderMode::Full => shown_in_full(constraints).collect(),
        TypeSchemeConstraintRenderMode::Light => {
            let parent_constraints = transitive_parent_constraints(constraints, env);
            shown_in_full(constraints)
                .filter(|constraint| {
                    !is_hidden_light_constraint(constraint, env)
                        && !parent_constraints.contains(*constraint)
                })
                .collect()
        }
    }
}

/// The constraints that the full mode shows: all but the evidence of variant payloads.
fn shown_in_full(constraints: &[PubTypeConstraint]) -> impl Iterator<Item = &PubTypeConstraint> {
    constraints.iter().filter(|constraint| {
        !matches!(
            constraint,
            PubTypeConstraint::VariantPayloadLayout { .. }
                | PubTypeConstraint::VariantPayloadStorage { .. }
        )
    })
}

fn is_hidden_light_constraint(constraint: &PubTypeConstraint, env: &ModuleEnv<'_>) -> bool {
    match constraint {
        PubTypeConstraint::VariantPayloadLayout { .. }
        | PubTypeConstraint::VariantPayloadStorage { .. } => true,
        PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            ..
        } => {
            trait_id.module == STD_MODULE_ID
                && env.trait_def(*trait_id).name == VALUE_TRAIT_NAME
                && input_tys.len() == 1
                && output_tys.is_empty()
        }
        _ => false,
    }
}

fn is_repr_trait(env: &ModuleEnv<'_>, trait_id: TraitId) -> bool {
    trait_id.module == STD_MODULE_ID && env.trait_def(trait_id).name == REPR_TRAIT_NAME
}

fn transitive_parent_constraints(
    constraints: &[PubTypeConstraint],
    env: &ModuleEnv<'_>,
) -> FxHashSet<PubTypeConstraint> {
    let mut parent_constraints = FxHashSet::default();
    for constraint in constraints {
        collect_transitive_parent_constraints(constraint, env, &mut parent_constraints);
    }
    parent_constraints
}

fn collect_transitive_parent_constraints(
    constraint: &PubTypeConstraint,
    env: &ModuleEnv<'_>,
    parent_constraints: &mut FxHashSet<PubTypeConstraint>,
) {
    let PubTypeConstraint::HaveTrait {
        trait_id,
        input_tys,
        output_tys,
        ..
    } = constraint
    else {
        return;
    };
    let trait_def = env.trait_def(*trait_id);
    let subst = trait_constraint_subst(trait_def, input_tys, output_tys);
    for parent_constraint in &trait_def.parent_constraints {
        let parent_constraint = parent_constraint.instantiate_simple(&subst);
        if parent_constraints.insert(parent_constraint.clone()) {
            collect_transitive_parent_constraints(&parent_constraint, env, parent_constraints);
        }
    }
}

/// Whether `constraints` holds a requirement shown in `mode` that `written` neither states nor
/// implies. A trait requirement implies the requirements that its trait asks of its parameters,
/// transitively, as `T: Real` implies `T: Num`.
pub(crate) fn tells_more_than(
    constraints: &[PubTypeConstraint],
    written: &[PubTypeConstraint],
    env: &ModuleEnv<'_>,
    mode: TypeSchemeConstraintRenderMode,
) -> bool {
    let mut implied = written.iter().cloned().collect::<FxHashSet<_>>();
    for requirement in written {
        collect_implied_requirements(requirement, env, &mut implied);
    }
    shown_constraints(constraints, env, mode)
        .into_iter()
        .any(|constraint| !implied.contains(constraint))
}

/// Adds to `implied` the requirements that `requirement` implies, transitively.
fn collect_implied_requirements(
    requirement: &PubTypeConstraint,
    env: &ModuleEnv<'_>,
    implied: &mut FxHashSet<PubTypeConstraint>,
) {
    let PubTypeConstraint::HaveTrait {
        trait_id,
        input_tys,
        output_tys,
        output_effs,
        ..
    } = requirement
    else {
        return;
    };
    let trait_def = env.trait_def(*trait_id);
    let subst = trait_def.param_subst_for(input_tys, output_tys, output_effs);
    let type_count = trait_def.input_type_count() + trait_def.output_type_count();
    let effect_count = trait_def.output_effect_count();
    for asked in trait_def
        .parent_constraints
        .iter()
        .chain(&trait_def.constraints)
    {
        // One on a type that the parameters do not give is not one of the application.
        let on_parameters = asked
            .inner_ty_vars()
            .iter()
            .all(|var| var.name() < type_count)
            && asked
                .inner_effect_vars()
                .iter()
                .all(|var| var.name() < effect_count);
        if !on_parameters {
            continue;
        }
        let asked = asked.instantiate_simple(&subst);
        if implied.insert(asked.clone()) {
            collect_implied_requirements(&asked, env, implied);
        }
    }
}

fn trait_constraint_subst(trait_def: &Trait, input_tys: &[Type], output_tys: &[Type]) -> InstSubst {
    let mut ty_subst = TypeInstSubst::default();
    for (index, ty) in input_tys.iter().enumerate() {
        ty_subst.insert(TypeVar::new(index as u32), *ty);
    }
    let input_ty_count = trait_def.input_type_count();
    for (index, ty) in output_tys.iter().enumerate() {
        ty_subst.insert(TypeVar::new(input_ty_count + index as u32), *ty);
    }
    (ty_subst, EffectsInstSubst::default())
}

fn constraint_sort_key<Env>(
    category: u8,
    primary_ty: Option<Type>,
    secondary: String,
    env: &Env,
) -> ConstraintSortKey
where
    Type: FormatWith<Env>,
{
    let (primary_rank, primary_ty) = match primary_ty {
        Some(ty) => match ty.data().as_variable().copied() {
            Some(var) => (var.name(), ty.format_with(env).to_string()),
            None => (u32::MAX, ty.format_with(env).to_string()),
        },
        None => (u32::MAX, String::new()),
    };
    ConstraintSortKey {
        category,
        primary_rank,
        primary_ty,
        secondary,
    }
}

fn aggregated_constraint_sort_name(constraint: &AggregatedConstraint) -> String {
    match constraint {
        AggregatedConstraint::Tuple(_) => "tuple".to_string(),
        AggregatedConstraint::Record(_) => "record".to_string(),
        AggregatedConstraint::Variant(_) => "variant".to_string(),
    }
}

impl<Ty: TypeLike> TypeScheme<Ty> {
    pub(crate) fn format_constraints_with_type_env(
        &self,
        f: &mut fmt::Formatter,
        env: &TypeDisplayEnv<'_, '_>,
    ) -> fmt::Result {
        self.format_constraints_with_mode(f, env, TypeSchemeConstraintRenderMode::Full)
    }

    pub(crate) fn format_constraints_with_mode(
        &self,
        f: &mut fmt::Formatter,
        env: &TypeDisplayEnv<'_, '_>,
        mode: TypeSchemeConstraintRenderMode,
    ) -> fmt::Result {
        let constraints = match mode {
            TypeSchemeConstraintRenderMode::Full => {
                DisplayConstraints::new(shown_in_full(&self.constraints))
            }
            TypeSchemeConstraintRenderMode::Light => {
                DisplayConstraints::new(shown_constraints(&self.constraints, env.module_env, mode))
            }
        };
        if constraints.is_empty() {
            return Ok(());
        }
        write!(f, "where ")?;
        constraints.format(f, env)
    }

    pub(crate) fn display_constraints_with_type_env<'a, 'm>(
        &'a self,
        env: &'a TypeDisplayEnv<'a, 'm>,
    ) -> DisplayConstraintsWithTypeEnv<'a, 'm, Ty> {
        self.display_constraints_with_mode(env, TypeSchemeConstraintRenderMode::Full)
    }

    pub(crate) fn display_constraints_with_mode<'a, 'm>(
        &'a self,
        env: &'a TypeDisplayEnv<'a, 'm>,
        mode: TypeSchemeConstraintRenderMode,
    ) -> DisplayConstraintsWithTypeEnv<'a, 'm, Ty> {
        DisplayConstraintsWithTypeEnv {
            value: self,
            env,
            mode,
        }
    }
}

impl<'a, Ty> TypeScheme<Ty>
where
    Ty: TypeLike + FormatWith<ModuleEnv<'a>>,
    Ty: for<'b, 'm> FormatWith<TypeDisplayEnv<'b, 'm>>,
{
    pub(crate) fn format_with_module_env(
        &self,
        f: &mut fmt::Formatter,
        env: &ModuleEnv<'a>,
    ) -> fmt::Result {
        let has_constraints = !self.constraints.is_empty();
        let ty_var_names = self.display_ty_var_names();
        let type_env = self.type_display_env(env, &ty_var_names);
        write!(f, "{}", self.ty.format_with(&type_env))?;
        if has_constraints {
            write!(f, " ")?;
            write!(f, "where ")?;
            format_constraints_consolidated_with_env(&self.constraints, f, &type_env)?;
        }
        Ok(())
    }

    pub fn display<'m>(&'m self, env: &'m ModuleEnv<'m>) -> DisplayTypeScheme<'m, Self> {
        DisplayTypeScheme(FormatWithData {
            value: self,
            data: env,
        })
    }
}

pub fn format_have_trait(
    trait_id: TraitId,
    input_tys: &[Type],
    output_tys: &[Type],
    output_effs: &[EffType],
    f: &mut fmt::Formatter,
    env: &ModuleEnv<'_>,
) -> fmt::Result {
    format_have_trait_with_env(
        trait_id,
        input_tys,
        output_tys,
        output_effs,
        f,
        env,
        TypeConstraintRenderStyle::WhereClause,
    )
}

#[allow(clippy::too_many_arguments)]
fn format_have_trait_with_env<Env>(
    trait_id: TraitId,
    input_tys: &[Type],
    output_tys: &[Type],
    output_effs: &[EffType],
    f: &mut fmt::Formatter,
    env: &Env,
    style: TypeConstraintRenderStyle,
) -> fmt::Result
where
    Type: FormatWith<Env>,
    Env: TypeFormatEnv,
{
    let trait_def = env.module_env().trait_def(trait_id);
    if is_repr_trait(env.module_env(), trait_id) && input_tys.len() == 1 && output_tys.len() == 1 {
        return write!(
            f,
            "{} ⇝ {}",
            input_tys[0].format_with(env),
            output_tys[0].format_with(env)
        );
    }
    let trait_name = trait_def.name;
    let use_unary_where_clause =
        input_tys.len() == 1 && matches!(style, TypeConstraintRenderStyle::WhereClause);
    let displayed_output_effs = output_effs
        .iter()
        .enumerate()
        .filter_map(|(index, eff)| {
            let displayed = env.displayed_effects(eff);
            (!env.is_light_effect_display() || displayed.any()).then_some((index, displayed))
        })
        .collect::<Vec<_>>();
    let display_output_effs = !displayed_output_effs.is_empty();
    if use_unary_where_clause {
        write!(f, "{}: {}", input_tys[0].format_with(env), trait_name)?;
        if output_tys.is_empty() && !display_output_effs {
            return Ok(());
        }
        write!(f, " <")?;
    } else {
        write!(f, "{trait_name} <")?;
        write_with_separator_and_format_fn(
            input_tys.iter().enumerate(),
            ", ",
            |(index, ty), f| {
                write!(
                    f,
                    "{} = {}",
                    trait_def.input_type_names[index],
                    ty.format_with(env)
                )
            },
            f,
        )?;
    }
    if !output_tys.is_empty() {
        if !use_unary_where_clause {
            write!(f, " ↦ ")?;
        }
        write_with_separator_and_format_fn(
            output_tys.iter().enumerate(),
            ", ",
            |(index, ty), f| {
                write!(
                    f,
                    "{} = {}",
                    trait_def.output_type_names[index],
                    ty.format_with(env)
                )
            },
            f,
        )?;
    }
    if display_output_effs {
        write!(f, " ! ")?;
        write_with_separator_and_format_fn(
            displayed_output_effs.iter(),
            ", ",
            |(index, eff), f| {
                write!(f, "{} = ", trait_def.output_effect_names[*index])?;
                format_effect_binding_value_with_env(eff, f, env)
            },
            f,
        )?;
    }
    write!(f, ">")
}

pub(crate) fn format_constraints_consolidated(
    constraints: &[PubTypeConstraint],
    f: &mut fmt::Formatter,
    env: &ModuleEnv<'_>,
) -> fmt::Result {
    format_constraints_consolidated_with_env(constraints, f, env)
}

fn format_constraints_consolidated_with_env<Env>(
    constraints: &[PubTypeConstraint],
    f: &mut fmt::Formatter,
    env: &Env,
) -> fmt::Result
where
    Type: FormatWith<Env>,
    Env: TypeFormatEnv,
{
    DisplayConstraints::new(shown_in_full(constraints)).format(f, env)
}

pub(crate) struct DisplayConstraintsWithTypeEnv<'a, 'm, T: TypeLike> {
    value: &'a TypeScheme<T>,
    env: &'a TypeDisplayEnv<'a, 'm>,
    mode: TypeSchemeConstraintRenderMode,
}

impl<Ty: TypeLike> fmt::Display for DisplayConstraintsWithTypeEnv<'_, '_, Ty> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value
            .format_constraints_with_mode(f, self.env, self.mode)
    }
}

pub struct DisplayTypeScheme<'a, T>(FormatWithData<'a, T, ModuleEnv<'a>>);

impl<'a, Ty> fmt::Display for DisplayTypeScheme<'a, TypeScheme<Ty>>
where
    Ty: TypeLike + FormatWith<ModuleEnv<'a>>,
    Ty: for<'b, 'm> FormatWith<TypeDisplayEnv<'b, 'm>>,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.value.format_with_module_env(f, self.0.data)
    }
}
