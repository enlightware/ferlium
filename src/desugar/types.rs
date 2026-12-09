// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use itertools::Itertools;

use super::*;
use crate::ast::DMutType;
use crate::compiler::error::{
    AttributeTarget, CompilationErrorImpl, InvalidAttributeKind, InvalidRecursiveTypeKind,
    UnsafeFeature,
};
use crate::module::WrittenType;
use crate::std::{array::array_type_def, value::NO_DERIVE_VALUE_ATTRIBUTE};
use crate::types::never::reject_reserved_name;
use crate::types::r#type::{
    BareNativeTypeB, NamedType, PRIVATE_REPR_ATTRIBUTE, SubscriptArgType, SubscriptMemberType,
    SubscriptResultConvention, SubscriptType, TypeAliasEntry, TypeDef as HirTypeDef, TypeKind,
    store_types,
};
use crate::types::type_substitution::{instantiate_type, instantiate_type_in_graph};

/// Placeholder metadata for an alias root while a recursive type SCC is lowered.
#[derive(Clone)]
pub(crate) struct RecursiveAliasRef {
    pub name: Ustr,
    pub index: u32,
    pub param_names: Vec<Ustr>,
    pub ty_var_count: u32,
    pub span: Location,
}

/// Builds structural recursive alias types from local placeholders and final root shapes.
pub(crate) struct RecursiveTypeBuilder<'a, 'm> {
    env: &'a ModuleEnv<'m>,
    generic_ty_params: GenericTyParams,
    modules_used: &'a mut FxHashSet<ModuleId>,
    aliases: &'a FxHashMap<Ustr, RecursiveAliasRef>,
    type_defs: &'a FxHashMap<Ustr, TypeDefId>,
    root_count: usize,
    kinds: Vec<TypeKind>,
}

impl<'a, 'm> RecursiveTypeBuilder<'a, 'm> {
    pub(crate) fn new(
        root_count: usize,
        env: &'a ModuleEnv<'m>,
        modules_used: &'a mut FxHashSet<ModuleId>,
        aliases: &'a FxHashMap<Ustr, RecursiveAliasRef>,
        type_defs: &'a FxHashMap<Ustr, TypeDefId>,
    ) -> Self {
        Self {
            env,
            generic_ty_params: GenericTyParams::default(),
            modules_used,
            aliases,
            type_defs,
            root_count,
            kinds: vec![TypeKind::Never; root_count],
        }
    }

    pub(crate) fn set_generic_ty_params(&mut self, generic_ty_params: GenericTyParams) {
        self.generic_ty_params = generic_ty_params;
    }

    pub(crate) fn desugar_root(
        &mut self,
        root_index: u32,
        ty: &ast::PType,
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        self.desugar_type(ty, span, false, Some(root_index))
    }

    /// `roots` lists each desugared root in its reserved local-index order.
    pub(crate) fn finish(mut self, roots: &[Type]) -> Vec<Type> {
        debug_assert_eq!(
            roots.len(),
            self.root_count,
            "recursive alias root count mismatch"
        );
        // A root that is an alias application can point to a different local node
        // (or directly to another root). Redirect its references before interning.
        // Validation has already ruled out cycles consisting only of aliases.
        let resolve_root = |mut ty: Type| {
            let mut steps = 0;
            while ty.is_local() {
                let Some(&target) = roots.get(ty.index() as usize) else {
                    break;
                };
                if target == ty {
                    break;
                }
                assert!(
                    steps < roots.len(),
                    "cycle in recursive alias root forwarding"
                );
                steps += 1;
                ty = target;
            }
            ty
        };
        for kind in &mut self.kinds {
            kind.for_each_inner_type_mut(|ty| *ty = resolve_root(*ty));
        }
        // Forwarded root slots can still contain unused Never placeholders.
        // Interning these harmless constants keeps every original local index
        // valid without another compaction/remapping pass.
        let stored = store_types(&self.kinds);
        roots
            .iter()
            .copied()
            .map(resolve_root)
            .map(|ty| {
                ty.world()
                    .map_or_else(|| stored[ty.index() as usize], |_| ty)
            })
            .collect()
    }

    fn store_kind(&mut self, kind: TypeKind, slot: Option<u32>) -> Type {
        let index = if let Some(index) = slot {
            self.kinds[index as usize] = kind;
            index
        } else {
            let index = self.kinds.len() as u32;
            self.kinds.push(kind);
            index
        };
        Type::new_local(index)
    }

    fn resolve_local_alias_without_args(
        &self,
        alias: &RecursiveAliasRef,
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        expect_type_argument_count(alias.param_names.len(), alias.span, 0, span)?;
        Ok(Type::new_local(alias.index))
    }

    fn resolve_local_alias_with_args(
        &mut self,
        alias: &RecursiveAliasRef,
        args: &[ast::TypeSpan<Parsed>],
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        expect_type_argument_count(alias.param_names.len(), alias.span, args.len(), span)?;
        let desugared_args = args
            .iter()
            .map(|(arg, arg_span)| self.desugar_type(arg, *arg_span, false, None))
            .collect::<Result<Vec<_>, _>>()?;
        let is_identity = desugared_args
            .iter()
            .copied()
            .eq((0..alias.ty_var_count).map(|index| Type::variable(TypeVar::new(index))));
        if is_identity {
            Ok(Type::new_local(alias.index))
        } else {
            Err(internal_compilation_error!(InvalidRecursiveType {
                kind: InvalidRecursiveTypeKind::NonRegularGenericShape { name: alias.name },
                span,
            }))
        }
    }

    fn desugar_path_without_args(
        &mut self,
        path: &ast::Path,
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        if let [(name, _)] = &path.segments[..] {
            if let Some(ty_var) = self.generic_ty_params.get(name) {
                return Ok(Type::variable(*ty_var));
            }
            if let Some(alias) = self.aliases.get(name) {
                return self.resolve_local_alias_without_args(alias, span);
            }
            if let Some(type_def) = self.type_defs.get(name) {
                expect_type_argument_count(
                    self.env.type_def_param_names(*type_def).len(),
                    self.env.type_def_span(*type_def),
                    0,
                    span,
                )?;
                expect_effect_argument_count(
                    path,
                    self.env.type_def_effect_param_count(*type_def),
                    self.env.type_def_span(*type_def),
                    0,
                    span,
                )?;
                return Ok(Type::named(*type_def, Vec::new()));
            }
        }
        if let Some(resolved) = resolve_type_path(path, self.env, self.modules_used)? {
            desugar_resolved_type_without_args(resolved, path, span, self.env)
        } else if let [(name, name_span)] = &path.segments[..] {
            reject_reserved_name(*name, *name_span)?;
            Ok(self.store_kind(TypeKind::Variant(vec![(*name, Type::unit())]), None))
        } else {
            Err(internal_compilation_error!(TypeNotFound(span)))
        }
    }

    fn desugar_path_with_args(
        &mut self,
        path: &ast::Path,
        args: &[ast::TypeSpan<Parsed>],
        effect_args: Vec<EffType>,
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        if let [(name, name_span)] = &path.segments[..] {
            if let Some(&ty_var) = self.generic_ty_params.get(name) {
                // A type parameter takes no arguments, of either kind.
                expect_type_argument_count(0, *name_span, args.len(), span)?;
                expect_effect_argument_count(path, 0, *name_span, effect_args.len(), span)?;
                return Ok(Type::variable(ty_var));
            }
            if let Some(alias) = self.aliases.get(name).cloned() {
                expect_effect_argument_count(path, 0, span, effect_args.len(), span)?;
                return self.resolve_local_alias_with_args(&alias, args, span);
            }
            if let Some(type_def) = self.type_defs.get(name) {
                expect_type_argument_count(
                    self.env.type_def_param_names(*type_def).len(),
                    self.env.type_def_span(*type_def),
                    args.len(),
                    span,
                )?;
                expect_effect_argument_count(
                    path,
                    self.env.type_def_effect_param_count(*type_def),
                    self.env.type_def_span(*type_def),
                    effect_args.len(),
                    span,
                )?;
                let desugared_args = args
                    .iter()
                    .map(|(arg, arg_span)| self.desugar_type(arg, *arg_span, false, None))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(self.store_kind(
                    TypeKind::Named(NamedType {
                        def: *type_def,
                        params: desugared_args,
                        effect_params: effect_args,
                    }),
                    None,
                ));
            }
        }
        if let Some(resolved) = resolve_type_path(path, self.env, self.modules_used)? {
            let desugared_args = args
                .iter()
                .map(|(arg, arg_span)| self.desugar_type(arg, *arg_span, false, None))
                .collect::<Result<Vec<_>, _>>()?;
            desugar_resolved_type_with_args(
                resolved,
                path,
                desugared_args,
                effect_args,
                span,
                self.env,
                Some(&mut self.kinds),
            )
        } else {
            Err(internal_compilation_error!(TypeNotFound(span)))
        }
    }

    fn desugar_fn_type(
        &mut self,
        fn_type: &ast::PFnType,
    ) -> Result<FnType, InternalCompilationError> {
        let (args, ret) = self.desugar_signature(&fn_type.args, &fn_type.ret, desugar_fn_arg)?;
        let effects = desugar_fn_effects(&fn_type.effects, None)?;
        Ok(FnType::new(args, ret, effects))
    }

    fn desugar_subscript_type(
        &mut self,
        subscript_type: &ast::PSubscriptType,
    ) -> Result<SubscriptType, InternalCompilationError> {
        let (args, ret) = self.desugar_signature(
            &subscript_type.args,
            &subscript_type.ret,
            desugar_subscript_arg,
        )?;
        let mut holes = Holes::new(&self.generic_ty_params);
        desugar_subscript_members(subscript_type, args, ret, None, &mut holes)
    }

    /// Desugar the argument and return types of a function or subscript type, each argument
    /// with `arg`.
    fn desugar_signature<A>(
        &mut self,
        args: &[ast::PFnArgType],
        ret: &ast::TypeSpan<Parsed>,
        arg: impl Fn(Type, Option<ast::PMutType>) -> A,
    ) -> Result<(Vec<A>, Type), InternalCompilationError> {
        let args = args
            .iter()
            .map(|written| {
                let ty = self.desugar_type(&written.ty.0, written.ty.1, false, None)?;
                Ok(arg(ty, written.mut_ty))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let ret = self.desugar_type(&ret.0, ret.1, false, None)?;
        Ok((args, ret))
    }

    fn variant_name_conflicts_with_type(
        &self,
        name: Ustr,
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        if self.generic_ty_params.contains_key(&name)
            || self.aliases.contains_key(&name)
            || self.type_defs.contains_key(&name)
        {
            return Ok(true);
        }

        variant_name_resolves_as_type(name, span, self.env, self.modules_used)
    }

    fn desugar_type(
        &mut self,
        ty: &ast::PType,
        span: Location,
        in_ty_def: bool,
        slot: Option<u32>,
    ) -> Result<Type, InternalCompilationError> {
        use ast::PType::*;
        Ok(match ty {
            Never => Type::never(),
            Unit => Type::unit(),
            Resolved(ty) => *ty,
            // `_` is an inference placeholder distinct from every named generic
            // parameter, so give it a source variable above all in-scope generics.
            Infer => Type::variable_id(next_free_generic_ty_var(&self.generic_ty_params)),
            Path(path) => self.desugar_path_without_args(path, span)?,
            AppliedPath {
                path,
                args,
                effect_args,
            } => {
                // An alias has no effect parameters, so its effect arguments are concrete effects,
                // as in its function types.
                let effect_args = desugar_effect_arguments(effect_args, None)?;
                self.desugar_path_with_args(path, args, effect_args, span)
                    .map_err(|error| with_function_type_hint(error, args, span))?
            }
            Variant(types) => {
                let mut seen = FxHashMap::default();
                let variants = types
                    .iter()
                    .map(|((name, name_span), (ty, ty_span))| {
                        if let Some(prev_span) = seen.get(&name) {
                            Err(internal_compilation_error!(DuplicatedVariant {
                                first_occurrence: *prev_span,
                                second_occurrence: *name_span,
                                ctx_span: span,
                                ctx: if in_ty_def {
                                    DuplicatedVariantContext::Enum
                                } else {
                                    DuplicatedVariantContext::Variant
                                },
                            }))
                        } else {
                            reject_reserved_name(*name, *name_span)?;
                            if self.variant_name_conflicts_with_type(*name, *name_span)? {
                                return Err(internal_compilation_error!(
                                    VariantNameConflictsWithType {
                                        name: *name,
                                        span: *name_span,
                                    }
                                ));
                            }
                            seen.insert(name, *name_span);
                            Ok((*name, self.desugar_type(ty, *ty_span, false, None)?))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.store_kind(TypeKind::Variant(variants), slot)
            }
            Tuple(elements) => {
                let elements = elements
                    .iter()
                    .map(|(ty, ty_span)| self.desugar_type(ty, *ty_span, false, None))
                    .collect::<Result<Vec<_>, _>>()?;
                self.store_kind(TypeKind::Tuple(elements), slot)
            }
            Record(fields) => {
                let mut seen = FxHashMap::default();
                let fields = fields
                    .iter()
                    .map(|((name, name_span), (ty, ty_span))| {
                        if let Some(prev_span) = seen.get(&name) {
                            Err(internal_compilation_error!(DuplicatedField {
                                first_occurrence: *prev_span,
                                second_occurrence: *name_span,
                                constructor_span: span,
                                ctx: if in_ty_def {
                                    DuplicatedFieldContext::Struct
                                } else {
                                    DuplicatedFieldContext::Record
                                },
                            }))
                        } else {
                            seen.insert(name, *name_span);
                            Ok((*name, self.desugar_type(ty, *ty_span, false, None)?))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                self.store_kind(TypeKind::Record(fields), slot)
            }
            Array(array) => {
                let element = self.desugar_type(&array.0, array.1, false, None)?;
                desugar_array_syntax_type(
                    element,
                    self.env.current.module_id(),
                    self.modules_used,
                    Some(&mut self.kinds),
                )
            }
            Function(fn_type) => {
                let fn_type = self.desugar_fn_type(fn_type)?;
                self.store_kind(TypeKind::Function(b(fn_type)), slot)
            }
            Subscript(subscript_type) => {
                let subscript_type = self.desugar_subscript_type(subscript_type)?;
                self.store_kind(TypeKind::Subscript(b(subscript_type)), slot)
            }
        })
    }
}

fn desugar_type_constraint(
    constraint: &ast::PTypeConstraint,
    holes_allowed: bool,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: Option<&GenericEffParams>,
    next_effect_var: &mut u32,
    env: &ModuleEnv<'_>,
    modules_used: &mut FxHashSet<ModuleId>,
) -> Result<PubTypeConstraint, InternalCompilationError> {
    let trait_span = constraint.trait_name.span().unwrap_or(constraint.span);
    let Some((module_id, trait_id)) = env.trait_id_with_module(&constraint.trait_name)? else {
        return Err(internal_compilation_error!(TraitNotFound(trait_span)));
    };
    record_module_use(module_id, modules_used);
    let trait_def = env.trait_def(trait_id);
    // The types of a requirement are instantiated together.
    let mut holes = Holes::new(generic_ty_params);

    let has_named_inputs = constraint
        .input_types
        .iter()
        .any(|input| input.name.is_some());
    let has_positional_inputs = constraint
        .input_types
        .iter()
        .any(|input| input.name.is_none());
    let input_tys = if has_positional_inputs && !has_named_inputs {
        if trait_def.input_type_count() as usize != constraint.input_types.len() {
            let expected_count = trait_def.input_type_count() as usize;
            let kind = if constraint.input_types.len() == 1 {
                InvalidTraitConstraintKind::ExpectedNamedInputs { expected_count }
            } else {
                InvalidTraitConstraintKind::WrongNumberOfInputBindings {
                    expected_count,
                    got_count: constraint.input_types.len(),
                }
            };
            return Err(internal_compilation_error!(InvalidTraitConstraint {
                trait_name: constraint.trait_name.to_string(),
                kind,
                span: constraint.span,
            }));
        }
        constraint
            .input_types
            .iter()
            .map(|input| {
                input.ty.0.desugar_in(
                    input.ty.1,
                    false,
                    env,
                    generic_ty_params,
                    generic_eff_params,
                    &mut holes,
                    modules_used,
                )
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let named_inputs = constraint
            .input_types
            .iter()
            .map(|input| {
                let Some(name) = input.name else {
                    let expected_count = trait_def.input_type_count() as usize;
                    return Err(internal_compilation_error!(InvalidTraitConstraint {
                        trait_name: constraint.trait_name.to_string(),
                        kind: InvalidTraitConstraintKind::ExpectedNamedInputs { expected_count },
                        span: constraint.span,
                    }));
                };
                Ok((
                    name,
                    input.ty.0.desugar_in(
                        input.ty.1,
                        false,
                        env,
                        generic_ty_params,
                        generic_eff_params,
                        &mut holes,
                        modules_used,
                    )?,
                ))
            })
            .collect::<Result<Vec<_>, _>>()?;
        desugar_named_type_bindings(
            &trait_def.input_type_names,
            named_inputs,
            TraitConstraintBindingKind::Input,
            &constraint.trait_name,
            constraint.span,
        )?
    };

    let output_tys = desugar_named_type_bindings(
        &trait_def.output_type_names,
        constraint
            .output_types
            .iter()
            .map(|output| {
                if !holes_allowed && let Some(span) = output.ty.0.first_hole(output.ty.1) {
                    return Err(hole_not_allowed(&constraint.trait_name, span));
                }
                Ok((
                    output.name,
                    output.ty.0.desugar_in(
                        output.ty.1,
                        false,
                        env,
                        generic_ty_params,
                        generic_eff_params,
                        &mut holes,
                        modules_used,
                    )?,
                ))
            })
            .collect::<Result<Vec<_>, _>>()?,
        TraitConstraintBindingKind::Output { holes_allowed },
        &constraint.trait_name,
        constraint.span,
    )?;
    let output_effs = if constraint.output_effects.is_empty() {
        (0..trait_def.output_effect_count())
            .map(|_| {
                let var = EffectVar::new(*next_effect_var);
                *next_effect_var += 1;
                EffType::single_variable(var)
            })
            .collect()
    } else {
        desugar_named_effect_bindings(
            &trait_def.output_effect_names,
            constraint
                .output_effects
                .iter()
                .map(|output| {
                    Ok((
                        output.name,
                        desugar_fn_effects(
                            &ast::PFnEffects::Explicit(output.effects.clone()),
                            generic_eff_params,
                        )?,
                    ))
                })
                .collect::<Result<Vec<_>, _>>()?,
            &constraint.trait_name,
            constraint.span,
        )?
    };

    Ok(PubTypeConstraint::new_have_trait(
        trait_id,
        input_tys,
        output_tys,
        output_effs,
        constraint.span,
    ))
}

/// Desugars `constraints`, whose outputs may be `_` if `holes_allowed`, as in the requirements
/// of a function, an impl or a subscript.
#[allow(clippy::too_many_arguments)]
pub(crate) fn desugar_type_constraints_with_next_effect_var(
    constraints: &[ast::PTypeConstraint],
    holes_allowed: bool,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: Option<&GenericEffParams>,
    next_effect_var: &mut u32,
    env: &ModuleEnv<'_>,
    modules_used: &mut FxHashSet<ModuleId>,
) -> Result<Vec<PubTypeConstraint>, InternalCompilationError> {
    constraints
        .iter()
        .map(|constraint| {
            desugar_type_constraint(
                constraint,
                holes_allowed,
                generic_ty_params,
                generic_eff_params,
                next_effect_var,
                env,
                modules_used,
            )
        })
        .collect()
}

fn desugar_default_variant(
    type_def: &ast::PTypeDef,
) -> Result<Option<Ustr>, InternalCompilationError> {
    use ast::PType;

    let PType::Variant(variants) = &type_def.shape else {
        return Ok(None);
    };
    assert_eq!(type_def.variant_attributes.len(), variants.len());

    let mut default_variant = None;
    for (((variant_name, _), _), attributes) in variants.iter().zip(&type_def.variant_attributes) {
        let mut variant_has_default = false;
        for attribute in attributes {
            if attribute.path.0 != ustr("default") {
                continue;
            }
            if !attribute.items.is_empty() {
                return Err(internal_compilation_error!(InvalidAttribute {
                    attribute_name: attribute.path.0,
                    target: AttributeTarget::EnumVariant {
                        type_name: type_def.name.0,
                        variant_name: *variant_name,
                    },
                    kind: InvalidAttributeKind::HasArguments,
                    span: attribute.span,
                }));
            }
            if variant_has_default {
                return Err(internal_compilation_error!(InvalidAttribute {
                    attribute_name: attribute.path.0,
                    target: AttributeTarget::EnumVariant {
                        type_name: type_def.name.0,
                        variant_name: *variant_name,
                    },
                    kind: InvalidAttributeKind::Duplicate,
                    span: attribute.span,
                }));
            }
            variant_has_default = true;
        }

        if variant_has_default {
            if let Some(previous) = default_variant {
                return Err(internal_compilation_error!(InvalidEnumDefaultAttribute {
                    type_name: type_def.name.0,
                    kind: InvalidEnumDefaultAttributeKind::MultipleDefaultVariants {
                        first_variant: previous,
                        second_variant: *variant_name,
                    },
                    span: type_def.span,
                }));
            }
            default_variant = Some(*variant_name);
        }
    }
    Ok(default_variant)
}

fn validate_type_def_attributes(
    type_def: &ast::PTypeDef,
    unsafe_allowed: bool,
) -> Result<(), InternalCompilationError> {
    let mut has_no_derive_value = false;
    let mut has_private_repr = false;
    for attribute in &type_def.attributes {
        match attribute.path.0.as_str() {
            NO_DERIVE_VALUE_ATTRIBUTE => {
                if !unsafe_allowed {
                    return Err(
                        InternalCompilationError::new_unsafe_feature_use_not_allowed(
                            UnsafeFeature::TypeAttribute(attribute.path.0),
                            attribute.span,
                        ),
                    );
                }
                validate_flag_type_def_attribute(type_def, attribute, &mut has_no_derive_value)?;
            }
            PRIVATE_REPR_ATTRIBUTE => {
                validate_flag_type_def_attribute(type_def, attribute, &mut has_private_repr)?;
            }
            _ => {
                continue;
            }
        }
    }
    Ok(())
}

fn validate_flag_type_def_attribute(
    type_def: &ast::PTypeDef,
    attribute: &ast::Attribute,
    seen: &mut bool,
) -> Result<(), InternalCompilationError> {
    if !attribute.items.is_empty() {
        return Err(internal_compilation_error!(InvalidAttribute {
            attribute_name: attribute.path.0,
            target: AttributeTarget::TypeDef {
                name: type_def.name.0,
            },
            kind: InvalidAttributeKind::HasArguments,
            span: attribute.span,
        }));
    }
    if *seen {
        return Err(internal_compilation_error!(InvalidAttribute {
            attribute_name: attribute.path.0,
            target: AttributeTarget::TypeDef {
                name: type_def.name.0,
            },
            kind: InvalidAttributeKind::Duplicate,
            span: attribute.span,
        }));
    }
    *seen = true;
    Ok(())
}

impl ast::PFnArgType {
    pub fn desugar(
        &self,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnArgType, InternalCompilationError> {
        let generic_ty_params = GenericTyParams::default();
        self.desugar_with_ty_params(env, &generic_ty_params, modules_used)
    }

    pub(crate) fn desugar_with_ty_params(
        &self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnArgType, InternalCompilationError> {
        self.desugar_with_ty_and_eff_params(env, generic_ty_params, None, modules_used)
    }

    pub(crate) fn desugar_with_ty_and_eff_params(
        &self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnArgType, InternalCompilationError> {
        let ty = self.ty.0.desugar_with_ty_and_eff_params(
            self.ty.1,
            false,
            env,
            generic_ty_params,
            generic_eff_params,
            modules_used,
        )?;
        Ok(desugar_fn_arg(ty, self.mut_ty))
    }
}

impl ast::PFnType {
    pub fn desugar(
        &self,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnType, InternalCompilationError> {
        let generic_ty_params = GenericTyParams::default();
        self.desugar_with_ty_params(env, &generic_ty_params, modules_used)
    }

    fn desugar_with_ty_params(
        &self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnType, InternalCompilationError> {
        let mut holes = Holes::new(generic_ty_params);
        self.desugar_in(env, generic_ty_params, None, &mut holes, modules_used)
    }

    fn desugar_in(
        &self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        holes: &mut Holes,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<FnType, InternalCompilationError> {
        let (args, ret) = desugar_signature_with_ty_and_eff_params(
            &self.args,
            &self.ret,
            env,
            generic_ty_params,
            generic_eff_params,
            holes,
            modules_used,
            desugar_fn_arg,
        )?;
        let effects = holes.effects(&self.effects, generic_eff_params)?;
        Ok(FnType::new(args, ret, effects))
    }
}

impl ast::PSubscriptType {
    fn desugar_in(
        &self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        holes: &mut Holes,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<SubscriptType, InternalCompilationError> {
        let (args, ret) = desugar_signature_with_ty_and_eff_params(
            &self.args,
            &self.ret,
            env,
            generic_ty_params,
            generic_eff_params,
            holes,
            modules_used,
            desugar_subscript_arg,
        )?;
        desugar_subscript_members(self, args, ret, generic_eff_params, holes)
    }
}

/// Desugar the argument and return types of a function or subscript type, each argument with
/// `arg`.
#[allow(clippy::too_many_arguments)]
fn desugar_signature_with_ty_and_eff_params<A>(
    args: &[ast::PFnArgType],
    ret: &ast::TypeSpan<Parsed>,
    env: &ModuleEnv<'_>,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: Option<&GenericEffParams>,
    holes: &mut Holes,
    modules_used: &mut FxHashSet<ModuleId>,
    arg: impl Fn(Type, Option<ast::PMutType>) -> A,
) -> Result<(Vec<A>, Type), InternalCompilationError> {
    let args = args
        .iter()
        .map(|written| {
            let ty = written.ty.0.desugar_in(
                written.ty.1,
                false,
                env,
                generic_ty_params,
                generic_eff_params,
                holes,
                modules_used,
            )?;
            Ok(arg(ty, written.mut_ty))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let ret = ret.0.desugar_in(
        ret.1,
        false,
        env,
        generic_ty_params,
        generic_eff_params,
        holes,
        modules_used,
    )?;
    Ok((args, ret))
}

/// The passing written as `mut_ty` on a parameter.
fn desugar_mut_ty(mut_ty: ast::PMutType) -> DMutType {
    match mut_ty {
        ast::PMutType::Mut => DMutType::Mode(MutType::mutable()),
        // A placeholder is variable 0, which type inference replaces by fresh variables.
        ast::PMutType::Infer => DMutType::Mode(MutType::variable_id(0)),
        ast::PMutType::Access => DMutType::Access,
    }
}

/// An argument of a function type, of type `ty`, passed as `mut_ty` says.
fn desugar_fn_arg(ty: Type, mut_ty: Option<ast::PMutType>) -> FnArgType {
    let mut_ty = mut_ty.map_or(MutType::constant(), |mut_ty| {
        desugar_mut_ty(mut_ty).function_mode()
    });
    FnArgType::new(ty, mut_ty)
}

/// An argument of a subscript type, of type `ty`, passed as `mut_ty` says.
fn desugar_subscript_arg(ty: Type, mut_ty: Option<ast::PMutType>) -> SubscriptArgType {
    match mut_ty.map(desugar_mut_ty) {
        None => SubscriptArgType::uniform(ty, MutType::constant()),
        Some(DMutType::Mode(mut_ty)) => SubscriptArgType::uniform(ty, mut_ty),
        Some(DMutType::Access) => SubscriptArgType::access(ty),
    }
}

/// The subscript type of the desugared signature `args` and `ret`, with the members written in
/// `subscript_type`. A written member is a yielded one, which every member of its kind
/// satisfies.
fn desugar_subscript_members(
    subscript_type: &ast::PSubscriptType,
    args: Vec<SubscriptArgType>,
    ret: Type,
    generic_eff_params: Option<&GenericEffParams>,
    holes: &mut Holes,
) -> Result<SubscriptType, InternalCompilationError> {
    let mut effects = |effects| holes.effects(effects, generic_eff_params);
    let member =
        |effects| SubscriptMemberType::new(effects, SubscriptResultConvention::YieldedOnce);
    let (ref_member, mut_member) = match &subscript_type.members {
        // Written once, the effects are one for both members.
        ast::PSubscriptTypeMembers::Shared(mode, shared) => {
            let shared = effects(shared)?;
            (
                mode.ref_member.then(|| member(shared.clone())),
                mode.mut_member.then(|| member(shared)),
            )
        }
        ast::PSubscriptTypeMembers::Separate {
            ref_member,
            mut_member,
        } => (
            Some(member(effects(ref_member)?)),
            Some(member(effects(mut_member)?)),
        ),
    };
    Ok(SubscriptType::new(args, ret, ref_member, mut_member))
}

impl ast::PType {
    pub fn desugar(
        &self,
        span: Location,
        in_ty_def: bool,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<Type, InternalCompilationError> {
        let generic_ty_params = GenericTyParams::default();
        self.desugar_with_ty_params(span, in_ty_def, env, &generic_ty_params, modules_used)
    }

    pub(crate) fn desugar_with_ty_params(
        &self,
        span: Location,
        in_ty_def: bool,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<Type, InternalCompilationError> {
        self.desugar_with_ty_and_eff_params(
            span,
            in_ty_def,
            env,
            generic_ty_params,
            None,
            modules_used,
        )
    }

    pub(crate) fn desugar_with_ty_and_eff_params(
        &self,
        span: Location,
        in_ty_def: bool,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<Type, InternalCompilationError> {
        let mut holes = Holes::new(generic_ty_params);
        self.desugar_in(
            span,
            in_ty_def,
            env,
            generic_ty_params,
            generic_eff_params,
            &mut holes,
            modules_used,
        )
    }

    /// Desugars the type of an annotation: of a value, or of a parameter or the result of a
    /// function or a subscript. Its holes are inferred, each on its own.
    pub(crate) fn desugar_annotation(
        &self,
        span: Location,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<Type, InternalCompilationError> {
        let mut holes = Holes::of_annotation(generic_ty_params);
        self.desugar_in(
            span,
            false,
            env,
            generic_ty_params,
            generic_eff_params,
            &mut holes,
            modules_used,
        )
    }

    /// Desugars a type whose holes `holes` numbers, with those of the types that are
    /// instantiated together with it.
    #[allow(clippy::too_many_arguments)]
    fn desugar_in(
        &self,
        span: Location,
        in_ty_def: bool,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        holes: &mut Holes,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<Type, InternalCompilationError> {
        use ast::PType::*;
        let ty = match self {
            Never => Type::never(),
            Unit => Type::unit(),
            Resolved(ty) => *ty,
            // `_` desugars to a source variable of its own above all in-scope generics, so it
            // never aliases a named generic parameter; type inference replaces it by a fresh
            // variable.
            Infer => holes.ty(),
            Path(path) => {
                if let [(name, _)] = &path.segments[..]
                    && let Some(ty_var) = generic_ty_params.get(name)
                {
                    Type::variable(*ty_var)
                } else if let Some(resolved) = resolve_type_path(path, env, modules_used)? {
                    desugar_resolved_type_without_args(resolved, path, span, env)?
                } else if let [(name, name_span)] = &path.segments[..] {
                    reject_reserved_name(*name, *name_span)?;
                    Type::variant([(*name, Type::unit())])
                } else {
                    return Err(internal_compilation_error!(TypeNotFound(span)));
                }
            }
            AppliedPath {
                path,
                args,
                effect_args,
            } => {
                // A type parameter hides the module's types of its name, as for a bare name, and
                // takes no arguments, of either kind.
                if let [(name, name_span)] = &path.segments[..]
                    && let Some(ty_var) = generic_ty_params.get(name)
                {
                    expect_type_argument_count(0, *name_span, args.len(), span)?;
                    expect_effect_argument_count(path, 0, *name_span, effect_args.len(), span)?;
                    Type::variable(*ty_var)
                } else if let Some(resolved) = resolve_type_path(path, env, modules_used)? {
                    let desugared_args = desugar_type_arguments(
                        args,
                        env,
                        generic_ty_params,
                        generic_eff_params,
                        holes,
                        modules_used,
                    )?;
                    let desugared_effect_args =
                        desugar_effect_arguments(effect_args, generic_eff_params)?;
                    desugar_resolved_type_with_args(
                        resolved,
                        path,
                        desugared_args,
                        desugared_effect_args,
                        span,
                        env,
                        None,
                    )
                    .map_err(|error| with_function_type_hint(error, args, span))?
                } else {
                    return Err(internal_compilation_error!(TypeNotFound(span)));
                }
            }
            Variant(types) => {
                let mut seen = FxHashMap::default();
                Type::variant(
                    types
                        .iter()
                        .map(|((name, name_span), (ty, ty_span))| {
                            if let Some(prev_span) = seen.get(&name) {
                                Err(internal_compilation_error!(DuplicatedVariant {
                                    first_occurrence: *prev_span,
                                    second_occurrence: *name_span,
                                    ctx_span: span,
                                    ctx: if in_ty_def {
                                        DuplicatedVariantContext::Enum
                                    } else {
                                        DuplicatedVariantContext::Variant
                                    },
                                }))
                            } else {
                                reject_reserved_name(*name, *name_span)?;
                                if generic_ty_params.contains_key(name)
                                    || variant_name_resolves_as_type(
                                        *name,
                                        *name_span,
                                        env,
                                        modules_used,
                                    )?
                                {
                                    return Err(internal_compilation_error!(
                                        VariantNameConflictsWithType {
                                            name: *name,
                                            span: *name_span,
                                        }
                                    ));
                                }
                                seen.insert(name, *name_span);
                                Ok((
                                    *name,
                                    ty.desugar_in(
                                        *ty_span,
                                        false,
                                        env,
                                        generic_ty_params,
                                        generic_eff_params,
                                        holes,
                                        modules_used,
                                    )?,
                                ))
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                )
            }
            Tuple(elements) => Type::tuple(
                elements
                    .iter()
                    .map(|(ty, span)| {
                        ty.desugar_in(
                            *span,
                            false,
                            env,
                            generic_ty_params,
                            generic_eff_params,
                            holes,
                            modules_used,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Record(fields) => {
                let mut seen = FxHashMap::default();
                Type::record(
                    fields
                        .iter()
                        .map(|((name, name_span), (ty, ty_span))| {
                            if let Some(prev_span) = seen.get(&name) {
                                Err(internal_compilation_error!(DuplicatedField {
                                    first_occurrence: *prev_span,
                                    second_occurrence: *name_span,
                                    constructor_span: span,
                                    ctx: if in_ty_def {
                                        DuplicatedFieldContext::Struct
                                    } else {
                                        DuplicatedFieldContext::Record
                                    },
                                }))
                            } else {
                                seen.insert(name, *name_span);
                                Ok((
                                    *name,
                                    ty.desugar_in(
                                        *ty_span,
                                        false,
                                        env,
                                        generic_ty_params,
                                        generic_eff_params,
                                        holes,
                                        modules_used,
                                    )?,
                                ))
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                )
            }
            Array(array) => desugar_array_syntax_type(
                array.0.desugar_in(
                    array.1,
                    false,
                    env,
                    generic_ty_params,
                    generic_eff_params,
                    holes,
                    modules_used,
                )?,
                env.current.module_id(),
                modules_used,
                None,
            ),
            Function(fn_type) => Type::function_type(fn_type.desugar_in(
                env,
                generic_ty_params,
                generic_eff_params,
                holes,
                modules_used,
            )?),
            Subscript(subscript_type) => Type::subscript_type(subscript_type.desugar_in(
                env,
                generic_ty_params,
                generic_eff_params,
                holes,
                modules_used,
            )?),
        };
        // Each node is built from checked children, so the first node to exceed a limit is
        // the one reported, at its span; an alias is the type it stands for.
        ty.check_limits().map_err(|error| {
            InternalCompilationError::type_limit_exceeded(error).locate_limit(span)
        })?;
        Ok(ty)
    }
}

fn variant_name_resolves_as_type(
    name: Ustr,
    span: Location,
    env: &ModuleEnv<'_>,
    modules_used: &FxHashSet<ModuleId>,
) -> Result<bool, InternalCompilationError> {
    let mut probe_modules_used = modules_used.clone();
    let path = ast::Path::single(name, span);
    resolve_type_path(&path, env, &mut probe_modules_used).map(|resolved| resolved.is_some())
}

impl PTypeDef {
    pub(crate) fn desugar_data(
        &self,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<HirTypeDef, InternalCompilationError> {
        validate_type_def_attributes(self, env.allows_unsafe())?;
        let generic_ty_params = extend_generic_ty_params(
            &GenericTyParams::default(),
            self.generic_params.type_params(),
            GenericParamsOwner::TypeDef { name: self.name.0 },
        )?;
        let generic_eff_params = extend_generic_eff_params(
            &GenericEffParams::default(),
            self.generic_params.effect_params(),
            GenericParamsOwner::TypeDef { name: self.name.0 },
        )?;
        let ty_quantifiers = self
            .generic_params
            .type_params()
            .iter()
            .map(|param| generic_ty_params.get(&param.0).copied().unwrap())
            .collect();
        let shape = self.shape.desugar_with_ty_and_eff_params(
            self.span,
            true,
            env,
            &generic_ty_params,
            Some(&generic_eff_params),
            modules_used,
        )?;
        let mut next_effect_var = once(implicit_effect_var(Some(&generic_eff_params)).name() + 1)
            .chain(
                shape
                    .inner_effect_vars()
                    .into_iter()
                    .map(|var| var.name() + 1),
            )
            .max()
            .unwrap_or(0);
        let constraints = desugar_type_constraints_with_next_effect_var(
            &self.where_clause,
            false,
            &generic_ty_params,
            Some(&generic_eff_params),
            &mut next_effect_var,
            env,
            modules_used,
        )?;
        let mut eff_quantifiers: FxHashSet<_> = generic_eff_params.values().copied().collect();
        shape.fill_with_inner_effect_vars(&mut eff_quantifiers);
        for constraint in &constraints {
            constraint.fill_with_inner_effect_vars(&mut eff_quantifiers);
        }
        let default_variant = desugar_default_variant(self)?;
        Ok(HirTypeDef {
            name: self.name.0,
            doc: (!self.doc_comments.is_empty()).then(|| self.doc_comments.join("\n")),
            generic_params: self.generic_params.type_params().to_vec(),
            generic_effect_params: self.generic_params.effect_params().to_vec(),
            shape: TypeScheme {
                ty_quantifiers,
                eff_quantifiers,
                ty: shape,
                constraints,
            },
            shape_docs: self.shape_docs.clone(),
            span: self.span,
            attributes: self.attributes.clone(),
            default_variant,
            has_custom_value_impl: false,
            representation: Default::default(),
        })
    }

    pub(crate) fn desugar(
        &self,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<HirTypeDef, InternalCompilationError> {
        self.desugar_data(env, modules_used)
    }
}

impl PModuleFunctionArg {
    pub fn desugar(
        self,
        env: &ModuleEnv<'_>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<DModuleFunctionArg, InternalCompilationError> {
        let generic_ty_params = GenericTyParams::default();
        self.desugar_with_ty_params(env, &generic_ty_params, modules_used)
    }

    pub(crate) fn desugar_with_ty_params(
        self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<DModuleFunctionArg, InternalCompilationError> {
        self.desugar_with_ty_and_eff_params(env, generic_ty_params, None, modules_used)
    }

    pub(crate) fn desugar_with_ty_and_eff_params(
        self,
        env: &ModuleEnv<'_>,
        generic_ty_params: &GenericTyParams,
        generic_eff_params: Option<&GenericEffParams>,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<DModuleFunctionArg, InternalCompilationError> {
        let ty = self
            .ty
            .map(|(mut_ty, ty, span)| {
                let has_hole = mut_ty == Some(ast::PMutType::Infer) || ty.has_hole();
                let ty = ty.desugar_annotation(
                    span,
                    env,
                    generic_ty_params,
                    generic_eff_params,
                    modules_used,
                )?;
                let written = written_type(ty, has_hole, generic_ty_params, generic_eff_params);
                Ok(((mut_ty.map(desugar_mut_ty), ty, span), written))
            })
            .transpose()?;
        Ok(ModuleFunctionArg {
            name: self.name,
            ty: ty.map(|(ty, _)| ty),
            mut_binding: self.mut_binding,
            written: ty.map(|(_, written)| written),
        })
    }
}

fn collect_trait_impl_generic_ty_params_from_ty(
    ty: &ast::PType,
    env: &ModuleEnv<'_>,
    generic_ty_params: &mut GenericTyParams,
    next_index: &mut u32,
) -> Result<(), InternalCompilationError> {
    use ast::PType::*;

    match ty {
        Never | Unit | Infer | Resolved(_) => {}
        Path(path) => {
            if let [(name, name_span)] = &path.segments[..]
                && env.type_alias_with_module(path)?.is_none()
                && env.type_def_with_module(path)?.is_none()
            {
                reject_reserved_name(*name, *name_span)?;
                generic_ty_params.entry(*name).or_insert_with(|| {
                    let ty_var = TypeVar::new(*next_index);
                    *next_index += 1;
                    ty_var
                });
            }
        }
        AppliedPath { args, .. } => {
            for (arg, _) in args {
                collect_trait_impl_generic_ty_params_from_ty(
                    arg,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
        }
        Variant(types) => {
            for (_, (payload_ty, _)) in types {
                collect_trait_impl_generic_ty_params_from_ty(
                    payload_ty,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
        }
        Tuple(elements) => {
            for (element_ty, _) in elements {
                collect_trait_impl_generic_ty_params_from_ty(
                    element_ty,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
        }
        Record(fields) => {
            for (_, (field_ty, _)) in fields {
                collect_trait_impl_generic_ty_params_from_ty(
                    field_ty,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
        }
        Array(element_ty) => {
            collect_trait_impl_generic_ty_params_from_ty(
                &element_ty.0,
                env,
                generic_ty_params,
                next_index,
            )?;
        }
        Function(fn_ty) => {
            for arg in &fn_ty.args {
                collect_trait_impl_generic_ty_params_from_ty(
                    &arg.ty.0,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
            collect_trait_impl_generic_ty_params_from_ty(
                &fn_ty.ret.0,
                env,
                generic_ty_params,
                next_index,
            )?;
        }
        Subscript(subscript_ty) => {
            for arg in &subscript_ty.args {
                collect_trait_impl_generic_ty_params_from_ty(
                    &arg.ty.0,
                    env,
                    generic_ty_params,
                    next_index,
                )?;
            }
            collect_trait_impl_generic_ty_params_from_ty(
                &subscript_ty.ret.0,
                env,
                generic_ty_params,
                next_index,
            )?;
        }
    }
    Ok(())
}

fn invalid_generic_params_error(
    owner: GenericParamsOwner,
    name: Ustr,
    span: Location,
) -> InternalCompilationError {
    internal_compilation_error!(InvalidGenericParams {
        owner,
        kind: InvalidGenericParamsKind::DuplicateParam { name },
        span,
    })
}

/// Gives each hole of written types a variable of its own, above the generics in scope: a hole
/// is one unknown wherever an alias repeats it, and two holes are two unknowns. The holes of
/// types that are instantiated together are numbered by one of these. A hole is a `_`, or the
/// effect that a function type of an annotation leaves unwritten. Elsewhere the unwritten
/// effects are one variable: in a type definition, and in the requirements of a declaration.
pub(crate) struct Holes {
    next_ty: TypeVar,
    /// The variable of the next unwritten effect, once one is met.
    next_effect: Option<EffectVar>,
    /// Whether each unwritten effect is a hole.
    effect_holes: bool,
}

impl Holes {
    pub(crate) fn new(generic_ty_params: &GenericTyParams) -> Self {
        Self {
            next_ty: TypeVar::new(next_free_generic_ty_var(generic_ty_params)),
            next_effect: None,
            effect_holes: false,
        }
    }

    /// For the types of an annotation, whose unwritten effects are holes.
    fn of_annotation(generic_ty_params: &GenericTyParams) -> Self {
        Self {
            effect_holes: true,
            ..Self::new(generic_ty_params)
        }
    }

    fn ty(&mut self) -> Type {
        let var = self.next_ty;
        self.next_ty = TypeVar::new(var.name() + 1);
        Type::variable(var)
    }

    /// What `effects` are, an unwritten effect being a variable above the effect generics.
    fn effects(
        &mut self,
        effects: &PFnEffects,
        generic_eff_params: Option<&GenericEffParams>,
    ) -> Result<EffType, InternalCompilationError> {
        if !matches!(effects, PFnEffects::ImplicitGeneric) {
            return desugar_fn_effects(effects, generic_eff_params);
        }
        let next = self
            .next_effect
            .get_or_insert_with(|| implicit_effect_var(generic_eff_params));
        let var = *next;
        if self.effect_holes {
            *next = EffectVar::new(var.name() + 1);
        }
        Ok(EffType::single_variable(var))
    }
}

/// The type `ty` as written, which has a hole if `has_hole`, where the generics
/// `generic_ty_params` and `generic_eff_params` are in scope: [`Holes`] gives its `_` and the
/// effects that its function types leave unwritten the variables above them.
pub(crate) fn written_type(
    ty: Type,
    has_hole: bool,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: Option<&GenericEffParams>,
) -> WrittenType {
    WrittenType {
        ty,
        has_hole,
        first_type_hole: TypeVar::new(next_free_generic_ty_var(generic_ty_params)),
        first_effect_hole: implicit_effect_var(generic_eff_params),
    }
}

/// The first source type-variable id not used by any in-scope generic parameter, from which
/// [`Holes`] numbers the holes.
pub(crate) fn next_free_generic_ty_var(generic_ty_params: &GenericTyParams) -> u32 {
    generic_ty_params
        .values()
        .map(TypeVar::name)
        .max()
        .map_or(0, |index| index + 1)
}

pub(crate) fn extend_generic_ty_params(
    existing: &GenericTyParams,
    generic_params: &[UstrSpan],
    owner: GenericParamsOwner,
) -> Result<GenericTyParams, InternalCompilationError> {
    let next_index = next_free_generic_ty_var(existing);
    let mut generic_ty_params = existing.clone();
    for (generic_index, param) in generic_params.iter().enumerate() {
        reject_reserved_name(param.0, param.1)?;
        let ty_var = TypeVar::new(next_index + generic_index as u32);
        if generic_ty_params.insert(param.0, ty_var).is_some() {
            return Err(invalid_generic_params_error(owner, param.0, param.1));
        }
    }
    Ok(generic_ty_params)
}

/// Add newly declared generic effect parameters to scope, assigning fresh effect variables and rejecting duplicates.
pub(crate) fn extend_generic_eff_params(
    existing: &GenericEffParams,
    generic_params: &[UstrSpan],
    owner: GenericParamsOwner,
) -> Result<GenericEffParams, InternalCompilationError> {
    let next_index = existing
        .values()
        .map(EffectVar::name)
        .max()
        .map_or(0, |index| index + 1);
    let mut generic_eff_params = existing.clone();
    for (generic_index, param) in generic_params.iter().enumerate() {
        // Effect resolution reads a primitive effect's name as that effect, so a parameter of that
        // name could never be referred to.
        if primitive_effect_by_name(param.0).is_some() {
            return Err(internal_compilation_error!(InvalidGenericParams {
                owner,
                kind: InvalidGenericParamsKind::PrimitiveEffectParam { name: param.0 },
                span: param.1,
            }));
        }
        let eff_var = EffectVar::new(next_index + generic_index as u32);
        if generic_eff_params.insert(param.0, eff_var).is_some() {
            return Err(internal_compilation_error!(InvalidGenericParams {
                owner,
                kind: InvalidGenericParamsKind::DuplicateEffectParam { name: param.0 },
                span: param.1,
            }));
        }
    }
    Ok(generic_eff_params)
}

fn collect_trait_impl_generic_ty_params(
    for_trait: &ast::PTraitImplFor,
    env: &ModuleEnv<'_>,
) -> Result<GenericTyParams, InternalCompilationError> {
    let mut generic_ty_params = GenericTyParams::default();
    let mut next_index = 0;
    for input in &for_trait.input_types {
        collect_trait_impl_generic_ty_params_from_ty(
            &input.ty.0,
            env,
            &mut generic_ty_params,
            &mut next_index,
        )?;
    }
    for output in &for_trait.output_types {
        collect_trait_impl_generic_ty_params_from_ty(
            &output.ty.0,
            env,
            &mut generic_ty_params,
            &mut next_index,
        )?;
    }
    Ok(generic_ty_params)
}

fn desugar_trait_impl_for(
    for_trait: ast::PTraitImplFor,
    trait_name: UstrSpan,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: &GenericEffParams,
    env: &ModuleEnv<'_>,
    modules_used: &mut FxHashSet<ModuleId>,
) -> Result<ast::DTraitImplFor, InternalCompilationError> {
    let trait_path = ast::Path::single_tuple(trait_name);
    let Some((module_id, trait_id)) = env.trait_id_with_module(&trait_path)? else {
        return Err(internal_compilation_error!(TraitNotFound(trait_name.1)));
    };
    record_module_use(module_id, modules_used);
    let trait_def = env.trait_def(trait_id);

    if for_trait.output_types.is_empty()
        && for_trait.output_effects.is_empty()
        && for_trait
            .input_types
            .iter()
            .all(|input| input.name.is_none())
    {
        let input_types = for_trait
            .input_types
            .into_iter()
            .map(|input| {
                input
                    .ty
                    .0
                    .desugar_with_ty_and_eff_params(
                        input.ty.1,
                        false,
                        env,
                        generic_ty_params,
                        Some(generic_eff_params),
                        modules_used,
                    )
                    .map(|ty| ast::TypeConstraintInput {
                        name: None,
                        ty: (ty, input.ty.1),
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        if input_types.len() != trait_def.input_type_count() as usize {
            return Err(internal_compilation_error!(WrongNumberOfArguments {
                expected: trait_def.input_type_count() as usize,
                expected_span: trait_name.1,
                got: input_types.len(),
                got_span: for_trait.span,
            }));
        }
        return Ok(ast::DTraitImplFor {
            input_types,
            output_types: vec![],
            output_effects: vec![],
            output_effs: vec![],
            span: for_trait.span,
        });
    }

    let input_types = desugar_named_type_bindings(
        &trait_def.input_type_names,
        for_trait
            .input_types
            .into_iter()
            .map(|input| {
                let Some(name) = input.name else {
                    let expected_count = trait_def.input_type_count() as usize;
                    return Err(internal_compilation_error!(InvalidTraitConstraint {
                        trait_name: trait_path.to_string(),
                        kind: InvalidTraitConstraintKind::ExpectedNamedInputs { expected_count },
                        span: for_trait.span,
                    }));
                };
                Ok((
                    name,
                    (
                        input.ty.0.desugar_with_ty_and_eff_params(
                            input.ty.1,
                            false,
                            env,
                            generic_ty_params,
                            Some(generic_eff_params),
                            modules_used,
                        )?,
                        input.ty.1,
                    ),
                ))
            })
            .collect::<Result<Vec<_>, _>>()?,
        TraitConstraintBindingKind::Input,
        &trait_path,
        for_trait.span,
    )?;
    let output_types = desugar_named_type_bindings(
        &trait_def.output_type_names,
        for_trait
            .output_types
            .into_iter()
            .map(|output| {
                if let Some(span) = output.ty.0.first_hole(output.ty.1) {
                    return Err(hole_not_allowed(&trait_path, span));
                }
                Ok((
                    output.name,
                    (
                        output.ty.0.desugar_with_ty_and_eff_params(
                            output.ty.1,
                            false,
                            env,
                            generic_ty_params,
                            Some(generic_eff_params),
                            modules_used,
                        )?,
                        output.ty.1,
                    ),
                ))
            })
            .collect::<Result<Vec<_>, _>>()?,
        TraitConstraintBindingKind::Output {
            holes_allowed: false,
        },
        &trait_path,
        for_trait.span,
    )?;
    let output_effs = if for_trait.output_effects.is_empty() {
        vec![]
    } else {
        desugar_named_effect_bindings(
            &trait_def.output_effect_names,
            for_trait
                .output_effects
                .iter()
                .map(|output| {
                    Ok((
                        output.name,
                        desugar_fn_effects(
                            &ast::PFnEffects::Explicit(output.effects.clone()),
                            Some(generic_eff_params),
                        )?,
                    ))
                })
                .collect::<Result<Vec<_>, _>>()?,
            &trait_path,
            for_trait.span,
        )?
    };

    Ok(ast::DTraitImplFor {
        input_types: trait_def
            .input_type_names
            .iter()
            .copied()
            .zip(input_types)
            .map(|(name, ty)| ast::TypeConstraintInput {
                name: Some((name, for_trait.span)),
                ty,
            })
            .collect(),
        output_types: trait_def
            .output_type_names
            .iter()
            .copied()
            .zip(output_types)
            .map(|(name, ty)| ast::TypeConstraintOutput {
                name: (name, for_trait.span),
                ty,
            })
            .collect(),
        output_effects: for_trait.output_effects,
        output_effs,
        span: for_trait.span,
    })
}

#[derive(Clone)]
enum ResolvedTypePath {
    Alias(TypeAliasEntry),
    TypeDef(TypeDefId),
    BareNative(BareNativeTypeB),
}

fn resolve_type_path(
    path: &ast::Path,
    env: &ModuleEnv<'_>,
    modules_used: &mut FxHashSet<ModuleId>,
) -> Result<Option<ResolvedTypePath>, InternalCompilationError> {
    if let [(name, _)] = &path.segments[..] {
        if let Some(entry) = env.current.get_type_alias(ustr(name)).cloned() {
            return Ok(Some(ResolvedTypePath::Alias(entry)));
        }
        if let Some(type_def) = env.current.get_type_def_id(ustr(name)) {
            return Ok(Some(ResolvedTypePath::TypeDef(type_def)));
        }
        if let Some(bare) = env.current.get_bare_native_type_alias(ustr(name)) {
            return Ok(Some(ResolvedTypePath::BareNative(bare)));
        }
    }

    if let Some((module_id, entry)) = env.type_alias_with_module(path)? {
        record_module_use(module_id, modules_used);
        return Ok(Some(ResolvedTypePath::Alias(entry.clone())));
    }
    if let Some((module_id, type_def)) = env.type_def_with_module(path)? {
        record_module_use(module_id, modules_used);
        return Ok(Some(ResolvedTypePath::TypeDef(type_def)));
    }
    if let Some((module_id, bare)) = env.bare_native_type_alias_with_module(path)? {
        let type_name = path.segments.last().unwrap().0;
        if env.is_unsafe_item_unavailable_in_current_context(module_id, type_name) {
            return Err(
                InternalCompilationError::new_unsafe_feature_use_not_allowed(
                    UnsafeFeature::TypeAlias(type_name),
                    path.span().unwrap_or(Location::new_synthesized()),
                ),
            );
        }
        record_module_use(module_id, modules_used);
        return Ok(Some(ResolvedTypePath::BareNative(bare)));
    }

    Ok(None)
}

fn desugar_array_syntax_type(
    element: Type,
    current_module_id: ModuleId,
    modules_used: &mut FxHashSet<ModuleId>,
    graph: Option<&mut Vec<TypeKind>>,
) -> Type {
    if current_module_id != STD_MODULE_ID {
        modules_used.insert(STD_MODULE_ID);
    }
    store_type_kind(
        TypeKind::Named(NamedType {
            def: array_type_def(),
            params: vec![element],
            effect_params: vec![],
        }),
        graph,
    )
}

/// References in `graph` are local to that entire graph. In particular, a named
/// type must not intern its arguments separately and retie a recursive edge to itself.
fn store_type_kind(kind: TypeKind, graph: Option<&mut Vec<TypeKind>>) -> Type {
    if let Some(graph) = graph {
        let ty = Type::new_local(graph.len() as u32);
        graph.push(kind);
        ty
    } else {
        kind.store()
    }
}

fn desugar_type_arguments(
    args: &[ast::TypeSpan<Parsed>],
    env: &ModuleEnv<'_>,
    generic_ty_params: &GenericTyParams,
    generic_eff_params: Option<&GenericEffParams>,
    holes: &mut Holes,
    modules_used: &mut FxHashSet<ModuleId>,
) -> Result<Vec<Type>, InternalCompilationError> {
    args.iter()
        .map(|(ty, ty_span)| {
            ty.desugar_in(
                *ty_span,
                false,
                env,
                generic_ty_params,
                generic_eff_params,
                holes,
                modules_used,
            )
        })
        .collect()
}

fn desugar_effect_arguments(
    args: &[ast::PEffect],
    generic_eff_params: Option<&GenericEffParams>,
) -> Result<Vec<EffType>, InternalCompilationError> {
    args.iter()
        .map(|effect| {
            desugar_fn_effects(
                &ast::PFnEffects::Explicit(vec![*effect]),
                generic_eff_params,
            )
        })
        .collect()
}

fn expect_type_argument_count(
    expected: usize,
    expected_span: Location,
    got: usize,
    got_span: Location,
) -> Result<(), InternalCompilationError> {
    if expected == got {
        Ok(())
    } else {
        Err(internal_compilation_error!(WrongNumberOfArguments {
            expected,
            expected_span,
            got,
            got_span,
        }))
    }
}

fn path_last_name(path: &ast::Path) -> Ustr {
    path.segments
        .last()
        .map_or_else(|| ustr(""), |(name, _)| *name)
}

fn expect_effect_argument_count(
    path: &ast::Path,
    expected: usize,
    expected_span: Location,
    got: usize,
    got_span: Location,
) -> Result<(), InternalCompilationError> {
    if expected == got {
        Ok(())
    } else {
        Err(internal_compilation_error!(WrongNumberOfEffectArguments {
            type_name: path_last_name(path),
            expected,
            expected_span,
            got,
            got_span,
            function_type_span: None,
        }))
    }
}

/// The last type argument and the effects after it, up to the closing `>`, if that argument is a
/// function type without parentheses of its own: its author may have meant the effects for the
/// function, and wrapping that text in parentheses gives them to it.
fn function_type_with_effects_span(
    args: &[ast::TypeSpan<Parsed>],
    span: Location,
) -> Option<Location> {
    let (ast::PType::Function(function), arg_span) = args.last()? else {
        return None;
    };
    // Parentheses around the function type would end the argument after its return type.
    (arg_span.end_usize() == function.ret.1.end_usize()).then(|| {
        Location::new_usize(
            arg_span.start_usize(),
            span.end_usize().saturating_sub(1),
            span.source_id(),
        )
    })
}

/// Point an error about too many effect arguments given by the application of `args` at `span` at
/// the function type they may be meant for. An error of a nested application keeps its own hint.
fn with_function_type_hint(
    error: InternalCompilationError,
    args: &[ast::TypeSpan<Parsed>],
    span: Location,
) -> InternalCompilationError {
    match error.into_inner() {
        CompilationErrorImpl::WrongNumberOfEffectArguments {
            type_name,
            expected,
            expected_span,
            got,
            got_span,
            ..
        } if got > expected && got_span == span => {
            internal_compilation_error!(WrongNumberOfEffectArguments {
                type_name,
                expected,
                expected_span,
                got,
                got_span,
                function_type_span: function_type_with_effects_span(args, span),
            })
        }
        error => InternalCompilationError::new(error),
    }
}

fn desugar_resolved_type_without_args(
    resolved: ResolvedTypePath,
    path: &ast::Path,
    span: Location,
    env: &ModuleEnv<'_>,
) -> Result<Type, InternalCompilationError> {
    match resolved {
        ResolvedTypePath::Alias(entry) => {
            expect_type_argument_count(entry.param_count(), path.span().unwrap_or(span), 0, span)?;
            Ok(entry.ty)
        }
        ResolvedTypePath::TypeDef(type_def) => {
            expect_type_argument_count(
                env.type_def_param_names(type_def).len(),
                env.type_def_span(type_def),
                0,
                span,
            )?;
            expect_effect_argument_count(
                path,
                env.type_def_effect_param_count(type_def),
                env.type_def_span(type_def),
                0,
                span,
            )?;
            Ok(Type::named(type_def, Vec::new()))
        }
        ResolvedTypePath::BareNative(bare) => Ok(Type::native_type(NativeType::new(bare, vec![]))),
    }
}

fn desugar_resolved_type_with_args(
    resolved: ResolvedTypePath,
    path: &ast::Path,
    args: Vec<Type>,
    effect_args: Vec<EffType>,
    span: Location,
    env: &ModuleEnv<'_>,
    graph: Option<&mut Vec<TypeKind>>,
) -> Result<Type, InternalCompilationError> {
    match resolved {
        ResolvedTypePath::Alias(entry) => {
            expect_type_argument_count(
                entry.param_count(),
                path.span().unwrap_or(span),
                args.len(),
                span,
            )?;
            expect_effect_argument_count(
                path,
                0,
                path.span().unwrap_or(span),
                effect_args.len(),
                span,
            )?;
            let ty_subst = (0..entry.ty_var_count)
                .map(TypeVar::new)
                .zip(args)
                .collect();
            let subst = (ty_subst, EffectsInstSubst::default());
            Ok(if let Some(graph) = graph {
                instantiate_type_in_graph(entry.ty, &subst, graph)
            } else {
                instantiate_type(entry.ty, &subst)
            })
        }
        ResolvedTypePath::TypeDef(type_def) => {
            expect_type_argument_count(
                env.type_def_param_names(type_def).len(),
                env.type_def_span(type_def),
                args.len(),
                span,
            )?;
            let effect_param_count = env.type_def_effect_param_count(type_def);
            expect_effect_argument_count(
                path,
                effect_param_count,
                env.type_def_span(type_def),
                effect_args.len(),
                span,
            )?;
            Ok(store_type_kind(
                TypeKind::Named(NamedType {
                    def: type_def,
                    params: args,
                    effect_params: effect_args,
                }),
                graph,
            ))
        }
        ResolvedTypePath::BareNative(bare) => {
            expect_effect_argument_count(
                path,
                0,
                path.span().unwrap_or(span),
                effect_args.len(),
                span,
            )?;
            Ok(store_type_kind(
                TypeKind::Native(b(NativeType::new(bare, args))),
                graph,
            ))
        }
    }
}

/// The module-level functions and subscripts that impl methods may name, as nodes of the module
/// implementation graph.
pub(crate) struct ModuleImplementationNames<'a> {
    pub(crate) functions: &'a FnMap,
    pub(crate) subscripts: &'a SubscriptMap,
    pub(crate) projection_subscripts: &'a SubscriptMap,
}

impl PTraitImpl {
    /// Desugar the impl, also returning the nodes of the module implementation graph that its
    /// methods name.
    pub(crate) fn desugar(
        self,
        module_names: &ModuleImplementationNames<'_>,
        env: &ModuleEnv<'_>,
        parsed_arena: &PExprArena,
        desugared_arena: &mut DExprArena,
        modules_used: &mut FxHashSet<ModuleId>,
    ) -> Result<(DTraitImpl, Vec<usize>), InternalCompilationError> {
        let generic_ty_params = if self.generic_params.is_empty() {
            self.for_trait
                .as_ref()
                .map(|for_trait| collect_trait_impl_generic_ty_params(for_trait, env))
                .transpose()?
                .unwrap_or_default()
        } else {
            extend_generic_ty_params(
                &GenericTyParams::default(),
                self.generic_params.type_params(),
                GenericParamsOwner::TraitImpl {
                    trait_name: self.trait_name.0,
                },
            )?
        };
        let generic_eff_params = extend_generic_eff_params(
            &GenericEffParams::default(),
            self.generic_params.effect_params(),
            GenericParamsOwner::TraitImpl {
                trait_name: self.trait_name.0,
            },
        )?;
        // Sibling methods take nodes `0..method_count` and shadow module functions, whose nodes
        // follow.
        let method_count = self.functions.len();
        let offset = |nodes: &Vec<usize>| {
            nodes
                .iter()
                .map(|node| node + method_count)
                .collect::<Vec<_>>()
        };
        let mut fn_map = module_names
            .functions
            .iter()
            .map(|(name, node)| (*name, node + method_count))
            .collect::<FxHashMap<_, _>>();
        fn_map.extend(
            self.functions
                .iter()
                .enumerate()
                .map(|(index, func)| (func.name.0, index)),
        );
        let subscript_map = module_names
            .subscripts
            .iter()
            .map(|(name, nodes)| (*name, offset(nodes)))
            .collect::<FxHashMap<_, _>>();
        let projection_subscript_map = module_names
            .projection_subscripts
            .iter()
            .map(|(name, nodes)| (*name, offset(nodes)))
            .collect::<FxHashMap<_, _>>();
        let (functions, mut fn_dep_graph): (_, Vec<DepGraphNode>) = process_results(
            self.functions.into_iter().map(|f| {
                f.desugar_with_ty_and_eff_params(
                    &fn_map,
                    &subscript_map,
                    &projection_subscript_map,
                    env,
                    &generic_ty_params,
                    &generic_eff_params,
                    parsed_arena,
                    desugared_arena,
                    modules_used,
                )
            }),
            |iter| iter.unzip(),
        )?;
        let mut module_nodes = FxHashSet::default();
        for node in &mut fn_dep_graph {
            node.0.retain(|&index| {
                if index < method_count {
                    true
                } else {
                    module_nodes.insert(index - method_count);
                    false
                }
            });
        }
        let mut module_nodes = module_nodes.into_iter().collect::<Vec<_>>();
        module_nodes.sort_unstable();
        let sccs = find_strongly_connected_components(&fn_dep_graph);
        let function_sccs =
            local_function_sccs(&fn_dep_graph, topological_sort_sccs(&fn_dep_graph, &sccs));
        let for_trait = self
            .for_trait
            .map(|for_trait| {
                desugar_trait_impl_for(
                    for_trait,
                    self.trait_name,
                    &generic_ty_params,
                    &generic_eff_params,
                    env,
                    modules_used,
                )
            })
            .transpose()?;
        let mut next_effect_var = implicit_effect_var(Some(&generic_eff_params)).name() + 1;
        let where_clause = desugar_type_constraints_with_next_effect_var(
            &self.where_clause,
            true,
            &generic_ty_params,
            Some(&generic_eff_params),
            &mut next_effect_var,
            env,
            modules_used,
        )?;
        let implicit_type_params = if self.generic_params.is_empty() {
            let params = generic_ty_params.iter().sorted_by_key(|(_, var)| **var);
            params.map(|(name, _)| *name).collect()
        } else {
            vec![]
        };
        Ok((
            DTraitImpl {
                span: self.span,
                generic_params: self.generic_params,
                implicit_type_params,
                trait_name: self.trait_name,
                for_trait,
                where_clause,
                where_kind: self.where_kind,
                where_span: self.where_span,
                associated_consts: self.associated_consts,
                functions,
                function_sccs,
                keyword_span: self.keyword_span,
                header_span: self.header_span,
            },
            module_nodes,
        ))
    }
}

fn local_function_sccs(fn_dep_graph: &[DepGraphNode], sccs: Vec<Vec<usize>>) -> FnSccs {
    sccs.into_iter()
        .map(|functions| {
            let recursive = functions.len() > 1
                || functions
                    .first()
                    .is_some_and(|index| fn_dep_graph[*index].0.contains(index));
            ast::FunctionScc {
                functions: functions
                    .into_iter()
                    .map(ast::FunctionAstIndex::new)
                    .collect(),
                recursive,
            }
        })
        .collect()
}

fn record_module_use(module_id: Option<ModuleId>, modules_used: &mut FxHashSet<ModuleId>) {
    if let Some(module_id) = module_id {
        modules_used.insert(module_id);
    }
}

#[cfg(test)]
mod recursive_alias_tests {
    use super::*;
    use crate::{
        CompilerSession, module::Path, std::buffer::buffer_bare_native_type,
        types::type_inference::unify::UnifiedTypeInference,
    };

    fn finish_roots(root_count: usize, roots: &[Type]) {
        let session = CompilerSession::new();
        let env = session.module_env();
        let mut modules_used = FxHashSet::default();
        let aliases = FxHashMap::default();
        let type_defs = FxHashMap::default();
        RecursiveTypeBuilder::new(root_count, &env, &mut modules_used, &aliases, &type_defs)
            .finish(roots);
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "recursive alias root count mismatch")]
    fn recursive_alias_finish_rejects_missing_root() {
        finish_roots(2, &[Type::new_local(0)]);
    }

    #[test]
    #[should_panic(expected = "cycle in recursive alias root forwarding")]
    fn recursive_alias_finish_rejects_forwarding_cycle() {
        finish_roots(2, &[Type::new_local(1), Type::new_local(0)]);
    }

    fn compile_aliases(source: &str, names: &[&str]) -> Vec<Type> {
        let mut session = CompilerSession::new();
        let output = session
            .compile(
                source,
                "recursive_alias",
                Path::single_str("recursive_alias"),
            )
            .unwrap();
        let module = session.expect_fresh_module(output.module_id);
        names
            .iter()
            .map(|name| module.get_type_alias(ustr(name)).unwrap().ty)
            .collect()
    }

    fn variant_payload(ty: Type, name: &str) -> Type {
        ty.data()
            .as_variant()
            .unwrap()
            .iter()
            .find(|(tag, _)| *tag == ustr(name))
            .unwrap()
            .1
    }

    fn next_fields(ty: Type) -> Vec<Type> {
        variant_payload(ty, "Next")
            .data()
            .as_tuple()
            .unwrap()
            .clone()
    }

    #[test]
    fn recursive_alias_named_argument_points_to_variant() {
        let root = compile_aliases(
            "struct Box<T>(T)
             type Recursive<T> = Done | Next(Box<Recursive<T>>, T);",
            &["Recursive"],
        )[0];
        let fields = next_fields(root);
        let boxed = fields[0].data().as_named().unwrap().clone();
        assert_eq!(boxed.params, vec![root]);
        assert_eq!(fields[1], Type::variable_id(0));
    }

    #[test]
    fn recursive_alias_array_element_points_to_variant() {
        let root = compile_aliases("type Tree<T> = Done | Next([Tree<T>], T);", &["Tree"])[0];
        let fields = next_fields(root);
        assert_eq!(fields[0].data().as_named().unwrap().params, vec![root]);
    }

    #[test]
    fn recursive_alias_native_argument_points_to_variant() {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let mut graph = vec![TypeKind::Never];
        // Native generic types are supplied by the host. Exercise the resolved
        // constructor with a recursive argument without relying on std visibility.
        let native = desugar_resolved_type_with_args(
            ResolvedTypePath::BareNative(buffer_bare_native_type()),
            &ast::Path::single_str("Buffer", span),
            vec![Type::new_local(0)],
            vec![],
            span,
            &session.module_env(),
            Some(&mut graph),
        )
        .unwrap();
        graph[0] = TypeKind::Variant(vec![(ustr("Done"), Type::unit()), (ustr("Next"), native)]);
        let root = store_types(&graph)[0];
        assert_eq!(
            variant_payload(root, "Next")
                .data()
                .as_native()
                .unwrap()
                .arguments,
            vec![root]
        );
    }

    #[test]
    fn recursive_alias_instantiates_structural_alias_in_its_graph() {
        let root = compile_aliases(
            "type Pair<T> = { first: T, second: T };
             type Tree<T> = Done | Next(Pair<Tree<T>>, T);",
            &["Tree"],
        )[0];
        let fields = next_fields(root);
        assert_eq!(
            *fields[0].data().as_record().unwrap(),
            vec![(ustr("first"), root), (ustr("second"), root)]
        );
    }

    #[test]
    fn recursive_alias_instantiates_recursive_alias_in_its_graph() {
        let root = compile_aliases(
            "type List<T> = Nil | Cons(T, List<T>);
             type Tree<T> = Done | Next(List<Tree<T>>, T);",
            &["Tree"],
        )[0];
        let list = next_fields(root)[0];
        assert_eq!(
            *variant_payload(list, "Cons").data().as_tuple().unwrap(),
            vec![root, list]
        );
    }

    #[test]
    fn recursive_alias_application_at_root_keeps_mutual_links() {
        let types = compile_aliases(
            "struct Box<T>(T)
             type A<T> = Box<B<T>>;
             type B<T> = Done | Next(A<T>, T);",
            &["A", "B"],
        );
        let [a, b] = types[..] else { unreachable!() };
        assert_eq!(a.data().as_named().unwrap().params, vec![b]);
        assert_eq!(next_fields(b), vec![a, Type::variable_id(0)]);
    }

    #[test]
    fn recursive_alias_forwarding_roots_keep_mutual_links() {
        let types = compile_aliases(
            "type Identity<T> = T;
             type A<T> = Identity<B<T>>;
             type B<T> = C<T>;
             type C<T> = Done | Next(A<T>, T);",
            &["A", "B", "C"],
        );
        assert_eq!(types, vec![types[0]; 3]);
        assert_eq!(next_fields(types[0]), vec![types[0], Type::variable_id(0)]);
    }

    #[test]
    fn recursive_alias_duplicate_array_identity() {
        let duplicated = compile_aliases("type Tree = Done | Next([Tree], [Tree]);", &["Tree"])[0];
        let shared = store_types(&[
            TypeKind::Variant(vec![
                (ustr("Done"), Type::unit()),
                (ustr("Next"), Type::new_local(1)),
            ]),
            TypeKind::Tuple(vec![Type::new_local(2), Type::new_local(2)]),
            TypeKind::Named(NamedType {
                def: array_type_def(),
                params: vec![Type::new_local(0)],
                effect_params: vec![],
            }),
        ])[0];
        let span = Location::new_synthesized();
        let mut inference = UnifiedTypeInference::default();
        inference
            .unify_sub_type(duplicated, span, shared, span)
            .unwrap();
        inference
            .unify_sub_type(shared, span, duplicated, span)
            .unwrap();
        assert_eq!(duplicated, shared);
    }

    #[test]
    fn recursive_alias_duplicate_list_identity() {
        let duplicated = compile_aliases(
            "type List<T> = Nil | Cons(T, List<T>);
             type Tree = Done | Next(List<Tree>, List<Tree>);",
            &["Tree"],
        )[0];
        let shared = store_types(&[
            TypeKind::Variant(vec![
                (ustr("Done"), Type::unit()),
                (ustr("Next"), Type::new_local(1)),
            ]),
            TypeKind::Tuple(vec![Type::new_local(2), Type::new_local(2)]),
            TypeKind::Variant(vec![
                (ustr("Nil"), Type::unit()),
                (ustr("Cons"), Type::new_local(3)),
            ]),
            TypeKind::Tuple(vec![Type::new_local(0), Type::new_local(2)]),
        ])[0];
        let span = Location::new_synthesized();
        let mut inference = UnifiedTypeInference::default();
        inference
            .unify_sub_type(duplicated, span, shared, span)
            .unwrap();
        inference
            .unify_sub_type(shared, span, duplicated, span)
            .unwrap();
        assert_eq!(duplicated, shared);
    }

    #[test]
    fn recursive_alias_duplicate_tuple_identity() {
        let aliases = compile_aliases(
            "type List<T> = Nil | Cons(T, List<T>);
             type Pair<T> = (T, T);
             type Repeated = Done | Next((List<Repeated>, List<Repeated>));
             type Shared = Done | Next(Pair<List<Shared>>);",
            &["Repeated", "Shared"],
        );
        assert_eq!(aliases[0], aliases[1]);
    }

    #[test]
    fn recursive_alias_distinguishes_tuple_payload_nesting() {
        let aliases = compile_aliases(
            "type List<T> = Nil | Cons(T, List<T>);
             type Pair<T> = (T, T);
             type Repeated = Done | Next(List<Repeated>, List<Repeated>);
             type Shared = Done | Next(Pair<List<Shared>>);",
            &["Repeated", "Shared"],
        );
        assert_ne!(aliases[0], aliases[1]);
    }
}

#[derive(Clone, Copy)]
enum TraitConstraintBindingKind {
    Input,
    /// Outputs, which may be `_` if `holes_allowed`.
    Output {
        holes_allowed: bool,
    },
}

fn hole_not_allowed(trait_name: &ast::Path, span: Location) -> InternalCompilationError {
    internal_compilation_error!(InvalidTraitConstraint {
        trait_name: trait_name.to_string(),
        kind: InvalidTraitConstraintKind::HoleNotAllowed,
        span,
    })
}

fn desugar_named_type_bindings<T>(
    expected_names: &[Ustr],
    bindings: Vec<(UstrSpan, T)>,
    binding_kind: TraitConstraintBindingKind,
    trait_name: &ast::Path,
    span: Location,
) -> Result<Vec<T>, InternalCompilationError> {
    let mut positions = FxHashMap::default();
    for (index, name) in expected_names.iter().copied().enumerate() {
        positions.insert(name, index);
    }

    let mut ordered = (0..expected_names.len()).map(|_| None).collect::<Vec<_>>();
    for (binding_name, ty) in bindings {
        let Some(&index) = positions.get(&binding_name.0) else {
            let name = binding_name.0;
            return Err(internal_compilation_error!(InvalidTraitConstraint {
                trait_name: trait_name.to_string(),
                kind: match binding_kind {
                    TraitConstraintBindingKind::Input => {
                        InvalidTraitConstraintKind::UnknownInputBinding { name }
                    }
                    TraitConstraintBindingKind::Output { .. } => {
                        InvalidTraitConstraintKind::UnknownOutputBinding { name }
                    }
                },
                span: binding_name.1,
            }));
        };
        if ordered[index].is_some() {
            let name = binding_name.0;
            return Err(internal_compilation_error!(InvalidTraitConstraint {
                trait_name: trait_name.to_string(),
                kind: match binding_kind {
                    TraitConstraintBindingKind::Input => {
                        InvalidTraitConstraintKind::DuplicateInputBinding { name }
                    }
                    TraitConstraintBindingKind::Output { .. } => {
                        InvalidTraitConstraintKind::DuplicateOutputBinding { name }
                    }
                },
                span: binding_name.1,
            }));
        }
        ordered[index] = Some(ty);
    }

    let missing = expected_names
        .iter()
        .enumerate()
        .filter_map(|(index, name)| ordered[index].is_none().then_some(name.to_string()))
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        let names = missing.iter().map(|name| ustr(name)).collect();
        return Err(internal_compilation_error!(InvalidTraitConstraint {
            trait_name: trait_name.to_string(),
            kind: match binding_kind {
                TraitConstraintBindingKind::Input => {
                    InvalidTraitConstraintKind::MissingInputBindings { names }
                }
                TraitConstraintBindingKind::Output { holes_allowed } => {
                    InvalidTraitConstraintKind::MissingOutputBindings {
                        names,
                        holes_allowed,
                    }
                }
            },
            span,
        }));
    }

    Ok(ordered
        .into_iter()
        .map(|ty| ty.expect("missing bindings already checked"))
        .collect())
}

fn desugar_named_effect_bindings(
    expected_names: &[Ustr],
    bindings: Vec<(UstrSpan, EffType)>,
    trait_name: &ast::Path,
    span: Location,
) -> Result<Vec<EffType>, InternalCompilationError> {
    let mut positions = FxHashMap::default();
    for (index, name) in expected_names.iter().copied().enumerate() {
        positions.insert(name, index);
    }

    let mut ordered = (0..expected_names.len()).map(|_| None).collect::<Vec<_>>();
    for (binding_name, eff) in bindings {
        let Some(&index) = positions.get(&binding_name.0) else {
            let name = binding_name.0;
            return Err(internal_compilation_error!(InvalidTraitConstraint {
                trait_name: trait_name.to_string(),
                kind: InvalidTraitConstraintKind::UnknownOutputEffectBinding { name },
                span: binding_name.1,
            }));
        };
        if ordered[index].is_some() {
            let name = binding_name.0;
            return Err(internal_compilation_error!(InvalidTraitConstraint {
                trait_name: trait_name.to_string(),
                kind: InvalidTraitConstraintKind::DuplicateOutputEffectBinding { name },
                span: binding_name.1,
            }));
        }
        ordered[index] = Some(eff);
    }

    let missing = expected_names
        .iter()
        .enumerate()
        .filter_map(|(index, name)| ordered[index].is_none().then_some(name.to_string()))
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        let names = missing.iter().map(|name| ustr(name)).collect();
        return Err(internal_compilation_error!(InvalidTraitConstraint {
            trait_name: trait_name.to_string(),
            kind: InvalidTraitConstraintKind::MissingOutputEffectBindings { names },
            span,
        }));
    }

    Ok(ordered
        .into_iter()
        .map(|eff| eff.expect("missing bindings already checked"))
        .collect())
}
