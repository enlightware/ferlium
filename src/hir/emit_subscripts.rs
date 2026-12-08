// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use crate::{
    Location, Modules,
    ast::{self, DMutType},
    compiler::error::{
        InternalCompilationError, InvalidSubscriptDefinitionKind, SubscriptDefinitionSubject,
    },
    internal_compilation_error,
    module::{
        LocalFunctionId, LocalSubscriptId, Module, ModuleEnv, ProjectionKey, ProjectionOrigin,
        SubscriptDefinition as ModuleSubscriptDefinition, SubscriptMember as ModuleSubscriptMember,
        SubscriptMemberFunctionKind, SubscriptMemberKind, TypeDefId, Visibility, YieldProvenance,
        id::Id,
    },
    types::r#type::{SubscriptArgType, Type, TypeKind},
};

pub(super) fn predeclare_subscripts(
    output: &mut Module,
    source: &ast::DModule,
    others: &Modules,
) -> Result<Vec<LocalSubscriptId>, InternalCompilationError> {
    let mut ids = Vec::with_capacity(source.subscripts.len());
    for subscript in &source.subscripts {
        validate_subscript_members(subscript)?;
        if let Some(key) = projection_key_for_subscript(output, others, subscript)? {
            if output.get_projection_subscript(key).is_some() {
                return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                    subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
                    kind: InvalidSubscriptDefinitionKind::DuplicateProjection,
                    span: subscript.name.1,
                }));
            }
            ids.push(add_empty_projection_subscript_bundle(output, subscript)?);
            let id = *ids.last().expect("just pushed subscript id");
            output.add_projection_subscript(
                key,
                id,
                subscript.visibility,
                ProjectionOrigin::Explicit,
            );
        } else {
            ids.push(add_empty_subscript_bundle(output, subscript)?);
        }
    }
    Ok(ids)
}

fn validate_subscript_members(
    subscript: &ast::DSubscriptDefinition,
) -> Result<(), InternalCompilationError> {
    if subscript.members.is_empty() {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
            kind: InvalidSubscriptDefinitionKind::EmptyBundle,
            span: subscript.span,
        }));
    }

    let mut ref_member_seen = false;
    let mut mut_member_seen = false;
    for member in &subscript.members {
        if member.mode.ref_member && member.mode.mut_member && subscript.members.len() > 1 {
            return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
                kind: InvalidSubscriptDefinitionKind::SharedMemberCombinedWithSeparateMembers,
                span: member.span,
            }));
        }
        if member.mode.ref_member {
            if ref_member_seen {
                return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                    subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
                    kind: InvalidSubscriptDefinitionKind::DuplicateMember(SubscriptMemberKind::Ref,),
                    span: member.span,
                }));
            }
            ref_member_seen = true;
        }
        if member.mode.mut_member {
            if mut_member_seen {
                return Err(internal_compilation_error!(InvalidSubscriptDefinition {
                    subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
                    kind: InvalidSubscriptDefinitionKind::DuplicateMember(SubscriptMemberKind::Mut,),
                    span: member.span,
                }));
            }
            mut_member_seen = true;
        }
    }
    Ok(())
}

fn projection_key_for_subscript(
    output: &Module,
    others: &Modules,
    subscript: &ast::DSubscriptDefinition,
) -> Result<Option<ProjectionKey>, InternalCompilationError> {
    let Some((receiver_ty, receiver_span)) = validate_projection_receiver_binding(subscript)?
    else {
        return Ok(None);
    };
    let env = ModuleEnv::new(output, others);
    let receiver_type_def =
        validate_projection_receiver_type(env, receiver_ty, subscript, receiver_span)?;
    reject_structural_projection_conflict(env, receiver_ty, subscript.name, receiver_span)?;
    Ok(Some(ProjectionKey::nominal(
        receiver_type_def,
        subscript.name.0,
    )))
}

fn validate_projection_receiver_type(
    env: ModuleEnv<'_>,
    receiver_ty: Type,
    subscript: &ast::DSubscriptDefinition,
    receiver_span: Location,
) -> Result<TypeDefId, InternalCompilationError> {
    let field = subscript.name;
    let TypeKind::Named(named) = &*receiver_ty.data() else {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(field.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionReceiverMustBeNominal,
            span: Location::fuse([field.1, receiver_span]).unwrap_or(field.1),
        }));
    };

    if named.def.module != env.current.module_id() {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(field.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionReceiverMustBeLocal,
            span: receiver_span,
        }));
    }

    let source_params = subscript.generic_params.type_params();
    let expected_params = env.type_def_param_names(named.def).collect::<Vec<_>>();
    let expected_effect_param_count = env.type_def_effect_param_count(named.def);
    let params_match = named.params.len() == expected_params.len()
        && source_params.len() == expected_params.len()
        && named.effect_params.is_empty()
        && expected_effect_param_count == 0
        && subscript.generic_params.effect_params().is_empty()
        && named
            .params
            .iter()
            .enumerate()
            .all(|(index, ty)| match &*ty.data() {
                TypeKind::Variable(var) => {
                    var.name() as usize == index && source_params[index].0 == expected_params[index]
                }
                _ => false,
            });
    if params_match {
        return Ok(named.def);
    }
    Err(internal_compilation_error!(InvalidSubscriptDefinition {
        subject: SubscriptDefinitionSubject::Subscript(field.0),
        kind: InvalidSubscriptDefinitionKind::ProjectionReceiverGenericParametersMismatch,
        span: Location::fuse([field.1, receiver_span]).unwrap_or(field.1),
    }))
}

fn validate_projection_receiver_binding(
    subscript: &ast::DSubscriptDefinition,
) -> Result<Option<(Type, Location)>, InternalCompilationError> {
    let Some((receiver_ty, receiver_span)) = subscript.projection_receiver else {
        return Ok(None);
    };
    if subscript.args.is_empty() {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionMissingReceiverParameter,
            span: subscript.args_span,
        }));
    };
    if subscript.args.len() > 1 {
        let extra_arg = &subscript.args[1];
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionUnexpectedParameter,
            span: extra_arg.name.1,
        }));
    }
    let receiver_arg = &subscript.args[0];
    if let Some((_mut_ty, _ty, ty_span)) = receiver_arg.ty {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(subscript.name.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionReceiverParameterMustBeUntyped,
            span: ty_span,
        }));
    }
    Ok(Some((receiver_ty, receiver_span)))
}

fn reject_structural_projection_conflict(
    env: ModuleEnv<'_>,
    receiver_ty: Type,
    field: ast::UstrSpan,
    receiver_span: Location,
) -> Result<(), InternalCompilationError> {
    // The type is copied out: giving the shape its arguments may make new types.
    let Some(named) = receiver_ty.data().as_named().cloned() else {
        return Ok(());
    };
    let type_def = env.type_def(named.def);
    let shape = type_def.instantiated_shape_with_effects(&named.params, &named.effect_params);
    if shape.data().as_record().is_some_and(|record| {
        record
            .iter()
            .any(|(structural_field, _)| *structural_field == field.0)
    }) {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: SubscriptDefinitionSubject::Subscript(field.0),
            kind: InvalidSubscriptDefinitionKind::ProjectionConflictsWithStructuralField,
            span: Location::fuse([field.1, receiver_span]).unwrap_or(field.1),
        }));
    }
    Ok(())
}

fn validate_pending_subscript_signature(
    subscript: &ast::DSubscriptDefinition,
) -> Result<(), InternalCompilationError> {
    validate_projection_receiver_binding(subscript)?;
    Ok(())
}

/// The functions that a member body of `subscript` is: one, of both members for a `ref mut`
/// body, unless the members take an argument differently, as `&access` does: each member then
/// has its own function, built from the same body.
pub(super) fn subscript_member_function_kinds(
    subscript: &ast::DSubscriptDefinition,
    member: &ast::SubscriptMember<ast::Desugared>,
) -> Vec<SubscriptMemberFunctionKind> {
    let kind =
        SubscriptMemberFunctionKind::from_mode(member.mode.ref_member, member.mode.mut_member);
    if kind == SubscriptMemberFunctionKind::RefMut && subscript.members_take_args_differently() {
        vec![
            SubscriptMemberFunctionKind::Ref,
            SubscriptMemberFunctionKind::Mut,
        ]
    } else {
        vec![kind]
    }
}

/// The function of kind `kind` of the body `member` of `subscript`. An argument that the members
/// take according to the access is taken as the member of the function takes it.
pub(super) fn synthetic_subscript_member_function(
    subscript: &ast::DSubscriptDefinition,
    member: &ast::SubscriptMember<ast::Desugared>,
    kind: SubscriptMemberFunctionKind,
) -> ast::DModuleFunction {
    let member_kind = kind.passing_member();
    let mut args = subscript.args.clone();
    for (index, arg) in args.iter_mut().enumerate() {
        if !subscript.takes_by_access(index) {
            continue;
        }
        // `self` has the type of the receiver.
        let (ty, span) = match arg.ty {
            Some((_, ty, span)) => (ty, span),
            None => subscript
                .projection_receiver
                .expect("an argument taken according to the access has a type"),
        };
        let mut_ty = SubscriptArgType::access(ty).mut_ty(member_kind);
        arg.ty = Some((Some(DMutType::Mode(mut_ty)), ty, span));
    }
    ast::DModuleFunction {
        visibility: Visibility::Module,
        name: (
            format!("$subscript${}${}", subscript.name.0, kind.keyword()).into(),
            subscript.name.1,
        ),
        generic_params: subscript.generic_params.clone(),
        args,
        args_span: subscript.args_span,
        ret_ty: subscript.ret_ty,
        ret_written: subscript.ret_written,
        where_clause: subscript.where_clause.clone(),
        where_kind: subscript.where_kind,
        where_span: subscript.where_span,
        attributes: Vec::new(),
        body: member.body,
        span: member.span,
        doc: subscript.doc.clone(),
    }
}

fn add_empty_subscript_bundle(
    output: &mut Module,
    subscript: &ast::DSubscriptDefinition,
) -> Result<LocalSubscriptId, InternalCompilationError> {
    validate_pending_subscript_signature(subscript)?;
    Ok(output.add_subscript(
        subscript.name.0,
        ModuleSubscriptDefinition::pending(),
        subscript.visibility,
    ))
}

fn add_empty_projection_subscript_bundle(
    output: &mut Module,
    subscript: &ast::DSubscriptDefinition,
) -> Result<LocalSubscriptId, InternalCompilationError> {
    validate_pending_subscript_signature(subscript)?;
    Ok(output.add_subscript_anonymous(ModuleSubscriptDefinition::pending()))
}

pub(super) fn attach_subscript_member(
    output: &mut Module,
    subscript_id: LocalSubscriptId,
    function: LocalFunctionId,
    is_mut_member: bool,
    provenance: YieldProvenance,
    span: Location,
) -> Result<(), InternalCompilationError> {
    let member = ModuleSubscriptMember {
        function,
        provenance,
    };
    let subscript_name = output.get_subscript_name_by_id(subscript_id);
    let subscript = output
        .subscripts
        .get_mut(subscript_id.as_index())
        .expect("subscript id should be valid");
    let slot = if is_mut_member {
        &mut subscript.mut_member
    } else {
        &mut subscript.ref_member
    };
    if slot.is_some() {
        return Err(internal_compilation_error!(InvalidSubscriptDefinition {
            subject: subscript_name.map_or(
                SubscriptDefinitionSubject::AddressorFunction(None),
                SubscriptDefinitionSubject::Subscript,
            ),
            kind: InvalidSubscriptDefinitionKind::DuplicateAttachedMember,
            span,
        }));
    }
    *slot = Some(member);
    Ok(())
}
