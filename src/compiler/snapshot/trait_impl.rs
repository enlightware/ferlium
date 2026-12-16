// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::rc::Rc;

use ustr::ustr;

use super::{
    SnapshotError, SnapshotLiteral, SnapshotTypeGraphBuilder, SnapshotTypeId,
    function::SnapshotWrittenWhereClause, hir::SnapshotDictionaryReq, mir::SnapshotStaticEvidence,
    semantic::SnapshotConstraint,
};
use crate::{
    Location,
    module::{
        BlanketTraitImplSubKey, ConcreteTraitImplKey, DictionaryCaptureIndex,
        DictionaryEntryEvidence, GenericNames, ImplHeaderSpans, LocalFunctionId, LocalImplId,
        ModuleId, ParentAccessor, TraitId, TraitImpl, TraitImpls, build_dictionary_value,
        id::{Id, IdVec},
    },
    types::{
        effects::{EffType, Effect, EffectVar},
        r#trait::TraitAssociatedConstIndex,
        r#trait::TraitMethodIndex,
        r#type::{Type, TypeVar},
    },
};

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotConcreteKey {
    trait_id: TraitId,
    input_tys: Vec<SnapshotTypeId>,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotBlanketSubKey {
    input_tys: Vec<SnapshotTypeId>,
    ty_var_count: u32,
    eff_var_count: u32,
    constraints: Vec<SnapshotConstraint>,
}

/// A resolved parent accessor of a dictionary.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
enum SnapshotParentAccessor {
    Capture(DictionaryCaptureIndex),
    Static(SnapshotStaticEvidence),
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotTraitImpl {
    trait_id: TraitId,
    input_tys: Vec<SnapshotTypeId>,
    output_tys: Vec<SnapshotTypeId>,
    output_effs: Vec<Vec<Effect>>,
    methods: IdVec<TraitMethodIndex, LocalFunctionId>,
    associated_const_values: IdVec<TraitAssociatedConstIndex, SnapshotLiteral>,
    associated_const_getters: IdVec<TraitAssociatedConstIndex, LocalFunctionId>,
    capture_schema: Vec<SnapshotDictionaryReq>,
    entry_capture_mappings: Vec<Vec<DictionaryEntryEvidence>>,
    parents: Vec<SnapshotParentAccessor>,
    dictionary_ty: SnapshotTypeId,
    public: bool,
    source_span: Option<Location>,
    /// The generics that the source of the impl names, each with its variable.
    ty_names: Vec<(String, Option<TypeVar>)>,
    eff_names: Vec<(String, Option<EffectVar>)>,
    header: Option<SnapshotImplHeaderSpans>,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotImplHeaderSpans {
    keyword: Location,
    type_params: Vec<Location>,
    effect_params: Vec<Location>,
    where_clause: Option<SnapshotWrittenWhereClause>,
    span: Location,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SnapshotTraitImpls {
    module_id: ModuleId,
    concrete: Vec<(SnapshotConcreteKey, LocalImplId)>,
    blanket: Vec<(TraitId, SnapshotBlanketSubKey, LocalImplId)>,
    generated_value: Vec<(Vec<SnapshotTypeId>, LocalImplId)>,
    applications: Vec<(SnapshotConcreteKey, LocalImplId)>,
    data: Vec<SnapshotTraitImpl>,
}

fn capture_types(
    values: &[Type],
    graph: &mut SnapshotTypeGraphBuilder<'_>,
) -> Result<Vec<SnapshotTypeId>, SnapshotError> {
    values.iter().map(|value| graph.capture(*value)).collect()
}

fn live_type(types: &[Type], value: SnapshotTypeId) -> Result<Type, SnapshotError> {
    types
        .get(value.as_index())
        .copied()
        .ok_or(SnapshotError::InvalidTypeReference(value.as_u32()))
}

fn live_types(values: &[SnapshotTypeId], types: &[Type]) -> Result<Vec<Type>, SnapshotError> {
    values
        .iter()
        .map(|value| live_type(types, *value))
        .collect()
}

fn capture_effects(value: &EffType) -> Vec<Effect> {
    value.iter().collect()
}

fn live_effects(value: &[Effect]) -> EffType {
    value.iter().copied().collect()
}

impl SnapshotConcreteKey {
    fn capture(
        value: &ConcreteTraitImplKey,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(Self {
            trait_id: value.trait_id,
            input_tys: capture_types(&value.input_tys, graph)?,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<ConcreteTraitImplKey, SnapshotError> {
        Ok(ConcreteTraitImplKey::new(
            self.trait_id,
            live_types(&self.input_tys, types)?,
        ))
    }
}

impl SnapshotBlanketSubKey {
    fn capture(
        value: &BlanketTraitImplSubKey,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(Self {
            input_tys: capture_types(&value.input_tys, graph)?,
            ty_var_count: value.ty_var_count,
            eff_var_count: value.eff_var_count,
            constraints: value
                .constraints
                .iter()
                .map(|value| SnapshotConstraint::capture(value, graph))
                .collect::<Result<_, _>>()?,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<BlanketTraitImplSubKey, SnapshotError> {
        Ok(BlanketTraitImplSubKey {
            input_tys: live_types(&self.input_tys, types)?,
            ty_var_count: self.ty_var_count,
            eff_var_count: self.eff_var_count,
            constraints: self
                .constraints
                .iter()
                .map(|value| value.materialize(types))
                .collect::<Result<_, _>>()?,
        })
    }
}

impl SnapshotTraitImpl {
    fn capture(
        value: &TraitImpl,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(Self {
            trait_id: value.trait_id,
            input_tys: capture_types(&value.input_tys, graph)?,
            output_tys: capture_types(&value.output_tys, graph)?,
            output_effs: value.output_effs.iter().map(capture_effects).collect(),
            methods: value.methods.clone(),
            associated_const_values: value
                .associated_const_values
                .iter()
                .map(SnapshotLiteral::capture)
                .collect::<Result<_, _>>()?,
            associated_const_getters: value.associated_const_getters.clone(),
            capture_schema: value
                .dictionary_value
                .capture_schema()
                .iter()
                .map(|requirement| SnapshotDictionaryReq::capture(requirement, graph))
                .collect::<Result<_, _>>()?,
            entry_capture_mappings: value.dictionary_value.entry_capture_mappings().to_vec(),
            parents: value
                .dictionary_value
                .parents()
                .iter()
                .map(|parent| {
                    Ok(match parent {
                        ParentAccessor::Capture(index) => SnapshotParentAccessor::Capture(*index),
                        ParentAccessor::Pending(_) | ParentAccessor::Static(_) => {
                            SnapshotParentAccessor::Static(SnapshotStaticEvidence::capture_hir(
                                parent.static_evidence().expect("a static parent accessor"),
                                graph,
                            )?)
                        }
                    })
                })
                .collect::<Result<_, SnapshotError>>()?,
            dictionary_ty: graph.capture(value.dictionary_ty)?,
            public: value.public,
            source_span: value.source_span,
            ty_names: value
                .generic_names
                .tys
                .iter()
                .map(|(name, var)| (name.to_string(), *var))
                .collect(),
            eff_names: value
                .generic_names
                .effs
                .iter()
                .map(|(name, var)| (name.to_string(), *var))
                .collect(),
            header: value
                .header
                .as_ref()
                .map(|header| {
                    let where_clause = header.where_clause.as_ref();
                    Ok::<_, SnapshotError>(SnapshotImplHeaderSpans {
                        keyword: header.keyword,
                        type_params: header.type_params.clone(),
                        effect_params: header.effect_params.clone(),
                        where_clause: where_clause
                            .map(|clause| SnapshotWrittenWhereClause::capture(clause, graph))
                            .transpose()?,
                        span: header.span,
                    })
                })
                .transpose()?,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<TraitImpl, SnapshotError> {
        let associated_const_values = self
            .associated_const_values
            .iter()
            .map(SnapshotLiteral::materialize)
            .collect::<Result<IdVec<_, _>, _>>()?;
        let dictionary_value =
            build_dictionary_value(&self.methods, &self.associated_const_getters)
                .with_captures(
                    self.capture_schema
                        .iter()
                        .map(|requirement| requirement.materialize(types))
                        .collect::<Result<_, _>>()?,
                    self.entry_capture_mappings.clone(),
                )
                .with_parent_accessors(
                    self.parents
                        .iter()
                        .map(|parent| {
                            Ok(match parent {
                                SnapshotParentAccessor::Capture(index) => {
                                    ParentAccessor::Capture(*index)
                                }
                                SnapshotParentAccessor::Static(evidence) => {
                                    ParentAccessor::Static(evidence.materialize_hir(types)?)
                                }
                            })
                        })
                        .collect::<Result<_, SnapshotError>>()?,
                );
        Ok(TraitImpl {
            trait_id: self.trait_id,
            input_tys: live_types(&self.input_tys, types)?,
            output_tys: live_types(&self.output_tys, types)?,
            output_effs: self
                .output_effs
                .iter()
                .map(|value| live_effects(value))
                .collect(),
            methods: self.methods.clone(),
            associated_const_values,
            associated_const_getters: self.associated_const_getters.clone(),
            dictionary_value,
            dictionary_ty: live_type(types, self.dictionary_ty)?,
            public: self.public,
            source_span: self.source_span,
            generic_names: GenericNames {
                tys: self
                    .ty_names
                    .iter()
                    .map(|(name, var)| (ustr(name), *var))
                    .collect(),
                effs: self
                    .eff_names
                    .iter()
                    .map(|(name, var)| (ustr(name), *var))
                    .collect(),
            },
            header: self
                .header
                .as_ref()
                .map(|header| {
                    let where_clause = header.where_clause.as_ref();
                    Ok::<_, SnapshotError>(ImplHeaderSpans {
                        keyword: header.keyword,
                        type_params: header.type_params.clone(),
                        effect_params: header.effect_params.clone(),
                        where_clause: where_clause
                            .map(|clause| clause.materialize(types))
                            .transpose()?,
                        span: header.span,
                    })
                })
                .transpose()?,
        })
    }
}

impl SnapshotTraitImpls {
    pub(crate) fn capture(
        value: &TraitImpls,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        // Keep the solver's candidate traversal the same after restoring the cache.
        let concrete = value
            .concrete_key_to_id
            .iter()
            .map(|(key, id)| Ok((SnapshotConcreteKey::capture(key, graph)?, *id)))
            .collect::<Result<Vec<_>, SnapshotError>>()?;

        let blanket = value
            .blanket_key_to_id
            .iter()
            .flat_map(|(trait_id, implementations)| {
                implementations
                    .iter()
                    .map(move |(key, id)| (*trait_id, key, *id))
            })
            .map(|(trait_id, key, id)| {
                Ok((trait_id, SnapshotBlanketSubKey::capture(key, graph)?, id))
            })
            .collect::<Result<Vec<_>, SnapshotError>>()?;

        let mut generated_value = value
            .generated_value_key_to_id
            .iter()
            .map(|(key, id)| Ok((capture_types(key, graph)?, *id)))
            .collect::<Result<Vec<_>, SnapshotError>>()?;
        generated_value.sort_by_key(|(_, id)| id.as_u32());

        let mut applications = value
            .application_key_to_id
            .iter()
            .map(|(key, id)| Ok((SnapshotConcreteKey::capture(key, graph)?, *id)))
            .collect::<Result<Vec<_>, SnapshotError>>()?;
        applications.sort_by_key(|(_, id)| id.as_u32());

        Ok(Self {
            module_id: value.module_id,
            concrete,
            blanket,
            generated_value,
            applications,
            data: value
                .data
                .iter()
                .map(|value| SnapshotTraitImpl::capture(value, graph))
                .collect::<Result<_, _>>()?,
        })
    }

    pub(crate) fn materialize(&self, types: &[Type]) -> Result<TraitImpls, SnapshotError> {
        let mut value = TraitImpls::new(self.module_id);
        value.concrete_key_to_id = Rc::new(
            self.concrete
                .iter()
                .map(|(key, id)| Ok((key.materialize(types)?, *id)))
                .collect::<Result<_, SnapshotError>>()?,
        );
        for (trait_id, key, id) in &self.blanket {
            Rc::make_mut(&mut value.blanket_key_to_id)
                .entry(*trait_id)
                .or_default()
                .insert(key.materialize(types)?, *id);
        }
        value.generated_value_key_to_id = Rc::new(
            self.generated_value
                .iter()
                .map(|(key, id)| Ok((live_types(key, types)?, *id)))
                .collect::<Result<_, SnapshotError>>()?,
        );
        value.application_key_to_id = Rc::new(
            self.applications
                .iter()
                .map(|(key, id)| Ok((key.materialize(types)?, *id)))
                .collect::<Result<_, SnapshotError>>()?,
        );
        value.data = Rc::new(
            self.data
                .iter()
                .map(|value| value.materialize(types))
                .collect::<Result<_, _>>()?,
        );
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CompilerSession, compiler::snapshot::NativeTypeCatalog, types::r#type::BareNativeTypeB,
    };

    #[test]
    fn complete_std_trait_impl_tables_round_trip() {
        let session = CompilerSession::new();
        let catalog = NativeTypeCatalog::std();
        let native_name = |native: &BareNativeTypeB| catalog.canonical_name(native);
        let mut graph = SnapshotTypeGraphBuilder::new(&native_name);
        let snapshot =
            SnapshotTraitImpls::capture(&session.std_module().impls, &mut graph).unwrap();
        let graph = graph.finish().unwrap();
        let types = graph.materialize(&|name| catalog.resolve(name)).unwrap();
        let restored = snapshot.materialize(&types).unwrap();

        assert_eq!(restored.data.len(), session.std_module().impls.data.len());
        assert_eq!(
            restored.concrete_key_to_id,
            session.std_module().impls.concrete_key_to_id
        );
        assert_eq!(
            restored.blanket_key_to_id,
            session.std_module().impls.blanket_key_to_id
        );
        // Map equality ignores order, so compare iteration order explicitly.
        assert!(
            restored.concrete_key_to_id.iter().eq(session
                .std_module()
                .impls
                .concrete_key_to_id
                .iter())
        );
        let blanket_order = |impls: &TraitImpls| {
            impls
                .blanket_key_to_id
                .iter()
                .flat_map(|(trait_id, blankets)| {
                    blankets
                        .iter()
                        .map(move |(key, id)| (*trait_id, key.clone(), *id))
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(
            blanket_order(&restored),
            blanket_order(&session.std_module().impls)
        );
        for (expected, actual) in session
            .std_module()
            .impls
            .data
            .iter()
            .zip(restored.data.iter())
        {
            assert_eq!(actual.output_tys, expected.output_tys);
            assert_eq!(actual.output_effs, expected.output_effs);
            assert_eq!(actual.methods, expected.methods);
            assert_eq!(
                actual.associated_const_values,
                expected.associated_const_values
            );
            assert_eq!(actual.dictionary_ty, expected.dictionary_ty);
        }
    }
}
