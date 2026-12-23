// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use super::{
    NativeCallableCatalog, SnapshotCallableDefinition, SnapshotError, SnapshotFunctionBody,
    SnapshotTypeGraphBuilder, SnapshotTypeId, hir::SnapshotDictionaryReq,
    mir::SnapshotStaticEvidence, semantic::SnapshotConstraint,
};
use crate::{
    Location,
    hir::{
        dictionary::{EvidenceBinding, EvidenceBindingSource},
        function::ArgConvention,
    },
    module::{
        DebugLocationRange, ELocalDecl, EvidenceBindingId, ExtraParameterId, FunctionDebugInfo,
        LocalAssignmentMode, LocalDebugInfo, LocalDebugOrigin, LocalFrameSlot, LocalFunctionId,
        LocalStorage, ModuleFunction, ModuleFunctionSpans, ResolvedLocalClone, ResolvedLocalDrop,
        SubscriptId, TraitDictionaryId, WrittenType, WrittenWhereClause, id::Id,
    },
    types::{
        effects::EffectVar,
        mutability::MutType,
        r#trait::TraitParentSlotIndex,
        r#type::{Type, TypeVar},
    },
};

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotFunctionSpans {
    name: Location,
    args: Vec<(Location, Option<(Location, SnapshotWrittenType)>)>,
    args_span: Location,
    ret_ty: Option<(Location, SnapshotWrittenType)>,
    where_clause: Option<SnapshotWrittenWhereClause>,
    enclosing: Option<LocalFunctionId>,
    span: Location,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SnapshotWrittenWhereClause {
    span: Location,
    requirements: Vec<SnapshotConstraint>,
    has_hole: bool,
}

impl SnapshotWrittenWhereClause {
    pub(super) fn capture(
        value: &WrittenWhereClause,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        let requirements = value.requirements.iter();
        Ok(Self {
            span: value.span,
            requirements: requirements
                .map(|requirement| SnapshotConstraint::capture(requirement, graph))
                .collect::<Result<_, _>>()?,
            has_hole: value.has_hole,
        })
    }

    pub(super) fn materialize(&self, types: &[Type]) -> Result<WrittenWhereClause, SnapshotError> {
        let requirements = self.requirements.iter();
        Ok(WrittenWhereClause {
            span: self.span,
            requirements: requirements
                .map(|requirement| requirement.materialize(types))
                .collect::<Result<_, _>>()?,
            has_hole: self.has_hole,
        })
    }
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotWrittenType {
    ty: SnapshotTypeId,
    has_hole: bool,
    first_type_hole: TypeVar,
    first_effect_hole: EffectVar,
}

impl SnapshotWrittenType {
    fn capture(
        (span, value): &(Location, WrittenType),
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<(Location, Self), SnapshotError> {
        let written = Self {
            ty: graph.capture(value.ty)?,
            has_hole: value.has_hole,
            first_type_hole: value.first_type_hole,
            first_effect_hole: value.first_effect_hole,
        };
        Ok((*span, written))
    }

    fn materialize(
        (span, written): &(Location, Self),
        types: &[Type],
    ) -> Result<(Location, WrittenType), SnapshotError> {
        let value = WrittenType {
            ty: live_ty(types, written.ty)?,
            has_hole: written.has_hole,
            first_type_hole: written.first_type_hole,
            first_effect_hole: written.first_effect_hole,
        };
        Ok((*span, value))
    }
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
enum SnapshotLocalStorage {
    NonOwning,
    Owned { drop: ResolvedLocalDrop },
    Accessor,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotLocalDecl {
    name: (String, Location),
    mut_ty: MutType,
    ty: SnapshotTypeId,
    ty_span: Option<(Location, SnapshotWrittenType)>,
    scope: Location,
    storage: SnapshotLocalStorage,
    slot: LocalFrameSlot,
    assignment_mode: LocalAssignmentMode,
    clone: Option<ResolvedLocalClone>,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotLocalDebugInfo {
    name: String,
    name_span: Location,
    ty: SnapshotTypeId,
    origin: LocalDebugOrigin,
    locations: Vec<DebugLocationRange>,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotFunctionDebugInfo {
    locals: Vec<SnapshotLocalDebugInfo>,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
struct SnapshotEvidenceBinding {
    requirement: SnapshotDictionaryReq,
    source: SnapshotEvidenceBindingSource,
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
enum SnapshotEvidenceBindingSource {
    Parameter(ExtraParameterId),
    Static(SnapshotStaticEvidence),
    ConstructedDictionary {
        definition: TraitDictionaryId,
        captures: Vec<EvidenceBindingId>,
    },
    ConstructedSubscript {
        definition: SubscriptId,
        captures: Vec<EvidenceBindingId>,
    },
    Parent {
        dictionary: EvidenceBindingId,
        index: TraitParentSlotIndex,
    },
}

impl SnapshotEvidenceBindingSource {
    fn capture(
        value: &EvidenceBindingSource,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(match value {
            EvidenceBindingSource::Parameter(id) => Self::Parameter(*id),
            EvidenceBindingSource::Static(evidence) => {
                Self::Static(SnapshotStaticEvidence::capture_hir(evidence, graph)?)
            }
            EvidenceBindingSource::ConstructedDictionary {
                definition,
                captures,
            } => Self::ConstructedDictionary {
                definition: *definition,
                captures: captures.clone(),
            },
            EvidenceBindingSource::ConstructedSubscript {
                definition,
                captures,
            } => Self::ConstructedSubscript {
                definition: *definition,
                captures: captures.clone(),
            },
            EvidenceBindingSource::Parent { dictionary, index } => Self::Parent {
                dictionary: *dictionary,
                index: *index,
            },
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<EvidenceBindingSource, SnapshotError> {
        Ok(match self {
            Self::Parameter(id) => EvidenceBindingSource::Parameter(*id),
            Self::Static(evidence) => {
                EvidenceBindingSource::Static(evidence.materialize_hir(types)?)
            }
            Self::ConstructedDictionary {
                definition,
                captures,
            } => EvidenceBindingSource::ConstructedDictionary {
                definition: *definition,
                captures: captures.clone(),
            },
            Self::ConstructedSubscript {
                definition,
                captures,
            } => EvidenceBindingSource::ConstructedSubscript {
                definition: *definition,
                captures: captures.clone(),
            },
            Self::Parent { dictionary, index } => EvidenceBindingSource::Parent {
                dictionary: *dictionary,
                index: *index,
            },
        })
    }
}

/// Finalized function metadata plus a reconstructible script/native/structural body reference.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SnapshotModuleFunction {
    definition: SnapshotCallableDefinition,
    body: SnapshotFunctionBody,
    parameter_passing: Vec<ArgConvention>,
    evidence_bindings: Vec<SnapshotEvidenceBinding>,
    spans: Option<SnapshotFunctionSpans>,
    locals: Vec<SnapshotLocalDecl>,
    debug_info: SnapshotFunctionDebugInfo,
}

fn live_ty(types: &[Type], id: SnapshotTypeId) -> Result<Type, SnapshotError> {
    types
        .get(id.as_index())
        .copied()
        .ok_or(SnapshotError::InvalidTypeReference(id.as_u32()))
}

impl SnapshotFunctionSpans {
    fn capture(
        value: &ModuleFunctionSpans,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        let where_clause = value.where_clause.as_ref();
        let where_clause = where_clause
            .map(|clause| SnapshotWrittenWhereClause::capture(clause, graph))
            .transpose()?;
        let args = value
            .args
            .iter()
            .map(|(name, written)| {
                let written = written
                    .as_ref()
                    .map(|written| SnapshotWrittenType::capture(written, graph))
                    .transpose()?;
                Ok((*name, written))
            })
            .collect::<Result<_, SnapshotError>>()?;
        let ret_ty = value
            .ret_ty
            .as_ref()
            .map(|written| SnapshotWrittenType::capture(written, graph))
            .transpose()?;
        Ok(Self {
            name: value.name,
            args,
            args_span: value.args_span,
            ret_ty,
            where_clause,
            enclosing: value.enclosing,
            span: value.span,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<ModuleFunctionSpans, SnapshotError> {
        let where_clause = self.where_clause.as_ref();
        let where_clause = where_clause
            .map(|clause| clause.materialize(types))
            .transpose()?;
        let args = self
            .args
            .iter()
            .map(|(name, written)| {
                let written = written
                    .as_ref()
                    .map(|written| SnapshotWrittenType::materialize(written, types))
                    .transpose()?;
                Ok((*name, written))
            })
            .collect::<Result<_, SnapshotError>>()?;
        let ret_ty = self
            .ret_ty
            .as_ref()
            .map(|written| SnapshotWrittenType::materialize(written, types))
            .transpose()?;
        Ok(ModuleFunctionSpans {
            name: self.name,
            args,
            args_span: self.args_span,
            ret_ty,
            where_clause,
            enclosing: self.enclosing,
            span: self.span,
        })
    }
}

impl SnapshotLocalDecl {
    fn capture(
        value: &ELocalDecl,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        let storage = match value.storage {
            LocalStorage::NonOwning => SnapshotLocalStorage::NonOwning,
            LocalStorage::Accessor => SnapshotLocalStorage::Accessor,
            LocalStorage::Owned { drop } => SnapshotLocalStorage::Owned { drop },
            LocalStorage::Deferred(value) => match value {},
        };
        Ok(Self {
            name: (value.name.0.to_string(), value.name.1),
            mut_ty: value.mut_ty,
            ty: graph.capture(value.ty)?,
            ty_span: value
                .ty_span
                .as_ref()
                .map(|written| SnapshotWrittenType::capture(written, graph))
                .transpose()?,
            scope: value.scope,
            storage,
            slot: value.slot,
            assignment_mode: value.assignment_mode,
            clone: value.clone,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<ELocalDecl, SnapshotError> {
        Ok(ELocalDecl {
            name: (self.name.0.as_str().into(), self.name.1),
            mut_ty: self.mut_ty,
            ty: live_ty(types, self.ty)?,
            ty_span: self
                .ty_span
                .as_ref()
                .map(|written| SnapshotWrittenType::materialize(written, types))
                .transpose()?,
            scope: self.scope,
            storage: match self.storage {
                SnapshotLocalStorage::NonOwning => LocalStorage::NonOwning,
                SnapshotLocalStorage::Accessor => LocalStorage::Accessor,
                SnapshotLocalStorage::Owned { drop } => LocalStorage::Owned { drop },
            },
            slot: self.slot,
            assignment_mode: self.assignment_mode,
            clone: self.clone,
            viewed_value: (),
            holding: (),
        })
    }
}

impl SnapshotFunctionDebugInfo {
    fn capture(
        value: &FunctionDebugInfo,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(Self {
            locals: value
                .locals
                .iter()
                .map(|local| {
                    Ok(SnapshotLocalDebugInfo {
                        name: local.name.to_string(),
                        name_span: local.name_span,
                        ty: graph.capture(local.ty)?,
                        origin: local.origin,
                        locations: local.locations.clone(),
                    })
                })
                .collect::<Result<_, SnapshotError>>()?,
        })
    }

    fn materialize(&self, types: &[Type]) -> Result<FunctionDebugInfo, SnapshotError> {
        Ok(FunctionDebugInfo {
            locals: self
                .locals
                .iter()
                .map(|local| {
                    Ok(LocalDebugInfo {
                        name: local.name.as_str().into(),
                        name_span: local.name_span,
                        ty: live_ty(types, local.ty)?,
                        origin: local.origin,
                        locations: local.locations.clone(),
                    })
                })
                .collect::<Result<_, SnapshotError>>()?,
        })
    }
}

impl SnapshotModuleFunction {
    pub(crate) fn capture(
        value: &ModuleFunction,
        graph: &mut SnapshotTypeGraphBuilder<'_>,
    ) -> Result<Self, SnapshotError> {
        Ok(Self {
            definition: SnapshotCallableDefinition::capture(&value.definition, graph)?,
            body: SnapshotFunctionBody::capture(value)?,
            parameter_passing: value.parameter_passing.clone(),
            evidence_bindings: value
                .evidence_bindings
                .iter()
                .map(|binding| {
                    Ok(SnapshotEvidenceBinding {
                        requirement: SnapshotDictionaryReq::capture(&binding.requirement, graph)?,
                        source: SnapshotEvidenceBindingSource::capture(&binding.source, graph)?,
                    })
                })
                .collect::<Result<_, SnapshotError>>()?,
            spans: value
                .spans
                .as_ref()
                .map(|spans| SnapshotFunctionSpans::capture(spans, graph))
                .transpose()?,
            locals: value
                .locals
                .iter()
                .map(|local| SnapshotLocalDecl::capture(local, graph))
                .collect::<Result<_, _>>()?,
            debug_info: SnapshotFunctionDebugInfo::capture(&value.debug_info, graph)?,
        })
    }

    pub(crate) fn materialize(
        &self,
        types: &[Type],
        catalog: &NativeCallableCatalog,
        hir_node_count: usize,
    ) -> Result<ModuleFunction, SnapshotError> {
        let (code, origin) = self.body.materialize(catalog, hir_node_count)?;
        Ok(ModuleFunction {
            definition: self.definition.materialize(types)?,
            code,
            origin,
            parameter_passing: self.parameter_passing.clone(),
            evidence_bindings: self
                .evidence_bindings
                .iter()
                .map(|binding| {
                    Ok(EvidenceBinding {
                        requirement: binding.requirement.materialize(types)?,
                        source: binding.source.materialize(types)?,
                    })
                })
                .collect::<Result<_, SnapshotError>>()?,
            spans: self
                .spans
                .as_ref()
                .map(|spans| spans.materialize(types))
                .transpose()?,
            locals: self
                .locals
                .iter()
                .map(|local| local.materialize(types))
                .collect::<Result<_, _>>()?,
            debug_info: self.debug_info.materialize(types)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CompilerSession, compiler::snapshot::NativeTypeCatalog, types::r#type::BareNativeTypeB,
    };

    #[test]
    fn all_std_functions_round_trip_with_rebound_bodies() {
        let session = CompilerSession::new();
        let catalog = NativeTypeCatalog::std();
        let native_name = |native: &BareNativeTypeB| catalog.canonical_name(native);
        let mut graph = SnapshotTypeGraphBuilder::new(&native_name);
        let functions = session
            .std_module()
            .functions
            .iter()
            .map(|function| SnapshotModuleFunction::capture(function, &mut graph))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        let graph = graph.finish().unwrap();
        let types = graph.materialize(&|name| catalog.resolve(name)).unwrap();
        let callables =
            NativeCallableCatalog::capture_from_functions(session.std_module().functions.iter())
                .unwrap();

        for (expected, snapshot) in session.std_module().functions.iter().zip(functions) {
            let restored = snapshot
                .materialize(&types, &callables, session.std_module().hir_arena.len())
                .unwrap();
            assert_eq!(restored.origin, expected.origin);
            assert_eq!(
                restored.definition.signature(),
                expected.definition.signature()
            );
            assert_eq!(restored.parameter_passing, expected.parameter_passing);
            assert_eq!(
                restored.evidence_bindings.len(),
                expected.evidence_bindings.len()
            );
            for (restored, expected) in restored
                .evidence_bindings
                .iter()
                .zip(&expected.evidence_bindings)
            {
                assert_eq!(restored.requirement, expected.requirement);
                assert_eq!(restored.source, expected.source);
            }
            assert_eq!(restored.locals.len(), expected.locals.len());
            assert_eq!(restored.debug_info, expected.debug_info);
        }
    }
}
