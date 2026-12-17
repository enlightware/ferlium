// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

mod report;
pub use report::{Diagnostic, DiagnosticLabel};

use ustr::Ustr;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

use crate::{
    Location, SourceTable,
    ast::UstrSpan,
    compiler::{
        LintLevel, LintLevels,
        error::{CompilationError, CompilationErrorImpl, InternalCompilationError},
        session::{CompilationRevision, SourceVersion},
    },
    module::ModuleId,
};

/// Severity of a source diagnostic produced by the compiler.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DiagnosticSeverity {
    Error,
    Warning,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum NameKind {
    ImplicitVariant { suggestion: Option<UstrSpan> },
    Variant,
    Function,
    Subscript,
    Binding,
    Field,
}

/// A diagnostic collected before applying the session's lint levels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum CompilationWarning {
    UnreachableCode {
        location: Location,
    },
    NeedlessReturn {
        location: Location,
    },
    DiscardedCallResult {
        location: Location,
    },
    Capitalization {
        location: Location,
        name: Ustr,
        kind: NameKind,
    },
}

impl CompilationWarning {
    pub(crate) fn unreachable_code(location: Location) -> Self {
        Self::UnreachableCode { location }
    }

    pub(crate) fn needless_return(location: Location) -> Self {
        Self::NeedlessReturn { location }
    }

    pub(super) fn location(self) -> Location {
        match self {
            Self::UnreachableCode { location }
            | Self::NeedlessReturn { location }
            | Self::Capitalization { location, .. }
            | Self::DiscardedCallResult { location } => location,
        }
    }

    pub(super) fn report(self, severity: DiagnosticSeverity) -> Diagnostic {
        let mut report = Diagnostic::new(severity, self.location(), self.message());
        if let Self::Capitalization {
            kind:
                NameKind::ImplicitVariant {
                    suggestion: Some((candidate, definition)),
                },
            ..
        } = self
        {
            if !definition.is_synthesized() {
                report = report.context(definition, "Defined here");
            }
            report.help = Some(format!("Did you mean `{candidate}`?"));
        }
        report
    }

    fn message(self) -> String {
        match self {
            Self::UnreachableCode { .. } => "unreachable code".to_owned(),
            Self::NeedlessReturn { .. } => "needless return".to_owned(),
            Self::Capitalization { name, kind, .. } => match kind {
                NameKind::ImplicitVariant { .. } => format!(
                    "`{name}` is not in scope and is interpreted as a variant constructor (tags should start with an uppercase letter)"
                ),
                NameKind::Variant => {
                    format!("variant tag `{name}` should start with an uppercase letter")
                }
                NameKind::Function => {
                    format!("function name `{name}` should start with a lowercase letter")
                }
                NameKind::Subscript => {
                    format!("subscript name `{name}` should start with a lowercase letter")
                }
                NameKind::Binding => {
                    format!("binding `{name}` should start with a lowercase letter")
                }
                NameKind::Field => {
                    format!("field name `{name}` should start with a lowercase letter")
                }
            },
            Self::DiscardedCallResult { .. } => "discarded result of a pure call".to_owned(),
        }
    }
}

/// A source diagnostic produced by the latest compilation attempt for a module.
#[derive(Debug, Clone)]
pub struct ModuleDiagnostic {
    /// Module whose compilation produced this diagnostic.
    pub module_id: ModuleId,
    /// Source version that was compiled when this diagnostic was produced.
    pub source_version: SourceVersion,
    /// Compilation attempt that produced this diagnostic.
    pub compilation_revision: CompilationRevision,
    /// One complete report. Each label identifies its own source, possibly in another module.
    pub report: Diagnostic,
}

/// Decorate compiler warnings with the source-version and compilation-attempt metadata used by
/// incremental clients. Duplicate warnings can arise when a late HIR substitution exposes the
/// same unreachable suffix as an earlier inference check, so deduplicate them here.
pub(crate) fn diagnostics_from_warnings(
    module_id: ModuleId,
    source_version: SourceVersion,
    compilation_revision: CompilationRevision,
    levels: LintLevels,
    warnings: &[CompilationWarning],
) -> Vec<ModuleDiagnostic> {
    let mut diagnostics: Vec<_> = warnings
        .iter()
        .filter_map(|&warning| {
            let severity = match levels.level(warning) {
                LintLevel::Allow => return None,
                LintLevel::Warn => DiagnosticSeverity::Warning,
                LintLevel::Deny => DiagnosticSeverity::Error,
            };
            Some(warning.report(severity))
        })
        .collect();
    deduplicate_lints(&mut diagnostics);
    diagnostics
        .into_iter()
        .map(|report| ModuleDiagnostic {
            module_id,
            source_version,
            compilation_revision,
            report,
        })
        .collect()
}

pub(super) fn deduplicate_lints(reports: &mut Vec<Diagnostic>) {
    reports.sort_by(|a, b| {
        let x = a.primary().location;
        let y = b.primary().location;
        (x.start(), x.end(), &a.message).cmp(&(y.start(), y.end(), &b.message))
    });
    reports.dedup_by(|a, b| a.primary().location == b.primary().location && a.message == b.message);
}

pub(crate) fn diagnostics_from_error(
    module_id: ModuleId,
    source_version: SourceVersion,
    compilation_revision: CompilationRevision,
    error: &CompilationError,
    source_table: &SourceTable,
) -> Vec<ModuleDiagnostic> {
    error
        .diagnostics(source_table)
        .into_iter()
        .map(|report| ModuleDiagnostic {
            module_id,
            source_version,
            compilation_revision,
            report,
        })
        .collect()
}

/// Where to look up written generic names before the internal error's types are resolved.
/// This must be available before we can build the user-facing diagnostic.
pub(crate) fn error_origin(error: &InternalCompilationError) -> Option<Location> {
    use CompilationErrorImpl::*;
    Some(match &**error {
        CompilerLimitExceeded(error) => error.span,
        ParsingFailed(errors) => errors.first()?.1,
        DeniedLints(reports) => reports.first()?.primary().location,
        NameImportedMultipleTimes { occurrences, .. } => occurrences.first()?.span,
        ImportConflictsWithLocalDefinition {
            definition_span, ..
        } => *definition_span,
        ImportNotFound(site) => site.span,
        TypeNotFound(span)
        | TraitNotFound(span)
        | AmbiguousTraitMethod { span, .. }
        | InvalidGenericParams { span, .. }
        | InvalidTraitConstraint { span, .. }
        | InvalidTraitDefinition { span, .. }
        | UnsupportedTraitDefinition { span, .. }
        | InvalidEnumDefaultAttribute { span, .. }
        | InvalidAttribute { span, .. }
        | PrivateReprAccess {
            access_span: span, ..
        }
        | InfiniteType { span, .. }
        | InvalidRecursiveType { span, .. }
        | UnboundTypeVar { span, .. }
        | UnresolvedConstraints { span, .. }
        | PrivateRequirementInPublicContract { span, .. }
        | UndeclaredRequirement { span, .. }
        | OutputEffectNotChosen { span, .. }
        | GenericFixedByImpl { span, .. }
        | PrivateNameInPublicContract { span, .. }
        | InvalidBracesInStringFormatting { span }
        | UnboundIndexElement { span }
        | InvalidIndexReceiver { span, .. }
        | InvalidFieldCall { span, .. }
        | UndeclaredAssignment { span, .. }
        | InvalidVariantConstructor { span }
        | VariantNameConflictsWithType { span, .. }
        | ReservedName { span, .. }
        | EmptyMatchBody { span }
        | MissingMatchVariants { span, .. }
        | NonExhaustivePattern { span, .. }
        | TypeValuesCannotBeEnumerated { span, .. }
        | TraitImplForAnonymousStructuralType {
            impl_span: span, ..
        }
        | TraitImplInputRestrictsEffect {
            impl_span: span, ..
        }
        | TraitImplEffectsMismatch { fn_span: span, .. }
        | TraitImplOutputNotDetermined {
            impl_span: span, ..
        }
        | UnsafeFeatureUseNotAllowed { span, .. }
        | InvalidLoopControl { span, .. }
        | InvalidSubscriptDefinition { span, .. }
        | InvalidSubscriptUse { span, .. }
        | InvalidYield { span, .. }
        | UnsupportedSubscriptFeature { span, .. }
        | Unsupported { span, .. }
        | ReturnOutsideFunction { span }
        | CircularImportDependency { span, .. }
        | Internal { span, .. }
        | EffectNotFound { span, .. }
        | EffectVariablesCombined { span, .. }
        | AmbiguousEffectGeneric { span, .. }
        | RecursiveGroupBodyDoesNotFit { span, .. }
        | RecursiveGroupDoesNotSettle { span, .. } => *span,
        InvalidRecordField { site, .. } | InvalidRecordFieldAccess { site, .. } => site.span(),
        WrongNumberOfEffectArguments { expected_span, .. }
        | WrongNumberOfArguments { expected_span, .. } => *expected_span,
        TypeMismatch { current_span, .. } | NamedTypeMismatch { current_span, .. } => *current_span,
        MutabilityMustBe { source_span, .. }
        | InvalidEffectInclusion { source_span, .. }
        | TraitOutputEffectMismatch { source_span, .. } => *source_span,
        InvalidTupleIndex { index_span, .. } => *index_span,
        InvalidTupleProjection { expr_span, .. } => *expr_span,
        InconsistentADT { a_span, .. }
        | InconsistentPattern { a_span, .. }
        | MutablePathsOverlap { a_span, .. } => *a_span,
        NameDefinedMultipleTimes {
            first_occurrence, ..
        }
        | IdentifierBoundMoreThanOnceInAPattern {
            first_occurrence, ..
        }
        | DuplicatedLiteralPattern {
            first_occurrence, ..
        }
        | DuplicatedField {
            first_occurrence, ..
        }
        | DuplicatedVariant {
            first_occurrence, ..
        } => *first_occurrence,
        ExclusiveAccessOverlap { target_span, .. } => *target_span,
        UndefinedVarInStringFormatting { var_span, .. } => *var_span,
        RecordWildcardPatternNotAtEnd { pattern_span, .. } => *pattern_span,
        InvalidVariantName { name, .. } | InvalidVariantType { name, .. } => *name,
        IsNotCorrectProductType {
            instantiation_span, ..
        }
        | InvalidStructField {
            instantiation_span, ..
        }
        | MissingStructField {
            instantiation_span, ..
        }
        | TraitImplNotFound {
            fn_span: instantiation_span,
            ..
        }
        | TraitImplOutputEffectsMismatch {
            fn_span: instantiation_span,
            ..
        }
        | TraitSolverRecursionLimitExceeded {
            fn_span: instantiation_span,
            ..
        }
        | ApplyingImplUnknown {
            fn_span: instantiation_span,
            ..
        }
        | TraitSolverCycleDetected {
            fn_span: instantiation_span,
            ..
        }
        | TraitImplOrphanRuleViolation {
            impl_span: instantiation_span,
            ..
        }
        | PublicTraitImplMentionsPrivateType {
            impl_span: instantiation_span,
            ..
        }
        | TraitImplNativeOnly {
            impl_span: instantiation_span,
            ..
        }
        | TraitImplSealed {
            impl_span: instantiation_span,
            ..
        }
        | InvalidTraitAssociatedConstImpl {
            span: instantiation_span,
            ..
        }
        | TraitMethodArgCountMismatch {
            args_span: instantiation_span,
            ..
        }
        | TraitMethodEffectMismatch {
            span: instantiation_span,
            ..
        }
        | CompilerOnlyTraitMethodUse {
            span: instantiation_span,
            ..
        }
        | UnknownProperty {
            span: instantiation_span,
            ..
        } => *instantiation_span,
        MethodsNotPartOfTrait { spans, .. } => *spans.first()?,
        InferenceBlockedByPendingImpls { blocked } => blocked.first()?.0,
        TraitMethodImplsMissing { impl_span, .. } | OverlappingTraitImpls { impl_span, .. } => {
            *impl_span
        }
    })
}
