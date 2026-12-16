// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::ops::Deref;
use ustr::Ustr;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

use crate::{
    Location, SourceId, SourceTable,
    compiler::{
        LintLevel, LintLevels,
        error::{CompilationError, CompilationErrorImpl, FieldAccessSite, Scope},
        session::{CompilationRevision, SourceVersion},
    },
    format::FormatWith,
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
    ImplicitVariant,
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

    pub(super) fn message(self) -> String {
        match self {
            Self::UnreachableCode { .. } => "unreachable code".to_owned(),
            Self::NeedlessReturn { .. } => "needless return".to_owned(),
            Self::Capitalization { name, kind, .. } => match kind {
                NameKind::ImplicitVariant => format!(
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
    /// Source table entry containing the text referenced by [`location`](Self::location).
    pub source_id: SourceId,
    /// Primary source span for the diagnostic.
    ///
    /// Some compiler errors have multiple relevant spans. In that case they are
    /// represented as multiple diagnostics with the same message and different
    /// primary locations.
    pub location: Location,
    /// Compilation attempt that produced this diagnostic.
    pub compilation_revision: CompilationRevision,
    /// Whether this diagnostic blocks successful compilation.
    pub severity: DiagnosticSeverity,
    /// True for diagnostics in addition to the structured error returned by compilation.
    /// Clients rendering that error separately should also display these diagnostics.
    pub supplemental: bool,
    /// Human-readable diagnostic message.
    pub message: String,
}

/// Decorate compiler warnings with the source-version and compilation-attempt metadata used by
/// incremental clients. Duplicate warnings can arise when a late HIR substitution exposes the
/// same unreachable suffix as an earlier inference check, so deduplicate them here.
pub(crate) fn diagnostics_from_warnings(
    module_id: ModuleId,
    source_version: SourceVersion,
    compilation_revision: CompilationRevision,
    source_id: SourceId,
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
            Some(ModuleDiagnostic {
                module_id,
                source_version,
                source_id,
                location: warning.location(),
                compilation_revision,
                severity,
                supplemental: true,
                message: warning.message(),
            })
        })
        .collect();
    diagnostics.sort_by(|a, b| {
        (a.location.start(), a.location.end(), &a.message).cmp(&(
            b.location.start(),
            b.location.end(),
            &b.message,
        ))
    });
    diagnostics.dedup_by(|a, b| a.location == b.location && a.message == b.message);
    diagnostics
}

/// Convert a structured compiler error into module diagnostics.
///
/// This keeps the source locations from the error instead of only formatting it
/// as one string. Errors with multiple important spans become multiple
/// diagnostics that share the same message.
pub(crate) fn diagnostics_from_error(
    module_id: ModuleId,
    source_version: SourceVersion,
    compilation_revision: CompilationRevision,
    source_id: SourceId,
    error: &CompilationError,
    source_table: &SourceTable,
) -> Vec<ModuleDiagnostic> {
    let message = format!("{}", error.format_with(source_table));
    let diagnostic = |location: Location| ModuleDiagnostic {
        module_id,
        source_version,
        compilation_revision,
        source_id,
        location,
        message: message.clone(),
        severity: DiagnosticSeverity::Error,
        supplemental: false,
    };

    if let CompilationErrorImpl::ParsingFailed(errors) | CompilationErrorImpl::DeniedLints(errors) =
        error.deref()
    {
        return errors
            .iter()
            .map(|(message, location)| ModuleDiagnostic {
                module_id,
                source_version,
                compilation_revision,
                source_id,
                location: *location,
                message: message.clone(),
                severity: DiagnosticSeverity::Error,
                supplemental: false,
            })
            .collect();
    }
    error_locations(error).into_iter().map(diagnostic).collect()
}

/// The places in the source that `error` is about, the first being where it is found.
pub(crate) fn error_locations<S: Scope>(error: &CompilationErrorImpl<S>) -> Vec<Location> {
    use CompilationErrorImpl::*;
    match error {
        CompilerLimitExceeded(error) => vec![error.span],
        ParsingFailed(errors) | DeniedLints(errors) => {
            errors.iter().map(|(_, location)| *location).collect()
        }
        NameDefinedMultipleTimes {
            first_occurrence,
            second_occurrence,
            ..
        } => vec![*first_occurrence, *second_occurrence],
        NameImportedMultipleTimes { occurrences, .. } => {
            occurrences.iter().map(|site| site.span).collect()
        }
        ImportConflictsWithLocalDefinition {
            definition_span,
            import_site,
            ..
        } => vec![*definition_span, import_site.span],
        ImportNotFound(site) => vec![site.span],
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
        | RecursiveGroupDoesNotSettle { span, .. }
        | InvalidRecordField {
            site: FieldAccessSite::RequiredBy(span),
            ..
        }
        | InvalidRecordFieldAccess {
            site: FieldAccessSite::RequiredBy(span),
            ..
        } => vec![*span],
        WrongNumberOfEffectArguments {
            expected_span,
            got_span,
            ..
        }
        | WrongNumberOfArguments {
            expected_span,
            got_span,
            ..
        }
        | TypeMismatch {
            current_span: expected_span,
            expected_span: got_span,
            ..
        }
        | NamedTypeMismatch {
            current_span: expected_span,
            expected_span: got_span,
            ..
        }
        | MutabilityMustBe {
            source_span: expected_span,
            reason_span: got_span,
            ..
        }
        | InvalidTupleIndex {
            index_span: expected_span,
            tuple_span: got_span,
            ..
        }
        | InvalidTupleProjection {
            expr_span: expected_span,
            index_span: got_span,
            ..
        }
        | InvalidRecordField {
            site:
                FieldAccessSite::Access {
                    field_span: expected_span,
                    record_span: got_span,
                },
            ..
        }
        | InvalidRecordFieldAccess {
            site:
                FieldAccessSite::Access {
                    field_span: expected_span,
                    record_span: got_span,
                },
            ..
        }
        | InconsistentADT {
            a_span: expected_span,
            b_span: got_span,
            ..
        }
        | InconsistentPattern {
            a_span: expected_span,
            b_span: got_span,
            ..
        }
        | IdentifierBoundMoreThanOnceInAPattern {
            first_occurrence: expected_span,
            second_occurrence: got_span,
            ..
        }
        | DuplicatedLiteralPattern {
            first_occurrence: expected_span,
            second_occurrence: got_span,
            ..
        }
        | MutablePathsOverlap {
            a_span: expected_span,
            b_span: got_span,
            ..
        }
        | ExclusiveAccessOverlap {
            target_span: expected_span,
            access_span: got_span,
            ..
        }
        | UndefinedVarInStringFormatting {
            var_span: expected_span,
            string_span: got_span,
        }
        | InvalidEffectInclusion {
            source_span: expected_span,
            target_span: got_span,
            ..
        } => vec![*expected_span, *got_span],
        TraitOutputEffectMismatch {
            source_span, span, ..
        } => {
            if source_span == span {
                vec![*span]
            } else {
                vec![*source_span, *span]
            }
        }
        DuplicatedField {
            first_occurrence,
            second_occurrence,
            constructor_span,
            ..
        } => vec![*first_occurrence, *second_occurrence, *constructor_span],
        DuplicatedVariant {
            first_occurrence,
            second_occurrence,
            ctx_span,
            ..
        } => vec![*first_occurrence, *second_occurrence, *ctx_span],
        RecordWildcardPatternNotAtEnd {
            pattern_span,
            wildcard_span,
        } => vec![*pattern_span, *wildcard_span],
        InvalidVariantName { name, .. } | InvalidVariantType { name, .. } => vec![*name],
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
        } => vec![*instantiation_span],
        MethodsNotPartOfTrait { spans, .. } => spans.clone(),
        InferenceBlockedByPendingImpls { blocked } => {
            blocked.iter().map(|(span, _)| *span).collect()
        }
        TraitMethodImplsMissing { impl_span, .. } => vec![*impl_span],
        OverlappingTraitImpls {
            impl_span,
            existing_span,
            ..
        } => existing_span.map_or_else(|| vec![*impl_span], |span| vec![*impl_span, span]),
    }
}
