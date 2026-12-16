// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    fmt::{self, Display},
    ops::Deref,
};

use crate::{
    CompilationError, DiagnosticSeverity, Location, SourceId,
    compiler::error::{
        CALLABLE_ARGUMENT_HINT, CompilationErrorImpl, FieldAccessSite, INVALID_FORMAT_BRACES,
        ImportKind, InfiniteTypeKind, InvalidRecordFieldContext, MUTABILITY_BY_DEFAULT_HINT,
        MutabilityMustBeContext, MutabilityMustBeWhat, ORPHAN_RULE_HINT, PRIVATE_IMPL_HINT,
        PRIVATE_NAME_HINT, UNBOUND_INDEX_ELEMENT, WRITE_IMPL_INTERFACE_ADVICE,
        WhatIsNotAProductType, WhichProductTypeIsNot, applying_impl_unknown_message,
        effect_arguments_message, format_output_effect_mismatches, generic_fixed_by_impl_message,
        impl_effect_restriction_message, invalid_index_message, missing_value_message,
        missing_variants_message, output_effect_not_chosen_message, overlap_effects_hint,
        undeclared_assignment_message, undeclared_requirement_message, wildcard_arm_message,
    },
    module::id::Id,
    parser::location::SourceTable,
    types::effects::NamedEffectRow,
};
use itertools::Itertools;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen::prelude::*;

/// A diagnostic over an absolute source range.
///
/// `from` and `to` use the [`PositionEncoding`](super::PositionEncoding) configured on the IDE
/// compiler.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
#[derive(Debug, Clone)]
pub struct ErrorData {
    pub(super) source_id: SourceId,
    pub from: u32,
    pub to: u32,
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(getter_with_clone))]
    pub file: String,
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(getter_with_clone))]
    pub text: String,
    pub severity: DiagnosticSeverity,
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl ErrorData {
    pub(super) fn from_location(loc: Location, source_table: &SourceTable, text: String) -> Self {
        Self::from_location_with_severity(loc, source_table, text, DiagnosticSeverity::Error)
    }

    pub(super) fn from_location_with_severity(
        loc: Location,
        source_table: &SourceTable,
        text: String,
        severity: DiagnosticSeverity,
    ) -> Self {
        Self {
            source_id: loc.source_id(),
            from: loc.start(),
            to: loc.end(),
            file: source_table
                .get_source_name(loc.source_id())
                .unwrap_or(&format!("#{}", loc.source_id()))
                .to_string(),
            text,
            severity,
        }
    }

    pub(crate) fn map(self, mut f: impl FnMut(u32) -> u32) -> Self {
        Self {
            source_id: self.source_id,
            from: f(self.from),
            to: f(self.to),
            file: self.file,
            text: self.text,
            severity: self.severity,
        }
    }
}

/// Diagnostics and success state from one IDE compilation attempt.
#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
#[derive(Debug, Clone)]
pub struct CompilationReport {
    pub succeeded: bool,
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen(getter_with_clone))]
    pub diagnostics: Vec<ErrorData>,
}

impl Display for ErrorData {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text)
    }
}

/// The message `text` of an error on a field, saying so when a generic function that the error's
/// location uses reads the field.
fn with_required_by(text: String, site: &FieldAccessSite) -> String {
    match site {
        FieldAccessSite::Access { .. } => text,
        FieldAccessSite::RequiredBy(_) => format!("{text} (required by this use)"),
    }
}

pub(super) fn compilation_error_to_data(
    error: &CompilationError,
    source_table: &SourceTable,
) -> Vec<ErrorData> {
    let fmt_span = |span: &Location| {
        let start = span.start_usize();
        let end = span.end_usize();
        let source_id = span.source_id();
        match source_table.get_source_text(source_id) {
            Some(source) => {
                let position = source_table.get_line_column(source_id, start);
                let snippet = &source[start..end];
                format!(
                    "{} (in {}:{}:{})",
                    snippet, source_id, position.0, position.1
                )
            }
            None => {
                format!("#{}:{}..{}", source_id, start, end)
            }
        }
    };
    use CompilationErrorImpl::*;
    let error_data_from_location =
        |loc: &Location, msg: String| ErrorData::from_location(*loc, source_table, msg);
    match error.deref() {
        ParsingFailed(errors) | DeniedLints(errors) => errors
            .iter()
            .map(|(msg, span)| error_data_from_location(span, msg.clone()))
            .collect(),
        NameDefinedMultipleTimes {
            name,
            first_occurrence,
            second_occurrence,
        } => vec![
            error_data_from_location(
                first_occurrence,
                format!("Name `{name}` defined multiple times"),
            ),
            error_data_from_location(
                second_occurrence,
                format!("Name `{name}` defined multiple times"),
            ),
        ],
        NameImportedMultipleTimes { name, occurrences } => occurrences
            .iter()
            .map(|import_site| {
                error_data_from_location(
                    &import_site.span,
                    format!(
                        "Name `{name}` imported multiple times, here from module `{}`",
                        import_site.module
                    ),
                )
            })
            .collect(),
        ImportConflictsWithLocalDefinition {
            name,
            definition_span,
            import_site: import_span,
        } => vec![
            error_data_from_location(
                definition_span,
                format!(
                    "Local definition of `{name}` conflicts with import from module `{}`",
                    import_span.module
                ),
            ),
            error_data_from_location(
                &import_span.span,
                format!(
                    "Import of `{name}` from module `{}` conflicts with local definition",
                    import_span.module
                ),
            ),
        ],
        ImportNotFound(site) => {
            vec![error_data_from_location(
                &site.span,
                match &site.kind {
                    ImportKind::Symbol(symbol) => format!(
                        "Import of `{}` not found in module `{}`",
                        symbol, site.module
                    ),
                    ImportKind::Module => format!("Module {} does not exist", site.module),
                },
            )]
        }
        TypeNotFound(span) => vec![error_data_from_location(
            span,
            format!("Cannot find type `{}` in this scope", fmt_span(span)),
        )],
        EffectNotFound { name, span } => vec![error_data_from_location(
            span,
            format!("Cannot find effect `{name}` in this scope"),
        )],
        AmbiguousEffectGeneric { name, span } => vec![error_data_from_location(
            span,
            format!(
                "Effect generic `{name}` is not determined by the signature of the function or by its requirements; connect it to a parameter or to the result, directly or through outputs of traits"
            ),
        )],
        RecursiveGroupBodyDoesNotFit { function, span } => vec![error_data_from_location(
            span,
            format!(
                "The effects of `{function}` would change a type or a trait implementation that its recursive group was inferred with: write its signature"
            ),
        )],
        RecursiveGroupDoesNotSettle {
            function,
            rounds,
            growing,
            span,
            ..
        } => vec![error_data_from_location(
            span,
            match growing {
                Some(requirement) => format!(
                    "The effects of the recursive group of `{function}` did not settle in {rounds} rounds of inference, the last one still adding `{requirement}` at other effects: write its signature, with a `where` clause that relates these effects"
                ),
                None => format!(
                    "The effects of the recursive group of `{function}` did not settle in {rounds} rounds of inference: write its signature, with its effects and its `where` clause"
                ),
            },
        )],
        EffectVariablesCombined {
            first,
            second,
            span,
        } => vec![error_data_from_location(
            span,
            format!(
                "Effect variables `{first}` and `{second}` are combined, but an effect set holds at most one effect variable: use a single effect parameter for both"
            ),
        )],
        TraitNotFound(span) => vec![error_data_from_location(
            span,
            format!("Cannot find trait `{}` in this scope", fmt_span(span)),
        )],
        AmbiguousTraitMethod {
            method_name,
            trait_refs,
            span,
        } => vec![error_data_from_location(
            span,
            format!(
                "Trait method `{method_name}` is ambiguous between traits `{}`",
                trait_refs.iter().format("`, `")
            ),
        )],
        InvalidGenericParams { owner, kind, span } => {
            vec![error_data_from_location(span, kind.message(*owner))]
        }
        InvalidTraitConstraint {
            trait_name,
            kind,
            span,
        } => vec![error_data_from_location(span, kind.message(trait_name))],
        InvalidTraitDefinition {
            trait_name,
            kind,
            span,
        } => vec![error_data_from_location(span, kind.message(*trait_name))],
        UnsupportedTraitDefinition {
            trait_name,
            kind,
            span,
        } => vec![error_data_from_location(span, kind.message(*trait_name))],
        InvalidEnumDefaultAttribute {
            type_name,
            kind,
            span,
        } => vec![error_data_from_location(span, kind.message(*type_name))],
        InvalidAttribute {
            attribute_name,
            target,
            kind,
            span,
        } => vec![error_data_from_location(
            span,
            kind.message(*attribute_name, target),
        )],
        WrongNumberOfEffectArguments {
            type_name,
            expected,
            expected_span,
            got,
            got_span,
            function_type_span,
        } => vec![
            error_data_from_location(
                expected_span,
                format!("`{type_name}` takes {expected} effect arguments, as declared here"),
            ),
            error_data_from_location(
                got_span,
                effect_arguments_message(
                    "This",
                    *type_name,
                    *expected,
                    *got,
                    *function_type_span,
                    source_table,
                ),
            ),
        ],
        WrongNumberOfArguments {
            expected,
            expected_span,
            got,
            got_span,
        } => vec![
            error_data_from_location(
                expected_span,
                format!("Expected {expected} arguments here, but {got} were provided"),
            ),
            error_data_from_location(
                got_span,
                format!("Expected {expected} arguments, but {got} are provided here"),
            ),
        ],
        UndeclaredAssignment {
            name,
            span,
            needs_mut,
        } => vec![error_data_from_location(
            span,
            undeclared_assignment_message(*name, *needs_mut),
        )],
        MutabilityMustBe {
            source_span,
            reason_span,
            what,
            ctx,
            by_default,
        } => vec![error_data_from_location(source_span, {
            let subject = match ctx {
                MutabilityMustBeContext::Value => "Expression".to_string(),
                MutabilityMustBeContext::FnTypeArg(argument) => {
                    format!("Argument {}", argument.as_index() + 1)
                }
            };
            use MutabilityMustBeWhat::*;
            let callable = format!("`{}`", fmt_span(reason_span));
            let expecting = format!("`{}`", fmt_span(source_span));
            let message = match what {
                Mutable => match ctx.callable_mismatch(&expecting, &callable, *by_default) {
                    Some(message) if *by_default => message,
                    Some(message) => format!("{message}: {CALLABLE_ARGUMENT_HINT}"),
                    None => format!(
                        "{subject} must be mutable due to `{}`",
                        fmt_span(reason_span)
                    ),
                },
                Constant => format!(
                    "{subject} must be constant due to `{}`",
                    fmt_span(reason_span)
                ),
                Equal => format!(
                    "{subject} must be of the same mutability as `{}`",
                    fmt_span(reason_span)
                ),
            };
            if *by_default {
                format!("{message}: {MUTABILITY_BY_DEFAULT_HINT}")
            } else {
                message
            }
        })],
        TypeMismatch {
            current_ty,
            current_span,
            expected_ty,
            ..
        } => vec![error_data_from_location(
            current_span,
            format!("Type `{current_ty}` is incompatible with type `{expected_ty}`"),
        )],
        NamedTypeMismatch {
            current_decl,
            current_span,
            expected_decl,
            ..
        } => vec![error_data_from_location(
            current_span,
            format!(
                "Named type `{}` from `{}` is different from named type `{}` from `{}`",
                current_decl.0,
                fmt_span(&current_decl.1),
                expected_decl.0,
                fmt_span(&expected_decl.1),
            ),
        )],
        PrivateReprAccess {
            type_def,
            access_span,
        } => vec![error_data_from_location(
            access_span,
            format!("Representation of `{}` is private", type_def.0),
        )],
        InfiniteType { kind, span } => {
            let message = match kind {
                InfiniteTypeKind::TypeVariableCycle { ty_var, ty } => {
                    format!("Infinite type: `{ty_var}` = `{ty}`")
                }
                InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant { ty_var, ty } => {
                    format!(
                        "Infinite type: `{ty_var}` = `{ty}` because every variant branch refers back to the recursive cycle"
                    )
                }
                InfiniteTypeKind::ProductCycleWithoutSum { name } => {
                    format!(
                        "Type `{name}` is infinitely recursive because its cycle does not pass through an enum or variant union"
                    )
                }
                InfiniteTypeKind::SumCycleWithoutTerminatingVariant { name } => {
                    format!(
                        "Type `{name}` is infinitely recursive because every enum or variant-union branch refers back to the recursive cycle"
                    )
                }
            };
            vec![error_data_from_location(span, message)]
        }
        InvalidRecursiveType { kind, span } => {
            vec![error_data_from_location(span, kind.message())]
        }
        UnboundTypeVar { ty_var, ty, span } => vec![error_data_from_location(
            span,
            format!("Unbound type variable `{ty_var}` in `{ty}`"),
        )],
        PrivateRequirementInPublicContract { requirement, span, .. } => vec![error_data_from_location(
            span,
            format!("Cannot publish private requirement `{requirement}`. Its evidence must be constructible for every input type from public requirements"),
        )],
        GenericFixedByImpl {
            generic,
            fixed_to,
            requirement,
            span,
        } => vec![error_data_from_location(
            span,
            generic_fixed_by_impl_message(generic, fixed_to, requirement),
        )],
        UndeclaredRequirement {
            requirement,
            unnamed,
            span,
            ..
        } => vec![error_data_from_location(
            span,
            undeclared_requirement_message(requirement, *unnamed),
        )],
        PrivateNameInPublicContract {
            item_kind,
            item,
            private_kind,
            private,
            span,
        } => vec![error_data_from_location(
            span,
            format!(
                "Public {} `{item}` names private {} `{private}`: {PRIVATE_NAME_HINT}",
                item_kind.description(),
                private_kind.description()
            ),
        )],
        UnresolvedConstraints { constraints, span } => vec![error_data_from_location(
            span,
            format!("Unresolved constraints: `{}`", constraints.join(" ∧ ")),
        )],
        InvalidTupleIndex {
            index,
            index_span,
            tuple_length,
            ..
        } => vec![error_data_from_location(
            index_span,
            format!("Invalid index {index} of a tuple of length {tuple_length}"),
        )],
        InvalidTupleProjection {
            expr_ty,
            expr_span,
            index_span,
        } => {
            let index_name = fmt_span(index_span);
            vec![error_data_from_location(
                expr_span,
                format!(
                    "Expected tuple because of `.{index_name}`, but `{expr_ty}` was provided instead"
                ),
            )]
        }
        DuplicatedField {
            first_occurrence,
            second_occurrence,
            ..
        } => {
            let name = fmt_span(first_occurrence);
            let text = format!("Duplicated field `{name}`");
            vec![
                error_data_from_location(first_occurrence, text.clone()),
                error_data_from_location(second_occurrence, text),
            ]
        }
        UnboundIndexElement { span } => vec![error_data_from_location(
            span,
            UNBOUND_INDEX_ELEMENT.to_owned(),
        )],
        InvalidIndexReceiver { ty, span } => vec![error_data_from_location(
            span,
            invalid_index_message(ty),
        )],
        InvalidFieldCall {
            field,
            span,
            kind,
        } => vec![error_data_from_location(
            span,
            kind.message(*field),
        )],
        InvalidRecordField {
            field,
            record_ty,
            site,
            ctx,
        } => {
            let text = match ctx {
                InvalidRecordFieldContext::StructuralField => {
                    format!("Field `{field}` not found in record `{record_ty}`")
                }
                InvalidRecordFieldContext::ProjectionFallback => {
                    format!("No projection or structural field `{field}` found for `{record_ty}`")
                }
            };
            vec![error_data_from_location(
                &site.span(),
                with_required_by(text, site),
            )]
        }
        InvalidRecordFieldAccess {
            field,
            record_ty,
            site,
            ctx,
        } => {
            let text = match ctx {
                InvalidRecordFieldContext::StructuralField => {
                    format!(
                        "Expected record because of `.{field}`, but `{record_ty}` was provided instead"
                    )
                }
                InvalidRecordFieldContext::ProjectionFallback => {
                    format!(
                        "No projection `.{field}` found for `{record_ty}`, and structural field lookup requires a record"
                    )
                }
            };
            vec![error_data_from_location(
                &site.span(),
                with_required_by(text, site),
            )]
        }
        InvalidVariantName { name, ty, valid } => {
            let name_text = fmt_span(name);
            vec![error_data_from_location(
                name,
                format!(
                    "Variant name `{name_text}` does not exist for variant type `{ty}`, valid names are `{}`",
                    valid.join(", ")
                ),
            )]
        }
        InvalidVariantType { name, ty } => {
            let name_text = fmt_span(name);
            vec![error_data_from_location(
                name,
                format!(
                    "Type `{ty}` is not a variant, but variant constructor `{name_text}` requires it"
                ),
            )]
        }
        InvalidVariantConstructor { span } => {
            vec![error_data_from_location(
                span,
                "Invalid variant constructor path".to_string(),
            )]
        }
        ReturnOutsideFunction { span } => {
            vec![error_data_from_location(
                span,
                "Return statement can only be used inside a function, but found within an expression".to_string(),
            )]
        }
        IsNotCorrectProductType {
            which,
            type_def,
            what,
            instantiation_span,
        } => {
            use WhichProductTypeIsNot::*;
            let which = match which {
                Unit => "arguments, but none are provided here",
                Record => "a record, but none is provided here",
                Tuple => "a tuple, but none is provided here",
            };
            let what = match what {
                WhatIsNotAProductType::EnumVariant(tag) => {
                    format!("Variant `{tag}` of `{}`", type_def.0)
                }
                WhatIsNotAProductType::Struct => format!("`{}`", type_def.0),
            };
            vec![error_data_from_location(
                instantiation_span,
                format!("{what} requires {which}"),
            )]
        }
        InvalidStructField {
            type_def,
            field_span,
            ..
        } => {
            let field_name = fmt_span(field_span);
            vec![error_data_from_location(
                field_span,
                format!("Field `{field_name}` does not exists in `{}`", type_def.0),
            )]
        }
        MissingStructField {
            type_def,
            field_name,
            instantiation_span,
        } => {
            vec![error_data_from_location(
                instantiation_span,
                format!("Field `{field_name}` from `{}` is missing here", type_def.0),
            )]
        }
        InconsistentADT {
            a_type,
            a_span,
            b_type,
            b_span,
        } => {
            let a_name = a_type.adt_kind();
            let b_name = b_type.adt_kind();
            vec![
                error_data_from_location(
                    a_span,
                    format!("Data type {a_name} here is different than data type {b_name}"),
                ),
                error_data_from_location(
                    b_span,
                    format!("Data type {b_name} here is different than data type {a_name}"),
                ),
            ]
        }
        InconsistentPattern {
            a_type,
            a_span,
            b_type,
            b_span,
        } => {
            let a_name = a_type.name();
            let b_name = b_type.name();
            vec![
                error_data_from_location(
                    a_span,
                    format!("Pattern expects a {a_name}, but {b_name} was provided instead"),
                ),
                error_data_from_location(
                    b_span,
                    format!("Pattern expects a {b_name}, but {a_name} was provided instead"),
                ),
            ]
        }
        DuplicatedVariant {
            first_occurrence,
            second_occurrence,
            ..
        } => {
            let name = fmt_span(first_occurrence);
            let text = format!("Duplicated variant `{name}`");
            vec![
                error_data_from_location(first_occurrence, text.clone()),
                error_data_from_location(second_occurrence, text),
            ]
        }
        VariantNameConflictsWithType { name, span } => {
            vec![error_data_from_location(
                span,
                format!(
                    "Variant name `{name}` conflicts with a type name. Variant alternatives introduce tags, not value-type union members. Use a distinct tag name with the type as payload, for example `TagName({name})`."
                ),
            )]
        }
        ReservedName { name, span } => {
            vec![error_data_from_location(
                span,
                format!(
                    "`{name}` is reserved for the type of computations that never produce a value. It cannot name a variant or a type."
                ),
            )]
        }
        RecordWildcardPatternNotAtEnd { pattern_span, .. } => {
            vec![error_data_from_location(
                pattern_span,
                "Record wildcard pattern .. must be at the end of the pattern".to_string(),
            )]
        }
        TraitImplNotFound {
            trait_ref,
            input_tys,
            fn_span,
        } => {
            vec![error_data_from_location(
                fn_span,
                format!(
                    "Implementation of trait `{trait_ref}` over types `{}` not found",
                    input_tys.join(", ")
                ),
            )]
        }
        TraitImplOutputEffectsMismatch {
            trait_ref,
            input_tys,
            mismatches,
            fn_span,
        } => {
            vec![error_data_from_location(
                fn_span,
                format!(
                    "Implementation of trait `{trait_ref}` over types `{}` declares {}",
                    input_tys.join(", "),
                    format_output_effect_mismatches(mismatches)
                ),
            )]
        }
        CompilerLimitExceeded(error) => {
            vec![error_data_from_location(&error.span, error.to_string())]
        }
        ApplyingImplUnknown {
            trait_ref,
            input_tys,
            fn_span,
        } => vec![error_data_from_location(
            fn_span,
            applying_impl_unknown_message(trait_ref, input_tys),
        )],
        OutputEffectNotChosen {
            trait_ref,
            input_tys,
            effect,
            could_be_input_tys,
            written_by,
            span,
        } => vec![error_data_from_location(
            span,
            output_effect_not_chosen_message(
                trait_ref,
                input_tys,
                effect,
                could_be_input_tys,
                written_by.as_ref(),
            ),
        )],
        TraitSolverRecursionLimitExceeded {
            trait_ref,
            input_tys,
            fn_span,
        } => {
            vec![error_data_from_location(
                fn_span,
                format!(
                    "Recursion limit exceeded while solving trait implementation for `{trait_ref}` over types `{}`",
                    input_tys.join(", ")
                ),
            )]
        }
        TraitSolverCycleDetected {
            trait_ref,
            input_tys,
            fn_span,
        } => {
            vec![error_data_from_location(
                fn_span,
                format!(
                    "Cycle detected while solving trait implementation for `{trait_ref}` over types `{}`",
                    input_tys.join(", ")
                ),
            )]
        }
        MethodsNotPartOfTrait { trait_ref, spans } => spans
            .iter()
            .map(|span| {
                error_data_from_location(
                    span,
                    format!(
                        "Method `{}` is not part of trait `{}`",
                        fmt_span(span),
                        trait_ref
                    ),
                )
            })
            .collect(),
        TraitMethodImplsMissing {
            trait_ref,
            missings,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!(
                    "Implementation of trait `{}` is missing methods: `{}`",
                    trait_ref,
                    missings
                        .iter()
                        .map(<ustr::Ustr as AsRef<str>>::as_ref)
                        .join(", "),
                ),
            )]
        }
        InvalidTraitAssociatedConstImpl {
            trait_ref,
            kind,
            span,
        } => {
            vec![error_data_from_location(span, kind.message(trait_ref))]
        }
        TraitImplOrphanRuleViolation {
            trait_ref,
            input_tys,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!(
                    "Implementation of foreign trait `{trait_ref}` over types `{}` violates the orphan rule: {ORPHAN_RULE_HINT}",
                    input_tys.join(", ")
                ),
            )]
        }
        PublicTraitImplMentionsPrivateType {
            trait_ref,
            private_ty,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!(
                    "Public implementation of trait `{trait_ref}` mentions private type `{private_ty}`: {PRIVATE_IMPL_HINT}"
                ),
            )]
        }
        TraitImplForAnonymousStructuralType {
            input_ty,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!(
                    "Trait implementations for anonymous structural type `{input_ty}` are not allowed; define a named type and implement the trait for it instead",
                ),
            )]
        }
        TraitImplInputRestrictsEffect {
            trait_ref,
            input_ty,
            restriction,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                impl_effect_restriction_message(trait_ref, input_ty, *restriction),
            )]
        }
        TraitImplEffectsMismatch { input_ty, fn_span } => {
            vec![error_data_from_location(
                fn_span,
                format!(
                    "The impl selected by the types of `{input_ty}` does not accept their effects, and effects cannot select another impl",
                ),
            )]
        }
        InferenceBlockedByPendingImpls { blocked } => blocked
            .iter()
            .map(|(span, _)| {
                error_data_from_location(
                    span,
                    format!(
                        "Cannot infer the types of this item, because it depends on an impl that depends on it. {WRITE_IMPL_INTERFACE_ADVICE}"
                    ),
                )
            })
            .collect(),
        TraitImplOutputNotDetermined {
            trait_ref,
            output_ty,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!(
                    "Output `{output_ty}` of the implementation of trait `{trait_ref}` is not determined by its input types; each type variable of an output must occur in the inputs or be an output of a constraint on them",
                ),
            )]
        }
        TraitImplNativeOnly {
            trait_ref,
            impl_span,
        } => {
            vec![error_data_from_location(
                impl_span,
                format!("Trait `{trait_ref}` can only be implemented by trusted native code"),
            )]
        }
        TraitImplSealed {
            trait_ref,
            impl_span,
        } => vec![error_data_from_location(
            impl_span,
            format!("Trait `{trait_ref}` is sealed: only its module can implement it"),
        )],
        OverlappingTraitImpls {
            trait_ref,
            input_tys,
            impl_span,
            existing_impl,
            existing_span,
            effects_ignored,
            ..
        } => {
            let mut diagnostics = vec![error_data_from_location(
                impl_span,
                format!(
                    "Implementation of trait `{trait_ref}` over types `{}` overlaps with existing impl `{existing_impl}`{}",
                    input_tys.join(", "),
                    overlap_effects_hint(*effects_ignored),
                ),
            )];
            if let Some(existing_span) = existing_span {
                diagnostics.push(error_data_from_location(
                    existing_span,
                    format!("Conflicting implementation: {existing_impl}"),
                ));
            }
            diagnostics
        }
        TraitMethodArgCountMismatch {
            trait_ref,
            method_name,
            expected,
            got,
            args_span,
            ..
        } => {
            vec![error_data_from_location(
                args_span,
                format!(
                    "Method `{}` of trait `{}` expects {} arguments, got {}",
                    method_name, trait_ref, expected, got
                ),
            )]
        }
        TraitMethodEffectMismatch {
            trait_ref,
            method_name,
            expected,
            got,
            span,
            names,
        } => {
            vec![error_data_from_location(
                span,
                format!(
                    "Method `{}` of trait `{}` has effects `{}`, but implementation has effects `{}`",
                    method_name,
                    trait_ref,
                    NamedEffectRow(expected, names),
                    NamedEffectRow(got, names),
                ),
            )]
        }
        TraitOutputEffectMismatch {
            trait_ref,
            output,
            source,
            target,
            span,
            names,
            ..
        } => {
            vec![error_data_from_location(
                span,
                format!(
                    "Output effect `{}` of trait `{}` does not fit: `{}` is not included in `{}`",
                    output,
                    trait_ref,
                    NamedEffectRow(source, names),
                    NamedEffectRow(target, names),
                ),
            )]
        }
        CompilerOnlyTraitMethodUse {
            trait_ref,
            method_name,
            span,
        } => vec![error_data_from_location(
            span,
            format!(
                "Method `{trait_ref}::{method_name}` is compiler-only and cannot be used in Ferlium source"
            ),
        )],
        UnsafeFeatureUseNotAllowed { feature, span } => vec![error_data_from_location(
            span,
            format!("Unsafe feature `{feature}` cannot be used in this context"),
        )],
        InvalidLoopControl {
            control,
            kind,
            span,
        } => vec![error_data_from_location(span, kind.message(*control))],
        IdentifierBoundMoreThanOnceInAPattern {
            first_occurrence,
            second_occurrence,
            ..
        } => {
            let name_text = fmt_span(first_occurrence);
            let text = format!("Identifier `{name_text}` bound more than once in a pattern");
            vec![
                error_data_from_location(first_occurrence, text.clone()),
                error_data_from_location(second_occurrence, text),
            ]
        }
        DuplicatedLiteralPattern {
            first_occurrence,
            second_occurrence,
            ..
        } => {
            let name_text = fmt_span(first_occurrence);
            let text = format!("Duplicated literal pattern `{name_text}`");
            vec![
                error_data_from_location(first_occurrence, text.clone()),
                error_data_from_location(second_occurrence, text),
            ]
        }
        EmptyMatchBody { span } => vec![error_data_from_location(
            span,
            "Match body cannot be empty".to_string(),
        )],
        MissingMatchVariants { span, ty, missing } => {
            vec![error_data_from_location(span, missing_variants_message(ty, missing))]
        }
        NonExhaustivePattern { span, ty, missing, has_more } => {
            vec![error_data_from_location(span, missing_value_message(ty, missing, *has_more))]
        }
        TypeValuesCannotBeEnumerated { span, ty } => {
            vec![error_data_from_location(
                span,
                wildcard_arm_message(ty),
            )]
        }
        MutablePathsOverlap {
            a_span,
            b_span,
            fn_span,
        } => {
            let a_name = fmt_span(a_span);
            let b_name = fmt_span(b_span);
            let fn_name = fmt_span(fn_span);
            vec![
                error_data_from_location(
                    a_span,
                    format!(
                        "Mutable path `{a_name}` (here) overlaps with `{b_name}` when calling function `{fn_name}`"
                    ),
                ),
                error_data_from_location(
                    b_span,
                    format!(
                        "Mutable path `{a_name}` overlaps with `{b_name}` (here) when calling function `{fn_name}`"
                    ),
                ),
                error_data_from_location(
                    fn_span,
                    format!(
                        "When calling function `{fn_name}`: mutable path `{a_name}` overlaps with `{b_name}`"
                    ),
                ),
            ]
        }
        ExclusiveAccessOverlap {
            target_span,
            access_span,
            scope_span,
        } => {
            let target_name = fmt_span(target_span);
            let access_name = fmt_span(access_span);
            vec![
                error_data_from_location(
                    access_span,
                    format!(
                        "Cannot access `{access_name}` while `{target_name}` is already in use through a mutable access"
                    ),
                ),
                error_data_from_location(
                    target_span,
                    format!("Mutable access to `{target_name}` lasts until this access finishes"),
                ),
                error_data_from_location(
                    scope_span,
                    "Separate the overlapping accesses so one finishes before the other starts"
                        .to_string(),
                ),
            ]
        }
        InvalidBracesInStringFormatting { span } => {
            vec![error_data_from_location(span, INVALID_FORMAT_BRACES.to_string())]
        }
        UndefinedVarInStringFormatting {
            var_span,
            string_span,
        } => {
            let var_text = fmt_span(var_span);
            let string_text = fmt_span(string_span);
            vec![error_data_from_location(
                var_span,
                format!(
                    "Undefined variable `{var_text}` used in string formatting: `{string_text}`"
                ),
            )]
        }
        InvalidEffectInclusion {
            source,
            source_span,
            target,
            names,
            ..
        } => {
            vec![error_data_from_location(
                source_span,
                format!(
                    "Effect `{}` is not included in `{}`",
                    NamedEffectRow(source, names),
                    NamedEffectRow(target, names)
                ),
            )]
        }
        UnknownProperty {
            scope,
            variable,
            span,
            ..
        } => {
            vec![error_data_from_location(
                span,
                format!("Unknown property `{scope}.{variable}`"),
            )]
        }
        InvalidSubscriptDefinition {
            subject,
            kind,
            span,
        } => {
            vec![error_data_from_location(span, kind.message(*subject))]
        }
        InvalidSubscriptUse { name, kind, span } => {
            vec![error_data_from_location(span, kind.message(*name))]
        }
        InvalidYield { kind, span } => {
            vec![error_data_from_location(span, kind.message().to_string())]
        }
        UnsupportedSubscriptFeature { kind, span } => {
            vec![error_data_from_location(span, kind.message().to_string())]
        }
        Unsupported { span, reason } => vec![error_data_from_location(span, reason.to_string())],
        CircularImportDependency {
            origin,
            import_chain,
            span,
        } => vec![error_data_from_location(
            span,
            format!(
                "Circular import dependency detected `{origin}`: {} -> `{}`",
                import_chain.iter().map(|s| format!("`{s}`")).join(" -> "),
                import_chain[0],
            ),
        )],
        Internal { span, error } => vec![error_data_from_location(
            span,
            format!("Internal compiler error: {error}"),
        )],
    }
}
