// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Source diagnostics shared by the session, IDE and command-line compiler.

use super::DiagnosticSeverity;
use crate::{
    CompilationError, Location, SubOrSameType,
    compiler::error::{
        CALLABLE_ARGUMENT_HINT, CompilationErrorImpl, FieldAccessSite, INVALID_FORMAT_BRACES,
        ImportKind, InfiniteTypeKind, InvalidFieldCallKind, InvalidRecordFieldContext,
        InvalidSubscriptDefinitionKind, InvalidYieldKind, MUTABILITY_BY_DEFAULT_HINT,
        MutabilityMustBeWhat, ORPHAN_RULE_HINT, PRIVATE_IMPL_HINT, PRIVATE_NAME_HINT, ProductShape,
        READ_ACTS_AFTER_YIELD_HINT, UNBOUND_INDEX_ELEMENT, WRITE_IMPL_INTERFACE_ADVICE,
        WhatIsNotAProductType, applying_impl_unknown_message, effect_arguments_message,
        format_output_effect_mismatches, generic_fixed_by_impl_message,
        impl_effect_restriction_message, invalid_index_message, missing_value_message,
        missing_variants_message, output_effect_not_chosen_message, overlap_effects_hint,
        undeclared_assignment_message, undeclared_requirement_message, wildcard_arm_message,
    },
    format::FormatWith,
    parser::location::SourceTable,
    types::effects::NamedEffectRow,
};
use itertools::Itertools;
use std::ops::Deref;

/// One report, in source byte offsets. A single compilation failure can produce several reports.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub severity: DiagnosticSeverity,
    pub message: String,
    /// The first label is primary. Additional labels can mark other offending sites or explain them.
    labels: Vec<DiagnosticLabel>,
    /// Advice about the whole report, independent of any one label.
    pub help: Option<String>,
}

#[derive(Clone, Debug)]
pub struct DiagnosticLabel {
    pub location: Location,
    /// Omitted when the report message already explains the underline.
    pub message: Option<String>,
    /// A primary site warrants its own editor diagnostic. Other sites provide context.
    pub primary: bool,
}

impl Diagnostic {
    /// The first offending site, used by clients that need a single anchor.
    pub fn primary(&self) -> &DiagnosticLabel {
        &self.labels[0]
    }

    /// All offending and supporting sites, in presentation order.
    pub fn labels(&self) -> &[DiagnosticLabel] {
        &self.labels
    }

    pub(super) fn new(severity: DiagnosticSeverity, location: Location, message: String) -> Self {
        Self {
            severity,
            message,
            labels: vec![DiagnosticLabel {
                location,
                message: None,
                primary: true,
            }],
            help: None,
        }
    }

    fn label(mut self, message: impl Into<String>) -> Self {
        self.labels.last_mut().unwrap().message = Some(message.into());
        self
    }

    fn with_help(mut self, help: &str) -> Self {
        self.help = Some(help.to_owned());
        self
    }

    pub(super) fn with_callable_help(mut self, help: String, definition: Location) -> Self {
        if !definition.is_synthesized() {
            self = self.context(definition, "Defined here");
        }
        self.help = Some(help);
        self
    }

    fn also_at(mut self, location: Location) -> Self {
        self.labels.push(DiagnosticLabel {
            location,
            message: None,
            primary: true,
        });
        self
    }

    pub(super) fn context(mut self, location: Location, message: impl Into<String>) -> Self {
        if !self.labels.iter().any(|label| label.location == location) {
            self.labels.push(DiagnosticLabel {
                location,
                message: Some(message.into()),
                primary: false,
            });
        }
        self
    }

    /// Text for clients that display one message per location without a separate help area.
    pub fn text(&self) -> String {
        match &self.help {
            Some(help) => format!("{}\nHelp: {help}", self.message),
            None => self.message.clone(),
        }
    }
}

/// A field requirement can originate in a generic function called at this site.
fn field_error(text: String, site: &FieldAccessSite) -> Diagnostic {
    match site {
        FieldAccessSite::Access {
            field_span,
            record_span,
        } => error(field_span, text).context(*record_span, "Field accessed on this value"),
        FieldAccessSite::RequiredBy(span) => error(span, format!("{text} (required by this use)")),
    }
}

fn error(location: &Location, message: String) -> Diagnostic {
    Diagnostic::new(DiagnosticSeverity::Error, *location, message)
}

impl CompilationError {
    /// Describe this failure independently of the presentation used by the client.
    pub fn diagnostics(&self, source_table: &SourceTable) -> Vec<Diagnostic> {
        let snippet = |span: &Location| match source_table.get_source_entry(span.source_id()) {
            Some(entry) => entry
                .get_snippet(span.start_usize(), span.end_usize())
                .to_owned(),
            None => format!("#{}:{}..{}", span.source_id(), span.start(), span.end()),
        };
        use CompilationErrorImpl::*;

        let diagnostic = match self.deref() {
            DeniedLints(reports) => return reports.clone(),
            ParsingFailed(errors) => {
                return errors
                    .iter()
                    .map(|(msg, span)| error(span, msg.clone()))
                    .collect();
            }
            NameDefinedMultipleTimes {
                name,
                first_occurrence,
                second_occurrence,
            } => error(
                first_occurrence,
                format!("Name `{name}` defined multiple times"),
            )
            .also_at(*second_occurrence),
            NameImportedMultipleTimes { name, occurrences } => {
                return occurrences
                    .iter()
                    .map(|site| error(&site.span, format!("Name `{name}` imported multiple times, here from module `{}`", site.module)))
                    .collect();
            }
            ImportConflictsWithLocalDefinition {
                name,
                definition_span,
                import_site,
            } => error(
                definition_span,
                format!("Local definition of `{name}` conflicts with import from module `{}`", import_site.module),
            )
            .also_at(import_site.span),
            ImportNotFound(site) => error(
                &site.span,
                match &site.kind {
                    ImportKind::Symbol(symbol) => format!("Import of `{}` not found in module `{}`", symbol, site.module),
                    ImportKind::Module => format!("Module {} does not exist", site.module),
                },
            ),
            TypeNotFound(span) => error(
                span,
                format!("Cannot find type `{}` in this scope", snippet(span)),
            ),
            EffectNotFound { name, span } => error(span, format!("Cannot find effect `{name}` in this scope")),
            AmbiguousEffectGeneric { name, span } => error(span, format!("Effect generic `{name}` is not determined by the signature of the function or by its requirements; connect it to a parameter or to the result, directly or through outputs of traits")),
            RecursiveGroupBodyDoesNotFit { function, span } => {
                error(span, format!("The effects of `{function}` would change a type or a trait implementation that its recursive group was inferred with: write its signature"))
            }
            RecursiveGroupDoesNotSettle {
                function,
                rounds,
                growing,
                span,
                ..
            } => error(
                span,
                match growing {
                    Some(requirement) => format!("The effects of the recursive group of `{function}` did not settle in {rounds} rounds of inference, the last one still adding `{requirement}` at other effects: write its signature, with a `where` clause that relates these effects"),
                    None => format!("The effects of the recursive group of `{function}` did not settle in {rounds} rounds of inference: write its signature, with its effects and its `where` clause"),
                },
            ),
            EffectVariablesCombined {
                first,
                second,
                span,
            } => error(span, format!("Effect variables `{first}` and `{second}` are combined, but an effect set holds at most one effect variable: use a single effect parameter for both")),
            TraitNotFound(span) => error(
                span,
                format!("Cannot find trait `{}` in this scope", snippet(span)),
            ),
            AmbiguousTraitMethod {
                method_name,
                trait_refs,
                span,
            } => error(
                span,
                format!("Trait method `{method_name}` is ambiguous between traits `{}`", trait_refs.iter().format("`, `")),
            ),
            InvalidGenericParams { owner, kind, span } => error(span, kind.message(*owner)),
            InvalidTraitConstraint {
                trait_name,
                kind,
                span,
            } => error(span, kind.message(trait_name)),
            InvalidTraitDefinition {
                trait_name,
                kind,
                span,
            } => error(span, kind.message(*trait_name)),
            UnsupportedTraitDefinition {
                trait_name,
                kind,
                span,
            } => error(span, kind.message(*trait_name)),
            InvalidEnumDefaultAttribute {
                type_name,
                kind,
                span,
            } => error(span, kind.message(*type_name)),
            InvalidAttribute {
                attribute_name,
                target,
                kind,
                span,
            } => error(span, kind.message(*attribute_name, target)),
            WrongNumberOfEffectArguments {
                type_name,
                expected,
                expected_span,
                got,
                got_span,
                function_type_span,
            } => error(
                got_span,
                effect_arguments_message(
                    "This",
                    *type_name,
                    *expected,
                    *got,
                    *function_type_span,
                    source_table,
                ),
            )
            .context(*expected_span, format!("`{type_name}` is declared here")),
            WrongNumberOfArguments {
                expected,
                expected_span,
                got,
                got_span,
            } => {
                let report = error(got_span, format!("Wrong number of arguments. Expected {expected}, got {got}"));
                if got_span == expected_span {
                    report
                } else {
                    report.label(format!("{got} provided here"))
                        .context(*expected_span, format!("{expected} expected here"))
                }
            }
            UndeclaredAssignment {
                name,
                span,
                needs_mut,
            } => error(span, undeclared_assignment_message(*name, *needs_mut)),
            MutabilityMustBe {
                source_span,
                reason_span,
                what,
                ctx,
                by_default,
            } => {
                use MutabilityMustBeWhat::*;
                let callable = format!("`{}`", snippet(reason_span));
                let expecting = format!("`{}`", snippet(source_span));
                let subject = ctx.subject(&expecting);
                let mut help = by_default.then_some(MUTABILITY_BY_DEFAULT_HINT);
                let (message, source, reason) = match what {
                    Mutable => match ctx.callable_mismatch(&expecting, &callable, *by_default) {
                        Some(message) => {
                            help = help.or(Some(CALLABLE_ARGUMENT_HINT));
                            (message, "A callable that takes this argument by value is expected here", "This one takes it as mutable")
                        }
                        None => (
                            format!("{subject} must be mutable due to {callable}"),
                            "This expression is just a value",
                            "Mutability required here",
                        ),
                    },
                    Constant => (
                        format!("{subject} must be constant due to {callable}"),
                        "This expression is mutable",
                        "A constant is required here",
                    ),
                    Equal => (
                        format!("{subject} must be of the same mutability as {callable}"),
                        "This expression",
                        "Must have the same mutability",
                    ),
                };
                let mut diagnostic = error(source_span, message)
                    .label(source)
                    .context(*reason_span, reason);
                diagnostic.help = help.map(str::to_owned);
                diagnostic
            }
            TypeMismatch {
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                sub_or_same,
            } => {
                let relation = match sub_or_same {
                    SubOrSameType::SubType => "is not a subtype of",
                    SubOrSameType::SameType => "is not the same type as",
                    SubOrSameType::SameShape => "does not have the same shape as",
                    SubOrSameType::SameTypeWithSubEffects => "is incompatible with type",
                };
                error(current_span, format!("Type `{current_ty}` {relation} `{expected_ty}`"))
                    .label(format!("Found `{current_ty}`"))
                    .context(*expected_span, format!("Expected `{expected_ty}` here"))
            }
            NamedTypeMismatch {
                current_decl,
                current_span,
                expected_decl,
                expected_span,
                ..
            } => error(
                current_span,
                format!(
                    "Named type `{}` from `{}` is different from named type `{}` from `{}`",
                    current_decl.0,
                    current_decl.1.format_with(source_table),
                    expected_decl.0,
                    expected_decl.1.format_with(source_table),
                ),
            )
            .context(*expected_span, "Expected this named type"),
            PrivateReprAccess {
                type_def,
                alias,
                access_span,
            } => {
                let name = alias.map(|(_, span)| snippet(&span));
                let name = name.as_ref().unwrap_or(&type_def.0);
                error(access_span, format!("Representation of `{name}` is private"))
            }
            InfiniteType { kind, span } => {
                let message = match kind {
                    InfiniteTypeKind::TypeVariableCycle { ty_var, ty } => {
                        format!("Infinite type: `{ty_var}` = `{ty}`")
                    }
                    InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant {
                        ty_var,
                        ty,
                    } => {
                        format!("Infinite type: `{ty_var}` = `{ty}` because every variant branch refers back to the recursive cycle")
                    }
                    InfiniteTypeKind::ProductCycleWithoutSum { name } => {
                        format!("Type `{name}` is infinitely recursive because its cycle does not pass through an enum or variant union")
                    }
                    InfiniteTypeKind::SumCycleWithoutTerminatingVariant { name } => {
                        format!("Type `{name}` is infinitely recursive because every enum or variant-union branch refers back to the recursive cycle")
                    }
                };
                error(span, message)
            }
            InvalidRecursiveType { kind, span } => error(span, kind.message()),
            UnboundTypeVar { ty_var, ty, span } => error(span, format!("Unbound type variable `{ty_var}` in `{ty}`")),
            PrivateRequirementInPublicContract {
                requirement, span, ..
            } => error(span, format!("Cannot publish private requirement `{requirement}`. Its evidence must be constructible for every input type from public requirements")),
            GenericFixedByImpl {
                generic,
                fixed_to,
                requirement,
                span,
            } => error(
                span,
                generic_fixed_by_impl_message(generic, fixed_to, requirement),
            ),
            UndeclaredRequirement {
                requirement,
                unnamed,
                span,
                ..
            } => error(span, undeclared_requirement_message(requirement, *unnamed)),
            PrivateNameInPublicContract {
                item_kind,
                item,
                private_kind,
                private,
                span,
            } => error(
                span,
                format!(
                    "Public {} `{item}` names private {} `{private}`",
                    item_kind.description(),
                    private_kind.description()
                ),
            ).with_help(PRIVATE_NAME_HINT),
            UnresolvedConstraints { constraints, span } => error(
                span,
                format!("Unresolved constraints: `{}`", constraints.join(" ∧ ")),
            ),
            InvalidTupleIndex {
                index,
                index_span,
                tuple_length,
                tuple_span,
            } => error(index_span, format!("Invalid index {index} of a tuple of length {tuple_length}"))
                .context(*tuple_span, format!("This tuple has {tuple_length} elements")),
            InvalidTupleProjection {
                expr_ty,
                expr_span,
                index_span,
            } => error(expr_span, format!("Expected tuple because of `.{}`, but `{expr_ty}` was provided instead", snippet(index_span)))
                .context(*index_span, "This projection requires a tuple"),
            DuplicatedField {
                first_occurrence,
                second_occurrence,
                constructor_span,
                ..
            } => {
                let name = snippet(first_occurrence);
                let text = format!("Duplicated field `{name}`");
                error(first_occurrence, text)
                    .also_at(*second_occurrence)
                    .context(*constructor_span, "Field defined twice here")
            }
            UnboundIndexElement { span } => error(span, UNBOUND_INDEX_ELEMENT.to_owned()),
            InvalidIndexReceiver { ty, span } => error(span, invalid_index_message(ty)),
            InvalidFieldCall { field, span, kind } => {
                let report = error(span, kind.message(*field));
                match kind {
                    InvalidFieldCallKind::Array(Some(call))
                    | InvalidFieldCallKind::MissingField(_, Some(call))
                    | InvalidFieldCallKind::Variant(_, Some(call)) => {
                        let args = call.arguments.iter().map(snippet).map(|arg| {
                            if arg.contains(['\n', '\r']) { "…".to_owned() } else { arg }
                        }).join(", ");
                        report.with_callable_help(
                            format!("The function `{field}` is called as `{field}({args})`"),
                            call.definition,
                        )
                    }
                    InvalidFieldCallKind::Variant(_, None) => {
                        report.with_help("Use `match` to inspect the variant")
                    }
                    InvalidFieldCallKind::Array(None)
                    | InvalidFieldCallKind::MissingField(_, None) => {
                        report.with_help("To call a function, use `f(x, …)`")
                    }
                    InvalidFieldCallKind::NotFunction(_) => report,
                }
            }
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
                field_error(text, site)
            }
            InvalidRecordFieldAccess {
                field,
                record_ty,
                site,
                ctx,
            } => {
                let text = match ctx {
                    InvalidRecordFieldContext::StructuralField => {
                        format!("Expected record because of `.{field}`, but `{record_ty}` was provided instead")
                    }
                    InvalidRecordFieldContext::ProjectionFallback => {
                        format!("No projection `.{field}` found for `{record_ty}`, and structural field lookup requires a record")
                    }
                };
                field_error(text, site)
            }
            InvalidVariantName { name, qualifier, ty, valid } => {
                let written = qualifier.map(|(_, span)| snippet(&span));
                let ty = written.as_ref().unwrap_or(ty);
                let name_text = snippet(name);
                let mut message = format!(
                    "Variant name `{name_text}` does not exist for variant type `{ty}`"
                );
                if !valid.is_empty() {
                    message.push_str(&format!(", valid names are `{}`", valid.join(", ")));
                }
                error(name, message)
            }
            InvalidVariantType { name, ty } => {
                let name_text = snippet(name);
                error(name, format!("Type `{ty}` is not a variant, but variant constructor `{name_text}` requires it"))
            }
            InvalidVariantConstructor { span } => {
                error(span, "Invalid variant constructor path".to_string())
            }
            ReturnOutsideFunction { span } => error(span, "Return statement can only be used inside a function, but found within an expression".to_string()),
            IsNotCorrectProductType {
                expected,
                supplied,
                type_def,
                what,
                instantiation_span,
            } => {
                let syntax = |shape: &ProductShape| match shape {
                    ProductShape::Unit => "no arguments",
                    ProductShape::Record => "named fields in braces",
                    ProductShape::Tuple => "positional arguments in parentheses",
                };
                let what = match what {
                    WhatIsNotAProductType::EnumVariant(tag) => {
                        format!("Variant `{tag}` of `{}`", type_def.0)
                    }
                    WhatIsNotAProductType::Struct => format!("`{}`", type_def.0),
                };
                error(
                    instantiation_span,
                    format!("{what} expects {}, found {}", syntax(expected), syntax(supplied)),
                )
            }
            InvalidStructField {
                type_def,
                field_span,
                instantiation_span,
                ..
            } => {
                let field_name = snippet(field_span);
                error(field_span, format!("Field `{field_name}` does not exist in `{}`", type_def.0))
                    .context(*instantiation_span, "In this construction")
            }
            MissingStructField {
                type_def,
                field_name,
                instantiation_span,
            } => error(instantiation_span, format!("Field `{field_name}` from `{}` is missing here", type_def.0)),
            InconsistentADT {
                a_type,
                a_span,
                b_type,
                b_span,
            } => {
                let a_name = a_type.adt_kind();
                let b_name = b_type.adt_kind();
                error(a_span, format!("Data type {a_name} is different from data type {b_name}")).also_at(*b_span)
            }
            InconsistentPattern {
                a_type,
                a_span,
                b_type,
                b_span,
            } => error(
                a_span,
                format!("Pattern expects a {}, but {} was provided instead", a_type.name(), b_type.name()),
            )
            .also_at(*b_span),
            DuplicatedVariant {
                first_occurrence,
                second_occurrence,
                ctx_span,
                ..
            } => {
                let name = snippet(first_occurrence);
                let text = format!("Duplicated variant `{name}`");
                error(first_occurrence, text)
                    .also_at(*second_occurrence)
                    .context(*ctx_span, "Variant defined twice here")
            }
            VariantNameConflictsWithType { name, span } => error(span, format!("Variant name `{name}` conflicts with a type name. Variant alternatives introduce tags, not value-type union members. Use a distinct tag name with the type as payload, for example `TagName({name})`.")),
            ReservedName { name, span } => error(span, format!("`{name}` is reserved for the type of computations that never produce a value. It cannot name a variant or a type.")),
            RecordWildcardPatternNotAtEnd {
                pattern_span,
                wildcard_span,
            } => error(pattern_span, "Record wildcard pattern .. must be at the end of the pattern".to_string())
                .context(*wildcard_span, "Move this wildcard to the end"),
            TraitImplNotFound {
                trait_ref,
                input_tys,
                fn_span,
            } => error(fn_span, format!("Implementation of trait `{trait_ref}` over types `{}` not found", input_tys.join(", "))),
            TraitImplOutputEffectsMismatch {
                trait_ref,
                input_tys,
                mismatches,
                fn_span,
            } => error(
                fn_span,
                format!(
                    "Implementation of trait `{trait_ref}` over types `{}` declares {}",
                    input_tys.join(", "),
                    format_output_effect_mismatches(mismatches)
                ),
            ),
            CompilerLimitExceeded(limit) => error(&limit.span, limit.to_string()),
            ApplyingImplUnknown {
                trait_ref,
                input_tys,
                fn_span,
            } => error(fn_span, applying_impl_unknown_message(trait_ref, input_tys)),
            OutputEffectNotChosen {
                trait_ref,
                input_tys,
                effect,
                could_be_input_tys,
                written_by,
                span,
            } => error(
                span,
                output_effect_not_chosen_message(
                    trait_ref,
                    input_tys,
                    effect,
                    could_be_input_tys,
                    written_by.as_ref(),
                ),
            ),
            TraitSolverRecursionLimitExceeded {
                trait_ref,
                input_tys,
                fn_span,
            } => error(fn_span, format!("Recursion limit exceeded while solving trait implementation for `{trait_ref}` over types `{}`", input_tys.join(", "))),
            TraitSolverCycleDetected {
                trait_ref,
                input_tys,
                fn_span,
            } => error(fn_span, format!("Cycle detected while solving trait implementation for `{trait_ref}` over types `{}`", input_tys.join(", "))),
            MethodsNotPartOfTrait { trait_ref, spans } => {
                return spans
                    .iter()
                    .map(|span| {
                        error(
                            span,
                            format!(
                                "Method `{}` is not part of trait `{}`",
                                snippet(span),
                                trait_ref
                            ),
                        )
                    })
                    .collect();
            }
            TraitMethodImplsMissing {
                trait_ref,
                missings,
                impl_span,
            } => error(
                impl_span,
                format!(
                    "Implementation of trait `{}` is missing methods: `{}`",
                    trait_ref,
                    missings
                        .iter()
                        .map(<ustr::Ustr as AsRef<str>>::as_ref)
                        .join(", "),
                ),
            ),
            InvalidTraitAssociatedConstImpl {
                trait_ref,
                kind,
                span,
            } => error(span, kind.message(trait_ref)),
            TraitImplOrphanRuleViolation {
                trait_ref,
                input_tys,
                impl_span,
            } => error(impl_span, format!("Implementation of foreign trait `{trait_ref}` over types `{}` violates the orphan rule", input_tys.join(", "))).with_help(ORPHAN_RULE_HINT),
            PublicTraitImplMentionsPrivateType {
                trait_ref,
                private_ty,
                impl_span,
            } => error(impl_span, format!("Public implementation of trait `{trait_ref}` mentions private type `{private_ty}`")).with_help(PRIVATE_IMPL_HINT),
            TraitImplForAnonymousStructuralType {
                input_ty,
                impl_span,
            } => error(impl_span, format!("Trait implementations for anonymous structural type `{input_ty}` are not allowed; define a named type and implement the trait for it instead",)),
            TraitImplInputRestrictsEffect {
                trait_ref,
                input_ty,
                restriction,
                impl_span,
            } => error(
                impl_span,
                impl_effect_restriction_message(trait_ref, input_ty, *restriction),
            ),
            TraitImplEffectsMismatch { input_ty, fn_span } => {
                error(fn_span, format!("The impl selected by the types of `{input_ty}` does not accept their effects, and effects cannot select another impl",))
            }
            InferenceBlockedByPendingImpls { blocked } => {
                return blocked
                    .iter()
                    .map(|(span, _)| error(span, "Cannot infer the types of this item, because it depends on an impl that depends on it".into()).with_help(WRITE_IMPL_INTERFACE_ADVICE))
                    .collect();
            }
            TraitImplOutputNotDetermined {
                trait_ref,
                output_ty,
                impl_span,
            } => error(impl_span, format!("Output `{output_ty}` of the implementation of trait `{trait_ref}` is not determined by its input types; each type variable of an output must occur in the inputs or be an output of a constraint on them",)),
            TraitImplNativeOnly {
                trait_ref,
                impl_span,
            } => error(impl_span, format!("Trait `{trait_ref}` can only be implemented by trusted native code")),
            TraitImplSealed {
                trait_ref,
                impl_span,
            } => error(impl_span, format!("Trait `{trait_ref}` is sealed: only its module can implement it")),
            OverlappingTraitImpls {
                trait_ref,
                input_tys,
                impl_span,
                existing_impl,
                existing_span,
                effects_ignored,
                ..
            } => {
                let mut diagnostic = error(
                    impl_span,
                    format!(
                        "Implementation of trait `{trait_ref}` over types `{}` overlaps with existing impl `{existing_impl}`{}",
                        input_tys.join(", "),
                        overlap_effects_hint(*effects_ignored),
                    ),
                );
                if let Some(existing_span) = existing_span {
                    diagnostic = diagnostic.context(*existing_span, "Existing implementation");
                }
                diagnostic
            }
            TraitMethodArgCountMismatch {
                trait_ref,
                method_name,
                expected,
                got,
                args_span,
                ..
            } => error(
                args_span,
                format!("Method `{}` of trait `{}` expects {} arguments, got {}", method_name, trait_ref, expected, got),
            ),
            TraitMethodEffectMismatch {
                trait_ref,
                method_name,
                expected,
                got,
                span,
                names,
            } => error(
                span,
                format!(
                    "Method `{}` of trait `{}` has effects `{}`, but implementation has effects `{}`",
                    method_name,
                    trait_ref,
                    NamedEffectRow(expected, names),
                    NamedEffectRow(got, names),
                ),
            ),
            TraitOutputEffectMismatch {
                trait_ref,
                output,
                source,
                target,
                span,
                names,
                source_span,
                ..
            } => error(
                span,
                format!(
                    "Output effect `{}` of trait `{}` does not fit: `{}` is not included in `{}`",
                    output,
                    trait_ref,
                    NamedEffectRow(source, names),
                    NamedEffectRow(target, names),
                ),
            )
            .context(*source_span, "Source of this effect"),
            CompilerOnlyTraitMethodUse {
                trait_ref,
                method_name,
                span,
            } => error(span, format!("Method `{trait_ref}::{method_name}` is compiler-only and cannot be used in Ferlium source")),
            UnsafeFeatureUseNotAllowed { feature, span } => error(span, format!("Unsafe feature `{feature}` cannot be used in this context")),
            InvalidLoopControl {
                control,
                kind,
                span,
            } => error(span, kind.message(*control)),
            IdentifierBoundMoreThanOnceInAPattern {
                first_occurrence,
                second_occurrence,
                ..
            } => {
                let name_text = snippet(first_occurrence);
                let text = format!("Identifier `{name_text}` bound more than once in a pattern");
                error(first_occurrence, text).also_at(*second_occurrence)
            }
            DuplicatedLiteralPattern {
                first_occurrence,
                second_occurrence,
                ..
            } => {
                let name_text = snippet(first_occurrence);
                let text = format!("Duplicated literal pattern `{name_text}`");
                error(first_occurrence, text).also_at(*second_occurrence)
            }
            EmptyMatchBody { span } => error(span, "Match body cannot be empty".to_string()),
            MissingMatchVariants { span, ty, missing } => {
                error(span, missing_variants_message(ty, missing))
            }
            NonExhaustivePattern {
                span,
                ty,
                missing,
                has_more,
            } => error(span, missing_value_message(ty, missing, *has_more)),
            TypeValuesCannotBeEnumerated { span, ty } => error(span, wildcard_arm_message(ty)),
            MutablePathsOverlap {
                a_span,
                b_span,
                fn_span,
            } => error(
                a_span,
                format!(
                    "Mutable path `{}` overlaps with `{}` when calling function `{}`",
                    snippet(a_span),
                    snippet(b_span),
                    snippet(fn_span)
                ),
            )
            .also_at(*b_span)
            .context(*fn_span, "Both paths are passed to this function"),
            ExclusiveAccessOverlap {
                target_span,
                access_span,
                scope_span,
            } => {
                let mut diagnostic = error(
                    access_span,
                    format!(
                        "Cannot access `{}` while `{}` is already in use through a mutable access",
                        snippet(access_span),
                        snippet(target_span)
                    ),
                )
                .also_at(*target_span)
                .label("Mutable access starts here")
                .context(*scope_span, "Mutable access lasts until this access finishes");
                diagnostic.help = Some("Separate the overlapping accesses so one finishes before the other starts".into());
                diagnostic
            }
            InvalidBracesInStringFormatting { span } => {
                error(span, INVALID_FORMAT_BRACES.to_string())
            }
            UndefinedVarInStringFormatting {
                var_span,
                string_span,
            } => error(var_span, format!("Undefined variable `{}` used in string formatting", snippet(var_span)))
                .context(*string_span, "In this formatted string"),
            InvalidEffectInclusion {
                source,
                source_span,
                target,
                names,
                target_span,
                ..
            } => error(
                source_span,
                format!(
                    "Effect `{}` is not included in `{}`",
                    NamedEffectRow(source, names),
                    NamedEffectRow(target, names)
                ),
            )
            .context(*target_span, "Required effect"),
            UnknownProperty {
                scope,
                variable,
                span,
                ..
            } => error(span, format!("Unknown property `{scope}.{variable}`")),
            InvalidSubscriptDefinition {
                subject,
                kind,
                span,
            } => {
                let diagnostic = error(span, kind.message(*subject));
                if *kind == InvalidSubscriptDefinitionKind::ReadActsAfterYield {
                    diagnostic.with_help(READ_ACTS_AFTER_YIELD_HINT)
                } else {
                    diagnostic
                }
            }
            InvalidSubscriptUse { name, kind, span } => error(span, kind.message(*name)),
            InvalidYield { kind, span } => {
                let diagnostic = error(span, kind.message().to_string());
                if *kind == InvalidYieldKind::NotAccessorOwned {
                    diagnostic.with_help("To yield a copy of `v`, write `let n = v; yield n`, or `let mut n = v; yield n` in a `mut` member")
                } else {
                    diagnostic
                }
            }
            UnsupportedSubscriptFeature { kind, span } => error(span, kind.message().to_string()),
            Unsupported { span, reason } => error(span, reason.to_string()),
            CircularImportDependency {
                origin,
                import_chain,
                span,
            } => error(
                span,
                format!(
                    "Circular import dependency detected `{origin}`: {} -> `{}`",
                    import_chain.iter().map(|s| format!("`{s}`")).join(" -> "),
                    import_chain[0],
                ),
            ),
            Internal {
                span,
                error: detail,
            } => error(span, format!("Internal compiler error: {detail}")),
        };
        vec![diagnostic]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn plain_text_names_the_type_relation_and_keeps_both_locations() {
        let mut sources = SourceTable::default();
        let source = sources.add_source("probe".into(), r#"let é: bool = "abc"; é"#.into());
        for (sub_or_same, relation) in [
            (SubOrSameType::SubType, "is not a subtype of"),
            (SubOrSameType::SameType, "is not the same type as"),
        ] {
            let error = CompilationError::new(CompilationErrorImpl::TypeMismatch {
                current_ty: "string".into(),
                current_span: Location::new(15, 20, source),
                expected_ty: "bool".into(),
                expected_span: Location::new(8, 12, source),
                sub_or_same,
            });
            assert_eq!(
                error.format_with(&sources).to_string(),
                format!(
                    "Type `string` {relation} `bool`\n  probe:1:15: `\"abc\"` — Found `string`\n  probe:1:8: `bool` — Expected `bool` here"
                )
            );
        }
    }
}
