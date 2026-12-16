// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    fmt::{self, Debug, Display},
    iter::once,
    mem,
    ops::Deref,
};

use enum_as_inner::EnumAsInner;
use itertools::Itertools;
use ustr::Ustr;

use crate::{
    FxHashMap,
    ast::{self, PatternType, PropertyAccess},
    containers::iterable_to_string,
    format::{FormatWith, escape_identifier},
    module::{
        GenericNames, GenericScope, ImplHeader, ModuleEnv, ModuleId, SubscriptMemberKind, TraitId,
        TypeDefId, id::Id, path::Path,
    },
    parser::location::{Location, SourceTable},
    types::{
        effects::{EffType, EffectNames, EffectRow, EffectVar, NamedEffectRow},
        r#type::{
            ArgumentId, TYPE_HEIGHT_LIMIT, TYPE_SIZE_LIMIT, Type, TypeDisplayEnv,
            TypeLimitExceeded, TypeVar,
        },
        type_inference::unify::SubOrSameType,
        type_like::TypeLike,
        type_scheme::PubTypeConstraint,
    },
};

pub type LocatedError = (String, Location);

/// The compiler resource whose implementation limit was exceeded.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompilerLimitKind {
    ZeroSizedResultNodes,
    ZeroSizedResultDepth,
    /// See `TYPE_HEIGHT_LIMIT`.
    TypeHeight,
    /// See `TYPE_SIZE_LIMIT`.
    TypeSize,
    /// See `REPRESENTATION_HEIGHT_LIMIT`.
    RepresentationHeight,
    /// See `REPRESENTATION_SIZE_LIMIT`.
    RepresentationSize,
    /// See `VALUE_SIZE_LIMIT`.
    ValueSize,
    /// See `REDUCTION_WORK_LIMIT`.
    ReductionSteps,
    /// Dictionaries built inside one another, bounded by `REDUCTION_WORK_LIMIT`.
    DictionaryDepth,
}

impl Display for CompilerLimitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ZeroSizedResultNodes => "zero-sized result reconstruction nodes",
            Self::ZeroSizedResultDepth => "zero-sized result nesting depth",
            Self::TypeHeight => "type height",
            Self::TypeSize => "type size",
            Self::RepresentationHeight => "representation height",
            Self::RepresentationSize => "representation size",
            Self::ValueSize => "value size",
            Self::ReductionSteps => "private requirement reduction steps",
            Self::DictionaryDepth => "dictionary construction depth",
        })
    }
}

/// A bounded compiler operation could not complete within its implementation limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompilerLimit {
    pub kind: CompilerLimitKind,
    pub actual: usize,
    pub limit: usize,
    pub span: Location,
}

impl From<TypeLimitExceeded> for CompilerLimit {
    /// A limit without a span, which `InternalCompilationError::locate_limit` fills in.
    fn from(error: TypeLimitExceeded) -> Self {
        let (kind, actual, limit) = match error {
            TypeLimitExceeded::Height(actual) => {
                (CompilerLimitKind::TypeHeight, actual, TYPE_HEIGHT_LIMIT)
            }
            TypeLimitExceeded::Size(actual) => {
                (CompilerLimitKind::TypeSize, actual, TYPE_SIZE_LIMIT)
            }
        };
        Self {
            kind,
            actual: actual as usize,
            limit: limit as usize,
            span: Location::new_synthesized(),
        }
    }
}

impl Display for CompilerLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Compiler limit exceeded: {} ({} > {})",
            self.kind, self.actual, self.limit
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ADTAccessType {
    RecordAccess,
    TupleProject,
    Variant,
}
impl ADTAccessType {
    pub fn adt_kind(&self) -> &'static str {
        use ADTAccessType::*;
        match self {
            RecordAccess => "record",
            TupleProject => "tuple",
            Variant => "variant",
        }
    }
}

/// What to tell when a mutability error comes from a mode that is by value only by default.
pub const MUTABILITY_BY_DEFAULT_HINT: &str =
    "nothing else decides how the callable takes this argument: annotate its type to decide";

pub(crate) const INVALID_FORMAT_BRACES: &str = "Invalid braces in formatted string. Use `{name}` for a local variable or `{{` and `}}` for literal braces. Bind expressions to a variable first.";

/// What to tell when a callable that mutates an argument is given where one that takes that
/// argument by value is expected.
pub const CALLABLE_ARGUMENT_HINT: &str = "if an unannotated parameter receives the callable, annotate that parameter to accept one that mutates its argument";

/// What to tell when items cannot be inferred as they depend on each other through impls: what
/// an impl writes for the others not to wait for its inference.
pub const WRITE_IMPL_INTERFACE_ADVICE: &str = "Give each impl a header with all its types, such as `impl Trait for int`. If the impl has generic parameters, also give it a `where` clause that writes every type, without `_` or `..`, and write the type of a generic parameter that the input types of the header do not name. Or stop calling the function from the impl";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutabilityMustBeWhat {
    Mutable,
    Constant,
    Equal,
}

/// What a mutability error is about: the value at its source span, or the argument at that
/// index of the function type at its source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutabilityMustBeContext {
    Value,
    FnTypeArg(ArgumentId),
}

impl MutabilityMustBeContext {
    /// Describes the constrained entity, given the rendering of the source span.
    pub fn subject(self, source: &str) -> String {
        match self {
            Self::Value => format!("Expression {source}"),
            Self::FnTypeArg(argument) => {
                format!("Argument {} of {source}", argument.as_index() + 1)
            }
        }
    }

    /// If the error is about an argument of a callable that must be mutable, tells it as what
    /// it is: `callable` takes that argument as mutable, where `expecting` asks for a
    /// callable that takes it by value, `by_default` if nothing else decided so.
    pub fn callable_mismatch(
        self,
        expecting: &str,
        callable: &str,
        by_default: bool,
    ) -> Option<String> {
        let Self::FnTypeArg(argument) = self else {
            return None;
        };
        let argument = argument.as_index() + 1;
        Some(if by_default {
            format!(
                "{callable} takes its argument {argument} as mutable, but is used as taking it by value"
            )
        } else {
            format!(
                "{callable} takes its argument {argument} as mutable, but {expecting} expects a callable that takes it by value"
            )
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DuplicatedFieldContext {
    Record,
    Struct,
}
impl DuplicatedFieldContext {
    pub fn as_str(&self) -> &'static str {
        use DuplicatedFieldContext::*;
        match self {
            Record => "record",
            Struct => "struct",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DuplicatedVariantContext {
    Match,
    Enum,
    Variant,
}
impl DuplicatedVariantContext {
    pub fn as_str(&self) -> &'static str {
        use DuplicatedVariantContext::*;
        match self {
            Match => "match",
            Enum => "enum",
            Variant => "variant union",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WhichProductTypeIsNot {
    Unit,
    Record,
    Tuple,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WhatIsNotAProductType {
    EnumVariant(Ustr),
    Struct,
}
impl WhatIsNotAProductType {
    pub fn from_tag(tag: Option<Ustr>) -> Self {
        tag.map_or(Self::Struct, Self::EnumVariant)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GenericParamsOwner {
    TypeDef { name: Ustr },
    TypeAlias { name: Ustr },
    Function { name: Ustr },
    Trait { name: Ustr },
    TraitImpl { trait_name: Ustr },
}

impl GenericParamsOwner {
    pub fn description(&self) -> String {
        match self {
            Self::TypeDef { name } => format!("type definition `{name}`"),
            Self::TypeAlias { name } => format!("type alias `{name}`"),
            Self::Function { name } => format!("function `{name}`"),
            Self::Trait { name } => format!("trait `{name}`"),
            Self::TraitImpl { trait_name } => format!("impl of trait `{trait_name}`"),
        }
    }
}

/// A kind of public item, whose contract names only public traits and types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublicItemKind {
    Function,
    Subscript,
    TypeDef,
    TypeAlias,
    Trait,
}

impl PublicItemKind {
    pub fn description(&self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Subscript => "subscript",
            Self::TypeDef => "type",
            Self::TypeAlias => "type alias",
            Self::Trait => "trait",
        }
    }
}

/// A kind of private name that the contract of a public item may not name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrivateNameKind {
    TypeDef,
    Trait,
}

impl PrivateNameKind {
    pub fn description(&self) -> &'static str {
        match self {
            Self::TypeDef => "type",
            Self::Trait => "trait",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidGenericParamsKind {
    DuplicateParam { name: Ustr },
    DuplicateEffectParam { name: Ustr },
    PrimitiveEffectParam { name: Ustr },
    AliasEffectParam { name: Ustr },
    RestrictedTypeParameter { name: Ustr },
}

impl InvalidGenericParamsKind {
    pub fn message(&self, owner: GenericParamsOwner) -> String {
        match self {
            Self::RestrictedTypeParameter { name } => format!(
                "Generic type parameter `{name}` in {} must remain independent and polymorphic",
                owner.description()
            ),
            Self::DuplicateParam { name } => {
                format!(
                    "Duplicate generic type parameter `{name}` in {}",
                    owner.description()
                )
            }
            Self::DuplicateEffectParam { name } => {
                format!(
                    "Duplicate generic effect parameter `{name}` in {}",
                    owner.description()
                )
            }
            Self::AliasEffectParam { name } => {
                let mut owner = owner.description();
                if let Some(first) = owner.get_mut(..1) {
                    first.make_ascii_uppercase();
                }
                format!("{owner} cannot declare effect parameter `{name}`")
            }
            Self::PrimitiveEffectParam { name } => {
                format!(
                    "Generic effect parameter `{name}` in {} has the name of a primitive effect, \
                     which `{name}` always means",
                    owner.description()
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidTraitConstraintKind {
    UnknownInputBinding {
        name: Ustr,
    },
    DuplicateInputBinding {
        name: Ustr,
    },
    MissingInputBindings {
        names: Vec<Ustr>,
    },
    UnknownOutputBinding {
        name: Ustr,
    },
    DuplicateOutputBinding {
        name: Ustr,
    },
    MissingOutputBindings {
        names: Vec<Ustr>,
        /// Whether `_` may stand for an output here, as in a requirement of a function, an
        /// impl or a subscript.
        holes_allowed: bool,
    },
    /// `_` stands for an output where only a requirement of a function, an impl or a subscript
    /// may have one.
    HoleNotAllowed,
    UnknownOutputEffectBinding {
        name: Ustr,
    },
    DuplicateOutputEffectBinding {
        name: Ustr,
    },
    MissingOutputEffectBindings {
        names: Vec<Ustr>,
    },
    ExpectedNamedInputs {
        expected_count: usize,
    },
    WrongNumberOfInputBindings {
        expected_count: usize,
        got_count: usize,
    },
}

impl InvalidTraitConstraintKind {
    pub fn message(&self, trait_name: &str) -> String {
        use InvalidTraitConstraintKind::*;
        match self {
            UnknownInputBinding { name } => {
                format!("Unknown input type parameter `{name}` for trait `{trait_name}`")
            }
            DuplicateInputBinding { name } => {
                format!("Duplicate input type parameter `{name}` for trait `{trait_name}`")
            }
            MissingInputBindings { names } => format!(
                "Missing input type parameters {} for trait `{trait_name}`",
                iterable_to_string(names, ", ")
            ),
            UnknownOutputBinding { name } => {
                format!("Unknown output type parameter `{name}` for trait `{trait_name}`")
            }
            DuplicateOutputBinding { name } => {
                format!("Duplicate output type parameter `{name}` for trait `{trait_name}`")
            }
            MissingOutputBindings {
                names,
                holes_allowed,
            } => {
                let mut message = format!(
                    "Missing output type parameters {} for trait `{trait_name}`",
                    iterable_to_string(names, ", ")
                );
                if *holes_allowed {
                    message.push_str(&format!(
                        ": write `{} = _` to infer it",
                        names.first().map_or("Output", |name| name.as_str())
                    ));
                }
                message
            }
            HoleNotAllowed => format!(
                "Only the outputs of a requirement of a function, an impl or a subscript can be `_`, not those of trait `{trait_name}` here"
            ),
            UnknownOutputEffectBinding { name } => {
                format!("Unknown output effect parameter `{name}` for trait `{trait_name}`")
            }
            DuplicateOutputEffectBinding { name } => {
                format!("Duplicate output effect parameter `{name}` for trait `{trait_name}`")
            }
            MissingOutputEffectBindings { names } => format!(
                "Missing output effect parameters {} for trait `{trait_name}`",
                iterable_to_string(names, ", ")
            ),
            ExpectedNamedInputs { expected_count } => format!(
                "Trait `{trait_name}` expects {expected_count} named input type parameters in this constraint"
            ),
            WrongNumberOfInputBindings {
                expected_count,
                got_count,
            } => format!(
                "Trait `{trait_name}` expects {expected_count} input type parameters in this constraint, got {got_count}"
            ),
        }
    }
}

/// A requirement that a default method needs and its trait lacks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MissingRequirement {
    /// Valid source for a `where` clause.
    WhereClause(String),
    /// A description that has no source form.
    Description(String),
}

#[derive(Debug, Clone)]
pub enum InvalidFieldCallKind<T> {
    /// Conflicting variant and field constraints can leave the type unsolved.
    Variant(Option<T>),
    Array,
    MissingField(T),
    NotFunction(T),
}

impl InvalidFieldCallKind<String> {
    pub fn message(&self, field: Ustr) -> String {
        let field = escape_identifier(&field);
        let hint = "To call a function, use `f(x, …)`";
        match self {
            Self::Variant(ty) => {
                let subject = ty
                    .as_ref()
                    .map_or_else(|| "This variant".to_string(), |ty| format!("Type `{ty}`"));
                format!("{subject} has no field `{field}`. Use `match` to inspect the variant")
            }
            Self::Array => format!("Arrays have no public field `{field}`. {hint}"),
            Self::MissingField(ty) => format!("Type `{ty}` has no field `{field}`. {hint}"),
            Self::NotFunction(ty) => {
                format!("Field `{field}` is not a function. Its type is `{ty}`")
            }
        }
    }
}

pub const UNBOUND_INDEX_ELEMENT: &str = "Cannot determine the type of this element";

pub fn invalid_index_message(ty: &str) -> String {
    format!("Cannot index a value of type `{ty}`. Indexing requires an array")
}

pub fn undeclared_assignment_message(name: Ustr, needs_mut: bool) -> String {
    let name = escape_identifier(&name);
    let binding = if needs_mut { "let mut" } else { "let" };
    format!(
        "Cannot assign to undeclared variable `{name}`. Use `{binding} {name} = …;` to declare it"
    )
}

pub(crate) fn missing_variants_message(ty: &str, missing: &[Ustr]) -> String {
    let noun = if missing.len() == 1 {
        "variant"
    } else {
        "variants"
    };
    let tags = missing.iter().map(|tag| format!("`{tag}`")).join(", ");
    format!("Non-exhaustive match on `{ty}`. Missing {noun} {tags}")
}

pub(crate) fn missing_value_message(ty: &str, missing: &str, has_more: bool) -> String {
    let description = if has_more {
        "Missing values include"
    } else {
        "Missing value"
    };
    format!("Non-exhaustive match on `{ty}`. {description} `{missing}`")
}

pub(crate) fn wildcard_arm_message(ty: &str) -> String {
    format!("Non-exhaustive match on `{ty}`. Add a `_` arm to cover the remaining values")
}

/// Say what effect arguments `subject` gives to `type_name`, and how to give them to a function
/// type instead, if `function_type_span` shows that this is what the source may mean.
pub(crate) fn effect_arguments_message(
    subject: &str,
    type_name: Ustr,
    expected: usize,
    got: usize,
    function_type_span: Option<Location>,
    source_table: &SourceTable,
) -> String {
    let count = |count: usize| match count {
        0 => "no effect arguments".to_string(),
        1 => "1 effect argument".to_string(),
        count => format!("{count} effect arguments"),
    };
    let takes = match expected {
        0 => "none".to_string(),
        expected => expected.to_string(),
    };
    let mut message = format!(
        "{subject} gives {} to `{type_name}`, which takes {takes}.",
        count(got)
    );
    if let Some(span) = function_type_span
        && let Some(entry) = source_table.get_source_entry(span.source_id())
    {
        let function_type = entry.get_snippet(span.start_usize(), span.end_usize());
        message.push_str(&format!(
            " To put the effect on the function type, wrap that type in parentheses: `({})`.",
            function_type.trim()
        ));
    }
    message
}

/// How to satisfy the orphan rule.
pub(crate) const ORPHAN_RULE_HINT: &str = "an implementation of a trait of another module needs an input whose outermost type is defined in this module, with no bare type parameter in the inputs before it; wrap a generic input in a type of this module, or declare the trait's parameters in another order";

/// Why a public contract cannot name a private trait or type.
pub(crate) const PRIVATE_NAME_HINT: &str = "the contract of a public item may only name public traits and types; make it public, and mark a type `#[private_repr]` to keep its representation private";

/// The message of an error for a requirement that a complete `where` clause neither writes nor
/// implies, and that the definition cannot solve. `unnamed` tells whether it is on a type that
/// no generic names, so that the clause cannot write it as is.
pub(crate) fn undeclared_requirement_message(
    requirement: &impl fmt::Display,
    unnamed: bool,
) -> String {
    if unnamed {
        format!(
            "Requirement `{requirement}` is on a type that no generic names, and cannot be solved here: name the type with a generic and write the requirement in the `where` clause, or end the clause with `..` to infer it"
        )
    } else {
        format!(
            "Requirement `{requirement}` is not among the written requirements, and cannot be solved here: write it in the `where` clause, or end the clause with `..` to infer it"
        )
    }
}

/// An output effect that inference does not choose, see
/// [`CompilationErrorImpl::OutputEffectNotChosen`].
pub(crate) fn output_effect_not_chosen_message(
    trait_ref: &impl fmt::Display,
    input_tys: &[String],
    effect: &impl fmt::Display,
    could_be_input_tys: &[String],
    written_by: Option<&(impl fmt::Display, Vec<String>, impl fmt::Display)>,
) -> String {
    let (inputs, could_be) = (input_tys.join(", "), could_be_input_tys.join(", "));
    match written_by {
        Some((by_trait, by_inputs, by_effect)) => format!(
            "Write the output effect `{by_effect}` of `{by_trait}` for `{}`: inference does not choose it, as `{trait_ref}` for `{inputs}` could still be the same requirement as for `{could_be}`, which bounds it differently",
            by_inputs.join(", "),
        ),
        None => format!(
            "Inference does not choose the output effect `{effect}` of `{trait_ref}` for `{inputs}`, as it could still be the same requirement as for `{could_be}`, which bounds it differently: write the types that tell them apart"
        ),
    }
}

/// An implementation that may apply or not, see [`CompilationErrorImpl::ApplyingImplUnknown`].
pub(crate) fn applying_impl_unknown_message(
    trait_ref: &impl fmt::Display,
    input_tys: &[String],
) -> String {
    format!(
        "Cannot tell whether an implementation of `{trait_ref}` applies to `{}`: an effect that its prerequisites read does not settle. Either they depend on one another: write those effects in the implementation's `where` clause. Or requirements of the functions being inferred state the output effect of one trait application differently: write the same effect in each",
        input_tys.join(", ")
    )
}

/// A written generic that an implementation fixes, see
/// [`CompilationErrorImpl::GenericFixedByImpl`].
pub(crate) fn generic_fixed_by_impl_message(
    generic: &impl fmt::Display,
    fixed_to: &impl fmt::Display,
    requirement: &impl fmt::Display,
) -> String {
    format!(
        "Generic `{generic}` can only be `{fixed_to}`: an implementation applies to `{requirement}` and gives `{fixed_to}` for it. Write `{fixed_to}` in place of `{generic}`"
    )
}

/// When an implementation is private.
pub(crate) const PRIVATE_IMPL_HINT: &str = "an implementation is private only when its first input defined in this module, with no bare type parameter before it, is a private type; otherwise it is public, and its inputs and outputs must be public";

/// Why requirements on effects do not keep two impls apart, if they might be meant to.
pub(crate) fn overlap_effects_hint(effects_ignored: bool) -> &'static str {
    if effects_ignored {
        ". Requirements on effects do not separate impls, because effects cannot select impls"
    } else {
        ""
    }
}

/// How an impl restricts effects, which never select impls.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImplEffectRestriction {
    /// An input fixes the effect of a function.
    FixedInInput,
    /// An effect variable occurs twice in the inputs.
    RepeatedInInput,
}

/// Explain why an impl may not restrict effects.
pub(crate) fn impl_effect_restriction_message(
    trait_name: &str,
    ty: &str,
    restriction: ImplEffectRestriction,
) -> String {
    match restriction {
        ImplEffectRestriction::FixedInInput => format!(
            "Impl of `{trait_name}` for `{ty}` fixes the effect of a function in its input, but effects cannot select impls. Use an effect variable instead, such as `impl<! E>`; if the methods call that function, also declare `E` as an output effect of the trait"
        ),
        ImplEffectRestriction::RepeatedInInput => format!(
            "Impl of `{trait_name}` for `{ty}` uses the same effect variable twice, which would make the impl depend on two functions having the same effect, but effects cannot select impls. Use a separate variable for each function; to require equal effects, repeat a type variable or use a where clause"
        ),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidDefaultMethodKind {
    SpecializedTypeParameter,
    RestrictedEffectParameter,
    UndeclaredConstraint,
}

impl InvalidDefaultMethodKind {
    pub fn message(self) -> &'static str {
        match self {
            Self::SpecializedTypeParameter => {
                "the body specializes or identifies declared type parameters"
            }
            Self::RestrictedEffectParameter => "the body restricts declared effect parameters",
            Self::UndeclaredConstraint => {
                "the body requires constraints not provided by the declaration"
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidTraitDefinitionKind {
    InvalidDefaultMethod {
        method_name: Ustr,
        reason: InvalidDefaultMethodKind,
        /// The requirement the declaration lacks, if that is the reason and it can be named.
        missing_constraint: Option<MissingRequirement>,
    },
    MissingInputTypes,
    DuplicateItem {
        name: Ustr,
    },
    InvalidConstraintTypeVar {
        ty_var: TypeVar,
    },
    MissingInputTypeVarInMethod {
        method_name: Ustr,
        ty_var: TypeVar,
    },
    UnreachableConstraintInputTypeVar {
        method_name: Ustr,
        constraint_index: usize,
    },
}

impl InvalidTraitDefinitionKind {
    pub fn message(&self, trait_name: Ustr) -> String {
        use InvalidTraitDefinitionKind::*;
        match self {
            InvalidDefaultMethod {
                method_name,
                reason,
                missing_constraint,
            } => match missing_constraint {
                Some(MissingRequirement::WhereClause(clause)) => format!(
                    "Default method `{trait_name}::{method_name}` requires `{clause}`, which the trait declaration does not provide. Consider adding `{clause}` to the trait's where clause"
                ),
                Some(MissingRequirement::Description(description)) => format!(
                    "Default method `{trait_name}::{method_name}` requires `{description}`, which the trait declaration does not provide"
                ),
                None => format!(
                    "Default method `{trait_name}::{method_name}` does not satisfy its declaration: {}",
                    reason.message()
                ),
            },
            MissingInputTypes => {
                format!("Trait `{trait_name}` must have at least one input type parameter")
            }
            DuplicateItem { name } => {
                format!("Trait item `{trait_name}::{name}` is defined more than once")
            }
            InvalidConstraintTypeVar { ty_var } => format!(
                "Trait `{trait_name}` refers to invalid type variable `{ty_var}` in its where clause"
            ),
            MissingInputTypeVarInMethod {
                method_name,
                ty_var,
            } => format!(
                "Trait method `{trait_name}::{method_name}` must mention input type variable `{ty_var}` in its signature"
            ),
            UnreachableConstraintInputTypeVar {
                method_name,
                constraint_index,
            } => format!(
                "Trait method `{trait_name}::{method_name}` cannot use where-clause constraint #{} because its input types are not reachable from the method signature or earlier constraints",
                constraint_index + 1
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedTraitDefinitionKind {
    GenericMethod {
        method_name: Ustr,
        quantifier: TypeVar,
    },
    GenericEffect {
        method_name: Ustr,
        effect_vars: Vec<EffectVar>,
    },
    GenericConstraints {
        method_name: Ustr,
        constraint_count: usize,
    },
    /// A deriver on a trait with outputs, which a derivation cannot give.
    DerivedOutputs,
}

impl UnsupportedTraitDefinitionKind {
    pub fn message(&self, trait_name: Ustr) -> String {
        use UnsupportedTraitDefinitionKind::*;
        match self {
            GenericMethod {
                method_name,
                quantifier,
            } => format!(
                "Generic trait methods are not supported yet, but `{trait_name}::{method_name}` quantifies over `{quantifier}`"
            ),
            GenericEffect {
                method_name,
                effect_vars,
            } => format!(
                "Generic effects in trait methods are not supported yet, but `{trait_name}::{method_name}` uses effect variables {}",
                iterable_to_string(effect_vars, ", ")
            ),
            GenericConstraints {
                method_name,
                constraint_count,
            } => format!(
                "Generic constraints in trait methods are not supported yet, but `{trait_name}::{method_name}` has {constraint_count} generic constraints"
            ),
            DerivedOutputs => format!(
                "Derivers of traits with outputs are not supported, but `{trait_name}` has outputs and derivers"
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidTraitAssociatedConstImplKind {
    Unknown { name: Ustr },
    Duplicate { name: Ustr },
    Missing { names: Vec<Ustr> },
}

impl InvalidTraitAssociatedConstImplKind {
    pub fn message(&self, trait_name: &str) -> String {
        use InvalidTraitAssociatedConstImplKind::*;
        match self {
            Unknown { name } => {
                format!("Associated const `{name}` is not part of trait `{trait_name}`")
            }
            Duplicate { name } => {
                format!(
                    "Associated const `{name}` is implemented more than once for trait `{trait_name}`"
                )
            }
            Missing { names } => format!(
                "Implementation of trait `{trait_name}` is missing associated consts `{}`",
                names.iter().join(", ")
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidEnumDefaultAttributeKind {
    MultipleDefaultVariants {
        first_variant: Ustr,
        second_variant: Ustr,
    },
}

impl InvalidEnumDefaultAttributeKind {
    pub fn message(&self, type_name: Ustr) -> String {
        match self {
            Self::MultipleDefaultVariants {
                first_variant,
                second_variant,
            } => format!(
                "Enum `{type_name}` has multiple variants marked with `#[default]`: `{first_variant}` and `{second_variant}`"
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AttributeTarget {
    Function { name: Ustr },
    Trait { name: Ustr },
    TypeDef { name: Ustr },
    EnumVariant { type_name: Ustr, variant_name: Ustr },
}

impl AttributeTarget {
    fn message(&self) -> String {
        match self {
            Self::Function { name } => format!("function `{name}`"),
            Self::Trait { name } => format!("trait `{name}`"),
            Self::TypeDef { name } => format!("type definition `{name}`"),
            Self::EnumVariant {
                type_name,
                variant_name,
            } => format!("enum variant `{type_name}::{variant_name}`"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidAttributeKind {
    HasArguments,
    MissingArguments,
    UnsupportedArguments,
    Duplicate,
}

impl InvalidAttributeKind {
    pub fn message(&self, attribute_name: Ustr, target: &AttributeTarget) -> String {
        let target = target.message();
        match self {
            Self::HasArguments => {
                format!("Attribute `#[{attribute_name}]` does not accept arguments on {target}")
            }
            Self::MissingArguments => {
                format!("Attribute `#[{attribute_name}]` requires arguments on {target}")
            }
            Self::UnsupportedArguments => {
                format!("Attribute `#[{attribute_name}]` has unsupported arguments on {target}")
            }
            Self::Duplicate => {
                format!("{target} declares `#[{attribute_name}]` more than once")
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidSubscriptDefinitionKind {
    EmptyBundle,
    DuplicateMember(SubscriptMemberKind),
    SharedMemberCombinedWithSeparateMembers,
    ProjectionMissingReceiverParameter,
    ProjectionReceiverMustBeNominal,
    ProjectionReceiverMustBeLocal,
    ProjectionReceiverGenericParametersMismatch,
    ProjectionReceiverParameterMustBeUntyped,
    ProjectionUnexpectedParameter,
    DuplicateProjection,
    ProjectionConflictsWithStructuralField,
    DuplicateAttachedMember,
    ScopedMemberMustYieldExactlyOnce,
    AddressorMustReturnExplicitly,
    AddressorReturnMustBePlace,
    AddressorReturnMustBeCallerRooted,
    AddressorReturnMustBeRootedInBaseParameter,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubscriptDefinitionSubject {
    Subscript(Ustr),
    SubscriptMember(Ustr),
    AddressorFunction(Option<Ustr>),
}

impl SubscriptDefinitionSubject {
    fn description(self) -> String {
        match self {
            Self::Subscript(name) => format!("Subscript `{name}`"),
            Self::SubscriptMember(name) => format!("Subscript `{name}` member"),
            Self::AddressorFunction(Some(name)) => format!("Addressor function `{name}`"),
            Self::AddressorFunction(None) => "This addressor function".into(),
        }
    }
}

impl InvalidSubscriptDefinitionKind {
    pub fn message(self, subject: SubscriptDefinitionSubject) -> String {
        let subject = subject.description();
        match self {
            Self::EmptyBundle => {
                format!("{subject} must define at least one `ref`, `mut`, or `ref mut` member")
            }
            Self::DuplicateMember(role) => {
                format!(
                    "{subject} defines more than one `{}` member",
                    role.keyword()
                )
            }
            Self::SharedMemberCombinedWithSeparateMembers => {
                format!(
                    "{subject} uses a `ref mut` member, so it cannot also define separate `ref` or `mut` members"
                )
            }
            Self::ProjectionMissingReceiverParameter => {
                format!("{subject} must bind exactly one projection receiver parameter")
            }
            Self::ProjectionReceiverMustBeNominal => {
                format!("{subject} projection receiver must be a named type")
            }
            Self::ProjectionReceiverMustBeLocal => {
                format!("{subject} must be defined in the module that defines its receiver type")
            }
            Self::ProjectionReceiverGenericParametersMismatch => {
                format!(
                    "{subject} projection receiver generic arguments must exactly match the receiver type parameters"
                )
            }
            Self::ProjectionReceiverParameterMustBeUntyped => {
                format!("{subject} projection receiver binding must not repeat the receiver type")
            }
            Self::ProjectionUnexpectedParameter => {
                format!("{subject} projection header does not accept extra parameters")
            }
            Self::DuplicateProjection => {
                format!("{subject} defines a projection that is already implemented")
            }
            Self::ProjectionConflictsWithStructuralField => {
                format!(
                    "{subject} cannot define an explicit projection with the name of a stored field of its type"
                )
            }
            Self::DuplicateAttachedMember => {
                format!("{subject} has a duplicate generated member attachment")
            }
            Self::ScopedMemberMustYieldExactlyOnce => {
                format!("{subject} must contain exactly one `yield`")
            }
            Self::AddressorMustReturnExplicitly => {
                format!("{subject} must return explicitly")
            }
            Self::AddressorReturnMustBePlace => {
                format!("{subject} must return a place")
            }
            Self::AddressorReturnMustBeCallerRooted => {
                format!("{subject} must return a place rooted in caller storage")
            }
            Self::AddressorReturnMustBeRootedInBaseParameter => {
                format!("{subject} must return a place derived from its first parameter")
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidSubscriptUseKind {
    ExperimentalFeatureNotEnabled,
    UnknownSubscript,
    ValueIsNotSubscript,
    MissingMember(SubscriptMemberKind),
}

impl InvalidSubscriptUseKind {
    pub fn message(self, name: Ustr) -> String {
        match self {
            Self::ExperimentalFeatureNotEnabled => {
                format!(
                    "Named subscript access `{name}` is experimental; enable experimental features to use it"
                )
            }
            Self::UnknownSubscript => format!("Unknown named subscript `{name}`"),
            Self::ValueIsNotSubscript => {
                format!("Value `{name}` cannot be used as a subscript")
            }
            Self::MissingMember(role) => {
                format!(
                    "Named subscript `{name}` has no `{}` member",
                    role.keyword()
                )
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidYieldKind {
    OutsideSubscriptMember,
    NotAPlace,
    NotAccessorOwned,
    RootDeclaredInOperand,
}

impl InvalidYieldKind {
    pub fn message(self) -> &'static str {
        match self {
            Self::OutsideSubscriptMember => "yield is only supported inside subscript members",
            Self::NotAPlace => "yield expression must be a place",
            Self::NotAccessorOwned => {
                "yield expression must be rooted in storage owned by the subscript member"
            }
            Self::RootDeclaredInOperand => {
                "yield expression must not be rooted in a local declared inside it"
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsupportedSubscriptFeatureKind {
    YieldInsideLoop,
    YieldInNonBlockStructuredControlFlow,
    MultipleMutableSubscriptArguments,
}

impl UnsupportedSubscriptFeatureKind {
    pub fn message(self) -> &'static str {
        match self {
            Self::YieldInsideLoop => "yield inside a loop is not supported yet",
            Self::YieldInNonBlockStructuredControlFlow => {
                "yield in subscript members must be directly inside block-structured code"
            }
            Self::MultipleMutableSubscriptArguments => {
                "passing more than one named subscript as mutable arguments in one call is not supported yet"
            }
        }
    }
}

/// An output effect of a trait requirement: the trait, its inputs and the effect.
pub type RequirementEffect<S> = (
    <S as Scope>::TraitName,
    Vec<<S as Scope>::Type>,
    <S as Scope>::OutputEffect,
);

/// A scope of error messages, either internal within the compiler, or external for users.
pub trait Scope: Sized {
    type Type: Debug + Clone;
    type TypeVar: Debug + Clone;
    type TypeDefId: Debug + Clone;
    type PubTypeConstraint: Debug + Clone;
    type TraitName: Debug + Clone;
    /// An output effect of a trait: its index among them, and its name once resolved.
    type OutputEffect: Debug + Clone;
    type TraitImplHeader: Debug + Clone;
    type ValidVariant: Debug + Clone;
    /// What names the variables of the error's types: the written names of an internal error,
    /// once captured, and nothing once its types are text.
    type WrittenNames: Debug + Clone + Default;
}

/// The names that a source writes for the variables of an error's types: those of the generics
/// of the declarations that the error is in, by the variables that stand for them where the error
/// is found.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WrittenNames {
    pub tys: FxHashMap<TypeVar, Ustr>,
    pub effs: FxHashMap<EffectVar, Ustr>,
    /// Every name that these generics write, also of one that inference made no variable or
    /// merged with another: no variable without a name may print as one of them.
    pub reserved: Vec<Ustr>,
}

#[derive(Debug, Clone)]
pub struct InternalTraitImplHeader {
    pub input_tys: Vec<Type>,
    pub output_tys: Vec<Type>,
    pub output_effs: Vec<EffType>,
    pub ty_var_count: u32,
    pub eff_var_count: u32,
    pub constraints: Vec<PubTypeConstraint>,
    pub generic_names: GenericNames,
    pub module_id: Option<ModuleId>,
}

#[derive(Debug, Clone)]
pub struct ExternalTraitImplHeader {
    /// The header, as the listing of a module shows it.
    pub header: String,
    pub module_name: Option<String>,
}

impl Display for ExternalTraitImplHeader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.header)?;
        if let Some(module_name) = &self.module_name {
            write!(f, " in module {module_name}")?;
        }
        Ok(())
    }
}

/// Internal scope, using internal compiler representations.
/// Types are complete internal types.
#[derive(Debug, Clone)]
pub struct Internal;
impl Scope for Internal {
    type Type = Type;
    type TypeVar = TypeVar;
    type TypeDefId = TypeDefId;
    type PubTypeConstraint = PubTypeConstraint;
    type TraitName = TraitId;
    type OutputEffect = usize;
    type TraitImplHeader = InternalTraitImplHeader;
    type ValidVariant = ();
    type WrittenNames = Option<WrittenNames>;
}

/// External scope, using user-facing representations.
/// Types are strings suitable for display.
#[derive(Debug, Clone)]
pub struct External;
impl Scope for External {
    type Type = String;
    type TypeVar = String;
    type TypeDefId = (String, Location);
    type PubTypeConstraint = String;
    type TraitName = String;
    type OutputEffect = Ustr;
    type TraitImplHeader = ExternalTraitImplHeader;
    type ValidVariant = Vec<String>;
    type WrittenNames = ();
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, EnumAsInner)]
pub enum ImportKind {
    // TODO: split between introduced_name and original_symbol once we support "as" renaming
    Symbol(Ustr),
    Module,
}

/// An import site within a module.
#[derive(Debug, Clone)]
pub struct ImportSite {
    pub kind: ImportKind,
    pub module: Path,
    pub span: Location,
}

/// Compilation error implementation.
/// Uses the tree-that-grows pattern to be generic over
/// the scope of error message use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsafeFeature {
    EffectsUnsafe,
    Function(Ustr),
    Subscript(Ustr),
    TypeAlias(Ustr),
    FunctionAttribute(Ustr),
    TypeAttribute(Ustr),
    TraitImplementation(Ustr),
}

impl Display for UnsafeFeature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnsafeFeature::EffectsUnsafe => write!(f, "`effects_unsafe`"),
            UnsafeFeature::Function(name) => write!(f, "function `{name}`"),
            UnsafeFeature::Subscript(name) => write!(f, "subscript `{name}`"),
            UnsafeFeature::TypeAlias(name) => write!(f, "type alias `{name}`"),
            UnsafeFeature::FunctionAttribute(name) => write!(f, "function attribute `#[{name}]`"),
            UnsafeFeature::TypeAttribute(name) => write!(f, "type attribute `#[{name}]`"),
            UnsafeFeature::TraitImplementation(name) => write!(f, "custom `{name}` implementation"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopControlKind {
    Break,
    Continue,
}

impl Display for LoopControlKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Break => write!(f, "break"),
            Self::Continue => write!(f, "continue"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidRecordFieldContext {
    StructuralField,
    ProjectionFallback,
}

/// Where a field is read that a type does not have.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldAccessSite {
    /// In the code being checked: the field name and the expression that it is read on.
    Access {
        field_span: Location,
        record_span: Location,
    },
    /// In a generic function, whose requirement of the field this use instantiates: a call, or
    /// an implementation that keeps a default method.
    RequiredBy(Location),
}

impl FieldAccessSite {
    /// The location to report the error at.
    pub fn span(&self) -> Location {
        match self {
            Self::Access { field_span, .. } => *field_span,
            Self::RequiredBy(span) => *span,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidLoopControlKind {
    OutsideLoop,
    UnknownLabel { label: Ustr },
}

impl InvalidLoopControlKind {
    pub fn message(&self, control: LoopControlKind) -> String {
        match self {
            Self::OutsideLoop => format!("{control} can only be used inside a loop"),
            Self::UnknownLabel { label } => {
                format!("{control} targets unknown loop label `{label}`")
            }
        }
    }
}

#[derive(Debug, Clone, EnumAsInner)]
pub enum InfiniteTypeKind<S: Scope> {
    TypeVariableCycle { ty_var: S::TypeVar, ty: S::Type },
    TypeVariableSumCycleWithoutTerminatingVariant { ty_var: S::TypeVar, ty: S::Type },
    ProductCycleWithoutSum { name: Ustr },
    SumCycleWithoutTerminatingVariant { name: Ustr },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidRecursiveTypeKind {
    NonRegularGenericShape { name: Ustr },
}

impl InvalidRecursiveTypeKind {
    pub fn message(&self) -> String {
        match self {
            Self::NonRegularGenericShape { name } => format!(
                "Recursive generic type `{name}` is non-regular; recursive references must use the type and effect parameters unchanged"
            ),
        }
    }
}

#[derive(Debug, Clone, EnumAsInner)]
pub enum CompilationErrorImpl<S: Scope> {
    CompilerLimitExceeded(CompilerLimit),
    ParsingFailed(Vec<LocatedError>),
    DeniedLints(Vec<LocatedError>),
    NameDefinedMultipleTimes {
        name: Ustr,
        first_occurrence: Location,
        second_occurrence: Location,
    },
    NameImportedMultipleTimes {
        name: Ustr,
        occurrences: Vec<ImportSite>,
    },
    ImportConflictsWithLocalDefinition {
        name: Ustr,
        definition_span: Location,
        import_site: ImportSite,
    },
    ImportNotFound(ImportSite),
    TypeNotFound(Location),
    EffectNotFound {
        name: Ustr,
        span: Location,
    },
    /// An effect set would hold two effect variables; it can hold at most one.
    EffectVariablesCombined {
        first: Ustr,
        second: Ustr,
        span: Location,
    },
    /// A written effect generic that neither the signature nor the requirements determine.
    AmbiguousEffectGeneric {
        name: Ustr,
        span: Location,
    },
    /// The effects of a function of a recursive group would change a type, or the answer to a
    /// trait requirement, that the group was inferred with.
    RecursiveGroupBodyDoesNotFit {
        function: Ustr,
        span: Location,
    },
    /// The signatures of a recursive group still changed at the last of the `rounds` in which
    /// their effects were inferred. `growing` is a requirement that this last round gave a
    /// function at more effects than the round before, if there is one.
    RecursiveGroupDoesNotSettle {
        function: Ustr,
        rounds: usize,
        growing: Option<S::PubTypeConstraint>,
        span: Location,
    },
    TraitNotFound(Location),
    InvalidGenericParams {
        owner: GenericParamsOwner,
        kind: InvalidGenericParamsKind,
        span: Location,
    },
    InvalidTraitConstraint {
        trait_name: String,
        kind: InvalidTraitConstraintKind,
        span: Location,
    },
    InvalidTraitDefinition {
        trait_name: Ustr,
        kind: InvalidTraitDefinitionKind,
        span: Location,
    },
    UnsupportedTraitDefinition {
        trait_name: Ustr,
        kind: UnsupportedTraitDefinitionKind,
        span: Location,
    },
    InvalidEnumDefaultAttribute {
        type_name: Ustr,
        kind: InvalidEnumDefaultAttributeKind,
        span: Location,
    },
    InvalidAttribute {
        attribute_name: Ustr,
        target: AttributeTarget,
        kind: InvalidAttributeKind,
        span: Location,
    },
    WrongNumberOfArguments {
        expected: usize,
        expected_span: Location,
        got: usize,
        got_span: Location,
    },
    WrongNumberOfEffectArguments {
        type_name: Ustr,
        expected: usize,
        expected_span: Location,
        got: usize,
        got_span: Location,
        /// The last type argument and the effects after it, if that argument is a function type.
        function_type_span: Option<Location>,
    },
    UndeclaredAssignment {
        name: Ustr,
        span: Location,
        needs_mut: bool,
    },
    MutabilityMustBe {
        source_span: Location,
        reason_span: Location,
        what: MutabilityMustBeWhat,
        ctx: MutabilityMustBeContext,
        /// Whether the source takes a value only by default, as nothing decides how its callable
        /// takes this argument: an annotation on the callable would.
        by_default: bool,
    },
    TypeMismatch {
        current_ty: S::Type,
        current_span: Location,
        expected_ty: S::Type,
        expected_span: Location,
        sub_or_same: SubOrSameType,
    },
    NamedTypeMismatch {
        current_decl: S::TypeDefId,
        current_span: Location,
        expected_decl: S::TypeDefId,
        expected_span: Location,
    },
    PrivateReprAccess {
        type_def: S::TypeDefId,
        access_span: Location,
    },
    InfiniteType {
        kind: InfiniteTypeKind<S>,
        span: Location,
    },
    InvalidRecursiveType {
        kind: InvalidRecursiveTypeKind,
        span: Location,
    },
    UnboundTypeVar {
        ty_var: S::TypeVar,
        ty: S::Type,
        span: Location,
    },
    UnresolvedConstraints {
        constraints: Vec<S::PubTypeConstraint>,
        span: Location,
    },
    PrivateRequirementInPublicContract {
        requirement: S::PubTypeConstraint,
        span: Location,
    },
    /// A written generic that an implementation fixes: the implementation applies to a
    /// requirement of the contract, whose output the generic is, and gives it a type, or another
    /// generic.
    GenericFixedByImpl {
        generic: S::Type,
        fixed_to: S::Type,
        requirement: S::PubTypeConstraint,
        span: Location,
    },
    /// Under a complete `where` clause, a requirement of the body that the clause neither writes
    /// nor implies, and that the definition cannot solve itself.
    UndeclaredRequirement {
        requirement: S::PubTypeConstraint,
        /// Whether the requirement is on a type that no generic names, which only a resolved
        /// error knows.
        unnamed: bool,
        span: Location,
    },
    /// The contract of a public item names a private trait or type.
    PrivateNameInPublicContract {
        item_kind: PublicItemKind,
        item: Ustr,
        private_kind: PrivateNameKind,
        private: Ustr,
        span: Location,
    },
    InvalidTupleIndex {
        index: usize,
        index_span: Location,
        tuple_length: usize,
        tuple_span: Location,
    },
    InvalidTupleProjection {
        expr_ty: S::Type,
        expr_span: Location,
        index_span: Location,
    },
    DuplicatedField {
        first_occurrence: Location,
        second_occurrence: Location,
        constructor_span: Location,
        ctx: DuplicatedFieldContext,
    },
    UnboundIndexElement {
        span: Location,
    },
    InvalidIndexReceiver {
        ty: S::Type,
        span: Location,
    },
    InvalidFieldCall {
        field: Ustr,
        span: Location,
        kind: InvalidFieldCallKind<S::Type>,
    },
    InvalidRecordField {
        field: Ustr,
        record_ty: S::Type,
        site: FieldAccessSite,
        ctx: InvalidRecordFieldContext,
    },
    InvalidRecordFieldAccess {
        field: Ustr,
        record_ty: S::Type,
        site: FieldAccessSite,
        ctx: InvalidRecordFieldContext,
    },
    InvalidVariantName {
        name: Location,
        ty: S::Type,
        valid: S::ValidVariant,
    },
    InvalidVariantType {
        name: Location,
        ty: S::Type,
    },
    InvalidVariantConstructor {
        span: Location,
        // The constructor path does not resolve to an enum variant.
    },
    IsNotCorrectProductType {
        which: WhichProductTypeIsNot,
        type_def: S::TypeDefId,
        what: WhatIsNotAProductType,
        instantiation_span: Location,
    },
    InvalidStructField {
        type_def: S::TypeDefId,
        field_name: Ustr,
        field_span: Location,
        instantiation_span: Location,
    },
    MissingStructField {
        type_def: S::TypeDefId,
        field_name: Ustr,
        instantiation_span: Location,
    },
    InconsistentADT {
        a_type: ADTAccessType,
        a_span: Location,
        b_type: ADTAccessType,
        b_span: Location,
    },
    EmptyMatchBody {
        span: Location,
    },
    InconsistentPattern {
        a_type: PatternType,
        a_span: Location,
        b_type: PatternType,
        b_span: Location,
    },
    DuplicatedVariant {
        first_occurrence: Location,
        second_occurrence: Location,
        ctx_span: Location,
        ctx: DuplicatedVariantContext,
    },
    VariantNameConflictsWithType {
        name: Ustr,
        span: Location,
    },
    ReservedName {
        name: Ustr,
        span: Location,
    },
    RecordWildcardPatternNotAtEnd {
        pattern_span: Location,
        wildcard_span: Location,
    },
    TraitImplNotFound {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        fn_span: Location,
    },
    /// An implementation exists for the inputs, but its output effects do not relate to the
    /// requested ones: `mismatches` names each output effect, as declared and as requested.
    TraitImplOutputEffectsMismatch {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        mismatches: Vec<(Ustr, EffType, EffType)>,
        fn_span: Location,
    },
    TraitSolverRecursionLimitExceeded {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        fn_span: Location,
    },
    /// Whether an implementation applies to a requirement cannot be told: the effects that
    /// its prerequisites read depend on one another without settling, or the requirements of
    /// the contract state one of them differently.
    ApplyingImplUnknown {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        fn_span: Location,
    },
    /// An output effect of `trait_ref` for `input_tys` that inference is to give still waits
    /// when solving has nothing left to do: the requirement could still be the same as the one
    /// for `could_be_input_tys`, which bounds the effect differently. `written_by` is the
    /// requirement of the contract that leaves the effect to infer, with the effect of it:
    /// none where the effect is of a use in the code.
    OutputEffectNotChosen {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        effect: S::OutputEffect,
        could_be_input_tys: Vec<S::Type>,
        written_by: Option<RequirementEffect<S>>,
        span: Location,
    },
    TraitSolverCycleDetected {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        fn_span: Location,
    },
    AmbiguousTraitMethod {
        method_name: Ustr,
        trait_refs: Vec<S::TraitName>,
        span: Location,
    },
    MethodsNotPartOfTrait {
        trait_ref: S::TraitName,
        spans: Vec<Location>,
    },
    TraitMethodImplsMissing {
        trait_ref: S::TraitName,
        impl_span: Location,
        missings: Vec<Ustr>,
    },
    InvalidTraitAssociatedConstImpl {
        trait_ref: S::TraitName,
        kind: InvalidTraitAssociatedConstImplKind,
        span: Location,
    },
    TraitImplOrphanRuleViolation {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        impl_span: Location,
    },
    PublicTraitImplMentionsPrivateType {
        trait_ref: S::TraitName,
        private_ty: S::Type,
        impl_span: Location,
    },
    TraitImplForAnonymousStructuralType {
        input_ty: S::Type,
        impl_span: Location,
    },
    /// An impl's input restricts an effect, but effects never select impls.
    TraitImplInputRestrictsEffect {
        trait_ref: S::TraitName,
        input_ty: S::Type,
        restriction: ImplEffectRestriction,
        impl_span: Location,
    },
    /// The impl selected by the structure of the input does not accept its effects.
    TraitImplEffectsMismatch {
        input_ty: S::Type,
        fn_span: Location,
    },
    TraitImplOutputNotDetermined {
        trait_ref: S::TraitName,
        output_ty: S::Type,
        impl_span: Location,
    },
    /// Items whose inference waits for impls of the same module that are not finished, each
    /// with the spans of the impls it waits for, see [`WRITE_IMPL_INTERFACE_ADVICE`].
    InferenceBlockedByPendingImpls {
        blocked: Vec<(Location, Vec<Location>)>,
    },
    TraitImplNativeOnly {
        trait_ref: S::TraitName,
        impl_span: Location,
    },
    /// An impl of a sealed trait outside the trait's module.
    TraitImplSealed {
        trait_ref: S::TraitName,
        impl_span: Location,
    },
    OverlappingTraitImpls {
        trait_ref: S::TraitName,
        input_tys: Vec<S::Type>,
        impl_span: Location,
        existing_impl: S::TraitImplHeader,
        existing_span: Option<Location>,
        /// Whether an impl requires something of effects, which does not separate it.
        effects_ignored: bool,
    },
    TraitMethodArgCountMismatch {
        trait_ref: S::TraitName,
        method_index: usize,
        method_name: Ustr,
        expected: usize,
        got: usize,
        args_span: Location,
    },
    TraitMethodEffectMismatch {
        trait_ref: S::TraitName,
        method_name: Ustr,
        expected: EffType,
        got: EffType,
        span: Location,
        names: EffectNames,
    },
    /// An output effect of a trait application at `span` does not relate to the one of its
    /// implementation: `source` is not included in `target`.
    TraitOutputEffectMismatch {
        trait_ref: S::TraitName,
        output: Ustr,
        source: EffType,
        source_span: Location,
        target: EffType,
        span: Location,
        names: EffectNames,
    },
    CompilerOnlyTraitMethodUse {
        trait_ref: S::TraitName,
        method_name: Ustr,
        span: Location,
    },
    UnsafeFeatureUseNotAllowed {
        feature: UnsafeFeature,
        span: Location,
    },
    InvalidLoopControl {
        control: LoopControlKind,
        kind: InvalidLoopControlKind,
        span: Location,
    },
    IdentifierBoundMoreThanOnceInAPattern {
        first_occurrence: Location,
        second_occurrence: Location,
        pattern_span: Location,
    },
    DuplicatedLiteralPattern {
        first_occurrence: Location,
        second_occurrence: Location,
        match_span: Location,
    },
    MissingMatchVariants {
        span: Location,
        ty: S::Type,
        missing: Vec<Ustr>,
    },
    NonExhaustivePattern {
        span: Location,
        ty: S::Type,
        /// One uncovered value formatted as a Ferlium pattern.
        missing: String,
        /// Whether any other values are uncovered.
        has_more: bool,
    },
    TypeValuesCannotBeEnumerated {
        span: Location,
        ty: S::Type,
    },
    MutablePathsOverlap {
        a_span: Location,
        b_span: Location,
        fn_span: Location,
    },
    // Unlike overlap between arguments of one call, this crosses an active access scope,
    // including a yielded accessor suspended while its caller reads the result.
    ExclusiveAccessOverlap {
        target_span: Location,
        access_span: Location,
        scope_span: Location,
    },
    InvalidBracesInStringFormatting {
        span: Location,
    },
    UndefinedVarInStringFormatting {
        var_span: Location,
        string_span: Location,
    },
    InvalidEffectInclusion {
        source: EffType,
        source_span: Location,
        target: EffType,
        target_span: Location,
        names: EffectNames,
    },
    UnknownProperty {
        scope: ast::Path,
        variable: Ustr,
        cause: PropertyAccess,
        span: Location,
    },
    InvalidSubscriptDefinition {
        subject: SubscriptDefinitionSubject,
        kind: InvalidSubscriptDefinitionKind,
        span: Location,
    },
    InvalidSubscriptUse {
        name: Ustr,
        kind: InvalidSubscriptUseKind,
        span: Location,
    },
    InvalidYield {
        kind: InvalidYieldKind,
        span: Location,
    },
    UnsupportedSubscriptFeature {
        kind: UnsupportedSubscriptFeatureKind,
        span: Location,
    },
    Unsupported {
        span: Location,
        reason: String,
    },
    ReturnOutsideFunction {
        span: Location,
    },
    /*UnresolvedImport {
        function_path: String,
        span: Location,
    },
    ImportSignatureMismatch {
        function_path: String,
        expected_signature: String,
        got_signature: String,
        span: Location,
    },*/
    CircularImportDependency {
        origin: String,
        import_chain: Vec<String>,
        span: Location,
    },
    Internal {
        span: Location,
        error: String,
    },
}

#[derive(Debug, Clone)]
pub struct BoxedCompilationError<S: Scope>(Box<NamedCompilationError<S>>);

#[derive(Debug, Clone)]
struct NamedCompilationError<S: Scope> {
    error: CompilationErrorImpl<S>,
    names: S::WrittenNames,
}

impl<S: Scope> BoxedCompilationError<S> {
    pub fn new(error: CompilationErrorImpl<S>) -> Self {
        Self(Box::new(NamedCompilationError {
            error,
            names: S::WrittenNames::default(),
        }))
    }
    pub fn into_inner(self) -> CompilationErrorImpl<S> {
        self.0.error
    }
}

impl<S: Scope> Deref for BoxedCompilationError<S> {
    type Target = CompilationErrorImpl<S>;

    fn deref(&self) -> &Self::Target {
        &self.0.error
    }
}

pub type InternalCompilationError = BoxedCompilationError<Internal>;

#[macro_export]
macro_rules! internal_compilation_error {
    ($($ctor:tt)*) => {
        InternalCompilationError::new(
            $crate::compiler::error::CompilationErrorImpl::$($ctor)*
        )
    };
}

impl InternalCompilationError {
    /// A compiler limit error for a type that would be too large, without a span yet:
    /// `locate_limit` gives it the span of the operation that exceeded the limit.
    pub(crate) fn type_limit_exceeded(error: TypeLimitExceeded) -> Self {
        internal_compilation_error!(CompilerLimitExceeded(error.into()))
    }

    /// Whether this error is a resource limit of the compiler, `CompilerLimitExceeded` or the
    /// trait solver's recursion limit: the compiler ran out of resources, and nothing is known of
    /// the answer. A caller that tries an alternative on failure must report it rather than take
    /// it as a failure of the attempt.
    pub(crate) fn is_resource_limit(&self) -> bool {
        matches!(
            &self.0.error,
            CompilationErrorImpl::CompilerLimitExceeded(_)
                | CompilationErrorImpl::TraitSolverRecursionLimitExceeded { .. }
        )
    }

    /// The outcome of an attempt, such as matching a candidate implementation: `None` if it
    /// fails, which tells the caller something, such as that the candidate does not apply. A
    /// resource limit tells nothing, so it stays an error.
    pub(crate) fn attempt<T>(result: Result<T, Self>) -> Result<Option<T>, Self> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(error) if error.is_resource_limit() => Err(error),
            Err(_) => Ok(None),
        }
    }

    /// Give a resource limit error without a span, such as one converted from
    /// `TypeLimitExceeded`, the span of the operation that exceeded the limit.
    pub(crate) fn locate_limit(mut self, span: Location) -> Self {
        let error_span = match &mut self.0.error {
            CompilationErrorImpl::CompilerLimitExceeded(limit) => &mut limit.span,
            CompilationErrorImpl::TraitSolverRecursionLimitExceeded { fn_span, .. } => fn_span,
            _ => return self,
        };
        if error_span.is_synthesized() {
            *error_span = span;
        }
        self
    }

    /// The error, with `names` naming the variables of its types if they were not captured yet:
    /// the names that are closest to where the error is found are right, even if there are none.
    pub(crate) fn with_written_names(mut self, names: impl FnOnce() -> WrittenNames) -> Self {
        if self.0.names.is_none() {
            self.0.names = Some(names());
        }
        self
    }

    pub fn new_unsafe_feature_use_not_allowed(feature: UnsafeFeature, span: Location) -> Self {
        internal_compilation_error!(UnsafeFeatureUseNotAllowed { feature, span })
    }

    pub fn new_inconsistent_adt(
        mut a_type: ADTAccessType,
        mut a_span: Location,
        mut b_type: ADTAccessType,
        mut b_span: Location,
    ) -> Self {
        if a_span.start() > b_span.start() {
            mem::swap(&mut a_type, &mut b_type);
            mem::swap(&mut a_span, &mut b_span);
        }
        internal_compilation_error!(InconsistentADT {
            a_type,
            a_span,
            b_type,
            b_span,
        })
    }
}

impl FormatWith<(ModuleEnv<'_>, &SourceTable)> for InternalCompilationError {
    fn fmt_with(
        &self,
        f: &mut fmt::Formatter<'_>,
        data: &(ModuleEnv<'_>, &SourceTable),
    ) -> fmt::Result {
        let (env, source_table) = data;
        let error = CompilationError::resolve_types(self.clone(), env);
        write!(f, "{}", error.format_with(*source_table))
    }
}

fn span_to_string(loc: &Location, source_table: &SourceTable) -> String {
    let start = loc.start_usize();
    let end = loc.end_usize();
    let source_id = loc.source_id();
    match source_table.get_source_entry(source_id) {
        Some(entry) => {
            let position = entry.get_line_column(start);
            let snippet = entry.get_snippet(start, end);
            let source_name = entry.name();
            format!(
                "`{}` (in {}:{}:{})",
                snippet, source_name, position.0, position.1,
            )
        }
        None => {
            format!("#{}:{}..{}", source_id, start, end)
        }
    }
}

fn external_trait_impl_header_from_internal(
    header: InternalTraitImplHeader,
    trait_ref: TraitId,
    env: &ModuleEnv<'_>,
) -> ExternalTraitImplHeader {
    let ty_vars = (0..header.ty_var_count).map(TypeVar::new);
    let ty_vars = ty_vars.collect::<Vec<_>>();
    let eff_vars = (0..header.eff_var_count).map(EffectVar::new);
    let eff_vars = eff_vars.collect::<Vec<_>>();
    let names = &header.generic_names;
    let rendered = ImplHeader {
        trait_id: trait_ref,
        input_tys: &header.input_tys,
        output_tys: &header.output_tys,
        output_effs: &header.output_effs,
        scope: GenericScope::of_binder(names, &ty_vars, &eff_vars, &header.constraints, env),
    };
    ExternalTraitImplHeader {
        header: rendered.to_string(),
        module_name: header
            .module_id
            .and_then(|module_id| env.modules.get_name(module_id).map(ToString::to_string)),
    }
}

fn type_def_origin_from_internal(
    type_def: TypeDefId,
    fallback_span: Location,
    env: &ModuleEnv<'_>,
) -> <External as Scope>::TypeDefId {
    let span = env.try_type_def_span(type_def).unwrap_or(fallback_span);
    (type_def.format_with(env).to_string(), span)
}

pub type CompilationError = BoxedCompilationError<External>;

impl FormatWith<SourceTable> for CompilationError {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &SourceTable) -> fmt::Result {
        let fmt_span = |loc: &Location| span_to_string(loc, data);
        let write_errors =
            |f: &mut fmt::Formatter<'_>, errors: &[LocatedError], separator: &str| {
                for (i, (msg, span)) in errors.iter().enumerate() {
                    if i > 0 {
                        f.write_str(separator)?;
                    }
                    write!(f, "{} in {}", msg, fmt_span(span))?;
                }
                Ok(())
            };
        use CompilationErrorImpl::*;
        match self.deref() {
            CompilerLimitExceeded(error) => write!(f, "{error} at {}", fmt_span(&error.span)),
            ParsingFailed(errors) => {
                write!(f, "Parsing failed: ")?;
                write_errors(f, errors, ", ")
            }
            DeniedLints(errors) => write_errors(f, errors, "\n"),
            NameDefinedMultipleTimes { name, .. } => {
                write!(f, "Name `{name}` defined multiple times")
            }
            NameImportedMultipleTimes { name, .. } => {
                write!(f, "Name `{name}` imported multiple times")
            }
            ImportConflictsWithLocalDefinition {
                name, import_site, ..
            } => {
                write!(
                    f,
                    "Name `{name}` imported from `{}` conflicts with local definition",
                    import_site.module
                )
            }
            ImportNotFound(site) => match &site.kind {
                ImportKind::Symbol(symbol) => write!(
                    f,
                    "Import of `{}` not found in module `{}`",
                    symbol, site.module
                ),
                ImportKind::Module => write!(f, "Module {} does not exist", site.module),
            },
            TypeNotFound(span) => {
                write!(f, "Cannot find type {} in this scope", fmt_span(span))
            }
            EffectNotFound { name, span } => {
                write!(f, "Cannot find effect `{name}` in {}", fmt_span(span))
            }
            EffectVariablesCombined {
                first,
                second,
                span,
            } => {
                write!(
                    f,
                    "Effect variables `{first}` and `{second}` are combined in {}, but an effect set holds at most one effect variable: use a single effect parameter for both",
                    fmt_span(span)
                )
            }
            AmbiguousEffectGeneric { name, span } => {
                write!(
                    f,
                    "Effect generic `{name}` in {} is not determined by the signature of the function or by its requirements; connect it to a parameter or to the result, directly or through outputs of traits",
                    fmt_span(span)
                )
            }
            RecursiveGroupBodyDoesNotFit { function: _, span } => {
                write!(
                    f,
                    "The effects of {} would change a type or a trait implementation that its recursive group was inferred with: write its signature",
                    fmt_span(span)
                )
            }
            RecursiveGroupDoesNotSettle {
                function: _,
                rounds,
                growing,
                span,
                ..
            } => {
                write!(
                    f,
                    "The effects of the recursive group of {} did not settle in {rounds} rounds of inference",
                    fmt_span(span)
                )?;
                match growing {
                    Some(requirement) => write!(
                        f,
                        ", the last one still adding `{requirement}` at other effects: write its signature, with a `where` clause that relates these effects"
                    ),
                    None => write!(
                        f,
                        ": write its signature, with its effects and its `where` clause"
                    ),
                }
            }
            TraitNotFound(span) => {
                write!(f, "Cannot find trait {} in this scope", fmt_span(span))
            }
            AmbiguousTraitMethod {
                method_name,
                trait_refs,
                span,
            } => {
                write!(
                    f,
                    "Trait method `{method_name}` is ambiguous between traits `{}` in {}",
                    trait_refs.iter().format("`, `"),
                    fmt_span(span)
                )
            }
            InvalidGenericParams { owner, kind, span } => {
                write!(f, "{} in {}", kind.message(*owner), fmt_span(span))
            }
            InvalidTraitConstraint {
                trait_name,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(trait_name), fmt_span(span))
            }
            InvalidTraitDefinition {
                trait_name,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(*trait_name), fmt_span(span))
            }
            UnsupportedTraitDefinition {
                trait_name,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(*trait_name), fmt_span(span))
            }
            InvalidEnumDefaultAttribute {
                type_name,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(*type_name), fmt_span(span))
            }
            InvalidAttribute {
                attribute_name,
                target,
                kind,
                span,
            } => {
                write!(
                    f,
                    "{} in {}",
                    kind.message(*attribute_name, target),
                    fmt_span(span)
                )
            }
            WrongNumberOfEffectArguments {
                type_name,
                expected,
                got,
                got_span,
                function_type_span,
                ..
            } => {
                write!(
                    f,
                    "{}",
                    effect_arguments_message(
                        &fmt_span(got_span),
                        *type_name,
                        *expected,
                        *got,
                        *function_type_span,
                        data,
                    )
                )
            }
            WrongNumberOfArguments {
                expected,
                expected_span,
                got,
                got_span,
            } => {
                write!(
                    f,
                    "Wrong number of arguments: expected {} due to {}, but {} were provided in {}",
                    expected,
                    fmt_span(expected_span),
                    got,
                    fmt_span(got_span)
                )
            }
            UndeclaredAssignment {
                name,
                span,
                needs_mut,
            } => {
                write!(
                    f,
                    "{} in {}",
                    undeclared_assignment_message(*name, *needs_mut),
                    fmt_span(span)
                )
            }
            MutabilityMustBe {
                source_span,
                reason_span,
                what,
                ctx,
                by_default,
            } => {
                let subject = ctx.subject(&fmt_span(source_span));
                let reason_name = fmt_span(reason_span);
                use MutabilityMustBeWhat::*;
                if *what == Mutable
                    && let Some(message) =
                        ctx.callable_mismatch(&fmt_span(source_span), &reason_name, *by_default)
                {
                    let hint = if *by_default {
                        MUTABILITY_BY_DEFAULT_HINT
                    } else {
                        CALLABLE_ARGUMENT_HINT
                    };
                    return write!(f, "{message}: {hint}");
                }
                let what = match what {
                    Mutable => "mutable due to",
                    Constant => "constant due to",
                    Equal => "of same mutability to",
                };
                write!(f, "{subject} must be {what} {reason_name}")?;
                if *by_default {
                    write!(f, ": {MUTABILITY_BY_DEFAULT_HINT}")?;
                }
                Ok(())
            }
            TypeMismatch {
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                sub_or_same,
            } => write!(
                f,
                "Type `{}` in {} is not {} `{}` in {}",
                current_ty,
                fmt_span(current_span),
                match sub_or_same {
                    SubOrSameType::SubType => "a sub-type of",
                    SubOrSameType::SameTypeWithSubEffects
                    | SubOrSameType::SameShape
                    | SubOrSameType::SameType => "the same type as",
                },
                expected_ty,
                fmt_span(expected_span),
            ),
            NamedTypeMismatch {
                current_decl,
                current_span,
                expected_decl,
                expected_span,
            } => write!(
                f,
                "Named type `{}` in {} (from {}) is different than named type `{}` in {} (from {})",
                current_decl.0,
                fmt_span(current_span),
                fmt_span(&current_decl.1),
                expected_decl.0,
                fmt_span(expected_span),
                fmt_span(&expected_decl.1),
            ),
            PrivateReprAccess {
                type_def,
                access_span,
            } => write!(
                f,
                "Representation of `{}` is private and cannot be accessed in {}",
                type_def.0,
                fmt_span(access_span)
            ),
            InfiniteType { kind, span } => match kind {
                InfiniteTypeKind::TypeVariableCycle { ty_var, ty } => {
                    write!(
                        f,
                        "Infinite type: `{}` = `{}` in {}",
                        ty_var,
                        ty,
                        fmt_span(span)
                    )
                }
                InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant { ty_var, ty } => {
                    write!(
                        f,
                        "Infinite type: `{}` = `{}` because every variant branch refers back to the recursive cycle in {}",
                        ty_var,
                        ty,
                        fmt_span(span)
                    )
                }
                InfiniteTypeKind::ProductCycleWithoutSum { name } => {
                    write!(
                        f,
                        "Type `{name}` is infinitely recursive because its cycle does not pass through an enum or variant union in {}",
                        fmt_span(span)
                    )
                }
                InfiniteTypeKind::SumCycleWithoutTerminatingVariant { name } => {
                    write!(
                        f,
                        "Type `{name}` is infinitely recursive because every enum or variant-union branch refers back to the recursive cycle in {}",
                        fmt_span(span)
                    )
                }
            },
            InvalidRecursiveType { kind, span } => {
                write!(f, "{} in {}", kind.message(), fmt_span(span))
            }
            UnboundTypeVar { ty_var, ty, span } => {
                write!(
                    f,
                    "Unbound type variable `{}` in type `{}` in {}",
                    ty_var,
                    ty,
                    fmt_span(span)
                )
            }
            UnresolvedConstraints { constraints, span } => {
                write!(
                    f,
                    "Unresolved constraints `{}` in expression {}",
                    constraints.join(" ∧ "),
                    fmt_span(span)
                )
            }
            PrivateRequirementInPublicContract {
                requirement, span, ..
            } => write!(
                f,
                "Cannot publish private requirement `{requirement}` at {}. Its evidence must be constructible for every input type from public requirements",
                fmt_span(span),
            ),
            GenericFixedByImpl {
                generic,
                fixed_to,
                requirement,
                span,
            } => write!(
                f,
                "{} {}",
                generic_fixed_by_impl_message(generic, fixed_to, requirement),
                fmt_span(span),
            ),
            UndeclaredRequirement {
                requirement,
                unnamed,
                span,
                ..
            } => write!(
                f,
                "{} {}",
                undeclared_requirement_message(requirement, *unnamed),
                fmt_span(span),
            ),
            PrivateNameInPublicContract {
                item_kind,
                item,
                private_kind,
                private,
                span,
            } => write!(
                f,
                "Public {} `{item}` names private {} `{private}` in {}: {PRIVATE_NAME_HINT}",
                item_kind.description(),
                private_kind.description(),
                fmt_span(span),
            ),
            InvalidTupleIndex {
                index,
                tuple_length,
                tuple_span,
                ..
            } => {
                write!(
                    f,
                    "Invalid index {} of a tuple of length {} in {}",
                    index,
                    tuple_length,
                    fmt_span(tuple_span)
                )
            }
            InvalidTupleProjection {
                expr_ty, expr_span, ..
            } => {
                write!(
                    f,
                    "Expected tuple, got `{}` in {}",
                    expr_ty,
                    fmt_span(expr_span)
                )
            }
            DuplicatedField {
                first_occurrence,
                constructor_span,
                ctx,
                ..
            } => {
                write!(
                    f,
                    "Duplicated field {} in {} {}",
                    fmt_span(first_occurrence),
                    ctx.as_str(),
                    fmt_span(constructor_span)
                )
            }
            UnboundIndexElement { span } => {
                write!(f, "{UNBOUND_INDEX_ELEMENT} in {}", fmt_span(span))
            }
            InvalidIndexReceiver { ty, span } => {
                write!(f, "{} in {}", invalid_index_message(ty), fmt_span(span))
            }
            InvalidFieldCall { field, span, kind } => {
                write!(f, "{} in {}", kind.message(*field), fmt_span(span))
            }
            InvalidRecordField {
                field,
                record_ty,
                site,
                ctx,
            } => match (site, ctx) {
                (
                    FieldAccessSite::Access {
                        field_span,
                        record_span,
                    },
                    InvalidRecordFieldContext::StructuralField,
                ) => {
                    write!(
                        f,
                        "Field {} not found in record {} of type `{}`",
                        fmt_span(field_span),
                        fmt_span(record_span),
                        record_ty,
                    )
                }
                (
                    FieldAccessSite::Access {
                        field_span,
                        record_span,
                    },
                    InvalidRecordFieldContext::ProjectionFallback,
                ) => {
                    write!(
                        f,
                        "No projection or structural field {} found for {} of type `{}`",
                        fmt_span(field_span),
                        fmt_span(record_span),
                        record_ty,
                    )
                }
                (FieldAccessSite::RequiredBy(span), InvalidRecordFieldContext::StructuralField) => {
                    write!(
                        f,
                        "Field `{field}` not found in record type `{record_ty}` (required by {})",
                        fmt_span(span),
                    )
                }
                (
                    FieldAccessSite::RequiredBy(span),
                    InvalidRecordFieldContext::ProjectionFallback,
                ) => {
                    write!(
                        f,
                        "No projection or structural field `{field}` found for type `{record_ty}` (required by {})",
                        fmt_span(span),
                    )
                }
            },
            InvalidRecordFieldAccess {
                field,
                record_ty,
                site,
                ctx,
            } => match (site, ctx) {
                (
                    FieldAccessSite::Access {
                        field_span,
                        record_span,
                    },
                    InvalidRecordFieldContext::StructuralField,
                ) => {
                    write!(
                        f,
                        "Expected record due to {}, got `{}` in {}",
                        fmt_span(field_span),
                        record_ty,
                        fmt_span(record_span)
                    )
                }
                (
                    FieldAccessSite::Access {
                        field_span,
                        record_span,
                    },
                    InvalidRecordFieldContext::ProjectionFallback,
                ) => {
                    write!(
                        f,
                        "No projection field {} found for type `{}`, and structural field lookup in {} requires a record",
                        fmt_span(field_span),
                        record_ty,
                        fmt_span(record_span)
                    )
                }
                (FieldAccessSite::RequiredBy(span), InvalidRecordFieldContext::StructuralField) => {
                    write!(
                        f,
                        "Expected record due to field `{field}`, got `{record_ty}` (required by {})",
                        fmt_span(span),
                    )
                }
                (
                    FieldAccessSite::RequiredBy(span),
                    InvalidRecordFieldContext::ProjectionFallback,
                ) => {
                    write!(
                        f,
                        "No projection field `{field}` found for type `{record_ty}`, and structural field lookup requires a record (required by {})",
                        fmt_span(span),
                    )
                }
            },
            InvalidVariantName { name, ty, valid } => {
                write!(
                    f,
                    "Variant name {} does not exist for variant type `{}`, valid names are `{}`",
                    fmt_span(name),
                    ty,
                    valid.join(", ")
                )
            }
            InvalidVariantType { name, ty } => {
                write!(
                    f,
                    "Type `{}` is not a variant, but variant constructor {} requires it",
                    ty,
                    fmt_span(name)
                )
            }
            InvalidVariantConstructor { span } => {
                write!(f, "Invalid variant constructor path {}", fmt_span(span))
            }
            ReturnOutsideFunction { span } => {
                write!(
                    f,
                    "Return statement can only be used inside a function, but found in sub-expression {}",
                    fmt_span(span)
                )
            }
            IsNotCorrectProductType {
                which,
                type_def,
                what,
                instantiation_span,
            } => {
                use WhichProductTypeIsNot::*;
                let which = match which {
                    Unit => "arguments, but none are provided in",
                    Record => "a record, but none is provided in",
                    Tuple => "a tuple, but none is provided in",
                };
                let what = match what {
                    WhatIsNotAProductType::EnumVariant(tag) => {
                        format!("Variant `{tag}` of `{}`", type_def.0)
                    }
                    WhatIsNotAProductType::Struct => format!("`{}`", type_def.0),
                };
                write!(
                    f,
                    "{} requires {} {}",
                    what,
                    which,
                    fmt_span(instantiation_span)
                )
            }
            InvalidStructField {
                type_def,
                instantiation_span,
                field_name,
                ..
            } => {
                write!(
                    f,
                    "Field `{}` does not exists in `{}`, but is present in {}",
                    field_name,
                    type_def.0,
                    fmt_span(instantiation_span)
                )
            }
            MissingStructField {
                type_def,
                field_name,
                instantiation_span,
            } => {
                write!(
                    f,
                    "Field `{}` from `{}` is missing in {}",
                    field_name,
                    type_def.0,
                    fmt_span(instantiation_span)
                )
            }
            InconsistentADT {
                a_type,
                a_span,
                b_type,
                b_span,
            } => {
                write!(
                    f,
                    "Inconsistent data types: {} due to {} is incompatible with {} due to {}",
                    a_type.adt_kind(),
                    fmt_span(a_span),
                    b_type.adt_kind(),
                    fmt_span(b_span)
                )
            }
            InconsistentPattern {
                a_type,
                a_span,
                b_type,
                b_span,
            } => {
                write!(
                    f,
                    "Inconsistent pattern types: {} due to `{}` is incompatible with {} due to `{}`",
                    a_type.name(),
                    fmt_span(a_span),
                    b_type.name(),
                    fmt_span(b_span)
                )
            }
            DuplicatedVariant {
                first_occurrence,
                ctx_span,
                ctx,
                ..
            } => {
                write!(
                    f,
                    "Duplicated variant {} in {} {}",
                    fmt_span(first_occurrence),
                    ctx.as_str(),
                    fmt_span(ctx_span)
                )
            }
            VariantNameConflictsWithType { name, span } => {
                write!(
                    f,
                    "Variant name `{name}` conflicts with a type name in {}",
                    fmt_span(span)
                )
            }
            ReservedName { name, span } => {
                write!(
                    f,
                    "Name `{name}` is reserved for the type of computations that never produce a value, found in {}",
                    fmt_span(span)
                )
            }
            RecordWildcardPatternNotAtEnd { pattern_span, .. } => {
                write!(
                    f,
                    "Record wildcard pattern .. must be at the end of the pattern in {}",
                    fmt_span(pattern_span)
                )
            }
            TraitImplNotFound {
                trait_ref,
                input_tys,
                fn_span,
            } => {
                write!(
                    f,
                    "Implementation of trait `{}` over types `{}` not found (when calling {})",
                    trait_ref,
                    input_tys.join(", "),
                    fmt_span(fn_span)
                )
            }
            TraitImplOutputEffectsMismatch {
                trait_ref,
                input_tys,
                mismatches,
                fn_span,
            } => {
                write!(
                    f,
                    "Implementation of trait `{}` over types `{}` declares {} (when calling {})",
                    trait_ref,
                    input_tys.join(", "),
                    format_output_effect_mismatches(mismatches),
                    fmt_span(fn_span)
                )
            }
            TraitSolverRecursionLimitExceeded {
                trait_ref,
                input_tys,
                fn_span,
            } => {
                write!(
                    f,
                    "Recursion limit exceeded while solving trait implementation for `{}` over types `{}` (at {})",
                    trait_ref,
                    input_tys.join(", "),
                    fmt_span(fn_span)
                )
            }
            ApplyingImplUnknown {
                trait_ref,
                input_tys,
                fn_span,
            } => write!(
                f,
                "{} (at {})",
                applying_impl_unknown_message(trait_ref, input_tys),
                fmt_span(fn_span)
            ),
            OutputEffectNotChosen {
                trait_ref,
                input_tys,
                effect,
                could_be_input_tys,
                written_by,
                span,
            } => write!(
                f,
                "{} (at {})",
                output_effect_not_chosen_message(
                    trait_ref,
                    input_tys,
                    effect,
                    could_be_input_tys,
                    written_by.as_ref()
                ),
                fmt_span(span)
            ),
            TraitSolverCycleDetected {
                trait_ref,
                input_tys,
                fn_span,
            } => {
                write!(
                    f,
                    "Cycle detected while solving trait implementation for `{}` over types `{}` (at {})",
                    trait_ref,
                    input_tys.join(", "),
                    fmt_span(fn_span)
                )
            }
            MethodsNotPartOfTrait { trait_ref, spans } => {
                write!(
                    f,
                    "Methods {} are not part of trait `{}`",
                    spans.iter().map(fmt_span).join(", "),
                    trait_ref
                )
            }
            TraitMethodImplsMissing {
                trait_ref,
                missings,
                impl_span,
            } => {
                write!(
                    f,
                    "Implementation of trait `{}` is missing methods `{}` in {}",
                    trait_ref,
                    missings.iter().join(", "),
                    fmt_span(impl_span)
                )
            }
            InvalidTraitAssociatedConstImpl {
                trait_ref,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(trait_ref), fmt_span(span))
            }
            TraitImplOrphanRuleViolation {
                trait_ref,
                input_tys,
                impl_span,
            } => {
                write!(
                    f,
                    "Implementation of foreign trait `{}` over types `{}` violates the orphan rule in {}: {ORPHAN_RULE_HINT}",
                    trait_ref,
                    input_tys.join(", "),
                    fmt_span(impl_span)
                )
            }
            PublicTraitImplMentionsPrivateType {
                trait_ref,
                private_ty,
                impl_span,
            } => {
                write!(
                    f,
                    "Public implementation of trait `{}` mentions private type `{}` in {}: {PRIVATE_IMPL_HINT}",
                    trait_ref,
                    private_ty,
                    fmt_span(impl_span)
                )
            }
            TraitImplForAnonymousStructuralType {
                input_ty,
                impl_span,
            } => {
                write!(
                    f,
                    "Trait implementations for anonymous structural type `{}` are not allowed in {}; define a named type and implement the trait for it instead",
                    input_ty,
                    fmt_span(impl_span)
                )
            }
            TraitImplInputRestrictsEffect {
                trait_ref,
                input_ty,
                restriction,
                impl_span,
            } => {
                write!(
                    f,
                    "{} in {}",
                    impl_effect_restriction_message(trait_ref, input_ty, *restriction),
                    fmt_span(impl_span)
                )
            }
            TraitImplEffectsMismatch { input_ty, fn_span } => {
                write!(
                    f,
                    "The impl selected by the types of `{}` does not accept their effects, and effects cannot select another impl (when calling {})",
                    input_ty,
                    fmt_span(fn_span)
                )
            }
            TraitImplOutputNotDetermined {
                trait_ref,
                output_ty,
                impl_span,
            } => {
                write!(
                    f,
                    "Output `{}` of the implementation of trait `{}` is not determined by its input types in {}; each type variable of an output must occur in the inputs or be an output of a constraint on them",
                    output_ty,
                    trait_ref,
                    fmt_span(impl_span)
                )
            }
            InferenceBlockedByPendingImpls { blocked } => {
                write!(
                    f,
                    "Cannot infer the types of {}, because they depend on each other. {}",
                    blocked
                        .iter()
                        .flat_map(|(span, blockers)| once(span).chain(blockers))
                        .unique()
                        .map(fmt_span)
                        .join(" and "),
                    WRITE_IMPL_INTERFACE_ADVICE
                )
            }
            TraitImplNativeOnly {
                trait_ref,
                impl_span,
            } => {
                write!(
                    f,
                    "Trait `{}` can only be implemented by trusted native code (at {})",
                    trait_ref,
                    fmt_span(impl_span)
                )
            }
            TraitImplSealed {
                trait_ref,
                impl_span,
            } => write!(
                f,
                "Trait `{trait_ref}` is sealed: only its module can implement it (at {})",
                fmt_span(impl_span)
            ),
            OverlappingTraitImpls {
                trait_ref,
                input_tys,
                impl_span,
                existing_impl,
                effects_ignored,
                ..
            } => {
                write!(
                    f,
                    "Implementation of trait `{}` over types `{}` overlaps with existing impl `{}` in {}{}",
                    trait_ref,
                    input_tys.join(", "),
                    existing_impl,
                    fmt_span(impl_span),
                    overlap_effects_hint(*effects_ignored)
                )
            }
            TraitMethodArgCountMismatch {
                trait_ref,
                method_name,
                expected,
                got,
                args_span,
                ..
            } => {
                write!(
                    f,
                    "Method `{}` of trait `{}` expects {} arguments, but {} are provided in {}",
                    method_name,
                    trait_ref,
                    expected,
                    got,
                    fmt_span(args_span)
                )
            }
            TraitMethodEffectMismatch {
                trait_ref,
                method_name,
                expected,
                got,
                span,
                names,
            } => {
                write!(
                    f,
                    "Method `{}` of trait `{}` has effects `{}`, but implementation has effects `{}` in {}",
                    method_name,
                    trait_ref,
                    NamedEffectRow(expected, names),
                    NamedEffectRow(got, names),
                    fmt_span(span)
                )
            }
            TraitOutputEffectMismatch {
                trait_ref,
                output,
                source,
                source_span,
                target,
                span,
                names,
            } => {
                write!(
                    f,
                    "Output effect `{}` of trait `{}` does not fit: `{}`",
                    output,
                    trait_ref,
                    NamedEffectRow(source, names),
                )?;
                // The effect may come from elsewhere than the trait's use.
                if source_span != span {
                    write!(f, " due to {}", fmt_span(source_span))?;
                }
                write!(
                    f,
                    " is not included in `{}`, as required by {}",
                    NamedEffectRow(target, names),
                    fmt_span(span)
                )
            }
            CompilerOnlyTraitMethodUse {
                trait_ref,
                method_name,
                span,
            } => {
                write!(
                    f,
                    "Method `{}::{}` is compiler-only and cannot be used in Ferlium source in {}",
                    trait_ref,
                    method_name,
                    fmt_span(span)
                )
            }
            UnsafeFeatureUseNotAllowed { feature, span } => {
                write!(
                    f,
                    "Unsafe feature {} cannot be used in this context in {}",
                    feature,
                    fmt_span(span)
                )
            }
            InvalidLoopControl {
                control,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(*control), fmt_span(span))
            }
            IdentifierBoundMoreThanOnceInAPattern {
                first_occurrence,
                pattern_span,
                ..
            } => {
                write!(
                    f,
                    "Identifier {} bound more than once in a pattern: {}",
                    fmt_span(first_occurrence),
                    fmt_span(pattern_span)
                )
            }
            DuplicatedLiteralPattern {
                first_occurrence,
                match_span,
                ..
            } => {
                write!(
                    f,
                    "Duplicated literal pattern {} in match {}",
                    fmt_span(first_occurrence),
                    fmt_span(match_span)
                )
            }
            EmptyMatchBody { span } => {
                write!(f, "Match body cannot be empty in {}", fmt_span(span))
            }
            MissingMatchVariants { span, ty, missing } => {
                write!(
                    f,
                    "{} in {}",
                    missing_variants_message(ty, missing),
                    fmt_span(span)
                )
            }
            NonExhaustivePattern {
                span,
                ty,
                missing,
                has_more,
            } => {
                write!(
                    f,
                    "{} in {}",
                    missing_value_message(ty, missing, *has_more),
                    fmt_span(span)
                )
            }
            TypeValuesCannotBeEnumerated { span, ty } => {
                write!(f, "{} in {}", wildcard_arm_message(ty), fmt_span(span))
            }
            MutablePathsOverlap {
                a_span,
                b_span,
                fn_span,
            } => {
                write!(
                    f,
                    "Mutable paths overlap: {} and {} when calling {}",
                    fmt_span(a_span),
                    fmt_span(b_span),
                    fmt_span(fn_span),
                )
            }
            ExclusiveAccessOverlap {
                target_span,
                access_span,
                scope_span,
            } => {
                write!(
                    f,
                    "Exclusive access to {} overlaps with access {} in {}",
                    fmt_span(target_span),
                    fmt_span(access_span),
                    fmt_span(scope_span),
                )
            }
            InvalidBracesInStringFormatting { span } => {
                write!(f, "{INVALID_FORMAT_BRACES} Found {}", fmt_span(span))
            }
            UndefinedVarInStringFormatting {
                var_span,
                string_span,
            } => {
                write!(
                    f,
                    "Undefined variable {} used in string formatting {}",
                    fmt_span(var_span),
                    fmt_span(string_span),
                )
            }
            InvalidEffectInclusion {
                source,
                source_span,
                target,
                target_span,
                names,
            } => {
                write!(
                    f,
                    "Invalid effect inclusion: `{}` due to {} is incompatible with `{}` due to {}",
                    NamedEffectRow(source, names),
                    fmt_span(source_span),
                    NamedEffectRow(target, names),
                    fmt_span(target_span),
                )
            }
            UnknownProperty {
                scope,
                variable,
                cause,
                ..
            } => {
                write!(
                    f,
                    "Unknown {} property: `{}.{}`",
                    cause.as_prefix(),
                    scope,
                    variable
                )
            }
            InvalidSubscriptDefinition {
                subject,
                kind,
                span,
            } => {
                write!(f, "{} in {}", kind.message(*subject), fmt_span(span))
            }
            InvalidSubscriptUse { name, kind, span } => {
                write!(f, "{} in {}", kind.message(*name), fmt_span(span))
            }
            InvalidYield { kind, span } => {
                write!(f, "{} in {}", kind.message(), fmt_span(span))
            }
            UnsupportedSubscriptFeature { kind, span } => {
                write!(f, "Unsupported: {} in {}", kind.message(), fmt_span(span))
            }
            Unsupported { span, reason } => {
                write!(f, "Unsupported: {} in {}", reason, fmt_span(span))
            }
            /*UnresolvedImport {
                function_path,
                span,
            } => {
                write!(f, "Unresolved import: `{}` in `{}`", function_path, fmt_span(span))
            }
            ImportSignatureMismatch {
                function_path,
                expected_signature,
                got_signature,
                span,
            } => {
                write!(
                    f,
                    "Import signature mismatch for `{}`: expected `{}`, got `{}` in `{}`",
                    function_path,
                    expected_signature,
                    got_signature,
                    fmt_span(span)
                )
            }*/
            CircularImportDependency {
                origin,
                import_chain,
                span,
            } => write!(
                f,
                "Circular import dependency from {}: {} -> {} in `{}`",
                origin,
                import_chain.iter().join(" -> "),
                import_chain[0],
                fmt_span(span)
            ),
            Internal { span, error } => write!(f, "ICE: {} in {}", error, fmt_span(span)),
        }
    }
}

#[macro_export]
macro_rules! compilation_error {
    ($($ctor:tt)*) => {
        CompilationError::new(
            $crate::compiler::error::CompilationErrorImpl::$($ctor)*
        )
    };
}

impl CompilationError {
    pub fn resolve_types(error: InternalCompilationError, env: &ModuleEnv<'_>) -> Self {
        use CompilationErrorImpl::*;
        let NamedCompilationError { error, names } = *error.0;
        let names = names.unwrap_or_default();
        let display = TypeDisplayEnv::new(env, &names.tys)
            .with_eff_var_names(&names.effs)
            .with_reserved_names(&names.reserved);
        match error {
            CompilerLimitExceeded(error) => compilation_error!(CompilerLimitExceeded(error)),
            ParsingFailed(errors) => compilation_error!(ParsingFailed(errors)),
            DeniedLints(errors) => compilation_error!(DeniedLints(errors)),
            NameDefinedMultipleTimes {
                name,
                first_occurrence,
                second_occurrence,
            } => compilation_error!(NameDefinedMultipleTimes {
                name,
                first_occurrence,
                second_occurrence,
            }),
            NameImportedMultipleTimes { name, occurrences } => {
                compilation_error!(NameImportedMultipleTimes { name, occurrences })
            }
            ImportConflictsWithLocalDefinition {
                name,
                definition_span,
                import_site,
            } => compilation_error!(ImportConflictsWithLocalDefinition {
                name,
                definition_span,
                import_site,
            }),
            ImportNotFound(site) => {
                compilation_error!(ImportNotFound(site))
            }
            TypeNotFound(span) => compilation_error!(TypeNotFound(span)),
            EffectNotFound { name, span } => compilation_error!(EffectNotFound { name, span }),
            EffectVariablesCombined {
                first,
                second,
                span,
            } => compilation_error!(EffectVariablesCombined {
                first,
                second,
                span
            }),
            AmbiguousEffectGeneric { name, span } => {
                compilation_error!(AmbiguousEffectGeneric { name, span })
            }
            RecursiveGroupBodyDoesNotFit { function, span } => {
                compilation_error!(RecursiveGroupBodyDoesNotFit { function, span })
            }
            RecursiveGroupDoesNotSettle {
                function,
                rounds,
                growing,
                span,
            } => compilation_error!(RecursiveGroupDoesNotSettle {
                function,
                rounds,
                growing: growing.map(|requirement| requirement.format_with(&display).to_string()),
                span,
            }),
            TraitNotFound(span) => compilation_error!(TraitNotFound(span)),
            AmbiguousTraitMethod {
                method_name,
                trait_refs,
                span,
            } => compilation_error!(AmbiguousTraitMethod {
                method_name,
                trait_refs: trait_refs
                    .into_iter()
                    .map(|trait_ref| env.written_trait_name(trait_ref).to_string())
                    .collect(),
                span,
            }),
            InvalidGenericParams { owner, kind, span } => {
                compilation_error!(InvalidGenericParams { owner, kind, span })
            }
            InvalidTraitConstraint {
                trait_name,
                kind,
                span,
            } => compilation_error!(InvalidTraitConstraint {
                trait_name,
                kind,
                span,
            }),
            InvalidTraitDefinition {
                trait_name,
                kind,
                span,
            } => compilation_error!(InvalidTraitDefinition {
                trait_name,
                kind,
                span,
            }),
            UnsupportedTraitDefinition {
                trait_name,
                kind,
                span,
            } => compilation_error!(UnsupportedTraitDefinition {
                trait_name,
                kind,
                span,
            }),
            InvalidEnumDefaultAttribute {
                type_name,
                kind,
                span,
            } => compilation_error!(InvalidEnumDefaultAttribute {
                type_name,
                kind,
                span,
            }),
            InvalidAttribute {
                attribute_name,
                target,
                kind,
                span,
            } => compilation_error!(InvalidAttribute {
                attribute_name,
                target,
                kind,
                span,
            }),
            WrongNumberOfEffectArguments {
                type_name,
                expected,
                expected_span,
                got,
                got_span,
                function_type_span,
            } => compilation_error!(WrongNumberOfEffectArguments {
                type_name,
                expected,
                expected_span,
                got,
                got_span,
                function_type_span,
            }),
            WrongNumberOfArguments {
                expected,
                expected_span,
                got,
                got_span,
            } => compilation_error!(WrongNumberOfArguments {
                expected,
                expected_span,
                got,
                got_span,
            }),
            UndeclaredAssignment {
                name,
                span,
                needs_mut,
            } => {
                compilation_error!(UndeclaredAssignment {
                    name,
                    span,
                    needs_mut
                })
            }
            MutabilityMustBe {
                source_span,
                reason_span,
                what,
                ctx,
                by_default,
            } => compilation_error!(MutabilityMustBe {
                source_span,
                reason_span,
                what,
                ctx,
                by_default
            }),
            TypeMismatch {
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                sub_or_same,
            } => compilation_error!(TypeMismatch {
                current_ty: current_ty.format_with(&display).to_string(),
                current_span,
                expected_ty: expected_ty.format_with(&display).to_string(),
                expected_span,
                sub_or_same,
            }),
            NamedTypeMismatch {
                current_decl,
                current_span,
                expected_decl,
                expected_span,
            } => {
                let current_decl = type_def_origin_from_internal(current_decl, current_span, env);
                let expected_decl =
                    type_def_origin_from_internal(expected_decl, expected_span, env);
                compilation_error!(NamedTypeMismatch {
                    current_decl,
                    current_span,
                    expected_decl,
                    expected_span,
                })
            }
            PrivateReprAccess {
                type_def,
                access_span,
            } => {
                let type_def = type_def_origin_from_internal(type_def, access_span, env);
                compilation_error!(PrivateReprAccess {
                    type_def,
                    access_span
                })
            }
            InfiniteType { kind, span } => {
                let kind = match kind {
                    InfiniteTypeKind::TypeVariableCycle { ty_var, ty } => {
                        InfiniteTypeKind::TypeVariableCycle {
                            ty_var: Type::variable(ty_var).format_with(&display).to_string(),
                            ty: ty.format_with(&display).to_string(),
                        }
                    }
                    InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant {
                        ty_var,
                        ty,
                    } => InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant {
                        ty_var: Type::variable(ty_var).format_with(&display).to_string(),
                        ty: ty.format_with(&display).to_string(),
                    },
                    InfiniteTypeKind::ProductCycleWithoutSum { name } => {
                        InfiniteTypeKind::ProductCycleWithoutSum { name }
                    }
                    InfiniteTypeKind::SumCycleWithoutTerminatingVariant { name } => {
                        InfiniteTypeKind::SumCycleWithoutTerminatingVariant { name }
                    }
                };
                compilation_error!(InfiniteType { kind, span })
            }
            InvalidRecursiveType { kind, span } => {
                compilation_error!(InvalidRecursiveType { kind, span })
            }
            UnboundTypeVar { ty_var, ty, span } => compilation_error!(UnboundTypeVar {
                ty_var: Type::variable(ty_var).format_with(&display).to_string(),
                ty: ty.format_with(&display).to_string(),
                span,
            }),
            UnresolvedConstraints { constraints, span } => {
                compilation_error!(UnresolvedConstraints {
                    constraints: constraints
                        .iter()
                        .map(|c| c.format_with(&display).to_string())
                        .collect(),
                    span,
                })
            }
            PrivateRequirementInPublicContract { requirement, span } => {
                compilation_error!(PrivateRequirementInPublicContract {
                    requirement: requirement.format_with(&display).to_string(),
                    span,
                })
            }
            GenericFixedByImpl {
                generic,
                fixed_to,
                requirement,
                span,
            } => compilation_error!(GenericFixedByImpl {
                generic: generic.format_with(&display).to_string(),
                fixed_to: fixed_to.format_with(&display).to_string(),
                requirement: requirement.format_with(&display).to_string(),
                span,
            }),
            UndeclaredRequirement {
                requirement, span, ..
            } => {
                let unnamed = requirement
                    .inner_ty_vars()
                    .iter()
                    .any(|var| !names.tys.contains_key(var));
                compilation_error!(UndeclaredRequirement {
                    requirement: requirement.format_with(&display).to_string(),
                    unnamed,
                    span,
                })
            }
            PrivateNameInPublicContract {
                item_kind,
                item,
                private_kind,
                private,
                span,
            } => compilation_error!(PrivateNameInPublicContract {
                item_kind,
                item,
                private_kind,
                private,
                span,
            }),
            InvalidTupleIndex {
                index,
                index_span,
                tuple_length,
                tuple_span,
            } => compilation_error!(InvalidTupleIndex {
                index,
                index_span,
                tuple_length,
                tuple_span,
            }),
            InvalidTupleProjection {
                expr_ty,
                expr_span,
                index_span,
            } => compilation_error!(InvalidTupleProjection {
                expr_ty: expr_ty.format_with(&display).to_string(),
                expr_span,
                index_span,
            }),
            DuplicatedField {
                first_occurrence,
                second_occurrence,
                constructor_span,
                ctx,
            } => compilation_error!(DuplicatedField {
                first_occurrence,
                second_occurrence,
                constructor_span,
                ctx,
            }),
            UnboundIndexElement { span } => compilation_error!(UnboundIndexElement { span }),
            InvalidIndexReceiver { ty, span } => compilation_error!(InvalidIndexReceiver {
                ty: ty.format_with(&display).to_string(),
                span
            }),
            InvalidFieldCall { field, span, kind } => {
                let show = |ty: Type| ty.format_with(&display).to_string();
                let kind = match kind {
                    InvalidFieldCallKind::Variant(ty) => {
                        InvalidFieldCallKind::Variant(ty.map(show))
                    }
                    InvalidFieldCallKind::Array => InvalidFieldCallKind::Array,
                    InvalidFieldCallKind::MissingField(ty) => {
                        InvalidFieldCallKind::MissingField(show(ty))
                    }
                    InvalidFieldCallKind::NotFunction(ty) => {
                        InvalidFieldCallKind::NotFunction(show(ty))
                    }
                };
                compilation_error!(InvalidFieldCall { field, span, kind })
            }
            InvalidRecordField {
                field,
                record_ty,
                site,
                ctx,
            } => compilation_error!(InvalidRecordField {
                field,
                record_ty: record_ty.format_with(&display).to_string(),
                site,
                ctx,
            }),
            InvalidRecordFieldAccess {
                field,
                record_ty,
                site,
                ctx,
            } => compilation_error!(InvalidRecordFieldAccess {
                field,
                record_ty: record_ty.format_with(&display).to_string(),
                site,
                ctx,
            }),
            InvalidVariantName { name, ty, .. } => compilation_error!(InvalidVariantName {
                name,
                ty: ty.format_with(&display).to_string(),
                valid: ty
                    .data()
                    .as_variant()
                    .unwrap()
                    .iter()
                    .map(|(name, _)| name.to_string())
                    .collect(),
            }),
            InvalidVariantType { name, ty } => compilation_error!(InvalidVariantType {
                name,
                ty: ty.format_with(&display).to_string(),
            }),
            InvalidBracesInStringFormatting { span } => {
                compilation_error!(InvalidBracesInStringFormatting { span })
            }
            InvalidVariantConstructor { span } => {
                compilation_error!(InvalidVariantConstructor { span })
            }
            ReturnOutsideFunction { span } => {
                compilation_error!(ReturnOutsideFunction { span })
            }
            IsNotCorrectProductType {
                which,
                type_def,
                what,
                instantiation_span,
            } => {
                let type_def = type_def_origin_from_internal(type_def, instantiation_span, env);
                compilation_error!(IsNotCorrectProductType {
                    which,
                    type_def,
                    what,
                    instantiation_span,
                })
            }
            InvalidStructField {
                type_def,
                field_name,
                field_span,
                instantiation_span,
            } => {
                let type_def = type_def_origin_from_internal(type_def, instantiation_span, env);
                compilation_error!(InvalidStructField {
                    type_def,
                    field_name,
                    field_span,
                    instantiation_span,
                })
            }
            MissingStructField {
                type_def,
                field_name,
                instantiation_span,
            } => {
                let type_def = type_def_origin_from_internal(type_def, instantiation_span, env);
                compilation_error!(MissingStructField {
                    type_def,
                    field_name,
                    instantiation_span,
                })
            }
            InconsistentADT {
                a_type,
                a_span,
                b_type,
                b_span,
            } => compilation_error!(InconsistentADT {
                a_type,
                a_span,
                b_type,
                b_span,
            }),
            InconsistentPattern {
                a_type,
                a_span,
                b_type,
                b_span,
            } => compilation_error!(InconsistentPattern {
                a_type,
                a_span,
                b_type,
                b_span,
            }),
            DuplicatedVariant {
                first_occurrence,
                second_occurrence,
                ctx_span,
                ctx,
            } => compilation_error!(DuplicatedVariant {
                first_occurrence,
                second_occurrence,
                ctx_span,
                ctx
            }),
            VariantNameConflictsWithType { name, span } => {
                compilation_error!(VariantNameConflictsWithType { name, span })
            }
            ReservedName { name, span } => {
                compilation_error!(ReservedName { name, span })
            }
            RecordWildcardPatternNotAtEnd {
                pattern_span,
                wildcard_span,
            } => {
                compilation_error!(RecordWildcardPatternNotAtEnd {
                    pattern_span,
                    wildcard_span
                })
            }
            TraitImplNotFound {
                trait_ref,
                input_tys,
                fn_span,
            } => compilation_error!(TraitImplNotFound {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                fn_span,
            }),
            TraitImplOutputEffectsMismatch {
                trait_ref,
                input_tys,
                mismatches,
                fn_span,
            } => compilation_error!(TraitImplOutputEffectsMismatch {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                mismatches,
                fn_span,
            }),
            TraitSolverRecursionLimitExceeded {
                trait_ref,
                input_tys,
                fn_span,
            } => compilation_error!(TraitSolverRecursionLimitExceeded {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                fn_span,
            }),
            ApplyingImplUnknown {
                trait_ref,
                input_tys,
                fn_span,
            } => compilation_error!(ApplyingImplUnknown {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                fn_span,
            }),
            OutputEffectNotChosen {
                trait_ref,
                input_tys,
                effect,
                could_be_input_tys,
                written_by,
                span,
            } => {
                let named = |trait_ref, tys: Vec<Type>| {
                    tys.iter()
                        .zip(env.trait_def(trait_ref).input_type_names.iter())
                        .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                        .collect::<Vec<_>>()
                };
                let effect_name =
                    |trait_ref, effect: usize| env.trait_def(trait_ref).output_effect_names[effect];
                compilation_error!(OutputEffectNotChosen {
                    trait_ref: env.written_trait_name(trait_ref).to_string(),
                    input_tys: named(trait_ref, input_tys),
                    effect: effect_name(trait_ref, effect),
                    could_be_input_tys: named(trait_ref, could_be_input_tys),
                    written_by: written_by.map(|(by_trait, by_inputs, by_effect)| (
                        env.written_trait_name(by_trait).to_string(),
                        named(by_trait, by_inputs),
                        effect_name(by_trait, by_effect),
                    )),
                    span,
                })
            }
            TraitSolverCycleDetected {
                trait_ref,
                input_tys,
                fn_span,
            } => compilation_error!(TraitSolverCycleDetected {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                fn_span,
            }),
            MethodsNotPartOfTrait { trait_ref, spans } => {
                compilation_error!(MethodsNotPartOfTrait {
                    trait_ref: env.written_trait_name(trait_ref).to_string(),
                    spans
                })
            }
            TraitMethodImplsMissing {
                trait_ref,
                missings,
                impl_span,
            } => compilation_error!(TraitMethodImplsMissing {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                missings,
                impl_span,
            }),
            InvalidTraitAssociatedConstImpl {
                trait_ref,
                kind,
                span,
            } => compilation_error!(InvalidTraitAssociatedConstImpl {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                kind,
                span,
            }),
            TraitImplOrphanRuleViolation {
                trait_ref,
                input_tys,
                impl_span,
            } => compilation_error!(TraitImplOrphanRuleViolation {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                impl_span,
            }),
            PublicTraitImplMentionsPrivateType {
                trait_ref,
                private_ty,
                impl_span,
            } => compilation_error!(PublicTraitImplMentionsPrivateType {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                private_ty: private_ty.format_with(&display).to_string(),
                impl_span,
            }),
            TraitImplForAnonymousStructuralType {
                input_ty,
                impl_span,
            } => compilation_error!(TraitImplForAnonymousStructuralType {
                input_ty: input_ty.format_with(&display).to_string(),
                impl_span,
            }),
            TraitImplInputRestrictsEffect {
                trait_ref,
                input_ty,
                restriction,
                impl_span,
            } => compilation_error!(TraitImplInputRestrictsEffect {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_ty: input_ty.format_with(&display).to_string(),
                restriction,
                impl_span,
            }),
            TraitImplEffectsMismatch { input_ty, fn_span } => {
                compilation_error!(TraitImplEffectsMismatch {
                    input_ty: input_ty.format_with(&display).to_string(),
                    fn_span,
                })
            }
            TraitImplOutputNotDetermined {
                trait_ref,
                output_ty,
                impl_span,
            } => compilation_error!(TraitImplOutputNotDetermined {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                output_ty: output_ty.format_with(&display).to_string(),
                impl_span,
            }),
            InferenceBlockedByPendingImpls { blocked } => {
                compilation_error!(InferenceBlockedByPendingImpls { blocked })
            }
            TraitImplNativeOnly {
                trait_ref,
                impl_span,
            } => compilation_error!(TraitImplNativeOnly {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                impl_span,
            }),
            TraitImplSealed {
                trait_ref,
                impl_span,
            } => compilation_error!(TraitImplSealed {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                impl_span,
            }),
            OverlappingTraitImpls {
                trait_ref,
                input_tys,
                impl_span,
                existing_impl,
                existing_span,
                effects_ignored,
            } => compilation_error!(OverlappingTraitImpls {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                input_tys: input_tys
                    .iter()
                    .zip(env.trait_def(trait_ref).input_type_names.iter())
                    .map(|(ty, name)| format!("{name} = {}", ty.format_with(&display)))
                    .collect(),
                impl_span,
                existing_impl: external_trait_impl_header_from_internal(
                    existing_impl,
                    trait_ref,
                    env
                ),
                existing_span,
                effects_ignored,
            }),
            TraitMethodArgCountMismatch {
                trait_ref,
                method_name,
                method_index,
                expected,
                got,
                args_span,
            } => compilation_error!(TraitMethodArgCountMismatch {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                method_name,
                method_index,
                expected,
                got,
                args_span,
            }),
            TraitMethodEffectMismatch {
                trait_ref,
                method_name,
                expected,
                got,
                span,
                names,
            } => compilation_error!(TraitMethodEffectMismatch {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                method_name,
                expected,
                got,
                span,
                names,
            }),
            TraitOutputEffectMismatch {
                trait_ref,
                output,
                source,
                source_span,
                target,
                span,
                names,
            } => compilation_error!(TraitOutputEffectMismatch {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                output,
                source,
                source_span,
                target,
                span,
                names,
            }),
            CompilerOnlyTraitMethodUse {
                trait_ref,
                method_name,
                span,
            } => compilation_error!(CompilerOnlyTraitMethodUse {
                trait_ref: env.written_trait_name(trait_ref).to_string(),
                method_name,
                span,
            }),
            UnsafeFeatureUseNotAllowed { feature, span } => {
                compilation_error!(UnsafeFeatureUseNotAllowed { feature, span })
            }
            InvalidLoopControl {
                control,
                kind,
                span,
            } => compilation_error!(InvalidLoopControl {
                control,
                kind,
                span,
            }),
            IdentifierBoundMoreThanOnceInAPattern {
                first_occurrence,
                second_occurrence,
                pattern_span,
            } => compilation_error!(IdentifierBoundMoreThanOnceInAPattern {
                first_occurrence,
                second_occurrence,
                pattern_span,
            }),
            DuplicatedLiteralPattern {
                first_occurrence,
                second_occurrence,
                match_span,
            } => compilation_error!(DuplicatedLiteralPattern {
                first_occurrence,
                second_occurrence,
                match_span,
            }),
            EmptyMatchBody { span: cond_span } => {
                compilation_error!(EmptyMatchBody { span: cond_span })
            }
            MissingMatchVariants { span, ty, missing } => {
                compilation_error!(MissingMatchVariants {
                    span,
                    ty: ty.format_with(&display).to_string(),
                    missing,
                })
            }
            NonExhaustivePattern {
                span,
                ty,
                missing,
                has_more,
            } => {
                compilation_error!(NonExhaustivePattern {
                    missing,
                    has_more,
                    span,
                    ty: ty.format_with(&display).to_string(),
                })
            }
            TypeValuesCannotBeEnumerated { span, ty } => {
                compilation_error!(TypeValuesCannotBeEnumerated {
                    span,
                    ty: ty.format_with(&display).to_string(),
                })
            }
            MutablePathsOverlap {
                a_span,
                b_span,
                fn_span,
            } => compilation_error!(MutablePathsOverlap {
                a_span,
                b_span,
                fn_span,
            }),
            ExclusiveAccessOverlap {
                target_span,
                access_span,
                scope_span,
            } => compilation_error!(ExclusiveAccessOverlap {
                target_span,
                access_span,
                scope_span,
            }),
            UndefinedVarInStringFormatting {
                var_span,
                string_span,
            } => compilation_error!(UndefinedVarInStringFormatting {
                var_span,
                string_span,
            }),
            InvalidEffectInclusion {
                source,
                source_span,
                target,
                target_span,
                names,
            } => compilation_error!(InvalidEffectInclusion {
                source,
                source_span,
                target,
                target_span,
                names,
            }),
            UnknownProperty {
                scope,
                variable,
                cause,
                span,
            } => compilation_error!(UnknownProperty {
                scope,
                variable,
                cause,
                span,
            }),
            InvalidSubscriptDefinition {
                subject,
                kind,
                span,
            } => compilation_error!(InvalidSubscriptDefinition {
                subject,
                kind,
                span
            }),
            InvalidSubscriptUse { name, kind, span } => {
                compilation_error!(InvalidSubscriptUse { name, kind, span })
            }
            InvalidYield { kind, span } => compilation_error!(InvalidYield { kind, span }),
            UnsupportedSubscriptFeature { kind, span } => {
                compilation_error!(UnsupportedSubscriptFeature { kind, span })
            }
            Unsupported { span, reason } => compilation_error!(Unsupported { span, reason }),
            /*UnresolvedImport {
                function_path,
                span,
            } => compilation_error!(UnresolvedImport {
                function_path,
                span,
            }),
            ImportSignatureMismatch {
                function_path,
                expected_signature,
                got_signature,
                span,
            } => compilation_error!(ImportSignatureMismatch {
                function_path,
                expected_signature,
                got_signature,
                span,
            }),*/
            CircularImportDependency {
                origin,
                import_chain,
                span,
            } => {
                compilation_error!(CircularImportDependency {
                    origin,
                    import_chain,
                    span
                })
            }
            Internal { span, error } => compilation_error!(Internal { span, error }),
        }
    }
}

/// Renders declared and requested output effects, for example "`E = ()`, which does not accept
/// the requested `fallible`".
pub(crate) fn format_output_effect_mismatches(mismatches: &[(Ustr, EffType, EffType)]) -> String {
    mismatches
        .iter()
        .map(|(name, declared, requested)| {
            format!(
                "`{name} = {}`, which does not accept the requested `{}`",
                EffectRow(declared),
                EffectRow(requested)
            )
        })
        .collect::<Vec<_>>()
        .join(", and ")
}
