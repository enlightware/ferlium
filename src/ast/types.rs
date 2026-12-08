// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Display};

use derive_new::new;
use enum_as_inner::EnumAsInner;
use ustr::Ustr;

use super::{Parsed, Path, Phase, SubscriptMemberMode, UstrSpan, format_effect_binding_value};
use crate::{
    FxHashMap, FxHashSet, Location,
    compiler::error::InternalCompilationError,
    containers::{B, b},
    format::{FormatWith, write_identifier, write_identifier_list, write_with_separator},
    module::{ModuleEnv, Visibility},
    types::{
        mutability::{FormatInFnArg, MutType as IrMutType},
        r#type::Type as IrType,
    },
};

pub type TypeSpan<P> = (<P as Phase>::Type, Location);

/// Generic parameters as written in source.
///
/// The type section preserves the historical `<T, U>` behavior. The optional
/// effect section is written after `!`, for example `<T ! E>`.
#[derive(Debug, Clone, Default, PartialEq, Eq, new)]
pub struct GenericParams {
    type_params: Vec<UstrSpan>,
    effect_params: Vec<UstrSpan>,
}

impl GenericParams {
    pub fn is_empty(&self) -> bool {
        self.type_params.is_empty() && self.effect_params.is_empty()
    }

    pub fn type_params(&self) -> &[UstrSpan] {
        &self.type_params
    }

    pub fn effect_params(&self) -> &[UstrSpan] {
        &self.effect_params
    }

    pub fn format_source(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_empty() {
            return Ok(());
        }
        write!(f, "<")?;
        if !self.type_params.is_empty() {
            write_identifier_list(self.type_params.iter().map(|(s, _)| s.as_str()), ", ", f)?;
        }
        if !self.effect_params.is_empty() {
            if !self.type_params.is_empty() {
                write!(f, " ")?;
            }
            write!(f, "! ")?;
            write_identifier_list(self.effect_params.iter().map(|(s, _)| s.as_str()), ", ", f)?;
        }
        write!(f, ">")
    }
}

/// A spanned type alias during parsing
#[derive(Debug, Clone, new)]
pub struct TypeAlias {
    pub visibility: Visibility,
    pub name: UstrSpan,
    pub generic_params: GenericParams,
    pub ty: TypeSpan<Parsed>,
    pub doc: Option<String>,
}

pub type PTypeAlias = TypeAlias;

impl FormatWith<ModuleEnv<'_>> for TypeAlias {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv) -> fmt::Result {
        write_identifier(f, self.name.0.as_str())?;
        self.generic_params.format_source(f)?;
        write!(f, ": ")?;
        self.ty.0.fmt_with(f, env)
    }
}

/// A spanned Type during parsing
pub type PTypeSpan = TypeSpan<Parsed>;

/// A spanned (MutType, Type)
pub type MutTypeTypeSpan<P> = (Option<<P as Phase>::MutType>, <P as Phase>::Type, Location);

/// A spanned (MutType, Type) during parsing
pub type PMutTypeTypeSpan = MutTypeTypeSpan<Parsed>;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PMutType {
    Mut,
    Infer,
    /// `&access`, which only the parameters of a subscript and of a subscript type admit.
    Access,
}
impl Display for PMutType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PMutType::Mut => write!(f, "mut"),
            PMutType::Infer => write!(f, "?"),
            PMutType::Access => write!(f, "access"),
        }
    }
}
impl FormatInFnArg for PMutType {
    fn format_in_fn_arg(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "&{self} ")
    }
}

/// How a parameter is passed, as written and desugared.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DMutType {
    /// As a mode, resolved or to infer.
    Mode(IrMutType),
    /// According to the access, `&access`: by value to the `ref` member of a subscript and
    /// `&mut` to its `mut` member. Only a parameter of a subscript is passed so.
    Access,
}
impl DMutType {
    pub fn is_variable(&self) -> bool {
        matches!(self, Self::Mode(mut_ty) if mut_ty.is_variable())
    }

    /// The mode of a parameter of a function, which is never passed according to the access.
    pub fn function_mode(self) -> IrMutType {
        match self {
            Self::Mode(mut_ty) => mut_ty,
            Self::Access => {
                panic!("only a parameter of a subscript is passed according to the access")
            }
        }
    }
}
impl FormatInFnArg for DMutType {
    fn format_in_fn_arg(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Mode(mut_ty) => mut_ty.format_in_fn_arg(f),
            Self::Access => write!(f, "&access "),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, new)]
pub struct PFnArgType {
    pub ty: TypeSpan<Parsed>,
    // TODO: currently we do not support generic mutability in type annotations
    pub mut_ty: Option<PMutType>,
    pub span: Location,
}

impl FormatWith<ModuleEnv<'_>> for PFnArgType {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        if let Some(mut_ty) = &self.mut_ty {
            write!(f, "&{mut_ty} ")?;
        }
        self.ty.0.fmt_with(f, env)
    }
}

/// A parsed effect name, either a primitive effect or a trait output effect
/// resolved later by desugaring.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PEffect {
    pub name: UstrSpan,
}

impl Display for PEffect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_identifier(f, self.name.0.as_str())
    }
}

/// Effect information attached to a parsed function type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PFnEffects {
    ImplicitPure,
    ImplicitGeneric,
    Explicit(Vec<PEffect>),
}

impl PFnEffects {
    pub fn implicit(has_generic_effects: bool) -> Self {
        if has_generic_effects {
            Self::ImplicitGeneric
        } else {
            Self::ImplicitPure
        }
    }
}

/// The type of a function
#[derive(Debug, Clone, PartialEq, Eq, new)]
pub struct PFnType {
    pub args: Vec<PFnArgType>,
    pub ret: TypeSpan<Parsed>,
    pub effects: PFnEffects,
}
impl PFnType {
    /// Collect indices of types in ty_names that are referenced in this type.
    pub fn collect_refs(
        &self,
        name: Ustr,
        ty_names: &FxHashMap<Ustr, usize>,
        collected: &mut FxHashSet<usize>,
    ) -> Result<(), InternalCompilationError> {
        for arg in &self.args {
            arg.ty.0.collect_refs(name, ty_names, collected)?;
        }
        self.ret.0.collect_refs(name, ty_names, collected)
    }
}

impl FormatWith<ModuleEnv<'_>> for PFnType {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, arg) in self.args.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            arg.fmt_with(f, env)?;
        }
        write!(f, ") -> ")?;
        self.ret.0.fmt_with(f, env)?;
        if let PFnEffects::Explicit(effects) = &self.effects {
            write!(f, " ! ")?;
            format_effect_binding_value(effects, f)?;
        }
        Ok(())
    }
}

/// The type of a first-class subscript: the signature of its declaration, then its members.
#[derive(Debug, Clone, PartialEq, Eq, new)]
pub struct PSubscriptType {
    pub args: Vec<PFnArgType>,
    pub ret: TypeSpan<Parsed>,
    pub members: PSubscriptTypeMembers,
}

/// The members of a written subscript type, with their effects as written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PSubscriptTypeMembers {
    /// `ref`, `mut` or `ref mut`: the members of `mode`, with the effects that they share.
    Shared(SubscriptMemberMode, PFnEffects),
    /// `ref ! e mut ! f`: both members, each with its own effects.
    Separate {
        ref_member: PFnEffects,
        mut_member: PFnEffects,
    },
}

impl PSubscriptType {
    /// Collect indices of types in ty_names that are referenced in this type.
    pub fn collect_refs(
        &self,
        name: Ustr,
        ty_names: &FxHashMap<Ustr, usize>,
        collected: &mut FxHashSet<usize>,
    ) -> Result<(), InternalCompilationError> {
        for arg in &self.args {
            arg.ty.0.collect_refs(name, ty_names, collected)?;
        }
        self.ret.0.collect_refs(name, ty_names, collected)
    }
}

impl FormatWith<ModuleEnv<'_>> for PSubscriptType {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        write!(f, "subscript(")?;
        for (i, arg) in self.args.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            arg.fmt_with(f, env)?;
        }
        write!(f, ") -> ")?;
        // The members after a function or subscript type would read as its own.
        if matches!(self.ret.0, PType::Function(_) | PType::Subscript(_)) {
            write!(f, "(")?;
            self.ret.0.fmt_with(f, env)?;
            write!(f, ")")?;
        } else {
            self.ret.0.fmt_with(f, env)?;
        }
        let effects = |f: &mut fmt::Formatter, effects: &PFnEffects| {
            if let PFnEffects::Explicit(effects) = effects {
                write!(f, " ! ")?;
                format_effect_binding_value(effects, f)?;
            }
            Ok(())
        };
        match &self.members {
            PSubscriptTypeMembers::Shared(mode, shared) => {
                if mode.ref_member {
                    write!(f, " ref")?;
                }
                if mode.mut_member {
                    write!(f, " mut")?;
                }
                effects(f, shared)
            }
            PSubscriptTypeMembers::Separate {
                ref_member,
                mut_member,
            } => {
                write!(f, " ref")?;
                effects(f, ref_member)?;
                write!(f, " mut")?;
                effects(f, mut_member)
            }
        }
    }
}

/// AST-level type representation before resolution
#[derive(Debug, Clone, PartialEq, Eq, EnumAsInner)]
pub enum PType {
    /// A never type, i.e., a type that cannot have any values
    Never,
    /// A unit type, i.e., `()`
    Unit,
    /// A known, resolved type
    Resolved(IrType),
    /// A type that must be inferred (`_`)
    Infer,
    /// A path to a type
    Path(Path),
    /// A path applied to explicit type arguments
    AppliedPath {
        path: Path,
        args: Vec<TypeSpan<Parsed>>,
        effect_args: Vec<PEffect>,
    },
    /// Tagged union sum type
    Variant(Vec<(UstrSpan, TypeSpan<Parsed>)>),
    /// Position-based product type
    Tuple(Vec<TypeSpan<Parsed>>),
    /// Named product type
    Record(Vec<(UstrSpan, TypeSpan<Parsed>)>),
    /// An array type
    Array(Box<TypeSpan<Parsed>>),
    /// Function type (args -> return)
    Function(B<PFnType>),
    /// Subscript type (args -> return, then members)
    Subscript(B<PSubscriptType>),
}
impl PType {
    /// Whether this type, as written, has a hole: a `_`, or a `&?` on an argument of a function or
    /// subscript type. A hole asks for what is inferred, even where an alias then discards it.
    pub fn has_hole(&self) -> bool {
        use PType::*;
        let arg_has_hole =
            |arg: &PFnArgType| arg.mut_ty == Some(PMutType::Infer) || arg.ty.0.has_hole();
        match self {
            Infer => true,
            Never | Unit | Resolved(_) | Path(_) => false,
            AppliedPath { args, .. } | Tuple(args) => args.iter().any(|(ty, _)| ty.has_hole()),
            Variant(items) | Record(items) => items.iter().any(|(_, (ty, _))| ty.has_hole()),
            Array(inner) => inner.0.has_hole(),
            Function(fn_type) => fn_type.args.iter().any(arg_has_hole) || fn_type.ret.0.has_hole(),
            Subscript(subscript_type) => {
                subscript_type.args.iter().any(arg_has_hole) || subscript_type.ret.0.has_hole()
            }
        }
    }

    /// The span of the first `_` in this type, a type to infer, if there is one.
    pub fn first_hole(&self, span: Location) -> Option<Location> {
        use PType::*;
        match self {
            Infer => Some(span),
            Never | Unit | Resolved(_) | Path(_) => None,
            AppliedPath { args, .. } | Tuple(args) => {
                args.iter().find_map(|(ty, span)| ty.first_hole(*span))
            }
            Variant(items) | Record(items) => items
                .iter()
                .find_map(|(_, (ty, span))| ty.first_hole(*span)),
            Array(inner) => inner.0.first_hole(inner.1),
            Function(fn_type) => fn_type
                .args
                .iter()
                .map(|arg| &arg.ty)
                .chain([&fn_type.ret])
                .find_map(|(ty, span)| ty.first_hole(*span)),
            Subscript(subscript_type) => subscript_type
                .args
                .iter()
                .map(|arg| &arg.ty)
                .chain([&subscript_type.ret])
                .find_map(|(ty, span)| ty.first_hole(*span)),
        }
    }

    pub fn subscript_type(subscript_type: PSubscriptType) -> Self {
        PType::Subscript(b(subscript_type))
    }

    pub fn function_type(fn_type: PFnType) -> Self {
        PType::Function(b(fn_type))
    }

    pub fn path_with_args(path: Path, args: Vec<TypeSpan<Parsed>>) -> Self {
        PType::AppliedPath {
            path,
            args,
            effect_args: vec![],
        }
    }

    pub fn path_with_type_and_effect_args(
        path: Path,
        args: Vec<TypeSpan<Parsed>>,
        effect_args: Vec<PEffect>,
    ) -> Self {
        PType::AppliedPath {
            path,
            args,
            effect_args,
        }
    }

    /// Collect indices of types in ty_names that are referenced in this type.
    pub fn collect_refs(
        &self,
        name: Ustr,
        ty_names: &FxHashMap<Ustr, usize>,
        collected: &mut FxHashSet<usize>,
    ) -> Result<(), InternalCompilationError> {
        use PType::*;
        match self {
            #[allow(clippy::collapsible_match)]
            Path(path) => {
                if path.segments.len() == 1 {
                    let ty_name = path.segments[0].0;
                    if let Some(index) = ty_names.get(&ty_name) {
                        collected.insert(*index);
                    }
                }
            }
            AppliedPath { path, args, .. } => {
                if path.segments.len() == 1 {
                    let ty_name = path.segments[0].0;
                    if let Some(index) = ty_names.get(&ty_name) {
                        collected.insert(*index);
                    }
                }
                args.iter()
                    .try_for_each(|(ty, _)| ty.collect_refs(name, ty_names, collected))?;
            }
            Variant(types) => types
                .iter()
                .try_for_each(|(_, (ty, _))| ty.collect_refs(name, ty_names, collected))?,
            Tuple(elements) => elements
                .iter()
                .try_for_each(|(ty, _)| ty.collect_refs(name, ty_names, collected))?,
            Record(fields) => fields
                .iter()
                .try_for_each(|(_, (ty, _))| ty.collect_refs(name, ty_names, collected))?,
            Array(inner) => inner.0.collect_refs(name, ty_names, collected)?,
            Function(fn_type) => fn_type.collect_refs(name, ty_names, collected)?,
            Subscript(subscript_type) => subscript_type.collect_refs(name, ty_names, collected)?,
            _ => (),
        }
        Ok(())
    }
}

impl FormatWith<ModuleEnv<'_>> for PType {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        use PType::*;
        match self {
            Never => write!(f, "never"),
            Unit => write!(f, "()"),
            Resolved(ty) => ty.fmt_with(f, env),
            Infer => write!(f, "_"),
            Path(path) => write!(f, "{path}"),
            AppliedPath {
                path,
                args,
                effect_args,
            } => {
                write!(f, "{path}<")?;
                for (i, (ty, _)) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    ty.fmt_with(f, env)?;
                }
                if !effect_args.is_empty() {
                    if !args.is_empty() {
                        write!(f, " ")?;
                    }
                    write!(f, "! ")?;
                    write_with_separator(effect_args, ", ", f)?;
                }
                write!(f, ">")
            }
            Variant(types) => {
                for (i, ((name, _), (ty, _))) in types.iter().enumerate() {
                    if i > 0 {
                        write!(f, " | ")?;
                    }
                    if *ty == Unit {
                        write_identifier(f, name.as_str())?;
                    } else {
                        write_identifier(f, name.as_str())?;
                        write!(f, " ")?;
                        ty.fmt_with(f, env)?;
                    }
                }
                Ok(())
            }
            Tuple(elements) => {
                write!(f, "(")?;
                for (i, (ty, _)) in elements.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    ty.fmt_with(f, env)?;
                    if elements.len() == 1 {
                        write!(f, ",")?;
                    }
                }
                write!(f, ")")
            }
            Record(fields) => {
                write!(f, "{{ ")?;
                for (i, ((name, _), (ty, _))) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write_identifier(f, name.as_str())?;
                    write!(f, ": ")?;
                    ty.fmt_with(f, env)?;
                }
                write!(f, " }}")
            }
            Array(inner) => {
                write!(f, "[")?;
                inner.0.fmt_with(f, env)?;
                write!(f, "]")
            }
            Function(fn_type) => fn_type.fmt_with(f, env),
            Subscript(subscript_type) => subscript_type.fmt_with(f, env),
        }
    }
}
