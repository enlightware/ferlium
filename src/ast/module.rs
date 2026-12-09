// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt;

use derive_new::new;
use ustr::Ustr;

use super::{
    Attribute, DMutType, Desugared, ExprArena, ExprId, ExprVisitor, FormatWithIndent,
    GenericParams, MutTypeTypeSpan, PFnArgType, PFnEffects, PTypeConstraint, PTypeSpan, Parsed,
    Phase, TypeConstraintEffectOutput, TypeConstraintInput, TypeConstraintOutput, TypeSpan,
    UseTree, UstrSpan, VisitExpr, expr::ErrorCollector, format_effect_binding_value,
};
use crate::{
    Location,
    compiler::error::LocatedError,
    define_id_type,
    format::{
        FormatWith, write_identifier, write_identifier_list, write_with_separator_and_format_fn,
    },
    hir::value::LiteralValue,
    module::{ModuleEnv, Visibility},
    types::{effects::EffType, mutability::FormatInFnArg, r#type::Type},
};

#[derive(Debug, Clone)]
pub struct ModuleFunctionArg<P: Phase> {
    pub name: UstrSpan,
    pub ty: Option<MutTypeTypeSpan<P>>,
    pub mut_binding: bool,
    /// The type as written, once desugared, if one is.
    pub written: P::WrittenTy,
}

pub type PModuleFunctionArg = ModuleFunctionArg<Parsed>;

pub type DModuleFunctionArg = ModuleFunctionArg<Desugared>;

/// Whether the written requirements of a function, an impl or a subscript are all those that its
/// callers supply.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WhereClauseKind {
    /// No clause, or a clause that ends with `..`: what the body needs besides is inferred.
    Partial,
    /// A written list, or `nothing`: the definer solves every requirement that the list does not
    /// state or imply.
    Complete,
}

#[derive(Debug, Clone, new)]
#[allow(clippy::too_many_arguments)]
pub struct ModuleFunction<P: Phase> {
    pub visibility: Visibility,
    pub name: UstrSpan,
    pub generic_params: GenericParams,
    pub args: Vec<ModuleFunctionArg<P>>,
    /// From the arguments to the return type, if one is written.
    pub args_span: Location,
    pub ret_ty: Option<TypeSpan<P>>,
    /// The result type as written, once desugared, if one is.
    #[new(default)]
    pub ret_written: P::WrittenTy,
    pub where_clause: Vec<P::WhereClause>,
    pub where_kind: WhereClauseKind,
    /// Where the `where` clause is written, if it is.
    pub where_span: Option<Location>,
    pub attributes: Vec<Attribute>,
    pub body: ExprId<P>,
    pub span: Location,
    pub doc: Option<String>,
}

/// An AST module function just after parsing
pub type PModuleFunction = ModuleFunction<Parsed>;

/// An AST module function after desugaring
pub type DModuleFunction = ModuleFunction<Desugared>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SubscriptMemberMode {
    pub ref_member: bool,
    pub mut_member: bool,
}

impl SubscriptMemberMode {
    pub fn ref_() -> Self {
        Self {
            ref_member: true,
            mut_member: false,
        }
    }

    pub fn mut_() -> Self {
        Self {
            ref_member: false,
            mut_member: true,
        }
    }

    pub fn ref_mut() -> Self {
        Self {
            ref_member: true,
            mut_member: true,
        }
    }
}

#[derive(Debug, Clone)]
pub struct SubscriptMember<P: Phase> {
    pub mode: SubscriptMemberMode,
    pub body: ExprId<P>,
    pub span: Location,
}

#[derive(Debug, Clone)]
#[allow(clippy::too_many_arguments)]
pub struct SubscriptDefinition<P: Phase> {
    pub visibility: Visibility,
    pub name: UstrSpan,
    pub projection_receiver: Option<TypeSpan<P>>,
    pub generic_params: GenericParams,
    pub args: Vec<ModuleFunctionArg<P>>,
    /// From the arguments to the return type, if one is written.
    pub args_span: Location,
    pub ret_ty: Option<TypeSpan<P>>,
    /// The result type as written, once desugared, if one is.
    pub ret_written: P::WrittenTy,
    pub where_clause: Vec<P::WhereClause>,
    pub where_kind: WhereClauseKind,
    /// Where the `where` clause is written, if it is.
    pub where_span: Option<Location>,
    pub members: Vec<SubscriptMember<P>>,
    pub span: Location,
    pub doc: Option<String>,
}

pub type PSubscriptDefinition = SubscriptDefinition<Parsed>;
pub type DSubscriptDefinition = SubscriptDefinition<Desugared>;

impl DSubscriptDefinition {
    /// Whether the members take the argument at `index` according to the access: `self` of a
    /// subscript of a type, and a parameter written `&access T`.
    pub fn takes_by_access(&self, index: usize) -> bool {
        (index == 0 && self.projection_receiver.is_some())
            || matches!(self.args[index].ty, Some((Some(DMutType::Access), _, _)))
    }

    /// Whether the members take an argument differently: each member then has its own
    /// function, of its own passing.
    pub fn members_take_args_differently(&self) -> bool {
        (0..self.args.len()).any(|index| self.takes_by_access(index))
    }
}

#[derive(Debug, Clone)]
pub struct TraitMethodArg {
    pub name: UstrSpan,
    pub ty: PFnArgType,
}

impl FormatWith<ModuleEnv<'_>> for TraitMethodArg {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, env: &ModuleEnv<'_>) -> fmt::Result {
        write_identifier(f, self.name.0.as_str())?;
        write!(f, ": {}", self.ty.format_with(env))
    }
}

#[derive(Debug, Clone)]
pub struct TraitMethod {
    pub name: UstrSpan,
    pub args: Vec<TraitMethodArg>,
    pub args_span: Location,
    pub ret_ty: Option<PTypeSpan>,
    pub effects: PFnEffects,
    pub body: Option<ExprId<Parsed>>,
    pub span: Location,
    pub doc: Option<String>,
}

#[derive(Debug, Clone)]
pub struct TraitAssociatedConstDecl<P: Phase> {
    pub name: UstrSpan,
    pub ty: TypeSpan<P>,
    pub span: Location,
    pub doc: Option<String>,
}

#[derive(Debug, Clone)]
pub enum TraitDefinitionItem {
    AssociatedConst(TraitAssociatedConstDecl<Parsed>),
    Method(TraitMethod),
}

#[derive(Debug, Clone)]
pub struct TraitDefinition {
    pub attributes: Vec<Attribute>,
    pub visibility: Visibility,
    pub name: UstrSpan,
    pub input_type_names: Vec<UstrSpan>,
    pub output_type_names: Vec<UstrSpan>,
    pub output_effect_names: Vec<UstrSpan>,
    pub parent_constraints: Vec<PTypeConstraint>,
    pub where_clause: Vec<PTypeConstraint>,
    pub associated_consts: Vec<TraitAssociatedConstDecl<Parsed>>,
    pub methods: Vec<TraitMethod>,
    pub span: Location,
    pub doc: Option<String>,
}

impl TraitDefinition {
    pub(crate) fn iter_input_type_names(&self) -> impl Iterator<Item = Ustr> {
        self.input_type_names.iter().map(|(s, _)| *s)
    }
    pub(crate) fn iter_output_type_names(&self) -> impl Iterator<Item = Ustr> {
        self.output_type_names.iter().map(|(s, _)| *s)
    }

    pub(crate) fn iter_output_effect_names(&self) -> impl Iterator<Item = Ustr> {
        self.output_effect_names.iter().map(|(s, _)| *s)
    }
}

pub type PTraitDefinition = TraitDefinition;

/// A trait implementation
#[derive(Debug, Clone)]
pub struct TraitImplFor<P: Phase> {
    pub input_types: Vec<TypeConstraintInput<P>>,
    pub output_types: Vec<TypeConstraintOutput<P>>,
    pub output_effects: Vec<TypeConstraintEffectOutput>,
    pub output_effs: Vec<EffType>,
    pub span: Location,
}

impl<P: Phase> FormatWith<ModuleEnv<'_>> for TraitImplFor<P> {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, env: &ModuleEnv<'_>) -> fmt::Result {
        if self.output_types.is_empty()
            && self.output_effects.is_empty()
            && self.input_types.len() == 1
            && self.input_types[0].name.is_none()
        {
            return self.input_types[0].ty.0.fmt_with(f, env);
        }

        if self.output_types.is_empty()
            && self.output_effects.is_empty()
            && self.input_types.iter().all(|input| input.name.is_none())
        {
            write!(f, "<")?;
            write_with_separator_and_format_fn(
                &self.input_types,
                ", ",
                |input_ty, f| input_ty.ty.0.fmt_with(f, env),
                f,
            )?;
            return write!(f, ">");
        }

        write!(f, "<")?;
        for (index, input) in self.input_types.iter().enumerate() {
            if index > 0 {
                write!(f, ", ")?;
            }
            input.fmt_with(f, env)?;
        }
        if !self.output_types.is_empty() || !self.output_effects.is_empty() {
            write!(f, " |-> ")?;
            if !self.output_types.is_empty() {
                write_with_separator_and_format_fn(
                    &self.output_types,
                    ", ",
                    |output_ty, f| output_ty.ty.0.fmt_with(f, env),
                    f,
                )?;
            }
            if !self.output_effects.is_empty() {
                if !self.output_types.is_empty() {
                    write!(f, " ")?;
                }
                write!(f, "! ")?;
                write_with_separator_and_format_fn(
                    &self.output_effects,
                    ", ",
                    |output_eff, f| {
                        write_identifier(f, output_eff.name.0.as_str())?;
                        write!(f, " = ")?;
                        format_effect_binding_value(&output_eff.effects, f)
                    },
                    f,
                )?;
            }
        }
        write!(f, ">")
    }
}

impl TraitImplFor<Desugared> {
    pub fn input_tys(&self) -> Vec<<Desugared as Phase>::Type> {
        self.input_types.iter().map(|input| input.ty.0).collect()
    }
    pub fn output_tys(&self) -> Vec<<Desugared as Phase>::Type> {
        self.output_types.iter().map(|output| output.ty.0).collect()
    }
    pub fn output_effs(&self) -> Vec<EffType> {
        self.output_effs.clone()
    }
}

/// An AST trait implementation header just after parsing
pub type PTraitImplFor = TraitImplFor<Parsed>;

/// An AST trait implementation header after desugaring
pub type DTraitImplFor = TraitImplFor<Desugared>;

/// Index of a function in an AST-local function list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, new)]
pub struct FunctionAstIndex(usize);

impl FunctionAstIndex {
    pub fn as_index(self) -> usize {
        self.0
    }
}

define_id_type!(
    /// Index of an impl in an AST-local impl list.
    #[derive(PartialOrd, Ord)]
    ImplAstIndex
);

/// Index of a subscript in an AST-local subscript list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, new)]
pub struct SubscriptAstIndex(usize);

impl SubscriptAstIndex {
    pub fn as_index(self) -> usize {
        self.0
    }
}

/// Index of a member in an AST-local subscript member list.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, new)]
pub struct SubscriptMemberAstIndex(usize);

impl SubscriptMemberAstIndex {
    pub fn as_index(self) -> usize {
        self.0
    }
}

/// Index of a module implementation body participating in module-level SCCs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ModuleImplementationAstIndex {
    Function(FunctionAstIndex),
    SubscriptMember {
        subscript: SubscriptAstIndex,
        member: SubscriptMemberAstIndex,
    },
}

/// A strongly connected component of AST-local functions.
#[derive(Debug, Clone)]
pub struct FunctionScc {
    pub functions: Vec<FunctionAstIndex>,
    pub recursive: bool,
}

/// A strongly connected component of AST-local module implementation bodies.
#[derive(Debug, Clone)]
pub struct ModuleImplementationScc {
    pub implementations: Vec<ModuleImplementationAstIndex>,
    pub recursive: bool,
}

#[derive(Debug, Clone)]
pub struct TraitAssociatedConstImpl {
    pub name: UstrSpan,
    pub value: LiteralValue,
    pub ty: Type,
    pub span: Location,
}

#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)]
pub enum TraitImplItem {
    AssociatedConst(TraitAssociatedConstImpl),
    Function(PModuleFunction),
}

/// A trait implementation
#[derive(Debug, Clone)]
pub struct TraitImpl<P: Phase> {
    pub generic_params: GenericParams,
    /// The type generics that the header names without declaring them, as it has no generic
    /// parameters.
    pub implicit_type_params: P::ImplicitTypeParams,
    pub trait_name: UstrSpan,
    /// Explicit trait inputs and outputs for the implementation header, if any.
    /// When `None`, they are fully inferred from the function signatures.
    pub for_trait: Option<TraitImplFor<P>>,
    pub where_clause: Vec<P::WhereClause>,
    pub where_kind: WhereClauseKind,
    /// The span of the `where` clause, if one is written.
    pub where_span: Option<Location>,
    pub associated_consts: Vec<TraitAssociatedConstImpl>,
    pub functions: Vec<ModuleFunction<P>>,
    pub function_sccs: P::FunctionSccs,
    /// The `impl` keyword.
    pub keyword_span: Location,
    /// From `impl` to the end of the header, its `where` clause included.
    pub header_span: Location,
    pub span: Location,
}

/// An AST trait implementation just after parsing
pub type PTraitImpl = TraitImpl<Parsed>;

/// An AST trait implementation after desugaring
pub type DTraitImpl = TraitImpl<Desugared>;

// A module is a collection of functions and types, and is the top-level structure of the AST
#[derive(Debug, Clone)]
pub struct Module<P: Phase> {
    pub traits: Vec<P::TraitInModule>,
    pub functions: Vec<ModuleFunction<P>>,
    pub subscripts: Vec<SubscriptDefinition<P>>,
    pub impls: Vec<TraitImpl<P>>,
    pub type_aliases: Vec<P::TypeAliasInModule>,
    pub type_defs: Vec<P::TypeDefInModule>,
    pub uses: Vec<UseTree>,
}
impl<P: Phase> Module<P> {
    pub fn single_trait(trait_def: P::TraitInModule) -> Self {
        Self {
            traits: vec![trait_def],
            ..Self::default()
        }
    }
    pub fn single_function(function: ModuleFunction<P>) -> Self {
        Self {
            functions: vec![function],
            ..Self::default()
        }
    }
    pub fn single_subscript(subscript: SubscriptDefinition<P>) -> Self {
        Self {
            subscripts: vec![subscript],
            ..Self::default()
        }
    }
    pub fn single_impl(imp: TraitImpl<P>) -> Self {
        Self {
            impls: vec![imp],
            ..Self::default()
        }
    }
    pub fn single_type_alias(alias: P::TypeAliasInModule) -> Self {
        Self {
            type_aliases: vec![alias],
            ..Self::default()
        }
    }
    pub fn single_type_def(def: P::TypeDefInModule) -> Self {
        Self {
            type_defs: vec![def],
            ..Self::default()
        }
    }

    pub fn uses_tree(uses: UseTree) -> Self {
        Self {
            uses: vec![uses],
            ..Self::default()
        }
    }

    pub fn extend(&mut self, other: Self) {
        self.traits.extend(other.traits);
        self.functions.extend(other.functions);
        self.subscripts.extend(other.subscripts);
        self.impls.extend(other.impls);
        self.type_aliases.extend(other.type_aliases);
        self.type_defs.extend(other.type_defs);
        self.uses.extend(other.uses);
    }

    pub fn merge(mut self, other: Self) -> Self {
        self.extend(other);
        self
    }

    pub fn errors(&self, arena: &ExprArena<P>) -> Vec<LocatedError> {
        self.visit_with(ErrorCollector::default(), arena).0
    }

    pub fn is_empty(&self) -> bool {
        self.traits.is_empty()
            && self.functions.is_empty()
            && self.subscripts.is_empty()
            && self.impls.is_empty()
            && self.type_aliases.is_empty()
            && self.type_defs.is_empty()
            && self.uses.is_empty()
    }
}
impl Module<Parsed> {
    /// Returns all the names defined in this module, including traits, functions, type aliases, and type definitions.
    pub fn own_symbols(&self) -> impl Iterator<Item = UstrSpan> + '_ {
        self.traits
            .iter()
            .map(|trait_def| trait_def.name)
            .chain(self.functions.iter().map(|f| f.name))
            .chain(
                self.subscripts
                    .iter()
                    .filter(|s| s.projection_receiver.is_none())
                    .map(|s| s.name),
            )
            .chain(self.type_aliases.iter().map(|alias| alias.name))
            .chain(self.type_defs.iter().map(|def| def.name))
    }
}

impl<P: Phase> Default for Module<P> {
    fn default() -> Self {
        Self {
            traits: Vec::new(),
            functions: Vec::new(),
            subscripts: Vec::new(),
            impls: Vec::new(),
            type_aliases: Vec::new(),
            type_defs: Vec::new(),
            uses: Vec::new(),
        }
    }
}

impl VisitExpr<Parsed> for TraitDefinition {
    fn visit<V: ExprVisitor<Parsed>>(&self, visitor: &mut V, arena: &ExprArena<Parsed>) {
        for method in &self.methods {
            if let Some(body) = method.body {
                arena[body].visit(visitor, arena);
            }
        }
    }
}

impl<P: Phase> VisitExpr<P> for Module<P> {
    fn visit<V: ExprVisitor<P>>(&self, visitor: &mut V, arena: &ExprArena<P>) {
        for trait_def in &self.traits {
            trait_def.visit(visitor, arena);
        }
        for ModuleFunction { body, .. } in self.functions.iter() {
            arena[*body].visit(visitor, arena);
        }
        for subscript in self.subscripts.iter() {
            for member in &subscript.members {
                arena[member.body].visit(visitor, arena);
            }
        }
        for imp in self.impls.iter() {
            for ModuleFunction { body, .. } in imp.functions.iter() {
                arena[*body].visit(visitor, arena);
            }
        }
    }
}

/// A wrapper for displaying a module with its expression arena
#[derive(new)]
pub struct ModuleDisplay<'a, P: Phase> {
    pub module: &'a Module<P>,
    pub arena: &'a ExprArena<P>,
}

fn fmt_trait_method(
    f: &mut fmt::Formatter<'_>,
    env: &ModuleEnv<'_>,
    method: &TraitMethod,
    arena: &ExprArena<Parsed>,
    doc_prefix: &str,
) -> fmt::Result {
    if let Some(doc) = &method.doc {
        for line in doc.split("\n") {
            writeln!(f, "{doc_prefix}/// {line}")?;
        }
    }
    write!(f, "{doc_prefix}fn ")?;
    write_identifier(f, method.name.0.as_str())?;
    write!(f, "(")?;
    write_with_separator_and_format_fn(&method.args, ", ", |arg, f| arg.fmt_with(f, env), f)?;
    write!(f, ")")?;
    if let Some((ret_ty, _)) = &method.ret_ty {
        write!(f, " → {}", ret_ty.format_with(env))?;
    }
    if let PFnEffects::Explicit(effects) = &method.effects {
        write!(f, " ! ")?;
        format_effect_binding_value(effects, f)?;
    }
    if let Some(body) = method.body {
        writeln!(f)?;
        arena[body].format_ind(f, env, arena, 2)
    } else {
        writeln!(f, ";")
    }
}

/// Writes the requirement clause of a function, an impl or a subscript, if it has one.
fn fmt_requirement_clause<C: for<'a> FormatWith<ModuleEnv<'a>>>(
    f: &mut fmt::Formatter<'_>,
    env: &ModuleEnv<'_>,
    where_clause: &[C],
    kind: WhereClauseKind,
) -> fmt::Result {
    match (where_clause.is_empty(), kind) {
        (true, WhereClauseKind::Partial) => Ok(()),
        (true, WhereClauseKind::Complete) => write!(f, " where nothing"),
        (false, kind) => {
            write!(f, " where ")?;
            write_with_separator_and_format_fn(
                where_clause,
                ", ",
                |constraint, f| constraint.fmt_with(f, env),
                f,
            )?;
            if kind == WhereClauseKind::Partial {
                write!(f, ", ..")?;
            }
            Ok(())
        }
    }
}

fn fmt_module_function<P: Phase>(
    f: &mut fmt::Formatter<'_>,
    env: &ModuleEnv<'_>,
    arena: &ExprArena<P>,
    function: &ModuleFunction<P>,
    doc_prefix: &str,
    body_indent: usize,
) -> fmt::Result {
    let ModuleFunction {
        name,
        generic_params,
        args,
        ret_ty,
        where_clause,
        where_kind,
        body,
        doc,
        ..
    } = function;

    if let Some(doc) = doc {
        for line in doc.split("\n") {
            writeln!(f, "{doc_prefix}/// {line}")?;
        }
    }
    write!(f, "    fn ")?;
    write_identifier(f, name.0.as_str())?;
    generic_params.format_source(f)?;
    write!(f, "(")?;
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        if let Some((mut_ty, ty, _)) = &arg.ty {
            write_identifier(f, arg.name.0.as_str())?;
            write!(f, ": ")?;
            if let Some(mut_ty) = mut_ty {
                mut_ty.format_in_fn_arg(f)?;
            }
            write!(f, "{}", ty.format_with(env))?;
        } else {
            write_identifier(f, arg.name.0.as_str())?;
        }
    }
    write!(f, ")")?;
    if let Some((ret_ty, _)) = ret_ty {
        write!(f, " → {}", ret_ty.format_with(env))?;
    }
    fmt_requirement_clause(f, env, where_clause, *where_kind)?;
    writeln!(f)?;
    arena[*body].format_ind(f, env, arena, body_indent)
}

fn fmt_subscript_definition<P: Phase>(
    f: &mut fmt::Formatter<'_>,
    env: &ModuleEnv<'_>,
    arena: &ExprArena<P>,
    subscript: &SubscriptDefinition<P>,
    doc_prefix: &str,
    body_indent: usize,
) -> fmt::Result {
    let SubscriptDefinition {
        name,
        projection_receiver,
        generic_params,
        args,
        ret_ty,
        where_clause,
        where_kind,
        members,
        doc,
        ..
    } = subscript;

    if let Some(doc) = doc {
        for line in doc.split("\n") {
            writeln!(f, "{doc_prefix}/// {line}")?;
        }
    }
    write!(f, "    subscript ")?;
    if let Some((receiver_ty, _)) = projection_receiver {
        write!(f, "{}.", receiver_ty.format_with(env))?;
    }
    write_identifier(f, name.0.as_str())?;
    if projection_receiver.is_none() {
        generic_params.format_source(f)?;
    }
    write!(f, "(")?;
    for (i, arg) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write_identifier(f, arg.name.0.as_str())?;
        if let Some((mut_ty, ty, _)) = &arg.ty {
            write!(f, ": ")?;
            if let Some(mut_ty) = mut_ty {
                mut_ty.format_in_fn_arg(f)?;
            }
            write!(f, "{}", ty.format_with(env))?;
        }
    }
    write!(f, ")")?;
    if let Some((ret_ty, _)) = ret_ty {
        write!(f, " -> {}", ret_ty.format_with(env))?;
    }
    fmt_requirement_clause(f, env, where_clause, *where_kind)?;
    writeln!(f, " {{")?;
    for member in members {
        let member_name = match (member.mode.ref_member, member.mode.mut_member) {
            (true, true) => "ref mut",
            (true, false) => "ref",
            (false, true) => "mut",
            (false, false) => "<invalid>",
        };
        writeln!(f, "{doc_prefix}    {member_name}")?;
        arena[member.body].format_ind(f, env, arena, body_indent + 1)?;
    }
    writeln!(f, "{doc_prefix}  }}")
}

impl<'a> FormatWith<ModuleEnv<'_>> for ModuleDisplay<'a, Parsed> {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv) -> fmt::Result {
        let module = self.module;
        let arena = self.arena;
        if !module.type_aliases.is_empty() {
            writeln!(f, "Types:")?;
            for alias in module.type_aliases.iter() {
                writeln!(f, "  {}", alias.format_with(env))?;
            }
        }
        if !module.traits.is_empty() {
            writeln!(f, "Traits:")?;
            for trait_def in module.traits.iter() {
                if let Some(doc) = &trait_def.doc {
                    for line in doc.split("\n") {
                        writeln!(f, "  /// {line}")?;
                    }
                }
                write!(f, "  trait ")?;
                write_identifier(f, trait_def.name.0.as_str())?;
                write!(f, "<")?;
                write_identifier_list(
                    trait_def
                        .input_type_names
                        .iter()
                        .map(|(name, _)| name.as_str()),
                    ", ",
                    f,
                )?;
                if !trait_def.output_type_names.is_empty()
                    || !trait_def.output_effect_names.is_empty()
                {
                    write!(f, " |-> ")?;
                    if !trait_def.output_type_names.is_empty() {
                        write_identifier_list(
                            trait_def
                                .output_type_names
                                .iter()
                                .map(|(name, _)| name.as_str()),
                            ", ",
                            f,
                        )?;
                    }
                    if !trait_def.output_effect_names.is_empty() {
                        if !trait_def.output_type_names.is_empty() {
                            write!(f, " ")?;
                        }
                        write!(f, "! ")?;
                        write_identifier_list(
                            trait_def
                                .output_effect_names
                                .iter()
                                .map(|(name, _)| name.as_str()),
                            ", ",
                            f,
                        )?;
                    }
                }
                write!(f, ">")?;
                if !trait_def.parent_constraints.is_empty() {
                    write!(f, ": ")?;
                    write_with_separator_and_format_fn(
                        &trait_def.parent_constraints,
                        ", ",
                        |constraint, f| constraint.fmt_trait_headed(f, env),
                        f,
                    )?;
                }
                if !trait_def.where_clause.is_empty() {
                    write!(f, " where ")?;
                    write_with_separator_and_format_fn(
                        &trait_def.where_clause,
                        ", ",
                        |constraint, f| constraint.fmt_with(f, env),
                        f,
                    )?;
                }
                writeln!(f, " {{")?;
                for method in &trait_def.methods {
                    fmt_trait_method(f, env, method, arena, "    ")?;
                }
                writeln!(f, "  }}")?;
            }
        }
        if !module.impls.is_empty() {
            writeln!(f, "Trait implementations:")?;
            for TraitImpl {
                generic_params,
                trait_name,
                for_trait,
                where_clause,
                where_kind,
                functions,
                ..
            } in module.impls.iter()
            {
                write!(f, "  impl")?;
                generic_params.format_source(f)?;
                write!(f, " ")?;
                write_identifier(f, trait_name.0.as_str())?;
                if let Some(for_trait) = for_trait {
                    write!(f, " for {}", for_trait.format_with(env))?;
                } else {
                    write!(f, " ")?;
                }
                if !where_clause.is_empty() || *where_kind == WhereClauseKind::Complete {
                    fmt_requirement_clause(f, env, where_clause, *where_kind)?;
                    write!(f, " ")?;
                }
                writeln!(f, "{{")?;
                for function in functions.iter() {
                    fmt_module_function(f, env, arena, function, "    ", 3)?;
                }
                writeln!(f, "  }}")?;
            }
        }
        if !module.functions.is_empty() {
            writeln!(f, "Functions:")?;
            for function in module.functions.iter() {
                fmt_module_function(f, env, arena, function, "  ", 2)?;
            }
        }
        if !module.subscripts.is_empty() {
            writeln!(f, "Subscripts:")?;
            for subscript in module.subscripts.iter() {
                fmt_subscript_definition(f, env, arena, subscript, "  ", 2)?;
            }
        }
        Ok(())
    }
}

/// An AST module just after parsing
pub type PModule = Module<Parsed>;

/// An AST module after desugaring
pub type DModule = Module<Desugared>;
