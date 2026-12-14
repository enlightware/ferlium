// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Debug, Display};

use derive_new::new;
use la_arena::{Arena, Idx};
use ustr::Ustr;

use super::{
    expr::{Expr, ForLoopData, MapLiteralEntry, PatternConstraintData},
    module::TraitDefinition,
    patterns::{LetBindingPattern, LetPatternKind, TypeConstraint, TypeDef},
    types::{DMutType, PMutType, PType, TypeAlias},
};
use crate::{
    Location,
    ast::FunctionScc,
    containers::B,
    format::{FormatWith, write_identifier_list},
    module::{ModuleEnv, WrittenType},
    types::{
        mutability::FormatInFnArg, never::Never, r#type::Type as IrType,
        type_scheme::PubTypeConstraint,
    },
};

/// An index into an expression arena
pub type ExprId<P> = Idx<Expr<P>>;

/// An arena of expressions
pub type ExprArena<P> = Arena<Expr<P>>;

/// A spanned Ustr
pub type UstrSpan = (Ustr, Location);

/// A spanned path
#[derive(Debug, Clone, PartialEq, Eq, new)]

pub struct Path {
    pub segments: Vec<UstrSpan>,
}

impl Path {
    pub fn single(name: Ustr, span: Location) -> Self {
        Self {
            segments: vec![(name, span)],
        }
    }
    pub fn single_str(name: &str, span: Location) -> Self {
        Self {
            segments: vec![(Ustr::from(name), span)],
        }
    }
    pub fn single_tuple(name: UstrSpan) -> Self {
        Self {
            segments: vec![name],
        }
    }
    pub fn is_empty(&self) -> bool {
        self.segments.is_empty()
    }

    pub fn span(&self) -> Option<Location> {
        if let (Some(&(_, start)), Some(&(_, end))) = (self.segments.first(), self.segments.last())
        {
            Location::fuse([start, end])
        } else {
            None
        }
    }
}

impl Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_identifier_list(self.segments.iter().map(|(s, _)| s.as_str()), "::", f)
    }
}

/// A use definition tree
#[derive(Debug, Clone)]
pub enum UseTree {
    /// Use all symbols from a path, location of `*` character
    Glob(Option<Path>, Location),
    /// Use a group of use directives from a path
    Group(Option<Path>, Vec<UseTree>),
    /// Use one symbol from a path
    Name(Path),
}

/// A phase of the AST, parameterizing over the types of various components that may differ between phases.
pub trait Phase: Sized {
    type FormattedString: Debug + Clone + Display;
    type ForLoop: Debug + Clone + FormatWithIndent<Self> + VisitExpr<Self>;
    type SetLiteralElement: Debug + Clone + FormatWithIndent<Self> + VisitExpr<Self>;
    type MapLiteralEntry: Debug + Clone + FormatWithIndent<Self> + VisitExpr<Self>;
    type LetPatternContent: Debug + Clone + Display;
    type PatternConstraint: Debug + Clone + Display + FormatWithIndent<Self> + VisitExpr<Self>;
    type Type: Debug + Clone + for<'a> FormatWith<ModuleEnv<'a>>;
    type MutType: Debug + Clone + FormatInFnArg;
    /// Of a `let` type ascription: once parsed, whether it has a hole; once desugared, the type as
    /// written.
    type LetTyAscriptionWritten: Debug + Clone;
    /// Of the type of an argument or the result of a signature: once desugared, the type as
    /// written, if one is.
    type WrittenTy: Debug + Clone + Default;
    type WhereClause: Debug + Clone + for<'a> FormatWith<ModuleEnv<'a>>;
    type TraitInModule: Debug + Clone + VisitExpr<Self>;
    type FunctionSccs: Debug + Clone;
    /// Of an impl: once desugared, the type generics that a header without generic parameters
    /// names, in the order of their numbers.
    type ImplicitTypeParams: Debug + Clone;
    type TypeAliasInModule: Debug + Clone + for<'a> FormatWith<ModuleEnv<'a>>;
    type TypeDefInModule: Debug + Clone;
}

/// The token span stays precise when parentheses widen the enclosing expression.
#[derive(Debug, Clone)]
pub struct FormattedStringData {
    pub text: String,
    pub span: Location,
}

impl Display for FormattedStringData {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

/// The AST after parsing
#[derive(Default, Clone, Debug)]
pub struct Parsed;

/// The AST after type name resolution and desugaring
#[derive(Default, Clone, Debug)]
pub struct Desugared;

/// The state of the AST just after parsing, before any transformations
impl Phase for Parsed {
    type FormattedString = FormattedStringData;
    type ForLoop = B<ForLoopData>;
    type SetLiteralElement = ExprId<Parsed>;
    type MapLiteralEntry = MapLiteralEntry;
    type LetPatternContent = LetPatternKind;
    type PatternConstraint = Never;
    type Type = PType;
    type MutType = PMutType;
    type LetTyAscriptionWritten = bool;
    type WrittenTy = ();
    type WhereClause = TypeConstraint<Self>;
    type TraitInModule = TraitDefinition;
    type FunctionSccs = ();
    type ImplicitTypeParams = ();
    type TypeAliasInModule = TypeAlias;
    type TypeDefInModule = TypeDef<Self>;
}

/// The state of the AST after type name resolution and desugaring, ready for type inference
impl Phase for Desugared {
    type FormattedString = Never;
    type ForLoop = Never;
    type SetLiteralElement = Never;
    type MapLiteralEntry = Never;
    type LetPatternContent = LetBindingPattern;
    type PatternConstraint = B<PatternConstraintData>;
    type Type = IrType;
    type MutType = DMutType;
    type LetTyAscriptionWritten = WrittenType;
    type WrittenTy = Option<WrittenType>;
    type WhereClause = PubTypeConstraint;
    type TraitInModule = Never;
    type FunctionSccs = Vec<FunctionScc>;
    type ImplicitTypeParams = Vec<Ustr>;
    type TypeAliasInModule = Never;
    type TypeDefInModule = Never;
}

pub trait FormatWithIndent<P: Phase = Parsed> {
    fn format_ind(
        &self,
        f: &mut fmt::Formatter,
        env: &ModuleEnv,
        arena: &ExprArena<P>,
        indent: usize,
    ) -> fmt::Result;
}

impl<P: Phase> FormatWithIndent<P> for Never {
    fn format_ind(
        &self,
        f: &mut fmt::Formatter,
        _env: &ModuleEnv,
        _arena: &ExprArena<P>,
        indent: usize,
    ) -> fmt::Result {
        let indent_str = "  ".repeat(indent);
        write!(f, "{indent_str}{self}")
    }
}

impl<P: Phase, T: FormatWithIndent<P> + ?Sized> FormatWithIndent<P> for Box<T> {
    fn format_ind(
        &self,
        f: &mut fmt::Formatter,
        env: &ModuleEnv,
        arena: &ExprArena<P>,
        indent: usize,
    ) -> fmt::Result {
        (**self).format_ind(f, env, arena, indent)
    }
}

impl<P: Phase> FormatWithIndent<P> for ExprId<P> {
    fn format_ind(
        &self,
        f: &mut fmt::Formatter,
        env: &ModuleEnv,
        arena: &ExprArena<P>,
        indent: usize,
    ) -> fmt::Result {
        arena[*self].format_ind(f, env, arena, indent)
    }
}

/// A visitor pattern for expressions
pub trait ExprVisitor<P: Phase> {
    fn visit_start(&mut self, _expr: &Expr<P>) {}
    fn visit_end(&mut self, _expr: &Expr<P>) {}

    fn visit_exprs<'e>(&mut self, exprs: impl Iterator<Item = ExprId<P>>, arena: &ExprArena<P>)
    where
        Self: Sized,
        P: 'e,
    {
        for expr in exprs {
            arena[expr].visit(self, arena);
        }
    }
}

/// Trait for visiting expressions
pub trait VisitExpr<P: Phase> {
    fn visit<V: ExprVisitor<P>>(&self, visitor: &mut V, arena: &ExprArena<P>);

    fn visit_with<V: ExprVisitor<P>>(&self, mut visitor: V, arena: &ExprArena<P>) -> V {
        self.visit(&mut visitor, arena);
        visitor
    }
}

impl<P: Phase> VisitExpr<P> for Never {
    fn visit<V: ExprVisitor<P>>(&self, _visitor: &mut V, _arena: &ExprArena<P>) {}
}

impl<P: Phase, T: VisitExpr<P> + ?Sized> VisitExpr<P> for Box<T> {
    fn visit<V: ExprVisitor<P>>(&self, visitor: &mut V, arena: &ExprArena<P>) {
        (**self).visit(visitor, arena)
    }
}

impl<P: Phase> VisitExpr<P> for ExprId<P> {
    fn visit<V: ExprVisitor<P>>(&self, visitor: &mut V, arena: &ExprArena<P>) {
        arena[*self].visit(visitor, arena);
    }
}
