// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use crate::{
    ast::{
        self, ExprKind, LetPatternKind, PExprArena, PModule, PType, PatternKind, PatternVar,
        UstrSpan,
    },
    compiler::diagnostics::{CompilationWarning, NameKind},
    types::{r#type::Type, type_inference::unify::UnifiedTypeInference},
};

pub(crate) fn check_name(
    (name, location): UstrSpan,
    kind: NameKind,
    warnings: &mut Vec<CompilationWarning>,
) {
    // Only cased initials carry this distinction. Leave underscores and uncased scripts alone.
    let wrong_case = match kind {
        NameKind::ImplicitVariant { .. } | NameKind::Variant => {
            name.starts_with(char::is_lowercase)
        }
        NameKind::Binding | NameKind::Field | NameKind::Function | NameKind::Subscript => {
            name.starts_with(char::is_uppercase)
        }
    };
    if wrong_case && !location.is_synthesized() {
        warnings.push(CompilationWarning::Capitalization {
            location,
            name,
            kind,
        });
    }
}

/// An unqualified pattern can match either a named enum or a structural variant.
/// Wait for inference to determine the scrutinee type before checking its tag.
#[derive(Default, Debug)]
pub(crate) struct PatternNames(Vec<(Type, UstrSpan)>);

impl PatternNames {
    pub(crate) fn record(&mut self, ty: Type, tag: UstrSpan) {
        if tag.0.starts_with(char::is_lowercase) {
            self.0.push((ty, tag));
        }
    }

    pub(crate) fn check(
        self,
        inference: &mut UnifiedTypeInference,
        warnings: &mut Vec<CompilationWarning>,
    ) {
        for (ty, tag) in self.0 {
            if let Ok(ty) = inference.substitute_in_type(ty)
                && !ty.data().is_named()
            {
                check_name(tag, NameKind::Variant, warnings);
            }
        }
    }
}

struct Names<'a>(&'a mut Vec<CompilationWarning>);

impl Names<'_> {
    fn check(&mut self, name: UstrSpan, kind: NameKind) {
        check_name(name, kind, self.0);
    }

    fn pattern(&mut self, pattern: &ast::PLetPattern) {
        match &pattern.kind {
            LetPatternKind::Binding { name, .. } => self.check(*name, NameKind::Binding),
            LetPatternKind::Ignore => {}
            LetPatternKind::Tuple { elements, .. } => {
                for element in elements {
                    self.pattern(element);
                }
            }
            LetPatternKind::Record { fields, .. } => {
                for field in fields {
                    self.pattern(&field.pattern);
                }
            }
        }
    }

    fn ty(&mut self, ty: &PType) {
        match ty {
            PType::Variant(tags) => {
                for (tag, (payload, _)) in tags {
                    self.check(*tag, NameKind::Variant);
                    self.ty(payload);
                }
            }
            PType::Record(fields) => {
                for (field, (ty, _)) in fields {
                    self.check(*field, NameKind::Field);
                    self.ty(ty);
                }
            }
            PType::Tuple(items) | PType::AppliedPath { args: items, .. } => {
                for (ty, _) in items {
                    self.ty(ty);
                }
            }
            PType::Array(item) => self.ty(&item.0),
            PType::Function(f) => self.function_type(&f.args, &f.ret),
            PType::Subscript(s) => self.function_type(&s.args, &s.ret),
            PType::Path(_) | PType::Resolved(_) | PType::Never | PType::Unit | PType::Infer => {}
        }
    }

    fn function_type(&mut self, args: &[ast::PFnArgType], ret: &ast::PTypeSpan) {
        for arg in args {
            self.ty(&arg.ty.0);
        }
        self.ty(&ret.0);
    }

    fn constraints(&mut self, constraints: &[ast::PTypeConstraint]) {
        for constraint in constraints {
            for input in &constraint.input_types {
                self.ty(&input.ty.0);
            }
            for output in &constraint.output_types {
                self.ty(&output.ty.0);
            }
        }
    }

    fn signature(&mut self, args: &[ast::PModuleFunctionArg], ret: &Option<ast::PTypeSpan>) {
        for arg in args {
            self.check(arg.name, NameKind::Binding);
            if let Some((_, ty, _)) = &arg.ty {
                self.ty(ty);
            }
        }
        if let Some((ty, _)) = ret {
            self.ty(ty);
        }
    }
}

/// Inspect the parsed source before desugaring introduces temporary bindings.
pub(in crate::compiler) fn check_names(
    module: &PModule,
    arena: &PExprArena,
    warnings: &mut Vec<CompilationWarning>,
) {
    let mut names = Names(warnings);
    for alias in &module.type_aliases {
        names.ty(&alias.ty.0);
    }
    for def in &module.type_defs {
        names.ty(&def.shape);
        names.constraints(&def.where_clause);
    }
    for imp in &module.impls {
        if let Some(header) = &imp.for_trait {
            for input in &header.input_types {
                names.ty(&input.ty.0);
            }
            for output in &header.output_types {
                names.ty(&output.ty.0);
            }
        }
        names.constraints(&imp.where_clause);
        // The trait owns the method name. Implementations choose their parameter names.
        for function in &imp.functions {
            names.constraints(&function.where_clause);
            names.signature(&function.args, &function.ret_ty);
        }
    }
    for function in &module.functions {
        names.check(function.name, NameKind::Function);
        names.constraints(&function.where_clause);
        names.signature(&function.args, &function.ret_ty);
    }
    for subscript in &module.subscripts {
        if let Some((ty, _)) = &subscript.projection_receiver {
            names.ty(ty);
        }
        names.constraints(&subscript.where_clause);
        names.check(subscript.name, NameKind::Subscript);
        names.signature(&subscript.args, &subscript.ret_ty);
    }
    for tr in &module.traits {
        names.constraints(&tr.parent_constraints);
        names.constraints(&tr.where_clause);
        for constant in &tr.associated_consts {
            names.ty(&constant.ty.0);
        }
        for method in &tr.methods {
            names.check(method.name, NameKind::Function);
            for arg in &method.args {
                names.check(arg.name, NameKind::Binding);
                names.ty(&arg.ty.ty.0);
            }
            if let Some((ty, _)) = &method.ret_ty {
                names.ty(ty);
            }
        }
    }
    for (_, expr) in arena.iter() {
        match &expr.kind {
            ExprKind::Let(data) => names.pattern(&data.pattern),
            ExprKind::ForLoop(data) => names.pattern(&data.pattern),
            ExprKind::Abstract(data) => {
                for arg in &data.args {
                    names.check(*arg, NameKind::Binding);
                }
            }
            ExprKind::Match(data) => {
                for (pattern, _) in &data.alternatives {
                    // Record patterns must use the existing field names.
                    if let PatternKind::Variant { kind, vars, .. } = &pattern.kind
                        && kind.is_tuple()
                    {
                        for var in vars {
                            if let PatternVar::Named(name) = var {
                                names.check(*name, NameKind::Binding);
                            }
                        }
                    }
                }
            }
            ExprKind::TraitAssociatedConst(data) => {
                for (ty, _) in &data.input_tys {
                    names.ty(ty);
                }
            }
            ExprKind::TypeAscription(data) => names.ty(&data.ty),
            _ => {}
        }
    }
}
