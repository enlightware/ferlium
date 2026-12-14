// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use crate::{
    Location,
    ast::{DExprArena, DExprId, ExprKind},
    compilation_error,
    compiler::diagnostics::CompilationWarning,
    compiler::error::CompilationError,
    hir::{NodeKind, UNodeArena, UNodeId, result_tail},
    types::mutability::MutType,
};

mod capitalization;
pub(super) use capitalization::check_names;
pub(crate) use capitalization::{PatternNames, check_name};

/// How a compiler session handles a lint.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LintLevel {
    Allow,
    #[default]
    Warn,
    Deny,
}

/// Lints are warnings unless the host explicitly suppresses or denies them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LintLevels {
    /// Variant tags should start with an uppercase letter. Function, binding, field
    /// and subscript names should start with a lowercase letter.
    ///
    /// Structural tags and fields are checked even when their spelling comes
    /// from a type defined in another module.
    pub capitalization: LintLevel,
    /// Statements discarding pure call results.
    pub discarded_call_result: LintLevel,
}

impl LintLevels {
    pub(super) fn level(self, warning: CompilationWarning) -> LintLevel {
        match warning {
            CompilationWarning::Capitalization { .. } => self.capitalization,
            CompilationWarning::DiscardedCallResult { .. } => self.discarded_call_result,
            CompilationWarning::UnreachableCode { .. }
            | CompilationWarning::NeedlessReturn { .. } => LintLevel::Warn,
        }
    }

    /// Keep ordinary warnings separate from denied lints so clients never report both.
    pub(super) fn apply(
        self,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<(), CompilationError> {
        let mut errors = Vec::new();
        warnings.retain(|&warning| match self.level(warning) {
            LintLevel::Allow => false,
            LintLevel::Warn => true,
            LintLevel::Deny => {
                errors.push((warning.message(), warning.location()));
                false
            }
        });
        if errors.is_empty() {
            return Ok(());
        }
        errors.sort_by(|(a, x), (b, y)| (x.start(), x.end(), a).cmp(&(y.start(), y.end(), b)));
        errors.dedup();
        Err(compilation_error!(DeniedLints(errors)))
    }
}

fn is_synthesized_unit_expr(arena: &DExprArena, expr: DExprId) -> bool {
    let expr = &arena[expr];
    expr.span.is_synthesized()
        && matches!(
            &expr.kind,
            ExprKind::Literal(value, _) if value.as_primitive_ty::<()>().is_some()
        )
}

fn is_unreachable(location: Location, warnings: &[CompilationWarning]) -> bool {
    warnings.iter().any(|warning| match warning {
        CompilationWarning::UnreachableCode {
            location: unreachable,
        } => unreachable.contains(location),
        CompilationWarning::NeedlessReturn { .. }
        | CompilationWarning::Capitalization { .. }
        | CompilationWarning::DiscardedCallResult { .. } => false,
    })
}

/// Effect types omit mutation and control flow. We conservatively treat every loop
/// in the callee expression or its arguments as potentially nonterminating.
/// The walk does not enter called functions or lambda bodies.
fn may_mutate_or_change_control_flow(arena: &UNodeArena, id: UNodeId) -> bool {
    let kind = &arena[id].kind;
    let call = match kind {
        NodeKind::Assign(_)
        | NodeKind::PendingAssignment(_)
        | NodeKind::Return(_)
        | NodeKind::Break(_)
        | NodeKind::Continue(_)
        | NodeKind::Yield(_)
        | NodeKind::Loop(_) => return true,
        NodeKind::StaticApply(call) => Some(&call.ty),
        NodeKind::FunctionApply(call) => Some(&call.ty),
        NodeKind::TraitMethodApply(call) => Some(&call.ty),
        NodeKind::SubscriptApply(call) => Some(&call.ty),
        NodeKind::CallDictionaryFunction(call) => Some(&call.ty),
        _ => None,
    };
    call.is_some_and(|ty| {
        ty.fn_ty
            .args
            .iter()
            .any(|arg| arg.mut_ty != MutType::constant())
    }) || kind
        .child_node_ids()
        .into_iter()
        .any(|child| may_mutate_or_change_control_flow(arena, child))
}

pub(crate) fn report_discarded_call(
    arena: &UNodeArena,
    id: UNodeId,
    warnings: &mut Vec<CompilationWarning>,
) {
    // Check the entire expression, including evaluation of the callee and arguments.
    let node = &arena[id];
    if node.effects.is_empty()
        && !node.span.is_synthesized()
        && matches!(
            arena[result_tail(arena, id)].kind,
            NodeKind::StaticApply(_) | NodeKind::FunctionApply(_) | NodeKind::TraitMethodApply(_)
        )
        && !may_mutate_or_change_control_flow(arena, id)
        && !is_unreachable(node.span, warnings)
    {
        warnings.push(CompilationWarning::DiscardedCallResult {
            location: node.span,
        });
    }
}

/// Report returns whose value can flow directly from the enclosing function's tail position.
///
/// A semicolon-terminated return is followed in the AST by a synthesized unit tail. A direct
/// return also makes every following statement unreachable, so it remains the block's effective
/// tail even when dead statements occur before the synthesized unit. Do not recursively inspect
/// preceding statements: that could incorrectly classify an early return inside a discarded
/// nested expression.
///
/// Run this after type inference has reported unreachable suffixes so returns within those suffixes
/// are not also classified as needless.
pub(crate) fn report_needless_returns_in_tail(
    arena: &DExprArena,
    expr: DExprId,
    warnings: &mut Vec<CompilationWarning>,
) {
    let node = &arena[expr];
    match &node.kind {
        ExprKind::Return(value) => {
            if !node.span.is_synthesized() && !is_unreachable(node.span, warnings) {
                let value_span = arena[*value].span;
                debug_assert_eq!(node.span.source_id(), value_span.source_id());
                warnings.push(CompilationWarning::needless_return(Location::new(
                    node.span.start(),
                    value_span.end(),
                    node.span.source_id(),
                )));
            }
        }
        ExprKind::Block(exprs) => {
            let Some(&tail) = exprs.last() else {
                return;
            };
            if let Some(&statement) = exprs
                .iter()
                .find(|&&statement| matches!(arena[statement].kind, ExprKind::Return(_)))
            {
                report_needless_returns_in_tail(arena, statement, warnings);
            } else if !is_synthesized_unit_expr(arena, tail) {
                report_needless_returns_in_tail(arena, tail, warnings);
            }
        }
        ExprKind::Match(data) => {
            for (_, branch) in &data.alternatives {
                report_needless_returns_in_tail(arena, *branch, warnings);
            }
            if let Some(default) = data.default {
                report_needless_returns_in_tail(arena, default, warnings);
            }
        }
        ExprKind::EffectsUnsafe(expr) => {
            report_needless_returns_in_tail(arena, *expr, warnings);
        }
        ExprKind::TypeAscription(data) => {
            report_needless_returns_in_tail(arena, data.expr, warnings);
        }
        ExprKind::PatternConstraint(data) => {
            report_needless_returns_in_tail(arena, data.expr, warnings);
        }
        _ => {}
    }
}
