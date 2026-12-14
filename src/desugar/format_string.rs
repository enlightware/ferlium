// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{ops::Range, sync::LazyLock};

use regex::Regex;
use ustr::{Ustr, ustr};

use crate::{
    Location,
    ast::{
        DExpr as Expr, DExprArena, DExprId, DExprKind as ExprKind, DLetPattern as LetPattern, Path,
    },
    compiler::error::InternalCompilationError,
    hir::value::LiteralValue,
    internal_compilation_error,
    parser::{escapes::decode_string_escapes, helpers::syn_static_apply_path},
    std::string::{
        STRING_PUSH_STATIC_STR_FUNCTION_NAME, STRING_PUSH_STR_FUNCTION_NAME, StaticStr,
        static_str_type, string_type,
    },
    types::mutability::MutVal,
};

static PLACEHOLDER_IDENTIFIER_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^[\p{L}_][\p{L}\p{Nd}_]*$").unwrap());

/// A piece of an interpolated string, with its source location.
enum Part<'a> {
    /// Text in which `{{` and `}}` have been replaced by `{` and `}`.
    Text(String, Location),
    /// The name of a variable, without its braces.
    Name(&'a str, Location),
}

/// Split an interpolated string into text and placeholders.
/// All braces must either form a `{name}` placeholder or be doubled.
/// Whitespace before or after a placeholder name is ignored.
fn parse_parts(
    input: &str,
    part_span: impl Fn(Range<usize>) -> Location,
) -> Result<Vec<Part<'_>>, InternalCompilationError> {
    let invalid = |range: Range<usize>| {
        internal_compilation_error!(InvalidBracesInStringFormatting {
            span: part_span(range),
        })
    };
    let mut parts = Vec::new();
    let mut text = String::new();
    let mut text_start = 0;
    let mut pos = 0;
    while let Some(offset) = input[pos..].find(['{', '}']) {
        let brace = pos + offset;
        text.push_str(&input[pos..brace]);
        let rest = &input[brace..];
        if rest.starts_with("{{") || rest.starts_with("}}") {
            text.push_str(&rest[..1]);
            pos = brace + 2;
            continue;
        }
        // A placeholder must be closed before any other brace is opened.
        let close = match rest[1..].find(['{', '}']).map(|offset| brace + 1 + offset) {
            Some(close) if rest.starts_with('{') && input[close..].starts_with('}') => close,
            _ => return Err(invalid(brace..brace + 1)),
        };
        let name = input[brace + 1..close].trim_start();
        let name_start = close - name.len();
        let name = name.trim_end();
        if !PLACEHOLDER_IDENTIFIER_RE.is_match(name) {
            return Err(invalid(brace..close + 1));
        }
        if !text.is_empty() {
            parts.push(Part::Text(
                std::mem::take(&mut text),
                part_span(text_start..brace),
            ));
        }
        parts.push(Part::Name(
            name,
            part_span(name_start..name_start + name.len()),
        ));
        pos = close + 1;
        text_start = pos;
    }
    text.push_str(&input[pos..]);
    if !text.is_empty() {
        parts.push(Part::Text(text, part_span(text_start..input.len())));
    }
    Ok(parts)
}

/// A literal segment, kept as constant data rather than as an owned `string`.
///
/// Materializing it would allocate and copy the text on every execution only to append and free it.
/// The desugaring is the author of these segments, so no analysis is needed to know they are
/// constant: they come from literal text, and interpolations take the separate
/// [`variable_to_string`] path regardless of what they evaluate to.
fn static_str_literal(string: &str, span: Location, arena: &mut DExprArena) -> DExprId {
    arena.alloc(Expr::new(
        ExprKind::literal(
            LiteralValue::new_native(StaticStr::new(string)),
            static_str_type(),
        ),
        span,
    ))
}

fn variable_to_string(
    var_name: &str,
    var_span: Location,
    string_span: Location,
    locals: &[Ustr],
    arena: &mut DExprArena,
) -> Result<DExprId, InternalCompilationError> {
    if !locals.iter().rev().any(|&name| name == var_name) {
        return Err(internal_compilation_error!(
            UndefinedVarInStringFormatting {
                var_span,
                string_span,
            }
        ));
    };
    let var_expr = arena.alloc(Expr::new(
        ExprKind::Identifier(Path::single(ustr(var_name), var_span)),
        var_span,
    ));
    let kind = syn_static_apply_path(
        ["std", "Value", "to_string"],
        var_span,
        vec![var_expr],
        arena,
    );
    Ok(arena.alloc(Expr::new(kind, var_span)))
}

pub fn emit_format_string_ast(
    input: &str,
    span: Location,
    locals: &[Ustr],
    arena: &mut DExprArena,
) -> Result<ExprKind, InternalCompilationError> {
    // Start with an empty mutable string.
    let empty_string = arena.alloc(Expr::new(
        ExprKind::literal(LiteralValue::new_native(StaticStr::new("")), string_type()),
        span,
    ));
    let let_stmt = arena.alloc(Expr::new(
        ExprKind::let_(
            LetPattern::binding((ustr("@s"), span), MutVal::mutable()),
            empty_string,
            None,
        ),
        span,
    ));
    let mut exprs = vec![let_stmt];

    // Helper to extend that string, through whichever appender suits the segment's representation.
    let mut extend_exprs_with = |appender: &'static str,
                                 expr_id: DExprId,
                                 arena: &mut DExprArena| {
        let expr_span = arena[expr_id].span;
        let s_id = arena.alloc(Expr::single_identifier(ustr("@s"), span));
        let kind = syn_static_apply_path(["std", appender], expr_span, vec![s_id, expr_id], arena);
        let extend_id = arena.alloc(Expr::new(kind, expr_span));
        exprs.push(extend_id);
    };

    let mut escapes = Vec::new();
    let decoded = decode_string_escapes(input, |end, source_end| escapes.push((end, source_end)));
    let source_pos = |pos| {
        let index = escapes.partition_point(|&(end, _)| end <= pos);
        let (end, source_end) = escapes[..index].last().copied().unwrap_or_default();
        span.start_usize() + 2 + source_end + (pos - end)
    };
    let part_span = |range: Range<usize>| {
        Location::new_usize(
            source_pos(range.start),
            source_pos(range.end),
            span.source_id(),
        )
    };
    for part in parse_parts(&decoded, part_span)? {
        match part {
            Part::Text(text, text_span) => {
                let expr = static_str_literal(&text, text_span, arena);
                extend_exprs_with(STRING_PUSH_STATIC_STR_FUNCTION_NAME, expr, arena);
            }
            Part::Name(name, name_span) => {
                let expr = variable_to_string(name, name_span, span, locals, arena)?;
                extend_exprs_with(STRING_PUSH_STR_FUNCTION_NAME, expr, arena);
            }
        }
    }

    // Evaluate the mutable string and return it.
    let end_span = Location::new(span.end(), span.end(), span.source_id());
    let get_s = arena.alloc(Expr::single_identifier(ustr("@s"), end_span));
    exprs.push(get_s);

    Ok(ExprKind::block(exprs))
}

#[cfg(test)]
mod tests {
    use crate::{CompilerSession, MirOptimization};

    fn raw_mir(src: &str) -> String {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Disabled);
        session.emit_mir("format_string", src)
    }

    /// Literal segments must reach the builder as constant data. Materializing them would allocate,
    /// copy and free a `string` per segment per execution, which no later pass can recover because
    /// the appended value is indistinguishable from any other by then.
    #[test]
    fn literal_segments_are_appended_without_materializing_a_string() {
        let body = raw_mir("fn greet(n: int) -> string { f\"item {n} of list\" }");

        assert_eq!(
            body.matches("call no_value std::string_push_static_str")
                .count(),
            2,
            "both literal segments must append from constant data:\n{body}"
        );
        assert_eq!(
            body.matches("call no_value std::string_push_str").count(),
            1,
            "only the interpolation must append a materialized string:\n{body}"
        );
        assert_eq!(
            body.matches("call std::string_from_static").count(),
            1,
            "only the empty builder may still be materialized:\n{body}"
        );
    }
}
