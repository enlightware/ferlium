// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    fmt::{self, Display},
    sync::LazyLock,
};

use derive_new::new;
use regex::Regex;

use crate::{
    FxHashMap,
    module::id::{Id, IdVec},
    types::never::Never,
};

/// Whether a name can be written as an identifier (possibly with a raw prefix).
pub(crate) fn is_identifier(name: &str) -> bool {
    static IDENTIFIER: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r"^[\p{L}_][\p{L}\p{Nd}_]*$").unwrap());
    IDENTIFIER.is_match(name)
}

/// Whether the parser reserves `identifier`, which a source then writes as `r#identifier`.
pub(crate) fn is_keyword(identifier: &str) -> bool {
    matches!(
        identifier,
        "_" | "and"
            | "as"
            | "const"
            | "effects_unsafe"
            | "else"
            | "enum"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mut"
            | "not"
            | "or"
            | "pub"
            | "ref"
            | "return"
            | "break"
            | "continue"
            | "struct"
            | "subscript"
            | "trait"
            | "true"
            | "type"
            | "use"
            | "where"
            | "yield"
    )
}

pub(crate) fn escape_identifier(identifier: &str) -> String {
    if is_keyword(identifier) {
        format!("r#{identifier}")
    } else {
        identifier.to_string()
    }
}

pub(crate) fn write_identifier(f: &mut fmt::Formatter<'_>, identifier: &str) -> fmt::Result {
    if is_keyword(identifier) {
        write!(f, "r#{identifier}")
    } else {
        f.write_str(identifier)
    }
}

pub(crate) fn write_identifier_list<'a>(
    iter: impl IntoIterator<Item = &'a str>,
    separator: &str,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    write_with_separator(iter.into_iter().map(escape_identifier), separator, f)
}

pub(crate) fn format_generic_param_list(
    type_params: &[String],
    effect_params: &[String],
) -> Option<String> {
    if type_params.is_empty() && effect_params.is_empty() {
        return None;
    }

    let mut result = String::from("<");
    if !type_params.is_empty() {
        result.push_str(&type_params.join(", "));
    }
    if !effect_params.is_empty() {
        if !type_params.is_empty() {
            result.push(' ');
        }
        result.push_str("! ");
        result.push_str(&effect_params.join(", "));
    }
    result.push('>');
    Some(result)
}

/// A wrapper to fmt::Display types that depend on third-party data
#[derive(new)]
pub struct FormatWithData<'a, T: ?Sized + 'a, D: ?Sized + 'a> {
    pub value: &'a T,
    pub data: &'a D,
}

pub trait FormatWith<X> {
    fn format_with<'a>(&'a self, data: &'a X) -> FormatWithData<'a, Self, X> {
        FormatWithData { value: self, data }
    }

    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, data: &X) -> std::fmt::Result;
}

impl<X, T: FormatWith<X>> Display for FormatWithData<'_, T, X> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt_with(f, self.data)
    }
}

impl<X, U: ?Sized + FormatWith<X>> FormatWith<X> for &U {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, data: &X) -> std::fmt::Result {
        (**self).fmt_with(f, data)
    }
}

impl<A, B, X> FormatWith<X> for (A, B)
where
    A: FormatWith<X>,
    B: FormatWith<X>,
{
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &X) -> fmt::Result {
        f.write_str("(")?;
        self.0.fmt_with(f, data)?;
        f.write_str(", ")?;
        self.1.fmt_with(f, data)?;
        f.write_str(")")?;
        Ok(())
    }
}

impl<T, X> FormatWith<X> for [T]
where
    T: FormatWith<X>,
{
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, data: &X) -> fmt::Result {
        for (i, item) in self.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            item.fmt_with(f, data)?;
        }
        Ok(())
    }
}

impl<T, X> FormatWith<X> for Vec<T>
where
    T: FormatWith<X>,
{
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, data: &X) -> std::fmt::Result {
        self.as_slice().fmt_with(f, data)
    }
}

impl<I: Id, T, X> FormatWith<X> for IdVec<I, T>
where
    T: FormatWith<X>,
{
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, data: &X) -> std::fmt::Result {
        self.as_slice().fmt_with(f, data)
    }
}

impl<K, V, X> FormatWith<X> for FxHashMap<K, V>
where
    K: Display,
    V: FormatWith<X>,
{
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, data: &X) -> std::fmt::Result {
        for (k, v) in self {
            write!(f, "{k}: ")?;
            v.fmt_with(f, data)?;
            f.write_str(", ")?;
        }
        Ok(())
    }
}

impl<X> FormatWith<X> for Never {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, _data: &X) -> std::fmt::Result {
        write!(f, "Never")
    }
}

pub(crate) fn type_variable_index_to_string(
    index: u32,
    first: u32,
    last: u32,
    fallback: &str,
) -> String {
    let unicode_char = first + index;
    if unicode_char <= last {
        char::from_u32(unicode_char).unwrap_or('_').to_string()
    } else {
        format!("{fallback}{}", unicode_char - last)
    }
}

pub(crate) fn type_variable_index_to_string_greek(index: u32) -> String {
    type_variable_index_to_string(index, 0x3B1, 0x3C9, "T")
}

pub(crate) fn type_variable_index_to_string_latin(index: u32) -> String {
    type_variable_index_to_string(index, 'A' as u32, 'Y' as u32, "Z")
}

pub(crate) fn type_variable_subscript(index: u32) -> String {
    let mut result = String::new();
    if index == 0 {
        return "₀".to_string();
    } else {
        let mut index = index;
        while index > 0 {
            let digit = index % 10;
            result.insert(0, char::from_u32(0x2080 + digit).unwrap());
            index /= 10;
        }
    }
    result
}

pub(crate) fn write_with_separator(
    iter: impl IntoIterator<Item = impl std::fmt::Display>,
    separator: &str,
    f: &mut fmt::Formatter,
) -> fmt::Result {
    let mut iter = iter.into_iter();
    if let Some(element) = iter.next() {
        write!(f, "{element}")?;
    }
    for element in iter {
        write!(f, "{separator}{element}")?;
    }
    Ok(())
}

pub(crate) fn write_with_separator_and_format_fn<T>(
    iter: impl IntoIterator<Item = T>,
    separator: &str,
    format_fn: impl Fn(T, &mut fmt::Formatter) -> fmt::Result,
    f: &mut fmt::Formatter,
) -> fmt::Result {
    let mut iter = iter.into_iter();
    if let Some(element) = iter.next() {
        format_fn(element, f)?;
    }
    for element in iter {
        write!(f, "{separator}")?;
        format_fn(element, f)?;
    }
    Ok(())
}
