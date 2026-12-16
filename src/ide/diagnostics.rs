// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Display};

use crate::{DiagnosticSeverity, Location, SourceId, parser::location::SourceTable};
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
