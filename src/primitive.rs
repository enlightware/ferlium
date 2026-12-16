// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Compiler-owned callable identities. Execution belongs to the interpreters and backends.

use std::fmt;

use crate::{
    eval::{EvalCtx, EvalResult, ValOrMut},
    hir::Elaborated,
    hir::function::{ArgConvention, Callable},
    module::LocalDecls,
    types::r#type::TypeDisplayEnv,
};

const LET: ArgConvention = ArgConvention::Let;
const MUTABLE_REF: ArgConvention = ArgConvention::MutableRef;

pub(crate) const INVALID_BUFFER_CLONE: &str =
    "Buffer::clone should never be called; arrays must clone their initialized elements";

/// Private typed-storage operations used by `Array<T>` and Buffer's trait implementations.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BufferPrimitive {
    /// Return a place rooted in the buffer argument, without reading the selected element.
    Slot,
    /// Allocate fixed-capacity storage with all element slots uninitialized.
    WithCapacity,
    /// Replace storage, transferring its complete live range without cloning or dropping elements.
    Reallocate,
    /// Transfer an element to the result, leaving its slot uninitialized.
    Take,
    Equal,
    ToString,
    Hash,
    Clone,
    /// Release storage after its elements have been consumed, and clear the owning slot.
    Drop,
}

impl BufferPrimitive {
    /// Storage intrinsics expanded at direct physical call sites.
    pub(crate) fn is_storage(self) -> bool {
        matches!(
            self,
            Self::Slot | Self::WithCapacity | Self::Reallocate | Self::Take | Self::Drop
        )
    }
}

impl Callable for BufferPrimitive {
    fn call(&self, _args: Vec<ValOrMut>, _ctx: &mut EvalCtx) -> EvalResult {
        unreachable!("Buffer primitives must be dispatched by the interpreter")
    }
    fn runtime_argument_passing(&self) -> Option<&[ArgConvention]> {
        Some(match self {
            Self::Slot | Self::Take => &[MUTABLE_REF, LET, LET],
            Self::WithCapacity => &[LET, LET, LET],
            Self::Reallocate => &[MUTABLE_REF, LET, LET, LET, LET, LET, LET],
            Self::Equal => &[LET, LET],
            Self::ToString | Self::Clone => &[LET],
            Self::Hash => &[LET, MUTABLE_REF],
            Self::Drop => &[MUTABLE_REF],
        })
    }
    fn format_ind(
        &self,
        f: &mut fmt::Formatter,
        _: &LocalDecls<Elaborated>,
        _: &TypeDisplayEnv,
        spacing: usize,
        indent: usize,
    ) -> fmt::Result {
        write!(
            f,
            "{}{}Buffer::{self:?}",
            "  ".repeat(spacing),
            "⎸ ".repeat(indent)
        )
    }
}
