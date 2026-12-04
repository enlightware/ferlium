// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Display};

use crate::{
    compiler::error::InternalCompilationError,
    format::FormatWith,
    module::ModuleEnv,
    parser::location::Location,
    types::{effects::EffType, mutability::MutType, r#type::Type, type_scheme::PubTypeConstraint},
};

/// A constraint on types.
#[derive(Debug, Clone)]
pub enum TypeConstraint {
    /// Storage identity, including callable effects and mutability.
    SameType {
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    },
    /// Same structural type, with function effects checked directionally.
    ///
    /// This preserves independently polymorphic implicit effect variables in
    /// annotations and other contextual type checks.
    SameTypeWithSubEffects {
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    },
    /// Directional compatibility: `current` must be usable where `expected` is required.
    SubType {
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    },
    /// A public constraint that may be solved later or retained in the inferred type scheme.
    Pub(PubTypeConstraint),
    /// A constraint that depends on how an argument is taken: `by_value` holds if `mode` is by
    /// value and `mutable` if it is mutable. It waits until `mode` is known.
    ByMode {
        mode: MutType,
        by_value: Box<TypeConstraint>,
        mutable: Box<TypeConstraint>,
    },
    /// What does not hold, with the error that tells why: the form of a constraint that
    /// depends on a mode, for a mode that cannot be.
    Fail(InternalCompilationError),
    /// What holds without requiring anything: the form of a constraint that depends on a mode,
    /// for a mode that requires nothing.
    Holds,
}

impl FormatWith<ModuleEnv<'_>> for TypeConstraint {
    fn fmt_with(&self, f: &mut fmt::Formatter, env: &ModuleEnv<'_>) -> fmt::Result {
        use TypeConstraint::*;
        match self {
            SameType {
                current, expected, ..
            }
            | SameTypeWithSubEffects {
                current, expected, ..
            } => {
                write!(
                    f,
                    "{} = {}",
                    current.format_with(env),
                    expected.format_with(env)
                )
            }
            SubType {
                current, expected, ..
            } => {
                write!(
                    f,
                    "{} ≤ {}",
                    current.format_with(env),
                    expected.format_with(env)
                )
            }
            Pub(constraint) => constraint.fmt_with(f, env),
            ByMode {
                mode,
                by_value,
                mutable,
            } => {
                write!(
                    f,
                    "{mode}: {} | {}",
                    by_value.format_with(env),
                    mutable.format_with(env)
                )
            }
            Fail(_) => write!(f, "⊥"),
            Holds => write!(f, "⊤"),
        }
    }
}

/// A constraint on mutability.
#[derive(Debug, Clone)]
pub enum MutConstraint {
    SameMut {
        current: MutType,
        current_span: Location,
        expected: MutType,
        expected_span: Location,
    },
    MutBeAtLeast {
        current: MutType,
        current_span: Location,
        target: MutType,
        reason_span: Location,
    },
}

impl Display for MutConstraint {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use MutConstraint::*;
        match self {
            SameMut {
                current, expected, ..
            } => write!(f, "{current} = {expected}"),
            MutBeAtLeast {
                current, target, ..
            } => write!(f, "{current} ≥ {target}"),
        }
    }
}

/// A constraint on effects.
#[derive(Debug, Clone)]
pub enum EffectConstraint {
    SameEffect {
        current: EffType,
        current_span: Location,
        expected: EffType,
        expected_span: Location,
    },
}

impl Display for EffectConstraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use EffectConstraint::*;
        match self {
            SameEffect {
                current, expected, ..
            } => write!(f, "{current} = {expected}"),
        }
    }
}
