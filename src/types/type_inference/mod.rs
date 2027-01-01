// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

pub mod constraints;
pub mod defaulting;
mod effect_disjunctions;
pub mod effect_solver;
pub(crate) mod effect_trials;
mod evidence_uses;
pub mod expr;
mod ground_bounds;
mod modes;
mod selection;
pub(crate) mod signature;
pub(crate) mod speculation;
pub mod substitution;
pub mod tables;
mod type_bounds;
pub mod unify;
mod written_generics;

pub(crate) use evidence_uses::GivenId;
