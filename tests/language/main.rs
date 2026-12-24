// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

#[macro_use]
#[path = "../harness/mod.rs"]
mod harness;
mod algorithm;
mod annotations;
mod applying_impls;
mod attributes;
mod bits;
mod compilation_environment;
mod complete_clauses;
mod complex;
mod effect_inference;
mod effects;
mod host_data;
mod impl_order;
mod math;
mod mir;
mod multi_module;
mod nesting;
mod parent_dictionaries;
mod recursive_types;
mod regression;
mod serde;
mod simple;
mod std;
mod subscript;
mod r#trait;
mod r#type;
mod type_alias;
mod type_defs;
mod type_limits;
mod value;
