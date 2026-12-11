#![no_main]
// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Fuzzing of the rule that a contract means the same however it is written. See
//! `ferlium_fuzz::contract_forms`.

use arbitrary::Unstructured;
use ferlium_fuzz::contract_forms::{ContractProgram, check_contract_forms};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut u = Unstructured::new(data);
    let Ok(program) = ContractProgram::generate(&mut u) else {
        return;
    };
    check_contract_forms(&program);
});
