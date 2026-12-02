#![no_main]
// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Fuzzing of argument modes. See `ferlium_fuzz::argument_modes`.

use arbitrary::Unstructured;
use ferlium_fuzz::argument_modes::{ArgumentModesProgram, check_argument_modes};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut u = Unstructured::new(data);
    let Ok(program) = ArgumentModesProgram::generate(&mut u) else {
        return;
    };
    check_argument_modes(&program);
});
