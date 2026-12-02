#![no_main]
// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use libfuzzer_sys::fuzz_target;

const MAX_INPUT_LEN: usize = 32 * 1024;

fuzz_target!(|data: &[u8]| {
    if data.len() > MAX_INPUT_LEN {
        return;
    }

    let Ok(src) = std::str::from_utf8(data) else {
        return;
    };

    let mut compiler = ferlium::Compiler::new();
    compiler.set_allow_experimental(true);
    let _ = compiler.compile(src);
});
