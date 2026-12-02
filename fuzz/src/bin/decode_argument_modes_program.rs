// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Prints the Ferlium programs an `argument_modes` input generates, one for each way of holding
//! what it calls.
//!
//! Usage: `cargo run --manifest-path fuzz/Cargo.toml --bin decode_argument_modes_program -- <input>`

use arbitrary::Unstructured;
use ferlium_fuzz::argument_modes::{ArgumentModesProgram, HOLDINGS};

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: decode_argument_modes_program <input>");
    let data = std::fs::read(path).expect("readable input");
    let program = ArgumentModesProgram::generate(&mut Unstructured::new(&data))
        .expect("the input generates a program");
    for holding in HOLDINGS {
        println!("// {holding:?}\n{}", program.render(holding));
    }
}
