// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Prints the Ferlium program a `contract_forms` input generates, in its first order.
//!
//! Usage: `cargo run --manifest-path fuzz/Cargo.toml --bin decode_contract_forms_program --
//! <input>`

use arbitrary::Unstructured;
use ferlium_fuzz::contract_forms::{ContractProgram, ORDERS};

fn main() {
    let path = std::env::args()
        .nth(1)
        .expect("usage: decode_contract_forms_program <input>");
    let data = std::fs::read(path).expect("readable input");
    let program = ContractProgram::generate(&mut Unstructured::new(&data))
        .expect("the input generates a program");
    print!("{}", program.render(ORDERS[0]));
}
