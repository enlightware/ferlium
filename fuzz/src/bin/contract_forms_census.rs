// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Checks programs of the `contract_forms` generator from pseudo-random inputs and reports how
//! many compile or are rejected, by rejection kind, with findings recorded instead of stopping.
//!
//! Usage: `cargo run --release --manifest-path fuzz/Cargo.toml --bin contract_forms_census --
//! [count] [seed]`

use arbitrary::Unstructured;
use ferlium_fuzz::contract_forms::{ContractProgram, FormsReport, ORDERS, check_contract_forms};
use std::collections::BTreeMap;
use std::panic::{self, AssertUnwindSafe};

fn main() {
    let mut args = std::env::args().skip(1);
    let count: usize = args.next().map_or(1000, |n| n.parse().expect("a count"));
    let mut state: u64 = args
        .next()
        .map_or(0x9e37_79b9_7f4a_7c15, |n| n.parse().expect("a seed"));
    let (mut compiled, mut generalized, mut written, mut findings) = (0, 0, 0, 0);
    let mut rejected: BTreeMap<String, (usize, String)> = BTreeMap::new();
    // A finding prints itself where it is caught.
    panic::set_hook(Box::new(|_| {}));
    for _ in 0..count {
        let data: Vec<u8> = (0..96)
            .map(|_| {
                // xorshift64*
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                (state.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 56) as u8
            })
            .collect();
        let Ok(program) = ContractProgram::generate(&mut Unstructured::new(&data)) else {
            continue;
        };
        match panic::catch_unwind(AssertUnwindSafe(|| check_contract_forms(&program))) {
            Err(payload) => {
                let message = payload
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| payload.downcast_ref::<&str>().copied())
                    .unwrap_or("a panic without a message");
                println!("\n== FINDING\n{message}");
                findings += 1;
            }
            Ok(FormsReport::Compiled { written: holes }) => {
                compiled += 1;
                match holes {
                    Some(holes) => written += holes,
                    None => generalized += 1,
                }
            }
            Ok(FormsReport::Rejected { category, message }) => {
                rejected
                    .entry(category)
                    .or_insert_with(|| (0, format!("{message}\n{}", program.render(ORDERS[0]))))
                    .0 += 1;
            }
        }
    }
    println!(
        "{count} inputs: {compiled} compiled ({generalized} with an inferred generic, {written} \
         holes written), {findings} findings"
    );
    for (category, (occurrences, sample)) in rejected {
        println!("\n== {occurrences} rejected: {category}\n{sample}");
    }
}
