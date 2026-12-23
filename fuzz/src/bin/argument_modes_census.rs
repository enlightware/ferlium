// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Checks programs of the `argument_modes` generator from pseudo-random inputs and reports how many
//! run or are rejected, by error, with crashes recorded instead of stopping.
//!
//! Usage: `cargo run --release --manifest-path fuzz/Cargo.toml --bin argument_modes_census --
//! [count] [seed] [--mixed|--match]`. By default, reproduce the original census. Use `--mixed`
//! for array replacement cases or `--match` for payloads read after a write.

use arbitrary::Unstructured;
use ferlium_fuzz::{
    argument_modes::{ArgumentModesProgram, Holding, check_argument_modes},
    effect_oracle::Report,
};
use std::collections::BTreeMap;
use std::panic::{self, AssertUnwindSafe};

fn main() {
    let mut args = std::env::args().skip(1);
    let count: usize = args.next().map_or(1000, |n| n.parse().expect("a count"));
    let mut state: u64 = args
        .next()
        .map_or(0x9e37_79b9_7f4a_7c15, |n| n.parse().expect("a seed"));
    let generate = match args.next().as_deref() {
        None => ArgumentModesProgram::generate_original,
        Some("--mixed") => ArgumentModesProgram::generate_mixed,
        Some("--match") => ArgumentModesProgram::generate_match,
        Some(arg) => panic!("unknown option {arg}"),
    };
    let (mut ran, mut crashes) = (0, 0);
    let mut rejected: BTreeMap<String, usize> = BTreeMap::new();
    for _ in 0..count {
        let data: Vec<u8> = (0..128)
            .map(|_| {
                // xorshift64*
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                (state.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 56) as u8
            })
            .collect();
        let Ok(program) = generate(&mut Unstructured::new(&data)) else {
            continue;
        };
        match panic::catch_unwind(AssertUnwindSafe(|| check_argument_modes(&program))) {
            Err(_) => {
                println!("\n== CRASH\n{}", program.render(Holding::Name));
                crashes += 1;
            }
            Ok(Report::Ran { .. }) => ran += 1,
            Ok(Report::Rejected { category, .. }) => *rejected.entry(category).or_default() += 1,
        }
    }
    println!("{count} inputs: {ran} ran, {crashes} crashed");
    for (category, occurrences) in rejected {
        println!("{occurrences} rejected: {category}");
    }
}
