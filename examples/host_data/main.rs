// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Run with `cargo run --example host_data`.

mod host;

use ferlium::{CompilerSession, ExecutionTarget, Path, std::string::String};

fn main() {
    let mut session = CompilerSession::new();
    session.set_allow_experimental(true);
    // SAFETY: this fixed script uses one label and accesses its text only through the projection.
    unsafe { host::register(&mut session) };
    let script = concat!(
        include_str!("label.fer"),
        r#"
        let mut label = Label;
        let text = label.text;
        let length = string_len(text);
        string_push_str(label.text, "!");
        length
        "#
    );
    let program = session
        .compile(script, "label.fer", Path::single_str("demo"))
        .unwrap();

    host::TEXT.set(String::new("Hello"));
    let length = session
        .run_entry(
            ExecutionTarget::Hir,
            program.module_id,
            program.expr.unwrap(),
            vec![],
        )
        .unwrap_or_else(|error| {
            host::revoke();
            panic!("{error:?}");
        });
    assert_eq!(length.into_primitive_ty::<isize>(), Some(5));
    assert_eq!(host::HOLDERS.get(), 0);
    assert_eq!(host::CHANGES.get(), 1);
    println!("{}", host::TEXT.take());
}
