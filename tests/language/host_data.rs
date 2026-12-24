// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

#[path = "../../examples/host_data/host.rs"]
mod host;

use super::harness::{RunMode, TestSession, int};
use ferlium::{
    Path,
    compiler::error::{RuntimeErrorKind, SourceFailureKind},
    hir::native_functions::{NativeFnM, NativeFnR},
    module::Module,
    std::string::String as Text,
    types::effects::{PrimitiveEffect, effect},
};
use indoc::indoc;
use std::{
    cell::{Cell, RefCell},
    ptr,
};
use test_log::test;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

fn script(body: &str) -> String {
    let label = include_str!("../../examples/host_data/label.fer");
    format!("{label}\n{body}")
}

#[derive(Debug)]
struct Observation {
    in_place: bool,
    holders: usize,
    changes: usize,
}

thread_local! {
    static LOG: RefCell<Vec<Observation>> = const { RefCell::new(Vec::new()) };
}

// Record the address and mark on the host without making them observable by the script.
fn observe(text: &Text) {
    LOG.with_borrow_mut(|log| {
        log.push(Observation {
            in_place: ptr::eq(text, host::TEXT.with(Cell::as_ptr)),
            holders: host::HOLDERS.get(),
            changes: host::CHANGES.get(),
        })
    });
}

fn session(mode: RunMode) -> TestSession {
    let mut session = TestSession::new();
    session.allow_experimental();
    session.run_modes([mode]);
    let compiler = session.session_mut();
    // SAFETY: these fixed fixtures use one label. The clone test only reads the guards.
    unsafe { host::register(compiler) };
    let path = Path::single_str("probe");
    let mut module = Module::new(compiler.modules().next_id(), path.clone());
    module.add_function(
        "read".into(),
        NativeFnR::from_rust(observe).description(["text"], "", effect(PrimitiveEffect::Write)),
    );
    module.add_function(
        "edit".into(),
        NativeFnM::from_rust(|text: &mut Text| {
            observe(text);
            text.push_str(&Text::new("!"));
        })
        .description(["text"], "", effect(PrimitiveEffect::Write)),
    );
    compiler.register_module(path, module);
    host::TEXT.set(Text::new("hello"));
    host::CHANGES.set(0);
    assert_eq!(host::HOLDERS.get(), 0);
    LOG.take();
    session
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_and_edit_in_place_then_notify() {
    for mode in RunMode::ALL {
        let mut session = session(mode);
        let source = script(indoc! { r#"
            let mut label = Label;
            let text = label.text;
            probe::read(text);
            probe::edit(label.text);
            probe::read(label.text)
        "# });
        session.run(&source);
        let log = LOG.take();
        assert!(
            log.iter().all(|o| o.in_place && o.holders > 0),
            "{mode:?}: {log:?}"
        );
        assert_eq!(log.iter().map(|o| o.changes).collect::<Vec<_>>(), [0, 0, 1]);
        assert_eq!(host::TEXT.take().as_ref(), "hello!");
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn write_before_last_use_preserves_the_old_value() {
    let source = script(indoc! { r#"
        let mut label = Label;
        let text = label.text;
        label.text = "new";
        string_len(text)
    "# });
    for mode in RunMode::ALL {
        assert_val_eq!(session(mode).run(&source), int(5));
        assert_eq!(host::TEXT.take().as_ref(), "new");
        assert_eq!(host::CHANGES.get(), 1);
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_reads_release_both_marks_on_return() {
    let source = script(indoc! { r#"
        fn read(label: Label) -> int {
            let a = label.text;
            let b = label.text;
            probe::read(b);
            if string_len(a) > 0 { return string_len(b); };
            0
        }
        read(Label)
    "# });
    for mode in RunMode::ALL {
        assert_val_eq!(session(mode).run(&source), int(5));
        let log = LOG.take();
        assert!(log[0].in_place && log[0].holders >= 2, "{mode:?}: {log:?}");
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn guard_clone_holds_the_mark() {
    // Storing the guard in an array while the original is still needed forces a clone.
    let source = indoc! { r#"
        let guard = host::acquire();
        {
            let copies = [guard];
            probe::read(copies[0].text);
        };
        probe::read(guard.text)
    "# };
    for mode in RunMode::ALL {
        session(mode).run(source);
        let log = LOG.take();
        assert_eq!(log[0].holders, 2, "{mode:?}: {log:?}");
        assert_eq!(log[1].holders, 1, "{mode:?}: {log:?}");
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failed_edit_still_notifies_and_releases() {
    let source = script(indoc! { r#"
        fn edit(text: &mut string) -> int {
            string_push_str(text, "!");
            idiv(string_len(text), 0)
        }
        let mut label = Label;
        edit(label.text)
    "# });
    for mode in RunMode::ALL {
        assert_eq!(
            session(mode).fail_run(&source),
            SourceFailureKind::DivisionByZero
        );
        assert_eq!(host::TEXT.take().as_ref(), "hello!");
        assert_eq!(host::CHANGES.get(), 1);
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn source_failure_releases_the_mark_but_poisoning_needs_revocation() {
    let source = script(indoc! { r#"
        let label = Label;
        let text = label.text;
        probe::read(text);
        let n = idiv(1, 0);
        n + string_len(text)
    "# });
    let poisoned = source.replace("idiv(1, 0)", "effects_unsafe { idiv(1, 0) }");
    for mode in RunMode::ALL {
        let mut session = session(mode);
        session.allow_unsafe();
        assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
        assert_eq!(LOG.take()[0].holders, 1, "{mode:?}");
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");

        let error = session.try_run(&poisoned).unwrap_err();
        assert_eq!(error.kind(), RuntimeErrorKind::EffectViolation);
        assert_eq!(host::HOLDERS.get(), 1, "{mode:?}");
        host::revoke();
        assert_eq!(host::HOLDERS.get(), 0, "{mode:?}");
    }
}
