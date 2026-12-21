// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use ferlium::{
    ExecutionTarget,
    compiler::error::{RuntimeErrorKind, SandboxViolationKind, SourceFailureKind},
    eval::RuntimeError,
    execution::ReferenceInterpreterLimits,
    format::FormatWith,
    hir::value::Value,
    mir::interpreter::Interpreter,
    module::ShowModuleWithOptions,
    std::{array::array_value_from_vec, string::String as NativeString},
};

use crate::harness::{
    TestSession, assert_value_eq, bool, expected_array_infer, expected_tuple, int, int_value,
    test_compiler_session,
};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

fn prepare_mir(session: &mut TestSession, module_id: ferlium::module::ModuleId) {
    session
        .session_mut()
        .prepare_execution_target(ExecutionTarget::Mir, module_id)
        .expect("MIR preparation failed");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_array_literals_retain_composite_element_layouts() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn pairs<T>(value: T) -> [(T, T)] { [(value, value)] }
        let a = pairs("owned");
        let b = pairs((7, true));
        (a[0].0 == a[0].1, b[0].1.0)
    "#
        ),
        expected_tuple([bool(true), int(7)])
    );
}

/// A call can return a place in an argument that it takes by value, and the caller can write there.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_write_through_a_returned_place_is_not_lost() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        let mut x = [1, 2, 3];
        x[0] = 55;
        f"{x}" == "[55, 2, 3]"
    "#
        ),
        bool(true)
    );
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn first(x: [int]) -> int { x[0] }
        fn compute() -> (int, int) {
            let mut x = [1, 2, 3];
            let before = first(x);
            x[0] = 50;
            (before, first(x))
        }
        compute()
    "#
        ),
        expected_tuple([int(1), int(50)])
    );
}

/// A call in a loop is not moved out of it when the loop writes to its argument through a place
/// that a subscript returned.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_write_through_a_returned_place_is_seen_by_the_calls_of_a_loop() {
    for mode in ["&mut", "&access"] {
        let mut session = TestSession::new();
        session.session_mut().set_allow_experimental(true);
        assert_val_eq!(
            session.run(&format!(
                r#"
        subscript first(x: {mode} (int, int)) -> int {{ ref mut {{ x.0 }} }}
        #[inline(never)] fn read(x: (int, int)) -> int {{ x.0 }}
        #[inline(never)] fn compute(n: int) -> int {{
            let mut x = (1, 2);
            let mut sum = 0;
            let mut i = 0;
            loop {{
                if not (i < n) {{
                    break
                }};
                sum = sum + read(x);
                x->[first] = sum;
                i = i + 1
            }};
            sum
        }}
        let mut counts = [4];
        array_append(counts, 5);
        compute(counts[0])
    "#
            )),
            int(8)
        );
    }
}

/// The place that a subscript returns is computed again after a write to what it depends on, be it
/// an element, another argument, or a field written through the place that another subscript
/// returned.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_place_is_computed_again_after_a_write_to_what_it_depends_on() {
    for (place, change) in [
        ("s.values[s.values[0]]", "s.values[0] = 1"),
        ("s.values[b[0]]", "b[0] = 1"),
        ("s.values[index(s.values)]", "s.values[0] = 1"),
        ("s.values[s.selector]", "s.selector = 1"),
        ("s.values[s.selector]", "s->[selector] = 1"),
        ("s.values[s.selector]", "s->[selector_again] = 1"),
        ("s.values[s.selector]", "s->[either](b) = 1"),
        ("s.rows[0][s.selector]", "s->[selector] = 1"),
        ("s.values[s->[chosen]]", "s.values[0] = 1"),
        ("s.values[s->[chosen_again]]", "s.values[0] = 1"),
        ("s.rows[0][-1]", "s.rows[0] = [0, 7, 8]"),
    ] {
        let mut session = TestSession::new();
        session.session_mut().set_allow_experimental(true);
        let source = |subscript: &str| {
            format!(
                r#"
        struct S {{ values: [int], rows: [[int]], selector: int, other: int }}
        fn index(a: [int]) -> int {{ a[0] }}
        subscript selector(s: &mut S) -> int {{ ref mut {{ s.selector }} }}
        subscript selector_again(s: &mut S) -> int {{ ref mut {{ s->[selector] }} }}
        subscript chosen(s: &access S) -> int {{
            ref mut {{
                if s.values[0] == 0 {{
                    return s.selector
                }} else {{
                    return s.other
                }}
            }}
        }}
        subscript chosen_again(s: &access S) -> int {{ ref mut {{ s->[chosen] }} }}
        subscript either(s: &mut S, b: &mut [int]) -> int {{
            ref mut {{
                if b[0] == 0 {{
                    return s.selector
                }} else {{
                    return s.values[0]
                }}
            }}
        }}
        {subscript}
        fn go(s: &mut S, b: &mut [int]) -> int {{
            let first = s->[pick](b);
            {change};
            s->[pick](b) = 80 + first;
            s->[pick](b)
        }}
        let mut s = S {{ values: [0, 7], rows: [[0, 7]], selector: 0, other: 1 }};
        let mut b = [0];
        let last = go(s, b);
        [s.values, s.rows[0], [last]]
    "#
            )
        };
        // The harness compares the optimized result with those of the other ways to run.
        session.run(&source(&format!(
            "subscript pick(s: &mut S, b: &mut [int]) -> int {{ ref mut {{ return {place} }} }}"
        )));
    }
}

/// A generic member that takes a scalar by value is not called with the place of one.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_member_is_called_with_a_scalar() {
    let mut session = TestSession::new();
    session.session_mut().set_allow_experimental(true);
    assert_val_eq!(
        session.run(
            r#"
        subscript cell<T>(a: &access [int], ignored: &access T) -> int { ref mut { return a[0] } }
        fn go(a: &mut [int]) -> int {
            let mut ignored = 42;
            let first = a->[cell](ignored);
            a->[cell](ignored) = first + 8;
            a[0]
        }
        let mut a = [1, 7];
        go(a)
    "#
        ),
        int(9)
    );
}

/// A copy of a variable, or a variable with the same value, does not change when a subscript returns
/// a place in the variable and the caller writes there.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_write_through_a_returned_place_changes_one_variable() {
    for mode in ["&mut", "&access"] {
        for (others, expected) in [
            ("let b = make(3); let mut a = b;", [77, 3]),
            ("let mut a = make(3); let b = a;", [77, 3]),
            ("let mut a = same(); let b = same();", [77, 3]),
        ] {
            let mut session = TestSession::new();
            session.session_mut().set_allow_experimental(true);
            assert_val_eq!(
                session.run(&format!(
                    r#"
        subscript first(x: {mode} (int, int)) -> int {{ ref mut {{ x.0 }} }}
        #[inline(never)] fn make(n: int) -> (int, int) {{ (n, n) }}
        #[inline(never)] fn same() -> (int, int) {{ (3, 4) }}
        #[inline(never)] fn read(x: (int, int), z: int) -> int {{ x.0 + z }}
        #[inline(never)] fn go(n: int) -> (int, int) {{
            {others}
            a->[first] = n;
            (read(a, n) - n, read(b, n) - n)
        }}
        go(black_box(77))
    "#
                )),
                expected_tuple(expected.map(int))
            );
        }
    }
}

/// A variable is not given away to a call that also takes a place in it, returned by a subscript.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_variable_is_kept_for_a_call_that_also_takes_a_place_in_it() {
    let mut session = TestSession::new();
    session.session_mut().set_allow_experimental(true);
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn pack(x: [[int]], row: [int]) -> ([[int]], int) { (x, row[0]) }
        #[inline(never)] fn go(n: int) -> ([[int]], int) {
            let a = [[n], [n]];
            pack(a, a[0])
        }
        go(black_box(19)).1
    "#
        ),
        int(19)
    );
    assert_val_eq!(
        session.run(
            r#"
        struct Boxed { nums: [int] }
        subscript items(x: &access Boxed) -> [int] { ref mut { x.nums } }
        #[inline(never)] fn pack(x: Boxed, nums: [int]) -> (Boxed, int) { (x, nums[0]) }
        #[inline(never)] fn go(n: int) -> (Boxed, int) {
            let box = Boxed { nums: [n] };
            pack(box, box->[items])
        }
        go(black_box(19)).1
    "#
        ),
        int(19)
    );
}

/// Keeps a place-lowering snapshot focused on the functions the test wrote.
///
/// Indexing an array of a composite element type needs a concrete `Value` dictionary for that
/// element, and materializing it also emits the transitive std implementation bodies it is built
/// from. Those bodies are what `std` tests cover, not what these tests are about, so everything
/// from the first one onwards is cut.
///
/// Truncation is required rather than best-effort: were the marker to stop matching, the helper
/// would silently become the identity function and every caller's expectation would fail with an
/// unreadable whole-module diff instead of pointing here.
fn source_mir(mir: String) -> String {
    let (source, _) = mir
        .split_once("\n\nfn std::Value<")
        .unwrap_or_else(|| panic!("expected materialized std `Value` bodies to truncate:\n{mir}"));
    format!("{source}\n")
}

fn run_mir_with_limits(
    session: &mut TestSession,
    source: &str,
    call_depth_limit: usize,
    fuel_limit: Option<usize>,
) -> Result<Value, RuntimeError> {
    let module_id = session.compile(source).module_id;
    let main_id = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("main"))
        .expect("test source must define `fn main`");
    let limits = ReferenceInterpreterLimits::default()
        .with_call_depth_limit(call_depth_limit)
        .with_fuel_limit(fuel_limit);
    prepare_mir(session, module_id);
    let mut interpreter = Interpreter::with_limits(module_id, session.session(), limits);
    interpreter.run_main(module_id, main_id)
}

#[test]
fn execution_targets_accept_by_value_arguments() {
    let mut session = TestSession::new();
    let module_id = session
        .compile("fn add_one(value: int) -> int { value + 1 }")
        .module_id;
    let add_one_id = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("add_one"))
        .unwrap();
    for target in ExecutionTarget::ALL {
        assert_val_eq!(
            session
                .session_mut()
                .run_entry(target, module_id, add_one_id, vec![int_value(41)])
                .unwrap(),
            int(42)
        );
    }
}

#[cfg_attr(not(target_arch = "wasm32"), test)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn execution_targets_preserve_partial_construction_cleanup_failures() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    session
        .session_mut()
        .set_mir_optimization(ferlium::compiler::MirOptimization::Enabled);
    // A bounded non-returning destructor makes its invocation observable without a new native
    // fixture. Exercise normal cleanup, replacement, and cleanup of a partial construction.
    for body in [
        "let p = (Probe(x), Probe(2)); 7",
        "let mut p = (Probe(x), Probe(2)); p.0 = Probe(3); 7",
        "let p = (Probe(x), idiv(1, x)); p.1",
        "let p = Tree::Leaf(Probe(x)); 7",
        "let mut p = Tree::Branch(Tree::Leaf(Probe(x)), Tree::Empty); p = Tree::Empty; 7",
        "let p = Tree::Branch(Tree::Leaf(Probe(x)), Tree::Leaf(Probe(idiv(4, x)))); 7",
    ] {
        let source = format!(
            r#"
            struct Probe(int)
            enum Tree {{ Empty, Leaf(Probe), Branch(Tree, Tree) }}
            impl Value for Probe {{
                fn eq(a: Probe, b: Probe) -> bool {{ a.0 == b.0 }}
                fn to_string(a: Probe) -> string {{ to_string(a.0) }}
                fn hash(a: Probe, s: &mut hasher) {{ hash(a.0, s) }}
                fn clone(a: Probe) -> Probe {{ Probe(a.0) }}
                fn drop(a: &mut Probe) {{ if a.0 == 0 {{ loop {{}} }}; }}
            }}
            fn compute(x: int) -> int {{ {body} }}
        "#
        );
        let module_id = session.compile(&source).module_id;
        let entry = session
            .session()
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr::ustr("compute"))
            .unwrap();
        for input in [0, 2] {
            let outcomes = ExecutionTarget::ALL.map(|target| {
                session
                    .session_mut()
                    .run_entry_with_limits(
                        target,
                        module_id,
                        entry,
                        vec![int_value(input)],
                        ReferenceInterpreterLimits::default().with_fuel_limit(Some(1000)),
                    )
                    .map(|value| {
                        let result = *value.as_primitive_ty::<isize>().unwrap();
                        value.discard_storage();
                        result
                    })
                    .map_err(|error| (error.kind(), error.source_failure().is_some()))
            });
            for outcome in &outcomes[1..] {
                assert_eq!(&outcomes[0], outcome, "{body}, input={input}");
            }
            assert_eq!(
                outcomes[1].is_ok(),
                input != 0,
                "{body}, input={input}: {:?}",
                outcomes[1]
            );
        }
    }
}

#[cfg_attr(not(target_arch = "wasm32"), test)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn execution_targets_accept_owned_host_arguments() {
    fn product() -> Value {
        Value::tuple(vec![
            int_value(7),
            Value::tuple(vec![Value::native(true), int_value(11)]),
        ])
    }
    fn native_string() -> Value {
        Value::native(NativeString::new("hello"))
    }
    fn native_array() -> Value {
        array_value_from_vec(vec![native_string(), native_string()])
    }
    fn list() -> Value {
        (0..8).fold(Value::unit_variant("Nil".into()), |tail, n| {
            Value::variant_with_storage(
                "Cons".into(),
                ferlium::hir::value::VariantPayloadStorage::Indirect,
                Value::tuple(vec![int_value(n), tail]),
            )
        })
    }
    let mut session = TestSession::new();
    for (source, argument) in [
        (
            "fn compute(p: (int, (bool, int))) -> (int, (bool, int)) { p }",
            product as fn() -> Value,
        ),
        ("fn compute(p: string) -> string { p }", native_string),
        ("fn compute(p: [string]) -> [string] { p }", native_array),
        (
            r#"fn compute(p: [string]) -> [string] {
                let mut a = p;
                array_append(a, "extra");
                if a[2] != "extra" { panic("missing appended element") };
                a
            }"#,
            native_array,
        ),
        (
            "fn compute(p: string) -> (string, string) { (p, p) }",
            native_string,
        ),
        (
            "fn compute(p: (int, (bool, int))) -> (bool, int) { (p.1.0, p.0 + p.1.1) }",
            product,
        ),
        (
            "enum List { Nil, Cons(int, List) } fn compute(p: List) -> List { p }",
            list,
        ),
        (
            "enum List { Nil, Cons(int, List) } fn compute(p: List) -> int { match p { Nil => 0, Cons(n, tail) => n } }",
            list,
        ),
    ] {
        let module_id = session.compile(source).module_id;
        let entry = session
            .session()
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr::ustr("compute"))
            .unwrap();
        let mut results = ExecutionTarget::ALL
            .map(|target| {
                session
                    .session_mut()
                    .run_entry(target, module_id, entry, vec![argument()])
                    .unwrap()
            })
            .into_iter();
        let expected = results.next().unwrap();
        for actual in results {
            assert_value_eq(&actual, &expected);
            actual.discard_storage();
        }
        expected.discard_storage();
    }
}

#[cfg_attr(not(target_arch = "wasm32"), test)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn execution_targets_enforce_storage_and_execution_limits() {
    let mut session = TestSession::new();
    for (source, limits, expected) in [
        (
            "fn main() { loop {} }",
            ReferenceInterpreterLimits::default().with_fuel_limit(Some(2)),
            SandboxViolationKind::FuelExhausted,
        ),
        (
            "fn main() { main() }",
            ReferenceInterpreterLimits::default().with_call_depth_limit(4),
            SandboxViolationKind::CallDepthLimitExceeded { limit: 4 },
        ),
        (
            "fn main() -> int { let mut n = 0; loop { n += 1; if n == 42 { break }; }; n }",
            ReferenceInterpreterLimits::default().with_environment_cell_limit(0),
            SandboxViolationKind::EnvironmentCellLimitExceeded { limit: 0 },
        ),
    ] {
        let module_id = session.compile(source).module_id;
        let entry = session
            .session()
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr::ustr("main"))
            .unwrap();
        let expected = RuntimeErrorKind::SandboxViolation(expected);
        for target in ExecutionTarget::ALL {
            let error = session
                .session_mut()
                .run_entry_with_limits(target, module_id, entry, vec![], limits)
                .unwrap_err();
            assert_eq!(error.kind(), expected);
            assert!(error.is_poisoning());
        }
    }
}

#[cfg_attr(not(target_arch = "wasm32"), test)]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mir_execution_targets_agree_on_call_depth_boundary() {
    let mut session = TestSession::new();
    // Compare the boundary, not just the eventual failure of an infinite recursion. Both backends
    // use optimized MIR so optimizer-induced differences in check placement do not obscure it.
    session
        .session_mut()
        .set_mir_optimization(ferlium::MirOptimization::Enabled);
    let module_id = session
        .compile("fn descend(n: int) -> int { if n == 0 { 0 } else { 1 + descend(n - 1) } }")
        .module_id;
    let entry = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("descend"))
        .unwrap();
    let limits = ReferenceInterpreterLimits::default().with_call_depth_limit(4);
    let mut saw_success = false;
    let mut saw_limit = false;
    for depth in 0..6 {
        let outcomes = [ExecutionTarget::Mir, ExecutionTarget::PhysicalMir].map(|target| {
            session
                .session_mut()
                .run_entry_with_limits(target, module_id, entry, vec![int_value(depth)], limits)
                .map(|value| {
                    let result = *value.as_primitive_ty::<isize>().unwrap();
                    value.discard_storage();
                    result
                })
                .map_err(|error| error.kind())
        });
        assert_eq!(outcomes[0], outcomes[1], "recursive input {depth}");
        saw_success |= outcomes[0].is_ok();
        saw_limit |= matches!(
            outcomes[0],
            Err(RuntimeErrorKind::SandboxViolation(
                SandboxViolationKind::CallDepthLimitExceeded { limit: 4 }
            ))
        );
    }
    assert!(saw_success && saw_limit);
}

#[test]
fn execution_targets_use_configured_limits() {
    let mut session = TestSession::new();
    let output = session.compile("fn recover() -> int { 40 + 2 } loop {}");
    let entry = output.expr.expect("test source should have an expression");
    let recovery_entry = session
        .session()
        .expect_fresh_module(output.module_id)
        .get_local_function_id(ustr::ustr("recover"))
        .expect("test source should define a recovery function");
    let limits = ReferenceInterpreterLimits::default().with_fuel_limit(Some(0));

    for target in ExecutionTarget::ALL {
        let error = session
            .session_mut()
            .run_entry_with_limits(target, output.module_id, entry, vec![], limits)
            .expect_err("execution must consume the configured fuel");
        assert_eq!(
            error.kind(),
            RuntimeErrorKind::SandboxViolation(SandboxViolationKind::FuelExhausted)
        );

        // CompilerSession owns compiled artifacts, not one mutable executor generation. Interactive
        // front ends can therefore report a poisoned run and create a fresh executor for the next
        // evaluation without rebuilding the compiler session.
        assert_val_eq!(
            session
                .session_mut()
                .run_entry(target, output.module_id, recovery_entry, vec![])
                .expect("a fresh execution after a sandbox violation should succeed"),
            int(42)
        );
    }
}

#[test]
fn sandbox_violation_during_source_failure_cleanup_retains_both_causes() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
                struct Bomb(int)

                impl Value for Bomb {
                    fn eq(left: Bomb, right: Bomb) -> bool { left.0 == right.0 }
                    fn to_string(value: Bomb) -> string { to_string(value.0) }
                    fn hash(value: Bomb, state: &mut hasher) { hash(value.0, state) }
                    fn clone(source: Bomb) -> Bomb { Bomb(source.0) }
                    fn drop(target: &mut Bomb) { loop {} }
                }

                fn main() -> int {
                    let bomb = Bomb(0);
                    idiv(1, 0)
                }

                fn captured() -> int {
                    let bomb = Bomb(0);
                    let f = || idiv(1, bomb.0);
                    f()
                }

                fn outer() -> int {
                    main()
                }
            "#;
    let module_id = session.compile(source).module_id;
    let limits = ReferenceInterpreterLimits::default().with_fuel_limit(Some(0));
    let outer_call = source.find("    main()").unwrap() + 4;

    for name in ["main", "captured", "outer"] {
        let entry = session
            .session()
            .expect_fresh_module(module_id)
            .get_local_function_id(name.into())
            .unwrap();
        for target in ExecutionTarget::REFERENCE {
            let error = session
                .session_mut()
                .run_entry_with_limits(target, module_id, entry, vec![], limits)
                .expect_err("the source failure's cleanup must exhaust fuel");
            let violation = error
                .sandbox_violation()
                .expect("cleanup fuel exhaustion must be a sandbox violation");
            assert_eq!(violation.kind(), SandboxViolationKind::FuelExhausted);
            let interrupted = violation
                .interrupted_source_failure()
                .expect("the interrupted source failure must be retained");
            assert_eq!(interrupted.kind(), SourceFailureKind::DivisionByZero);
            // The callers above the point where the two failures met belong to both. Only HIR
            // gives a poisoning error its callers' frames.
            if name == "outer" && target == ExecutionTarget::Hir {
                for trace in [violation.backtrace(), interrupted.backtrace()] {
                    let sites: Vec<_> = trace
                        .iter()
                        .map(|frame| frame.call_site().start_usize())
                        .collect();
                    assert!(
                        sites.contains(&outer_call),
                        "{sites:?} lacks the call at {outer_call}"
                    );
                }
            }
        }
    }
}

fn assert_fuel_violation_during_cleanup(
    session: &mut TestSession,
    source: &str,
    expected_drop_log: isize,
) {
    let limits = ReferenceInterpreterLimits::default().with_fuel_limit(Some(0));

    for target in ExecutionTarget::REFERENCE {
        session
            .run("testing::reset_tracked_drops()")
            .discard_storage();
        let module_id = session.compile(source).module_id;
        let main_id = session
            .session()
            .expect_fresh_module(module_id)
            .get_local_function_id(ustr::ustr("main"))
            .expect("test source should define `main`");
        let error = session
            .session_mut()
            .run_entry_with_limits(target, module_id, main_id, vec![], limits)
            .expect_err("cleanup must exhaust fuel");
        assert_eq!(
            error.kind(),
            RuntimeErrorKind::SandboxViolation(SandboxViolationKind::FuelExhausted)
        );
        assert_val_eq!(
            session.run("testing::tracked_drop_log()"),
            int(expected_drop_log)
        );
    }
}

#[test]
fn sandbox_violation_during_inline_return_cleanup_reclaims_storage() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_fuel_violation_during_cleanup(
        &mut session,
        r#"
            struct Probe(int)
            struct Bomb(int)

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
                fn to_string(value: Probe) -> string { to_string(value.0) }
                fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
                fn clone(source: Probe) -> Probe { Probe(source.0) }
                fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
            }

            impl Value for Bomb {
                fn eq(left: Bomb, right: Bomb) -> bool { left.0 == right.0 }
                fn to_string(value: Bomb) -> string { to_string(value.0) }
                fn hash(value: Bomb, state: &mut hasher) { hash(value.0, state) }
                fn clone(source: Bomb) -> Bomb { Bomb(source.0) }
                fn drop(target: &mut Bomb) {
                    testing::record_tracked_drop(target.0);
                    loop {}
                }
            }

            fn main() {
                let outer = Probe(9);
                {
                    let bomb = Bomb(1);
                    return ();
                }
            }
        "#,
        1,
    );
}

#[test]
fn sandbox_violation_during_assignment_drop_reclaims_storage() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_fuel_violation_during_cleanup(
        &mut session,
        r#"
            struct Bomb(int)

            impl Value for Bomb {
                fn eq(left: Bomb, right: Bomb) -> bool { left.0 == right.0 }
                fn to_string(value: Bomb) -> string { to_string(value.0) }
                fn hash(value: Bomb, state: &mut hasher) { hash(value.0, state) }
                fn clone(source: Bomb) -> Bomb { Bomb(source.0) }
                fn drop(target: &mut Bomb) {
                    testing::record_tracked_drop(target.0);
                    loop {}
                }
            }

            fn main() {
                let mut value = Bomb(1);
                value = Bomb(2);
            }
        "#,
        1,
    );
}

/// Print the elaborated HIR of `src` for parameter-passing experiments.
/// Run with: `cargo nextest run hir_param --no-capture`
fn _print_param_hir(label: &str, src: &str) {
    let mut session = TestSession::new();
    let module_id = session.compile(src).module_id;
    let module = session.session().expect_fresh_module(module_id);
    let hir = module
        .format_with(&ShowModuleWithOptions::new(
            session.session().modules(),
            true,
            false,
        ))
        .to_string();
    println!("\n=== {label} ===\n--- source ---\n{src}\n--- hir ---\n{hir}");
    println!("--- locals ---");
    for name in module.own_symbols() {
        if let Some(f) = module.get_function(name) {
            println!("fn {name} ({} locals):", f.locals.len());
            for (i, l) in f.locals.iter().enumerate() {
                println!(
                    "  local {i}: name={:?} slot={:?} mut={:?} storage={:?} clone={:?} assign_mode={:?}",
                    l.name.0, l.slot, l.mut_ty, l.storage, l.clone, l.assignment_mode
                );
            }
        }
    }
}

#[test]
fn simple_functions() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn t(x: int) {x}"),
        r#"fn t(%p0: @arg value int) -> int:
  b0:
    ret %p0
"#,
    );
}

#[test]
fn call_functions() {
    let mut session = TestSession::new();

    assert_eq_sans_flake!(
        session.emit_mir("fn a0(x: int) { x + 1 }"),
        r#"fn a0(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %r0)
    ret %r1
"#
    );

    assert_eq_sans_flake!(
        session.emit_mir("fn a0(x: int) { let y: int = 2 * x; y }"),
        r#"fn a0(%p0: @arg value int) -> int:
  @c0: int = 2
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::mul#impl:a3604103(%r0, %p0)
    ret %r1
"#
    );
}

#[test]
fn match_case_functions() {
    let mut session = TestSession::new();

    assert_eq_sans_flake!(
        session.emit_mir("fn a0(x:int) {if true {x} else {2}}"),
        r#"fn a0(%p0: @arg value int) -> int:
  @c0: bool = true
  @c1: int = 2
  b0:
    condbr @c0, b1, b2
  b1:
    ret %p0
  b2:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r0
"#
    );

    assert_eq_sans_flake!(
        session.emit_mir("fn a0(x:int) {match x { 0 => x, 1 => x - 1, _ => -1 }}"),
        r#"fn a0(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: bool = comp_eq %p0 0
    condbr %r0, b1, b2
  b1:
    ret %p0
  b2:
    %r1: bool = comp_eq %p0 1
    condbr %r1, b3, b4
  b3:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r3: int = call std::Num<std::int>::sub#impl:6eee9827(%p0, %r2)
    ret %r3
  b4:
    %r4: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r5: int = call std::Num<std::int>::neg#impl:6b873453(%r4)
    ret %r5
"#
    );
}

/// A variant scrutinee becomes the opaque `tag` that `extract_tag` produces, and one semantic
/// switch dispatches on its symbolic cases without allocating tag storage or comparison heads.
#[test]
fn variant_match_switches_on_the_tag_register() {
    let mut session = TestSession::new();

    assert_eq_sans_flake!(
        session
            .emit_mir("fn a0(x: None | Some (int)) -> int { match x { None => 0, Some(v) => v } }"),
        r#"fn a0(%p0: @arg let Option<int>) -> int:
  @c0: int = 0
  b0:
    %r0: tag = extract_tag %p0
    switch_variant %r0 [None => b1] default b2
  b1:
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r1
  b2:
    %r2: place (int,) = variant_payload from %p0
    %r3: place int = subfield @c0 from %r2
    %r4: int = load %r3
    ret %r4
"#
    );
}

#[test]
fn forwarded_local_variant_dispatch_agrees_across_execution_modes() {
    let mut session = TestSession::new();
    session.assert_run_value_eq(
        r#"
            fn choose(flag: bool, value: int) {
                if flag { Some(value) } else { None }
            }
            fn consume(flag: bool, value: int) -> int {
                match choose(flag, value) { Some(v) => v + 1, _ => 0 }
            }
            (consume(true, 41), consume(false, 41))
        "#,
        expected_tuple([int(42), int(0)]),
    );
}

#[test]
fn retained_managed_variant_dispatch_agrees_across_execution_modes() {
    let mut session = TestSession::new();
    session.assert_run_value_eq(
        r#"
            fn choose(flag: bool, value: string) {
                if flag { Some(value) } else { None }
            }
            fn consume(flag: bool, value: string) -> int {
                match choose(flag, value) { Some(v) => string_byte_len(v), _ => 0 }
            }
            (consume(true, "abc"), consume(false, "abc"))
        "#,
        expected_tuple([int(3), int(0)]),
    );
}

#[test]
fn generic_variant_payload_layout_evidence_reaches_mir() {
    let mut session = TestSession::new();
    let out = session.emit_mir(
        r#"
        fn wrap(x) { Some(x) }
        fn unwrap_or(x, fallback) {
            match x {
                Some(value) => value,
                _ => fallback,
            }
        }
        (wrap(1), unwrap_or(Some(2), 3))
        "#,
    );

    assert!(
        out.lines().any(|line| {
            line.contains("variant Some storage via") && line.contains("layout via")
        }),
        "generic variant construction lost storage or Value<B> evidence:\n{out}"
    );
    assert!(
        out.lines()
            .any(|line| line.contains("variant_payload from") && line.contains(" via ")),
        "generic variant payload projection lost Value<B> evidence:\n{out}"
    );
}

#[test]
fn user_function_call() {
    let mut sessions = TestSession::new();

    assert_eq_sans_flake!(
        sessions.emit_mir("fn a0(x: int) { a0(x) }"),
        r#"fn a0(%p0: @arg value int, %p1: @ret never):
  b0:
    check_call_depth
    call <test>::a0(%p0, %p1)
    ret
"#
    )
}

#[test]
fn mir_call_depth_limit_stops_recursive_execution() {
    let mut session = TestSession::new();
    let error = run_mir_with_limits(
        &mut session,
        "fn recurse() { recurse() } fn main() { recurse() }",
        4,
        None,
    )
    .expect_err("recursive MIR execution must reach the configured call-depth limit");
    assert_eq!(
        error.kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::CallDepthLimitExceeded {
            limit: 4
        })
    );
}

#[test]
fn mir_environment_cell_limit_stops_allocation_and_leaves_session_usable() {
    let mut session = TestSession::new();
    let module_id = session
        .compile(
            "fn inc(v: &mut int) { v = v + 1 } fn main() -> int { let mut x: int = 1; inc(x); x }",
        )
        .module_id;
    let main_id = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("main"))
        .expect("test source must define `fn main`");
    let limits = ReferenceInterpreterLimits::default().with_environment_cell_limit(1);
    prepare_mir(&mut session, module_id);
    let mut interpreter = Interpreter::with_limits(module_id, session.session(), limits);
    let error = interpreter
        .run_main(module_id, main_id)
        .expect_err("MIR allocation must respect the configured environment cell limit");
    assert_eq!(
        error.kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::EnvironmentCellLimitExceeded {
            limit: 1
        })
    );
    assert!(interpreter.is_poisoned());
    assert_eq!(
        interpreter
            .run_main(module_id, main_id)
            .expect_err("a poisoned interpreter must reject re-entry")
            .kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::EnvironmentCellLimitExceeded {
            limit: 1
        })
    );

    let mut interpreter = Interpreter::new(module_id, session.session());
    assert_val_eq!(interpreter.run_main(module_id, main_id).unwrap(), int(2));
}

#[test]
fn sandbox_violation_during_closure_environment_drop_reclaims_the_temporary() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let module_id = session
        .compile(
            r#"
                fn keep_place(value: &mut int) {}
                struct Bomb(string)

                impl Value for Bomb {
                    fn eq(left: Bomb, right: Bomb) -> bool { left.0 == right.0 }
                    fn to_string(value: Bomb) -> string { to_string(value.0) }
                    fn hash(value: Bomb, state: &mut hasher) { hash(value.0, state) }
                    fn clone(source: Bomb) -> Bomb { Bomb(source.0) }
                    fn drop(target: &mut Bomb) {
                        let mut a00 = 0; let mut a01 = 0; let mut a02 = 0; let mut a03 = 0;
                        let mut a04 = 0; let mut a05 = 0; let mut a06 = 0; let mut a07 = 0;
                        let mut a08 = 0; let mut a09 = 0; let mut a10 = 0; let mut a11 = 0;
                        let mut a12 = 0; let mut a13 = 0; let mut a14 = 0; let mut a15 = 0;
                        keep_place(a00); keep_place(a01); keep_place(a02); keep_place(a03);
                        keep_place(a04); keep_place(a05); keep_place(a06); keep_place(a07);
                        keep_place(a08); keep_place(a09); keep_place(a10); keep_place(a11);
                        keep_place(a12); keep_place(a13); keep_place(a14); keep_place(a15);
                    }
                }

                fn main() {
                    let bomb = Bomb("owns a heap string");
                    let f = || bomb.0;
                    f()
                }
            "#,
        )
        .module_id;
    let main_id = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("main"))
        .expect("test source should define `main`");
    prepare_mir(&mut session, module_id);

    // Sweep this implementation-detail limit to reach the cloned closure environment's drop.
    // A regression used to leave its resource-owning temporary live when the drop was cancelled,
    // causing native stack reclamation to panic in debug builds. Poisoning must instead reclaim
    // the backing storage without invoking further Ferlium cleanup.
    let mut observed_violation = false;
    for limit in 8..64 {
        let limits = ReferenceInterpreterLimits::default().with_environment_cell_limit(limit);
        let mut interpreter = Interpreter::with_limits(module_id, session.session(), limits);
        match interpreter.run_main(module_id, main_id) {
            Ok(value) => value.discard_storage(),
            Err(error) => {
                if matches!(
                    error.kind(),
                    RuntimeErrorKind::SandboxViolation(
                        SandboxViolationKind::EnvironmentCellLimitExceeded { .. }
                    )
                ) {
                    assert!(interpreter.is_poisoned());
                    observed_violation = true;
                }
            }
        }
    }
    assert!(
        observed_violation,
        "the swept limits should violate the environment-cell quota"
    );
}

#[test]
fn mir_completed_recursive_frames_reclaim_storage() {
    let mut session = TestSession::new();
    let source = r#"
        fn fibonacci(n: int) -> int {
            if n <= 1 { n } else { fibonacci(n - 1) + fibonacci(n - 2) }
        }

        fn main() -> int { fibonacci(20) }
    "#;

    assert_val_eq!(
        run_mir_with_limits(&mut session, source, 128, None).unwrap(),
        int(6765),
    );
}

#[test]
fn reused_mir_interpreter_reclaims_dropped_frames() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
        struct Probe(int)

        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(source.0) }
            fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
        }

        fn fibonacci(n: int) -> int {
            if n <= 1 { n } else { fibonacci(n - 1) + fibonacci(n - 2) }
        }

        fn main() -> int {
            testing::reset_tracked_drops();
            let owned = Probe(7);
            fibonacci(16)
        }
    "#;
    let module_id = session.compile(source).module_id;
    let main_id = session
        .session()
        .expect_fresh_module(module_id)
        .get_local_function_id(ustr::ustr("main"))
        .expect("test source must define `fn main`");
    prepare_mir(&mut session, module_id);
    let mut interpreter = Interpreter::new(module_id, session.session());

    for _ in 0..3 {
        let value = interpreter.run_main(module_id, main_id).unwrap();
        assert_val_eq!(value, int(987));
    }
    drop(interpreter);
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
fn load_place() {
    let mut session = TestSession::new();

    let src = "fn add() {
      let k: int = 1;
      let r = k + 3;

      r
    }
    ";

    // Print the HIR (with details, like `--print-std-full`).
    let module_id = session.compile(src).module_id;
    let module = session.session().expect_fresh_module(module_id);
    let hir = module
        .format_with(&ShowModuleWithOptions::new(
            session.session().modules(),
            true,
            false,
        ))
        .to_string();

    // let mir = session.emit_mir(src);
    println!("\n=== source ===\n{src}\n=== hir ===\n{hir}");
}

#[test]
fn use_mutable_arg() {
    let mut session = TestSession::new();

    let src = "
    ";

    // Print the HIR (with details, like `--print-std-full`).
    let module_id = session.compile(src).module_id;
    let module = session.session().expect_fresh_module(module_id);
    let hir = module
        .format_with(&ShowModuleWithOptions::new(
            session.session().modules(),
            true,
            false,
        ))
        .to_string();

    // let mir = session.emit_mir(src);
    println!("\n=== source ===\n{src}\n=== hir ===\n{hir}");
}

#[test]
fn factorial() {
    let mut sessions = TestSession::new();

    assert_eq_sans_flake!(
        sessions.emit_mir("fn factorial(x: int) {if x > 1 {x * factorial(x - 1)} else {1}}"),
        r#"fn factorial(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    check_call_depth
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: bool = call std::Ord<std::int>::gt#impl:e18c78bb(%p0, %r0)
    condbr %r1, b1, b2
  b1:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r3: int = call std::Num<std::int>::sub#impl:6eee9827(%p0, %r2)
    %r4: int = call <test>::factorial(%r3)
    %r5: int = call std::Num<std::int>::mul#impl:a3604103(%p0, %r4)
    ret %r5
  b2:
    %r6: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r6
"#
    );
}

#[test]
fn place_call_into_alias_local_branch() {
    // A `let` alias initialized from a non-place expression (an `if` over place calls) aliases a
    // materialized temporary: each branch copies its element value into the temporary, and the
    // alias reads through it.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: [int]) -> int { let x = if true { a[6] } else { a[4] }; x }"),
        r#"fn f(%p0: @arg let [int], %p1: @ret int):
  @c0: bool = true
  @c1: int = 6
  @c2: int = 4
  b0:
    %r0: place int = alloca int
    condbr @c0, b1, b2
  b1:
    %r1: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c1, %r1) -> b4 error b5
  b2:
    %r3: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c2, %r3) -> b6 error b5
  b3:
    move %r0 to %p1
    ret
  b4:
    %r2: *int = load %r1
    memcpy %r2 to %r0
    br b3
  b5:
    propagate_error
  b6:
    %r4: *int = load %r3
    memcpy %r4 to %r0
    br b3
"#,
    );
}

#[test]
fn iter1_multi_param_value() {
    // Two `int` params arrive as values; raw MIR stores each into a local the body reads.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int, y: int) { x + y }"),
        r#"fn f(%p0: @arg value int, %p1: @arg value int) -> int:
  b0:
    %r0: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %p1)
    ret %r0
"#,
    );
}

#[test]
fn iter1_mut_local_copy() {
    // `mut x` = mutable LOCAL COPY (Owned, slot 1) seeded from the by-value param (%p0). Within
    // a block, raw MIR names the mutable scalar's current value directly, so the copy needs no
    // `alloca`. Caller is NOT affected (value semantics).
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn add_one(mut x: int) -> int { x = x + 1; x }"),
        r#"fn add_one(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %r0)
    ret %r1
"#,
    );
}

#[test]
fn iter1_let_mut_move_return() {
    // `let mut y = x` -> Owned local initialized by a trivial-copy clone of the by-value param;
    // tail `y` is a `TakeLocalValue(MoveOwned)` of its current value, without storage, and no
    // drop (drop is Skip for int anyway).
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { let mut y = x; y = y + 1; y }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %r0)
    ret %r1
"#,
    );
}

/// A subscript named where it is used, of which the access is known only once types are solved,
/// is called directly, and so is the indexing of an array.
#[test]
fn an_access_known_late_calls_its_member_directly() {
    for (prelude, place, member) in [
        ("", "a[0]", "std::array_index"),
        (
            "subscript first(a: &access [int]) -> int { ref mut { return a[0] } }",
            "a->[first]",
            "<test>::first",
        ),
    ] {
        for (access, function) in [("ref", "|v| v + 1"), ("mut", "|v| { v += 1; }")] {
            let mut session = TestSession::new();
            session.allow_experimental();
            let mir = session.emit_mir(&format!(
                "{prelude} fn r(a: &mut [int]) {{ let f = {function}; f({place}); }}"
            ));
            let call = format!("call {member}::{access}#");
            assert!(mir.contains(&call), "{place} must call {call}:\n{mir}");
            for indirect in ["build_subscript", "subscript_member"] {
                assert!(!mir.contains(indirect), "{place} uses {indirect}:\n{mir}");
            }
        }
    }
}

#[test]
fn array_index_read() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn r(a: [bool]) -> int { if a[0] { 1 } else { 2 } }"),
        r#"fn r(%p0: @arg let [bool], %p1: @ret int):
  @c0: int = 0
  @c1: int = 1
  @c2: int = 2
  b0:
    %r0: place *bool = alloca_place bool
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::bool>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *bool = load %r0
    %r2: bool = load %r1
    condbr %r2, b3, b4
  b2:
    propagate_error
  b3:
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    store %r3 to %p1
    br b5
  b4:
    %r4: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c2)
    store %r4 to %p1
    br b5
  b5:
    ret
"#,
    );
}

#[test]
fn array_index_assign() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn s(a: &mut [bool]) { a[1] = true; }"),
        r#"fn s(%p0: @arg &mut [bool]) no_value:
  @c0: int = 1
  @c1: bool = true
  b0:
    %r0: place *bool = alloca_place bool
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::bool>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *bool = load %r0
    store @c1 to %r1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn place_call_returned_as_value() {
    // A place-returning call in value position must resolve the place and copy the value out;
    // the value destination (here the return out-pointer) must NOT be passed as the place
    // out-slot of the call.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn first(a: [int]) -> int { a[0] }"),
        r#"fn first(%p0: @arg let [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    memcpy %r1 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn place_call_into_owned_local() {
    // A place-returning call initializing an owned (`let mut`) local reads the element value;
    // the local must hold the value, not the element address.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: [int]) -> int { let mut x = a[0]; x = x + 1; x }"),
        r#"fn f(%p0: @arg let [int], %p1: @ret int):
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    %r2: int = load %r1
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    %r4: int = call std::Num<std::int>::add#impl:7665d3ee(%r2, %r3)
    store %r4 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

/// A pair of enums holding a recursive one, compared after a generic call and matched: splitting a
/// local product that owns managed storage can leave another to split, so the managed split goes
/// on until none is left. The semantic normalization checks, with debug assertions, that it left
/// no work; `a_field_kept_whole_splits_once_a_local_of_its_own` checks the split itself.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_products_split_until_none_is_left() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc::indoc! { r#"
            fn same<X>(x: X) -> X { x }
            enum L { C(L), N(int) }
            enum E { A(L), B }
            fn f() -> int {
                let e = E::A(L::N(1));
                let v = (e, e);
                if same(v) == v and (match e { A(x) => 1, B => 1 }) == 1 {
                    1
                } else {
                    0
                }
            }
            f()
        "# }),
        int(1)
    );
}

#[test]
fn place_call_discarded() {
    // A discarded place-returning call still lowers (for its effects),
    // writing the place into a throwaway `alloca_place`.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: [int]) { a[0]; }"),
        r#"fn f(%p0: @arg let [int]) no_value:
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    %r2: int = load %r1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn nested_place_call() {
    // A place-returning call whose base is itself a place-returning call chains the loaded
    // place pointers.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        source_mir(session.emit_mir("fn f(a: [[int]]) -> int { a[0][1] }")),
        r#"fn f(%p0: @arg let [[int]], %p1: @ret int):
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place *[int] = alloca_place [int]
    invoke call std::array_index::ref#subscript:88fcbda4(dict(<test>::std::Value<[std::int]>; captures: [dict(std::Value<std::int>)]), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *[int] = load %r0
    %r2: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %r1, @c1, %r2) -> b3 error b2
  b2:
    propagate_error
  b3:
    %r3: *int = load %r2
    memcpy %r3 to %p1
    ret
"#,
    );
}

#[test]
fn place_call_as_let_argument() {
    // A place-returning call passed as a `Let` argument forwards the loaded place
    // pointer directly, with no copy.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        source_mir(session.emit_mir("fn g(s: [int]) { } fn f(a: [[int]]) { g(a[0]) }")),
        r#"fn f(%p0: @arg let [[int]]) no_value:
  @c0: int = 0
  b0:
    %r0: place *[int] = alloca_place [int]
    invoke call std::array_index::ref#subscript:88fcbda4(dict(<test>::std::Value<[std::int]>; captures: [dict(std::Value<std::int>)]), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *[int] = load %r0
    call no_value <test>::g(%r1)
    ret
  b2:
    propagate_error

fn g(%p0: @arg let [int]) no_value:
  b0:
    ret
"#,
    );
}

#[test]
fn place_call_as_mutable_ref_argument() {
    // A place-returning call passed as a mutable-reference argument forwards the loaded place
    // pointer directly, with no copy.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        source_mir(session.emit_mir("fn g(s: &mut [int]) { } fn f(a: &mut [[int]]) { g(a[0]) }")),
        r#"fn f(%p0: @arg &mut [[int]]) no_value:
  @c0: int = 0
  b0:
    %r0: place *[int] = alloca_place [int]
    invoke call std::array_index::mut#subscript:55c66099(dict(<test>::std::Value<[std::int]>; captures: [dict(std::Value<std::int>)]), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *[int] = load %r0
    call no_value <test>::g(%r1)
    ret
  b2:
    propagate_error

fn g(%p0: @arg &mut [int]) no_value:
  b0:
    ret
"#,
    );
}

#[test]
fn projection_of_place_call() {
    // A projection rooted in a place-returning call projects out of the loaded place pointer.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        source_mir(session.emit_mir("fn f(a: [(int, bool)]) -> bool { a[0].1 }")),
        r#"fn f(%p0: @arg let [(int, bool)], %p1: @ret bool):
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place *(int, bool) = alloca_place (int, bool)
    invoke call std::array_index::ref#subscript:88fcbda4(dict(<test>::std::Value<(std::int, std::bool)>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *(int, bool) = load %r0
    %r2: place bool = subfield @c1 from %r1
    memcpy %r2 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn place_call_value_in_branches() {
    // Each branch resolves its own place and copies the value into the shared destination.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: [int], c: bool) -> int { if c { a[0] } else { a[1] } }"),
        r#"fn f(%p0: @arg let [int], %p1: @arg value bool, %p2: @ret int):
  @c0: int = 0
  @c1: int = 1
  b0:
    condbr %p1, b1, b2
  b1:
    %r0: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c0, %r0) -> b4 error b5
  b2:
    %r2: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c1, %r2) -> b6 error b5
  b3:
    ret
  b4:
    %r1: *int = load %r0
    memcpy %r1 to %p2
    br b3
  b5:
    propagate_error
  b6:
    %r3: *int = load %r2
    memcpy %r3 to %p2
    br b3
"#,
    );
}

#[test]
fn place_call_into_alias_local() {
    // `let x = a[0]` binds the immutable scalar `x` to the element's value, read once through
    // the place the subscript yields; returning `x` stores that value, with no cell for `x`.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: [int]) -> int { let x = a[0]; x }"),
        r#"fn f(%p0: @arg let [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    %r2: int = load %r1
    store %r2 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn iter1_apply() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { f(x) }"),
        r#"fn f(%p0: @arg value int, %p1: @ret never):
  b0:
    check_call_depth
    call <test>::f(%p0, %p1)
    ret
"#,
    );
}
#[test]
fn let_param_non_trivial() {
    // A concrete non-`TrivialCopy` parameter (`string`) uses the `Let` convention. In this
    // storage-explicit MIR form the parameter is a place, not a by-value register.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(s: string) { }"),
        r#"fn f(%p0: @arg let string) no_value:
  b0:
    ret
"#,
    );
}

#[test]
fn let_param_generic() {
    // A generic parameter uses the `Let` convention regardless of any later concrete
    // instantiation, giving the polymorphic function one stable convention.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x) { }"),
        r#"fn f(%p0: @arg let A, %p1: @ret ()):
  @c0: () = ()
  b0:
    store @c0 to %p1
    ret
"#,
    );
}

#[test]
fn let_argument_forwards_existing_place() {
    // A `Let` argument that already denotes the required snapshot forwards its place directly,
    // with no additional copy or materialized temporary.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn u(s: string) { } fn caller(s: string) { u(s) }"),
        r#"fn caller(%p0: @arg let string) no_value:
  b0:
    call no_value <test>::u(%p0)
    ret

fn u(%p0: @arg let string) no_value:
  b0:
    ret
"#,
    );
}

#[test]
fn recursive_trivial_copy_call_uses_let_convention() {
    // `TrivialCopy` affects how snapshots are produced, not the high-level argument convention.
    // The call passes the value it reads from the owned local under `Let`.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir(
            r#"
            fn f(a: int) {
                let n = 1;
                f(n)
            }
        "#
        ),
        r#"fn f(%p0: @arg value int, %p1: @ret never):
  @c0: int = 1
  b0:
    check_call_depth
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    call <test>::f(%r0, %p1)
    ret
"#,
    );
}

#[test]
fn trivial_copy_call_uses_let_convention() {
    // `TrivialCopy` determines snapshot construction, not the call convention. The `int`
    // parameter arrives as a value, which raw MIR stores into a local; the call reads the local.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: int) { f(a) }"),
        r#"fn f(%p0: @arg value int, %p1: @ret never):
  b0:
    check_call_depth
    call <test>::f(%p0, %p1)
    ret
"#,
    );
}

#[test]
fn call_mutable_reference_argument_passes_owned_local_place() {
    // A `&mut` argument backed by an owned local forwards the local's `alloca` place so the callee
    // mutates the caller's storage.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir(
            r#"
        fn callee(m: &mut int) { }
        fn caller() {
            let mut m = 0;
            callee(m)
        }
        "#
        ),
        r#"fn callee(%p0: @arg &mut int) no_value:
  b0:
    ret

fn caller() no_value:
  @c0: int = 0
  b0:
    %r0: place int = alloca int
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    store %r1 to %r0
    call no_value <test>::callee(%r0)
    ret
"#,
    );
}

#[test]
fn call_passes_all_argument_conventions() {
    // A single call covers both semantic argument conventions:
    //   `a: int`       (`Let`)        -> the value of the materialized `from_int(1)` snapshot;
    //   `m: &mut int`  (`MutableRef`) -> the owned local's `alloca` place;
    //   `s: string`    (`Let`)        -> the incoming immutable place, forwarded directly.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir(
            r#"
            fn callee(a: int, m: &mut int, s: string) { }
            fn caller(s: string) {
                let mut m = 0;
                callee(1, m, s)
            }
            "#,
        ),
        r#"fn callee(%p0: @arg value int, %p1: @arg &mut int, %p2: @arg let string) no_value:
  b0:
    ret

fn caller(%p0: @arg let string) no_value:
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place int = alloca int
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    store %r1 to %r0
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    call no_value <test>::callee(%r2, %r0, %p0)
    ret
"#,
    );
}

#[test]
fn mutable_reference_parameter() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: &mut int) { x = 2; }"),
        r#"fn f(%p0: @arg &mut int) no_value:
  @c0: int = 2
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    store %r0 to %p0
    ret
"#,
    );
}

#[test]
fn generic_apply() {
    let mut session = TestSession::new();
    // There is a dynamic stack allocation due to the conversion of the int 2 to A.
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x) { x * 2 }"),
        r#"fn f(%p0: @extra ((A, A) -> A, (A, A) -> A, (A, A) -> A, (A) -> A, (A) -> A, (A) -> A, (int) -> A), %p1: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p2: @arg let A, %p3: @ret A):
  @c0: int = 2
  b0:
    %r0: place A = alloca A using %p1
    check_call_depth
    %r1: place ((A, A) -> A) = dict_entry 2 from %p0
    %r2: place ((int) -> A) = dict_entry 6 from %p0
    call %r2(@c0, %r0)
    call %r1(%p2, %r0, %p3)
    %r3: place ((&mut A) -> ()) = dict_entry 4 from %p1
    drop A %r0 via %r3
    ret
"#,
    );
}

#[test]
fn dynamic_apply() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn apply_fn(f, x: int) { f(x) }"),
        r#"fn apply_fn(%p0: @arg let (int) -> A ! e₀, %p1: @arg value int, %p2: @ret A):
  b0:
    check_call_depth
    invoke call %p0(%p1, %p2) -> b1 error b2
  b1:
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn place_annotations_name_non_atomic_lowered_types_without_pointer_syntax() {
    let mut session = TestSession::new();
    session.allow_experimental();
    let out = session.emit_mir(
        r#"
        subscript cell(slot: &mut int) -> int { ref mut { slot } }
        fn variants(x: Left(int) | Right(bool)) {
            let y = if true { x } else { x };
            ()
        }
        fn subscripts() {
            let accessor = cell;
            ()
        }
        fn closures() {
            let closure = || 1;
            ()
        }
        "#,
    );

    assert!(out.contains("place (Left (int) | Right (bool)) = alloca Left (int) | Right (bool)"));
    assert!(out.contains(
        "place (subscript(&mut int) -> int ref mut place) = alloca subscript(&mut int) -> int ref mut place"
    ));
    assert!(out.contains("place (() -> int) = alloca () -> int"));
}

#[test]
fn symbolic_subscripts_render_fully_qualified_names() {
    let mut session = TestSession::new();
    session.allow_experimental();
    let out = session.emit_mir(
        r#"
        subscript cell(slot: &mut int) -> int { ref mut { slot } }
        fn use_named(accessor: subscript(&mut _) -> _ ref) { let mut slot = 1; slot->[accessor] }
        fn use_projection(value) { value.x }
        (use_named(cell), use_projection({ x: 1 }))
        "#,
    );

    assert!(out.contains("subscript(<test>::cell)"));
    assert!(out.contains("subscript(<test>::{ x: std::int }.x)"));
    assert!(!out.contains("subscript(m"));
}

#[test]
fn value_capturing_closure() {
    // A value-capturing closure (no hidden dictionary evidence): the captured `b` is snapshotted
    // into a temporary (`memcpy %r0 to %r3`), bundled into the closure value by `build_closure`, the
    // closure is called by borrowing its place (`call %r1`, no intervening load — so it survives
    // repeated calls and is dropped once), and dropped at scope exit through the generated
    // `Value::drop` for the closure type (whose body lowers `drop_closure_env`). The lambda body
    // receives its captured environment slot (`%p0`), a scalar `let` parameter, as a value.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn capture() -> int { let b = 1; let g = || b; g() }"),
        r#"fn $_ferlium_function_value_drop(%p0: @arg &mut A, %p1: @ret ()):
  @c0: () = ()
  b0:
    check_call_depth
    drop_closure_env %p0
    store @c0 to %p1
    ret

fn $lambda$1(%p0: @arg value int) -> int:
  b0:
    ret %p0

fn capture() -> int:
  @c0: int = 1
  b0:
    %r0: place (() -> int) = alloca () -> int
    check_call_depth
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r2: place int = alloca int
    store %r1 to %r2
    %r3: () -> int = build_closure <test>::$lambda$1(%r2, dict(<test>::std::Value<(std::int,)>))
    store %r3 to %r0
    %r4: int = call %r0()
    drop () -> int %r0 via <test>::$_ferlium_function_value_drop
    ret %r4

fn std::Value<(std::int,)>::ALIGN#impl:2b73eccb() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<(std::int,)>::SIZE#impl:ad9d7fe7() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<(std::int,)>::clone#impl:7414fc52(%p0: @arg let (int,), %p1: @ret (int,)):
  b0:
    memcpy %p0 to %p1
    ret

fn std::Value<(std::int,)>::drop#impl:d5ec4f8c(%p0: @arg &mut (int,)) no_value:
  b0:
    ret

fn std::Value<(std::int,)>::eq#impl:b00d2abd(%p0: @arg let (int,), %p1: @arg let (int,)) -> bool:
  @c0: int = 0
  @c1: bool = true
  @c2: bool = false
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    %r2: place int = subfield @c0 from %p1
    %r3: int = load %r2
    %r4: bool = call std::Value<std::int>::eq#impl:87044288(%r1, %r3)
    condbr %r4, b1, b2
  b1:
    ret @c1
  b2:
    ret @c2

fn std::Value<(std::int,)>::hash#impl:58218263(%p0: @arg let (int,), %p1: @arg &mut hasher) no_value:
  @c0: int = 0
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    call no_value std::Value<std::int>::hash#impl:bdc2934a(%r1, %p1)
    ret

fn std::Value<(std::int,)>::ne#impl:f3a9fd5c(%p0: @extra (((int,), (int,)) -> bool, ((int,)) -> string, ((int,), &mut hasher) -> (), ((int,)) -> (int,), (&mut (int,)) -> (), ((int,), (int,)) -> bool, () -> int, () -> int), %p1: @arg let (int,), %p2: @arg let (int,)) -> bool:
  b0:
    %r0: bool = call std::@Value::ne#default(%p0, %p1, %p2)
    ret %r0

fn std::Value<(std::int,)>::to_string#impl:30b07f9c(%p0: @arg let (int,), %p1: @ret string):
  @c0: std::StaticStr = "("
  @c1: int = 0
  @c2: std::StaticStr = ")"
  b0:
    %r0: place string = alloca string
    %r1: place string = alloca string
    %r2: place std::StaticStr = alloca std::StaticStr
    store @c0 to %r2
    call std::string_from_static(%r2, %r0)
    %r3: place int = subfield @c1 from %p0
    %r4: int = load %r3
    call std::Value<std::int>::to_string#impl:a5db1d9f(%r4, %r1)
    call no_value std::string_push_str(%r0, %r1)
    drop string %r1 via std::Value<std::string>::drop#impl:1d429675
    %r5: place std::StaticStr = alloca std::StaticStr
    store @c2 to %r5
    call no_value std::string_push_static_str(%r0, %r5)
    move %r0 to %p1
    ret
"#,
    );
}

// ============================================================================
// Generic handling tests
// ============================================================================

#[test]
fn generic_two_same_type_params() {
    // Two parameters of the same generic type share the same Num dictionary; the call forwards
    // both `Let` argument places and the result pointer directly without an intermediate alloca.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x, y) { x + y }"),
        r#"fn f(%p0: @extra ((A, A) -> A, (A, A) -> A, (A, A) -> A, (A) -> A, (A) -> A, (A) -> A, (int) -> A), %p1: @arg let A, %p2: @arg let A, %p3: @ret A):
  b0:
    check_call_depth
    %r0: place ((A, A) -> A) = dict_entry 0 from %p0
    call %r0(%p1, %p2, %p3)
    ret
"#,
    );
}

#[test]
fn generic_higher_order_function_param() {
    // A higher-order parameter `f: (A) -> A` uses `Let` with a function value whose generic
    // variable appears only under the function type (function-surface). The
    // call directly threads the incoming pointers with no intermediate alloca.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn apply(f: (A) -> A, x) { f(x) }"),
        r#"fn apply(%p0: @arg let (A) -> A ! e₀, %p1: @arg value A, %p2: @ret A):
  b0:
    check_call_depth
    invoke call %p0(%p1, %p2) -> b1 error b2
  b1:
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn generic_multiple_ops_reuse_witness() {
    // `x * x + x` requires two intermediate generic temporaries.  Both are allocated with
    // `alloca A using %p1`, confirming that the single Value dictionary witness (%p1) is reused
    // for every dynamic allocation of type A within the function.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x) { x * x + x }"),
        r#"fn f(%p0: @extra ((A, A) -> A, (A, A) -> A, (A, A) -> A, (A) -> A, (A) -> A, (A) -> A, (int) -> A), %p1: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p2: @arg let A, %p3: @ret A):
  b0:
    %r0: place A = alloca A using %p1
    check_call_depth
    %r1: place ((A, A) -> A) = dict_entry 0 from %p0
    %r2: place ((A, A) -> A) = dict_entry 2 from %p0
    call %r2(%p2, %p2, %r0)
    call %r1(%r0, %p2, %p3)
    %r3: place ((&mut A) -> ()) = dict_entry 4 from %p1
    drop A %r0 via %r3
    ret
"#,
    );
}

#[test]
fn generic_comparison() {
    // Comparing two generic values calls `Value::eq` projected from the Value dictionary (%p0).
    // The result is a concrete `bool`, which the call defines and the function returns as a value.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x, y) { x == y }"),
        r#"fn f(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg let A, %p2: @arg let A) -> bool:
  b0:
    check_call_depth
    %r0: place ((A, A) -> bool) = dict_entry 0 from %p0
    %r1: bool = call %r0(%p1, %p2)
    ret %r1
"#,
    );
}

// ============================================================================
// Copy and Move Tests
// ============================================================================

#[test]
fn copy_int() {
    // Copying an int (TrivialCopy) - should use trivial copy, not call clone
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { let y = x; y + 1 }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %r0)
    ret %r1
"#,
    );
}

#[test]
fn construct_struct() {
    // Copying an int (TrivialCopy) - should use trivial copy, not call clone
    let mut session = TestSession::new();
    let mir = session.emit_mir(
        "struct A{ x: int, y: int }\
        \
        struct Wrapper { left: A, right: A }\
        \
        fn make_a() -> A {\
          A { x: 1, y: 2 }\
        }\
        \
        fn make_wrapper() -> Wrapper {\
          Wrapper { left: make_a(), right: make_a() }\
        }",
    );

    assert_eq_sans_flake!(
        mir,
        r#"fn make_a(%p0: @ret A):
  @c0: int = 0
  @c1: int = 1
  @c2: int = 2
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    store %r1 to %r0
    %r2: place int = subfield @c1 from %p0
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c2)
    store %r3 to %r2
    ret

fn make_wrapper(%p0: @ret Wrapper):
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place A = subfield @c0 from %p0
    call <test>::make_a(%r0)
    %r1: place A = subfield @c1 from %p0
    call <test>::make_a(%r1)
    ret

fn std::Value<<test>::A>::ALIGN#impl:b9fa7ef7() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<<test>::A>::SIZE#impl:b6651763() -> int:
  @c0: int = 16
  b0:
    ret @c0

fn std::Value<<test>::A>::clone#impl:3b26fee6(%p0: @arg let A, %p1: @ret A):
  b0:
    memcpy %p0 to %p1
    ret

fn std::Value<<test>::A>::drop#impl:e48f46c8(%p0: @arg &mut A) no_value:
  b0:
    ret

fn std::Value<<test>::A>::eq#impl:601557a9(%p0: @arg let A, %p1: @arg let A) -> bool:
  @c0: int = 0
  @c1: int = 1
  @c2: bool = true
  @c3: bool = false
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    %r2: place int = subfield @c0 from %p1
    %r3: int = load %r2
    %r4: bool = call std::Value<std::int>::eq#impl:87044288(%r1, %r3)
    condbr %r4, b1, b2
  b1:
    %r5: place int = subfield @c1 from %p0
    %r6: int = load %r5
    %r7: place int = subfield @c1 from %p1
    %r8: int = load %r7
    %r9: bool = call std::Value<std::int>::eq#impl:87044288(%r6, %r8)
    condbr %r9, b3, b4
  b2:
    ret @c3
  b3:
    ret @c2
  b4:
    ret @c3

fn std::Value<<test>::A>::hash#impl:2d1a24bf(%p0: @arg let A, %p1: @arg &mut hasher) no_value:
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    call no_value std::Value<std::int>::hash#impl:bdc2934a(%r1, %p1)
    %r2: place int = subfield @c1 from %p0
    %r3: int = load %r2
    call no_value std::Value<std::int>::hash#impl:bdc2934a(%r3, %p1)
    ret

fn std::Value<<test>::A>::ne#impl:8939a6d8(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg let A, %p2: @arg let A) -> bool:
  b0:
    %r0: bool = call std::@Value::ne#default(%p0, %p1, %p2)
    ret %r0

fn std::Value<<test>::A>::to_string#impl:78412598(%p0: @arg let A, %p1: @ret string):
  @c0: std::StaticStr = "A { "
  @c1: std::StaticStr = "x"
  @c2: std::StaticStr = ": "
  @c3: int = 0
  @c4: std::StaticStr = ", "
  @c5: std::StaticStr = "y"
  @c6: int = 1
  @c7: std::StaticStr = " }"
  b0:
    %r0: place string = alloca string
    %r1: place string = alloca string
    %r2: place string = alloca string
    %r3: place std::StaticStr = alloca std::StaticStr
    store @c0 to %r3
    call std::string_from_static(%r3, %r0)
    %r4: place std::StaticStr = alloca std::StaticStr
    store @c1 to %r4
    call no_value std::string_push_static_str(%r0, %r4)
    %r5: place std::StaticStr = alloca std::StaticStr
    store @c2 to %r5
    call no_value std::string_push_static_str(%r0, %r5)
    %r6: place int = subfield @c3 from %p0
    %r7: int = load %r6
    call std::Value<std::int>::to_string#impl:a5db1d9f(%r7, %r1)
    call no_value std::string_push_str(%r0, %r1)
    drop string %r1 via std::Value<std::string>::drop#impl:1d429675
    %r8: place std::StaticStr = alloca std::StaticStr
    store @c4 to %r8
    call no_value std::string_push_static_str(%r0, %r8)
    %r9: place std::StaticStr = alloca std::StaticStr
    store @c5 to %r9
    call no_value std::string_push_static_str(%r0, %r9)
    %r10: place std::StaticStr = alloca std::StaticStr
    store @c2 to %r10
    call no_value std::string_push_static_str(%r0, %r10)
    %r11: place int = subfield @c6 from %p0
    %r12: int = load %r11
    call std::Value<std::int>::to_string#impl:a5db1d9f(%r12, %r2)
    call no_value std::string_push_str(%r0, %r2)
    drop string %r2 via std::Value<std::string>::drop#impl:1d429675
    %r13: place std::StaticStr = alloca std::StaticStr
    store @c7 to %r13
    call no_value std::string_push_static_str(%r0, %r13)
    move %r0 to %p1
    ret

fn std::Value<<test>::Wrapper>::ALIGN#impl:a9f8abbf() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<<test>::Wrapper>::SIZE#impl:21b54a2b() -> int:
  @c0: int = 32
  b0:
    ret @c0

fn std::Value<<test>::Wrapper>::clone#impl:e02c4c62(%p0: @arg let Wrapper, %p1: @ret Wrapper):
  b0:
    memcpy %p0 to %p1
    ret

fn std::Value<<test>::Wrapper>::drop#impl:c2860560(%p0: @arg &mut Wrapper) no_value:
  b0:
    ret

fn std::Value<<test>::Wrapper>::eq#impl:d6883255(%p0: @arg let Wrapper, %p1: @arg let Wrapper) -> bool:
  @c0: int = 0
  @c1: int = 1
  @c2: bool = true
  @c3: bool = false
  b0:
    %r0: place A = subfield @c0 from %p0
    %r1: place A = subfield @c0 from %p1
    %r2: bool = call <test>::std::Value<<test>::A>::eq#impl:601557a9(%r0, %r1)
    condbr %r2, b1, b2
  b1:
    %r3: place A = subfield @c1 from %p0
    %r4: place A = subfield @c1 from %p1
    %r5: bool = call <test>::std::Value<<test>::A>::eq#impl:601557a9(%r3, %r4)
    condbr %r5, b3, b4
  b2:
    ret @c3
  b3:
    ret @c2
  b4:
    ret @c3

fn std::Value<<test>::Wrapper>::hash#impl:65f26de7(%p0: @arg let Wrapper, %p1: @arg &mut hasher) no_value:
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place A = subfield @c0 from %p0
    call no_value <test>::std::Value<<test>::A>::hash#impl:2d1a24bf(%r0, %p1)
    %r1: place A = subfield @c1 from %p0
    call no_value <test>::std::Value<<test>::A>::hash#impl:2d1a24bf(%r1, %p1)
    ret

fn std::Value<<test>::Wrapper>::ne#impl:eb6b5990(%p0: @extra ((Wrapper, Wrapper) -> bool, (Wrapper) -> string, (Wrapper, &mut hasher) -> (), (Wrapper) -> Wrapper, (&mut Wrapper) -> (), (Wrapper, Wrapper) -> bool, () -> int, () -> int), %p1: @arg let Wrapper, %p2: @arg let Wrapper) -> bool:
  b0:
    %r0: bool = call std::@Value::ne#default(%p0, %p1, %p2)
    ret %r0

fn std::Value<<test>::Wrapper>::to_string#impl:7f6f6750(%p0: @arg let Wrapper, %p1: @ret string):
  @c0: std::StaticStr = "Wrapper { "
  @c1: std::StaticStr = "left"
  @c2: std::StaticStr = ": "
  @c3: int = 0
  @c4: std::StaticStr = ", "
  @c5: std::StaticStr = "right"
  @c6: int = 1
  @c7: std::StaticStr = " }"
  b0:
    %r0: place string = alloca string
    %r1: place string = alloca string
    %r2: place string = alloca string
    %r3: place std::StaticStr = alloca std::StaticStr
    store @c0 to %r3
    call std::string_from_static(%r3, %r0)
    %r4: place std::StaticStr = alloca std::StaticStr
    store @c1 to %r4
    call no_value std::string_push_static_str(%r0, %r4)
    %r5: place std::StaticStr = alloca std::StaticStr
    store @c2 to %r5
    call no_value std::string_push_static_str(%r0, %r5)
    %r6: place A = subfield @c3 from %p0
    call <test>::std::Value<<test>::A>::to_string#impl:78412598(%r6, %r1)
    call no_value std::string_push_str(%r0, %r1)
    drop string %r1 via std::Value<std::string>::drop#impl:1d429675
    %r7: place std::StaticStr = alloca std::StaticStr
    store @c4 to %r7
    call no_value std::string_push_static_str(%r0, %r7)
    %r8: place std::StaticStr = alloca std::StaticStr
    store @c5 to %r8
    call no_value std::string_push_static_str(%r0, %r8)
    %r9: place std::StaticStr = alloca std::StaticStr
    store @c2 to %r9
    call no_value std::string_push_static_str(%r0, %r9)
    %r10: place A = subfield @c6 from %p0
    call <test>::std::Value<<test>::A>::to_string#impl:78412598(%r10, %r2)
    call no_value std::string_push_str(%r0, %r2)
    drop string %r2 via std::Value<std::string>::drop#impl:1d429675
    %r11: place std::StaticStr = alloca std::StaticStr
    store @c7 to %r11
    call no_value std::string_push_static_str(%r0, %r11)
    move %r0 to %p1
    ret
"#
    );
}

#[test]
fn copy_struct_with_explicit_clone() {
    // Copying a struct with explicit clone function - should call Value::clone
    let mut session = TestSession::new();
    session.allow_unsafe();
    let mir = session.emit_mir(
        r#"
            struct Probe(int)

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
                fn to_string(value: Probe) -> string { to_string(value.0) }
                fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
                fn clone(source: Probe) -> Probe {
                    Probe(source.0 + 100)
                }
                fn drop(target: &mut Probe) {}
            }

            fn f(x: Probe) { let y = x; y }
        "#,
    );

    assert_eq_sans_flake!(
        mir,
        r#"fn f(%p0: @arg let Probe, %p1: @ret Probe):
  b0:
    clone Probe %p0 to %p1 via <test>::std::Value<<test>::Probe>::clone#impl:a879cee3
    ret

fn std::Value<<test>::Probe>::ALIGN#impl:79916c32() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<<test>::Probe>::SIZE#impl:99ef601e() -> int:
  @c0: int = 8
  b0:
    ret @c0

fn std::Value<<test>::Probe>::clone#impl:a879cee3(%p0: @arg let Probe, %p1: @ret Probe):
  @c0: int = 0
  @c1: int = 100
  b0:
    %r0: place int = subfield @c0 from %p1
    %r1: place int = subfield @c0 from %p0
    %r2: int = load %r1
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    %r4: int = call std::Num<std::int>::add#impl:7665d3ee(%r2, %r3)
    store %r4 to %r0
    ret

fn std::Value<<test>::Probe>::drop#impl:c816a941(%p0: @arg &mut Probe) no_value:
  b0:
    ret

fn std::Value<<test>::Probe>::eq#impl:938075a8(%p0: @arg let Probe, %p1: @arg let Probe) -> bool:
  @c0: int = 0
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    %r2: place int = subfield @c0 from %p1
    %r3: int = load %r2
    %r4: bool = call std::Value<std::int>::eq#impl:87044288(%r1, %r3)
    ret %r4

fn std::Value<<test>::Probe>::hash#impl:d7e4d34a(%p0: @arg let Probe, %p1: @arg &mut hasher) no_value:
  @c0: int = 0
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    call no_value std::Value<std::int>::hash#impl:bdc2934a(%r1, %p1)
    ret

fn std::Value<<test>::Probe>::ne#impl:1ce4c351(%p0: @extra ((Probe, Probe) -> bool, (Probe) -> string, (Probe, &mut hasher) -> (), (Probe) -> Probe, (&mut Probe) -> (), (Probe, Probe) -> bool, () -> int, () -> int), %p1: @arg let Probe, %p2: @arg let Probe) -> bool:
  b0:
    %r0: bool = call std::@Value::ne#default(%p0, %p1, %p2)
    ret %r0

fn std::Value<<test>::Probe>::to_string#impl:367ced11(%p0: @arg let Probe, %p1: @ret string):
  @c0: int = 0
  b0:
    %r0: place int = subfield @c0 from %p0
    %r1: int = load %r0
    call std::Value<std::int>::to_string#impl:a5db1d9f(%r1, %p1)
    ret
"#
    );
    // TODO pattern based matching
}

#[test]
fn clone_value_generic_return() {
    // Returning a generic parameter clones it through the Value dictionary.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f<T>(x: T) -> T { x }"),
        r#"fn f(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg let A, %p2: @ret A):
  b0:
    check_call_depth
    %r0: place ((A) -> A) = dict_entry 3 from %p0
    clone A %p1 to %p2 via %r0
    ret
"#,
    );
}

#[test]
fn clone_value_generic_branch() {
    // A generic parameter used in both branches of an if-else clones through the Value
    // dictionary in each branch, storing directly into the shared return out-pointer.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f<T>(x: T) -> T { if true { x } else { x } }"),
        r#"fn f(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg let A, %p2: @ret A):
  @c0: bool = true
  b0:
    check_call_depth
    condbr @c0, b1, b2
  b1:
    %r0: place ((A) -> A) = dict_entry 3 from %p0
    clone A %p1 to %p2 via %r0
    br b3
  b2:
    %r1: place ((A) -> A) = dict_entry 3 from %p0
    clone A %p1 to %p2 via %r1
    br b3
  b3:
    ret
"#,
    );
}

#[test]
fn generic_product_subfields_carry_direct_member_layout_evidence() {
    let mut session = TestSession::new();
    let mir = session.emit_mir(
        "fn record<A, B>(a: A, b: B) -> { a: A, b: B } { { a: a, b: b } } \
         fn tuple<A, B>(a: A, b: B) -> (A, B) { (a, b) } \
         fn project_record<A, B>(value: { a: A, b: B }) -> B { value.b } \
         fn project_tuple<A, B>(value: (A, B)) -> B { value.1 } \
         fn project_unknown<T>(value: T) { value.item } \
         fn forward_projection<A>(value: { item: A }) -> A { project_unknown(value) } \
         struct Wrapper<A> { item: A } \
         fn forward_named_projection<A>(value: Wrapper<A>) -> A { project_unknown(value) }",
    );

    let record = mir
        .split_once("fn record(")
        .and_then(|(_, rest)| {
            rest.split_once("\n\nfn ")
                .map_or(Some(rest), |(body, _)| Some(body))
        })
        .expect("record MIR should be present");
    assert!(
        record.contains("subfield @c0 from %p4 via %p0 via %p1")
            && record.contains("subfield @c1 from %p4 via %p0 via %p1"),
        "each generic record field offset needs both member layouts:\n{record}"
    );

    let tuple = mir
        .split_once("fn tuple(")
        .and_then(|(_, rest)| {
            rest.split_once("\n\nfn ")
                .map_or(Some(rest), |(body, _)| Some(body))
        })
        .expect("tuple MIR should be present");
    assert!(
        tuple.contains("subfield @c0 from %p4 via %p0 via %p1")
            && tuple.contains("subfield @c1 from %p4 via %p0 via %p1"),
        "each generic tuple field offset needs both member layouts:\n{tuple}"
    );

    assert!(
        mir.contains("fn project_record(%p0: @extra")
            && mir.contains("subfield @c0 from %p2 via %p1 via %p0"),
        "generic record projection needs every member layout:\n{mir}"
    );
    assert!(
        mir.contains("fn project_tuple(%p0: @extra")
            && mir.contains("subfield @c0 from %p2 via %p1 via %p0"),
        "generic tuple projection needs every member layout:\n{mir}"
    );
    assert!(
        mir.contains(
            "build_subscript_evidence subscript(<test>::{ item: A }.item) capturing (%p0)"
        ),
        "a forwarded structural addressor must retain its open member layout:\n{mir}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_product_construction_and_projection_agree_across_execution_modes() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            "fn make<A, B>(a: A, b: B) -> { a: A, b: B } { { a: a, b: b } } \
             fn get_b<A, B>(value: { a: A, b: B }) -> B { value.b } \
             fn project_unknown<T>(value: T) { value.item } \
             fn forward_projection<A>(value: { item: A }) -> A { project_unknown(value) } \
             struct Wrapper<A> { item: A } \
             fn forward_named_projection<A>(value: Wrapper<A>) -> A { project_unknown(value) } \
             (get_b(make(false, 42)), forward_projection({ item: 43 }), \
              forward_named_projection(Wrapper { item: 44 }))"
        ),
        expected_tuple([int(42), int(43), int(44)])
    );
}

#[test]
fn store_local_generic_clone_dictionary() {
    // Initializing an owned mutable local from a generic parameter clones through the
    // Value dictionary into dynamically-allocated storage (alloca_dynamic via the dictionary
    // witness). The local is then passed by mutable reference without an extra copy.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn g<T>(x: &mut T) {} fn f<T>(x: T) { let mut y = x; g(y); }"),
        r#"fn f(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg let A, %p2: @ret ()):
  @c0: () = ()
  b0:
    %r0: place A = alloca A using %p0
    check_call_depth
    %r1: place ((A) -> A) = dict_entry 3 from %p0
    clone A %p1 to %r0 via %r1
    call no_value <test>::g(%r0)
    store @c0 to %p2
    %r2: place ((&mut A) -> ()) = dict_entry 4 from %p0
    drop A %r0 via %r2
    ret

fn g(%p0: @arg &mut A, %p1: @ret ()):
  @c0: () = ()
  b0:
    store @c0 to %p1
    ret
"#,
    );
}

#[test]
fn return_local_int_move() {
    // Returning a local int variable - should move (trivial copy for int)
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f() { let x: int = 42; x }"),
        r#"fn f() -> int:
  @c0: int = 42
  b0:
    ret @c0
"#,
    );
}

// ============================================================================
// (Re)assignment tests
// ============================================================================

#[test]
fn reassign_local_literal() {
    // Reassigning an owned int local within a block replaces its current value, without
    // storage; the old value needs no semantic drop (Skip for int).
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f() -> int { let mut y: int = 1; y = 2; y }"),
        r#"fn f() -> int:
  @c0: int = 1
  @c1: int = 2
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r0
"#,
    );
}

#[test]
fn reassign_local_from_param() {
    // Reassigning an owned local from a by-value param makes the param its current value.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) -> int { let mut y: int = 0; y = x; y }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 0
  b0:
    ret %p0
"#,
    );
}

#[test]
fn reassign_in_branches() {
    // Each branch's value leaves its block through the owned local's alloca, which the join
    // reads; so does the initial value, at the branch.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir(
            "fn f(c: bool) -> int { let mut y: int = 0; if c { y = 1 } else { y = 2 }; y }"
        ),
        r#"fn f(%p0: @arg value bool) -> int:
  @c0: int = 0
  @c1: int = 1
  @c2: () = ()
  @c3: int = 2
  b0:
    %r1: place int = alloca int
    %r0: place () = alloca ()
    store @c0 to %r1
    condbr %p0, b1, b2
  b1:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    store @c2 to %r0
    store %r2 to %r1
    br b3
  b2:
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c3)
    store @c2 to %r0
    store %r3 to %r1
    br b3
  b3:
    %r4: int = load %r1
    ret %r4
"#,
    );
}

#[test]
fn reassign_mutable_ref_param_from_local() {
    // Assigning through a `&mut` param writes into the caller's storage via the
    // incoming pointer; the source local is read with a trivial-copy load.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: &mut int) { let y: int = 1; x = y; }"),
        r#"fn f(%p0: @arg &mut int) no_value:
  @c0: int = 1
  b0:
    store @c0 to %p0
    ret
"#,
    );
}

#[test]
fn reassign_array_element_from_param() {
    // Assigning into an array element resolves the element place before copying the parameter.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(a: &mut [int], v: int) { a[0] = v; }"),
        r#"fn f(%p0: @arg &mut [int], %p1: @arg value int) no_value:
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %p1 to %r1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn reassign_generic() {
    // Prepare and install the replacement, then drop the detached old value.
    // This applies to generic mutable parameters too: the destination may be a native Rust member.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn set<A>(a: &mut A, b: A) { a = b }"),
        r#"fn set(%p0: @extra ((A, A) -> bool, (A) -> string, (A, &mut hasher) -> (), (A) -> A, (&mut A) -> (), (A, A) -> bool, () -> int, () -> int), %p1: @arg &mut A, %p2: @arg let A, %p3: @ret ()):
  @c0: () = ()
  b0:
    check_call_depth
    %r0: place A = alloca A using %p0
    %r1: place ((A) -> A) = dict_entry 3 from %p0
    clone A %p2 to %r0 via %r1
    replace %r0 to %p1 using %p0
    %r2: place ((&mut A) -> ()) = dict_entry 4 from %p0
    drop A %r0 via %r2
    store @c0 to %p3
    ret
"#
    )
}

// A `()`-returning function's `@ret` starts a husk, so the body must write `()` into it; a body that
// forgets is caught by the call-boundary check. These pin that a `()`-typed tail which produces no
// value itself (an assignment, a closure-env drop) still initializes `@ret`.

#[test]
fn unit_body_tail_assignment_omits_result_transport() {
    // Body tail is a bare assignment (no trailing `;`), so the assignment is the `()`-typed tail.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn set(a: &mut int, v: int) { a = v }"),
        r#"fn set(%p0: @arg &mut int, %p1: @arg value int) no_value:
  b0:
    store %p1 to %p0
    ret
"#,
    );
    // And it runs (the caller observes the write; the boundary check passes).
    assert_val_eq!(
        session.run("fn set(a: &mut int, v: int) { a = v }\nfn driver() -> int { let mut x = 0; set(x, 5); x }\ndriver()"),
        int(5)
    );
}

#[test]
fn reassign_local_literal_overwrites_resource_free_in_place() {
    // `store` may overwrite storage that owns no resource (a scalar reassigned in place) and drops
    // nothing; only overwriting a resource-owner without a prior `drop` is a bug.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn f() -> int { let mut i = 0; i = 1; i = i + 40; i } f()"),
        int(41)
    );
}

#[test]
fn generic_match_composite_scrutinee_compares_whole_value() {
    // A tuple-pattern `match` compares the *whole* scrutinee against the *whole* pattern in one
    // `comp_eq`: the scrutinee is borrowed as a place (`%p0`, never loaded/moved) and the composite
    // pattern is carried whole as a literal (`(true, true)`). This mirrors the HIR interpreter's
    // `eval_case` (`scrutinee.to_literal_value() == pattern`, structural) — the MIR does not
    // decompose the tuple.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn g(x) -> int { match x { (true, true) => 1, _ => 2 } }"),
        r#"fn g(%p0: @arg let A) -> int:
  @c0: int = 1
  @c1: int = 2
  b0:
    %r0: bool = comp_eq %p0 (true, true)
    condbr %r0, b1, b2
  b1:
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r1
  b2:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r2
"#,
    );
}

#[test]
fn generic_match_nested_composite_scrutinee_compares_whole_value() {
    // A nested tuple pattern is still one whole-value `comp_eq`: the literal `(true, (false, true))`
    // is carried whole and compared against the borrowed scrutinee place structurally (no nesting in
    // the IR — the structure lives in the literal and is compared by `LiteralValue` equality).
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn n(x) -> int { match x { (true, (false, true)) => 1, _ => 2 } }"),
        r#"fn n(%p0: @arg let A) -> int:
  @c0: int = 1
  @c1: int = 2
  b0:
    %r0: bool = comp_eq %p0 (true, (false, true))
    condbr %r0, b1, b2
  b1:
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r1
  b2:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r2
"#,
    );
}

#[test]
fn generic_match_string_scrutinee_compares_borrowed_place() {
    // A `string` scrutinee is compared with the same `comp_eq` shape as any other: the scrutinee is
    // borrowed as a place (`%p0`, never moved — so it survives multiple alternatives and the arm
    // body) and compared against the literal. At run time the comparison is structural `LiteralValue`
    // equality (`comp_eq` borrows both operands and compares their `to_literal_value()`, mirroring
    // the HIR interpreter's `eval_case`), so it handles `string` — not just `int`/`bool`.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(s) -> int { match s { \"a\" => 1, _ => 2 } }"),
        r#"fn f(%p0: @arg let A) -> int:
  @c0: int = 1
  @c1: int = 2
  b0:
    %r0: bool = comp_eq %p0 "a"
    condbr %r0, b1, b2
  b1:
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r1
  b2:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r2
"#,
    );
}

#[test]
fn generic_match_scrutinee_compares_borrowed_place() {
    // A `match`/`if` condition carries a `Repr<Is = U>` bound, so its scrutinee may be a bare
    // generic (`x: A`) whose run-time representation `U` is a primitive (here `int`). The scrutinee
    // is borrowed as a place (`%p0`) and compared against the literal pattern — `comp_eq` borrows it
    // non-consumingly and compares `to_literal_value()`s, mirroring the HIR interpreter's `eval_case`.
    // No `Value` dictionary is needed.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x) -> int { match x { 0 => 1, _ => 2 } }"),
        r#"fn f(%p0: @arg let A) -> int:
  @c0: int = 1
  @c1: int = 2
  b0:
    %r0: bool = comp_eq %p0 0
    condbr %r0, b1, b2
  b1:
    %r1: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    ret %r1
  b2:
    %r2: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    ret %r2
"#,
    );
}

#[test]
fn copy_int_param_to_local() {
    // Copying int parameter to a mutable local - uses trivial copy
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { let mut y = x; y = y + 1; y }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 1
  b0:
    %r0: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r1: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %r0)
    ret %r1
"#,
    );
}

#[test]
fn variants() {
    let mut session = TestSession::new();

    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: Y | X(string)) { let r = x; } "),
        r#"fn f(%p0: @arg let X (string) | Y) no_value:
  b0:
    ret
"#
    );
}

#[test]
fn named_subscript_read() {
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(
            "subscript first(values: &mut [int]) -> int { ref mut { return values[0] } }\nfn f(a: &mut [int]) -> int { a->[first] }",
        ),
        r#"fn f(%p0: @arg &mut [int], %p1: @ret int):
  b0:
    %r0: place *int = alloca_place int
    invoke call <test>::first::ref_mut#subscript:19d196cf(%p0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    memcpy %r1 to %p1
    ret
  b2:
    propagate_error

fn first::ref_mut#subscript:19d196cf(%p0: @arg &mut [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %r1 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn named_subscript_assign() {
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(
            "subscript first(values: &mut [int]) -> int { ref mut { return values[0] } }\nfn f(a: &mut [int], v: int) { a->[first] = v }",
        ),
        r#"fn f(%p0: @arg &mut [int], %p1: @arg value int) no_value:
  b0:
    %r0: place *int = alloca_place int
    invoke call <test>::first::ref_mut#subscript:19d196cf(%p0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %p1 to %r1
    ret
  b2:
    propagate_error

fn first::ref_mut#subscript:19d196cf(%p0: @arg &mut [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %r1 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn named_subscript_compound_assign() {
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(
            "subscript first(values: &mut [int]) -> int { ref mut { return values[0] } }\nfn f(a: &mut [int], v: int) { a->[first] += v }",
        ),
        r#"fn f(%p0: @arg &mut [int], %p1: @arg value int) no_value:
  b0:
    %r0: place *int = alloca_place int
    invoke call <test>::first::ref_mut#subscript:19d196cf(%p0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    %r2: int = load %r1
    %r3: int = call std::Num<std::int>::add#impl:7665d3ee(%r2, %p1)
    store %r3 to %r1
    ret
  b2:
    propagate_error

fn first::ref_mut#subscript:19d196cf(%p0: @arg &mut [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %r1 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn explicit_return_value() {
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn g(x: int) -> int { return x }"),
        r#"fn g(%p0: @arg value int) -> int:
  b0:
    ret %p0
"#,
    );
}

#[test]
fn addressor_subscript_member_returns_place() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // The addressor member is emitted by the top-level `emit_mir` (subscript members are part of
    // the module). Its body returns the *place pointer* through its return out-pointer: the final
    // `store %r4 to %p1` writes the `*int` place into the `**int` slot.
    assert_eq_sans_flake!(
        session.emit_mir(
            "subscript first(values: &mut [int]) -> int { ref mut { return values[0] } }",
        ),
        r#"fn first::ref_mut#subscript:19d196cf(%p0: @arg &mut [int], %p1: @ret int):
  @c0: int = 0
  b0:
    %r0: place *int = alloca_place int
    invoke call std::array_index::mut#subscript:55c66099(dict(std::Value<std::int>), %p0, @c0, %r0) -> b1 error b2
  b1:
    %r1: *int = load %r0
    store %r1 to %p1
    ret
  b2:
    propagate_error
"#,
    );
}

#[test]
fn yielded_subscript_member_emitted_standalone() {
    // A scoped (`yield`) member has YieldedOnce convention and is emitted standalone as a suspendable
    // accessor: its ramp (`let mut local = slot`) runs, the `yield` exposes the place of `local`, and
    // the slide (`slot = local`) runs only when the driver resumes via `end_project`.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(
            "subscript cell(slot: &mut int) -> int { mut { let mut local = slot; yield local; slot = local } }",
        ),
        r#"fn cell::mut#subscript:c19d968d(%p0: @arg &mut int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    memcpy %p0 to %r0
    yield %r0 -> b1
  b1:
    %r1: int = load %r0
    store %r1 to %p0
    ret
"#,
    );
}

/// A `yield`-based subscript member that writes back, used by the assign and compound-assign
/// golden tests below.
const CELL_SUBSCRIPT: &str = "subscript cell(slot: &mut int) -> int { mut { let mut local = slot; yield local; slot = local } }\n";

/// A `yield`-based subscript member that serves reads: nothing follows its `yield`.
const COPY_SUBSCRIPT: &str =
    "subscript copy(slot: int) -> int { ref { let local = slot; yield local } }\n";

#[test]
fn yielded_subscript_read() {
    // A read `a->[copy]` runs the accessor to its yield with `project` (exposing the yielded place),
    // copies the value out, then `end_project` ends the accessor.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(&format!(
            "{COPY_SUBSCRIPT}fn f(a: int) -> int {{ a->[copy] }}"
        )),
        r#"fn copy::ref#subscript:92e65f77(%p0: @arg value int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    store %p0 to %r0
    yield %r0 -> b1
  b1:
    ret

fn f(%p0: @arg value int) -> int:
  b0:
    %r0: open place int = project <test>::copy::ref#subscript:92e65f77(%p0)
    %r1: int = load %r0
    end_project %r0
    ret %r1
"#,
    );
}

#[test]
fn yielded_subscript_scalar_arguments_are_values() {
    // A `project` passes a read-only scalar argument as a value, as a call does: a value parameter as
    // it arrived and a computed one as its register, without a cell. The accessor reads its value
    // parameter directly. What the accessor yields is itself a value where it is only read: a
    // `let` copies it out, and as an argument of `+` it is read in place, the accessor ending
    // after the call, which cannot be told apart as nothing follows its `yield`.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(indoc::indoc! {"
            subscript shifted(slot: int, k: int) -> int {
                ref { let local = slot + k; yield local }
            }
            fn f(a: int, k: int) -> int {
                let x = a->[shifted](k);
                let y = a->[shifted](k * 2);
                x + y + a->[shifted](3)
            }
        "}),
        r#"fn f(%p0: @arg value int, %p1: @arg value int) -> int:
  @c0: int = 2
  @c1: int = 3
  b0:
    %r2: place int = alloca int
    %r0: place int = alloca int
    %r1: open place int = project <test>::shifted::ref#subscript:b4907477(%p0, %p1)
    memcpy %r1 to %r0
    end_project %r1
    %r3: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c0)
    %r4: int = call std::Num<std::int>::mul#impl:a3604103(%p1, %r3)
    %r5: open place int = project <test>::shifted::ref#subscript:b4907477(%p0, %r4)
    memcpy %r5 to %r2
    end_project %r5
    %r6: int = load %r0
    %r7: int = load %r2
    %r8: int = call std::Num<std::int>::add#impl:7665d3ee(%r6, %r7)
    %r9: int = call std::Num<std::int>::from_int#impl:25eabc6b(@c1)
    %r10: open place int = project <test>::shifted::ref#subscript:b4907477(%p0, %r9)
    %r11: int = load %r10
    %r12: int = call std::Num<std::int>::add#impl:7665d3ee(%r8, %r11)
    end_project %r10
    ret %r12

fn shifted::ref#subscript:b4907477(%p0: @arg value int, %p1: @arg value int, %p2: @ret int):
  b0:
    %r1: place int = alloca int
    %r0: int = call std::Num<std::int>::add#impl:7665d3ee(%p0, %p1)
    store %r0 to %r1
    yield %r1 -> b1
  b1:
    ret
"#,
    );
}

#[test]
fn yielded_subscript_assign() {
    // The yielded place opens before `v` is copied; after the write, `end_project` runs the slide.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(&format!(
            "{CELL_SUBSCRIPT}fn f(a: &mut int, v: int) {{ a->[cell] = v }}"
        )),
        r#"fn cell::mut#subscript:c19d968d(%p0: @arg &mut int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    memcpy %p0 to %r0
    yield %r0 -> b1
  b1:
    %r1: int = load %r0
    store %r1 to %p0
    ret

fn f(%p0: @arg &mut int, %p1: @arg value int) no_value:
  b0:
    %r0: open place int = project <test>::cell::mut#subscript:c19d968d(%p0)
    store %p1 to %r0
    end_project %r0
    ret
"#,
    );
}

#[test]
fn yielded_subscript_compound_assign() {
    // A compound assignment `a->[cell] += v` reads and writes the single yielded place inside one
    // projection, then `end_project` runs the slide.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(
            r#"
            subscript cell(slot: &mut int) -> int {
              mut {
                let mut local = slot;
                yield local;
                slot = local
              }
            }
            fn f(a: &mut int, v: int) {
              a->[cell] += v
            }
            "#
        ),
        r#"fn cell::mut#subscript:c19d968d(%p0: @arg &mut int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    memcpy %p0 to %r0
    yield %r0 -> b1
  b1:
    %r1: int = load %r0
    store %r1 to %p0
    ret

fn f(%p0: @arg &mut int, %p1: @arg value int) no_value:
  b0:
    %r0: open place int = project <test>::cell::mut#subscript:c19d968d(%p0)
    %r1: int = load %r0
    %r2: int = call std::Num<std::int>::add#impl:7665d3ee(%r1, %p1)
    store %r2 to %r0
    end_project %r0
    ret
"#,
    );
}

#[test]
fn yielded_subscript_compound_assignment_closes_on_error() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // The RHS is already prepared; it is the update operation that fails inside the access.
    let cell = CELL_SUBSCRIPT.replace("int", "float");
    let mir = session.emit_mir(&format!(
        "{cell}fn f(a: &mut float, w: float) {{ a->[cell] /= w }}"
    ));
    assert_eq_sans_flake!(
        mir,
        r#"fn cell::mut#subscript:3572da6d(%p0: @arg &mut float, %p1: @ret float):
  b0:
    %r0: place float = alloca float
    memcpy %p0 to %r0
    yield %r0 -> b1
  b1:
    %r1: float = load %r0
    store %r1 to %p0
    ret

fn f(%p0: @arg &mut float, %p1: @arg value float) no_value:
  b0:
    %r0: open place float = project <test>::cell::mut#subscript:3572da6d(%p0)
    %r1: place float = alloca float
    %r2: float = load %r0
    invoke call std::Div<std::float>::div#impl:a765c8d2(%r2, %p1, %r1) -> b1 error b2
  b1:
    move %r1 to %r0
    end_project %r0
    ret
  b2:
    end_project %r0
    propagate_error
"#,
    );
}

#[test]
fn place_passes_through_an_accessor_that_yields() {
    // `slot` reads its argument within the projection of `part`, and gives a place within `v`:
    // the projection ends, and that place is what `wrap` returns, without a copy.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(indoc::indoc! {"
            subscript part(v: int) -> int { ref { let n = v; yield n } }
            subscript slot(v: &mut int, a: int) -> int { mut { v } }
            subscript wrap(v: &mut int, a: int) -> int { mut { v->[slot](a->[part]) } }
        "}),
        r#"fn part::ref#subscript:d8785227(%p0: @arg value int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    store %p0 to %r0
    yield %r0 -> b1
  b1:
    ret

fn slot::mut#subscript:caefb0a1(%p0: @arg &mut int, %p1: @arg value int, %p2: @ret int):
  b0:
    store %p0 to %p2
    ret

fn wrap::mut#subscript:bc2ea7c5(%p0: @arg &mut int, %p1: @arg value int, %p2: @ret int):
  b0:
    %r0: open place int = project <test>::part::ref#subscript:d8785227(%p1)
    %r1: int = load %r0
    %r2: place *int = alloca_place int
    call <test>::slot::mut#subscript:caefb0a1(%p0, %r1, %r2)
    %r3: *int = load %r2
    end_project %r0
    store %r3 to %p2
    ret
"#,
    );
}

#[test]
fn yielded_subscript_assignment_opens_after_evaluating_fallible_rhs() {
    // The RHS error edge must not close an accessor that has not been opened.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_eq_sans_flake!(
        session.emit_mir(&format!(
            "{CELL_SUBSCRIPT}fn f(a: &mut int, v: int, w: int) {{ a->[cell] = idiv(v, w) }}"
        )),
        r#"fn cell::mut#subscript:c19d968d(%p0: @arg &mut int, %p1: @ret int):
  b0:
    %r0: place int = alloca int
    memcpy %p0 to %r0
    yield %r0 -> b1
  b1:
    %r1: int = load %r0
    store %r1 to %p0
    ret

fn f(%p0: @arg &mut int, %p1: @arg value int, %p2: @arg value int) no_value:
  b0:
    %r0: place int = alloca int
    invoke call std::idiv(%p1, %p2, %r0) -> b1 error b2
  b1:
    %r1: open place int = project <test>::cell::mut#subscript:c19d968d(%p0)
    %r2: int = load %r0
    store %r2 to %r1
    end_project %r1
    ret
  b2:
    propagate_error
"#,
    );
}

// Dual-backend value tests for the scoped (`yield`) subscript: each runs under both the HIR and the
// MIR interpreter and asserts they agree, so the MIR `project`/`yield`/`end_project` suspend-resume
// matches the HIR interpreter's `WithYielded` drive (including the slide write-back and the error
// path).

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_read_runs() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // A read returns the yielded value.
    assert_val_eq!(
        session.run(&format!(
            "{COPY_SUBSCRIPT}fn read(a: int) -> int {{ a->[copy] }}\nfn driver() -> int {{ let x = 7; read(x) }}\ndriver()"
        )),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_assign_runs_slide_writeback() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // The assignment writes through the yielded place; the slide (`slot = local`) writes the new
    // value back, so the caller's `x` observes it.
    assert_val_eq!(
        session.run(&format!(
            "{CELL_SUBSCRIPT}fn set(a: &mut int, v: int) {{ a->[cell] = v }}\nfn driver() -> int {{ let mut x = 0; set(x, 42); x }}\ndriver()"
        )),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_compound_assign_runs_slide_writeback() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // A compound assignment reads and writes the single yielded place, then the slide writes back.
    assert_val_eq!(
        session.run(&format!(
            "{CELL_SUBSCRIPT}fn bump(a: &mut int) {{ a->[cell] += 10 }}\nfn driver() -> int {{ let mut x = 5; bump(x); x }}\ndriver()"
        )),
        int(15)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_assignment_rhs_error_propagates() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // A failing RHS propagates after the destination accessor has been opened and closed.
    assert_eq!(
        session.fail_run(&format!(
            "{CELL_SUBSCRIPT}fn bad(a: &mut int, w: int) {{ a->[cell] = idiv(1, w) }}\nfn driver() -> int {{ let mut x = 5; bad(x, 0); x }}\ndriver()"
        )),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
fn closure_over_generic_in_concrete_caller() {
    // 2a: a generic function used first-class in a CONCRETE caller. The dictionary the generic
    // needs is statically known, so it is captured as a symbolic `dict(...)` operand on
    // `build_closure` (a leading hidden-dictionary operand; there are no value captures).
    let mut session = TestSession::new();
    let out = session.emit_mir("fn id<T>(x: T) -> T { x } fn use_id() -> int { let f = id; f(5) }");
    assert!(
        out.contains("build_closure <test>::id(dict("),
        "expected a symbolic dict operand on build_closure, got:\n{out}"
    );
}

#[test]
fn closure_forwarding_enclosing_generic_dict() {
    // 2b: a generic-bodied lambda built inside a generic function forwards that function's own
    // dictionary `@extra` parameters. The aggregate environment dictionary is constructed from
    // those external leaves and follows the cloned value capture.
    let mut session = TestSession::new();
    let out = session.emit_mir("fn adder(n) { |x| x + n }");
    let build = out
        .lines()
        .find(|line| line.contains("build_closure <test>::$lambda$1("))
        .unwrap_or_else(|| panic!("no lambda build_closure operation:\n{out}"));
    assert!(
        build.contains("$lambda$1(%p0, %p1,") && build.ends_with(", %r0)"),
        "expected forwarded leaf evidence and a closed environment dictionary, got:\n{build}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_over_generic_in_concrete_caller_runs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn id<T>(x: T) -> T { x } let f = id; f(5)"),
        int(5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_over_constrained_function_runs() {
    // Closed native ABI entries cannot take trait constraints; exercise captured evidence
    // with an ordinary source function instead of a boxed-only native stub.
    let mut session = TestSession::new();
    let source = "fn use_probe() { let f = testing::constrained_probe; f(0) } use_probe()";
    let out = session.emit_mir(source);
    assert!(
        out.contains("build_closure testing::constrained_probe(dict("),
        "expected the constrained function's dictionary to be captured, got:\n{out}"
    );
    assert_val_eq!(session.run(source), int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_forwarding_enclosing_generic_dict_runs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn adder(n) { |x| x + n } let a = adder(10); a(5)"),
        int(15)
    );
}

// A tuple/record/array literal in non-tail statement position has no destination — its value is
// discarded. Lowering must still materialize it into a throwaway temporary so each element's side
// effects are emitted (it used to `panic!("ignored … construction not yet implemented")`).

#[test]
fn discarded_tuple_construction_lowers_into_throwaway_temp() {
    // The discarded `(x, x)` is built into a fresh `alloca (int, int)`; both fields are still
    // written, then `x` is returned.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { (x, x); x }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place (int, int) = alloca (int, int)
    %r1: place int = subfield @c0 from %r0
    store %p0 to %r1
    %r2: place int = subfield @c1 from %r0
    store %p0 to %r2
    ret %p0
"#,
    );
}

#[test]
fn discarded_record_construction_lowers_into_throwaway_temp() {
    // As for the tuple, the discarded `{ a: x, b: x }` is materialized into a fresh record temp so
    // both field writes still happen.
    let mut session = TestSession::new();
    assert_eq_sans_flake!(
        session.emit_mir("fn f(x: int) { { a: x, b: x }; x }"),
        r#"fn f(%p0: @arg value int) -> int:
  @c0: int = 0
  @c1: int = 1
  b0:
    %r0: place { a: int, b: int } = alloca { a: int, b: int }
    %r1: place int = subfield @c0 from %r0
    store %p0 to %r1
    %r2: place int = subfield @c1 from %r0
    store %p0 to %r2
    ret %p0
"#,
    );
}

/// Values that nothing reads, each holding the previous one, are removed in one run of the
/// cleanup of discarded results: removing one leaves the previous one unread, and a run per value
/// would exceed the normalization's cap on pass runs, which leaves values behind.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn slow_an_unread_chain_of_nested_values_is_removed_at_once() {
    let n = 40;
    let enums = (1..n)
        .map(|i| format!("enum D{i} {{ A(D{}), N }}\n", i - 1))
        .collect::<String>();
    let lets = (1..n)
        .map(|i| format!("    let v{i} = D{i}::A(v{});\n", i - 1))
        .collect::<String>();
    let src = format!(
        "enum D0 {{ A(int), N }}\n{enums}fn f() -> int {{\n    let v0 = D0::A(1);\n{lets}    1\n}}\nf()"
    );
    let mut session = TestSession::new();
    assert_val_eq!(session.run(&src), int(1));
    let module_id = session.compile(&src).module_id;
    let mir = session
        .session()
        .emit_physical_mir_module(module_id)
        .expect("physical MIR preparation failed");
    let (_, f) = mir
        .split_once("\nfn f() -> int:\n")
        .unwrap_or_else(|| panic!("expected `f` in the physical MIR:\n{mir}"));
    let f = f.split_once("\n\n").map_or(f, |(f, _)| f);
    assert!(!f.contains("alloca"), "`f` keeps unread values:\n{f}");
}

// Each discarded literal must still *evaluate* every element, so a side effect inside an element
// (here a counter mutation) is observable after the discarded construction.

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_tuple_evaluates_elements() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn f() { let mut c = 0; ({ c = c + 1; c }, { c = c + 1; c }); c } f()"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_array_evaluates_elements() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn f() { let mut c = 0; [{ c = c + 1; c }, { c = c + 1; c }]; c } f()"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_record_evaluates_elements() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session
            .run("fn f() { let mut c = 0; { a: { c = c + 1; c }, b: { c = c + 1; c } }; c } f()"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assign_aggregate_swap_matches_hir() {
    // An assignment whose right-hand side reads the destination it overwrites must agree across
    // both backends. Every aggregate destination carries a drop obligation, so lowering routes the
    // right-hand side through a fresh temporary before moving it into the destination; this pins
    // that the move-not-alias path is correct for tuples, records, arrays, variants, and the
    // scalar-call (no-drop) case. The HIR/MIR parity check inside `run` is the real assertion.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn f() { let mut a = (true, false); a = (a.1, a.0); a } f()"),
        expected_tuple([bool(false), bool(true)])
    );
    assert_val_eq!(
        session.run("fn f() { let mut a = {x: 1, y: 2}; a = {x: a.y, y: a.x}; (a.x, a.y) } f()"),
        expected_tuple([int(2), int(1)])
    );
    assert_val_eq!(
        session.run("fn f() { let mut a = [1, 2]; a = [a[1], a[0]]; a } f()"),
        session.run("[2, 1]")
    );
    assert_val_eq!(
        session.run("fn f() { let mut a = (1, 2); a = (a.0 + a.1, a.0); a } f()"),
        expected_tuple([int(3), int(1)])
    );
}

/// Role annotation is what separates `alloca` from `alloca_place`: one slot holds an `int`, the
/// other holds a pointer to one, and the `load` that reads the second yields the pointer as a
/// value. All three are just `%rN` without it.
#[test]
fn role_annotation_distinguishes_a_place_slot_from_a_value_slot() {
    let mut session = TestSession::new();

    assert_eq_sans_flake!(
        session.emit_mir("fn a0(a: [int], i: int) -> int { let mut j = i; a[j] }"),
        r#"fn a0(%p0: @arg let [int], %p1: @arg value int, %p2: @ret int):
  b0:
    %r1: place int = alloca int
    %r0: place *int = alloca_place int
    store %p1 to %r1
    invoke call std::array_index::ref#subscript:88fcbda4(dict(std::Value<std::int>), %p0, %p1, %r0) -> b1 error b2
  b1:
    %r2: *int = load %r0
    memcpy %r2 to %p2
    ret
  b2:
    propagate_error
"#
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callback_specialization_reads_known_closure_captures_in_place() {
    // A retained callee looping over a capturing callback is specialized on the closure's lambda:
    // the loop reads the captures in the closure it receives, across the loop's stack regions.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn from_fn(n, f) {
            let mut data = [];
            for i in 0..n {
                array_append(data, f(i))
            };
            data
        }
        fn scale(v: [float], k: float) -> [float] {
            from_fn(len(v), |i| v[i] * k)
        }
        fn lengths(rows: [[int]], offset: int) -> [int] {
            from_fn(len(rows), |i| len(rows[i]) + offset)
        }
        fn generic_scale(v, k) {
            from_fn(len(v), |i| v[i] * k)
        }
        fn counted(start: int) -> [int] {
            let mut count = start;
            from_fn(3, |i| {
                count = count + i;
                count
            })
        }
        // Too large to inline, so the specialization calls the lambda's own specialization, with
        // a place capture first.
        fn row_sums(a, k) {
            from_fn(len(a), |r| {
                let mut acc = k;
                for c in 0..len(a[r]) {
                    acc = acc + a[r][c] * k + a[r][c] * a[r][c] - k * k
                };
                for c in 0..len(a[r]) {
                    acc = acc - a[r][c] * k + a[r][c] * a[r][c] * k
                };
                acc
            })
        }
        (
            scale([1.0, 2.0, 3.0], 2.0),
            lengths([[1], [], [1, 2, 3]], 10),
            generic_scale([1, 2, 3], 3),
            generic_scale([0.5], 4.0),
            counted(5),
            row_sums([[1, 2], [3]], 2),
            row_sums([[0.5]], 2.0)
        )
    "#
        ),
        tuple!(
            float_a![2.0, 4.0, 6.0],
            int_a![11, 10, 13],
            int_a![3, 6, 9],
            float_a![2.0],
            int_a![5, 6, 7],
            int_a![9, 25],
            float_a![-1.25]
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callback_specialization_preserves_recursive_callback_changes_and_captures() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn inc(x: int) -> int { x + 1 }
        #[inline(never)] fn dec(x: int) -> int { x - 1 }
        #[inline(never)] fn recursive(f, n: int, x: int) -> int {
            if n == 0 { f(x) } else { recursive(dec, n - 1, f(x)) }
        }
        #[inline(never)] fn apply(f, x: int, n: int) -> int {
            let mut result = x;
            for i in (0..n) { result = f(x) };
            result
        }
        let offset = 7;
        (recursive(inc, 2, 10), apply(inc, 10, black_box(1)), apply(|x| x + offset, 10, black_box(1)))
    "#
        ),
        expected_tuple([int(9), int(11), int(17)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callback_specialization_preserves_generic_recursion() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn repeat(f, n: int, x) {
            if n == 0 { x } else { repeat(f, n - 1, f(x)) }
        }
        #[inline(never)] fn inc(x: int) -> int { x + 1 }
        #[inline(never)] fn identity(x: string) -> string { x }
        (repeat(inc, 3, 7), len(repeat(identity, 3, "abc")))
    "#
        ),
        expected_tuple([int(10), int(3)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invariant_metadata_reads_preserve_zero_trip_mutation_and_failure() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn lengths(values: [int], n: int) -> int {
            let mut total = 0;
            for i in 0..n {
                let temporary = to_string(i);
                total += len(values) + len(temporary) + i;
            };
            total
        }
        #[inline(never)] fn growing(values: &mut [int], n: int) -> int {
            let mut total = 0;
            for i in 0..n { total += len(values); array_append(values, i); };
            total
        }
        #[inline(never)] fn fallible(values: [int], n: int, divisor: int) -> int {
            let mut total = 0;
            for i in 0..n { total += len(values) + idiv(i, divisor); };
            total
        }
        let a = [4, 5];
        let mut b = a;
        let first = lengths(a, 4);
        let changed = growing(b, 3);
        let recovery = fallible(a, 2, 1);
        (first, lengths(a, 0), changed, len(b), lengths(a, 1), recovery)
    "#
        ),
        expected_tuple([int(18), int(0), int(9), int(5), int(3), int(5),])
    );
    let source = r#"
        #[inline(never)] fn fallible(values: [int], n: int, divisor: int) -> int {
            let mut total = 0;
            for i in 0..n {
                let temporary = to_string(i);
                total += len(values) + len(temporary) + idiv(i, divisor);
            };
            total
        }
    "#;
    assert_eq!(
        session.fail_run(&format!("{source} fallible([4, 5], 2, 0)")),
        SourceFailureKind::DivisionByZero
    );
    assert_val_eq!(
        session.run(&format!("{source} fallible([4, 5], 2, 1)")),
        int(7)
    );
    assert_val_eq!(
        session.run(&format!("{source} fallible([4, 5], 0, 0)")),
        int(0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invariant_array_length_reads_match_an_explicit_scalar_cache() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            #[inline(never)] fn snapshot(value: int) -> int { black_box(value) }
            #[inline(never)] fn reads(values: [int], n: int) -> int {
                let mut total = 0;
                for i in 0..n { total += len(values) * (rem(i, 7) + 1); };
                total
            }
            #[inline(never)] fn cached(values: [int], n: int) -> int {
                let bound = snapshot(len(values));
                let mut total = 0;
                for i in 0..n { total += bound * (rem(i, 7) + 1); };
                total
            }
            let values = black_box([1,2,3,4,5,6,7,8,9,10,11,12,13]);
            (reads(values, 0), cached(values, 0),
             reads(values, 7), cached(values, 7),
             reads(values, 100), cached(values, 100))
            "#
        ),
        expected_tuple([int(0), int(0), int(364), int(364), int(5135), int(5135)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zero_sized_call_results_have_no_transport_in_raw_mir() {
    let mut session = TestSession::new();
    let body = session.emit_mir(
        "fn bump(x: &mut int) { x += 1; }
         fn checked(x: int) { let n = idiv(1, x); }
         fn through(f: (&mut int) -> (), x: &mut int) { f(x); }
         fn take(unit: ()) -> int { 7 }
         fn use_result(x: &mut int) -> int { take(bump(x)) }
         fn tail(x: int) { checked(x) }",
    );
    assert!(
        body.contains("fn bump(%p0: @arg &mut int) no_value:"),
        "{body}"
    );
    assert!(body.contains("call no_value %p0(%p1)"), "{body}");
    assert!(
        body.contains("invoke call no_value <test>::checked(%p0)"),
        "{body}"
    );
    let used = body
        .split("fn use_result")
        .nth(1)
        .unwrap()
        .split("\nfn ")
        .next()
        .unwrap();
    assert_eq!(
        used.matches("alloca ()").count(),
        1,
        "only take's indirect unit argument needs a place: {used}"
    );
    assert!(used.contains("call no_value <test>::bump(%p0)"), "{used}");
    assert!(
        used.contains("store @c0 to %r0"),
        "the argument is initialized from unit: {used}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zero_sized_result_compiler_limits_report_source_diagnostics() {
    use ferlium::{
        Path,
        compiler::error::{CompilationErrorImpl, CompilerLimitKind},
    };

    let mut deep = "()".to_string();
    for _ in 0..65 {
        deep = format!("({deep},)");
    }
    let wide = format!("({})", vec!["()"; 4096].join(","));
    for (ty, kind, actual, limit) in [
        (deep, CompilerLimitKind::ZeroSizedResultDepth, 65, 64),
        // The type of more nodes than the zero-sized result limit is larger than types may be.
        (wide, CompilerLimitKind::TypeSize, 4097, 4096),
    ] {
        let mut session = test_compiler_session();
        let source = format!("fn oversized() -> {ty} {{ loop {{}} }}");
        let path = Path::single_str("limit_test");
        let error = session
            .compile(&source, "limit_test", path.clone())
            .unwrap_err();
        let CompilationErrorImpl::CompilerLimitExceeded(error) = &*error else {
            panic!("{error:?}");
        };
        assert_eq!(error.kind, kind);
        assert_eq!((error.actual, error.limit), (actual, limit));
        assert!(!error.span.is_synthesized());
        let modules = session.modules();
        let module = modules.id_by_path(&path).unwrap();
        let diagnostics = modules.info(module).unwrap().diagnostics();
        assert_eq!(diagnostics.len(), 1);
        assert!(
            diagnostics[0]
                .report
                .message
                .contains("Compiler limit exceeded")
        );
        assert_eq!(diagnostics[0].report.primary().location, error.span);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zero_sized_result_limits_reached_during_substitution_are_compilation_errors() {
    use ferlium::{
        MirOptimization, Path,
        compiler::error::{CompilationErrorImpl, CompilerLimitKind},
    };

    // `E64` is as deep as a zero-sized result can be, and `(E64, E64, E64)` one level deeper, while
    // both are within the front end's limits, so specializing `inner` reaches the result limit. A
    // result beyond the front end's limits would leave the call generic instead.
    let mut source = "struct E0 {}\n".to_string();
    for level in 1..=64 {
        let member = level - 1;
        source.push_str(&format!("struct E{level} {{ inner: E{member} }}\n"));
    }
    source.push_str(
        "fn inner<T>(x: T) -> (T, T, T) { (x, x, x) }
         fn outer<T>(x: T, count: &mut int) -> int { count += 1; inner(x); 1 }
         fn run(x: E64, count: &mut int) -> int { outer(x, count) }",
    );
    let mut session = test_compiler_session();
    session.set_mir_optimization(MirOptimization::Enabled);
    let path = Path::single_str("substituted_limit");
    let error = session
        .compile_for(
            ExecutionTarget::Mir,
            &source,
            "substituted_limit",
            path.clone(),
        )
        .unwrap_err();
    let CompilationErrorImpl::CompilerLimitExceeded(error) = &*error else {
        panic!("{error:?}");
    };
    assert_eq!(error.kind, CompilerLimitKind::ZeroSizedResultDepth);
    assert_eq!((error.actual, error.limit), (65, 64));
    let modules = session.modules();
    let info = modules.info(modules.id_by_path(&path).unwrap()).unwrap();
    assert!(info.is_stale());
    assert!(
        info.diagnostics()
            .iter()
            .any(|diagnostic| diagnostic.report.primary().location == error.span)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn known_callable_places_survive_read_only_calls_and_scoped_lifetimes() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)] fn inc(x: int) -> int { x + 1 }
        #[inline(never)] fn observe(f, x: int) -> int { f(x) }
        #[inline(never)] fn run(x: int, n: int) -> int {
            let mut result = 0;
            for i in 0..n {
                let f = inc;
                result += observe(f, x + i) + f(x + i);
            };
            result
        }
        #[inline(never)] fn captured(x: int) -> int {
            let offset = black_box(7);
            let f = |y| y + offset;
            observe(f, x) + f(x)
        }
        (run(black_box(10), 0), run(black_box(10), 3), captured(black_box(10)))
        "#
        ),
        expected_tuple([int(0), int(72), int(34)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failing_slide_after_an_owned_read_propagates() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // `whole` reads through `cell`, which it opens for writing: the read clones the array,
    // the slide of `cell` then fails, and the clone must be dropped. `whole` yields the array
    // or returns its place, which the optimizer then inlines as the place that `cell` yields.
    for whole in ["ref { let n = v; yield n }", "ref { v }"] {
        let src = format!(
            "subscript cell(slot: &mut [int], d: int) -> [int] {{ mut {{ let mut local = slot; yield local; slot = local; idiv(1, d); () }} }}\n\
             subscript whole(v: &mut [int]) -> [int] {{ {whole} }}\n\
             fn read(a: &mut [int], d: int) -> [int] {{ a->[cell](d)->[whole] }}\n\
             let mut a = [1, 2];"
        );
        assert_eq!(
            session.fail_run(&format!("{src} read(a, 0)")),
            SourceFailureKind::DivisionByZero,
            "{whole}"
        );
        assert_val_eq!(
            session.run(&format!("{src} read(a, 1)")),
            expected_array_infer([int(1), int(2)]),
            "{whole}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn transfers_out_of_a_failing_projection_propagate() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // `p->[y]` stays open while the later argument transfers out; its slide then fails, and the
    // transferred value must be dropped.
    // The arguments are mutable: a member that serves reads does nothing after its `yield`.
    let head = "struct P { a: [int], d: int }\n\
        subscript y(p: &mut P) -> [int] { mut { let mut local = p.a; yield local; idiv(1, p.d); () } }\n\
        subscript z(p: &mut P) -> [int] { mut { let mut local = p.a; yield local; idiv(1, p.d); () } }\n\
        fn combine(a: &mut [int], b: [int]) -> [int] { a }\n";
    let call = |d: i32| {
        format!(
            "let mut p = P {{ a: [5], d: {d} }}; let mut q = P {{ a: [6], d: 1 }}; read(p, q, {d})"
        )
    };
    for body in [
        "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(p->[y], return [3]) }",
        "fn read(p: &mut P, q: &mut P, d: int) -> [int] { loop { combine(p->[y], break [d]) } }",
        "fn read(p: &mut P, q: &mut P, d: int) -> Option<[int]> { combine(p->[y], return Some([d])); None }",
        "fn read(p: &mut P, q: &mut P, d: int) -> [int] { loop { combine(p->[y], if d == 0 { break [1] } else { return [2] }) } }",
        // Nested projections, the inner one succeeding: a transfer leaves through the outermost
        // projection it crosses.
        "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(p->[y], combine(q->[z], return [3])) }",
        "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(p->[y], loop { combine(q->[z], break [d]) }) }",
    ] {
        let src = format!("{head}{body}\n{}", call(0));
        assert_eq!(
            session.fail_run(&src),
            SourceFailureKind::DivisionByZero,
            "{body}"
        );
    }
    // When the slides succeed, the transfers complete.
    for (body, expected) in [
        (
            "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(p->[y], return [3]) }",
            3,
        ),
        (
            "fn read(p: &mut P, q: &mut P, d: int) -> [int] { loop { combine(p->[y], break [d + 1]) } }",
            2,
        ),
        (
            "fn read(p: &mut P, q: &mut P, d: int) -> [int] { loop { combine(p->[y], if d == 0 { break [1] } else { return [4] }) } }",
            4,
        ),
        (
            "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(p->[y], combine(q->[z], return [3])) }",
            3,
        ),
        (
            "fn read(p: &mut P, q: &mut P, d: int) -> [int] { combine(q->[z], loop { combine(p->[y], break [d]) }) }",
            6,
        ),
    ] {
        let src = format!("{head}{body}\n{}[0]", call(1));
        assert_val_eq!(session.run(&src), int(expected), "{body}");
    }
    // A generic function needs `Value` for the transferred value only to drop it then.
    let src = format!(
        "{head}trait Comb<T> {{ fn comb(a: &mut T, b: T) -> T; }}\n\
        impl Comb for [int] {{ fn comb(a: &mut [int], b: [int]) -> [int] {{ a }} }}\n\
        fn read(r, f) {{ comb(r->[y], return f()) }}\n\
        let mut p = P {{ a: [1], d: 0 }}; read(p, || [5])"
    );
    assert_eq!(session.fail_run(&src), SourceFailureKind::DivisionByZero);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn values_transferred_out_of_a_failing_projection_are_destroyed() {
    let mut session = TestSession::new();
    session.allow_experimental();
    session.allow_unsafe();
    // The destructor never returns, so running it exhausts the fuel instead of reporting the
    // slide's failure. A zero-sized value needs its destructor too. The argument is mutable: its
    // accessor stays open while the next argument transfers out of it, where one taken by value
    // would have ended before.
    for probe in ["Probe(int)", "Probe {}"] {
        let value = if probe == "Probe {}" {
            "Probe {}"
        } else {
            "Probe(3)"
        };
        let src = format!(
            "struct {probe}\n\
            impl Value for Probe {{\n\
                fn eq(a: Probe, b: Probe) -> bool {{ true }}\n\
                fn to_string(a: Probe) -> string {{ \"probe\" }}\n\
                fn hash(a: Probe, s: &mut hasher) {{ () }}\n\
                fn clone(a: Probe) -> Probe {{ {value} }}\n\
                fn drop(a: &mut Probe) {{ loop {{}} }}\n\
            }}\n\
            struct P {{ a: [int], d: int }}\n\
            subscript y(p: &mut P) -> [int] {{ mut {{ let mut local = p.a; yield local; idiv(1, p.d); () }} }}\n\
            fn combine(a: &mut [int], b: [int]) -> [int] {{ a }}\n\
            fn read(p: &mut P) -> Probe {{ combine(p->[y], return {value}); {value} }}\n\
            let mut p = P {{ a: [1], d: 0 }};\n\
            read(p)"
        );
        let output = session.compile(&src);
        let entry = output.expr.expect("test source should have an expression");
        let limits = ReferenceInterpreterLimits::default().with_fuel_limit(Some(10_000));
        for target in ExecutionTarget::ALL {
            let error = session
                .session_mut()
                .run_entry_with_limits(target, output.module_id, entry, vec![], limits)
                .expect_err("the destructor must run");
            assert_eq!(
                error.kind(),
                RuntimeErrorKind::SandboxViolation(SandboxViolationKind::FuelExhausted),
                "{probe} on {target:?}"
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failing_projection_slide_after_a_generic_result_propagates() {
    let mut session = TestSession::new();
    session.allow_experimental();
    // `s` is generic over the field type and needs only `Grab` for it: dropping its result when
    // the slide of `y`'s `mut` member fails requires `Value` too. A field's `ref` member cannot
    // fail after its `yield`: it may not act there.
    let src = "struct P { a: [int], d: int }\n\
        subscript P.y(self) -> [int] {\n\
            ref { let local = self.a; yield local }\n\
            mut { let mut local = self.a; yield local; idiv(1, self.d); self.a = local }\n\
        }\n\
        trait Grab<T> { fn grab(a: &mut T) -> T; }\n\
        impl Grab for [int] { fn grab(a: &mut [int]) -> [int] { a } }\n\
        fn s(mut r) { grab(r.y) }\n\
        s(P { a: [1], d: 0 })";
    assert_eq!(session.fail_run(src), SourceFailureKind::DivisionByZero);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callables_in_local_variant_payloads_are_called_in_place() {
    let mut session = TestSession::new();
    // A split variant's payload holding a function is read by the call through it.
    for (source, expected) in [
        (
            "fn f(c: bool, k: int) -> int { let v = if c { Some(|x| x + k) } else { None }; match v { Some(g) => g(1), None => 0 } } f(true, 2) + f(false, 2)",
            3,
        ),
        (
            "fn f(c: bool, a: [int]) -> int { let v = if c { Both(a, |x| x * 2) } else { Neither }; match v { Both(b, g) => g(len(b)), _ => 0 } } f(true, [1, 2]) + f(false, [1])",
            4,
        ),
    ] {
        assert_val_eq!(session.run(source), int(expected));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failure_after_partial_result_construction_propagates() {
    let mut session = TestSession::new();
    for src in [
        "fn s(f: (int) -> int ! fallible) -> Option<int> { Some(f(1)) }\ns(|x| idiv(x, 0))",
        "fn t(f: (int) -> int ! fallible) -> (int, int) { (1, f(1)) }\nt(|x| idiv(x, 0))",
        "fn u(f: (int) -> int ! fallible) -> Option<(int, int)> { Some((1, f(1))) }\nu(|x| idiv(x, 0))",
        "fn k(d) { let mut it = iter([1, 2]) |> map(|x| idiv(x, d)); next(it) }\nk(0)",
        // Results owning resources.
        "fn t(f: (int) -> int ! fallible) -> ([int], int) { ([1, 2], f(1)) }\nt(|x| idiv(x, 0))",
        "fn u(f: (int) -> int ! fallible) -> Option<([int], int)> { Some(([1], f(1))) }\nu(|x| idiv(x, 0))",
        "fn v(f: (int) -> [int] ! fallible) -> Option<[int]> { Some(f(1)) }\nv(|x| [idiv(x, 0)])",
        "fn h(f: (int) -> int ! fallible) -> Option<Option<[int]>> { Some(Some([f(1)])) }\nh(|x| idiv(x, 0))",
        "fn g(x, f: (int) -> int ! fallible) { Some((x, f(1))) }\ng([1], |x| idiv(x, 0))",
        // A recursive payload is allocated separately and released before the result is cleared.
        "enum Tree { Leaf, Node(Tree, [int], int) }\nfn mk(f: (int) -> int ! fallible) -> Tree { Tree::Node(Tree::Node(Tree::Leaf, [2], 3), [1], f(1)) }\nmk(|x| idiv(x, 0))",
    ] {
        assert_eq!(session.fail_run(src), SourceFailureKind::DivisionByZero);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failure_into_a_reused_result_slot_propagates() {
    // The callback's result slot still holds the previous call's result when a later call fails.
    let mut session = TestSession::new();
    assert_eq!(
        session
            .fail_run("fn g(v, a: [int]) { a |> filter(|y| idiv(v, y) > 3) }\nlen(g(1, [3, 0]))"),
        SourceFailureKind::DivisionByZero
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inlined_pure_callback_of_a_fallible_parameter_is_called_directly() {
    // Inlining the wrappers binds the callback parameter, typed `! fallible`, to a pure function.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc::indoc! { r#"
            trait Apply<Self |-> ! E> { fn apply(s: Self, x: int, f: (int) -> int ! E) -> int ! E; }
            struct S { v: int }
            struct W<T>(T)
            impl Apply for <Self = S |-> ! E = fallible> {
                fn apply(s, x, f) { f(idiv(x, s.v)) }
            }
            impl<T ! E> Apply for <Self = W<T> |-> ! E = E>
            where
                T: Apply<! E = E>
            {
                fn apply(s, x, f) { apply(s.0, x, f) }
            }
            apply(W(W(W(S { v: 2 }))), 6, |z| z * 5)
        "# }),
        int(15)
    );
}
