// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use crate::harness::{RunMode, TestSession, bool_value, int, string};
use ferlium::{
    compiler::error::{CompilationErrorImpl, SourceFailureKind},
    format::FormatWith,
    hir::{
        self, ENodeArena, ENodeId, NodeKind, function::ArgConvention, value::VariantPayloadStorage,
    },
    module::{
        LocalDeclId, LocalStorage, Module, ResolvedLocalClone, ResolvedLocalDrop,
        ResolvedTakeLocalValueMode, ShowModuleWithOptions,
    },
};
use ustr::ustr;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_reads_mutates_and_replaces_through_generic_aliases() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        fn assign<T>(slot: &mut T, value: T) { slot = value; }
        fn set_payload(value, payload) { value.payload = payload; }
        let mut value = testing::make_clone_tracked();
        let before = value.readonly;
        value.payload += 2;
        assign(value.self_member.payload, 11);
        set_payload(value, 13);
        before * 100 + value.payload
    "#
        ),
        int(713)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_owned_replacement_drops_detached_value_once() {
    let mut session = TestSession::new();
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
        testing::reset_native_drops();
        let during = {
            let mut value = testing::make_clone_tracked();
            value.self_member = testing::make_clone_tracked();
            testing::native_drop_count()
        };
        during * 10 + testing::native_drop_count()
    "#
        ),
        int(12)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_checked_read_and_write_propagate_failures() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            "let mut v = testing::make_clone_tracked();
             v.checked_payload = 12;
             v.checked_payload"
        ),
        int(12)
    );
    for access in ["v.checked_payload", "v.checked_payload = 12"] {
        assert_eq!(
            session.fail_run(&format!(
                "let mut v = testing::make_clone_tracked(); v.payload = -1; {access}"
            )),
            SourceFailureKind::InvalidArgument("negative native member".into())
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_failure_preserves_owner_and_cleans_up() {
    for mode in RunMode::UNOPTIMIZED_INTERPRETERS {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert!(
            session
                .try_run(
                    r#"
            testing::reset_native_drops();
            let mut value = testing::make_clone_tracked();
            value.checked_payload = -1;
            value.checked_payload = 12;
        "#
                )
                .is_err()
        );
        assert_val_eq!(session.run("testing::native_drop_count()"), int(1));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_permissions_and_receiver_aliasing() {
    let mut session = TestSession::new();
    session.fail_compilation(
        r#"
        let mut value = testing::make_clone_tracked();
        value.readonly = 2;
    "#,
    );
    session
        .fail_compilation(
            r#"
        fn change(a: &mut int, b: &mut int) { a = 1; b = 2; }
        let mut value = testing::make_clone_tracked();
        change(value.payload, value.self_member.payload);
    "#,
        )
        .expect_mutable_paths_overlap();
    assert_val_eq!(session.run("testing::make_clone_tracked().payload"), int(7));
    assert_val_eq!(
        session.run("testing::make_clone_tracked().self_member.payload"),
        int(7)
    );
    assert_val_eq!(
        session.run("let value = testing::make_clone_tracked().self_member; value.payload"),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_drop_destroys_aggregate_members_once() {
    let mut session = TestSession::new();
    // Exact lifecycle counts are instrumentation, not observable Value semantics.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            testing::reset_native_drops();
            {
                let pair = (testing::make_clone_tracked(), testing::make_clone_tracked());
                testing::clone_tracked_payload(pair.0);
                testing::clone_tracked_payload(pair.1);
            };
            testing::native_drop_count()
            "#,
        ),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_drop_destroys_replaced_values_before_scope_exit() {
    let mut session = TestSession::new();
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            testing::reset_native_drops();
            let during = {
                let mut value = testing::make_clone_tracked();
                value = testing::make_clone_tracked();
                testing::clone_tracked_payload(value);
                testing::native_drop_count()
            };
            during * 10 + testing::native_drop_count()
            "#,
        ),
        int(12)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_drop_destroys_values_once_on_source_failure() {
    for mode in RunMode::UNOPTIMIZED_INTERPRETERS {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert!(
            session
                .try_run(
                    r#"
                    testing::reset_native_drops();
                    let value = testing::make_clone_tracked();
                    testing::clone_tracked_payload(value);
                    idiv(1, 0)
                    "#,
                )
                .is_err()
        );
        assert_val_eq!(session.run("testing::native_drop_count()"), int(1));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_drops_prepared_rhs_when_destination_fails() {
    for mode in RunMode::UNOPTIMIZED_INTERPRETERS {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert!(
            session
                .try_run(
                    r#"
            testing::reset_native_drops();
            testing::reset_clone_tracked_clones();
            let mut values = [];
            values[0] = testing::make_clone_tracked()
        "#
                )
                .is_err()
        );
        assert_val_eq!(session.run("testing::native_drop_count()"), int(1));
        assert_val_eq!(session.run("testing::clone_tracked_clone_count()"), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_skips_selector_values_when_rhs_exits() {
    for rhs in ["idiv(1, 0)", "{ return 7 }"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        session.without_optimized_mode();
        let result = session.try_run(&format!(
            r#"
                subscript cell(slot: &mut int, value) -> int {{ ref mut {{ slot }} }}
                fn run() -> int {{
                    let mut slot = 0;
                    slot->[cell](testing::make_clone_tracked()) = {rhs};
                    0
                }}
                testing::reset_native_drops();
                testing::reset_clone_tracked_clones();
                run()
            "#
        ));
        assert_eq!(result.is_err(), rhs == "idiv(1, 0)");
        assert_val_eq!(session.run("testing::native_drop_count()"), int(0));
        assert_val_eq!(session.run("testing::clone_tracked_clone_count()"), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_drops_the_owned_rhs_when_a_destination_input_exits() {
    for input in ["idiv(1, 0)", "{ return 7 }"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        session.without_optimized_mode();
        let result = session.try_run(&format!(
            r#"
            subscript cell<T>(slot: &mut T, index: int) -> T {{ mut {{ slot }} }}
            fn run() -> int {{
                let mut slot = testing::make_clone_tracked();
                slot->[cell]({input}) = testing::make_clone_tracked();
                0
            }}
            testing::reset_native_drops();
            testing::reset_clone_tracked_clones();
            run()
        "#
        ));
        assert_eq!(result.is_err(), input == "idiv(1, 0)");
        // Both the initialized slot and its unused replacement are dropped.
        assert_val_eq!(session.run("testing::native_drop_count()"), int(2));
        assert_val_eq!(session.run("testing::clone_tracked_clone_count()"), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_drop_through_generic_value_dictionary() {
    let mut session = TestSession::new();
    // Keep the shared generic body's dictionary dispatch and its owned clone/drop pair.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            fn scoped<T>(value: T) where nothing {
                let mut owned = value;
                ();
            }
            testing::reset_native_drops();
            scoped(testing::make_clone_tracked());
            scoped(1);
            scoped(2.0);
            scoped(true);
            scoped(());
            testing::native_drop_count()
            "#,
        ),
        int(2)
    );
}

fn tracked_probe_value_impl() -> &'static str {
    // Deliberately violates the `Value` ownership laws: `drop` records an observable event, so
    // replacing `clone(x); drop(x)` with a move changes the log. Tests using the log to count exact
    // ownership operations must opt out of optimized MIR when that rewrite can apply.
    r#"
    struct Probe(int)

    impl Value for Probe {
        fn eq(left: Probe, right: Probe) -> bool {
            left.0 == right.0
        }

        fn to_string(value: Probe) -> string {
            to_string(value.0)
        }

        fn hash(value: Probe, state: &mut hasher) {
            hash(value.0, state)
        }

        fn clone(source: Probe) -> Probe {
            Probe(source.0)
        }

        fn drop(target: &mut Probe) {
            testing::record_tracked_drop(target.0);
        }
    }
    "#
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_drop_reachable_without_the_clone_keeps_its_source() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // The clone runs only on one branch; the source's drop after the join must stay, as the other
    // branch reaches it without moving the source.
    let source = format!(
        r#"
        {}
        fn f(c: bool, n: int) -> int {{
            let x = [Probe(n)];
            let r = if c {{
                let mut y = x;
                y[0] = Probe(2);
                2
            }} else {{
                0
            }};
            r + 1
        }}
        testing::reset_tracked_drops();
        // Run-time arguments, so that the call is not evaluated while compiling.
        let n = testing::tracked_drop_log() + 5;
        let r = f(n == 0, n);
        testing::tracked_drop_log() * 10 + r
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(51));
}

fn incrementing_clone_probe_value_impl() -> &'static str {
    // Deliberately violates the `Value` ownership laws: `clone` changes the observable payload and
    // `drop` records an observable event. This makes required ownership operations visible to
    // tests, but must not constrain optimizations that replace a clone followed by the end of the
    // source's lifetime with a move, or borrow a read-only copy while its source remains alive.
    r#"
    struct Probe(int)

    impl Value for Probe {
        fn eq(left: Probe, right: Probe) -> bool {
            left.0 == right.0
        }

        fn to_string(value: Probe) -> string {
            to_string(value.0)
        }

        fn hash(value: Probe, state: &mut hasher) {
            hash(value.0, state)
        }

        fn clone(source: Probe) -> Probe {
            Probe(source.0 + 1)
        }

        fn drop(target: &mut Probe) {
            testing::record_tracked_drop(target.0);
        }
    }
    "#
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_clone_returns_owned_array_without_extra_drop() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Mutating the copy requires independent storage even in optimized modes.
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            let original = [Probe(1), Probe(2)];
            let mut cloned = original;
            cloned[0].0 = 9;
            original[0].0 + cloned[0].0;
            ();
        }};
        testing::tracked_drop_log()
        "#,
        incrementing_clone_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(3921));
}

/// Two custom impls requiring each other once nested their dictionaries endlessly, overflowing the
/// compiler's stack. Found by review.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutually_recursive_custom_value_impls() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(
            r#"
            struct Even<T>(int, T)
            struct Odd<T>(int, T)

            impl<T> Value for Even<T> where T: Value, Odd<T>: Value {
                fn eq(x: Even<T>, y: Even<T>) -> bool { x.0 == y.0 and x.1 == y.1 }
                fn to_string(x: Even<T>) -> string {
                    if x.0 == 0 {
                        let value = to_string(x.1);
                        f"even {value}"
                    } else {
                        let next: Odd<T> = Odd(x.0 - 1, x.1);
                        to_string(next)
                    }
                }
                fn hash(x: Even<T>, state: &mut hasher) { hash(x.1, state) }
                fn clone(x: Even<T>) -> Even<T> { Even(x.0, x.1) }
                fn drop(x: &mut Even<T>) {}
            }

            impl<T> Value for Odd<T> where T: Value, Even<T>: Value {
                fn eq(x: Odd<T>, y: Odd<T>) -> bool { x.0 == y.0 and x.1 == y.1 }
                fn to_string(x: Odd<T>) -> string {
                    if x.0 == 0 {
                        let value = to_string(x.1);
                        f"odd {value}"
                    } else {
                        let next: Even<T> = Even(x.0 - 1, x.1);
                        to_string(next)
                    }
                }
                fn hash(x: Odd<T>, state: &mut hasher) { hash(x.1, state) }
                fn clone(x: Odd<T>) -> Odd<T> { Odd(x.0, x.1) }
                fn drop(x: &mut Odd<T>) {}
            }

            fn show<T>(n: int, x: T) -> string where Even<T>: Value {
                to_string(Even(n, x))
            }

            let three = to_string(Even(3, 7));
            let four = show(4, true);
            let same = Odd(1, 2) == Odd(1, 2);
            f"{three}, {four}, {same}"
            "#
        ),
        string("odd 7, even true, true")
    );
}

/// A type with a custom `Value` impl has no derived one, even where its impl does not apply.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_custom_value_impl_that_does_not_apply_is_not_replaced_by_a_derived_one() {
    let src = r#"
        trait Tag<Self> { fn tag(x: Self) -> int; }
        struct S(int)
        impl Tag for S { fn tag(x) { 0 } }
        struct V<T>(T)
        impl<T> Value for V<T> where T: Value, T: Tag {
            fn eq(x: V<T>, y: V<T>) -> bool { true }
            fn to_string(x: V<T>) -> string { "V" }
            fn hash(x: V<T>, state: &mut hasher) {}
            fn clone(x: V<T>) -> V<T> { V(x.0) }
            fn drop(x: &mut V<T>) {}
        }
    "#;
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(&format!("{src}V(S(1)) == V(S(2))")),
        bool_value(true)
    );
    for expr in [
        "V(1) == V(2)",
        "to_string(V(1))",
        "(V(1), 2) == (V(1), 2)",
        "fn same(a, b) { a == b } same(V(1), V(2))",
    ] {
        match session
            .fail_compilation(&format!("{src}{expr}"))
            .into_inner()
        {
            CompilationErrorImpl::TraitImplNotFound { input_tys, .. } => {
                assert_eq!(input_tys, ["Self = V<int>"], "{expr}")
            }
            other => panic!("expected no Value impl for V<int> in {expr}, got {other:?}"),
        }
    }
}

/// Each level solves its prerequisite once, also when the types hold an effect variable.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_custom_value_impls_are_solved_once() {
    const DEPTH: usize = 24;
    let nested = "V(".repeat(DEPTH) + "Cb(g)" + &")".repeat(DEPTH);
    let src = format!(
        r#"
        struct Cb<T>(T)
        struct V<T>(T)
        impl<T> Value for V<T> where T: Value {{
            fn eq(x: V<T>, y: V<T>) -> bool {{ true }}
            fn to_string(x: V<T>) -> string {{ "V" }}
            fn hash(x: V<T>, state: &mut hasher) {{}}
            fn clone(x: V<T>) -> V<T> {{ V(x.0) }}
            fn drop(x: &mut V<T>) {{}}
        }}
        fn f(g: () -> int) -> string {{ to_string({nested}) }}
        f(|| 1)
        "#
    );
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(session.run(&src), string("V"));
}

/// A prerequisite on a trait without methods has no evidence to build, and must hold all the same.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_custom_value_impl_requires_its_prerequisites_without_methods() {
    let src = r#"
        trait Mark<Self> {}
        struct S(int)
        impl Mark for S {}
        struct V<T>(T)
        impl<T> Value for V<T> where T: Value, T: Mark {
            fn eq(x: V<T>, y: V<T>) -> bool { true }
            fn to_string(x: V<T>) -> string { "V" }
            fn hash(x: V<T>, state: &mut hasher) {}
            fn clone(x: V<T>) -> V<T> { V(x.0) }
            fn drop(x: &mut V<T>) {}
        }
    "#;
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(&format!("{src}to_string(V(S(1)))")),
        string("V")
    );
    match session
        .fail_compilation(&format!("{src}to_string(V(1))"))
        .into_inner()
    {
        CompilationErrorImpl::TraitImplNotFound { input_tys, .. } => {
            assert_eq!(input_tys, ["Self = V<int>"])
        }
        other => panic!("expected no Value impl for V<int>, got {other:?}"),
    }
}

/// A cycle of custom `Value` impls holds as a whole: a prerequisite failing anywhere in it fails
/// each of its impls.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_prerequisite_fails_a_cycle_of_custom_value_impls() {
    let value_impl = |name: &str, prerequisites: &str| {
        format!(
            "struct {name}<T>(T)
            impl<T> Value for {name}<T> where T: Value, {prerequisites} {{
                fn eq(x: {name}<T>, y: {name}<T>) -> bool {{ true }}
                fn to_string(x: {name}<T>) -> string {{ \"{name}\" }}
                fn hash(x: {name}<T>, state: &mut hasher) {{}}
                fn clone(x: {name}<T>) -> {name}<T> {{ {name}(x.0) }}
                fn drop(x: &mut {name}<T>) {{}}
            }}
            "
        )
    };
    let src = format!(
        "trait Tag<Self> {{ fn tag(x: Self) -> int; }}
        struct S(int)
        impl Tag for S {{ fn tag(x) {{ 0 }} }}
        {}{}",
        value_impl("Left", "Right<T>: Value"),
        value_impl("Right", "T: Tag, Left<T>: Value"),
    );
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(&format!(
            "{src}to_string(Left(S(1))) == \"Left\" and to_string(Right(S(1))) == \"Right\""
        )),
        bool_value(true)
    );
    for (expr, missing) in [
        ("to_string(Left(1))", "Self = Left<int>"),
        ("to_string(Right(1))", "Self = Right<int>"),
        // Beside a cycle that holds, in either order.
        (
            "let a = to_string(Left(S(1))); to_string(Left(1))",
            "Self = Left<int>",
        ),
        (
            "let a = to_string(Right(1)); to_string(Right(S(1)))",
            "Self = Right<int>",
        ),
        (
            "fn show(x) { to_string(Left(x)) } show(1)",
            "Self = Left<int>",
        ),
    ] {
        match session
            .fail_compilation(&format!("{src}{expr}"))
            .into_inner()
        {
            CompilationErrorImpl::TraitImplNotFound { input_tys, .. } => {
                assert_eq!(input_tys, [missing], "{expr}")
            }
            other => panic!("expected no Value impl in {expr}, got {other:?}"),
        }
    }
}

/// The layout getters generated for a written `Value` impl are part of its body: the impl requires
/// what they read, implicitly as for its methods, also when none of its methods reads it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn written_value_impl_requires_what_its_layout_getters_read() {
    let value_impl = |name: &str, clause: &str| {
        format!(
            "impl<T> Value for {name}<T> {clause} {{
                fn eq(x: {name}<T>, y: {name}<T>) -> bool {{ true }}
                fn to_string(x: {name}<T>) -> string {{ \"{name}\" }}
                fn hash(x: {name}<T>, state: &mut hasher) {{}}
                fn clone(x: {name}<T>) -> {name}<T> {{ {name}::No }}
                fn drop(x: &mut {name}<T>) {{}}
            }}
            "
        )
    };
    for clause in ["where nothing", ""] {
        // `V` reads `Value<T>` directly; `W` reads `Value<V<T>>`, which `V`'s impl reduces.
        let src = format!(
            "enum V<T> {{ No, Yes(T) }}
            {}enum W<T> {{ No, Yes(V<T>) }}
            {}fn size<T>(x: T) -> int {{ Value::<W<T>>::SIZE }}
            ",
            value_impl("V", clause),
            value_impl("W", clause),
        );
        let mut session = TestSession::new();
        session.allow_unsafe();
        assert_val_eq!(
            session.run(&format!(
                "{src}(
                    Value::<V<(int, int)>>::SIZE - Value::<No | Yes((int, int))>::SIZE,
                    size((1, 2)) - Value::<No | Yes(No | Yes((int, int)))>::SIZE,
                )"
            )),
            tuple!(int(0), int(0)),
            "{clause}"
        );
    }
}

/// A written `Value` impl whose layout reads nothing of a parameter does not require its `Value`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn written_value_impl_requires_only_what_its_layout_getters_read() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(
            r#"
            #[no_derive_value]
            struct Opaque(int)
            enum V<T> { No, Yes(() -> T) }
            impl<T> Value for V<T> where nothing {
                fn eq(x: V<T>, y: V<T>) -> bool { true }
                fn to_string(x: V<T>) -> string { "V" }
                fn hash(x: V<T>, state: &mut hasher) {}
                fn clone(x: V<T>) -> V<T> { V::No }
                fn drop(x: &mut V<T>) {}
            }
            Value::<V<Opaque>>::SIZE - Value::<V<int>>::SIZE
            "#
        ),
        int(0)
    );
}

/// A read of the layout getters of a written `Value` impl that its clause cannot answer is an error
/// at the impl, as it would be in a method.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn written_value_impl_must_answer_what_its_layout_getters_read() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    match session
        .fail_compilation(
            r#"
            trait Tag<Self> { fn tag(x: Self) -> int; }
            enum W<T> { No, Yes(T) }
            impl<T> Value for W<T> where T: Tag {
                fn eq(x: W<T>, y: W<T>) -> bool { true }
                fn to_string(x: W<T>) -> string { "W" }
                fn hash(x: W<T>, state: &mut hasher) {}
                fn clone(x: W<T>) -> W<T> { W::No }
                fn drop(x: &mut W<T>) {}
            }
            enum V<T> { No, Yes(W<T>) }
            impl<T> Value for V<T> where nothing {
                fn eq(x: V<T>, y: V<T>) -> bool { true }
                fn to_string(x: V<T>) -> string { "V" }
                fn hash(x: V<T>, state: &mut hasher) {}
                fn clone(x: V<T>) -> V<T> { V::No }
                fn drop(x: &mut V<T>) {}
            }
            "#,
        )
        .into_inner()
    {
        CompilationErrorImpl::UndeclaredRequirement { requirement, .. } => {
            assert_eq!(requirement, "T: Tag")
        }
        other => panic!("expected an undeclared `T: Tag`, got {other:?}"),
    }
}

/// A written `Value` impl that writes its layout constants reads nothing for them, so it does not
/// require what the layout of its type would.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn written_value_layout_constants_require_nothing() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let shape = "No | Yes(No | Yes(() -> int))";
    let mut layout = |name: &str| {
        *session
            .run(&format!("Value::<{shape}>::{name}"))
            .as_primitive_ty::<isize>()
            .unwrap()
    };
    let (size, align) = (layout("SIZE"), layout("ALIGN"));
    assert_val_eq!(
        session.run(&format!(
            r#"
            trait Tag<Self> {{ fn tag(x: Self) -> int; }}
            enum W<T> {{ No, Yes(() -> T) }}
            impl<T> Value for W<T> where T: Tag {{
                fn eq(x: W<T>, y: W<T>) -> bool {{ true }}
                fn to_string(x: W<T>) -> string {{ "W" }}
                fn hash(x: W<T>, state: &mut hasher) {{}}
                fn clone(x: W<T>) -> W<T> {{ W::No }}
                fn drop(x: &mut W<T>) {{}}
            }}
            enum V<T> {{ No, Yes(W<T>) }}
            impl<T> Value for V<T> where nothing {{
                const SIZE = {size};
                const ALIGN = {align};
                fn eq(x: V<T>, y: V<T>) -> bool {{ true }}
                fn to_string(x: V<T>) -> string {{ "V" }}
                fn hash(x: V<T>, state: &mut hasher) {{}}
                fn clone(x: V<T>) -> V<T> {{ V::No }}
                fn drop(x: &mut V<T>) {{}}
            }}
            (Value::<V<int>>::SIZE, Value::<V<int>>::ALIGN)
            "#
        )),
        tuple!(int(size), int(align))
    );
}

/// A unit-shaped generic type has no data to copy, so its derived `Value::clone` must construct a
/// fresh value rather than copy the whole one — a `memcpy` of a generic named type is not
/// statically trivially copyable, and lowering emitted MIR the verifier rejects. Found by the
/// grammar fuzzer.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn empty_generic_struct_derives_value() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            struct Empty<T>;

            fn count(first: Empty<int>, second: Empty<int>) -> int { 2 }

            let value = Empty;
            count(value, value)
            "#
        ),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_generic_struct_auto_derives_value() {
    let mut session = TestSession::new();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            struct Wrapper<T>(T)

            fn clone_wrapper<T>(value: T) -> Wrapper<T>
            where nothing {
                let mut wrapped = Wrapper(value);
                wrapped
            }

            clone_wrapper(41).0
            "#
        ),
        int(41)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_at_block_exit() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            let owned = Probe(4);
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(4));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drops_run_in_reverse_order() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            let first = Probe(1);
            let second = Probe(2);
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_on_loop_break() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        loop {{
            let first = Probe(1);
            let second = Probe(2);
            break;
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_owned_temporary_is_dropped_before_break() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        loop {{
            Probe(1);
            break;
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn call_argument_temp_is_dropped_when_later_argument_breaks() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn combine(value: Probe, other: int) -> int {{
            value.0 + other
        }}

        testing::reset_tracked_drops();
        let observed = loop {{
            combine(Probe(6), break 8)
        }};
        observed * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

// A `match` materializes its scrutinee into an owned local; when an arm binds the payload by
// reference (so the scrutinee stays live), that local must be dropped on block exit.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_scrutinee_temporary_is_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        match Some(Probe(7)) {{
            Some(p) => p.0,
            None => 0,
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_on_loop_continue() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let mut i = 0;
        loop {{
            let owned = Probe(i + 1);
            i += 1;
            if i < 3 {{ continue }};
            break;
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(123));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_on_outer_loop_break() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        'outer: loop {{
            let outer = Probe(1);
            loop {{
                let inner = Probe(2);
                break 'outer;
            }}
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_on_outer_loop_continue() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let mut i = 0;
        'outer: loop {{
            let outer = Probe(i + 1);
            i += 1;
            loop {{
                let inner = Probe(i + 4);
                if i < 3 {{ continue 'outer }};
                break 'outer;
            }}
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(516273));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_drop_drops_captured_values() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Mutating the original and observing the closure requires independent capture storage.
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let observed = {{
            let mut captured = Probe(7);
            let f = || captured.0;
            captured.0 = 8;
            f()
        }};
        observed * 100 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    // Calling the closure lends its environment, and the body only reads the capture, so nothing
    // is copied: scope exit drops the closure's capture (7) and the mutated original (8), observed
    // 7 * 100 + drop log 78.
    assert_val_eq!(session.run(&source), int(778));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_returning_a_capture_of_a_mutable_variable_returns_a_copy() {
    let mut session = TestSession::new();
    // The body names the capture through a copy that aliases the lent environment; returning it,
    // explicitly or as the tail, must clone rather than move out of the environment.
    assert_val_eq!(
        session.run(
            r#"
            let mut captured = [1];
            let f = || { return captured; };
            let g = || captured;
            let h = |x| { if x { return captured; }; array_append(captured, 2); captured };
            (f(), f(), g(), h(true), h(false), h(false), captured)
            "#
        ),
        tuple!(
            int_a![1],
            int_a![1],
            int_a![1],
            int_a![1],
            int_a![1, 2],
            int_a![1, 2],
            int_a![1]
        )
    );
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let observed = {{
            let mut captured = Probe(7);
            let f = || {{ return captured; }};
            let a = f();
            let b = f();
            a.0 * 100 + b.0 * 10 + captured.0
        }};
        observed * 10000 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    // Each call returns its own clone; scope exit drops both (7, 7), the closure's capture (7) and
    // the original (7).
    assert_val_eq!(session.run(&source), int(7777777));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closures_outliving_their_frame_own_their_environment() {
    // Construction moves the captures into the closure's own environment, so a call after the
    // building frame returned, and other frames reused its stack, still reads the captured values.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            fn make_fn() { let x = 1; |y| x + y }
            fn make_vec() { let mut v = [1, 2]; array_append(v, 3); |y| len(v) + y }
            fn use_them() {
                let f = make_fn();
                let g = make_vec();
                let big = [9, 9, 9, 9];
                (f(10), g(10), f(20), g(20), len(big))
            }
            use_them()
            "#
        ),
        tuple!(int(11), int(13), int(21), int(23), int(4))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_overwriting_its_own_storage_keeps_its_environment() {
    // The call lends the closure's environment for its whole duration, so the body must not be able
    // to drop that closure: the callee is a snapshot of `fs[0]`, which the body's write does not reach.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            enum Slot { Call((&mut [Slot]) -> int), Empty }
            fn run() -> int {
                let n = [1, 2, 3];
                let mut fs = [Call(|s| { s[0] = Empty; len(n) })];
                match fs[0] { Call(f) => f(fs), Empty => 0 }
            }
            run()
            "#
        ),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closure_mutating_a_capture_mutates_a_copy_per_call() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let observed = {{
            let mut captured = Probe(7);
            let f = || {{ captured.0 = captured.0 + 1; captured.0 }};
            let calls = f() * 10 + f();
            calls * 10 + captured.0
        }};
        observed * 10000 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    // Each call starts from the captured value and drops its mutated copy (8, 8); scope exit
    // drops the closure's capture (7) and the original (7): observed 887, drop log 8877.
    assert_val_eq!(session.run(&source), int(8878877));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_value_dictionary_for_function_type_is_compiler_provided() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            fn render<T>(value: T) -> string
            where nothing {
                to_string(value)
            }

            let f: (int) -> int = |x| x + 1;
            render(f)
            "#
        ),
        string("<function>")
    );
}

fn mir_function<'a>(module: &'a str, header_fragment: &str) -> &'a str {
    let start = module.find(header_fragment).unwrap_or_else(|| {
        panic!("expected MIR function containing `{header_fragment}`:\n{module}")
    });
    let rest = &module[start..];
    let end = rest.find("\nfn ").unwrap_or(rest.len());
    &rest[..end]
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generated_value_to_string_appends_static_pieces_without_materializing_them() {
    let mut session = TestSession::new();
    let module = session.emit_mir(
        r#"
        struct Pair(int, int)
        to_string(Pair(1, 2))
        "#,
    );
    let body = mir_function(&module, "fn std::Value<<test>::Pair>::to_string");

    assert_eq!(
        body.matches("call std::string_from_static").count(),
        1,
        "only the initial builder string should be materialized:\n{body}"
    );
    assert_eq!(
        body.matches("call no_value std::string_push_static_str")
            .count(),
        2,
        "tuple delimiter pieces should append as StaticStr:\n{body}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generated_value_hash_writes_static_markers_without_materializing_strings() {
    let mut session = TestSession::new();
    let module = session.emit_mir(
        r#"
        enum Flag { Off, On(int) }
        let mut state = hasher_new();
        hash(Flag::On(1), state)
        "#,
    );
    let body = mir_function(&module, "fn std::Value<<test>::Flag>::hash");

    assert!(
        body.contains("call no_value std::hasher_write_static_str"),
        "variant tags should be written as StaticStr:\n{body}"
    );
    assert!(
        !body.contains("call no_value std::hasher_write_string"),
        "generated hash markers should not materialize owned strings:\n{body}"
    );
    assert!(
        !body.contains("call std::string_from_static"),
        "generated hash markers should not allocate strings:\n{body}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn non_place_indirect_let_argument_uses_explicit_temp_cleanup() {
    let mut session = TestSession::new();
    let compiled = session.compile(
        r#"
        fn id(value: string) -> string { value }
        id("hello")
        "#,
    );
    let expr = compiled.expr.expect("expected expression");
    let module = session.session().expect_fresh_module(compiled.module_id);
    let function = module.get_function_by_id(expr).unwrap();
    let arg_local = function
        .locals
        .position(|local| local.name.0 == ustr("$arg"))
        .expect("expected an explicit argument temporary local");
    assert!(matches!(
        function.locals[arg_local].storage,
        LocalStorage::Owned { .. }
    ));
    assert!(
        module.hir_arena.iter().any(|(_, node)| {
            matches!(
                &node.kind,
                NodeKind::Block(block) if block.cleanup.contains(&arg_local)
            )
        }),
        "argument temporary should be cleaned by ordinary block cleanup"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trivial_copy_rvalues_stay_direct_in_final_hir() {
    let mut session = TestSession::new();
    let compiled = session.compile("1 + 1");
    let expr = compiled.expr.expect("expected expression");
    let function = session
        .session()
        .expect_fresh_module(compiled.module_id)
        .get_function_by_id(expr)
        .unwrap();

    assert!(
        function
            .locals
            .iter()
            .all(|local| local.name.0 != ustr("$arg")),
        "TrivialCopy rvalues should not acquire call-only owned temporaries"
    );
}

fn expression_cleanup_drop_modes(
    session: &mut TestSession,
    source: &str,
) -> Vec<ResolvedLocalDrop> {
    let module_and_expr = session.compile(source);
    let compiled_expr = module_and_expr
        .expr
        .expect("source should compile to a root expression");
    let module = session
        .session()
        .expect_fresh_module(module_and_expr.module_id);
    let function = module.get_function_by_id(compiled_expr).unwrap();

    module
        .hir_arena
        .iter()
        .filter_map(|(_, node)| match &node.kind {
            NodeKind::Block(block) => Some(block),
            _ => None,
        })
        .flat_map(|block| &block.cleanup)
        .filter_map(|local_id| function.locals.get(*local_id)?.local_drop().copied())
        .collect()
}

fn find_return_value(arena: &ENodeArena, node: ENodeId) -> Option<ENodeId> {
    match &arena[node].kind {
        NodeKind::Return(value) => Some(*value),
        NodeKind::Block(block) => block
            .body
            .iter()
            .find_map(|node| find_return_value(arena, *node)),
        NodeKind::Case(case) => case
            .alternatives
            .iter()
            .map(|(_, node)| *node)
            .chain(std::iter::once(case.default))
            .find_map(|node| find_return_value(arena, node)),
        NodeKind::Loop(node) => find_return_value(arena, node.body),
        _ => None,
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_array_literal_with_immediate_elements_uses_semantic_drop() {
    let mut session = TestSession::new();

    let drops = expression_cleanup_drop_modes(&mut session, r#"{ ["hello", "world"]; () }"#);

    assert!(
        drops
            .iter()
            .any(|drop| !matches!(drop, ResolvedLocalDrop::Skip)),
        "discarded array literals must run semantic Value::drop before storage release"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_tuple_literal_with_owned_string_elements_uses_semantic_drop() {
    let mut session = TestSession::new();

    let drops = expression_cleanup_drop_modes(&mut session, r#"{ ("hello", "world"); () }"#);

    assert!(
        drops
            .iter()
            .any(|drop| !matches!(drop, ResolvedLocalDrop::Skip)),
        "a tuple containing owned strings must run semantic drop"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn indexed_array_literal_owned_temp_uses_semantic_drop() {
    let mut session = TestSession::new();

    let drops = expression_cleanup_drop_modes(&mut session, r#"["hello", "world"][0]"#);

    assert!(
        drops
            .iter()
            .any(|drop| !matches!(drop, ResolvedLocalDrop::Skip)),
        "owned temporaries synthesized for array literals must run semantic Value::drop"
    );
}

/// The compile-time execution contract, observed: a function the effect system considers pure may
/// be evaluated while compiling, and its locals' drops run *then* rather than at run time.
///
/// The drop log therefore stays empty at run time. This is why the drop-counting tests above opt out
/// of the optimized mode: the language declares `Value::drop` effect-free, so instrumentation inside
/// a drop is invisible to the effect system and cannot hold folding back. See
/// `doc/runtime-sandboxing.md`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compile_time_evaluation_runs_drops_while_compiling() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.only_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            let probe = Probe(1);
            5
        }}

        testing::reset_tracked_drops();
        run() * 100 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(500));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drops_run_before_early_return() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            let first = Probe(1);
            let second = Probe(2);
            return 5;
        }}

        testing::reset_tracked_drops();
        run() * 100 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(521));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn block_result_moves_owned_local_without_dropping_it() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> Probe {{
            let other = Probe(1);
            let result = Probe(2);
            result
        }}

        testing::reset_tracked_drops();
        let moved = run();
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn return_moves_owned_local_without_dropping_it() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> Probe {{
            let other = Probe(3);
            let result = Probe(4);
            return result;
        }}

        testing::reset_tracked_drops();
        let moved = run();
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn return_value_is_not_wrapped_in_cleanup_block() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn run() -> Probe {{
            let other = Probe(3);
            let result = Probe(4);
            return result;
        }}
        "#,
        tracked_probe_value_impl()
    );
    let module_id = session.compile(&source).module_id;
    let module = session.session().expect_fresh_module(module_id);
    let run = module.get_function(ustr("run")).unwrap();
    let entry = run.get_code_entry().unwrap();
    let return_value = find_return_value(&module.hir_arena, entry).unwrap();

    assert!(
        matches!(
            module.hir_arena[return_value].kind,
            NodeKind::TakeLocalValue(_)
        ),
        "return should carry the prepared value directly, not a cleanup wrapper block"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn break_moves_owned_loop_local_without_dropping_it() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let moved = loop {{
            let other = Probe(5);
            let result = Probe(6);
            break result;
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn labeled_break_moves_target_loop_local_and_drops_intervening_locals() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let moved = 'outer: loop {{
            let outer_other = Probe(5);
            let result = Probe(6);
            loop {{
                let inner = Probe(4);
                break 'outer result;
            }}
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(45));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn break_clones_owned_outer_local_when_loop_does_not_exit_its_scope() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Mutating the break result while retaining the source makes its clone necessary.
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        let source = Probe(7);
        let mut moved = loop {{
            break source;
        }};
        moved.0 += 1;
        moved.0 * 100 + source.0 * 10 + testing::tracked_drop_log()
        "#,
        incrementing_clone_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(970));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_mut_let_drop_uses_value_dictionary() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This asserts exact calls to the deliberately observable `Probe::drop`; dead-lifetime
    // elimination is entitled to remove `owned`'s clone and drop under the `Value` law.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn scoped<T>(value: T)
        where nothing {{
            let mut owned = value;
            ();
        }}

        testing::reset_tracked_drops();
        scoped(Probe(8));
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(88));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_overwrite_drops_old_value() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            let mut value = Probe(1);
            value = Probe(2);
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(12));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn field_assignment_overwrite_drops_old_value() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        struct Wrapper<T>(T)

        testing::reset_tracked_drops();
        {{
            let mut wrapper = Wrapper(Probe(3));
            wrapper.0 = Probe(4);
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(34));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn owned_function_argument_is_dropped_at_function_exit() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn consume(value: Probe) {{
            ();
        }}

        testing::reset_tracked_drops();
        consume(Probe(5));
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn alias_bindings_are_not_dropped_separately() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            let original = Probe(3);
            let alias = original;
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn let_binding_from_mutable_generic_place_owns_snapshot() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn swap<T>(a: &mut T, b: &mut T)
        where nothing {{
            let temp = b;
            b = a;
            a = temp;
        }}

        let mut values = [Probe(0), Probe(1)];
        swap(values[0], values[1]);
        values[0].0 * 10 + values[1].0
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(10));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_let_from_mutable_place_uses_value_clone_and_owns_snapshot() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn snapshot<T>(slot: &mut T) -> T
        where nothing {{
            let owned = slot;
            owned
        }}

        testing::reset_tracked_drops();
        let observed = {{
            let mut source = Probe(2);
            let copy = snapshot(source);
            source = Probe(5);
            copy.0 * 10 + source.0
        }};
        observed * 1000 + testing::tracked_drop_log()
        "#,
        incrementing_clone_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(35235));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_owned_argument_from_mutable_place_uses_value_clone_and_owns_snapshot() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        struct Wrapper<T>(T)

        fn wrap<T>(value: T) -> Wrapper<T>
        where nothing {{
            Wrapper(value)
        }}

        testing::reset_tracked_drops();
        let observed = {{
            let mut source = Probe(2);
            let wrapped = wrap(source);
            source = Probe(5);
            wrapped.0.0 * 10 + source.0
        }};
        observed * 1000 + testing::tracked_drop_log()
        "#,
        incrementing_clone_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(35235));
}

/// A sum type whose cases carry nothing is just a tag, so it is trivially copyable and needs no
/// drop — as a fieldless enum is `Copy` in Rust. A unit payload counts as carrying nothing.
///
/// `Ordering` is the case that matters in practice: every integer comparison produces one, and
/// before this each produced a call to a nine-block derived drop that stored unit in every arm.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn payload_free_sum_types_need_no_drop() {
    let mut session = TestSession::new();
    let mir = session.session_mut().emit_mir(
        "tc",
        "fn compare(a: int, b: int) -> bool { a < b }\n\
         fn loop_control(n: int) -> int { let mut t = 0; for i in 0..n { t = t + i }; t }",
    );
    assert!(
        !mir.contains("Value<Equal | Greater | Less>::drop"),
        "comparing integers must not drop the Ordering it produces:\n{mir}"
    );
    assert!(
        !mir.contains("Value<Break | Continue"),
        "a sum type whose only payload is unit carries nothing to drop:\n{mir}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_sum_type_with_a_trivial_payload_needs_no_drop() {
    let mut session = TestSession::new();
    let mir = session.session_mut().emit_mir(
        "tc",
        "fn loop_sum(n: int) -> int { let mut t = 0; for i in 0..n { t = t + i }; t }",
    );
    let body = mir
        .split("\nfn ")
        .next()
        .expect("loop_sum is emitted first");
    assert!(
        !body.contains("Value<None | Some (std::int)>::drop"),
        "the iterator's inline Option<int> is representation-copyable:\n{body}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_sum_type_with_an_owned_payload_keeps_its_drop() {
    let mut session = TestSession::new();
    let mir = session.session_mut().emit_mir(
        "owned_variant",
        "enum MaybeText { None, Some(string) }\n\
         fn discard() { let value = MaybeText::Some(\"owned\"); }",
    );
    assert!(
        mir.contains("drop MaybeText")
            && mir.contains("Value<owned_variant::MaybeText>::drop#impl"),
        "an inline variant containing a managed payload keeps semantic drop:\n{mir}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn concrete_trivial_copy_call_argument_uses_let_convention() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn id(value: int) -> int {
            value
        }

        id(1)
        "#,
    );

    assert!(
        module.hir_arena.iter().any(|(_, node)| {
            let NodeKind::StaticApply(app) = &node.kind else {
                return false;
            };
            app.arguments
                .iter()
                .any(|argument| matches!(argument.passing, ArgConvention::Let))
        }),
        "expected concrete int call argument to use the Let convention"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_concrete_trivial_copy_place_lowers_to_snapshot_copy() {
    let source = r#"
        fn snapshot(slot: &mut int) -> int {
            let copy = slot;
            slot = 9;
            copy
        }

        let mut source = 1;
        let copy = snapshot(source);
        source = 2;
        copy * 10 + source
    "#;

    let mut compile_session = TestSession::new();
    let module_id = compile_session.compile(source).module_id;
    let compiler_session = compile_session.session();
    let module = compiler_session.expect_fresh_module(module_id);
    assert!(
        module.hir_arena.iter().any(|(_, node)| matches!(
            node.kind,
            NodeKind::CloneValue(hir::CloneValue {
                clone: ResolvedLocalClone::TrivialCopy,
                ..
            })
        )),
        "expected mutable int place materialization to lower through trivial-copy CloneValue"
    );
    assert!(
        !module.hir_arena.iter().any(|(_, node)| matches!(
            node.kind,
            NodeKind::CloneValue(hir::CloneValue {
                clone: ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_),
                ..
            })
        )),
        "expected no non-trivial clone for trivial-copy materialization"
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), int(12));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inferred_mutable_let_clone_resolves_to_trivial_copy_after_unification() {
    let source = r#"
        fn snapshot(slot) -> int {
            let copy = slot;
            copy
        }

        let mut source = 1;
        let copy = snapshot(source);
        source = 2;
        copy * 10 + source
    "#;

    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(
        module.hir_arena.iter().any(|(_, node)| matches!(
            node.kind,
            NodeKind::TakeLocalValue(hir::TakeLocalValue {
                mode: ResolvedTakeLocalValueMode::CloneBorrowed(ResolvedLocalClone::TrivialCopy),
                ..
            })
        )),
        "expected inferred owned materialization to resolve to trivial copy"
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), int(12));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inferred_projection_materialization_resolves_to_trivial_copy_after_unification() {
    let source = r#"
        fn first(pair: &mut (int, int)) -> int {
            pair.0
        }

        let mut pair = (1, 2);
        first(pair)
    "#;

    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(
        module.hir_arena.iter().any(|(_, node)| matches!(
            node.kind,
            NodeKind::CloneValue(hir::CloneValue {
                clone: ResolvedLocalClone::TrivialCopy,
                ..
            })
        )),
        "expected projected int place materialization to resolve to trivial-copy CloneValue"
    );
    assert!(
        !module.hir_arena.iter().any(|(_, node)| matches!(
            node.kind,
            NodeKind::CloneValue(hir::CloneValue {
                clone: ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_),
                ..
            })
        )),
        "expected no non-trivial clone for trivial-copy projected materialization"
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unused_owned_temporary_is_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        testing::reset_tracked_drops();
        {{
            Probe(9);
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(9));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_array_index_let_base_is_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn payload(value: Probe) -> int {{
            value.0
        }}

        testing::reset_tracked_drops();
        let observed = payload([Probe(3)][0]);
        observed * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(33));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_tuple_projection_let_base_is_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn payload(value: Probe) -> int {{
            value.0
        }}

        testing::reset_tracked_drops();
        let observed = payload((Probe(4),).0);
        observed * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(44));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_record_projection_let_base_is_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn payload(value: Probe) -> int {{
            value.0
        }}

        testing::reset_tracked_drops();
        let observed = payload({{item: Probe(5)}}.item);
        observed * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(55));
}

// A temporary used as a place base (here an indexed array literal) is dropped when a sibling
// argument returns before the call.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_base_temp_is_dropped_when_later_argument_returns() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`. Folding reaches this one only
    // since source-fallible calls became foldable — the array index used to hold it back.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn combine(value: Probe, other: int) -> int {{
            value.0 + other
        }}

        fn run() -> int {{
            combine([Probe(6)][0], {{ return 8 }})
        }}

        testing::reset_tracked_drops();
        run() * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

// A discarded owned temporary is dropped when a later statement returns out of the block.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_owned_temporary_is_dropped_before_early_return() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            Probe(6);
            return 8;
        }}

        testing::reset_tracked_drops();
        run() * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

// An owned temporary passed as a call argument is dropped when a later argument returns out of
// the block before the call runs.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn call_argument_temp_is_dropped_when_later_argument_returns() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn combine(value: Probe, other: int) -> int {{
            value.0 + other
        }}

        fn run() -> int {{
            combine(Probe(6), {{ return 8 }})
        }}

        testing::reset_tracked_drops();
        run() * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

// As above, but the later argument returns at *run time* (a conditional return on a runtime value),
// so the call is not statically elided and reaches argument evaluation: the already-evaluated
// temporary must still be dropped when evaluation unwinds out of the call.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn call_argument_temp_is_dropped_when_later_argument_returns_at_runtime() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn combine(value: Probe, other: int) -> int {{
            value.0 + other
        }}

        fn run(c: bool) -> int {{
            combine(Probe(6), if c {{ return 8 }} else {{ 0 }})
        }}

        testing::reset_tracked_drops();
        run(true) * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

// As above, but the later argument *errors* at run time rather than returning. The error aborts
// the script before it can read the drop log, so the log is observed via a follow-up run (the
// tracked-drop counter is process-global and nextest isolates each test in its own process).
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn call_argument_temp_is_dropped_when_later_argument_errors_at_runtime() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let erroring = format!(
        r#"
        {}
        fn combine(value: Probe, other: int) -> int {{
            value.0 + other
        }}

        testing::reset_tracked_drops();
        combine(Probe(6), [0][1])
        "#,
        tracked_probe_value_impl()
    );
    assert!(
        session.try_run(&erroring).is_err(),
        "expected a runtime out-of-bounds error"
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(6));
}

// An owned temporary used as an aggregate element is dropped when a later element returns out of
// the block before the aggregate is built.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn tuple_element_temp_is_dropped_when_later_element_returns() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // Counts drops of a pure function's locals, which compile-time evaluation would perform
    // while compiling; see `TestSession::without_optimized_mode`.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            let pair = (Probe(6), {{ return 8 }});
            pair.1
        }}

        testing::reset_tracked_drops();
        run() * 10 + testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(86));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lexical_drop_runs_on_runtime_error() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            let owned = Probe(5);
            [1][1]
        }}
        testing::reset_tracked_drops();
        run()
        "#,
        tracked_probe_value_impl()
    );
    assert_eq!(
        session.fail_run(&source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_value_drop_runs_on_runtime_error() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This asserts exact calls to the deliberately observable `Probe::drop`; ownership forwarding
    // is entitled to replace the clone and caller drop with a move under the `Value` law.
    session.without_optimized_mode();
    let source = format!(
        r#"
        {}
        fn fail_with_owned<T>(value: T) -> int
        where nothing {{
            let mut owned = value;
            [1][1]
        }}

        testing::reset_tracked_drops();
        fail_with_owned(Probe(6))
        "#,
        tracked_probe_value_impl()
    );
    assert_eq!(
        session.fail_run(&source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(66));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn fallible_value_clone_impl_is_rejected() {
    // The MIR emitter lowers synthesized `Value::clone`/`Value::drop` calls as plain `call`s with no
    // cleanup-pad unwind edge. That is sound only because these methods cannot raise: a `Value` impl
    // whose `clone`/`drop` body is fallible is a compile error (the trait declares an empty effect
    // row). This pins the invariant the MIR lowering relies on.
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.fail_compilation(
        r#"
        struct Probe(int)
        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(idiv(1, 0)) }
            fn drop(target: &mut Probe) {}
        }
        Probe(1).0
        "#,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_scope_drops_run_innermost_first_on_runtime_error() {
    // An abort in an inner block unwinds through both scopes' cleanup pads: the inner local is
    // dropped first, then the outer one. Runs under both backends, so the MIR landing-pad chain is
    // checked against the HIR interpreter's frame unwind.
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn run() -> int {{
            let outer = Probe(1);
            {{
                let inner = Probe(2);
                idiv(1, 0)
            }}
        }}
        testing::reset_tracked_drops();
        run()
        "#,
        tracked_probe_value_impl()
    );
    assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
    // Drops, in order: inner Probe(2), then outer Probe(1) → the digit sequence 21.
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn cross_frame_drops_run_callee_first_on_runtime_error() {
    // An abort deep in a callee unwinds the callee's frame (running its pad) before re-raising into
    // the caller's frame (running its pad): the callee local is dropped first, then the caller's.
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        fn g() -> int {{
            let c = Probe(3);
            idiv(1, 0)
        }}
        fn run() -> int {{
            let a = Probe(1);
            g()
        }}
        testing::reset_tracked_drops();
        run()
        "#,
        tracked_probe_value_impl()
    );
    assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
    // Drops, in order: callee Probe(3), then caller Probe(1) → the digit sequence 31.
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(31));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn auto_derived_struct_value_clone_uses_field_clone() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This dispatch probe deliberately violates clone's value-preservation contract.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            struct Probe(int)
            struct Wrapper<T>(T)

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: Probe) -> string {
                    to_string(value.0)
                }

                fn hash(value: Probe, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: Probe) -> Probe {
                    Probe(source.0 + 10)
                }

                fn drop(target: &mut Probe) {}
            }

            let original = Wrapper(Probe(5));
            let mut cloned = original;
            (original.0.0, cloned.0.0)
            "#
        ),
        tuple!(int(5), int(15))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_generic_enum_auto_derives_value() {
    let mut session = TestSession::new();
    // `Probe`'s clone breaks the Value laws to observe that the derived clone calls it; the
    // optimizer may remove a clone followed by its source's drop.
    session.without_optimized_mode();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(
            r#"
            struct Probe(int)

            enum Boxed<T> {
                Empty,
                Item(T),
            }

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: Probe) -> string {
                    to_string(value.0)
                }

                fn hash(value: Probe, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: Probe) -> Probe {
                    Probe(source.0 + 10)
                }

                fn drop(target: &mut Probe) {}
            }

            fn clone_boxed<T>(value: Boxed<T>) -> Boxed<T>
            where nothing {
                let mut boxed = value;
                boxed
            }

            match clone_boxed(Boxed::Item(Probe(7))) {
                Item(value) => value.0,
                Empty => 0,
            }
            "#
        ),
        int(17)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn auto_derived_nested_value_drop_uses_member_drop() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        struct Wrapper<T>(T)

        enum Boxed<T> {{
            Empty,
            Item(Wrapper<T>),
        }}

        testing::reset_tracked_drops();
        {{
            let boxed = Boxed::Item(Wrapper(Probe(6)));
            ();
        }};
        testing::tracked_drop_log()
        "#,
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(6));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_concrete_value_impl_suppresses_auto_blanket_impl() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This dispatch probe deliberately violates clone's value-preservation contract.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            struct Wrapper<T>(T)

            impl Value for Wrapper<int> {
                fn eq(left: Wrapper<int>, right: Wrapper<int>) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: Wrapper<int>) -> string {
                    "custom"
                }

                fn hash(value: Wrapper<int>, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: Wrapper<int>) -> Wrapper<int> {
                    Wrapper(source.0 + 10)
                }

                fn drop(target: &mut Wrapper<int>) {}
            }

            let original = Wrapper(1);
            let mut cloned = original;
            cloned.0
            "#
        ),
        int(11)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_impl_for_foreign_named_adt_is_rejected() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    session
        .try_compile_module("a", "pub struct Foreign(int)")
        .unwrap();
    let err = session
        .try_compile_module(
            "b",
            r#"
            impl Value for a::Foreign {
                fn eq(left: a::Foreign, right: a::Foreign) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: a::Foreign) -> string {
                    to_string(value.0)
                }

                fn hash(value: a::Foreign, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: a::Foreign) -> a::Foreign {
                    source
                }

                fn drop(target: &mut a::Foreign) {}
            }
            "#,
        )
        .expect_err("expected foreign Value impl to be rejected");
    match err.into_inner() {
        CompilationErrorImpl::TraitImplOrphanRuleViolation { .. } => {}
        other => panic!("expected TraitImplOrphanRuleViolation, got {other:?}"),
    }
}

// Testing the callee-side parameter passing metadata used by MIR lowering,
// as described in `doc/hir-ownership.md` ("Call Argument Passing").

fn hir_has_cleanup(arena: &ENodeArena, expected_local: LocalDeclId) -> bool {
    arena.iter().any(|(_, node)| {
        matches!(
            &node.kind,
            NodeKind::Block(block) if block.cleanup.contains(&expected_local)
        )
    })
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_parameter_uses_let_convention() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module("fn id(value: int) -> int { value } id(1)");
    assert_eq!(
        module
            .get_function(ustr("id"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let][..],
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trivial_copy_call_argument_snapshots_before_later_mutable_argument() {
    let source = r#"
        fn observe(a: int, p: &mut int) -> int {
            p = 2;
            a
        }

        let mut x = 1;
        observe(x, x)
    "#;

    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn large_trivial_copy_call_argument_snapshots_before_later_mutable_argument() {
    let source = r#"
        struct Pair(int, int)

        fn observe(a: Pair, p: &mut Pair) -> int {
            p.0 = 2;
            a.0
        }

        let mut x = Pair(1, 0);
        observe(x, x)
    "#;

    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
    assert_eq!(
        module
            .get_function(ustr("observe"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let, ArgConvention::MutableRef]
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_overlap_snapshot_is_owned_and_semantically_dropped() {
    let source = format!(
        r#"
        {}

        fn observe(value: Probe, target: &mut Probe) -> int {{
            target.0 = 9;
            value.0
        }}

        testing::reset_tracked_drops();
        let observed = {{
            let mut source = Probe(2);
            let seen = observe(source, source);
            seen * 10 + source.0
        }};
        observed * 1000 + testing::tracked_drop_log()
        "#,
        incrementing_clone_probe_value_impl()
    );

    let mut compile_session = TestSession::new();
    compile_session.allow_unsafe();
    let compiled = compile_session.compile(&source);
    let expr = compiled.expr.expect("expected root expression");
    let module = compile_session
        .session()
        .expect_fresh_module(compiled.module_id);
    let function = module.get_function_by_id(expr).unwrap();
    let snapshot_id = function
        .locals
        .position(|local| local.name.0 == ustr("$snapshot"))
        .expect("expected an explicit overlap snapshot local");
    let snapshot = &function.locals[snapshot_id];
    assert!(matches!(snapshot.storage, LocalStorage::Owned { .. }));
    assert!(matches!(
        snapshot.local_drop(),
        Some(ResolvedLocalDrop::Dictionary(_))
    ));
    assert!(hir_has_cleanup(&module.hir_arena, snapshot_id));
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::Dictionary(_),
            ..
        })
    )));

    let mut run_session = TestSession::new();
    run_session.allow_unsafe();
    // The snapshot clones 2 to 3 and is dropped immediately after the call;
    // the original is then dropped as 9 at the end of its block.
    assert_val_eq!(run_session.run(&source), int(39039));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_managed_overlap_uses_dictionary_snapshot() {
    let source = r#"
        fn observe<T>(a: T, p: &mut T, replacement: T) -> T where nothing {
            p = replacement;
            a
        }

        fn through<T>(slot: &mut T, replacement: T) -> T where nothing {
            observe(slot, slot, replacement)
        }

        let mut value = "before";
        let old = through(value, "after");
        (old, value)
    "#;

    let mut compile_session = TestSession::new();
    let module_id = compile_session.compile(source).module_id;
    let compiler_session = compile_session.session();
    let module = compiler_session.expect_fresh_module(module_id);
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::Dictionary(_),
            ..
        })
    )));
    let through = module
        .get_function(ustr("through"))
        .expect("expected generic forwarding function");
    let snapshot_id = through
        .locals
        .position(|local| local.name.0 == ustr("$snapshot"))
        .expect("expected an explicit overlap snapshot local");
    assert!(matches!(
        through.locals[snapshot_id].local_drop(),
        Some(ResolvedLocalDrop::Dictionary(_))
    ));
    assert!(hir_has_cleanup(&module.hir_arena, snapshot_id));

    let mut run_session = TestSession::new();
    assert_val_eq!(
        run_session.run(source),
        tuple!(string("before"), string("after"))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn function_overlap_uses_an_owned_snapshot() {
    let source = r#"
        fn observe(value: (int) -> int, target: &mut (int) -> int) -> int {
            target = |x| x + 10;
            value(1)
        }

        let offset = 1;
        let mut function: (int) -> int = |x| x + offset;
        let observed = observe(function, function);
        (observed, function(1))
    "#;

    let mut compile_session = TestSession::new();
    let compiled = compile_session.compile(source);
    let expr = compiled.expr.expect("expected root expression");
    let module = compile_session
        .session()
        .expect_fresh_module(compiled.module_id);
    let function = module.get_function_by_id(expr).unwrap();
    let snapshot_id = function
        .locals
        .position(|local| local.name.0 == ustr("$snapshot"))
        .expect("expected an explicit function snapshot local");
    assert!(matches!(
        function.locals[snapshot_id].storage,
        LocalStorage::Owned { .. }
    ));
    assert!(hir_has_cleanup(&module.hir_arena, snapshot_id));

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), tuple!(int(2), int(11)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlap_snapshot_preserves_left_to_right_argument_evaluation() {
    let source = r#"
        fn observe(prefix: int, value: int, target: &mut int) -> int {
            target = 9;
            value
        }

        let mut value = 1;
        observe({ value = 5; 0 }, value, value)
    "#;

    let mut session = TestSession::new();
    assert_val_eq!(session.run(source), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn let_argument_snapshots_before_later_argument_assignment() {
    let source = r#"
        fn combine(a, b, c) {
            a * 2 + b * 3 + c * 5
        }

        let mut a = 0;
        combine(a, { a += 1; 1 }, a) + a
    "#;

    let mut session = TestSession::new();
    // The first argument observes 0, while the third argument and the expression after the call
    // observe the incremented value 1: 0 * 2 + 1 * 3 + 1 * 5 + 1.
    assert_val_eq!(session.run(source), int(9));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn let_argument_snapshots_before_later_nested_mutable_call() {
    let source = r#"
        fn combine(first: int, second: int) -> int {
            first * 10 + second
        }

        fn increment(value: &mut int) -> int {
            value += 1;
            value
        }

        let mut value = 0;
        combine(value, increment(value))
    "#;

    let mut session = TestSession::new();
    assert_val_eq!(session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_let_argument_snapshots_before_later_argument_assignment() {
    let source = r#"
        fn keep(first: string, marker: int) -> string {
            first
        }

        let mut value = "before";
        keep(value, { value = "after"; 0 })
    "#;

    let mut session = TestSession::new();
    assert_val_eq!(session.run(source), string("before"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn disjoint_later_argument_write_does_not_snapshot_let_argument() {
    let source = format!(
        r#"
        {}

        fn observe(value: Probe, marker: int) -> int {{
            value.0
        }}

        let mut pair = (Probe(2), 0);
        observe(pair.0, {{ pair.1 = 1; 0 }})
        "#,
        incrementing_clone_probe_value_impl()
    );

    let mut session = TestSession::new();
    session.allow_unsafe();
    // The custom clone increments Probe's payload. A spurious snapshot would therefore return 3.
    assert_val_eq!(session.run(&source), int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_argument_materialization_preserves_left_to_right_evaluation() {
    let source = format!(
        r#"
        {}

        fn record_int(log: &mut int, digit: int) -> int {{
            log = log * 10 + digit;
            digit
        }}

        fn record_probe(log: &mut int, digit: int) -> Probe {{
            log = log * 10 + digit;
            Probe(digit)
        }}

        fn combine(first: int, middle: Probe, last: int) -> int {{
            first * 100 + middle.0 * 10 + last
        }}

        let mut log = 0;
        let result = combine(
            record_int(log, 1),
            record_probe(log, 2),
            record_int(log, 3),
        );
        result * 1000 + log
        "#,
        tracked_probe_value_impl()
    );

    let mut session = TestSession::new();
    session.allow_unsafe();
    // Both the result and the side-effect log encode 1, 2, 3. In particular, materializing the
    // managed middle argument must not move its evaluation ahead of the first direct argument.
    assert_val_eq!(session.run(&source), int(123123));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn dynamic_call_rejects_overlapping_mutable_arguments() {
    let mut session = TestSession::new();
    session
        .fail_compilation(
            r#"
            fn overwrite(left: &mut int, right: &mut int) {
                left = 1;
                right = 2;
            }

            let function = overwrite;
            let mut value = 0;
            function(value, value)
            "#,
        )
        .as_mutable_paths_overlap()
        .expect("dynamic calls must receive the same overlap checking as static calls");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn static_call_rejects_overlapping_mutable_arguments_after_elaboration() {
    let mut session = TestSession::new();
    session
        .fail_compilation(
            r#"
            fn overwrite(left: &mut int, right: &mut int) {
                left = 1;
                right = 2;
            }

            let mut value = 0;
            overwrite(value, value)
            "#,
        )
        .as_mutable_paths_overlap()
        .expect("static calls must be checked in final HIR");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn dictionary_call_rejects_overlapping_mutable_arguments_after_elaboration() {
    let mut session = TestSession::new();
    session
        .fail_compilation(
            r#"
            trait Overwrite<Self> {
                fn overwrite(left: &mut Self, right: &mut Self);
            }

            fn apply<T>(value: &mut T)
            where
                T: Overwrite
            {
                overwrite(value, value)
            }
            "#,
        )
        .as_mutable_paths_overlap()
        .expect("dictionary calls must be checked after trait-call elaboration");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn let_argument_snapshots_before_write_in_later_place_preparation() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            fn first(left: int, right: int) -> int { left }

            let mut observed = 1;
            let fallback = 0;
            first(observed, { observed = 2; fallback })
            "#,
        ),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn disjoint_paths_do_not_snapshot_let_argument() {
    let source = r#"
        fn update(observed: int, target: &mut int) {
            target = 2;
        }

        let mut value = (1, 0);
        update(value.0, value.1);
        value
    "#;

    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(!module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), tuple!(int(1), int(2)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn structural_tuple_trivial_copy_uses_representation_clone_and_skips_drop() {
    let source = r#"
        fn snapshot(value: &mut (int, int)) -> (int, int) {
            let copy = value;
            copy
        }

        let mut value = (1, 2);
        let copy = snapshot(value);
        value.0 = 3;
        (copy.0, value.0)
    "#;
    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
    let snapshot = module.get_function(ustr("snapshot")).unwrap();
    let copy = snapshot
        .locals
        .iter()
        .find(|local| local.name.0 == ustr("copy"))
        .unwrap();
    assert!(
        copy.local_drop()
            .is_none_or(|drop| matches!(drop, ResolvedLocalDrop::Skip))
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), tuple!(int(1), int(3)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn structural_record_trivial_copy_uses_representation_clone_and_skips_drop() {
    let source = r#"
        fn snapshot(value: &mut { x: int, y: bool }) -> { x: int, y: bool } {
            let copy = value;
            copy
        }

        let mut value = { x: 1, y: true };
        let copy = snapshot(value);
        value.x = 3;
        (copy.x, value.x)
    "#;
    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
    let snapshot = module.get_function(ustr("snapshot")).unwrap();
    let copy = snapshot
        .locals
        .iter()
        .find(|local| local.name.0 == ustr("copy"))
        .unwrap();
    assert!(
        copy.local_drop()
            .is_none_or(|drop| matches!(drop, ResolvedLocalDrop::Skip))
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), tuple!(int(1), int(3)));
}

/// The immutable local names its source. Its return makes the owned copy.
fn returned_clone(module: &Module, name: &str) -> ResolvedLocalClone {
    let function = module.get_function(ustr(name)).unwrap();
    let mut node = function.get_code_entry().unwrap();
    loop {
        match &module.hir_arena[node].kind {
            NodeKind::Block(block) => node = *block.body.last().unwrap(),
            NodeKind::Return(value) => node = *value,
            NodeKind::TakeLocalValue(take) => {
                assert_eq!(function.locals[take.id].name.0, ustr("copy"));
                let ResolvedTakeLocalValueMode::CloneBorrowed(clone) = take.mode else {
                    panic!("expected a borrowed return from {name}");
                };
                return clone;
            }
            other => panic!("unexpected return from {name}: {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn tuple_with_string_is_not_trivial_copy() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn snapshot(value: &mut (int, string)) -> (int, string) {
            let copy = value;
            copy
        }
        let mut value = (1, "one");
        snapshot(value)
        "#,
    );
    assert!(matches!(
        returned_clone(module, "snapshot"),
        ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_)
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_is_not_trivial_copy_even_when_its_elements_are() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn snapshot(value: &mut [int]) -> [int] {
            let copy = value;
            copy
        }
        let mut value = [1, 2];
        snapshot(value)
        "#,
    );
    assert!(matches!(
        returned_clone(module, "snapshot"),
        ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_)
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn float_is_trivial_copy() {
    let source = r#"
        fn identity(value: float) -> float { value }
        fn snapshot(value: &mut float) -> float {
            let copy = value;
            copy
        }
        let mut value = 1.5;
        let copy = snapshot(value);
        value = 2.5;
        (identity(copy), value)
    "#;
    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert_eq!(
        module
            .get_function(ustr("identity"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let]
    );
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));

    let mut run_session = TestSession::new();
    assert_val_eq!(
        run_session.run(source),
        tuple!(
            ferlium::std::math::float_value(1.5),
            ferlium::std::math::float_value(2.5)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inline_variants_are_trivial_copy_but_recursive_named_types_are_not() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        enum Maybe { None, Some(int) }
        enum List { Nil, Cons(int, List) }

        fn identity_maybe(value: Maybe) -> Maybe { value }
        fn identity_list(value: List) -> List { value }
        fn snapshot_maybe(value: &mut Maybe) -> Maybe {
            let copy = value;
            copy
        }
        fn snapshot_list(value: &mut List) -> List {
            let copy = value;
            copy
        }

        let mut maybe = Maybe::Some(1);
        let mut list = List::Nil;
        (snapshot_maybe(maybe), snapshot_list(list))
        "#,
    );
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
    assert!(matches!(
        returned_clone(module, "snapshot_list"),
        ResolvedLocalClone::Dictionary(_)
    ));
    assert_eq!(
        module
            .get_function(ustr("identity_maybe"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let]
    );
    assert_eq!(
        module
            .get_function(ustr("identity_list"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant_values_retain_canonical_inline_or_indirect_payload_storage() {
    let cases = [
        (
            "enum Maybe { None, Some(int) } Maybe::Some(1)",
            VariantPayloadStorage::Inline,
        ),
        (
            "enum Chain { None, Some(Chain) } Chain::Some(Chain::None)",
            VariantPayloadStorage::Indirect,
        ),
        (
            "fn build(n) { if n == 0 { Nil } else { Cons(build(n - 1)) } } build(1)",
            VariantPayloadStorage::Indirect,
        ),
        (
            "fn wrap(x) { Some(x) } wrap(1)",
            VariantPayloadStorage::Inline,
        ),
        (
            r#"parse_data_text("Wrapped(1)")"#,
            VariantPayloadStorage::Indirect,
        ),
    ];

    for mode in RunMode::ALL {
        for (source, expected) in cases {
            let mut session = TestSession::new();
            session.run_modes([mode]);
            let value = session.run(source);
            assert_eq!(value.variant_payload_storage(), Some(expected), "{mode:?}");
            value.discard_storage();
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_value_reuses_its_closed_dictionary() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            type List<T> = Nil | Cons(T, List<T>);

            fn duplicate<T>(value: T) -> (T, T)
            where nothing {
                (value, value)
            }

            let values = Cons("a", Cons("b", Nil));
            let copies = duplicate(values);
            (to_string(copies.0), to_string(copies.1), copies.0 == copies.1)
            "#,
        ),
        tuple!(
            string("Cons (a, Cons (b, Nil))"),
            string("Cons (a, Cons (b, Nil))"),
            bool_value(true)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_derived_value_dictionary_captures_every_prerequisite_operation() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            struct Wrapper<T>(T)

            fn exercise<T>(left: Wrapper<T>, right: Wrapper<T>)
            where nothing {
                let copied = left;
                (
                    copied == right,
                    to_string(copied),
                    value_hash(copied) == value_hash(right),
                    Value::<Wrapper<T>>::SIZE,
                    Value::<Wrapper<T>>::ALIGN,
                )
            }

            exercise(Wrapper(42), Wrapper(42))
            "#,
        ),
        tuple!(
            bool_value(true),
            string("Wrapper (42)"),
            bool_value(true),
            int(std::mem::size_of::<usize>() as isize),
            int(std::mem::align_of::<usize>() as isize)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn open_generic_variant_match_accepts_recursive_payload_storage() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            enum Chain { None, Some(Chain) }
            fn is_some(x) { match x { Some(value) => true, _ => false } }
            is_some(Chain::Some(Chain::None))
            "#,
        ),
        bool_value(true)
    );
}

/// In a generic recursive group, here a ring of enums each holding the next one, deriving `Value`
/// needs no storage evidence for a payload in the component of its variant, which leads back to
/// it, and decides the others as before, here the generic payloads.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn payload_storages_of_generic_recursive_groups_are_decided_by_component() {
    let n = 8;
    let ring = (0..n)
        .map(|i| format!("enum E{i}<T> {{ A(E{}<T>), N(T) }}\n", (i + 1) % n))
        .collect::<String>();
    let src = format!(
        "{ring}fn f<T>(x: E0<T>) -> E0<T> {{ x }}\n\
         match f(E0::A(E1::N(2))) {{ A(next) => match next {{ N(x) => x, A(y) => 1 }}, N(x) => 0 }}"
    );
    assert_val_eq!(TestSession::new().run(&src), int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant_layout_and_ordinary_value_requirement_share_dictionary() {
    // The tuple and variant dictionaries are constructed from the one source-level `Value<T>`
    // leaf rather than becoming additional parameters of `wrap`. The only other parameter is where
    // `Some` stores its payload, which depends on `T`.
    let source = r#"
        enum Option<T> { None, Some(T) }
        fn wrap<T>(x: T) -> Option<T> where nothing {
            let mut payload = (x,);
            let copied = payload;
            Option::Some(copied.0)
        }
        match wrap(42) { Some(value) => value, _ => 0 }
    "#;
    let mut inspect = TestSession::new();
    let mir = inspect.emit_mir(source);
    let wrap_signature = mir
        .lines()
        .find(|line| line.starts_with("fn wrap("))
        .unwrap_or_else(|| panic!("no `wrap` MIR signature:\n{mir}"));
    assert_eq!(
        wrap_signature.matches("@extra").count(),
        2,
        "expected the external Value<T> evidence leaf and the payload storage:\n{wrap_signature}"
    );
    assert_eq!(
        wrap_signature.matches("@extra bool").count(),
        1,
        "expected one payload storage:\n{wrap_signature}"
    );
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert_val_eq!(session.run(source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant_cases_with_the_same_payload_share_layout_dictionary() {
    let source = r#"
        enum Either<T> { Left(T), Right(T) }
        fn choose<T>(left: bool, x: T) -> Either<T> where nothing {
            if left { Either::Left(x) } else { Either::Right(x) }
        }
        match choose(false, 42) { Right(value) => value, _ => 0 }
    "#;
    let mut inspect = TestSession::new();
    let mir = inspect.emit_mir(source);
    let choose_signature = mir
        .lines()
        .find(|line| line.starts_with("fn choose("))
        .unwrap_or_else(|| panic!("no `choose` MIR signature:\n{mir}"));
    // Where a payload is stored depends on its type, not on its case, so both cases share their
    // payload storage too.
    assert_eq!(
        choose_signature.matches("@extra").count(),
        2,
        "expected both cases to reuse the one external Value<T> evidence leaf and the one payload \
         storage:\n{choose_signature}"
    );
    assert_eq!(
        choose_signature.matches("@extra bool").count(),
        1,
        "expected one payload storage:\n{choose_signature}"
    );
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert_val_eq!(session.run(source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant_layout_binding_tracks_effect_polymorphic_function_members() {
    let source = r#"
        enum Callback<T ! E> { None, Some(T, () -> () ! E) }
        fn wrap<T ! E>(x: T, callback: () -> () ! E) -> Callback<T ! E>
        where nothing {
            Callback::Some(x, callback)
        }
        fn run() -> int {
            match wrap(42, || ()) {
                Some(value, callback) => { callback(); value },
                _ => 0,
            }
        }
        run()
    "#;
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert_val_eq!(session.run(source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_call_keeps_distinct_same_tag_storage_evidence() {
    let source = r#"
        fn inspect(n, left, right) {
            if n == 0 {
                match left {
                    Some(number) => match right {
                        Some(flag) => number == 1 and flag,
                        _ => false,
                    },
                    _ => false,
                }
            } else {
                inspect(n - 1, left, right)
            }
        }
        inspect(1, Some(1), Some(true))
    "#;
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.run_modes([mode]);
        assert_val_eq!(session.run(source), bool_value(true));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inline_trivial_variant_snapshot_is_independent() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            enum Maybe { None, Some(int) }
            let mut original = Maybe::Some(7);
            let snapshot = original;
            original = Maybe::None;
            match snapshot {
                Maybe::Some(value) => value,
                Maybe::None => 0,
            }
            "#,
        ),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn large_named_trivial_copy_type_is_cloned_by_representation() {
    let source = r#"
        struct Pair(int, int)

        fn identity(value: Pair) -> Pair { value }
        fn snapshot(value: &mut Pair) -> Pair {
            let copy = value;
            copy
        }

        let mut value = Pair(1, 2);
        let copy = snapshot(value);
        value.0 = 3;
        (identity(copy).0, value.0)
    "#;
    let mut compile_session = TestSession::new();
    let module = compile_session.compile_and_get_module(source);
    assert_eq!(
        module
            .get_function(ustr("identity"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let]
    );
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
    let snapshot = module.get_function(ustr("snapshot")).unwrap();
    let copy = snapshot
        .locals
        .iter()
        .find(|local| local.name.0 == ustr("copy"))
        .unwrap();
    assert!(
        copy.local_drop()
            .is_none_or(|drop| matches!(drop, ResolvedLocalDrop::Skip))
    );

    let mut run_session = TestSession::new();
    assert_val_eq!(run_session.run(source), tuple!(int(1), int(3)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_type_with_custom_value_impl_is_not_trivial_copy() {
    let source = r#"
        struct Pair(int, int)

        impl Value for Pair {
            fn eq(left: Pair, right: Pair) -> bool {
                left.0 == right.0 and left.1 == right.1
            }
            fn to_string(value: Pair) -> string { to_string(value.0) }
            fn hash(value: Pair, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Pair) -> Pair { Pair(source.0 + 10, source.1) }
            fn drop(target: &mut Pair) {}
        }

        fn observe(value: Pair, target: &mut Pair) -> int {
            target.0 = 2;
            value.0
        }

        let mut value = Pair(1, 2);
        observe(value, value)
    "#;

    let mut compile_session = TestSession::new();
    compile_session.allow_unsafe();
    let module = compile_session.compile_and_get_module(source);
    assert_eq!(
        module
            .get_function(ustr("observe"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let, ArgConvention::MutableRef]
    );
    assert!(module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::Dictionary(_),
            ..
        })
    )));

    let mut run_session = TestSession::new();
    run_session.allow_unsafe();
    assert_val_eq!(run_session.run(source), int(11));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_value_impl_remains_non_trivial_copy_across_modules() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    session
        .try_compile_module(
            "base",
            r#"
            pub struct Pair(int, int)

            impl Value for Pair {
                fn eq(left: Pair, right: Pair) -> bool {
                    left.0 == right.0 and left.1 == right.1
                }
                fn to_string(value: Pair) -> string { to_string(value.0) }
                fn hash(value: Pair, state: &mut hasher) { hash(value.0, state) }
                fn clone(source: Pair) -> Pair { Pair(source.0, source.1) }
                fn drop(target: &mut Pair) {}
            }
            "#,
        )
        .unwrap();
    let user = session
        .try_compile_module(
            "user",
            r#"
            fn snapshot(value: &mut base::Pair) -> base::Pair {
                let copy = value;
                copy
            }
            "#,
        )
        .unwrap();
    let module = session.session().expect_fresh_module(user.module_id);
    assert!(matches!(
        returned_clone(module, "snapshot"),
        ResolvedLocalClone::Dictionary(_)
    ));
    assert!(!module.hir_arena.iter().any(|(_, node)| matches!(
        node.kind,
        NodeKind::CloneValue(hir::CloneValue {
            clone: ResolvedLocalClone::TrivialCopy,
            ..
        })
    )));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn non_trivial_copy_parameter_uses_let_convention() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn identity(value: string) -> string { value }
        identity("hello")
        "#,
    );
    assert_eq!(
        module
            .get_function(ustr("identity"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let][..]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_parameter_resolves_to_mutable_ref() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn store(slot: &mut int) { slot = 1; }
        let mut value = 0;
        store(value)
        "#,
    );
    assert_eq!(
        module
            .get_function(ustr("store"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::MutableRef][..]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_value_parameter_uses_let_convention() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn identity<T>(value: T) -> T where nothing { value }
        identity("hello")
        "#,
    );
    assert_eq!(
        module
            .get_function(ustr("identity"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[ArgConvention::Let][..]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn multiple_parameters_preserve_declaration_order() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn mix(a: int, b: string, c: &mut int) -> int { c = a; a }
        let mut value = 0;
        mix(1, "hello", value)
        "#,
    );
    assert_eq!(
        module
            .get_function(ustr("mix"))
            .unwrap()
            .parameter_passing
            .as_slice(),
        &[
            ArgConvention::Let,
            ArgConvention::Let,
            ArgConvention::MutableRef,
        ][..],
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hir_prints_call_argument_passing_markers() {
    let mut session = TestSession::new();
    let module_id = session
        .compile(
            r#"
            fn mix(a: int, b: string, c: &mut int) -> int { c = a; a }
            pub fn demo() -> int {
                let mut value = 0;
                mix(1, "hello", value)
            }
            "#,
        )
        .module_id;
    let compiler_session = session.session();
    let module = compiler_session.expect_fresh_module(module_id);
    let rendered = module
        .format_with(&ShowModuleWithOptions::new(
            compiler_session.modules(),
            true,
            true,
        ))
        .to_string();

    assert!(
        rendered.contains("a (by let):"),
        "expected let marker in HIR:\n{rendered}"
    );
    assert!(
        rendered.contains("b (by let):"),
        "expected let marker in HIR:\n{rendered}"
    );
    assert!(
        rendered.contains("c (by mut):"),
        "expected mutable-reference marker in HIR:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hir_prints_operator_static_apply_argument_names() {
    let mut session = TestSession::new();
    let module_id = session
        .compile(
            r#"
            pub fn product(left_input: int, right_input: int) -> int {
                left_input * right_input
            }
            "#,
        )
        .module_id;
    let compiler_session = session.session();
    let module = compiler_session.expect_fresh_module(module_id);
    let rendered = module
        .format_with(&ShowModuleWithOptions::new(
            compiler_session.modules(),
            true,
            true,
        ))
        .to_string();

    assert!(
        rendered.contains("left (by "),
        "expected operator callee argument name in HIR:\n{rendered}"
    );
    assert!(
        rendered.contains("right (by "),
        "expected operator callee argument name in HIR:\n{rendered}"
    );
    assert!(
        !rendered.contains("function std::std::"),
        "generated std function names should not duplicate module qualification:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_empty_struct_temporary_runs_semantic_drop() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
        struct Empty {}

        impl Value for Empty {
            fn eq(left: Empty, right: Empty) -> bool { true }
            fn to_string(value: Empty) -> string { "" }
            fn hash(value: Empty, state: &mut hasher) { }
            fn clone(source: Empty) -> Empty { Empty{} }
            fn drop(target: &mut Empty) {
                testing::record_tracked_drop(1);
            }
        }

        testing::reset_tracked_drops();
        if true {
          Empty{};
        };
        testing::tracked_drop_log()
    "#;
    assert_val_eq!(session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unit_like_generic_struct_construction_preserves_custom_value_behavior() {
    for constructor in ["Tag", "Tag()"] {
        let mut session = TestSession::new();
        session.allow_unsafe();
        let source = format!(
            r#"
            struct Tag<T>;
            impl<T> Value for Tag<T> {{
                fn eq(left: Tag<T>, right: Tag<T>) -> bool {{ true }}
                fn to_string(value: Tag<T>) -> string {{ "tag" }}
                fn hash(value: Tag<T>, state: &mut hasher) {{}}
                fn clone(source: Tag<T>) -> Tag<T> {{
                    {constructor}
                }}
                fn drop(target: &mut Tag<T>) {{ testing::record_tracked_drop(1); }}
            }}
            #[inline(never)]
            fn make<T>(x: T) -> Tag<T> {{ {constructor} }}
            testing::reset_tracked_drops();
            let text = {{ let value = make(0); to_string(value) }};
            (text, testing::tracked_drop_log())
            "#,
        );
        assert_val_eq!(session.run(&source), tuple!(string("tag"), int(1)));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_nonempty_struct_temporary_runs_semantic_drop() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
        struct NonEmpty { value: int }

        impl Value for NonEmpty {
            fn eq(left: NonEmpty, right: NonEmpty) -> bool { true }
            fn to_string(value: NonEmpty) -> string { "" }
            fn hash(value: NonEmpty, state: &mut hasher) { }
            fn clone(source: NonEmpty) -> NonEmpty { NonEmpty{value: 0} }
            fn drop(target: &mut NonEmpty) {
                testing::record_tracked_drop(1);
            }
        }

        testing::reset_tracked_drops();
        if true {
          NonEmpty{value: 7};
        };
        testing::tracked_drop_log()
    "#;
    assert_val_eq!(session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarded_bool_struct_temporary_runs_semantic_drop() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
        struct Wrap { value: bool }

        impl Value for Wrap {
            fn eq(left: Wrap, right: Wrap) -> bool { true }
            fn to_string(value: Wrap) -> string { "" }
            fn hash(value: Wrap, state: &mut hasher) { }
            fn clone(source: Wrap) -> Wrap { Wrap{value: false} }
            fn drop(target: &mut Wrap) {
                testing::record_tracked_drop(1);
            }
        }

        testing::reset_tracked_drops();
        if true {
          Wrap{value: true};
        };
        testing::tracked_drop_log()
    "#;
    assert_val_eq!(session.run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_literal_initialized_local_drop_is_resolved_from_its_type() {
    // String literals explicitly materialize owned strings. Both the immutable
    // binding and the reassignable binding therefore need ordinary semantic cleanup.
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(
        r#"
        fn go() -> string {
            let ok = "a";
            let mut s = "b";
            s = string_concat(s, ok);
            s
        }
        "#,
    );
    let go = module
        .get_function_by_id(module.get_local_function_id(ustr("go")).unwrap())
        .unwrap();
    let drop_of = |name: &str| {
        go.locals
            .iter()
            .find(|local| local.name.0 == ustr(name))
            .unwrap_or_else(|| panic!("no local `{name}`"))
            .local_drop()
            .copied()
    };
    assert!(matches!(
        drop_of("ok"),
        Some(ResolvedLocalDrop::Dictionary(_))
    ));
    assert!(matches!(
        drop_of("s"),
        Some(ResolvedLocalDrop::Dictionary(_))
    ));
}

/// An empty `struct` whose `Value::drop` records a side effect. A zero-field aggregate has no
/// run-time leaf in which to record liveness, so the MIR interpreter must distinguish a constructed
/// value (represented as `Tuple([])`) from uninitialized/dropped storage (a flat `Uninit`) the same
/// way the HIR interpreter does — these tests pin that down on both backends.
const EMPTY_VALUE_STRUCT: &str = r#"
    struct E {}
    impl Value for E {
        fn eq(left: E, right: E) -> bool { true }
        fn to_string(value: E) -> string { "" }
        fn hash(value: E, state: &mut hasher) { }
        fn clone(source: E) -> E { E{} }
        fn drop(target: &mut E) { testing::record_tracked_drop(1); }
    }
"#;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zero_sized_call_results_keep_drop_obligations() {
    for call in ["make(n)", "apply(make, n)"] {
        for fails in [false, true] {
            let initial = if fails { -1 } else { 0 };
            let source = format!(
                "{EMPTY_VALUE_STRUCT}
                 #[inline(never)] fn make(x: &mut int) -> E {{
                     let created = E{{}};
                     x += 1;
                     let checked = idiv(1, x);
                     created
                 }}
                 #[inline(never)] fn apply<T>(f: (&mut int) -> T, x: &mut int) -> T {{ f(x) }}
                 fn compute() {{ let mut n = {initial}; let value = {call}; }}
                 testing::reset_tracked_drops(); compute()"
            );
            for mode in RunMode::ALL {
                let mut session = TestSession::new();
                session.allow_unsafe();
                session.run_modes([mode]);
                if fails {
                    assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
                } else {
                    session.run(&source);
                }
                // Success transfers the obligation to the caller; failure drops the callee's
                // local without initializing an additional result in the caller.
                assert_val_eq!(session.run("testing::tracked_drop_log()"), int(1));
            }
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_reallocation_preserves_zero_sized_drop_obligations() {
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
         #[inline(never)] fn push<A>(values: &mut [A], value: A) where nothing {{
             array_append(values, value);
         }}
         fn exercise() {{
             let mut values = [E{{}}, E{{}}, E{{}}, E{{}}];
             array_pop_front(values); array_pop_front(values); array_pop_front(values);
             push(values, E{{}}); push(values, E{{}});
             array_prepend(values, E{{}}); array_prepend(values, E{{}});
             let before_drop = testing::tracked_drop_log();
             testing::reset_tracked_drops();
             before_drop
         }}
         testing::reset_tracked_drops();
         let before_drop = exercise();
         (before_drop, testing::tracked_drop_log())"
    );
    // Back growth reallocates from start 3 to 1, then 1 to 1; front growth shifts 0 to 4.
    // Three removed elements and four insertion temporaries drop before five retained elements.
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.run_modes(RunMode::UNOPTIMIZED_INTERPRETERS);
    assert_val_eq!(session.run(&source), int_tuple!(1111111, 11111));
    // Optimization may move an insertion temporary into the array instead of cloning and dropping
    // it, so optimized modes count the retained elements only.
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.run_modes(
        RunMode::ALL
            .into_iter()
            .filter(|mode| !matches!(mode, RunMode::Hir | RunMode::Mir)),
    );
    assert_val_eq!(session.run(&format!("{source}.1")), int(11111));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn owned_empty_struct_is_dropped_once_at_scope_exit() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
        fn g() {{ let x = E{{}}; }}
        testing::reset_tracked_drops();
        g();
        testing::tracked_drop_log()"
    );
    // Exactly one drop: the owned `x` is dropped when its scope exits.
    assert_val_eq!(session.run(&source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reassigned_mutable_literal_initialized_local_is_dropped_at_scope_exit() {
    // The end-to-end scenario behind the resolution rule above: after reassignment `s` owns
    // the `string_concat` result, which must be dropped each iteration before the loop reuses
    // the local's storage. An ownership-explicit backend (e.g. the MIR lowering) leaks the
    // string on every iteration without that drop.
    let mut session = TestSession::new();
    let source = r#"
        fn f() -> int {
            let mut i = 0;
            loop {
                let mut s = "a";
                s = string_concat(s, "b");
                i = i + 1;
                if i > 2 { break i }
            }
        }
        f()
    "#;
    assert_val_eq!(session.run(source), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reassigned_empty_struct_drops_old_and_final_value() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
        fn g() {{ let mut x = E{{}}; x = E{{}}; }}
        testing::reset_tracked_drops();
        g();
        testing::tracked_drop_log()"
    );
    // The log appends a digit per drop (`old * 10 + 1`): the overwritten value, then the final one.
    // Two drops, neither double-counted — confirms drop-at-most-once survives the empty-aggregate
    // skeleton/`Uninit` round-trip.
    assert_val_eq!(session.run(&source), int(11));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn moved_empty_struct_is_dropped_once_by_the_new_owner() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
        fn mk() -> E {{ E{{}} }}
        fn g() {{ let y = mk(); }}
        testing::reset_tracked_drops();
        g();
        testing::tracked_drop_log()"
    );
    // Constructed in `mk`, moved out to `y`: the moved-from source is left uninitialized and not
    // re-dropped, so exactly one drop runs (at `y`'s scope exit).
    assert_val_eq!(session.run(&source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn empty_struct_field_is_dropped_with_its_record() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
        struct W {{ e: E, n: int }}
        fn g() {{ let w = W{{ e: E{{}}, n: 3 }}; }}
        testing::reset_tracked_drops();
        g();
        testing::tracked_drop_log()"
    );
    // The empty-struct field is constructed in place and dropped exactly once with its owner.
    assert_val_eq!(session.run(&source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unconstructed_empty_struct_is_not_dropped() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{EMPTY_VALUE_STRUCT}
        fn f(c: bool) -> int {{ if c {{ let x = E{{}}; 1 }} else {{ 2 }} }}
        testing::reset_tracked_drops();
        f(false);
        testing::tracked_drop_log()"
    );
    // The `else` branch never constructs `x`. Its storage stays uninitialized (a flat `Uninit`,
    // never the live `Tuple([])` marker), so no drop runs — matching the HIR interpreter. This is
    // the case the MIR storage seeding must get right: an empty aggregate is *not* seeded `Tuple([])`.
    assert_val_eq!(session.run(&source), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn all_unit_aggregate_with_custom_drop_is_dropped() {
    // A struct whose only field is `()` is the case that makes the MIR husk rule treat a unit leaf
    // as *live*: its run-time storage is `Tuple([Native(())])`, and if `is_drop_husk` classified a
    // unit leaf as a husk, this aggregate would look dead and its `Value::drop` would be skipped —
    // diverging from the HIR interpreter. This pins that the custom drop runs exactly once.
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = r#"
        struct Marker(())
        impl Value for Marker {
            fn eq(l: Marker, r: Marker) -> bool { true }
            fn to_string(v: Marker) -> string { "m" }
            fn hash(v: Marker, s: &mut hasher) { () }
            fn clone(s: Marker) -> Marker { Marker(()) }
            fn drop(t: &mut Marker) { testing::record_tracked_drop(9) }
        }
        testing::reset_tracked_drops();
        { let m = Marker(()); (); };
        testing::tracked_drop_log()
    "#;
    assert_val_eq!(session.run(source), int(9));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn aggregate_with_unit_field_dropped_once_on_error_after_field_borrow() {
    // Reading a field of an owned aggregate that also has a `()` field borrows the field (it is not
    // moved out), so the aggregate stays fully live and its unwind-pad drop runs exactly once. This
    // guards against an over-drop of `Tuple([.., unit])` storage on the error path: the unit leaf
    // keeps `is_drop_husk` from treating the live aggregate as a husk, while the (never-produced)
    // partially-moved state would be the only way it could go wrong. Runs under both backends.
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        r#"
        {}
        struct Pair(Probe, ())
        fn read(p: Pair) -> int {{ p.0.0 }}
        fn run() -> int {{
            let pair = Pair(Probe(7), ());
            read(pair);
            idiv(1, 0)
        }}
        testing::reset_tracked_drops();
        run()
        "#,
        tracked_probe_value_impl()
    );
    assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn partial_construction_drops_completed_fields() {
    for (expression, log) in [
        ("(Probe(1), Probe(2), idiv(1, x))", 21),
        ("{ a: Probe(1), b: Probe(2), c: idiv(1, x) }", 21),
        ("(Probe(1), (Probe(2), idiv(1, x)))", 21),
        ("[Probe(1), Probe(idiv(1, x))]", 1),
        ("(if x == 0 { Probe(1) } else { Probe(2) }, idiv(1, x))", 1),
        (
            "Tree::Branch(Tree::Leaf(Probe(1)), Tree::Leaf(Probe(idiv(1, x))))",
            1,
        ),
        (
            "(Probe(1), Tree::Branch(Tree::Leaf(Probe(2)), Tree::Leaf(Probe(idiv(1, x)))))",
            21,
        ),
        (
            "{ for i in 0..3 { let p = (Probe(i + 1), idiv(1, 1 - i)); }; () }",
            12,
        ),
    ] {
        let source = format!(
            "{} enum Tree {{ Leaf(Probe), Branch(Tree, Tree) }}
             fn build(x: int) {{ let value = {expression}; }}
             testing::reset_tracked_drops(); build(0)",
            tracked_probe_value_impl()
        );
        // Inspect the log immediately after each backend fails; another run resets the probe.
        for mode in RunMode::ALL {
            let mut session = TestSession::new();
            session.allow_unsafe();
            session.run_modes([mode]);
            assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
            assert_val_eq!(session.run("testing::tracked_drop_log()"), int(log));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn partial_product_construction_drops_fields_on_early_return() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    let source = format!(
        "{} fn build(stop: bool) {{
            let value = (Probe(1), if stop {{ return (); }} else {{ 0 }});
        }}
        testing::reset_tracked_drops(); build(true); testing::tracked_drop_log()",
        tracked_probe_value_impl()
    );
    assert_val_eq!(session.run(&source), int(1));
}

/// Optimization splits a local product owning managed fields into one local per field. A failure
/// in a loop reading them must still drop each field once, in field order. The success path is not
/// counted: optimization may elide a drop the `Value` laws make unobservable.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn split_managed_product_drops_each_field_once_on_failure() {
    let source = |divisor: i32| {
        format!(
            "{} fn sum(x: int) -> int {{
                let p = (Probe(1), Probe(2), 3);
                let mut s = 0;
                for i in 0..3 {{ s += idiv(p.0.0 + p.1.0 + p.2, x) }};
                s
            }}
            testing::reset_tracked_drops(); sum({divisor})",
            tracked_probe_value_impl()
        )
    };
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.allow_unsafe();
        session.run_modes([mode]);
        assert_val_eq!(session.run(&source(2)), int(9));
        assert_eq!(
            session.fail_run(&source(0)),
            SourceFailureKind::DivisionByZero
        );
        assert_val_eq!(session.run("testing::tracked_drop_log()"), int(12));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn partial_variant_cleanup_uses_dependency_destructors() {
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.allow_unsafe();
        session.run_modes([mode]);
        session
            .try_compile_module(
                "trees",
                "pub enum Tree<T> { Leaf(T), Branch(Tree<T>, Tree<T>) }",
            )
            .unwrap();
        let source = format!(
            "{} fn build(x: int) {{
                let tree = trees::Tree::Branch(
                    trees::Tree::Leaf(Probe(1)), trees::Tree::Leaf(Probe(idiv(1, x))));
            }} testing::reset_tracked_drops(); build(0)",
            tracked_probe_value_impl()
        );
        assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
        assert_val_eq!(session.run("testing::tracked_drop_log()"), int(1));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_variant_drop_requires_a_completed_payload() {
    let source = r#"
        enum Tree { Leaf(int), Branch(Tree, Tree) }
        enum Packet { End, Node(int, Packet), Wrap(Tree) }
        impl Value for Packet {
            fn eq(a: Packet, b: Packet) -> bool { true }
            fn to_string(a: Packet) -> string { "packet" }
            fn hash(a: Packet, s: &mut hasher) { () }
            fn clone(a: Packet) -> Packet {
                match a {
                    End => Packet::End,
                    Node(n, tail) => Packet::Node(n, tail),
                    Wrap(tree) => Packet::Wrap(tree),
                }
            }
            fn drop(a: &mut Packet) {
                testing::record_tracked_drop(9);
                loop {}
            }
        }
    "#;
    for construction in [
        "Packet::Node(idiv(1, x), Packet::End)",
        "Packet::Wrap(Tree::Branch(Tree::Leaf(1), Tree::Leaf(idiv(1, x))))",
    ] {
        // The physical executor also checks that no indirect payload allocation lost its owner
        // on this source-failure exit, including shells nested in the staged payload local.
        let source = format!(
            "{source}
            fn build(x: int) -> Packet {{ {construction} }}
            testing::reset_tracked_drops(); build(0)"
        );
        for mode in RunMode::ALL {
            let mut session = TestSession::new();
            session.allow_unsafe();
            session.run_modes([mode]);
            assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
            assert_val_eq!(session.run("testing::tracked_drop_log()"), int(0));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_ne_default_covers_native_and_derived_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        fn different<T>(left: T, right: T) -> bool where nothing { left != right }
        enum List { Nil, Cons(int, List) }
        struct Boxed<T>(T)
        let f = |x| x + 1;
        different(1, 2) and not different(2, 2)
            and different("a", "b") and not different("same", "same")
            and different([1, 2], [1, 3]) and not different([1], [1])
            and different(Boxed((1, "a")), Boxed((2, "a")))
            and not different(Boxed((1, "a")), Boxed((1, "a")))
            and different(List::Cons(1, List::Nil), List::Cons(2, List::Nil))
            and not different(List::Cons(1, List::Nil), List::Cons(1, List::Nil))
            and different(f, f) and std::Value::ne(1.0, 2.0)
    "#
        ),
        bool_value(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_ne_default_uses_custom_eq_and_override_takes_precedence() {
    for override_ne in ["", "fn ne(left: Probe, right: Probe) -> bool { false }"] {
        let mut session = TestSession::new();
        session.allow_unsafe();
        let source = format!(
            r#"
            struct Probe(int)
            impl Value for Probe {{
                fn eq(left: Probe, right: Probe) -> bool {{ abs(left.0) == abs(right.0) }}
                fn to_string(value: Probe) -> string {{ to_string(value.0) }}
                fn hash(value: Probe, state: &mut hasher) {{ hash(abs(value.0), state) }}
                fn clone(source: Probe) -> Probe {{ Probe(source.0) }}
                fn drop(target: &mut Probe) {{}}
                {override_ne}
            }}
            fn different<T>(left: T, right: T) -> bool where nothing {{ left != right }}
            not different(Probe(1), Probe(-1)) and different(Probe(1), Probe(2))
        "#
        );
        assert_val_eq!(session.run(&source), bool_value(override_ne.is_empty()));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_only_clone_lifetimes_preserve_readers_and_failure_cleanup() {
    let mut session = TestSession::new();
    let source = r#"
        fn inspect(value: (string, int), divisor: int, calls: &mut int) -> int {
            let mut copy = value;
            calls += 1;
            idiv(len(copy.0) + copy.1, divisor)
        }
    "#;
    assert_val_eq!(
        session.run(&format!(
            r#"{source}
        let mut original = ("abc", 5);
        let mut calls = 0;
        let result = inspect(original, 2, calls);
        original.1 = 9;
        result * 100 + calls * 10 + original.1
    "#
        )),
        int(419)
    );
    assert_eq!(
        session.fail_run(&format!(
            r#"{source}
        let mut calls = 0; inspect(("abc", 5), 0, calls)
    "#
        )),
        SourceFailureKind::DivisionByZero
    );
    assert_val_eq!(
        session.run(&format!(
            r#"{source}
        let mut calls = 0; inspect(("abc", 5), 2, calls)
    "#
        )),
        int(4)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn owned_locals_in_returned_fields_preserve_values_and_failure_cleanup() {
    let mut session = TestSession::new();
    let source = r#"
        struct Result { values: [string], count: int }
        #[inline(never)]
        fn build(n: int, divisor: int) -> (Result, string) {
            let mut values = [to_string(n)];
            let count = idiv(12, divisor);
            let text = to_string(n + 1);
            (Result { values, count }, text)
        }
        fn inspect(n: int, divisor: int) -> string {
            let mut result = build(n, divisor);
            result.0.values[0] = "changed";
            string_concat(string_concat(result.0.values[0], to_string(result.0.count)), result.1)
        }
    "#;
    assert_val_eq!(
        session.run(&format!("{source} inspect(7, 3)")),
        string("changed48")
    );
    assert_eq!(
        session.fail_run(&format!("{source} inspect(7, 0)")),
        SourceFailureKind::DivisionByZero
    );
    assert_val_eq!(
        session.run(&format!("{source} inspect(8, 2)")),
        string("changed69")
    );
    assert_val_eq!(
        session.run(
            r#"
            #[inline(never)] fn pair(n: int) -> ([string], [string]) {
                let mut values = [to_string(n)]; (values, values)
            }
            let mut result = pair(7);
            result.0[0] = "changed";
            result.1[0]
        "#
        ),
        string("7")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_only_loop_clones_preserve_nested_reads_exits_and_failure_cleanup() {
    let mut session = TestSession::new();
    let source = r#"
        fn inspect(value: [string], n: int, divisor: int) -> int {
            let mut copy = value;
            let mut total = 0;
            for i in 0..n {
                for j in 0..2 { total += idiv(len(copy[0]), divisor); };
                if i == 2 { return total; }
            };
            total
        }
        fn inspect_local(n: int) -> int {
            let mut original = to_string(123);
            let mut copy = original;
            let mut total = 0;
            for i in 0..n {
                let s = to_string(i);
                total += len(copy) + len(s);
            };
            total
        }
    "#;
    for (n, expected) in [(0, 0), (1, 8), (5, 24)] {
        assert_val_eq!(
            session.run(&format!(r#"{source} inspect(["abcd"], {n}, 1)"#)),
            int(expected)
        );
    }
    assert_val_eq!(session.run(&format!("{source} inspect_local(4)")), int(16));
    assert_eq!(
        session.fail_run(&format!(r#"{source} inspect(["abcd"], 3, 0)"#)),
        SourceFailureKind::DivisionByZero
    );
    assert!(matches!(
        session.fail_run(&format!(r#"{source} inspect([], 3, 1)"#)),
        SourceFailureKind::Aborted(_)
    ));
    assert_val_eq!(
        session.run(&format!(r#"{source} inspect(["abcd"], 3, 2)"#)),
        int(12)
    );
    assert_val_eq!(
        session.run(
            r#"
        fn inspect(mut values: [string]) -> int {
            let mut copy = values[0];
            for i in 0..3 { values[0] = "longer"; };
            len(copy)
        }
        inspect(["abc"])
    "#
        ),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn caller_rooted_clones_preserve_nested_values_and_failure_cleanup() {
    let mut session = TestSession::new();
    let inspect = r#"
        fn inspect(values: [(string, int)], divisor: int) -> int {
            let mut copy = values[0]; idiv(len(copy.0) + copy.1, divisor)
        }
    "#;
    assert_val_eq!(
        session.run(&format!(r#"{inspect} inspect([("abc", 5)], 2)"#)),
        int(4)
    );
    assert_eq!(
        session.fail_run(&format!(r#"{inspect} inspect([("abc", 5)], 0)"#)),
        SourceFailureKind::DivisionByZero
    );
    assert_val_eq!(
        session.run(&format!(r#"{inspect} inspect([("abc", 5)], 2)"#)),
        int(4)
    );
    assert_val_eq!(
        session.run(
            r#"
        fn change(mut values: [string]) -> int {
            let mut copy = values[0]; values[0] = "longer"; len(copy)
        }
        change(["abc"])
    "#
        ),
        int(3)
    );
}

/// The call result is owned while a field is read within one of its members.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_read_within_a_member_of_a_temporary_drops_the_temporary() {
    let mut session = TestSession::new();
    let src = r#"
        struct P { a: int, b: string }
        fn twice(x: P) -> (P, P) { (x, x) }
    "#;
    assert_val_eq!(
        session.run(&format!("{src}twice(P {{ a: 1, b: \"s\" }}).1.a")),
        int(1)
    );
    assert_val_eq!(
        session.run(&format!("{src}len(twice(P {{ a: 1, b: \"st\" }}).0.b)")),
        int(2)
    );
    assert_val_eq!(
        session.run(&format!(
            "{src}fn second(x: P) -> ((P, P), int) {{ (twice(x), 3) }}\nsecond(P {{ a: 4, b: \"s\" }}).0.1.a"
        )),
        int(4)
    );
}

/// So it is when the field is read two members deep, through two accessors: the field is read
/// within the innermost one, while the temporary lives.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_read_two_members_deep_in_a_temporary_drops_the_temporary() {
    let mut session = TestSession::new();
    let src = r#"
        struct Inner { b: string }
        struct Outer { inner: Inner }
        fn make() -> (Outer, int) { (Outer { inner: Inner { b: "st" } }, 1) }
        fn length(s: string) -> int { len(s) }
    "#;
    for read in ["len(make().0.inner.b)", "length(make().0.inner.b)"] {
        assert_val_eq!(session.run(&format!("{src}{read}")), int(2));
    }
}

/// In a generic recursive group whose members reach each other along many paths, here each holding
/// the next one twice, deriving `Value` costs the members, not the paths.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_evidence_of_recursive_groups_costs_their_members() {
    let n = 16;
    let ring = (0..n)
        .map(|i| {
            format!(
                "enum E{i}<T> {{ A(E{j}<T>, E{j}<T>), N(T) }}\n",
                j = (i + 1) % n
            )
        })
        .collect::<String>();
    let src = format!("{ring}fn f<T>(x: E0<T>) -> E0<T> {{ x }}\n0");
    assert_val_eq!(TestSession::new().run(&src), int(0));
}
