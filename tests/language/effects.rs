// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use indoc::{formatdoc, indoc};
use ustr::ustr;

use crate::harness::{RunMode, TestSession, expected_array_infer, expected_tuple, int, signature};
use ferlium::{
    compiler::error::{CompilationErrorImpl, RuntimeErrorKind, SourceFailureKind, UnsafeFeature},
    module::{LocalImplId, id::Id},
    std::core_traits_names::DESERIALIZE_TRAIT_NAME,
    types::{effects::*, r#trait::TraitMethodIndex},
};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

pub fn test_mod(session: &mut TestSession, src: &str, f: &str, exp_eff: EffType) {
    let module = session.compile_and_get_module(src);
    let effects = module
        .get_function(ustr(f))
        .unwrap()
        .definition
        .ty_scheme
        .ty()
        .effects
        .clone();
    assert_eq!(effects, exp_eff, "effect mismatch for function {f}");
}

fn test_expr(session: &mut TestSession, src: &str, exp_eff: EffType) {
    let module_and_expr = session.compile(src);
    let module_id = module_and_expr.module_id;
    let expr = module_and_expr.expr.unwrap();
    let module = session.session().expect_fresh_module(module_id);
    let effects = module
        .get_function_by_id(expr)
        .unwrap()
        .definition
        .ty_scheme
        .ty
        .effects
        .clone();
    assert_eq!(effects, exp_eff);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_in_mod() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let mod_src = "fn r() { effects::read() } fn w() { effects::write() }";
    test_mod(&mut session, mod_src, "r", effect(Read));
    test_mod(&mut session, mod_src, "w", effect(Write));
    let mod_src = "fn rw() { effects::write(); effects::read() }";
    test_mod(&mut session, mod_src, "rw", effects(&[Read, Write]));
    let mod_src = "fn rw() { effects::write(); effects::read() } fn o() { rw() } ";
    test_mod(&mut session, mod_src, "o", effects(&[Read, Write]));
    let mod_src = "fn r() { effects::read() } fn t1() { r() } fn t2() { t1() }";
    test_mod(&mut session, mod_src, "t2", effect(Read));
    let mod_src = "fn rw() { effects::write(); effects::read() } fn o() { ((rw, ).0)() } ";
    test_mod(&mut session, mod_src, "o", effects(&[Read, Write]));
    let mod_src = "fn exits_loop() { loop { break } }";
    test_mod(&mut session, mod_src, "exits_loop", no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_in_expr() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    test_expr(
        &mut session,
        "let a = |f| f(); a(|| effects::write())",
        effect(Write),
    );
    test_expr(&mut session, "loop { break effects::read() }", effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn fn_variance() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // passing pure to read
    let mod_src = "fn pure() { () } fn f() { effects::take_read(pure) } ";
    test_mod(&mut session, mod_src, "f", effect(Read));

    // passing read to read
    let mod_src = "fn f() { effects::take_read(effects::read) } ";
    test_mod(&mut session, mod_src, "f", effect(Read));
    let mod_src = "fn r() { effects::read() } fn f() { effects::take_read(r) } ";
    test_mod(&mut session, mod_src, "f", effect(Read));

    // passing write to read, should fail
    session
        .fail_compilation("fn f() { effects::take_read(effects::write) }")
        .expect_invalid_effect_inclusion(effect(Write), effect(Read));
    session
        .fail_compilation("fn w() { effects::write() } fn f() { effects::take_read(w) }")
        .expect_invalid_effect_inclusion(effect(Write), effect(Read));

    // passing read, write to read, should fail
    session
        .fail_compilation("fn f() { effects::take_read(effects::read_write) }")
        .expect_invalid_effect_inclusion(effects(&[Read, Write]), effect(Read));
    session
        .fail_compilation(
            "fn rw() { effects::read(); effects::write() } fn f() { effects::take_read(rw) }",
        )
        .expect_invalid_effect_inclusion(effects(&[Read, Write]), effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_from_fn_value() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let mod_src = "fn a(f) { f() } fn b() { a(|| effects::write()) }";
    test_mod(&mut session, mod_src, "a", effect_var(0));
    test_mod(&mut session, mod_src, "b", effect(Write));

    let mod_src = "fn a(f, g) { b(f); f(); g(); () } fn b(f) { a(f, || effects::write()) }";
    test_mod(
        &mut session,
        mod_src,
        "a",
        effect(Write).union(&effect_var(0)),
    );
    test_mod(
        &mut session,
        mod_src,
        "b",
        effect(Write).union(&effect_var(0)),
    );

    let mod_src = "fn b(f) { a(f, || effects::write()) } fn a(f, g) { b(f); f(); g(); () } ";
    test_mod(
        &mut session,
        mod_src,
        "a",
        effect(Write).union(&effect_var(0)),
    );
    test_mod(
        &mut session,
        mod_src,
        "b",
        effect(Write).union(&effect_var(0)),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn branch_returning_composed_closures_unifies_multiple_effect_variables() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let mod_src = indoc! {r#"
        fn choose(flag, f, g, h, k) {
            if flag {
                |x| g(f(x))
            } else {
                |x| k(h(x))
            }
        }

        fn call_read_write() {
            let composed = choose(
                true,
                |x| { effects::read(); x },
                |x| x,
                |x| x,
                |x| { effects::write(); x },
            );
            composed(1)
        }
    "#};
    test_mod(
        &mut session,
        mod_src,
        "call_read_write",
        effects(&[Read, Write]),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_in_recursive_fns() {
    let mut session = TestSession::new();
    let mod_src = "fn a(f) { b(f); f() } fn b(f) { a(f) }";
    test_mod(&mut session, mod_src, "b", effect_var(0));

    let mod_src = "fn a(f, g) { b(f, g); f() } fn b(f, g) { a(f, g); g() }";
    test_mod(&mut session, mod_src, "a", effect_var(0));

    let mod_src = "fn apply(f) { f() } fn rf() { apply(rf) }";
    test_mod(&mut session, mod_src, "rf", no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_of_fn_called_multiple_times() {
    let mut session = TestSession::new();

    let mod_src = "fn a(f) { f(); f(); f(); () }";
    test_mod(&mut session, mod_src, "a", effect_var(0));
    let mod_src = "fn a(f, g) { f(); g(); g(); f(); f(); g(); () }";
    test_mod(&mut session, mod_src, "a", effect_var(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_in_fn_type_ascription() {
    let mut session = TestSession::new();
    use PrimitiveEffect::*;

    let mod_src = "fn g(f: (() -> (), () -> ())) { (f.0(), f.1()) }";
    test_mod(&mut session, mod_src, "g", effect_var(0));
    let mod_src = "fn g(f: ((() -> () ! ()), (() -> () ! read))) { (f.0(), f.1()) }";
    test_mod(&mut session, mod_src, "g", effect(Read));
    let mod_src = "fn g(f: ((() -> () ! fallible), (() -> () ! (read, write)))) { (f.0(), f.1()) }";
    test_mod(
        &mut session,
        mod_src,
        "g",
        effects(&[Fallible, Read, Write]),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_only_callable_coercions_preserve_argument_variance() {
    for reader in [
        "read",
        "black_box(read)",
        "|f| read(f) + captured",
        "readers[0]",
    ] {
        let source = format!(
            "fn read(f: () -> int ! fallible) -> int {{ f() }}
             fn widened_read() -> (&mut (() -> int ! ())) -> int {{ read }}
             fn invoke(f: (&mut (() -> int ! ())) -> int,
                       callback: &mut (() -> int ! ())) -> int {{ f(callback) }}
             let captured = black_box(0);
             let readers = [black_box(widened_read())];
             let mut callback = || 42;
             invoke({reader}, callback)"
        );
        assert_val_eq!(TestSession::new().run(&source), int(42));
    }
    for reader in ["effects::take_read", "black_box(effects::take_read)"] {
        let source = format!(
            "fn invoke(f: (&mut (() -> () ! ())) -> (),
                       callback: &mut (() -> () ! ())) {{ f(callback) }}
             let mut callback = || ();
             invoke({reader}, callback);
             42"
        );
        assert_val_eq!(TestSession::new().run(&source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_only_callable_coercions_preserve_heap_arguments() {
    for reader in ["first", "black_box(first)"] {
        let source = format!(
            "fn first(values: [int]) -> int {{ values[0] }}
             fn invoke(reader: (&mut [int]) -> int, values: &mut [int]) -> int {{ reader(values) }}
             let mut values = [7, 8];
             let snapshot = values;
             let observed = invoke({reader}, values);
             values[0] = 9;
             (observed, values, snapshot)"
        );
        assert_val_eq!(
            TestSession::new().run(&source),
            expected_tuple([
                int(7),
                expected_array_infer([int(9), int(8)]),
                expected_array_infer([int(7), int(8)]),
            ])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reading_an_ascribed_callback_accepts_a_subtype() {
    let source = indoc! { r#"
        fn one() -> int { 1 }
        fn read(f: () -> int ! fallible) -> int { f() }
        let f = one;
        let mut g: () -> int ! () = one;
        let a = (one: () -> int ! fallible);
        let b = (f: () -> int ! fallible);
        let c = (g: () -> int ! fallible);
        let mut k = read;
        (a(), b(), c(), read((g: () -> int ! fallible)), k((g: () -> int ! fallible)))
    "# };
    assert_val_eq!(
        TestSession::new().run(source),
        expected_tuple([1; 5].map(int))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writing_through_an_ascription_preserves_callback_effects() {
    for write in [
        "(f: () -> int ! fallible) = bad",
        "set((f: () -> int ! fallible))",
        "let mut k = set; k((f: () -> int ! fallible))",
        "set(((f: () -> int ! fallible): () -> int ! fallible))",
        "(p: (() -> int ! fallible, int)).0 = bad",
        "set((p: (() -> int ! fallible, int)).0)",
    ] {
        let source = formatdoc! { r#"
            fn one() -> int {{ 1 }}
            fn bad() -> int {{ panic("oops") }}
            fn set(f: &mut (() -> int ! fallible)) {{ f = bad }}
            let mut f: () -> int ! () = one;
            let mut p: (() -> int ! (), int) = (one, 0);
            {write}
        "# };
        TestSession::new()
            .fail_compilation(&source)
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
    }
    assert_val_eq!(
        TestSession::new().run("let mut p = (1, 2); (p: (int, int)).0 = 3; p.0"),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writing_callable_coercions_preserve_argument_invariance() {
    let source = "fn replace(f: &mut (() -> int ! fallible)) { f = || [1][1]; }
                  fn invoke(f: (&mut (() -> int ! ())) -> (),
                            callback: &mut (() -> int ! ())) { f(callback) }
                  let mut callback = || 42;
                  invoke(replace, callback)";
    TestSession::new()
        .fail_compilation(source)
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_access_must_be_fallible() {
    use PrimitiveEffect::*;
    let mut session = TestSession::new();

    let mod_src = "fn f(a: [_]) { a[0] } ";
    test_mod(&mut session, mod_src, "f", effect(Fallible));
    let mod_src = "fn f() { let mut a = []; a[0] = 1; } ";
    test_mod(&mut session, mod_src, "f", effect(Fallible));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_is_rejected_in_user_code() {
    let mut session = TestSession::new();

    match session
        .fail_compilation("effects_unsafe { [1][0] }")
        .into_inner()
    {
        CompilationErrorImpl::UnsafeFeatureUseNotAllowed { feature, .. } => {
            assert_eq!(feature, UnsafeFeature::EffectsUnsafe);
        }
        other => panic!("expected UnsafeFeatureUseNotAllowed error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_erases_effects_in_trusted_code() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    test_expr(&mut session, "effects_unsafe { 1 / 0 }", EffType::empty());
    test_mod(
        &mut session,
        "fn f(x: int) { effects_unsafe { idiv(1, x) } }",
        "f",
        EffType::empty(),
    );
}

/// A source failure within `effects_unsafe` poisons execution rather than reaching a caller that
/// does not expect it.
fn assert_effect_violation_by_division_by_zero(session: &mut TestSession, src: &str) {
    let error = session.try_run(src).expect_err("the division fails");
    assert_eq!(error.kind(), RuntimeErrorKind::EffectViolation);
    assert_eq!(
        error.effect_violation().unwrap().kind(),
        SourceFailureKind::DivisionByZero
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_failure_in_infallible_function_poisons() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_effect_violation_by_division_by_zero(
        &mut session,
        "fn f(x: int) -> int { effects_unsafe { idiv(1, x) } }\nf(0)",
    );
    // Poisoning ends that execution only: the session runs again.
    assert_val_eq!(session.run("1 + 1"), int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_failure_in_specialized_infallible_function_poisons() {
    // `apply`'s effects are its callback's; with a pure one, its specialization cannot fail.
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_effect_violation_by_division_by_zero(
        &mut session,
        "fn apply(f, x) { effects_unsafe { idiv(1, f(x)) } }\napply(|x| x, 0)",
    );
}

const PROBE: &str = indoc! { r#"
    struct Probe(int)

    impl Value for Probe {
        fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
        fn to_string(value: Probe) -> string { to_string(value.0) }
        fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
        fn clone(source: Probe) -> Probe { Probe(source.0) }
        fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
    }
"# };

/// Runs `src`, which defines `Probe` and resets the tracked drops, under each mode on its own,
/// expecting an effect violation by a division by zero after which `drops` are logged.
fn assert_effect_violation_dropping(src: &str, drops: isize) {
    for mode in RunMode::ALL {
        let mut session = TestSession::new();
        session.allow_unsafe();
        session.run_modes([mode]);
        let error = session.try_run(src).expect_err("the division fails");
        assert_eq!(error.kind(), RuntimeErrorKind::EffectViolation, "{mode:?}");
        assert_eq!(
            error.effect_violation().unwrap().kind(),
            SourceFailureKind::DivisionByZero,
            "{mode:?}"
        );
        assert_val_eq!(
            session.run("testing::tracked_drop_log()"),
            int(drops),
            "{mode:?}"
        );
    }
}

/// A failure within `effects_unsafe` is an effect violation where it is raised, even in a function
/// that may fail, and no cleanup runs for it, neither in the block nor around it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_failure_in_fallible_function_poisons_without_cleanup() {
    assert_effect_violation_dropping(
        &formatdoc! { r#"
            {PROBE}
            fn f(x: int) -> int {{
                let outer = Probe(1);
                let a = idiv(1, x);
                effects_unsafe {{
                    let inner = Probe(2);
                    idiv(1, a - 1)
                }}
            }}

            testing::reset_tracked_drops();
            f(1)
        "# },
        0,
    );
}

/// A function called within `effects_unsafe` fails as usual, running its own cleanup; the failure
/// becomes an effect violation once it reaches the block.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_failure_of_a_callee_poisons_after_its_cleanup() {
    assert_effect_violation_dropping(
        &formatdoc! { r#"
            {PROBE}
            fn inner(x: int) -> int {{
                let local = Probe(3);
                idiv(1, x)
            }}

            fn f(x: int) -> int {{
                let outer = Probe(1);
                effects_unsafe {{ inner(x) }}
            }}

            testing::reset_tracked_drops();
            f(0)
        "# },
        3,
    );
}

/// A function generic in its effects but called at a pure instantiation, by name or through a
/// value, cannot fail at that call: a failure within its `effects_unsafe` is an effect violation,
/// and the caller's cleanup does not run.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_unsafe_failure_in_pure_instantiation_of_effect_generic_function_poisons() {
    for call in [
        "g(|z| z, 0)",
        "{ let h: ((int) -> int, int) -> int = g; h(|z| z, 0) }",
    ] {
        assert_effect_violation_dropping(
            &formatdoc! { r#"
                {PROBE}
                fn g<! E>(f: (int) -> int ! E, x: int) -> int {{
                    let y = f(x);
                    effects_unsafe {{ idiv(1, y) }}
                }}

                fn main(x: int) -> int {{
                    let p = Probe(1);
                    let a = idiv(1, x + 1);
                    {call} + a
                }}

                testing::reset_tracked_drops();
                main(0)
            "# },
            0,
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_resolve_to_impl_effects() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // The TestEff impl for int is pure, the one for bool has the read effect.
    let mod_src = indoc! {r#"
        fn pure_project(x: int) -> int { testing::TestEff::eff_project(x) }
        fn effectful_project(x: bool) -> int { testing::TestEff::eff_project(x) }
    "#};
    test_mod(&mut session, mod_src, "pure_project", EffType::empty());
    test_mod(&mut session, mod_src, "effectful_project", effect(Read));

    // The same resolution happens for expressions.
    test_expr(
        &mut session,
        "testing::TestEff::eff_project(1)",
        EffType::empty(),
    );
    test_expr(
        &mut session,
        "testing::TestEff::eff_project(true)",
        effect(Read),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_are_quantified_in_generic_functions() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // The generic function's effect is the trait's output effect variable,
    // which gets resolved at concrete call sites through the trait constraint.
    let mod_src = indoc! {r#"
        fn generic_project(x) { testing::TestEff::eff_project(x) }
        fn call_pure(y: int) -> int { generic_project(y) }
        fn call_effectful(y: bool) -> int { generic_project(y) }
    "#};
    test_mod(&mut session, mod_src, "generic_project", effect_var(0));
    test_mod(&mut session, mod_src, "call_pure", EffType::empty());
    test_mod(&mut session, mod_src, "call_effectful", effect(Read));

    // The generic function's scheme carries the effect variable in the
    // trait constraint's output effects.
    let module = session.compile_and_get_module(mod_src);
    let def = &module
        .get_function(ustr("generic_project"))
        .unwrap()
        .definition;
    let output_effs = def
        .ty_scheme
        .constraints
        .iter()
        .find_map(|constraint| {
            let (_, _, _, _, output_effs, _) = constraint.as_have_trait()?;
            (!output_effs.is_empty()).then(|| output_effs.clone())
        })
        .expect("expected a trait constraint with output effects");
    assert_eq!(output_effs, vec![effect_var(0)]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_propagate_through_blanket_impls() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // The blanket TestEff impl over Option<T> forwards the effect of T's impl.
    let mod_src = indoc! {r#"
        fn pure_project() -> int { testing::TestEff::eff_project(testing::some_int(1)) }
        fn effectful_project() -> int { testing::TestEff::eff_project(testing::some_bool(true)) }
    "#};
    test_mod(&mut session, mod_src, "pure_project", EffType::empty());
    test_mod(&mut session, mod_src, "effectful_project", effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn associated_effect_bindings_accept_parenthesized_values() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let mod_src = indoc! {r#"
        trait Do<Self |-> ! Eff> {
            fn do(value: Self) ! Eff;
        }

        struct Pure;
        struct Single;
        struct Trailing;
        struct Union;

        impl Do for <Self = Pure |-> ! Eff = ()> {
            fn do(value: Pure) {}
        }
        impl Do for <Self = Single |-> ! Eff = (read)> {
            fn do(value: Single) { effects::read() }
        }
        impl Do for <Self = Trailing |-> ! Eff = (read,)> {
            fn do(value: Trailing) { effects::read() }
        }
        impl Do for <Self = Union |-> ! Eff = (read, write)> {
            fn do(value: Union) { effects::read(); effects::write() }
        }

        fn call_pure() { do(Pure) }
        fn call_single() { do(Single) }
        fn call_trailing() { do(Trailing) }
        fn call_union() { do(Union) }
    "#};

    test_mod(&mut session, mod_src, "call_pure", EffType::empty());
    test_mod(&mut session, mod_src, "call_single", effect(Read));
    test_mod(&mut session, mod_src, "call_trailing", effect(Read));
    test_mod(&mut session, mod_src, "call_union", effects(&[Read, Write]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn concrete_trait_output_effect_does_not_leak_inference_slot() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let mod_src = indoc! {r#"
        trait Do<Self |-> ! Eff> {
            fn do(value: Self) ! Eff;
        }

        struct ReadOnly;
        impl Do for <Self = ReadOnly |-> ! Eff = read> {
            fn do(value: ReadOnly) { effects::read() }
        }

        fn call_read() { do(ReadOnly) }
    "#};

    test_mod(&mut session, mod_src, "call_read", effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_dispatch_at_runtime() {
    let mut session = TestSession::new();

    // Trait output effects are compile-time only and do not change dispatch.
    assert_val_eq!(session.run("testing::TestEff::eff_project(21)"), int(42));
    assert_val_eq!(session.run("testing::TestEff::eff_project(true)"), int(1));
    assert_val_eq!(session.run("testing::TestEff::eff_project(false)"), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_are_rejected_in_restricted_contexts() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // The TestEff impl for string has the write effect, so a callback using it
    // cannot be passed where only the read effect is allowed.
    session
        .fail_compilation(
            r#"fn f() { effects::take_read(|| { testing::TestEff::eff_project("s"); () }) }"#,
        )
        .expect_invalid_effect_inclusion(effect(Write), effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_multiple_slots_resolve_independently() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // The TestEffPair impl for bool has read in its first effect slot and
    // write in its second one; each method must resolve to its own slot.
    let mod_src = indoc! {r#"
        fn first(x: bool) -> int { testing::TestEffPair::eff_pair_first(x) }
        fn second(x: bool) -> int { testing::TestEffPair::eff_pair_second(x) }
        fn both(x: bool) -> int { testing::TestEffPair::eff_pair_first(x) + testing::TestEffPair::eff_pair_second(x) }
    "#};
    test_mod(&mut session, mod_src, "first", effect(Read));
    test_mod(&mut session, mod_src, "second", effect(Write));
    test_mod(&mut session, mod_src, "both", effects(&[Read, Write]));

    // The same holds through generic functions; a function using both slots
    // publishes one effect variable for both, which callers still resolve.
    let generic_src = indoc! {r#"
        fn generic_first(x) { testing::TestEffPair::eff_pair_first(x) }
        fn generic_second(x) { testing::TestEffPair::eff_pair_second(x) }
        fn generic_both(x) { testing::TestEffPair::eff_pair_first(x) + testing::TestEffPair::eff_pair_second(x) }
        fn call_first(y: bool) -> int { generic_first(y) }
        fn call_second(y: bool) -> int { generic_second(y) }
        fn call_both(y: bool) -> int { generic_both(y) }
    "#};
    test_mod(&mut session, generic_src, "generic_first", effect_var(0));
    test_mod(&mut session, generic_src, "generic_second", effect_var(0));
    test_mod(&mut session, generic_src, "generic_both", effect_var(0));
    test_mod(&mut session, generic_src, "call_first", effect(Read));
    test_mod(&mut session, generic_src, "call_second", effect(Write));
    test_mod(
        &mut session,
        generic_src,
        "call_both",
        effects(&[Read, Write]),
    );

    // Effects are compile-time only; both methods dispatch normally.
    assert_val_eq!(
        session.run("testing::TestEffPair::eff_pair_first(true)"),
        int(1)
    );
    assert_val_eq!(
        session.run("testing::TestEffPair::eff_pair_second(true)"),
        int(2)
    );

    // A read-only context accepts the first (read) slot but rejects the
    // second (write) one.
    session.compile(
        r#"fn ok() { effects::take_read(|| { testing::TestEffPair::eff_pair_first(true); () }) }"#,
    );
    session
        .fail_compilation(
            r#"fn bad() { effects::take_read(|| { testing::TestEffPair::eff_pair_second(true); () }) }"#,
        )
        .expect_invalid_effect_inclusion(effect(Write), effect(Read));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_output_effects_can_join_multiple_effect_variables() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    let concrete_src = indoc! {r#"
        fn pure_join() -> int { let x: int = 1; let y: int = 2; testing::TestEffJoin::eff_join(testing::EffPair(x, y)) }
        fn read_join() -> int { let x: int = 1; testing::TestEffJoin::eff_join(testing::EffPair(x, true)) }
        fn write_join() -> int { let x: int = 1; testing::TestEffJoin::eff_join(testing::EffPair(x, "s")) }
        fn read_write_join() -> int { testing::TestEffJoin::eff_join(testing::EffPair(true, "s")) }
    "#};
    test_mod(&mut session, concrete_src, "pure_join", EffType::empty());
    test_mod(&mut session, concrete_src, "read_join", effect(Read));
    test_mod(&mut session, concrete_src, "write_join", effect(Write));
    test_mod(
        &mut session,
        concrete_src,
        "read_write_join",
        effects(&[Read, Write]),
    );

    let generic_src = indoc! {r#"
        fn generic_join(a, b) { testing::TestEffJoin::eff_join(testing::EffPair(a, b)) }
        fn call_pure() -> int { let x: int = 1; let y: int = 2; generic_join(x, y) }
        fn call_read() -> int { let x: int = 1; generic_join(x, true) }
        fn call_write() -> int { let x: int = 1; generic_join(x, "s") }
        fn call_read_write() -> int { generic_join(true, "s") }
    "#};
    test_mod(&mut session, generic_src, "generic_join", effect_var(0));
    test_mod(&mut session, generic_src, "call_pure", EffType::empty());
    test_mod(&mut session, generic_src, "call_read", effect(Read));
    test_mod(&mut session, generic_src, "call_write", effect(Write));
    test_mod(
        &mut session,
        generic_src,
        "call_read_write",
        effects(&[Read, Write]),
    );
}

/// An adaptor whose impl leaves its output effect unwritten performs the effect of the iterator
/// it wraps, as `NextEffect = E` with `I: Iterator<Item = int ! NextEffect = E>` would say, also
/// when its `where` clause only implies that requirement. So does a function, recursive or not,
/// whose `where` clause implies it. When the implied requirement is on a concrete type, the
/// selected implementation gives its effect.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_adaptor_performs_the_effect_of_the_iterator_it_wraps() {
    use PrimitiveEffect::*;

    let src = indoc! {r#"
        struct Div { n: int }

        impl Iterator for Div {
            fn next(it: &mut Div) -> Option<int> {
                it.n = it.n - 1;
                Some(idiv(1, it.n))
            }
        }

        struct Wrap<I> { inner: I }

        impl<I> Iterator for Wrap<I> where I: Iterator<Item = int> {
            fn next(it: &mut Wrap<I>) -> Option<int> {
                next(it.inner)
            }
        }

        trait Tagged<Self> where Self: Iterator<Item = int> {}

        impl Tagged for Div {}

        struct TaggedWrap<I> { inner: I }

        impl<I> Iterator for TaggedWrap<I> where I: Tagged {
            fn next(it: &mut TaggedWrap<I>) -> Option<int> {
                next(it.inner)
            }
        }

        fn wrapped_div() -> Option<int> {
            let mut wrapped = Wrap { inner: Div { n: 1 } };
            next(wrapped)
        }

        fn wrapped_array() -> Option<int> {
            let mut wrapped = Wrap { inner: iter([1]) };
            next(wrapped)
        }

        fn tagged_wrapped_div() -> Option<int> {
            let mut wrapped = TaggedWrap { inner: Div { n: 1 } };
            next(wrapped)
        }

        struct DivWrap { inner: Div }

        impl Iterator for DivWrap where Div: Tagged {
            fn next(it: &mut DivWrap) -> Option<int> {
                next(it.inner)
            }
        }

        fn div_wrapped() -> Option<int> {
            let mut wrapped = DivWrap { inner: Div { n: 1 } };
            next(wrapped)
        }

        fn pull_div() -> Option<int> where Div: Tagged {
            let mut div = Div { n: 1 };
            next(div)
        }

        fn pull<I>(it: &mut I) -> Option<int> where I: Tagged {
            next(it)
        }

        fn pull_after<I>(it: &mut I, n: int) -> Option<int> where I: Tagged {
            if n > 0 {
                pull_after(it, n - 1)
            } else {
                next(it)
            }
        }

        fn pulled_div() -> Option<int> {
            let mut div = Div { n: 1 };
            pull(div)
        }

        fn pulled_after_div() -> Option<int> {
            let mut div = Div { n: 1 };
            pull_after(div, 2)
        }
    "#};
    let mut session = TestSession::new();
    test_mod(&mut session, src, "wrapped_div", effect(Fallible));
    test_mod(&mut session, src, "wrapped_array", EffType::empty());
    test_mod(&mut session, src, "tagged_wrapped_div", effect(Fallible));
    test_mod(&mut session, src, "pulled_div", effect(Fallible));
    test_mod(&mut session, src, "pulled_after_div", effect(Fallible));
    test_mod(&mut session, src, "div_wrapped", effect(Fallible));
    test_mod(&mut session, src, "pull_div", effect(Fallible));
    // A source failure, not one escaping a call whose type says it cannot fail.
    for call in [
        "wrapped_div()",
        "tagged_wrapped_div()",
        "pulled_div()",
        "pulled_after_div()",
        "div_wrapped()",
        "pull_div()",
    ] {
        assert_eq!(
            session.fail_run(&format!("{src}\n{call}")),
            SourceFailureKind::DivisionByZero,
            "{call}"
        );
    }
}

/// A call that a parent held by the dictionary of a written requirement answers performs the
/// effect of that dictionary, as the caller gives it, even where the types of the parent are
/// known: here `Seq` holds its iterator's `Iterator`, whose effect `Div` fixes to `fallible`,
/// whether the clause writes `Div` or inference finds it, even after the call.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_held_parent_of_known_types_performs_the_effect_of_the_callers_dictionary() {
    use PrimitiveEffect::*;

    let src = indoc! {r#"
        struct Div { n: int }

        impl Iterator for Div {
            fn next(it: &mut Div) -> Option<int> {
                it.n = it.n - 1;
                Some(idiv(1, it.n))
            }
        }

        struct Box;

        impl Seq for <Self = Box |-> Item = int, Iter = Div> {
            fn iter(b: Box) -> Div {
                Div { n: 1 }
            }
        }

        trait Make<Self |-> Out> {
            fn make(x: Self) -> Out;
        }

        impl Make for <Self = bool |-> Out = Div> {
            fn make(x: bool) -> Div {
                Div { n: 2 }
            }
        }

        fn same<A>(a: A, b: A) -> A {
            a
        }

        fn walk<S>(s: S) -> Option<int> where S: Seq<Item = _, Iter = ITER> {
            let mut it: Div = iter(s);
            next(it)
        }

        fn walk_late<S>(s: S) -> Option<int> where S: Seq<Item = _, Iter = ITER> {
            let mut it = iter(s);
            let walked = next(it);
            let made = same(it, make(true));
            walked
        }

        fn walked() -> Option<int> {
            walk(Box)
        }

        fn walked_late() -> Option<int> {
            walk_late(Box)
        }
    "#};
    for iter in ["Div", "_"] {
        let src = src.replace("ITER", iter);
        let mut session = TestSession::new();
        for f in ["walked", "walked_late"] {
            test_mod(&mut session, &src, f, effect(Fallible));
            // A source failure, not one escaping a call whose type says it cannot fail.
            assert_eq!(
                session.fail_run(&format!("{src}\n{f}()")),
                SourceFailureKind::DivisionByZero,
                "{f} with `{iter}`"
            );
        }
    }
}

/// An implied requirement that the dictionary of the written one does not hold, as `Container`
/// does not hold its item's `Iterator`, performs the effect of the implementation of its types
/// once they are known, whether the `where` clause writes them or inference finds them, even
/// after the body uses it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implied_requirement_of_known_types_performs_the_effect_of_their_implementation() {
    use PrimitiveEffect::*;

    let src = indoc! {r#"
        struct Div { n: int }

        impl Iterator for Div {
            fn next(it: &mut Div) -> Option<int> {
                it.n = it.n - 1;
                Some(idiv(1, it.n))
            }
        }

        struct Source;

        trait Container<Self |-> Item> where Item: Iterator<Item = int> {
            fn get(value: Self) -> Item;
        }

        impl Container for <Self = Source |-> Item = Div> {
            fn get(value: Source) -> Div {
                Div { n: 1 }
            }
        }

        trait Make<Self |-> Out> {
            fn make(x: Self) -> Out;
        }

        impl Make for <Self = bool |-> Out = Div> {
            fn make(x: bool) -> Div {
                Div { n: 2 }
            }
        }

        fn same<A>(a: A, b: A) -> A {
            a
        }

        struct Wrap<T> { source: T }

        impl<T> Iterator for Wrap<T> where T: Container<Item = ITEM> {
            fn next(it: &mut Wrap<T>) -> Option<int> {
                let mut inner: Div = get(it.source);
                next(inner)
            }
        }

        fn wrapped() -> Option<int> {
            let mut wrapped = Wrap { source: Source };
            next(wrapped)
        }

        fn pull<T>(x: T) -> Option<int> where T: Container<Item = ITEM> {
            let mut inner: Div = get(x);
            next(inner)
        }

        fn pull_late<T>(x: T) -> Option<int> where T: Container<Item = ITEM> {
            let mut inner = get(x);
            let pulled = next(inner);
            let made = same(inner, make(true));
            pulled
        }

        fn pulled() -> Option<int> {
            pull(Source)
        }

        fn pulled_late() -> Option<int> {
            pull_late(Source)
        }
    "#};
    for item in ["Div", "_"] {
        let src = src.replace("ITEM", item);
        let mut session = TestSession::new();
        for f in ["wrapped", "pulled", "pulled_late"] {
            test_mod(&mut session, &src, f, effect(Fallible));
            // A source failure, not one escaping a call whose type says it cannot fail.
            assert_eq!(
                session.fail_run(&format!("{src}\n{f}()")),
                SourceFailureKind::DivisionByZero,
                "{f} with `{item}`"
            );
        }
    }
}

/// Requirements that imply the same application state its output effects together, as two
/// written requirements of one application do, whichever is written first and whether the
/// clause is complete or not: effects without variables are bounds, which combine, and one with
/// a variable is the effect itself, which the others must then be.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_implied_twice_state_their_output_effects_together() {
    let header = indoc! {r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> ! O> where Self: Perf<! O = O> { fn pg(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where Self: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
    "#};
    let both_orders = |first: &str, second: &str, rest: &str| {
        [format!("{first}, {second}"), format!("{second}, {first}")].map(|clause| {
            format!("{header}fn test<A, ! G, H>(x: A) -> _ where {clause}{rest} {{ perf(x) }}\n0")
        })
    };
    // What the implementation performs fits both bounds.
    for src in both_orders("A: PG<! O = fallible>", "A: PH<! O = ()>", "") {
        let signature = signature(&mut TestSession::new(), &src, "test");
        assert!(signature.contains("(x: A) -> int where"), "{signature}");
    }
    for (first, second) in [
        ("A: PG<! O = G>", "A: PH<! O = ()>"),
        ("A: PG<! O = G>", "A: PH<! O = fallible>"),
        ("A: PG<! O = G>", "A: PH<! O = H>"),
        ("A: PG<! O = G>", "A: Perf<! O = ()>"),
        ("A: Perf<! O = G>", "A: PH<! O = ()>"),
    ] {
        for rest in ["", ", .."] {
            for src in both_orders(first, second, rest) {
                let error = TestSession::new().fail_compilation(&src).into_inner();
                assert!(
                    matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
                    "{src}: {error:?}"
                );
            }
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_effect_must_not_have_more_than_def_effects() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // Pure trait method cannot be implemented with a fallible body.
    session
        .fail_compilation(
            r#"
        trait Pure<Self> {
            fn pure(x: Self);
        }

        struct S;

        impl Pure for S {
            fn pure(x: S) {
                panic("not pure")
            }
        }
        "#,
        )
        .expect_trait_method_effect_mismatch("Pure", "pure", &EffType::empty(), &effect(Fallible));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_effect_must_have_at_least_def_effects() {
    use PrimitiveEffect::*;

    let mut session = TestSession::new();

    // Deserialize trait method is fallible, pure implementation is OK (subset).
    let mod_src = indoc! { r#"
	    struct S;
	    impl Deserialize {
	        fn deserialize(v) {
	            S
	        }
	    }
    "# };
    let deserialize_trait = session.std_trait(DESERIALIZE_TRAIT_NAME);
    let module = session.compile_and_get_module(mod_src);
    let deserialize_impl = (0..module.impl_count())
        .map(LocalImplId::from_index)
        .find(|&id| {
            let trait_id = module.get_impl_trait_key_by_id(id).unwrap().trait_id();
            trait_id == deserialize_trait
        })
        .unwrap();
    let fn_id = module.get_impl_data(deserialize_impl).unwrap().methods[TraitMethodIndex::new(0)];
    let effects = &module
        .get_function_by_id(fn_id)
        .unwrap()
        .definition
        .ty_scheme
        .ty()
        .effects;
    assert_eq!(effects, &effect(Fallible));
}

/// An output effect left to inference takes the bound that the requirements of its application
/// state together only once no other requirement can still become that application. Here `PG`
/// states a pure bound for `W<A, M>`, where an implementation gives `M` its type later: the
/// effect of `PH` is pure, as where the clause writes `M = int`, in whatever order the
/// requirements are written.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inferred_output_effect_waits_for_the_requirements_that_may_bound_it() {
    let header = indoc! { r#"
        fn pure(g: () -> int ! ()) -> int { g() }
        struct W<A, F>(A, F)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Src<Self |-> Out> { fn so(x: Self) -> Out; }
        impl<A> Src for <Self = A |-> Out = int> { fn so(x: A) -> int { 1 } }
        trait PG<Self |-> M> where Self: Src<Out = M>, W<Self, M>: Perf<! O = ()> { fn pg(x: Self) -> M; }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait PK<Self> where W<Self, int>: Perf<! O = fallible> { fn pk(x: Self) -> int; }
    "# };
    for m in ["_", "int"] {
        let pg = format!("A: PG<M = {m}>");
        let requirements = [pg.as_str(), "A: PH", "A: PK"];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let clause = order.map(|index| requirements[index]).join(", ");
            for dots in ["", ", .."] {
                let src = format!(
                    "{header}fn test<A>(x: A) -> int where {clause}{dots} {{ ph(x) }}\nfn caller<A>(x: A) -> int where A: PG<M = int>, A: PH, A: PK{dots} {{ pure(|| test(x)) }}\n0"
                );
                let mut session = TestSession::new();
                let test = signature(&mut session, &src, "test");
                assert!(
                    test.contains("A: PH <! O = ()>") || test.contains("A: PH < ! O = ()>"),
                    "{src}: {test}"
                );
            }
        }
    }
}

/// The effect of a use takes the bound of its requirement once no other requirement can still
/// become the same and change that bound. Here `x` and `y` could still be of one type when
/// solving has nothing left to do, in a function as in an expression, and the requirement on
/// `y` would make the one on `x` pure: inference does not choose the effect of `perf(x)`.
/// Types that tell the two apart settle it, and so does a bound that the other one keeps.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_effect_of_a_use_that_still_waits_asks_for_types() {
    let header = indoc! { r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        fn lo<T>(x: T) -> int where T: Perf<! O = ()> { 1 }
        fn hi<T>(x: T) -> int where T: Perf<! O = fallible> { 1 }
    "# };
    for uses in ["hi(x); lo(y)", "lo(y); hi(x)"] {
        for item in [
            format!("|x, y| {{ {uses}; perf(x) }}"),
            format!("fn test(x, y) {{ {uses}; perf(x) }}\n0"),
            format!(
                "fn test<A>(x: A, y) where A: Perf<! O = fallible>, .. {{ {uses}; perf(x) }}\n0"
            ),
        ] {
            let src = format!("{header}{item}");
            match TestSession::new().fail_compilation(&src).into_inner() {
                CompilationErrorImpl::OutputEffectNotChosen {
                    trait_ref,
                    effect,
                    written_by: None,
                    ..
                } => assert_eq!(
                    (trait_ref.as_str(), effect.as_str()),
                    ("Perf", "O"),
                    "{src}"
                ),
                error => panic!("{error:?}\n{src}"),
            }
        }
        for (item, fallible) in [
            (
                format!("fn test<A, B>(x: A, y: B) {{ {uses}; perf(x) }}"),
                true,
            ),
            (format!("fn test(x, y) {{ {uses}; perf(y) }}"), false),
        ] {
            let src = format!("{header}{item}\n0");
            let test = signature(&mut TestSession::new(), &src, "test");
            assert_eq!(
                test.contains("-> int ! fallible"),
                fallible,
                "{src}: {test}"
            );
        }
    }
}

/// An output effect that a requirement leaves to infer is the effect of each application that
/// states it, and takes the bounds of all of them, also those of an application that joins
/// one of them later. Here the parents state `K` for `Perf` and `Pin`, which other parents
/// bound to `fallible` and `()`: performed bounds intersect, so `K` is pure, whether `M` is
/// written or an implementation gives it later, in either order of the requirements, as when
/// `K` is written.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inferred_output_effect_takes_the_bounds_that_join_later() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Src<Self |-> M> { fn src(x: Self) -> M; }
        impl<A> Src for <Self = A |-> M = int> { fn src(x: A) -> int { 1 } }
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> M, ! K> where Self: Src<M = M>, W<Self, M>: Pin<! I = K>, W<Self, int>: Perf<! O = K> { fn pg(x: Self) -> M; }
        trait PK<Self> where W<Self, int>: Perf<! O = fallible>, W<Self, int>: Pin<! I = ()> { fn pk(x: Self) -> int; }
    "# };
    for m in ["_", "int"] {
        for k in ["", ", ! K = ()"] {
            let pg = format!("A: PG<M = {m}{k}>");
            for clause in [format!("{pg}, A: PK"), format!("A: PK, {pg}")] {
                for dots in ["", ", .."] {
                    let src =
                        format!("{header}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0");
                    let test =
                        signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                    assert!(test.contains("! K = ()>"), "{src}: {test}");
                }
            }
        }
    }
}

/// An output effect that a requirement leaves to infer is learned as soon as no other
/// requirement can change its bound, also where one could still become its application.
///
/// Here the applications of `Perf` with a callback of effect `M` and with a pure one become
/// the same once `M` is known to be pure, so `K` takes both of their bounds. `M` is learned
/// first although an application of `Pin` depends on `K`, as it has the same bound. Writing one
/// of the effects gives the other the same value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inferred_output_effect_is_learned_once_its_bound_cannot_change() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> ! M> where W<Self, (() -> int ! ())>: Pin<! I = M>, W<Self, (() -> int ! ())>: Pin<! I = ()>, W<Self, (() -> int ! M)>: Perf<! O = ()> { fn pg(x: Self) -> int; }
        trait PH<Self |-> ! K> where W<Self, (() -> int ! ())>: Perf<! O = K>, W<Self, (() -> int ! ())>: Perf<! O = fallible>, W<Self, (() -> int ! K)>: Pin<! I = ()> { fn ph(x: Self) -> int; }
    "# };
    for (pg, ph) in [
        ("A: PG", "A: PH"),
        ("A: PG<! M = ()>", "A: PH"),
        ("A: PG", "A: PH<! K = ()>"),
    ] {
        for clause in [format!("{pg}, {ph}"), format!("{ph}, {pg}")] {
            for dots in ["", ", .."] {
                let src =
                    format!("{header}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0");
                let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                assert!(
                    test.contains("A: PG <! M = ()>") && test.contains("A: PH <! K = ()>"),
                    "{src}: {test}"
                );
            }
        }
    }
}

/// The output effects of one requirement are learned each on its own: one whose bound no other
/// requirement can change is known while another one waits.
///
/// Here every bound of the first effect of `Both` gives a pure `M`, which makes the requirement
/// with a callback of effect `M` the one with a pure callback, so `K` takes its bound too.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_output_effects_of_a_requirement_are_learned_each_on_its_own() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Both<Self |-> ! F, G> { fn first(x: Self) -> int ! F; fn second(x: Self) -> int ! G; }
        trait PG<Self |-> ! M> where W<Self, (() -> int ! ())>: Both<! F = M, G = fallible>, W<Self, (() -> int ! ())>: Both<! F = (), G = fallible>, W<Self, (() -> int ! M)>: Both<! F = (), G = ()> { fn pg(x: Self) -> int ! M; }
        trait PH<Self |-> ! K> where W<Self, (() -> int ! ())>: Both<! F = (), G = K> { fn ph(x: Self) -> int ! K; }
    "# };
    for (pg, ph) in [
        ("A: PG", "A: PH"),
        ("A: PG<! M = ()>", "A: PH"),
        ("A: PG", "A: PH<! K = ()>"),
    ] {
        for clause in [format!("{pg}, {ph}"), format!("{ph}, {pg}")] {
            for dots in ["", ", .."] {
                let src =
                    format!("{header}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0");
                let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                assert!(
                    test.contains("A: PG <! M = ()>") && test.contains("A: PH <! K = ()>"),
                    "{src}: {test}"
                );
            }
        }
    }
}

/// An output effect that a requirement leaves to infer takes its bound once no other
/// requirement can still become the same and change it. Inference does not choose one that
/// still waits when solving has nothing left to do: the source writes it.
///
/// In both programs, `N` stays generic, so `W<A, N>` could still be `W<A, int>`, which would
/// make `M` pure. `M` also decides whether the two requirements that bound `K` are one: of
/// `Perf` in the first program, and of `Tag` in the second one, where `X` and `Y` are then one
/// type. Once `M` is written, `K` is learned from it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_effect_that_still_waits_is_written() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Tag<Self |-> T> { fn tag(x: Self) -> T; }
    "# };
    let direct = indoc! { r#"
        trait PG<Self |-> N, ! M> where W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, int>: Pin<! I = fallible>, W<Self, (() -> int ! M)>: Perf<! O = ()> { fn pg(x: Self) -> N; }
        trait PH<Self |-> ! K> where W<Self, (() -> int ! fallible)>: Perf<! O = K>, W<Self, (() -> int ! fallible)>: Perf<! O = fallible> { fn ph(x: Self) -> int ! K; }
    "# };
    let through_a_type = indoc! { r#"
        trait PG<Self |-> N, X, ! M> where W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, int>: Pin<! I = fallible>, W<Self, (() -> int ! M)>: Tag<T = X>, W<Self, X>: Perf<! O = ()> { fn pg(x: Self) -> N; }
        trait PH<Self |-> Y, ! K> where W<Self, (() -> int ! fallible)>: Tag<T = Y>, W<Self, Y>: Perf<! O = fallible>, W<Self, Y>: Perf<! O = K> { fn ph(x: Self) -> Y; }
    "# };
    for (traits, pg, ph) in [
        (direct, "A: PG<N = _", "A: PH"),
        (through_a_type, "A: PG<N = _, X = _", "A: PH<Y = _>"),
    ] {
        for (m, written) in [("", false), (", ! M = fallible", true)] {
            let pg = format!("{pg}{m}>");
            for clause in [format!("{pg}, {ph}"), format!("{ph}, {pg}")] {
                for dots in ["", ", .."] {
                    let src = format!(
                        "{header}{traits}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0"
                    );
                    if written {
                        let test =
                            signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                        assert!(
                            test.contains("! M = fallible>") && test.contains("! K = ()>"),
                            "{src}: {test}"
                        );
                        continue;
                    }
                    assert_output_effect_to_write(&src, &[("PG", "M"), ("PH", "K")]);
                }
            }
        }
    }
}

/// Assert that `src` is refused for an output effect that inference does not choose, which
/// one of `writers` can write: a trait and the output effect of it.
fn assert_output_effect_to_write(src: &str, writers: &[(&str, &str)]) {
    match TestSession::new().fail_compilation(src).into_inner() {
        CompilationErrorImpl::OutputEffectNotChosen {
            written_by: Some((by_trait, _, by_effect)),
            ..
        } => assert!(
            writers.contains(&(by_trait.as_str(), by_effect.as_str())),
            "{by_trait} {by_effect}\n{src}"
        ),
        error => panic!("{error:?}\n{src}"),
    }
}

/// What reads an output effect that still waits does not change that it is to write: the
/// requirement that would bound it differently is known wherever the effect is used. Here
/// `N` stays generic, so `W<A, N>` could still be `W<A, int>` and make `M` pure. `M` is read
/// by a prerequisite of an implementation, whose output then tells that two requirements are
/// one, by a use in the body, and by a requirement of the contract.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_effect_that_still_waits_is_written_whatever_reads_it() {
    // A prerequisite reads it.
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Maker<Self |-> ! E> { fn mk(x: Self) -> int ! E; }
        impl<A, B, ! E> Pick for <Self = A |-> Out = B> where A: Maker<! E = E>, W<A, (() -> int ! E)>: Tag<Out = B> { fn pick(x: A) -> B { tag(W(x, || mk(x))) } }
        trait PG<Self |-> N ! M> where W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, int>: Pin<! I = fallible>, Self: Maker<! E = M> { fn pg(x: Self) -> N; }
        trait PH<Self |-> X ! K> where Self: Pick<Out = X>, W<Self, X>: Perf<! O = ()>, W<Self, int>: Perf<! O = K>, W<Self, int>: Perf<! O = fallible> { fn ph(x: Self) -> X; }
    "# };
    let tag = "W<A, (() -> int ! fallible)>: Tag<Out = int>";
    for (m, written) in [("", false), (" ! M = fallible", true)] {
        let (pg, ph) = (format!("A: PG<N = _{m}>"), "A: PH<X = _>");
        for clause in [format!("{pg}, {ph}, {tag}"), format!("{tag}, {ph}, {pg}")] {
            for dots in ["", ", .."] {
                let src =
                    format!("{header}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0");
                if written {
                    let test =
                        signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                    assert!(test.contains("X = int ! K = ()>"), "{src}: {test}");
                } else {
                    assert_output_effect_to_write(&src, &[("PG", "M"), ("PH", "K")]);
                }
            }
        }
    }
    // A use in the body, or a requirement of the contract, reads it.
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        struct Boxed<A ! E> { a: A, f: () -> int ! E }
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
    "# };
    let pins =
        "W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, int>: Pin<! I = fallible>";
    for in_contract in ["", ", Boxed<Self ! M>: Tag"] {
        let parent = format!(
            "trait PG<Self |-> N ! M> where {pins}{in_contract} {{ fn cb(x: Self) -> (N, Boxed<Self ! M>); }}\n"
        );
        for body in ["1", "cb(x); 1", "tag(cb(x).1)"] {
            for dots in ["", ", .."] {
                let src = format!(
                    "{header}{parent}fn test<A>(x: A) -> int where A: PG<N = _>{dots} {{ {body} }}\n0"
                );
                assert_output_effect_to_write(&src, &[("PG", "M")]);
            }
        }
    }
}

/// The requirements that could still become the application of an output effect are those of
/// the function that it is of: the ones that its contract writes or implies, and the ones that
/// its code asks for, wherever inference holds them.
///
/// Here `lo` asks for a pure `Perf` on the type of `y`, which could still be `A` or `W<A, N>`,
/// while the contract leaves the effect of the parent to infer and bounds it as fallible.
/// With the same bound, or with a type that cannot be the other one, the effect is taken.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_effect_waits_for_what_the_code_asks_too() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: Perf<! O = E> { fn parent(x: Self) -> int ! E; }
        fn lo<T>(x: T) -> int where T: Perf<! O = ()> { 1 }
        fn hi<T>(x: T) -> int where T: Perf<! O = fallible> { 1 }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait Q<Self |-> N> { fn q(x: Self) -> N; }
    "# };
    let clause = "A: Parent, A: Perf<! O = fallible>, ..";
    for (item, taken) in [
        (
            format!("fn test<A>(x: A, y) where {clause} {{ lo(y); parent(x) }}"),
            false,
        ),
        (
            format!("fn test<A>(x: A, y) where {clause} {{ parent(x); lo(y) }}"),
            false,
        ),
        (
            format!("fn test<A>(x: A, y) where {clause} {{ hi(y); parent(x) }}"),
            true,
        ),
        (
            format!("fn test<A, B>(x: A, y: B) where {clause} {{ lo(y); parent(x) }}"),
            true,
        ),
    ] {
        let src = format!("{header}{item}\n0");
        if taken {
            let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
            assert!(test.contains("Parent <! E = fallible>"), "{src}: {test}");
        } else {
            assert_output_effect_to_write(&src, &[("Parent", "E")]);
        }
    }
    let clause = "A: Q<N = _>, A: PH, W<A, int>: Perf<! O = fallible>, ..";
    for (uses, taken) in [
        ("lo(W(x, q(x))); ph(x)", false),
        ("hi(W(x, q(x))); ph(x)", true),
    ] {
        let src = format!("{header}fn test<A>(x: A) -> int where {clause} {{ {uses} }}\n0");
        if taken {
            let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
            assert!(test.contains("PH <! O = fallible>"), "{src}: {test}");
        } else {
            assert_output_effect_to_write(&src, &[("PH", "O")]);
        }
    }
}

/// In a recursive group, each function has its contract: a requirement of another function
/// is not one that could become the application of this one. Here the two bounded requirements
/// of one clause can never be the same, as `N` would be both `bool` and `int`, while the ones of
/// two clauses could be if their holes were compared.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_effect_does_not_wait_for_the_contract_of_another_function() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Holder<Self |-> N ! M> where W<N, int>: Perf<! O = M>, W<N, int>: Perf<! O = fallible>, W<bool, N>: Perf<! O = ()> { fn hold(x: Self) -> N; }
    "# };
    let function = |name: &str, callee: &str, dots: &str| {
        format!(
            "fn {name}<A>(x: A, n: int) -> int where A: Holder<N = _>{dots} {{ if n == 0 {{ 1 }} else {{ {callee}(x, n - 1) }} }}\n"
        )
    };
    for dots in ["", ", .."] {
        let (test, other) = (
            function("test", "other", dots),
            function("other", "test", dots),
        );
        for items in [format!("{test}{other}"), format!("{other}{test}")] {
            let src = format!("{header}{items}0");
            let mut session = TestSession::new();
            for name in ["test", "other"] {
                let found = signature(&mut session, &src, name).replace("< !", "<!");
                assert!(found.contains("! M = fallible>"), "{src}: {found}");
            }
        }
    }
}

/// A use that asks for a fixed effect bounds the effect that the contract leaves to infer, as a
/// requirement of the clause does. A requirement that could still become the same one keeps
/// that effect waiting only if it would then be another row: here `Q` bounds `Perf` for `N`,
/// which could still be `A`. The effect is performed, so bounds intersect: a pure use keeps
/// its row whatever `Q` adds, and a fallible one would become pure with a pure `Q`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_fixed_request_waits_only_for_a_bound_that_differs() {
    let header = indoc! { r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: Perf<! O = E> { fn parent(x: Self) -> int ! E; }
        fn lo<T>(x: T) -> int where T: Perf<! O = ()> { 1 }
        fn hi<T>(x: T) -> int where T: Perf<! O = fallible> { 1 }
    "# };
    for (use_, asked) in [("hi(x)", "fallible"), ("lo(x)", "()")] {
        for bound in [None, Some("fallible"), Some("()")] {
            let q = match bound {
                Some(bound) => format!(
                    "trait Q<Self |-> N> where N: Perf<! O = {bound}> {{ fn q(x: Self) -> N; }}\n"
                ),
                None => "trait Q<Self |-> N> { fn q(x: Self) -> N; }\n".to_string(),
            };
            for clause in ["A: Parent, A: Q<N = _>", "A: Q<N = _>, A: Parent"] {
                let src =
                    format!("{header}{q}fn test<A>(x: A) -> int where {clause} {{ {use_} }}\n0");
                if bound.is_none_or(|bound| bound == asked || asked == "()") {
                    let test =
                        signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                    assert!(
                        test.contains(&format!("Parent <! E = {asked}>")),
                        "{src}: {test}"
                    );
                } else {
                    assert_output_effect_to_write(&src, &[("Parent", "E")]);
                }
            }
        }
    }
}

/// An effect takes the bounds of every application that it is the effect of: here `K` is that
/// of `Pin`, which bounds it to `()`, and of `Perf` for `W<A, N>`, which could still be the
/// application whose effect is `M`. So `M` would be pure if `N` were `int`, and waits for it,
/// whether `K` is inferred or written as what it is inferred to be, in both orders.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_takes_the_bounds_of_each_application_that_it_is_the_effect_of() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait PG<Self |-> ! M> where W<Self, int>: Perf<! O = M>, W<Self, int>: Perf<! O = fallible> { fn pg(x: Self) -> int ! M; }
        trait PH<Self |-> N ! K> where W<Self, N>: Perf<! O = K>, Self: Pin<! I = K>, Self: Pin<! I = ()> { fn ph(x: Self) -> N ! K; }
    "# };
    for dots in ["", ", .."] {
        for ph in ["A: PH<N = _>", "A: PH<N = _ ! K = ()>"] {
            for clause in [format!("A: PG, {ph}"), format!("{ph}, A: PG")] {
                let src =
                    format!("{header}fn test<A>(x: A) -> int where {clause}{dots} {{ 1 }}\n0");
                assert_output_effect_to_write(&src, &[("PG", "M")]);
            }
        }
    }
}

/// The pure row that a use asks for is a bound of the effect that the contract leaves to infer,
/// and no bound of a requirement that could still become the application changes it, as
/// performed bounds intersect: here `N` could be `A`, with one bound on `Perf` or two, in
/// either order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_bounds_of_a_requirement_that_could_join_count_together() {
    let header = indoc! { r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: Perf<! O = E> { fn parent(x: Self) -> int ! E; }
        fn lo<T>(x: T) -> int where T: Perf<! O = ()> { 1 }
    "# };
    for (bounds, taken) in [
        ("N: Perf<! O = read>, N: Perf<! O = fallible>", true),
        ("N: Perf<! O = fallible>, N: Perf<! O = read>", true),
        ("N: Perf<! O = ()>", true),
        ("N: Perf<! O = fallible>", true),
    ] {
        let q = format!("trait Q<Self |-> N> where {bounds} {{ fn q(x: Self) -> N; }}\n");
        for clause in ["A: Parent, A: Q<N = _>", "A: Q<N = _>, A: Parent"] {
            let src = format!("{header}{q}fn test<A>(x: A) -> int where {clause} {{ lo(x) }}\n0");
            if taken {
                let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
                assert!(test.contains("Parent <! E = ()>"), "{src}: {test}");
            } else {
                assert_output_effect_to_write(&src, &[("Parent", "E")]);
            }
        }
    }
}

/// What a function states for a trait application is one thing, whether its clause writes it,
/// a parent implies it or its code asks for it, in whatever order: here `Parent` leaves the
/// effect of `A: Perf` to infer, and each use and each written requirement bounds it. The
/// effect is performed, so it is pure as soon as one of them is.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_code_and_the_clause_bound_one_effect_in_any_order() {
    let header = indoc! { r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: Perf<! O = E> { fn parent(x: Self) -> int ! E; }
        fn lo<T>(x: T) -> int where T: Perf<! O = ()> { 1 }
        fn hi<T>(x: T) -> int where T: Perf<! O = fallible> { 1 }
        fn id<T>(x: T) -> T { x }
    "# };
    let clauses = [
        ("A: Parent", false),
        ("A: Parent, ..", false),
        ("A: Parent, A: Perf<! O = fallible>", false),
        ("A: Perf<! O = fallible>, A: Parent, ..", false),
        ("A: Parent, A: Perf<! O = ()>", true),
    ];
    let bodies = [
        ("hi(x)", false),
        ("hi(x); parent(x)", false),
        ("lo(x)", true),
        ("hi(x); lo(x)", true),
        ("lo(x); hi(x)", true),
        ("let y = id(x); hi(x); lo(y)", true),
        ("hi(x); lo(x); parent(x)", true),
        ("parent(x); lo(x); hi(x)", true),
    ];
    for (clause, pure_clause) in clauses {
        for (body, pure_body) in bodies {
            let src = format!("{header}fn test<A>(x: A) -> int where {clause} {{ {body} }}\n0");
            let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
            let effect = if pure_clause || pure_body {
                "()"
            } else {
                "fallible"
            };
            assert!(
                test.contains(&format!("Parent <! E = {effect}>")),
                "{src}: {test}"
            );
        }
    }
}

/// An effect takes the bounds of every application that it is the effect of, whatever reads
/// them and whenever: here `K` is fallible by `Pin`, and the effect of `Perf` for `W<A, N>`,
/// which would make it pure with the bound of `PG` if `N` were `int`. So `K` waits for `N`
/// and is to write, with or without a use of `Perf`, in both clause forms.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_that_a_use_reads_waits_for_an_application_that_could_join() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait PG<Self |-> ! M> where W<Self, int>: Perf<! O = M>, W<Self, int>: Perf<! O = ()> { fn pg(x: Self) -> int ! M; }
        trait PH<Self |-> N ! K> where W<Self, N>: Perf<! O = K>, Self: Pin<! I = K>, Self: Pin<! I = fallible> { fn ph(x: Self) -> N ! K; }
    "# };
    for clause in [
        "A: PG, A: PH<N = _>",
        "A: PH<N = _>, A: PG",
        "A: PG, A: PH<N = _>, ..",
        "A: PH<N = _>, A: PG, ..",
    ] {
        for body in ["1", "perf(W(x, ph(x)))"] {
            let src = format!("{header}fn test<A>(x: A) -> int where {clause} {{ {body} }}\n0");
            assert_output_effect_to_write(&src, &[("PH", "K")]);
        }
    }
}

/// A requirement that the clause writes is also one that a call asks for: its bound and that
/// of a parent are those of one application for the call as they are without it. Here the
/// written `fallible` and the pure bound of `PP` give the pure effect of `PH`, with a body
/// that calls `ph` or not.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_written_bound_and_a_bound_of_a_parent_are_one_for_a_call() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait PP<Self> where W<Self, int>: Perf<! O = ()> { fn pp(x: Self) -> int; }
    "# };
    for clause in [
        "A: PH, W<A, int>: Perf<! O = fallible>, A: PP",
        "A: PP, W<A, int>: Perf<! O = fallible>, A: PH",
        "W<A, int>: Perf<! O = fallible>, A: PP, A: PH, ..",
    ] {
        for body in ["1", "ph(x)", "pp(x); ph(x)"] {
            let src = format!("{header}fn test<A>(x: A) -> int where {clause} {{ {body} }}\n0");
            let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
            assert!(test.contains("PH <! O = ()>"), "{src}: {test}");
        }
    }
}

/// An output effect that no requirement of its application bounds has nothing to take, so
/// it does not wait and stays generic, whatever another output effect of that application
/// states: here `M` with and without a second output effect that is pure everywhere.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_effect_without_a_bound_does_not_wait_for_another_one() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pure<Self |-> ! P> { fn pure(x: Self) -> int ! P; }
    "# };
    let one = indoc! { r#"
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait PG<Self |-> N ! M> where W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, (() -> int ! M)>: Tag { fn pg(x: Self) -> N; }
    "# };
    let two = |first: &str, second: &str| {
        format!(
            "trait Pin<Self |-> ! I, Z> {{ fn pin(x: Self) -> int ! I; fn pz(x: Self) -> int ! Z; }}\n\
             trait PG<Self |-> N ! M, Z> where {first}, {second} {{ fn pg(x: Self) -> N; }}\n"
        )
    };
    let pures = "Self: Pure<! P = Z>, Self: Pure<! P = ()>";
    let pins = "W<Self, N>: Pin<! I = (), Z = ()>, W<Self, int>: Pin<! I = M, Z = Z>, W<Self, (() -> int ! M)>: Tag";
    for traits in [one.to_string(), two(pures, pins), two(pins, pures)] {
        for dots in ["", ", .."] {
            let src = format!(
                "{header}{traits}fn test<A>(x: A) -> int where A: PG<N = _>{dots} {{ 1 }}\n0"
            );
            let test = signature(&mut TestSession::new(), &src, "test").replace("< !", "<!");
            assert!(
                !test.contains("M = ()") && !test.contains("M = fallible"),
                "{src}: {test}"
            );
        }
    }
}

/// A use takes the bound that a requirement of the contract gives to its effect once no
/// other requirement can still become the same: here the body makes `M` an `int`, so the two
/// requirements on `Perf` are one, and pure, as where the clause writes `int`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_use_takes_the_bound_of_a_requirement_once_no_other_can_join() {
    let header = indoc! { r#"
        fn pure(k: () -> int ! ()) -> int { k() }
        struct W<A, F>(A, F)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> M> where W<Self, M>: Perf<! O = ()> { fn pg(x: Self) -> M; }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait PK<Self> where W<Self, int>: Perf<! O = fallible> { fn pk(x: Self) -> int; }
    "# };
    for m in ["_", "int"] {
        for (parents, last) in [("", "perf(W(x, (1: int)))"), (", A: PH", "ph(x)")] {
            for clause in [
                format!("A: PG<M = {m}>, A: PK{parents}"),
                format!("A: PK{parents}, A: PG<M = {m}>"),
            ] {
                let src = format!(
                    "{header}fn test<A>(x: A) -> int where {clause} {{ let a: int = pg(x); {last} }}\n\
                     fn caller<A>(x: A) -> int where {clause}, .. {{ pure(|| test(x)) }}\n0"
                );
                TestSession::new().compile(&src);
            }
        }
    }
}

/// An output effect that a parent leaves to infer takes the bounds that the clause writes for
/// its application together, whichever is written first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implied_output_effect_takes_the_written_bounds_together() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
    "# };
    let bounds = [
        "W<A, int>: Perf<! O = fallible>",
        "W<A, int>: Perf<! O = ()>",
    ];
    for body in ["ph(x)", "1"] {
        for order in [[0, 1], [1, 0]] {
            let clause = order.map(|index| bounds[index]).join(", ");
            let src =
                format!("{header}fn test<A>(x: A) -> int where A: PH, {clause} {{ {body} }}\n0");
            let test = signature(&mut TestSession::new(), &src, "test");
            assert!(
                test.contains("A: PH <! O = ()>") || test.contains("A: PH < ! O = ()>"),
                "{src}: {test}"
            );
        }
    }
}

/// A requirement inferred from a call bounds the same effect as a written one, even
/// through a trait without output effects of its own.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_implies_the_same_effect_bounds_as_a_written_requirement() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Pure<Self> where Self: T<! O = ()> { fn read(x: Self) -> int; }
        trait Child<Self> where Self: Pure { fn child(x: Self) -> int; }
    "# };
    for (requirement, call) in [
        ("Pure", "other(x)"),
        ("Child", "other(x)"),
        ("Child", "child(x)"),
    ] {
        for body in [format!("{call} + m(x)"), format!("m(x) + {call}")] {
            let src = formatdoc! {"
                {header}
                fn other<A>(x: A) -> int where A: {requirement} {{ 1 }}
                fn test<A>(x: A) -> int where A: T<! O = fallible>, .. {{ {body} }}
                0
            "};
            test_mod(&mut TestSession::new(), &src, "test", no_effects());
        }
    }
}

/// The bound implied by `other` changes `M` only if `N` is `int`. If `N` stays
/// unknown, inference must leave the choice to the author.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_waits_for_a_bound_implied_by_a_call() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> ! M> where W<Self, int>: Perf<! O = M>, W<Self, int>: Perf<! O = fallible> { fn pg(x: Self) -> int ! M; }
        trait PH<Self |-> N> where W<Self, N>: Perf<! O = ()> { fn ph(x: Self) -> N; }
    "# };
    for (n, expected) in [("_", None), ("int", Some("()")), ("bool", Some("fallible"))] {
        let src = formatdoc! {"
            {header}
            fn other<A>(x: A) -> int where A: PH<N = {n}>, .. {{ 1 }}
            fn test<A>(x: A) -> int where A: PG, .. {{ other(x) }}
            0
        "};
        if let Some(effect) = expected {
            let test = signature(&mut TestSession::new(), &src, "test");
            assert!(test.contains(&format!("! M = {effect}>")), "{src}: {test}");
            assert!(!test.contains("Perf"), "{src}: {test}");
        } else {
            match TestSession::new().fail_compilation(&src).into_inner() {
                CompilationErrorImpl::OutputEffectNotChosen {
                    trait_ref,
                    effect,
                    written_by: Some((by, _, name)),
                    ..
                } => {
                    assert_eq!((by.as_str(), name.as_str()), ("PG", "M"));
                    assert_eq!((trait_ref.as_str(), effect.as_str()), ("Perf", "O"));
                }
                error => panic!("{error:?}\n{src}"),
            }
        }
    }
}

/// The two bounds implied by `P` share `M`. A written requirement or an
/// implementation of `Src` determines whether the pure bound applies to `m`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_implies_output_types_that_determine_an_effect_bound() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Src<Self |-> Out> { fn so(x: Self) -> Out; }
        trait P<Self |-> M> where Self: Src<Out = M>, W<Self, M>: T<! O = ()> { fn p(x: Self) -> M; }
        fn other<A>(x: A) -> int where A: P<M = _> { 1 }
    "# };
    for (ty, value, effect) in [("int", "1", ""), ("bool", "true", " ! fallible")] {
        let implementation = format!(
            "impl<X> Src for <Self = [X] |-> Out = {ty}> {{ fn so(x: [X]) -> {ty} {{ {value} }} }}"
        );
        let written = format!("A: Src<Out = {ty}>, ");
        for (receiver, clause, item) in [
            ("A", written.as_str(), ""),
            ("[A]", "", implementation.as_str()),
        ] {
            let src = formatdoc! {"
                {header}
                {item}
                fn test<A>(x: {receiver}, n: int) -> int where {clause}W<{receiver}, int>: T<! O = fallible>, .. {{
                    other(x) + m(W(x, n))
                }}
                0
            "};
            let test = signature(&mut TestSession::new(), &src, "test");
            assert!(test.contains(&format!("M = {ty}>")), "{src}: {test}");
            assert!(
                test.contains(&format!("-> int{effect} where")),
                "{src}: {test}"
            );
            assert_eq!(test.contains("Src"), !clause.is_empty(), "{src}: {test}");
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn calls_share_the_output_effect_of_a_common_parent() {
    let src = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: T<! O = E> { fn pm(x: Self) -> int ! E; }
        fn via<X>(x: X) -> int where X: Parent { 1 }
        fn any<X>(x: X) -> int where X: T { 1 }
        fn test<A>(x: A) -> int { via(x); any(x) }
        0
    "# };
    let test = signature(&mut TestSession::new(), src, "test");
    assert!(
        test.contains("! E = e₀>") && test.contains("! O = e₀>"),
        "{test}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_group_takes_a_bound_implied_by_a_call() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Rq<Self |-> ! I> { fn give(x: Self, f: () -> int ! I) -> int; }
        trait Pure<Self> where Self: T<! O = ()> { fn rd(x: Self) -> int; }
        fn leaf<A>(x: A) -> int where A: Pure { 1 }
    "# };
    for sig in group_signatures_in_both_orders(
        header,
        [
            "fn test<A>(x: A, n: int) -> int { if n == 0 { give(x, || m(x)) } else { other(x, n - 1) } }",
            "fn other<B>(x: B, n: int) -> int { if n == 0 { leaf(x) } else { test(x, n - 1) } }",
        ],
    ) {
        assert!(
            sig.contains("! O = ()>") && sig.contains("! I = e₀>"),
            "{sig}"
        );
    }
}

/// The signatures of `test` and `other` with `functions` after `header`, in both orders of the
/// functions, which must give the same ones.
fn group_signatures_in_both_orders(header: &str, functions: [&str; 2]) -> [String; 2] {
    let mut found = Vec::new();
    for [first, second] in [functions, [functions[1], functions[0]]] {
        let src = format!("{header}{first}\n{second}\n0");
        let mut session = TestSession::new();
        found.push(["test", "other"].map(|name| signature(&mut session, &src, name)));
    }
    assert_eq!(found[0], found[1], "{functions:?}");
    found.swap_remove(0)
}

/// The functions of a recursive group take the effects of their applications alike whatever
/// order they are written in: each with what it states, and an equal requirement that it gets
/// from the instance of another function's contract as a requirement of its own, not as one
/// that its code states.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_group_takes_its_effects_alike_in_both_orders() {
    let performed = indoc! { r#"
        fn pure(f: () -> int ! ()) -> int { f() }
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: T<! O = E> { fn pm(x: Self) -> int ! E; }
        trait PB<Self> where Self: T<! O = ()> { fn pb(x: Self) -> int; }
        trait PF<Self> where Self: T<! O = fallible> { fn pf(x: Self) -> int; }
        fn lo<X>(x: X) -> int where X: T<! O = ()> { 1 }
        fn hi<X>(x: X) -> int where X: T<! O = fallible> { 1 }
        fn any<X>(x: X) -> int where X: T { 1 }
    "# };
    let received = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self, f: () -> int ! O) -> int; }
        fn lo<X>(x: X) -> int where X: T<! O = ()> { 1 }
        fn hi<X>(x: X) -> int where X: T<! O = fallible> { 1 }
        fn any<X>(x: X) -> int where X: T { 1 }
    "# };
    let function = |name: &str, clause: &str, uses: &str, callee: &str| {
        format!(
            "fn {name}<A>(x: A, n: int) -> int {clause}{{ if n == 0 {{ {uses} 1 }} else {{ {uses} {callee}(x, n - 1) }} }}"
        )
    };
    for (header, test, other) in [
        (
            performed,
            ("where .. ", "pure(|| m(x));"),
            ("where .. ", "lo(x); hi(x);"),
        ),
        (
            performed,
            ("", "any(x); pb(x);"),
            ("where A: Parent, .. ", "hi(x); pf(x);"),
        ),
        (
            received,
            ("where A: T<! O = ()> ", "m(x, || 1); hi(x);"),
            ("where A: T<! O = ()>, .. ", "any(x); lo(x);"),
        ),
    ] {
        let functions = [
            function("test", test.0, test.1, "other"),
            function("other", other.0, other.1, "test"),
        ];
        group_signatures_in_both_orders(header, [&functions[0], &functions[1]]);
    }
}

/// A requirement that the functions of a recursive group state several times is published once.
/// Here `other` asks for the pure and the fallible `T`, and gets both again from `test`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_group_publishes_a_requirement_once() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self, f: () -> int ! O) -> int; }
        fn lo<X>(x: X) -> int where X: T<! O = ()> { 1 }
        fn hi<X>(x: X) -> int where X: T<! O = fallible> { 1 }
        fn any<X>(x: X) -> int where X: T { 1 }
    "# };
    let [_, other] = group_signatures_in_both_orders(
        header,
        [
            "fn test<A>(x: A, n: int) -> int where A: T<! O = ()> { if n == 0 { m(x, || 1); hi(x); 1 } else { m(x, || 1); hi(x); other(x, n - 1) } }",
            "fn other<A>(x: A, n: int) -> int where A: T<! O = ()>, .. { if n == 0 { any(x); lo(x); 1 } else { any(x); lo(x); test(x, n - 1) } }",
        ],
    );
    assert_eq!(other.matches("A: T").count(), 2, "{other}");
}

/// In a recursive group, a partial clause's requirements imply what they imply for the other
/// functions too: here the pure `T` that `PB` implies bounds the effect of `any` in `other`,
/// which calls `test`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_group_function_gets_what_a_partial_clause_implies() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait PB<Self> where Self: T<! O = ()> { fn pb(x: Self) -> int; }
        fn any<X>(x: X) -> int where X: T { 1 }
    "# };
    let [_, other] = group_signatures_in_both_orders(
        header,
        [
            "fn test<A>(x: A, n: int) -> int where A: T<! O = fallible>, A: PB, .. { if n == 0 { 1 } else { other(x, n - 1) } }",
            "fn other<A>(x: A, n: int) -> int where .. { if n == 0 { any(x) } else { test(x, n - 1) } }",
        ],
    );
    assert!(
        other.replace("< !", "<!").contains("A: T <! O = ()>"),
        "{other}"
    );
}

/// The effect received by `give` includes what either callback performs. It
/// must stay generic even when the group already knows that `m` is pure.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_group_combines_callback_bounds_before_generalizing() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Rq<Self |-> ! I> { fn give(x: Self, f: () -> int ! I) -> int; }
        fn leaf<A>(x: A) -> int where A: T<! O = ()> { 1 }
    "# };
    for (base, extra, performed, received) in [
        ("leaf(x)", "", "()", "e₀"),
        (
            "leaf(x)",
            "give(x, || idiv(1, n)) + ",
            "()",
            "(fallible, e₀)",
        ),
        ("give(x, || idiv(1, n))", "", "e₀", "(fallible, e₀)"),
    ] {
        let other = format!(
            "fn other<B>(x: B, n: int) -> int {{ if n == 0 {{ {base} }} else {{ {extra}test(x, n - 1) }} }}"
        );
        for sig in group_signatures_in_both_orders(
            header,
            [
                "fn test<A>(x: A, n: int) -> int { if n == 0 { give(x, || m(x)) } else { other(x, n - 1) } }",
                &other,
            ],
        ) {
            assert!(
                sig.contains("-> int where") && sig.contains(&format!("! O = {performed}>")),
                "{sig}"
            );
            assert!(sig.contains(&format!("! I = {received}>")), "{sig}");
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_group_uses_the_tighter_bound_even_with_a_self_call() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait Parent<Self |-> ! E> where Self: T<! O = E> { fn pm(x: Self) -> int ! E; }
        trait Pure<Self> where Self: T<! O = ()> { fn rd(x: Self) -> int; }
        fn via<X>(x: X) -> int where X: Parent { 1 }
    "# };
    let test = "fn test<A>(x: A, n: int) -> int where A: Pure, .. { via(x); if n == 0 { 1 } else { other(x, n - 1) } }";
    let other = "fn other<B>(x: B, n: int) -> int where B: T<! O = fallible>, .. { pm(x); via(x); if n == 0 { 1 } else { test(x, n - 1) + other(x, n - 1) } }";
    // The two bounds on T can be printed in either order.
    for (first, second) in [(test, other), (other, test)] {
        let src = format!("{header}{first}\n{second}\n0");
        let mut session = TestSession::new();
        for name in ["test", "other"] {
            let sig = signature(&mut session, &src, name);
            assert!(
                sig.contains("-> int where") && sig.contains("! E = ()>"),
                "{sig}"
            );
        }
    }
}

/// Once effects are final, the requirements hold their rows as published: they are not read
/// through inference again, which would add to an effect the atoms of the function's own effect.
/// Here a group and a recursive function fail besides performing `m`, and the effect of `T`
/// stays the generic that their own effect has besides `fallible`, in both orders.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_recursive_function_keeps_the_effect_of_its_requirement() {
    let header = "trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }\n";
    let [f, g] = group_signatures_in_both_orders(
        header,
        [
            "fn test<A>(x: A, n: int) -> int { if n == 0 { m(x) } else { other(x, n - 1) } }",
            "fn other<A>(x: A, n: int) -> int { if n == 0 { panic(\"oops\") } else { test(x, n - 1) } }",
        ],
    );
    for signature in [f, g] {
        assert!(
            signature
                .replace("< !", "<!")
                .ends_with("! (fallible, e₀) where A: T <! O = e₀>"),
            "{signature}"
        );
    }
    let src = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        fn h<A>(x: A, n: int) -> int {
            if n == 0 {
                m(x)
            } else if n == 1 {
                panic("oops")
            } else {
                h(x, n - 1)
            }
        }
        0
    "# };
    let h = signature(&mut TestSession::new(), src, "h");
    assert!(
        h.replace("< !", "<!")
            .ends_with("! (fallible, e₀) where A: T <! O = e₀>"),
        "{h}"
    );
}

/// A function that fails besides iterating does not make the effect of its iterator fallible:
/// a caller that needs a pure iterator can call it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_function_that_iterates_keeps_its_iterator_effect() {
    let src = indoc! { r#"
        fn first_pure<S>(s: S) -> int where S: Seq<Item = int, Iter = _ ! IterEffect = ()> { 1 }
        fn g(seq) { first_pure(seq) + maximum(seq) }
        g([3, 1, 2])
    "# };
    assert_val_eq!(TestSession::new().run(src), int(4));
}

/// A use bounds an inferred effect as a requirement does, through what inference knows of it:
/// here `PF` lets `m` fail, and `pure` needs it not to, so the contract asks for a pure `T`. A
/// complete clause that does not promise it refuses the body instead.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_use_narrows_an_inferred_effect_that_a_parent_bounds() {
    let header = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        trait PF<Self> where Self: T<! O = fallible> { fn pf(x: Self) -> int; }
        fn pure(f: () -> int ! ()) -> int { f() }
        struct P;
        impl T for P { fn m(x: P) -> int { 2 } }
        impl PF for P { fn pf(x: P) -> int { 3 } }
    "# };
    for clause in ["", "where A: PF, .. "] {
        let src = format!("{header}fn f<A>(x: A) -> int {clause}{{ pf(x) + pure(|| m(x)) }}\nf(P)");
        assert_val_eq!(TestSession::new().run(&src), int(5));
        let f = signature(&mut TestSession::new(), &src, "f").replace("< !", "<!");
        assert!(f.contains("A: T <! O = ()>"), "{f}");
    }
    let src = format!("{header}fn f<A>(x: A) -> int where A: PF {{ pf(x) + pure(|| m(x)) }}\nf(P)");
    let error = TestSession::new().fail_compilation(&src).into_inner();
    assert!(
        matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
        "{error:?}"
    );
}

/// The same for a received effect: here `PR` gives `r` pure callbacks, and the body passes a
/// fallible one, so the contract asks for an `R` that receives fallible ones.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_use_widens_an_inferred_received_effect_that_a_parent_bounds() {
    let header = indoc! { r#"
        trait R<Self |-> ! O> { fn r(x: Self, f: () -> int ! O) -> int; }
        trait PR<Self> where Self: R<! O = ()> { fn pr(x: Self) -> int; }
        fn boom() -> int { let a = [1]; a[3] }
    "# };
    let src = format!("{header}fn f<A>(x: A) -> int {{ pr(x) + r(x, || boom()) }}\n0");
    let f = signature(&mut TestSession::new(), &src, "f").replace("< !", "<!");
    assert!(f.contains("A: R <! O = fallible>"), "{f}");
    // Also when a parent names the effect, and the call is read after the clause: the clause's
    // effect waits for the application of the call, which could still be the same.
    let header = format!(
        "{header}trait Parent<Self |-> ! E> where Self: R<! O = E> {{ fn pm(x: Self) -> int; }}\n"
    );
    let src =
        format!("{header}fn f<A>(x: A) -> int where A: PR, A: Parent, .. {{ r(x, || boom()) }}\n0");
    let f = signature(&mut TestSession::new(), &src, "f").replace("< !", "<!");
    assert!(f.contains("A: Parent <! E = fallible>"), "{f}");
    let src = format!("{header}fn f<A>(x: A) -> int where A: PR {{ pr(x) + r(x, || boom()) }}\n0");
    let error = TestSession::new().fail_compilation(&src).into_inner();
    assert!(
        matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
        "{error:?}"
    );
}

/// An implementation whose head fixes an output effect that its parents state with a variable,
/// as `M` here, and bound elsewhere, as by `fallible`: the effect is that row, which fits the
/// bound. A complete clause that bounds it so does not let the code narrow it, see
/// [`a_use_narrows_an_inferred_effect_that_a_parent_bounds`].
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_that_an_implementation_fixes_fits_the_bounds_of_its_parents() {
    let src = indoc! { r#"
        struct W<A, B>(A, B)
        struct P;
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        impl Perf for W<P, int> { fn perf(x: W<P, int>) -> int { 1 } }
        trait PG<Self |-> ! M> where W<Self, int>: Perf<! O = M>, W<Self, int>: Perf<! O = fallible> {
            fn pg(x: Self) -> int ! M;
        }
        impl PG for <Self = P |-> ! M = ()> { fn pg(x: P) -> int { 1 } }
        pg(P)
    "# };
    assert_val_eq!(TestSession::new().run(src), int(1));
}

/// What inference learns once a function's effects are published still reaches what it
/// publishes: here the requirement asked through `hi` and the one that `m` performs are made
/// one late, through the callback in `Pair`, and `test` stays fallible.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_late_equality_keeps_the_published_effect() {
    let header = indoc! { r#"
        struct Pair<A, F>(A, F)
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        fn hi<X>(x: X) -> int where X: T<! O = fallible> { 1 }
        impl<! E> T for <Self = Pair<int, (() -> int ! E)> |-> ! O = fallible> {
            fn m(x: Pair<int, (() -> int ! E)>) -> int { idiv(1, x.0) }
        }
        fn test<A, ! E>(x: A, g: () -> int ! E) -> int {
            hi(Pair(x, g)) + m(Pair(x, || g()))
        }
        fn pure(f: () -> int ! ()) -> int { f() }
    "# };
    let test = signature(&mut TestSession::new(), &format!("{header}0"), "test");
    assert!(test.contains("-> int ! fallible"), "{test}");
    assert_eq!(test.matches(": T <").count(), 1, "one requirement: {test}");
    let error = TestSession::new()
        .fail_compilation(&format!(
            "{header}fn c() -> int {{ pure(|| test(0, || 1)) }}\n0"
        ))
        .into_inner();
    assert!(
        matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
        "{error:?}"
    );
}

/// Waiting compares the rows that the take would combine, with what inference knows of the
/// effect: here `m` must be pure for `x` and `y`, whether or not they have one type, so `O`
/// does not wait for `y` to be told apart from `x`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_does_not_wait_for_what_cannot_change_it() {
    let src = indoc! { r#"
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        fn pure(f: () -> int ! ()) -> int { f() }
        fn hi<X>(x: X) -> int where X: T<! O = fallible> { 1 }
        fn test(x, y) { hi(x); pure(|| m(x) + m(y)) }
        0
    "# };
    let test = signature(&mut TestSession::new(), src, "test").replace("< !", "<!");
    assert!(
        test.contains("A: T <! O = ()>") && test.contains("B: T <! O = ()>"),
        "{test}"
    );
}

/// A published effect that inference later makes a row of an atom and another effect keeps that
/// other effect apart: here `T`'s effect becomes `(fallible, F)` through `hi`, and `h`, whose
/// effect is `F`, stays pure.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_late_alias_does_not_give_its_atoms_to_its_variable() {
    let src = indoc! { r#"
        struct Pair<A, F>(A, F)
        trait T<Self |-> ! O> { fn m(x: Self) -> int ! O; }
        fn hi<X, ! F>(x: X, f: () -> int ! F) -> int where X: T<! O = (fallible, F)> { 1 }
        impl<! E> T for <Self = Pair<int, (() -> int ! E)> |-> ! O = fallible> {
            fn m(x: Pair<int, (() -> int ! E)>) -> int { idiv(1, x.0) }
        }
        fn pure(f: () -> int ! ()) -> int { f() }
        fn test<A, ! E>(x: A, g: () -> int ! E, h: () -> int) {
            (hi(Pair(x, g), h) + m(Pair(x, || g())), h)
        }
        pure(test(1, || 1, || 2).1)
    "# };
    assert_val_eq!(TestSession::new().run(src), int(2));
}

/// An effect that an implementation's context reduction relates to a generic published before
/// keeps that relation: `test` performs `read` and the effect of `run`, so a caller that allows
/// only `read` cannot pass it a fallible `run`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_reduced_requirement_keeps_the_effect_published_before() {
    use PrimitiveEffect::*;
    let src = indoc! { r#"
        pub trait Run<Self |-> ! E> {
            fn run(x: Self) -> int ! E;
        }
        struct W<T>(T)
        trait Hid<Self |-> ! E> {
            fn hid(x: Self) -> int ! E;
        }
        impl<T, ! E> Hid for <Self = W<T> |-> ! E = (read, E)>
            where T: Run<! E = E>, .. {
            fn hid(x: W<T>) -> int { run(x.0) }
        }
        pub fn test<T>(x: T) -> int { hid(W(x)) }
        struct P(int)
        impl Run for <Self = P |-> ! E = fallible> {
            fn run(x: P) -> int { idiv(1, x.0) }
        }
        fn only_read(g: () -> int ! read) -> int { g() }
        fn caller() -> int { only_read(|| test(P(0))) }
    "# };
    TestSession::new()
        .fail_compilation(src)
        .expect_invalid_effect_inclusion(effect(Fallible), effect(Read));
}

/// A requirement that an implementation's prerequisite derives from another states its own
/// effects: here `T: Run` keeps the effect `F` of `Z`'s clause, not the one that `run(W(x.0))`
/// states for `W<T>`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_states_its_own_effects() {
    let src = indoc! { r#"
        pub trait Run<Self |-> ! E> {
            fn run(x: Self) -> int ! E;
        }
        struct W<T>(T)
        impl<T, ! E> Run for <Self = W<T> |-> ! E = E>
        where T: Run<! E = E>, .. {
            fn run(x: W<T>) -> int { run(x.0) }
        }
        pub struct Z<T>(T)
        impl<T, ! F> Run for <Self = Z<T> |-> ! E = (fallible, F)>
        where T: Run<! E = F>, .. {
            fn run(x: Z<T>) -> int { idiv(1, run(W(x.0))) }
        }
        struct P;
        impl Run for P {
            fn run(x: P) -> int { 1 }
        }
        run(Z(P))
    "# };
    assert_val_eq!(TestSession::new().run(src), int(1));
}

/// Runs a recursive `test` whose complete clause is `T: Run`, with the effect of a callback
/// that reduction makes the effect of `T: Run`, on a fallible `Run`: the division fails as a
/// source failure that `test` declares. `body` defines `test` and the functions it calls.
fn assert_merged_effect_is_fallible(body: &str, call: &str) {
    let src = format!(
        "{}\n{body}\n{}\n{call}",
        indoc! { r#"
            trait Run<Self |-> ! E> {
                fn run(x: Self) -> int ! E;
            }
            struct W<T, G>(T, G)
            trait Hid<Self> {
                fn hid(x: Self) -> int;
            }
            impl<T, ! E> Hid for W<T, (() -> int ! E)>
            where T: Run<! E = E>, .. {
                fn hid(x: W<T, (() -> int ! E)>) -> int { 1 }
            }
        "# },
        indoc! { r#"
            struct P(int)
            impl Run for <Self = P |-> ! E = fallible> {
                fn run(x: P) -> int { idiv(1, x.0) }
            }
        "# },
    );
    let error = TestSession::new()
        .try_run(&src)
        .expect_err("the division fails");
    assert_eq!(
        error.source_failure().map(|failure| failure.kind()),
        Some(SourceFailureKind::DivisionByZero),
        "{error:?}"
    );
}

/// When the reduction of a recursive group's published requirements makes two of its effects
/// one, a recursive reference takes what it gives either.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_reference_takes_the_effects_that_reduction_makes_one() {
    assert_merged_effect_is_fallible(
        indoc! { r#"
            fn test<T>(x: T, g: () -> int, n: int) -> int where T: Run {
                if n > 0 {
                    test(x, || 1, n - 1)
                } else {
                    hid(W(x, g)) + run(x)
                }
            }
        "# },
        "test(P(0), || 1, 1)",
    );
    // Through another function of the group.
    assert_merged_effect_is_fallible(
        indoc! { r#"
            fn test<T>(x: T, g: () -> int, n: int) -> int where T: Run {
                if n > 0 {
                    other(x, || 1, n - 1)
                } else {
                    hid(W(x, g)) + run(x)
                }
            }
            fn other<T>(x: T, g: () -> int, n: int) -> int where T: Run {
                test(x, g, n)
            }
        "# },
        "test(P(0), || 1, 2)",
    );
    // With one of the effects written.
    assert_merged_effect_is_fallible(
        indoc! { r#"
            fn test<T, ! E>(x: T, g: () -> int ! E, n: int) -> int where T: Run {
                if n > 0 {
                    test(x, || 1, n - 1)
                } else {
                    hid(W(x, g)) + run(x)
                }
            }
        "# },
        "test(P(0), || 1, 1)",
    );
}

/// The declarations of the programs of [`a_recursive_reference_meets_the_published_contract`]:
/// `Run`'s effect is invariant, as `apply` receives it and `run` performs it, and `Hid` of
/// `W<T, G>` requires `T: Run` with the effect of the callback `G`.
const HID_OF_A_CALLBACK: &str = indoc! { r#"
    trait Run<Self |-> ! E> {
        fn apply(x: Self, g: () -> int ! E) -> int;
        fn run(x: Self) -> int ! E;
    }
    struct W<T, G>(T, G)
    trait Hid<Self> { fn hid(x: Self) -> int; }
    impl<T, ! E> Hid for W<T, (() -> int ! E)>
    where T: Run<! E = E>, .. {
        fn hid(x: W<T, (() -> int ! E)>) -> int {
            apply(x.0, x.1)
        }
    }
    struct P;
    impl Run for <Self = P |-> ! E = ()> {
        fn apply(x: P, g: () -> int ! ()) -> int { g() }
        fn run(x: P) -> int { 1 }
    }
"# };

/// A recursive reference is inferred against the contract that its callee publishes, with what
/// reducing the callee's requirements to its complete clause implies: here that its callback
/// has `Run`'s effect, which `P` declares pure.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_reference_meets_the_published_contract() {
    let through_other = indoc! { r#"
        fn test<T>(x: T, g: () -> int, n: int) -> int where T: Run {
            if n > 0 {
                other(x, g, n - 1)
            } else {
                hid(W(x, g))
            }
        }
        fn other<T>(x: T, g: () -> int, n: int) -> int where T: Run {
            test(x, g, n)
        }
    "# };
    let self_recursive = |clause: &str, callback: &str| {
        formatdoc! { r#"
            fn test<T>(x: T, g: () -> int, n: int) -> int where {clause} {{
                if n > 0 {{
                    test(x, {callback}, n - 1)
                }} else {{
                    hid(W(x, g))
                }}
            }}
        "# }
    };
    let refused = [
        format!("{HID_OF_A_CALLBACK}{through_other}other(P, || idiv(1, 0), 0)"),
        format!(
            "{HID_OF_A_CALLBACK}{}test(P, || 4, 1)",
            self_recursive("T: Run", "|| idiv(1, 0)")
        ),
        format!(
            "{HID_OF_A_CALLBACK}{}test(P, || 4, 1)",
            self_recursive("T: Run<! E = ()>", "|| idiv(1, 0)")
        ),
    ];
    for src in refused {
        TestSession::new().fail_compilation(&src);
    }
    // With pure callbacks, the same programs run.
    let accepted = [
        format!("{HID_OF_A_CALLBACK}{through_other}other(P, || 4, 0)"),
        format!(
            "{HID_OF_A_CALLBACK}{}test(P, || 4, 1)",
            self_recursive("T: Run", "|| 4")
        ),
        format!(
            "{HID_OF_A_CALLBACK}{}test(P, || 4, 1)",
            self_recursive("T: Run<! E = ()>", "|| 4")
        ),
    ];
    for src in accepted {
        assert_val_eq!(TestSession::new().run(&src), int(4));
    }
}

/// A requirement that reducing a function's requirements to its complete clause adds is of its
/// contract, and so is a type that it names: here `f` needs the field `a` of `T` to give
/// `W<T>: Hid`, and the field `b` of that field when `hid` reads `x.0.a.b`, so the functions that
/// call `f` need them too, whichever function makes `W<T>: Hid` and however the cycle goes.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_that_reduction_adds_reaches_the_group() {
    let header = |body: &str| {
        formatdoc! { r#"
            struct W<T>(T)
            trait Hid<Self> {{ fn hid(x: Self) -> int; }}
            impl<T> Hid for W<T> {{
                fn hid(x: W<T>) -> int {{ {body} }}
            }}
        "# }
    };
    let self_recursive = indoc! { r#"
        fn f<T>(x: T, n: int) -> int where nothing {
            if n == 0 {
                hid(W(x))
            } else {
                f(x, n - 1)
            }
        }
        f(VALUE, 1)
    "# };
    let mutual = indoc! { r#"
        fn f<T>(x: T, n: int) -> int where nothing {
            if n == 0 {
                hid(W(x))
            } else {
                g(x, n - 1)
            }
        }
        fn g(x, n) {
            if n == 0 {
                0
            } else {
                f(x, n - 1)
            }
        }
        g(VALUE, 1)
    "# };
    let forwarding = indoc! { r#"
        fn g(x, n) {
            if n == 0 {
                hid(W(x))
            } else {
                f(x, n - 1)
            }
        }
        fn f<T>(x: T, n: int) -> int where nothing {
            g(x, n)
        }
        g(VALUE, 1)
    "# };
    let three = indoc! { r#"
        fn f<T>(x: T, n: int) -> int where nothing {
            h(x, n)
        }
        fn h(x, n) {
            g(x, n)
        }
        fn g(x, n) {
            if n == 0 {
                hid(W(x))
            } else {
                f(x, n - 1)
            }
        }
        g(VALUE, 2)
    "# };
    let bodies = [
        ("x.0.a", "{a: 4}"),
        ("x.0.a.b", "{a: {b: 4}}"),
        ("(x.0.a)(x.0.b)", "{a: |v| v + 1, b: 3}"),
    ];
    for (body, value) in bodies {
        for group in [self_recursive, mutual, forwarding, three] {
            let src = format!("{}{}", header(body), group.replace("VALUE", value));
            assert_val_eq!(TestSession::new().run(&src), int(4), "{src}");
        }
    }
}
