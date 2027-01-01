// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! An implementation that applies to a trait application decides its outputs, whatever answers
//! it: a requirement of a body, a written requirement, or one that a written requirement
//! implies. It applies when the application is an instance of its head and its prerequisites
//! hold for every instantiation of the application.

use test_log::test;

use ferlium::{
    FxHashSet,
    compiler::error::{CompilationErrorImpl, InvalidGenericParamsKind},
    types::effects::{PrimitiveEffect, effect, no_effects},
};
use indoc::{formatdoc, indoc};
use itertools::Itertools;

use crate::harness::{
    TestSession, bool, expect_generic_fixed_by_impl, expected_array_infer, expected_tuple, int,
    signature,
};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

/// The program with its implementations moved after everything else, before its last line.
fn impls_last(src: &str) -> String {
    let lines = src.lines().collect::<Vec<_>>();
    let (last, items) = lines.split_last().expect("a program has a last line");
    let (impls, others): (Vec<&str>, Vec<&str>) =
        items.iter().partition(|line| line.starts_with("impl"));
    let mut reordered = others;
    reordered.extend(impls);
    reordered.push(last);
    reordered.join("\n")
}

/// The program in its source order and with its implementations last.
fn both_orders(src: &str) -> [String; 2] {
    [src.to_string(), impls_last(src)]
}

/// The source of `consumer` and `provider` in both orders, after `header`.
fn provider_both_sides(header: &str, consumer: &str, provider: &str) -> [String; 2] {
    [
        format!("{header}\n{provider}\n{consumer}\n0"),
        format!("{header}\n{consumer}\n{provider}\n0"),
    ]
}

/// The program of `header`, then `items` in each of their orders, then `last`.
fn every_order_of_items(header: &str, items: &[&str], last: &str) -> Vec<String> {
    items
        .iter()
        .permutations(items.len())
        .map(|order| format!("{header}{}\n{last}", order.into_iter().join("\n")))
        .collect()
}

/// Every order of `items`, each after `header`, ending with `0`.
fn every_order(header: &str, items: &[&str]) -> Vec<String> {
    every_order_of_items(&format!("{header}\n"), items, "0")
}

/// The clauses that write `prerequisites` in every order.
fn every_clause(prerequisites: &[&str]) -> Vec<String> {
    prerequisites
        .iter()
        .permutations(prerequisites.len())
        .map(|order| order.into_iter().join(", "))
        .collect()
}

const SRC_POS: &str = indoc! { r#"
    trait Step<Self |-> Out> { fn step(x: Self) -> Out; }
    impl Step for int { fn step(x: int) -> int { x + 1 } }
    trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
    impl Pos for int { fn pos(x: int) -> bool { x > 0 } }
    trait Src<Self |-> Out, P, R> where Out: Step<Out = P>, Out: Pos<Out = R> { fn get(x: Self) -> Out; }
    impl Src for <Self = () |-> Out = int, P = int, R = bool> { fn get(x: ()) -> int { 5 } }
    trait Chk<Self> { fn chk(x: Self) -> int; }
    impl Chk for bool { fn chk(x: bool) -> int { 2 } }
    impl Chk for int { fn chk(x: int) -> int { 1 } }
    fn same<X>(a: X, b: X) -> X { a }
    fn want_int(a: int) -> int { a }
"# };

/// `pos(3)` is a `bool`, whether the contract's `Out` becomes `int` before or after it is
/// needed, and however many statements come between.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_on_known_types_takes_the_outputs_of_its_implementation() {
    for body in [
        "let m = same(get(x), step(3)); chk(pos(3))",
        "let m = same(get(x), step(3)); let k = want_int(get(x)); chk(pos(3))",
        "let c = chk(pos(3)); let m = same(get(x), step(3)); c",
    ] {
        let src = format!(
            "{SRC_POS}fn f<T>(x: T) -> int where T: Src<Out = _, P = _, R = _> {{ {body} }}\nf(())"
        );
        for src in both_orders(&src) {
            assert_val_eq!(TestSession::new().run(&src), int(2), "{src}");
        }
    }
}

/// The output of a requirement that the contract implies follows its inputs: once `Out` is
/// `int`, `R` is `bool`, also where the body does not use it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implied_requirement_follows_its_inputs() {
    let src = format!(
        "{}pub fn f<T>(x: T) -> int where T: Src<Out = int, P = _, R = _> {{ 1 }}\n",
        SRC_POS.replace("trait ", "pub trait ")
    );
    assert_eq!(
        signature(&mut TestSession::new(), &src, "f"),
        "fn f<T>(x: T) -> int where T: Src <Out = int, P = int, R = bool>"
    );
}

/// A written generic that an implementation fixes is an error that tells what to write.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_written_generic_that_an_implementation_fixes_is_an_error() {
    let src = format!(
        "{SRC_POS}fn f<T, U>(x: T) -> int where T: Src<Out = int, P = int, R = U> {{ 1 }}\n0"
    );
    expect_generic_fixed_by_impl(&src, "U", "bool");
    let src = indoc! { r#"
        fn one() -> int { 1 }
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        impl<A> Mk for A { fn mk(x: A) -> int { 9 } }
        trait Fs<Self |-> Out, P> where Out: Mk<Out = P> { fn getf(x: Self) -> Out; }
        struct K;
        impl Fs for <Self = K |-> Out = () -> int, P = int> { fn getf(x: K) -> () -> int { one } }
        fn f<T, B>(x: T) -> _ where T: Fs<Out = () -> int, P = B> { mk(|| 2) }
        let v: [int] = f(K); v[0]
    "# };
    for src in both_orders(src) {
        expect_generic_fixed_by_impl(&src, "B", "int");
    }
    // An identity implementation makes the output the other generic.
    let src = indoc! { r#"
        trait Idt<Self |-> Out> { fn idt(x: Self) -> Out; }
        impl<A> Idt for A { fn idt(x: A) -> A { x } }
        fn f<T, U>(x: T) -> int where T: Idt<Out = U> { 1 }
        0
    "# };
    expect_generic_fixed_by_impl(src, "U", "T");
}

/// A hole of the contract takes the output of the implementation that applies, and the
/// function's result follows it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_hole_of_the_contract_takes_the_output_of_the_implementation() {
    let header = indoc! { r#"
        trait Step<Self |-> Out> { fn step(x: Self) -> Out; }
        impl Step for int { fn step(x: int) -> int { x + 1 } }
        trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
        impl Pos for int { fn pos(x: int) -> bool { x > 0 } }
        trait Src4<Self |-> Out, P, R> where Out: Step<Out = P>, Out: Pos<Out = R> { fn get4(x: Self) -> Out; }
        impl Src4 for <Self = bool |-> Out = int, P = int, R = bool> { fn get4(x: bool) -> int { 5 } }
        fn f<T>(x: T) -> _ where T: Src4<Out = _, P = _, R = _> { pos({ let s = x; 1 }) }
    "# };
    for src in both_orders(&format!("{header}f(true)")) {
        assert_val_eq!(TestSession::new().run(&src), bool(true));
    }
    for src in both_orders(&format!("{header}f(true) + 1")) {
        TestSession::new().fail_compilation(&src);
    }
}

/// A requirement that may become one of the contract, but that an implementation applies to,
/// is answered by that implementation.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_answers_a_requirement_that_may_become_the_contracts() {
    let effects = indoc! { r#"
        trait Chk<Self> { fn chk(x: Self) -> int; }
        impl<! E> Chk for [() -> int ! E] { fn chk(x: [() -> int ! E]) -> int { 7 } }
        trait Src<Self |-> Out> where Out: Chk { fn get(x: Self) -> Out; }
        fn f<T>(x: T, g0: [() -> int]) where T: Src<Out = _> { let s = get(x); let k1 = chk(g0); x }
        0
    "# };
    let any = indoc! { r#"
        trait Any2<Self> { fn any2(x: Self) -> int; }
        impl<A> Any2 for A { fn any2(x: A) -> int { 9 } }
        trait Fs<Self |-> Out> where Out: Any2 { fn getf(x: Self) -> Out; }
        fn f<T>(x: T) -> int where T: Fs<Out = () -> int> { any2(|| 2) }
        0
    "# };
    for src in [effects, any] {
        for src in both_orders(src) {
            assert_val_eq!(TestSession::new().run(&src), int(0));
        }
    }
}

const SRC_IDT: &str = indoc! { r#"
    trait Idt<Self |-> Out> { fn idt(x: Self) -> Out; }
    impl<A> Idt for A { fn idt(x: A) -> A { x } }
    trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
    impl<A> Pos for A { fn pos(x: A) -> bool { true } }
    trait Src<Self |-> Out, P, R> where Out: Idt<Out = P>, Out: Pos<Out = R> { fn get(x: Self) -> Out; }
    impl Src for <Self = int |-> Out = int, P = int, R = bool> { fn get(x: int) -> int { x } }
    trait Chk<Self> { fn chk(x: Self) -> int; }
    impl Chk for bool { fn chk(x: bool) -> int { 2 } }
    fn same<X>(a: X, b: X) -> X { a }
"# };

/// An implementation for every type applies to a type variable: the order of the statements
/// does not change what `pos(x)` is.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_for_every_type_applies_to_a_variable() {
    for body in [
        "let m = same(get(x), idt(x)); chk(pos(x))",
        "let c = chk(pos(x)); let m = same(get(x), idt(x)); c",
    ] {
        let src = format!(
            "{SRC_IDT}fn f<T>(x: T) -> int where T: Src<Out = _, P = _, R = _> {{ {body} }}\nf(1)"
        );
        for src in both_orders(&src) {
            assert_val_eq!(TestSession::new().run(&src), int(2), "{src}");
        }
    }
}

/// Outputs that implementations fix are checked against each other: `Out` cannot be both
/// `int` and `[bool]`, and a program whose types all hold is accepted.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn outputs_that_implementations_fix_must_agree() {
    let src = indoc! { r#"
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        impl<A> Mk for A { fn mk(x: A) -> [A] { [x] } }
        trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
        impl<A> Pos for A { fn pos(x: A) -> bool { true } }
        trait Step<Self |-> Out> { fn step(x: Self) -> Out; }
        impl Step for int { fn step(x: int) -> int { x + 1 } }
        trait Src<Self |-> Out, P, R> where Out: Mk<Out = P>, Out: Pos<Out = R>, Out: Step<Out = Out> { fn get(x: Self) -> Out; }
        fn same<X>(a: X, b: X) -> X { a }
        fn f<T>(x: T) -> _ where T: Src<Out = _, P = _, R = _> { let a = same(get(x), step(3)); let b = same(get(x), mk(true)); 0 }
        0
    "# };
    for src in both_orders(src) {
        TestSession::new().fail_compilation(&src);
    }
    let more = indoc! { r#"
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        impl<A> Mk for A { fn mk(x: A) -> [A] { [x] } }
        trait Step<Self |-> Out> { fn step(x: Self) -> Out; }
        impl Step for int { fn step(x: int) -> int { x + 1 } }
        trait Src2<Self |-> Out, Q> where Out: Mk<Out = Q>, Out: Chk { fn get2(x: Self) -> Out; }
        impl Src2 for <Self = int |-> Out = bool, Q = [bool]> { fn get2(x: int) -> bool { true } }
        impl Src2 for <Self = bool |-> Out = bool, Q = [bool]> { fn get2(x: bool) -> bool { x } }
        impl Src for <Self = bool |-> Out = bool, P = bool, R = bool> { fn get(x: bool) -> bool { x } }
    "# };
    for (generics, z, ret) in [
        ("Out = _, P = _, R = _", "z", "_"),
        ("Out = bool, P = bool, R = bool", "z: bool", "[bool]"),
    ] {
        let src = format!(
            "{SRC_IDT}{more}fn f<T>(x: T, {z}) -> {ret} where T: Src<{generics}> {{ let v0 = same(pos(get(x)), z); let v1 = same(get(x), pos(3)); mk(get(x)) }}\nf(true, false)"
        );
        for src in both_orders(&src) {
            assert_val_eq!(
                TestSession::new().run(&src),
                expected_array_infer([bool(true)]),
                "{src}"
            );
        }
    }
}

/// Two implementations may share a head when their prerequisites are disjoint: neither
/// applies to a generic application of the head, so its output stays generic.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_matching_head_is_not_enough_to_apply() {
    let src = indoc! { r#"
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        impl Small for [int] { fn s(x) { len(x) } }
        impl Big for [float] { fn b(x) { len(x) } }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A> Pick for [A] where [A]: Small { fn pick(x) { s(x) + 7 } }
        impl<A> Pick for [A] where [A]: Big { fn pick(x) { true } }
        fn via<A, R>(x: [A]) -> R where [A]: Pick<Out = R> { pick(x) }
        (via([1]), via([1.5]))
    "# };
    for src in both_orders(src) {
        assert_val_eq!(
            TestSession::new().run(&src),
            expected_tuple([int(8), bool(true)])
        );
    }
}

/// An implementation applies once its prerequisites hold, which a hole of the contract may
/// only later tell: `Pick(T)` is looked at again when `Tag(T)`'s output is known.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_applies_once_its_prerequisites_hold() {
    for body in [
        "let p = pick(x); let t: bool = tag(x); p + 1",
        "let t: bool = tag(x); let p = pick(x); p + 1",
    ] {
        let src = format!(
            "trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A> Pick for A where A: Tag<Out = bool> {{ fn pick(x: A) -> int {{ 5 }} }}
impl Tag for int {{ fn tag(x: int) -> bool {{ x > 0 }} }}
fn f<T>(x: T) -> int where T: Tag<Out = _> {{ {body} }}
f(1)"
        );
        for src in both_orders(&src) {
            assert_val_eq!(TestSession::new().run(&src), int(6), "{src}");
        }
    }
}

/// The prerequisite of an implementation may come from a caller in another module.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_may_come_from_a_caller_in_another_module() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "c",
            indoc! { r#"
                pub trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
                pub trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
                impl<A> Pick for A where A: Tag<Out = bool> { fn pick(x: A) -> int { 5 } }
            "# },
        )
        .unwrap();
    session
        .try_compile_module(
            "a",
            indoc! { r#"
                use c::{Tag, Pick};
                pub fn f<T>(x: T) -> int where T: Tag<Out = bool> { pick(x) + 1 }
            "# },
        )
        .unwrap();
    session
        .try_compile_module(
            "b",
            indoc! { r#"
                use c::Tag;
                pub struct M;
                impl Tag for <Self = M |-> Out = bool> { fn tag(x: M) -> bool { true } }
            "# },
        )
        .unwrap();
    assert_val_eq!(session.run("a::f(b::M)"), int(6));
}

/// The output effects of an implementation that applies relate to those of the contract by
/// their polarity: a performed effect may be smaller than the contract's, a received one
/// larger, and one in both positions is equal.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn output_effects_of_an_implementation_that_applies_relate_by_polarity() {
    let program = |method: &str, impl_effect: &str, requested: &str| {
        let fallible = impl_effect == "fallible";
        let callback = if fallible { "! fallible" } else { "" };
        let run_body = if fallible {
            r#"if x > 0 { x } else { panic("expected positive x") }"#
        } else {
            "x"
        };
        let both_body = if fallible { "g()" } else { "x" };
        format!(
            "trait Run<Self |-> ! E> {{ fn run(x: Self) -> int ! E; }}
trait Apply<Self |-> ! E> {{ fn apply(x: Self, g: () -> int ! E) -> int; }}
trait Both<Self |-> ! E> {{ fn both(x: Self, g: () -> int ! E) -> int ! E; }}
impl Run for <Self = int |-> ! E = {impl_effect}> {{ fn run(x: int) -> int {{ {run_body} }} }}
impl Apply for <Self = int |-> ! E = {impl_effect}> {{ fn apply(x: int, g: () -> int {callback}) -> int {{ x }} }}
impl Both for <Self = int |-> ! E = {impl_effect}> {{ fn both(x: int, g: () -> int {callback}) -> int {{ {both_body} }} }}
trait Src<Self |-> Out> where Out: {method}<! E = {requested}> {{ fn get(x: Self) -> Out; }}
fn want_int(a: int) -> int {{ a }}
fn f<T>(x: T) -> int where T: Src<Out = _> {{ want_int(get(x)) }}
0"
        )
    };
    let (pure, fallible) = ("()", "fallible");
    for (method, impl_effect, requested, accepted) in [
        ("Run", pure, "(fallible)", true),
        ("Run", fallible, "()", false),
        ("Apply", fallible, "()", true),
        ("Apply", pure, "(fallible)", false),
        ("Both", fallible, "(fallible)", true),
        ("Both", pure, "()", true),
        ("Both", pure, "(fallible)", false),
    ] {
        let src = program(method, impl_effect, requested);
        if accepted {
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        } else {
            match TestSession::new().fail_compilation(&src).into_inner() {
                CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
                other => panic!("expected TraitOutputEffectMismatch, got {other:?}\n{src}"),
            }
        }
    }
}

/// A generic that only the outputs and requirements of an implementation's header write is
/// determined by its inputs: an implementation that applies to a requirement fixes it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_fixes_a_generic_that_the_inputs_of_another_determine() {
    let src = indoc! { r#"
        trait Conv<A, B |-> Out> { fn conv(a: A, b: B) -> Out; }
        trait Use<Self |-> Out> { fn use_(x: Self) -> Out; }
        struct X;
        pub struct P<T>(T)
        impl<T> Conv for <A = X, B = T |-> Out = int> { fn conv(a: X, b: T) -> int { 1 } }
        impl<T, O> Use for <Self = P<T> |-> Out = O> where Conv<A = X, B = T |-> Out = O>, .. { fn use_(x: P<T>) -> O { conv(X, x.0) } }
        use_(P(0))
    "# };
    for src in both_orders(src) {
        assert_val_eq!(TestSession::new().run(&src), int(1));
    }
}

/// A function whose contract an implementation still pending would complete waits for it. An
/// implementation that calls the function, directly or through another implementation, can
/// only be inferred after it, so the function is inferred without it, and the output that it
/// would decide stays a generic.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_contract_waits_for_a_pending_implementation_unless_it_calls_the_function() {
    let src = |imp: &str| {
        format!(
            "pub trait Pos<Self |-> Out> {{ fn pos(x: Self) -> Out; }}
pub trait Src<Self |-> Out, R> where Out: Pos<Out = R> {{ fn get(x: Self) -> Out; }}
impl Src for <Self = () |-> Out = int, R = bool> {{ fn get(x: ()) -> int {{ 5 }} }}
pub fn g<T>(x: T) -> int where T: Src<Out = int, R = _> {{ 1 }}
{imp}
"
        )
    };
    assert_eq!(
        signature(
            &mut TestSession::new(),
            &src("impl Pos for int { fn pos(x: int) -> bool { x > 0 } }"),
            "g"
        ),
        "fn g<T>(x: T) -> int where T: Src <Out = int, R = bool>"
    );
    for imp in [
        "impl Pos for int { fn pos(x: int) -> bool { g(()) > 0 } }",
        "impl<A> Pos for <Self = A |-> Out = bool> { fn pos(x: A) -> bool { g(()) > 0 } }",
        "pub trait Use<Self |-> O> { fn use1(x: Self) -> O; }
impl Use for int { fn use1(x: int) -> int { g(()) } }
impl<A> Pos for <Self = A |-> Out = bool> { fn pos(x: A) -> bool { use1(3) > 0 } }",
    ] {
        let src = src(imp);
        assert_eq!(
            signature(&mut TestSession::new(), &src, "g"),
            "fn g<T, B>(x: T) -> int where T: Src <Out = int, R = B>",
            "{src}"
        );
        assert_val_eq!(
            TestSession::new().run(&format!("{src}pos(3)")),
            bool(true),
            "{src}"
        );
    }
}

/// A default method serves every implementation of its trait: its trait and the parents that
/// the trait requires are its contract, which no other implementation answers, even one for
/// every type.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_default_method_is_not_answered_by_an_implementation_for_every_type() {
    let get = indoc! { r#"
        trait Get<Self |-> Item> {
            fn get(x: Self) -> Item;
            fn again(x: Self) -> Item { get(x) }
        }
    "# };
    for (imp, expected) in [
        (
            "impl<A> Get for <Self = A |-> Item = int> { fn get(x: A) -> int { 1 } }",
            1,
        ),
        (
            "impl<A> Get for <Self = A |-> Item = int> { fn get(x: A) -> int { 1 } fn again(x: A) -> int { 2 } }",
            2,
        ),
    ] {
        let src = format!("{get}{imp}\nagain(42)");
        assert_val_eq!(TestSession::new().run(&src), int(expected), "{src}");
    }
    let src = indoc! { r#"
        trait Ser<Self> { fn ser(x: Self) -> int; }
        trait Show2<Self |-> Out> {
            fn show2(x: Self) -> Out;
            fn again(x: Self) -> Out { show2(x) }
        }
        impl<A> Show2 for A where A: Ser { fn show2(x: A) -> int { ser(x) } }
        impl Ser for int { fn ser(x: int) -> int { x + 1 } }
        again(41)
    "# };
    assert_val_eq!(TestSession::new().run(src), int(42));
    let src = indoc! { r#"
        trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
        impl<A> Pos for <Self = A |-> Out = bool> { fn pos(x: A) -> bool { true } }
        trait Src<Self |-> Out, R> where Out: Pos<Out = R> {
            fn get(x: Self) -> Out;
            fn again(x: Self) -> Out { get(x) }
        }
        impl Src for <Self = int |-> Out = int, R = bool> { fn get(x: int) -> int { x } }
        again(3)
    "# };
    assert_val_eq!(TestSession::new().run(src), int(3));
}

/// A prerequisite holds through the contract whether a requirement writes it or implies it,
/// under a complete clause or a partial one.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_holds_through_a_written_or_an_implied_requirement() {
    for (clause, rest) in [
        ("A: Small", ""),
        ("A: Hold", ""),
        ("A: Small", ", .."),
        ("A: Hold", ", .."),
    ] {
        let src = format!(
            "trait Small<Self> {{ fn s(x: Self) -> int; }}
trait Hold<Self> where Self: Small {{ fn h(x: Self) -> int; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A> Pick for A where A: Small {{ fn pick(x: A) -> int {{ 5 }} }}
fn k<A, R>(x: A) -> R where {clause}, A: Pick<Out = R>{rest} {{ pick(x) }}
0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// Where the contract cannot hold, two implementations with disjoint prerequisites may both
/// apply: neither decides, whatever their order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn two_implementations_that_apply_decide_nothing() {
    let src = |first: &str, second: &str| {
        format!(
            "trait Small<Self> {{ fn s(x: Self) -> int; }}
trait Big<Self> {{ fn b(x: Self) -> int; }}
impl Small for [int] {{ fn s(x) {{ len(x) }} }}
impl Big for [float] {{ fn b(x) {{ len(x) }} }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
{first}
{second}
trait Src<Self |-> Out> where Out: Small, Out: Big {{ fn get(x: Self) -> Out; }}
fn g<T, A>(x: T, y: [A]) -> int where T: Src<Out = [A]>, [A]: Pick<Out = _> {{ pick(y) + 1 }}
0"
        )
    };
    let small = "impl<A> Pick for [A] where [A]: Small { fn pick(x) { s(x) + 7 } }";
    let big = "impl<A> Pick for [A] where [A]: Big { fn pick(x) { true } }";
    for src in [src(small, big), src(big, small)] {
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A prerequisite whose input another gives may have two implementations that apply once that
/// input is known: it then decides nothing, in any order of the prerequisites.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn two_implementations_that_apply_once_an_input_is_given_decide_nothing() {
    let src = |prerequisites: &str, contract: &str| {
        format!(
            "trait Small<Self> {{ fn s(x: Self) -> int; }}
trait Big<Self> {{ fn b(x: Self) -> int; }}
impl Small for [int] {{ fn s(x) {{ len(x) }} }}
impl Big for [float] {{ fn b(x) {{ len(x) }} }}
trait Tr<A, B |-> Out> {{ fn tr(a: A, b: B) -> Out; }}
impl<S, T> Tr for <A = [S], B = T |-> Out = T> where [S]: Small {{ fn tr(a: [S], b: T) -> T {{ b }} }}
impl<S> Tr for <A = [S], B = int |-> Out = int> where [S]: Big {{ fn tr(a: [S], b: int) -> int {{ b }} }}
trait One<Self |-> Out> {{ fn one(x: Self) -> Out; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A, B> Pick for <Self = [A] |-> Out = int> where {prerequisites} {{ fn pick(x: [A]) -> int {{ 1 }} }}
fn test<A, R>(x: [A]) -> int where {contract}, [A]: One<Out = int>, [A]: Pick<Out = R> {{ 1 }}
0"
        )
    };
    let tr = "Tr<A = [A], B = B |-> Out = int>";
    let one = "[A]: One<Out = B>";
    for prerequisites in [format!("{tr}, {one}"), format!("{one}, {tr}")] {
        let both = src(&prerequisites, "[A]: Small, [A]: Big");
        assert_val_eq!(TestSession::new().run(&both), int(0), "{both}");
        expect_generic_fixed_by_impl(&src(&prerequisites, "[A]: Small"), "R", "int");
    }
}

/// A generic of an implementation's header that its inputs determine is what an
/// implementation that applies to a written requirement gives it, where that requirement has it
/// in an output: whether the body made it so before or not, and through a hole that the body
/// fills. The body alone may not fix it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_determined_generic_is_what_an_implementation_gives_a_written_requirement() {
    let header = indoc! { r#"
        trait Pos<Self |-> Out> { fn pos(x: Self) -> Out; }
        impl Pos for int { fn pos(x: int) -> bool { x > 0 } }
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        impl<S> Mk for <Self = [S] |-> Out = int> { fn mk(x: [S]) -> int { 1 } }
        trait Has<Self |-> M> where Self: Mk<Out = M> { fn has(x: Self) -> int; }
        trait Conv<A, B |-> Out> { fn conv(a: A, b: B) -> Out; }
        struct X;
        pub struct P<T>(T)
        impl<T, U> Conv for <A = X, B = T |-> Out = U> where T: Mk<Out = U> { fn conv(a: X, b: T) -> U { mk(b) } }
        impl<T, U> Conv for <A = [X], B = T |-> Out = [U]> where T: Mk<Out = U> { fn conv(a: [X], b: T) -> [U] { [mk(b)] } }
        trait Use<Self |-> Out> { fn use_(x: Self) -> Out; }
        fn want_int(a: int) -> int { a }
    "# };
    let program = |clause: &str, body: &str| {
        format!(
            "{header}impl<T, O> Use for <Self = P<T> |-> Out = O> {clause} {{ fn use_(x: P<T>) -> O {{ {body} }} }}\n0"
        )
    };
    for (clause, body) in [
        // The implementation of the written requirement gives it.
        ("where [T]: Mk<Out = O>", "mk([x.0])"),
        ("where [T]: Mk<Out = O>", "1"),
        ("where [T]: Mk<Out = O>", "want_int(mk([x.0]))"),
        // It gives it a hole of another requirement, which the body fills.
        (
            "where T: Has<M = _>, Conv<A = X, B = T |-> Out = O>",
            "pos(3)",
        ),
        (
            "where T: Has<M = _>, Conv<A = X, B = T |-> Out = O>",
            "true",
        ),
        (
            "where T: Has<M = _>, Conv<A = [X], B = T |-> Out = O>",
            "[pos(3)]",
        ),
        (
            "where T: Has<M = _>, Conv<A = [X], B = T |-> Out = O>",
            "[true]",
        ),
    ] {
        let src = program(clause, body);
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    for (clause, body) in [
        ("", "true"),
        ("", "pos(3)"),
        ("", "mk([x.0])"),
        ("where [T]: Mk<Out = _>", "mk([x.0])"),
    ] {
        let src = program(clause, body);
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::InvalidGenericParams {
                kind: InvalidGenericParamsKind::RestrictedTypeParameter { name },
                ..
            } => assert_eq!(name, "O"),
            other => panic!("expected a restricted `O`, got {other:?}\n{src}"),
        }
    }
}

/// An output effect is a bound: where a written effect generic takes part in it, the
/// implementation that applies may fit it for some choices of the callers only, and they are
/// checked where they choose.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_bound_on_written_effect_generics_is_the_callers_condition() {
    let src = indoc! { r#"
        struct Pair<A, B>(A, B)
        trait Tr<Self |-> ! Out> { fn tr(x: Self) -> int ! Out; }
        impl<T, ! E> Tr for <Self = Pair<T, (() -> int ! E)> |-> ! Out = E> {
            fn tr(x) { (x.1)() + 1 }
        }
        fn step<T, ! E, O>(x: T, g: () -> int ! E) -> (() -> int ! O)
        where Pair<T, (() -> int ! E)>: Tr<! Out = O> { || tr(Pair(x, g)) }
        fn pure_only(f: () -> int ! ()) -> int { f() }
        (pure_only(step(1, || 2)), step(1, || idiv(4, 2))())
    "# };
    assert_val_eq!(
        TestSession::new().run(src),
        expected_tuple([int(3), int(3)])
    );
}

/// A requirement that may become one of the contract waits to know which it is; once solving
/// has nothing left to do, it never will, and is answered as any other requirement: by the
/// implementation that applies, or as one that none does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_that_never_becomes_the_contracts_is_answered_in_the_end() {
    let header = indoc! { r#"
        trait Chk<Self> { fn chk(x: Self) -> int; }
        impl Chk for int { fn chk(x: int) -> int { 1 } }
        trait Step<Self |-> Out> { fn step(x: Self) -> Out; }
        impl Step for int { fn step(x: int) -> int { x + 1 } }
        trait Src<Self |-> Out, P> where Out: Chk, Out: Step<Out = P> { fn get(x: Self) -> Out; }
        impl Src for <Self = () |-> Out = int, P = int> { fn get(x: ()) -> int { 5 } }
    "# };
    for clause in ["Out = _, P = int", "Out = _, P = _"] {
        let src =
            format!("{header}fn f<T>(x: T) -> int where T: Src<{clause}> {{ chk(3) + 1 }}\nf(())");
        assert_val_eq!(TestSession::new().run(&src), int(2), "{src}");
        let src =
            format!("{header}fn f<T>(x: T) -> int where T: Src<{clause}> {{ chk(\"s\") }}\n0");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplNotFound { .. } => {}
            other => panic!("expected TraitImplNotFound, got {other:?}\n{src}"),
        }
    }
}

/// Which implementation applies to an application met deep in a search does not depend on
/// what was tried before it: no prerequisite is proven where something that existed before
/// is narrowed, so the order of the implementations does not matter.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_applications_do_not_depend_on_the_order_of_implementations() {
    let src = |first: &str, second: &str| {
        format!(
            "trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
impl Tag for <Self = [int] |-> Out = int> {{ fn tag(x: [int]) -> int {{ 1 }} }}
impl Tag for <Self = [bool] |-> Out = bool> {{ fn tag(x: [bool]) -> bool {{ true }} }}
trait S1<Self> {{ fn s1(x: Self) -> int; }}
trait S2<Self> {{ fn s2(x: Self) -> int; }}
impl S1 for int {{ fn s1(x: int) -> int {{ 1 }} }}
impl S2 for bool {{ fn s2(x: bool) -> int {{ 2 }} }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A, F> Pick for <Self = [A] |-> Out = int> where [A]: Tag<Out = F>, F: S1 {{ fn pick(x: [A]) -> int {{ 1 }} }}
impl<A, F> Pick for <Self = [A] |-> Out = bool> where [A]: Tag<Out = F>, F: S2 {{ fn pick(x: [A]) -> bool {{ true }} }}
struct W<A>(A)
trait Top<Self |-> Out> {{ fn top(x: Self) -> Out; }}
{first}
{second}
fn f<X, H>(x: X) -> _ where [X]: Tag<Out = H>, H: S1, W<X>: Top<Out = _> {{ top(W(x)) }}
"
        )
    };
    let by_bool = "impl<A, P> Top for <Self = W<A> |-> Out = P> where [A]: Tag<Out = bool>, [A]: Pick<Out = P> { fn top(x: W<A>) -> P { pick([x.0]) } }";
    let by_s1 = "impl<A, F, P> Top for <Self = W<A> |-> Out = P> where [A]: Tag<Out = F>, F: S1, [A]: Pick<Out = P> { fn top(x: W<A>) -> P { pick([x.0]) } }";
    for src in [src(by_bool, by_s1), src(by_s1, by_bool)] {
        assert_eq!(
            signature(&mut TestSession::new(), &src, "f"),
            "fn f<X, H>(x: X) -> int where X: Value, H: S1, W<X>: Top <Out = int>, [X]: Tag <Out = H>",
            "{src}"
        );
    }
}

/// An item stops waiting only for the implementations that cannot be inferred before it:
/// another item that waits for an implementation that does not need it still waits for it,
/// whatever the order of the items.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn only_waits_that_cannot_end_are_released() {
    let src = |first: &str, second: &str| {
        format!(
            "trait Pos<Self |-> Out> {{ fn pos(x: Self) -> Out; }}
trait Src<Self |-> Out, R> where Out: Pos<Out = R> {{ fn get(x: Self) -> Out; }}
trait Pos2<Self |-> Out> {{ fn pos2(x: Self) -> Out; }}
trait Src2<Self |-> Out, R> where Out: Pos2<Out = R> {{ fn get2(x: Self) -> Out; }}
trait Use<Self |-> O> {{ fn use1(x: Self) -> O; }}
struct K;
impl Src for <Self = K |-> Out = int, R = bool> {{ fn get(x: K) -> int {{ 5 }} }}
impl Src2 for <Self = K |-> Out = int, R = bool> {{ fn get2(x: K) -> int {{ 5 }} }}
fn h1<T>(x: T) -> int where T: Src<Out = _, R = _> {{ 1 }}
impl<A> Pos for <Self = A |-> Out = bool> {{ fn pos(x: A) -> bool {{ h1(K) > 0 }} }}
{first}
{second}
impl Use for <Self = int |-> O = int> {{ fn use1(x: int) -> int {{ h2(K) }} }}
"
        )
    };
    let h2 = "fn h2<T>(x: T) -> int where T: Src2<Out = _, R = _> { 1 }";
    let pos2 = "impl<A> Pos2 for <Self = A |-> Out = bool> { fn pos2(x: A) -> bool { h1(K) > 0 } }";
    for src in [src(h2, pos2), src(pos2, h2)] {
        assert_eq!(
            signature(&mut TestSession::new(), &src, "h1"),
            "fn h1<T, B, C>(x: T) -> int where T: Src <Out = B, R = C>",
            "{src}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "h2"),
            "fn h2<T, B>(x: T) -> int where T: Src2 <Out = B, R = bool>",
            "{src}"
        );
    }
}

/// An item released from waiting for an implementation is inferred before it, so it never
/// sees it, whatever the order of the items.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_released_item_is_inferred_before_the_implementations_it_no_longer_waits_for() {
    let src = |first: &str, second: &str| {
        format!(
            "trait Pos1<Self |-> Out> {{ fn pos1(x: Self) -> Out; }}
trait Src1<Self |-> Out, R> where Out: Pos1<Out = R> {{ fn get1(x: Self) -> Out; }}
trait Pos2<Self |-> Out> {{ fn pos2(x: Self) -> Out; }}
trait Src2<Self |-> Out, R> where Out: Pos2<Out = R> {{ fn get2(x: Self) -> Out; }}
struct K;
impl Src1 for <Self = K |-> Out = int, R = bool> {{ fn get1(x: K) -> int {{ 5 }} }}
impl Src2 for <Self = K |-> Out = int, R = bool> {{ fn get2(x: K) -> int {{ 5 }} }}
fn h1<T>(x: T) -> int where T: Src1<Out = _, R = _> {{ 1 }}
impl<A> Pos1 for <Self = A |-> Out = bool> {{ fn pos1(x: A) -> bool {{ h2(K) > 0 }} }}
{first}
{second}
"
        )
    };
    let h2 = "fn h2<T>(x: T) -> int where T: Src2<Out = _, R = _> { 1 }";
    let pos2 = "impl<A> Pos2 for <Self = A |-> Out = bool> { fn pos2(x: A) -> bool { h1(K) > 0 } }";
    for src in [src(h2, pos2), src(pos2, h2)] {
        assert_eq!(
            signature(&mut TestSession::new(), &src, "h2"),
            "fn h2<T, B, C>(x: T) -> int where T: Src2 <Out = B, R = C>",
            "{src}"
        );
        assert_val_eq!(
            TestSession::new().run(&format!("{src}pos1(3)")),
            bool(true),
            "{src}"
        );
    }
}

/// Effects do not decide which implementation applies, nor whether the contract states a
/// prerequisite, also when the prerequisite's types hold effects.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_with_effects_holds_through_the_contract() {
    let src = indoc! { r#"
        struct Pair<A, B>(A, B)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<T, ! E> Pick for <Self = [Pair<T, (() -> int ! E)>] |-> Out = int> where Pair<T, (() -> int ! E)>: Tag<Out = bool> { fn pick(x) { 5 } }
        fn f<T, ! E>(x: [Pair<T, (() -> int ! E)>]) -> _ where Pair<T, (() -> int ! E)>: Tag<Out = bool>, [Pair<T, (() -> int ! E)>]: Pick<Out = _> { pick(x) }
    "# };
    assert_eq!(
        signature(&mut TestSession::new(), src, "f"),
        "fn f<T ! E>(x: [Pair<T, () -> int ! E>]) -> int where Pair<T, () -> int ! E>: Tag <Out = bool>, [Pair<T, () -> int ! E>]: Pick <Out = int>"
    );
}

/// An implementation that applies decides only once no pending one may apply too: two that
/// apply decide nothing, wherever the item stands between them.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_pending_implementation_that_may_also_apply_is_waited_for() {
    let header = indoc! { r#"
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        impl Small for [int] { fn s(x) { len(x) } }
        impl Big for [float] { fn b(x) { len(x) } }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        struct Two<A, R>(A, R)
        trait Use<Self> { fn use1(x: Self) -> int; }
    "# };
    let small = "impl<A> Pick for [A] where [A]: Small { fn pick(x) { s(x) + 7 } }";
    let big = "impl<A> Pick for [A] where [A]: Big { fn pick(x) { true } }";
    let user = "impl<A, R> Use for Two<A, R> where [A]: Small, [A]: Big, [A]: Pick<Out = R> { fn use1(x) { 0 } }";
    for order in [[small, big, user], [small, user, big], [big, user, small]] {
        let src = format!("{header}{}\n0", order.join("\n"));
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A prerequisite holds through the requirement of the contract with the same inputs, effects
/// included, whatever the order of the requirements that differ only in effects.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_that_differ_only_in_effects_are_told_apart_by_them() {
    let pure = "Pair<A, (() -> int ! ())>: Tag<Out = U>";
    let fallible = "Pair<A, (() -> int ! fallible)>: Tag<Out = V>";
    for (first, second) in [(pure, fallible), (fallible, pure)] {
        let src = format!(
            "struct Pair<A, B>(A, B)
trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A, B> Pick for <Self = Pair<A, B> |-> Out = int> where Pair<A, (() -> int ! ())>: Tag<Out = B> {{ fn pick(x) {{ 5 }} }}
fn f<A, U, V, R>(x: Pair<A, U>) -> R where {first}, {second}, Pair<A, U>: Pick<Out = R> {{ pick(x) }}
0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// What may change an answer is waited for wherever it is met: by an application of a body, by
/// a prerequisite that no implementation proves yet, and by a requirement whose output is
/// written.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn every_answer_waits_for_what_may_change_it() {
    let pick = "impl<A> Pick for <Self = A |-> Out = int> { fn pick(x: A) -> int { 1 } }";
    let body = |before: &str, after: &str| {
        format!(
            "trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
trait U<Self> {{ fn u(x: Self) -> int; }}
{before}
fn f<A>(x: A) {{ pick(x) }}
impl U for bool {{ fn u(x: bool) -> int {{ f(1); 0 }} }}
{after}
"
        )
    };
    for src in [body(pick, ""), body("", pick)] {
        assert_eq!(
            signature(&mut TestSession::new(), &src, "f"),
            "fn f<A>(x: A) -> int where A: Pick <Out = int>",
            "{src}"
        );
    }

    let small = "impl<A> Small for A { fn s(x: A) -> int { 1 } }";
    let prerequisite = |before: &str, after: &str| {
        format!(
            "trait Small<Self> {{ fn s(x: Self) -> int; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
impl<A> Pick for <Self = A |-> Out = int> where A: Small {{ fn pick(x: A) -> int {{ 1 }} }}
{before}
fn h<A, R>(x: A) -> R where A: Pick<Out = R> {{ pick(x) }}
{after}
0"
        )
    };
    for src in [prerequisite(small, ""), prerequisite("", small)] {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }

    let blanket = "impl<A> P for <Self = W<A> |-> Out = bool> { fn p(x: W<A>) -> bool { true } }";
    let written = |before: &str, after: &str| {
        format!(
            "struct W<A>(A)
trait P<Self |-> Out> {{ fn p(x: Self) -> Out; }}
trait T<Self> {{ fn t(x: Self) -> int; }}
{before}
impl<A> T for W<A> where W<A>: P<Out = int> {{ fn t(x: W<A>) -> int {{ 1 }} }}
{after}
0"
        )
    };
    for src in [written(blanket, ""), written("", blanket)] {
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TypeMismatch { .. } => {}
            other => panic!("expected TypeMismatch, got {other:?}\n{src}"),
        }
    }
}

/// A generic implementation whose header writes all its types and whose `where` clause is
/// complete and without holes is known before it is inferred, so nothing waits for it. With a
/// hole or a partial clause, inference may change its interface: two that need each other
/// depend on each other, whatever their order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_whose_source_tells_it_all_is_not_waited_for() {
    let src = |output: &str, rest: &str, swapped: bool| {
        let p = format!(
            "impl<A> P for <Self = A |-> Out = bool> where A: Q<Out = {output}>{rest} {{ fn p(x: A) -> bool {{ true }} }}"
        );
        let q = format!(
            "impl<A> Q for <Self = A |-> Out = bool> where A: P<Out = {output}>{rest} {{ fn q(x: A) -> bool {{ true }} }}"
        );
        let (first, second) = if swapped { (q, p) } else { (p, q) };
        format!(
            "trait P<Self |-> Out> {{ fn p(x: Self) -> Out; }}
trait Q<Self |-> Out> {{ fn q(x: Self) -> Out; }}
{first}
{second}
0"
        )
    };
    for swapped in [false, true] {
        assert_val_eq!(TestSession::new().run(&src("bool", "", swapped)), int(0));
        for (output, rest) in [("_", ""), ("_", ", .."), ("bool", ", ..")] {
            match TestSession::new()
                .fail_compilation(&src(output, rest, swapped))
                .into_inner()
            {
                CompilationErrorImpl::InferenceBlockedByPendingImpls { .. } => {}
                other => panic!("expected InferenceBlockedByPendingImpls, got {other:?}"),
            }
        }
    }
}

/// What a pending implementation's body fills in its clause, or its own head written in it,
/// changes nothing: wherever it stands, its interface is the one it has once inferred.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_pending_interface_is_the_one_inferred() {
    let header = indoc! { r#"
        struct W<A, R>(A, R)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Other<Self |-> Out> { fn other(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
    "# };
    // The body makes the hole `int`: the implementation does not apply where `Tag` gives `bool`.
    let consumer = "impl<A, R> Use for W<A, R> where A: Tag<Out = bool>, A: Pick<Out = R> { fn use1(x: W<A, R>) -> int { 1 } }";
    let provider = "impl<A> Pick for <Self = A |-> Out = int> where A: Tag<Out = _> { fn pick(x: A) -> int { tag(x) } }";
    for src in provider_both_sides(header, consumer, provider) {
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    // Two holes are two outputs.
    let consumer = "impl<A, R> Use for W<A, R> where A: Tag<Out = int>, A: Other<Out = bool>, A: Pick<Out = R> { fn use1(x: W<A, R>) -> int { 1 } }";
    let provider = "impl<A> Pick for <Self = A |-> Out = int> where A: Tag<Out = _>, A: Other<Out = _> { fn pick(x: A) -> int { 1 } }";
    for src in provider_both_sides(header, consumer, provider) {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
    // The own head that the clause writes is no prerequisite.
    let consumer = "impl<A, R> Use for W<A, R> where A: Tag<Out = bool>, A: Pick<Out = R> { fn use1(x: W<A, R>) -> int { 1 } }";
    let provider = "impl<A> Pick for <Self = A |-> Out = int> where A: Pick<Out = int> { fn pick(x: A) -> int { 1 } }";
    for src in provider_both_sides(header, consumer, provider) {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// An effect that nothing fixed yet fits any, but does not excuse another that differs: the
/// order of the prerequisites does not matter.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_known_effect_that_differs_is_not_excused_by_an_unknown_one() {
    let tag = "Wrap<A, (() -> int ! ()), (() -> int ! E)>: Tag";
    let source = "A: Source<! O = E>";
    for (first, second) in [(tag, source), (source, tag)] {
        let src = format!(
            "struct Wrap<A, B, C>(A, B, C)
trait Tag<Self> {{ fn tag(x: Self) -> int; }}
trait Source<Self |-> ! O> {{ fn so(x: Self) -> int ! O; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
trait Use<Self> {{ fn use1(x: Self) -> int; }}
struct Pair<A, R>(A, R)
impl<A, R> Use for Pair<A, R> where A: Source<! O = ()>, Wrap<A, (() -> int ! fallible), (() -> int ! ())>: Tag, A: Pick<Out = R> {{ fn use1(x: Pair<A, R>) -> int {{ 1 }} }}
impl<A, ! E> Pick for <Self = A |-> Out = int> where {first}, {second} {{ fn pick(x: A) -> int {{ 1 }} }}
0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A circle of prerequisites holds where each application on it is of a trait without
/// outputs, from whichever end it is entered, and what is found on the way depends on that
/// path only there.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn circles_of_prerequisites_hold_as_for_selection() {
    let mixed = |requirement: &str| {
        format!(
            "trait P<Self> {{ fn p(x: Self) -> int; }}
trait Q<Self |-> Out> {{ fn q(x: Self) -> Out; }}
trait Z<Self |-> Out> {{ fn z(x: Self) -> Out; }}
impl<A> P for A where A: Q<Out = bool> {{ fn p(x: A) -> int {{ 1 }} }}
impl<A> Q for <Self = A |-> Out = bool> where A: P {{ fn q(x: A) -> bool {{ true }} }}
impl<A> Z for <Self = A |-> Out = int> where {requirement} {{ fn z(x: A) -> int {{ 1 }} }}
fn f<A, R>(x: A) -> int where A: Z<Out = R> {{ 1 }}
0"
        )
    };
    for requirement in ["A: P", "A: Q<Out = bool>"] {
        let src = mixed(requirement);
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }

    let header = indoc! { r#"
        struct W<A>(A)
        trait S1<Self> { fn s1(x: Self) -> int; }
        trait S2<Self> { fn s2(x: Self) -> int; }
        impl S1 for W<int> { fn s1(x: W<int>) -> int { 1 } }
        impl S2 for W<bool> { fn s2(x: W<bool>) -> int { 1 } }
        trait Missing<Self> { fn m(x: Self) -> int; }
        trait X<Self> { fn fx(x: Self) -> int; }
        trait Y<Self> { fn fy(x: Self) -> int; }
        trait B<Self> { fn fb(x: Self) -> int; }
        trait Z<Self |-> Out> { fn z(x: Self) -> Out; }
        impl<A> X for W<A> where W<A>: S1, W<A>: Y { fn fx(x: W<A>) -> int { 1 } }
        impl<A> X for W<A> where W<A>: S2 { fn fx(x: W<A>) -> int { 2 } }
        impl<A> Y for W<A> where W<A>: X, W<A>: Missing { fn fy(x: W<A>) -> int { 1 } }
        impl<A> B for W<A> where W<A>: X { fn fb(x: W<A>) -> int { 1 } }
    "# };
    let to_int = "impl<A> Z for <Self = W<A> |-> Out = int> where W<A>: S2, W<A>: B { fn z(x: W<A>) -> int { 1 } }";
    let to_bool = "impl<A> Z for <Self = W<A> |-> Out = bool> where W<A>: S1, W<A>: Y { fn z(x: W<A>) -> bool { true } }";
    let user = "fn f<A, R>(x: A) -> int where W<A>: S1, W<A>: S2, W<A>: Z<Out = R> { 1 }";
    for (first, second) in [(to_int, to_bool), (to_bool, to_int)] {
        let src = format!("{header}{first}\n{second}\n{user}\n0");
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// A candidate that a prerequisite rules out whatever the pending implementations are rests on
/// none of them, whatever the order of its prerequisites.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_candidate_ruled_out_waits_for_nothing() {
    for missing_first in [true, false] {
        let clause = |other: &str| {
            if missing_first {
                format!("A: Missing, {other}")
            } else {
                format!("{other}, A: Missing")
            }
        };
        let src = format!(
            "trait P<Self |-> Out> {{ fn p(x: Self) -> Out; }}
trait Q<Self |-> Out> {{ fn q(x: Self) -> Out; }}
trait Missing<Self> {{ fn m(x: Self) -> int; }}
trait Z1<Self |-> Out> {{ fn z1(x: Self) -> Out; }}
trait Z2<Self |-> Out> {{ fn z2(x: Self) -> Out; }}
impl<A> Z1 for <Self = A |-> Out = int> where {} {{ fn z1(x: A) -> int {{ 1 }} }}
impl<A> Z2 for <Self = A |-> Out = int> where {} {{ fn z2(x: A) -> int {{ 1 }} }}
impl<A> P for <Self = A |-> Out = bool> where A: Z1<Out = _>, .. {{ fn p(x: A) -> bool {{ true }} }}
impl<A> Q for <Self = A |-> Out = bool> where A: Z2<Out = _>, .. {{ fn q(x: A) -> bool {{ true }} }}
0",
            clause("A: Q<Out = bool>"),
            clause("A: P<Out = bool>"),
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// What a pending implementation could change is the same before it is inferred and after, in
/// every order of the items. Under a contract that cannot hold, two implementations provide a
/// prerequisite once the pending one is inferred: the implementation that needs it could
/// still apply, as far as the search tells, so no implementation of the trait decides.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_a_pending_implementation_could_change_is_the_same_in_any_order() {
    let header = indoc! { r#"
        struct W<A>(A)
        struct Pair<A, R>(A, R)
        trait S1<Self> { fn s1(x: Self) -> int; }
        trait S2<Self> { fn s2(x: Self) -> int; }
        impl S1 for W<int> { fn s1(x: W<int>) -> int { 1 } }
        impl S2 for W<bool> { fn s2(x: W<bool>) -> int { 1 } }
        trait Flip<Self> { fn flip1(x: Self) -> int; }
        trait Toggle<Self> { fn toggle(x: Self) -> bool; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Fixed<Self |-> Out> { fn fixed(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A> Flip for W<A> where W<A>: S1 { fn flip1(x: W<A>) -> int { 1 } }
        impl<A> Flip for W<A> where W<A>: S2, W<A>: Toggle { fn flip1(x: W<A>) -> int { 1 } }
        impl<A> Src for <Self = W<A> |-> Out = int> where W<A>: S1, W<A>: Flip { fn src(x: W<A>) -> int { 1 } }
        impl<A> Src for <Self = W<A> |-> Out = bool> where W<A>: S2, W<A>: Toggle { fn src(x: W<A>) -> bool { true } }
    "# };
    let user = "impl<A, R> Use for Pair<A, R> where W<A>: S1, W<A>: S2, W<A>: Fixed<Out = bool>, W<A>: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }";
    let toggle =
        "impl<A> Toggle for W<A> where W<A>: S2, .. { fn toggle(x: W<A>) -> bool { true } }";
    for clause in [
        "W<A>: Fixed<Out = B>, W<A>: Src<Out = B>",
        "W<A>: Src<Out = B>, W<A>: Fixed<Out = B>",
    ] {
        let pick = format!(
            "impl<A, B> Pick for <Self = W<A> |-> Out = int> where {clause} {{ fn pick(x: W<A>) -> int {{ 1 }} }}"
        );
        for src in every_order(header, &[&pick, user, toggle]) {
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }

    // Where a pending implementation decides which of two effectful requirements fits, the
    // implementation applies once it is inferred.
    let header = indoc! { r#"
        struct W<A, R>(A, R)
        trait Mark<Self> { fn mark(x: Self) -> int; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Source<Self |-> O> { fn so(x: Self) -> O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
    "# };
    let pick = "impl<A, ! E> Pick for <Self = A |-> Out = int> where A: Source<O = (() -> int ! E)>, W<A, (() -> int ! E)>: Tag { fn pick(x: A) -> int { 1 } }";
    let source =
        "impl<A> Source for A where A: Mark, .. { fn so(x: A) -> (() -> int ! ()) { || 1 } }";
    let user = "impl<A, R> Use for W<A, R> where A: Mark, W<A, (() -> int ! ())>: Tag, W<A, (() -> int ! fallible)>: Tag, A: Pick<Out = R> { fn use1(x: W<A, R>) -> int { 1 } }";
    for src in every_order(header, &[pick, source, user]) {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }

    // As the first, where the evidence to find depends on an effect that another prerequisite
    // gives.
    let header = indoc! { r#"
        struct W<A>(A)
        struct Pair<A, R>(A, R)
        trait S1<Self> { fn s1(x: Self) -> int; }
        trait S2<Self> { fn s2(x: Self) -> int; }
        impl S1 for W<int> { fn s1(x: W<int>) -> int { 1 } }
        impl S2 for W<bool> { fn s2(x: W<bool>) -> int { 1 } }
        trait Flip<Self> { fn flip1(x: Self) -> int; }
        trait Toggle<Self> { fn toggle(x: Self) -> bool; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A> Flip for W<A> where W<A>: S1 { fn flip1(x: W<A>) -> int { 1 } }
        impl<A> Flip for W<A> where W<A>: S2, W<A>: Toggle { fn flip1(x: W<A>) -> int { 1 } }
        impl<A> Src for <Self = W<A> |-> Out = (() -> int ! ())> where W<A>: S1, W<A>: Flip { fn src(x: W<A>) -> (() -> int ! ()) { || 1 } }
        impl<A> Src for <Self = W<A> |-> Out = (() -> int ! fallible)> where W<A>: S2, W<A>: Toggle { fn src(x: W<A>) -> (() -> int ! fallible) { || 1 } }
    "# };
    let user = "impl<A, R> Use for Pair<A, R> where W<A>: S1, W<A>: S2, Pair<A, (() -> int ! fallible)>: Tag, W<A>: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }";
    for clause in every_clause(&[
        "W<A>: Src<Out = (() -> int ! E)>",
        "Pair<A, (() -> int ! E)>: Tag",
    ]) {
        let pick = format!(
            "impl<A, ! E> Pick for <Self = W<A> |-> Out = int> where {clause} {{ fn pick(x: W<A>) -> int {{ 1 }} }}"
        );
        for src in every_order(header, &[&pick, user, toggle]) {
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

/// An effect of an implementation that one of its prerequisites decides is read by another only
/// once the first holds, whatever their order; evidence from the contract fits with the same
/// effects only, compared where the types put them, a repeated type included.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_settled_by_prerequisites_select_evidence_in_any_order() {
    let tag = "Wrap<A, (() -> int ! ()), (() -> bool ! E)>: Tag";
    let source = "A: Source<O = (() -> int ! E)>";
    for (first, second) in [(tag, source), (source, tag)] {
        let src = format!(
            "struct Wrap<A, B, C>(A, B, C)
trait Tag<Self> {{ fn tag(x: Self) -> int; }}
trait Source<Self |-> O> {{ fn so(x: Self) -> O; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
trait Use<Self> {{ fn use1(x: Self) -> int; }}
struct Pair<A, R>(A, R)
impl<A, R> Use for Pair<A, R> where A: Source<O = (() -> int ! ())>, Wrap<A, (() -> int ! ()), (() -> bool ! fallible)>: Tag, A: Pick<Out = R> {{ fn use1(x: Pair<A, R>) -> int {{ 1 }} }}
impl<A, ! E> Pick for <Self = A |-> Out = int> where {first}, {second} {{ fn pick(x: A) -> int {{ 1 }} }}
0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    for ret in ["int", "bool"] {
        let src = format!(
            "struct Wrap<A, B, C>(A, B, C)
trait Tag<Self> {{ fn tag(x: Self) -> int; }}
trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
trait Use<Self> {{ fn use1(x: Self) -> int; }}
struct Pair<A, R>(A, R)
impl<A, R> Use for Pair<A, R> where Wrap<A, (() -> int ! ()), (() -> {ret} ! fallible)>: Tag, A: Pick<Out = R> {{ fn use1(x: Pair<A, R>) -> int {{ 1 }} }}
impl<A> Pick for <Self = A |-> Out = int> where Wrap<A, (() -> int ! ()), (() -> {ret} ! ())>: Tag {{ fn pick(x: A) -> int {{ 1 }} }}
0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// An answer kept from one path is not reused on a path that proves an application its proof
/// met, where a circle closes differently: the answer is the one found without keeping any.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_kept_answer_is_not_reused_across_a_circle() {
    let header = indoc! { r#"
        struct W<A>(A)
        trait S1<Self> { fn s1(x: Self) -> int; }
        trait S2<Self> { fn s2(x: Self) -> int; }
        impl S1 for W<int> { fn s1(x: W<int>) -> int { 1 } }
        impl S2 for W<bool> { fn s2(x: W<bool>) -> int { 1 } }
        trait X<Self> { fn fx(x: Self) -> int; }
        trait Y<Self> { fn fy(x: Self) -> int; }
        trait B<Self> { fn fb(x: Self) -> int; }
        trait Z<Self |-> Out> { fn z(x: Self) -> Out; }
        impl<A> B for W<A> where W<A>: Y { fn fb(x: W<A>) -> int { 1 } }
        impl<A> X for W<A> where W<A>: S1 { fn fx(x: W<A>) -> int { 1 } }
        impl<A> X for W<A> where W<A>: S2, W<A>: Y { fn fx(x: W<A>) -> int { 2 } }
        impl<A> Y for W<A> where W<A>: X { fn fy(x: W<A>) -> int { 1 } }
    "# };
    let to_int = "impl<A> Z for <Self = W<A> |-> Out = int> where W<A>: S1, W<A>: B { fn z(x: W<A>) -> int { 1 } }";
    let to_bool = "impl<A> Z for <Self = W<A> |-> Out = bool> where W<A>: S2, W<A>: X { fn z(x: W<A>) -> bool { true } }";
    let user = "fn f<A, R>(x: A) -> int where W<A>: S1, W<A>: S2, W<A>: Z<Out = R> { 1 }";
    for (first, second) in [(to_int, to_bool), (to_bool, to_int)] {
        let src = format!("{header}{first}\n{second}\n{user}\n0");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A hole that an alias discards leaves nothing to inference: the interface is known.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_hole_that_an_alias_discards_leaves_the_interface_known() {
    let src = indoc! { r#"
        type Erase<T> = bool;
        trait P<Self |-> Out> { fn p(x: Self) -> Out; }
        trait Q<Self |-> Out> { fn q(x: Self) -> Out; }
        impl<A> P for <Self = A |-> Out = bool> where A: Q<Out = Erase<_>> { fn p(x: A) -> bool { true } }
        impl<A> Q for <Self = A |-> Out = bool> where A: P<Out = Erase<_>> { fn q(x: A) -> bool { true } }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

/// The effects of an implementation that its prerequisites bound take those bounds with their
/// polarity, and are read at their least solution: an effect that a callback receives may be
/// any within its bounds, the least of which selects evidence from the contract.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_bounded_by_prerequisites_follow_their_polarity() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait L<Self |-> ! O> { fn left1(x: Self, f: () -> int ! O) -> int; }
        trait M<Self |-> ! O> { fn right1(x: Self, f: () -> int ! O) -> int; }
        impl<A, ! E> Pick for <Self = A |-> Out = int> where A: L<! O = E>, A: M<! O = E>, W<A, (() -> int ! E)>: Tag { fn pick(x: A) -> int { 1 } }
    "# };
    // The callers may only give `E` pure: the implementation applies through pure evidence.
    for (tag, expected) in [("()", "int"), ("fallible", "B")] {
        let src = format!(
            "{header}fn test<A>(x: A) -> _ where A: L<! O = fallible>, A: M<! O = ()>, W<A, (() -> int ! {tag})>: Tag, A: Pick<Out = _> {{ pick(x) }}"
        );
        let signature = signature(&mut TestSession::new(), &src, "test");
        assert!(
            signature.contains(&format!("-> {expected} ")),
            "{src}\n{signature}"
        );
    }
    // The head gives `E` pure, which a bound that a later prerequisite gives leaves as it is.
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Pair<A, R>(A, R)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        trait Source<Self |-> ! O> { fn so(x: Self, g: () -> int ! O) -> int; }
        impl<A, R> Use for Pair<A, R> where A: Source<! O = fallible>, W<A, (() -> int ! ())>: Tag, W<A, (() -> int ! ())>: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }
    "# };
    let tag = "W<A, (() -> int ! E)>: Tag";
    let source = "A: Source<! O = E>";
    for (first, second) in [(tag, source), (source, tag)] {
        let src = format!(
            "{header}impl<A, ! E> Pick for <Self = W<A, (() -> int ! E)> |-> Out = int> where {first}, {second} {{ fn pick(x: W<A, (() -> int ! E)>) -> int {{ 1 }} }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// A prerequisite that reads an effect and also bounds it waits only for the others that bound
/// it: it does not wait for itself.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_that_reads_and_bounds_an_effect_waits_for_the_others_only() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Pair<A, R>(A, R)
        trait Echo<Self |-> Out> { fn echo(x: Self) -> Out; }
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
    "# };
    let consumer = "impl<A, R> Use for Pair<A, R> where A: Source<Out = (() -> int ! fallible)>, W<A, (() -> int ! fallible)>: Echo<Out = (() -> int ! fallible)>, A: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }";
    let provider = "impl<A, ! E> Pick for <Self = A |-> Out = int> where A: Source<Out = (() -> int ! E)>, W<A, (() -> int ! E)>: Echo<Out = (() -> int ! E)> { fn pick(x: A) -> int { 1 } }";
    for src in provider_both_sides(header, consumer, provider) {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// An effect that a prerequisite gives is read only once every prerequisite that could give it
/// more holds, whatever their order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_given_by_a_prerequisite_is_read_once_given() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Pair<A, R>(A, R)
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A, R> Use for Pair<A, R> where A: Source<Out = (() -> int ! fallible)>, W<A, (() -> int ! fallible)>: Tag, W<A, (() -> int ! ())>: Tag, A: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }
    "# };
    let prerequisites = [
        "A: Source<Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: Tag",
    ];
    for clause in every_clause(&prerequisites) {
        let src = format!(
            "{header}impl<A, ! E> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// An effect that another may give effects to is read once what gives effects to the other
/// holds too, whatever the order of the prerequisites.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_is_read_once_what_flows_into_it_is_given() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Base<Self |-> ! O> { fn base(x: Self) -> int ! O; }
        trait Give<Self |-> Out ! O> { fn give(x: Self) -> Out ! O; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pick<Self |-> Out ! P> { fn pick(x: Self) -> Out ! P; }
        impl<T, ! G> Give for <Self = T |-> Out = (() -> int ! G) ! O = G> where T: Base<! O = G> { fn give(x: T) -> (() -> int ! G) { base(x); || base(x) } }
    "# };
    // `Give` makes `F` flow into `E`, and `Perf` makes `F` fallible: so is `E`.
    for clause in every_clause(&[
        "A: Give<Out = (() -> int ! F) ! O = E>",
        "A: Perf<! O = F>",
        "W<A, (() -> int ! E)>: Tag<Out = B>",
    ]) {
        let src = format!(
            "{header}impl<A, B, ! E, F> Pick for <Self = A |-> Out = B ! P = E> where {clause} {{ fn pick(x: A) -> B {{ tag(W(x, give(x))) }} }}
fn test<A, U, V, R>(x: A) -> R where A: Base<! O = ()>, A: Perf<! O = fallible>, W<A, (() -> int ! ())>: Tag<Out = U>, W<A, (() -> int ! fallible)>: Tag<Out = V>, A: Pick<Out = R> {{ pick(x) }}
0"
        );
        expect_generic_fixed_by_impl(&src, "R", "V");
    }
}

/// Prerequisites that read an effect without giving it anything do not wait for one another,
/// and those that also give it something read it first: what they give is checked against it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn prerequisites_that_read_an_effect_do_not_wait_for_one_another() {
    // Two that only read an effect that has an upper bound alone read its least solution.
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Pair<A, R>(A, R)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Tag2<Self> { fn tag2(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        trait Source<Self |-> ! O> { fn so(x: Self, g: () -> int ! O) -> int; }
        impl<A, R> Use for Pair<A, R> where A: Source<! O = fallible>, W<A, (() -> int ! ())>: Tag, W<A, (() -> int ! ())>: Tag2, A: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }
    "# };
    for clause in every_clause(&[
        "A: Source<! O = E>",
        "W<A, (() -> int ! E)>: Tag",
        "W<A, (() -> int ! E)>: Tag2",
    ]) {
        let src = format!(
            "{header}impl<A, ! E> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
    // Two that read an effect and give it back wait for the one that only gives it.
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Pair<A, R>(A, R)
        trait Echo<Self |-> Out> { fn echo(x: Self) -> Out; }
        trait Echo2<Self |-> Out> { fn echo2(x: Self) -> Out; }
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A, R> Use for Pair<A, R> where A: Source<Out = (() -> int ! fallible)>, W<A, (() -> int ! fallible)>: Echo<Out = (() -> int ! fallible)>, W<A, (() -> int ! fallible)>: Echo2<Out = (() -> int ! fallible)>, A: Pick<Out = R> { fn use1(x: Pair<A, R>) -> int { 1 } }
    "# };
    for clause in every_clause(&[
        "A: Source<Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: Echo<Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: Echo2<Out = (() -> int ! E)>",
    ]) {
        let src = format!(
            "{header}impl<A, ! E> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// Evidence from the contract is the requirement with the same inputs, effects included,
/// whatever the order of the prerequisites and of the requirements, and whatever else fails
/// between effects: that is an error of its own, or a condition given to the callers.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn evidence_keeps_its_effects_beside_an_effect_that_does_not_fit() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    for clause in every_clause(&[
        "A: Source<Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: Tag<Out = B>",
        "A: Perf<! O = ()>",
    ]) {
        for tags in every_clause(&[
            "W<A, (() -> int ! ())>: Tag<Out = U>",
            "W<A, (() -> int ! fallible)>: Tag<Out = V>",
        ]) {
            let src = |performed: &str| {
                format!(
                    "{header}impl<A, B, ! E> Pick for <Self = A |-> Out = B> where {clause} {{ fn pick(x: A) -> B {{ tag(W(x, so(x))) }} }}
fn test<A, U, V, R, ! G>(x: A) -> R where A: Source<Out = (() -> int ! ())>, {tags}, A: Perf<! O = {performed}>, A: Pick<Out = R> {{ pick(x) }}
0"
                )
            };
            // A written effect generic may be pure: that is the callers' condition.
            expect_generic_fixed_by_impl(&src("G"), "R", "U");
            match TestSession::new()
                .fail_compilation(&src("fallible"))
                .into_inner()
            {
                CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
                other => panic!("expected TraitOutputEffectMismatch, got {other:?}"),
            }
        }
    }
}

/// The effects that a proof relates are solved as inference solves any: an effect that the
/// contract omits becomes what the implementation that applies makes it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_that_the_contract_omits_is_solved_by_the_proof() {
    let header = indoc! { r#"
        trait Src<Self |-> ! O> { fn src(x: Self) -> int ! O; }
        trait Pick<Self |-> ! O> { fn pick(x: Self) -> int ! O; }
        impl<A, ! E> Pick for <Self = A |-> ! O = E> where A: Src<! O = E> { fn pick(x: A) -> int { src(x) } }
    "# };
    for clause in [
        "A: Src, A: Pick<! O = ()>",
        "A: Pick<! O = ()>, A: Src",
        "A: Src<! O = ()>, A: Pick<! O = ()>",
    ] {
        let src = format!("{header}fn f<A>(x: A) -> int where {clause} {{ pick(x) }}\n0");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    let src = format!(
        "{header}fn f<A>(x: A) -> int where A: Src<! O = fallible>, A: Pick<! O = ()> {{ pick(x) }}\n0"
    );
    match TestSession::new().fail_compilation(&src).into_inner() {
        CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
        other => panic!("expected TraitOutputEffectMismatch, got {other:?}"),
    }
}

/// An output effect of a prerequisite that does not fit what the contract provides does not
/// make the implementation apply less: it applies by its types, and the effect is an error.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_that_does_not_fit_is_an_error_of_the_implementation_that_applies() {
    let src = indoc! { r#"
        struct W<A, R>(A, R)
        trait Src<Self |-> ! O> { fn src(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A> Pick for <Self = A |-> Out = int> where A: Src<! O = ()> { fn pick(x: A) -> int { 1 } }
        impl<A, R> Use for W<A, R> where A: Src<! O = fallible>, A: Pick<Out = R> { fn use1(x: W<A, R>) -> int { 1 } }
        0
    "# };
    for src in both_orders(src) {
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
            other => panic!("expected TraitOutputEffectMismatch, got {other:?}"),
        }
    }
    // An effect of the head that fits keeps selecting evidence beside one that does not.
    let header = indoc! { r#"
        struct W<A, F, G, H>(A, F, G, H)
        struct Pair<A, R>(A, R)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Use<Self> { fn use1(x: Self) -> int; }
        impl<A, F, ! E> Pick for <Self = W<A, (() -> int ! E), F, F> |-> Out = int> where (A, (() -> int ! E)): Tag { fn pick(x: W<A, (() -> int ! E), F, F>) -> int { 1 } }
    "# };
    let consumer = |tag: &str| {
        format!(
            "{header}impl<A, R> Use for Pair<A, R> where (A, (() -> int ! {tag})): Tag, W<A, (() -> int ! fallible), (() -> bool ! ()), (() -> bool ! fallible)>: Pick<Out = R> {{ fn use1(x: Pair<A, R>) -> int {{ 1 }} }}\n0"
        )
    };
    for src in both_orders(&consumer("fallible")) {
        assert!(TestSession::new().try_compile(&src).is_err(), "{src}");
    }
    for src in both_orders(&consumer("()")) {
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// Two prerequisites that each read the effect that the other gives are told of where what
/// they read settles. Where each keeps changing what the other reads, the search cannot tell:
/// that is an error, unless another prerequisite fails whatever the effects are.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn prerequisites_that_read_what_each_other_gives_are_told_of_where_they_settle() {
    // `Tag` gives a function with `tag_gives` for a pure one, and nothing for a fallible one.
    let header = |tag_gives: &str| {
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Source<Self |-> Out> {{ fn so(x: Self) -> Out; }}
            trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
            trait Missing<Self> {{ fn missing(x: Self) -> int; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            fn test<A, R>(x: A) -> int where A: Source<Out = (() -> int ! ())>, W<A, (() -> int ! ())>: Tag<Out = (() -> int ! {tag_gives})>, A: Pick<Out = R> {{ 1 }}
        "# }
    };
    let cycle = [
        "A: Source<Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: Tag<Out = (() -> int ! F)>",
        "W<A, (() -> int ! F)>: Tag<Out = (() -> int ! E)>",
    ];
    let provider = |header: &str, generics: &str, clause: &str| {
        format!(
            "{header}impl<{generics}> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\n0"
        )
    };
    // Each gives the other a pure function, which is what both read: the implementation
    // applies.
    for clause in every_clause(&cycle) {
        let src = provider(&header("()"), "A, ! E, F", &clause);
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
    // Each gives the other a fallible function, which nothing is known for: once one reads
    // it, it gives nothing, and the other reads a pure function again.
    let header = header("fallible");
    let header = header.as_str();
    for clause in every_clause(&cycle) {
        let src = provider(header, "A, ! E, F", &clause);
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::ApplyingImplUnknown { .. } => {}
            other => panic!("expected ApplyingImplUnknown, got {other:?}"),
        }
    }
    for clause in every_clause(&[cycle.as_slice(), &["A: Missing"]].concat()) {
        let src = provider(header, "A, ! E, F", &clause);
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    // Nothing provides `Missing`, whatever its output would be.
    let header = header.replace(
        "trait Missing<Self> { fn missing(x: Self) -> int; }",
        "trait Missing<Self |-> Out> { fn missing(x: Self) -> Out; }",
    );
    for clause in every_clause(&[cycle.as_slice(), &["A: Missing<Out = C>"]].concat()) {
        let src = provider(&header, "A, C, ! E, F", &clause);
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A prerequisite whose input another one gives cannot be tried before it, so it gives no
/// effect before that one reads it: what it gives is checked, whatever the order of the
/// prerequisites, whether another prerequisite gives the effect or none does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_tried_after_another_gives_no_effect_before_it() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    let reads = "W<A, (() -> int ! E)>: Tag<Out = B>";
    let checks = "B: Src<Out = (() -> int ! E)>";
    let source = "A: Source<Out = (() -> int ! E)>";
    let program = |effect: &str, clause: &str| {
        format!(
            "{header}fn test<A, U, R>(x: A) -> int where A: Source<Out = (() -> int ! {effect})>, W<A, (() -> int ! {effect})>: Tag<Out = U>, U: Src<Out = (() -> int ! {effect})>, A: Pick<Out = R> {{ 1 }}\nimpl<A, B, ! E> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\n0"
        )
    };
    for effect in ["()", "fallible"] {
        for clause in every_clause(&[source, reads, checks]) {
            expect_generic_fixed_by_impl(&program(effect, &clause), "R", "int");
        }
    }
    // An effect that no other prerequisite gives is the least one.
    for clause in every_clause(&[reads, checks]) {
        expect_generic_fixed_by_impl(&program("()", &clause), "R", "int");
        let src = program("fallible", &clause);
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// The evidence that the contract provides to a prerequisite reaches the implementation that
/// applies, where the callers choose it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_evidence_of_the_contract_reaches_the_implementation_that_applies() {
    let src = indoc! { r#"
        trait Src<Self |-> Out> { fn get(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl Src for <Self = int |-> Out = int> { fn get(x: int) -> int { 10 } }
        impl Src for <Self = bool |-> Out = int> { fn get(x: bool) -> int { 20 } }
        impl<A> Pick for <Self = A |-> Out = int> where A: Src<Out = int> { fn pick(x: A) -> int { get(x) + 1 } }
        fn f<A>(x: A) -> _ where A: Src<Out = int>, A: Pick<Out = _> { pick(x) }
        (f(3), f(true))
    "# };
    for src in both_orders(src) {
        assert_val_eq!(
            TestSession::new().run(&src),
            expected_tuple([int(11), int(21)]),
            "{src}"
        );
    }
}

/// The effects of an implementation's head are the application's: a prerequisite reads them
/// at once, whatever another prerequisite, which may need what the first gives, would give
/// them.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_of_the_head_is_read_at_once() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    for effect in ["()", "fallible"] {
        for clause in every_clause(&[
            "W<A, (() -> int ! E)>: Tag<Out = B>",
            "B: Src<Out = (() -> int ! E)>",
        ]) {
            let pick = format!(
                "impl<A, B, ! E> Pick for <Self = W<A, (() -> int ! E)> |-> Out = int> where {clause} {{ fn pick(x: W<A, (() -> int ! E)>) -> int {{ 1 }} }}"
            );
            let test = |generics: &str, out: &str| {
                format!(
                    "{header}fn test<{generics}>(x: A) -> int where W<A, (() -> int ! {effect})>: Tag<Out = U>, U: Src<Out = (() -> int ! {effect})>, W<A, (() -> int ! {effect})>: Pick<Out = {out}> {{ 1 }}\n{pick}\n0"
                )
            };
            for src in both_orders(&test("A, U", "int")) {
                assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
            }
            for src in both_orders(&test("A, U, R", "R")) {
                expect_generic_fixed_by_impl(&src, "R", "int");
            }
        }
    }
}

/// The effects that prerequisites give to an implementation have one least solution, whatever
/// the order of the prerequisites, also where no effect fits them all: evidence is looked for
/// with it, and what does not fit is an error of the implementation, if it applies.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_that_do_not_fit_are_read_the_same_in_every_order() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Base<Self |-> ! O> { fn base(x: Self) -> int ! O; }
        trait Give<Self |-> Out ! O> { fn give(x: Self) -> Out ! O; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Upper<Self |-> ! O> { fn upper(x: Self, f: () -> int ! O) -> int; }
        trait Pick<Self |-> Out ! P> { fn pick(x: Self) -> Out ! P; }
        impl<T, ! G> Give for <Self = T |-> Out = (() -> int ! G) ! O = G> where T: Base<! O = G> { fn give(x: T) -> (() -> int ! G) { base(x); || base(x) } }
    "# };
    // `F` flows into `E`, `fallible` into `F`, and `E` must be pure: `F` is `fallible`.
    for clause in every_clause(&[
        "A: Give<Out = (() -> int ! F) ! O = E>",
        "A: Perf<! O = F>",
        "A: Upper<! O = E>",
        "W<A, (() -> int ! F)>: Tag<Out = B>",
    ]) {
        let program = |tag_effect: &str| {
            format!(
                "{header}impl<A, B, ! E, F> Pick for <Self = A |-> Out = int ! P = E> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, U, R>(x: A) -> R where A: Base<! O = ()>, A: Perf<! O = fallible>, A: Upper<! O = ()>, W<A, (() -> int ! {tag_effect})>: Tag<Out = U>, A: Pick<Out = R> {{ pick(x) }}\n0"
            )
        };
        let src = program("()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        let src = program("fallible");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
            other => panic!("expected TraitOutputEffectMismatch, got {other:?}"),
        }
    }
}

/// An output that an implementation's head names is the application's input, effects
/// included: a requirement cannot write it with other effects.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_output_that_the_head_names_keeps_the_effects_of_the_input() {
    let program = |out: &str| {
        formatdoc! { r#"
            trait Identity<A, F |-> Out> {{ fn ident(a: A, f: F) -> Out; }}
            impl<A, F> Identity for <A = A, F = F |-> Out = F> where nothing {{ fn ident(a: A, f: F) -> F {{ f }} }}
            fn test<A>(x: A, f: (() -> int ! fallible)) -> int where Identity<A = A, F = (() -> int ! fallible) |-> Out = {out}> {{ 0 }}
            0
        "# }
    };
    for out in ["_", "(() -> int ! fallible)"] {
        for src in both_orders(&program(out)) {
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
    for src in both_orders(&program("(() -> int ! ())")) {
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
            other => panic!("expected TraitImplEffectsMismatch, got {other:?}"),
        }
    }
}

/// A prerequisite reads the effects of its inputs as the others give them, and what it gives
/// is read by the others, whatever the order of the prerequisites: here one whose inputs hold
/// an effect, through a type that another prerequisite gives, gives that effect more.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_gives_the_others_the_effects_that_its_inputs_hold() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        struct Box<T>(T)
        trait Base<Self |-> ! O> { fn base(x: Self) -> int ! O; }
        trait Two<Self |-> O1, O2> { fn two(x: Self) -> (O1, O2); }
        trait Echo<Self |-> Out> { fn echo(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<T, ! H> Two for <Self = T |-> O1 = (() -> int ! H), O2 = (() -> int ! H)> where T: Base<! O = H> { fn two(x: T) -> ((() -> int ! H), (() -> int ! H)) { (|| base(x), || base(x)) } }
        impl<! K> Echo for <Self = Box<(() -> int ! K)> |-> Out = (() -> int ! fallible)> { fn echo(x: Box<(() -> int ! K)>) -> (() -> int ! fallible) { || 1 } }
    "# };
    // `Two` gives `G` at least no effect. `Echo` takes it in its input, whatever it is, and
    // gives `fallible`: that is what `Tag` reads, and `Two` holds with it.
    for clause in every_clause(&[
        "A: Two<O1 = B, O2 = (() -> int ! G)>",
        "Box<B>: Echo<Out = (() -> int ! G)>",
        "W<A, (() -> int ! G)>: Tag",
    ]) {
        let program = |tag_effect: &str| {
            format!(
                "{header}impl<A, B, ! G> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> int where A: Base<! O = ()>, W<A, (() -> int ! {tag_effect})>: Tag, A: Pick<Out = R> {{ 1 }}\n0"
            )
        };
        expect_generic_fixed_by_impl(&program("fallible"), "R", "int");
        // No evidence of `Tag` for the fallible function: the implementation does not apply.
        let src = program("()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A type that several prerequisites give to one type variable holds, at each place, the
/// effects that each gives there, whatever their order: as if the implementation wrote the
/// type out with an effect generic at each place.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_type_that_several_prerequisites_give_holds_the_effects_of_each() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait One<Self |-> Out> { fn one(x: Self) -> Out; }
        trait Two<Self |-> Out> { fn two(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    let pair = "((() -> int ! E1), (() -> int ! E2))";
    let named = ["A: One<Out = B>", "A: Two<Out = B>", "W<A, B>: Tag"].map(String::from);
    let written = ["A: One<Out = {}>", "A: Two<Out = {}>", "W<A, {}>: Tag"]
        .map(|prerequisite| prerequisite.replace("{}", pair));
    for (generics, prerequisites) in [("A, B", named), ("A, ! E1, E2", written)] {
        let prerequisites = prerequisites.iter().map(String::as_str).collect_vec();
        for clause in every_clause(&prerequisites) {
            let program = |contract: &str| {
                format!(
                    "{header}impl<{generics}> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> int where {contract}, A: Pick<Out = R> {{ 1 }}\n0"
                )
            };
            // `One` gives a pair of fallible functions, `Two` one of a pure function and of
            // one that reads: the first place is fallible, the second fallible and reading.
            let pairs = |tag: &str| {
                program(&format!(
                    "A: One<Out = ((() -> int ! fallible), (() -> int ! fallible))>, A: Two<Out = ((() -> int ! ()), (() -> int ! read))>, W<A, ({tag})>: Tag"
                ))
            };
            // Without evidence of `Tag` for these, the implementation does not apply.
            for tag in [
                "(() -> int ! fallible), (() -> int ! fallible)",
                "(() -> int ! (fallible, read)), (() -> int ! (fallible, read))",
            ] {
                let src = pairs(tag);
                assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
            }
            // With it, it applies, and what `One` and `Two` give is not one type.
            let src = pairs("(() -> int ! fallible), (() -> int ! (fallible, read))");
            match TestSession::new().fail_compilation(&src).into_inner() {
                CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
                other => panic!("expected TraitImplEffectsMismatch, got {other:?} for {src}"),
            }
        }
    }
    // An effect that the callers choose is not one that the search may narrow: the
    // implementation applies to some of their choices only, so it decides nothing.
    for clause in every_clause(&["A: One<Out = B>", "A: Two<Out = B>", "W<A, B>: Tag"]) {
        let src = format!(
            "{header}impl<A, B> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> int where A: One<Out = (() -> int)>, A: Two<Out = (() -> int ! fallible)>, W<A, (() -> int ! fallible)>: Tag, A: Pick<Out = R> {{ 1 }}\n0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// Two prerequisites that give one effect rows that cannot be equal still each give what
/// they can, whatever their order: here a row with a fixed part gives the rest to its variable.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_row_with_a_fixed_part_gives_the_rest_in_any_order() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Base<Self |-> ! O> { fn base(x: Self) -> int ! O; }
        trait Give<Self |-> One, Two> { fn give(x: Self) -> (One, Two); }
        impl<T, ! H> Give for <Self = T |-> One = (() -> int ! H), Two = (() -> int ! (read, H))> where T: Base<! O = H> { fn give(x: T) -> ((() -> int ! H), (() -> int ! (read, H))) { (|| base(x), || base(x)) } }
    "# };
    // `Give` makes `E` the row `(read, F)`, and `Source` gives `E`.
    for clause in every_clause(&[
        "A: Give<One = (() -> int ! F), Two = (() -> int ! E)>",
        "A: Source<Out = (() -> int ! E)>",
        "W<A, (() -> int ! F)>: Tag",
    ]) {
        let program = |source: &str, tag: &str| {
            format!(
                "{header}impl<A, ! E, F> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> int where A: Base<! O = ()>, A: Source<Out = (() -> int ! {source})>, W<A, (() -> int ! {tag})>: Tag, A: Pick<Out = R> {{ 1 }}\n0"
            )
        };
        // Rows that fit: `F` is fallible.
        expect_generic_fixed_by_impl(&program("(read, fallible)", "fallible"), "R", "int");
        // `fallible` lacks `read`, and still gives `fallible` to `F`: with evidence of `Tag`
        // for it, the implementation applies, and the rows do not fit.
        let src = program("fallible", "()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        let src = program("fallible", "fallible");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
            other => panic!("expected TraitImplEffectsMismatch, got {other:?} for {src}"),
        }
    }
}

/// A prerequisite that holds whatever one of its inputs is gives the shape of its outputs
/// before that input is given, which may give it: the implementation applies as selection
/// finds it. If nothing gives the input, the implementation does not apply, as selection
/// cannot find it either.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_holds_whatever_an_input_that_its_output_gives() {
    let program = |tr_impl: &str, pick_clause: &str, test: &str| {
        formatdoc! { r#"
            struct X;
            trait Mark<Self> {{ fn mark(x: Self) -> int; }}
            impl Mark for X {{ fn mark(x: X) -> int {{ 0 }} }}
            trait Tr<A, B |-> Out> {{ fn tr(a: A, b: B) -> Out; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            impl<S, T> Tr for <A = S, B = T |-> Out = {tr_impl}> where S: Mark {{ fn tr(a: S, b: T) -> {tr_impl} {{ {tr_body} }} }}
            impl<A, B> Pick for <Self = A |-> Out = int> where {pick_clause} {{ fn pick(x: A) -> int {{ 1 }} }}
            {test}
        "#, tr_body = if tr_impl == "T" { "b" } else { "0" } }
    };
    // The output of `Tr` is its input `B`, which the prerequisite asks to be `int`.
    let gives = "Tr<A = A, B = B |-> Out = int>";
    for src in both_orders(&program(
        "T",
        gives,
        "fn test<A>(x: A) -> _ where A: Mark, A: Pick<Out = _> { pick(x) }\ntest(X)",
    )) {
        assert_val_eq!(TestSession::new().run(&src), int(1), "{src}");
    }
    for src in both_orders(&program(
        "T",
        gives,
        "fn test<A, R>(x: A) -> int where A: Mark, A: Pick<Out = R> { 1 }\n0",
    )) {
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
    // Nothing gives `B`: the implementation has no evidence to build, for a call or for a
    // requirement.
    for src in both_orders(&program(
        "int",
        gives,
        "fn test<A, R>(x: A) -> int where A: Mark, A: Pick<Out = R> { 1 }\n0",
    )) {
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    for src in both_orders(&program("int", gives, "pick(X)")) {
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplNotFound { .. } => {}
            other => panic!("expected TraitImplNotFound, got {other:?} for {src}"),
        }
    }
}

/// A type variable that an input of a prerequisite is, and that its output gives, holds the
/// effects that every prerequisite gives it, whatever the order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_input_that_an_output_gives_holds_the_effects_that_all_give() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait One<Self |-> Out> { fn one(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Mark<Self> { fn mark(x: Self) -> int; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S, T> Tr for <A = S, B = T |-> Out = T> where S: Mark { fn tr(x: S, y: T) -> T { y } }
    "# };
    // `Tr` gives its input `B` as its output, asked to be a fallible function; `One` gives
    // `B` too.
    for clause in every_clause(&[
        "Tr<A = A, B = B |-> Out = (() -> int ! fallible)>",
        "A: One<Out = B>",
        "W<A, B>: Tag",
    ]) {
        let program = |one: &str, tag: &str| {
            format!(
                "{header}impl<A, B> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> int where A: Mark, A: One<Out = (() -> int ! {one})>, W<A, (() -> int ! {tag})>: Tag, A: Pick<Out = R> {{ 1 }}\n0"
            )
        };
        expect_generic_fixed_by_impl(&program("fallible", "fallible"), "R", "int");
        // `One` gives a pure function, and `Tr` a fallible one: `Tag` is looked for with a
        // fallible one, which holds both. No evidence for it: the implementation does not
        // apply.
        let src = program("()", "()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        // With evidence for it, the implementation applies, and `One` does not give the
        // fallible function that `Tr` does.
        let src = program("()", "fallible");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
            other => panic!("expected TraitImplEffectsMismatch, got {other:?} for {src}"),
        }
    }
}

/// A prerequisite gives an effect that another reads only after it, whatever the order, if it
/// waits for a type that only that other gives, also where a third could give that type but
/// reads an effect that only the reader gives. Two that wait for one type do not keep each
/// other waiting.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn slow_a_prerequisite_that_waits_for_a_reader_gives_nothing_before_it() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait One<Self |-> Out> { fn one(x: Self) -> Out; }
        trait Other<Self> { fn other(x: Self) -> int; }
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait ReadTag<Self |-> B, F> { fn readtag(x: Self) -> (B, F); }
        trait Extra<Self |-> Out> { fn extra(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    // `ReadTag` reads `E` and gives `B` and `F`. `One` gives `E` and waits for `B`.
    let source = "A: Source<Out = (() -> int ! E)>";
    let read_tag = "W<A, (() -> int ! E)>: ReadTag<B = B, F = (() -> int ! F)>";
    let one = "B: One<Out = (() -> int ! E)>";
    let contract = "A: Source<Out = (() -> int ! read)>, W<A, (() -> int ! read)>: ReadTag<B = U, F = (() -> int ! fallible)>, U: One<Out = (() -> int ! read)>, W<A, (() -> int ! fallible)>: Extra<Out = U>, U: Other";
    for prerequisites in [
        // `Extra` could give `B` too, but reads `F`.
        vec![
            source,
            read_tag,
            one,
            "W<A, (() -> int ! F)>: Extra<Out = B>",
        ],
        // `Other` waits for `B` as `One` does.
        vec![source, read_tag, one, "B: Other"],
    ] {
        for clause in every_clause(&prerequisites) {
            let program = |out: &str| {
                format!(
                    "{header}impl<A, B, ! E, F> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, U, R>(x: A) -> int where {contract}, A: Pick<Out = {out}> {{ 1 }}\n0"
                )
            };
            expect_generic_fixed_by_impl(&program("R"), "R", "int");
            let src = program("int");
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

/// A prerequisite whose input is still a variable of the implementation gives what its
/// provider gives whatever that variable is, effects included: another prerequisite reads
/// that, and gives the variable, whatever their order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_with_an_open_input_gives_what_does_not_depend_on_it() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Mark<Self> { fn mark(x: Self) -> int; }
        trait ReadTag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    let program = |tr: &str, generics: &str, clause: &str, tag: &str| {
        format!(
            "{header}{tr}\nimpl<{generics}> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> R where A: Mark, W<A, (() -> int ! {tag})>: ReadTag<Out = int>, A: Pick<Out = R> {{ pick(x) }}\n0"
        )
    };
    // `Tr` gives a fallible function whatever `B` is: `ReadTag` reads it, and gives `B`.
    let tr = "impl<S, T> Tr for <A = S, B = T |-> Out = (() -> int ! fallible)> where S: Mark { fn tr(x: S, y: T) -> (() -> int ! fallible) { || 1 } }";
    for clause in every_clause(&[
        "Tr<A = A, B = B |-> Out = (() -> int ! E)>",
        "W<A, (() -> int ! E)>: ReadTag<Out = B>",
    ]) {
        expect_generic_fixed_by_impl(&program(tr, "A, B, ! E", &clause, "fallible"), "R", "int");
        // No evidence of `ReadTag` for the fallible function: the implementation does not
        // apply.
        let src = program(tr, "A, B, ! E", &clause, "()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
    // `Tr` gives `B` itself, asked to be a fallible function.
    let tr = "impl<S, T> Tr for <A = S, B = T |-> Out = T> where S: Mark { fn tr(x: S, y: T) -> T { y } }";
    for clause in every_clause(&[
        "Tr<A = A, B = B |-> Out = (() -> int ! fallible)>",
        "W<A, B>: ReadTag<Out = int>",
    ]) {
        expect_generic_fixed_by_impl(&program(tr, "A, B", &clause, "fallible"), "R", "int");
        let src = program(tr, "A, B", &clause, "()");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// An implementation provides a prerequisite whose input is still a variable only if no other
/// could once that variable is given: where one could, the prerequisite waits for the
/// variable, and is provided as it is then, whatever the order of the prerequisites and of the
/// implementations.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_waits_for_an_input_that_decides_what_provides_it() {
    let any = "impl<S, T> Tr for <A = [S], B = T |-> Out = T> where [S]: Small { fn tr(x: [S], y: T) -> T { y } }";
    let for_bool = "impl<S> Tr for <A = [S], B = bool |-> Out = int> where [S]: Big { fn tr(x: [S], y: bool) -> int { 1 } }";
    let tr = "Tr<A = [A], B = B |-> Out = int>";
    let qr = "Qr<A = [A], B = B |-> Out = bool>";
    let program = |impls: [&str; 2], clause: &str, given: &str| {
        formatdoc! { r#"
            trait Small<Self> {{ fn s(x: Self) -> int; }}
            trait Big<Self> {{ fn b(x: Self) -> int; }}
            impl Small for [int] {{ fn s(x) {{ len(x) }} }}
            impl Big for [float] {{ fn b(x) {{ len(x) }} }}
            trait Tr<A, B |-> Out> {{ fn tr(x: A, y: B) -> Out; }}
            trait Qr<A, B |-> Out> {{ fn qr(x: A, y: B) -> Out; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            impl<S, T> Qr for <A = [S], B = T |-> Out = T> where [S]: Small {{ fn qr(x: [S], y: T) -> T {{ y }} }}
            {}
            {}
            impl<A, B> Pick for <Self = [A] |-> Out = int> where {clause} {{ fn pick(x: [A]) -> int {{ 1 }} }}
            fn test<A, R>(x: [A]) -> R where [A]: Small, [A]: Big, {given}[A]: Pick<Out = R> {{ pick(x) }}
            0
        "#, impls[0], impls[1] }
    };
    for impls in [[any, for_bool], [for_bool, any]] {
        for clause in every_clause(&[tr, qr]) {
            // `Qr` gives `B` as `bool`. Two implementations of `Tr` apply to it then, so
            // neither decides: the contract provides it, and the implementation applies.
            let given = "Tr<A = [A], B = bool |-> Out = int>, ";
            expect_generic_fixed_by_impl(&program(impls, &clause, given), "R", "int");
            // Nothing provides it without that.
            let src = program(impls, &clause, "");
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

/// A recursive type that prerequisites give to a type variable has an effect of its own for
/// each row of each of its members, and one for those that a type given to the variable has
/// one member for: what the variable holds does not depend on which gave it first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_type_given_twice_holds_the_same_effects_in_any_order() {
    let program = |clause: &str, one: &str, two: &str, tag: &str| {
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait One<Self |-> Out> {{ fn one(x: Self) -> Out; }}
            trait Two<Self |-> Out> {{ fn two(x: Self) -> Out; }}
            trait Tag<Self> {{ fn tag(x: Self) -> int; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            type Flat = End | Step((() -> int ! ()), Flat);
            type Alt = End | Step((() -> int ! ()), Odd);
            type Odd = End | Step((() -> int ! fallible), Alt);
            type Both = End | Step((() -> int ! fallible), Both);
            impl<A, B> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}
            fn test<A, R>(x: A) -> R where A: One<Out = {one}>, A: Two<Out = {two}>, W<A, {tag}>: Tag, A: Pick<Out = R> {{ pick(x) }}
            0
        "# }
    };
    for clause in every_clause(&["A: One<Out = B>", "A: Two<Out = B>", "W<A, B>: Tag"]) {
        // Both give the same type: that is what `B` is.
        expect_generic_fixed_by_impl(&program(&clause, "Alt", "Alt", "Alt"), "R", "int");
        let src = program(&clause, "Alt", "Alt", "Both");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        // One gives a type whose functions are all pure, the other one where every second
        // function is fallible: the first has one member for the two of the second, so `B`
        // holds one effect, which both give to.
        for tag in ["Flat", "Alt"] {
            let src = program(&clause, "Flat", "Alt", tag);
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
        let src = program(&clause, "Flat", "Alt", "Both");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
            other => panic!("expected TraitImplEffectsMismatch, got {other:?} for {src}"),
        }
    }
}

/// An implementation decides only if no other could apply once the types that inference is
/// yet to solve are known: the answer is the same whether a type is known when the
/// application is met or after.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_decides_the_same_before_a_type_is_solved_and_after() {
    let program = |contract: &str, body: &str| {
        formatdoc! { r#"
            trait Small<Self> {{ fn s(x: Self) -> int; }}
            trait Big<Self> {{ fn b(x: Self) -> int; }}
            impl Small for [int] {{ fn s(x) {{ len(x) }} }}
            impl Big for [float] {{ fn b(x) {{ len(x) }} }}
            trait Tr<A, B |-> Out> {{ fn tr(x: A, y: B) -> Out; }}
            impl<S, T> Tr for <A = [S], B = T |-> Out = T> where [S]: Small {{ fn tr(x: [S], y: T) -> T {{ y }} }}
            impl<S> Tr for <A = [S], B = bool |-> Out = int> where [S]: Big {{ fn tr(x: [S], y: bool) -> int {{ 1 }} }}
            trait Mk<Self |-> Out> {{ fn mk(x: Self) -> Out; }}
            impl<S> Mk for <Self = [S] |-> Out = bool> {{ fn mk(x: [S]) -> bool {{ true }} }}
            fn f<A>(x: [A]) -> _ where {contract}, .. {{ {body} }}
            0
        "# }
    };
    // The second input of `tr` is known at once, known once `mk` is solved, or known after
    // the application of `tr` is met.
    let bodies = [
        "tr(x, true)",
        "let z = mk(x); tr(x, z)",
        "let h = |z| tr(x, z); h(mk(x))",
    ];
    let result_of = |contract: &str, body: &str| {
        let signature = signature(&mut TestSession::new(), &program(contract, body), "f");
        let result = signature.split(" -> ").nth(1).expect("a result type");
        result.split(" where ").next().expect("a type").to_string()
    };
    for body in bodies {
        // One implementation applies whatever the second input is.
        assert_eq!(result_of("[A]: Small", body), "bool", "{body}");
        // The other applies too for `bool`, where the contract cannot hold: neither decides.
        assert_eq!(result_of("[A]: Small, [A]: Big", body), "B", "{body}");
    }
}

/// A candidate does not apply once nothing provides one of its prerequisites whatever is
/// still given, even where another of them could be provided once a variable is: the order of
/// its prerequisites does not decide between the two.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_that_nothing_provides_decides_before_one_that_waits() {
    for clause in every_clause(&["[S]: Big", "[T]: Nada"]) {
        let src = formatdoc! { r#"
            trait Small<Self> {{ fn s(x: Self) -> int; }}
            trait Big<Self> {{ fn b(x: Self) -> int; }}
            trait Nada<Self> {{ fn nada(x: Self) -> int; }}
            impl Small for [int] {{ fn s(x) {{ len(x) }} }}
            impl Big for [float] {{ fn b(x) {{ len(x) }} }}
            trait Tr<A, B |-> Out> {{ fn tr(x: A, y: B) -> Out; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            impl<S, T> Tr for <A = [S], B = T |-> Out = T> where [S]: Small {{ fn tr(x: [S], y: T) -> T {{ y }} }}
            impl<S, T> Tr for <A = [S], B = T |-> Out = int> where {clause} {{ fn tr(x: [S], y: T) -> int {{ 1 }} }}
            impl<A, B> Pick for <Self = [A] |-> Out = int> where Tr<A = [A], B = B |-> Out = int> {{ fn pick(x: [A]) -> int {{ 1 }} }}
            fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Pick<Out = R> {{ 1 }}
            0
        "# };
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// Where another implementation could apply once a variable is given, the search tries it
/// with that variable given, and the contract then provides other applications: what it
/// finds there holds there only, whichever prerequisite asks for it first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_is_found_where_a_variable_is_given_holds_there_only() {
    for clause in every_clause(&["Tr<A = [S], B = V |-> Out = V>", "[S]: Tr2<Out = int>"]) {
        let src = formatdoc! { r#"
            trait Small<Self> {{ fn s(x: Self) -> int; }}
            trait Big<Self> {{ fn b(x: Self) -> int; }}
            impl Small for [int] {{ fn s(x) {{ len(x) }} }}
            impl Big for [float] {{ fn b(x) {{ len(x) }} }}
            trait Foo<Self> {{ fn foo(x: Self) -> int; }}
            trait Src<Self |-> Out> {{ fn src(x: Self) -> Out; }}
            trait Helper<Self |-> Out> {{ fn helper(x: Self) -> Out; }}
            trait G<Self |-> Out> {{ fn g(x: Self) -> Out; }}
            trait Tr<A, B |-> Out> {{ fn tr(x: A, y: B) -> Out; }}
            trait Tr2<Self |-> Out> {{ fn tr2(x: Self) -> Out; }}
            trait Top<A, B |-> Out> {{ fn top(x: A, y: B) -> Out; }}
            trait Outer<Self |-> Out> {{ fn outer(x: Self) -> Out; }}
            impl<T, U> G for <Self = [T] |-> Out = int> where T: Helper<Out = U>, U: Foo {{ fn g(x: [T]) -> int {{ 1 }} }}
            impl<S, T> Tr for <A = [S], B = T |-> Out = T> where [S]: Small {{ fn tr(x: [S], y: T) -> T {{ y }} }}
            impl<S> Tr for <A = [S], B = bool |-> Out = int> where [[S]]: G<Out = int>, [S]: Big {{ fn tr(x: [S], y: bool) -> int {{ 1 }} }}
            impl<S> Tr2 for <Self = [S] |-> Out = int> where [[S]]: G<Out = int> {{ fn tr2(x: [S]) -> int {{ 1 }} }}
            impl<S, V> Top for <A = [S], B = V |-> Out = int> where {clause} {{ fn top(x: [S], y: V) -> int {{ 1 }} }}
            impl<A, B, R> Outer for <Self = [A] |-> Out = (B, R)> where [A]: Small, [A]: Src<Out = B>, [A]: Helper<Out = bool>, B: Foo, Top<A = [A], B = B |-> Out = R> {{ fn outer(x: [A]) -> (B, R) {{ (src(x), top(x, src(x))) }} }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A type that a recursive type holds at two places gets effects of its own at each, as
/// elsewhere: what a type variable holds does not depend on which prerequisite gave it a
/// recursive type first, one where the two places have the same effects or one where they
/// differ.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_type_holds_effects_of_its_own_at_each_place() {
    let program = |clause: &str, tag: &str| {
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait G0<Self |-> Out> {{ fn g0(x: Self) -> Out; }}
            trait G1<Self |-> Out> {{ fn g1(x: Self) -> Out; }}
            trait Tag<Self> {{ fn tag(x: Self) -> int; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            type Same = End | Step((() -> int ! ()), (() -> int ! ()), Same);
            type Differ = End | Step((() -> int ! ()), (() -> int ! fallible), Differ);
            type Fallible = End | Step((() -> int ! fallible), (() -> int ! fallible), Fallible);
            impl<A, B> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}
            fn test<A, R>(x: A) -> R where A: G0<Out = Same>, A: G1<Out = Differ>, W<A, {tag}>: Tag, A: Pick<Out = R> {{ pick(x) }}
            0
        "# }
    };
    for clause in every_clause(&["A: G0<Out = B>", "A: G1<Out = B>", "W<A, B>: Tag"]) {
        // Each place holds what both give it: the types select the implementation, which the
        // two types that `B` cannot both be then refuse.
        let src = program(&clause, "Differ");
        match TestSession::new().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::TraitImplEffectsMismatch { .. } => {}
            other => panic!("expected TraitImplEffectsMismatch, got {other:?} for {src}"),
        }
        // No place holds more than what is given to it.
        let src = program(&clause, "Fallible");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A proof that several prerequisites rest on is built once in a state: prerequisites that
/// each need two of the level below take a time that grows with the depth, not that doubles
/// with it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_proof_that_several_rest_on_is_built_once() {
    let nested = format!("{}A{}", "[".repeat(40), "]".repeat(40));
    let src = formatdoc! { r#"
        trait D0<Self> {{ fn d0(x: Self) -> int; }}
        trait D1<Self> {{ fn d1(x: Self) -> int; }}
        impl<T> D0 for [T] where T: D0, T: D1 {{ fn d0(x: [T]) -> int {{ 1 }} }}
        impl<T> D1 for [T] where T: D0, T: D1 {{ fn d1(x: [T]) -> int {{ 1 }} }}
        trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
        impl<A> Pick for <Self = A |-> Out = int> where {nested}: D0 {{ fn pick(x: A) -> int {{ 1 }} }}
        fn test<A, R>(x: A) -> int where A: D0, A: D1, A: Pick<Out = R> {{ 1 }}
        0
    "# };
    expect_generic_fixed_by_impl(&src, "R", "int");
}

/// An implementation that could apply once a type still to be inferred is known keeps another
/// from deciding, whenever that type is inferred: a hole of the contract that a later
/// requirement fills, directly or through a nested implementation, or a determined generic.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_that_could_apply_once_a_type_is_inferred_keeps_another_from_deciding() {
    let header = indoc! { r#"
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        trait MarkI<Self> { fn mi(x: Self) -> int; }
        trait Deep<Self> { fn d(x: Self) -> int; }
        impl Small for [int] { fn s(x) { len(x) } }
        impl Big for [float] { fn b(x) { len(x) } }
        impl MarkI for int { fn mi(x) { 1 } }
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Outer<Self |-> Out> { fn outer(x: Self) -> Out; }
        impl<S> Mk for <Self = [S] |-> Out = int> { fn mk(x: [S]) -> int { 1 } }
        impl<S> Deep for [S] where [S]: Mk<Out = int> { fn d(x: [S]) -> int { 1 } }
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small { fn pick(x: [S]) -> bool { true } }
    "# };
    for other in [
        "impl<S> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Mk<Out = int> { fn pick(x: [S]) -> float { 1.0 } }",
        "impl<S, U> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Mk<Out = U>, U: MarkI { fn pick(x: [S]) -> float { 1.0 } }",
        "impl<S> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Deep { fn pick(x: [S]) -> float { 1.0 } }",
    ] {
        for contract in every_clause(&["[A]: Mk<Out = _>", "[A]: Pick<Out = R>"]) {
            let src = format!(
                "{header}{other}\nfn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, {contract} {{ 1 }}\n0"
            );
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
        for contract in every_clause(&["[A]: Mk<Out = Z>", "[A]: Pick<Out = R>"]) {
            let src = format!(
                "{header}{other}\nimpl<A, Z, R> Outer for <Self = [A] |-> Out = (Z, R)> where [A]: Small, [A]: Big, {contract} {{ fn outer(x: [A]) -> (Z, R) {{ (mk(x), pick(x)) }} }}\n0"
            );
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

/// A nested recursive type that a recursive type holds at two places has effects of its own
/// at each, whichever of the types given to a variable comes first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_nested_recursive_type_holds_effects_of_its_own_at_each_place() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait One<Self |-> Out> { fn one(x: Self) -> Out; }
        trait Two<Self |-> Out> { fn two(x: Self) -> Out; }
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        type InP = End | Step((() -> int ! ()), InP);
        type InF = End | Step((() -> int ! fallible), InF);
        type OutPP = Stop | Go(InP, InP, OutPP);
        type OutPF = Stop | Go(InP, InF, OutPF);
        type OutFF = Stop | Go(InF, InF, OutFF);
    "# };
    for clause in every_clause(&["A: One<Out = B>", "A: Two<Out = B>", "W<A, B>: Tag"]) {
        let program = |tag: &str| {
            format!(
                "{header}impl<A, B> Pick for <Self = A |-> Out = int> where {clause} {{ fn pick(x: A) -> int {{ 1 }} }}\nfn test<A, R>(x: A) -> R where A: One<Out = OutPP>, A: Two<Out = OutPF>, W<A, {tag}>: Tag, A: Pick<Out = R> {{ pick(x) }}\n0"
            )
        };
        // The second place holds a pure and a fallible effect: the evidence at those fits.
        let src = program("OutPF");
        assert!(
            matches!(
                TestSession::new().fail_compilation(&src).into_inner(),
                CompilationErrorImpl::TraitImplEffectsMismatch { .. }
            ),
            "{src}"
        );
        // The first place holds pure effects only: evidence at fallible ones there does not.
        let src = program("OutFF");
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// Requirements of the contract with the same inputs are one requirement, whichever is written
/// first: an effect that the implementation performs fits all their bounds.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_of_the_contract_with_the_same_inputs_are_one() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A, B, ! F> Pick for <Self = A |-> Out = B> where A: Perf<! O = F>, W<A, (() -> int ! F)>: Tag<Out = B> { fn pick(x: A) -> B { tag(W(x, || perf(x))) } }
    "# };
    let tags = "W<A, (() -> int ! ())>: Tag<Out = U>, W<A, (() -> int ! fallible)>: Tag<Out = V>";
    for perfs in every_clause(&["A: Perf<! O = ()>", "A: Perf<! O = fallible>"]) {
        let src = format!(
            "{header}fn test<A, U, V, R>(x: A) -> R where {perfs}, {tags}, A: Pick<Out = R> {{ pick(x) }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "U");
        let src = format!(
            "{header}fn test<A, U, V>(x: A) -> U where {perfs}, {tags}, A: Pick<Out = U> {{ pick(x) }}\n0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// Where an implementation makes two written generics one, the one that the requirement has
/// as an output is the one reported, in whatever order they are declared.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_made_the_same_as_another_is_the_output() {
    let header = indoc! { r#"
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        impl<S, T> Tr for <A = [S], B = T |-> Out = T> { fn tr(x: [S], y: T) -> T { y } }
    "# };
    for generics in ["A, B, R", "A, R, B", "R, A, B"] {
        let src = format!(
            "{header}fn test<{generics}>(x: [A], y: B) -> int where Tr<A = [A], B = B |-> Out = R> {{ 1 }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "B");
    }
}

/// A search that the nesting limit does not end gives up: prerequisites that grow in two
/// directions, or implementations of many traits that require one another, are a limit of the
/// compiler, reported as one.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn slow_a_search_without_end_is_a_limit_of_the_compiler() {
    let growing = indoc! { r#"
        struct P<A, B>(A, B)
        trait Bar<Self> { fn bar(x: Self) -> int; }
        trait Foo<Self |-> Out> { fn foo(x: Self) -> Out; }
        impl<T, U> Bar for P<T, U> where P<[U], T>: Bar, P<T, [U]>: Bar { fn bar(x: P<T, U>) -> int { 1 } }
        impl<T, U> Foo for <Self = P<T, U> |-> Out = int> where P<T, U>: Bar { fn foo(x: P<T, U>) -> int { 1 } }
        fn test<A, B, R>(x: P<A, B>) -> int where P<A, B>: Foo<Out = R> { 1 }
        0
    "# };
    let count = 9;
    let mut circles = String::new();
    for index in 0..count {
        let others = (0..count)
            .filter(|other| *other != index)
            .map(|other| format!("[T]: D{other}"))
            .join(", ");
        circles += &format!(
            "trait D{index}<Self> {{ fn d{index}(x: Self) -> int; }}\nimpl<T> D{index} for [T] where {others} {{ fn d{index}(x: [T]) -> int {{ 1 }} }}\n"
        );
    }
    circles += indoc! { r#"
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A> Pick for <Self = [A] |-> Out = int> where [A]: D0 { fn pick(x: [A]) -> int { 1 } }
        fn test<A, R>(x: [A]) -> int where [A]: Pick<Out = R> { 1 }
        0
    "# };
    for src in [growing, &circles] {
        let error = TestSession::new().fail_compilation(src).into_inner();
        assert!(
            matches!(
                error,
                CompilationErrorImpl::TraitSolverRecursionLimitExceeded { .. }
            ),
            "{error:?}\n{src}"
        );
    }
}

/// Prerequisites that ask for the same application again, with new type variables at each
/// step, return to it as those that make none do: the search ends there, whatever the order
/// of the implementations.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn prerequisites_that_make_new_variables_at_each_step_return_to_an_application() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Sre<Self |-> Out> { fn sre(x: Self) -> Out; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    let impls = [
        "impl<S, T> Tr for <A = [S], B = T |-> Out = int> where W<[S], T>: Tg<Out = int> { fn tr(x: [S], y: T) -> int { 1 } }",
        "impl<S, V, U0, U1> Tg for <Self = W<[S], V> |-> Out = int> where [S]: Sre<Out = U0>, [S]: Src<Out = U1>, Tr<A = [S], B = U0 |-> Out = int>, Tr<A = [S], B = U1 |-> Out = int> { fn tg(x: W<[S], V>) -> int { 1 } }",
        "impl<S> Pick for <Self = [S] |-> Out = bool> where Tr<A = [S], B = int |-> Out = int> { fn pick(x: [S]) -> bool { true } }",
    ];
    for contract in [
        "[A]: Pick<Out = R>",
        "[A]: Sre<Out = int>, [A]: Src<Out = int>, [A]: Pick<Out = R>",
    ] {
        let test = format!("fn test<A, R>(x: [A]) -> int where {contract} {{ 1 }}\n0");
        for src in every_order_of_items(header, &impls, &test) {
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
    let test = "fn test<A, R>(x: [A]) -> int where [A]: Pick<Out = R>, Tr<A = [A], B = int |-> Out = int> { 1 }\n0";
    for src in every_order_of_items(header, &impls, test) {
        expect_generic_fixed_by_impl(&src, "R", "bool");
    }
}

/// A type that is yet to be inferred could not be one that makes two requirements of the
/// contract the same application with different outputs: so an implementation that would need
/// it to could not apply, whichever requirement is written first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_keeps_the_requirements_of_the_contract_together() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        trait Sre<Self |-> Out> { fn sre(x: Self) -> Out; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Hd<Self |-> M> where W<Self, M>: Tg<Out = int> { fn hd(x: Self) -> M; }
        trait He<Self |-> M> where W<Self, M>: Tg<Out = bool> { fn he(x: Self) -> M; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small { fn pick(x: [S]) -> bool { true } }
        impl<S, V> Pick for <Self = [S] |-> Out = float> where [S]: Big, W<[S], V>: Tg<Out = int>, [S]: Sre<Out = V>, W<[S], bool>: Tg<Out = bool> { fn pick(x: [S]) -> float { 1.0 } }
    "# };
    for clause in every_clause(&["[A]: He<M = bool>", "[A]: Hd<M = _>"]) {
        let src = format!(
            "{header}fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, {clause}, [A]: Sre<Out = bool>, [A]: Pick<Out = R> {{ 1 }}\n0"
        );
        expect_generic_fixed_by_impl(&src, "R", "bool");
    }
}

/// What a prerequisite of an implementation that could apply gives is looked at with the
/// prerequisites of what it applies through, whatever their order: here the second `Pick`
/// could apply only if `bool` were a `MarkI`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_follows_the_prerequisites_of_what_it_applies_through() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        trait MarkI<Self> { fn mi(x: Self) -> int; }
        impl MarkI for int { fn mi(x) { 1 } }
        trait Sre<Self |-> Out> { fn sre(x: Self) -> Out; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small { fn pick(x: [S]) -> bool { true } }
    "# };
    let test = "fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, [A]: Sre<Out = bool>, [A]: Pick<Out = R> { 1 }\n0";
    for pick in every_clause(&["[S]: Sre<Out = U>", "[S]: Big", "W<[S], U>: Tg<Out = bool>"]) {
        for tg in every_clause(&["[S]: Sre<Out = U>", "V: MarkI"]) {
            let src = format!(
                "{header}impl<S, U> Pick for <Self = [S] |-> Out = float> where {pick} {{ fn pick(x: [S]) -> float {{ 1.0 }} }}\nimpl<S, V, U> Tg for <Self = W<[S], V> |-> Out = U> where {tg} {{ fn tg(x: W<[S], V>) -> U {{ sre(x.0) }} }}\n{test}"
            );
            expect_generic_fixed_by_impl(&src, "R", "bool");
        }
    }
}

/// An implementation with a generic that its inputs do not name is used once it is inferred,
/// wherever it is declared: an implementation that applies to one of its requirements may
/// give that generic a type, here `bool` to the `U` of `Tg`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_with_a_determined_generic_is_used_once_inferred() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Big<Self> { fn b(x: Self) -> int; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
    "# };
    let impls = [
        "impl<S, T> Tr for <A = [S], B = T |-> Out = bool> where W<[S], T>: Tg<Out = int> { fn tr(x: [S], y: T) -> bool { true } }",
        "impl<S, V, U> Tg for <Self = W<[S], V> |-> Out = int> where [S]: Src<Out = U>, Tr<A = [S], B = V |-> Out = U> { fn tg(x: W<[S], V>) -> int { 1 } }",
        "impl<S, U> Pick for <Self = [S] |-> Out = float> where [S]: Src<Out = U>, [S]: Big, Tr<A = [S], B = U |-> Out = U> { fn pick(x: [S]) -> float { 1.0 } }",
    ];
    let test = "fn test<A, R>(x: [A]) -> int where [A]: Big, Tr<A = [A], B = int |-> Out = int>, [A]: Src<Out = int>, [A]: Pick<Out = R> { 1 }\n0";
    for src in every_order_of_items(header, &impls, test) {
        expect_generic_fixed_by_impl(&src, "R", "float");
    }
}

/// A determined generic is what an implementation gives it where a written requirement that
/// has it in an output is an application that one applies to, in whatever order the
/// requirements are written: here `V`, once `U` is `bool`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_determined_generic_is_given_in_any_order_of_the_requirements() {
    let header = indoc! { r#"
        trait Big<Self> { fn b(x: Self) -> int; }
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S> Src for <Self = [S] |-> Out = bool> where [S]: Big { fn src(x: [S]) -> bool { true } }
        impl<S> Tr for <A = [S], B = bool |-> Out = int> where [S]: Big { fn tr(x: [S], y: bool) -> int { 1 } }
    "# };
    for clause in every_clause(&[
        "Tr<A = [S], B = bool |-> Out = int>",
        "[S]: Src<Out = U>",
        "Tr<A = [S], B = U |-> Out = V>",
    ]) {
        let src = format!(
            "{header}impl<S, U, V> Pick for <Self = [S] |-> Out = float> where {clause}, [S]: Big {{ fn pick(x: [S]) -> float {{ 1.0 }} }}\n0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// Whether the requirements of the contract could hold together is a question of types: two
/// of them that become the same application with outputs that differ by an effect only give
/// nothing more, in whatever order they are written. Here the second `Pick` could apply, so
/// neither decides.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_ends_where_outputs_differ_by_effects_only() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Hd<Self |-> M> where W<Self, M>: Tg<Out = (() -> int ! ())> { fn hd(x: Self) -> M; }
        trait He<Self |-> M> where W<Self, M>: Tg<Out = (() -> int ! fallible)> { fn he(x: Self) -> M; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small { fn pick(x: [S]) -> bool { true } }
        impl<S> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Hd<M = bool> { fn pick(x: [S]) -> float { 1.0 } }
    "# };
    for clause in every_clause(&["[A]: He<M = bool>", "[A]: Hd<M = _>"]) {
        let src = format!(
            "{header}fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, {clause}, [A]: Pick<Out = R> {{ 1 }}\n0"
        );
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// The compiler provides the representation of a type by its structure, which a type still to
/// be given may get: so an implementation that requires one of it could apply, as it could once
/// the type is written. Here the second `Pick` could, so neither decides.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_representation_of_a_type_still_to_be_given_could_be_any() {
    let header = indoc! { r#"
        struct X(int)
        trait Small<Self> { fn s(x: Self) -> int; }
        trait Big<Self> { fn b(x: Self) -> int; }
        trait Sre<Self |-> Out> { fn sre(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small { fn pick(x: [S]) -> bool { true } }
    "# };
    for clause in every_clause(&["[S]: Big", "[S]: Sre<Out = U>", "U: Repr<Is = (int,)>"]) {
        for out in ["_", "X"] {
            let src = format!(
                "{header}impl<S, U> Pick for <Self = [S] |-> Out = float> where {clause} {{ fn pick(x: [S]) -> float {{ 1.0 }} }}\nfn test<A, R>(x: [A]) -> R where [A]: Small, [A]: Big, [A]: Sre<Out = {out}>, [A]: Pick<Out = R> {{ pick(x) }}\n0"
            );
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

/// A prerequisite reads the requirements of the contract once those of one application state
/// its output effects together, in a partial clause as in a complete one: here two parents
/// imply `A: Perf` with an effect generic and a bound, which is refused whichever is written
/// first, before the implementation of `Pick` is looked for.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_reads_the_implied_requirements_of_one_application_together() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> ! O> where Self: Perf<! O = O> { fn pg(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where Self: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A, B, ! F> Pick for <Self = A |-> Out = B> where A: Perf<! O = F>, W<A, (() -> int ! F)>: Tag<Out = B> { fn pick(x: A) -> B { tag(W(x, || perf(x))) } }
    "# };
    for parents in every_clause(&["A: PG<! O = ()>", "A: PH<! O = G>"]) {
        for (out, rest) in [
            ("_", ""),
            ("_", ", .."),
            ("U", ""),
            ("U", ", .."),
            ("V", ", .."),
        ] {
            let src = format!(
                "{header}fn test<A, U, V, ! G>(x: A, u: U, v: V) -> {out} where {parents}, W<A, (() -> int ! ())>: Tag<Out = U>, W<A, (() -> int ! G)>: Tag<Out = V>, A: Pick<Out = {out}>{rest} {{ pick(x) }}\n0"
            );
            let error = TestSession::new().fail_compilation(&src).into_inner();
            assert!(
                matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
                "{src}: {error:?}"
            );
        }
    }
}

/// Requirements that inference makes the same application later state its output effects
/// together then, before a prerequisite reads them: here `PG` implies `W<A, M>: Perf` with a
/// bound and `PH` implies `W<A, int>: Perf` with an effect generic, and an implementation
/// gives `M` its type afterwards. Whichever is written first, that is refused as where the
/// clause writes `M = int`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_made_one_application_later_are_read_together() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Src<Self |-> Out> { fn so(x: Self) -> Out; }
        impl<A> Src for <Self = A |-> Out = int> { fn so(x: A) -> int { 1 } }
        trait PG<Self |-> M> where Self: Src<Out = M>, W<Self, M>: Perf<! O = ()> { fn pg(x: Self) -> M; }
        trait PH<Self |-> ! O> where W<Self, int>: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        impl<A, B, ! F> Pick for <Self = A |-> Out = B> where W<A, int>: Perf<! O = F>, W<A, (() -> int ! F)>: Tag<Out = B> { fn pick(x: A) -> B { tag(W(x, || perf(W(x, (1: int))))) } }
    "# };
    for m in ["_", "int"] {
        for parents in every_clause(&[&format!("A: PG<M = {m}>"), "A: PH<! O = G>"]) {
            for out in ["_", "U", "V"] {
                let src = format!(
                    "{header}fn test<A, U, V, ! G>(x: A, u: U, v: V) -> {out} where {parents}, W<A, (() -> int ! ())>: Tag<Out = U>, W<A, (() -> int ! G)>: Tag<Out = V>, A: Pick<Out = {out}>, .. {{ pick(x) }}\n0"
                );
                let error = TestSession::new().fail_compilation(&src).into_inner();
                assert!(
                    matches!(error, CompilationErrorImpl::InvalidEffectInclusion { .. }),
                    "{src}: {error:?}"
                );
            }
        }
    }
}

/// In a recursive group, what a function states for an application is its own: two functions
/// that write the effect of the same requirement by a generic each keep them apart, though
/// the group has one instance of its types while it is inferred.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn each_function_of_a_recursive_group_states_its_own_effects() {
    let header = indoc! { r#"
        struct W<A, B>(A, B)
        trait Tag<Self> { fn tag(x: Self) -> int; }
        trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }
        trait PG<Self |-> N ! M> where W<Self, N>: Pin<! I = ()>, W<Self, int>: Pin<! I = M>, W<Self, (() -> int ! M)>: Tag { fn pg(x: Self) -> N; }
    "# };
    let test = "fn test<A ! G>(x: A, f: () -> int ! G, n: int) -> int where A: PG<N = _ ! M = G> { if n == 0 { 1 } else { other(x, f, n - 1) } }";
    for other_effect in ["G", "H"] {
        let other = format!(
            "fn other<A ! {other_effect}>(x: A, f: () -> int ! {other_effect}, n: int) -> int where A: PG<N = _ ! M = {other_effect}> {{ if n == 0 {{ 1 }} else {{ test(x, f, n - 1) }} }}"
        );
        for src in every_order(header, &[test, &other]) {
            let mut session = TestSession::new();
            assert!(
                signature(&mut session, &src, "test").contains("M = G>"),
                "{src}"
            );
            assert!(
                signature(&mut session, &src, "other").contains(&format!("M = {other_effect}>")),
                "{src}"
            );
        }
    }
}

/// In a recursive group, an application is answered through the contract of the function that
/// it is of: each function states the output effects of its requirements in its own terms. So
/// the effect that `Wrap<T>: Do` performs in `f` is that of `f`'s `T: Do`, and in `h` that of
/// `h`'s, in whatever order the functions are written.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_function_of_a_recursive_group_reads_its_own_contract() {
    let header = indoc! { r#"
        trait Do<Self |-> ! Eff> { fn run(x: Self) -> int ! Eff; }
        struct Wrap<T>(T)
        struct P;
        impl Do for P { fn run(x: P) -> int { idiv(4, 2) } }
        impl<T, ! E> Do for <Self = Wrap<T> |-> ! Eff = E> where T: Do<! Eff = E> { fn run(x: Wrap<T>) -> int { run(x.0) } }
    "# };
    let functions = [
        "fn f<T ! E>(x: T, g: () -> int ! E, n: int) -> int where T: Do { if n > 0 { h(x, g, n - 1) } else { run(Wrap(x)) + g() } }",
        "fn h<U ! F>(x: U, g: () -> int ! F, n: int) -> int where U: Do { if n > 0 { f(x, g, n - 1) } else { run(Wrap(x)) } }",
    ];
    // Each writes the effect of its requirement, by a generic of its own or of the same name.
    for (clause_f, clause_h, h_generics) in [
        ("where T: Do<! Eff = E>", "where U: Do<! Eff = F>", "U ! F"),
        (
            "where T: Do<! Eff = E>, ..",
            "where U: Do<! Eff = F>, ..",
            "U ! F",
        ),
        ("where T: Do<! Eff = E>", "where U: Do<! Eff = E>", "U ! E"),
    ] {
        let f = format!(
            "fn f<T ! E>(x: T, n: int) -> int {clause_f} {{ if n > 0 {{ h(x, n - 1) }} else {{ run(Wrap(x)) }} }}"
        );
        let h = format!(
            "fn h<{h_generics}>(x: U, n: int) -> int {clause_h} {{ if n > 0 {{ f(x, n - 1) }} else {{ run(Wrap(x)) }} }}"
        );
        for src in every_order_of_items(header, &[&f, &h], "f(P, 1) + f(P, 0)") {
            assert_val_eq!(TestSession::new().run(&src), int(4), "{src}");
        }
    }
    for src in every_order_of_items(header, &functions, "f(P, || 1, 1) + f(P, || 1, 0)") {
        assert_val_eq!(TestSession::new().run(&src), int(5), "{src}");
        let mut session = TestSession::new();
        let f = signature(&mut session, &src, "f");
        assert!(
            f.contains("T: Do <! Eff = E>") || f.contains("T: Do < ! Eff = E>"),
            "{f}"
        );
        let mut session = TestSession::new();
        let h = signature(&mut session, &src, "h");
        assert!(
            h.contains("U: Do <! Eff = F>") || h.contains("U: Do < ! Eff = F>"),
            "{h}"
        );
    }
}

/// Functions of a recursive group that state the output effect of one application differently,
/// here through two parents, each answer an application through their own contract, in
/// whatever order they are written: the implementation gives `U` in `test` and `V` in `other`.
/// So `other` is refused where it writes `U`, and a result that both share would make `U` and
/// `V` one.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn functions_of_a_group_that_state_an_effect_differently_read_their_own() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait PG<Self |-> ! O> where Self: Perf<! O = O> { fn pg(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where Self: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A, B, ! F> Pick for <Self = A |-> Out = B> where A: Perf<! O = F>, W<A, (() -> int ! F)>: Tag<Out = B> { fn pick(x: A) -> B { tag(W(x, || perf(x))) } }
    "# };
    let function = |name: &str, other: &str, parent: &str, out: &str| {
        format!(
            "fn {name}<A, U, V, ! G>(x: A, u: U, v: V, f: () -> int ! G, n: int) -> {out} where {parent}, W<A, (() -> int ! ())>: Tag<Out = U>, W<A, (() -> int ! G)>: Tag<Out = V>, A: Pick<Out = {out}>, .. {{ if n == 0 {{ pick(x) }} else {{ {other}(x, u, v, f, n - 1) }} }}"
        )
    };
    for out in ["_", "U"] {
        let functions = [
            function("test", "other", "A: PG<! O = ()>", out),
            function("other", "test", "A: PH<! O = G>", out),
        ];
        let functions = functions.iter().map(String::as_str).collect::<Vec<_>>();
        for src in every_order_of_items(header, &functions, "0") {
            let error = TestSession::new().fail_compilation(&src).into_inner();
            let expected = match out {
                "_" => matches!(
                    error,
                    CompilationErrorImpl::InvalidGenericParams {
                        kind: InvalidGenericParamsKind::RestrictedTypeParameter { .. },
                        ..
                    }
                ),
                _ => matches!(error, CompilationErrorImpl::GenericFixedByImpl { .. }),
            };
            assert!(expected, "{src}: {error:?}");
        }
    }
    // Stated alike, here as pure by both, it is read.
    let functions = [
        function("test", "other", "A: PG<! O = ()>", "_"),
        function("other", "test", "A: PH<! O = ()>", "_"),
    ];
    let functions = functions.iter().map(String::as_str).collect::<Vec<_>>();
    for src in every_order_of_items(header, &functions, "0") {
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// A requirement that the functions of a recursive group share is answered through the
/// contract of each of them: here each gives the prerequisite of the implementation through a
/// parent of its own, and the implementation applies for both, whichever is written first.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_shared_by_a_group_is_answered_for_each_function() {
    let header = indoc! { r#"
        trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A, ! F> Pick for <Self = A |-> Out = int> where A: Perf<! O = F> { fn pick(x: A) -> int { let f = || perf(x); 11 } }
        trait PG<Self |-> ! O> where Self: Perf<! O = O> { fn pg(x: Self) -> int ! O; }
        trait PH<Self |-> ! O> where Self: Perf<! O = O> { fn ph(x: Self) -> int ! O; }
        struct P;
        impl Perf for P { fn perf(x: P) -> int { 1 } }
        impl PG for P { fn pg(x: P) -> int { 1 } }
        impl PH for P { fn ph(x: P) -> int { 1 } }
    "# };
    for (out, requirement) in [("int", "int"), ("_", "_"), ("int", "_")] {
        let function = |name: &str, other: &str, parent: &str| {
            format!(
                "fn {name}<A ! G>(x: A, f: () -> int ! G, n: int) -> {out} where {parent}, A: Pick<Out = {requirement}>, .. {{ if n == 0 {{ pick(x) }} else {{ {other}(x, f, n - 1) }} }}"
            )
        };
        let functions = [
            function("test", "other", "A: PG<! O = G>"),
            function("other", "test", "A: PH<! O = G>"),
        ];
        let functions = functions.iter().map(String::as_str).collect::<Vec<_>>();
        for src in every_order_of_items(header, &functions, "test(P, || 1, 3)") {
            assert_val_eq!(TestSession::new().run(&src), int(11), "{src}");
        }
    }
}

/// Where no implementation applies to a requirement for one function of a recursive group,
/// none decides it for the group, whatever the search can tell for the others and whichever
/// function is written first. Here the prerequisites of the implementation read each other's
/// effect through the contract of `test`, which the search cannot tell of, and `other` gives
/// none of them.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn none_applying_for_a_function_of_a_group_decides_for_all() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Source<Self |-> Out> { fn so(x: Self) -> Out; }
        trait Tag<Self |-> Out> { fn tag(x: Self) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait PG<Self> where Self: Source<Out = (() -> int ! ())>, W<Self, (() -> int ! ())>: Tag<Out = (() -> int ! fallible)> { fn pg(x: Self) -> int; }
        impl<A, ! E, F> Pick for <Self = A |-> Out = int> where A: Source<Out = (() -> int ! E)>, W<A, (() -> int ! E)>: Tag<Out = (() -> int ! F)>, W<A, (() -> int ! F)>: Tag<Out = (() -> int ! E)> { fn pick(x: A) -> int { 1 } }
    "# };
    for out in ["_", "int"] {
        let test = format!(
            "fn test<A>(x: A, n: int) -> {out} where A: PG, .. {{ if n == 0 {{ pick(x) }} else {{ other(x, n - 1) }} }}"
        );
        let other = format!(
            "fn other<A>(x: A, n: int) -> {out} {{ if n == 0 {{ pick(x) }} else {{ test(x, n - 1) }} }}"
        );
        let mut signatures = FxHashSet::default();
        for src in every_order_of_items(header, &[&test, &other], "0") {
            let mut session = TestSession::new();
            signatures.insert(["test", "other"].map(|name| signature(&mut session, &src, name)));
        }
        assert_eq!(signatures.len(), 1, "{signatures:?}");
    }
}

/// A prerequisite whose effect is not known holds if it does whatever that effect is. `E` is what
/// `Src` performs beyond `read`, which no effect says, and `Tag` holds for all.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_prerequisite_may_hold_whatever_an_effect_is() {
    for requirements in ["A: Src", "A: Src, A: Pick<Out = int>"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Tag<Self> {{}}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}

            impl<A, F> Tag for W<A, F> {{}}
            impl<A, ! E> Pick for <Self = A |-> Out = int>
            where A: Src<! O = (read, E)>, W<A, (() -> int ! E)>: Tag {{
                fn pick(x: A) -> int {{ 1 }}
            }}
            impl Src for <Self = int |-> ! O = ()> {{ fn src(x: int) -> int {{ x }} }}

            fn test<A>(x: A) -> int where {requirements} {{ pick(x) }}
            test(42)
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(1), "{src}");
    }
}

/// What `Src` performs beyond `read` has no name, but it is not `read`: what is given for `read` does
/// not provide the prerequisite, so the implementation does not apply, and `Pick` is the caller's.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn evidence_that_no_value_of_an_effect_matches_is_not_waited_for() {
    for effect in ["E", "(E, write)"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Tag<Self> {{}}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}

            impl<A, ! E> Pick for <Self = A |-> Out = int>
            where A: Src<! O = (read, E)>, W<A, (() -> int ! {effect})>: Tag {{
                fn pick(x: A) -> int {{ 1 }}
            }}
            impl<F> Tag for W<int, F> {{}}
            impl Src for <Self = int |-> ! O = ()> {{ fn src(x: int) -> int {{ x }} }}

            fn test<A>(x: A) -> int
            where A: Src, W<A, (() -> int ! read)>: Tag, A: Pick<Out = int> {{ pick(x) }}
            test(42)
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(1), "{src}");
    }
}

/// An effect that a signature declares may be any. What `Src` performs beyond `read` is then not `G`,
/// so what is given for `G` does not make the implementation apply, and `R` stays the caller's.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_declared_effect_is_not_taken_for_a_part_of_it() {
    let src = indoc! { r#"
        struct W<A, F>(A, F)
        trait Src<Self |-> ! O> { fn src(x: Self) -> int ! O; }
        trait Tag<Self> {}
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }

        impl<A, ! E> Pick for <Self = A |-> Out = int>
        where A: Src<! O = (read, E)>, W<A, (() -> int ! E)>: Tag {
            fn pick(x: A) -> int { 1 }
        }

        fn test<A, R, ! G>(x: A) -> R
        where A: Src<! O = G>, W<A, (() -> int ! G)>: Tag, A: Pick<Out = R> { pick(x) }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

/// A requirement on a declared effect that an implementation does not meet for all its values is
/// the caller's to meet, whatever the order of the requirements.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_that_a_declared_effect_is_pure_is_the_callers() {
    for requirements in [
        "A: Src<! O = G>, A: Pick<! O = ()>",
        "A: Pick<! O = ()>, A: Src<! O = G>",
    ] {
        let src = formatdoc! { r#"
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Pick<Self |-> ! O> {{ fn pick(x: Self) -> int ! O; }}

            impl<A, ! E> Pick for <Self = A |-> ! O = E> where A: Src<! O = E> {{
                fn pick(x: A) -> int {{ src(x) }}
            }}
            impl Src for <Self = int |-> ! O = ()> {{ fn src(x: int) -> int {{ x }} }}

            fn f<A, ! G>(x: A) -> int where {requirements} {{ 1 }}
            f(42)
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(1), "{src}");
        let reading = src.replace("<Self = int |-> ! O = ()>", "<Self = int |-> ! O = read>");
        TestSession::new().fail_compilation(&reading);
    }
}

/// `(read, X)` and `(read, Y)` are the same effect, but `X` and `Y` need not be. What is given for `Y`
/// does not make the implementation apply, and `R` stays the caller's.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_that_are_equal_beside_another_are_not_taken_as_equal() {
    let src = indoc! { r#"
        struct W<A, F>(A, F)
        trait Same<Self |-> Out> { fn same(x: Self) -> Out; }
        trait Src<Self |-> ! O> { fn src(x: Self) -> int ! O; }
        trait Tag<Self> {}
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait PG<Self |-> ! X> where Self: Src<! O = X>, Self: Same<Out = (() -> int ! (read,X))> { fn pg(x: Self) -> int ! X; }
        trait PH<Self |-> ! Y> where W<Self, (() -> int ! Y)>: Tag, Self: Same<Out = (() -> int ! (read,Y))> { fn ph(x: Self) -> int ! Y; }
        impl<A, ! E> Pick for <Self = A |-> Out = int>
        where A: Src<! O = E>, W<A, (() -> int ! E)>: Tag { fn pick(x: A) -> int { 1 } }
        fn test<A, R>(x: A) -> int where A: PG, A: PH, A: Pick<Out = R> { 1 }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

/// While requirements are still being followed, an effect that is empty so far may get `read` from the
/// next one. Both implementations may then apply, whatever the order of the requirements.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_effect_that_may_still_grow_does_not_rule_out_an_implementation() {
    let [tag, source] = [
        "W<[S], (() -> int ! E)>: Tg<Out = B>",
        "[S]: Source<Out = (B, C, (() -> int ! E))>",
    ];
    for requirements in [format!("{tag}, {source}"), format!("{source}, {tag}")] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Big<Self> {{}}
            trait Mark<Self> {{}}
            impl Mark for int {{}}
            trait Source<Self |-> Out> {{ fn src(x: Self) -> Out; }}
            trait Tg<Self |-> Out> {{ fn tg(x: Self) -> Out; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{ fn pick(x: [S]) -> bool {{ true }} }}
            impl<S, B, C, ! E> Pick for <Self = [S] |-> Out = float>
            where [S]: Big, C: Mark, {requirements}
            {{ fn pick(x: [S]) -> float {{ 1.0 }} }}
            fn test<A, R, U, V>(x: [A], u: U, v: V) -> int where [A]: Small, [A]: Big, [A]: Source<Out = (V, _, (() -> int ! read))>,
            W<[A], (() -> int ! ())>: Tg<Out = U>, W<[A], (() -> int ! read)>: Tg<Out = V>, [A]: Pick<Out = R> {{ 1 }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

/// `X` and `Y` are the same beside `read` through `M`, which no requirement of the implementation
/// names. It applies, so `R` is not the caller's to choose.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_are_known_as_equal_through_others() {
    let src = indoc! { r#"
        struct W<A, F>(A, F)
        trait Same<Self |-> Out> { fn same(x: Self) -> Out; }
        trait Link<Self |-> Out> { fn link(x: Self) -> Out; }
        trait Src<Self |-> ! O> { fn src(x: Self) -> int ! O; }
        trait Tag<Self> {}
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait PG<Self |-> ! X> where Self: Src<! O = X>, Self: Same<Out = (() -> int ! (read,X))> { fn pg(x: Self) -> int ! X; }
        trait PM<Self |-> ! M> where Self: Same<Out = (() -> int ! (read,M))>, Self: Link<Out = (() -> int ! (read,M))> { fn pm(x: Self) -> int ! M; }
        trait PH<Self |-> ! Y> where W<Self, (() -> int ! (read,Y))>: Tag, Self: Link<Out = (() -> int ! (read,Y))> { fn ph(x: Self) -> int ! Y; }
        impl<A, ! E> Pick for <Self = A |-> Out = int>
        where A: Src<! O = E>, W<A, (() -> int ! (read,E))>: Tag { fn pick(x: A) -> int { 1 } }
        fn test<A, R>(x: A) -> int where A: PG, A: PM, A: PH, A: Pick<Out = R> { 1 }
        0
    "# };
    expect_generic_fixed_by_impl(src, "R", "int");
}

/// `(read, X)` and `(read, Y)` are the same effect, so both requirements of `Tag` are of one
/// application, and what it performs fits both bounds: it is pure. The implementation then applies,
/// whatever the order of the requirements.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_with_inputs_that_are_known_as_equal_are_one() {
    for order in ["A: PG, A: PH", "A: PH, A: PG"] {
        for bound in ["()", "read"] {
            let src = formatdoc! { r#"
                struct W<A, F>(A, F)
                trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
                trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
                trait Tag<Self |-> ! O> {{ fn tag(x: Self) -> int ! O; }}
                trait End<Self> {{}}
                trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
                trait PG<Self |-> ! X> where Self: Src<! O = X>, W<Self, (() -> int ! (read,X))>: Tag<! O = {bound}>, W<Self, (() -> int ! ())>: End, Self: Same<Out = (() -> int ! (read,X))> {{ fn pg(x: Self) -> int ! X; }}
                trait PH<Self |-> ! Y> where W<Self, (() -> int ! (read,Y))>: Tag<! O = write>, Self: Same<Out = (() -> int ! (read,Y))> {{ fn ph(x: Self) -> int ! Y; }}
                impl<A, ! E, F> Pick for <Self = A |-> Out = int>
                where A: Src<! O = E>, W<A, (() -> int ! (read,E))>: Tag<! O = F>, W<A, (() -> int ! F)>: End {{ fn pick(x: A) -> int {{ 1 }} }}
                fn test<A, R>(x: A) -> int where {order}, A: Pick<Out = R> {{ 1 }}
                0
            "# };
            expect_generic_fixed_by_impl(&src, "R", "int");
        }
    }
}

/// None of the effects of the prerequisite can be `read`. Each is looked at apart, so there can be
/// many.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_that_do_not_depend_on_one_another_are_compared_apart() {
    let src = indoc! { r#"
        struct W<A, F>(A, F)
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Tag<Self> {}
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        impl<A, ! E0, E1, E2, E3, E4, E5, E6, E7> Pick for <Self = A |-> Out = int>
        where A: Src<Out = ((() -> int ! (read,E0)), (() -> int ! (read,E1)), (() -> int ! (read,E2)), (() -> int ! (read,E3)), (() -> int ! (read,E4)), (() -> int ! (read,E5)), (() -> int ! (read,E6)), (() -> int ! (read,E7)))>, W<A, ((() -> int ! E0), (() -> int ! E1), (() -> int ! E2), (() -> int ! E3), (() -> int ! E4), (() -> int ! E5), (() -> int ! E6), (() -> int ! E7))>: Tag { fn pick(x: A) -> int { 1 } }
        fn test<A, R, ! X0, X1, X2, X3, X4, X5, X6, X7>(x: A) -> int where A: Src<Out = ((() -> int ! X0), (() -> int ! X1), (() -> int ! X2), (() -> int ! X3), (() -> int ! X4), (() -> int ! X5), (() -> int ! X6), (() -> int ! X7))>, W<A, ((() -> int ! read), (() -> int ! read), (() -> int ! read), (() -> int ! read), (() -> int ! read), (() -> int ! read), (() -> int ! read), (() -> int ! read))>: Tag, A: Pick<Out = R> { 1 }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

/// The two requirements of `Tag` are of one application and state the same effect for it, though they
/// write it differently: nothing about it is open.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn requirements_that_state_the_same_effect_differently_are_settled() {
    let rows = [["(read,X)", "(read,Y)", "(read,E)"], ["read"; 3]];
    for (order, [x, y, e]) in ["A: PG, A: PH", "A: PH, A: PG"]
        .into_iter()
        .cartesian_product(rows)
    {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Tag<Self |-> ! O> {{ fn tag(x: Self) -> int ! O; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            trait PG<Self |-> ! X> where Self: Src<! O = X>, W<Self, (() -> int ! {x})>: Tag<! O = (read,X)>, Self: Same<Out = (() -> int ! (read,X))> {{ fn pg(x: Self) -> int ! X; }}
            trait PH<Self |-> ! Y> where W<Self, (() -> int ! {y})>: Tag<! O = (read,Y)>, Self: Same<Out = (() -> int ! (read,Y))> {{ fn ph(x: Self) -> int ! Y; }}
            impl<A, ! E, F> Pick for <Self = A |-> Out = int>
            where A: Src<! O = E>, W<A, (() -> int ! {e})>: Tag<! O = F> {{ fn pick(x: A) -> int {{ 1 }} }}
            fn test<A, R>(x: A) -> int where {order}, A: Pick<Out = R> {{ 1 }}
            0
        "# };
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// The two requirements on `Tag` are one, as `Same` gives `(read, X)` and `(read, Y)`: `Tag` performs
/// `Y`, which is pure.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_of_requirements_that_are_known_as_one_are_combined() {
    for order in ["A: PG, A: PH", "A: PH, A: PG"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
            trait Tag<Self |-> ! O> {{ fn tag(x: Self) -> int ! O; }}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            trait PG<Self |-> ! X> where W<Self, (() -> int ! (read,X))>: Tag<! O = ()>, Self: Same<Out = (() -> int ! (read,X))> {{ fn pg(x: Self) -> int ! X; }}
            trait PH<Self |-> ! Y> where W<Self, (() -> int ! (read,Y))>: Tag<! O = Y>, Self: Same<Out = (() -> int ! (read,Y))> {{ fn ph(x: Self) -> int ! Y; }}
            impl<A, B, ! F> Pick for <Self = A |-> Out = int>
            where A: Same<Out = B>, W<A, B>: Tag<! O = F> {{ fn pick(x: A) -> int {{ 1 }} }}
            fn test<A>(x: A) -> int where {order}, A: Pick<Out = int> {{ 1 }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0));
    }
}

/// As above, but `Tag` gives a type that holds the effect.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn output_types_of_requirements_that_are_known_as_one_are_equal() {
    for order in ["A: PG, A: PH", "A: PH, A: PG"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
            trait End<Self> {{}}
            trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
            trait PG<Self |-> ! X> where Self: Src<! O = X>, W<Self, (() -> int ! (read,X))>: Tag<Out = (() -> int ! ())>, W<Self, (() -> int ! ())>: End, Self: Same<Out = (() -> int ! (read,X))> {{ fn pg(x: Self) -> int ! X; }}
            trait PH<Self |-> ! Y> where W<Self, (() -> int ! (read,Y))>: Tag<Out = (() -> int ! Y)>, Self: Same<Out = (() -> int ! (read,Y))> {{ fn ph(x: Self) -> int ! Y; }}
            impl<A, ! E, F> Pick for <Self = A |-> Out = int>
            where A: Src<! O = E>, W<A, (() -> int ! (read,E))>: Tag<Out = (() -> int ! F)>, W<A, (() -> int ! F)>: End {{ fn pick(x: A) -> int {{ 1 }} }}
            fn test<A, R>(x: A) -> int where {order}, A: Pick<Out = R> {{ 1 }}
            0
        "# };
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

/// The code calls `tag` with one of the two forms of an input, whichever the requirement has.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn code_uses_a_requirement_whose_inputs_are_known_as_equal() {
    for order in ["A: PG, A: PH", "A: PH, A: PG"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
            trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
            trait PG<Self |-> ! X> where W<Self, (() -> int ! (read,X))>: Tag<Out = int>, Self: Same<Out = (() -> int ! (read,X))> {{ fn pg(x: Self) -> int ! X; }}
            trait PH<Self |-> ! Y> where Self: Same<Out = (() -> int ! (read,Y))> {{ fn ph(x: Self) -> int ! Y; }}
            fn seven() -> int {{ 7 }}
            impl Same for <Self = int |-> Out = (() -> int ! read)> {{ fn same(x: int) -> (() -> int ! read) {{ seven }} }}
            impl PG for <Self = int |-> ! X = ()> {{ fn pg(x: int) -> int {{ x }} }}
            impl PH for <Self = int |-> ! Y = ()> {{ fn ph(x: int) -> int {{ x }} }}
            impl<! E> Tag for <Self = W<int, (() -> int ! E)> |-> Out = int> {{ fn tag(x: W<int, (() -> int ! E)>) -> int {{ x.0 + 2 }} }}
            fn run<A>(x: A) -> int where {order} {{ tag(W(x, same(x))) }}
            run(20)
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(22));
    }
}

/// Each effect of the prerequisite is `G` without `read`: they share `G`, but none depends on
/// another.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_that_share_a_declared_one_are_compared_apart() {
    const COUNT: usize = 14;
    let list = |of: &dyn Fn(usize) -> String| (0..COUNT).map(of).join(", ");
    let [effects, given] = ["", "read,"].map(|read| {
        let row = |index| match read {
            "" => format!("(() -> int ! E{index})"),
            _ => format!("(() -> int ! ({read}E{index}))"),
        };
        list(&row)
    });
    let names = list(&|index| format!("E{index}"));
    let declared = list(&|_| "(() -> int ! G)".to_owned());
    let reads = list(&|_| "(() -> int ! read)".to_owned());
    let src = formatdoc! { r#"
        struct W<A, F>(A, F)
        trait Src<Self |-> Out> {{ fn src(x: Self) -> Out; }}
        trait Tag<Self> {{}}
        trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
        impl<A, ! {names}> Pick for <Self = A |-> Out = int>
        where A: Src<Out = ({given})>, W<A, ({effects})>: Tag {{ fn pick(x: A) -> int {{ 1 }} }}
        fn test<A, R, ! G>(x: A) -> int where A: Src<Out = ({declared})>, W<A, ({reads})>: Tag, A: Pick<Out = R> {{ 1 }}
        0
    "# };
    assert_val_eq!(TestSession::new().run(&src), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_candidate_that_makes_two_requirements_one_gives_them_one_output() {
    // The candidate for `float` needs `C` to be `int`. Both `Tag` then have the same inputs, as both
    // rows are what `Same` gives, so it applies only if they state the same output.
    for order in ["[A]: PG<C = _>, [A]: PH", "[A]: PH, [A]: PG<C = _>"] {
        let src = |out| {
            formatdoc! { r#"
                struct W<A, F>(A, F)
                trait Small<Self> {{}}
                trait Big<Self> {{}}
                trait Source<Self |-> Out> {{ fn src(x: Self) -> Out; }}
                trait Tag<Self |-> Out> {{ fn tag(x: Self) -> Out; }}
                trait Same<Self |-> Out> {{ fn same(x: Self) -> Out; }}
                trait Pick<Self |-> Out> {{ fn pick(x: Self) -> Out; }}
                trait PG<Self |-> C, ! X> where Self: Source<Out = C>, Self: Same<Out = (() -> int ! (read, X))>, W<C, (() -> int ! (read, X))>: Tag<Out = int> {{ fn pg(x: Self) -> C ! X; }}
                trait PH<Self |-> ! Y> where Self: Same<Out = (() -> int ! (read, Y))>, W<int, (() -> int ! (read, Y))>: Tag<Out = {out}> {{ fn ph(x: Self) -> int ! Y; }}
                impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{ fn pick(x: [S]) -> bool {{ true }} }}
                impl<S> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Source<Out = int> {{ fn pick(x: [S]) -> float {{ 1.0 }} }}
                fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, {order}, [A]: Pick<Out = R> {{ 1 }}
                0
            "# }
        };
        expect_generic_fixed_by_impl(&src("bool"), "R", "bool");
        assert_val_eq!(TestSession::new().run(&src("int")), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn equal_applications_make_others_equal_however_long_the_chain() {
    // Each link makes the inputs of the next equal, without a change to how they are written.
    const LINKS: usize = 12;
    let src = |last: &str, reversed: bool| {
        let mids = (0..LINKS)
            .map(|link| format!("trait Mid{link}<Self |-> Out> {{}}\n"))
            .collect::<String>();
        let requirements =
            |name: &str, last: &str| {
                let row = |link| format!("(() -> int ! (read, {name}{link}))");
                let mut stated = vec![format!("Self: Same<Out = {}>", row(0))];
                stated.extend((0..LINKS).map(|link| {
                    format!("W<Self, {}>: Mid{link}<Out = {}>", row(link), row(link + 1))
                }));
                stated.push(format!(
                    "W<Self, {}>: Tag<Out = (() -> int ! {last})>",
                    row(LINKS)
                ));
                if reversed {
                    stated.reverse();
                }
                let effects = (0..=LINKS).map(|link| format!("{name}{link}")).join(", ");
                format!(
                    "trait P{name}<Self |-> ! {effects}> where {} {{}}\n",
                    stated.join(", ")
                )
            };
        format!(
            "struct W<A, F>(A, F)\n\
             trait Same<Self |-> Out> {{}}\n\
             trait Tag<Self |-> Out> {{}}\n\
             {mids}{}{}\
             fn test<A>(x: A) -> int where A: PX, A: PY {{ 1 }}\n\
             0",
            requirements("X", "()"),
            requirements("Y", last),
        )
    };
    for reversed in [false, true] {
        TestSession::new()
            .fail_compilation(&src("read", reversed))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Read), no_effects());
        assert_val_eq!(TestSession::new().run(&src("()", reversed)), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_impl_that_applies_can_make_another_one_apply_in_any_order() {
    // Each impl tells that two effects are equal, which no requirement shows, and with which the
    // next impl applies.
    const LINKS: usize = 9;
    let links = |line: &dyn Fn(usize) -> String| (0..LINKS).map(line).collect::<Vec<_>>();
    let row = |name: &str, link: usize| format!("(() -> int ! (read, {name}{link}))");
    let traits = links(&|link| {
        format!(
            "trait Src{link}<Self |-> Out> {{}}\n\
             trait Mid{link}<Self |-> Out> {{}}\n\
             trait Guard{link}<Self> {{}}\n"
        )
    });
    let impls = links(&|link| match link.checked_sub(1) {
        None => "impl<A, B> Mid0 for <Self = A |-> Out = B> where A: Src0<Out = B> {}\n".into(),
        Some(before) => format!(
            "impl<A, B, C> Mid{link} for <Self = A |-> Out = B> \
             where A: Src{link}<Out = B>, A: Src{before}<Out = C>, W<A, C>: Guard{before} {{}}\n"
        ),
    });
    let sources = links(&|link| format!("Self: Src{link}<Out = {}>", row("X", link)));
    let guards = links(&|link| format!("W<Self, {}>: Guard{link}", row("Y", link)));
    let effects = |name: &str| (0..LINKS).map(|link| format!("{name}{link}")).join(", ");
    for reversed in [false, true] {
        let mut mids = links(&|link| format!("Self: Mid{link}<Out = {}>", row("Y", link)));
        if reversed {
            mids.reverse();
        }
        let last = LINKS - 1;
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Pick<Self |-> Out> {{}}
            {traits}{impls}
            impl<A, C> Pick for <Self = A |-> Out = int> where A: Src{last}<Out = C>, W<A, C>: Guard{last} {{}}
            trait PG<Self |-> ! {xs}> where {sources} {{}}
            trait PH<Self |-> ! {ys}> where {mids}, {guards} {{}}
            fn test<A, R>(x: A) -> int where A: PG, A: PH, A: Pick<Out = R> {{ 1 }}
            0
        "#,
            traits = traits.concat(),
            impls = impls.concat(),
            xs = effects("X"),
            ys = effects("Y"),
            sources = sources.join(", "),
            mids = mids.join(", "),
            guards = guards.join(", "),
        };
        expect_generic_fixed_by_impl(&src, "R", "int");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_candidate_that_makes_requirements_differ_only_by_effects_gives_them_one_structure() {
    // The candidate for `float` needs `C` to be `int`. The inputs of both `Tag` then differ only by
    // effects, so one implementation gives both outputs.
    let src = |first, second| {
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Big<Self> {{}}
            trait Source<Self |-> Out> {{}}
            trait Tag<Self |-> Out> {{}}
            trait PG<Self |-> C> where Self: Source<Out = C>, W<(Self, C), (() -> int ! read)>: Tag<Out = {first}>, W<(Self, int), (() -> int ! write)>: Tag<Out = {second}> {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S> Pick for <Self = [S] |-> Out = float> where [S]: Big, [S]: Source<Out = int> {{}}
            fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, [A]: PG<C = _>, [A]: Pick<Out = R> {{ 1 }}
            0
        "# }
    };
    expect_generic_fixed_by_impl(&src("int", "bool"), "R", "bool");
    for (first, second) in [("int", "int"), ("(() -> int ! ())", "(() -> int ! read)")] {
        assert_val_eq!(TestSession::new().run(&src(first, second)), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_that_are_known_as_equal_take_their_bounds_together() {
    // Both `Same` have one output, so `(read, X)` and `(read, Y)` are equal: each of `Src` and `Tag`
    // performs at most what the bounds of both allow.
    let src = |requirements: &str, src_bound: &str, tag_bound: &str| {
        formatdoc! { r#"
            trait Same<Self |-> Out> {{}}
            trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
            trait Tag<Self |-> ! O> {{ fn tag(x: Self) -> int ! O; }}
            trait PG<Self |-> ! X> where Self: Src<! O = (read, X)>, Self: Same<Out = (() -> int ! (read, X))> {{}}
            trait PH<Self |-> ! Y> where Self: Tag<! O = (read, Y)>, Self: Same<Out = (() -> int ! (read, Y))> {{}}
            fn test<A>(x: A) -> int where {requirements}, A: Src<! O = {src_bound}>, A: Tag<! O = {tag_bound}> {{ tag(x) }}
            impl Same for <Self = int |-> Out = (() -> int ! read)> {{}}
            impl Src for <Self = int |-> ! O = ()> {{ fn src(x: int) -> int {{ x }} }}
            impl Tag for <Self = int |-> ! O = ()> {{ fn tag(x: int) -> int {{ x }} }}
            impl PG for <Self = int |-> ! X = read> {{}}
            impl PH for <Self = int |-> ! Y = read> {{}}
            test(17)
        "# }
    };
    for requirements in ["A: PG, A: PH", "A: PH, A: PG"] {
        for (src_bound, tag_bound) in [
            ("read", "(read, write)"),
            ("(read, write)", "read"),
            ("(read, write)", "(read, fallible)"),
        ] {
            let src = src(requirements, src_bound, tag_bound);
            assert_val_eq!(TestSession::new().run(&src), int(17));
        }
        TestSession::new()
            .fail_compilation(&src(requirements, "()", "read"))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Read), no_effects());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_prerequisites_closes_when_a_type_variable_carries_the_effects() {
    // `P` and `Q` require each other and have outputs, so no implementation of either applies, and
    // only the candidate for `bool` is left. Each time round, binding `A` or `F` to the function
    // gives its effect a new variable.
    let src = |function: &str, out: &str| {
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait P<Self |-> Out> {{}}
            trait Q<Self |-> Out> {{}}
            trait Pick<Self |-> Out> {{}}
            trait Small<Self> {{}}
            trait Big<Self> {{}}
            impl<A, F> P for <Self = W<A, F> |-> Out = int> where W<A, F>: Q<Out = int> {{}}
            impl<A, F> Q for <Self = W<A, F> |-> Out = int> where W<A, F>: P<Out = int> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S> Pick for <Self = [S] |-> Out = int> where [S]: Big, W<S, {function}>: P<Out = int> {{}}
            fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Big, [A]: Pick<Out = {out}> {{ 1 }}
            0
        "# }
    };
    for function in [
        "(() -> int)",
        "(() -> int ! read)",
        "((S) -> int ! (read, write))",
    ] {
        // `R` is not used where the output is written.
        let written = src(function, "bool").replace("<A, R>", "<A>");
        assert_val_eq!(TestSession::new().run(&written), int(0));
        expect_generic_fixed_by_impl(&src(function, "R"), "R", "bool");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_prerequisites_closes_when_each_round_makes_a_new_type() {
    // As above, where each time round makes a `C`, which `Src` gives, before or after the circle is
    // entered: until then the application is another instance, and then the same.
    let src = |prerequisites: &str, given: &str, out: &str| {
        formatdoc! { r#"
            struct W<A, B, F>(A, B, F)
            trait Src<Self |-> Out> {{}}
            trait P<Self |-> Out> {{}}
            trait Pick<Self |-> Out> {{}}
            trait Small<Self> {{}}
            trait Big<Self> {{}}
            impl<A, B, C, F> P for <Self = W<A, B, F> |-> Out = int> where {prerequisites} {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S> Pick for <Self = [S] |-> Out = int> where [S]: Big, W<S, int, (() -> int ! read)>: P<Out = int> {{}}
            fn test<A, R>(x: [A]) -> int where [A]: Src<Out = {given}>, [A]: Small, [A]: Big, [A]: Pick<Out = {out}> {{ 1 }}
            0
        "# }
    };
    for prerequisites in [
        "W<A, C, F>: P<Out = int>, [A]: Src<Out = C>",
        "[A]: Src<Out = C>, W<A, C, F>: P<Out = int>",
    ] {
        for given in ["int", "(() -> int ! write)"] {
            let written = src(prerequisites, given, "bool").replace("<A, R>", "<A>");
            assert_val_eq!(TestSession::new().run(&written), int(0));
            expect_generic_fixed_by_impl(&src(prerequisites, given, "R"), "R", "bool");
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effects_do_not_tell_whether_another_implementation_could_apply() {
    // The `int` implementation asks for `Bridge` with `read`, for which the contract gives `U`, which
    // is not `Good`, and the `float` one with `write`, for which it gives `V`, which is. Both could
    // apply: an implementation is selected with all effects ignored.
    let by_read = "impl<S, C, ! E> Pick for <Self = [S] |-> Out = int> where [S]: S1<Out = (() -> int ! E)>, [S]: S3<Out = C>, W<[S], (() -> int ! E)>: Bridge, C: Mark {}";
    let by_write = "impl<S, C, ! E> Pick for <Self = [S] |-> Out = float> where [S]: S2<Out = (() -> int ! E)>, [S]: S3<Out = C>, W<[S], (() -> int ! E)>: Bridge, C: Mark {}";
    let src = |impls: &[&str]| {
        let impls = impls.join("\n");
        formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Mark<Self> {{}}
            impl Mark for int {{}}
            trait S1<Self |-> Out> {{}}
            trait S2<Self |-> Out> {{}}
            trait S3<Self |-> Out> {{}}
            trait Good<Self> {{}}
            trait Tg<Self |-> Out> {{}}
            trait Bridge<Self> {{}}
            trait Pick<Self |-> Out> {{}}
            impl<A, F, B> Bridge for W<A, F> where W<A, F>: Tg<Out = B>, B: Good {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            {impls}
            fn test<A, R, U, V>(x: [A], u: U, v: V) -> int
            where
                [A]: Small,
                [A]: S1<Out = (() -> int ! read)>,
                [A]: S2<Out = (() -> int ! write)>,
                [A]: S3<Out = _>,
                W<[A], (() -> int ! read)>: Tg<Out = U>,
                W<[A], (() -> int ! write)>: Tg<Out = V>,
                V: Good,
                [A]: Pick<Out = R>
            {{ 1 }}
            0
        "# }
    };
    for impls in [
        &[by_read][..],
        &[by_write],
        &[by_read, by_write],
        &[by_write, by_read],
    ] {
        assert_val_eq!(TestSession::new().run(&src(impls)), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_does_not_depend_on_which_effect_is_known_first() {
    // `Choose` gives `V`, which the contract gives for `write` only. The `int` implementation could
    // apply whatever `Source` gives, whichever of its prerequisites is looked at first.
    let prerequisites = [
        "[S]: Choose<Out = B>",
        "[S]: Source<Out = (() -> int ! E)>",
        "W<[S], (() -> int ! E)>: Tg<Out = B>",
    ];
    for prerequisites in prerequisites.iter().permutations(prerequisites.len()) {
        let prerequisites = prerequisites.into_iter().join(", ");
        let src = |given: &str| {
            formatdoc! { r#"
                struct W<A, F>(A, F)
                trait Small<Self> {{}}
                trait Choose<Self |-> Out> {{}}
                trait Source<Self |-> Out> {{}}
                trait Tg<Self |-> Out> {{}}
                trait Pick<Self |-> Out> {{}}
                impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
                impl<S, B, ! E> Pick for <Self = [S] |-> Out = int> where {prerequisites} {{}}
                fn test<A, R, U, V>(x: [A], u: U, v: V) -> int
                where
                    [A]: Small,
                    [A]: Choose<Out = V>,
                    [A]: Source<Out = (() -> int ! {given})>,
                    W<[A], (() -> int ! read)>: Tg<Out = U>,
                    W<[A], (() -> int ! write)>: Tg<Out = V>,
                    [A]: Pick<Out = R>
                {{ 1 }}
                0
            "# }
        };
        for given in ["read", "write"] {
            assert_val_eq!(TestSession::new().run(&src(given)), int(0));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_with_the_inputs_does_not_hide_another_that_could_get_them() {
    // `Hd` hides the input of a second `Tg` requirement. If it is `int`, that one gives `V` as asked,
    // where the one which has `int` already gives `U`.
    let prerequisites = [
        "[S]: Choose<Out = B>",
        "W<[S], int, (() -> int ! write)>: Tg<Out = B>",
        "[S]: Hd<M = int, T = B>",
    ];
    for prerequisites in prerequisites.iter().permutations(prerequisites.len()) {
        let prerequisites = prerequisites.into_iter().join(", ");
        for hidden in ["_", "int"] {
            let src = formatdoc! { r#"
                struct W<A, D, F>(A, D, F)
                trait Small<Self> {{}}
                trait Choose<Self |-> Out> {{}}
                trait Tg<Self |-> Out> {{}}
                trait Hd<Self |-> M, T> where W<Self, M, (() -> int ! write)>: Tg<Out = T> {{}}
                trait Pick<Self |-> Out> {{}}
                impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
                impl<S, B> Pick for <Self = [S] |-> Out = int> where {prerequisites} {{}}
                fn test<A, R, U, V>(x: [A], u: U, v: V) -> int
                where
                    [A]: Small,
                    [A]: Choose<Out = V>,
                    [A]: Hd<M = {hidden}, T = V>,
                    W<[A], int, (() -> int ! read)>: Tg<Out = U>,
                    [A]: Pick<Out = R>
                {{ 1 }}
                0
            "# };
            assert_val_eq!(TestSession::new().run(&src), int(0));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_says_nothing_of_another_effect_than_its_own() {
    // One implementation gives `Tg` for every function, and its output can differ with the effect. So
    // that the contract has it give `U` for `read` does not prevent it from giving `V` for `write`.
    for hidden in ["_", "int"] {
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Mark<Self> {{}}
            impl Mark for int {{}}
            trait Hidden<Self |-> Out> {{}}
            trait Choose<Self |-> Out> {{}}
            trait Src<Self |-> Out> {{}}
            trait Tg<Self |-> Out> {{}}
            impl<A, F, O> Tg for <Self = W<A, F> |-> Out = O> where W<A, F>: Src<Out = O> {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S, B, C> Pick for <Self = [S] |-> Out = int>
            where
                [S]: Choose<Out = B>,
                W<S, (() -> int ! write)>: Tg<Out = B>,
                [S]: Hidden<Out = C>,
                C: Mark
            {{}}
            fn test<A, R, U, V>(x: [A], u: U, v: V) -> int
            where
                [A]: Small,
                [A]: Choose<Out = V>,
                [A]: Hidden<Out = {hidden}>,
                W<A, (() -> int ! read)>: Src<Out = U>,
                W<A, (() -> int ! write)>: Src<Out = V>,
                W<A, (() -> int ! read)>: Tg<Out = U>,
                [A]: Pick<Out = R>
            {{ 1 }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_prerequisites_closes_when_each_round_has_its_own_effect() {
    // Each time round, the effect comes from the output of another prerequisite. As `P` has an
    // output, the circle does not hold, so the `int` implementation cannot apply.
    let prerequisites = ["[A]: Src<! O = E>", "W<A, (() -> int ! E)>: Q<Out = int>"];
    for prerequisites in prerequisites.iter().permutations(prerequisites.len()) {
        let prerequisites = prerequisites.into_iter().join(", ");
        let src = |given: &str, output: &str| {
            formatdoc! { r#"
                struct W<A, F>(A, F)
                trait Src<Self |-> ! O> {{ fn src(x: Self) -> int ! O; }}
                trait P<Self |-> Out> {{}}
                trait Q<Self |-> Out> {{}}
                trait Small<Self> {{}}
                trait Big<Self> {{}}
                impl<A, F, ! E> P for <Self = W<A, F> |-> Out = int> where {prerequisites} {{}}
                impl<A> Q for <Self = A |-> Out = int> where A: P<Out = int> {{}}
                trait Pick<Self |-> Out> {{}}
                impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
                impl<S> Pick for <Self = [S] |-> Out = int>
                where [S]: Big, W<S, (() -> int ! read)>: P<Out = int> {{}}
                fn test<A{given}>(x: [A]) -> int
                where [A]: Src<! O = read>, [A]: Small, [A]: Big, [A]: Pick<Out = {output}> {{ 1 }}
                0
            "# }
        };
        assert_val_eq!(TestSession::new().run(&src("", "bool")), int(0));
        expect_generic_fixed_by_impl(&src(", R", "R"), "R", "bool");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_prerequisites_does_not_depend_on_their_order() {
    // `P` asks for `Q` at the `[Y]` that `H` gives: for `[bool]`, `Q` needs `H` to give `[int]`, and
    // for `[int]`, `[bool]`. So nothing provides `P`. With independent variables in place of `Y`, it
    // would look the same as the application that it is a prerequisite of.
    let prerequisites = [
        "[A]: H<Out = [Y]>",
        "W<A, [Y]>: P",
        "W<A, X>: Mark",
        "W<A, X>: Q",
    ];
    for prerequisites in prerequisites.iter().permutations(prerequisites.len()) {
        let prerequisites = prerequisites.into_iter().join(", ");
        let src = formatdoc! { r#"
            struct W<A, X>(A, X)
            trait Small<Self> {{}}
            trait Mark<Self> {{}}
            impl<A, Z> Mark for W<A, [Z]> {{}}
            trait H<Self |-> Out> {{}}
            trait Q<Self> {{}}
            impl<A> Q for W<A, [bool]> where [A]: H<Out = [int]> {{}}
            impl<A> Q for W<A, [int]> where [A]: H<Out = [bool]> {{}}
            trait P<Self> {{}}
            impl<A, X, Y> P for W<A, X> where {prerequisites} {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S, X> Pick for <Self = [S] |-> Out = int> where W<S, X>: P, S: Repr<Is = X> {{}}
            fn test<A, R>(x: [A]) -> int where [A]: H<Out = _>, [A]: Small, [A]: Pick<Out = R> {{ 1 }}
            0
        "# };
        expect_generic_fixed_by_impl(&src, "R", "bool");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_does_not_depend_on_which_implementation_is_looked_at_first() {
    // Both alternatives ask for `Bridge`, one with `read` and one with `write`. The contract gives
    // `Tg` for `read`, and for what `Hd` hides.
    let by_read = "impl<S, D, B> Pick for <Self = [S] |-> Out = int> where [S]: Hd<M = (() -> int ! read), D = D, T = B>, [S]: Bridge {}";
    let by_write = "impl<S, D, B> Pick for <Self = [S] |-> Out = float> where [S]: Hd<M = (() -> int ! write), D = D, T = B>, [S]: Bridge {}";
    for impls in [[by_read, by_write], [by_write, by_read]] {
        let impls = impls.join("\n");
        let src = formatdoc! { r#"
            struct W<A, D, F>(A, D, F)
            trait Small<Self> {{}}
            trait Tg<Self |-> Out> {{}}
            trait Hd<Self |-> M, D, T> where W<Self, D, M>: Tg<Out = T> {{}}
            trait Bridge<Self> {{}}
            impl<A, F, B> Bridge for [A] where [A]: Hd<M = F, D = int, T = B> {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            {impls}
            fn test<A, R, U, V>(x: [A], u: U, v: V) -> int
            where
                [A]: Small,
                [A]: Hd<M = _, D = _, T = V>,
                W<[A], int, (() -> int ! read)>: Tg<Out = U>,
                [A]: Pick<Out = R>
            {{ 1 }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0));
    }
    // `Bridge` can hold for the second part of what `Src` gives, and not for the first.
    let first = "impl<S, B, C> Pick for <Self = [S] |-> Out = int> where [S]: Src<Out = (B, C)>, W<[S], B>: Bridge {}";
    let second = "impl<S, B, C> Pick for <Self = [S] |-> Out = float> where [S]: Src<Out = (B, C)>, W<[S], C>: Bridge {}";
    for impls in [[first, second], [second, first]] {
        let impls = impls.join("\n");
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Src<Self |-> Out> {{}}
            trait Mark<Self> {{}}
            impl Mark for bool {{}}
            trait Bridge<Self> {{}}
            impl<A, X> Bridge for W<A, X> where A: Src<Out = (int, bool)>, X: Mark {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            {impls}
            fn test<A, R>(x: [A]) -> int where [A]: Small, [A]: Src<Out = _>, [A]: Pick<Out = R> {{ 1 }}
            0
        "# };
        assert_val_eq!(TestSession::new().run(&src), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_followed_implementation_gives_what_the_contract_does() {
    // `Source` asks for what `Get` gives, and then gives an effect for which the contract has `Tg`
    // give `bool`. So the `int` implementation cannot apply, though one of `Tg` gives `int`.
    let prerequisites = [
        "W<[S], D>: Source<Out = (() -> int ! E)>",
        "W<[S], (() -> int ! E)>: Tg<Out = int>",
        "[S]: Get<Out = D>",
    ];
    for prerequisites in prerequisites.iter().permutations(prerequisites.len()) {
        let prerequisites = prerequisites.into_iter().join(", ");
        let src = formatdoc! { r#"
            struct W<A, F>(A, F)
            trait Small<Self> {{}}
            trait Get<Self |-> Out> {{}}
            trait Source<Self |-> Out> {{}}
            trait Tg<Self |-> Out> {{}}
            trait Mark<Self> {{}}
            impl Mark for int {{}}
            trait Src<Self |-> Out> {{}}
            impl<A, F, C> Tg for <Self = W<A, F> |-> Out = int> where A: Src<Out = C>, C: Mark {{}}
            trait Pick<Self |-> Out> {{}}
            impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
            impl<S, D, ! E> Pick for <Self = [S] |-> Out = int> where {prerequisites} {{}}
            fn test<A, R>(x: [A]) -> int
            where
                [A]: Small,
                [A]: Src<Out = _>,
                [A]: Get<Out = int>,
                W<[A], int>: Source<Out = (() -> int ! read)>,
                W<[A], (() -> int ! read)>: Tg<Out = bool>,
                [A]: Pick<Out = R>
            {{ 1 }}
            0
        "# };
        expect_generic_fixed_by_impl(&src, "R", "bool");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_input_found_to_be_a_function_can_differ_by_its_effect() {
    // `Bridge` asks for `Tg` at what `Ch` and `Dh` give: functions, which is known only once their
    // outputs are related. The contract gives `Tg` for `read` and for `write`.
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Small<Self> {}
        trait Ch<Self |-> Out> {}
        trait Dh<Self |-> Out> {}
        trait First<Self |-> Out> {}
        trait Second<Self |-> Out> {}
        trait Tg<Self |-> Out> {}
        trait Bridge<Self> {}
        trait Pick<Self |-> Out> {}
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {}
        impl<S, X, Y, B, C> Bridge for [S]
        where
            S: Ch<Out = X>,
            S: Dh<Out = Y>,
            S: First<Out = B>,
            S: Second<Out = C>,
            W<S, X>: Tg<Out = B>,
            W<S, Y>: Tg<Out = C>
        {}
    "# };
    let user = indoc! { r#"
        fn test<A, R, U, V>(x: A, u: U, v: V) -> int
        where
            [A]: Small,
            A: Ch<Out = (() -> int ! read)>,
            A: Dh<Out = _>,
            A: First<Out = U>,
            A: Second<Out = V>,
            W<A, (() -> int ! read)>: Tg<Out = U>,
            W<A, (() -> int ! write)>: Tg<Out = V>,
            [A]: Pick<Out = R>
        { 1 }
        0
    "# };
    let by_read = "impl<S> Pick for <Self = [S] |-> Out = int> where S: Dh<Out = (() -> int ! read)>, [S]: Bridge {}";
    let by_write = "impl<S> Pick for <Self = [S] |-> Out = float> where S: Dh<Out = (() -> int ! write)>, [S]: Bridge {}";
    for impls in [
        vec![by_read],
        vec![by_read, by_write],
        vec![by_write, by_read],
    ] {
        let src = format!("{header}{}\n{user}", impls.join("\n"));
        assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_of_the_contract_can_end_an_apparent_circle() {
    // `Tg` for `write` asks for `Tg` for `read`, which the contract gives.
    let src = indoc! { r#"
        struct W<A, B>(A, B)
        trait Small<Self> {}
        trait P<Self> {}
        trait Ch<Self |-> Out> {}
        trait Dh<Self |-> Out> {}
        trait Tg<Self |-> Out> {}
        trait Th<Self |-> Out> {}
        trait Pick<Self |-> Out> {}
        impl<A, B, C, D> Tg for <Self = W<A, B> |-> Out = C>
        where W<A, B>: Th<Out = C>, W<A, (() -> int ! read)>: Tg<Out = D> {}
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {}
        impl<S, C> Pick for <Self = [S] |-> Out = int>
        where W<S, int>: P, S: Ch<Out = C>, W<S, (() -> int ! write)>: Tg<Out = C>, S: Dh<Out = int> {}
        fn test<A, R, U, V>(x: A, u: U, v: V) -> int
        where
            W<A, (() -> int ! write)>: Th<Out = V>,
            A: Ch<Out = V>,
            A: Dh<Out = _>,
            W<A, int>: P,
            W<A, (() -> int ! read)>: Tg<Out = U>,
            [A]: Small,
            [A]: Pick<Out = R>
        { 1 }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_is_not_reused_where_it_would_be_met_again() {
    // Looking for `P` giving `int` meets `P` giving `bool` for another instance of its input, and
    // stops there. Looking for the latter on its own finds that nothing provides it. It is asked for
    // directly, or through `H`.
    for asked in ["W<A, T, Y>: P<Out = bool>", "W<A, T, Y>: H"] {
        let to_int = "impl<S, T, X> Pick for <Self = [(S, T)] |-> Out = int> where [(S, T)]: Big, W<S, T, X>: P<Out = int>, S: Repr<Is = X> {}";
        let to_float = format!(
            "impl<A, T, Y> Pick for <Self = [(A, T)] |-> Out = float> where [(A, T)]: Big, {asked}, A: Repr<Is = Y> {{}}"
        );
        for impls in [[to_int, &to_float], [&to_float, to_int]] {
            let impls = impls.join("\n");
            let src = formatdoc! { r#"
                struct W<A, T, X>(A, T, X)
                trait Small<Self> {{}}
                trait Big<Self> {{}}
                trait H<Self> {{}}
                trait P<Self |-> Out> {{}}
                trait Pick<Self |-> Out> {{}}
                impl<A, T, Z> H for W<A, T, Z> where W<A, T, Z>: P<Out = bool> {{}}
                impl<A, T, X, Y> P for <Self = W<A, T, X> |-> Out = int> where T: Repr<Is = Y>, {asked} {{}}
                impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
                {impls}
                fn test<A, T, R>(x: [(A, T)]) -> int
                where [(A, T)]: Small, [(A, T)]: Big, [(A, T)]: Pick<Out = R>
                {{ 1 }}
                0
            "# };
            assert_val_eq!(TestSession::new().run(&src), int(0), "{src}");
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_application_met_again_for_another_output_is_no_circle() {
    // `Tg` for `write` must give `V`. It is given through `Th`, which asks for `Tg` for `read`, which
    // gives `U`, through what the contract says of `Th`.
    let src = indoc! { r#"
        struct W<A, B>(A, B)
        trait Small<Self> {}
        trait P<Self> {}
        trait Dh<Self |-> Out> {}
        trait Tg<Self |-> Out> {}
        trait Th<Self |-> Out> {}
        trait Src<Self> {}
        trait Pick<Self |-> Out> {}
        impl<A, B, C> Tg for <Self = W<A, B> |-> Out = C> where W<A, B>: Th<Out = C> {}
        impl<U, V, B> Th for <Self = W<(U, V), B> |-> Out = V>
        where W<(U, V), B>: Src, W<(U, V), (() -> int ! read)>: Tg<Out = U> {}
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {}
        impl<U, V> Pick for <Self = [(U, V)] |-> Out = int>
        where [(U, V)]: P, W<(U, V), (() -> int ! write)>: Tg<Out = V>, [(U, V)]: Dh<Out = int> {}
        fn test<R, U, V>(u: U, v: V) -> int
        where
            W<(U, V), (() -> int ! write)>: Src,
            [(U, V)]: Dh<Out = _>,
            [(U, V)]: P,
            W<(U, V), (() -> int ! read)>: Th<Out = U>,
            [(U, V)]: Small,
            [(U, V)]: Pick<Out = R>
        { 1 }
        0
    "# };
    assert_val_eq!(TestSession::new().run(src), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_could_apply_is_reused_on_every_path_that_it_does_not_depend_on() {
    // Each level asks for the same three applications of the next one, so there are 3^9 paths, and
    // nothing on a path is met again.
    let levels = 9;
    let src = formatdoc! { r#"
        struct W<A, N, T, X>(A, N, T, X)
        trait Small<Self> {{}}
        trait Big<Self> {{}}
        trait Guard<Self> {{}}
        trait Step<Self> {{}}
        trait Pick<Self |-> Out> {{}}
        impl<A, T, X> Step for W<A, int, T, X> {{}}
        impl<A, N, T, Y> Step for W<A, [N], T, int>
        where [A]: Guard, A: Repr<Is = Y>, W<A, N, int, Y>: Step, W<A, N, bool, Y>: Step, W<A, N, float, Y>: Step {{}}
        impl<A, N, T, Y> Step for W<A, [N], T, bool>
        where [A]: Guard, A: Repr<Is = Y>, W<A, N, int, Y>: Step, W<A, N, bool, Y>: Step, W<A, N, float, Y>: Step {{}}
        impl<S> Pick for <Self = [S] |-> Out = bool> where [S]: Small {{}}
        impl<S, X> Pick for <Self = [S] |-> Out = int>
        where [S]: Big, S: Repr<Is = X>, W<S, {open}int{close}, int, X>: Step {{}}
        fn test<A, R>(x: A) -> int where [A]: Guard, [A]: Small, [A]: Big, [A]: Pick<Out = R> {{ 1 }}
        0
    "#, open = "[".repeat(levels), close = "]".repeat(levels) };
    assert_val_eq!(TestSession::new().run(&src), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reaching_the_nesting_limit_does_not_depend_on_the_order_of_prerequisites() {
    // Looking for `Gate` on its own ends just before the limit, and through `Far` just after.
    let last = 126;
    let chain = (0..=last)
        .map(|n| format!("trait L{n}<Self> {{}}"))
        .chain((0..last).map(|n| format!("impl<A> L{n} for [A] where [A]: L{} {{}}", n + 1)))
        .join("\n");
    let is_limit_reached = |prerequisites: &str| {
        let src = formatdoc! { r#"
            struct W<A, X>(A, X)
            trait Small<Self> {{}}
            trait Big<Self> {{}}
            trait Hd<Self |-> Out> {{}}
            trait Gate<Self> {{}}
            trait Far<Self> {{}}
            trait Pick<Self |-> Out> {{}}
            {chain}
            impl<A, X> Gate for W<A, X> where [A]: Small {{}}
            impl<A> Gate for W<A, int> where [A]: Big, [A]: L0 {{}}
            impl<A, X> Far for W<A, X> where W<A, X>: Gate {{}}
            impl<S, X> Pick for <Self = [S] |-> Out = bool> where S: Hd<Out = X>, {prerequisites} {{}}
            fn test<A>(x: A) -> int where [A]: Small, [A]: Big, A: Hd<Out = _>, [A]: Pick<Out = bool> {{ 1 }}
            0
        "# };
        TestSession::new().try_compile_and_run(&src).is_err()
    };
    assert_eq!(
        is_limit_reached("W<S, X>: Gate, W<S, X>: Far"),
        is_limit_reached("W<S, X>: Far, W<S, X>: Gate"),
    );
}
