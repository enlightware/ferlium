// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ustr::ustr;

use ferlium::compiler::error::{
    CompilationErrorImpl, InvalidSubscriptUseKind, MutabilityMustBeContext, MutabilityMustBeWhat,
    SourceFailureKind,
};
use ferlium::hir::value::Value;
use ferlium::types::r#type::ArgumentId;
use ferlium::{Compiler, Path, hir::interpreter::eval_function};
use test_log::test;

use indoc::indoc;

use crate::harness::{TestSession, float, int, signature, test_compiler_session, variant_0};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_never_returning_callable_local_widens_to_what_is_written() {
    let mut session = TestSession::new();
    let source = indoc! { "
        fn diverge() { loop {} }
        let mut f = diverge;
        f = || 41;
        f() + 1
    " };
    assert_val_eq!(session.run(source), int(42));
    // Through a part of the local as well.
    let source = indoc! { "
        fn diverge() { loop {} }
        let mut t = (diverge, 1);
        t.0 = || 41;
        t.0() + t.1
    " };
    assert_val_eq!(session.run(source), int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_argument_gives_its_type_to_a_callable_local() {
    for call in ["replace(callback)", "let f = replace; f(callback)"] {
        let source = format!(
            "fn diverge() {{ loop {{}} }}
             fn answer() -> int {{ 42 }}
             fn replace(callback: &mut (() -> int)) {{ callback = answer; }}
             let mut callback = diverge;
             {call}; callback() + 1"
        );
        assert_val_eq!(TestSession::new().run(&source), int(43));
    }
    // The local is then of that type for every use.
    let source = "fn diverge() { loop {} }
         fn replace(callback: &mut (() -> int)) { callback = || 42; }
         let mut callback = diverge;
         replace(callback);
         let after: () -> bool = callback;
         after()";
    assert!(matches!(
        TestSession::new().fail_compilation(source).into_inner(),
        CompilationErrorImpl::TypeMismatch { .. }
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_local_keeps_its_shape_and_widens_its_callables() {
    let prelude = "fn pure_fn(x: int) -> int { x + 1 }
         fn failing(x: int) -> int { idiv(10, x) }
         fn swap(a: &mut int, b: &mut int) { let t = a; a = b; b = t }
         fn bump(x: &mut int) -> int { x += 1; x + 1 }
         struct P { x: int, y: int }";
    for (body, expected) in [
        // A callable of another effect is written to the whole local, or to a part of it.
        ("let mut t = (pure_fn, 1); t = (failing, 2); t.0(2)", 5),
        (
            "let r = { pair: (pure_fn, 1) }; let mut t = r.pair; t = (failing, 2); t.0(2)",
            5,
        ),
        (
            "let mut t = { f: pure_fn, n: 1 }; t.n = 4; t.f = failing; t.f(t.n)",
            2,
        ),
        (
            "let mut fs = [pure_fn]; fs[0] = failing; array_append(fs, pure_fn); fs[0](5)",
            2,
        ),
        // The local is read as the type that it ends with.
        (
            "let mut t = (pure_fn, 1); t = (failing, 2); let u: ((int) -> int, int) = t; u.0(5)",
            2,
        ),
        // Whether an argument is mutable widens too, in whatever order.
        (
            "let mut x = 1; let mut f = pure_fn; f = bump; f(x) * 10 + x",
            32,
        ),
        (
            "let mut x = 1; let mut f = bump; f = pure_fn; f(x) * 10 + x",
            21,
        ),
        // Its shape is known at once, so its parts are distinct places.
        (
            "let mut t = (pure_fn, 1, 2); swap(t.1, t.2); t.1 * 10 + t.2",
            21,
        ),
        (
            "let mut t = (pure_fn, P { x: 1, y: 2 }); swap(t.1.x, t.1.y); t.1.x * 10 + t.1.y",
            21,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // What is not callable does not widen, and functions with no common type do not fit.
    for body in [
        "let mut t = (pure_fn, 1); t = (failing, true); 0",
        "let mut f = pure_fn; f = |x| true; 0",
        "let mut f = pure_fn; f = || 1; 0",
        "let x = 1; let mut f = pure_fn; f = bump; f(x)",
    ] {
        let source = format!("{prelude}\n{body}");
        TestSession::new().fail_compilation(&source);
    }
    // A use that asks for less than what was written is rejected.
    let source =
        format!("{prelude}\nlet mut f = pure_fn; f = failing; let g: (int) -> int ! () = f; 0");
    assert!(matches!(
        TestSession::new().fail_compilation(&source).into_inner(),
        CompilationErrorImpl::InvalidEffectInclusion { .. }
    ));
}

/// A function value of known type tells how each argument is passed, as a function called by
/// its name does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_function_value_of_known_type_tells_how_its_arguments_are_passed() {
    let prelude = "fn bump(c: &mut int) { c += 1 }
         fn pair(a: int, b: int) -> int { a * 10 + b }
         struct P { a: int, b: int }
         subscript P.number(self) -> int { ref { self.a } mut { self.b } }";
    for (body, expected) in [
        // A part of a mutable place is a mutable argument.
        ("let mut p = (0, 5); let g = bump; g(p.1); p.1", 6),
        ("let mut xs = [1, 2]; let g = bump; g(xs[1]); xs[1]", 3),
        // The member of a subscript is the one that the parameter asks for.
        (
            "let mut p = P { a: 3, b: 7 }; let g = bump; g(p.number); p.a * 10 + p.b",
            38,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let g = pair; g(p.number, p.number)",
            33,
        ),
        // A mutable variable is read by a parameter that takes a value.
        ("let mut q = 1; let g = pair; g(q, q)", 11),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // A literal is no mutable place, of whatever type it is.
    for body in [
        "let p = (0, 5); let g = bump; g(p.1)",
        "let g = bump; g(1)",
        "fn flip(c: &mut bool) { c = false } let g = flip; g(true)",
        "fn flip(c: &mut bool) { c = false } flip(true)",
    ] {
        let source = format!("{prelude}\n{body}");
        assert!(matches!(
            TestSession::new().fail_compilation(&source).into_inner(),
            CompilationErrorImpl::MutabilityMustBe { .. }
        ));
    }
}

/// A callee whose type is not known where it is called takes each argument by value unless
/// something requires it mutable: a function written to it that mutates, its own body for a
/// lambda, or an annotation. What the argument is does not decide.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_callee_of_unknown_type_takes_a_value_unless_required_mutable() {
    let prelude = "fn bump(c: &mut int) { c += 1 }
         fn read(c: int) { () }
         fn pair(a: int, b: int) -> int { a * 10 + b }
         fn both(a: int, b: &mut int) -> int { b += 1; a }";
    for (body, expected) in [
        // Nothing in `forward` requires `g` to mutate, even with a mutable argument.
        (
            "fn forward(g, p: &mut int) { g(p) } let mut x = 1; forward(read, x); x",
            1,
        ),
        (
            "fn forward(g: (&mut int) -> (), p: &mut int) { g(p) }
             let mut x = 1; forward(bump, x); x",
            2,
        ),
        ("fn twice(g) { let mut q = 1; g(q, q) } twice(pair)", 11),
        // A mutable local is called as what is written to it makes it, in whatever order.
        ("let mut x = 1; let mut f = read; f = bump; f(x); x", 2),
        (
            "let mut x = 1; let mut f = bump; f(x); f = read; f(x); x",
            2,
        ),
        ("let mut p = (0, 5); let mut g = bump; g(p.1); p.1", 6),
        ("let mut xs = [1, 2]; let mut g = bump; g(xs[1]); xs[1]", 3),
        ("let mut q = 1; let mut g = pair; g(q, q)", 11),
        // A lambda takes its parameter as its body uses it.
        ("let mut p = (0, 5); let g = |c| { c += 1 }; g(p.1); p.1", 6),
        // An argument taken by value is snapshotted before another one writes its place.
        ("let mut q = 1; let mut g = both; g(q, q) * 10 + q", 12),
        (
            "let mut q = 1; let g = |a, b| { b += 1; a }; g(q, q) * 10 + q",
            12,
        ),
        // A write to the callable within one of its arguments counts.
        (
            "let mut x = 1; let xs = [1]; let mut f = read; let mut sink = read;
             sink(xs[{ f = bump; 0 }]); f(x); x",
            2,
        ),
        // The reducer of a fold may update its accumulator in place, or only read it.
        ("fold([1, 2, 3], 0, |acc, x| { acc += x; acc })", 6),
        ("fold([1, 2, 3], 0, |acc, x| acc + x)", 6),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // What mutates does not fit a callee that takes a value, and no value is a mutable place,
    // in whatever order the callable is written.
    for body in [
        "fn forward(g, p: &mut int) { g(p) } let mut x = 1; forward(bump, x)",
        "let mut g = read; g = bump; g(1)",
        "let mut g = bump; g = read; g(1)",
        "let p = (0, 5); let mut g = read; g = bump; g(p.1)",
        "let p = (0, 5); let mut g = bump; g = read; g(p.1)",
    ] {
        let source = format!("{prelude}\n{body}");
        assert!(matches!(
            TestSession::new().fail_compilation(&source).into_inner(),
            CompilationErrorImpl::MutabilityMustBe { .. }
        ));
    }
    // Two mutable arguments on one place overlap, for a lambda as for a named function.
    let source = "let mut q = [1, 2]; let g = |a, b| { a += 1; b += 1 }; g(q[0], q[0])";
    assert!(matches!(
        TestSession::new().fail_compilation(source).into_inner(),
        CompilationErrorImpl::MutablePathsOverlap { .. }
    ));
}

/// How a callee takes an argument can decide a type, and that type how another callee takes
/// its own. A mode is by value only once nothing that waits can decide it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mode_is_by_value_only_once_nothing_can_decide_it() {
    // `choose_cb` gives a writer for a function that takes a value, and a reader for one that
    // mutates.
    let prelude = "fn rd(x: int) -> int { x }
         fn wr(x: &mut int) -> int { x += 1; x }
         struct Holder<F>(F)
         trait Choose<Self |-> Out> { fn choose_cb(s: Self) -> Out; }
         impl<! E> Choose for <Self = Holder<((int) -> int ! E)> |-> Out = (&mut int) -> int> {
             fn choose_cb(s: Holder<((int) -> int ! E)>) -> (&mut int) -> int { wr }
         }
         impl<! E> Choose for <Self = Holder<((&mut int) -> int ! E)> |-> Out = (int) -> int> {
             fn choose_cb(s: Holder<((&mut int) -> int ! E)>) -> (int) -> int { rd }
         }";
    let cycle = |g: &str, h: &str| {
        format!(
            "let mut g{g} = rd; let mut h{h} = rd;
             let a = |x| g(x); let b = |x| h(x);
             g = choose_cb(Holder(b)); h = choose_cb(Holder(a));
             let mut x = 3; let mut y = 3; g(x); h(y); x * 10 + y"
        )
    };
    let writer = ": (&mut int) -> int";
    for (body, expected) in [
        // One mode decides another, in the order of the dependency.
        (
            "let mut gate = wr; let forward = |x| gate(x);
             let chosen = choose_cb(Holder(forward)); let mut q = 3; chosen(q); q"
                .to_string(),
            3,
        ),
        (
            "let mut gate = rd; let forward = |x| gate(x);
             let chosen = choose_cb(Holder(forward)); let mut q = 3; chosen(q); q"
                .to_string(),
            4,
        ),
        // A mode that nothing decides is by value, and only then the one that depends on it.
        (
            "let forward = |x| rd(x); let chosen = choose_cb(Holder(forward));
             let mut q = 3; chosen(q); q"
                .to_string(),
            4,
        ),
        // Two modes that only decide each other: an annotation on either decides.
        (cycle("", writer), 34),
        (cycle(writer, ""), 43),
        (cycle(writer, writer), 33),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // The same when the output comes from the `where` clause of an impl whose head does not
    // look at the mode.
    let outer = "struct Wrapped<F>(F)
         trait Outer<Self |-> Out> { fn outer(w: Self) -> Out; }
         impl<F, O> Outer for <Self = Wrapped<F> |-> Out = O> where Holder<F>: Choose<Out = O> {
             fn outer(w: Wrapped<F>) -> O { choose_cb(Holder(w.0)) }
         }";
    for (gate, expected) in [("wr", 3), ("rd", 4)] {
        let source = format!(
            "{prelude}\n{outer}
             let mut gate = {gate}; let forward = |x| gate(x);
             let chosen = outer(Wrapped(forward)); let mut q = 3; chosen(q); q"
        );
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // Without an annotation, both are by value, which the writers that this selects do not fit.
    // The error tells that an annotation decides.
    let source = format!("{prelude}\n{}", cycle("", ""));
    assert!(matches!(
        TestSession::new().fail_compilation(&source).into_inner(),
        CompilationErrorImpl::MutabilityMustBe {
            by_default: true,
            ..
        }
    ));
    // It does not when the argument itself is no mutable place.
    let source = format!("{prelude}\nlet mut g = rd; g = wr; g(1)");
    assert!(matches!(
        TestSession::new().fail_compilation(&source).into_inner(),
        CompilationErrorImpl::MutabilityMustBe {
            by_default: false,
            ..
        }
    ));

    // An impl that does not look at the mode is selected while the mode is open: here the
    // write to `g` then decides it.
    let source = "fn rd(x: int) -> int { x }
         fn wr(x: &mut int) -> int { x += 1; x }
         struct Holder<F>(F)
         trait Choose<Self |-> Out> { fn choose_cb(s: Self) -> Out; }
         impl<F> Choose for <Self = Holder<F> |-> Out = (&mut int) -> int> {
             fn choose_cb(s: Holder<F>) -> (&mut int) -> int { wr }
         }
         let mut g = rd; let forward = |x| g(x); g = choose_cb(Holder(forward));
         let mut q = 3; g(q); q";
    assert_val_eq!(TestSession::new().run(source), int(4));

    // A default decides a callee through two applications that follow each other.
    let prelude = "fn rd(x: int) -> int { x }
         fn wr(x: &mut int) -> int { x += 1; x }
         struct Holder<F>(F)
         trait Tag<Self |-> Out> { fn tag(h: Self) -> Out; }
         impl<! E> Tag for <Self = Holder<((int) -> int ! E)> |-> Out = int> {
             fn tag(h: Holder<((int) -> int ! E)>) -> int { 0 }
         }
         impl<! E> Tag for <Self = Holder<((&mut int) -> int ! E)> |-> Out = bool> {
             fn tag(h: Holder<((&mut int) -> int ! E)>) -> bool { true }
         }
         trait Pick<Self |-> Out> { fn pick(s: Self) -> Out; }
         impl Pick for <Self = int |-> Out = (&mut int) -> int> {
             fn pick(s: int) -> (&mut int) -> int { wr }
         }
         impl Pick for <Self = bool |-> Out = (int) -> int> {
             fn pick(s: bool) -> (int) -> int { rd }
         }";
    for (gate, g) in [("", ""), (": (int) -> int", ""), ("", writer)] {
        let source = format!(
            "{prelude}
             fn test(gate{gate}) -> int {{
                 let forward = |x| gate(x);
                 let mut g{g} = rd;
                 g = pick(tag(Holder(forward)));
                 let mut q = 3; g(q); q
             }}
             test(rd)"
        );
        assert_val_eq!(TestSession::new().run(&source), int(4));
    }
}

/// A snapshot of an argument needs `Value`, and whether there is one depends on how the callee
/// takes its arguments and on what they are.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_for_a_snapshot_follows_the_modes_of_the_callee() {
    let source = "fn same<T>(f: (T, T) -> (), x: T) { f(x, x) }
         fn mixed<T>(f: (T, &mut T) -> (), x: &mut T) { f(x, x) }
         fn apart<T>(f: (T, &mut T) -> (), x: T, y: &mut T) { f(x, y) }
         // The same through a mutable local, whose modes are known only once types are solved.
         fn late_same<T>(f: (T, T) -> (), x: &mut T) { let mut g = f; g(x, x) }
         fn late_mixed<T>(f: (T, &mut T) -> (), x: &mut T) { let mut g = f; g(x, x) }
         fn late_apart<T>(f: (T, &mut T) -> (), x: T, y: &mut T) { let mut g = f; g(x, y) }";
    let mut session = TestSession::new();
    for (name, snapshot) in [
        ("same", false),
        ("mixed", true),
        ("apart", false),
        ("late_same", false),
        ("late_mixed", true),
        ("late_apart", false),
    ] {
        let signature = signature(&mut session, source, name);
        assert_eq!(signature.contains("T: Value"), snapshot, "{signature}");
    }
}

/// An assignment in a later argument writes what an earlier argument reads, so the earlier one is a
/// snapshot that needs `Value`, whether the assignment writes the whole place, a part of it, or
/// sits in another assignment's value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_assignment_in_a_later_argument_asks_value_for_the_snapshot() {
    for (argument, result) in [
        ("{ x = (x.0, (3, 0)); 0 }", (1, 3)),
        ("{ x.1.0 = 3; 0 }", (1, 3)),
        ("{ x.1.0 += 2; 0 }", (1, 3)),
        ("{ let mut y = 0; y = { x.1.0 = 3; 4 }; y }", (5, 3)),
    ] {
        let source = format!(
            "fn g(a, n: int) -> int {{ a.1.0 + n }}
             pub fn f(x) -> int {{ g(x, {argument}) }}
             let mut p = ([1], (1, 2));
             (f(p), p.1.0)"
        );
        let mut session = TestSession::new();
        let signature = signature(&mut session, &source, "f");
        assert!(signature.contains("Value"), "{argument}: {signature}");
        // `g` reads `x` as it was before the later argument wrote it.
        let mut session = TestSession::new();
        assert_val_eq!(
            session.run(&source),
            int_tuple!(result.0, result.1),
            "{argument}"
        );
    }
}

/// An assignment in a later argument writes only its destination, read as lowering reads it, so an
/// earlier argument that it does not reach needs no snapshot and no `Value`: through a member that
/// yields, of a temporary receiver or a part of one, through a subscript whose argument modes are
/// known late, through a destination that a block sets up, and when the right-hand side
/// diverges before a destination input can write.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_assignment_in_a_later_argument_asks_no_value_elsewhere() {
    let cell = "subscript cell(v: &mut int) -> int { mut { let mut n = v; yield n; v = n } }";
    let late = "subscript late(v: &mut int, w: int) -> int { mut { v } }";
    let temporary = "subscript logged(v: int, log: &mut int) -> int {
                         mut { let mut n = v; yield n; log = n }
                     }
                     fn mk() -> int { 1 }
                     fn pair() -> (int, int) { (1, 2) }";
    let setup = "subscript setup(v: &mut int, w: bool, u: &mut int) -> int {
                     mut { let mut n = v; yield n; v = n }
                 }
                 subscript view(v: &mut int) -> int { mut { return v } }";
    for (subscripts, body, result) in [
        (cell, "let mut z = y.0; g(x, { z->[cell] = 3; 0 })", 0),
        (cell, "let mut z = y; g(x, { z.0->[cell] = 3; 0 })", 0),
        (cell, "let mut z = y.0; g(x, { z->[cell] += 1; 0 })", 0),
        (
            late,
            "let mut z = 0;
             let w = (1, 2);
             let c = if true { late } else { late };
             g(x, { z->[c](w.0) = 3; 0 })",
            0,
        ),
        (
            setup,
            "let mut z = 0; let mut w = 1; g(x, { z->[setup](not true, w->[view]) = 3; 0 })",
            0,
        ),
        (
            temporary,
            "let mut log = 0; g(x, { mk()->[logged](log) = 3; log })",
            3,
        ),
        (
            temporary,
            "let mut log = 0; g(x, { mk()->[logged](log) += 2; log })",
            3,
        ),
        (
            temporary,
            "let mut log = 0; let c = logged; g(x, { pair().0->[c](log) = 3; log })",
            3,
        ),
        (
            "",
            "let mut a = [1];
             g(x, if y.1 == 0 { a[{ x.1 = true; 0 }] = { return 3 } } else { 9 })",
            9,
        ),
    ] {
        let source = format!(
            "{subscripts}
             fn g(a, n: int) -> int {{ n }}
             pub fn f(x, y: (int, int)) -> int {{ {body} }}
             let mut x = ([1], false);
             f(x, (2, 3))"
        );
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, &source, "f");
        assert!(!signature.contains("Value"), "{body}: {signature}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(result), "{body}");
    }
}

/// A mode that is known late decides `Value` beyond the arguments of its own call: for a call
/// around it, whose earlier argument it may write, and for a local that reads its argument.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mode_known_late_decides_the_value_that_others_need() {
    // `sink` reads `x` before `g(x)` can write it, so it needs a snapshot if `g` mutates.
    for (callback, snapshot) in [("(&mut T) -> int", true), ("(T) -> int", false)] {
        let source = format!(
            "fn sink<T>(x: T, n: int) -> int {{ n }}
             fn outer<T>(f: {callback}, x: &mut T) -> int {{
                 let mut g = f;
                 sink(x, g(x))
             }}"
        );
        let signature = signature(&mut TestSession::new(), &source, "outer");
        assert_eq!(signature.contains("T: Value"), snapshot, "{signature}");
    }
    // `y` can alias `x` once `g` is known to take `x` by value.
    let source = "fn observe<T>(y: T) -> int { 0 }
         fn demo<T>(g, x) -> int {
             let y: T = x;
             let n: int = g(x);
             n + observe(y)
         }";
    let signature = signature(&mut TestSession::new(), source, "demo");
    assert!(!signature.contains("Value"), "{signature}");
}

/// The member of a subscript on the way to an argument is the one that the callee's parameter
/// asks for, also when how the callee takes the argument is known only once types are solved.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_member_follows_a_mode_known_late() {
    // `number` reads `a` and updates `b`; `value` tells both.
    let prelude = "fn bump(c: &mut int) { c += 1 }
         fn show(v: int) -> int { v }
         fn both(a: int, b: &mut int) -> int { b += 1; a }
         struct P { a: int, b: int }
         subscript P.number(self) -> int { ref { self.a } mut { self.b } }
         subscript P.only_mut(self) -> int { mut { self.b } }
         subscript P.only_ref(self) -> int { ref { self.a } }
         fn value(p: P) -> int { p.a * 10 + p.b }";
    for (body, expected) in [
        // The body of a lambda decides.
        (
            "let mut p = P { a: 3, b: 7 }; let g = |c| { c += 1 }; g(p.number); value(p)",
            38,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let g = |c| c + 1; g(p.number) * 100 + value(p)",
            437,
        ),
        // What is written to a mutable local decides, before the call or after it.
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = bump; g(p.number); value(p)",
            38,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = show; g(p.number) * 100 + value(p)",
            337,
        ),
        // A later write makes `g` take a mutable place: the `mut` member is taken, which
        // `show` reads.
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = show; let n = g(p.only_mut);
             g = |c| { c += 1; c }; n * 100 + value(p)",
            737,
        ),
        // A parameter that nothing requires to mutate takes a value.
        (
            "fn apply(g, p) { g(p.number) } apply(show, P { a: 3, b: 7 })",
            3,
        ),
        // Each argument has its own member, and a read is done before a later one writes.
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = both; g(p.number, p.number) * 100 + value(p)",
            338,
        ),
        // A function of the group being inferred, whose body tells how it takes `x`.
        (
            "fn step(x, n: int) -> int {
                 if n == 0 {
                     x += 1;
                     x
                 } else {
                     let mut p = P { a: 3, b: 7 };
                     step(p.only_mut, n - 1)
                 }
             }
             let mut z = 0;
             step(z, 1)",
            8,
        ),
        // A member that mutates makes its receiver mutable: the caller's value is updated.
        (
            "fn observe(p: P) { () }
             fn adapt(p) -> int { observe(p); let mut g = |c| { c += 1; c }; g(p.number) }
             let mut p = P { a: 3, b: 7 };
             adapt(p) * 100 + value(p)",
            838,
        ),
        // The fields of what a member gives follow the same mode.
        (
            "struct Out { inner: P }
             subscript Out.part(self) -> P { ref { self.inner } mut { self.inner } }
             let mut o = Out { inner: P { a: 3, b: 7 } };
             let mut g = bump;
             g(o.part.number);
             value(o.inner)",
            38,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // The member that the mode asks for must exist, and no other is asked for.
    for (body, member) in [
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = bump; g(p.only_ref)",
            "mut",
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = show; g(p.only_mut)",
            "ref",
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        match TestSession::new().fail_compilation(&source).into_inner() {
            CompilationErrorImpl::InvalidSubscriptUse {
                kind: InvalidSubscriptUseKind::MissingMember(kind),
                ..
            } => assert_eq!(kind.keyword(), member),
            error => panic!("expected a missing member, got {error:?}"),
        }
    }
    // A member that mutates needs a mutable receiver.
    for body in [
        "let p = P { a: 3, b: 7 }; let mut g = bump; g(p.number)",
        "fn apply(g, p) { g(p.number) } let mut p = P { a: 3, b: 7 }; apply(bump, p)",
    ] {
        let source = format!("{prelude}\n{body}");
        assert!(matches!(
            TestSession::new().fail_compilation(&source).into_inner(),
            CompilationErrorImpl::MutabilityMustBe { .. }
        ));
    }
    // A receiver is taken as the member needs it.
    let source = format!(
        "{prelude}
         fn observe(p: P) {{ () }}
         fn reads(p) -> int {{ observe(p); let mut g = show; g(p.number) }}
         fn writes(p) -> int {{ observe(p); let mut g = |c| {{ c += 1; c }}; g(p.number) }}"
    );
    let mut session = TestSession::new();
    assert!(signature(&mut session, &source, "reads").contains("(p: P)"));
    assert!(signature(&mut session, &source, "writes").contains("(p: &mut P)"));
}

/// Only the effects of the member that is taken count: a method without effects may take the
/// `mut` member of a subscript whose `ref` member can fail.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn only_the_member_taken_gives_its_effects() {
    let source = "struct P { a: int, b: int }
         subscript P.slot(self) -> int {
             ref { let n = idiv(12, self.a); yield n }
             mut { self.b }
         }
         fn wr(x: &mut int) -> int { x += 1; x }
         trait T<Self> { fn val(x: Self) -> int; }
         impl T for <Self = int> {
             fn val(x: int) -> int {
                 let mut p = P { a: 3, b: 7 };
                 let mut f = wr;
                 f(p.slot)
             }
         }
         val(2)";
    assert_val_eq!(TestSession::new().run(source), int(8));
}

/// A call through a function value is built within the accessors of its arguments, as a call
/// by name is: a `mut` member that yields stays suspended around the call, and the place that
/// it yields is the argument.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_through_a_value_takes_a_yielded_place() {
    let prelude = "struct Q { a: int, b: int }
         subscript Q.slot(self) -> int {
             ref { let n = self.a; yield n }
             mut { let mut t = self.b; yield t; self.b = t }
         }
         fn wr(x: &mut int) -> int { x += 10; x }
         fn rd(x: int) -> int { x }
         fn two(a: &mut int, b: &mut int) { a += 1; b += 1 }";
    for (body, expected) in [
        // By name, the control.
        (
            "let mut q = Q { a: 1, b: 2 }; wr(q.slot) * 100 + q.a * 10 + q.b",
            1222,
        ),
        // Through a value whose type tells the mode.
        (
            "let mut q = Q { a: 1, b: 2 }; let f: (&mut int) -> int = wr;
             f(q.slot) * 100 + q.a * 10 + q.b",
            1222,
        ),
        // Through a value whose mode is known late.
        (
            "let mut q = Q { a: 1, b: 2 }; let mut f = wr; f(q.slot) * 100 + q.a * 10 + q.b",
            1222,
        ),
        (
            "let mut q = Q { a: 1, b: 2 }; let mut f = rd; f(q.slot) * 100 + q.a * 10 + q.b",
            112,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        assert_val_eq!(TestSession::new().run(&source), int(expected));
    }
    // Both argument modes can be learned through the function value. Each
    // projected argument writes back to its own receiver.
    for call in ["two(q.slot, r.slot)", "let mut g = two; g(q.slot, r.slot)"] {
        let source = format!(
            "{prelude}\nlet mut q = Q {{ a: 1, b: 2 }}; let mut r = Q {{ a: 1, b: 4 }};
             {call}; q.b * 10 + r.b"
        );
        assert_val_eq!(TestSession::new().run(&source), int(35));
    }
    // A mutable argument does not need a mutable root: the member takes its receiver by
    // value and yields a place of its own.
    let source = "fn wr(x: &mut int) -> int { x += 1; x }
         subscript scratch(seed: int) -> int { mut { let mut t = seed; yield t } }
         let seed = 3;
         let g: (&mut int) -> int = wr;
         g(seed->[scratch])";
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_val_eq!(session.run(source), int(4));
}

/// A subscript used with `->[...]` gives the member that the access asks for, and takes its
/// arguments as what is written to it tells, also when either is known only once types are
/// solved.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_value_follows_modes_known_late() {
    // `num` reads `a` and updates `b`; `slot` counts its uses in its second argument.
    let prelude = "fn rd(x: int) -> int { x }
         fn wr(x: &mut int) -> int { x += 1; x }
         struct P { a: int, b: int }
         subscript num(p: &mut P) -> int { ref { p.a } mut { p.b } }
         subscript slot(v: &mut int, count: &mut int) -> int {
             ref { count += 1; v }
             mut { count += 1; v }
         }
         subscript peek(v: int, more: int) -> int { ref { let n = v + more; yield n } }
         subscript scratch(v: int) -> int { mut { let mut n = v; yield n } }
         fn value(p: P) -> int { p.a * 10 + p.b }";
    for (body, expected) in [
        // A subscript named where it is used, in an argument whose mode is known late.
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = wr; g(p->[num]) * 100 + value(p)",
            838,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let mut g = rd; g(p->[num]) * 100 + value(p)",
            337,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let g = |c| { c += 1; c }; g(p->[num]) * 100 + value(p)",
            838,
        ),
        // The same through a mutable local that holds the subscript.
        (
            "let mut p = P { a: 3, b: 7 }; let mut t = num; let mut g = wr;
             g(p->[t]) * 100 + value(p)",
            838,
        ),
        (
            "let mut p = P { a: 3, b: 7 }; let mut t = num; let mut g = rd;
             g(p->[t]) * 100 + value(p)",
            337,
        ),
        // A subscript in a mutable local takes its arguments as the subscript does: a part
        // of a mutable place is passed as mutable.
        (
            "let mut x = 1; let mut c = [0]; let mut t = slot; x->[t](c[0]) = 3; x * 10 + c[0]",
            31,
        ),
        (
            "let mut q = (1, 0); let mut t = slot; q.0->[t](q.1) = 3; q.0 * 10 + q.1",
            31,
        ),
        // Both at once: the member and how the arguments are taken.
        (
            "let mut x = 1; let mut n = 0; let mut t = slot; let mut g = wr;
             g(x->[t](n)) * 100 + x * 10 + n",
            221,
        ),
        // A member that takes its receiver by value gives a place of its own to mutate.
        ("let x = 1; let mut g = wr; g(x->[scratch]) * 10 + x", 21),
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(expected));
    }
    // The member that the mode asks for must exist.
    for (body, member) in [
        ("let x = 1; let mut g = wr; g(x->[peek](2))", "mut"),
        ("let x = 1; let mut g = rd; g(x->[scratch])", "ref"),
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        match session.fail_compilation(&source).into_inner() {
            CompilationErrorImpl::InvalidSubscriptUse {
                kind: InvalidSubscriptUseKind::MissingMember(kind),
                ..
            } => assert_eq!(kind.keyword(), member),
            error => panic!("expected a missing member, got {error:?}"),
        }
    }
    // An argument that a subscript mutates must be a mutable place, and a subscript received
    // as a parameter takes the arguments after its receiver by value unless it is annotated.
    for body in [
        "let mut x = 1; let mut t = slot; x->[t](0) = 3",
        "let mut x = 1; let n = 0; let mut t = slot; x->[t](n) = 3",
        "fn set(accessor, n: &mut int) { let mut x = 1; x->[accessor](n) = 3 }
         let mut n = 0; set(slot, n)",
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert!(matches!(
            session.fail_compilation(&source).into_inner(),
            CompilationErrorImpl::MutabilityMustBe { .. }
        ));
    }
    // Two arguments that a subscript mutates may not be one place, whether the subscript is
    // known where it is used or held in a mutable local.
    for holder in ["let t = slot;", "let mut t = slot;"] {
        let source = format!("{prelude}\nlet mut x = 1; {holder} rd(x->[t](x))");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert!(matches!(
            session.fail_compilation(&source).into_inner(),
            CompilationErrorImpl::MutablePathsOverlap { .. }
        ));
    }
}

/// An argument of an access through a subscript goes through the member that the subscript
/// asks for, as an argument of a call does: the access is built within the accessor of that
/// argument, whether the subscript is named where it is used or held in a mutable local.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_argument_of_a_subscript_takes_the_member_that_the_subscript_asks_for() {
    // `number` and `slow` read `a` and update `b`; `slot` counts its uses in its second
    // argument, and `copy_slot` reads its own.
    let prelude = "struct P { a: int, b: int }
         subscript P.number(self) -> int { ref { self.a } mut { self.b } }
         subscript P.slow(self) -> int {
             ref { let n = self.a; yield n }
             mut { let mut n = self.b; yield n; self.b = n }
         }
         subscript slot(v: &mut int, count: &mut int) -> int {
             ref { count += 1; v }
             mut { count += 1; v }
         }
         subscript copy_slot(v: &mut int, n: int) -> int {
             ref { let r = v + n; yield r }
             mut { v = n; v }
         }
         fn show(v: int) -> int { v }";
    let start = "let mut x = 1; let mut p = P { a: 3, b: 7 };";
    let end = "x * 100 + p.a * 10 + p.b";
    for (body, expected) in [
        // The subscript mutates its argument: the `mut` member, which returns a place or
        // yields one.
        ("x->[slot](p.number) = 5;", 538),
        ("x->[slot](p.slow) = 5;", 538),
        ("let y = x->[slot](p.slow);", 138),
        ("let mut t = slot; x->[t](p.number) = 5;", 538),
        ("let mut t = slot; x->[t](p.slow) = 5;", 538),
        ("let mut t = slot; let y = show(x->[t](p.number));", 138),
        // It takes a value: the `ref` member, read after the right-hand side runs.
        ("let mut t = copy_slot; x->[t](p.number) = 5;", 537),
        ("let mut t = copy_slot; x->[t](p.slow) += 1;", 437),
        (
            "let mut t = copy_slot; x->[t](p.number) += { p.a = 5; 1 };",
            657,
        ),
        ("let mut t = copy_slot; x = x->[t](p.number);", 437),
    ] {
        let source = format!("{prelude}\n{start} {body} {end}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(expected), "{body}");
    }

    // What is written before such an argument is evaluated before its accessor opens: the
    // place of the receiver, then the subscript.
    let order = "struct P { b: int }
         subscript one(v: &mut int, c: &mut int) -> int { ref { c += 1; v } }
         subscript two(v: &mut int, c: &mut int) -> int { ref { c += 2; v } }
         let mut xs = [4, 7]; let mut i = 0; let mut ps = [P { b: 5 }];
         let mut t: subscript(&mut int, &mut int) -> int ref = one;";
    for index in ["{ i = 1; 0 }", "{ t = two; 0 }"] {
        let source = format!("{order} let n = xs[i]->[t](ps[{index}].b); n * 10 + ps[0].b");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(46), "{index}");
    }

    // In the destination of an assignment, an argument that the subscript takes by value is
    // read after the right-hand side runs, whatever it goes through: a variable, or two
    // accessors of which the second is within the first.
    let source = "struct P { a: int }
         struct O { p: P }
         subscript O.part(self) -> P { ref { self.p } }
         subscript P.item(self) -> int { ref { self.a } }
         subscript slot(v: &mut int, n: int) -> int { mut { v = n; v } }
         subscript both(v: &mut int, a: int, b: int) -> int { mut { v = 10 * a + b; v } }
         let mut o = O { p: P { a: 3 } };
         let mut q = P { a: 2 };
         let mut a = 3;
         let mut x = 0;
         let mut y = 0;
         HOLDERS
         x->[t](o.part.item) += { o.p.a = 9; 1 };
         y->[u](a, q.item) += { a = 5; 1 };
         x * 1000 + o.p.a * 100 + y";
    for holders in [
        "let t = slot; let u = both;",
        "let mut t = slot; let mut u = both;",
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDERS", holders)),
            int(10953),
            "{holders}"
        );
    }

    // Such an argument is read where it is written: before the index of a later argument
    // runs, and without its accessor staying open around the access, so that another
    // argument can go through a member that yields.
    let source = "struct P { a: int, b: int }
         subscript P.slow(self) -> int {
             ref { let n = self.a; yield n }
             mut { let mut n = self.b; yield n; self.b = n }
         }
         subscript val2(v: &mut int, m: int, n: int) -> int { mut { v = v * 100 + m * 10 + n; v } }
         subscript mix2(v: &mut int, m: int, c: &mut int) -> int { mut { c += 2; v = v * 10 + m; v } }
         let mut a = 3; let mut i = 0; let mut z = 3;
         let mut ps = [P { a: 3, b: 5 }]; let mut q = P { a: 2, b: 6 };
         HOLDERS
         a->[t](i, ps[{ i = 1; 0 }].b) += 5;
         z->[u](q.slow, q.slow) = 5;
         a * 1000 + z * 100 + q.b";
    for holders in [
        "let t = val2; let u = mix2;",
        "let mut t = val2; let mut u = mix2;",
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDERS", holders)),
            int(310508),
            "{holders}"
        );
    }

    // Evaluate an expression root before the arguments. Observe a variable
    // receiver when the member opens, after the arguments.
    let prelude = "struct P { b: int }
         subscript read(v: int, c: &mut int) -> int {
             ref { c += 1; let n = v; yield n }
             mut { c += 1; let mut n = v; yield n }
         }
         subscript one(v: &mut int, c: &mut int) -> int { ref { c += 1; v } mut { c += 1; v } }
         subscript two(v: &mut int, c: &mut int) -> int { ref { c += 2; v } mut { c += 2; v } }
         let mut x = 4; let mut c = 0; let mut xs = [7]; let mut ps = [P { b: 5 }];";
    for (body, expected) in [
        (
            "let n = x->[read](ps[{ x = 8; 0 }].b); n * 100 + x * 10 + ps[0].b",
            886,
        ),
        (
            "let t = read; let n = x->[t](ps[{ x = 8; 0 }].b); n * 100 + x * 10 + ps[0].b",
            886,
        ),
        (
            "let mut t = read; let n = x->[t](ps[{ x = 8; 0 }].b); n * 100 + x * 10 + ps[0].b",
            886,
        ),
        (
            "let n = ({ x = 7; 4 })->[read](ps[{ x = 8; 0 }].b); n * 100 + x * 10 + ps[0].b",
            486,
        ),
        // The subscript is read after the preceding index, with an argument that is a variable
        // and with one that is the field of an element.
        (
            "let mut t = one; let n = xs[{ t = two; 0 }]->[t](c); n * 10 + c",
            72,
        ),
        (
            "let mut t = one; let n = xs[{ t = two; 0 }]->[t](ps[0].b); n * 10 + ps[0].b",
            77,
        ),
        (
            "let mut t = one; xs[{ t = two; 0 }]->[t](c) = 3; xs[0] * 10 + c",
            32,
        ),
        (
            "let mut t = one; xs[{ t = two; 0 }]->[t](ps[0].b) = 3; xs[0] * 10 + ps[0].b",
            37,
        ),
        // The right-hand side changes the subscript before preparation.
        (
            "let mut t = one; xs[0]->[t](c) = { t = two; 3 }; xs[0] * 10 + c",
            32,
        ),
        (
            "let mut t = one; xs[0]->[t](ps[0].b) = { t = two; 3 }; xs[0] * 10 + ps[0].b",
            37,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(expected), "{body}");
    }

    // A subscript named where it is used tells whether its members can fail: an access
    // whose member is known late asks nothing more of the result than one known at once.
    let source = "pub struct P { a: int }
         subscript slot(p: &mut P) -> int { ref { p.a } mut { p.a } }
         pub fn direct<T>(g: (int) -> T, p: &mut P) -> T { g(p->[slot]) }
         pub fn late<T>(g: (int) -> T, p: &mut P) -> T { let mut h = g; h(p->[slot]) }";
    for name in ["direct", "late"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, source, name);
        assert!(!signature.contains("Value"), "{signature}");
    }
}

/// A subscript of unknown type takes its receiver by value where it is read through and as `&mut`
/// where it is written through. The place of the receiver does not decide.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_of_unknown_type_takes_its_receiver_according_to_the_access() {
    let prelude = "struct P { a: int, b: int }
         struct O { p: P, c: int }
         subscript P.item(self) -> int { ref { self.a } mut { self.b } }
         subscript O.part(self) -> P { ref { self.p } mut { self.p } }
         subscript value(v: int) -> int { ref { let n = v; yield n } }
         subscript cell(v: &mut int) -> int { ref { v } mut { v } }
         subscript read(v: int, c: &mut int) -> int {
             ref { c += 1; let n = v; yield n }
             mut { c += 2; let mut n = v; yield n }
         }";
    for (body, expected) in [
        // One parameter is used on a receiver that is immutable and on one that is mutable.
        (
            "fn both(t) -> int { let a = 1; let mut b = 2; a->[t] + b->[t] } both(value)",
            3,
        ),
        (
            "fn both(t) -> int { let a = 1; let mut b = 2; b->[t] + a->[t] } both(value)",
            3,
        ),
        // A receiver taken by value does not exclude an argument within the same variable.
        (
            "let mut o = O { p: P { a: 1, b: 8 }, c: 5 }; let mut t = read;
             let n = o.c->[t](o.part.item); n * 10 + o.p.b",
            59,
        ),
        // A parameter whose type says that the receiver is `&mut` takes such a subscript.
        (
            "fn bump(t: subscript(&mut _) -> _ mut, x: &mut int) { x->[t] += 1 }
             let mut x = 4; bump(cell, x); x",
            5,
        ),
        // Without that type, a write takes its receiver as `&mut`.
        (
            "fn bump(t, x: &mut int) { x->[t] += 1 }
             let mut x = 4; bump(cell, x); x",
            5,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(expected), "{body}");
    }

    let source = "pub fn through(t, x: &mut int) -> int { x->[t] }";
    let mut session = TestSession::new();
    session.allow_experimental();
    let signature = signature(&mut session, source, "through");
    assert!(
        signature.contains("t: subscript(int) -> int ref"),
        "{signature}"
    );
}

/// Whether the receiver of an access through a subscript value stays the storage that it
/// names follows the member that the access takes, also when that is known late; and a
/// receiver that is not a place lives through an assignment to the access.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_value_observes_its_receiver_when_either_member_opens() {
    // The `ref` member returns a place within the receiver, the `mut` member yields.
    let source = "struct P { b: int }
         subscript both(v: (int, int), c: &mut int) -> int {
             ref { v.0 }
             mut { c += 1; let mut n = v.0; yield n }
         }
         fn rd(n: int) -> int { n }
         fn wr(n: &mut int) -> int { n += 1; n }
         let mut x = (4, 1);
         let mut ps = [P { b: 5 }];
         HOLDERS
         let n = g(x->[t](ps[{ x.0 = 8; 0 }].b));
         n * 100 + x.0 * 10 + ps[0].b";
    for (holders, expected) in [
        // The member that yields reads 8, then wr increments the yielded value.
        ("let t = both; let g = wr;", 986),
        ("let t = both; let mut g = wr;", 986),
        ("let mut t = both; let mut g = wr;", 986),
        // The place that the other returns is within the receiver, read when it is used.
        ("let t = both; let g = rd;", 885),
        ("let t = both; let mut g = rd;", 885),
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDERS", holders)),
            int(expected),
            "{holders}"
        );
    }

    // Both a place and an expression root see the change made by the right-hand side.
    let source = "struct P { b: int }
         subscript save(v: int, c: &mut int) -> int { mut { let mut n = v; yield n; c = n } }
         let mut ps = [P { b: 0 }, P { b: 0 }, P { b: 0 }];
         let mut x = 4;
         HOLDER
         (x + 0)->[t](ps[0].b) = 12;
         x->[t](ps[1].b) += { x = 8; 1 };
         x = 4;
         (x + 0)->[t](ps[2].b) += { x = 8; 1 };
         ps[0].b * 100 + ps[1].b * 10 + ps[2].b";
    for holder in ["fn t() {}", "let t = save;", "let mut t = save;"] {
        // The first form names the subscript where it is used.
        let source = match holder {
            "fn t() {}" => source.replace("HOLDER", "").replace("->[t]", "->[save]"),
            holder => source.replace("HOLDER", holder),
        };
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(1299), "{holder}");
    }
}

/// An argument of an access through a subscript that is taken by value is read where it is
/// written, and what its access chain opened ends there: also when that is known late, and
/// when the argument is itself an access through a subscript.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_argument_of_a_subscript_taken_by_value_is_read_before_the_access() {
    // How a subscript is held: named where it is used, or in a local named `name`.
    let hold = |source: &str, name: &str, subscript: &str, holder: &str| match holder {
        "" => source.replace(&format!("->[{name}]"), &format!("->[{subscript}]")),
        holder => source.replace(
            "HOLDERS",
            &format!("{holder} {name} = {subscript}; HOLDERS"),
        ),
    };
    let holders = ["", "let", "let mut"];

    // The argument is evaluated, and here fails, before the access starts.
    let source = "subscript leave(v: int) -> int {
             ref { if v == 3 { panic(\"inner\") }; let n = v; yield n }
         }
         subscript through(v: int, a: int) -> int {
             ref { if v == 0 { panic(\"outer\") }; let n = v + a; yield n }
         }
         let x = 3;
         HOLDERS
         0->[s](x->[t])";
    for (outer, inner) in holders.iter().flat_map(|o| holders.map(|i| (*o, i))) {
        let source = hold(&hold(source, "s", "through", outer), "t", "leave", inner);
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_eq!(
            session.fail_run(&source.replace("HOLDERS", "")),
            SourceFailureKind::Aborted(Some("inner".into())),
            "{outer} / {inner}"
        );
    }

    // The destination reads y after the right-hand side has set it to 9.
    let source = "subscript put(v: &mut int, n: int) -> int { mut { v = n; v } }
         subscript get(v: int) -> int { ref { let n = v; yield n } }
         let mut x = 0;
         let mut y = 4;
         HOLDERS
         x->[s](y->[t]) += { y = 9; 1 };
         x";
    for (outer, inner) in holders.iter().flat_map(|o| holders.map(|i| (*o, i))) {
        let source = hold(&hold(source, "s", "put", outer), "t", "get", inner);
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDERS", "")),
            int(10),
            "{outer} / {inner}"
        );
    }

    // The access that gives an argument can itself have an argument whose mode is known
    // later than its own.
    let source = "subscript putr(v: &mut int, n: int) -> int { ref { v } mut { v = v + n; v } }
         subscript get(v: int) -> int { ref { let n = v; yield n } }
         let mut x = 3;
         let mut y = 4;
         let mut z = 5;
         HOLDERS
         let r = x->[s](y->[s](z->[t]));
         x->[s](y->[s](z->[t])) += 1;
         r * 100 + x * 10 + y";
    for holder in holders {
        let source = hold(&hold(source, "s", "putr", holder), "t", "get", holder);
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDERS", "")),
            int(384),
            "{holder}"
        );
    }
}

/// What depends on whether the access chain of an argument stays open around the access
/// follows the mode of that argument when it is known late: whether the access gives a
/// place, and whether a value that leaves is held while an accessor of the chain ends.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_an_argument_keeps_open_follows_its_mode_when_known_late() {
    // The argument is taken by value: `slot` reads it within its accessor, and the place that
    // `slot` gives, which is within `v`, passes through that accessor.
    let source = "subscript part(v: int) -> int { ref { let n = v; yield n } }
         subscript slot(v: &mut int, a: int) -> int { ref { v } mut { v } }
         subscript wrap(v: &mut int, a: int) -> int {
             mut { HOLDER v->[t](a->[part]) }
         }
         let mut v = 4;
         v->[wrap](3) = 9;
         v";
    for holder in ["let t = slot;", "let mut t = slot;"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(
            session.run(&source.replace("HOLDER", holder)),
            int(9),
            "{holder}"
        );
    }
    // It is taken as a mutable place through a member that yields: that member writes back
    // once `slot` has returned, and the place passes through if writing back cannot fail.
    // If it can, no place is given.
    let source = "subscript slow(v: &mut int, d: int) -> int {
             ref { let n = v; yield n }
             mut { let mut n = v; yield n; v = SLIDE }
         }
         subscript slot(v: &mut int, a: &mut int) -> int { ref { v } mut { a = a + 1; v } }
         subscript wrap(v: &mut int, a: &mut int) -> int {
             mut { HOLDER v->[t](a->[slow](1)) }
         }
         let mut v = 4;
         let mut a = 1;
         v->[wrap](a) = 9;
         v * 1000 + a";
    for holder in ["let t = slot;", "let mut t = slot;"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let source = source.replace("HOLDER", holder);
        assert_val_eq!(
            session.run(&source.replace("SLIDE", "n + 100")),
            int(9102),
            "{holder}"
        );
        session
            .fail_compilation(&source.replace("SLIDE", "idiv(n, d)"))
            .into_inner()
            .into_invalid_subscript_definition()
            .unwrap_or_else(|_| panic!("{holder}"));
    }

    // Leaving the `mut` member of `part` can fail. Where the argument is taken by value, its
    // `ref` member is taken, which does nothing after its `yield`: the value of `make` is
    // not held, and needs no `Value`.
    let source = "subscript part(v: int) -> int {
             ref { let n = v; yield n }
             mut { let mut n = v; yield n; if n == 0 { panic(\"inner\") } }
         }
         subscript reads(v: int, a: int, b: int) -> int { ref { let n = v + a + b; yield n } }
         subscript writes(v: int, a: &mut int, b: int) -> int {
             ref { a = a + 1; let n = v + a + b; yield n }
         }
         pub fn go<R>(b: bool, make: () -> R) -> R {
             HOLDER
             let mut x = 3;
             let n = 0->[t](x->[part], { if b { return make() }; 1 });
             make()
         }";
    for (holder, held) in [
        ("let t = reads;", false),
        ("let mut t = reads;", false),
        ("let t = writes;", true),
        ("let mut t = writes;", true),
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, &source.replace("HOLDER", holder), "go");
        assert_eq!(
            signature.contains("R: Value"),
            held,
            "{holder}: {signature}"
        );
    }

    // A place that is passed on is not a value that is held: leaving `inner` can fail,
    // but nothing owns a `T` then.
    let source = "subscript inner<T>(v: &mut T, k: int) -> T {
             mut { if k == 0 { panic(\"inner\") }; v }
         }
         subscript sink<T>(v: int, a: &mut T) -> int { ref { let n = v; yield n } }
         pub fn go<T>(p: &mut T, k: int) -> int {
             HOLDER
             7->[t](p->[inner](k))
         }";
    for holder in ["let t = sink;", "let mut t = sink;"] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, &source.replace("HOLDER", holder), "go");
        assert!(!signature.contains("Value"), "{holder}: {signature}");
    }

    // An argument of `slot` can fail, but it is evaluated before `slot` gives its place: only
    // a member that can fail once it has done so holds the value of `make` while it ends.
    let source = "SLOT
         subscript sink(v: int, a: &mut int, b: int) -> int { ref { let n = v + a + b; yield n } }
         pub fn go<R>(k: int, b: bool, make: () -> R) -> R {
             HOLDER
             let mut x = 3;
             let n = 7->[t](x->[slot](idiv(1, k)), { if b { return make() }; 1 });
             make()
         }";
    for (slot, held) in [
        (
            "subscript slot(v: &mut int, i: int) -> int { ref { v } mut { v } }",
            false,
        ),
        (
            "subscript slot(v: &mut int, i: int) -> int {
                 ref { let n = v; yield n }
                 mut { let mut n = v; yield n; v = n }
             }",
            false,
        ),
        (
            "subscript slot(v: &mut int, i: int) -> int {
                 ref { let n = v; yield n }
                 mut { let mut n = v; yield n; v = idiv(n, i) }
             }",
            true,
        ),
    ] {
        for holder in ["let t = sink;", "let mut t = sink;"] {
            let mut session = TestSession::new();
            session.allow_experimental();
            let source = source.replace("SLOT", slot).replace("HOLDER", holder);
            let signature = signature(&mut session, &source, "go");
            assert_eq!(
                signature.contains("R: Value"),
                held,
                "{slot} / {holder}: {signature}"
            );
        }
    }

    // An argument within the access chain of another: the value of `make` is held while
    // `part` ends only if both chains stay open around it.
    let source = "subscript part(v: int) -> int {
             ref { let n = v; yield n }
             mut { let mut n = v; yield n; if n == 0 { panic(\"inner\") } }
         }
         subscript place(v: &mut int, a: &mut int) -> int { ref { v } mut { v } }
         subscript reads(v: int, a: int, b: int) -> int { ref { let n = v + a + b; yield n } }
         subscript writes(v: int, a: &mut int, b: int) -> int {
             ref { a = a + 1; let n = v + a + b; yield n }
         }
         pub fn go<R>(b: bool, make: () -> R) -> R {
             HOLDERS
             let mut x = 3;
             let mut y = 4;
             let n = 7->[t](y->[u](x->[part]), { if b { return make() }; 1 });
             make()
         }";
    for (holders, held) in [
        ("let t = writes; let u = place;", true),
        ("let mut t = writes; let mut u = place;", true),
        ("let t = reads; let u = place;", false),
        ("let mut t = reads; let mut u = place;", false),
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, &source.replace("HOLDERS", holders), "go");
        assert_eq!(
            signature.contains("R: Value"),
            held,
            "{holders}: {signature}"
        );
    }
}

/// Both members read the receiver after `touch` has finished, even with a late mode.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_receiver_read_after_its_arguments_needs_no_snapshot() {
    let source = "subscript at<T>(v: [T], i: int) -> T { ref { MEMBER } }
         pub fn go<T>(READER, p: &mut [T], touch: (&mut [T]) -> int) -> int {
             HOLDER
             reader(p->[t](touch(p)))
         }";
    for member in ["v[i]", "let n = v[i]; yield n"] {
        for reader in ["reader", "reader: (T) -> int"] {
            for holder in ["let t = at;", "let mut t = at;"] {
                let mut session = TestSession::new();
                session.allow_experimental();
                let source = source
                    .replace("MEMBER", member)
                    .replace("READER", reader)
                    .replace("HOLDER", holder);
                let signature = signature(&mut session, &source, "go");
                assert!(
                    !signature.contains("[T]: Value"),
                    "{member} / {reader} / {holder}: {signature}"
                );
            }
        }
    }
}

/// A call copies a type that is copied trivially without its `Value`, whether its passing is
/// known at once or late, and whatever a call in a later argument makes it look at again.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_copies_a_trivially_copied_type_without_its_value() {
    let prelude = "#[no_derive_value]
        struct Hidden(int)
        fn consume(a: Hidden, b: &mut Hidden, n: int) -> int { b.0 = 5; a.0 * 10 + n }
        fn pair(a: Hidden, n: int) -> int { a.0 * 10 + n }
        fn one(a: Hidden) -> int { a.0 }
        fn touch(x: &mut Hidden) -> int { x.0 = 7; 1 }
        subscript part(v: Hidden, i: int) -> int { ref { let n = v.0 + i; yield n } }
        subscript whole(v: &mut Hidden, i: int) -> Hidden { ref { v } mut { v } }
        subscript two(v: int, a: Hidden) -> int { ref { let n = v + a.0; yield n } }
        ";
    for (demo, result) in [
        // Callees that are known, looked at again for the call in the last argument.
        (
            "(x: &mut Hidden, k: () -> int) -> int { consume(x, x, k()) }",
            31,
        ),
        (
            "(x: &mut Hidden, k: () -> int) -> int { let mut c = consume; c(x, x, k()) }",
            31,
        ),
        // Snapshots and temporaries of calls through values.
        (
            "(x: &mut Hidden, k: () -> int) -> int { let c = consume; c(x, x, 1) }",
            31,
        ),
        (
            "(x: &mut Hidden, k: () -> int) -> int { let mut c = pair; c(x, touch(x)) }",
            31,
        ),
        (
            "(x: &mut Hidden, k: () -> int) -> int { let mut c = one; c(Hidden(4)) }",
            4,
        ),
        // The receiver of an access, and an argument read before it.
        (
            "(x: &mut Hidden, k: () -> int) -> int { let t = part; x->[t](touch(x)) }",
            8,
        ),
        (
            "(x: &mut Hidden, k: () -> int) -> int { let mut t = part; x->[t](touch(x)) }",
            8,
        ),
        (
            "(x: &mut Hidden, k: () -> int) -> int { let mut t = two; 7->[t](x->[whole](0)) }",
            10,
        ),
    ] {
        let mut session = TestSession::new();
        session.allow_unsafe();
        session.allow_experimental();
        let source = format!("{prelude} fn demo{demo} let mut h = Hidden(3); demo(h, || 1)");
        assert_val_eq!(session.run(&source), int(result), "{demo}");
    }

    // The argument writes the original array. The returned place is in the
    // receiver copy, whose storage must last until it has been read.
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.allow_experimental();
    let source = format!(
        "{prelude}
         subscript at(v: [int], n: &mut int, a: Hidden, b: &mut Hidden, i: int) -> int {{
             ref {{ n = 9; b.0 = 8; v[i] }}
         }}
         fn demo(v: &mut [int], h: &mut Hidden, k: () -> int) -> int {{
             v->[at](v[0], h, h, k())
         }}
         let mut v = [4];
         let mut h = Hidden(3);
         (demo(v, h, || 0), v[0], h.0)"
    );
    assert_val_eq!(session.run(&source), int_tuple!(4, 9, 8));
}

/// A write through a subscript evaluates its receiver once, after the right-hand side, also when
/// the receiver is a value computed from a member of a type.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_write_computes_its_receiver_from_a_member() {
    let prelude = "struct P { a: int, b: int }
        struct O { p: P }
        subscript P.item(self) -> int { ref { self.a } mut { self.b } }
        subscript P.slow(self) -> int { ref { let n = self.a; yield n } mut { let mut n = self.b; yield n; self.b = n } }
        subscript O.part(self) -> P { ref { self.p } mut { self.p } }
        subscript save(v: int, out: &mut int) -> int { mut { let mut n = v; yield n; out = n } }
        fn rd(x: int) -> int { x }
        fn wr(x: &mut int) -> int { x += 1; x }
        fn two(a: &mut int, b: &mut int) -> int { a += 1; b += 2; a + b }
        fn leave(a: int, b: int) -> int { a + b }
        fn go() -> (int, int, int) { let mut a = 3; let mut q = P { a: 2, b: 6 }; let mut o = O { p: P { a: 4, b: 8 } }; BODY; (a, q.a, q.b) }
        go()";
    for (body, result) in [
        ("(rd(q.item))->[save](a) = 5", (5, 2, 6)),
        ("(rd(q.item))->[save](a) += 5", (7, 2, 6)),
        ("(q.item + 1)->[save](a) += 5", (8, 2, 6)),
        ("(rd(q.slow))->[save](a) += 5", (7, 2, 6)),
        ("(rd(o.part.item))->[save](a) += 5", (9, 2, 6)),
        ("(wr(q.item))->[save](a) += 5", (12, 2, 7)),
        ("(wr(q.slow))->[save](a) += 5", (12, 2, 7)),
        ("(two(q.item, o.p.a))->[save](a) += 5", (18, 2, 7)),
        // The receiver reads the value written by the right-hand side.
        ("(rd(q.item))->[save](a) += { q.a = 9; 5 }", (14, 9, 6)),
        // The member is closed once the receiver is computed: the rest may use it again.
        ("(wr(q.slow))->[save](a) += wr(q.slow)", (15, 2, 8)),
        ("(wr(q.slow))->[save](q.item) += 5", (3, 2, 12)),
        // The receiver leaves the function while its member is open.
        (
            "(leave(q.item, { return (a, q.a, 9) }))->[save](a) = 5",
            (3, 2, 9),
        ),
        (
            "(rd([4, 7, 1][q.item]))->[save](a) += { return (a, q.a, 8) }",
            (3, 2, 8),
        ),
        // Without a member.
        ("(rd(q.a))->[save](a) += 5", (7, 2, 6)),
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        let source = prelude.replace("BODY", body);
        assert_val_eq!(
            session.run(&source),
            int_tuple!(result.0, result.1, result.2),
            "{body}"
        );
    }
}

/// A value lent by an unknown subscript is passed by value to an unknown callee, a function or a
/// subscript, while the accessor that lends it stays open.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_lent_place_is_passed_by_value_to_an_unknown_callee() {
    let source = "subscript late(v: &mut int) -> int { ref { let n = v; yield n } mut { let mut n = v; yield n; v = n + 10 } }
        subscript rdv(v: int) -> int { ref { let n = v; yield n } }
        fn rd(x: int) -> int { x }";
    for (run, result) in [
        (
            "fn run(f: (int) -> int, t: subscript(&mut int) -> int ref mut) -> int { let mut a = 3; f(a->[t]) }
            run(rd, late)",
            3,
        ),
        (
            "fn run(t: subscript(int) -> int ref, u: subscript(&mut int) -> int ref mut) -> int { let mut a = 3; let e = (a->[u])->[t]; e }
            run(rdv, late)",
            3,
        ),
    ] {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&format!("{source}\n{run}")), int(result));
    }
}

/// Uses of one callee share its modes, and the receiver mode of a subscript waits for them: the
/// modes of the callee are decided first, whatever its uses, and the subscript then gives the
/// mode of its receiver.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn several_uses_of_a_callee_decide_its_modes_before_those_that_wait_for_them() {
    let source = "subscript at<T>(v: &mut [T], i: int) -> T { ref { v[i] } mut { v[i] } }
        fn rd<T>(x: T) -> int { 1 }
        fn both<T, S>(x: T, s: S) -> int { 2 }
        fn go GO { let mut t = at; BODY }
        let mut a = [1, 2];
        go(a)";
    let elements = [
        "(p: &mut [int]) -> int",
        "<T>(p: &mut [T]) -> int where T: Value",
        "(p: &mut [_]) -> int",
    ];
    for (body, result) in [
        ("let mut g = rd; g(p->[t](0)) + g(p->[t](1))", 2),
        ("let mut g = rd; g(p->[t](g(p->[t](0)) - 1))", 1),
        // Callees tied by the subscript too, and a callee passed to a lambda.
        (
            "let mut g = rd; let mut b = both; g(p->[t](0)) + b(p->[t](0), t)",
            3,
        ),
        (
            "let g = rd; let k = |f, x| f(x); g(p->[t](0)) + k(g, p->[t](0))",
            2,
        ),
    ] {
        for element in elements {
            let mut session = TestSession::new();
            session.allow_experimental();
            let source = source.replace("GO", element).replace("BODY", body);
            assert_val_eq!(session.run(&source), int(result), "{element} / {body}");
        }
    }

    // The reading callee is a parameter, as in a function that is published.
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_val_eq!(
        session.run(
            "subscript at<T>(v: &mut [T], i: int) -> T { ref { v[i] } mut { v[i] } }
             fn rd<T>(x: T) -> int { 1 }
             fn go(reader, p: &mut [_]) -> int {
                 let mut t = at;
                 reader(p->[t](0)) + reader(p->[t](1))
             }
             let mut a = [1, 2];
             go(rd, a)"
        ),
        int(2)
    );
}

/// A type that is known only through a requirement waiting for a mode gets no default before
/// the mode is known: the requirement gives it then.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn no_type_default_comes_before_a_requirement_that_waits_for_a_mode() {
    let prelude = "struct G { v: float, w: float }
         subscript G.item(self) -> float { ref { self.v } mut { self.w } }
         subscript fcell(value: &mut float) -> float { ref { value } mut { value } }";
    for body in [
        // The type of the argument is the one of the member.
        "let mut g = G { v: 1.5, w: 2.5 }; let mut f = |x| x; f(g.item)",
        // The same for a field of an element, whose type is not known where it is written.
        "let mut gs = [G { v: 1.5, w: 2.5 }]; let mut f = |x| x; f(gs[0].v)",
        // A number is not an `int` by default while its type waits.
        "let mut g = G { v: 0.5, w: 2.5 }; let mut f = |x| x + 1; f(g.item)",
        // Through a subscript held in a mutable local: how it takes its receiver is decided
        // once the mode of the argument of `f` is, not by default with it.
        "let mut x = 1.5; let mut t = fcell; let mut f = |v| v; f(x->[t])",
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), float(1.5));
    }
}

/// A call reads its function, then evaluates its arguments in the order they are written, also
/// when it is built within the access chain of a later argument, which runs what it holds
/// where it opens: an index, an accessor.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_built_within_an_access_chain_keeps_the_order_of_evaluation() {
    let prelude = "struct P { a: int }
         subscript P.slot(self) -> int { ref { let n = self.a; yield n } }
         subscript at(xs: &mut [int], i: int) -> int { ref { let n = xs[i]; yield n } }
         fn show(v: int) -> int { v }
         fn add(v: int) -> int { v + 100 }
         fn pair(a: int, b: int) -> int { a * 10 + b }
         fn trio(a: int, b: int, c: int) -> int { a * 100 + b * 10 + c }
         fn set(x: &mut int) -> int { x = 2; 0 }
         fn add_to(x: &mut int, y: int) -> int { x += y; x }";
    for (body, expected) in [
        // The function is read before an argument writes it.
        (
            "let mut ps = [P { a: 3 }]; let mut g = show; g(ps[{ g = add; 0 }].a)",
            3,
        ),
        // An earlier argument is evaluated before the chain of a later one, through a value
        // and by name.
        (
            "let mut ps = [P { a: 3 }, P { a: 4 }]; let mut q = 0; let g = pair;
             g({ q = 1; 7 }, ps[q].a)",
            74,
        ),
        (
            "let mut ps = [P { a: 3 }, P { a: 4 }]; let mut q = 0; pair({ q = 1; 7 }, ps[q].a)",
            74,
        ),
        (
            "let mut p = P { a: 1 }; let mut g = pair; g({ p.a = 9; 4 }, p.slot)",
            49,
        ),
        ("let mut p = P { a: 1 }; pair({ p.a = 9; 4 }, p.slot)", 49),
        // An earlier argument that is a place has the value it had before a later chain
        // wrote it: a variable, a field, the element of an index.
        (
            "let mut x = 1; let ps = [P { a: 3 }]; pair(x, ps[set(x)].a)",
            13,
        ),
        (
            "let mut x = 1; let ps = [P { a: 3 }]; let mut g = pair; g(x, ps[set(x)].a)",
            13,
        ),
        (
            "let mut p = P { a: 1 }; let ps = [P { a: 3 }]; pair(p.a, ps[set(p.a)].a)",
            13,
        ),
        (
            "let mut xs = [1, 2]; let mut ys = [5, 6]; let mut i = 0;
             pair(ys[i], xs->[at]({ i = 1; 0 }))",
            51,
        ),
        // One taken as a mutable place is the place that it named then.
        (
            "let mut xs = [1, 2]; let mut ys = [5, 6]; let mut i = 0;
             add_to(ys[i], xs->[at]({ i = 1; 0 })); ys[0] * 10 + ys[1]",
            66,
        ),
        // An argument that leaves ends the evaluation: what is written before it has run,
        // and what is written after it has not.
        (
            "fn demo() -> int { let ps = [P { a: 3 }]; pair({ return 42 }, ps[2].a) } demo()",
            42,
        ),
        (
            "fn demo() -> int { let ps = [P { a: 3 }]; let g = pair; g({ return 42 }, ps[2].a) }
             demo()",
            42,
        ),
        (
            "fn demo(q: &mut int) -> int {
                 let ps = [P { a: 3 }];
                 let g = trio;
                 g({ q = 9; 1 }, { let n = ps[0].a; return 42 }, ps[1].a)
             }
             let mut q = 1; let r = demo(q); r * 10 + q",
            429,
        ),
        // So does an access chain that leaves, as from its index.
        (
            "fn demo() -> int { let a = [1]; let ps = [P { a: 3 }]; let g = pair;
                 g(a[{ return 42 }], ps[2].a) }
             demo()",
            42,
        ),
        (
            "fn demo() -> int { let a = [1]; let ps = [P { a: 3 }];
                 pair(a[{ return 42 }], ps[2].a) }
             demo()",
            42,
        ),
        // What is written before that chain has run, where the chain only names a place.
        (
            "fn demo(x: &mut int) -> int { let a = [1]; let g = pair;
                 g({ x = 9; 1 }, a[{ return 42 }]) }
             let mut x = 1; let n = demo(x); n * 10 + x",
            429,
        ),
        (
            "fn demo(x: &mut int) -> int { let a = [1];
                 pair({ x = 9; 1 }, a[{ return 42 }]) }
             let mut x = 1; let n = demo(x); n * 10 + x",
            429,
        ),
        (
            "fn demo() -> int { let a = [1]; let g = pair; g({ return 9 }, a[{ return 42 }]) }
             demo()",
            9,
        ),
    ] {
        let source = format!("{prelude}\n{body}");
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source), int(expected), "{body}");
    }

    // The snapshot of an earlier argument asks for its `Value`, by name and through a value.
    for call in ["pair(x, ps[change(x)].a)", "g(x, ps[change(x)].a)"] {
        let source = format!(
            "pub struct P {{ a: int }}
             fn pair<T>(a: T, b: int) -> int {{ b }}
             pub fn demo<T>(g: (T, int) -> int, x: &mut T, change: (&mut T) -> int, ps: [P]) -> int {{
                 {call}
             }}"
        );
        let signature = signature(&mut TestSession::new(), &source, "demo");
        assert!(signature.contains("T: Value"), "{signature}");
    }
    // Nothing writes it: the argument is the place, and asks for nothing.
    let source = "pub struct P { a: int }
         fn pair<T>(a: T, b: int) -> int { b }
         pub fn demo<T>(x: &mut T, ps: [P], i: int) -> int { pair(x, ps[i].a) }";
    let signature = signature(&mut TestSession::new(), source, "demo");
    assert!(!signature.contains("Value"), "{signature}");

    // The effects of the function value are those of the call, whatever its arguments do.
    let source = "struct P { a: int }
         fn pair(a: int, b: int) -> int { a * 10 + b }
         fn make(x: int) -> (int, int) -> int { if x == 0 { panic(\"factory\") }; pair }
         trait Pure<Self> { fn go(x: Self) -> int; }
         impl Pure for <Self = int> {
             fn go(x: int) -> int { let p = P { a: 3 }; make(x)({ return 42 }, p.a) }
         }
         go(1)";
    assert!(matches!(
        TestSession::new().fail_compilation(source).into_inner(),
        CompilationErrorImpl::TraitMethodEffectMismatch { .. }
    ));
}

/// The result of a call is known to be `never` only once the type of its callee is: discarding
/// it then asks nothing of it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_found_to_diverge_late_can_be_discarded() {
    for body in [
        "let mut f = diverge; if b { f(); }; 42",
        "let f = id(diverge); if b { f(); }; 42",
        "let f = id(diverge); if b { let x = f(); }; 42",
        "let fs = [diverge]; if b { fs[0](); }; 42",
    ] {
        let source = format!(
            "fn diverge() {{ loop {{}} }}
             fn id(x) {{ x }}
             fn run(b: bool) -> int {{ {body} }}
             run(false)"
        );
        assert_val_eq!(TestSession::new().run(&source), int(42));
        // At the top level as well.
        let source = format!(
            "fn diverge() {{ loop {{}} }}
             fn id(x) {{ x }}
             let b = false;
             {body}"
        );
        assert_val_eq!(TestSession::new().run(&source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_returning_callable_remains_checked_inside_containers() {
    for (source, expected) in [
        (
            indoc! { "
            fn diverge() { loop {} }
            let mut fs = [diverge];
            fs[0] = || true;
            let g: () -> int = fs[0];
            g() + 1
        " },
            // Array elements are inferred from all contributors. The write can
            // select bool, but the later int view must still be rejected.
            "int",
        ),
        (
            indoc! { "
            struct Box<T>(T)
            fn diverge() { loop {} }
            let mut b = Box(diverge);
            b = Box(|| true);
            let c: Box<() -> int> = b;
            c.0() + 1
        " },
            "int",
        ),
    ] {
        TestSession::new()
            .fail_compilation(source)
            .expect_type_mismatch("bool", expected);
    }
}

/// A compound assignment whose index operands contain assignments must report a diagnostic rather
/// than panicking in the borrow checker.
///
/// Found by `grammar_optimization_differential`; all three reproducers reduce to the same defect.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_through_assigning_index_does_not_panic() {
    for source in [
        "map[a = a = a] += a = a = 0",
        "map[match a = a {a => a}] += a = a = 0",
        "match map[a = a] += a = 0 {a => a = 0}",
    ] {
        let mut session = TestSession::new();
        // Compiling must fail with a diagnostic — `map` and `a` are undefined — and must not panic.
        assert!(
            session.try_compile(source).is_err(),
            "`{source}` must be rejected"
        );
    }
}

/// Tuple projections use a compact index in HIR, so source indices outside that representation
/// must be diagnosed before HIR construction. The same digits remain valid after an integer
/// literal, where the syntax denotes a float rather than a projection.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn oversized_tuple_projection_index_does_not_panic() {
    let mut session = TestSession::new();
    assert!(session.try_compile("value.4294967295").is_err());
    assert_val_eq!(session.run("1.4294967295"), float(1.4294967295));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn discarding_an_inlined_trivial_variant_result_preserves_effects() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn bump(current: Option<int>, count: &mut int) -> Option<int> {
                match current {
                    Some(value) => { count += 1; Some(value) },
                    None => None,
                }
            }
            fn discard(current: Option<int>, count: &mut int) { bump(current, count); }
            let mut count = 0;
            discard(Some(4), count);
            discard(None, count);
            count
        "# }),
        int(1),
    );
}

/// A mutable argument that is not a place at all must be diagnosed rather than asserted on: the
/// borrow checker's argument-overlap analysis sees it before the mutability check does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_non_place_mutable_argument_does_not_panic() {
    let mut session = TestSession::new();
    for argument in ["1", "a + 1", "{ a }", "if true { a } else { a }"] {
        session
            .fail_compilation(&format!(
                "fn g(x: &mut int) {{ x = x + 1 }}\nfn f() {{ let mut a = 1; g({argument}) }}\nf()"
            ))
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
    // The overlap analysis it runs inside must still do its job on real places.
    assert_val_eq!(
        session.run("fn g(x: &mut int) { x = x + 1 }\nfn f() { let mut a = 1; g(a); a }\nf()"),
        int(2)
    );
}

/// Calling a function value with an argument that is not mutable enough reports that argument, also
/// when it is piped in.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_immutable_argument_to_a_function_value_is_reported_at_the_argument() {
    let mut session = TestSession::new();
    for (definition, call, argument) in [
        ("let f = |x| (x[0] = 1); let a = [1];", "f(a)", "a"),
        ("let f = |x| (x[0] = 1); let a = [1];", "a |> f()", "a"),
        ("let f = |x| (x += 1); let a = [1];", "f(a[0])", "a[0]"),
        ("let f = |x| (x += 1); let a = (1, 2);", "f(a.1)", "a.1"),
    ] {
        let source = format!("{definition} {call}");
        let error = session.fail_compilation(&source);
        let (source_span, reason_span, what, ..) = error.as_mutability_must_be().unwrap();
        assert_eq!(*what, MutabilityMustBeWhat::Mutable);
        assert_eq!(&source[source_span.as_range()], argument);
        assert_eq!(&source[reason_span.as_range()], "f");
    }
}

/// A type or field error that unification finds is reported before an error from the explicit
/// mutability constraints.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_type_or_field_error_is_reported_before_a_mutability_error() {
    let mut session = TestSession::new();
    session
        .fail_compilation(r#"fn f(x: int) { let a = x; a = "s" }"#)
        .expect_type_mismatch("string", "int");
    for (src, field) in [
        ("fn f(x: (int, int)) { x.a = 1 }", "a"),
        ("fn f(x: {a: int}) { x.b = 1 }", "b"),
    ] {
        match session.fail_compilation(src).into_inner() {
            CompilationErrorImpl::InvalidRecordField { field: name, .. }
            | CompilationErrorImpl::InvalidRecordFieldAccess { field: name, .. } => {
                assert_eq!(name, field, "{src}")
            }
            other => panic!("{src}: expected a field error, got {other:?}"),
        }
    }
}

/// When the callee's type is only known after inference, function subtyping reports the mismatch
/// by argument index rather than by locating the argument in the source text, which a pipe defeats.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutability_mismatch_on_a_piped_argument_does_not_panic() {
    let mut session = TestSession::new();
    let error = session.fail_compilation(
        "fn read(c: int) { () }
         fn bump(c: &mut int) { c += 1 }
         let mut g = read; g = bump; 1 |> g()",
    );
    let (_, _, what, ctx, _) = error.as_mutability_must_be().unwrap();
    assert_eq!(*what, MutabilityMustBeWhat::Mutable);
    assert_eq!(
        *ctx,
        MutabilityMustBeContext::FnTypeArg(ArgumentId::RECEIVER)
    );
}

/// A value used both as an array and as its index has incompatible upper bounds. Their only common
/// subtype is `never`, which would make the function uncallable and its body ill-formed, so this is
/// a type error at the two uses, also when the value is nested or bound by a pattern.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_used_as_incompatible_types_is_a_type_error() {
    let mut session = TestSession::new();
    for (source, container, index) in [
        ("fn b(a) { a[a] }", 10..11, 12..13),
        ("fn b(c, a, d) { a[a] = 0 }", 16..17, 18..19),
        ("fn b(c, a) { if c { a[a] } else { 0 } }", 20..21, 22..23),
        ("fn b(a) { a.1[a.1] }", 10..13, 14..17),
        ("fn b(a) { a.x[a.x] }", 10..13, 14..17),
        (
            "fn f(o) { match o { Some(x) => x[x], None => 0 } }",
            31..32,
            33..34,
        ),
    ] {
        let error = session.fail_compilation(source).into_inner();
        let CompilationErrorImpl::TypeMismatch {
            current_ty,
            current_span,
            expected_span,
            ..
        } = error
        else {
            panic!("unexpected diagnostic for {source}: {error:?}")
        };
        assert_eq!(current_ty, "int", "{source}");
        assert_eq!(current_span.as_range(), index, "{source}");
        assert_eq!(expected_span.as_range(), container, "{source}");
    }
}

/// The same analysis reaches a subscript index before type checking rejects it, so an index that is
/// not an integer literal is dynamic rather than an integer to read out.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_non_integer_subscript_index_does_not_panic() {
    let mut session = TestSession::new();
    session
        .fail_compilation("fn g(x: &mut int) { x = x + 1 }\nfn f(mut y) { g(y[()]) }\nf([1])")
        .expect_type_mismatch("()", "int");
    // A static index still resolves to one, so overlapping elements are still detected.
    assert_val_eq!(
        session.run(
            "fn g(x: &mut int, y: int) { x = x + y }\n\
             fn f() -> int { let mut a = [1, 2]; g(a[0], a[1]); a[0] }\nf()"
        ),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_diagnostic_inside_multibyte_char_does_not_panic() {
    let mut compiler = Compiler::new();
    let errors = compiler.compile(indoc! { r#"
        fn
            let x = [1, 2,ion with unicode: λ ≈ ⇝
        fn display_name(user) {
            f"hello {user.name}"
        } main() {
            let x = [1, 2, ];
            x[
        }
    "# });

    assert!(errors.is_some());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_empty_record_style_variant_constructor_does_not_panic() {
    let mut compiler = Compiler::new();
    let _ = compiler.compile("fMi {}\n");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constrained_function_value_arithmetic_does_not_panic() {
    let mut session = TestSession::new();
    session.compile("fn b(mut item) { item - map != map * map }");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effect_polymorphic_function_parameter_arithmetic_does_not_panic() {
    let mut session = TestSession::new();
    session.compile("fn acc(a) { map + 0 == a + map; }");
}

// Previously, the ModuleParser (used for prelude/module-level code) had an LALR state-merge bug:
// when an `if` true-branch ended with a block-like expression (e.g. `match`), the parser would
// enter the expression-reduction chain (Sp<CastExpr<"">>) instead of producing Sp<Block>, causing
// it to miss the `else` and report: "expected one of "fn", "}", DOC_COMMENT, found "else"".
//
// Fixed by introducing `BranchBlock` as a separate non-terminal for if/for/loop bodies,
// preventing the spurious LALR state merge with the expression hierarchy.
//
// Note: the bug only affected ModuleParser (not ModuleAndBlockContentParser used for user code),
// so these user-code tests serve as documentation and regression guards for the pattern.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn if_else_after_match_expression() {
    let mut session = TestSession::new();
    // `if cond { match ... } else { ... }` — true-branch ends with a match expression
    assert_val_eq!(
        session.run(indoc! { r#"
            fn first_or_zero(a: [int]) {
                if a[0] > 0 {
                    match array_peek_back(a) { Some(x) => x, None => 0 }
                } else {
                    0
                }
            }
            first_or_zero([42])
        "# }),
        int(42)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn first_or_zero(a: [int]) {
                if a[0] > 0 {
                    match array_peek_back(a) { Some(x) => x, None => 0 }
                } else {
                    0
                }
            }
            first_or_zero([-1])
        "# }),
        int(0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn if_else_after_nested_block_expression() {
    let mut session = TestSession::new();
    // `if cond { { ... } } else { ... }` — true-branch ends with a nested block
    assert_val_eq!(
        session.run(indoc! { r#"
            fn choose(flag) {
                if flag {
                    { 1 }
                } else {
                    2
                }
            }
            choose(true)
        "# }),
        int(1)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn choose(flag) {
                if flag {
                    { 1 }
                } else {
                    2
                }
            }
            choose(false)
        "# }),
        int(2)
    );
}

// A fully concrete (monomorphic) snippet, so the MIR backend can lower it. Like every snippet run
// through a `TestSession`, it executes on both the HIR and MIR interpreters, which must agree.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn concrete_if_else_runs_on_both_backends() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn choose(flag: bool) -> int {
                if flag {
                    { 1 }
                } else {
                    2
                }
            }
            choose(true)
        "# }),
        int(1)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn choose(flag: bool) -> int {
                if flag {
                    { 1 }
                } else {
                    2
                }
            }
            choose(false)
        "# }),
        int(2)
    );
}

// Value-capturing closures (no hidden dictionary evidence) lower to MIR and run on both backends.
// Each case captures by value and is called, exercising `build_closure`, the per-call environment
// clone (so mutations of the captured outer binding after capture do not leak in), the statelessness
// of repeated calls, and the deep copy of a captured mutable array. Generic / dictionary-carrying
// closures (e.g. `|x| x`, `|x| x + b`) are not lowered to MIR yet and stay in the HIR-only
// `simple::lambda` / `simple::closures` tests.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_capturing_closures_run_on_both_backends() {
    let mut session = TestSession::new();
    // Basic capture by value.
    assert_val_eq!(session.run("let a = 3.3; let f = || a; f()"), float(3.3));
    assert_val_eq!(session.run("let a = 3; let f = || a; f()"), int(3));
    // The captured environment is a snapshot: mutating the outer binding after capture is invisible.
    assert_val_eq!(
        session.run("let mut a = 1; let f = || a; a = 2; f()"),
        int(1)
    );
    // A closure is stateless across calls: each call sees a fresh copy of the captured environment.
    assert_val_eq!(
        session.run("let mut a = 1; let f = || { a = 2; a }; f(); a"),
        int(1)
    );
    assert_val_eq!(
        session.run("let mut a = 1; let f = || { a = a + 1; a }; f() + f()"),
        int(4)
    );
    // A captured mutable array is deep-copied into the environment.
    assert_val_eq!(
        session.run("let mut a = [1]; let f = || a[0]; a[0] = 2; f()"),
        int(1)
    );
}

// Record field access on a *generic* (row-polymorphic) record lowers to MIR and runs on both
// backends. The field offset is a hidden field-index dictionary parameter, so `v.x` is a `ProjectAt`
// projecting the base place at a run-time index (loaded from that parameter) — never a materialized
// temporary, so the generic field type needs no `Value` layout witness. These exercise: the field
// index as a dictionary-method argument (`v.x + v.y`); a statically-sized field read in value
// position (`v.x + 1`); a generic field cloned through its `Value` dictionary (`v.x` alone); the
// field offset shifting with leading fields (`{name, x, …, y, …}`); and forwarding a field-index
// parameter into a callee (`b` calls `a`, a `LoadFieldIndex` argument). Generic functions made
// first-class (e.g. `(s,).0`) still carry closure dictionary captures and stay HIR-only in
// `simple::records`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn record_field_access_runs_on_both_backends() {
    let mut session = TestSession::new();
    // A generic field passed as a dictionary-method (`+`) argument, by place.
    assert_val_eq!(session.run("fn s(v) { v.x + v.y } s({x:1, y:2})"), int(3));
    // A generic field cloned through its `Value` dictionary (`v.x` returned alone).
    assert_val_eq!(session.run("fn s(v) { v.x } s({x:1})"), int(1));
    // A statically-sized field read in value position (`v.x` is an `int` here).
    assert_val_eq!(session.run("fn s(v) { v.x + 1 } s({x:1})"), int(2));
    // The field offset shifts past leading and interleaved fields.
    assert_val_eq!(
        session.run("fn s(v) { v.x + v.y } s({name: \"toto\", x:1, z: true, y:2, noise: (1,2)})"),
        int(3)
    );
    // Field access nested through another generic call (`sq` applied to projected fields).
    assert_val_eq!(
        session.run("fn sq(x) { x * x } fn l2(v) { sq(v.x) + sq(v.y) } l2({x:1, y:2})"),
        int(5)
    );
    // Forwarding a field-index parameter into a callee: `b`'s call to `a` passes a `LoadFieldIndex`.
    assert_val_eq!(
        session.run("fn a(x) { x.a } fn b(x) { a(x) } b({a:3})"),
        int(3)
    );
    // A let-bound generic lambda monomorphized at its single call site (static `Project`).
    assert_val_eq!(session.run("let f = |x| x.a; f({a:1})"), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_iterator() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
			fn it(x) {
				for i in x { }
			}

			it([1.0, 2.0])
		"# }),
        Value::unit()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn count_some_bug_minimized() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
		fn count_some(a: [None | Some(int)]) {
			let mut sum = 0;
			for option in a {
				match option {
					Some(v) => sum = sum + 1,
					None => ()
				}
			};
			sum
		}

		count_some([Some(1), None, Some(2), Some(3), None, Some(4)])
	"# }),
        int(4)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_constructors() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
			enum Action { Quit }

			Action::Quit
		"# }),
        Value::raw_variant(ustr("Quit"), Value::unit())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_in_if_branches() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn unwrap(v) {
                match v {
                    None => abort(),
                    Some(x) => x
                }
            }

            unwrap(Some(1))
		"# }),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_in_if_branches_after_value_branch() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn unwrap(v) {
                match v {
                    Some(x) => x,
                    None => abort()
                }
            }

            unwrap(Some(1))
        "# }),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_to_string_arrays_by_logical_contents() {
    let mut session = TestSession::new();
    let module_and_expr = session.compile("[{ a: 1 }, { a: 2 }]");
    let expr = module_and_expr
        .expr
        .expect("expected an expression for the formatting regression");
    let (value, ty) = {
        let compiler_session = session.session();
        let module = compiler_session.expect_fresh_module(module_and_expr.module_id);
        let ty = module
            .get_function_by_id(expr)
            .unwrap()
            .definition
            .ty_scheme
            .ty
            .ret;
        let value =
            eval_function(module_and_expr.module_id, expr, vec![], compiler_session).unwrap();
        (value, ty)
    };
    assert_eq!(
        session.value_to_string(module_and_expr.module_id, value, ty),
        "[{ a: 1 }, { a: 2 }]"
    );

    let module_and_expr = session.compile("[[1, 2], [3, 4]]");
    let expr = module_and_expr
        .expr
        .expect("expected an expression for the formatting regression");
    let (value, ty) = {
        let compiler_session = session.session();
        let module = compiler_session.expect_fresh_module(module_and_expr.module_id);
        let ty = module
            .get_function_by_id(expr)
            .unwrap()
            .definition
            .ty_scheme
            .ty
            .ret;
        let value =
            eval_function(module_and_expr.module_id, expr, vec![], compiler_session).unwrap();
        (value, ty)
    };
    assert_eq!(
        session.value_to_string(module_and_expr.module_id, value, ty),
        "[[1, 2], [3, 4]]"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn join_empty_sequence_compiles_repeatedly_in_shared_session() {
    let mut session = test_compiler_session();
    for name in ["repl0", "repl1", "repl2"] {
        session
            .compile("join([], \",\")", name, Path::single_str(name))
            .unwrap_or_else(|error| panic!("Compilation error in {name}: {error:?}"));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unresolved_expression_constraints_do_not_reach_dictionary_passing() {
    let mut session = TestSession::new();
    session
        .fail_compilation("[] == 0()")
        .expect_unbound_ty_var();
    session
        .fail_compilation("0() and (a != a)")
        .expect_unbound_ty_var();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_trait_improvement_probe_from_grammar_fuzzer_does_not_overflow_stack() {
    let mut session = TestSession::new();
    session
        .fail_compilation("{filter_map} - 0[0] == 0")
        .expect_unbound_ty_var();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inferred_function_value_derivation_from_grammar_fuzzer_does_not_panic() {
    let mut session = TestSession::new();
    // Function values are compiler-derived, whatever their effects: iterating an empty array of
    // callables is well typed.
    session.compile("|a| a = for a in [] { a() }");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_function_effect_equality_from_grammar_fuzzer_does_not_overflow_stack() {
    let mut session = TestSession::new();
    let error = session
        .fail_compilation(
            "fn a<map, a>(a: a) { \
                let mut result: None(a, [()]) | Some = a(); \
                let b: result = a < a or a; \
            }",
        )
        .into_inner();
    match error {
        CompilationErrorImpl::TypeMismatch { .. } => {}
        other => panic!("expected TypeMismatch, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_function_trait_improvement_slow_unit_from_grammar_fuzzer_finishes() {
    let mut session = TestSession::new();
    session.fail_compilation(
        "filter_map * filter_map \
            - filter_map * filter_map * filter_map \
            - filter_map \
            + filter_map * filter_map \
            == filter_map * filter_map * filter_map * filter_map \
                * filter_map * filter_map * filter_map * filter_map \
            or 0 < 0",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_function_trait_improvement_timeout_from_grammar_fuzzer_finishes() {
    let mut session = TestSession::new();
    session.fail_compilation(
        "3.result == -map \
            and map + map + map + map + map + map + map * 0.a.a \
                == map * map + map + map + map + 0 + 0 + 42(-y())",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn repeated_generic_function_effect_normalization_from_grammar_fuzzer_finishes() {
    let mut session = TestSession::new();
    session.fail_compilation(
        "map + map + map + map + map + x \
            + {acc, map}.map.map(map == map) + map \
            < map + map + map + map + map + map + map + map \
            and a - 0 + 0 + 0 + 0 == 0",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn returned_lambda_with_function_typed_num_constraint_compiles() {
    let mut session = TestSession::new();
    session.compile("pub fn b() { || 0() }");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn broad_generic_alias_does_not_recurse_while_formatting_error() {
    let mut session = TestSession::new();
    session
        .fail_compilation(indoc! { r#"
            type Account<a> = a;
            fn b() -> {} {}
        "# })
        .expect_type_mismatch("()", "{  }");
}

// A trait method used as a first-class value is read out of a dictionary method slot, which holds a
// code identity and never a closure. Copying one into a caller's storage is therefore a
// representation copy, even though its function type — which says nothing about a captured
// environment — is not `TrivialCopy`. Passing `len` as a callback is the ordinary way to reach this.
//
// Found by `grammar_optimization_differential`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_trait_method_passed_as_a_value_is_copied_from_its_dictionary_slot() {
    let mut session = TestSession::new();
    // The callee is unknown in `apply`, so `len` reaches lowering with its evidence unresolved.
    assert_val_eq!(
        session.run("fn apply(g) { g(len) } apply(|k| k([1, 2]))"),
        int(2)
    );
    // The same slot read, instantiated at a different `SizedSeq` impl.
    assert_val_eq!(
        session.run("fn apply(g) { g(len) } apply(|k| k(\"abc\"))"),
        int(3)
    );
    // A generic function value that carries no dictionary is unaffected.
    assert_val_eq!(
        session.run("fn id(x) { x } fn apply(g) { g(id) } apply(|k| k(4))"),
        int(4)
    );
}

// A local needs its `Value` witness for two independent reasons, and allocation is one of them: a
// local owning storage whose size is not statically known takes the dictionary as the `alloca`
// operand supplying that size, whether or not it also needs the ownership methods. Here the local
// constructs a variant in place — nothing to clone or drop — at a type the signature never mentions.
//
// Found by `grammar_optimization_differential`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_local_that_owns_storage_demands_its_layout_witness() {
    let mut session = TestSession::new();
    session.compile("pub fn f<T>() { let a: T = A; }");
    session.compile("fn f<T>(mut y) { let a: T = A; let b = a; }");
    // The witness is still demanded when the ownership methods are needed as well.
    session.compile("pub fn f<T>() { let a: T = 1; }");
}

// A `break` whose value itself diverges (e.g. `break return x`) terminates the current block while
// lowering that value. The `break` handler must then skip its own unwind / `stack_restore` / jump
// to the loop exit, otherwise the MIR emitter panics with "insertion after terminator".
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn break_with_diverging_value_does_not_insert_after_terminator() {
    let mut session = TestSession::new();

    // The break value is a bare `return`: the block is terminated by the `ret`.
    assert_val_eq!(
        session.run("fn run() -> int { loop { break return 7 } } run()"),
        int(7)
    );

    // Several iterations (driven by `continue`) before the diverging `break return`.
    assert_val_eq!(
        session.run(indoc! { r#"
            fn run() -> int {
                let mut i = 0;
                loop {
                    i += 1;
                    if i < 3 { continue };
                    break return i
                }
            }
            run()
        "# }),
        int(3)
    );

    // The break value only diverges on one branch: when it falls through with a real value, the
    // block is *not* terminated and the guard must still emit the jump to the loop exit.
    assert_val_eq!(
        session.run(
            "fn run() -> int { let c = false; loop { break if c { return 1 } else { 2 } } } run()"
        ),
        int(2)
    );
    assert_val_eq!(
        session.run(
            "fn run() -> int { let c = true; loop { break if c { return 1 } else { 2 } } } run()"
        ),
        int(1)
    );
}

// An `end_project` carries no fallibility of its own: it inherits it from the projection it closes.
// When substituting a generic body at concrete types makes that projection infallible, both halves
// must leave the `invoke` form together — demoting only the projection leaves a body whose
// `end_project` form and fallibility disagree. Indexing an array reached through a struct field is
// the ordinary way to reach this, as the accessor is a projection with an open effect.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_projection_and_its_end_project_leave_the_invoke_form_together() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct M { data: [int] }
            fn get(m, i) { m.data[i] }
            get(M { data: [1, 2] }, 1)
        "# }),
        int(2)
    );
    // The projection stays fallible when the index is not known, so the `invoke` form stays too.
    assert_val_eq!(
        session.run(indoc! { r#"
            struct M { cols: int, data: [int] }
            fn get(m, r, c) { m.data[r * m.cols + c] }
            fn run(i) { get(M { cols: 2, data: [1, 2, 3, 4] }, i, 1) }
            run(1)
        "# }),
        int(4)
    );
}

// An ambiguous `collect()` inside a module function can leave body-local trait constraints after
// defaulting. That is a source ambiguity, not an internal compiler error.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn body_local_ambiguous_collect_reports_unbound_type_variable() {
    let mut session = TestSession::new();
    session
        .fail_compilation(indoc! { r#"
            fn total(n) {
                let mut values = [];
                for i in 0..n {
                    array_append(values, i)
                };
                sum(values |> map(|x| x)) + sum(values |> iter() |> collect())
            }
        "# })
        .expect_unbound_ty_var();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn failed_call_does_not_drop_uninitialized_result() {
    let mut session = TestSession::new();
    assert_eq!(
        session.fail_run(indoc! { r#"
            fn fail() -> string {
                invalid_argument("failure")
            }
            fn construct() -> Option<string> {
                Some(fail())
            }
            fn caller() -> int {
                let value = construct();
                0
            }
            caller()
        "# }),
        SourceFailureKind::InvalidArgument("failure".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn merging_calls_exposes_more_identical_calls() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn f(g, n: int) -> int {
                if n > 0 {
                    f(g, n - 1) + f(g, n - 1)
                } else {
                    1
                }
            }
            f(|z| z + 0, 3)
        "# }),
        int(8)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn removing_a_store_exposes_identical_calls() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            trait Tr<Self |-> ! E> {
                fn m(s: Self, x: int) -> int ! E;
            }
            struct S { v: int }
            struct W<T>(T)
            impl Tr for <Self = S |-> ! E = ()> {
                fn m(s, x) { x + s.v }
            }
            impl<T ! E> Tr for <Self = W<T> |-> ! E = (fallible, E)>
            where
                T: Tr<! E = E>
            {
                fn m(s, x) {
                    idiv(m(s.0, x), 1)
                }
            }
            fn g0(s, x) { m(s, x) }
            fn g1(s, x) { g0(W(s), x) }
            g1(S { v: 1 }, 3) + g1(S { v: 1 }, 3)
        "# }),
        int(8)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_element_leaves_an_array_literal_droppable() {
    let prelude = "fn s(x) -> string { to_string(idiv(1, x)) }\n";
    for term in [
        // The first element, the last one, and each kind of enclosing storage.
        "let a = [s(0)]; 1",
        "let a = [s(1), s(0)]; 1",
        "let a = [s(1), s(2), s(0), s(4)]; 1",
        "let a = ([s(0)],); 1",
        "let a = { x: [s(0)] }; 1",
        "let a = Some([s(0)]); 1",
        "let a = Some([s(1), s(0)]); 1",
        "fn f() { Some([s(0)]) }\nlet a = f(); 1",
        "fn f() { [s(1), s(0)] }\nlet a = f(); 1",
        "fn f() -> string { let a = [s(1), s(0)]; a[0] }\nf(); 1",
        // Nested literals, the inner one failing after the outer one has started.
        "let a = [[s(1)], [s(0)]]; 1",
        "let a = [[s(1), s(0)]]; 1",
    ] {
        assert_eq!(
            TestSession::new().fail_run(&format!("{prelude}{term}")),
            SourceFailureKind::DivisionByZero,
            "{term}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_derived_serializer_member_leaves_the_result_droppable() {
    let prelude = "struct W(int)
        impl Serialize for W {
            fn serialize(x: W) -> DataValue { serialize(idiv(1, x.0)) }
        }\n";
    for term in [
        "let d = serialize((W(0),)); 1",
        "let d = serialize((W(1), W(0))); 1",
        "let d = serialize({ a: W(0) }); 1",
        "let d = serialize([W(0)]); 1",
        "let d = DataValue::Tuple([serialize(W(0))]); 1",
    ] {
        assert_eq!(
            TestSession::new().fail_run(&format!("{prelude}{term}")),
            SourceFailureKind::DivisionByZero,
            "{term}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn merged_calls_make_their_comparison_foldable() {
    // Comparing a value with itself through a custom `eq` merges its two calls, whose results
    // then compare as one value: normalization must fold that too. Found by fuzzing.
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(indoc! { "
            trait Tr<Self> { fn m(s: Self, x: int, f: (int) -> int) -> int; }
            struct S { v: int }
            impl Tr for S {
                fn m(s, x, f) { f(x) + s.v }
            }
            struct V<T>(T)
            impl<T> Value for V<T> where T: Value, T: Tr {
                fn eq(x: V<T>, y: V<T>) -> bool { m(x.0, 0, |z| z + 1) == m(y.0, 0, |z| z + 1) }
                fn to_string(x: V<T>) -> string { to_string(m(x.0, 0, |z| z + 1)) }
                fn hash(x: V<T>, state: &mut hasher) { hash(m(x.0, 0, |z| z + 1), state) }
                fn clone(x: V<T>) -> V<T> { V(x.0) }
                fn drop(x: &mut V<T>) {}
            }
            fn same(a, b) {
                if a == b {
                    1
                } else {
                    0
                }
            }
            let v = V(S { v: 0 });
            same(v, v)
        " }),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inlined_callback_local_may_receive_a_closure_with_fewer_effects() {
    // After inlining `k`, the place of `h` holds a closure typed with fewer effects on one
    // path only: the same storage. Found while unrolling recursive groups by hand.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { "
            fn k(g, n: int) -> int {
                let a = [1];
                let mut h = g;
                if n > 3 {
                    h = || a[0]
                };
                h()
            }
            fn f(g, n: int) -> int {
                k(g, n)
            }
            f(|| 2, 2) + f(|| 2, 4)
        " }),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_in_a_recursive_group_passes_evidence_for_types_only_requirements_name() {
    // The type of `a.b` is in no signature, and `r` and `item` do not number it alike: `item`
    // sees the type of `a.b.c` first.
    for functions in [
        [
            "fn r(a, n) { if n == 0 { a.b.c } else { item(a.b.c, a, n - 1) } }",
            "fn item(w, a, n) { w + r(a, n) }",
        ],
        [
            "fn r(a, n) { if n == 0 { a.b.c } else { item(a, a.b.c, n - 1) } }",
            "fn item(a, w, n) { w + r(a, n) }",
        ],
    ] {
        for [first, second] in [functions, [functions[1], functions[0]]] {
            assert_val_eq!(
                TestSession::new().run(&format!("{first}\n{second}\nr({{b: {{c: 2}}}}, 3)")),
                int(8)
            );
        }
    }
    // The same for the output of a trait: the iterator of `a`.
    assert_val_eq!(
        TestSession::new().run(indoc! { "
            fn r(a, n) {
                let mut i = iter(a);
                let x = next(i);
                if n == 0 {
                    0
                } else {
                    item(x, a, n - 1)
                }
            }
            fn item(w, a, n) {
                match w {
                    Some(v) => v + r(a, n),
                    None => 0,
                }
            }
            r([5, 6], 2)
        " }),
        int(10)
    );
    // And when one function has a type generic of its own.
    assert_val_eq!(
        TestSession::new().run(indoc! { "
            fn r(a, n) { if n == 0 { a.b.c } else { item(a, n - 1) } }
            fn item<z>(a, n) { r(a, n) }
            r({b: {c: 7}}, 2)
        " }),
        int(7)
    );
    // Two cases with one tag, told apart only by the fields they are reached through.
    let r = "fn r(a, n) { if n == 0 { 0 } else { item(a, n - 1) } }";
    let item = indoc! { "
        fn item<Z>(a, n) {
            let x = match a.b { Some(v) => v.d, None => 0 };
            let y = match a.c { Some(v) => v.e, None => 0 };
            x + y + r(a, n)
        }
    " };
    for [first, second] in [[r, item], [item, r]] {
        assert_val_eq!(
            TestSession::new().run(&format!(
                "{first}\n{second}\nr({{b: Some({{d: 2}}), c: Some({{e: 3}})}}, 2)"
            )),
            int(10)
        );
    }
    // Found by fuzzing: this is rejected, and used to panic.
    TestSession::new().fail_compilation(indoc! { "
        fn result(mut a) {a.a.a.c() != result and result + 0 == item + 0 + 1 + 0}
        fn item<z, c, result>(a) {result == result + result + result + item}
        for Err in match for Err in a() + 0 == 0 {a} {a => 0} {a = a = a}
    " });
}

/// A function that its own body puts in a variant is pure there, as it is published: the
/// reference takes no effects that the function lacks, which the variant would keep as effect
/// generics of the function. Found by fuzzing.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_reference_in_a_variant_has_the_effects_of_its_function() {
    for (definition, call) in [
        ("fn y() { let a = Some(y); || 0 }", "y()()"),
        ("fn y() { let a = Some(y); 0 }", "y()"),
    ] {
        let mut session = TestSession::new();
        let module = session.compile_and_get_module(definition);
        let scheme = &module.get_function(ustr("y")).unwrap().definition.ty_scheme;
        assert!(scheme.eff_quantifiers.is_empty(), "{definition}");
        assert_val_eq!(
            TestSession::new().run(&format!("{definition}\n{call}")),
            int(0),
            "{definition}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_call_with_a_callback_of_other_effects_keeps_them() {
    // The inner call instantiates `E1` with `fallible`, not with the caller's own `E1`: its
    // specialization must call the callback as fallible, whether `r` is called directly or
    // through a value. Found by fuzzing.
    for call in [
        "r(|z| idiv(1, z), n - 1)",
        "{ let g = r; g(|z| idiv(1, z), n - 1) }",
    ] {
        assert_eq!(
            TestSession::new().fail_run(&format!(
                "fn r<! E1>(f1: (int) -> int ! E1, n: int) -> int {{
                    if n > 0 {{
                        {call} + r(f1, n - 1)
                    }} else {{
                        f1(n)
                    }}
                }}
                r(|z| z + 2, 2)"
            )),
            SourceFailureKind::DivisionByZero,
            "{call}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_inlined_variant_of_a_generic_type_keeps_its_store() {
    // `a` returns a variant of a type it is generic over, so the variant's storage is given at run
    // time. Once `a` is inlined, its result must still be stored rather than returned directly.
    // Found by fuzzing.
    let mut session = TestSession::new();
    for call in ["a()", "(a)()", "{ let f = a; f() }"] {
        assert_val_eq!(
            session.run(&format!("fn a() {{ Item }} {call}")),
            variant_0("Item"),
            "{call}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_callable_is_replaced_with_one_of_a_subtype() {
    // `f` takes its argument mutably and `g` by value: `g` is a subtype of the type of `f`, and
    // replaces the callable stored there.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { "
            fn g(x: int) -> int { x + 1 }
            fn h(x: &mut int) -> int { x }
            let mut f = h;
            f = g;
            let mut a = 1;
            f(a)
        " }),
        int(2)
    );
}
