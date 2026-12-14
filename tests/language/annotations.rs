// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use crate::harness::test_compiler_session;
use ferlium::{
    Path,
    ide::{AnnotationData, Compiler as IdeCompiler},
    module::Uses,
};
use indoc::indoc;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

fn annotation_compiler() -> IdeCompiler {
    IdeCompiler::new_with_session_and_uses(test_compiler_session(), Uses::new_with_std())
}

fn compile_source(src: &str) -> IdeCompiler {
    let mut compiler = annotation_compiler();
    assert!(
        compiler.compile(src).is_none(),
        "source should compile successfully"
    );
    compiler
}

fn annotated_source(src: &str, annotations: impl IntoIterator<Item = AnnotationData>) -> String {
    let char_to_byte = |char_pos: usize| {
        src.char_indices()
            .map(|(index, _)| index)
            .nth(char_pos)
            .unwrap_or(src.len())
    };

    let mut grouped = Vec::<(usize, String)>::new();
    for annotation in annotations {
        if let Some((_, hint)) = grouped.last_mut().filter(|(pos, _)| *pos == annotation.pos) {
            hint.push_str(&annotation.hint);
        } else {
            grouped.push((annotation.pos, annotation.hint));
        }
    }

    let mut annotated = src.to_string();
    for (pos, hint) in grouped.into_iter().rev() {
        annotated.insert_str(char_to_byte(pos), &hint);
    }
    annotated
}

fn annotated_ide_source(compiler: &mut IdeCompiler, src: &str) -> String {
    annotated_source(src, compiler.get_annotations())
}

fn light_annotated_ide_source(compiler: &mut IdeCompiler, src: &str) -> String {
    annotated_source(src, compiler.get_light_annotations())
}

fn annotation_hints(compiler: &mut IdeCompiler) -> String {
    compiler
        .get_annotations()
        .into_iter()
        .map(|annotation| annotation.hint)
        .collect()
}

fn light_annotation_hints(compiler: &mut IdeCompiler) -> String {
    compiler
        .get_light_annotations()
        .into_iter()
        .map(|annotation| annotation.hint)
        .collect()
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_hide_value_and_parent_constraints() {
    let src = indoc! { r#"
        fn needs_real<T>(value: T) -> T {
            sin(value) / value + value
        }
    "# };
    let mut compiler = compile_source(src);
    let full_annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        full_annotations.contains("T: Div + Num + Real + Value"),
        "expected full annotations to keep all constraints, got: {full_annotations}"
    );
    assert!(
        light_annotations.contains("T: Real")
            && !light_annotations.contains("T: Value")
            && !light_annotations.contains("T: Num")
            && !light_annotations.contains("T: Div"),
        "expected light annotations to keep only Real, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_group_simple_unary_trait_constraints() {
    let src = indoc! { r#"
        trait Alpha<Self> {
            fn alpha(value: Self) -> ();
        }
        trait Beta<Self> {
            fn beta(value: Self) -> ();
        }

        fn constrained<T>(value: T) -> T {
            beta(value);
            alpha(value);
            value
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = light_annotation_hints(&mut compiler);

    assert!(
        annotations.contains("T: Alpha + Beta"),
        "expected grouped unary trait constraints in light annotations, got: {annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_keep_structural_constraints() {
    let src = indoc! { r#"
        fn get_name<T>(value: T) {
            value.name
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = light_annotation_hints(&mut compiler);

    assert!(
        annotations.contains("T: { name:")
            && !annotations.contains("Repr")
            && !annotations.contains("⇝"),
        "expected compact direct structural field constraint in light annotations, got: {annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_hide_fallible_effect() {
    let src = indoc! { r#"
        fn get(xs: [int]) {
            xs[0]
        }
    "# };
    let mut compiler = compile_source(src);
    let full_annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        full_annotations.contains("! fallible"),
        "expected full annotations to show fallible effect, got: {full_annotations}"
    );
    assert!(
        !light_annotations.contains("fallible"),
        "expected light annotations to hide fallible effect, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_keep_non_fallible_effects() {
    let src = indoc! { r#"
        fn call(f: (() -> int ! (read, fallible))) {
            f()
        }
    "# };
    let mut compiler = compile_source(src);
    let full_annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        full_annotations.contains("! (read, fallible)"),
        "expected full annotations to show all effects, got: {full_annotations}"
    );
    assert!(
        light_annotations.contains("! read") && !light_annotations.contains("fallible"),
        "expected light annotations to keep read and hide fallible, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_hide_fallible_inside_returned_function_types() {
    let src = indoc! { r#"
        fn keep(f: (() -> int ! fallible)) {
            f
        }
    "# };
    let mut compiler = compile_source(src);
    let full_annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        full_annotations.contains("fallible"),
        "expected full annotations to show nested fallible effect, got: {full_annotations}"
    );
    assert!(
        light_annotations.contains("() -> int") && !light_annotations.contains("fallible"),
        "expected light annotations to hide nested fallible effect, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_keep_non_fallible_effects_inside_returned_function_types() {
    let src = indoc! { r#"
        fn keep(f: (() -> int ! read)) {
            f
        }
    "# };
    let mut compiler = compile_source(src);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        light_annotations.contains("() -> int ! read") && !light_annotations.contains("e₀"),
        "expected light annotations to keep nested concrete read effect and hide generic effects, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_hide_generic_effect_binders_used_by_callable_effects() {
    let src = indoc! { r#"
        fn call(f) {
            f()
        }
    "# };
    let mut compiler = compile_source(src);
    let light = light_annotated_ide_source(&mut compiler, src);

    assert!(
        light.contains("<A>") && light.contains("f: () -> A") && light.contains("-> A"),
        "expected light annotations to keep callable type shape, got:\n{light}"
    );
    assert!(
        !light.contains("e₀") && !light.contains("! e"),
        "expected light annotations to hide callable generic effect binders and uses, got:\n{light}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_show_inferred_projection_subscript_evidence_effects() {
    let src = indoc! { r#"
        fn read_value(container) {
            container.value
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        annotations.contains("A: { value: B (ref ! e₀), … }"),
        "expected full annotations to show generated projection evidence as a record-like field, got: {annotations}"
    );
    assert!(
        annotations.contains("-> B ! e₀"),
        "expected function effect to depend on projection evidence, got: {annotations}"
    );
    assert!(
        light_annotations.contains("A: { value: B, … }")
            && !light_annotations.contains("(ref")
            && !light_annotations.contains("e₀")
            && !light_annotations.contains("projection value uses subscript"),
        "expected light annotations to keep compact record-style projection evidence while hiding generic effects, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_preserve_source_effect_generic_names() {
    let src = indoc! { r#"
        fn run<! E>(f: () -> int ! E) {
            f()
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        annotated.contains("fn run<! E>(f: () -> int ! E) -> int ! E"),
        "expected annotations to preserve source effect generic name, got:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_insert_inferred_type_params_before_existing_effect_params() {
    let src = indoc! { r#"
        fn keep<! E>(f: () -> int ! E, value) {
            value
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        annotated.contains("fn keep<A ! E>(f: () -> int ! E, value: A) -> A"),
        "expected annotations to insert type params before existing effect params, got:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_hide_generic_effects_used_only_as_associated_outputs() {
    let src = indoc! { r#"
        fn get_iterator(seq) {
            iter(seq)
        }
    "# };
    let mut compiler = compile_source(src);
    let full_annotations = annotation_hints(&mut compiler);
    let light_annotations = light_annotation_hints(&mut compiler);

    assert!(
        full_annotations.contains("IterEffect = e₀"),
        "expected full annotations to show associated sequence effect, got: {full_annotations}"
    );
    assert!(
        !light_annotations.contains("IterEffect") && !light_annotations.contains("e₀"),
        "expected light annotations to hide associated-only generic effect, got: {light_annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_add_function_effect_annotation_once() {
    let src = indoc! { r#"
        fn get(xs: [int]) -> int {
            xs[0]
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    let occurrences = annotated.matches("! fallible").count();
    assert!(
        occurrences == 1,
        "effect annotation should be rendered once, got {occurrences} occurrences:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_skip_synthesized_function_signature_spans() {
    let src = indoc! { r#"
        fn f(x, y) {
            (x.1, x.1.0, y == x.1)
        }

        fn l2(v) {
            let sq = |x| x * x;
            sq(v.x) + sq(v.y)
        }

        fn id(x) {
            x
        }

        (id(1), id(true), id(|x, y| (y, x))(1, 1.3), l2({x:1, y:2}))
    "# };
    let mut compiler = compile_source(src);
    let full = annotated_ide_source(&mut compiler, src);
    let light = light_annotated_ide_source(&mut compiler, src);

    assert!(
        full.starts_with("fn f"),
        "full annotations should not insert synthesized function generics at the start, got:\n{full}"
    );
    assert!(
        light.starts_with("fn f"),
        "light annotations should not insert synthesized function generics at the start, got:\n{light}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lambda_ide_annotations_do_not_show_internal_function_names() {
    // A lambda's head has no place for types: its type shows where it is held.
    let src = "let f = |x| x + 1; f(1)";
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);
    assert!(
        annotated.contains("let f: (int) -> int = |x| x + 1"),
        "expected the type of the lambda on its let, got: {annotated}"
    );
    assert!(
        !annotated.contains("<lambda>") && !annotated.contains("$lambda"),
        "lambda annotations should not expose internal names, got: {annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_preserve_and_extend_source_generic_names() {
    let src = indoc! { r#"
        fn f<X>(x: X, y) {
            (x, y)
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    assert!(
        annotations.contains(", B")
            && annotations.contains(": B")
            && annotations.contains("-> (X, B)")
            && !annotations.contains("<X, B>"),
        "expected IDE annotations to extend `<X>` with generated `B`, got: {annotations}"
    );

    let src = indoc! { r#"
        fn f<B>(x: B, y) {
            (x, y)
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    assert!(
        annotations.contains(", C")
            && annotations.contains(": C")
            && annotations.contains("-> (B, C)")
            && !annotations.contains(", B, B"),
        "expected IDE annotations to skip source generic name collision, got: {annotations}"
    );

    let src = indoc! { r#"
        fn f<X>(y, x: X) {
            (y, x)
        }
    "# };
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    assert!(
        annotations.contains(", B")
            && annotations.contains(": B")
            && annotations.contains("-> (B, X)")
            && !annotations.contains("<B, X>"),
        "expected IDE annotations to keep explicit generic first even when inferred arguments appear first, got: {annotations}"
    );
}

/// A generic that no source names bears the name of no type in scope, which it would hide.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_name_no_generic_as_a_type_in_scope() {
    let d = "trait Src<Self |-> Out> { fn get(x: Self) -> Out; } trait D<Self> { fn d(a: Self) -> int; } struct P<X, Y>(X, Y) struct B(int)";
    let impl_hint = "impl<T, C> D for P<B, T> where T: Src <Out = C>, T: Value, C: Value { fn d(a: P<B, T>) -> int { get(a.1); 0 } }";
    for (prelude, src, expected) in [
        // A named type, in a function and in an impl header, which declares its generics or not.
        (
            "struct A(int)",
            "fn f(x, y: A) { x }",
            "fn f<B>(x: B, y: A) -> B where B: Value { x }",
        ),
        (
            d,
            "impl<T> D for P<B, T> { fn d(a) { get(a.1); 0 } }",
            impl_hint,
        ),
        (
            d,
            "impl D for P<B, T> { fn d(a) { get(a.1); 0 } }",
            impl_hint,
        ),
        // An alias and a named type.
        (
            "type A = int; struct B(int)",
            "fn f(x, y) { (x, y) }",
            "fn f<C, D>(x: C, y: D) -> (C, D) where C: Value, D: Value { (x, y) }",
        ),
    ] {
        let src = format!("{prelude} {src}");
        let mut compiler = compile_source(&src);
        assert_eq!(
            annotated_ide_source(&mut compiler, &src),
            format!("{prelude} {expected}")
        );
    }
}

/// A named type that its bare name does not name where a hint is read is shown by its module.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_qualify_a_type_that_its_name_does_not_name() {
    let mut session = test_compiler_session();
    let foreign = "pub struct B(int) pub fn make() -> B { B(1) } \
        pub type Al = (int, bool); pub fn al() -> Al { (1, true) } \
        pub type r#match = (bool, int); pub fn mt() -> r#match { (true, 1) } \
        pub trait Tr<Self> { fn tr(x: Self) -> int; } \
        pub fn use_tr<T>(x: T) -> int where T: Tr { tr(x) }";
    let uses = Uses::new_with_std;
    for name in ["foreign", "type"] {
        session
            .compile_to(foreign, name, Path::single_str(name), uses())
            .unwrap();
    }
    let mut compiler = IdeCompiler::new_with_session_and_uses(session, uses());
    for (src, expected) in [
        // Names that are keywords stay escaped, those of modules and of types.
        (
            "fn f(x: r#type::B) { x }",
            "fn f(x: r#type::B) -> r#type::B { x }",
        ),
        (
            "struct r#match(int) fn f(x: r#match) { x }",
            "struct r#match(int) fn f(x: r#match) -> r#match { x }",
        ),
        (
            "struct r#const(int) struct r#ref(int) struct r#subscript(int) struct r#yield(int) fn f(a: r#const, b: r#ref, c: r#subscript, d: r#yield) { (a, b, c, d) }",
            "struct r#const(int) struct r#ref(int) struct r#subscript(int) struct r#yield(int) fn f(a: r#const, b: r#ref, c: r#subscript, d: r#yield) -> (r#const, r#ref, r#subscript, r#yield) { (a, b, c, d) }",
        ),
        // Not named here, written or inferred, beside a generic or a type of the same name.
        (
            "struct A(int) fn f(x, y: foreign::B) { (x, y) }",
            "struct A(int) fn f<B>(x: B, y: foreign::B) -> (B, foreign::B) where B: Value { (x, y) }",
        ),
        (
            "struct A(int) fn f(x) { (x, foreign::make()) }",
            "struct A(int) fn f<B>(x: B) -> (B, foreign::B) where B: Value { (x, foreign::make()) }",
        ),
        (
            "struct B(bool) fn f(x: B) { (x, foreign::make()) }",
            "struct B(bool) fn f(x: B) -> (B, foreign::B) { (x, foreign::make()) }",
        ),
        // Named here, which no generic then is.
        (
            "use foreign::B; fn f(x, y: B) { (x, y) }",
            "use foreign::B; fn f<A>(x: A, y: B) -> (A, B) where A: Value { (x, y) }",
        ),
        (
            "use foreign::*; fn f(x, y: B) { (x, y) }",
            "use foreign::*; fn f<A>(x: A, y: B) -> (A, B) where A: Value { (x, y) }",
        ),
        // Aliases and traits likewise.
        (
            "fn f() { r#type::al() }",
            "fn f() -> r#type::Al { r#type::al() }",
        ),
        (
            "fn f() { foreign::mt() }",
            "fn f() -> foreign::r#match { foreign::mt() }",
        ),
        (
            "fn f(x) { r#type::use_tr(x) }",
            "fn f<A>(x: A) -> int where A: r#type::Tr { r#type::use_tr(x) }",
        ),
        (
            "use foreign::Tr; fn f(x) { foreign::use_tr(x) }",
            "use foreign::Tr; fn f<A>(x: A) -> int where A: Tr { foreign::use_tr(x) }",
        ),
    ] {
        assert!(compiler.compile(src).is_none(), "{src} should compile");
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_keep_traits_of_one_name_apart_and_skip_aliases_out_of_reach() {
    let mut session = test_compiler_session();
    for name in ["a", "b"] {
        let source = "pub trait Mark<Self> {} impl Mark for int {} \
            pub fn mark<T>(x: T) -> T where T: Mark { x } \
            type Hidden = (bool, int); pub fn hidden() -> (bool, int) { (true, 1) } \
            pub type Public = Leaf(int) | Next(Public); type Shadow = Public; \
            pub fn public() -> Public { Leaf(1) } \
            pub type Pair<T> = (T, T); type P<T> = (T, T); pub fn pair() -> (int, int) { (1, 2) }";
        session
            .compile_to(source, name, Path::single_str(name), Uses::new_with_std())
            .unwrap();
    }
    let mut compiler = IdeCompiler::new_with_session_and_uses(session, Uses::new_with_std());
    for (src, expected) in [
        (
            "fn f(x) { b::mark(a::mark(x)) }",
            "fn f<A>(x: A) -> A where A: Value + a::Mark + b::Mark { b::mark(a::mark(x)) }",
        ),
        (
            "fn f() { a::hidden() }",
            "fn f() -> (bool, int) { a::hidden() }",
        ),
        // A private alias neither hides nor beats a public one of the same type.
        (
            "fn f() { a::public() }",
            "fn f() -> a::Public { a::public() }",
        ),
        (
            "fn f() { a::pair() }",
            "fn f() -> a::Pair<int> { a::pair() }",
        ),
    ] {
        assert!(compiler.compile(src).is_none(), "{src} should compile");
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_alias_ide_annotations_preserve_recursive_only_arguments() {
    let src = indoc! { r#"
        type Tree<A, B> = Leaf(A) | Node2(Tree<A, B>, Tree<A, B>);
        let a: Tree<_, _> = Leaf(1);
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        annotated.contains("let a: Tree<_, _> ⇨ Tree<int, _> = Leaf(1);"),
        "IDE annotation should preserve the recursive alias and show a placeholder for the erased recursive-only argument, got:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_alias_recovery_ide_annotations_prefer_concrete_arguments_earlier() {
    let src = indoc! { r#"
        type Tree<A, B> = Leaf(A) | Node2(Tree<A, B>, Tree<A, B>);
        type Tra<C, D> = Node2(Tra<C, D>, Tra<C, D>) | Leaf(D);
        let a: Tree<_, _> = Leaf(1);
        let b: Tra<_, _> = a;
        a
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        annotated.contains("let a: Tree<_, _> ⇨ Tree<int, _> = Leaf(1);"),
        "alias recovery should prefer the alias with concrete arguments earlier, got:\n{annotated}"
    );
    assert!(
        annotated.contains("a: Tree<int, _>"),
        "final expression should use the same preferred alias spelling, got:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_alias_ide_annotations_preserve_arguments_on_cycle_edges() {
    let src = indoc! { r#"
        type Tree<T> = Leaf(T) | Node(Tree<T>, Tree<T>);

        fn sum<T>(tree: Tree<T>) {
            match tree {
                Leaf(v) => v,
                Node(l, r) => sum(l) + sum(r),
            }
        }
    "# };
    let mut compiler = compile_source(src);
    let signature = compiler.fn_signature("sum").unwrap();
    let annotations = annotation_hints(&mut compiler);

    assert!(
        signature.contains("Tree<T>"),
        "signature should render the recursive alias with a single argument, got: {signature}"
    );
    assert!(
        annotations.contains("Tree<T>"),
        "IDE annotations should render the recursive alias with a single argument, got: {annotations}"
    );
    assert!(
        annotations.contains(": T"),
        "IDE local annotations should preserve the source type parameter name, got: {annotations}"
    );
    assert!(
        !signature.contains("Tree<G>") && !annotations.contains("Tree<G>"),
        "recursive edge kept an uninstantiated type variable; signature: {signature}; annotations: {annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_alias_ide_annotations_do_not_leak_borrowed_argument_temps() {
    let src = indoc! { r#"
        type Tree<T> = Leaf(T) | Node(Tree<T>, Tree<T>);

        fn sum<T>(tree: Tree<T>) {
            match tree {
                Leaf(v) => v,
                Node(l, r) => sum(l) + sum(r)
            }
        }

        sum(Node(Node(Leaf(2), Leaf(3)), Leaf(4)))
    "# };
    let expected = indoc! { r#"
        type Tree<T> = Leaf(T) | Node(Tree<T>, Tree<T>);

        fn sum<T>(tree: Tree<T>) -> T where T: Num + Value {
            match tree {
                Leaf(v: T) => v,
                Node(l: Tree<T>, r: Tree<T>) => sum(tree: l) + sum(tree: r)
            }
        }

        sum(tree: Node(Node(Leaf(2), Leaf(3)), Leaf(4))): int
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert_eq!(annotated, expected);
    assert!(
        !annotated.contains("+:"),
        "operator spans should not receive type annotations:\n{annotated}"
    );
    assert!(
        !annotated.contains("tree: sum:"),
        "borrowed argument temporaries should not move hints before the call:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_hide_generated_operator_argument_names() {
    let src = indoc! { r#"
        fn ops(a: float, b: float) {
            (a + b, a * b, a / b, -a, a == b)
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        !annotated.contains("left:")
            && !annotated.contains("right:")
            && !annotated.contains("value:"),
        "operator annotations should not expose generated trait-method argument names:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_hide_pipe_subject_argument_name_only() {
    let src = indoc! { r#"
        fn choose(source: int, chosen: int) -> int { chosen }

        fn run() -> int {
            1 |> choose(2)
        }
    "# };
    let mut compiler = compile_source(src);
    let hints = annotation_hints(&mut compiler);

    assert!(
        !hints.contains("source:"),
        "pipe annotations should hide the implicit first argument name:\n{hints}"
    );
    assert!(
        hints.contains("chosen:"),
        "pipe annotations should keep explicit later argument names:\n{hints}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_ide_annotations_do_not_expose_generated_place_call() {
    let src = indoc! { r#"
        fn first() {
            let xs = [10, 20];
            xs[{ let i = 0; i }]
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);

    assert!(
        annotated.contains("let i: int = 0;"),
        "array index annotations should still walk source operands, got:\n{annotated}"
    );
    assert!(
        !annotated.contains("array_index")
            && !annotated.contains("place")
            && !annotated.contains("array: ")
            && !annotated.contains("index: "),
        "array index annotations should not expose generated addressor-place call details, got:\n{annotated}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_on_temporary_scrutinee_acquires_value_obligation() {
    // A non-place temporary scrutinee (here the call result `f(x)`) is materialized into an owned,
    // dropped local, so its type acquires a `Value` obligation.
    let src = "fn ho(f, x) { match f(x) { 0 => 1, _ => 2 } }";
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    assert!(
        annotations.contains("Value"),
        "expected the matched temporary's type to acquire a `Value` obligation, got: {annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_on_place_scrutinee_adds_no_value_obligation() {
    // Dual of the test above: a place scrutinee (the parameter `x`) already owns its storage, is
    // matched in place, and must NOT acquire a spurious `Value` obligation.
    let src = "fn g(x) { match x { 0 => 1, _ => 2 } }";
    let mut compiler = compile_source(src);
    let annotations = annotation_hints(&mut compiler);
    assert!(
        !annotations.contains("Value"),
        "a place scrutinee must not acquire a `Value` obligation, got: {annotations}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_body_has_annotations_without_hidden_signature_hints() {
    let source = indoc! {r#"
        trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { let n = size(x); n * 2 }
        }
        impl Size for int { fn size(x: int) -> int { x } }
        double(21)
    "#};
    let mut compiler = compile_source(source);
    let annotated = annotated_source(source, compiler.get_annotations());
    assert!(annotated.contains("n: int"), "{annotated}");
    assert!(
        !compiler
            .list_module_fn_names()
            .iter()
            .any(|name| name.contains("#default"))
    );
    assert!(!annotation_hints(&mut compiler).contains("Self: Size"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_show_the_type_a_mutable_local_ends_with() {
    let src = indoc! { r#"
        fn diverge() { loop {} }
        fn run() -> int {
            let mut f = diverge;
            f = || 41;
            f() + 1
        }
    "# };
    let mut compiler = compile_source(src);
    let annotated = annotated_ide_source(&mut compiler, src);
    assert!(
        annotated.contains("let mut f: () -> int = diverge;"),
        "expected the widened type of `f`, got: {annotated}"
    );
}

/// The members of a subscript are functions made of the same source: the hints that they share
/// are given once, and those that differ tell their member.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_of_the_members_of_a_subscript_are_given_once() {
    for (src, expected) in [
        (
            "subscript head(xs: &access [int]) -> int { ref mut { let i = 0; xs[i] } }",
            "subscript head(xs: &access [int]) -> int ! fallible { ref mut { let i: int = 0; xs[i] } }",
        ),
        (
            "subscript head(xs: &mut [int]) -> int { ref { let i = 0; xs[i] } mut { let j = 0; xs[j] } }",
            "subscript head(xs: &mut [int]) -> int ! fallible { ref { let i: int = 0; xs[i] } mut { let j: int = 0; xs[j] } }",
        ),
        (
            "subscript head(xs: &access [int]) -> int { ref mut { let f = |x| x + 1; xs[f(-1)] } }",
            "subscript head(xs: &access [int]) -> int ! fallible { ref mut { let f: (int) -> int = |x| x + 1; xs[f(-1)] } }",
        ),
        (
            "subscript head(xs: &access _) -> int { ref mut { xs[0] } }",
            "subscript head(xs: &access _ ⇨ &access [int]) -> int ! fallible { ref mut { xs[0] } }",
        ),
        (
            "subscript head<T>(xs: &access [T]) -> T { ref mut { xs[0] } }",
            "subscript head<T>(xs: &access [T]) -> T ! fallible where T: Value { ref mut { xs[0] } }",
        ),
        (
            "subscript pick<T>(v: &access (T, int)) -> T { ref { v.0 } mut { panic(\"no\"); v.0 } }",
            "subscript pick<T>(v: &access (T, int)) -> T mut ! fallible where T: Value { ref { v.0 } mut { panic(msg: \"no\"); v.0 } }",
        ),
        // The effects come before a written `where` clause.
        (
            "subscript pick(v: &access (int, int)) -> int where nothing { ref { v.0 } mut { panic(\"no\"); v.0 } }",
            "subscript pick(v: &access (int, int)) -> int mut ! fallible where nothing { ref { v.0 } mut { panic(msg: \"no\"); v.0 } }",
        ),
        // An inferred type parameter, which the members share, follows the name.
        (
            "subscript head(xs: &access [_]) { ref { xs[0] } mut { xs[0] } }",
            "subscript head<A>(xs: &access [_] ⇨ &access [A]) -> A ! fallible where A: Value { ref { xs[0] } mut { xs[0] } }",
        ),
        (
            "subscript head(xs: &mut [int], f) -> int { ref mut { xs[f(0)] } }",
            "subscript head<A ! e₀>(xs: &mut [int], f: (A) -> int ! e₀) -> int ! (fallible, e₀) where A: Num + Value { ref mut { xs[f(0)] } }",
        ),
        (
            "struct P { x: int } subscript P.h(self) -> int { ref { self.x } mut { panic(\"no\"); self.x } }",
            "struct P { x: int } subscript P.h(self) -> int mut ! fallible { ref { self.x } mut { panic(msg: \"no\"); self.x } }",
        ),
    ] {
        let mut compiler = annotation_compiler();
        compiler.set_allow_experimental(true);
        assert!(compiler.compile(src).is_none(), "{src}");
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

/// A written type gets a hint, whatever its spelling, only if inference fills it with more than it
/// says: if it is written with a `_` or a `&?`, if a generic is filled with something else than
/// itself, or if an effect that it leaves unwritten is not none.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_do_not_repeat_a_written_type() {
    for (src, expected) in [
        (
            "fn f<T>(x: (T,T)) -> (T,T) { x }",
            "fn f<T>(x: (T,T)) -> (T,T) where T: Value { x }",
        ),
        (
            "fn f<T>(x: [ T ]) -> [ T ] { let y: [ T ] = x; y }",
            "fn f<T>(x: [ T ]) -> [ T ] where [T]: Value { let y: [ T ] = x; y }",
        ),
        (
            "fn f<T, U>(x: { b: T, a: U }) -> U { x.a }",
            "fn f<T, U>(x: { b: T, a: U }) -> U where T: Value, U: Value { x.a }",
        ),
        (
            "type P<T> = (T, T); fn f<T>(x: (T, T)) -> (T, T) { let y: P<T> = x; y }",
            "type P<T> = (T, T); fn f<T>(x: (T, T)) -> (T, T) where T: Value { let y: P<T> = x; y }",
        ),
        (
            "fn f<T>(x: T) -> T { let mut y: T = x; y = x; y }",
            "fn f<T>(x: T) -> T where T: Value { let mut y: T = x; y = x; y }",
        ),
        (
            "fn f<! E>(g: () -> int ! (E, fallible)) -> int { g() }",
            "fn f<! E>(g: () -> int ! (E, fallible)) -> int ! (fallible, E) { g() }",
        ),
        // An effect left unwritten that is none.
        (
            "fn f() -> int { let g: (int) -> int = |x| x + 1; g(1) }",
            "fn f() -> int { let g: (int) -> int = |x| x + 1; g(1) }",
        ),
        // Holes.
        (
            "fn f<T>(x: T) -> [T] { let v: [_] = [x]; v }",
            "fn f<T>(x: T) -> [T] where T: Value, [T]: Value { let v: [_] ⇨ [T] = [x]; v }",
        ),
        (
            "fn f<T>(x: &? [T]) { () }",
            "fn f<T>(x: &? [T] ⇨ [T]) -> () { () }",
        ),
        // Also where an alias discards them.
        (
            "type Phantom<T> = int; fn f(x: Phantom<_>) -> Phantom<_> { let y: Phantom<_> = x; y }",
            "fn f(x: Phantom<_> ⇨ int) -> Phantom<_> ⇨ int { let y: Phantom<_> ⇨ int = x; y }",
        ),
        (
            "type Phantom<T> = int; fn f(g: Phantom<(&? int) -> int>) -> int { g }",
            "fn f(g: Phantom<(&? int) -> int> ⇨ int) -> int { g }",
        ),
        // A generic of an impl that the alias of its header discards comes before the others.
        (
            "type Phantom<T> = int; struct P<A, B>(A, B) trait C<Self> { fn m(a: Self) -> Self; } impl<T, U> C for P<Phantom<T>, [U]> { fn m(a: P<Phantom<T>, [U]>) -> P<Phantom<T>, [U]> { let y: [U] = a.1; P(a.0, y) } }",
            "impl<T, U> C for P<Phantom<T>, [U]> where [U]: Value { fn m(a: P<Phantom<T>, [U]>) -> P<Phantom<T>, [U]> { let y: [U] = a.1;",
        ),
        // A generic of an impl without generic parameters, which the body may specialize.
        (
            "trait C<Self> { fn m(a: Self) -> Self; } impl C for [T] { fn m(a: [T]) -> [T] { let y: [T] = a; let z: [int] = y; z } }",
            "fn m(a: [T] ⇨ [int]) -> [T] ⇨ [int] { let y: [T] ⇨ [int] = a; let z: [int] = y; z }",
        ),
        (
            "struct P<A, B>(A, B) trait C<Self> { fn m(a: Self) -> Self; } impl C for P<T, U> { fn m(a: P<T, U>) -> P<T, U> { P(a.0, a.1) } }",
            "impl C for P<T, U> where T: Value, U: Value { fn m(a: P<T, U>) -> P<T, U> { P(a.0, a.1) }",
        ),
        // Two such generics that the body merges: the second is then the first, wherever it is
        // written in the function.
        (
            "trait C<A, B> { fn m(a: A, b: B) -> A; } impl C for <[T], [U]> { fn m(a: [T], b: [U]) -> [T] { let y: [T] = b; y } }",
            "(a: [T], b: [U] ⇨ [T]) -> [T] { let y: [T] = b; y }",
        ),
        (
            "trait C<A, B> { fn m(a: A, b: B) -> A; } impl C for <[T], [U]> { fn m(a: [T], b: [U]) -> [T] { let y: (_, [T]) = (0, b); a } }",
            "(a: [T], b: [U] ⇨ [T]) -> [T] { let y: (_, [T]) ⇨ (int, [T]) = (0, b); a }",
        ),
        (
            "trait C<A, B> { fn m(a: A, b: B) -> A; } impl C for <[T], [U]> { fn m(a: [T], b: [U]) -> [T] { let y: (_, [T]) = (0, a); a } }",
            "(a: [T], b: [U]) -> [T] { let y: (_, [T]) ⇨ (int, [T]) = (0, a); a }",
        ),
        // Also in a lambda, in which the generics of its function are in scope.
        (
            "trait C<A, B> { fn m(a: A, b: B) -> A; } impl C for <[T], [U]> { fn m(a: [T], b) -> [T] { let g = || { let h = || { let y: [U] = a; () }; h() }; g(); a } }",
            "(a: [T], b: [T]) -> [T] { let g: () -> () = || { let h: () -> () = || { let y: [U] ⇨ [T] = a; () }; h() }; g(); a }",
        ),
        // A local whose initializer diverges holds no value, so it fills nothing.
        (
            "fn f<T>(x: T) -> T { let y: T = panic(\"no\"); x }",
            "fn f<T>(x: T) -> T ! fallible { let y: T = panic(msg: \"no\"); x }",
        ),
        (
            "fn f(g: (int) -> int) -> int { g(1) }",
            "fn f<! e₀>(g: (int) -> int ⇨ (int) -> int ! e₀) -> int ! e₀ { g(1) }",
        ),
        (
            "fn f() -> int { let g: (int) -> int = |x| { panic(\"no\"); x }; g(1) }",
            "let g: (int) -> int ⇨ (int) -> int ! fallible = ",
        ),
    ] {
        let mut compiler = compile_source(src);
        let annotated = annotated_ide_source(&mut compiler, src);
        assert!(
            annotated.contains(expected),
            "expected `{expected}`, got:\n{annotated}"
        );
    }
}

/// A written type gets no hint in light annotations for an effect that they hide.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_do_not_repeat_a_written_type_for_the_effects_they_hide() {
    for (src, full, light) in [
        (
            "fn f<T>(x: T, g: (T) -> T) -> T { g(x) }",
            "fn f<T ! e₀>(x: T, g: (T) -> T ⇨ (T) -> T ! e₀) -> T ! e₀ { g(x) }",
            "fn f<T>(x: T, g: (T) -> T) -> T { g(x) }",
        ),
        (
            "fn f() -> int { let g: (int) -> int = |x| { panic(\"no\"); x }; g(1) }",
            "let g: (int) -> int ⇨ (int) -> int ! fallible = ",
            "let g: (int) -> int = ",
        ),
        // At the top level.
        (
            "let g: () -> int = || { panic(\"no\"); 1 }; 0",
            "let g: () -> int ⇨ () -> int ! fallible = ",
            "let g: () -> int = ",
        ),
        // A written effect that they hide.
        (
            "fn f<T>(x: T, g: (T) -> T ! fallible) -> T { g(x) }",
            "fn f<T>(x: T, g: (T) -> T ! fallible) -> T ! fallible { g(x) }",
            "fn f<T>(x: T, g: (T) -> T ! fallible) -> T { g(x) }",
        ),
    ] {
        let mut compiler = compile_source(src);
        let annotated = annotated_ide_source(&mut compiler, src);
        assert!(
            annotated.contains(full),
            "expected `{full}`, got:\n{annotated}"
        );
        let annotated = light_annotated_ide_source(&mut compiler, src);
        assert!(
            annotated.contains(light),
            "expected `{light}`, got:\n{annotated}"
        );
    }
}

/// A written `where` clause is not repeated: what is inferred before it comes before it, and the
/// inferred constraints follow it only if they tell more than it states or implies, or if it has a
/// hole.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_do_not_repeat_a_written_where_clause() {
    for (src, expected) in [
        (
            "fn f<T>(x: T) -> T where T: Value { x }",
            "fn f<T>(x: T) -> T where T: Value { x }",
        ),
        (
            "fn f<T>(x: T) where T: Value { x }",
            "fn f<T>(x: T) -> T where T: Value { x }",
        ),
        (
            "fn f<T>(x: T) -> T where T: Num, .. { x + x }",
            "fn f<T>(x: T) -> T where T: Num, .. { x + x }",
        ),
        (
            "fn f<T>(x: T) where .. { x + x }",
            "fn f<T>(x: T) -> T where .. ⇨ where T: Num { x + x }",
        ),
        (
            "fn f(x) where nothing { x }",
            "fn f<A>(x: A) -> A where nothing ⇨ where A: Value { x }",
        ),
        (
            "fn f<T>(x: T) -> T\nwhere\n\tT: Num,\n\tT: Div\n{\n\tx\n}",
            "fn f<T>(x: T) -> T\nwhere\n\tT: Num,\n\tT: Div ⇨ where T: Div + Num + Value\n{\n\tx\n}",
        ),
        (
            "fn f<T>(x: T) -> T where T: Num, T: Value { x + x }",
            "fn f<T>(x: T) -> T where T: Num, T: Value { x + x }",
        ),
        (
            "fn f<T>(x: T) -> T where T: Real { x / x }",
            "fn f<T>(x: T) -> T ! fallible where T: Real { x / x }",
        ),
        (
            "fn f<T>(x: T) -> T where T: Real, .. { x / x }",
            "fn f<T>(x: T) -> T ! fallible where T: Real, .. { x / x }",
        ),
        (
            "fn f<T>(x: T) -> T where T: Num, .. { x / x }",
            "fn f<T>(x: T) -> T ! fallible where T: Num, .. ⇨ where T: Div + Num { x / x }",
        ),
        (
            "trait Src<Self |-> Out> { fn get(x: Self) -> Out; }\nfn f<T>(x: T) where T: Src<Out = _> { get(x) }",
            "trait Src<Self |-> Out> { fn get(x: Self) -> Out; }\nfn f<T, B>(x: T) -> B where T: Src<Out = _> ⇨ where T: Src <Out = B> { get(x) }",
        ),
        (
            "trait Src<Self |-> Out> { fn get(x: Self) -> Out; }\nfn f<T, U>(x: T) where T: Src<Out = U> { get(x) }",
            "trait Src<Self |-> Out> { fn get(x: Self) -> Out; }\nfn f<T, U>(x: T) -> U where T: Src<Out = U> { get(x) }",
        ),
        (
            "trait Run<Self |-> ! E> { fn run(x: Self) -> int ! E; }\nfn f<T, ! Unused, E>(x: T) where T: Run<! E = E> { run(x) }",
            "trait Run<Self |-> ! E> { fn run(x: Self) -> int ! E; }\nfn f<T, ! Unused, E>(x: T) -> int ! E where T: Run<! E = E> { run(x) }",
        ),
        (
            "subscript head<T>(xs: &access [T]) -> T where T: Value { ref mut { xs[0] } }",
            "subscript head<T>(xs: &access [T]) -> T ! fallible where T: Value { ref mut { xs[0] } }",
        ),
    ] {
        let mut compiler = annotation_compiler();
        compiler.set_allow_experimental(true);
        assert!(compiler.compile(src).is_none(), "{src}");
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

/// A lambda has no generics nor requirements of its own, and its head no place for types: its type
/// shows where it is held, with the generics of its function by their names.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_of_a_lambda_show_no_generics_nor_requirements() {
    for (src, expected) in [
        (
            "fn f<T>(x: T) -> T where T: Num { let h = |y| y * x; h(x) }",
            "fn f<T>(x: T) -> T where T: Num ⇨ where T: Num + Value { let h: (T) -> T = |y| y * x; h(x) }",
        ),
        (
            "fn f(a) { let g = |x| { let h = |y| y; h(x) }; g(a) }",
            "fn f<A>(a: A) -> A where A: Value { let g: (A) -> A = |x| { let h: (A) -> A = |y| y; h(x) }; g(a) }",
        ),
    ] {
        let mut compiler = compile_source(src);
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

/// A method has no generics nor requirements of its own: it shows those of its impl by their
/// names, declared or not, and so do its lambdas. The header of the impl shows what inference
/// adds to them, as a function does: the generics that it does not write, and its requirements
/// where they tell more than its `where` clause states or implies, or where it has a hole.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_of_an_impl_show_its_generics_and_requirements_on_its_header() {
    let c = "trait C<Self> { fn m(a: Self) -> Self; fn n(a: Self) -> Self; }";
    let src_out = "trait Src<Self |-> Out> { fn get(x: Self) -> Out; }";
    let child = "trait Parent<Self> { fn p(a: Self) -> int; } trait Child<Self>: Parent<Self> { fn c(a: Self) -> int; }";
    for (prelude, src, expected) in [
        // Declared generics, a call to another method, and a lambda.
        (
            c,
            "impl<T> C for [T] { fn m(a: [T]) { let g = || a; g() } fn n(a) { m(a) } }",
            "impl<T> C for [T] where [T]: Value { fn m(a: [T]) -> [T] { let g: () -> [T] = || a; g() } fn n(a: [T]) -> [T] { m(a) } }",
        ),
        // Generics that the header names without declaring them.
        (
            c,
            "impl C for [T] { fn m(a) { a } fn n(a: [T]) -> [T] { a } }",
            "impl C for [T] where [T]: Value { fn m(a: [T]) -> [T] { a } fn n(a: [T]) -> [T] { a } }",
        ),
        // Generics keep their names whatever the order in which the header uses them.
        (
            "struct P<A, B>(A, B) trait K<Self> { fn k(a: Self) -> Self; }",
            "impl<X, Y> K for P<Y, X> where X: Num { fn k(a) { a } }",
            "impl<X, Y> K for P<Y, X> where X: Num ⇨ where Y: Value, X: Num + Value { fn k(a: P<Y, X>) -> P<Y, X> { a } }",
        ),
        // A written clause that states all is not repeated.
        (
            c,
            "impl<T> C for [T] where [T]: Value { fn m(a) { a } fn n(a) { a } }",
            "impl<T> C for [T] where [T]: Value { fn m(a: [T]) -> [T] { a } fn n(a: [T]) -> [T] { a } }",
        ),
        (
            c,
            "impl<T> C for [T] where nothing { fn m(a) { a } fn n(a) { a } }",
            "impl<T> C for [T] where nothing ⇨ where T: Value { fn m(a: [T]) -> [T] { a } fn n(a: [T]) -> [T] { a } }",
        ),
        // A hole asks for what is inferred, with the generics that inference adds.
        (
            src_out,
            "trait D<Self> { fn d(a: Self) -> int; } struct W<T>(T) impl<T> D for W<T> where T: Src<Out = _>, .. { fn d(a) { get(a.0); 0 } }",
            "trait D<Self> { fn d(a: Self) -> int; } struct W<T>(T) impl<T, B> D for W<T> where T: Src<Out = _>, .. ⇨ where T: Src <Out = B>, T: Value, B: Value { fn d(a: W<T>) -> int { get(a.0); 0 } }",
        ),
        // A header that declares no generics gets them all if inference adds some.
        (
            src_out,
            "trait D<Self> { fn d(a: Self) -> int; } struct W<T>(T) impl D for W<T> { fn d(a) { get(a.0); 0 } }",
            "trait D<Self> { fn d(a: Self) -> int; } struct W<T>(T) impl<T, B> D for W<T> where T: Src <Out = B>, T: Value, B: Value { fn d(a: W<T>) -> int { get(a.0); 0 } }",
        ),
        // Not if inference merges two that it names: no list declares them as the header uses
        // them.
        (
            src_out,
            "trait D<Self> { fn d(a: Self) -> int; } struct P<X, Y>(X, Y) impl D for P<T, U> { fn d(a) { let b = [a.0, a.1]; get(a.0); 0 } }",
            "trait D<Self> { fn d(a: Self) -> int; } struct P<X, Y>(X, Y) impl D for P<T, U> where T: Src <Out = B>, T: Value, B: Value, [T]: Value { fn d(a: P<T, T>) -> int { let b: [T] = [a.0, a.1]; get(a.0); 0 } }",
        ),
        // The impl itself, written in its clause, does not give what its trait asks.
        (
            child,
            "impl<T> Child for [T] where [T]: Child, .. { fn c(a) { p(a) } }",
            "impl<T> Child for [T] where [T]: Child, .. ⇨ where [T]: Parent { fn c(a: [T]) -> int { p(a) } }",
        ),
        (
            child,
            "impl<T> Child for [T] where [T]: Parent { fn c(a) { p(a) } }",
            "impl<T> Child for [T] where [T]: Parent { fn c(a: [T]) -> int { p(a) } }",
        ),
        // The hints end the header, before what follows it.
        (
            c,
            "impl C for [T] // an impl\n{ fn m(a) { a } fn n(a) { a } }",
            "impl C for [T] where [T]: Value // an impl\n{ fn m(a: [T]) -> [T] { a } fn n(a: [T]) -> [T] { a } }",
        ),
        // A concrete impl has none.
        (
            c,
            "impl C for int { fn m(a) { a + 1 } fn n(a) { m(a) } }",
            "impl C for int { fn m(a: int) -> int { a + 1 } fn n(a: int) -> int { m(a) } }",
        ),
    ] {
        let src = format!("{prelude} {src}");
        let mut compiler = compile_source(&src);
        assert_eq!(
            annotated_ide_source(&mut compiler, &src),
            format!("{prelude} {expected}")
        );
    }
}

/// The light annotations of an impl hide what they hide of a function.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_of_an_impl_header_hide_what_they_hide_of_a_function() {
    let src =
        "trait C<Self> { fn m(a: Self) -> Self; } impl<T> C for [T] where T: Num { fn m(a) { a } }";
    let mut compiler = compile_source(src);
    assert_eq!(
        annotated_ide_source(&mut compiler, src),
        "trait C<Self> { fn m(a: Self) -> Self; } impl<T> C for [T] where T: Num ⇨ where T: Num + Value { fn m(a: [T]) -> [T] { a } }"
    );
    assert_eq!(
        light_annotated_ide_source(&mut compiler, src),
        "trait C<Self> { fn m(a: Self) -> Self; } impl<T> C for [T] where T: Num { fn m(a: [T]) -> [T] { a } }"
    );
}

/// What the light annotations hide is not more than a written `where` clause tells.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn light_annotations_do_not_repeat_a_written_where_clause_for_what_they_hide() {
    let src = "fn f<T>(x: T) -> T where T: Num { x }";
    let mut compiler = annotation_compiler();
    assert!(compiler.compile(src).is_none(), "{src}");
    assert_eq!(
        annotated_ide_source(&mut compiler, src),
        "fn f<T>(x: T) -> T where T: Num ⇨ where T: Num + Value { x }"
    );
    assert_eq!(light_annotated_ide_source(&mut compiler, src), src);
    // A requirement that the light annotations hide as a parent of a written one is not more.
    let src = "trait Source<Self |-> ! E> { fn src(x: Self) -> int ! E; }\ntrait Child<Self>: Source<Self> { fn chi(x: Self) -> int; }\nfn f<T>(x: T) where T: Child, T: Value, .. { src(x) }";
    let mut compiler = annotation_compiler();
    assert!(compiler.compile(src).is_none(), "{src}");
    assert_eq!(
        light_annotated_ide_source(&mut compiler, src),
        src.replace("(x: T) where", "(x: T) -> int where")
    );
    // The full ones show it, as it tells the effect.
    assert_eq!(
        annotated_ide_source(&mut compiler, src),
        src.replace("(x: T) where", "(x: T) -> int ! e₀ where")
            .replace("fn f<T>", "fn f<T ! e₀>")
            .replace(
                ".. {",
                ".. ⇨ where T: Child + Value, T: Source < ! E = e₀> {"
            )
    );
}

/// The effects of a function are shown also where its written return type needs no hint.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn annotations_show_effects_beside_a_written_generic_return_type() {
    for (src, expected) in [
        (
            "fn f<T>(x: T) -> T { panic(\"no\"); x }",
            "fn f<T>(x: T) -> T ! fallible { panic(msg: \"no\"); x }",
        ),
        (
            "fn f<T>(x: T, g: (T) -> T) -> T { g(x) }",
            "fn f<T ! e₀>(x: T, g: (T) -> T ⇨ (T) -> T ! e₀) -> T ! e₀ { g(x) }",
        ),
        // Before a written `where` clause.
        (
            "fn f<T>(x: T) -> T where T: Value { panic(\"no\"); x }",
            "fn f<T>(x: T) -> T ! fallible where T: Value",
        ),
        (
            "fn f<T>(x: T) -> int where T: Value { panic(\"no\"); 1 }",
            "fn f<T>(x: T) -> int ! fallible where T: Value",
        ),
        (
            "fn f<T>(x: T) -> _ where T: Value { panic(\"no\"); x }",
            "fn f<T, B>(x: T) -> _ ⇨ B ! fallible where T: Value",
        ),
    ] {
        let mut compiler = compile_source(src);
        let annotated = annotated_ide_source(&mut compiler, src);
        assert!(annotated.starts_with(expected), "{annotated}");
    }
}

/// A local that stands for an argument is hinted by the signature, and the hints of a header come
/// right after it, before anything that follows it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_hint_a_header_once_and_right_after_it() {
    for (src, expected) in [
        // An argument that a lambda captures.
        (
            "fn m(a) { let g = || a; g() }",
            "fn m<A>(a: A) -> A where A: Value { let g: () -> A = || a; g() }",
        ),
        (
            "fn m() { let mut x = 1; let g = || x; g() }",
            "fn m<A>() -> A where A: Num + Value { let mut x: A = 1; let g: () -> A = || x; g() }",
        ),
        (
            "fn f(xs: &mut [int]) -> int { let g = |i| { let j = xs[i]; i }; g(0) }",
            "fn f(xs: &mut [int]) -> int ! fallible { let g: (int) -> int ! fallible = |i| { let j: int = xs[i]; i }; g(0) }",
        ),
        // A comment after the header.
        (
            "fn f(a) // comment\n{ a }",
            "fn f<A>(a: A) -> A where A: Value // comment\n{ a }",
        ),
    ] {
        let mut compiler = compile_source(src);
        assert_eq!(annotated_ide_source(&mut compiler, src), expected);
    }
}

/// What an impl publishes is the same wherever it is placed among the impls that it uses: a
/// circle of prerequisites through traits with outputs holds no more for an impl that could
/// apply than it does when one is selected.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ide_annotations_of_an_impl_do_not_depend_on_its_place() {
    let header = indoc! { r#"
        struct W<A, F>(A, F)
        trait Src<Self |-> Out> { fn src(x: Self) -> Out; }
        trait Mk<Self |-> Out> { fn mk(x: Self) -> Out; }
        trait Tg<Self |-> Out> { fn tg(x: Self) -> Out; }
        trait Tr<A, B |-> Out> { fn tr(x: A, y: B) -> Out; }
        trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }
        trait Outer<Self |-> Out> { fn outer(x: Self) -> Out; }
        impl<S, T> Tr for <A = [S], B = T |-> Out = bool> where W<[S], T>: Tg<Out = int> { fn tr(x: [S], y: T) -> bool { true } }
        impl<S> Pick for <Self = [S] |-> Out = bool> { fn pick(x: [S]) -> bool { true } }
    "# };
    let outer = "impl<A, R> Outer for <Self = [A] |-> Out = (R,)> where [A]: Pick<Out = R>, [A]: Src<Out = int> { fn outer(x: [A]) -> (R,) { (pick(x),) } }\n";
    let used = indoc! { r#"
        impl<S, V, U> Tg for <Self = W<[S], V> |-> Out = int> where [S]: Src<Out = U>, Tr<A = [S], B = V |-> Out = U> { fn tg(x: W<[S], V>) -> int { 1 } }
        impl<S, U> Mk for <Self = [S] |-> Out = int> where [S]: Src<Out = U> { fn mk(x: [S]) -> int { 1 } }
        impl<S, U, V> Pick for <Self = [S] |-> Out = [bool]> where Tr<A = [S], B = V |-> Out = bool>, [S]: Mk<Out = U>, Tr<A = [S], B = U |-> Out = V> { fn pick(x: [S]) -> [bool] { [true] } }
    "# };
    let annotated_outer = |src: &str| {
        let mut compiler = compile_source(src);
        annotated_ide_source(&mut compiler, src)
            .lines()
            .find(|line| line.contains("Outer for"))
            .expect("the impl of `Outer`")
            .to_string()
    };
    let before = annotated_outer(&format!("{header}{outer}{used}"));
    let after = annotated_outer(&format!("{header}{used}{outer}"));
    assert_eq!(before, after);
    assert!(before.contains("-> (R,) ⇨ (bool,)"), "{before}");
}
