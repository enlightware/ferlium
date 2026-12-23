// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use indoc::indoc;

#[cfg(target_arch = "wasm32")]
use crate::harness::RunMode;
use crate::harness::{
    TestSession, bool, expected_array, float, get_array_property_value, get_property_value, int,
    set_array_property_value, set_property_value, signature, string, unit, variant_0, variant_t1,
    variant_tn,
};
use ferlium::{
    compiler::error::{
        CompilationErrorImpl, DuplicatedVariantContext, InvalidLoopControlKind, LoopControlKind,
        MutabilityMustBeWhat, RuntimeErrorKind, SandboxViolationKind, SourceFailureKind,
    },
    eval::EvalCtx,
    execution::ReferenceInterpreterLimits,
    format::FormatWith,
    hir::interpreter::eval_function_with_ctx,
    hir::value::Value,
    hir::{ENodeArena, ENodeId, NodeKind},
    std::{
        array::{array_type_generic, int_array_type},
        math::{float_type, int_type},
    },
    types::r#type::{Type, TypeKind, TypeVar, tuple_type},
    types::{
        mutability::MutType,
        type_scheme::{ProjectionRequirementKind, PubTypeConstraint},
    },
};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn whitespace() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(""), unit());
    assert_val_eq!(session.run(" "), unit());
    assert_val_eq!(session.run("\t"), unit());
    assert_val_eq!(session.run(" \t"), unit());
    assert_val_eq!(session.run("\t "), unit());
    assert_val_eq!(session.run("\t \t  \t\t\t"), unit());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn literals() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("42"), int(42));
    assert_val_eq!(session.run("from_int(42)"), int(42));
    assert_val_eq!(session.run("true"), bool(true));
    assert_val_eq!(session.run("false"), bool(false));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn black_box_preserves_its_argument() {
    let mut session = TestSession::new();
    session.allow_experimental();
    assert_val_eq!(session.run("black_box(1 + 1)"), int(2));
    assert_val_eq!(session.run("black_box(\"opaque\")"), string("opaque"));
    assert_val_eq!(
        session.run("black_box((42, \"opaque\"))"),
        tuple!(int(42), string("opaque"))
    );
    assert_val_eq!(
        session.run("black_box([1, 2, 3])"),
        array![int(1), int(2), int(3)]
    );
    assert_val_eq!(
        session.run("let value = \"x\"; let copy = black_box(value); (value, copy)"),
        tuple!(string("x"), string("x"))
    );
    assert_val_eq!(
        session.run(
            "fn copy(value: string) -> string { black_box(value) }
             let value = \"x\"; (copy(value), value)",
        ),
        tuple!(string("x"), string("x"))
    );
    assert_val_eq!(
        session.run(
            "let opaque = black_box;
             let value = \"x\"; let copy = opaque(value); (value, copy)",
        ),
        tuple!(string("x"), string("x"))
    );
    assert_val_eq!(
        session.run("let offset = 40; let f = black_box(|x| x + offset); f(2)"),
        int(42)
    );
    assert_val_eq!(
        session.run(
            r#"
            subscript cell<T>(slot: &mut T) -> T
            where nothing {
                ref {
                    let local = slot;
                    yield local
                }
            }
            fn read_with(accessor: subscript(&mut _) -> _ ref) -> int {
                let mut number = 42;
                number->[accessor]
            }
            read_with(black_box(cell))
        "#,
        ),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn raw_identifiers() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn r#fn(r#pub) { r#pub + 1 } r#fn(41)"),
        int(42)
    );
    assert_val_eq!(session.run("({r#type: 1}: {r#type: int}).r#type"), int(1));
    assert_val_eq!(
        session.run("let { r#type } = {r#type: 42}; r#type"),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unicode_identifiers() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let élève٢ = 42; élève٢"), int(42));
    assert_val_eq!(session.run("let 𐐨𐒢 = 42; 𐐨𐒢"), int(42));
    assert_val_eq!(session.run("let r#élève٢ = 42; r#élève٢"), int(42));
    assert_val_eq!(session.run("'boucle٢: loop { break 'boucle٢ 42 }"), int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn non_owning_deferred_local_storage_does_not_leave_value_constraint() {
    let mut session = TestSession::new();
    let module_id = session
        .compile("fn f(slot) { let copy = slot; () }")
        .module_id;
    let module = session.session().expect_fresh_module(module_id);
    let rendered = module.format_with(&session.session().modules()).to_string();
    assert!(
        rendered.contains("fn f<A>(slot: A) -> ()"),
        "expected f to remain unconstrained, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("where A: Value"),
        "unexpected Value constraint from non-owning deferred local storage:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn binary_literals() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("0b0"), int(0));
    assert_val_eq!(session.run("0b1"), int(1));
    assert_val_eq!(session.run("0b10"), int(2));
    assert_val_eq!(session.run("0b101"), int(5));
    assert_val_eq!(session.run("0b1111"), int(15));
    assert_val_eq!(session.run("0b10000000"), int(128));
    assert_val_eq!(session.run("-0b101"), int(-5));
    assert_val_eq!(session.run("0b101 + 0b011"), int(8));
    assert_val_eq!(session.run("bit_and(0b1100, 0b1010)"), int(8));
    assert_val_eq!(session.run("let x = 0b1010; x"), int(10));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hex_literals() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("0x0"), int(0));
    assert_val_eq!(session.run("0x1"), int(1));
    assert_val_eq!(session.run("0xa"), int(10));
    assert_val_eq!(session.run("0xA"), int(10));
    assert_val_eq!(session.run("0xff"), int(255));
    assert_val_eq!(session.run("0xFF"), int(255));
    assert_val_eq!(session.run("0xFf"), int(255));
    assert_val_eq!(session.run("0x100"), int(256));
    assert_val_eq!(session.run("0xdedbeef"), int(0xdedbeef));
    assert_val_eq!(session.run("-0xff"), int(-255));
    assert_val_eq!(session.run("0x10 + 0x20"), int(48));
    assert_val_eq!(session.run("bit_and(0xff00, 0x0ff0)"), int(0x0f00));
    assert_val_eq!(session.run("let x = 0xcafe; x"), int(0xcafe));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn comments() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("42 // comment"), int(42));
    assert_val_eq!(session.run("42 //comment"), int(42));
    assert_val_eq!(session.run("42 //comment // //"), int(42));
    assert_val_eq!(session.run("42 // comment\n"), int(42));
    assert_val_eq!(session.run("42 // comment\n // comment"), int(42));
    assert_val_eq!(session.run("// comment\n42"), int(42));
    assert_val_eq!(session.run("42 /* comment */"), int(42));
    assert_val_eq!(session.run("42 /**comment**/"), int(42));
    assert_val_eq!(session.run("/* comment */ 42"), int(42));
    assert_val_eq!(session.run("/*\ncomment\n*/ 42"), int(42));
    assert_val_eq!(session.run("/*\ncomment\n*/ 42 // comment"), int(42));
    assert_val_eq!(
        session.run("/*\ncomment\n*/\n/* yeah */ 42 // comment\n/* sure */\n// ///comment"),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn doc_comments() {
    let mut session = TestSession::new();
    assert_eq!(
        session
            .compile_and_get_fn_def("/// function\nfn f() {}", "f")
            .doc,
        Some("function".into())
    );
    assert_eq!(
        session
            .compile_and_get_fn_def("/// function with\n/// two lines doc\nfn f() {}", "f")
            .doc,
        Some("function with\ntwo lines doc".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blocks() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("{}"), unit());
    assert_val_eq!(session.run("{ 1 }"), int(1));
    assert_val_eq!(session.run("{ true; 1 }"), int(1));
    assert_val_eq!(session.run("{ 1; true }"), bool(true));
    assert_val_eq!(session.run("{ {} }"), unit());
    assert_val_eq!(session.run("{ { 1 } }"), int(1));
    assert_val_eq!(session.run("{ {}; 1 }"), int(1));
    assert_val_eq!(session.run("{ { true }; 1 }"), int(1));
    assert_val_eq!(session.run("{ { 1 }; true }"), bool(true));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn equalities() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("42 == 42"), bool(true));
    assert_val_eq!(session.run("41 == 42"), bool(false));
    assert_val_eq!(session.run("42 != 42"), bool(false));
    assert_val_eq!(session.run("41 != 42"), bool(true));
    session
        .fail_compilation("1 == true")
        .expect_trait_impl_not_found("Num", &["Self = bool"]);
    assert_val_eq!(session.run("true == true"), bool(true));
    assert_val_eq!(session.run("true == false"), bool(false));
    assert_val_eq!(session.run("true != true"), bool(false));
    assert_val_eq!(session.run("true != false"), bool(true));
    assert_val_eq!(session.run("() == ()"), bool(true));
    assert_val_eq!(session.run("() != ()"), bool(false));
    session
        .fail_compilation("() == ((1: int),)")
        .expect_type_mismatch("(int,)", "()");
    assert_val_eq!(session.run("(1,) == (1,)"), bool(true));
    assert_val_eq!(session.run("(1,) != (1,)"), bool(false));
    assert_val_eq!(session.run("(1,) == (2,)"), bool(false));
    assert_val_eq!(session.run("(1,) != (2,)"), bool(true));
    assert_val_eq!(session.run("(1,true) == (1,true)"), bool(true));
    assert_val_eq!(session.run("(1,true) != (1,true)"), bool(false));
    assert_val_eq!(session.run("(1,true) == (2,true)"), bool(false));
    assert_val_eq!(session.run("(1,true) != (2,true)"), bool(true));
    assert_val_eq!(session.run("(1,true) == (1,false)"), bool(false));
    assert_val_eq!(session.run("(1,true) != (1,false)"), bool(true));
    assert_val_eq!(
        session.run("({ a: 1, b: true } == { a: 1, b: true })"),
        bool(true)
    );
    assert_val_eq!(
        session.run("({ a: 1, b: true } != { a: 1, b: true })"),
        bool(false)
    );
    assert_val_eq!(
        session.run("({ a: 1, b: true } == { a: 2, b: true })"),
        bool(false)
    );
    assert_val_eq!(
        session.run("({ a: 1, b: true } != { a: 2, b: true })"),
        bool(true)
    );
    assert_val_eq!(
        session.run("({ a: 1, b: true } == { a: 1, b: false })"),
        bool(false)
    );
    assert_val_eq!(
        session.run("({ a: 1, b: true } != { a: 1, b: false })"),
        bool(true)
    );
    assert_val_eq!(session.run("Some == Some"), bool(true));
    assert_val_eq!(session.run("Some == None"), bool(false));
    assert_val_eq!(
        session.run("Some(\"melon\") == Some(\"melon\")"),
        bool(true)
    );
    assert_val_eq!(
        session.run("Some(\"melon\") == Some(\"apple\")"),
        bool(false)
    );
    session.fail_compilation("[] == []").expect_unbound_ty_var();
    session.fail_compilation("[] != []").expect_unbound_ty_var();
    assert_val_eq!(session.run("[] == [1]"), bool(false));
    assert_val_eq!(session.run("[] != [1]"), bool(true));
    assert_val_eq!(session.run("[1] == [1]"), bool(true));
    assert_val_eq!(session.run("[1] != [1]"), bool(false));
    assert_val_eq!(session.run("[1] == [2]"), bool(false));
    assert_val_eq!(session.run("[1] != [2]"), bool(true));
    assert_val_eq!(session.run("let a = [1, 1]; a[0] == a[1]"), bool(true));
    assert_val_eq!(session.run("let a = [1, 1]; a[0] != a[1]"), bool(false));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn local_variables() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let a = 1 ; a"), int(1));
    assert_val_eq!(session.run("let mut a = 1 ; a"), int(1));
    assert_val_eq!(session.run("let mut a = 1 ; a = 2; a"), int(2));
    assert_val_eq!(session.run("let a = true ; a"), bool(true));
    assert_val_eq!(session.run("let mut a = true ; a"), bool(true));
    assert_val_eq!(session.run("let mut a = true ; a = false; a"), bool(false));
    assert_val_eq!(
        session.run("let mut a = [1, 2]; a = [3, 4, 5]; a"),
        int_a![3, 4, 5]
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2]; a = [3]; a == [3]"),
        bool(true)
    );
    assert_val_eq!(
        session.run("let mut a = (1, true); a = (2, false); a == (2, false)"),
        bool(true)
    );
    assert_val_eq!(session.run("let f = || 1; let a = f(); a"), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn let_destructuring() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let tuple = (1, 2); let (x, y) = tuple; (x, y)"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(session.run("let (mut a, _) = (1, 2); a = 10; a"), int(10));
    assert_val_eq!(
        session.run("let { x, y: (a, _) } = { x: 1, y: (2, 3) }; (x, a)"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run("let (_, x, _, _, y, _) = (1, 2, 3, 4, 5, 6); (x, y)"),
        int_tuple!(2, 5)
    );
    assert_val_eq!(
        session.run("let (n, ok) = (1, true); if ok { n } else { 0 }"),
        int(1)
    );

    set_property_value(0);
    assert_val_eq!(
        session.run(indoc! { r#"
            fn next_pair() {
                @props::my_scope.my_var = @props::my_scope.my_var + 1;
                (@props::my_scope.my_var, @props::my_scope.my_var)
            }

            let (a, b) = next_pair();
            a + b
        "# }),
        int(2)
    );
    assert_eq!(get_property_value(), 1);

    match session
        .fail_compilation("let { x, y: (x, _) } = { x: 1, y: (2, 3) }; x")
        .into_inner()
    {
        CompilationErrorImpl::IdentifierBoundMoreThanOnceInAPattern { .. } => {}
        error => panic!("unexpected error: {error:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_token_span_covers_a_whole_unicode_character() {
    let mut session = TestSession::new();
    let source = "let é = 1; 💀";
    let CompilationErrorImpl::ParsingFailed(errors) = session.fail_compilation(source).into_inner()
    else {
        panic!("expected a parse error")
    };
    assert_eq!(&source[errors[0].1.as_range()], "💀");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn missing_statement_separator() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    for source in [
        "let mut s = 0; for i in 0..3 { s += i }\ns",
        "loop { break } 3",
        "if true { () } 3",
        "if true { () } else { () } 3",
        "match true { true => (), false => () } 3",
        "{ () } 3",
        "effects_unsafe { () } 3",
        "{ a: 1 } 3",
        "let r = { a: 3 } r.a",
        "struct S { a: int } S { a: 1 } 3",
        "struct S { a: int } let r = S { a: 3 } r.a",
        "let f = || { 3 } f()",
    ] {
        let CompilationErrorImpl::ParsingFailed(errors) =
            session.fail_compilation(source).into_inner()
        else {
            panic!("expected a parse error for {source}")
        };
        let [(message, span)] = errors.as_slice() else {
            panic!("{errors:?}")
        };
        assert_eq!(message, "Insert `;` after this closing brace", "{source}");
        assert_eq!(&source[span.as_range()], "}");
        let mut repaired = source.to_owned();
        repaired.insert(span.end_usize(), ';');
        assert_val_eq!(session.run(&repaired), int(3));
    }

    for source in [
        "1 // }\n42",
        r#""}" 42"#,
        "fn f() { 1 } else { 2 }",
        "let x = 1 x",
        "for i in 0..3 { () } else { () }",
        "for i in 0..3 { () }; let a = 1 a",
    ] {
        let CompilationErrorImpl::ParsingFailed(errors) =
            session.fail_compilation(source).into_inner()
        else {
            panic!("expected a parse error")
        };
        assert!(
            errors
                .iter()
                .all(|(message, _)| !message.contains("after this closing brace")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loop_destructuring() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut s = "";
            for (i, value) in ["zero", "one", "two"] |> enumerate() {
                s = f"{s}{i}={value};"
            };
            s
        "# }),
        string("0=zero;1=one;2=two;")
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut s = 0;
            for { l, r } in [{ l: 1, r: 2 }, { l: 3, r: 4 }] {
                s += l + r
            };
            s
        "# }),
        int(10)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut s = 0;
            for (_, value) in [(0, 1), (1, 2), (2, 3)] {
                s += value
            };
            s
        "# }),
        int(6)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut total = 0;
            for (mut value, _) in [(1, 0), (2, 0)] {
                value += 10; total += value
            };
            total
        "# }),
        int(23)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut count = 0;
            for (_, _) in [(1, 2), (3, 4)] {
                count += 1
            };
            count
        "# }),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_annotation_in_let() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let a: int = 1 ; a"), int(1));
    assert_val_eq!(session.run("let a: float = 1 ; a"), float(1.0));
    assert_val_eq!(session.run("let a: [int] = [] ; a"), int_a![]);
    let fn_def = session.compile_and_get_fn_def("fn id(x) { let a: [_] = x; a }", "id");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args.len(), 1);
    let gen_array_type = array_type_generic();
    assert_eq!(fn_ty.args[0].ty, gen_array_type);
    assert_eq!(fn_ty.ret, gen_array_type);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_annotation_in_fn() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("fn id(x: int) { x } id(0)"), int(0));
    assert_val_eq!(session.run("fn id(x: float) { x } id(0)"), float(0.0));
    assert_val_eq!(session.run("fn id(x: [int]) { x } id([])"), int_a![]);
    assert_val_eq!(session.run("fn id(x) -> int { x } id(0)"), int(0));
    assert_val_eq!(session.run("fn id(x) -> float { x } id(0)"), float(0.0));
    assert_val_eq!(session.run("fn id(x) -> [int] { x } id([])"), int_a![]);
    let gen_array_type = array_type_generic();
    let fn_def = session.compile_and_get_fn_def("fn id(x: [_]) { x }", "id");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].mut_ty, MutType::constant());
    assert_eq!(fn_ty.args[0].ty, gen_array_type);
    assert_eq!(fn_ty.ret, gen_array_type);
    let fn_def = session.compile_and_get_fn_def("fn id(x: &mut [_]) { x }", "id");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].mut_ty, MutType::mutable());
    assert_eq!(fn_ty.args[0].ty, gen_array_type);
    assert_eq!(fn_ty.ret, gen_array_type);
    let fn_def = session.compile_and_get_fn_def("fn id(x) -> [_] { x }", "id");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].ty, gen_array_type);
    assert_eq!(fn_ty.ret, gen_array_type);
    let fn_def = session.compile_and_get_fn_def("fn mkt(a: int, b: float) { (a, b) }", "mkt");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].ty, int_type());
    assert_eq!(fn_ty.args[1].ty, float_type());
    assert_eq!(fn_ty.ret, tuple_type([int_type(), float_type()]));
    let fn_def = session.compile_and_get_fn_def("fn mkt(a, b) -> (int, float) { (a, b) }", "mkt");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].ty, int_type());
    assert_eq!(fn_ty.args[1].ty, float_type());
    assert_eq!(fn_ty.ret, tuple_type([int_type(), float_type()]));
    let fn_def = session.compile_and_get_fn_def("fn ist2(v) -> (_, _) { v }", "ist2");
    let fn_ty = fn_def.ty_scheme.ty();
    let gen0 = Type::variable_id(0);
    let gen1 = Type::variable_id(1);
    let gen_tuple2 = tuple_type([gen0, gen1]);
    assert_eq!(fn_ty.args[0].ty, gen_tuple2);
    assert_eq!(fn_ty.ret, gen_tuple2);
    let fn_def = session.compile_and_get_fn_def("fn f(v: &? int) { v = 1 }", "f");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].mut_ty, MutType::mutable());
    assert_eq!(fn_ty.args[0].ty, int_type());
    assert_eq!(fn_ty.ret, Type::unit());
    let fn_def = session.compile_and_get_fn_def("fn f(v: &? int) { v }", "f");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args[0].mut_ty, MutType::constant());
    assert_eq!(fn_ty.args[0].ty, int_type());
    assert_eq!(fn_ty.ret, int_type());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutability() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let mut a = 1 ; a = 2; a"), int(2));
    session
        .fail_compilation("let a = 1 ; a = 2; a")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    assert_val_eq!(session.run("let mut a = (1,) ; a.0 = 2; a.0"), int(2));
    session
        .fail_compilation("let a = (1,) ; a.0 = 2; a.0")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    assert_val_eq!(session.run("let mut a = [1] ; a[0] = 2; a[0]"), int(2));
    session
        .fail_compilation("let a = [1] ; a[0] = 2; a[0]")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    assert_val_eq!(
        session.run("let mut a = ([1], 1) ; a.0[0] = 2; a.0[0]"),
        int(2)
    );
    session
        .fail_compilation("let a = ([1], 1) ; a.0[0] = 2; a.0[0]")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn scalar_indexing() {
    let mut session = TestSession::new();
    for source in [
        "let x = 5; x[0]",
        "let x = -5; x[0]",
        "let x = 5; x[0]; 42",
        "let x = [5]; x[0][0]",
    ] {
        let error = session.fail_compilation(source);
        assert!(error.is_unbound_index_element(), "{source}: {error:?}");
    }
    // Neither access uniquely identifies the unresolved type.
    session
        .fail_compilation("let x = 5; (x[0], x[1])")
        .expect_unbound_ty_var();
    // Here the element type is known and the trait requirement failed.
    for source in [
        "let x = 5; x[0] + 1",
        "let mut x = 5; x[0] = 1",
        "let mut x = 5; x[0] += 1",
    ] {
        session
            .fail_compilation(source)
            .expect_trait_impl_not_found("Num", &["Self = [int]"]);
    }
    for source in [
        "let x: int = 5; x[0]",
        "let mut x: int = 5; x[0] = 1",
        "fn f(x: bool) { x[0] }",
        r#""abc"[0]"#,
    ] {
        let error = session.fail_compilation(source);
        assert!(error.is_invalid_index_receiver(), "{source}: {error:?}");
    }
    for source in [
        "[1][true]",
        "let x = 5; x[true]",
        "let x: [int] = true; x[0]",
        "let x: [int] = 5; x[0]",
        "let a = [1]; let b: bool = a[0]; b",
        "let a = []; a[true]",
    ] {
        let error = session.fail_compilation(source);
        assert!(
            !error.is_invalid_index_receiver() && !error.is_unbound_index_element(),
            "{source}: {error:?}"
        );
    }
    assert_val_eq!(session.run("let x = [5]; x[0] + 1"), int(6));
    assert_val_eq!(
        session.run("fn last(xs) { xs[-1] } last([[1], [2]])[0]"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_field_calls() {
    let mut session = TestSession::new();
    for source in [
        "let x = Some(1); x.unwrap()",
        "fn f(x: Option<int>) { x.unwrap() }",
        "let x = { a: 1 }; x.foo()",
        "let x = 5; x.foo()",
        "[1].len()",
        "let x = { foo: true }; x.foo()",
        "fn f(x: {foo: int}) { x.foo() }",
    ] {
        let error = session.fail_compilation(source);
        assert!(error.is_invalid_field_call(), "{source}: {error:?}");
    }
    for source in [
        "let x = Some(1); x.unwrap",
        "let x = { a: 1 }; x.missing.foo()",
        "let x = { foo: |v| v }; x.foo([1].len)",
        "let x = { foo: |a| a }; x.foo()",
        "let x = { foo: || true }; x.foo()()",
        "let x = { foo: |f| f(2) }; x.foo(true)",
        "fn f(x) { x.foo() } f(2)",
    ] {
        let error = session.fail_compilation(source);
        assert!(!error.is_invalid_field_call(), "{source}: {error:?}");
    }
    assert_val_eq!(session.run("let x = { foo: || 42 }; x.foo()"), int(42));
    assert_val_eq!(session.run("len([1])"), int(1));
    assert_val_eq!(
        session.run("let x = Some(1); match x { Some(n) => n, None => 0 }"),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn undeclared_assignment() {
    let mut session = TestSession::new();
    for source in [
        "x = 5",
        "x += 5",
        "x.a = 5",
        "x[0] = 5",
        "x.0 = 5",
        "x.a += 5",
        "fn f() { x = 5 }",
        "r#match = 1",
    ] {
        let error = session.fail_compilation(source);
        assert!(error.is_undeclared_assignment(), "{error:?}");
    }
    for source in ["let x = 1; x = 5", "fn x() { 1 } x = 5", "struct X; X = 5"] {
        session
            .fail_compilation(source)
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
    assert_val_eq!(session.run("let x = 5; x"), int(5));
    assert_val_eq!(session.run("let mut x = 0; x += 5; x"), int(5));
    assert_val_eq!(
        session.run("let mut x = { a: [0] }; x.a[0] += 5; x.a[0]"),
        int(5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_checks_destination_even_when_rhs_diverges() {
    for source in [
        "fn f() -> int { let x = 1; x = { return 1 }; 0 }",
        "fn f() -> int { let x = (1,); x.0 = { return 1 }; 0 }",
        "fn f() -> int { let x = [1]; x[0] = { return 1 }; 0 }",
    ] {
        TestSession::new()
            .fail_compilation(source)
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
    for source in [
        "fn f() -> int { undefined = { return 1 }; 0 }",
        "fn f() -> int { let mut x = [1]; x[missing_fn()] = { return 1 }; 0 }",
        "fn f() -> int { let mut x = [1]; x[true] = { return 1 }; 0 }",
    ] {
        TestSession::new().fail_compilation(source);
    }

    TestSession::new()
        .fail_compilation("fn f() -> int { { return 1 } = true + 1; 0 }")
        .expect_trait_impl_not_found("Num", &["Self = bool"]);
    TestSession::new()
        .fail_compilation("fn f() -> int { let mut x = true; x += { return 1 }; 0 }")
        .expect_trait_impl_not_found("Num", &["Self = bool"]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mut_function_parameters() {
    let mut session = TestSession::new();
    // basic: `mut` parameter is rebound as a mutable local, incremented, and returned
    assert_val_eq!(
        session.run(indoc! { r#"
            fn add_one(mut x) {
                x += 1;
                x
            }
            add_one(10)
        "# }),
        int(11)
    );
    // multiple mut parameters
    assert_val_eq!(
        session.run(indoc! { r#"
            fn swap_add(mut a, mut b) {
                let tmp = a;
                a = b;
                b = tmp;
                a + b
            }
            swap_add(3, 7)
        "# }),
        int(10)
    );
    // mut and non-mut parameters mixed
    assert_val_eq!(
        session.run(indoc! { r#"
            fn add_n(mut x, n) {
                x += n;
                x
            }
            add_n(5, 3)
        "# }),
        int(8)
    );
    // caller's value is not affected (value semantics)
    assert_val_eq!(
        session.run(indoc! { r#"
            fn increment(mut x) {
                x += 1;
                x
            }
            let a = 10;
            let b = increment(a);
            (a, b)
        "# }),
        int_tuple!(10, 11)
    );
    // with type annotation
    assert_val_eq!(
        session.run(indoc! { r#"
            fn add_one_typed(mut x: int) -> int {
                x += 1;
                x
            }
            add_one_typed(41)
        "# }),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn logic_operators() {
    let mut session = TestSession::new();
    // basic usage
    assert_val_eq!(session.run("not true"), bool(false));
    assert_val_eq!(session.run("not false"), bool(true));
    assert_val_eq!(session.run("not not true"), bool(true));
    assert_val_eq!(session.run("not not false"), bool(false));
    assert_val_eq!(session.run("not not not true"), bool(false));
    assert_val_eq!(session.run("not not not false"), bool(true));
    assert_val_eq!(session.run("true or false"), bool(true));
    assert_val_eq!(session.run("true and false"), bool(false));
    assert_val_eq!(session.run("true or true and false"), bool(true));
    assert_val_eq!(session.run("(true or true) and false"), bool(false));
    // short-circuiting validation
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if true or { a = 1; true } { b = 1 }; (a, b)"),
        int_tuple!(0, 1)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if false or { a = 1; true } { b = 1 }; (a, b)"),
        int_tuple!(1, 1)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if true or { a = 1; false } { b = 1 }; (a, b)"),
        int_tuple!(0, 1)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if false or { a = 1; false } { b = 1 }; (a, b)"),
        int_tuple!(1, 0)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if true and { a = 1; true } { b = 1 }; (a, b)"),
        int_tuple!(1, 1)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if false and { a = 1; true } { b = 1 }; (a, b)"),
        int_tuple!(0, 0)
    );
    assert_val_eq!(
        session.run("let mut a = 0; let mut b = 0; if true and { a = 1; false } { b = 1 }; (a, b)"),
        int_tuple!(1, 0)
    );
    assert_val_eq!(
        session
            .run("let mut a = 0; let mut b = 0; if false and { a = 1; false } { b = 1 }; (a, b)"),
        int_tuple!(0, 0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn arithmetic_operators() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("1+2"), int(3));
    assert_val_eq!(session.run("  1  + 2 "), int(3));
    assert_val_eq!(session.run("3*2"), int(6));
    assert_val_eq!(session.run("1-4"), int(-3));
    assert_val_eq!(session.run("-1"), int(-1));
    assert_val_eq!(session.run("--1"), int(1));
    assert_val_eq!(session.run("---1"), int(-1));
    assert_val_eq!(session.run("1---5"), int(-4));
    assert_val_eq!(session.run("1+--5"), int(6));
    assert_val_eq!(session.run("0-2-2"), int(-4));
    assert_val_eq!(session.run("0-(2-2)"), int(0));
    assert_val_eq!(session.run("1+2*3"), int(7));
    assert_val_eq!(session.run("1.0+2.0"), float(3.0));
    assert_val_eq!(session.run("  1.0  + 2.0 "), float(3.0));
    assert_val_eq!(session.run("3.0*2.0"), float(6.0));
    assert_val_eq!(session.run("1.0-4.0"), float(-3.0));
    assert_val_eq!(session.run("-1.0"), float(-1.0));
    assert_val_eq!(session.run("--1.0"), float(1.0));
    assert_val_eq!(session.run("---1.0"), float(-1.0));
    assert_val_eq!(session.run("1.0---5.0"), float(-4.0));
    assert_val_eq!(session.run("1.0+--5.0"), float(6.0));
    assert_val_eq!(session.run("0.0-2.0-2.0"), float(-4.0));
    assert_val_eq!(session.run("0.0-(2.0-2.0)"), float(0.0));
    assert_val_eq!(session.run("1.0+2.0*3.0"), float(7.0));
    assert_val_eq!(session.run("7 / 2"), float(3.5));
    assert_val_eq!(session.run("12 / 3 / 2"), float(2.0));
    assert_val_eq!(session.run("12 / (3 / 2)"), float(8.0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn comparison_operators() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("1 < 2"), bool(true));
    assert_val_eq!(session.run("1 <= 2"), bool(true));
    assert_val_eq!(session.run("1 > 2"), bool(false));
    assert_val_eq!(session.run("1 >= 2"), bool(false));
    assert_val_eq!(session.run("1 != 2"), bool(true));
    assert_val_eq!(session.run("1 == 2"), bool(false));
    assert_val_eq!(session.run("2 < 2"), bool(false));
    assert_val_eq!(session.run("2 <= 2"), bool(true));
    assert_val_eq!(session.run("2 > 2"), bool(false));
    assert_val_eq!(session.run("2 >= 2"), bool(true));
    assert_val_eq!(session.run("2 != 2"), bool(false));
    assert_val_eq!(session.run("2 == 2"), bool(true));
    assert_val_eq!(session.run("1.5 < 2.5"), bool(true));
    assert_val_eq!(session.run("1.5 <= 2.5"), bool(true));
    assert_val_eq!(session.run("1.5 > 2.5"), bool(false));
    assert_val_eq!(session.run("1.5 >= 2.5"), bool(false));
    assert_val_eq!(session.run("1.5 != 2.5"), bool(true));
    assert_val_eq!(session.run("1.5 == 2.5"), bool(false));
    assert_val_eq!(session.run("2.5 < 2.5"), bool(false));
    assert_val_eq!(session.run("2.5 <= 2.5"), bool(true));
    assert_val_eq!(session.run("2.5 > 2.5"), bool(false));
    assert_val_eq!(session.run("2.5 >= 2.5"), bool(true));
    assert_val_eq!(session.run("2.5 != 2.5"), bool(false));
    assert_val_eq!(session.run("2.5 == 2.5"), bool(true));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn float_literals_with_leading_zeros_in_fraction() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("1.05"), float(1.05));
    assert_val_eq!(session.run("0.05"), float(0.05));
    assert_val_eq!(session.run("1.005"), float(1.005));
    assert_val_eq!(session.run("-2.0625"), float(-2.0625));
    assert_val_eq!(
        session.run("[0.25, 1.05]"),
        expected_array(float_type(), [float(0.25), float(1.05)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn expression_grouping() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("(1)"), int(1));
    assert_val_eq!(session.run("((1))"), int(1));
    assert_val_eq!(session.run("(((1)))"), int(1));
    assert_val_eq!(session.run("(((1)))+((2))"), int(3));
    assert_val_eq!(session.run("1 + (2 * 3)"), int(7));
    assert_val_eq!(session.run("(1 + 2) * 3"), int(9));
    assert_val_eq!(session.run("1 + 2 * 3"), int(7));
    assert_val_eq!(session.run("1 * 2 + 3"), int(5));
    assert_val_eq!(session.run("1 * (2 + 3)"), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn if_expr() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("if 1 < 2 { () }"), unit());
    assert_val_eq!(session.run("if 1 < 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(session.run("if 1 <= 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(session.run("if 1 > 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 1 >= 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 1 != 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(session.run("if 1 == 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 2 < 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 2 <= 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(session.run("if 2 > 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 2 >= 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(session.run("if 2 != 2 { 1 } else { 2 }"), int(2));
    assert_val_eq!(session.run("if 2 == 2 { 1 } else { 2 }"), int(1));
    assert_val_eq!(
        session.run("if true { 1 } else if false { 2 } else { 3 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("if false { 1 } else if true { 2 } else { 3 }"),
        int(2)
    );
    assert_val_eq!(
        session.run("if false { 1 } else if false { 2 } else { 3 }"),
        int(3)
    );
    assert_val_eq!(
        session.run("if false { 1 } else if false { 2 } else if false { 3 } else { 4 }"),
        int(4)
    );
    assert_val_eq!(
        session.run("let mut a = 0; if false { a = 1 } else if false { a = 2 }; a"),
        int(0)
    );
    assert_val_eq!(
        session.run("let mut a = 0; if true { a = 1 } else if true { a = 2 }; a"),
        int(1)
    );
    assert_val_eq!(
        session.run("let mut a = 0; if false { a = 1 } else if true { a = 2 }; a"),
        int(2)
    );
    session
        .fail_compilation("fn a() { if true { 1 } }")
        .expect_trait_impl_not_found("Num", &["Self = ()"]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_survives_replacing_the_scrutinee() {
    // Only the payload is read after the write. A later use of the
    // scrutinee would force a copy on its own and hide the bug.
    for (binding, scrutinee) in [("", "v"), ("let w = v;", "w"), ("let mut w = v;", "w")] {
        for arm in ["v = Some(2); x", "let y = x; v = Some(2); y", "set(v, x)"] {
            let source = format!(
                r#"
                fn set(a: &mut Option<int>, b: int) -> int {{ a = Some(2); b }}
                let mut v: Option<int> = Some(1);
                {binding}
                let r = match {scrutinee} {{ Some(x) => {{ {arm} }}, None => 0 }};
                (r, v)
            "#
            );
            assert_val_eq!(
                TestSession::new().run(&source),
                tuple!(int(1), variant_t1("Some", int(2))),
                "{source}"
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_follows_fields_elements_and_nested_patterns() {
    for source in [
        r#"struct P { o: Option<int> }
           let mut p = P { o: Some(1) };
           let w = p.o;
           match w { Some(x) => { p.o = Some(2); x }, None => 0 }"#,
        r#"let mut p: [Option<int>] = [Some(1)];
           let w = p[0];
           match w { Some(x) => { p[0] = Some(2); x }, None => 0 }"#,
        r#"let mut v: Option<Option<int>> = Some(Some(1));
           let w = v;
           match w { Some(x) => match x { Some(y) => { v = None; y }, None => 5 }, None => 6 }"#,
        r#"let mut v = 1; let w = v;
           match w { 1 => { v = 2; w }, _ => 0 }"#,
        r#"let mut v = (1, 2); let w = v;
           match w { (1, 2) => { v = (3, 4); w.0 }, _ => 0 }"#,
    ] {
        assert_val_eq!(TestSession::new().run(source), int(1), "{source}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_keeps_owned_values_alive_across_writes() {
    let source = indoc! {r#"
        fn read(v: &mut Option<string>) -> string {
            let w = v;
            match w { Some(x) => { v = Some("b"); x }, None => "" }
        }
        fn count(v: &mut Option<[int]>) -> int {
            let w = v;
            match w { Some(x) => { v = None; len(x) }, None => 0 }
        }
        let mut v: Option<string> = Some("a");
        let a = read(v);
        let b = match v { Some(x) => { let y = x; v = Some("c"); y }, None => "" };
        let mut xs: Option<[int]> = Some([1, 2]);
        (a, b, count(xs))
    "#};
    assert_val_eq!(
        TestSession::new().run(source),
        tuple!(string("a"), string("b"), int(2))
    );
    let source = indoc! {r#"
        enum State { Idle, Name(string), Pair { s: string, n: int } }
        let mut v = State::Pair { s: "a", n: 1 };
        let w = v;
        let a = match w {
            State::Pair { s, n } => { v = State::Name("a long enough heap allocated string"); (s, n) },
            _ => ("", 0)
        };
        let cur = v;
        let b = match cur {
            State::Name(n) => { v = State::Idle; let mut junk = [1, 2, 3, 4, 5, 6, 7, 8]; f"{n}" },
            _ => ""
        };
        (a, b)
    "#};
    assert_val_eq!(
        TestSession::new().run(source),
        tuple!(
            tuple!(string("a"), int(1)),
            string("a long enough heap allocated string")
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_is_bound_anew_on_each_iteration() {
    let source = indoc! {r#"
        let mut v: Option<string> = Some("a");
        let mut out = "";
        let mut i = 0;
        loop {
            let w = v;
            match w { Some(x) => { v = Some(f"{x}{x}"); out = f"{out}{x}," }, None => break };
            i += 1;
            if i == 3 { v = None };
        };
        out
    "#};
    assert_val_eq!(TestSession::new().run(source), string("a,aa,aaaa,"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_survives_a_state_transition() {
    let source = indoc! {r#"
        enum State { Idle, Run(int), Done(string) }
        struct M { s: State, log: [int] }
        fn step(m: &mut M) {
            let s = m.s;
            match s {
                State::Idle => { m.s = State::Run(1) },
                State::Run(n) => {
                    m.s = if n > 2 { State::Done("ok") } else { State::Run(n + 1) };
                    array_append(m.log, n)
                },
                State::Done(t) => ()
            }
        }
        let mut m = M { s: State::Idle, log: [] };
        step(m); step(m); step(m); step(m); step(m);
        m.log
    "#};
    assert_val_eq!(
        TestSession::new().run(source),
        array![int(1), int(2), int(3)]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_survives_replacing_a_recursive_variant() {
    let source = indoc! {r#"
        enum Tree { Leaf(int), Node([Tree]) }
        fn flat(t: &mut Tree) -> int {
            let cur = t;
            match cur {
                Tree::Leaf(n) => { t = Tree::Node([]); n },
                Tree::Node(k) => { t = Tree::Leaf(0); len(k) }
            }
        }
        let mut t = Tree::Node([Tree::Leaf(1), Tree::Leaf(2)]);
        let a = flat(t);
        let mut u = Tree::Leaf(7);
        (a, flat(u))
    "#};
    assert_val_eq!(TestSession::new().run(source), int_tuple!(2, 7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_loops_reuse_writes_to_immutable_bindings() {
    // The innermost write reaches a read around every loop's back edge.
    // Restarting each inner loop from scratch takes exponentially many visits.
    let depth = 23;
    let mut body = String::from("x += 1;");
    for i in 0..depth {
        body = format!("let d{i} = x; loop {{ g += d{i}; {body} if b {{ break }}; }};");
    }
    TestSession::new().compile(&format!(
        "fn f(x: &mut int, b: bool) -> int {{ let mut g = 0; {body} g }} 1"
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_expr() {
    let mut session = TestSession::new();
    session
        .fail_compilation("match true {}")
        .into_inner()
        .into_empty_match_body()
        .unwrap();
    assert_val_eq!(session.run("match true { _ => 0 }"), int(0));
    assert_val_eq!(session.run("match true { true => 0, _ => 1 }"), int(0));
    assert_val_eq!(session.run("match false { true => 0, _ => 1 }"), int(1));
    assert_val_eq!(session.run("match true { true => 0, _ => 1, }"), int(0));
    assert_val_eq!(session.run("match true { false => 1, true => 0 }"), int(0));
    assert_val_eq!(
        session.run("match false { false => 1, true => 0, }"),
        int(1)
    );
    session
        .fail_compilation("match false { false => 1, true => 0, false => 2 }")
        .into_inner()
        .into_duplicated_literal_pattern()
        .unwrap();
    assert_eq!(
        session
            .fail_compilation("match A { A => 1, A => 2 }")
            .into_inner()
            .into_duplicated_variant()
            .unwrap()
            .3,
        DuplicatedVariantContext::Match
    );
    assert_val_eq!(session.run("let a = 0; match a { 0 => 1, _ => 3 }"), int(1));
    assert_val_eq!(
        session.run(
            "let a = -1; match a { -1 => true, 0 => false, -3 => false, 7 => false, _ => false }"
        ),
        bool(true)
    );
    session
        .fail_compilation("let a = 0; match a { 0 => 1 }")
        .into_inner()
        .into_type_values_cannot_be_enumerated()
        .unwrap();
    assert_val_eq!(session.run("let a = 1; match a { 0 => 1, _ => 3 }"), int(3));
    assert_val_eq!(
        session.run("let a = 0; match a { 0 => 1, 1 => 2, _ => 3 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("let a = 1; match a { 0 => 1, 1 => 2, _ => 3 }"),
        int(2)
    );
    assert_val_eq!(
        session.run("let a = 5; match a { 0 => 1, 1 => 2, _ => 3 }"),
        int(3)
    );
    assert_val_eq!(session.run("match testing::some_int(0) { _ => 0 }"), int(0));
    assert_val_eq!(
        session.run("match testing::some_int(0) { Some(x) => 1, None => 0 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("match testing::some_int(1) { Some(x) => x, None => 0 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("match testing::pair(1, 2) { Pair(a, b) => a + b }"),
        int(3)
    );
    session
        .fail_compilation("match testing::some_int(0) { None => 0 }")
        .expect_missing_match_variants("testing::Option<int>", &["Some"]);
    session
        .fail_compilation("match testing::some_int(0) { Some(x) => 0 }")
        .expect_missing_match_variants("testing::Option<int>", &["None"]);
    // TODO: add more complex literals (tuples, array) once optimisation is in place
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_coverage_preserves_inferred_inputs_and_payload_errors() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn f(x) { match x { Some(n) => n } } f(Some(42))"),
        int(42)
    );
    session
        .fail_compilation("fn f(x: A | B | C) { match x { B => 1 } }")
        .expect_missing_match_variants("A | B | C", &["A", "C"]);
    session
        .fail_compilation(
            "enum Empty {} enum E { A, B(Empty), C } fn f(e: E) { match e { A => 1 } }",
        )
        .expect_missing_match_variants("E", &["C"]);
    for source in [
        "fn f(x: Option<int>) { match x { Some(n) => n, Other => 0 } }",
        "fn f(x: Option<int>) { match x { Some(a, b) => a, None => 0 } }",
    ] {
        let error = session.fail_compilation(source);
        assert!(error.is_type_mismatch(), "{error:?}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_coverage_with_an_input_inferred_from_qualified_patterns() {
    let mut session = TestSession::new();
    session
        .fail_compilation("fn f(x) { match x { Ordering::Less => 0, Ordering::Equal => 1 } }")
        .expect_missing_match_variants("Ordering", &["Greater"]);
    session
        .fail_compilation("enum E { A, B } fn f(x) { match x { E::A => 0 } }")
        .expect_missing_match_variants("E", &["B"]);
    let error = session
        .fail_compilation("fn f(x) { match x { Option::Some(a, b) => a, Option::None => 0 } }");
    assert!(error.is_type_mismatch(), "{error:?}");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_coverage_uses_the_enum_known_when_lowering_the_arms() {
    let mut session = TestSession::new();
    let program = |arms: &str| {
        format!(
            "enum Empty {{}} enum E {{ A, B(Empty), C }} let g = |e| match e {{ {arms} }}; g(E::C)"
        )
    };
    session
        .fail_compilation(&program("A => 1"))
        .expect_missing_match_variants("E", &["B", "C"]);
    session
        .fail_compilation(&program("A => 1, C => 2"))
        .expect_missing_match_variants("E", &["B"]);
    assert_val_eq!(session.run(&program("A => 1, B(_b) => 0, C => 2")), int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_omits_uninhabited_named_enum_variants() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Never {}
            enum E {
                A(int),
                B(Never),
            }

            fn f(e: E) -> int {
                match e {
                    E::A(x) => x,
                }
            }

            f(E::A(42))
        "# }),
        int(42)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Never {}
            enum E {
                A(int),
                B(Never),
            }

            fn f(e: E) -> int {
                match e {
                    E::A(x) => x,
                    _ => 0,
                }
            }

            f(E::A(42))
        "# }),
        int(42)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Never {}
            enum E {
                A(int),
                B(Never),
            }

            fn f(e: E) -> int {
                match e {
                    E::A(x) => x,
                    E::B(_n) => panic("impossible"),
                }
            }

            f(E::A(42))
        "# }),
        int(42)
    );

    session
        .fail_compilation(indoc! { r#"
            enum E {
                A(int),
                B(bool),
            }

            fn f(e: E) -> int {
                match e {
                    E::A(x) => x,
                }
            }
        "# })
        .expect_missing_match_variants("E", &["B"]);
}

/// Whether a matched type has values is decided over the types it reaches, each once: here a ring
/// of enums each holding the next twice, which a walk along paths would go through 2^32 times.
/// Their other case holds a named type, so that none plainly has a value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_on_a_recursive_type_reaching_its_members_twice_is_prompt() {
    let n = 32;
    let ring = (0..n)
        .map(|i| format!("enum R{i} {{ A(R{j}, R{j}), N(Leaf) }}\n", j = (i + 1) % n))
        .collect::<String>();
    let src = format!(
        "enum Leaf {{ L(int) }}\n{ring}fn f() -> int {{\n    \
         let v = R0::A(R1::N(Leaf::L(1)), R1::N(Leaf::L(2)));\n    \
         match v {{ A(x, y) => match y {{ N(z) => match z {{ L(k) => k }}, A(a, b) => 0 }}, \
         N(x) => 0 }}\n}}\nf()"
    );
    assert_val_eq!(TestSession::new().run(&src), int(2));
    // A recursive type is uninhabited through an uninhabited part, not through its recursion.
    let program = |second_case: &str| {
        format!(
            "enum Empty {{}}\nenum T {{ A(T, Empty), {second_case} }}\n\
             enum Choice {{ Stop(int), Go(T) }}\n\
             fn f(c: Choice) -> int {{ match c {{ Stop(x) => x }} }}\nf(Choice::Stop(3))"
        )
    };
    assert_val_eq!(TestSession::new().run(&program("B(Empty)")), int(3));
    let expect_go_arm = |second_case: &str| {
        TestSession::new()
            .fail_compilation(&program(second_case))
            .expect_missing_match_variants("Choice", &["Go"]);
    };
    expect_go_arm("B(int)");
    // `B(T)` has no value only if `T` has none, which is what is asked: the recursion proves
    // nothing, so `T` counts as having values, although no case can be built. `C` is there for
    // the declaration, which rejects a type whose every case refers back to it.
    expect_go_arm("B(T), C(Empty)");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn empty_match_on_uninhabited_named_enum_is_never() {
    let mut session = TestSession::new();

    let fn_def = session.compile_and_get_fn_def(
        indoc! { r#"
            enum Never {}

            fn f(n: Never) {
                match n {}
            }
        "# },
        "f",
    );
    assert_eq!(fn_def.ty_scheme.ty().ret, Type::never());

    assert_eq!(
        session
            .compile_and_get_fn_def(
                indoc! { r#"
                    enum Never {}

                    fn f(n: Never) -> int {
                        match n {}
                    }
                "# },
                "f",
            )
            .ty_scheme
            .ty()
            .ret,
        int_type()
    );

    session.compile(indoc! { r#"
        enum Never {}

        fn f(n: Never) {
            match n {}
        }

        f
    "# });

    session
        .fail_compilation("match true {}")
        .into_inner()
        .into_empty_match_body()
        .unwrap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_tuples() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut a = [];
            for l in [false, true] {
                for r in [false, true] {
                    let v = match (l, r) {
                        (true, true) => 1,
                        (true, false) => 2,
                        (false, true) => 3,
                        (false, false) => 4,
                    };
                    array_append(a, v);
                }
            };
            a
        "# }),
        int_a![4, 3, 2, 1]
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut a = [];
            for l in [false, true] {
                for m in [false, true] {
                    for r in [false, true] {
                        let v = match (l, (m, r)) {
                            (true, (true, true)) => 1,
                            (true, (true, false)) => 2,
                            (true, (false, true)) => 3,
                            (true, (false, false)) => 4,
                            (false, (true, true)) => 5,
                            (false, (true, false)) => 6,
                            (false, (false, true)) => 7,
                            (false, (false, false)) => 8,
                        };
                        array_append(a, v);
                    }
                }
            };
            a
        "# }),
        int_a![8, 7, 6, 5, 4, 3, 2, 1]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_records() {
    let mut session = TestSession::new();
    // Basic record matching with default arm
    assert_val_eq!(
        session.run("match { x: true } { { x: true } => 1, _ => 0 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("match { x: false } { { x: true } => 1, _ => 0 }"),
        int(0)
    );

    for (source, expected, more) in [
        (
            "match { x: true } { { x: true } => 1 }",
            "{ x: false }",
            false,
        ),
        (
            "match { y: true, x: false } { { x: false, y: false } => 1 }",
            "{ x: false, y: true }",
            true,
        ),
    ] {
        let (_, _, missing, has_more) = session
            .fail_compilation(source)
            .into_inner()
            .into_non_exhaustive_pattern()
            .unwrap();
        assert_eq!(missing, expected);
        assert_eq!(has_more, more);
    }

    // Exhaustive matching on a single bool field
    assert_val_eq!(
        session.run("match { x: true } { { x: true } => 1, { x: false } => 0 }"),
        int(1)
    );
    assert_val_eq!(
        session.run("match { x: false } { { x: true } => 1, { x: false } => 0 }"),
        int(0)
    );

    // Exhaustive matching on two bool fields
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut a = [];
            for l in [false, true] {
                for r in [false, true] {
                    let v = match { x: l, y: r } {
                        { x: true,  y: true  } => 1,
                        { x: true,  y: false } => 2,
                        { x: false, y: true  } => 3,
                        { x: false, y: false } => 4,
                    };
                    array_append(a, v);
                }
            };
            a
        "# }),
        int_a![4, 3, 2, 1]
    );

    // Field order in patterns is irrelevant (alphabetical sorting is applied)
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut a = [];
            for l in [false, true] {
                for r in [false, true] {
                    let v = match { x: l, y: r } {
                        { y: true,  x: true  } => 1,
                        { y: false, x: true  } => 2,
                        { y: true,  x: false } => 3,
                        { y: false, x: false } => 4,
                    };
                    array_append(a, v);
                }
            };
            a
        "# }),
        int_a![4, 3, 2, 1]
    );

    // Duplicate patterns are rejected
    session
        .fail_compilation(
            "match { x: true } { { x: true } => 1, { x: true } => 2, { x: false } => 3 }",
        )
        .into_inner()
        .into_duplicated_literal_pattern()
        .unwrap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn tuple_creation() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("()"), unit());
    assert_val_eq!(session.run("(1,)"), int_tuple!(1));
    assert_val_eq!(session.run("(1, 2)"), int_tuple!(1, 2));
    assert_val_eq!(session.run("(1, 2, )"), int_tuple!(1, 2));
    assert_val_eq!(session.run("(1, 1)"), int_tuple!(1, 1));
    assert_val_eq!(session.run("(3, 1, 7)"), int_tuple!(3, 1, 7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn tuple_projection() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("(1,).0"), int(1));
    assert_val_eq!(session.run("(1,2).1"), int(2));
    assert_val_eq!(session.run("(1,(3, (2, 4, 5))).1.1.2"), int(5));
    assert_val_eq!(session.run("let a = (1,2); a.0"), int(1));
    assert_val_eq!(session.run("let a = (1,2); a.1"), int(2));
    assert_val_eq!(session.run("let f = || (1,2); f().1"), int(2));
    assert_val_eq!(
        session.run("let f = |x, y| (y == x.1.0); f((1,(2,1)), 2)"),
        bool(true)
    );
    assert_val_eq!(
        session.run("let f = |x, y| (x.1, x.1.0, y == x.1); f((1,(2,1)), (2,1)); ()"),
        unit()
    );
    assert_val_eq!(session.run("fn f(v) { v.1.2.3 } ()"), unit());
    for src in ["(1, 2).01", "let a = (1, 2); a.00"] {
        match session.fail_compilation(src).into_inner() {
            CompilationErrorImpl::ParsingFailed(errors) => {
                assert!(errors[0].0.contains("leading zeros"), "{errors:?}")
            }
            other => panic!("expected a parsing failure for {src}, got {other:?}"),
        }
    }
    assert_val_eq!(
        session.run("fn a(x) { x.0 } fn b(x) { x.1 } fn c(x) { (a(x), b(x)) } c((1,2))"),
        int_tuple!(1, 2)
    );
    // Keep the receiver shape open across a module boundary, including mutable forwarding.
    session
        .try_compile_module(
            "tuple_ops",
            indoc! { r#"
                pub fn second<T>(value: T) { value.1 }
                pub fn set_second<T>(value: &mut T, item: int) { value.1 = item; }
                pub fn forward<T>(value: &mut T) { set_second(value, 42); }
            "# },
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! { r#"
            use tuple_ops::*;
            struct Pair((), int)
            let mut tuple = ("prefix", 0);
            let mut named = Pair((), 0);
            forward(tuple);
            forward(named);
            (second(tuple), second(named))
        "# }),
        int_tuple!(42, 42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn static_function_arity() {
    let mut session = TestSession::new();
    let text = "fn a() { 0 } fn b(x) { x + 1 } fn c(x, y) { x + y }";
    assert_val_eq!(session.run(&format!("{text} a()")), int(0));
    session
        .fail_compilation(&format!("{text} b()"))
        .expect_wrong_number_of_arguments(1, 0);
    session
        .fail_compilation(&format!("{text} c()"))
        .expect_wrong_number_of_arguments(2, 0);
    session
        .fail_compilation(&format!("{text} a(1)"))
        .expect_wrong_number_of_arguments(0, 1);
    assert_val_eq!(session.run(&format!("{text} b(1)")), int(2));
    session
        .fail_compilation(&format!("{text} c(1)"))
        .expect_wrong_number_of_arguments(2, 1);
    session
        .fail_compilation(&format!("{text} a(1, 2)"))
        .expect_wrong_number_of_arguments(0, 2);
    session
        .fail_compilation(&format!("{text} b(1, 2)"))
        .expect_wrong_number_of_arguments(1, 2);
    assert_val_eq!(session.run(&format!("{text} c(1, 2)")), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_function_arity() {
    let mut session = TestSession::new();
    let text = "fn a() { 0 } fn b(x) { x + 1 } fn c(x, y) { x + y + 0 }";
    assert_val_eq!(session.run(&format!("{text} (a,).0()")), int(0));
    session
        .fail_compilation(&format!("{text} (b,).0()"))
        .expect_type_mismatch("(A) -> A", "() -> C ! e₀");
    session
        .fail_compilation(&format!("{text} (c,).0()"))
        .expect_type_mismatch("(A, A) -> A", "() -> C ! e₀");
    session
        .fail_compilation(&format!("{text} (a,).0(1)"))
        .expect_type_mismatch("() -> A", "(C) -> D ! e₀");
    assert_val_eq!(session.run(&format!("{text} (b,).0(1)")), int(2));
    session
        .fail_compilation(&format!("{text} (c,).0(1)"))
        .expect_type_mismatch("(A, A) -> A", "(C) -> D ! e₀");
    session
        .fail_compilation(&format!("{text} (a,).0(1, 2)"))
        .expect_type_mismatch("() -> A", "(C, D) -> E ! e₀");
    session
        .fail_compilation(&format!("{text} (b,).0(1, 2)"))
        .expect_type_mismatch("(A) -> A", "(C, D) -> E ! e₀");
    assert_val_eq!(session.run(&format!("{text} (c,).0(1, 2)")), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_function_arity_for_static_std_function_value() {
    let mut session = TestSession::new();
    session
        .fail_compilation("{map}(0, 0, 0) == 0")
        .expect_type_mismatch("(B, (C) -> D ! e₀) -> E ! e₁", "(F, G, H) -> I ! e₂");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_lambdas_capturing_only_dictionaries() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            "fn total(xs) { let add = |a, b| a + b; let mut t = 0; for x in xs { t = add(t, x) }; t } total([1, 2, 3])"
        ),
        int(6)
    );
    // A copy keeps the closure alive past the calls through it.
    assert_val_eq!(
        session.run(
            "fn twice(x) { let add = |a, b| a + b; let other = add; add(x, x) + other(x, 1) } twice(2)"
        ),
        int(7)
    );
    assert_val_eq!(
        session.run(
            "fn pair(x) { let add = |a, b| a + b; (add(x, 1), add) } let p = pair(2); p.0 + p.1(3, 4)"
        ),
        int(10)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn lambda() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let f = || 1; f()"), int(1));
    assert_val_eq!(session.run("let f = | | 1; f()"), int(1));
    assert_val_eq!(session.run("let f = |x| x; f(1)"), int(1));
    assert_val_eq!(session.run("let f = |x,| x; f(1)"), int(1));
    assert_val_eq!(session.run("let f = |x, y| x + y; f(1, 2)"), int(3));
    assert_val_eq!(session.run("let f = |x, y,| x + y; f(1, 2)"), int(3));
    assert_val_eq!(session.run("let f = |x, y| x + y; f(1, f(2, 3))"), int(6));
    assert_val_eq!(session.run("let f = |x, y| x + y; f(f(1, 2), 3)"), int(6));
    assert_val_eq!(
        session.run("let f = |x, y| x + y; f(f(1, 2), f(3, 4))"),
        int(10)
    );
    assert_val_eq!(
        session.run("let sq = |x| x * x; let inc = |x| x + 1; sq(inc(inc(2)))"),
        int(16)
    );
    session
        .fail_compilation("let id = |x| x; id(1); id(true)")
        .expect_trait_impl_not_found("Num", &["Self = bool"]);
    session
        .fail_compilation("let d = |x, y| (x, y + 1); d(true, 1); d(1, 2)")
        .expect_trait_impl_not_found("Num", &["Self = bool"]);
    assert_val_eq!(session.run("(||1)()"), int(1));
    assert_val_eq!(session.run("(|x| x.1)((1,2))"), int(2));
    assert_val_eq!(
        session.run("let f = |x| x[0] = 1; let mut a = [0]; f(a); a"),
        int_a!(1)
    );
    assert_val_eq!(session.run("fn a() { |x| x + x } a()((1: int))"), int(2));
    assert_val_eq!(
        session.run("fn a() { |x| x + x } a()((1: float))"),
        float(2.0)
    );
    session
        .fail_compilation(indoc! {"
            fn swap(a, b) {
            let t = a;
            a = b;
            b = t;
        }

        let a = || {
            let mut r = [1, 2];
            swap(r[0], r[0])
        };
        a()"})
        .as_mutable_paths_overlap()
        .unwrap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closures() {
    let mut session = TestSession::new();
    // Basic capture.
    assert_val_eq!(session.run("let a = 3.3; let f = || a; f()"), float(3.3));
    assert_val_eq!(session.run("let a = 3; let f = || a; (f(): int)"), int(3));
    assert_val_eq!(
        session.run("let a = 3; let f = || a; (f(): float)"),
        float(3.0)
    );
    // Capture in functions.
    assert_val_eq!(
        session.run("fn f() { let b = 1; |x| x + b } f()(1.0)"),
        float(2.0)
    );
    assert_val_eq!(
        session.run("fn f() { let b = 1; |x| x + b } (f()(1): int)"),
        int(2)
    );
    // Independence from outer mutation.
    assert_val_eq!(
        session.run("let mut a = 1; let f = || a; a = 2; f()"),
        int(1)
    );
    // Independence of outer from inner mutation.
    assert_val_eq!(
        session.run("let mut a = 1; let f = || { a = 2; a }; f(); a"),
        int(1)
    );
    // Statelessness of closures.
    assert_val_eq!(
        session.run("let mut a = 1; let f = || { a = a + 1; a }; f() + f()"),
        int(4)
    );
    // Deep copy of mutable structures (arrays)
    assert_val_eq!(
        session.run("let mut a = [1]; let f = || a[0]; a[0] = 2; f()"),
        int(1)
    );
    // Capture in nested scopes.
    assert_val_eq!(
        session.run("let f = || { let mut a = 1; let g = || a; a = 2; g() }; f()"),
        int(1)
    );
    assert_val_eq!(
        session.run("let a = 3.3; let f = || { let b = 1.2; || a + b }; f()()"),
        float(4.5)
    );
    assert_val_eq!(
        session.run("let a = 3; let f = || { let b = 1; || a + b }; (f()(): int)"),
        int(4)
    );
    assert_val_eq!(
        session.run("let a = 3; let f = || { let b: int = 1; || a + b }; f()()"),
        int(4)
    );
    assert_val_eq!(
        session.run("let a = \"hi\"; let f = || { let a = 3; let b: int = 1; || a + b }; f()()"),
        int(4)
    );
    // Capture in function calls.
    assert_val_eq!(
        session.run("fn plus0(f) { f() + 0.0 } let x = 2.0; plus0(|| x)"),
        float(2.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let a = 1; a"), int(1));
    assert_val_eq!(session.run("let mut a = 1; a = 2"), unit());
    assert_val_eq!(session.run("let mut a = 1; a = 2; a"), int(2));
    assert_val_eq!(session.run("let mut a = 1; let b = 2; a = b; a"), int(2));
    assert_val_eq!(session.run("let mut a = 1; let b = 2; a = b; b"), int(2));
    assert_val_eq!(
        session.run("let mut a = 1; let mut b = 2; a = b; b = a; b"),
        int(2)
    );
    assert_val_eq!(
        session.run("let mut a = (1, 2); a.0 = 3; a"),
        int_tuple!(3, 2)
    );
    assert_val_eq!(
        session.run("let mut a = ((1, 2), 3); a.0.1 = 5; a.0"),
        int_tuple!(1, 5)
    );
    assert_val_eq!(session.run("let mut a = [1, 2]; a[0] = 3; a"), int_a![3, 2]);
    assert_val_eq!(
        session.run("let mut a = [[1, 2], [3, 4]]; a[0][1] = 5; a[0]"),
        int_a![1, 5]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn op_assignment() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let mut a = 4; a += 1; a"), int(5));
    assert_val_eq!(session.run("let mut a = 4; a -= 1; a"), int(3));
    assert_val_eq!(session.run("let mut a = 4; a *= 2; a"), int(8));
    assert_val_eq!(session.run("let mut a = 4; a /= 2; a"), float(2.0));
    assert_val_eq!(
        session.run("let mut pair = (1, 2); pair.0 += pair.1; pair"),
        int_tuple!(3, 2)
    );
    assert_val_eq!(session.run("let mut a = 4; a = a + 1; a"), int(5));
    assert_val_eq!(session.run("let mut a = 4; a = { a = 1; 2 }; a"), int(2));

    assert_val_eq!(session.run("let mut a = 4; a += a; a"), int(8));
    assert_val_eq!(
        session.run("let mut pair = (1, 2); pair.0 += pair.0; pair"),
        int_tuple!(2, 2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loops_with_range() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("for i in 0..3 { () }"), unit());
    assert_val_eq!(
        session.run("let mut s = 0; for i in 1..4 { s = s + i }; s"),
        int(6)
    );
    assert_val_eq!(
        session.run("let mut s = 0; for i in -1..-4 { s = s + i }; s"),
        int(-6)
    );
    assert_val_eq!(
        session.run("let mut a = []; for i in 2..5 { array_append(a, i) }; a"),
        int_a![2, 3, 4]
    );
    assert_val_eq!(
        session.run(
            "fn s() { 2 } fn e() { 5 } let mut a = []; for i in s()..e() { array_append(a, i) }; a"
        ),
        int_a![2, 3, 4]
    );
    assert_val_eq!(
        session.run("let mut a = []; for i in 5..2 { array_append(a, i) }; a"),
        int_a![5, 4, 3]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loops_with_inclusive_range() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("for i in 0..=3 { () }"), unit());
    assert_val_eq!(
        session.run("let mut s = 0; for i in 1..=4 { s = s + i }; s"),
        int(10)
    );
    assert_val_eq!(
        session.run("let mut s = 0; for i in -1..=-4 { s = s + i }; s"),
        int(-10)
    );
    assert_val_eq!(
        session.run("let mut a = []; for i in 2..=5 { array_append(a, i) }; a"),
        int_a![2, 3, 4, 5]
    );
    assert_val_eq!(
        session.run(
            "fn s() { 2 } fn e() { 5 } let mut a = []; for i in s()..=e() { array_append(a, i) }; a"
        ),
        int_a![2, 3, 4, 5]
    );
    assert_val_eq!(
        session.run("let mut a = []; for i in 5..=2 { array_append(a, i) }; a"),
        int_a![5, 4, 3, 2]
    );
    assert_val_eq!(
        session.run("let mut s = 0; for i in 1..=1 { s = s + i }; s"),
        int(1)
    );
    assert_val_eq!(
        session.run("let mut a = []; for i in 1..=0 { array_append(a, i) }; a"),
        int_a![1, 0]
    );
}

/// Bounds only known at run time keep both directions of a range in the compiled loop.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loops_with_runtime_range_bounds() {
    let mut session = TestSession::new();
    let collect = "fn collect(start, end) { let mut a = []; for i in start..end { array_append(a, i) }; a } \
        fn collect_inclusive(start, end) { let mut a = []; for i in start..=end { array_append(a, i) }; a }";
    for (call, expected) in [
        ("collect(5, 2)", int_a![5, 4, 3]),
        ("collect(2, 5)", int_a![2, 3, 4]),
        ("collect(0, -3)", int_a![0, -1, -2]),
        ("collect(3, 2)", int_a![3]),
        ("collect(2, 2)", int_a![]),
        ("collect_inclusive(5, 2)", int_a![5, 4, 3, 2]),
        ("collect_inclusive(2, 5)", int_a![2, 3, 4, 5]),
        ("collect_inclusive(-1, -3)", int_a![-1, -2, -3]),
        ("collect_inclusive(3, 2)", int_a![3, 2]),
        ("collect_inclusive(3, 3)", int_a![3]),
    ] {
        let (name, args) = call.split_once('(').unwrap();
        let (start, end) = args.trim_end_matches(')').split_once(", ").unwrap();
        assert_val_eq!(
            session.run(&format!(
                "{collect} {name}(black_box({start}), black_box({end}))"
            )),
            expected
        );
    }
    // One body runs in both directions.
    assert_val_eq!(
        session.run(&format!(
            "{collect} let a = collect(black_box(1), black_box(4)); let b = collect_inclusive(black_box(4), black_box(1)); (a, b)"
        )),
        tuple!(int_a![1, 2, 3], int_a![4, 3, 2, 1])
    );
    // Indexing inside descending loops, with non-negative and negative indices.
    let sum = "fn weighted(a, start, end) { let mut s = 0; let mut w = 1; for i in start..=end { s = s + w * a[i]; w = w * 10 }; s }";
    assert_val_eq!(
        session.run(&format!(
            "{sum} weighted([1, 2, 3, 4], black_box(3), black_box(0))"
        )),
        int(1234)
    );
    assert_val_eq!(
        session.run(&format!(
            "{sum} weighted([1, 2, 3, 4], black_box(-1), black_box(-4))"
        )),
        int(1234)
    );
    assert_val_eq!(
        session.run(&format!(
            "{sum} weighted([1, 2, 3, 4], black_box(2), black_box(1))"
        )),
        int(23)
    );
    assert_val_eq!(
        session.run(
            "fn last_down(a, n) { let mut s = 0; for i in n..0 { s = s * 10 + a[i] }; s } last_down([1, 2, 3, 4], black_box(len([1, 2, 3, 4]) - 1))"
        ),
        int(432)
    );
}

/// A range loop indexing an array on every iteration may check all its indices before it runs. A
/// loop certain to fail reports the access that fails first, a valid one runs whatever the signs of
/// its indices, and one that can stop before its failing access runs as far as it gets.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn range_loops_fail_at_their_first_failing_access() {
    let mut session = TestSession::new();
    let prelude = "fn sum(a: [int], start: int, end: int) -> int { let mut t = 0; for i in start..end { t = t * 10 + a[i] }; t } \
        fn sum_inclusive(a: [int], start: int, end: int) -> int { let mut t = 0; for i in start..=end { t = t * 10 + a[i] }; t } \
        fn shifted(a: [int], base: int, end: int) -> int { let mut t = 0; for i in 0..end { t = t * 10 + a[base + i] }; t } \
        fn after_check(a: [int], lo: int, hi: int) -> int { let last = a[hi]; let mut t = 0; for i in lo..hi { t = t * 10 + a[i] }; t * 10 + last } \
        fn find(a: [int], x: int, end: int) -> int { for i in 0..end { if a[i] == x { return i } }; -1 } \
        fn until(a: [int], x: int, end: int) -> int { let mut t = 0; for i in 0..end { if t >= x { break }; t = t + a[i] }; t } \
        let a = [1, 2, 3];";
    let call = |call: &str| {
        let (name, args) = call.split_once('(').unwrap();
        let args = args
            .trim_end_matches(')')
            .split(", ")
            .map(|arg| format!("black_box({arg})"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{prelude} {name}(a, {args})")
    };
    for (valid, expected) in [
        ("sum(0, 3)", 123),
        ("sum(-3, 3)", 123123),
        ("sum(2, -4)", 321321),
        ("sum(5, 5)", 0),
        ("sum_inclusive(-1, -3)", 321),
        ("shifted(1, 2)", 23),
        ("after_check(0, 2)", 123),
        ("find(2, 10)", 1),
        ("until(3, 10)", 3),
    ] {
        assert_val_eq!(session.run(&call(valid)), int(expected), "{valid}");
    }
    for (failing, index) in [
        ("sum(0, 5)", 3),
        ("sum(-5, 1)", -5),
        ("sum(1, -6)", -4),
        ("sum_inclusive(0, 3)", 3),
        ("sum_inclusive(3, 0)", 3),
        ("shifted(2, 3)", 3),
        ("after_check(1, 3)", 3),
        ("find(5, 4)", 3),
    ] {
        assert_eq!(
            session.fail_run(&call(failing)),
            SourceFailureKind::Aborted(Some(format!(
                "Array access out of bounds: index {index} for length 3"
            ))),
            "{failing}"
        );
    }
}

/// Ranges reaching the integer bounds of the target end there rather than wrapping around. The
/// loops stop after four elements, so wrapping fails the test instead of hanging it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loops_with_ranges_at_the_integer_bounds() {
    let mut session = TestSession::new();
    let prelude = "fn collect(start, end) { let mut a = []; for i in start..end { array_append(a, i); if len(a) > 3 { break } }; a } \
        fn collect_inclusive(start, end) { let mut a = []; for i in start..=end { array_append(a, i); if len(a) > 3 { break } }; a } \
        let bits = count_zeros(0); let min: int = bit(bits - 1); let max = bit_not(min);";
    let (min, max) = (isize::MIN, isize::MAX);
    for (bounds, expected) in [
        ("max - 2, max", vec![max - 2, max - 1, max]),
        ("max, max", vec![max]),
        ("max, max - 2", vec![max, max - 1, max - 2]),
        ("min + 2, min", vec![min + 2, min + 1, min]),
        ("min, min", vec![min]),
        ("min, min + 2", vec![min, min + 1, min + 2]),
    ] {
        let (start, end) = bounds.split_once(", ").unwrap();
        // Constant bounds may be folded, runtime ones are not.
        for call in [
            format!("collect_inclusive({start}, {end})"),
            format!("collect_inclusive(black_box({start}), black_box({end}))"),
            format!(
                "let mut a = []; for i in ({start})..=({end}) {{ array_append(a, i); if len(a) > 3 {{ break }} }}; a"
            ),
        ] {
            let expected = expected_array(int_type(), expected.iter().map(|&i| int(i)));
            assert_val_eq!(session.run(&format!("{prelude} {call}")), expected);
        }
    }
    for (bounds, expected) in [
        ("max - 2, max", int_a![max - 2, max - 1]),
        ("min + 2, min", int_a![min + 2, min + 1]),
    ] {
        let (start, end) = bounds.split_once(", ").unwrap();
        assert_val_eq!(
            session.run(&format!(
                "{prelude} collect(black_box({start}), black_box({end}))"
            )),
            expected
        );
    }
    // An exhausted iterator stays exhausted.
    assert_val_eq!(
        session.run(&format!(
            "{prelude} let mut it = iter(black_box(max)..=black_box(max)); let a = next(it); let b = next(it); let c = next(it); (a, b, c)"
        )),
        tuple!(variant_t1("Some", int(max)), variant_0("None"), variant_0("None"))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn for_loops_with_arrays() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("for i in [0, 1, 2] { () }"), unit());
    assert_val_eq!(
        session.run("let mut s = 0; for i in [1, 2, 3] { s = s + i }; s"),
        int(6)
    );
    assert_val_eq!(
        session.run("let mut s = 0.5; for i in [1.5, 2.5, 3.5] { s = s + i }; s"),
        float(8.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_functions() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"fn my_add(x, y) {
            x + y
        }
        let x = my_add;
        x(1, 2)"#
        ),
        int(3)
    );
    assert_val_eq!(
        session.run(
            r#"fn my_add(x, y) {
            x + y
        }
        fn my_sub(x, y) {
            x - y
        }
        let mut x = my_add;
        x = my_sub;
        x(1, 2)"#
        ),
        int(-1)
    );
    assert_val_eq!(
        session.run("fn fact(i) { if i > 1 { i * ((fact,).0)(i - 1) } else { 1 } } fact(3)"),
        int(6)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn record_argument_missing_field() {
    let mut session = TestSession::new();
    session
        .try_compile(
            r#"fn read_b(x: {a: int, b: int}) -> int { x.b }
            fn bad(x: {a: int}) -> int { read_b(x) }
            bad({a: 1})"#,
        )
        .expect_err("a missing record field must be rejected before execution")
        .expect_type_mismatch("{ a: int }", "{ a: int, b: int }");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn record_argument_extra_field() {
    let mut session = TestSession::new();
    session
        .try_compile(
            r#"fn read_a(x: {a: int}) -> int { x.a }
            fn bad(x: {a: int, b: int}) -> int { read_a(x) }
            bad({a: 1, b: 2})"#,
        )
        .expect_err("an explicitly typed record parameter requires the same fields")
        .expect_type_mismatch("{ a: int, b: int }", "{ a: int }");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn records() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("{a:1}.a"), int(1));
    assert_val_eq!(session.run("{a:1, b:2}.a"), int(1));
    assert_val_eq!(session.run("{a:1, b:2}.b"), int(2));
    let s = "{a:1, a:2}";
    session
        .fail_compilation(s)
        .expect_duplicate_record_field(s, "a");
    let s = "{a:1, a:true, b:2}";
    session
        .fail_compilation(s)
        .expect_duplicate_record_field(s, "a");
    assert_val_eq!(session.run("(|| {a:1, b:2})().a"), int(1));
    assert_val_eq!(session.run("(|| {a:1, b:2})().b"), int(2));
    assert_val_eq!(session.run("let r = || {a:1, b:2}; r().a + r().b"), int(3));
    assert_val_eq!(
        session.run("let r = || {a:1, a_o: true, b:2}; r().a + r().b"),
        int(3)
    );
    assert_val_eq!(session.run("fn s(v) { v.x + v.y } s({x:1, y:2})"), int(3));
    assert_val_eq!(
        session.run("fn s(v) { v.x + v.y } s({name: \"toto\", x:1, y:2})"),
        int(3)
    );
    assert_val_eq!(
        session.run("fn s(v) { v.x + v.y } s({name: \"toto\", x:1, z: true, y:2, noise: (1,2)})"),
        int(3)
    );
    assert_val_eq!(
        session.run("fn sq(x) { x * x } fn l2(v) { sq(v.x) + sq(v.y) } l2({x:1, y:2})"),
        int(5)
    );
    assert_val_eq!(session.run("let f = |x| x.a; f({a:1})"), int(1));
    assert_val_eq!(session.run("fn e(v) { v.toto } (e,).0({toto: 3})"), int(3));
    assert_val_eq!(
        session.run("fn e(v) { v.toto } let a = e; a({toto: 3})"),
        int(3)
    );
    assert_val_eq!(
        session.run("let l2 = |v| { let sq = |x| x * x; sq(v.x) + sq(v.y) }; l2({x:1, y:2})"),
        int(5)
    );
    assert_val_eq!(
        session.run(
            "let l = |v| { let ex = |v| v.x; let ey = |v| v.y; ex(v) + ey(v) }; l({a: true, x:1, x_n: \"hi\", y:2, y_n: false})"
        ),
        int(3)
    );
    assert_val_eq!(session.run("(|v| v.x + v.y)({x:1, y:2})"), int(3));
    assert_val_eq!(
        session.run("fn s(v) { v.x + v.y } ((s,).0)({x:1, bla: true, y:2})"),
        int(3)
    );
    assert_val_eq!(
        session.run("fn a(x) { x.a } fn b(x) { a(x) } b({a:3})"),
        int(3)
    );
    assert_val_eq!(
        session.run("fn a(x) { x.a } fn b(x) { x.b } fn c(x, y) { (a(x), b(y)) } c({a:1},{b:2})"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run(
            "fn my_sum(i, l) { if i < l.count { my_sum(i + 1, l) + 1 } else { 0 } } my_sum(0, {count: 4})"
        ),
        int(4)
    );
    assert_val_eq!(
        session.run("fn a(x) { x.a } fn b(x) { ((a,).0)(x) } b({a: 3})"),
        int(3)
    );
    assert_val_eq!(
        session.run("let f = |x, y| (x.a, x.a.b, y == x.a); f({a: {a: 3, b: 1}}, {a: 4, b: 1})"),
        tuple!(int_tuple!(3, 1), int(1), bool(false))
    );
    assert_val_eq!(
        session.run("fn l(v) { ((|v| v.x)(v), (|v| v.y)(v)) } l({x:1, y:2})"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run("fn l(v) { let x = |v| v.x; let y = |v| v.y; (x(v), y(v)) } l({x:1, y:2})"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run("fn l(v) { (((|v| v.x),).0(v), ((|v| v.y),).0(v)) } l({x:1, y:2})"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run(
            "fn x() { |v| v.x } fn y() { |v| v.y } fn e(v) { (x()(v), y()(v)) } e({x:1, y:2})"
        ),
        int_tuple!(1, 2)
    );
    session.fail_compilation(
        "fn swap(a,b) { let mut temp = a; a = b; b = temp } let mut v = { x:1, y:2 }; swap(v.x, v.x)",
    )
    .expect_mutable_paths_overlap();

    // Record field abbreviation syntax tests
    // Single abbreviated field requires trailing comma to distinguish from block
    assert_val_eq!(session.run("let a = 1; {a,}.a"), int(1));
    // Two abbreviated fields
    assert_val_eq!(session.run("let a = 1; let b = 2; {a, b}.a"), int(1));
    assert_val_eq!(session.run("let a = 1; let b = 2; {a, b}.b"), int(2));
    // Mixed: explicit first, then abbreviated
    assert_val_eq!(session.run("let b = 2; {a: 1, b}.a"), int(1));
    assert_val_eq!(session.run("let b = 2; {a: 1, b}.b"), int(2));
    // Mixed: abbreviated first, then explicit
    assert_val_eq!(session.run("let a = 1; {a, b: 2}.a"), int(1));
    assert_val_eq!(session.run("let a = 1; {a, b: 2}.b"), int(2));
    // Trailing comma after single explicit field is optional
    assert_val_eq!(session.run("{a: 1}.a"), int(1));
    assert_val_eq!(session.run("{a: 1,}.a"), int(1));
    // Trailing comma with multiple fields
    assert_val_eq!(session.run("let a = 1; let b = 2; {a, b,}.a"), int(1));
    assert_val_eq!(session.run("{a: 1, b: 2,}.b"), int(2));
    // Abbreviated with more complex expressions
    assert_val_eq!(
        session.run("fn make_rec() { let x = 10; let y = 20; {x, y} } make_rec().x"),
        int(10)
    );
    assert_val_eq!(
        session.run("fn make_rec() { let x = 10; let y = 20; {x, y} } make_rec().y"),
        int(20)
    );
    // Using abbreviated in function arguments
    assert_val_eq!(
        session.run("fn s(v) { v.x + v.y } let x = 1; let y = 2; s({x, y})"),
        int(3)
    );
    // Three or more abbreviated fields
    assert_val_eq!(
        session.run("let a = 1; let b = 2; let c = 3; {a, b, c}.c"),
        int(3)
    );
    // Deeply nested with abbreviation
    assert_val_eq!(
        session.run("let inner = 5; let outer = {inner,}; outer.inner"),
        int(5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_reads_through_subscript_evidence() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn get_x<T>(record: T) { record.x }
            get_x({x: 40, y: 2})
        "# }),
        int(40)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn get_x(record) { record.x }
            get_x({x: 40, y: 2})
        "# }),
        int(40)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_inferred_from_collection_loop_materializes_call_arg() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn max_amount(accounts) {
                let mut amount = 0;
                for account in accounts {
                    if account.amount > amount {
                        amount = account.amount;
                    }
                };
                amount
            }

            max_amount([{amount: 1, name: "small"}, {amount: 7, name: "large"}])
        "# }),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_assignment_writes_through_subscript_evidence() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn set_x<T>(mut record: T) {
                record.x = 5;
                record.x
            }
            set_x({x: 1, y: 2})
        "# }),
        int(5)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn set_x(mut record) {
                record.x = 5;
                record.x
            }
            set_x({x: 1, y: 2})
        "# }),
        int(5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_compound_assignment_uses_subscript_evidence_once() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn bump_x<T>(mut record: T) {
                record.x += 5;
                record.x
            }
            bump_x({x: 1, y: 2})
        "# }),
        int(6)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn bump_x(mut record) {
                record.x += 5;
                record.x
            }
            bump_x({x: 1, y: 2})
        "# }),
        int(6)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_read_write_merges_subscript_evidence() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! { r#"
        fn read_then_write<T>(mut record: T) {
            let old = record.x;
            record.x = old + 1;
            record.x
        }

        fn use_read_then_write() {
            read_then_write({x: 4, y: "ignored"})
        }
    "# });
    let function = module
        .get_function(ustr::ustr("read_then_write"))
        .expect("generic projection function should be compiled");
    let projection_constraints = function
        .definition
        .ty_scheme
        .constraints
        .iter()
        .filter_map(|constraint| match constraint {
            PubTypeConstraint::ProjectionSubscriptIs {
                requirement,
                field,
                subscript_ty,
                ..
            } => (*field == ustr::ustr("x")).then_some((*requirement, subscript_ty)),
            _ => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(
        projection_constraints.len(),
        1,
        "read and write uses of the same projection should share one evidence parameter"
    );
    let (requirement, subscript_ty) = projection_constraints[0];
    assert_eq!(requirement, ProjectionRequirementKind::All);
    assert!(subscript_ty.ref_member.is_some());
    assert!(subscript_ty.mut_member.is_some());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_wildcard_pattern_uses_structural_projection_evidence() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! { r#"
        fn is_zero_x(value) {
            match value {
                Some { x, .. } => x == 0,
                _ => false,
            }
        }
    "# });
    let function = module
        .get_function(ustr::ustr("is_zero_x"))
        .expect("generic record pattern function should be compiled");
    let projection_constraints = function
        .definition
        .ty_scheme
        .constraints
        .iter()
        .filter_map(|constraint| match constraint {
            PubTypeConstraint::ProjectionSubscriptIs {
                requirement, field, ..
            } => (*field == ustr::ustr("x")).then_some(*requirement),
            _ => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(
        projection_constraints,
        [ProjectionRequirementKind::Structural]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_rejects_incompatible_return_requirements() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            fn incompatible(record) {
                let as_int: int = record.x;
                let as_string: string = record.x;
                (as_int, as_string)
            }

            incompatible({x: 1})
        "# })
        .into_inner()
    {
        CompilationErrorImpl::TypeMismatch { .. } => {}
        // The greatest common upper restriction is Never. Materializing that
        // field additionally requires Value, which has no implementation for it.
        CompilationErrorImpl::TraitImplNotFound {
            trait_ref,
            input_tys,
            ..
        } if trait_ref == "Value" && input_tys == ["Self = never"] => {}
        other => panic!("expected TypeMismatch, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_nominal_struct_projection_uses_subscript_evidence() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Age(int)
            fn unwrap_age<T>(age: T) { age.0 }
            unwrap_age(Age(30))
        "# }),
        int(30)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Age(int)
            fn unwrap_age(age) { age.0 }
            unwrap_age(Age(30))
        "# }),
        int(30)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Person { name: string, age: int }
            fn get_name<T>(person: T) { person.name }
            get_name(Person { name: "John", age: 30 })
        "# }),
        string("John")
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Person { name: string, age: int }
            fn get_name(person) { person.name }
            get_name(Person { name: "John", age: 30 })
        "# }),
        string("John")
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Person { name: string, age: int }
            fn set_age<T>(mut person: T) {
                person.age = 31;
                person.age
            }
            set_age(Person { name: "John", age: 30 })
        "# }),
        int(31)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Person { name: string, age: int }
            fn set_age(mut person) {
                person.age = 31;
                person.age
            }
            set_age(Person { name: "John", age: 30 })
        "# }),
        int(31)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_record_projection_hir_uses_subscript_evidence() {
    fn contains_subscript_evidence_apply(arena: &ENodeArena, node: ENodeId) -> bool {
        match &arena[node].kind {
            NodeKind::SubscriptApply(app) => {
                matches!(
                    arena[app.subscript].kind,
                    NodeKind::LoadSubscriptEvidence(_)
                ) || crate::harness::hir_child_nodes(arena, node)
                    .into_iter()
                    .any(|child| contains_subscript_evidence_apply(arena, child))
            }
            _ => crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_subscript_evidence_apply(arena, child)),
        }
    }

    let mut session = TestSession::new();
    let module_id = session
        .compile(indoc! { r#"
            fn get_x<T>(record: T) { record.x }
            fn use_explicit_get_x() { get_x({x: 40, y: 2}) }
            fn get_y(record) { record.y }
            fn use_inferred_get_y() { get_y({x: 40, y: 2}) }
            fn get_second<T>(tuple: T) { tuple.1 }
            fn use_get_second() { get_second((true, 42)) }
        "# })
        .module_id;
    let module = session.session().expect_fresh_module(module_id);

    for function_name in ["get_x", "get_y", "get_second"] {
        let function = module
            .get_function(ustr::ustr(function_name))
            .expect("projection function should be compiled");
        let entry = function.get_code_entry().unwrap();
        assert!(
            contains_subscript_evidence_apply(&module.hir_arena, entry),
            "{function_name} should apply hidden subscript evidence"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hir_read_access_chains_clone_only_the_final_value() {
    fn contains_int_array_clone(arena: &ENodeArena, node: ENodeId) -> bool {
        matches!(arena[node].kind, NodeKind::CloneValue(_)) && arena[node].ty == int_array_type()
            || crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_int_array_clone(arena, child))
    }

    let mut session = TestSession::new();
    let module_id = session
        .compile(indoc! { r#"
            struct Holder { values: [int] }

            fn field_then_index(holder: Holder, index: int) -> int {
                holder.values[index]
            }

            fn index_then_index(values: [[int]], outer: int, inner: int) -> int {
                values[outer][inner]
            }
        "# })
        .module_id;
    let module = session.session().expect_fresh_module(module_id);

    for function_name in ["field_then_index", "index_then_index"] {
        let function = module
            .get_function(ustr::ustr(function_name))
            .expect("access-chain function should be compiled");
        let entry = function.get_code_entry().unwrap();
        assert!(
            !contains_int_array_clone(&module.hir_arena, entry),
            "{function_name} should keep intermediate arrays as places"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hir_field_callee_is_borrowed_unless_an_argument_can_replace_it() {
    fn contains_function_clone(arena: &ENodeArena, node: ENodeId) -> bool {
        (matches!(arena[node].kind, NodeKind::CloneValue(_))
            && matches!(&*arena[node].ty.data(), TypeKind::Function(_)))
            || crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_function_clone(arena, child))
    }

    let source = indoc! { r#"
        struct Holder { mapper: (int) -> int }

        fn apply(holder: &mut Holder, value: int) -> int {
            holder.mapper(value)
        }

        fn replace(holder: &mut Holder) -> int {
            let replacement_offset = 10;
            holder.mapper = |x| x + replacement_offset;
            1
        }

        fn apply_while_replacing(holder: &mut Holder) -> int {
            holder.mapper(replace(holder))
        }

        fn call_local_while_replacing() -> int {
            let offset = 1;
            let mut mapper = |x| x + offset;
            mapper({
                let replacement_offset = 10;
                mapper = |x| x + replacement_offset;
                1
            })
        }
    "# };
    let mut session = TestSession::new();
    let module_id = session.compile(source).module_id;
    let module = session.session().expect_fresh_module(module_id);

    let apply = module
        .get_function(ustr::ustr("apply"))
        .expect("apply function should be compiled");
    assert!(
        !contains_function_clone(&module.hir_arena, apply.get_code_entry().unwrap()),
        "a non-overlapping field callee should remain a borrowed place"
    );

    let replacing = module
        .get_function(ustr::ustr("apply_while_replacing"))
        .expect("replacing call should be compiled");
    assert!(
        contains_function_clone(&module.hir_arena, replacing.get_code_entry().unwrap()),
        "a later argument that writes the callee place must snapshot the old function value"
    );

    let replacing_local = module
        .get_function(ustr::ustr("call_local_while_replacing"))
        .expect("local replacing call should be compiled");
    assert!(
        contains_function_clone(&module.hir_arena, replacing_local.get_code_entry().unwrap()),
        "a later argument that writes a local callee must snapshot the old function value"
    );

    let execution_source = format!(
        "{source}\n{}",
        indoc! { r#"
            let initial_offset = 1;
            let mut holder = Holder { mapper: |x| x + initial_offset };
            let borrowed = apply(holder, 40);
            let snapshot = apply_while_replacing(holder);
            let replacement = apply(holder, 1);
            (borrowed, snapshot, replacement, call_local_while_replacing())
        "# }
    );
    let mut execution = TestSession::new();
    assert_val_eq!(execution.run(&execution_source), int_tuple!(41, 2, 11, 2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variants() {
    let mut session = TestSession::new();
    // tuple constructors
    assert_val_eq!(session.run("MyVariant"), variant_0("MyVariant"));
    assert_val_eq!(
        session.run("MyVariant2(1.0)"),
        variant_t1("MyVariant2", float(1.0))
    );
    assert_val_eq!(
        session.run("MyVariant2(1.0, 2.0)"),
        variant_tn("MyVariant2", [float(1.0), float(2.0)])
    );
    // Note: the following doesn't work due to a bug in recursive application of type defaulting substitution
    // (see https://github.com/enlightware/ferlium/issues/59)
    //assert_val_eq!(session.run("MyVariant2(\"hi\", 1)"), variant_tn("MyVariant2", [string("hi"), int(1)]));
    assert_val_eq!(
        session.run("MyVariant2(\"hi\", 1.0)"),
        variant_tn("MyVariant2", [string("hi"), float(1.0)])
    );

    // record constructors
    assert_val_eq!(
        session.run("MyVariant2 { a: 1.0 }"),
        variant_t1("MyVariant2", float(1.0))
    );
    assert_val_eq!(
        session.run("MyVariant2 { b: 2.0, a: 1.0 }"),
        variant_tn("MyVariant2", [float(1.0), float(2.0)])
    );
    assert_val_eq!(
        session.run("MyVariant2(\"hi\", 1)"),
        variant_tn("MyVariant2", [string("hi"), int(1)])
    );
    assert_val_eq!(
        session.run("MyVariant2 { name: \"hi\", value: 1.0 }"),
        variant_tn("MyVariant2", [string("hi"), float(1.0)])
    );

    // option example
    let match_exhaustive = r#"fn s(x) { match x { None => "no", Some(x) => f"hi {x}" } }"#;
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} s(Some(1))")),
        string("hi 1")
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} s(None)")),
        string("no")
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} fn f() {{ s(Some(1)) }} f()")),
        string("hi 1")
    );
    assert_val_eq!(
        session.run(&format!(
            "{match_exhaustive} fn f() {{ let a = 1; s(Some(a)) }} f()"
        )),
        string("hi 1")
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} fn f() {{ s(None) }} f()")),
        string("no")
    );
    let match_open = r#"fn s(x) { match x { None => "no", Some(x) => f"hi {x}", _ => "?" } }"#;
    assert_val_eq!(
        session.run(&format!("{match_open} s(Some(1))")),
        string("hi 1")
    );
    assert_val_eq!(session.run(&format!("{match_open} s(None)")), string("no"));
    assert_val_eq!(
        session.run(&format!("{match_open} fn f() {{ s(Some(1)) }} f()")),
        string("hi 1")
    );
    assert_val_eq!(
        session.run(&format!(
            "{match_open} fn f() {{ let a = 1; s(Some(a)) }} f()"
        )),
        string("hi 1")
    );
    assert_val_eq!(
        session.run(&format!("{match_open} fn f() {{ s(None) }} f()")),
        string("no")
    );
    assert_val_eq!(
        session.run(
            r#"
            fn sink<T>(x: None | Some((T,))) -> string { "ok" }
            fn f() { sink(None) }
            f()
            "#,
        ),
        string("ok")
    );
    assert_val_eq!(
        session.run(
            r#"
            enum Option<T> { None, Some(T) }
            fn sink<T>(x: Option<(T,)>) -> string { "ok" }
            fn f() { sink(Option::None) }
            f()
            "#,
        ),
        string("ok")
    );

    // area example
    let match_exhaustive = r#"fn a(x) { match x { Square(r) => r * r, Rect(w, h) => w * h } }"#;
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} a(Square(3))")),
        int(9)
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} a(Rect(3, 2))")),
        int(6)
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive} let y = 2; a(Rect(3, y))")),
        int(6)
    );
    assert_val_eq!(
        session.run(&format!(
            "{match_exhaustive} let x = 3; let y = 2; a(Rect(x, y))"
        )),
        int(6)
    );
    let match_open = r#"fn a(x) { match x { Square(r) => r * r, Rect(w, h) => w * h, _ => 0 } }"#;
    assert_val_eq!(session.run(&format!("{match_open} a(Square(3))")), int(9));
    assert_val_eq!(session.run(&format!("{match_open} a(Rect(3, 2))")), int(6));
    assert_val_eq!(
        session.run(&format!("{match_open} let y = 2; a(Rect(3, y))")),
        int(6)
    );
    assert_val_eq!(
        session.run(&format!("{match_open} let x = 3; let y = 2; a(Rect(x, y))")),
        int(6)
    );
    assert_val_eq!(
        session.run(&format!("{match_open} a(Triangle(3, 3, 5))")),
        int(0)
    );
    assert_val_eq!(
        session.run(&format!(
            "{match_open} let x = 3; let y = 3; let z = 5; a(Triangle(x, y, z))"
        )),
        int(0)
    );

    // match with record
    let match_exhaustive_rec = r#"fn s(x) {
        match x {
            A { a } => a,
            B { a, b } => a + b
        }
    }"#;
    assert_val_eq!(
        session.run(&format!("{match_exhaustive_rec} s(A {{ a: 1.0 }})")),
        float(1.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive_rec} s(B {{ a: 2.0, b: 3.0 }})")),
        float(5.0)
    );
    let match_open_rec = r#"fn s(x) {
        match x {
            A { a } => a,
            B { a, b } => a + b,
            _ => 0.0
        }
    }"#;
    assert_val_eq!(
        session.run(&format!("{match_open_rec} s(A {{ a: 1.0 }})")),
        float(1.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_rec} s(B {{ a: 2.0, b: 3.0 }})")),
        float(5.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_rec} s(C {{ z: \"hi\" }})")),
        float(0.0)
    );

    // match mixed
    let match_exhaustive_mixed = r#"fn s(x) {
        match x {
            Quit => 0.0,
            Jump(h) => h,
            Move { y, x } => x - y,
        }
    }"#;
    assert_val_eq!(
        session.run(&format!("{match_exhaustive_mixed} s(Quit)")),
        float(0.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_exhaustive_mixed} s(Jump(2.0))")),
        float(2.0)
    );
    assert_val_eq!(
        session.run(&format!(
            "{match_exhaustive_mixed} s(Move {{ x: 3.0, y: 1.0 }} )"
        )),
        float(2.0)
    );
    let match_open_mixed = r#"fn s(x) {
        match x {
            Quit => 0.0,
            Jump(h) => h,
            Move { y, x } => x - y,
            _ => -1.0
        }
    }"#;
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Quit)")),
        float(0.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Jump(2.0))")),
        float(2.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Move {{ x: 3.0, y: 1.0 }} )")),
        float(2.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Bla)")),
        float(-1.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Oh(1.0, true))")),
        float(-1.0)
    );
    assert_val_eq!(
        session.run(&format!("{match_open_mixed} s(Teleport {{ z: -4.0 }})")),
        float(-1.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn adt() {
    let mut session = TestSession::new();
    session
        .fail_compilation("fn f(x) { (x.0, x.a) }")
        .expect_inconsistent_adt();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutability_soundness() {
    let mut session = TestSession::new();
    session
        .fail_compilation("let f = |x| (x[0] = 1); let a = [1]; f(a)")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn borrow_checker() {
    let mut session = TestSession::new();
    let swap_fn = "fn swap(a, b) { let temp = b; b = a; a = temp }";
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = [0, 1]; swap(a[0], a[1]); a"
        )),
        int_a![1, 0]
    );
    session
        .fail_compilation(&format!(
            "{swap_fn} let mut a = [0, 1]; swap(a[0], a[0]); a"
        ))
        .expect_mutable_paths_overlap();
    session
        .fail_compilation(&format!(
            "{swap_fn} let mut a = [0, 1]; let i = 0; swap(a[0], a[i]); a"
        ))
        .expect_mutable_paths_overlap();
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = [0]; let mut b = [1]; swap(a[0], b[0]); a"
        )),
        int_a![1]
    );
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = [0]; let mut b = [1]; swap(a[a[0]], b[0]); a"
        )),
        int_a![1]
    );
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = [0]; let mut b = [1]; swap(a[a[0]], b[a[0]]); a"
        )),
        int_a![1]
    );
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = ((0,1),2); swap(a.0.1, a.1); a.0"
        )),
        int_tuple!(0, 2)
    );
    assert_val_eq!(
        session.run(&format!(
            "{swap_fn} let mut a = ((0,1),2); swap(a.0.1, a.0.0); a.0"
        )),
        int_tuple!(1, 0)
    );
    session
        .fail_compilation(&format!(
            "{swap_fn} let mut a = ((0,1),2); swap(a.0, a.0); a.0"
        ))
        .expect_mutable_paths_overlap();
}

/// An assignment whose right-hand side reads the destination it overwrites — e.g. the in-place
/// swap `a = (a.1, a.0)` — must observe the *old* value of every field it reads, not a partially
/// overwritten one. The naive lowering of an aggregate right-hand side builds it field-by-field
/// directly into the destination place; storing `a.1` into `a.0`'s slot first would clobber `a.0`
/// before it is read for the second field, yielding `(a.1, a.1)` instead of the swap.
///
/// Both backends avoid this: the HIR interpreter's `eval_assign` materializes the whole value
/// first, and the MIR emitter routes an assignment whose previous value needs a `Value::drop`
/// through a fresh temporary (see `emit_mir.rs` `K::Assign`). Every aggregate type carries a
/// generated `Value::drop` — only the scalar `TrivialCopy` types (`int`, `bool`, `()`) skip it —
/// so an aggregate right-hand side always takes that swap-safe path. The test session runs each
/// snippet through *both* backends and asserts they agree, so a regression in either fails here.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assign_rhs_aliasing_destination() {
    let mut session = TestSession::new();

    // Whole-tuple self-swap: the classic broken-swap shape.
    assert_val_eq!(
        session.run("let mut a = (1, 2); a = (a.1, a.0); a"),
        int_tuple!(2, 1)
    );

    // A field read on one side combined with a fresh value on the other.
    assert_val_eq!(
        session.run("let mut a = (1, 2); a = (a.0 + a.1, a.0); a"),
        int_tuple!(3, 1)
    );

    // Nested aggregate, reading across both nesting levels.
    assert_val_eq!(
        session.run("let mut a = ((1, 2), 3); a = ((a.1, a.0.0), a.0.1); a"),
        tuple!(int_tuple!(3, 1), int(2))
    );

    // Record right-hand side rotating its own fields.
    assert_val_eq!(
        session.run("let mut a = {x: 1, y: 2}; a = {x: a.y, y: a.x}; (a.x, a.y)"),
        int_tuple!(2, 1)
    );

    // Array literal right-hand side reading the destination's elements.
    assert_val_eq!(
        session.run("let mut a = [1, 2]; a = [a[1], a[0]]; a"),
        int_a![2, 1]
    );

    // Reading the destination's storage before it is initialized is rejected at compile time, so
    // the in-place lowering of an initializing assignment can never alias an old value.
    session.fail_compilation("let mut a: (int, int); a = (a.1, a.0); a");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn execution_errors() {
    let mut session = TestSession::new();
    use SourceFailureKind::*;
    assert_eq!(session.fail_run("abort()"), Aborted(None));
    assert_eq!(
        session.fail_run("panic(\"oh no\")"),
        Aborted(Some("oh no".into()))
    );
    assert_eq!(
        session.fail_run("fn i(x) { let y = x + x; if y == 2 { panic(\"2\") } } i(1) "),
        Aborted(Some("2".into()))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn arithmetic_execution_errors() {
    let mut session = TestSession::new();
    use SourceFailureKind::*;
    assert_eq!(session.fail_run("1.0 / 0.0"), DivisionByZero);
    assert_eq!(
        session.fail_run("let v = || 0.0; 1.0 / v()"),
        DivisionByZero
    );
    assert_eq!(session.fail_run("idiv(1, 0)"), DivisionByZero);
    assert_eq!(
        session.fail_run("let v = || 0; idiv(1, v())"),
        DivisionByZero
    );
    assert_eq!(session.fail_run("rem(1, 0)"), RemainderByZero);
    assert_eq!(session.fail_run("mod(1, 0)"), RemainderByZero);
    assert_eq!(
        session.fail_run("let v = || 0; rem(1, v())"),
        RemainderByZero
    );
    assert_eq!(
        session.fail_run("let v = || 0; mod(1, v())"),
        RemainderByZero
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_execution_errors() {
    let mut session = TestSession::new();
    use SourceFailureKind::*;
    let index_one_len_one = Aborted(Some(
        "Array access out of bounds: index 1 for length 1".to_string(),
    ));
    let index_three_len_two = Aborted(Some(
        "Array access out of bounds: index 3 for length 2".to_string(),
    ));
    let index_minus_three_len_two = Aborted(Some(
        "Array access out of bounds: index -3 for length 2".to_string(),
    ));
    assert_eq!(session.fail_run("[1][1]"), index_one_len_one);
    assert_eq!(
        session.fail_run("let a = [1, 2]; a[3]"),
        index_three_len_two
    );
    assert_eq!(
        session.fail_run("let a = [1, 2]; a[3]; 0"),
        index_three_len_two
    );
    assert_eq!(
        session.fail_run("let a = [1, 2]; a[-3]"),
        index_minus_three_len_two
    );
    assert_eq!(
        session.fail_run("let mut a = [1, 2]; a[3] = 0"),
        index_three_len_two
    );
    assert_eq!(
        session.fail_run("let mut a = [1, 2]; a[-3] = 0"),
        index_minus_three_len_two
    );
    assert_eq!(
        session.fail_run("let i = || 3; let a = [1, 2]; a[i()]"),
        index_three_len_two
    );
    assert_eq!(
        session.fail_run("let i = || -3; let a = [1, 2]; a[i()]"),
        index_minus_three_len_two
    );
    assert_eq!(
        session.fail_run("let i = || 3; let mut a = [1, 2]; a[i()] = 0"),
        index_three_len_two
    );
    assert_eq!(
        session.fail_run("let i = || -3; let mut a = [1, 2]; a[i()] = 0"),
        index_minus_three_len_two
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_execution_succeeds_below_limit() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn down(n) { if n == 0 { 0 } else { down(n - 1) } } down(64)"),
        int(0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hir_execution_uses_configured_limits() {
    let mut session = TestSession::new();

    let recursive = session.compile("fn recurse() { recurse() } recurse()");
    let expr = recursive
        .expr
        .expect("test source should have an expression");
    let limits = ReferenceInterpreterLimits::default().with_call_depth_limit(4);
    let mut ctx = EvalCtx::with_limits(recursive.module_id, session.session(), limits);
    let error = eval_function_with_ctx(recursive.module_id, expr, vec![], &mut ctx)
        .expect_err("recursive HIR execution must reach the configured call-depth limit");
    assert_eq!(
        error.kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::CallDepthLimitExceeded {
            limit: 4
        })
    );

    let looping = session.compile("loop {}");
    let expr = looping.expr.expect("test source should have an expression");
    let limits = ReferenceInterpreterLimits::default().with_fuel_limit(Some(0));
    let mut ctx = EvalCtx::with_limits(looping.module_id, session.session(), limits);
    let error = eval_function_with_ctx(looping.module_id, expr, vec![], &mut ctx)
        .expect_err("looping HIR execution must consume the configured fuel");
    assert_eq!(
        error.kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::FuelExhausted)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_execution_errors() {
    let mut session = TestSession::new();
    for source in [
        "fn f() { g() } fn g() { f() } f()",
        "fn rf() { rf() } rf() + 0",
        "fn apply(f) { f() } fn rf() { apply(rf) } rf() + 0",
    ] {
        let output = session.compile(source);
        let entry = output.expr.expect("test source should have an expression");
        let limits = ReferenceInterpreterLimits::default().with_call_depth_limit(4);
        for target in ferlium::ExecutionTarget::REFERENCE {
            let error = session
                .session_mut()
                .run_entry_with_limits(target, output.module_id, entry, vec![], limits)
                .expect_err("recursive execution must exceed its call-depth limit");
            assert_eq!(
                error.kind(),
                RuntimeErrorKind::SandboxViolation(SandboxViolationKind::CallDepthLimitExceeded {
                    limit: 4
                })
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unproductive_recursive_returns_default_to_never() {
    let mut session = TestSession::new();

    let module = session.compile_and_get_module("fn f() { g() } fn g() { f() }");
    for name in ["f", "g"] {
        let fn_def = &module.get_function(ustr::ustr(name)).unwrap().definition;
        assert_eq!(fn_def.ty_scheme.ty().ret, Type::never());
        assert!(fn_def.ty_scheme.ty_quantifiers.is_empty());
    }

    let fn_def = session.compile_and_get_fn_def("fn f(x) { f(x) }", "f");
    let fn_ty = fn_def.ty_scheme.ty();
    assert_eq!(fn_ty.args.len(), 1);
    assert_eq!(fn_ty.args[0].ty, Type::variable_id(0));
    assert_eq!(fn_ty.ret, Type::never());
    assert_eq!(fn_def.ty_scheme.ty_quantifiers, vec![TypeVar::new(0)]);

    let module = session.compile_and_get_module("fn apply(f) { f() } fn rf() { apply(rf) }");
    let rf = &module.get_function(ustr::ustr("rf")).unwrap().definition;
    assert_eq!(rf.ty_scheme.ty().ret, Type::never());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn productive_recursive_returns_are_not_defaulted_to_never() {
    let mut session = TestSession::new();
    let source = "fn f(n) { if n == 0 { [] } else { f(n - 1) } }";
    let fn_def = session.compile_and_get_fn_def(source, "f");
    assert_ne!(fn_def.ty_scheme.ty().ret, Type::never());

    assert_val_eq!(
        session.run(&format!("{source} let x: [int] = f(0); x")),
        int_a![]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn environment_cell_limit_exceeded() {
    let mut session = TestSession::new();
    let module_and_expr = session.compile("fn f() { let a = 1; let b = 2; b } f()");
    let expr = module_and_expr
        .expr
        .expect("test source should have an expr");
    let limits = ReferenceInterpreterLimits::default().with_environment_cell_limit(1);
    let mut ctx = EvalCtx::with_limits(module_and_expr.module_id, session.session(), limits);

    let error = eval_function_with_ctx(module_and_expr.module_id, expr, vec![], &mut ctx)
        .expect_err("evaluation should exceed the environment-cell limit");

    assert_eq!(
        error.kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::EnvironmentCellLimitExceeded {
            limit: 1
        })
    );
    assert!(ctx.is_poisoned());
    assert_eq!(
        eval_function_with_ctx(module_and_expr.module_id, expr, vec![], &mut ctx)
            .expect_err("a poisoned HIR executor must reject re-entry")
            .kind(),
        RuntimeErrorKind::SandboxViolation(SandboxViolationKind::EnvironmentCellLimitExceeded {
            limit: 1
        })
    );
    assert_eq!(ctx.environment.len(), 0);
    assert_eq!(ctx.call_depth, 0);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn runtime_backtrace_recovers_user_locals_from_debug_info() {
    let mut session = TestSession::new();
    // Generated calls do not contribute source backtraces yet; this test targets interpreter
    // debug-info recovery rather than language execution.
    #[cfg(target_arch = "wasm32")]
    session.run_modes([RunMode::Hir]);
    let error = session
        .try_run(
            "fn g(n: int) { let x = n + 1; let xs = [1]; xs[1] }
             fn f(a: int) { let b = a + 2; g(b) }
             f(1)",
        )
        .expect_err("evaluation should fail");
    let rendered = format!(
        "{}",
        error.format_with(&(session.source_table(), session.session().modules()))
    );

    assert!(
        rendered.contains("test::g"),
        "backtrace should include the failing user function, got:\n{rendered}"
    );
    assert!(
        rendered.contains("locals: n, x, xs"),
        "backtrace should recover locals visible in g, got:\n{rendered}"
    );
    assert!(
        rendered.contains("locals: a, b"),
        "backtrace should recover locals visible in f at the call site, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn runtime_backtrace_debug_info_respects_local_scope() {
    let mut session = TestSession::new();
    // Generated calls do not contribute source backtraces yet; this test targets interpreter
    // debug-info recovery rather than language execution.
    #[cfg(target_arch = "wasm32")]
    session.run_modes([RunMode::Hir]);
    let error = session
        .try_run(
            "fn f() {
                { let hidden = 1; 0 };
                let visible = 2;
                let xs = [1];
                xs[1]
             }
             f()",
        )
        .expect_err("evaluation should fail");
    let rendered = format!(
        "{}",
        error.format_with(&(session.source_table(), session.session().modules()))
    );

    assert!(
        rendered.contains("locals: visible, xs"),
        "backtrace should show locals visible at the failure, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("hidden"),
        "backtrace should not show locals outside their scope, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_type() {
    let mut session = TestSession::new();
    use SourceFailureKind::*;
    assert_val_eq!(session.run("if true { 2 } else { abort() }"), int(2));
    assert_eq!(
        session.fail_run("if false { 2 } else { abort() }"),
        Aborted(None)
    );
    assert_eq!(
        session.fail_run("if true { abort() } else { 2 }"),
        Aborted(None)
    );
    assert_val_eq!(session.run("if false { abort() } else { 2 }"), int(2));
    assert_val_eq!(
        session.run("fn sink(value) { () } sink(if true { 2 } else { abort() })"),
        Value::unit()
    );
    assert_eq!(
        session.fail_run("fn sink(value) { () } sink(if false { 2 } else { abort() })"),
        Aborted(None)
    );
    assert_eq!(
        session.fail_run("fn sink(value) { () } sink(if true { abort() } else { 2 })"),
        Aborted(None)
    );
    assert_val_eq!(
        session.run("fn sink(value) { () } sink(if false { abort() } else { 2 })"),
        Value::unit()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_callable_joins_are_independent_of_contributor_order() {
    for body in [
        "let f = if false { diverge } else { one }; f()",
        "let f = if true { one } else { diverge }; f()",
        "let fs = [diverge, one]; fs[1]()",
        "let fs = [one, diverge]; fs[0]()",
        "choose(false)()",
        "choose_reversed(true)()",
    ] {
        let source = format!(
            "fn diverge() {{ loop {{}} }}
            fn one() -> int {{ 1 }}
            fn choose(c) {{ if c {{ return diverge }}; return one }}
            fn choose_reversed(c) {{ if c {{ return one }}; return diverge }}
            {body}"
        );
        assert_val_eq!(TestSession::new().run(&source), int(1));
    }
    assert_val_eq!(
        TestSession::new().run(
            "fn diverge() { loop {} }
         fn choose(c, f) { if c { diverge } else { f } }
         (choose(false, || 1)(), choose(false, || true)())"
        ),
        tuple!(int(1), bool(true))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_callable_ascriptions_expose_the_expected_value_type() {
    assert_val_eq!(
        TestSession::new().run(
            "fn read(x: int) -> int { x } let f = (read: (&mut int) -> int); let mut x = 7; f(x)"
        ),
        int(7)
    );
    assert_val_eq!(
        TestSession::new().run("fn set(x: &mut _) { (x: int) = 9; } let mut x = 7; set(x); x"),
        int(9)
    );
    for body in [
        "let mut f = (diverge: () -> int); f = one; f()",
        "let mut f: () -> int = diverge; f = one; f()",
        "let f = if true { one } else { (diverge: () -> int) }; f()",
    ] {
        let source = format!("fn diverge() {{ loop {{}} }} fn one() -> int {{ 1 }} {body}");
        assert_val_eq!(TestSession::new().run(&source), int(1));
    }
}

/// A callable expected both to take its argument by value and to take it mutably takes it by
/// value, in any order, also when its result type is known only once types are published.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_upper_bounds_with_different_argument_modes_meet_in_any_order() {
    for uses in ["by_value(g);\nby_mut(g)", "by_mut(g);\nby_value(g)"] {
        let src = format!(
            "fn by_value<R>(g: (int) -> R) {{
                ()
            }}
            fn by_mut<R>(g: (&mut int) -> R) {{
                ()
            }}
            fn f(g) {{
                {uses}
            }}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "f"),
            "fn f<A ! e₀>(g: (int) -> A ! e₀) -> ()"
        );
    }
}

/// A join of callables keeps a type parameter generic when the other side fixes the argument to a
/// callable that never returns, as `never` is a subtype of every type, in either order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_joins_keep_a_parameter_generic_against_never() {
    for [first, second] in [["set", "h"], ["h", "set"]] {
        let src = format!(
            "fn die() {{
                loop {{}}
            }}
            fn set(g: &mut _) {{
                g = die
            }}
            fn pick<T>(c: bool, h: (() -> T ! ()) -> () ! ()) {{
                if c {{
                    {first}
                }} else {{
                    {second}
                }}
            }}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "pick"),
            "fn pick<T>(c: bool, h: (() -> T) -> ()) -> (&mut () -> never) -> ()"
        );
    }
}

/// Effects that inference makes equal are named alike wherever a type is compared, whichever was
/// made equal to which: what stands beside callables of one effect is solved as without them,
/// and so is a requirement that a written one answers.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn equal_effects_are_named_alike_in_either_order() {
    let make = "fn make<! E>(f: () -> int ! E) -> [() -> int ! E] { [f] }\n";
    let first = "fn first<A ! e₀>(x: A, f: () -> int ! e₀, c: bool) -> A where A: Value";
    for body in [
        "let v = [a, b];",
        "let v = [b, a];",
        "let mut v = a; v = b;",
        "let mut v = b; v = a;",
        "let v = if c { a } else { b };",
        "let v = if c { b } else { a };",
    ] {
        let src = format!(
            "{make}fn first(x, f: () -> int, c: bool) {{ let a = make(f); let b = make(f); {body} let p = (x, 1, v); p.0 }}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "first"),
            first,
            "{body}"
        );
    }
    let traits = "trait Chk<Self> { fn chk(x: Self) -> int; }
        trait Src<Self |-> Out> where Out: Chk { fn get(x: Self) -> Out; }\n";
    for elements in ["g, k, a", "k, g, a", "a, k, g"] {
        let src = format!(
            "{traits}fn f<T>(x: T, g: [() -> int], k: [() -> int]) -> int where T: Src<Out = _> {{ let a = get(x); let v = [{elements}]; chk(a) }}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "f"),
            "fn f<T ! e₀>(x: T, g: [() -> int ! e₀], k: [() -> int ! e₀]) -> int where T: Src <Out = [() -> int ! e₀]>",
            "{elements}"
        );
    }
}

/// Callables within an array have one type, as an array has one element type. So a callable
/// over such an array that is used twice, or chosen between two, has the type of an annotated
/// one; two declared effects stay distinct.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callables_within_an_array_have_one_effect_in_every_use() {
    for (param, inferred) in [
        ("([() -> int ! E]) -> ()", "([() -> int ! e₀]) -> () ! e₁"),
        (
            "(&mut [() -> int ! E]) -> ()",
            "(&mut [() -> int ! e₀]) -> () ! e₁",
        ),
        ("() -> [() -> int ! E]", "() -> [() -> int ! e₀] ! e₁"),
    ] {
        let src = format!(
            "fn u<! E>(t: {param}) {{
                ()
            }}
            fn f(t) {{
                u(t);
                u(t)
            }}"
        );
        assert_eq!(
            signature(&mut TestSession::new(), &src, "f"),
            format!("fn f<! e₀, e₁>(t: {inferred}) -> ()"),
            "{src}"
        );
    }
    let pick = |generics: &str, a: &str, b: &str| {
        format!(
            "fn pick{generics}(c: bool, a: {a}, b: {b}) {{
                if c {{
                    a
                }} else {{
                    b
                }}
            }}"
        )
    };
    for (param, inferred) in [
        ("() -> [() -> int]", "() -> [() -> int ! e₀]"),
        ("([() -> int]) -> ()", "([() -> int ! e₀]) -> ()"),
    ] {
        let src = pick("", param, param);
        assert_eq!(
            signature(&mut TestSession::new(), &src, "pick"),
            format!(
                "fn pick<! e₀, e₁, e₂>(c: bool, a: {inferred} ! e₁, b: {inferred} ! e₂) \
                 -> {inferred} ! (e₁, e₂)"
            ),
            "{src}"
        );
    }
    let src = pick("<! E, F>", "() -> [() -> int ! E]", "() -> [() -> int ! F]");
    let error = TestSession::new().fail_compilation(&src);
    assert!(
        format!("{error:?}").contains("InvalidEffectInclusion"),
        "{error:?}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_joins_can_infer_uninhabited_arguments() {
    for branches in ["from_int } else { from_bool", "from_bool } else { from_int"] {
        let prefix = format!(
            "fn from_int(x: int) -> int {{ x }}
             fn from_bool(x: bool) -> int {{ if x {{ 1 }} else {{ 0 }} }}
             fn select(b: bool) {{ if b {{ {branches} }} }}"
        );
        assert_val_eq!(
            TestSession::new().run(&format!("{prefix} let f = select(true); 7")),
            int(7)
        );
        for argument in ["(42: int)", "true"] {
            assert!(matches!(
                TestSession::new()
                    .fail_compilation(&format!("{prefix} select(true)({argument})"))
                    .into_inner(),
                CompilationErrorImpl::TypeMismatch { .. }
            ));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn numeric_default_precedes_bottom_for_delayed_divergence() {
    assert_eq!(
        TestSession::new().fail_run(
            "fn require_num<T>(x: &mut T) where T: Num { () }
         fn stop() { abort() }
         let f = if true { stop } else { stop };
         let mut x = f();
         require_num(x)"
        ),
        SourceFailureKind::Aborted(None)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn publication_preserves_declared_type_parameters() {
    for source in [
        "fn specialize<T>(x: T) -> int { x }",
        "fn identify<A, B>(x: A, y: B) -> A { y }",
    ] {
        assert!(matches!(
            TestSession::new().fail_compilation(source).into_inner(),
            CompilationErrorImpl::InvalidGenericParams { .. }
        ));
    }
    assert_val_eq!(
        TestSession::new().run("fn keep<T>(x: T) -> T { x } (keep(1), keep(true))"),
        tuple!(int(1), bool(true))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_flows_into_value_contexts_without_losing_effects() {
    for source in [
        "fn f() -> int { return abort() } f()",
        "let x: int = abort(); x",
        "let (x, y) = abort(); x + y",
        "struct Pair(int, int) let Pair(x, y) = abort(); x + y",
        "fn stop() { abort() } let f: () -> int = stop; f()",
        "fn stop() { abort() } fn invoke(f: () -> int) -> int { f() } invoke(stop)",
        "fn f() -> int { loop { break abort() } } f()",
        "let fs = [abort]; fs[0]()",
        "let fs = (abort,); fs.0()",
        "let f = if true { abort } else { abort }; f()",
    ] {
        assert_eq!(
            TestSession::new().fail_run(source),
            SourceFailureKind::Aborted(None)
        );
    }
    // Both branch orders must let the returning branch determine the result.
    for source in [
        "fn f(b: bool) -> int { if b { return 42 } else { abort() } } f(true)",
        "fn f(b: bool) -> int { if b { abort() } else { return 42 } } f(false)",
        "match Some(42) { Some(x) => x, None => abort() }",
        "match Some(42) { None => abort(), Some(x) => x }",
    ] {
        assert_val_eq!(TestSession::new().run(source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn loop_types() {
    let mut session = TestSession::new();

    fn compile_type(session: &mut TestSession, source: &str) -> Type {
        let compiled = session.compile(source);
        let expr = compiled.expr.unwrap();
        session
            .session()
            .expect_fresh_module(compiled.module_id)
            .get_function_by_id(expr)
            .unwrap()
            .definition
            .ty_scheme
            .ty
            .ret
    }

    assert_eq!(compile_type(&mut session, "loop {}"), Type::never());
    assert_eq!(compile_type(&mut session, "loop { break }"), Type::unit());
    assert_eq!(
        compile_type(&mut session, "loop { break 42 }"),
        Type::primitive::<isize>()
    );
    assert_eq!(
        compile_type(&mut session, "loop { continue }"),
        Type::never()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn loop_break_and_continue() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("loop { break 42 }"), int(42));
    assert_val_eq!(
        session.run("let mut i = 0; loop { i += 1; if i < 3 { continue }; break i }"),
        int(3)
    );
    assert_val_eq!(
        session.run("fn run() -> int { loop { break return 7 } } run()"),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn labeled_loop_break_and_continue_target_outer_loop() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("'outer: loop { loop { break 'outer 42 }; break 0 }"),
        int(42)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut outer = 0;
            let mut inner = 0;
            'outer: loop {
                outer += 1;
                if outer == 3 { break inner };
                loop {
                    inner += 1;
                    continue 'outer
                }
            }
        "#}),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn break_value_preserves_expression_precedence() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("loop { break 1 + 2 * 3 }"), int(7));
    assert_val_eq!(
        session.run("loop { break 1 + 2 == 3 and true }"),
        bool(true)
    );
    assert_val_eq!(
        session.run("let mut value = 0; loop { break value = 2 }; value"),
        int(2)
    );
    assert_val_eq!(
        session.run("loop { break if false { 1 } else { 2 } + 3 }"),
        int(5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn loop_control_must_target_enclosing_loop() {
    let mut session = TestSession::new();
    for (source, control, kind) in [
        (
            "break 1",
            LoopControlKind::Break,
            InvalidLoopControlKind::OutsideLoop,
        ),
        (
            "break; 0",
            LoopControlKind::Break,
            InvalidLoopControlKind::OutsideLoop,
        ),
        (
            "continue; 0",
            LoopControlKind::Continue,
            InvalidLoopControlKind::OutsideLoop,
        ),
        (
            "loop { break 'missing 1 }",
            LoopControlKind::Break,
            InvalidLoopControlKind::UnknownLabel {
                label: ustr::ustr("missing"),
            },
        ),
        (
            "loop { continue 'missing }",
            LoopControlKind::Continue,
            InvalidLoopControlKind::UnknownLabel {
                label: ustr::ustr("missing"),
            },
        ),
    ] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::InvalidLoopControl {
                control: actual_control,
                kind: actual_kind,
                ..
            } => {
                assert_eq!(actual_control, control);
                assert_eq!(actual_kind, kind);
            }
            other => panic!("expected invalid loop-control error, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_creation() {
    let mut session = TestSession::new();
    session.fail_compilation("[]").expect_unbound_ty_var();
    assert_val_eq!(session.run("[1]"), int_a![1]);
    assert_val_eq!(session.run("[1,]"), int_a![1]);
    assert_val_eq!(session.run("[1, 2]"), int_a![1, 2]);
    assert_val_eq!(session.run("[1, 2,]"), int_a![1, 2]);
    assert_val_eq!(session.run("[1, 1]"), int_a![1, 1]);
    assert_val_eq!(session.run("[3, 1, 7]"), int_a![3, 1, 7]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("[1][0]"), int(1));
    assert_val_eq!(session.run("[1][-1]"), int(1));
    assert_val_eq!(session.run("[1, 3][0]"), int(1));
    assert_val_eq!(session.run("[1, 3][1]"), int(3));
    assert_val_eq!(session.run("[1, 3][-1]"), int(3));
    assert_val_eq!(session.run("[1, 3][-2]"), int(1));
    assert_val_eq!(session.run("[[1, 2], [3, 4]][1][0]"), int(3));
    assert_val_eq!(session.run("let a = [1, 3]; a[0]"), int(1));
    assert_val_eq!(session.run("let a = [1, 3]; a[1]"), int(3));
    assert_val_eq!(session.run("let i = 0; [1, 3][i]"), int(1));
    assert_val_eq!(session.run("let i = 1; [1, 3][i]"), int(3));
    assert_val_eq!(session.run("let i = -1; [1, 3][i]"), int(3));
    assert_val_eq!(session.run("let i = -2; [1, 3][i]"), int(1));
    assert_val_eq!(
        session.run("let i = 0; let j = 1; [[1, 2], [3, 4]][i][j]"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_literals() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#""""#), string(""));
    assert_val_eq!(session.run(r#""hello world""#), string("hello world"));
    assert_val_eq!(
        session.run(r#""hello \"world\"""#),
        string(r#"hello "world""#)
    );
    assert_val_eq!(session.run(r#"(3, "hi").1"#), string("hi"));
    assert_val_eq!(session.run(r#"{ n: 3, text: "hi" }.text"#), string("hi"));
    assert_val_eq!(session.run(r#"["hi"][0]"#), string("hi"));
    assert_val_eq!(
        session.run(r#"match Some("hi") { Some(text) => text, None => "" }"#),
        string("hi")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_literal_hir_materializes_owned_values_from_trivial_immediates() {
    let mut session = TestSession::new();
    let compiled = session.compile(r#""hello""#);
    let module = session.session().expect_fresh_module(compiled.module_id);

    assert!(
        module
            .hir_arena
            .iter()
            .all(|(_, node)| !matches!(node.kind, NodeKind::Immediate(_))
                || node.ty != ferlium::std::string::string_type()),
        "owned strings must never appear directly in HIR immediates"
    );
    assert!(module.hir_arena.iter().any(|(_, node)| {
        matches!(
            &node.kind,
            NodeKind::StaticApply(call)
                if call.ty.fn_ty.ret == ferlium::std::string::string_type()
                    && call.arguments.len() == 1
                    && matches!(module.hir_arena[call.arguments[0].value].kind, NodeKind::Immediate(_))
        )
    }));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_literal_patterns_match_runtime_owned_strings() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"match string_concat("hel", "lo") { "hello" => 1, _ => 0 }"#),
        int(1)
    );
    assert_val_eq!(
        session.run(r#"match (3, string_concat("h", "i")) { (3, "hi") => 1, _ => 0 }"#),
        int(1)
    );
    assert_val_eq!(
        session.run(
            r#"match { n: 3, text: string_concat("h", "i") } { { n: 3, text: "hi" } => 1, _ => 0 }"#
        ),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_formatting() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"f"hello world""#), string("hello world"));
    assert_val_eq!(
        session.run(r#"let a = 1; let b = true; f"hello {a} world {b}""#),
        string("hello 1 world true")
    );
    assert_val_eq!(
        session.run(r#"let a = [1, 2]; let b = (0, true, "hi"); f"hello {a} world {b}""#),
        string("hello [1, 2] world (0, true, hi)")
    );
    assert_val_eq!(
        session.run(r#"fn nbr(x) { f" #{x}" } nbr(3)"#),
        string(" #3")
    );
    assert_val_eq!(
        session.run(r#"let café = 42; f"{{café}} = {{{  café  }}}""#),
        string("{café} = {42}")
    );
    assert_val_eq!(
        session.run(r#"let x = 1; f"\n{\tx }{x}{{}}""#),
        string("\n11{}")
    );
    assert_val_eq!(session.run(r#"f"""#), string(""));
    let s = r#"(( /* π */ f"π\n\u{1F600} { missing }" ))"#;
    session
        .fail_compilation(s)
        .expect_undefined_var_in_string_formatting(s, "missing");
    let s = r#"f"hello {a} world""#;
    session
        .fail_compilation(s)
        .expect_undefined_var_in_string_formatting(s, "a");
    let s = r#"let a = 1; f"{a} is {b}""#;
    session
        .fail_compilation(s)
        .expect_undefined_var_in_string_formatting(s, "b");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_formatting_rejects_invalid_braces() {
    let mut session = TestSession::new();
    for (source, invalid) in [
        (r#"f"π {1+1}""#, "{1+1}"),
        (r#"f"{show(a)}""#, "{show(a)}"),
        (r#"(f"{a.b}")"#, "{a.b}"),
        (r#"f"{}""#, "{}"),
        (r#"f"{  }""#, "{  }"),
        (r#"f"{outer{inner}}""#, "{"),
        (r#"f"left {""#, "{"),
        (r#"f"right }""#, "}"),
        (r#"f"\nλ {}""#, "{}"),
        (r#"f"\u{7b}a.b}""#, r"\u{7b}a.b}"),
    ] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::InvalidBracesInStringFormatting { span } => {
                assert_eq!(&source[span.as_range()], invalid);
            }
            other => panic!("unexpected error for {source}: {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_formatting_in_loops() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"let mut s = ""; for i in 0..2 { s = f"{s}{i}" }; s"#),
        string("01")
    );
    // Optimized MIR forwards `s` into the format builder. A pre-existing snapshot must retain the
    // old value, and appending a combining mark must still perform the ordinary NFC normalization.
    assert_val_eq!(
        session.run(
            "let mut s = \"e\"; let snapshot = s; let accent = \"\\u{0301}\"; \
             for i in 0..1 { s = f\"{s}{accent}\" }; f\"{snapshot}|{s}\""
        ),
        string("e|é")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_formatting_normalizes_literal_segments() {
    let mut session = TestSession::new();
    // Literal segments are appended from compiler constant data rather than through a materialized
    // `string`, so they must apply the same NFC rule: a segment opening on a combining mark
    // composes with whatever the interpolation before it produced.
    assert_val_eq!(
        session.run("let e = \"e\"; f\"{e}\\u{0301}x\""),
        string("éx")
    );
    assert_val_eq!(session.run("f\"\\u{0301}\""), string("\u{0301}"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn to_string() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("to_string(true)"), string("true"));
    assert_val_eq!(session.run("to_string(false)"), string("false"));
    assert_val_eq!(session.run("to_string(1)"), string("1"));
    assert_val_eq!(session.run("to_string(-17)"), string("-17"));
    assert_val_eq!(session.run("to_string(0.0)"), string("0"));
    assert_val_eq!(session.run("to_string(0.1)"), string("0.1"));
    assert_val_eq!(
        session.run("to_string(\"hello world\")"),
        string("hello world")
    );
    assert_val_eq!(session.run("to_string((1, true))"), string("(1, true)"));
    assert_val_eq!(
        session.run("to_string({x: 1, y: true})"),
        string("{ x: 1, y: true }")
    );
    assert_val_eq!(session.run("to_string(MyVariant)"), string("MyVariant"));
    assert_val_eq!(
        session.run("to_string(MyVariant2(1, true))"),
        string("MyVariant2 (1, true)")
    );
    assert_val_eq!(
        session.run("struct Point(int, int) to_string(Point(1, 2))"),
        string("Point (1, 2)")
    );
    assert_val_eq!(
        session.run(
            r#"struct Person { name: string, age: int } to_string(Person { name: "Alice", age: 30 })"#
        ),
        string("Person { age: 30, name: Alice }")
    );
    assert_val_eq!(
        session.run("enum OptionInt { None, Some(int) } to_string(OptionInt::None)"),
        string("OptionInt::None")
    );
    assert_val_eq!(
        session.run("enum OptionInt { None, Some(int) } to_string(OptionInt::Some(32))"),
        string("OptionInt::Some (32)")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn modules() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("fn a(x) { x }"), unit());
    assert_val_eq!(session.run("fn a(x) { x } a(1)"), int(1));
    assert_val_eq!(session.run("fn a(x) { x + 1 } a(1)"), int(2));
    assert_val_eq!(
        session.run("fn d(x) { 2 * x } fn s(x) { x + 1 } d(s(s(1)))"),
        int(6)
    );
    session
        .fail_compilation("fn a() {} fn a() {}")
        .expect_name_defined_multiple_times("a");
    session
        .fail_compilation("struct a; fn a() {}")
        .expect_name_defined_multiple_times("a");
    session
        .fail_compilation("struct a(int, bool) fn a() {}")
        .expect_name_defined_multiple_times("a");
    session
        .fail_compilation("struct a { x: int } fn a() {}")
        .expect_name_defined_multiple_times("a");
    session
        .fail_compilation("enum a {} fn a() {}")
        .expect_name_defined_multiple_times("a");
    session
        .fail_compilation("enum a { True, False } fn a() {}")
        .expect_name_defined_multiple_times("a");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn deep_modules() {
    let mut session = TestSession::new();
    // Test that the same function name can exist in different modules.
    assert_val_eq!(
        session.run("(deep::level1::level(), deep::deeper::level2::level())"),
        int_tuple!(1, 2)
    );
    // Validate newtype equality when from same module.
    assert_val_eq!(
        session.run("deep::level1::Pair(1, 2) == deep::level1::Pair(1, 2)"),
        bool(true),
    );
    // Validate newtype inequality when from different modules.
    session
        .fail_compilation("deep::level1::Pair(1, 2) == deep::deeper::level2::Pair(1, 2)")
        .as_named_type_mismatch()
        .unwrap();
    // Validate first-class function passing between modules.
    assert_val_eq!(
        session.run("deep::deeper::level2::receiver(deep::level1::sender())"),
        float(2.5)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn use_definitions() {
    // Use symbols from deep modules.
    let mut session = TestSession::new();
    assert_val_eq!(session.run("use deep::level1::level; level()"), int(1));
    assert_val_eq!(
        session.run("use deep::deeper::level2::level; level()"),
        int(2)
    );
    assert_val_eq!(
        session.run("use deep::level1::Pair; Pair(3, 4)"),
        int_tuple!(3, 4)
    );
    assert_val_eq!(
        session.run("use deep::level1::Pair; fn level() { 3 } level()"),
        int(3)
    );
    assert_val_eq!(
        session.run("use deep::deeper::level2::Pair; Pair(5, 6)"),
        int_tuple!(5, 6)
    );

    // Use wildcard imports.
    assert_val_eq!(
        session.run("use deep::level1::*; Pair(1,3).1 + level()"),
        int(4)
    );

    // Allow wildcard and explicit imports together.
    assert_val_eq!(
        session.run(
            "use deep::deeper::level2::*; use deep::deeper::level2::level; level() + Pair(2,3).0"
        ),
        int(4)
    );
    assert_val_eq!(
        session.run("use deep::level1::*; use deep::deeper::level2::level; level()"),
        int(2)
    );

    // Allow wildcard and local definitions together.
    assert_val_eq!(session.run("use deep::level1::*; fn level() {}"), unit());
    // Intentionally shadow an imported struct with a function of the same name.
    {
        let mut shadow = TestSession::new();
        shadow.session_mut().set_lint_levels(Default::default());
        assert_val_eq!(shadow.run("use deep::level1::*; fn Pair() {}"), unit());
    }

    // Use multiple grouped imports.
    assert_val_eq!(
        session.run("use deep::{level1::Pair, deeper::{level2::level}}; level() + Pair(2,3).0"),
        int(4)
    );

    // Use entire modules.
    // FIXME: these is currently not implemented
    // assert_val_eq!(session.run("use deep::level1; level1::level()"), int(1));
    // assert_eq!(
    //     session.run("use deep::deeper::level2; level2::level()"),
    //     int(2)
    // );

    // Detect missing imports.
    session
        .fail_compilation("use deep::level1::nonexistent;")
        .as_import_not_found()
        .unwrap();

    // Detect import name conflicts.
    session
        .fail_compilation("use deep::level1::level; use deep::level1::level;")
        .as_name_imported_multiple_times()
        .unwrap();
    session
        .fail_compilation("use deep::level1::level; use deep::deeper::level2::level;")
        .as_name_imported_multiple_times()
        .unwrap();
    session
        .fail_compilation("use deep::level1::*; use deep::deeper::level2::*; level")
        .as_name_imported_multiple_times()
        .unwrap();

    // Detect conflicts with local definitions.
    session
        .fail_compilation("use deep::level1::level; fn level() {}")
        .as_import_conflicts_with_local_definition()
        .unwrap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_functions() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn fact(x) { if x > 1 { x * fact(x-1) } else { 1 } } fact(5)"),
        int(120)
    );
    assert_val_eq!(
        session.run(
            r#"fn is_even(n) {
                if n == 0 {
                    true
                } else {
                    is_odd(n - 1)
                }
            }

            fn is_odd(n) {
                if n == 0 {
                    false
                } else {
                    is_even(n - 1)
                }
            }

            is_even(10)"#
        ),
        bool(true)
    );
    assert_val_eq!(
        session.run("fn f(a) { let p = g(a); } fn g(a) { 0 }"),
        unit()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn fn_pipes() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("1 |> add(1)"), int(2));
    assert_val_eq!(session.run("2 |> mul(3) |> add(1) |> div(2)"), float(3.5));
    assert_val_eq!(
        session.run("let mut a = 1; a = 2 |> mul(3) |> add(1) |> div(2); a"),
        float(3.5)
    );
    assert_val_eq!(
        session.run("[1, 2] |> concat([3, 4]) |> map(|x| x*x)"),
        int_a![1, 4, 9, 16]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_opens_property_destination_after_rhs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
        @props::my_scope.my_array = [0];
        @props::my_scope.my_array[0] = {
            @props::my_scope.my_array = [1, 2];
            9
        };
        @props::my_scope.my_array
    "#
        ),
        int_a![9, 2]
    );
    assert_val_eq!(
        session.run(
            r#"
        @props::my_scope.my_var = 1;
        @props::my_scope.my_var += { @props::my_scope.my_var = 5; 2 };
        @props::my_scope.my_var
    "#
        ),
        int(7)
    );
    assert_val_eq!(
        session.run(
            r#"
        @props::my_scope.my_array = [1];
        @props::my_scope.my_array[-1] += { @props::my_scope.my_array = [10, 20]; 2 };
        @props::my_scope.my_array
    "#
        ),
        int_a![10, 22]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn properties() {
    let mut session = TestSession::new();
    // simple value
    set_property_value(0);
    assert_val_eq!(session.run("@props::my_scope.my_var"), int(0));
    set_property_value(1);
    assert_val_eq!(session.run("@props::my_scope.my_var"), int(1));
    session.run("@props::my_scope.my_var = 2");
    assert_eq!(get_property_value(), 2);
    session.run("@props::my_scope.my_var = @props::my_scope.my_var * 2 + 3");
    assert_eq!(get_property_value(), 7);
    session.run("fn f(x) { x * 2 } @props::my_scope.my_var = f(@props::my_scope.my_var)");
    assert_eq!(get_property_value(), 14);
    session
        .fail_compilation("@props::my_scope.my_var.a")
        .into_inner()
        .into_invalid_record_field_access()
        .unwrap();
    session
        .fail_compilation("@props::my_scope.my_var.a = 2")
        .into_inner()
        .into_invalid_record_field_access()
        .unwrap();

    // array value
    set_array_property_value(int_a![]);
    assert_val_eq!(session.run("@props::my_scope.my_array"), int_a![]);
    session.run("@props::my_scope.my_array = [1, 2]");
    assert_val_eq!(get_array_property_value(), int_a![1, 2]);
    assert_val_eq!(session.run("@props::my_scope.my_array"), int_a![1, 2]);
    session.run("@props::my_scope.my_array = concat(@props::my_scope.my_array, [3, 4])");
    assert_val_eq!(session.run("@props::my_scope.my_array"), int_a![1, 2, 3, 4]);
    session.run("@props::my_scope.my_array[0] = 5");
    assert_val_eq!(get_array_property_value(), int_a![5, 2, 3, 4]);
    session.run("@props::my_scope.my_array[3] += 1");
    assert_val_eq!(get_array_property_value(), int_a![5, 2, 3, 5]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_ascription() {
    let mut session = TestSession::new();
    // Basic case
    assert_val_eq!(session.run("let x: int = 5; x"), int(5));
    assert_val_eq!(session.run("let x: float = 5; x"), float(5.0));
    assert_val_eq!(session.run("(5: int)"), int(5));
    assert_val_eq!(session.run("(5: float)"), float(5.0));

    // Optimisation
    let module_and_expr = session.compile("1");
    let module = session
        .session()
        .expect_fresh_module(module_and_expr.module_id);
    let body = module
        .get_function_by_id(module_and_expr.expr.unwrap())
        .unwrap()
        .code
        .as_script()
        .unwrap()
        .entry_node_id;
    let arena = &module.hir_arena;
    let root = &arena[body];
    assert!(
        arena[root.kind.as_block().unwrap().body[0]]
            .kind
            .is_call_dictionary_function()
    );
    let module_and_expr = session.compile("(1: int)");
    let module = session
        .session()
        .expect_fresh_module(module_and_expr.module_id);
    let body = module
        .get_function_by_id(module_and_expr.expr.unwrap())
        .unwrap()
        .code
        .as_script()
        .unwrap()
        .entry_node_id;
    let arena = &module.hir_arena;
    let root = &arena[body];
    assert!(
        arena[root.kind.as_block().unwrap().body[0]]
            .kind
            .is_immediate()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn cast_as_syntax() {
    let mut session = TestSession::new();
    // Identity casts
    assert_val_eq!(session.run("(5: int) as int"), int(5));
    assert_val_eq!(session.run("(5.3: float) as float"), float(5.3));
    assert_val_eq!(session.run("fn f(v) { v as float } f(5.3)"), float(5.3));
    // Basic case
    assert_val_eq!(session.run("let x: int = 5; x as float"), float(5.0));
    assert_val_eq!(session.run("let x = 5.3; x as int"), int(5));
    assert_val_eq!(session.run("(5: int) as float"), float(5.0));
    assert_val_eq!(session.run("5.3 as int"), int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn cast_as_precedence() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("2 * 3 as float"), float(6.0));

    // as binds tighter than multiplication (a * b as T) = (a * (b as T))
    assert_val_eq!(session.run("2 * 3 as float"), float(6.0));
    assert_val_eq!(session.run("10 / 2 as float"), float(5.0));

    // as binds looser than unary operators (-a as T) = ((-a) as T)
    assert_val_eq!(session.run("-(5 as float)"), float(-5.0));
    assert_val_eq!(session.run("let x = -3; x as float"), float(-3.0));

    // as is left-associative (a as B as C) = ((a as B) as C)
    assert_val_eq!(session.run("5 as float as int"), int(5));

    // as binds looser than field access and indexing
    assert_val_eq!(
        session.run("let a: [int] = [1, 2, 3]; a[0] as float"),
        float(1.0)
    );

    // as binds tighter than comparison
    assert_val_eq!(session.run("let x = 3 as float; x == 3.0"), bool(true));
    assert_val_eq!(session.run("5 as float < 6.0"), bool(true));

    // as binds tighter than addition
    assert_val_eq!(session.run("2 + 3 as float"), float(5.0)); // (2.0 + 3.0)
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn early_returns() {
    let mut session = TestSession::new();
    // Basic return in function
    assert_val_eq!(session.run("fn f() { return 42 } f()"), int(42));
    assert_val_eq!(session.run("fn f() { return 42; 1 } f()"), int(42));

    // Return with different types
    assert_val_eq!(session.run("fn f() { return true } f()"), bool(true));
    assert_val_eq!(
        session.run("fn f() { return (1, 2) } f()"),
        int_tuple!(1, 2)
    );
    assert_val_eq!(
        session.run("fn f() { return [1, 2, 3] } f()"),
        int_a![1, 2, 3]
    );

    // Return in if expression
    assert_val_eq!(
        session.run("fn f(x) { if x { return 1 }; 2 } f(true)"),
        int(1)
    );
    assert_val_eq!(
        session.run("fn f(x) { if x { return 1 }; 2 } f(false)"),
        int(2)
    );
    assert_val_eq!(
        session.run("fn f(x) { if x { return 1 } else { return 2 } } f(true)"),
        int(1)
    );
    assert_val_eq!(
        session.run("fn f(x) { if x { return 1 } else { return 2 } } f(false)"),
        int(2)
    );

    // Return in block
    assert_val_eq!(session.run("fn f() { { return 1 }; 2 } f()"), int(1));
    assert_val_eq!(session.run("fn f() { { { return 1 } }; 2 } f()"), int(1));

    // Return in loop
    assert_val_eq!(
        session.run("fn f() { for i in 0..10 { if i == 5 { return i } }; 99 } f()"),
        int(5)
    );
    assert_val_eq!(
        session.run("fn f() { for i in 0..10 { if i > 100 { return i } }; 99 } f()"),
        int(99)
    );

    // Return in match expression
    assert_val_eq!(
        session.run("fn f(x) { match x { true => return 1, false => 2 } } f(true)"),
        int(1)
    );
    assert_val_eq!(
        session.run("fn f(x) { match x { true => return 1, false => 2 } } f(false)"),
        int(2)
    );
    assert_val_eq!(
        session.run("fn f(x) { match x { true => 1, false => return 2 } } f(false)"),
        int(2)
    );

    // Multiple return paths
    assert_val_eq!(
        session.run("fn f(x) { if x < 0 { return 0 }; if x > 10 { return 10 }; x } f(-5)"),
        int(0)
    );
    assert_val_eq!(
        session.run("fn f(x) { if x < 0 { return 0 }; if x > 10 { return 10 }; x } f(5)"),
        int(5)
    );
    assert_val_eq!(
        session.run("fn f(x) { if x < 0 { return 0 }; if x > 10 { return 10 }; x } f(15)"),
        int(10)
    );

    // Return with computation
    assert_val_eq!(session.run("fn f(x) { return x * 2 + 1 } f(5)"), int(11));
    assert_val_eq!(session.run("fn f(x, y) { return x + y } f(3, 4)"), int(7));

    // Return in lambdas
    assert_val_eq!(session.run("let f = || { return 42 }; f()"), int(42));
    assert_val_eq!(
        session.run("let f = |x| { if x { return 1 }; 2 }; f(true)"),
        int(1)
    );
    assert_val_eq!(
        session.run("let f = |x| { if x { return 1 }; 2 }; f(false)"),
        int(2)
    );

    // Return without value (unit)
    assert_val_eq!(session.run("fn f() { return () } f()"), unit());
    assert_val_eq!(session.run("fn f() { return; } f()"), unit());
    assert_val_eq!(session.run("fn f() { return } f()"), unit());
    assert_val_eq!(session.run("let f = || { return; }; f()"), unit());
    assert_val_eq!(
        session.run("fn f() { if true { return; }; panic(\"unreachable\") } f()"),
        unit()
    );
    assert_val_eq!(
        session.run("fn f() { match true { true => return, false => () } } f()"),
        unit()
    );
    session
        .fail_compilation("fn f() -> int { return; } f()")
        .expect_type_mismatch("()", "int");
    session
        .fail_compilation("return;")
        .expect_return_outside_function();
    // Note: this creates a compilation error because the compiler is not able to infer
    // that the last expression is dead.
    //assert_val_eq!(session.run("fn f() { return (); 1 } f()"), unit());

    // Error: return outside function
    session
        .fail_compilation("return 1")
        .expect_return_outside_function();
    session
        .fail_compilation("let x = return 1; x")
        .expect_return_outside_function();
    session
        .fail_compilation("if true { return 1 }")
        .expect_return_outside_function();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_never_callback_preserves_its_call_contract() {
    for source in [
        "fn invoke(f: () -> int) -> int { f() } invoke(abort)",
        "fn invoke(f: () -> int) -> int { f() } invoke(black_box(abort))",
        "fn invoke(f: () -> (int, int)) -> (int, int) { f() } invoke(abort)",
        "let f: () -> int = abort; f()",
        "fn stop() { abort() } fn invoke(f: () -> int) -> int { f() } invoke(stop)",
    ] {
        assert_eq!(
            TestSession::new().fail_run(source),
            SourceFailureKind::Aborted(None)
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_bounds_wait_for_numeric_trait_output_defaulting() {
    let prefix = r#"
        fn one() -> int { 1 }
        fn stop() { loop {} }
        trait Make<Self |-> Output> { fn make(value: Self) -> Output; }
        impl Make for <Self = int |-> Output = () -> int> {
            fn make(value: int) -> () -> int { one }
        }
    "#;
    for branches in [
        "if false { stop } else { make(1) }",
        "if true { make(1) } else { stop }",
    ] {
        for body in [
            format!("let g = {branches}; g()"),
            format!("fn run() -> int {{ let g = {branches}; g() }} run()"),
        ] {
            assert_val_eq!(TestSession::new().run(&format!("{prefix} {body}")), int(1));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn numeric_default_waits_for_pending_upper_bound() {
    let prefix = r#"
        trait Make<Self |-> Output> { fn make(value: Self) -> Output; }
        impl Make for <Self = int |-> Output = float> {
            fn make(value: int) -> float { 2.0 }
        }
    "#;
    // Defaulting the producer's separate input unlocks the float upper bound.
    // Defaulting the other literal to int first would reject this valid join.
    for branches in ["if c { 1 } else { make(1) }", "if c { make(1) } else { 1 }"] {
        let source = format!(
            "{prefix} fn run(c: bool) {{ let value = {branches}; () }} run(true); run(false)"
        );
        assert_val_eq!(TestSession::new().run(&source), unit());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn shared_trait_input_defaults_in_function_bodies() {
    let prefix = r#"
        trait Make<Self |-> Output> { fn make(value: Self) -> Output; }
        impl Make for <Self = int |-> Output = int> {
            fn make(value: int) -> int { value }
        }
    "#;
    for branches in ["if c { a } else { make(a) }", "if c { make(a) } else { a }"] {
        for body in [
            format!("let c = false; let a = 1; let b = {branches}; ()"),
            format!(
                "fn run(c: bool) {{ let a = 1; let b = {branches}; () }} run(true); run(false)"
            ),
            format!(
                "fn run(c: bool) {{ let a = 1; let b = {branches}; if c {{ again(false) }}; () }}
                 fn again(c: bool) {{ if c {{ run(false) }}; () }} run(true); again(true)"
            ),
        ] {
            assert_val_eq!(TestSession::new().run(&format!("{prefix} {body}")), unit());
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn shared_trait_input_defaulting_checks_the_output_contract() {
    let prefix = r#"
        trait Make<Self |-> Output> { fn make(value: Self) -> Output; }
        impl Make for <Self = int |-> Output = bool> {
            fn make(value: int) -> bool { false }
        }
    "#;
    for branches in ["if c { a } else { make(a) }", "if c { make(a) } else { a }"] {
        let source =
            format!("{prefix} fn run(c: bool) {{ let a = 1; let b = {branches}; () }} run(false)");
        TestSession::new().fail_compilation(&source);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_bounds_wait_for_unit_trait_input_defaulting() {
    let source = r#"
        fn one() -> int { 1 }
        fn stop() { loop {} }
        struct Marker<T>(Option<T>)
        trait Make<Self |-> Output> { fn make(value: Self) -> Output; }
        impl Make for <Self = Marker<()> |-> Output = () -> int> {
            fn make(value: Marker<()>) -> () -> int { one }
        }
        let g = if false { stop } else { make(Marker(None)) };
        g()
    "#;
    assert_val_eq!(TestSession::new().run(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn callable_bounds_wait_for_nested_trait_output_contributors() {
    let prefix = r#"
        fn one() -> int { 1 }
        fn stop() { loop {} }
        trait Pending<Self |-> Output> { fn pending(value: Self) -> Output; }
        impl Pending for <Self = int |-> Output = (() -> int,)> {
            fn pending(value: int) -> (() -> int,) { (one,) }
        }
    "#;
    for body in [
        "fn same<T>(a: T, b: (T,)) -> T { b.0 } same(stop, pending(1))()",
        "fn same<T>(b: (T,), a: T) -> T { b.0 } same(pending(1), stop)()",
        "let pair = pending(1); let g = if false { stop } else { pair.0 }; g()",
        "let pair = pending(1); let g = if true { pair.0 } else { stop }; g()",
    ] {
        assert_val_eq!(TestSession::new().run(&format!("{prefix} {body}")), int(1));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn aggregate_ascriptions_with_unreachable_bottom_elements() {
    for source in [
        "let values = if false { [abort()] } else { [] }; len((values: [int]))",
        "fn values() { if false { [abort()] } else { [] } } len((values(): [int]))",
        "let values = (if false { [abort()] } else { [] },); len((values: ([int],)).0)",
    ] {
        assert_val_eq!(TestSession::new().run(source), int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_iteration_rejects_nominal_entry_callback_for_tuple_items() {
    let source = r#"
        struct Entry<K, V> { key: K, value: V }
        fn contains<K, V>(collection: [(K, V)], entry: Entry<K, V>) -> bool { true }
        fn compare(left, right, contains) -> bool {
            for value in left { if not contains(right, value) { return false } };
            true
        }
        compare([(1, 2)], [(1, 2)], contains)
    "#;
    assert!(matches!(
        TestSession::new().fail_compilation(source).into_inner(),
        CompilationErrorImpl::TypeMismatch { .. }
    ));
}
