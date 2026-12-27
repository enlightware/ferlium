// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use super::harness::{
    RunMode, TestSession, expected_array_infer, expected_tuple, int, signature, string,
};
use ferlium::{
    SourceId,
    ast::{ModuleDisplay, PExprKind, SubscriptAstIndex, SubscriptMemberMode},
    compiler::error::{
        CompilationError, CompilationErrorImpl, FieldAccessSite, InvalidRecordFieldContext,
        InvalidSubscriptDefinitionKind, InvalidYieldKind, MutabilityMustBeWhat, RuntimeErrorKind,
        SourceFailureKind, SubscriptDefinitionSubject,
    },
    format::FormatWith,
    hir::{ENodeArena, ENodeId, NodeKind},
    module::{ShowModuleWithOptions, id::Id},
    parse_module_and_expr,
    std::{array::int_array_type, math::int_type},
    types::{
        effects::{PrimitiveEffect, effect, no_effects},
        r#type::{SubscriptMemberConvention, TypeKind},
    },
};
use indoc::{formatdoc, indoc};
use test_log::test;
use ustr::ustr;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_subscript_bundle_members() {
    let (module, _, _arena) = parse_module_and_expr(
        indoc! { r#"
            subscript pixel(texture: int, index: int) -> int {
                ref {
                    yield texture
                }

                mut {
                    yield texture
                }
            }
        "# },
        SourceId::from_index(1),
        true,
    )
    .expect("subscript module should parse");

    assert_eq!(module.subscripts.len(), 1);
    let subscript = &module.subscripts[SubscriptAstIndex::new(0)];
    assert_eq!(subscript.name.0, ustr("pixel"));
    assert_eq!(subscript.members.len(), 2);
    assert_eq!(subscript.members[0].mode, SubscriptMemberMode::ref_());
    assert_eq!(subscript.members[1].mode, SubscriptMemberMode::mut_());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_shared_subscript_bundle_member() {
    let (module, _, _arena) = parse_module_and_expr(
        indoc! { r#"
            subscript pixel(texture: int, index: int) -> int {
                ref mut {
                    yield texture
                }
            }
        "# },
        SourceId::from_index(1),
        true,
    )
    .expect("subscript module should parse");

    assert_eq!(module.subscripts.len(), 1);
    let subscript = &module.subscripts[SubscriptAstIndex::new(0)];
    assert_eq!(subscript.name.0, ustr("pixel"));
    assert_eq!(subscript.members.len(), 1);
    assert_eq!(subscript.members[0].mode, SubscriptMemberMode::ref_mut());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_projection_subscript_definition() {
    let (module, _, _arena) = parse_module_and_expr(
        indoc! { r#"
            subscript Vec2.x(self) -> int {
                ref mut {
                    self.x
                }
            }
        "# },
        SourceId::from_index(1),
        true,
    )
    .expect("projection subscript module should parse");

    assert_eq!(module.subscripts.len(), 1);
    let subscript = &module.subscripts[SubscriptAstIndex::new(0)];
    assert_eq!(subscript.name.0, ustr("x"));
    assert!(subscript.projection_receiver.is_some());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn formats_subscript_member_body_with_nested_indentation() {
    let (module, _, arena) = parse_module_and_expr(
        indoc! { r#"
            subscript Pixel.x(self) -> int {
                ref mut {
                    self.coords[0]
                }
            }
        "# },
        SourceId::from_index(1),
        true,
    )
    .expect("projection subscript module should parse");
    let session = TestSession::new();

    let rendered = ModuleDisplay::new(&module, &arena)
        .format_with(&session.std_module_env())
        .to_string();

    assert_eq!(
        rendered,
        indoc! { r#"
            Subscripts:
                subscript Pixel.x(self) -> int {
                  ref mut
                  self
                    .coords
                  [
                    0
                  ]
                }
        "# }
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn formats_access_parameters_as_written() {
    let (module, _, arena) = parse_module_and_expr(
        indoc! { r#"
            subscript pick(xs: &access [int], t: subscript(&access [int]) -> int ref mut) -> int {
                ref mut {
                    xs
                }
            }
        "# },
        SourceId::from_index(1),
        true,
    )
    .expect("access parameters should parse");
    let session = TestSession::new();

    let rendered = ModuleDisplay::new(&module, &arena)
        .format_with(&session.std_module_env())
        .to_string();

    assert!(
        rendered.contains(
            "subscript pick(xs: &access [int], t: subscript(&access [int]) -> int ref mut) -> int"
        ),
        "{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn access_is_a_keyword_only_after_ampersand_in_subscript_parameters() {
    let mut session = experimental_session();
    let value = session.run(indoc! { r#"
        fn twice(access: int) -> int {
            let access = access * 2;
            access
        }
        let access = { access: 3 };
        twice(access.access)
    "# });
    assert_val_eq!(value, int(6));
    // A function takes no parameter according to the access.
    for source in [
        "fn f(xs: &access [int]) -> int { xs[0] }\n()",
        "fn f(t: (&access [int]) -> int) { () }\n()",
    ] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::ParsingFailed(_) => {}
            other => panic!("expected `{source}` not to parse, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_unary_named_subscript_access() {
    let (_module, expr, arena) =
        parse_module_and_expr("value->[cell]", SourceId::from_index(1), true)
            .expect("named subscript expression should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::NamedSubscript(data) = &arena[expr].kind else {
        panic!(
            "expected named subscript expression, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(data.name.0, ustr("cell"));
    assert_eq!(data.args.len(), 0);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_named_subscript_access_with_arguments() {
    let (_module, expr, arena) =
        parse_module_and_expr("value->[pixel](1, 2)", SourceId::from_index(1), true)
            .expect("named subscript expression should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::NamedSubscript(data) = &arena[expr].kind else {
        panic!(
            "expected named subscript expression, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(data.name.0, ustr("pixel"));
    assert_eq!(data.args.len(), 2);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parses_chained_named_subscript_access() {
    let (_module, expr, arena) =
        parse_module_and_expr("value->[outer]->[inner]", SourceId::from_index(1), true)
            .expect("chained named subscript expression should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::NamedSubscript(inner) = &arena[expr].kind else {
        panic!(
            "expected outer expression to be named subscript, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(inner.name.0, ustr("inner"));
    let PExprKind::NamedSubscript(outer) = &arena[inner.receiver].kind else {
        panic!(
            "expected chained receiver to be named subscript, got {:?}",
            arena[inner.receiver].kind
        );
    };
    assert_eq!(outer.name.0, ustr("outer"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_has_lower_precedence_than_ordinary_suffixes() {
    let (_module, expr, arena) =
        parse_module_and_expr("value.field(1)->[cell]", SourceId::from_index(1), true)
            .expect("named subscript expression should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::NamedSubscript(data) = &arena[expr].kind else {
        panic!(
            "expected named subscript expression, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(data.name.0, ustr("cell"));
    assert!(matches!(arena[data.receiver].kind, PExprKind::Apply(_)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_allows_following_ordinary_suffixes() {
    let (_module, expr, arena) =
        parse_module_and_expr("value->[row](0)[1]", SourceId::from_index(1), true)
            .expect("named subscript followed by index should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::Index(index) = &arena[expr].kind else {
        panic!("expected index expression, got {:?}", arena[expr].kind);
    };
    let PExprKind::NamedSubscript(data) = &arena[index.array].kind else {
        panic!(
            "expected indexed receiver to be named subscript, got {:?}",
            arena[index.array].kind
        );
    };
    assert_eq!(data.name.0, ustr("row"));
    assert_eq!(data.args.len(), 1);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_result_call_requires_parentheses() {
    let (_module, expr, arena) =
        parse_module_and_expr("(value->[cell])(1)", SourceId::from_index(1), true)
            .expect("parenthesized named subscript result call should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::Apply(data) = &arena[expr].kind else {
        panic!(
            "expected application expression, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(data.args.len(), 1);
    assert!(matches!(
        arena[data.func].kind,
        PExprKind::NamedSubscript(_)
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_has_higher_precedence_than_unary_operators() {
    let (_module, expr, arena) =
        parse_module_and_expr("-value->[cell]", SourceId::from_index(1), true)
            .expect("named subscript expression should parse");

    let expr = single_top_level_expr(expr.expect("expected expression"), &arena);
    let PExprKind::Apply(data) = &arena[expr].kind else {
        panic!(
            "expected unary operator application, got {:?}",
            arena[expr].kind
        );
    };
    assert_eq!(data.args.len(), 1);
    assert!(matches!(
        arena[data.args[0]].kind,
        PExprKind::NamedSubscript(_)
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_empty_named_subscript_argument_list() {
    assert!(parse_module_and_expr("value->[cell]()", SourceId::from_index(1), true).is_err());
}

fn single_top_level_expr(
    expr: ferlium::ast::PExprId,
    arena: &ferlium::ast::PExprArena,
) -> ferlium::ast::PExprId {
    match &arena[expr].kind {
        PExprKind::Block(exprs) if exprs.len() == 1 => exprs[0],
        _ => expr,
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_named_subscript_access_in_user_code_for_now() {
    let mut session = TestSession::new();
    assert!(session.try_compile("1->[cell]").is_err());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiles_subscript_member_yielding_a_place() {
    let mut session = TestSession::new();
    session.compile(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                yield local
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_module_exposes_subscript_by_name() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                yield local
            }
        }
    "# });

    let subscript = module
        .get_subscript(ustr("cell"))
        .expect("subscript should be available by source name");
    let signature = subscript.expect_resolved_signature();
    assert_eq!(signature.arg_names, vec![ustr("value")]);
    assert_eq!(signature.args.len(), 1);
    assert_eq!(signature.args[0].ty, int_type());
    assert_eq!(signature.ret, int_type());
    assert!(subscript.ref_member.is_some());
    assert!(subscript.mut_member.is_none());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_member_without_yield_is_addressor_place() {
    let mut session = experimental_session();
    let module = session.compile_and_get_module(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }
    "# });

    let subscript = module
        .get_subscript(ustr("first"))
        .expect("subscript should be available by source name");
    let ref_member = subscript.ref_member.as_ref().unwrap();
    let mut_member = subscript.mut_member.as_ref().unwrap();
    assert_eq!(ref_member.function, mut_member.function);
    assert_eq!(
        ref_member.provenance,
        SubscriptMemberConvention::AddressorPlace
    );
    assert_eq!(
        mut_member.provenance,
        SubscriptMemberConvention::AddressorPlace
    );
    let function = module
        .get_function_by_id(ref_member.function)
        .expect("subscript member function should exist");
    assert!(function.definition.returns_place());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_owned_local_return_root() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript cell(value: int) -> int {
                ref {
                    let mut local = value;
                    local
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("cell")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_addressor_rooted_in_owned_local() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript first(values: &mut [int]) -> int {
                ref {
                    let mut local = values;
                    local[0]
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("first")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_addressor_rooted_in_non_base_parameter() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript first(first_values: &mut [int], values: &mut [int]) -> int {
                ref {
                    values[0]
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("first")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
}

/// A member that is written through does not give back a parameter that it takes by value,
/// whole or in part.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_written_member_does_not_give_back_a_parameter_taken_by_value() {
    for (parameter, body) in [
        ("v: int", "mut { v }"),
        ("v: int", "ref mut { v }"),
        ("v: int", "mut { return v }"),
        ("v: (int, int)", "mut { v.0 }"),
    ] {
        experimental_session()
            .fail_compilation(&format!("subscript cell({parameter}) -> int {{ {body} }}"))
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
    experimental_session()
        .fail_compilation("subscript cell<T>(v: T) -> T { mut { v } }")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    // Read only, a parameter that says nothing about how it is taken is taken by value.
    assert_val_eq!(
        experimental_session().run("subscript id(v) -> int { ref { v } } let b = 7; b->[id]"),
        int(7)
    );
}

/// A member may give back the whole of its first parameter, however it takes it and whatever its
/// type: the place is the storage of the caller, also for a scalar and for a temporary.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_member_gives_back_the_whole_of_its_first_parameter() {
    for (program, expected) in [
        (
            "subscript id(v: &access int) -> int { ref mut { v } }
             let mut a = 1; a->[id] = 5; let b = 7; (a, a->[id], b->[id], (a + 2)->[id])",
            "(5, 5, 7, 7)",
        ),
        (
            "subscript id(v: &access int) -> int { ref mut { return v } }
             let mut a = 1; a->[id] += 4; (a, 3->[id])",
            "(5, 3)",
        ),
        (
            "subscript id(v: int) -> int { ref { v } }
             let a = 1; (a->[id], (a + 2)->[id])",
            "(1, 3)",
        ),
        (
            "subscript id<T>(v: &access T) -> T { ref mut { v } }
             let mut a = 1; a->[id] = 5; let mut b = [1]; b->[id][0] = 6; (a, a->[id], b, \"x\"->[id], 2.5->[id], true->[id])",
            "(5, 5, [6], \"x\", 2.5, true)",
        ),
        (
            "subscript id<T>(v: T) -> T { ref { v } }
             fn through<T>(v: T) -> T { v->[id] }
             (through(4), through((1, 2)), through([3]))",
            "(4, (1, 2), [3])",
        ),
        (
            "subscript id(v: &access (int, int)) -> (int, int) { ref mut { v } }
             let mut a = (1, 2); a->[id] = (3, 4); a->[id].0 = 9; let b = (7, 8); (a, b->[id], (5, 6)->[id].1)",
            "((9, 4), (7, 8), 6)",
        ),
        (
            "struct P { raw: int }
             subscript positive(v: &access int) -> int { ref mut { if v < 0 { panic(\"negative\") }; v } }
             let mut p = P { raw: 3 }; p.raw->[positive] += 1; p.raw->[positive]",
            "4",
        ),
        (
            "struct Cell { value: int }
             subscript Cell.whole(self) -> Cell { ref { self } }
             subscript Cell.all(self) -> Cell { ref mut { self } }
             let mut c = Cell { value: 1 }; c.all = Cell { value: 2 }; c.all.value += 1; (c.whole.value, Cell { value: 8 }.whole.value)",
            "(3, 8)",
        ),
        // A scalar base is the storage of the caller, as any base: a later argument that writes
        // it is seen, where an ordinary argument is the value that it has where it is written.
        (
            "subscript at(v: &access int, n: int) -> int { ref mut { v } }
             fn add(a: int, b: int) -> int { a + b }
             let mut k = 1; let a = k->[at]({ k = 5; 0 }); let b = add(k, { k = 9; 0 }); (a, b, k)",
            "(5, 5, 9)",
        ),
        // A member that calls itself is called, not inlined: a scalar base is then passed as a
        // place of the caller, also where it is a constant or another parameter.
        (
            "subscript deep(v: &access int, n: int) -> int { ref mut { if n == 0 { return v }; return v->[deep](n - 1) } }
             fn f(k: int) -> int { let c = 7; let mut m = 1; m->[deep](k) = c->[deep](k) + 7->[deep](k); m->[deep](k) += 1; m + k->[deep](1) }
             f(2)",
            "17",
        ),
    ] {
        let mut session = experimental_session();
        let value = session.run_value(program);
        assert_eq!(
            session.value_to_inspect_text(value.module_id, value.value, value.ty),
            expected,
            "{program}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_accepts_implicit_tail_place() {
    let value = experimental_session().run(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        let mut values = [1, 2];
        values->[first] = 42;
        values[0]
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_accepts_explicit_return_place() {
    let value = experimental_session().run(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                return values[0]
            }
        }

        let mut values = [1, 2];
        values->[first] = 42;
        values[0]
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_addressor_rooted_in_a_scalar_receiver() {
    let value = experimental_session().run(indoc! { r#"
        fn read(x: int) -> int { testing::int_self(x) }
        let y: int = 5;
        read(41) * 10 + testing::int_self(y) + 3
    "# });
    assert_val_eq!(value, int(418));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn native_member_addressor_forwarding_and_pattern_matching() {
    let value = experimental_session().run(indoc! { r#"
        subscript forward<T>(value: &mut T) -> T {
            ref mut { value }
        }
        let mut owner = testing::make_clone_tracked();
        let before = match owner.readonly { 7 => 700, _ => 0 };
        owner.self_member->[forward] = testing::make_clone_tracked();
        owner.payload->[forward] = 13;
        match owner.payload->[forward] {
            13 => before + owner.self_member.payload,
            _ => 0,
        }
    "# });
    assert_val_eq!(value, int(713));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_implicit_tail_value() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript cell() -> int {
                ref {
                    1
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("cell")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
    );
}

/// A field of a field is a place: an addressor returns it, to read and to write, on every
/// backend, and so is a field that resolves to an addressor.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_returns_a_nested_field() {
    let types = indoc! { r#"
        struct Inner { b: int }
        struct Item { inner: Inner }
        struct Box { item: Item }
        subscript Inner.c(self) -> int { ref mut { self.b } }
    "# };
    for field in ["inner.b", "inner.c"] {
        let source = formatdoc! { r#"
            {types}
            subscript Box.text(self) -> int {{
                ref mut {{ self.item.{field} }}
            }}
            fn main() -> int {{
                let mut x = Box {{ item: Item {{ inner: Inner {{ b: 3 }} }} }};
                let before = x.text;
                x.text = 5;
                before * 10 + x.item.inner.b
            }}
            main()
        "# };
        assert_val_eq!(experimental_session().run(&source), int(35), "{field}");
    }
}

/// A field that resolves to an accessor is not a place, however deep it is.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_a_nested_field_that_is_an_accessor() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            struct Item { b: int }
            subscript Item.c(self) -> int { ref { let local = self.b; yield local } }
            struct Box { item: Item }
            subscript Box.text(self) -> int { ref { self.item.c } }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("text")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
    );
}

/// A nested field can be yielded from a local or from the receiver.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yield_of_a_nested_field() {
    for operand in [
        "local.inner.b",
        "{ local.inner.b }",
        "{ let unused = 0; { local.inner.b } }",
    ] {
        let source = formatdoc! { r#"
            struct Inner {{ b: int }}
            struct Item {{ inner: Inner }}
            subscript cell(slot: &mut int) -> int {{
                ref {{
                    let local = Item {{ inner: Inner {{ b: slot }} }};
                    yield {operand}
                }}
                mut {{
                    let mut local = Item {{ inner: Inner {{ b: slot }} }};
                    yield {operand};
                    slot = local.inner.b + 1
                }}
            }}
            fn main() -> int {{
                let mut v = 1;
                let before = v->[cell];
                v->[cell] = 5;
                before * 10 + v
            }}
            main()
        "# };
        // The read leaves `v` at 1; the write then makes it 6.
        assert_val_eq!(experimental_session().run(&source), int(16), "{operand}");
    }
    let source = indoc! { r#"
        struct Item { b: int }
        struct Box { item: Item }
        subscript Box.text(self) -> int { ref { yield self.item.b } }
        subscript Item.c(self) -> int { ref { yield self.b + 1 } }
        subscript cell(slot: &mut int) -> int {
            ref { let local = Item { b: slot }; yield local.c }
        }
        let mut n = 3;
        (Box { item: Item { b: n } }.text, n->[cell])
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([int(3), int(4)])
    );
    // A block passes on the place of its tail, but its own locals end with it.
    for operand in [
        "{ let mut l = Item { b: slot }; l.b }",
        "{ { let mut l = slot; l } }",
    ] {
        assert_invalid_yield(
            &formatdoc! { r#"
                struct Item {{ b: int }}
                subscript cell(slot: &mut int) -> int {{
                    mut {{ yield {operand}; slot = 0 }}
                }}
            "# },
            InvalidYieldKind::RootDeclaredInOperand,
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_rejects_empty_member_body() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript cell() -> () {
                ref {
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("cell")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_empty_subscript_bundle() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_duplicate_ref_subscript_members() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                yield local
            }

            ref {
                let local = value;
                yield local
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_duplicate_mut_subscript_members() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            mut {
                let mut local = value;
                yield local
            }

            mut {
                let mut local = value;
                yield local
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mut_subscript_member_requires_mutable_yielded_place() {
    let mut session = TestSession::new();
    assert!(
        session
            .try_compile(indoc! { r#"
                subscript cell(value: int) -> int {
                    mut {
                        yield value
                    }
                }
            "# })
            .is_err()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiles_mut_subscript_member_yielding_a_mutable_place() {
    let mut session = TestSession::new();
    session.compile(indoc! { r#"
        subscript cell(value: int) -> int {
            mut {
                let mut local = value;
                yield local
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_ref_mut_subscript_member_combined_with_separate_members() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                yield local
            }

            mut {
                let mut local = value;
                yield local
            }

            ref mut {
                let mut local = value;
                yield local
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_yields_an_expression() {
    let source = indoc! { r#"
        subscript three(v: int) -> int { ref { yield 3 } }
        subscript inc(v: int) -> int { ref { yield v + 1 } }
        subscript make(v: int) -> [int] { ref { yield [v, v + 1] } }
        let a = 0->[three]->[inc];
        a->[make][1]
    "# };
    assert_val_eq!(experimental_session().run(source), int(5));

    let error = experimental_session().fail_run(indoc! { r#"
        subscript stop(v: int) -> int { ref { yield panic("before") } }
        0->[stop]
    "# });
    assert_eq!(error, SourceFailureKind::Aborted(Some("before".into())));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_requires_a_place() {
    assert_invalid_yield(
        "subscript cell(value: int) -> int { mut { yield 3 } }",
        InvalidYieldKind::NotAPlace,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_cannot_forward_another_members_yield() {
    assert_invalid_yield(
        indoc! { r#"
            subscript el(v: &mut [int]) -> int {
                mut { let mut n = v[0]; yield n; v[0] = n }
            }
            subscript outer(v: &mut [int]) -> int { mut { yield v->[el] } }
        "# },
        InvalidYieldKind::NestedWritableYield,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_yield_outside_subscript_member() {
    let mut session = TestSession::new();
    assert!(
        session
            .try_compile(indoc! { r#"
                fn bad(value: int) {
                    yield value
                }
            "# })
            .is_err()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_yield_inside_user_closure() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            let f = || { yield 1 };
            ()
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidYield { kind, .. } => {
            assert_eq!(kind, InvalidYieldKind::OutsideSubscriptMember);
        }
        other => panic!("expected invalid yield error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_yield_inside_closure_nested_in_subscript_member() {
    assert_invalid_yield(
        indoc! { r#"
            subscript cell(value: int) -> int {
                ref {
                    let f = || { yield value };
                    value
                }
            }
        "# },
        InvalidYieldKind::OutsideSubscriptMember,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_multiple_reachable_yields() {
    let mut session = TestSession::new();
    assert!(
        session
            .try_compile(indoc! { r#"
                subscript cell(value: int) -> int {
                    ref {
                        if true {
                            yield value
                        } else {
                            yield value
                        }
                    }
                }
            "# })
            .is_err()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_single_yield_nested_in_if() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                if true {
                    yield local
                }
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_single_yield_nested_in_match() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                match true {
                    true => yield local,
                    _ => ()
                }
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_yield_inside_loop() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                loop {
                    yield local
                }
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_named_subscript_rvalue_when_ref_member_is_missing() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            mut {
                let mut local = value;
                yield local
            }
        }

        let value = 1->[cell];
        value
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_named_subscript_assignment_when_mut_member_is_missing() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int) -> int {
            ref {
                let local = value;
                yield local
            }
        }

        let mut value = 1;
        value->[cell] = 2
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn rejects_named_subscript_arity_mismatch() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(value: int, index: int) -> int {
            ref {
                let local = value;
                yield local
            }
        }

        1->[cell]
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_private_repr_projection_reads_and_writes() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.items[0]
            }
        }

        let mut secret = Secret { items: [4] };
        let before = secret.value;
        secret.value = 9;
        before + secret.value
    "# });

    assert_val_eq!(value, int(13));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_projection_can_share_field_name_across_receiver_types() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct A {
            value: int,
        }

        #[private_repr]
        struct B {
            value: int,
        }

        subscript A.x(self) -> int {
            ref mut {
                self.value
            }
        }

        subscript B.x(self) -> int {
            ref mut {
                self.value
            }
        }

        let a = A { value: 2 };
        let b = B { value: 5 };
        a.x + b.x
    "# });

    assert_val_eq!(value, int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_and_projection_can_share_source_name() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript value(slot: &mut int) -> int {
            ref mut {
                slot
            }
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.raw
            }
        }

        let mut slot = 3;
        let secret = Secret { raw: 8 };
        slot->[value] + secret.value
    "# });

    assert_val_eq!(value, int(11));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_projection_can_be_passed_as_mutable_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.items[0]
            }
        }

        let mut secret = Secret { items: [4] };
        bump(secret.value);
        secret.value
    "# });

    assert_val_eq!(value, int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_receiver_reads_and_writes() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Pair<A, B> {
            first: A,
            second: B,
        }

        subscript Pair<A, B>.left(self) -> A {
            ref mut {
                self.first
            }
        }

        let mut pair = Pair { first: 2, second: "ignored" };
        pair.left = 9;
        pair.left
    "# });

    assert_val_eq!(value, int(9));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_receiver_resolves_after_concrete_return_annotation() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Pair<A, B> {
            left: A,
            right: B,
        }

        subscript Pair<A, B>.fake(self) -> int {
            ref {
                let mut local = 99;
                yield local
            }
        }

        fn make() -> Pair<int, string> {
            Pair { left: 1, right: "ignored" }
        }

        let pair = make();
        pair.fake
    "# });

    assert_val_eq!(value, int(99));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_receiver_substitutes_result_type() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Pair<A, B> {
            left: A,
            right: B,
        }

        subscript Pair<A, B>.left_value(self) -> A {
            ref mut {
                self.left
            }
        }

        fn make() -> Pair<int, string> {
            Pair { left: 41, right: "ignored" }
        }

        let mut pair = make();
        pair.left_value + 1
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_projection_assignment_runs_prologue_and_epilogue() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            mut {
                let mut local = self.items[0];
                self.items[1] = self.items[1] + 1;
                yield local;
                self.items[0] = local;
                self.items[1] = self.items[1] + 10
            }
        }

        let mut secret = Secret { items: [2, 0] };
        secret.value = 7;
        secret.items[0] * 100 + secret.items[1]
    "# });

    assert_val_eq!(value, int(711));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_projection_mutable_argument_wraps_call_in_driver() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            mut {
                let mut local = self.items[0];
                self.items[1] = self.items[1] + 1;
                yield local;
                self.items[0] = local;
                self.items[1] = self.items[1] + 10
            }
        }

        let mut secret = Secret { items: [4, 0] };
        bump(secret.value);
        secret.items[0] * 100 + secret.items[1]
    "# });

    assert_val_eq!(value, int(511));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_projection_mutable_argument_with_inferred_callee_mutability_commits() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot) {
            slot = slot + 1
        }

        fn bump_value<T>(value: &mut T) {
            bump(value.value)
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            mut {
                let mut local = self.items[0];
                self.items[1] = self.items[1] + 1;
                yield local;
                self.items[0] = local;
                self.items[1] = self.items[1] + 10
            }
        }

        let mut secret = Secret { items: [4, 0] };
        bump_value(secret);
        secret.items[0] * 100 + secret.items[1]
    "# });

    assert_val_eq!(value, int(511));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn module_function_can_use_later_projection_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read_secret(secret: &mut Secret) -> int {
            secret.value
        }

        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                self.raw
            }
        }

        let mut secret = Secret { raw: 12 };
        read_secret(secret)
    "# });

    assert_val_eq!(value, int(12));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn resolved_projection_subscripts_lower_to_static_apply() {
    fn contains_subscript_apply(arena: &ENodeArena, node: ENodeId) -> bool {
        match &arena[node].kind {
            NodeKind::SubscriptApply(_) => true,
            _ => crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_subscript_apply(arena, child)),
        }
    }

    fn count_static_projection_member_calls(arena: &ENodeArena, node: ENodeId) -> usize {
        let here = match &arena[node].kind {
            NodeKind::StaticApply(app) => app.ty.result_convention.returns_borrow() as usize,
            _ => 0,
        };
        here + crate::harness::hir_child_nodes(arena, node)
            .into_iter()
            .map(|child| count_static_projection_member_calls(arena, child))
            .sum::<usize>()
    }

    let mut session = experimental_session();
    let module = session.compile_and_get_module(indoc! { r#"
        pub struct Pixel {
            coords: [int],
        }

        subscript Pixel.x(self) -> int {
            ref mut {
                self.coords[0]
            }
        }

        subscript Pixel.y(self) -> int {
            ref mut {
                self.coords[1]
            }
        }

        pub fn dist2(p: Pixel) {
            p.x * p.x + p.y * p.y
        }

        #[private_repr]
        pub struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = self.raw;
                yield local
            }
        }

        pub fn read_secret(secret: Secret) {
            secret.value + secret.value
        }
    "# });
    let dist2 = module
        .get_function(ustr("dist2"))
        .expect("dist2 should be compiled");
    let dist2_entry = dist2.get_code_entry().unwrap();
    let read_secret = module
        .get_function(ustr("read_secret"))
        .expect("read_secret should be compiled");
    let read_secret_entry = read_secret.get_code_entry().unwrap();

    assert!(
        !contains_subscript_apply(&module.hir_arena, dist2_entry),
        "resolved projection subscripts should not materialize first-class subscript applications"
    );
    assert_eq!(
        count_static_projection_member_calls(&module.hir_arena, dist2_entry),
        4,
        "each addressor p.x/p.y projection should statically call the selected subscript member"
    );
    assert!(
        !contains_subscript_apply(&module.hir_arena, read_secret_entry),
        "resolved yielded projection subscripts should not materialize first-class subscript applications"
    );
    assert_eq!(
        count_static_projection_member_calls(&module.hir_arena, read_secret_entry),
        2,
        "each yielded secret.value projection should statically call the selected subscript member"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_member_function_names_are_generated() {
    let mut session = experimental_session();
    let module_id = session
        .compile(indoc! { r#"
            pub struct Pixel {
                coords: [int],
            }

            subscript Pixel.x(self) -> int {
                ref mut {
                    self.coords[0]
                }
            }

            #[private_repr]
            pub struct Secret {
                raw: int,
            }

            subscript Secret.value(self) -> int {
                ref {
                    let local = self.raw;
                    yield local
                }
            }

            subscript cell(slot: &mut int) -> int {
                ref mut {
                    slot
                }
            }

            pub fn use_all(pixel: Pixel, secret: Secret, slot: &mut int) -> int {
                pixel.x + secret.value + slot->[cell]
            }
        "# })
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
    let module_name = module.path().to_string();

    // A body of both members of a subscript of a type is a function per member, as each takes
    // `self` its own way.
    for member in ["ref", "mut"] {
        assert!(
            rendered.contains(&format!("Pixel.x::{member}#subscript:")),
            "expected generated addressor projection subscript member name:\n{rendered}"
        );
    }
    assert!(
        rendered.contains("Secret.value::ref#subscript:"),
        "expected generated yielded projection subscript member name:\n{rendered}"
    );
    assert!(
        rendered.contains("cell::ref_mut#subscript:"),
        "expected generated named subscript member name:\n{rendered}"
    );
    assert!(
        !rendered.contains(&format!("{module_name}::{module_name}::")),
        "generated subscript member names should not duplicate module qualification:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generated_structural_projection_subscript_member_functions_are_named() {
    let mut session = experimental_session();
    let module_id = session
        .compile(indoc! { r#"
            fn read_value(container) -> int {
                container.value
            }

            pub fn run() -> int {
                read_value({ value: 41 }) + 1
            }
        "# })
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
        rendered.contains(".value::ref_mut#subscript:"),
        "expected generated structural projection subscript member name:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_self_access_inside_lambda_is_rejected() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                raw: int,
            }

            subscript Secret.value(self) -> int {
                ref {
                    let read = || self.value;
                    read()
                }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("value")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_only_addressor_projection_can_return_direct_field_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                self.raw
            }
        }

        let secret = Secret { raw: 5 };
        secret.value
    "# });

    assert_val_eq!(value, int(5));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn private_repr_missing_projection_field_reports_field_error() {
    assert_invalid_record_field(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                raw: int,
            }

            fn read(secret: Secret) -> int {
                secret.missing
            }
        "# },
        InvalidRecordFieldContext::StructuralField,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_fallback_on_missing_record_field_reports_projection_context() {
    assert_invalid_record_field(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                raw: int,
            }

            fn read(value) -> int {
                value.missing
            }

            read(Secret { raw: 1 })
        "# },
        InvalidRecordFieldContext::ProjectionFallback,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_missing_field_that_a_generic_function_reads_is_reported_at_its_call() {
    // The field is read in `mass_of`: the error names it, at the call that needs it.
    let src = indoc! { r#"
        fn mass_of<T>(x: T) -> int where nothing { x.mass }
        struct Feather { grams: int }
        mass_of(Feather { grams: 12 })
    "# };
    match TestSession::new().fail_compilation(src).into_inner() {
        CompilationErrorImpl::InvalidRecordField {
            field,
            site: FieldAccessSite::RequiredBy(span),
            ..
        } => {
            assert_eq!(field, "mass");
            assert_eq!(span.start_usize(), src.rfind("mass_of").unwrap());
        }
        other => panic!("expected a missing field at the call, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_of_an_integer_literal_is_missing_on_int() {
    // The field's type does not determine the literal's, which defaults to `int` and lacks it.
    for src in [
        "let f = 3; f.mass",
        "fn mass_of(x) { x.mass } mass_of(3)",
        "fn n() { let f = 3; f.mass }",
    ] {
        match TestSession::new().fail_compilation(src).into_inner() {
            CompilationErrorImpl::InvalidRecordField {
                field, record_ty, ..
            }
            | CompilationErrorImpl::InvalidRecordFieldAccess {
                field, record_ty, ..
            } => {
                assert_eq!(field, "mass", "in {src}");
                assert_eq!(record_ty, "int", "in {src}");
            }
            other => panic!("expected a missing field on int in {src}, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_fallback_on_tuple_newtype_reports_projection_context() {
    assert_invalid_record_field(
        indoc! { r#"
            #[private_repr]
            struct Secret(int)

            fn read(value) -> int {
                value.missing
            }

            read(Secret(1))
        "# },
        InvalidRecordFieldContext::ProjectionFallback,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_effect_parameterized_receiver_for_now() {
    // A receiver cannot give effect arguments, so it names such a type without its arguments.
    let error = experimental_session()
        .fail_compilation(indoc! { r#"
            #[private_repr]
            struct EffectBox<! E> {
                run: () -> () ! E,
            }

            subscript EffectBox.value(self) -> int {
                ref {
                    1
                }
            }
        "# })
        .into_inner();
    assert!(
        matches!(
            error,
            CompilationErrorImpl::WrongNumberOfEffectArguments {
                expected: 1,
                got: 0,
                ..
            }
        ),
        "{error:?}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_projection_read_does_not_require_mutable_receiver() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.items[0]
            }
        }

        let secret = Secret { items: [4] };
        secret.value
    "# });

    assert_val_eq!(value, int(4));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_projection_write_requires_mutable_receiver() {
    let mut session = experimental_session();
    session
        .fail_compilation(indoc! { r#"
            #[private_repr]
            struct Secret {
                items: [int],
            }

            subscript Secret.value(self) -> int {
                ref mut {
                    self.items[0]
                }
            }

            let secret = Secret { items: [4] };
            secret.value = 9
        "# })
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

/// A step before a subscript that takes its receiver by value takes the `ref` member, whatever
/// the mode of the argument, when that mode is known late: the effect of that member shows.
/// What it yields is only read, so it has ended when a later argument leaves: nothing is held.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_late_argument_takes_the_member_that_its_steps_take() {
    for (failing, fails) in [("ref", true), ("mut", false)] {
        let (ref_start, mut_end) = if failing == "ref" {
            (
                r#"if x == 9 {{ panic("ref") }}; "#.replace("{{", "{").replace("}}", "}"),
                "",
            )
        } else {
            (String::new(), r#"; panic("mut")"#)
        };
        for binding in ["let", "let mut"] {
            let src = formatdoc! { r#"
                subscript cell(x: &access int) -> int {{
                    ref {{ {ref_start}let n = x; yield n }}
                    mut {{ let mut n = x; yield n; x = n{mut_end} }}
                }}
                subscript local(x: int) -> int {{
                    mut {{ let mut v = x; yield v }}
                }}
                subscript outer(x: int, y: &mut int, z: int) -> int {{
                    ref {{ y += z; x }}
                }}
                pub fn go<R>(make: () -> R, b: bool) -> R {{
                    let mut x = 3;
                    {binding} t = outer;
                    let n = 0->[t](x->[cell]->[local], if b {{ return make() }} else {{ 1 }});
                    make()
                }}
            "# };
            let expected = if fails {
                "fn go<R ! e₀>(make: () -> R ! e₀, b: bool) -> R ! (fallible, e₀)"
            } else {
                "fn go<R ! e₀>(make: () -> R ! e₀, b: bool) -> R ! e₀"
            };
            assert_eq!(
                signature(&mut experimental_session(), &src, "go").trim_end(),
                expected,
                "{binding}, panic in {failing}"
            );
        }
    }
}

/// The steps before a named subscript take the access that it asks of its receiver: a read
/// through a subscript that takes its receiver as `&mut` takes the `mut` member before it, and
/// one that takes its receiver by value or by access keeps the `ref` member.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_named_subscript_asks_its_access_of_the_steps_before_it() {
    let declarations = indoc! { r#"
        struct P { a: int }
        struct O { p: P, q: P }
        subscript O.part(self) -> P { ref { self.p } mut { self.q } }
        subscript part2(o: &mut O) -> P { ref { o.p } mut { o.q } }
        subscript tick(p: &mut P) -> int { ref { p.a += 1; p.a } mut { p.a += 10; p.a } }
        subscript peek(p: P) -> int { ref { p.a } }
        subscript look(p: &access P) -> int { ref { p.a } mut { p.a } }
        fn id(v: int) -> int { v }
        let mut o = O { p: P { a: 3 }, q: P { a: 5 } };
    "# };
    let mut session = experimental_session();
    for (body, expected) in [
        ("let n = o.part->[tick]; (n, o.p.a, o.q.a)", (6, 3, 6)),
        ("let n = id(o.part->[tick]); (n, o.p.a, o.q.a)", (6, 3, 6)),
        (
            "let mut g = id; let n = g(o.part->[tick]); (n, o.p.a, o.q.a)",
            (6, 3, 6),
        ),
        (
            "let t = part2; let n = o->[t]->[tick]; (n, o.p.a, o.q.a)",
            (6, 3, 6),
        ),
        ("let n = o.part->[peek]; (n, o.p.a, o.q.a)", (3, 3, 5)),
        ("let n = o.part->[look]; (n, o.p.a, o.q.a)", (3, 3, 5)),
        // These assignments take `part`'s `mut` member, as `look` takes its receiver by access
        // and `tick` as `&mut`; one by value would keep its `ref` member.
        ("o.part->[look] = 7; (0, o.p.a, o.q.a)", (0, 3, 7)),
        ("o.part->[tick] = 9; (0, o.p.a, o.q.a)", (0, 3, 9)),
    ] {
        let source = format!("{declarations}{body}");
        let (n, p, q) = expected;
        assert_val_eq!(
            session.run(&source),
            tuple!(int(n), int(p), int(q)),
            "{body}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_uses_explicit_private_repr_projection_evidence() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read_value<T>(value: &mut T) -> int {
            value.value
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.items[0]
            }
        }

        let mut secret = Secret { items: [7] };
        read_value(secret)
    "# });

    assert_val_eq!(value, int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_read_uses_ref_member_effects_from_evidence() {
    experimental_session().compile(indoc! { r#"
        fn read_value<T>(value: &mut T) -> int {
            value.value
        }

        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                effects::read();
                let local = self.raw;
                yield local
            }

            mut {
                effects::write();
                let mut local = self.raw;
                yield local;
                self.raw = local
            }
        }

        effects::take_read(|| {
            let mut secret = Secret { raw: 7 };
            read_value(secret);
            ()
        })
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_write_uses_mut_member_effects_from_evidence() {
    experimental_session()
        .fail_compilation(indoc! { r#"
            fn set_value<T>(value: &mut T, new_value: int) {
                value.value = new_value
            }

            #[private_repr]
            struct Secret {
                raw: int,
            }

            subscript Secret.value(self) -> int {
                ref {
                    effects::read();
                    let local = self.raw;
                    yield local
                }

                mut {
                    effects::write();
                    let mut local = self.raw;
                    yield local;
                    self.raw = local
                }
            }

            effects::take_read(|| {
                let mut secret = Secret { raw: 7 };
                set_value(secret, 9);
                ()
            })
        "# })
        .expect_invalid_effect_inclusion(
            effect(PrimitiveEffect::Write),
            effect(PrimitiveEffect::Read),
        );
}

/// A blanket impl of a pure method may only use projection evidence whose effects are pure.
///
/// `before_read` runs in the method body before it reads `x`, and `field_value` is the value
/// `Ratio`'s projection yields.
fn pure_method_over_projection_source(before_read: &str, field_value: &str) -> String {
    format!(
        indoc! { r#"
            trait ReadX<Self> {{
                fn read_x(value: Self) -> int;
            }}

            impl<T> ReadX for T {{
                fn read_x(value: T) -> int {{
                    {};
                    value.x
                }}
            }}

            #[private_repr]
            struct Ratio {{
                divisor: int,
            }}

            subscript Ratio.x(self) -> int {{
                ref {{
                    let local = {};
                    yield local
                }}
            }}

            read_x(Ratio {{ divisor: 0 }})
        "# },
        before_read, field_value
    )
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_of_pure_method_accepts_pure_projection_evidence() {
    for before_read in ["()", "value.x"] {
        let value = run_experimental_subscript_source(&pure_method_over_projection_source(
            before_read,
            "self.divisor",
        ));
        assert_val_eq!(value, int(0));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_of_pure_method_rejects_fallible_projection_evidence() {
    // Read once, the method's effect is the evidence's; read twice, it is a union of variables.
    for before_read in ["()", "value.x"] {
        experimental_session()
            .fail_compilation(&pure_method_over_projection_source(
                before_read,
                "idiv(1, self.divisor)",
            ))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_read_accepts_ref_only_projection_evidence() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read_value<T>(value: &mut T) -> int {
            value.value
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref {
                self.items[0]
            }
        }

        let mut secret = Secret { items: [7] };
        read_value(secret)
    "# });

    assert_val_eq!(value, int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_read_runs_yielded_ref_driver() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read_value<T>(value: &mut T) -> int {
            value.value
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref {
                let mut local = self.items[0] + 1;
                yield local;
            }
        }

        let mut secret = Secret { items: [7, 0] };
        read_value(secret)
    "# });

    assert_val_eq!(value, int(8));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_write_runs_yielded_mut_driver() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn set_value<T>(value: &mut T, new_value: int) {
            value.value = new_value
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            mut {
                let mut local = self.items[0];
                self.items[1] = self.items[1] + 1;
                yield local;
                self.items[0] = local;
                self.items[1] = self.items[1] + 10
            }
        }

        let mut secret = Secret { items: [3, 0] };
        set_value(secret, 8);
        secret.items[0] * 100 + secret.items[1]
    "# });

    assert_val_eq!(value, int(811));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_projection_mutable_arg_runs_yielded_mut_driver() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        fn bump_value<T>(value: &mut T) {
            bump(value.value)
        }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            mut {
                let mut local = self.items[0];
                self.items[1] = self.items[1] + 1;
                yield local;
                self.items[0] = local;
                self.items[1] = self.items[1] + 10
            }
        }

        let mut secret = Secret { items: [4, 0] };
        bump_value(secret);
        secret.items[0] * 100 + secret.items[1]
    "# });

    assert_val_eq!(value, int(511));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_the_name_of_a_stored_field() {
    // A field name of a type means one thing, also where its representation is private and
    // the stored field is seen by its module only, and for a type with arguments.
    for (attribute, generics, field_ty) in [
        ("", "", "int"),
        ("#[private_repr]", "", "int"),
        ("", "<T>", "T"),
        ("#[private_repr]", "<T>", "T"),
    ] {
        assert_invalid_subscript_definition(
            &formatdoc! { r#"
                {attribute}
                struct Point{generics} {{
                    x: {field_ty},
                    y: int,
                }}

                subscript Point{generics}.x(self) -> {field_ty} {{
                    ref mut {{
                        self.x
                    }}
                }}
            "# },
            SubscriptDefinitionSubject::Subscript(ustr("x")),
            InvalidSubscriptDefinitionKind::ProjectionConflictsWithStructuralField,
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_duplicate_receiver_field() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                raw: int,
            }

            subscript Secret.value(self) -> int {
                ref mut {
                    self.raw
                }
            }

            subscript Secret.value(self) -> int {
                ref mut {
                    self.raw
                }
            }
        "# },
        SubscriptDefinitionSubject::Subscript(ustr("value")),
        InvalidSubscriptDefinitionKind::DuplicateProjection,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_receiver_generic_order_mismatch() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Pair<A, B> {
                left: A,
                right: B,
            }

            subscript Pair<B, A>.left(self) -> B {
                ref mut {
                    self.left
                }
            }
        "# },
        SubscriptDefinitionSubject::Subscript(ustr("left")),
        InvalidSubscriptDefinitionKind::ProjectionReceiverGenericParametersMismatch,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_receiver_generic_arity_mismatch() {
    assert_experimental_compile_error(indoc! { r#"
            #[private_repr]
            struct Pair<A, B> {
                left: A,
                right: B,
            }

            subscript Pair<A>.left(self) -> A {
                ref mut {
                    self.left
                }
            }
        "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_receiver_parameter_must_be_untyped() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                value: int,
            }

            subscript Secret.value(self: int) -> int {
                ref mut {
                    self.value
                }
            }
        "# },
        SubscriptDefinitionSubject::Subscript(ustr("value")),
        InvalidSubscriptDefinitionKind::ProjectionReceiverParameterMustBeUntyped,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_requires_receiver_parameter() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                value: int,
            }

            subscript Secret.value() -> int {
                ref mut {
                    1
                }
            }
        "# },
        SubscriptDefinitionSubject::Subscript(ustr("value")),
        InvalidSubscriptDefinitionKind::ProjectionMissingReceiverParameter,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projection_subscript_rejects_extra_parameters() {
    assert_invalid_subscript_definition(
        indoc! { r#"
            #[private_repr]
            struct Secret {
                value: int,
            }

            subscript Secret.value(self, other) -> int {
                ref mut {
                    self.value
                }
            }
        "# },
        SubscriptDefinitionSubject::Subscript(ustr("value")),
        InvalidSubscriptDefinitionKind::ProjectionUnexpectedParameter,
    );
}

fn experimental_session() -> TestSession {
    let mut session = TestSession::new();
    session.allow_experimental();
    session
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_indices_do_not_prove_disjoint_mutable_arguments() {
    // Include a name matching std: only the resolved std member identity carries the law.
    for name in ["slot", "array_index"] {
        let source = format!(
            r#"
                subscript {name}(values: &mut [int], index: int) -> int {{
                    ref mut {{ return values[0] }}
                }}
                fn write(left: &mut int, right: &mut int) {{ left = 1; right = 2 }}
                let mut values = [0, 0];
                write(values->[{name}](0), values->[{name}](1));
                values
            "#
        );
        experimental_session()
            .fail_compilation(&source)
            .expect_mutable_paths_overlap();
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_overlaps_direct_array_index() {
    experimental_session()
        .fail_compilation(
            r#"
            subscript slot(values: &mut [int], index: int) -> int {
                ref mut { return values[0] }
            }
            fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
            let mut values = [0, 0];
            write(values->[slot](1), values[0]);
            values
        "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_boolean_selectors_remain_opaque() {
    experimental_session()
        .fail_compilation(
            r#"
            subscript slot(values: &mut [int], index: bool) -> int {
                ref mut { return values[0] }
            }
            fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
            let mut values = [0];
            write(values->[slot](false), values->[slot](true));
            values
        "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_shared_argument_is_snapshotted_before_mutation() {
    let value = run_experimental_subscript_source(
        r#"
        subscript slot(values: &mut [int], index: int) -> int {
            ref mut { return values[0] }
        }
        fn update(observed: int, target: &mut int) -> int {
            target = 9;
            observed
        }
        let mut values = [3, 4];
        update(values->[slot](0), values->[slot](1))
    "#,
    );
    assert_val_eq!(value, int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_managed_shared_argument_owns_its_snapshot() {
    let value = run_experimental_subscript_source(
        r#"
        subscript slot(values: &mut [string], index: int) -> string {
            ref mut { return values[0] }
        }
        fn update(observed: string, target: &mut string) -> string {
            target = "new";
            observed
        }
        let mut values = ["old"];
        update(values->[slot](0), values->[slot](1))
    "#,
    );
    assert_val_eq!(value, string("old"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_shared_argument_is_snapshotted_before_later_argument_write() {
    let value = run_experimental_subscript_source(
        r#"
        subscript slot(values: &mut [int], index: int) -> int {
            ref mut { return values[0] }
        }
        fn first(observed: int, ignored: int) -> int { observed }
        let mut values = [3];
        first(values->[slot](0), { values->[slot](1) = 9; 0 })
    "#,
    );
    assert_val_eq!(value, int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_addressor_shared_argument_is_snapshotted_before_later_argument_write() {
    // Array address calculation borrows its receiver immutably: the write footprint must come
    // from the assignment through the scoped binding, not from the accessor's arguments.
    let value = run_experimental_subscript_source(
        r#"
        fn first(observed: int, ignored: int) -> int { observed }
        let mut values = [3];
        first(values[0], { values[0] = 9; 0 })
    "#,
    );
    assert_val_eq!(value, int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressors_on_disjoint_structural_receivers_remain_usable() {
    let value = run_experimental_subscript_source(
        r#"
        subscript slot(values: &mut [int], index: int) -> int {
            ref mut { return values[0] }
        }
        fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
        let mut values = ([0], [0]);
        write(values.0->[slot](0), values.1->[slot](1));
        (values.0[0], values.1[0])
    "#,
    );
    assert_val_eq!(value, expected_tuple(vec![int(1), int(2)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_array_indices_preserve_disjoint_mutable_access() {
    let value = run_experimental_subscript_source(
        r#"
        fn swap<A>(left: &mut A, right: &mut A) {
            let old = left;
            left = right;
            right = old
        }
        fn swap_first_two<A>(values: &mut [A]) { swap(values[0], values[1]) }
        let mut values = [1, 2];
        swap_first_two(values);
        values
    "#,
    );
    assert_val_eq!(value, expected_array_infer([int(2), int(1)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn disjoint_named_structural_fields_do_not_snapshot_managed_arguments() {
    let source = r#"
        struct Pair<A> { a: A, b: int }
        fn observe(a: string, b: &mut int) -> int { b = 9; len(a) }
        fn access(value: &mut Pair<string>) -> int { observe(value.a, value.b) }
        fn access_record(value: &mut { a: string, b: int }) -> int { observe(value.a, value.b) }
        fn inferred() -> int {
            let mut value = Pair { a: "hello", b: 0 };
            observe(value.a, value.b)
        }
        let mut value = Pair { a: "hello", b: 0 };
        (access(value) + inferred(), value.b)
    "#;
    let mir = experimental_session().emit_mir(source);
    for name in ["access", "access_record", "inferred"] {
        let header = format!("fn {name}(");
        let body = mir
            .split(&header)
            .nth(1)
            .expect("access body")
            .split("\nfn ")
            .next()
            .unwrap();
        assert!(
            !body.contains("clone "),
            "disjoint fields must be borrowed directly:\n{body}"
        );
    }
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(10), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_nested_fields_do_not_restore_disjointness() {
    experimental_session()
        .fail_compilation(
            r#"
            subscript slot(values: &mut [(int, int)], index: int) -> (int, int) {
                ref mut { return values[0] }
            }
            fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
            let mut values = [(0, 0)];
            write(values->[slot](0).0, values->[slot](1).1);
            values
        "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_first_class_subscript_keeps_receiver_aliasing() {
    experimental_session()
        .fail_compilation(
            r#"
            subscript slot(values: &mut [int], index: int) -> int {
                ref mut { return values[0] }
            }
            fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
            let accessor = slot;
            let mut values = [0, 0];
            write(values->[accessor](0), values->[accessor](1));
            values
        "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_field_names_do_not_prove_disjointness() {
    experimental_session()
        .fail_compilation(
            r#"
            fn write(left: &mut int, right: &mut int) { left = 1; right = 2 }
            fn update(value: &mut Pair) { write(value.left, value.right) }

            #[private_repr]
            struct Pair { item: int }
            subscript Pair.left(self) -> int { ref mut { self.item } }
            subscript Pair.right(self) -> int { ref mut { self.item } }
            let mut value = Pair { item: 0 };
            update(value);
            value.item
        "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn custom_addressor_shared_field_is_snapshotted() {
    let value = run_experimental_subscript_source(
        r#"
        fn update(observed: int, target: &mut int) -> int { target = 9; observed }
        fn observe(value: &mut Pair) -> int { update(value.left, value.right) }

        #[private_repr]
        struct Pair { item: int }
        subscript Pair.left(self) -> int { ref mut { self.item } }
        subscript Pair.right(self) -> int { ref mut { self.item } }
        let mut value = Pair { item: 3 };
        observe(value)
    "#,
    );
    assert_val_eq!(value, int(3));
}

/// An argument taken by value is read where it is written, before a later argument writes it,
/// also when it is a place that an access gives through a field whose receiver is known only
/// once types are solved.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_place_known_once_types_are_solved_is_read_where_it_is_written() {
    for (ty, element, write) in [("int", "", "c += 1"), ("[int]", "[0]", "c[0] = 99")] {
        let value = experimental_session().run(&formatdoc! { r#"
            struct P {{ b: int }}
            subscript take(v: &mut {ty}, c: &mut int) -> {ty} {{ ref {{ v }} mut {{ v }} }}
            subscript pair(v: int, m: {ty}, n: int) -> int {{
                ref {{ let r = m{element} * 10 + n; yield r }}
                mut {{ let mut r = v; yield r }}
            }}
            fn wr(c: &mut {ty}) -> int {{ {write}; 0 }}
            fn run() -> int {{
                let mut a: {ty} = {initial};
                let mut ps = [P {{ b: 5 }}];
                0->[pair](a->[take](ps[0].b), wr(a))
            }}
            run()
        "#, initial = if ty == "int" { "3" } else { "[3]" } });
        assert_val_eq!(value, int(30));
    }
}

/// A member returns a place within its first parameter, also when the access that gives the
/// place has an argument whose access is known to give a place only once types are solved.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_returned_place_is_rooted_where_the_access_that_gives_it_is() {
    let prelude = indoc! { "
        struct P { b: int }
        subscript take(v: &mut int, c: &mut int) -> int { ref { v } mut { v } }
    " };
    assert_invalid_subscript_definition(
        &format!(
            "{prelude}
            subscript bad(ps: &mut [P], x: &mut int) -> int {{ ref mut {{ x->[take](ps[0].b) }} }}"
        ),
        SubscriptDefinitionSubject::SubscriptMember(ustr("bad")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
    let value = experimental_session().run(&format!(
        "{prelude}
        subscript good(x: &mut int, ps: &mut [P]) -> int {{ ref mut {{ x->[take](ps[0].b) }} }}
        let mut ps = [P {{ b: 5 }}];
        let mut x = 1;
        x->[good](ps) = 9;
        ps[0].b * 10 + x"
    ));
    assert_val_eq!(value, int(59));
}

/// A field of a receiver whose type is known only once types are solved is the subscript that
/// the type declares for it, also when its mode is known only then.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_known_once_types_are_solved_takes_the_subscript_that_its_type_declares() {
    let value = experimental_session().run(indoc! { "
        struct P { a: int, b: int }
        subscript P.slot(self) -> int {
            ref { let n = self.a; yield n }
            mut { let mut t = self.b; yield t; self.b = t }
        }
        fn wr(x: &mut int) -> int { x += 1; x }
        fn observe(p: P) { () }
        fn f(p) -> int {
            observe(p);
            let mut g = wr;
            g(p.slot)
        }
        let mut p = P { a: 1, b: 2 };
        let r = f(p);
        r * 10 + p.b
    " });
    assert_val_eq!(value, int(33));
}

/// A field of a type known only once types are solved is a place apart from the other fields
/// of the receiver, as one of a type known where it is written is.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_known_once_types_are_solved_is_apart_from_the_other_fields() {
    for annotation in ["", ": S"] {
        let value = experimental_session().run(&formatdoc! { "
            struct S {{ a: (int, int), b: int }}
            subscript take(v: &access (int, int), c: &mut int) -> int {{ ref mut {{ v.0 }} }}
            let id = |x| x;
            let mut s{annotation} = id(S {{ a: (3, 4), b: 5 }});
            s.a->[take](s.b)
        " });
        assert_val_eq!(value, int(3));
    }
}

/// Each access to a field of a type known only once types are solved takes the instance of the
/// subscript that its own requirement was answered with, also when another access to the same
/// field differs only by effects.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn each_field_known_once_types_are_solved_takes_the_instance_of_its_own_requirement() {
    for sum in ["a.val + b.val", "b.val + a.val"] {
        let error = experimental_session().fail_run(&formatdoc! { "
            struct Box<T>(T)
            subscript Box<T>.val(self) -> int {{
                ref {{ let n = self.0.f(); yield n }}
            }}
            let i = |x| x;
            let j = |x| x;
            let a = i(Box({{ f: || 3 }}));
            let b = j(Box({{ f: || idiv(6, 0) }}));
            {sum}
        " });
        assert_eq!(error, SourceFailureKind::DivisionByZero);
    }
}

/// What leaves the body of an access through a field whose type is known only once types are
/// solved needs its `Value` as when the type is known at once: never through a stored field,
/// and through a subscript only if what runs after its member yielded may fail. So it is when
/// which member the access takes is known only once types are published, as for an argument
/// of a callee whose modes are inferred, or of a subscript value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_known_once_types_are_solved_holds_what_leaves_as_one_known_at_once() {
    // Only the `mut` member of a field may act after its `yield`.
    let subscript = |after_yield: &str| {
        formatdoc! { "
            struct S(int)
            subscript S.a(self) -> int {{
                ref {{
                    let n = self.0;
                    yield n
                }}
                mut {{
                    let mut n = self.0;
                    yield n;
                    {after_yield}
                    self.0 = n
                }}
            }}
        " }
    };
    // The `mut` member fails after yielding if the field is then zero: the initial value of the
    // field for an access that adds one to it, and for one that reads it, which takes the `ref`
    // member and so cannot fail.
    let stored = ("struct S { a: int }".to_string(), ["S { a: 3 }"; 2], false);
    let pure = (subscript(""), ["S(3)"; 2], false);
    let failing = (subscript("let k = idiv(1, n);"), ["S(-1)", "S(0)"], true);
    // The result of a call within the access, and a value that breaks out of it, where the
    // access takes its mutable member; the result of a call through a callee whose mode is
    // inferred, which reads the field; and a value that breaks out of the argument of a
    // subscript value, whose mode is known late too.
    let call = "let w: (&mut int) -> R = |v| {
            v += 1;
            make()
        };
        w(s.a)";
    let exit = "let w: (&mut int, int) -> R = |v, n| {
            v += n;
            make()
        };
        loop {
            break w(s.a, if c {
                break make()
            } else {
                1
            })
        }";
    let late_call = "let mut w = |v| make();
        w(s.a)";
    let late_argument = "let mut t = sel;
        loop {
            let q = 0->[t](s.a, if c {
                break make()
            } else {
                1
            });
            break make()
        }";
    let sel = "subscript sel(k: int, v: &mut int, n: int) -> int {
            ref {
                v += n;
                let r = k + v;
                yield r
            }
        }";
    let bodies = [
        (call, true),
        (exit, true),
        (late_call, false),
        (late_argument, true),
    ];
    for (decl, inits, needs_value) in [stored, pure, failing] {
        for (body, adds) in bodies {
            let init = inits[usize::from(!adds)];
            for annotation in ["", ": S"] {
                let src = formatdoc! { "
                    {decl}
                    {sel}
                    fn go<R>(make: () -> R, c: bool) -> R {{
                        let id = |x| x;
                        let mut s{annotation} = id({init});
                        {body}
                    }}
                " };
                let needs_value = needs_value && adds;
                let published = signature(&mut experimental_session(), &src, "go");
                assert_eq!(
                    published.contains("where R: Value"),
                    needs_value,
                    "{published}\n{src}"
                );
                // The slide that fails drops what it holds.
                let run = format!("{src}\ngo(|| [1, 2], false)");
                if needs_value {
                    let error = experimental_session().fail_run(&run);
                    assert_eq!(error, SourceFailureKind::DivisionByZero, "{src}");
                } else {
                    let value = experimental_session().run(&run);
                    assert_val_eq!(value, int_a![1, 2]);
                }
            }
        }
    }
}

/// A member yields a place within a local that it owns, such as an element of its array.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_member_yields_a_place_within_an_array_that_it_owns() {
    for (ty, place, written) in [("int", "xs[0].n", "9"), ("P", "xs[0]", "P { n: 9 }")] {
        let value = experimental_session().run(&formatdoc! { "
            struct P {{ n: int }}
            subscript cell(out: &mut int) -> {ty} {{
                mut {{
                    let mut xs = [P {{ n: 3 }}];
                    yield {place};
                    out = xs[0].n
                }}
            }}
            let mut out = 0;
            out->[cell] = {written};
            out
        " });
        assert_val_eq!(value, int(9));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_reloads_an_element_of_a_local_array() {
    let source = indoc! { r#"
        subscript cell(seen: &mut int) -> int {
            mut {
                let mut xs = [1, 2];
                let prior = xs[0];
                yield xs[0];
                seen = prior * 10 + xs[0]
            }
        }
        let mut seen = 0;
        seen->[cell] = 5;
        seen
    "# };
    assert_val_eq!(experimental_session().run(source), int(15));
}

fn assert_experimental_compile_error(src: &str) {
    assert!(experimental_session().try_compile(src).is_err());
}

fn assert_invalid_record_field(src: &str, expected_ctx: InvalidRecordFieldContext) {
    match experimental_session().fail_compilation(src).into_inner() {
        CompilationErrorImpl::InvalidRecordField { ctx, .. } if ctx == expected_ctx => {}
        other => panic!("expected invalid record field error, got {other:?}"),
    }
}

/// A field reads like a stored one: the `ref` member of a field projection does nothing after
/// its `yield` but leave its blocks, which may drop a temporary that it yields into. Effects
/// before the `yield` are allowed, and so is a `mut` member that writes back after it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_projection_reads_like_a_stored_field() {
    for (members, expected) in [
        // Returns a place: no slide.
        ("ref { self.c[0] } mut { self.c[0] }", 9),
        // Yields a temporary, with or without a trailing `;` or `()`.
        (
            "ref { let n = self.c[0] + 1; yield n } mut { self.c[0] }",
            10,
        ),
        (
            "ref { let n = self.c[0] + 1; yield n; } mut { self.c[0] }",
            10,
        ),
        (
            "ref { let n = self.c[0] + 1; yield n; () } mut { self.c[0] }",
            10,
        ),
        // Acts before its `yield`, and nested blocks that end with it.
        (
            "ref { let n = idiv(self.c[0], 1); { yield n } } mut { self.c[0] }",
            9,
        ),
        // The `mut` member writes back after its `yield`.
        (
            "ref { let n = self.c[0]; yield n } mut { let mut n = self.c[0]; yield n; self.c[0] = n }",
            9,
        ),
    ] {
        let src = formatdoc! { "
            struct P {{ c: [int] }}
            subscript P.x(self) -> int {{ {members} }}
            fn get(p) {{ p.x }}
            let mut p = P {{ c: [1] }};
            p.x = 9;
            get(p)
        " };
        assert_val_eq!(experimental_session().run(&src), int(expected), "{members}");
    }
}

/// A member that serves reads and acts after its `yield` is refused where it is declared, at
/// what follows the `yield`: that of a field projection, and that of a named subscript.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_member_that_acts_after_its_yield_when_read_is_refused() {
    for (members, after) in [
        (
            "ref { let n = self.a; yield n; panic(\"x\") }",
            "panic(\"x\")",
        ),
        ("ref { let n = self.a; yield n; idiv(n, 1) }", "idiv(n, 1)"),
        (
            "ref { let n = self.a; yield n; let k = n + 1; }",
            "let k = n + 1;",
        ),
        ("ref { let n = self.a; yield n; loop {} }", "loop {}"),
        (
            "ref { let n = self.a; yield n; let k = self.a; }",
            "let k = self.a;",
        ),
        ("ref { let n = self.a; { yield n; 1 }; }", "1"),
        // A shared body also serves reads.
        ("ref mut { yield self.a; self.a = 2 }", "self.a = 2"),
        // What follows the `yield` in its own block runs first.
        (
            "ref { let n = self.a; { yield n; idiv(n, 1) }; idiv(n, 2) }",
            "idiv(n, 1)",
        ),
    ] {
        let src = formatdoc! { "
            struct S {{ a: int }}
            subscript S.x(self) -> int {{ {members} }}
            0
        " };
        match experimental_session().fail_compilation(&src).into_inner() {
            CompilationErrorImpl::InvalidSubscriptDefinition {
                subject,
                kind,
                span,
            } => {
                assert_eq!(
                    subject,
                    SubscriptDefinitionSubject::FieldProjection(ustr("x"))
                );
                assert_eq!(kind, InvalidSubscriptDefinitionKind::ReadActsAfterYield);
                assert_eq!(
                    &src[span.start_usize()..span.end_usize()],
                    after,
                    "{members}"
                );
            }
            other => panic!("expected a refused field projection for {members}, got {other:?}"),
        }
    }
    // So is a named subscript.
    assert_invalid_subscript_definition(
        indoc! { r#"
            struct S { a: int }
            subscript x(s: S) -> int { ref { let n = s.a; yield n; let k = n + 1; } }
            0
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("x")),
        InvalidSubscriptDefinitionKind::ReadActsAfterYield,
    );
}

/// A mutable member lets its caller replace the stored value, so the place that it gives has
/// exactly its result type: storage of a subscript that returns a place cannot be given as one
/// that a caller may replace by a subscript that yields.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_member_gives_a_place_of_exactly_its_result_type() {
    let src = indoc! { "
        struct Box<T>(T)
        struct P { a: int }
        type Reader = subscript(&mut P) -> int ref ! ();
        subscript addr(p: &mut P) -> int { ref { p.a } }
        subscript yields(p: &mut P) -> int { ref { let n = p.a; yield n } }
        fn make() { Box(addr) }
        subscript replace(p: &mut P) -> Reader {
            mut {
                let mut b = make();
                yield b.0;
                let s = b.0;
                let n = p->[s];
            }
        }
        let mut p = P { a: 1 };
        p->[replace] = yields;
        p.a
    " };
    assert!(matches!(
        experimental_session().fail_compilation(src).into_inner(),
        CompilationErrorImpl::TypeMismatch { .. }
    ));
}

fn assert_invalid_subscript_definition(
    src: &str,
    expected_subject: SubscriptDefinitionSubject,
    expected_kind: InvalidSubscriptDefinitionKind,
) {
    match experimental_session().fail_compilation(src).into_inner() {
        CompilationErrorImpl::InvalidSubscriptDefinition { subject, kind, .. } => {
            assert_eq!(subject, expected_subject);
            assert_eq!(kind, expected_kind);
        }
        other => panic!("expected invalid subscript definition error, got {other:?}"),
    }
}

fn assert_invalid_yield(src: &str, expected_kind: InvalidYieldKind) {
    match experimental_session().fail_compilation(src).into_inner() {
        CompilationErrorImpl::InvalidYield { kind, .. } => {
            assert_eq!(kind, expected_kind);
        }
        other => panic!("expected invalid yield error, got {other:?}"),
    }
}

fn run_experimental_subscript_source(src: &str) -> ferlium::hir::value::Value {
    let mut session = experimental_session();
    session.run(src)
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn scoped_subscript_scalar_arguments_reach_the_accessor() {
    // Scalar arguments reach a scoped accessor as values: a parameter, a computed value, a literal,
    // and a generic argument that specialization makes an `int`.
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript at(slot: &mut [int], k: int) -> int {
            mut { let mut local = slot[k] + k; yield local; slot[k] = local - k }
        }
        subscript tagged<A, B>(slot: &mut [A], k: B) -> A {
            mut { let i = if k == k { 1 } else { 0 }; let mut local = slot[i]; yield local; slot[i] = local }
        }
        fn bump(a: &mut [int], k: int) { a->[at](k) += 10; a->[at](k + 1) += 100; a->[at](0) += 1000 }
        fn swap_second<A, B>(a: &mut [A], k: B, v: A) { a->[tagged](k) = v }
        let mut a = [1, 2, 3];
        bump(a, 1);
        swap_second(a, 7, 5);
        a[0] * 10000 + a[1] * 100 + a[2]
    "# });

    assert_val_eq!(value, int(10010000 + 500 + 103));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn infers_addressor_subscript_argument_and_return_types() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot) {
            ref mut {
                slot
            }
        }

        let mut slot = 41;
        slot->[cell] += 1;
        slot
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn infers_projection_subscript_return_type() {
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) {
            ref mut {
                self.raw
            }
        }

        let mut secret = Secret { raw: 41 };
        secret.value += 1;
        secret.value
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn infers_yielded_subscript_argument_and_return_types() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(value, log) {
            ref {
                let local = value + 0;
                yield local
            }
            mut {
                log = log + 1;
                let mut local = value + 0;
                yield local;
                log = log + 10
            }
        }

        let mut log = 0;
        let result = 40->[cell](log);
        (result, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(40), int(0)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_signature_accepts_placeholder_annotations() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut _) -> _ {
            ref mut {
                slot
            }
        }

        let mut slot = 41;
        slot->[cell] += 1;
        slot
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_signature_can_mix_inferred_concrete_and_placeholder_annotations() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot, offsets: [_], scale: int) {
            ref {
                let local = slot + offsets[0] * scale;
                yield local
            }
            mut {
                let mut local = slot + offsets[0] * scale;
                yield local;
                slot = local
            }
        }

        let mut slot = 10;
        let read = slot->[cell]([2], 3);
        slot->[cell]([2], 3) = 20;
        (read, slot)
    "# });

    assert_val_eq!(value, expected_tuple([int(16), int(20)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mut_only_subscript_can_infer_shared_signature() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot) {
            mut {
                slot
            }
        }

        let mut slot = 0;
        slot->[cell] = 42;
        slot
    "# });

    assert_val_eq!(value, int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn separate_members_share_inferred_generic_subscript_signature() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell<T>(slot: &mut T)
        where nothing {
            ref {
                slot
            }
            mut {
                slot
            }
        }

        let mut number = 5;
        let mut text = "old";
        let before = number->[cell];
        text->[cell] = "new";
        (before, text)
    "# });

    assert_val_eq!(value, expected_tuple([int(5), string("new")]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn omitted_generic_subscript_return_is_independent_of_first_type_param() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript wrap<T>(slot: T)
        where nothing {
            ref {
                let local = [slot];
                yield local
            }
        }

        5->[wrap]
    "# });

    assert_val_eq!(value, expected_array_infer([int(5)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn placeholder_generic_subscript_return_is_independent_of_first_type_param() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript wrap<T>(slot: T) -> _
        where nothing {
            ref {
                let local = [slot];
                yield local
            }
        }

        5->[wrap]
    "# });

    assert_val_eq!(value, expected_array_infer([int(5)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_generic_subscript_return_annotation_is_enforced() {
    // `-> T` names the first generic parameter and must be enforced, not mistaken
    // for an inferred placeholder: the body yields `[T]`, which conflicts with the
    // annotated element return type `T`.
    assert_experimental_compile_error(indoc! { r#"
        subscript wrap<T>(slot: T) -> T
        where nothing {
            ref {
                let local = [slot];
                yield local
            }
        }

        5->[wrap]
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_and_mut_subscript_members_must_infer_same_return_type() {
    assert_experimental_compile_error(indoc! { r#"
        subscript bad(int_slot, bool_slot) {
            ref {
                int_slot
            }
            mut {
                bool_slot
            }
        }

        let mut int_slot = 1;
        let mut bool_slot = true;
        int_slot->[bad](bool_slot)
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn module_function_can_use_later_named_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read(slot: &mut int) -> int {
            slot->[cell]
        }

        subscript cell(slot: &mut int) -> int {
            ref {
                let local = slot;
                yield local
            }
        }

        let mut slot = 8;
        read(slot)
    "# });

    assert_val_eq!(value, int(8));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_addressor_subscript_value_reads_and_writes() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        let first_slot = first;
        let mut values = [8];
        let before = values->[first_slot];
        values->[first_slot] = 13;
        before + values[0]
    "# });

    assert_val_eq!(value, int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_yielded_subscript_value_runs_epilogue() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10
            }
        }

        let cell_slot = cell;
        let mut slot = 5;
        let mut log = 0;
        slot->[cell_slot](log) += 7;
        slot + log
    "# });

    assert_val_eq!(value, int(22));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_addressor_subscript_parameter_is_inferred_and_adapted_to_yielded_interface() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        fn read(slot: subscript(&mut _) -> _ ref) -> int {
            let mut values = [9];
            values->[slot]
        }

        let first_slot = first;
        read(first_slot)
    "# });

    assert_val_eq!(value, int(9));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_yielded_subscript_parameter_is_inferred_and_runs_epilogue() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        fn bump(accessor) -> int {
            let mut slot = 5;
            slot->[accessor] += 7;
            slot
        }

        let accessor = cell;
        bump(accessor)
    "# });

    assert_val_eq!(value, int(12));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_yielded_subscript_parameter_takes_a_scalar_argument() {
    // A first-class subscript takes every argument through a pointer, so the scalar index, a value
    // at the call site, is passed through a cell.
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript at(slot: &mut [int], k: int) -> int {
            mut {
                let mut local = slot[k] + k;
                yield local;
                slot[k] = local
            }
        }

        #[inline(never)]
        fn bump(accessor: subscript(&mut _, _) -> _ mut, k: int) -> int {
            let mut values = [5, 6];
            values->[accessor](k) += 7;
            values->[accessor](k * 0) += 100;
            values[0] * 1000 + values[1]
        }

        let accessor = at;
        bump(accessor, 1)
    "# });

    assert_val_eq!(value, int(105014));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_addressor_subscript_parameter_assignment_is_inferred() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        fn set_first(slot) -> int {
            let mut values = [5];
            values->[slot] = 8;
            values[0]
        }

        let first_slot = first;
        set_first(first_slot)
    "# });

    assert_val_eq!(value, int(8));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_parameters_can_be_chosen_before_mutation() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        subscript second(values: &mut [int]) -> int {
            ref mut {
                values[1]
            }
        }

        fn bump_chosen(
            values: &mut [int],
            left,
            right,
            use_left,
        ) {
            if use_left {
                values->[left] += 1
            } else {
                values->[right] += 1
            }
        }

        let mut values = [5, 12];
        bump_chosen(values, first, second, false);
        values
    "# });

    assert_val_eq!(value, expected_array_infer([int(5), int(13)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_yielded_subscript_parameter_assignment_is_inferred() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10
            }
        }

        fn set_cell(accessor: subscript(&mut int, &mut int) -> int mut, log: &mut int) -> int {
            let mut slot = 5;
            slot->[accessor](log) = 8;
            slot + log
        }

        let accessor = cell;
        let mut log = 0;
        set_cell(accessor, log)
    "# });

    assert_val_eq!(value, int(18));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_yielded_subscript_parameter_extra_mut_arg_is_inferred() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10
            }
        }

        fn bump(accessor: subscript(&mut int, &mut int) -> int mut, log: &mut int) -> int {
            let mut slot = 5;
            slot->[accessor](log) += 7;
            slot + log
        }

        let accessor = cell;
        let mut log = 0;
        bump(accessor, log)
    "# });

    assert_val_eq!(value, int(22));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_non_receiver_closure_arg_uses_expected_type() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, callback: (int) -> int) -> int {
            ref {
                let local = callback(slot);
                yield local
            }
        }

        let mut slot = 5;
        slot->[cell](|x| x + 1)
    "# });

    assert_val_eq!(value, int(6));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_value_is_not_a_function() {
    assert_experimental_compile_error(indoc! { r#"
        subscript cell(slot: &mut int) -> int {
            ref mut {
                slot
            }
        }

        let cell_slot = cell;
        let mut slot = 5;
        cell_slot(slot)
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_parameter_requires_selected_member() {
    assert_experimental_compile_error(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref {
                values[0]
            }
        }

        fn take(slot: &mut int) {}

        fn use_slot(slot) {
            let mut values = [5];
            take(values->[slot])
        }

        let first_slot = first;
        use_slot(first_slot)
    "# });
}

/// The uses of a subscript parameter without a type add up to one type, whatever their order:
/// a read and a write ask for its two members, which may take the receiver differently, also
/// when the result type is known only once types are published.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_uses_of_a_subscript_parameter_without_a_type_add_up_whatever_their_order() {
    let first = "subscript first(a: &access [int]) -> int {
            ref mut {
                return a[0]
            }
        }";
    let bodies = [
        ("x->[t] = 1;\nx->[t]", 1),
        ("let y = x->[t];\nx->[t] = 1;\ny", 3),
    ];
    for (body, expected) in bodies {
        let [inferred, annotated] =
            ["t", "t: subscript(&access [int]) -> int ref mut"].map(|parameter| {
                formatdoc! { "
                    {first}
                    fn f({parameter}, x: &mut [int]) -> int {{
                        {body}
                    }}
                " }
            });
        assert_eq!(
            signature(&mut experimental_session(), &inferred, "f"),
            signature(&mut experimental_session(), &annotated, "f"),
        );
        let value = experimental_session().run(&format!("{inferred}let mut a = [3];\nf(first, a)"));
        assert_val_eq!(value, int(expected));
    }

    let local = "subscript local(v: int) -> int {
            ref {
                let x = v;
                yield x
            }
            mut {
                let mut l = v;
                yield l
            }
        }
        fn both(t: subscript(int) -> int ref mut) {
            ()
        }";
    let [both_first, both_last] = ["both(t);\nx->[t] = 2", "x->[t] = 2;\nboth(t)"].map(|body| {
        formatdoc! { "
            {local}
            fn set(t) -> int {{
                let x = 3;
                {body};
                x
            }}
        " }
    });
    assert_eq!(
        signature(&mut experimental_session(), &both_first, "set"),
        signature(&mut experimental_session(), &both_last, "set"),
    );
    for src in [both_first, both_last] {
        let value = experimental_session().run(&format!("{src}set(local)"));
        assert_val_eq!(value, int(3));
    }
}

/// In an annotation, the effect that `ref mut` leaves unwritten is one effect of both members, and
/// each subscript type has its own.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_unwritten_effect_of_ref_mut_is_one_effect() {
    for (src, expected) in [
        (
            "fn f(s: subscript(int) -> int ref mut) { s }",
            "fn f<! e₀>(s: subscript(int) -> int ref mut ! e₀) -> (subscript(int) -> int ref mut ! e₀)",
        ),
        (
            "fn f(s: (subscript(int) -> int ref mut, subscript(int) -> int ref mut)) { s }",
            "fn f<! e₀, e₁>(s: (subscript(int) -> int ref mut ! e₀, subscript(int) -> int ref mut ! e₁)) -> (subscript(int) -> int ref mut ! e₀, subscript(int) -> int ref mut ! e₁)",
        ),
    ] {
        assert_eq!(signature(&mut experimental_session(), src, "f"), expected);
    }
}

/// A value that is one of two subscripts with different members has the members that both have,
/// also when the types of their arguments and results are known only once types are published.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_choice_between_subscripts_has_the_members_of_both() {
    let src = indoc! { "
        subscript a1<T>(a: &access [T]) -> T {
            ref mut {
                return a[0]
            }
        }
        subscript a2<T>(a: &mut [T]) -> T {
            mut {
                return a[0]
            }
        }
        fn pick(c: bool) {
            if c {
                a1
            } else {
                a2
            }
        }
    " };
    assert_eq!(
        signature(&mut experimental_session(), src, "pick"),
        "fn pick<A>(c: bool) -> (subscript(&mut [A]) -> A mut place ! fallible) where A: Value"
    );
    let value = experimental_session().run(&format!(
        "{src}let s = pick(false);\nlet mut x = [3];\nx->[s] = 4;\nx"
    ));
    assert_val_eq!(value, int_a![4]);
}

/// The orders of three items.
const ORDERS_OF_THREE: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

/// The signature of `name` for each order of `items`, put in `template` in place of `{0}`, `{1}`
/// and `{2}`.
fn signatures_in_each_order(template: &str, items: [&str; 3], name: &str) -> Vec<String> {
    ORDERS_OF_THREE
        .iter()
        .map(|order| {
            let src = order
                .iter()
                .enumerate()
                .fold(template.to_string(), |src, (slot, &item)| {
                    src.replace(&format!("{{{slot}}}"), items[item])
                });
            signature(&mut experimental_session(), &src, name)
        })
        .collect()
}

/// The uses of a subscript parameter without a type give it the same type in any order. A read
/// that passes the receiver by value and one that passes it mutably need a `ref` member that
/// takes it by value, which a write does not decide. A write that fixes the result type to a
/// subscript with both members satisfies a read that needs a `ref` member only, for every type
/// of their argument.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_uses_of_a_subscript_parameter_without_a_type_give_one_type_in_any_order() {
    let modes = indoc! { "
        fn read<T>(t: subscript(T) -> int ref ! ()) {
            ()
        }
        fn read_mut<T>(t: subscript(&mut T) -> int ref ! ()) {
            ()
        }
        fn write<T>(t: subscript(&mut T) -> int mut ! ()) {
            ()
        }
        fn f(t) {
            {0}
            {1}
            {2}
        }
    " };
    let results = indoc! { "
        type Read<T> = subscript(T) -> int ref ! ();
        type Both<T> = subscript(T) -> int ref ! () mut ! ();
        fn a<T>(t: subscript(T) -> Read<T> ref ! ()) {
            ()
        }
        fn b<T>(t: subscript(T) -> Both<T> mut ! ()) {
            ()
        }
        fn c<T>(t: subscript(T) -> Both<T> ref ! ()) {
            ()
        }
        fn f(t) {
            {0}
            {1}
            {2}
        }
    " };
    for (template, items, expected) in [
        (
            modes,
            ["read(t);", "read_mut(t);", "write(t);"],
            "fn f<A>(t: subscript(&access A) -> int ref mut) -> ()",
        ),
        (
            results,
            ["a(t);", "b(t);", "c(t);"],
            "fn f<A>(t: subscript(A) -> (subscript(A) -> int ref mut) ref mut) -> ()",
        ),
    ] {
        for published in signatures_in_each_order(template, items, "f") {
            assert_eq!(published, expected);
        }
    }
}

/// A join or meet of subscripts decides what holds or fails whatever their unknowns are, so its
/// uses give an inferred subscript the type that annotating it gives, in either order: a result
/// with both members is not one with a `ref` member only, a member that takes an argument mutably
/// cannot take it with a type that lacks the member that the other use needs, and a recursive
/// result is compared once.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_join_or_meet_of_subscripts_decides_what_holds_for_every_unknown() {
    let aliases = indoc! { "
        type Read<T> = subscript(T) -> int ref ! ();
        type Both<T> = subscript(T) -> int ref ! () mut ! ();
        type RA<T> = End(T) | More(subscript(int) -> RA<T> ref mut ! ());
        type RB<T> = End(T) | More(subscript(int) -> RB<T> ref ! ());
        fn by_mut<T>(t: subscript(&mut Both<T>) -> int ref ! ()) {
            ()
        }
        fn by_value<T>(t: subscript(Read<T>) -> int mut ! ()) {
            ()
        }
        fn writes<T>(t: subscript(int) -> RA<T> mut ! ()) {
            ()
        }
        fn reads<T>(t: subscript(int) -> RB<T> ref ! ()) {
            ()
        }
    " };
    let pick = |result: &str, first: &str, second: &str| {
        formatdoc! { "
            fn f<A>(
                c: bool,
                a: subscript(int) -> Both<A> ref ! (),
                b: subscript(int) -> Read<A> ref ! (),
            ){result} {{
                if c {{
                    {first}
                }} else {{
                    {second}
                }}
            }}
        " }
    };
    let uses = |parameter: &str, first: &str, second: &str| {
        formatdoc! { "
            fn f{parameter} {{
                {first};
                {second}
            }}
        " }
    };
    let cases = [
        (
            [pick("", "a", "b"), pick("", "b", "a")],
            pick(" -> (subscript(int) -> Read<A> ref ! ())", "a", "b"),
        ),
        (
            [
                uses("(t)", "by_mut(t)", "by_value(t)"),
                uses("(t)", "by_value(t)", "by_mut(t)"),
            ],
            uses(
                "<A>(t: subscript(Read<A>) -> int ref mut ! ())",
                "by_mut(t)",
                "by_value(t)",
            ),
        ),
        (
            [
                uses("(t)", "writes(t)", "reads(t)"),
                uses("(t)", "reads(t)", "writes(t)"),
            ],
            uses(
                "<A>(t: subscript(int) -> RA<A> ref mut ! ())",
                "writes(t)",
                "reads(t)",
            ),
        ),
    ];
    for (inferred, annotated) in cases {
        let expected = signature(
            &mut experimental_session(),
            &format!("{aliases}{annotated}"),
            "f",
        );
        for src in inferred {
            let published = signature(&mut experimental_session(), &format!("{aliases}{src}"), "f");
            assert_eq!(published, expected, "{src}");
        }
    }
}

/// A choice between two writable subscripts whose results differ by an effect that stays generic
/// keeps the `ref` member, which holds for every effect, in either order, whether the effect is
/// written or not.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_choice_between_writable_subscripts_keeps_what_holds_for_every_effect() {
    for (generics, effect, published) in [("<! E>", " ! E", "E"), ("", "", "e₀")] {
        for [first, second] in [["a", "b"], ["b", "a"]] {
            let src = formatdoc! { "
                fn pick{generics}(
                    c: bool,
                    a: subscript(int) -> (() -> int{effect}) ref ! () mut ! (),
                    b: subscript(int) -> (() -> int ! ()) ref ! () mut ! (),
                ) {{
                    if c {{
                        {first}
                    }} else {{
                        {second}
                    }}
                }}
            " };
            let signature = signature(&mut experimental_session(), &src, "pick");
            assert!(
                signature.ends_with(&format!(
                    ") -> subscript(int) -> (() -> int ! {published}) ref"
                )),
                "{signature}"
            );
        }
    }
}

/// A choice between a writable subscript with a generic result and one that never returns keeps
/// the result generic: reading either is valid for every type, writing both needs the same type.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_choice_with_a_subscript_that_never_returns_keeps_the_result_generic() {
    for (generics, result, published) in [("<T>", "T", "T"), ("", "_", "A")] {
        for [first, second] in [["s", "bot"], ["bot", "s"]] {
            let src = formatdoc! { "
                subscript bot(n: int) {{
                    ref mut {{
                        loop {{}}
                    }}
                }}

                fn pick{generics}(c: bool, s: subscript(int) -> {result} ref ! () mut ! ()) {{
                    if c {{
                        {first}
                    }} else {{
                        {second}
                    }}
                }}
            " };
            let signature = signature(&mut experimental_session(), &src, "pick");
            assert!(
                signature.ends_with(&format!(") -> subscript(int) -> {published} ref")),
                "{signature}"
            );
        }
    }
}

/// Two uses that both write a parameter through a subscript require one result type, whatever
/// their order: the parameter gets the type that it would be given written out.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_uses_of_a_subscript_parameter_require_one_result_type_in_any_order() {
    let uses = indoc! { "
        fn u1<T, ! E>(t: subscript([T]) -> (() -> int ! E) mut ! ()) {
            ()
        }
        fn u2<T>(t: subscript([int]) -> T mut ! ()) {
            ()
        }
    " };
    let expected = "fn f<! e₀>(t: subscript([int]) -> (() -> int ! e₀) mut) -> ()";
    let annotated = formatdoc! { "
        {uses}fn f<! E>(t: subscript([int]) -> (() -> int ! E) mut ! ()) {{
            u1(t);
            u2(t)
        }}
    " };
    let written = signature(&mut experimental_session(), &annotated, "f");
    assert_eq!(written, expected.replace("e₀", "E"));
    for [first, second] in [["u1", "u2"], ["u2", "u1"]] {
        let src = formatdoc! { "
            {uses}fn f(t) {{
                {first}(t);
                {second}(t)
            }}
        " };
        assert_eq!(
            signature(&mut experimental_session(), &src, "f"),
            expected,
            "{src}"
        );
    }
}

/// A choice between a subscript whose callback has a declared effect and one whose result is not
/// written keeps the effect of the latter its own, whatever their order, so that callers may pass
/// callbacks with independent effects; a writable result that the function declares requires the
/// same effect and keeps the writable member.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_choice_with_an_unwritten_callback_keeps_its_effect_independent_in_any_order() {
    let parameters = "c: bool, \
        a: subscript(int) -> (() -> int ! E) ref ! () mut ! (), \
        b: subscript(int) -> _ ref ! () mut ! ()";
    let caller = indoc! { "
        fn id<X>(x: X) -> X {
            x
        }
        fn caller<! E, F>(
            c: bool,
            x: subscript(int) -> (() -> int ! E) ref ! () mut ! (),
            y: subscript(int) -> (() -> int ! F) ref ! () mut ! (),
        ) {
            let _r = pick(c, x, y);
            ()
        }
    " };
    for [first, second] in [["a", "b"], ["b", "a"], ["a", "id(b)"], ["id(b)", "a"]] {
        let src = formatdoc! { "
            fn pick<! E>({parameters}) {{
                if c {{
                    {first}
                }} else {{
                    {second}
                }}
            }}
            {caller}
        " };
        let mut session = experimental_session();
        assert_eq!(
            signature(&mut session, &src, "pick"),
            "fn pick<! E, e₁>(c: bool, a: subscript(int) -> (() -> int ! E) ref mut, \
             b: subscript(int) -> (() -> int ! e₁) ref mut) -> subscript(int) -> (() -> int ! (E, e₁)) ref",
            "{src}"
        );
        let src = formatdoc! { "
            fn pick<! E>({parameters}) -> (subscript(int) -> (() -> int ! E) ref ! () mut ! ()) {{
                if c {{
                    {first}
                }} else {{
                    {second}
                }}
            }}
            fn id<X>(x: X) -> X {{
                x
            }}
        " };
        assert_eq!(
            signature(&mut experimental_session(), &src, "pick"),
            "fn pick<! E>(c: bool, a: subscript(int) -> (() -> int ! E) ref mut, \
             b: subscript(int) -> (() -> int ! E) ref mut) -> subscript(int) -> (() -> int ! E) ref mut",
            "{src}"
        );
    }
}

/// What two choices require of each other stops mattering once a third choice removes the part
/// that needed it: here, a callback argument whose writable storage would need `T = int` becomes
/// `never`, so the function stays generic whatever the order of the arms.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_requirement_of_a_part_that_another_choice_removes_does_not_survive() {
    for arms in ORDERS_OF_THREE {
        let arms = arms.map(|arm| ["0 => a", "1 => b", "2 => d"][arm]);
        let src = formatdoc! { "
            type W<T> = subscript(int) -> T mut ! ();
            fn pick<T>(i: int, a: (W<T>) -> int ! (), b: (W<int>) -> int ! (), d: (bool) -> int ! ()) {{
                match i {{
                    {},
                    {},
                    {},
                    _ => loop {{}},
                }}
            }}
        ", arms[0], arms[1], arms[2] };
        assert_eq!(
            signature(&mut experimental_session(), &src, "pick"),
            "fn pick<T>(i: int, a: (subscript(int) -> T mut) -> int, \
             b: (subscript(int) -> int mut) -> int, d: (bool) -> int) -> (never) -> int",
            "{src}"
        );
    }
}

/// Choosing between callbacks whose writable storage types may differ gives a callback that takes
/// `never`, whether the choice is flat, nested, or made in a local first: an enclosing choice can
/// still discard the storage type, so its equality is not required.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_nested_choice_does_not_require_what_the_enclosing_choice_can_discard() {
    let bodies = [
        "if i == 0 {\n\t\td\n\t} else if i == 1 {\n\t\ta\n\t} else {\n\t\tb\n\t}",
        "let r = if i == 1 {\n\t\ta\n\t} else {\n\t\tb\n\t};\n\tif i == 0 {\n\t\td\n\t} else {\n\t\tr\n\t}",
        "if i == 1 {\n\t\ta\n\t} else {\n\t\tb\n\t}",
    ];
    for body in bodies {
        let src = formatdoc! { "
            type W<T> = subscript(int) -> T mut ! ();
            fn pick<T>(i: int, a: (W<T>) -> int ! (), b: (W<int>) -> int ! (), d: (bool) -> int ! ()) {{
            \t{body}
            }}
        " };
        assert_eq!(
            signature(&mut experimental_session(), &src, "pick"),
            "fn pick<T>(i: int, a: (subscript(int) -> T mut) -> int, \
             b: (subscript(int) -> int mut) -> int, d: (bool) -> int) -> (never) -> int",
            "{src}"
        );
    }
}

/// Using a parameter twice where its writable result requires one callback type also keeps the
/// argument that takes this type mutably, for a subscript as for a function.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_required_equality_keeps_a_mutable_argument_of_the_same_type() {
    let cases = [
        (
            "type Q<T> = subscript(&mut T) -> T mut ! ();",
            "fn f<! e₀>(t: subscript(&mut () -> int ! e₀) -> (() -> int ! e₀) mut) -> ()",
        ),
        (
            "type Q<T> = ((&mut T) -> () ! (), subscript(int) -> T mut ! ());",
            "fn f<! e₀>(t: ((&mut () -> int ! e₀) -> (), subscript(int) -> (() -> int ! e₀) mut)) -> ()",
        ),
        // Within a named type, callbacks are equal whether or not the result requires it.
        (
            "type Q<T> = subscript(&mut [T]) -> [T] mut ! ();",
            "fn f<! e₀>(t: subscript(&mut [() -> int ! e₀]) -> [() -> int ! e₀] mut) -> ()",
        ),
        (
            "struct Box<T> { v: T }\ntype Q<T> = subscript(&mut Box<T>) -> Box<T> mut ! ();",
            "fn f<! e₀>(t: subscript(&mut Box<() -> int ! e₀>) -> Box<() -> int ! e₀> mut) -> ()",
        ),
        (
            "type Q<T> = subscript(&mut [T]) -> int mut ! ();",
            "fn f<! e₀>(t: subscript(&mut [() -> int ! e₀]) -> int mut) -> ()",
        ),
    ];
    for (ty, expected) in cases {
        let src = formatdoc! { "
            {ty}
            fn u<! E>(t: Q<(() -> int ! E)>) {{ () }}
            fn f(t) {{ u(t); u(t) }}
            fn caller<! E>(t: Q<(() -> int ! E)>) {{ f(t) }}
        " };
        assert_eq!(
            signature(&mut experimental_session(), &src, "f"),
            expected,
            "{src}"
        );
    }
}

/// A subscript over an array of callbacks that is used twice without an annotation reads and
/// writes the array as an annotated one does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_over_an_array_of_callbacks_used_twice_writes_the_array() {
    let source = indoc! { "
        subscript whole<T>(a: &mut [T]) -> [T] {
            ref {
                a
            }
            mut {
                a
            }
        }
        type Q<T> = subscript(&mut [T]) -> [T] ref ! () mut ! ();
        fn u<! E>(t: Q<(() -> int ! E)>, a: &mut [() -> int ! E], f: () -> int ! E) -> int {
            a->[t] = [f];
            (a->[t][0])()
        }
        fn f(t, a, g) {
            u(t, a, g) + u(t, a, g)
        }
        let mut a = [|| 1, || 2];
        let r = f(whole, a, || 7);
        r + (a[0])()
    " };
    assert_val_eq!(run_experimental_subscript_source(source), int(21));
}

/// A choice whose one part requires equal callback types keeps, in another part, the writable
/// member that this equality allows, whatever the order.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_required_equality_lets_the_same_choice_keep_a_writable_member() {
    for [first, second] in [["a", "b"], ["b", "a"]] {
        let src = formatdoc! { "
            type P<T> = ((&mut T) -> int ! (), subscript(int) -> T ref ! () mut ! ());
            fn pick<! E>(c: bool, a: P<(() -> int ! E)>, b: P<(() -> int)>) {{
                if c {{
                    {first}
                }} else {{
                    {second}
                }}
            }}
        " };
        let pair = "((&mut () -> int ! E) -> int, subscript(int) -> (() -> int ! E) ref mut)";
        assert_eq!(
            signature(&mut experimental_session(), &src, "pick"),
            format!("fn pick<! E>(c: bool, a: {pair}, b: {pair}) -> {pair}"),
            "{src}"
        );
    }
}

/// A value that is one of three subscripts has, whatever their order, the member that all have,
/// which takes the receiver mutably if one of them does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_choice_between_three_subscripts_has_one_type_in_any_order() {
    let template = indoc! { "
        subscript rd<T>(a: [T]) -> T {
            ref {
                return a[0]
            }
        }
        subscript rm<T>(a: &mut [T]) -> T {
            ref {
                return a[0]
            }
        }
        subscript bo<T>(a: &access [T]) -> T {
            ref mut {
                return a[0]
            }
        }
        fn pick(c: int) {
            if c == 0 {
                {0}
            } else if c == 1 {
                {1}
            } else {
                {2}
            }
        }
    " };
    for published in signatures_in_each_order(template, ["rd", "rm", "bo"], "pick") {
        assert_eq!(
            published,
            "fn pick<A>(c: int) -> (subscript(&mut [A]) -> A ref place ! fallible) where A: Value"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_local_shadow_must_be_subscript_value() {
    match experimental_session()
        .fail_compilation(indoc! { r#"
            subscript cell(values: &mut [int]) -> int {
                ref mut {
                    values[0]
                }
            }

            let cell = 0;
            let mut values = [5];
            values->[cell]
        "# })
        .into_inner()
    {
        // The use asks `cell` to be a subscript, which a number is not.
        CompilationErrorImpl::TraitImplNotFound { trait_ref, .. } => {
            assert_eq!(trait_ref, "Num");
        }
        other => panic!("expected a missing `Num` impl, got {other:?}"),
    }
}

/// How a subscript in a mutable local gives its result is decided by the type that the local
/// ends with: a place if everything written to it is an addressor, an access that yields else.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_in_a_mutable_local_is_used_as_what_its_writes_make_it() {
    let subscripts = indoc! { r#"
        subscript cell(v: &mut int) -> int { mut { v } }
        subscript slow(v: &mut int) -> int {
            mut { let mut local = v; yield local; v = local + 100 }
        }
        fn inc(a: &mut int, b: &mut int) { a = a + 1; b = b + 10 }
    "# };
    let run = |body: &str| experimental_session().run(&format!("{subscripts}{body}"));
    let fails = |body: &str| {
        experimental_session().fail_compilation(&format!("{subscripts}{body}"));
    };
    // An addressor only: the access is a place, which a member can return and which two
    // arguments of a call can both be.
    assert_val_eq!(
        run(indoc! { r#"
            subscript outer(v: &mut int) -> int { mut { let mut t = cell; v->[t] } }
            let mut v = 1;
            v->[outer] = 3;
            v
        "# }),
        int(3)
    );
    assert_val_eq!(
        run("let mut a = 1; let mut b = 2; let mut t = cell; inc(a->[t], b->[t]); (a, b)"),
        tuple!(int(2), int(12))
    );
    // Possibly one that yields: the access runs what follows the yield.
    let mixed = "let mut a = 1; let mut b = 2; let mut t = cell; if c { t = slow; };";
    assert_val_eq!(
        run(&format!(
            "fn f(c: bool) -> (int, int) {{ {mixed} a->[t] = 5; inc(a->[t], b); (a, b) }} f(true)"
        )),
        tuple!(int(206), int(12))
    );
    // An accessor that may yield cannot return a place out of its frame.
    fails(indoc! { r#"
        subscript outer(v: &mut int, c: bool) -> int {
            mut { let mut t = cell; if c { t = slow; }; v->[t] }
        }
        1
    "# });
    // Two arguments can use the same indirect member with distinct receivers.
    for (c, expected) in [("true", [102, 112]), ("false", [2, 12])] {
        assert_val_eq!(
            run(&format!(
                "fn f(c: bool) -> (int, int) {{ {mixed} inc(a->[t], b->[t]); (a, b) }} f({c})"
            )),
            expected_tuple(expected.map(int))
        );
    }
    // An argument that the subscript takes by value is read, whatever it could also give.
    assert_val_eq!(
        run(indoc! { r#"
            struct P { a: int, b: int }
            subscript P.number(self) -> int { ref { self.a } mut { self.b } }
            subscript copy_slot(v: &mut int, n: int) -> int { mut { v = n; v } }
            let mut x = 0;
            let mut p = P { a: 3, b: 7 };
            let mut t = copy_slot;
            x->[t](p.number) += 1;
            x
        "# }),
        int(4)
    );
    // A member is there if everything written to the local has it.
    let members = indoc! { r#"
        type Writer = subscript(&mut int) -> int mut;
        subscript both(v: &mut int) -> int { ref mut { v } }
        fn f(next: Writer) -> int { let mut v = 3; let mut t = both; t = next; BODY }
        f(cell)
    "# };
    assert_val_eq!(run(&members.replace("BODY", "v->[t] = 5; v")), int(5));
    assert!(matches!(
        experimental_session()
            .fail_compilation(&format!(
                "{subscripts}{}",
                members.replace("BODY", "v->[t]")
            ))
            .into_inner(),
        CompilationErrorImpl::TypeMismatch { .. }
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_assignment_requires_mut_member() {
    match experimental_session()
        .fail_compilation(indoc! { r#"
            subscript cell(values: &mut [int]) -> int {
                ref {
                    values[0]
                }
            }

            let cell_slot = cell;
            let mut values = [5];
            values->[cell_slot] = 8
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidSubscriptUse { name, kind, .. } => {
            assert_eq!(name, ustr("cell_slot"));
            assert_eq!(
                kind,
                ferlium::compiler::error::InvalidSubscriptUseKind::MissingMember(
                    ferlium::module::SubscriptMemberKind::Mut,
                )
            );
        }
        other => panic!("expected invalid subscript use error, got {other:?}"),
    }
}

/// The subscripts that the tests of subscript type ascriptions pass around.
const ASCRIBED_SUBSCRIPTS: &str = indoc! { r#"
    subscript first(values: &mut [int]) -> int {
        ref mut {
            values[0]
        }
    }

    subscript cell(slot: &mut int) -> int {
        mut {
            let mut local = slot;
            yield local;
            slot = local
        }
    }
"# };

fn run_with_ascribed_subscripts(src: &str) -> ferlium::hir::value::Value {
    run_experimental_subscript_source(&format!("{ASCRIBED_SUBSCRIPTS}\n{src}"))
}

fn fail_with_ascribed_subscripts(src: &str) -> CompilationError {
    experimental_session().fail_compilation(&format!("{ASCRIBED_SUBSCRIPTS}\n{src}"))
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_ascribes_a_parameter_by_its_members() {
    let value = run_with_ascribed_subscripts(indoc! { r#"
        fn read(slot: subscript(&mut [int]) -> int ref) -> int {
            let mut values = [9];
            values->[slot]
        }

        fn bump(accessor: subscript(&mut int) -> int mut) -> int {
            let mut slot = 5;
            slot->[accessor] += 7;
            slot
        }

        fn swap_in(slot: subscript(&mut [int]) -> int ref mut, values: &mut [int]) {
            values->[slot] = values->[slot] + 1
        }

        let mut values = [1];
        swap_in(first, values);
        (read(first), bump(cell), values[0])
    "# });

    assert_val_eq!(value, expected_tuple([int(9), int(12), int(2)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_members_take_their_own_effects() {
    let value = run_with_ascribed_subscripts(indoc! { r#"
        fn separate(
            slot: subscript(&mut [int]) -> int ref ! fallible mut ! fallible,
            values: &mut [int],
        ) {
            values->[slot] = values->[slot] + 1
        }

        fn shared(slot: subscript(&mut [int]) -> int ref mut ! fallible, values: &mut [int]) {
            values->[slot] = values->[slot] + 1
        }

        fn pure_read(slot: subscript(&mut [int]) -> int ref ! () mut ! fallible) { () }

        let mut values = [1];
        separate(first, values);
        shared(first, values);
        values[0]
    "# });

    assert_val_eq!(value, int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_ascribes_returns_bindings_aliases_and_fields() {
    let value = run_with_ascribed_subscripts(indoc! { r#"
        type Slot = subscript(&mut [int]) -> int ref mut ! fallible;

        struct Lens {
            slot: subscript(&mut [int]) -> int ref ! fallible mut ! fallible,
        }

        fn pick() -> subscript(&mut [int]) -> int ref mut {
            first
        }

        fn through_alias(slot: Slot) -> int {
            let mut values = [3];
            values->[slot]
        }

        fn through_field(lens: Lens, values: &mut [int]) {
            let slot: Slot = lens.slot;
            values->[slot] += 10
        }

        let picked = pick();
        let ascribed: subscript(&mut [int]) -> int ref mut = first;
        let chooser: (bool) -> subscript(&mut [int]) -> int ref mut = |unused| first;
        let mut values = [1];
        values->[picked] += 1;
        values->[ascribed] += 1;
        let chosen: subscript(&mut [int]) -> int ref mut = chooser(true);
        values->[chosen] += 1;
        through_field(Lens { slot: first }, values);
        (values[0], through_alias(first))
    "# });

    assert_val_eq!(value, expected_tuple([int(14), int(3)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_storage_holds_subscripts_of_a_subtype() {
    // An ascribed member is a yielded one, and storage of that type holds a subscript with more
    // members or with caller-rooted places: built into a field, or replacing the one there.
    let value = run_with_ascribed_subscripts(indoc! { r#"
        subscript second(values: &mut [int]) -> int {
            ref mut {
                values[1]
            }
        }

        subscript whole(slot: &mut int) -> int {
            ref mut {
                slot
            }
        }

        struct Lens {
            slot: subscript(&mut [int]) -> int ref mut ! fallible,
        }

        enum Holder {
            Held(subscript(&mut [int]) -> int ref ! fallible),
            Empty,
        }

        let mut values = [1, 5];

        let mut lens = Lens { slot: first };
        let slot: subscript(&mut [int]) -> int ref mut ! fallible = lens.slot;
        values->[slot] += 10;
        lens.slot = second;
        let slot: subscript(&mut [int]) -> int ref mut ! fallible = lens.slot;
        values->[slot] += 20;

        let mut read_only: subscript(&mut [int]) -> int ref ! fallible = first;
        let before = values->[read_only];
        read_only = second;
        let after = values->[read_only];

        let held = match Holder::Held(second) {
            Held(held) => {
                let held: subscript(&mut [int]) -> int ref ! fallible = held;
                values->[held]
            },
            Empty => 0,
        };

        let mut scalar = 5;
        let mut accessor: subscript(&mut int) -> int mut = whole;
        scalar->[accessor] += 2;
        accessor = cell;
        scalar->[accessor] += 2;

        (values[0], values[1], before, after, held, scalar)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(11), int(25), int(11), int(25), int(25), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_is_printed_as_it_is_written() {
    // A signature is printed as its source: a `ref` member without effects before a `mut` member
    // with some says so, as `ref mut` would share them, and a subscript type whose members have
    // effects is grouped as a return type, where effects written last are those of the function.
    let src = format!(
        "{ASCRIBED_SUBSCRIPTS}\n{}",
        indoc! { r#"
            fn pure_ref(slot: subscript(&mut [int]) -> int ref ! () mut ! fallible) { () }
            fn pure_mut(slot: subscript(&mut [int]) -> int ref ! fallible mut ! ()) { () }
            fn shared(slot: subscript(&mut [int]) -> int ref ! fallible mut ! fallible) { () }
            fn callback(slot: subscript(&mut [int]) -> ((int) -> int ! ()) ref ! ()) { () }
            fn pick() -> (subscript(&mut [int]) -> int ref mut ! fallible) { first }
        "# }
    );
    for (name, expected) in [
        (
            "pure_ref",
            "fn pure_ref(slot: subscript(&mut [int]) -> int ref ! () mut ! fallible) -> ()",
        ),
        (
            "pure_mut",
            "fn pure_mut(slot: subscript(&mut [int]) -> int ref ! fallible mut) -> ()",
        ),
        (
            "shared",
            "fn shared(slot: subscript(&mut [int]) -> int ref mut ! fallible) -> ()",
        ),
        (
            "callback",
            "fn callback(slot: subscript(&mut [int]) -> ((int) -> int) ref) -> ()",
        ),
        (
            "pick",
            "fn pick() -> (subscript(&mut [int]) -> int ref mut ! fallible)",
        ),
    ] {
        assert_eq!(signature(&mut experimental_session(), &src, name), expected);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_rejects_a_subscript_without_the_ascribed_member() {
    fail_with_ascribed_subscripts(indoc! { r#"
        fn read(accessor: subscript(&mut int) -> int ref) -> int {
            let mut slot = 5;
            slot->[accessor]
        }

        read(cell)
    "# })
    .expect_type_mismatch(
        "subscript(&mut int) -> int mut",
        "subscript(&mut int) -> int ref ! e₀",
    );

    match fail_with_ascribed_subscripts(indoc! { r#"
        fn write(slot: subscript(&mut [int]) -> int ref) {
            let mut values = [5];
            values->[slot] = 3
        }

        write(first)
    "# })
    .into_inner()
    {
        CompilationErrorImpl::InvalidSubscriptUse { name, kind, .. } => {
            assert_eq!(name, ustr("slot"));
            assert_eq!(
                kind,
                ferlium::compiler::error::InvalidSubscriptUseKind::MissingMember(
                    ferlium::module::SubscriptMemberKind::Mut,
                )
            );
        }
        other => panic!("expected invalid subscript use error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_type_takes_members_and_a_parenthesized_callable_result() {
    // A function or subscript type as the result takes parentheses: the members after it would
    // read as its own.
    run_with_ascribed_subscripts(indoc! { r#"
        fn nested(
            outer: subscript(&mut [int]) -> (subscript(&mut int) -> int ref) mut,
            callback: subscript(&mut [int]) -> ((int) -> int) ref,
        ) {
            ()
        }

        ()
    "# });

    for ty in [
        "subscript(&mut [int]) -> int",
        "subscript(&mut [int]) -> subscript(&mut int) -> int ref mut",
        "subscript(&mut [int]) -> (int) -> int ref",
        "subscript(&mut [int]) -> int mut ref",
    ] {
        match fail_with_ascribed_subscripts(&format!("fn ascribed(slot: {ty}) {{ () }}\n()"))
            .into_inner()
        {
            CompilationErrorImpl::ParsingFailed(_) => {}
            other => panic!("expected `{ty}` not to parse, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_named_subscript_rvalue_reads_direct_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        let mut values = [8];
        values->[first]
    "# });

    assert_val_eq!(value, int(8));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_named_subscript_assignment_writes_direct_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int]) -> int {
            ref mut {
                values[0]
            }
        }

        let mut values = [8];
        values->[first] = 13;
        values[0]
    "# });

    assert_val_eq!(value, int(13));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_evaluates_array_index_after_rhs() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1, 2]; let mut index = 0; \
             values[index] = { index = 1; 9 }; values",
        ),
        expected_array_infer([int(1), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_indirect_assignment_resolves_current_storage_after_rhs() {
    for source in [
        "let mut values = [1]; values[0] = { values = [1, 2]; 9 }; values",
        "let mut values = [1, 2]; values[0] = { values[0] = 4; 9 }; values",
        "let mut nested = [[1]]; nested[0][0] = { nested = [[1, 2]]; 9 }; nested[0]",
        r#"
            subscript first(values: &mut [int]) -> int { ref mut { values[0] } }
            let mut values = [1];
            values->[first] = { values = [1, 2]; 9 };
            values
        "#,
    ] {
        assert_val_eq!(
            run_experimental_subscript_source(source),
            expected_array_infer([int(9), int(2)])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_indirect_assignment_allows_rhs_reads_and_disjoint_writes() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1, 2]; values[0] = { values[1] = 9; values[0] + 2 }; values",
        ),
        expected_array_infer([int(3), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_opens_addressor_after_rhs_once() {
    let value = run_experimental_subscript_source(
        r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            ref mut {
                log = log * 10 + 2;
                slot
            }
        }
        let mut slot = 0;
        let mut log = 0;
        slot->[cell](log) = { log = log * 10 + 1; 9 };
        (slot, log)
    "#,
    );
    assert_val_eq!(value, expected_tuple([int(9), int(12)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_opens_yielded_accessor_after_rhs() {
    let value = run_experimental_subscript_source(
        r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 2;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 3
            }
        }
        let mut slot = 0;
        let mut log = 0;
        slot->[cell](log) = { log = log * 10 + 1; 9 };
        (slot, log)
    "#,
    );
    assert_val_eq!(value, expected_tuple([int(9), int(123)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_captures_rhs_before_destination_mutation() {
    let value = run_experimental_subscript_source(
        r#"
        struct Pair { first: string, second: string }
        subscript Pair.target(self) -> string {
            mut {
                self.first = "changed";
                self.second
            }
        }
        let mut pair = Pair { first: "original", second: "old" };
        pair.target = pair.first;
        (pair.first, pair.second)
    "#,
    );
    assert_val_eq!(
        value,
        expected_tuple([string("changed"), string("original")])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_rhs_failure_precedes_destination_failure() {
    let error = experimental_session().fail_run(
        r#"
        let mut values: [int] = [];
        values[0] = idiv(1, 0)
    "#,
    );
    assert_eq!(error, SourceFailureKind::DivisionByZero);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_rhs_return_skips_destination_access() {
    assert_val_eq!(
        run_experimental_subscript_source(
            r#"
        fn run() -> int {
            let mut values: [int] = [];
            values[0] = { return 7 };
            0
        }
        run()
    "#
        ),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_freezes_array_destination_once() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1, 2]; let mut index = -1; \
             values[{ index += 1; index }] += 1; (values, index)",
        ),
        expected_tuple([expected_array_infer([int(2), int(2)]), int(0)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_and_expanded_assignment_select_after_the_rhs() {
    let source = r#"
        let mut compound = [1, 2];
        let mut expanded = [1, 2];
        let mut compound_index = 0;
        let mut expanded_index = 0;
        compound[compound_index] += { compound_index += 1; 1 };
        expanded[expanded_index] = expanded[expanded_index] + {
            expanded_index += 1;
            1
        };
        (compound, expanded, compound_index, expanded_index)
    "#;
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([
            expected_array_infer([int(1), int(3)]),
            expected_array_infer([int(1), int(2)]),
            int(1),
            int(1),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_allows_proven_disjoint_literal_indices() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1, 2]; values[0] += values[1]; values"
        ),
        expected_array_infer([int(3), int(2)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ordinary_assignment_allows_proven_disjoint_literal_indices() {
    assert_val_eq!(
        run_experimental_subscript_source("let mut values = [1, 2]; values[0] = values[1]; values"),
        expected_array_infer([int(2), int(2)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_allows_access_through_fresh_temporary() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "fn get_values() { [1, 2] } let mut total = 0; total += get_values()[0]; total",
        ),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_reads_destination_after_rhs() {
    for source in [
        "let mut values = [1, 2]; values[0] += { values[0] += 10; 1 }; values[0]",
        "let mut values = [1]; values[0] += { values = [10]; 2 }; values[0]",
        "let mut value = 1; value += { value = 10; 2 }; value",
    ] {
        assert_val_eq!(run_experimental_subscript_source(source), int(12));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_allows_rhs_read_of_whole_container() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "fn first(values) { values[0] } let mut values = [1, 2]; \
         values[0] += first(values); values"
        ),
        expected_array_infer([int(2), int(2)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compound_assignment_captures_dynamic_rhs_access() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1, 2]; let i = 0; let j = 1; \
         values[i] += values[j]; values"
        ),
        expected_array_infer([int(3), int(2)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_prepares_both_argument_modes_after_the_rhs() {
    for operator in ["=", "+="] {
        let source = format!(
            r#"
            subscript cell(slot: &mut int, log: &mut int, captured: int) -> int {{
                ref mut {{ log = log * 10 + captured; slot }}
            }}
            let mut slot = 0;
            let mut logs = [0, 0];
            let mut index = 0;
            let mut digit = 2;
            slot->[cell](logs[index], digit) {operator} {{
                index = 1;
                digit = 7;
                logs = [1, 9];
                5
            }};
            (slot, logs)
        "#
        );
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple([int(5), expected_array_infer([int(1), int(97)])])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_prepares_late_inferred_mutable_arguments_as_places() {
    assert_val_eq!(
        run_experimental_subscript_source(
            r#"
        subscript cell(slot: &mut int, log: &mut int) -> int {
            ref mut { log += 1; slot }
        }
        fn update(accessor: subscript(&mut int, &mut int) -> int ref mut, log) {
            let mut slot = 0;
            slot->[accessor](log) = { log = 10; 5 };
            slot
        }
        let mut log = 0;
        let result = update(cell, log);
        (result, log)
    "#
        ),
        expected_tuple([int(5), int(11)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_prepares_late_inferred_indexed_mutable_arguments() {
    for operator in ["=", "+="] {
        let source = format!(
            r#"
            subscript cell(slot: &mut int, log: &mut int) -> int {{
                ref mut {{ log += 1; slot }}
            }}
            fn update(accessor: subscript(&mut int, &mut int) -> int ref mut, logs, index) {{
                let mut slot = 0;
                slot->[accessor](logs[index]) {operator} {{
                    index = 1;
                    logs = [10, 20];
                    5
                }};
                slot
            }}
            // The RHS supplies both the array and its index.
            let mut logs = [];
            let mut index = 0;
            let result = update(cell, logs, index);
            (result, logs, index)
        "#
        );
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple([int(5), expected_array_infer([int(10), int(21)]), int(1),])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_reads_generic_value_arguments_after_rhs() {
    let source = r#"
        subscript cell<T>(slot: &mut T, value: T, seen: &mut T) -> T {
            ref mut { seen = value; slot }
        }
        fn update<T>(slot: &mut T, input: &mut T, seen: &mut T, replacement: T) {
            slot->[cell](input, seen) = { input = replacement; input };
        }
        let mut slot = "old";
        let mut input = "before";
        let mut seen = "";
        update(slot, input, seen, "after");
        (slot, input, seen)
    "#;
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([string("after"), string("after"), string("after")])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_needs_no_evidence_for_an_unchanged_argument() {
    for passing in ["", "&mut "] {
        let source = format!(
            r#"
            subscript cell<T>(slot: &mut int, unused: {passing}T) -> int {{
                ref mut {{ slot }}
            }}
            fn update<T>(slot: &mut int, input: &mut T) {{
                slot->[cell](input) = 5;
            }}
        "#
        );
        let definition = experimental_session().compile_and_get_fn_def(&source, "update");
        assert!(definition.ty_scheme.constraints.is_empty());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_checks_late_inferred_mutable_argument_overlap() {
    experimental_session()
        .fail_compilation(
            r#"
        subscript cell(slot: &mut int, a: &mut int, b: &mut int) -> int {
            ref mut { a += 1; b += 1; slot }
        }
        fn update(accessor: subscript(&mut int, &mut int, &mut int) -> int ref mut, log) {
            let mut slot = 0;
            slot->[accessor](log, log) = { log = 10; 5 };
        }
        let mut log = 0;
        update(cell, log);
    "#,
        )
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_resolves_negative_index_against_post_rhs_length() {
    assert_val_eq!(
        run_experimental_subscript_source(
            "let mut values = [1]; values[-1] += { values = [10, 20]; 2 }; values"
        ),
        expected_array_infer([int(10), int(22)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_cannot_reborrow_another_suspended_accessor_argument() {
    experimental_session()
        .fail_compilation(
            r#"
        subscript outer(slot: &mut int, log: &mut int) -> int {
            mut { let mut local = slot; yield local; slot = local; log += 1 }
        }
        subscript inner(slot: &mut int, log: &mut int) -> int {
            ref mut { log += 1; slot }
        }
        let mut slot = 0;
        let mut log = 0;
        slot->[outer](log)->[inner](log) = 7;
    "#,
        )
        .expect_exclusive_access_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_cannot_reborrow_another_suspended_accessor_argument() {
    // A receiver that the next access takes as a place keeps its accessor open around it, with
    // what that accessor borrowed.
    experimental_session()
        .fail_compilation(
            r#"
        subscript outer(slot: &mut int, log: &mut int) -> int {
            mut { let mut local = slot; yield local; log += 1 }
        }
        subscript inner(slot: &mut int, log: &mut int) -> int {
            ref { let local = slot; log += 1; yield local }
        }
        let mut slot = 7;
        let mut log = 0;
        slot->[outer](log)->[inner](log)
    "#,
        )
        .expect_exclusive_access_overlap();
    // A receiver taken by value is read through a member that does nothing after its `yield`:
    // it has given back what it borrowed when the next access starts.
    assert_val_eq!(
        run_experimental_subscript_source(
            r#"
        subscript outer(slot: &mut int, log: &mut int) -> int {
            ref { let local = slot; log = log * 10 + 1; yield local }
        }
        subscript inner(slot: int, log: &mut int) -> int {
            ref { let local = slot; log = log * 10 + 2; yield local }
        }
        let mut slot = 7;
        let mut log = 0;
        let read = slot->[outer](log)->[inner](log);
        (read, log)
    "#
        ),
        expected_tuple([int(7), int(12)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_prepares_nested_selectors_before_any_accessor_opens() {
    assert_val_eq!(
        run_experimental_subscript_source(
            r#"
        subscript rows(values: &mut [[int]], log: &mut int) -> [int] {
            mut { log = log * 10 + 3; values[0] }
        }
        let mut values = [[1]];
        let mut log = 0;
        values->[rows](log)[{ log = log * 10 + 1; 0 }] += {
            log = log * 10 + 2; values = [[10]]; 2
        };
        (values[0][0], log)
    "#
        ),
        expected_tuple([int(12), int(213)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_reads_first_class_accessor_after_rhs() {
    assert_val_eq!(
        run_experimental_subscript_source(
            r#"
        subscript first(values: &mut [int]) -> int { ref mut { values[0] } }
        subscript last(values: &mut [int]) -> int { ref mut { values[-1] } }
        let mut accessor = first;
        let mut values = [1, 2];
        values->[accessor] = { accessor = last; values = [3, 4]; 9 };
        values
    "#
        ),
        expected_array_infer([int(3), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_rhs_failure_precedes_selector_failure() {
    let error = experimental_session().fail_run(
        r#"
        subscript rows(values: &mut [[int]]) -> [int] { mut { panic("opened"); values[0] } }
        let mut values = [[1]];
        values->[rows][idiv(1, 0)] = { panic("rhs"); 2 }
    "#,
    );
    assert_eq!(error, SourceFailureKind::Aborted(Some("rhs".into())));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_selector_return_skips_accessor_opening() {
    for destination in [
        "values->[rows][{ return 7 }]",
        "values[0][{ return 7 }]",
        "values->[rows]->[cell]({ return 7 })",
        "values[0]->[cell]({ return 7 })",
    ] {
        let source = format!(
            r#"
            subscript rows(values: &mut [[int]]) -> [int] {{
                mut {{ panic("opened"); values[0] }}
            }}
            subscript cell(values: &mut [int], index: int) -> int {{ ref mut {{ values[index] }} }}
            fn run() -> int {{
                let mut values: [[int]] = [];
                {destination} = 2;
                0
            }}
            run()
        "#
        );
        assert_val_eq!(run_experimental_subscript_source(&source), int(7));
    }
}

/// What a destination goes through stays closed if an input of it returns, and so does a mutable
/// argument on the way. What computes a value on the way runs where it is written.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn slow_assignment_return_unwinds_prepared_operands_before_selection() {
    let source = |statement: &str| {
        format!(
            r#"
            struct P {{ a: int }}
            subscript P.slow(self) -> int {{
                ref {{ if self.a > 0 {{ panic("opened") }}; let n = self.a; yield n }}
                mut {{ if self.a > 0 {{ panic("opened") }}; let mut n = self.a; yield n; self.a = n }}
            }}
            subscript rows(values: &mut [[int]]) -> [int] {{
                ref mut {{ if len(values) > 0 {{ panic("opened") }}; values[0] }}
            }}
            subscript cell(values: &mut [int], index: int) -> int {{ ref mut {{ values[index] }} }}
            subscript pick(values: &mut [int], other: &mut int) -> int {{ ref mut {{ other += 1; values[0] }} }}
            subscript step(values: &mut [int], index: int, other: &mut int) -> int {{
                ref mut {{ other += 1; values[index] }}
            }}
            subscript save(v: int, out: &mut int) -> int {{ mut {{ let mut n = v; yield n; out = n }} }}
            fn add(a: int, b: int) -> int {{ a + b }}
            fn add_mut(a: &mut int, b: &mut int) -> int {{ a + b }}
            fn run() -> int {{
                let mut out = 0;
                let mut q = P {{ a: 1 }};
                let mut xs = [1, 2];
                let mut ys = [[1, 2]];
                let mut ws = [[1, 2]];
                {statement};
                0
            }}
            run()
        "#
        )
    };
    let assert_opens = |statement: &str| {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_eq!(
            session.fail_run(&source(statement)),
            SourceFailureKind::Aborted(Some("opened".into())),
            "{statement}"
        );
    };
    let assert_returns = |statement: &str| {
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source(statement)), int(8), "{statement}");
    };
    let hold = |subscript: &str, statement: &str| {
        [
            statement.replace("HELD", subscript),
            format!("let t = {subscript}; {}", statement.replace("HELD", "t")),
            format!(
                "let mut t = {subscript}; {}",
                statement.replace("HELD", "t")
            ),
        ]
    };

    for value in [
        "add(q.slow, { return 8 })",
        "add(q.slow, xs[{ return 8 }])",
        "add(q.slow, xs->[cell]({ return 8 }))",
        "add_mut(q.slow, xs[{ return 8 }])",
        "add_mut(q.slow, xs->[cell]({ return 8 }))",
        "add(add(q.slow, 1), xs[{ return 8 }])",
        "q.slow + xs[{ return 8 }]",
    ] {
        for statement in hold("save", &format!("({value})->[HELD](out) = 5")) {
            assert_opens(&statement);
        }
    }
    // A return in an input precedes all the steps of its chain, including
    // bounds checks. Earlier operands of an enclosing call still run.
    for value in [
        "(ys->[rows][{ return 8 }], 1).0",
        "{ let z = 1; ys->[rows][{ return 8 }] }",
    ] {
        for statement in hold("save", &format!("({value})->[HELD](out) = 5")) {
            assert_returns(&statement);
        }
    }
    for argument in [
        "ys->[rows][{ return 8 }]",
        "ys->[rows]->[cell]({ return 8 })",
        "ys[9]->[cell]({ return 8 })",
    ] {
        for statement in hold("cell", &format!("xs->[HELD]({argument}) = 5")) {
            assert_returns(&statement);
        }
    }
    // A mutable argument, and what the destination itself goes through.
    for argument in [
        "ys->[rows][{ return 8 }]",
        "ys->[rows]->[cell]({ return 8 })",
    ] {
        let statements = hold("pick", &format!("xs->[HELD]({argument}) = 5"))
            .into_iter()
            .chain(hold("pick", &format!("ys->[rows]->[HELD]({argument}) = 5")))
            .chain(hold("save", &format!("({argument})->[HELD](out) = 5")));
        for statement in statements {
            assert_returns(&statement);
        }
    }
    // The arguments after the one that returns are never reached, whatever they open.
    for other in ["out", "q.slow", "ys->[rows][0]"] {
        for statement in hold(
            "step",
            &format!("ws->[rows]->[HELD]({{ return 8 }}, {other}) = 5"),
        ) {
            assert_returns(&statement);
        }
    }
}

/// An access of which an input returns has the effects of what runs before, not those of the member,
/// which is not reached.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_access_that_returns_early_has_no_effect_of_its_member() {
    for statement in [
        "x->[cell](x->[inner]({ return 8 })) = 5",
        "let t = cell; x->[t](x->[inner]({ return 8 })) = 5",
        "let mut t = cell; x->[t](x->[inner]({ return 8 })) = 5",
        "x->[fails]({ return 8 }) = 5",
        "let w = x->[inner]({ return 8 })",
        "let t = inner; let w = x->[t]({ return 8 })",
        "let mut t = inner; let w = x->[t]({ return 8 })",
        "let w = id(x->[inner]({ return 8 }))",
    ] {
        let source = |statement: &str| {
            format!(
                r#"
                subscript inner(v: int, i: int) -> int {{ ref {{ let n = idiv(v, i); yield n }} }}
                subscript cell(v: &mut int, i: int) -> int {{ ref mut {{ v }} }}
                subscript fails(v: &mut int, i: int) -> int {{ ref mut {{ let n = idiv(v, i); v }} }}
                fn id(v: int) -> int {{ v }}
                fn run() -> int {{ let mut x = 4; {statement}; 0 }}
                fn pure(f: () -> int ! ()) -> int {{ f() }}
                pure(run)
            "#
            )
        };
        let mut session = TestSession::new();
        session.allow_experimental();
        assert_val_eq!(session.run(&source(statement)), int(8), "{statement}");
        // What is evaluated before the input that returns counts.
        let failing = statement.replace("{ return 8 }", "{ let d = idiv(1, x); return 8 }");
        let mut session = TestSession::new();
        session.allow_experimental();
        session
            .fail_compilation(&source(&failing))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mut_addressor_return_selects_mut_member_of_nested_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript inner(values: &mut [int]) -> int {
            mut {
                values[0]
            }
        }

        subscript outer(values: &mut [int]) -> int {
            mut {
                values->[inner]
            }
        }

        let mut values = [8];
        values->[outer] = 13;
        values[0]
    "# });

    assert_val_eq!(value, int(13));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_named_subscript_compound_assignment_uses_single_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int], log: &mut int) -> int {
            ref mut {
                log = log + 1;
                values[0]
            }
        }

        let mut values = [8];
        let mut log = 0;
        values->[first](log) += 5;
        (values[0], log)
    "# });

    assert_val_eq!(value, expected_tuple([int(13), int(1)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_array_index_compound_assignment_composes_addressor_places() {
    let value = run_experimental_subscript_source(indoc! { r#"
        let mut values = [[1, 2], [3, 4]];
        values[0][1] += 10;
        (values[0][0], values[0][1], values[1][0], values[1][1])
    "# });

    assert_val_eq!(value, expected_tuple([int(1), int(12), int(3), int(4)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_receiver_can_drive_yielded_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript probe(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log + 10
            }
        }

        let mut values = [5, 8];
        let mut log = 0;
        values[0]->[probe](log) += 2;
        (values[0], values[1], log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(8), int(11)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_result_can_be_indexed_by_mutable_consumer() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript row(rows: &mut [[int]], index: int, log: &mut int) -> [int] {
            mut {
                log = log + 1;
                let mut local = rows[index];
                yield local;
                rows[index] = local;
                log = log + 10
            }
        }

        let mut rows = [[1, 2], [3, 4]];
        let mut log = 0;
        rows->[row](0, log)[1] += 10;
        (rows[0][0], rows[0][1], rows[1][0], rows[1][1], log)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(1), int(12), int(3), int(4), int(11)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_result_can_be_indexed_repeatedly_by_mutable_consumer() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript plane(cubes: &mut [[[int]]], index: int, log: &mut int) -> [[int]] {
            mut {
                log = log + 1;
                let mut local = cubes[index];
                yield local;
                cubes[index] = local;
                log = log + 10
            }
        }

        let mut cubes = [[[1, 2], [3, 4]], [[5, 6], [7, 8]]];
        let mut log = 0;
        cubes->[plane](0, log)[1][0] += 20;
        (cubes[0][0][0], cubes[0][1][0], cubes[0][1][1], cubes[1][0][0], log)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(1), int(23), int(4), int(5), int(11)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_receiver_can_drive_addressor_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(values: &mut [int], log: &mut int) -> int {
            ref mut {
                log = log + 1;
                values[0]
            }
        }

        let mut values = [[5, 6], [8, 9]];
        let mut log = 0;
        values[0]->[first](log) += 2;
        (values[0][0], values[0][1], values[1][0], values[1][1], log)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(7), int(6), int(8), int(9), int(1)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_result_field_can_be_assigned_by_mutable_consumer() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(items: &mut [{other: int, value: int}], log: &mut int) -> {other: int, value: int} {
            mut {
                log = log + 1;
                let mut local = items[0];
                yield local;
                items[0] = local;
                log = log + 10
            }
        }

        let mut items = [{value: 5, other: 8}];
        let mut log = 0;
        items->[first](log).value = 13;
        (items[0].value, items[0].other, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(13), int(8), int(11)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_result_field_compound_assignment_uses_single_projection() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first(items: &mut [{other: int, value: int}], log: &mut int) -> {other: int, value: int} {
            mut {
                log = log + 1;
                let mut local = items[0];
                yield local;
                items[0] = local;
                log = log + 10
            }
        }

        let mut items = [{value: 5, other: 8}];
        let mut log = 0;
        items->[first](log).value += 2;
        (items[0].value, items[0].other, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(8), int(11)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn field_receiver_can_drive_yielded_subscript_and_index() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript row(rows: &mut [[int]], index: int, log: &mut int) -> [int] {
            mut {
                log = log + 1;
                let mut local = rows[index];
                yield local;
                rows[index] = local;
                log = log + 10
            }
        }

        let mut table = {rows: [[1, 2], [3, 4]], tag: 99};
        let mut log = 0;
        table.rows->[row](0, log)[1] += 10;
        (table.rows[0][0], table.rows[0][1], table.rows[1][0], table.tag, log)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(1), int(12), int(3), int(99), int(11)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_read_chain_keeps_intermediate_array_as_place() {
    fn contains_int_array_clone(arena: &ENodeArena, node: ENodeId) -> bool {
        (matches!(arena[node].kind, NodeKind::CloneValue(_)) && arena[node].ty == int_array_type())
            || crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_int_array_clone(arena, child))
    }

    let mut session = experimental_session();
    let module = session.compile_and_get_module(indoc! { r#"
        subscript row(rows: &mut [[int]], index: int) -> [int] {
            ref mut {
                rows[index]
            }
        }

        struct Table { rows: [[int]] }

        fn read(table: &mut Table, row_index: int, column_index: int) -> int {
            table.rows->[row](row_index)[column_index]
        }
    "# });
    let read = module
        .get_function(ustr("read"))
        .expect("read function should be compiled");
    let entry = read.get_code_entry().unwrap();

    assert!(
        !contains_int_array_clone(&module.hir_arena, entry),
        "a mixed field/named-subscript/index read should clone only its final element"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn addressor_subscript_callee_remains_a_borrowed_place() {
    fn contains_function_clone(arena: &ENodeArena, node: ENodeId) -> bool {
        (matches!(arena[node].kind, NodeKind::CloneValue(_))
            && matches!(&*arena[node].ty.data(), TypeKind::Function(_)))
            || crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_function_clone(arena, child))
    }

    let source = indoc! { r#"
        #[private_repr]
        struct Holder { mapper: (int) -> int }

        subscript Holder.callable(self) -> (int) -> int {
            ref mut { self.mapper }
        }

        fn apply(holder: &mut Holder, value: int) -> int {
            holder.callable(value)
        }
    "# };
    let mut session = experimental_session();
    let module = session.compile_and_get_module(source);
    let apply = module
        .get_function(ustr("apply"))
        .expect("apply function should be compiled");
    assert!(
        !contains_function_clone(&module.hir_arena, apply.get_code_entry().unwrap()),
        "an addressor-place function callee should be borrowed directly"
    );

    let execution_source = format!(
        "{source}\n{}",
        "let mut holder = Holder { mapper: |x| x + 1 }; apply(holder, 41)"
    );
    assert_val_eq!(
        run_experimental_subscript_source(&execution_source),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_subscript_callee_releases_its_arguments_before_the_call() {
    let value = run_experimental_subscript_source(indoc! { r#"
        struct Holder { mapper: (int) -> int }

        subscript callable(holder: Holder, log: &mut int) -> (int) -> int {
            ref {
                log = log * 10 + 1;
                let mapper = holder.mapper;
                yield mapper
            }
        }

        fn argument(log: &mut int) -> int {
            log = log * 10 + 3;
            41
        }

        let offset = 1;
        let holder = Holder { mapper: |x| x + offset };
        let mut log = 0;
        let result = (holder->[callable](log))(argument(log));
        (result, log)
    "# });

    // The accessor has run to its `yield` (1), and holds `log` no longer when the argument of
    // the call (3) takes it.
    assert_val_eq!(value, expected_tuple([int(42), int(13)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscripts_separated_by_field_unwind_lifo() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript outer(holder: &mut {other: int, slot: int}, log: &mut int) -> {other: int, slot: int} {
            mut {
                log = log * 10 + 1;
                let mut local = holder;
                yield local;
                holder = local;
                log = log * 10 + 2
            }
        }

        subscript inner(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 3;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 4
            }
        }

        let mut holder = {slot: 5, other: 8};
        let mut outer_log = 0;
        let mut inner_log = 0;
        holder->[outer](outer_log).slot->[inner](inner_log) += 2;
        (holder.slot, holder.other, outer_log, inner_log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(8), int(12), int(34)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_can_be_passed_as_mutable_function_argument() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        let mut slot = 5;
        bump(slot->[cell]);
        slot
    "# });

    assert_val_eq!(value, int(6));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_field_can_be_passed_as_mutable_function_argument() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        subscript cell(holder: &mut {other: int, slot: int}, log: &mut int) -> {other: int, slot: int} {
            mut {
                log = log + 1;
                let mut local = holder;
                yield local;
                holder = local;
                log = log + 10
            }
        }

        let mut holder = {slot: 5, other: 8};
        let mut log = 0;
        bump(holder->[cell](log).slot);
        (holder.slot, holder.other, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(6), int(8), int(11)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn two_suspended_arguments_write_back_to_their_callers() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn add_to_both(first: &mut int, second: &mut int) {
            first = first + 1;
            second = second + 1
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        let mut first = 1;
        let mut second = 2;
        add_to_both(first->[cell], second->[cell]);
        (first, second)
    "# });
    assert_val_eq!(value, expected_tuple([2, 3].map(int)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn multiple_mutable_addressor_projections_are_allowed_as_arguments() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn add_to_both(first: &mut int, second: &mut int) {
            first = first + 1;
            second = second + 1
        }

        #[private_repr]
        struct Cell {
            v: int,
        }

        subscript Cell.value(self) -> int {
            ref mut {
                self.v
            }
        }

        let mut a = Cell { v: 1 };
        let mut b = Cell { v: 2 };
        add_to_both(a.value, b.value);
        (a.value, b.value)
    "# });

    assert_val_eq!(value, expected_tuple([int(2), int(3)]));
}

/// A quiet read may stay open beside a mutable argument, even under an addressor
/// or with a temporary receiver.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_by_value_argument_through_a_quiet_member_goes_with_a_mutable_one() {
    let declarations = indoc! { r#"
        struct B { t: (int, int) }

        subscript B.view(self) -> (int, int) {
            ref {
                let local = self.t;
                yield local
            }
        }

        subscript B.addr(self) -> (int, int) {
            ref {
                self.t
            }
        }

        subscript first(t: (int, int)) -> int {
            ref {
                t.0
            }
        }

        subscript first_y(t: (int, int)) -> int {
            ref {
                let local = t.0;
                yield local
            }
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        fn set(src: int, dst: &mut int) {
            dst = src
        }

        fn assign(dst: &mut int, src: int) {
            dst = src
        }

        fn make() -> B { B { t: (5, 6) } }
    "# };
    for source in [
        "let mut dst = 0; set(make().view->[first], dst->[cell]); dst",
        "let b = make(); let mut dst = 0; set(b.view->[first], dst->[cell]); dst",
        "let mut dst = 0; set(make().addr->[first_y], dst->[cell]); dst",
        "let b = make(); let mut dst = 0; set(b.addr->[first_y], dst->[cell]); dst",
        "let mut dst = 0; set(make().view->[first], dst); dst",
        "let mut p = (0, 1); assign(p.0, make().view->[first]); p.0",
        "let b = make(); let mut p = (0, 1); assign(p.0, b.view->[first]); p.0",
    ] {
        let value = run_experimental_subscript_source(&format!("{declarations}{source}"));
        assert_val_eq!(value, int(5));
    }
}

/// A field on an unknown receiver can resolve to an ordinary field even under
/// an addressor. It then needs no accessor frame.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_resolved_to_a_plain_one_is_not_suspended_around_the_call() {
    let mut session = TestSession::new();
    let declarations = indoc! { r#"
        struct Cell { n: int }
        struct Box { pair: (Cell, int) }
        subscript Box.view(self) -> (Cell, int) { ref mut { self.pair } }
        fn set(src: int, dst: &mut int) { dst = src }
    "# };
    for source in [
        indoc! { r#"
            fn copy(x: Box, y: &mut Box) { set(x.view.0.n, y.view.0.n) }
            fn f() -> int {
                let mut b = Box { pair: (Cell { n: 0 }, 0) };
                copy(Box { pair: (Cell { n: 7 }, 1) }, b);
                b.pair.0.n
            }
            f()
        "# },
        indoc! { r#"
            fn f() -> int {
                let x = (Cell { n: 7 }, 1);
                let mut y = (Cell { n: 0 }, 0);
                set(x.0.n, y.0.n);
                y.0.n
            }
            f()
        "# },
    ] {
        assert_val_eq!(session.run(&format!("{declarations}{source}")), int(7));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn two_suspended_projections_write_back_to_their_callers() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn add_to_both(first: &mut int, second: &mut int) {
            first = first + 1;
            second = second + 1
        }

        #[private_repr]
        struct Secret {
            v: int,
        }

        subscript Secret.value(self) -> int {
            ref { self.v }
            mut {
                let mut local = self.v;
                yield local;
                self.v = local
            }
        }

        let mut a = Secret { v: 1 };
        let mut b = Secret { v: 2 };
        add_to_both(a.value, b.value);
        (a.value, b.value)
    "# });
    assert_val_eq!(value, expected_tuple([2, 3].map(int)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_yielded_projection_can_supply_a_value_beside_a_mutable_projection() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn add(first: &mut int, second: int) {
            first = first + second
        }

        #[private_repr]
        struct Secret {
            v: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = self.v;
                yield local
            }
            mut {
                let mut local = self.v;
                yield local;
                self.v = local
            }
        }

        let mut first = Secret { v: 1 };
        let mut second = Secret { v: 2 };
        add(first.value, { let x = second.value; x });
        first.value
    "# });

    assert_val_eq!(value, int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_yielded_projection_can_supply_an_argument_of_a_suspended_accessor() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn bump(slot: &mut int) {
            slot = slot + 1
        }

        subscript cell(slot: &mut int, extra: int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local + extra
            }
        }

        #[private_repr]
        struct Secret {
            v: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = self.v;
                yield local
            }
        }

        let mut holder = 5;
        let mut s = Secret { v: 10 };
        bump(holder->[cell](s.value));
        holder
    "# });

    // bump increments the yielded slot 5 -> 6, then the epilogue writes back 6 + extra(10) = 16.
    assert_val_eq!(value, int(16));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_yielded_projection_can_index_an_array_beside_a_mutable_projection() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn add_to_both(first: &mut int, second: &mut int) {
            first = first + 1;
            second = second + 1
        }

        #[private_repr]
        struct Secret {
            v: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = self.v;
                yield local
            }
            mut {
                let mut local = self.v;
                yield local;
                self.v = local
            }
        }

        let mut s = Secret { v: 5 };
        let mut idx = Secret { v: 1 };
        let mut values = [10, 20, 30];
        add_to_both(s.value, values[idx.value]);
        (s.value, values[1])
    "# });

    // s.value: 5 -> 6; values[idx.value=1]: 20 -> 21.
    assert_val_eq!(value, expected_tuple([int(6), int(21)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn explicit_projection_passed_by_value_to_generic_is_materialized() {
    // A by-value argument never needs the projection place kept live, so an explicit projection
    // passed to a generic by-value parameter is materialized rather than driven as a place.
    let value = run_experimental_subscript_source(indoc! { r#"
        fn ident<T>(x: T) -> T { x }

        #[private_repr]
        struct Secret {
            items: [int],
        }

        subscript Secret.value(self) -> int {
            ref mut {
                self.items[0]
            }
        }

        let mut secret = Secret { items: [4] };
        ident(secret.value)
    "# });

    assert_val_eq!(value, int(4));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn module_function_and_subscript_member_can_be_mutually_recursive() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read(slot: &mut int, depth: int) -> int {
            if depth == 0 {
                slot
            } else {
                slot->[cell](depth - 1)
            }
        }

        subscript cell(slot: &mut int, depth: int) -> int {
            ref {
                let local = read(slot, depth);
                yield local
            }
        }

        let mut slot = 13;
        read(slot, 1)
    "# });

    assert_val_eq!(value, int(13));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn module_function_and_projection_subscript_member_can_be_mutually_recursive() {
    let value = run_experimental_subscript_source(indoc! { r#"
        fn read(secret: Secret, depth: int) -> int {
            if depth == 0 {
                secret.raw
            } else {
                secret.value
            }
        }

        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = read(self, 0);
                yield local
            }
        }

        let secret = Secret { raw: 21 };
        read(secret, 1)
    "# });

    assert_val_eq!(value, int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_member_can_depend_on_same_subscript_bundle() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, depth: int) -> int {
            ref {
                let local = if depth == 0 {
                    slot
                } else {
                    slot->[cell](depth - 1)
                };
                yield local
            }
        }

        let mut slot = 21;
        slot->[cell](2)
    "# });

    assert_val_eq!(value, int(21));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_members_can_be_mutually_recursive_across_bundles() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript left(slot: &mut int, depth: int) -> int {
            ref {
                let local = if depth == 0 {
                    slot
                } else {
                    slot->[right](depth - 1)
                };
                yield local
            }
        }

        subscript right(slot: &mut int, depth: int) -> int {
            ref {
                let local = if depth == 0 {
                    slot
                } else {
                    slot->[left](depth - 1)
                };
                yield local
            }
        }

        let mut slot = 34;
        slot->[left](3)
    "# });

    assert_val_eq!(value, int(34));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_subscript_members_attach_for_reads_and_writes() {
    // The member that writes reads through the one that reads, which reads through itself.
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(slot: &mut int, depth: int, log: &mut int) -> int {
            ref {
                log = log + 1;
                let local = if depth == 0 {
                    slot
                } else {
                    slot->[cell](depth - 1, log)
                };
                yield local
            }

            mut {
                log = log + 1;
                let mut local = if depth == 0 {
                    slot
                } else {
                    slot->[cell](depth - 1, log)
                };
                yield local;
                slot = local;
                log = log + 10
            }
        }

        let mut slot = 5;
        let mut log = 0;
        slot->[cell](2, log) += 1;
        (slot, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(6), int(13)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_rvalue_uses_ref_member() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript probe(slot: &mut int, log: &mut int) -> int {
            ref {
                log = log + 10;
                let local = slot;
                yield local
            }

            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log + 1000
            }
        }

        let mut slot = 5;
        let mut log = 0;
        let value = slot->[probe](log);
        (value, slot, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(5), int(5), int(10)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_assignment_uses_mut_member_and_commits() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript probe(slot: &mut int, log: &mut int) -> int {
            ref {
                log = log + 10;
                let local = slot;
                yield local
            }

            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log + 1000
            }
        }

        let mut slot = 5;
        let mut log = 0;
        slot->[probe](log) = 7;
        (slot, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(1001)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_compound_assignment_uses_single_mut_projection() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript probe(slot: &mut int, log: &mut int) -> int {
            ref {
                log = log + 10;
                let local = slot;
                yield local
            }

            mut {
                log = log + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log + 1000
            }
        }

        let mut slot = 5;
        let mut log = 0;
        slot->[probe](log) += 2;
        (slot, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(1001)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_named_subscript_assignment_unwinds_lifo() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript outer(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 2
            }
        }

        subscript inner(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 3;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 4
            }
        }

        let mut slot = 5;
        let mut outer_log = 0;
        let mut inner_log = 0;
        slot->[outer](outer_log)->[inner](inner_log) = 7;
        (slot, outer_log, inner_log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(12), int(34)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_named_subscript_compound_assignment_uses_single_projection_per_level() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript outer(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 1;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 2
            }
        }

        subscript inner(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log * 10 + 3;
                let mut local = slot;
                yield local;
                slot = local;
                log = log * 10 + 4
            }
        }

        let mut slot = 5;
        let mut outer_log = 0;
        let mut inner_log = 0;
        slot->[outer](outer_log)->[inner](inner_log) += 2;
        (slot, outer_log, inner_log)
    "# });

    assert_val_eq!(value, expected_tuple([int(7), int(12), int(34)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_rvalue_uses_ref_member_effects() {
    experimental_session().compile(indoc! { r#"
        subscript probe(slot: &mut int) -> int {
            ref {
                effects::read();
                let local = slot;
                yield local
            }

            mut {
                effects::write();
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        effects::take_read(|| {
            let mut slot = 5;
            let value = slot->[probe];
            ()
        })
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_assignment_uses_mut_member_effects() {
    assert_experimental_compile_error(indoc! { r#"
        subscript probe(slot: &mut int) -> int {
            ref {
                effects::read();
                let local = slot;
                yield local
            }

            mut {
                effects::write();
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        effects::take_read(|| {
            let mut slot = 5;
            slot->[probe] = 7
        })
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_instantiates_member_effect_variables_at_use_site() {
    let mut session = experimental_session();
    let compiled = session.compile(indoc! { r#"
        subscript cell<! E>(slot: &mut int, callback: () -> () ! E) -> int {
            ref {
                callback();
                let local = slot;
                yield local
            }
        }

        let mut slot = 1;
        slot->[cell](|| effects::read())
    "# });

    let module = session.session().expect_fresh_module(compiled.module_id);
    let expr = compiled
        .expr
        .expect("compiled source should have an expression");
    let effects = module
        .get_function_by_id(expr)
        .unwrap()
        .definition
        .ty_scheme
        .ty
        .effects
        .clone();
    assert_eq!(effects, effect(PrimitiveEffect::Read));
}

/// A body that `ref` and `mut` share serves both a read and a write.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn shared_ref_mut_subscript_member_serves_reads_and_writes() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell(x: &mut int) -> int {
            ref mut {
                x += 1;
                let mut n = x;
                yield n
            }
        }

        let mut x = 5;
        let read = x->[cell];
        x->[cell] = 10;
        (read, x)
    "# });

    assert_val_eq!(value, expected_tuple([int(6), int(7)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn access_parameter_is_read_by_value_and_written_mutably() {
    // `first` has its own bodies, `head` one body of both members, built for each.
    let value = experimental_session().run(indoc! { r#"
        subscript first(xs: &access [int]) -> int {
            ref { xs[0] }
            mut { xs[0] }
        }
        subscript head(xs: &access [int]) -> int {
            ref mut { xs[0] }
        }
        fn read(xs: [int]) -> int { xs->[first] * 10 + xs->[head] }
        fn write(xs: &mut [int]) {
            xs->[first] = 9;
            xs->[head] += 1
        }
        let mut values = [1, 2];
        let fixed = [5, 6];
        write(values);
        (read(values), read(fixed), values)
    "# });

    assert_val_eq!(
        value,
        expected_tuple([int(110), int(55), expected_array_infer([int(10), int(2)])])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn one_local_given_to_two_access_parameters() {
    let source = |access: &str| {
        formatdoc! { r#"
            subscript pick(xs: &access [int], ys: &access [int]) -> int {{
                ref {{ let n = xs[0] + ys[1]; yield n }}
                mut {{ xs[0] }}
            }}
            let mut values = [1, 2];
            {access}
        "# }
    };
    // A read takes both by value.
    let value = experimental_session().run(&source("values->[pick](values)"));
    assert_val_eq!(value, int(3));
    // A write takes both as `&mut`, and they overlap.
    experimental_session()
        .fail_compilation(&source("values->[pick](values) = 5"))
        .expect_mutable_paths_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn shared_body_writing_an_access_parameter_is_refused_for_the_ref_member() {
    experimental_session()
        .fail_compilation(indoc! { r#"
            subscript bump(xs: &access [int]) -> int {
                ref mut {
                    xs[0] += 1;
                    xs[0]
                }
            }
            let mut values = [1, 2];
            values->[bump] = 5
        "# })
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

/// How a subscript type passes its arguments shows only through its members, so types without
/// any member are one type, whatever they come from. Choosing between two subscripts that give
/// places of that type keeps the member that writes.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_types_without_members_are_one_type() {
    let value = experimental_session().run(indoc! { r#"
        subscript read(v: int) -> int { ref { let n = v; yield n } }
        subscript write(v: int) -> int { mut { let mut n = v; yield n } }
        subscript read_place(v: &mut int) -> int { ref { v } }
        subscript write_place(v: &mut int) -> int { mut { v } }
        subscript left(v: int) -> _ {
            mut { let mut n = if true { read } else { write }; yield n }
        }
        subscript right(v: int) -> _ {
            mut { let mut n = if true { read_place } else { write_place }; yield n }
        }
        fn go(choice: bool) -> int {
            let mut chosen = if choice { left } else { right };
            0->[chosen] = if choice { read } else { write };
            1
        }
        go(true) + go(false)
    "# });
    assert_val_eq!(value, int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_access_through_a_subscript_value_passes_as_its_static_type_says() {
    // `first` fits both types. Through the first, a read takes an immutable array; through the
    // second, the `ref` member takes the array as `&mut`, so even a read asks a mutable one.
    let prelude = indoc! { r#"
        subscript first(xs: &access [int]) -> int {
            ref { xs[0] }
            mut { xs[0] }
        }
        fn peek(xs: [int], t: subscript([int]) -> int ref) -> int { xs->[t] }
    "# };
    let value = experimental_session().run(&formatdoc! { r#"
        {prelude}
        fn get(xs: &mut [int], t: subscript(&mut [int]) -> int ref mut) -> int {{ xs->[t] }}
        fn set(xs: &mut [int], t: subscript(&mut [int]) -> int ref mut) {{ xs->[t] = 7 }}
        let mut values = [1, 2];
        set(values, first);
        (peek(values, first), get(values, first), values)
    "# });
    assert_val_eq!(
        value,
        expected_tuple([int(7), int(7), expected_array_infer([int(7), int(2)])])
    );
    experimental_session()
        .fail_compilation(&formatdoc! { r#"
            {prelude}
            fn get(xs: [int], t: subscript(&mut [int]) -> int ref mut) -> int {{ xs->[t] }}
            get([1, 2], first)
        "# })
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

/// The receiver of an access through a subscript of unknown type is taken by value by a read
/// and as `&mut` by a write, unless what is known of the subscript says otherwise.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_of_unknown_type_takes_its_receiver_as_the_access_asks() {
    let prelude = indoc! { r#"
        subscript first(xs: &access [int]) -> int {
            ref { xs[0] }
            mut { xs[0] }
        }
        subscript save(v: int, out: &mut int) -> int {
            mut {
                let mut local = v;
                yield local;
                out = local;
            }
        }
        subscript local(v: int) -> int {
            mut {
                let mut local = v;
                yield local;
            }
        }
        fn by_value(t: subscript(int) -> int mut) { 0->[t] = 1 }
    "# };
    for (body, expected) in [
        (
            "fn peek(t, xs: [int]) -> int { xs->[t] } peek(first, [4, 5])",
            4,
        ),
        (
            "fn bump(t, xs: &mut [int]) { xs->[t] += 1 }
             let mut xs = [4, 5]; bump(first, xs); xs[0]",
            5,
        ),
        // One parameter written on two receivers.
        (
            "fn set(t, xs: &mut [int], ys: &mut [int]) { xs->[t] = 1; ys->[t] = 2 }
             let mut xs = [4]; let mut ys = [5]; set(first, xs, ys); xs[0] * 10 + ys[0]",
            12,
        ),
        // A subscript given to the variable, or a type that it must have, decides.
        (
            "let t = save; let x = 3; let mut out = 1; x->[t](out) = 9; out",
            9,
        ),
        (
            "let mut t = save; let x = 3; let mut out = 1; x->[t](out) = 9; out",
            9,
        ),
        (
            "fn set(t) -> int { let x = 3; x->[t] = 2; by_value(t); x } set(local)",
            3,
        ),
        (
            "fn set(t) -> int { by_value(t); let x = 3; x->[t] = 2; x } set(local)",
            3,
        ),
        (
            "fn set(t) -> int { let mut u = t; let x = 3; x->[u] = 2; by_value(u); x } set(local)",
            3,
        ),
        (
            "fn set(t: subscript(_) -> _ mut, x: int) -> int { x->[t] = 1; x } set(local, 3)",
            3,
        ),
        // A member that takes its receiver by value fits too.
        (
            "fn bump(t, x: &mut int) { x->[t] += 1 } let mut x = 4; bump(local, x); x",
            4,
        ),
    ] {
        let value = experimental_session().run(&format!("{prelude}{body}"));
        assert_val_eq!(value, int(expected), "{body}");
    }
    for body in [
        "fn set(t, xs: [int]) { xs->[t] = 1 }",
        "fn set(t, xs: &mut [int], ys: [int]) { xs->[t] = 1; ys->[t] = 2 }",
        "fn set(t) { [1]->[t] = 2 }",
        "let mut t = first; let xs = [4]; xs->[t] = 8",
        "fn set(t) { let mut x = 3; x->[t](x) = 9 } set(save)",
    ] {
        experimental_session()
            .fail_compilation(&format!("{prelude}{body}"))
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parameterized_named_subscript_instantiates_at_use_sites() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript cell<T>(slot: &mut T) -> T
        where nothing {
            ref {
                let local = slot;
                yield local
            }

            mut {
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        let mut number = 5;
        let mut text = "old";
        let before = number->[cell];
        text->[cell] = "new";
        (before, text)
    "# });

    assert_val_eq!(value, expected_tuple([int(5), string("new")]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn yielded_generic_frame_keeps_evidence_across_module_calls() {
    let mut session = experimental_session();
    session
        .try_compile_module(
            "access",
            "pub fn relay<T>(value: T) -> T where nothing { value }",
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! { r#"
            subscript cell<T>(slot: &mut T) -> T where nothing {
                mut {
                    let mut local = slot;
                    yield local;
                    slot = local
                }
            }
            fn replace<T>(slot: &mut T, value: T) where nothing {
                let unrelated = access::relay((42, true));
                slot = value
            }
            let mut slot = "before";
            replace(slot->[cell], "after");
            slot
        "# }),
        string("after")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn members_of_a_subscript_have_one_signature() {
    // The members are bodies of one signature, also when neither names the other: an argument
    // that the signature leaves to infer has one type for both.
    experimental_session()
        .fail_compilation(indoc! { r#"
            subscript cell(slot: &mut int, key) -> int {
                ref {
                    let offset: int = key;
                    let local = slot + offset;
                    yield local
                }

                mut {
                    let name: string = key;
                    let mut local = slot;
                    yield local;
                    slot = local
                }
            }

            let mut slot = 1;
            slot->[cell](5)
        "# })
        .expect_type_mismatch("string", "int");
}

/// A subscript whose `ref` member needs trait `A` and whose `mut` member needs trait `B`, each
/// performing the output effect of its trait, with `A` fallible and `B` pure for `string`,
/// followed by `uses`.
fn subscript_of_members_with_different_requirements(uses: &str) -> String {
    let declarations = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        trait B<Self |-> ! E> { fn run_b(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl B for <Self = string |-> ! E = ()> {
            fn run_b(x) { string_len(x) }
        }

        subscript cell<T>(slot: &mut int, key: T) -> int {
            ref {
                let local = slot + run_a(key);
                yield local
            }

            mut {
                let mut local = slot + run_b(key);
                yield local;
                slot = local
            }
        }

        fn read() -> int {
            let accessor = cell;
            let mut slot = 1;
            slot->[accessor]("ab")
        }

        fn write() -> int {
            let accessor = cell;
            let mut slot = 1;
            slot->[accessor]("ab") += 10;
            slot
        }

        fn pure_only(f: () -> int ! ()) -> int { f() }
    "# };
    format!("{declarations}{uses}")
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_value_gives_each_member_its_evidence_and_its_effect() {
    // The value holds the evidence of the one signature, which both members take.
    let source = subscript_of_members_with_different_requirements("(read(), pure_only(write))");
    assert_val_eq!(
        run_experimental_subscript_source(&source),
        expected_tuple([int(4), int(13)])
    );

    let source = subscript_of_members_with_different_requirements("pure_only(read)");
    experimental_session()
        .fail_compilation(&source)
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_use_of_a_subscript_inside_its_group_has_the_types_of_the_group() {
    // While the bodies of a subscript are inferred, a use of the subscript by them, or by a
    // function that they name, has their types: an argument left to infer is one type.
    experimental_session()
        .fail_compilation(indoc! { r#"
            subscript cell(slot: &mut int, key, depth: int) -> int {
                ref {
                    let local = if depth == 0 {
                        let offset: int = key;
                        slot + offset
                    } else {
                        let accessor = cell;
                        slot->[accessor]("text", depth - 1)
                    };
                    yield local
                }
            }

            let mut slot = 21;
            slot->[cell](2, 1)
        "# })
        .expect_type_mismatch("string", "int");

    experimental_session()
        .fail_compilation(indoc! { r#"
            fn read(slot: &mut int) -> int {
                let accessor = cell;
                slot->[accessor]("text", 0)
            }

            subscript cell(slot: &mut int, key, depth: int) -> int {
                ref {
                    let local = if depth == 0 {
                        let offset: int = key;
                        slot + offset
                    } else {
                        read(slot)
                    };
                    yield local
                }
            }

            let mut slot = 21;
            slot->[cell](2, 1)
        "# })
        .expect_type_mismatch("string", "int");

    // The same for a subscript named as a field, whose result is left to infer.
    experimental_session()
        .fail_compilation(indoc! { r#"
            fn read(secret: Secret) -> int {
                string_len(secret.value)
            }

            #[private_repr]
            struct Secret {
                raw: int,
                depth: int,
            }

            subscript Secret.value(self) {
                ref {
                    let local = if self.depth == 0 {
                        self.raw
                    } else {
                        read(Secret { raw: self.raw, depth: 0 })
                    };
                    yield local
                }
            }

            let secret = Secret { raw: 21, depth: 1 };
            secret.value
        "# })
        .expect_type_mismatch("int", "string");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_value_inside_its_group_holds_the_evidence_of_its_members() {
    // The value of a subscript taken by its own bodies, or by a function that they name, holds
    // what the bodies require, found once the group is final.
    let traits = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }
    "# };
    let by_itself = indoc! { r#"
        subscript cell<T>(slot: &mut int, key: T, depth: int) -> int {
            ref {
                let local = if depth == 0 {
                    slot + run_a(key)
                } else {
                    let accessor = cell;
                    slot->[accessor](key, depth - 1)
                };
                yield local
            }

            mut {
                let mut local = if depth == 0 {
                    slot + run_a(key)
                } else {
                    let accessor = cell;
                    slot->[accessor](key, depth - 1)
                };
                yield local;
                slot = local
            }
        }

        fn read_string() -> int {
            let mut slot = 1;
            slot->[cell]("ab", 2)
        }

        fn read_int() -> int {
            let mut slot = 1;
            slot->[cell](5, 2)
        }

        fn write_int() -> int {
            let mut slot = 1;
            slot->[cell](5, 2) += 10;
            slot
        }
    "# };
    let source = format!("{traits}{by_itself}(read_string(), pure_only(read_int), write_int())");
    assert_val_eq!(
        run_experimental_subscript_source(&source),
        expected_tuple([int(4), int(6), int(16)])
    );
    experimental_session()
        .fail_compilation(&format!("{traits}{by_itself}pure_only(read_string)"))
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());

    let through_two_functions = indoc! { r#"
        fn take<T>(slot: &mut int, key: T, depth: int) -> int {
            let accessor = cell;
            slot->[accessor](key, depth)
        }

        fn step<T>(slot: &mut int, key: T, depth: int) -> int {
            if depth == 0 {
                slot + run_a(key)
            } else {
                take(slot, key, depth - 1)
            }
        }

        subscript cell<T>(slot: &mut int, key: T, depth: int) -> int {
            ref {
                let local = step(slot, key, depth);
                yield local
            }
        }

        fn read_string() -> int {
            let mut slot = 1;
            slot->[cell]("ab", 2)
        }

        fn read_int() -> int {
            let mut slot = 1;
            take(slot, 5, 2)
        }
    "# };
    let source = format!("{traits}{through_two_functions}(read_string(), pure_only(read_int))");
    assert_val_eq!(
        run_experimental_subscript_source(&source),
        expected_tuple([int(4), int(6)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_use_of_a_subscript_inside_its_group_has_effects_of_its_own() {
    // A recursive subscript behaves, for effects, as its unrolling, as a recursive function:
    // the pure callback that a body gives to the subscript does not make the callback of the
    // subscript pure, whichever body does it, in whichever order, by name or through a value.
    let pure_only = "fn pure_only(f: () -> int ! ()) -> int { f() }\n";
    let uses = indoc! { r#"
        fn read_fallible() -> int {
            let mut slot = 1;
            slot->[cell](|| idiv(6, 2), 2)
        }

        fn write_fallible() -> int {
            let mut slot = 1;
            slot->[cell](|| idiv(6, 2), 2) += 10;
            slot
        }

        fn read_pure() -> int {
            let mut slot = 1;
            slot->[cell](|| 4, 2)
        }
    "# };
    let by_name = "slot->[cell](|| 1, depth - 1)";
    let by_value = "let accessor = cell; slot->[accessor](callback, depth - 1)";
    let plain = "slot + callback()";
    let recursive = |step: &str| format!("if depth == 0 {{ slot + callback() }} else {{ {step} }}");
    for (reading, writing, expected) in [
        (recursive(by_name), plain.to_string(), [2, 14, 2]),
        (plain.to_string(), recursive(by_name), [4, 12, 5]),
        (recursive(by_name), recursive(by_value), [2, 12, 2]),
        (recursive(by_value), recursive(by_name), [4, 12, 5]),
    ] {
        let ref_body = format!("ref {{ let local = {reading}; yield local }}");
        let mut_body = format!("mut {{ let mut local = {writing}; yield local; slot = local }}");
        for bodies in [
            format!("{ref_body}\n{mut_body}"),
            format!("{mut_body}\n{ref_body}"),
        ] {
            let subscript = format!(
                "subscript cell(slot: &mut int, callback, depth: int) -> int {{\n{bodies}\n}}\n"
            );
            let source = format!(
                "{pure_only}{subscript}{uses}(read_fallible(), write_fallible(), pure_only(read_pure))"
            );
            assert_val_eq!(
                run_experimental_subscript_source(&source),
                expected_tuple(expected.map(int))
            );
            experimental_session()
                .fail_compilation(&format!(
                    "{pure_only}{subscript}{uses}pure_only(read_fallible)"
                ))
                .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
        }
    }

    // A callback that a body needs pure is pure for the subscript.
    experimental_session()
        .fail_compilation(&format!(
            "{pure_only}{}{uses}read_fallible()",
            indoc! { r#"
                subscript cell(slot: &mut int, callback, depth: int) -> int {
                    ref {
                        let local = if depth == 0 {
                            slot + pure_only(callback)
                        } else {
                            slot->[cell](|| 1, depth - 1)
                        };
                        yield local
                    }

                    mut {
                        let mut local = slot + callback();
                        yield local;
                        slot = local
                    }
                }
            "# }
        ))
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn the_bodies_of_a_recursive_subscript_have_one_set_of_requirements_and_each_its_effect() {
    // The bodies of a subscript are one definition: what one requires, all require, in one
    // order, so that a value of the subscript gives each body its evidence. Each body performs
    // its own effect: here reading performs that of `A`, and writing that of `B`.
    let source = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        trait B<Self |-> ! E> { fn run_b(x: Self) -> int ! E; }
        impl B for <Self = string |-> ! E = ()> {
            fn run_b(x) { string_len(x) }
        }
        impl B for <Self = int |-> ! E = fallible> {
            fn run_b(x) { idiv(12, x) }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        subscript cell<T, U>(slot: &mut int, a: T, b: U, depth: int) -> int {
            ref {
                let local = if depth == 0 {
                    slot + run_a(a)
                } else {
                    slot->[cell](a, b, depth - 1)
                };
                yield local
            }

            mut {
                let mut local = if depth == 0 {
                    slot + run_b(b)
                } else {
                    100
                };
                if depth > 0 {
                    slot->[cell](a, b, depth - 1) += 1000
                };
                yield local;
                slot = slot + local
            }
        }

        fn read(a, b) -> int {
            let mut slot = 1;
            slot->[cell](a, b, 2)
        }

        fn write(a, b) -> int {
            let mut slot = 1;
            slot->[cell](a, b, 2) += 10;
            slot
        }

        fn by_value(a, b) -> int {
            let accessor = cell;
            let mut slot = 1;
            slot->[accessor](a, b, 1) += 7;
            slot->[accessor](a, b, 1)
        }

        fn read_ints() -> int { read(3, 4) }
        fn read_string_int() -> int { read("ab", 4) }
        fn write_ints() -> int { write(3, 4) }
        fn write_strings() -> int { write("ab", "abc") }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{source}(read_string_int(), pure_only(read_ints), write_ints(), pure_only(write_strings), by_value(\"ab\", \"abc\"), by_value(3, 4))"
        )),
        expected_tuple([4, 4, 2215, 2215, 1115, 1115].map(int))
    );
    for impure in ["read_string_int", "write_ints"] {
        experimental_session()
            .fail_compilation(&format!("{source}pure_only({impure})"))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_subscript_whose_contracts_do_not_settle_is_refused() {
    // As a recursive function: each round of the recursion needs `Tr` at the effect that the
    // round before gave, and no implementation applies to it whatever `T` is, so no signature
    // is found, and a written one is accepted.
    let prelude = indoc! { r#"
        struct Pair<A, B>(A, B)
        trait Tr<Self |-> ! Out> { fn tr(x: Self) -> int ! Out; }
        impl<! E> Tr for <Self = Pair<int, (() -> int ! E)> |-> ! Out = E> {
            fn tr(x) { (x.1)() + 1 }
        }
        fn step<T, ! E, O>(x: T, g: () -> int ! E) -> (() -> int ! O)
        where Pair<T, (() -> int ! E)>: Tr<! Out = O> { || tr(Pair(x, g)) }
        fn pure_only(f: () -> int ! ()) -> int { f() }
    "# };
    let bodies = |base: &str| {
        format!(
            "{{
                ref {{
                    let local = if n == 0 {{ {base} }} else {{ slot->[f](x, step(x, g), n - 1) }};
                    yield local
                }}

                mut {{
                    let mut local = if n == 0 {{ {base} }} else {{ slot->[f](x, step(x, g), n - 1) }};
                    yield local;
                    slot = local
                }}
            }}\n"
        )
    };
    experimental_session()
        .fail_compilation(&format!(
            "{prelude}subscript f<T>(slot: &mut int, x: T, g, n: int) -> int {}0",
            bodies("0")
        ))
        .expect_recursive_group_does_not_settle("f", "Pair<T, ");
    let written = "subscript f<T, ! E>(slot: &mut int, x: T, g: () -> int ! E, n: int) -> int\nwhere Pair<T, (() -> int ! E)>: Tr<! Out = E> ";
    let uses = indoc! { r#"
        fn read() -> int {
            let mut slot = 0;
            slot->[f](1, || 10, 3)
        }

        fn write() -> int {
            let mut slot = 0;
            slot->[f](1, || idiv(10, 2), 3) += 1;
            slot
        }

        (pure_only(read), write())
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!("{prelude}{written}{}{uses}", bodies("g()"))),
        expected_tuple([int(13), int(9)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_function_of_the_group_of_a_subscript_reads_it_as_a_field() {
    // The types of a group are known before its effects are inferred, so a function of the
    // group that reads the field of an argument left to infer finds the subscript.
    let value = run_experimental_subscript_source(indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        fn get(x) {
            x.value
        }

        #[private_repr]
        struct Secret<T> {
            raw: T,
            depth: int,
        }

        fn read<T>(secret: Secret<T>) -> int {
            get(secret)
        }

        subscript Secret<T>.value(self) -> int {
            ref {
                let local = if self.depth == 0 {
                    run_a(self.raw)
                } else {
                    read(Secret { raw: self.raw, depth: self.depth - 1 })
                };
                yield local
            }
        }

        fn of_string() -> int { Secret { raw: "ab", depth: 2 }.value }
        fn of_int() -> int { Secret { raw: 7, depth: 2 }.value }
        (of_string(), pure_only(of_int))
    "# });
    assert_val_eq!(value, expected_tuple([int(3), int(7)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_value_captures_hidden_evidence() {
    let value = run_experimental_subscript_source(indoc! { r#"
            subscript cell<T>(slot: &mut T) -> T
            where nothing {
                ref {
                    let local = slot;
                    yield local
                }

                mut {
                    let mut local = slot;
                    yield local;
                    slot = local
                }
            }

            let cell_slot = cell;
            let copied_cell_slot = cell_slot;
            let mut number = 5;
            let before = number->[cell_slot];
            number->[copied_cell_slot] = 7;
            (before, number)
        "# });

    assert_val_eq!(value, expected_tuple([int(5), int(7)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn read_only_subscript_coercions_preserve_argument_variance() {
    for accessor in ["first", "black_box(first)"] {
        let source = format!(
            "subscript first(slot: (int, () -> int ! fallible)) -> int {{
                 ref {{ let result = slot.0; yield result }}
             }}
             fn answer() -> int {{ 42 }}
             fn read_with(accessor) -> (int, int) {{
                 let mut slot = (7, answer);
                 let observed = slot->[accessor];
                 (observed, slot.1())
             }}
             let accessor = {accessor};
             read_with(accessor)"
        );
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple([int(7), int(42)])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_subscript_result_cannot_widen_stored_callback() {
    let source = indoc! { r#"
        fn diverge() { loop {} }
        fn answer() -> int { 42 }
        subscript cell(slot: &mut int) {
            mut {
                let mut callback = diverge;
                yield callback;
                slot = 1;
            }
        }
        fn replace_with(accessor, slot: &mut int) {
            slot->[accessor] = answer;
        }
        let mut slot = 0;
        replace_with(cell, slot);
        slot
    "# };
    let error = experimental_session().fail_compilation(source);
    assert!(matches!(
        error.into_inner(),
        CompilationErrorImpl::TypeMismatch { .. }
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_subscript_result_preserves_callback_effects() {
    let source = indoc! { r#"
        type Pure = () -> int;
        struct Slot(Pure)
        fn answer() -> int { 42 }
        fn fail() -> int { abort() }
        subscript cell(slot: &mut Slot) -> Pure {
            ref mut { slot.0 }
        }
        fn replace_with(accessor, slot: &mut Slot) {
            slot->[accessor] = fail;
        }
        let mut slot = Slot(answer);
        replace_with(cell, slot);
        ()
    "# };
    // This is a typing rejection, not a failure while invoking the callback.
    experimental_session()
        .try_compile(source)
        .expect_err("a mutable result cannot widen stored callback effects")
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_result_widening_can_discard_mutable_access() {
    let source = indoc! { r#"
        type Pure = () -> int;
        type Fallible = () -> int ! fallible;
        struct Slot(Pure)
        fn answer() -> int { 42 }
        subscript cell(slot: &mut Slot) -> Pure {
            ref mut { slot.0 }
        }
        fn read_with(accessor: subscript(&mut _) -> _ ref, slot: &mut Slot) -> Fallible {
            slot->[accessor]
        }
        let mut slot = Slot(answer);
        let callback = read_with(cell, slot);
        callback()
    "# };
    assert_val_eq!(run_experimental_subscript_source(source), int(42));
    let source = indoc! { r#"
        fn diverge() { loop {} }
        subscript cell(slot: &mut int) {
            ref mut {
                let mut callback = diverge;
                slot = 1;
                yield callback
            }
        }
        fn read_with(accessor: subscript(&mut _) -> _ ref, slot: &mut int) -> () -> int {
            slot->[accessor]
        }
        let mut slot = 0;
        let callback = read_with(cell, slot);
        slot
    "# };
    assert_val_eq!(run_experimental_subscript_source(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_subscript_result_replaces_matching_callback_types() {
    for body in [
        "ref mut { slot.0 }",
        "mut { let mut callback = slot.0; yield callback; slot.0 = callback; }",
    ] {
        for accessor in ["cell", "black_box(cell)"] {
            let source = format!(
                "type Pure = () -> int;
                 struct Slot(Pure)
                 fn answer() -> int {{ 42 }}
                 fn replacement() -> int {{ 43 }}
                 subscript cell(slot: &mut Slot) -> Pure {{ {body} }}
                 fn replace_with(accessor, slot: &mut Slot) {{
                     slot->[accessor] = replacement;
                 }}
                 let mut slot = Slot(answer);
                 replace_with({accessor}, slot);
                 (slot.0)()"
            );
            assert_val_eq!(run_experimental_subscript_source(&source), int(43));
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_value_passes_captured_hidden_evidence() {
    let value = run_experimental_subscript_source(indoc! { r#"
            subscript cell<T>(slot: &mut T) -> T
            where nothing {
                ref {
                    let local = slot;
                    yield local
                }

                mut {
                    let mut local = slot;
                    yield local;
                    slot = local
                }
            }

            fn read_with(accessor: subscript(&mut _) -> _ ref) -> int {
                let mut number = 5;
                number->[accessor]
            }

            fn write_with(accessor) -> int {
                let mut number = 5;
                number->[accessor] = 8;
                number
            }

            let accessor = cell;
            (read_with(accessor), write_with(accessor))
        "# });

    assert_val_eq!(value, expected_tuple([int(5), int(8)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_first_class_subscript_in_same_module() {
    let subscript = indoc! { r#"
        subscript cell<T>(value: &mut T) -> T where nothing {
            ref { let local = value; yield local; }
            mut { let mut local = value; yield local; value = local; }
        }
    "# };
    let caller = indoc! { r#"
        fn set<T>(value: &mut T, replacement: T) {
            let accessor = cell;
            let copied = accessor;
            value->[copied] = replacement;
        }
    "# };
    for declarations in [
        format!("{subscript}{caller}"),
        format!("{caller}{subscript}"),
    ] {
        let source = format!(
            "{declarations}
             fn compute() {{
                 let mut number = 1; set(number, 2);
                 let mut text = \"before\"; set(text, \"after\");
                 (number, text)
             }}
             compute()"
        );
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple([int(2), string("after")])
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_subscript_value_hir_captures_hidden_evidence() {
    fn contains_build_subscript_value_with_evidence(arena: &ENodeArena, node: ENodeId) -> bool {
        match &arena[node].kind {
            NodeKind::BuildSubscriptValue(build) if !build.evidence_captures.is_empty() => true,
            _ => crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| contains_build_subscript_value_with_evidence(arena, child)),
        }
    }

    let mut session = experimental_session();
    let module_id = session
        .compile(indoc! { r#"
            subscript cell<T>(slot: &mut T) -> T
            where nothing {
                ref {
                    let local = slot;
                    yield local
                }

                mut {
                    let mut local = slot;
                    yield local;
                    slot = local
                }
            }

            fn use_cell() {
                let cell_slot = cell;
                let mut number = 5;
                number->[cell_slot]
            }
        "# })
        .module_id;
    let module = session.session().expect_fresh_module(module_id);
    let function = module
        .get_function(ustr("use_cell"))
        .expect("use_cell should be compiled");
    let entry = function.get_code_entry().unwrap();

    assert!(
        contains_build_subscript_value_with_evidence(&module.hir_arena, entry),
        "capturing a constrained first-class subscript should build hidden evidence"
    );
}

#[test]
fn generated_structural_projection_hir_captures_open_member_layout() {
    fn inspect_subscripts(arena: &ENodeArena, node: ENodeId, found: &mut Vec<String>) -> bool {
        match &arena[node].kind {
            NodeKind::BuildSubscriptValue(build) if !build.evidence_captures.is_empty() => true,
            NodeKind::BuildSubscriptValue(build) => {
                found.push(format!(
                    "build with {} captures",
                    build.evidence_captures.len()
                ));
                false
            }
            NodeKind::GetSubscript(get) => {
                found.push(format!(
                    "get with {} requirements",
                    get.inst_data.dicts_req.len()
                ));
                false
            }
            _ => crate::harness::hir_child_nodes(arena, node)
                .into_iter()
                .any(|child| inspect_subscripts(arena, child, found)),
        }
    }

    let mut session = TestSession::new();
    let module_id = session
        .compile(indoc! { r#"
            fn get_x<T>(record: T) { record.x }
            fn forward<A>(record: { x: A }) -> A { get_x(record) }
        "# })
        .module_id;
    let module = session.session().expect_fresh_module(module_id);
    let function = module
        .get_function(ustr("forward"))
        .expect("forward should be compiled");
    let entry = function.get_code_entry().expect("forward should have HIR");

    let mut found = Vec::new();
    assert!(
        inspect_subscripts(&module.hir_arena, entry, &mut found),
        "an open structural addressor should close over its member layout evidence: {found:?}; bindings: {:#?}",
        function.evidence_bindings,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_body_error_runs_epilogue_before_propagating() {
    let mut session = experimental_session();
    let source = indoc! { r#"
        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local;
                testing::record_tracked_drop(7)
            }
        }

        fn fail(target: &mut int) { target = [0][1] }
        testing::reset_tracked_drops();
        let mut slot = 5;
        fail(slot->[cell])
    "# };

    assert_eq!(
        session.fail_run(source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_slide_error_unwinds_caller_owned_locals() {
    let mut session = experimental_session();
    session.allow_unsafe();
    let source = indoc! { r#"
        struct Probe(int)

        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(source.0) }
            fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local;
                let ignored = [0][1];
            }
        }

        testing::reset_tracked_drops();
        let owned = Probe(7);
        let mut slot = 5;
        slot->[cell] = 9
    "# };

    assert_eq!(
        session.fail_run(source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_slide_error_cleans_accessor_argument_temporaries() {
    let mut session = experimental_session();
    session.allow_unsafe();
    let source = indoc! { r#"
        struct Probe(int)

        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(source.0) }
            fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
        }

        subscript cell(slot: &mut int, marker: Probe) -> int {
            mut {
                let mut local = slot;
                yield local;
                let ignored = marker;
                let slide_error = [0][1];
            }
        }

        testing::reset_tracked_drops();
        let mut slot = 5;
        slot->[cell](Probe(7)) = 9
    "# };

    assert_eq!(
        session.fail_run(source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_slide_error_during_unwind_poisons_without_outer_semantic_cleanup() {
    let mut session = experimental_session();
    session.allow_unsafe();
    let source = indoc! { r#"
        struct Probe(int)

        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(source.0) }
            fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let mut local = slot;
                yield local;
                slot = local;
                let slide_error = [0][1];
            }
        }

        fn fail(target: &mut int) { target = [0][2] }
        testing::reset_tracked_drops();
        let owned = Probe(7);
        let mut slot = 5;
        fail(slot->[cell])
    "# };

    // The body starts unwinding with index 2, then the accessor slide raises index 1. A second
    // failure during semantic unwind poisons the executor, retaining both causes and skipping
    // all remaining Ferlium cleanup.
    let error = session
        .try_run(source)
        .expect_err("the accessor body and slide must both fail");
    let failure = error
        .failure_during_cleanup()
        .expect("a second source failure during cleanup must be retained structurally");
    assert_eq!(
        failure.initial().kind(),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 2 for length 1".to_string()
        ))
    );
    assert_eq!(
        failure.during_cleanup().kind(),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_prologue_error_skips_epilogue() {
    let mut session = experimental_session();
    let source = indoc! { r#"
        subscript cell(slot: &mut int) -> int {
            mut {
                testing::record_tracked_drop(1);
                let ignored = [0][1];
                let mut local = slot;
                yield local;
                slot = local;
                testing::record_tracked_drop(9)
            }
        }

        testing::reset_tracked_drops();
        let mut slot = 5;
        slot->[cell] = 7
    "# };

    assert_eq!(
        session.fail_run(source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn named_subscript_prologue_error_unwinds_caller_owned_locals() {
    let mut session = experimental_session();
    session.allow_unsafe();
    let source = indoc! { r#"
        struct Probe(int)

        impl Value for Probe {
            fn eq(left: Probe, right: Probe) -> bool { left.0 == right.0 }
            fn to_string(value: Probe) -> string { to_string(value.0) }
            fn hash(value: Probe, state: &mut hasher) { hash(value.0, state) }
            fn clone(source: Probe) -> Probe { Probe(source.0) }
            fn drop(target: &mut Probe) { testing::record_tracked_drop(target.0) }
        }

        subscript cell(slot: &mut int) -> int {
            mut {
                let ignored = [0][1];
                let mut local = slot;
                yield local;
                slot = local
            }
        }

        testing::reset_tracked_drops();
        let owned = Probe(7);
        let mut slot = 5;
        slot->[cell] = 9
    "# };

    assert_eq!(
        session.fail_run(source),
        SourceFailureKind::Aborted(Some(
            "Array access out of bounds: index 1 for length 1".to_string()
        ))
    );
    assert_val_eq!(session.run("testing::tracked_drop_log()"), int(7));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn subscript_yield_inside_nested_block_keeps_outer_epilogue() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript probe(slot: &mut int, log: &mut int) -> int {
            mut {
                log = log + 1;
                {
                    let mut local = slot;
                    yield local;
                    slot = local
                };
                log = log + 10
            }
        }

        let mut slot = 5;
        let mut log = 0;
        slot->[probe](log) += 1;
        (slot, log)
    "# });

    assert_val_eq!(value, expected_tuple([int(6), int(11)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_that_a_type_declares_as_a_subscript_is_a_use_of_that_subscript() {
    // A field of a type that declares a subscript for it is a use of the subscript, with its
    // requirements and its effects, also when the access is typed before its receiver: in a
    // function that is generic in the receiver, in one that calls it, or in a lambda.
    let declarations = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        #[private_repr]
        struct Secret<T> {
            raw: T,
            total: int,
        }

        subscript Secret<T>.value(self) -> int {
            ref {
                let local = run_a(self.raw);
                yield local
            }

            mut {
                let mut local = run_a(self.raw);
                yield local;
                self.total = self.total + local
            }
        }

        fn get(x) { x.value }
        fn add(x, n: int) { x.value += n }
        fn through<U>(secret: Secret<U>) -> int { get(secret) }

        fn of_string() -> int { get(Secret { raw: "ab", total: 0 }) }
        fn of_int() -> int { get(Secret { raw: 7, total: 0 }) }
        fn through_string() -> int { through(Secret { raw: "ab", total: 0 }) }
        fn added_int() -> int {
            let mut secret = Secret { raw: 7, total: 1 };
            add(secret, 5);
            secret.total
        }
        fn added_string() -> int {
            let mut secret = Secret { raw: "abc", total: 1 };
            add(secret, 5);
            secret.total
        }
        fn in_lambda_string() -> int {
            let read = |x| x.value;
            read(Secret { raw: "ab", total: 0 })
        }
        fn in_lambda_int() -> int {
            let mut secret = Secret { raw: 7, total: 1 };
            let bump = |x, n| { x.value += n };
            bump(secret, 5);
            secret.total
        }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}(of_string(), pure_only(of_int), through_string(), pure_only(added_int), added_string(), in_lambda_string(), pure_only(in_lambda_int))"
        )),
        expected_tuple([3, 7, 3, 13, 8, 3, 13].map(int))
    );
    for fallible in [
        "of_string",
        "through_string",
        "added_string",
        "in_lambda_string",
    ] {
        experimental_session()
            .fail_compilation(&format!("{declarations}pure_only({fallible})"))
            .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
    }
    // What the subscript requires is required of the type of the receiver.
    for missing in [
        "get(Secret { raw: 1.5, total: 0 })",
        "through(Secret { raw: 1.5, total: 0 })",
        "{ let read = |x| x.value; read(Secret { raw: 1.5, total: 0 }) }",
    ] {
        experimental_session()
            .fail_compilation(&format!("{declarations}{missing}"))
            .expect_trait_impl_not_found("A", &["Self = float"]);
    }

    // The same for a type whose representation is a tuple.
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Pair(int, int)

        subscript Pair.sum(self) -> int {
            ref {
                let local = self.0 + self.1;
                yield local
            }
        }

        fn get(x) { x.sum }
        fn in_lambda() -> int {
            let read = |x| x.sum;
            read(Pair(3, 4))
        }
        (get(Pair(1, 2)), in_lambda())
    "# });
    assert_val_eq!(value, expected_tuple([int(3), int(7)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_read_inside_the_group_of_its_subscript_is_a_reference_of_the_group() {
    // A function of the group of a subscript reads its field in a lambda, where the access is
    // typed before its receiver: the read is a reference to the subscript as one by name is,
    // with effects of its own, and the function requires what the subscript requires.
    let declarations = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        #[private_repr]
        struct Secret<T> {
            raw: T,
            depth: int,
        }

        fn read<T>(secret: Secret<T>) -> int {
            let field = |x| x.value;
            field(secret)
        }

        subscript Secret<T>.value(self) -> int {
            ref {
                let local = if self.depth == 0 {
                    run_a(self.raw)
                } else {
                    read(Secret { raw: self.raw, depth: self.depth - 1 })
                };
                yield local
            }
        }

        fn of_string() -> int { Secret { raw: "ab", depth: 2 }.value }
        fn of_int() -> int { Secret { raw: 7, depth: 2 }.value }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}(of_string(), pure_only(of_int))"
        )),
        expected_tuple([int(3), int(7)])
    );
    experimental_session()
        .fail_compilation(&format!("{declarations}pure_only(of_string)"))
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());

    // Each access is a reference of the function that makes it: two functions of the group
    // that read the field, one of them twice, each require what the subscript requires,
    // whatever the order of the definitions.
    let prelude = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        #[private_repr]
        struct Secret<T> {
            raw: T,
            depth: int,
        }
    "# };
    let read1 = indoc! { r#"
        fn read1<T>(secret: Secret<T>) -> int {
            let field = |x| x.value;
            field(secret)
        }
    "# };
    let read2 = indoc! { r#"
        fn read2<T>(secret: Secret<T>) -> int {
            let field = |x| x.value;
            let again = |x| x.value;
            field(secret) + again(Secret { raw: secret.raw, depth: 0 })
        }
    "# };
    let subscript = indoc! { r#"
        subscript Secret<T>.value(self) -> int {
            ref {
                let local = if self.depth == 0 {
                    run_a(self.raw)
                } else if self.depth == 1 {
                    read1(Secret { raw: self.raw, depth: 0 })
                } else {
                    read2(Secret { raw: self.raw, depth: self.depth - 1 })
                };
                yield local
            }
        }
    "# };
    for items in [
        [read1, read2, subscript],
        [read2, read1, subscript],
        [subscript, read1, read2],
        [subscript, read2, read1],
        [read1, subscript, read2],
        [read2, subscript, read1],
    ] {
        let items = items.concat();
        assert_val_eq!(
            run_experimental_subscript_source(&format!(
                "{prelude}{items}(read2(Secret {{ raw: \"ab\", depth: 2 }}), pure_only(|| read1(Secret {{ raw: 7, depth: 3 }})))"
            )),
            expected_tuple([int(9), int(21)]),
            "{items}"
        );
        assert!(
            matches!(
                experimental_session()
                    .fail_compilation(&format!(
                        "{prelude}{items}pure_only(|| read1(Secret {{ raw: \"ab\", depth: 3 }}))"
                    ))
                    .into_inner(),
                CompilationErrorImpl::TraitImplOutputEffectsMismatch { .. }
            ),
            "{items}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_declared_field_typed_before_its_receiver_is_an_instance_of_its_subscript() {
    // An access typed before its receiver is an instance of the subscript that the type
    // declares: a generic that the types of the receiver and of the result do not name is an
    // output of what the subscript requires. Here the type of the field is such an output.
    let declarations = indoc! { r#"
        trait Read<Self |-> Out> { fn read(x: Self) -> Out; }
        impl Read for <Self = int |-> Out = string> {
            fn read(x) { "hello" }
        }
        impl Read for <Self = bool |-> Out = int> {
            fn read(x) { 42 }
        }

        #[private_repr]
        struct Box<T>(T)

        subscript Box<T>.value(self) -> _ {
            ref {
                let local = read(self.0);
                yield local
            }
        }

        fn get(x) { x.value }
        fn through(b) { get(b) }
        fn generic<T, O>(b: Box<T>) -> O where T: Read<Out = O> {
            let field = |x| x.value;
            field(b)
        }
        fn in_lambdas() {
            let of_int = |x| x.value;
            let of_bool = |x| x.value;
            (of_int(Box(4)), of_bool(Box(true)))
        }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}(in_lambdas(), get(Box(4)), get(Box(true)), generic(Box(4)), generic(Box(true)), through(Box(4)))"
        )),
        expected_tuple([
            expected_tuple([string("hello"), int(42)]),
            string("hello"),
            int(42),
            string("hello"),
            int(42),
            string("hello"),
        ])
    );
    experimental_session()
        .fail_compilation(&format!(
            "{declarations}{{ let field = |x| x.value; field(Box(1.5)) }}"
        ))
        .expect_trait_impl_not_found("Read", &["Self = float"]);

    // An effect that only what the subscript requires names is an output too: here the
    // effect of the callback that the body gives to `use_it`.
    let declarations = indoc! { r#"
        trait Run<Self |-> ! E> { fn run(x: Self) -> int ! E; }
        impl Run for <Self = string |-> ! E = fallible> {
            fn run(x) { idiv(6, string_len(x)) }
        }
        impl Run for <Self = int |-> ! E = ()> {
            fn run(x) { x }
        }
        trait Use<Self |-> ! F> { fn use_it(x: Self) -> int ! F; }
        struct Pair<T, U>(T, U)
        impl<T, ! E> Use for <Self = Pair<T, (() -> int ! E)> |-> ! F = E>
        where T: Run<! E = E> {
            fn use_it(x) { x.1() }
        }
        fn pure_only(f: () -> int ! ()) -> int { f() }

        #[private_repr]
        struct Box<T>(T)

        subscript Box<T>.value(self) -> int {
            ref {
                let callback = || run(self.0);
                let local = use_it(Pair(self.0, callback));
                yield local
            }
        }

        fn of_string() -> int {
            let field = |x| x.value;
            field(Box("ab"))
        }
        fn of_int() -> int {
            let field = |x| x.value;
            field(Box(7))
        }
        fn generic<T, ! E>(b: Box<T>) -> int where T: Run<! E = E> {
            let field = |x| x.value;
            field(b)
        }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}(of_string(), pure_only(of_int), generic(Box(\"ab\")), pure_only(|| generic(Box(7))))"
        )),
        expected_tuple([3, 7, 3, 7].map(int))
    );
    experimental_session()
        .fail_compilation(&format!("{declarations}pure_only(of_string)"))
        .expect_invalid_effect_inclusion(effect(PrimitiveEffect::Fallible), no_effects());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_declared_field_is_the_same_whenever_its_receiver_is_known() {
    // An access typed before its receiver follows the rule of one typed after it: the
    // subscript that the type declares for the field, for a type that stores fields and for
    // one that stores none.
    let value = run_experimental_subscript_source(indoc! { r#"
        #[private_repr]
        struct Secret {
            raw: int,
        }

        subscript Secret.value(self) -> int {
            ref {
                let local = self.raw + 1;
                yield local
            }

            mut {
                let mut local = self.raw + 1;
                yield local;
                self.raw = local * 10
            }
        }

        fn get(x) { x.value }
        fn set(x: &mut _) { x.value = 7 }

        fn all() -> (int, int, int, int) {
            let mut secret = Secret { raw: 4 };
            let before = get(secret);
            set(secret);
            let read = |x| x.value;
            (before, read(secret), get(secret), secret.value)
        }
        all()
    "# });
    assert_val_eq!(value, expected_tuple([5, 71, 71, 71].map(int)));

    let value = run_experimental_subscript_source(indoc! { r#"
        enum Choice {
            Default,
            Given(int),
        }

        subscript Choice.value(self) -> int {
            ref {
                let local = match self {
                    Default => 7,
                    Given(n) => n,
                };
                yield local
            }
        }

        fn get(x) { x.value }

        fn all() -> (int, int, int) {
            let read = |x| x.value;
            (read(Choice::Given(3)), get(Choice::Default), Choice::Given(1).value)
        }
        all()
    "# });
    assert_val_eq!(value, expected_tuple([3, 7, 1].map(int)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_that_reads_a_declared_field_requires_what_its_subscript_requires() {
    // An implementation for any type that has the field applies to a type that declares it
    // as a subscript when what the subscript requires holds, effects included.
    let declarations = indoc! { r#"
        trait A<Self |-> ! E> { fn run_a(x: Self) -> int ! E; }
        impl A for <Self = string |-> ! E = fallible> {
            fn run_a(x) { idiv(6, string_len(x)) }
        }
        impl A for <Self = int |-> ! E = ()> {
            fn run_a(x) { x }
        }

        #[private_repr]
        struct Secret<T> {
            raw: T,
        }

        subscript Secret<T>.value(self) -> int {
            ref {
                let local = run_a(self.raw);
                yield local
            }
        }

        trait Show<Self> { fn show(x: Self) -> int; }
        struct Wrapper<T>(T)
        impl<T> Show for Wrapper<T> {
            fn show(x) { x.0.value }
        }

        fn generic<T>(x: T) -> int { show(Wrapper(Secret { raw: x })) }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}(show(Wrapper(Secret {{ raw: 7 }})), generic(5))"
        )),
        expected_tuple([int(7), int(5)])
    );
    for missing in ["show(Wrapper(Secret { raw: 1.5 }))", "generic(1.5)"] {
        experimental_session()
            .fail_compilation(&format!("{declarations}{missing}"))
            .expect_trait_impl_not_found("Show", &["Self = Wrapper<Secret<float>>"]);
    }
    // `show` is pure, and reading the field of a `Secret<string>` is not.
    assert!(matches!(
        experimental_session()
            .fail_compilation(&format!(
                "{declarations}show(Wrapper(Secret {{ raw: \"ab\" }}))"
            ))
            .into_inner(),
        CompilationErrorImpl::TraitImplEffectsMismatch { .. }
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_declared_field_of_a_generic_receiver_keeps_the_instance_of_its_use() {
    // What the subscript requires of a generic of the function that reads the field is given
    // to that function, and an output of it is known from there only: here `Out`, which the
    // types of the access do not name. The use keeps the instance that inference made.
    let declarations = |body: &str| {
        formatdoc! { r#"
            trait Read<Self |-> Out> {{ fn read(x: Self) -> Out; }}
            impl Read for <Self = int |-> Out = string> {{
                fn read(x) {{ "hello" }}
            }}
            impl Read for <Self = bool |-> Out = int> {{
                fn read(x) {{ 42 }}
            }}

            #[private_repr]
            struct Box<T>(T)

            subscript Box<T>.value(self) -> string {{
                ref {{
                    let local = to_string(read(self.0));
                    yield local
                }}
            }}

            fn get(x) {{ x.value }}

            fn generic<T>(b: Box<T>) -> string {{
                {body}
            }}

            (generic(Box(4)), generic(Box(true)))
        "# }
    };
    for body in [
        "b.value",
        "let field = |x| x.value; field(b)",
        "get(b)",
        "let field = |x| x.value; let twice = |x| field(x); twice(b)",
    ] {
        assert_val_eq!(
            run_experimental_subscript_source(&declarations(body)),
            expected_tuple([string("hello"), string("42")]),
            "{body}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_declared_field_of_a_generic_receiver_requires_and_writes_as_a_use_by_name() {
    // A subscript that reads a declared field of its generic requires what that field
    // requires, and so on: each use keeps its instance, also the one that another use makes.
    let nested = |body: &str| {
        formatdoc! { r#"
            trait Read<Self |-> Out> {{ fn read(x: Self) -> Out; }}
            impl Read for <Self = int |-> Out = string> {{
                fn read(x) {{ "hello" }}
            }}
            impl Read for <Self = bool |-> Out = int> {{
                fn read(x) {{ 42 }}
            }}

            #[private_repr]
            struct Box<T>(T)
            subscript Box<T>.value(self) -> string {{
                ref {{
                    let local = to_string(read(self.0));
                    yield local
                }}
            }}

            #[private_repr]
            struct Outer<T>(T)
            subscript Outer<T>.value(self) -> string {{
                ref {{
                    let local = string_concat("<", self.0.value);
                    yield local
                }}
            }}

            fn get(x) {{ x.value }}

            {body}

            (generic(Outer(Box(4))), generic(Outer(Box(true))))
        "# }
    };
    for body in [
        "fn generic<U>(o: Outer<Box<U>>) -> string { o.value }",
        "fn generic<U>(o: Outer<Box<U>>) -> string { let field = |x| x.value; field(o) }",
        "fn generic<U>(o: Outer<Box<U>>) -> string { get(o) }",
        "fn generic<U>(o: Outer<U>) -> string { let field = |x| x.value; field(o) }",
    ] {
        assert_val_eq!(
            run_experimental_subscript_source(&nested(body)),
            expected_tuple([string("<hello"), string("<42")]),
            "{body}"
        );
    }

    // The body that writes requires `Scale` of the generic of the function.
    let value = run_experimental_subscript_source(indoc! { r#"
        trait Scale<Self> { fn scale(x: Self) -> int; }
        impl Scale for int {
            fn scale(x) { 10 }
        }
        impl Scale for bool {
            fn scale(x) { 100 }
        }

        #[private_repr]
        struct Cell<T> {
            raw: int,
            tag: T,
        }

        subscript Cell<T>.value(self) -> int {
            ref {
                let local = self.raw;
                yield local
            }

            mut {
                let mut local = self.raw;
                yield local;
                self.raw = local * scale(self.tag)
            }
        }

        fn set(x: &mut _) { x.value = 7 }

        fn generic<T>(tag: T) -> (int, int) {
            let mut cell = Cell { raw: 1, tag };
            let before = cell.value;
            set(cell);
            let read = |x| x.value;
            (before, read(cell))
        }

        (generic(1), generic(true))
    "# });
    assert_val_eq!(
        value,
        expected_tuple([
            expected_tuple([int(1), int(70)]),
            expected_tuple([int(1), int(700)]),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_outputs_the_type_of_a_declared_field() {
    // The type of the field is here an output of what its subscript requires, known once
    // that is solved: the output of the implementation follows it.
    let declarations = indoc! { r#"
        trait Read<Self |-> Out> { fn read(x: Self) -> Out; }
        impl Read for <Self = int |-> Out = string> {
            fn read(x) { "hello" }
        }
        impl Read for <Self = bool |-> Out = (int) -> int> {
            fn read(x) {
                |y| if x {
                    y
                } else {
                    0 - y
                }
            }
        }

        #[private_repr]
        struct Box<T>(T)

        subscript Box<T>.value(self) -> _ {
            ref {
                let local = read(self.0);
                yield local
            }
        }

        struct Wrapper<T>(T)
        trait Get<Self |-> R> { fn get(x: Self) -> R; }
        impl<T, R> Get for <Self = Wrapper<T> |-> R = R> {
            fn get(x) { x.0.value }
        }

        fn of_int() -> string { get(Wrapper(Box(4))) }
        fn of_bool() -> int { get(Wrapper(Box(false)))(3) }
        fn generic(x) { get(Wrapper(Box(x))) }
        fn applied(w) { get(w)(3) }
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(&format!(
            "{declarations}to_string((of_int(), of_bool(), generic(5), generic(true)(2), \
             applied(Wrapper(Box(false)))))"
        )),
        string("(hello, -3, hello, 2, -3)")
    );
    experimental_session()
        .fail_compilation(&format!("{declarations}get(Wrapper(Box(1.5)))"))
        .expect_trait_impl_not_found("Get", &["Self = Wrapper<Box<float>>"]);
}

/// A field whose receiver's type is not yet known is as mutable as its receiver, as a structural
/// field is: writing it needs a mutable receiver.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writing_a_field_of_a_member_needs_a_mutable_receiver() {
    let mut session = TestSession::new();
    let declarations = indoc! { r#"
        struct C { v: int }
        fn make() -> (C, int) { (C { v: 1 }, 2) }
        fn id(x) { x }
    "# };
    // The error names the receiver when its type is not known yet, and the whole place when it is.
    for (body, receiver) in [
        ("let p = id(make()); p.0.v = 5; p.0.v", "p.0"),
        ("id(make()).0.v = 5; 0", "id(make()).0"),
        ("let p = make(); p.0.v = 5; p.0.v", "p.0.v"),
        ("make().0.v = 5; 0", "make().0.v"),
    ] {
        let source = format!("{declarations}fn f() -> int {{ {body} }}\nf()");
        let error = session.fail_compilation(&source);
        let (source_span, _, what, ..) = error.as_mutability_must_be().unwrap();
        assert_eq!(*what, MutabilityMustBeWhat::Mutable);
        assert_eq!(&source[source_span.as_range()], receiver);
    }
    session
        .fail_compilation(&format!(
            "{declarations}fn f(p: (C, int)) -> int {{ p.0.v = 5; 0 }}\nf(make())"
        ))
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    // A parameter written this way is inferred mutable, so the caller's value changes.
    let source = format!(
        "{declarations}fn set(p) {{ p.0.v = 5 }}\nfn f() -> int {{ let mut q = make(); set(q); q.0.v }}\nf()"
    );
    assert_val_eq!(session.run(&source), int(5));
    let source = format!(
        "{declarations}fn set(p) {{ p.0.v = 5 }}\nfn f() -> int {{ let q = make(); set(q); q.0.v }}\nf()"
    );
    session
        .fail_compilation(&source)
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

/// The same holds through an accessor's mutable member, whose code after its yield sees the
/// write.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_accessor_of_a_member_sees_the_write() {
    let mut session = TestSession::new();
    let declarations = indoc! { r#"
        struct C { v: int }
        subscript C.checked(self) -> int {
            mut {
                let mut x = 3;
                yield x;
                let d = idiv(1, x);
            }
        }
        fn make() -> (C, int) { (C { v: 1 }, 2) }
    "# };
    assert_eq!(
        session.fail_run(&format!(
            "{declarations}fn f() -> int {{ let mut p = make(); p.0.checked = 0; 7 }}\nf()"
        )),
        SourceFailureKind::DivisionByZero
    );
    session
        .fail_compilation(&format!(
            "{declarations}fn f() -> int {{ make().0.checked = 0; 7 }}\nf()"
        ))
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
}

/// A temporary given to a member that returns a place within it lives until that place is read,
/// wherever the read is written, and as long as the call that takes the place.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_temporary_lives_until_the_place_within_it_is_used() {
    let declarations = indoc! { r#"
        subscript head(x: &access [int]) -> int { ref mut { return x[0] } }
        subscript text(x: &access [string]) -> string { ref mut { return x[0] } }
        subscript inner(x: &access [[int]]) -> [int] { ref mut { return x[0] } }
        subscript function(x: &access [(int) -> int]) -> (int) -> int { ref mut { return x[0] } }
        subscript group(x: &access [[(int) -> int]]) -> [(int) -> int] { ref mut { return x[0] } }
        subscript yielded(x: &access [string]) -> string { ref { let local = x[0]; yield local } }
        struct Named { name: string }
        fn ints() -> [int] { [1, 2] }
        fn texts() -> [string] { ["b", "c"] }
        fn nested() -> [[int]] { [[1, 2], [3]] }
        fn functions(k: int) -> [(int) -> int] { [|x| x + k, |x| x * k] }
        fn groups(k: int) -> [[(int) -> int]] { [[|x| x + k, |x| x * k], [|x| x - k]] }
        fn three(a: string, b: string, c: string) -> string { string_concat(a, string_concat(b, c)) }
    "# };
    for (use_, expected) in [
        ("let xs = [10, 20, 30]; xs[ints()->[head]]", "20"),
        ("let xs = [10, 20, 30]; xs[xs[ints()->[head]] - 19]", "20"),
        ("let xs = [10, 20, 30]; xs[nested()->[inner]->[head]]", "20"),
        ("let xs = [10, 20, 30]; xs[nested()->[inner][1]]", "30"),
        ("let a = 1; match a { 1 => ints()->[head], _ => 0 }", "1"),
        (
            "let a = 1; match a { 1 => texts()->[text], _ => \"z\" }",
            "\"b\"",
        ),
        ("let f = |x| texts()->[text]; f(1)", "\"b\""),
        ("Named { name: texts()->[text] }.name", "\"b\""),
        (
            "fn early(a: int) -> string { if a == 1 { return texts()->[text] }; \"z\" } early(1)",
            "\"b\"",
        ),
        ("(functions(2)->[function])(3)", "5"),
        ("(functions(2)->[function])(ints()->[head])", "3"),
        // The function and an earlier argument are read before a later argument writes.
        (
            "let mut k = 2; (groups(k)->[group]->[function])({ k = 5; k })",
            "7",
        ),
        (
            "let mut ss = texts(); three(ss[ints()->[head]], texts()->[yielded], { ss[1] = \"z\"; \"!\" })",
            "\"cb!\"",
        ),
    ] {
        let mut session = experimental_session();
        let value = session.run_value(&format!("{declarations}{use_}"));
        assert_eq!(
            session.value_to_inspect_text(value.module_id, value.value, value.ty),
            expected,
            "{use_}"
        );
    }
}

/// A projection subscript on a temporary keeps the temporary while a call reads the place it
/// gives, also when that place is reached through another accessor.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_projection_subscript_on_a_temporary_keeps_it_for_the_call() {
    let mut session = TestSession::new();
    let declarations = indoc! { r#"
        struct Inner { b: string }
        struct Outer { inner: Inner }
        struct Box { item: Outer }
        subscript Box.view(self) -> Outer { ref { self.item } }
        fn make() -> Box { Box { item: Outer { inner: Inner { b: "hello" } } } }
        struct Label { s: string }
        subscript Label.text(self) -> string { ref { self.s } }
        fn label() -> Label { Label { s: "hello" } }
        fn id(s: string) -> string { s }
        fn inner_len(o: Outer) -> int { len(o.inner.b) }
        fn both(x: string, y: string) -> int { len(x) + len(y) }
    "# };
    for (call, expected) in [
        ("len(make().view.inner.b)", 5),
        ("len(label().text)", 5),
        ("inner_len(make().view)", 5),
        ("both(label().text, make().view.inner.b)", 10),
    ] {
        assert_val_eq!(session.run(&format!("{declarations}{call}")), int(expected));
    }
    assert_val_eq!(
        session.run(&format!("{declarations}id(label().text)")),
        string("hello")
    );
}

/// A temporary that needs no drop, given to a member that returns a place within it, is kept
/// as long as that place is used.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_plain_temporary_lives_as_long_as_the_place_within_it() {
    let declarations = indoc! { r#"
        subscript first(x: &access (int, int)) -> int {
            ref mut {
                return x.0
            }
        }
        fn make(a: int) -> (int, int) {
            (a, 4)
        }
        fn id(v: int) -> int {
            v
        }
    "# };
    for (use_, expected) in [
        ("(3, 4)->[first]", 3),
        ("(3, 4)->[first] + make(5)->[first]", 8),
        ("id((3, 4)->[first])", 3),
        ("let f = |v| v; f(make(6)->[first])", 6),
        ("let mut a = [0]; a[0] = (7, 8)->[first]; a[0]", 7),
    ] {
        assert_val_eq!(
            experimental_session().run(&format!("{declarations}{use_}")),
            int(expected)
        );
    }
}

/// The accessor fails before it yields: what its call was given is dropped all the same.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_accessor_failing_before_its_yield_drops_its_arguments() {
    let error = experimental_session().fail_run(indoc! {r#"
        subscript cell(slot: &mut int, f: (int) -> int, n: int) -> int {
            ref {
                let local = f(n);
                yield local
            }
        }
        fn main() -> int {
            let mut slot = 1;
            slot->[cell](|z| idiv(1, z), 0)
        }
        main()
    "#});
    assert_eq!(error, SourceFailureKind::DivisionByZero);
}

/// A probe whose drops the tests count, as `testing::tracked_drop_log` shows them.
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

/// What an accessor's call was given is dropped once on every backend when the call fails before
/// the accessor yields, whether a later argument fails or the accessor's prologue does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failure_before_an_accessor_yields_drops_what_its_call_was_given() {
    for (prologue, call) in [
        ("let local = n;", "slot->[cell](Probe(7), idiv(1, x))"),
        ("let local = idiv(1, n);", "slot->[cell](Probe(7), x)"),
    ] {
        let source = formatdoc! { r#"
            {PROBE}
            subscript cell(slot: &mut int, probe: Probe, n: int) -> int {{
                ref {{
                    {prologue}
                    yield local
                }}
            }}

            testing::reset_tracked_drops();
            let x = 0;
            let mut slot = 1;
            {call}
        "# };
        for mode in RunMode::ALL {
            let mut session = experimental_session();
            session.allow_unsafe();
            session.run_modes([mode]);
            assert_eq!(
                session.fail_run(&source),
                SourceFailureKind::DivisionByZero,
                "{mode:?}: {call}"
            );
            assert_val_eq!(
                session.run("testing::tracked_drop_log()"),
                int(7),
                "{mode:?}: {call}"
            );
        }
    }
}

/// A failure escaping an accessor that cannot fail, which only `effects_unsafe` allows, before or
/// after its yield, is an effect violation: it poisons execution, and nothing of the caller is
/// dropped, on every backend.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failure_escaping_an_infallible_accessor_is_an_effect_violation() {
    // A member that serves reads does nothing after its `yield`, so the failure after it is that
    // of a member that writes.
    for (kind, member, access) in [
        (
            "ref",
            "let local = effects_unsafe { idiv(1, slot) };\n        yield local",
            "slot->[cell](Probe(7)) + fallible",
        ),
        (
            "mut",
            "let mut local = slot;\n        yield local;\n        let ignored = effects_unsafe { idiv(1, slot) };",
            "slot->[cell](Probe(7)) += fallible; slot",
        ),
    ] {
        let source = formatdoc! { r#"
            {PROBE}
            subscript cell(slot: &mut int, probe: Probe) -> int {{
                {kind} {{
                    {member}
                }}
            }}

            fn main(x: int) -> int {{
                let mut slot = 0;
                let fallible = idiv(1, x);
                {access}
            }}

            testing::reset_tracked_drops();
            main(1)
        "# };
        for mode in RunMode::ALL {
            let mut session = experimental_session();
            session.allow_unsafe();
            session.run_modes([mode]);
            let error = session.try_run(&source).expect_err("the division fails");
            assert_eq!(
                error.kind(),
                RuntimeErrorKind::EffectViolation,
                "{mode:?}: {member}"
            );
            assert_val_eq!(
                session.run("testing::tracked_drop_log()"),
                int(0),
                "{mode:?}: {member}"
            );
        }
    }
}

/// An accessor generic in its effects but used at a pure instantiation cannot fail there: a
/// failure within its `effects_unsafe`, before or after its yield, is an effect violation, and
/// nothing of the caller is dropped, on every backend.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failure_in_a_pure_instantiation_of_an_effect_generic_accessor_is_an_effect_violation() {
    for (kind, member, access) in [
        (
            "ref",
            "let local = f(slot);\n        let checked = effects_unsafe { idiv(1, local) };\n        yield checked",
            "slot->[cell](Probe(7), |z| z) + fallible",
        ),
        (
            "mut",
            "let mut local = f(slot);\n        yield local;\n        let ignored = effects_unsafe { idiv(1, slot) };",
            "slot->[cell](Probe(7), |z| z) += fallible; slot",
        ),
    ] {
        let source = formatdoc! { r#"
            {PROBE}
            subscript cell<! E>(slot: &mut int, probe: Probe, f: (int) -> int ! E) -> int {{
                {kind} {{
                    {member}
                }}
            }}

            fn main(x: int) -> int {{
                let mut slot = 0;
                let held = Probe(1);
                let fallible = idiv(1, x);
                {access}
            }}

            testing::reset_tracked_drops();
            main(1)
        "# };
        for mode in RunMode::ALL {
            let mut session = experimental_session();
            session.allow_unsafe();
            session.run_modes([mode]);
            let error = session.try_run(&source).expect_err("the division fails");
            assert_eq!(
                error.kind(),
                RuntimeErrorKind::EffectViolation,
                "{mode:?}: {member}"
            );
            assert_val_eq!(
                session.run("testing::tracked_drop_log()"),
                int(0),
                "{mode:?}: {member}"
            );
        }
    }
}

/// A failure within `effects_unsafe` is an effect violation even while an earlier failure unwinds,
/// here an index out of bounds in the code using the yielded place, which resumes the accessor. The
/// violation keeps the failure it interrupted, with the callers above, here `outer`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failure_within_effects_unsafe_during_an_unwind_is_an_effect_violation() {
    let source = indoc! { r#"
        subscript cell(slot: &mut [int], divisor: int) -> [int] {
            mut {
                let mut local = slot;
                yield local;
                let ignored = effects_unsafe { idiv(1, divisor) };
            }
        }

        fn main() -> int {
            let mut values = [1];
            values->[cell](0)[1] = 2;
            0
        }

        fn outer() -> int {
            main()
        }

        outer()
    "# };
    for mode in RunMode::ALL {
        let mut session = experimental_session();
        session.allow_unsafe();
        session.run_modes([mode]);
        let error = session.try_run(source).expect_err("the division fails");
        assert_eq!(error.kind(), RuntimeErrorKind::EffectViolation, "{mode:?}");
        let violation = error.effect_violation().expect("an effect violation");
        assert_eq!(
            violation.kind(),
            SourceFailureKind::DivisionByZero,
            "{mode:?}"
        );
        // The index out of bounds whose unwind resumed the accessor is kept.
        let interrupted = violation
            .interrupted_source_failure()
            .expect("the interrupted failure");
        assert!(
            matches!(interrupted.kind(), SourceFailureKind::Aborted(_)),
            "{mode:?}: {interrupted:?}"
        );
        // The callers above the point where the two failures met belong to both: `outer`'s call
        // of `main`, and the call of `outer`. Only HIR gives a poisoning error its callers' frames.
        if matches!(mode, RunMode::Hir) {
            let calls = [
                source.find("    main()").unwrap() + 4,
                source.rfind("outer()").unwrap(),
            ];
            for trace in [interrupted.backtrace(), violation.failure().backtrace()] {
                let sites: Vec<_> = trace
                    .iter()
                    .map(|frame| frame.call_site().start_usize())
                    .collect();
                for call in calls {
                    assert!(sites.contains(&call), "{sites:?} lacks the call at {call}");
                }
            }
        }
    }
}

/// A subscript whose `where` clause implies a requirement performs that requirement's effect, as a
/// function does: here the `NextEffect` of the iterator that `Tagged` implies.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_performs_the_effect_of_an_implied_requirement() {
    let error = experimental_session().fail_run(indoc! { r#"
        struct Div { n: int }

        impl Iterator for Div {
            fn next(it: &mut Div) -> Option<int> {
                it.n = it.n - 1;
                Some(idiv(1, it.n))
            }
        }

        trait Tagged<Self> where Self: Iterator<Item = int> {}

        impl Tagged for Div {}

        subscript pulled<I>(it: &mut I) -> Option<int> where I: Tagged {
            ref {
                let local = next(it);
                yield local
            }
        }

        let mut div = Div { n: 1 };
        div->[pulled]
    "# });
    assert_eq!(error, SourceFailureKind::DivisionByZero);
}

/// A late projection must reveal its requirements before inference chooses
/// the effect of `m`. The implementation of `Src` makes the pure bound apply.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_implies_effect_bounds_even_when_resolved_late() {
    for receiver in ["b", "id(b)"] {
        let src = formatdoc! {"
            struct W<A, B>(A, B)
            trait T<Self |-> ! O> {{ fn m(x: Self) -> int ! O; }}
            trait Src<Self |-> Out> {{ fn so(x: Self) -> Out; }}
            trait P<Self |-> M> where Self: Src<Out = M>, W<Self, M>: T<! O = ()> {{}}
            impl<X> Src for <Self = [X] |-> Out = int> {{ fn so(x: [X]) -> int {{ 1 }} }}
            #[private_repr]
            struct Box<A>(A, int)
            subscript Box<A>.n(self) -> int where A: P<M = _> {{ ref {{ self.1 }} }}
            fn id<A>(x: A) -> A {{ x }}
            fn test<A>(x: [A], n: int, b: Box<[A]>) -> int where W<[A], int>: T<! O = fallible>, .. {{
                m(W(x, n)) + {receiver}.n
            }}
            0
        "};
        let test = signature(&mut experimental_session(), &src, "test");
        assert!(test.contains("-> int where"), "{src}: {test}");
        assert!(test.contains("M = int>"), "{src}: {test}");
    }
}

/// As a recursive call does: the inner access instantiates `E1` with `fallible`, not with the
/// caller's own `E1`, whether the subscript is named or held in a value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_recursive_subscript_with_a_callback_of_other_effects_keeps_them() {
    for access in [
        "slot->[cell](|z| idiv(1, z), n - 1)",
        "{ let accessor = cell; slot->[accessor](|z| idiv(1, z), n - 1) }",
    ] {
        let error = experimental_session().fail_run(&formatdoc! {r#"
            subscript cell<! E1>(slot: &mut int, f1: (int) -> int ! E1, n: int) -> int {{
                ref {{
                    let local = if n > 0 {{
                        let a = {access};
                        let b = slot->[cell](f1, n - 1);
                        a + b
                    }} else {{
                        f1(n)
                    }};
                    yield local
                }}
            }}
            fn main() -> int {{
                let mut slot = 1;
                slot->[cell](|z| z + 2, 2)
            }}
            main()
        "#});
        assert_eq!(error, SourceFailureKind::DivisionByZero, "{access}");
    }
}

/// A subscript value of a recursive group keeps the effects of its use, when it leaves the group
/// for a generic function and when the group joins a function and a subscript.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_value_of_a_recursive_group_keeps_the_effects_of_its_use() {
    let escaping = indoc! {r#"
        fn through(slot: &mut int, s: subscript(&mut _, _, _) -> _ ref, f, n: int) -> int {
            slot->[s](f, n)
        }
        subscript cell<! E1>(slot: &mut int, f1: (int) -> int ! E1, n: int) -> int {
            ref {
                let local = if n > 0 {
                    let a = through(slot, cell, |z| idiv(1, z), n - 1);
                    let b = slot->[cell](f1, n - 1);
                    a + b
                } else {
                    f1(n)
                };
                yield local
            }
        }
    "#};
    let mutual = indoc! {r#"
        subscript cell<! E1>(slot: &mut int, f1: (int) -> int ! E1, n: int) -> int {
            ref { let local = go(slot, f1, n); yield local }
        }
        fn go(slot: &mut int, f1, n: int) -> int {
            if n > 0 {
                let a = { let s = cell; slot->[s](|z| idiv(1, z), n - 1) };
                let b = slot->[cell](f1, n - 1);
                a + b
            } else {
                f1(n)
            }
        }
    "#};
    for (name, definitions) in [("escaping", escaping), ("mutual", mutual)] {
        let error = experimental_session().fail_run(&formatdoc! {r#"
            {definitions}
            fn main() -> int {{
                let mut slot = 1;
                slot->[cell](|z| z + 2, 2)
            }}
            main()
        "#});
        assert_eq!(error, SourceFailureKind::DivisionByZero, "{name}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_local_bound_to_a_subscript_typed_field_is_a_subscript() {
    // The field of a known type has its declared type as soon as it is read, so the local that
    // holds it can be used as a subscript without an annotation.
    let prelude = indoc! {r#"
        type Writer = subscript(&mut int) -> int mut;
        subscript cell(value: &mut int) -> int { mut { value } }
    "#};
    for (name, definitions, params_ty, field, params) in [
        (
            "record struct",
            "struct Params { target: Writer }",
            "Params",
            "params.target",
            "Params { target: cell }",
        ),
        (
            "tuple struct",
            "struct Params(Writer)",
            "Params",
            "params.0",
            "Params(cell)",
        ),
        (
            "generic struct",
            "struct Params<T> { target: T }",
            "Params<Writer>",
            "params.target",
            "Params { target: cell }",
        ),
        (
            "nested structs",
            "struct Inner { target: Writer }\nstruct Params { inner: Inner }",
            "Params",
            "params.inner.target",
            "Params { inner: Inner { target: cell } }",
        ),
        (
            "record",
            "",
            "{ target: Writer }",
            "params.target",
            "{ target: cell }",
        ),
        ("tuple", "", "(Writer, int)", "params.0", "(cell, 1)"),
    ] {
        let source = formatdoc! {r#"
            {prelude}
            {definitions}
            fn bump(value: &mut int, params: {params_ty}) {{
                let target = {field};
                value->[target] += 1
            }}
            let mut value = 0;
            bump(value, {params});
            value
        "#};
        assert_val_eq!(run_experimental_subscript_source(&source), int(1), "{name}");
    }
}

/// An element of which the access is known only once types are solved is read and written as
/// one of which it is known at once.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_array_element_is_accessed_as_its_use_turns_out() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            "let mut a = [1, 2];
             let f = |v| { v += 5; };
             let g = |v| v;
             f(a[0]);
             let before = g(a[0]);
             f(a[1]);
             before * 100 + a[0] * 10 + a[1]"
        ),
        int(667)
    );
    assert_val_eq!(
        session.run(
            "let mut a = [1, 2];
             let swap_them = |x, y| { let t = x; x = y; y = t; };
             swap_them(a[0], a[1]);
             a[0] * 10 + a[1]"
        ),
        int(21)
    );
    session
        .fail_compilation("fn r(a: [int]) { let f = |v| { v += 5; }; f(a[0]) }")
        .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    session
        .fail_compilation(
            "fn r(a: &mut [int]) {
                 let swap_them = |x, y| { let t = x; x = y; y = t; };
                 swap_them(a[0], a[0])
             }",
        )
        .expect_mutable_paths_overlap();
}

/// An element of a temporary array lives as long as the call that receives it, also where the
/// access is known only once types are solved, and through a subscript value.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_element_of_a_temporary_array_lives_through_the_call_that_receives_it() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("let f = |v| v; f([1, 2][0])"), int(1));
    assert_val_eq!(
        session.run(
            "fn make() -> [int] { [5, 6] }
             let f = |v| v;
             f(make()[-1]) * 10 + f([[1, 2], [3]][0][1])"
        ),
        int(62)
    );
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript at<A>(xs: &access [A], i: int) -> A {
            ref mut { return xs[i] }
        }
        fn make() -> [int] { [5, 6] }
        fn g(v: int) -> int { v }
        let s = if true { at } else { at };
        let t = if true { at } else { at };
        let f = |v| v;
        f([1, 2]->[s](0)) * 100 + g(make()->[s](1)) * 10 + f([[1, 2], [3]]->[t](0)->[s](1))
    "# });
    assert_val_eq!(value, int(162));
}

/// A direct call of a member takes the instantiation of the subscript, whose quantifiers are
/// in the order of the members' ones whatever the order in which its type mentions them.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_member_called_directly_takes_the_instantiation_of_its_subscript() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript first<A, B>(x: &access (B, A)) -> B {
            ref mut { return x.0 }
        }
        fn read(x: (int, bool)) -> int { let f = |v| v; f(x->[first]) }
        fn read_generic<A, B>(x: (A, B)) -> A { let f = |v| v; f(x->[first]) }
        fn bump(x: (int, bool)) -> int {
            let mut y = x;
            let f = |v| { v += 1; };
            f(y->[first]);
            y->[first]
        }
        read((17, true)) * 100 + read_generic((3, "a")) * 10 + bump((1, false))
    "# });
    assert_val_eq!(value, int(1732));
}

/// A subscript named where it is written keeps the indices of its arguments apart in an
/// assignment, also through a local whose subscript is known only once types are solved.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_assignment_through_a_named_subscript_keeps_its_indices_apart() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript pick(a: &mut [int], i: &mut int, j: &mut int) -> int {
            mut { return a[i + j] }
        }
        let p = if true { pick } else { pick };
        let mut a = [1, 2, 3, 4];
        let mut b = [1, 1];
        a->[p](b[0], b[1]) = 8;
        a->[pick](b[0], b[1]) += 1;
        a[2]
    "# });
    assert_val_eq!(value, int(9));
}

/// An access whose member is known only once types are solved, within a subscript of the same
/// recursive group, calls that member with the instantiation that the group gives it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_late_access_within_its_recursive_subscript_takes_the_group_instantiation() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript at<A>(xs: &access [A], i: int) -> A {
            ref mut {
                if i > 0 {
                    let g = |v| v;
                    let k = g(xs->[at](i - 1));
                };
                return xs[i]
            }
        }
        let mut a = [1, 2, 3];
        let f = |v| { v += 10; };
        f(a->[at](2));
        a->[at](1) + a[2]
    "# });
    assert_val_eq!(value, int(15));
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript held<! E, F>(slot: &mut (() -> int ! F), x: () -> int) -> (() -> int ! F) {
            ref {
                if false {
                    let g = |v| v;
                    let z = g(slot->[held](x));
                    z();
                };
                slot
            }
            mut { slot }
        }
        let mut slot = || 5;
        let f = slot->[held](|| idiv(1, 0));
        f()
    "# });
    assert_val_eq!(value, int(5));
}

/// A value held while the slide of an access runs needs its `Value` only if the member that the
/// access takes may fail, whether that member is known where the access is written or once types
/// are solved, through a named subscript or one that a type declares for a field. Only a place
/// that is written through is held open: one that is only read has ended before what uses it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_late_access_holds_a_value_as_the_member_that_it_takes_does() {
    let subscripts = indoc! { r#"
        #[private_repr]
        struct S { a: int }
        subscript cell(x: &access int) -> int {
            ref {
                if x == 9 { panic("ref") };
                let n = x;
                yield n
            }
            mut {
                let mut n = x;
                yield n;
                x = n;
                if n == 0 { panic("mut") }
            }
        }
        subscript S.val(self) -> int {
            ref {
                let n = self.a;
                yield n
            }
            mut {
                let mut n = self.a;
                yield n;
                self.a = n
            }
        }
    "# };
    // The `mut` member of `cell` may fail after its `yield`, with the result of `w` held; its
    // `ref` member has failed or not before `w` is called. Neither member of `s.val` fails.
    for access in ["x->[cell]", "s.val"] {
        for (lambda, held) in [
            ("let w = |v| { v += 1; make() };", " where R: Value"),
            (
                "let w: (&mut int) -> R = |v| { v += 1; make() };",
                " where R: Value",
            ),
            ("let w = |v| { let k = v + 1; make() };", ""),
            ("let w: (int) -> R = |v| { let k = v + 1; make() };", ""),
        ] {
            let (held, fails) = if access == "s.val" {
                ("", "")
            } else {
                (held, "fallible, ")
            };
            let src = formatdoc! { r#"
                {subscripts}
                pub fn go<R>(make: () -> R) -> R {{
                    let mut x = 3;
                    let mut s = S {{ a: 3 }};
                    {lambda}
                    w({access})
                }}
            "# };
            assert_eq!(
                signature(&mut experimental_session(), &src, "go").trim_end(),
                format!("fn go<R ! e₀>(make: () -> R ! e₀) -> R ! ({fails}e₀){held}")
                    .replace("! (e₀)", "! e₀"),
                "{access}: {lambda}"
            );
        }
    }

    // A member that returns a place has no slide: what can fail in it runs before the place
    // is given, so nothing that follows is held, even if the other member yields.
    let subscripts = indoc! { r#"
        #[private_repr]
        struct T { items: [int] }
        subscript first(x: &access [int]) -> int {
            ref {
                let n = 1;
                yield n
            }
            mut { return x[0] }
        }
        subscript T.first(self) -> int {
            ref {
                let n = 1;
                yield n
            }
            mut { return self.items[0] }
        }
    "# };
    for access in ["xs->[first]", "t.first"] {
        for lambda in [
            "let w = |v| { v += 1; make() };",
            "let w: (&mut int) -> R = |v| { v += 1; make() };",
        ] {
            let src = formatdoc! { r#"
                {subscripts}
                pub fn go<R>(make: () -> R) -> R {{
                    let mut xs = [3];
                    let mut t = T {{ items: [3] }};
                    {lambda}
                    w({access})
                }}
            "# };
            assert_eq!(
                signature(&mut experimental_session(), &src, "go").trim_end(),
                "fn go<R ! e₀>(make: () -> R ! e₀) -> R ! (fallible, e₀)",
                "{access}: {lambda}"
            );
        }
    }
}

/// Removing a discarded result can leave a store overwritten: normalization of physical MIR
/// removes that store too, which its internal check requires.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn normalization_settles_after_a_discarded_result() {
    let value = experimental_session().run(indoc! { r#"
        struct P { a: int, b: int }
        struct O { p: P, c: int }
        subscript mut1(v: &mut int, c: &mut int) -> int { ref { c += 1; v } mut { c += 2; v } }
        subscript rdv1(v: int, n: int) -> int { ref { let r = v * 10 + n; yield r } mut { let mut r = v * 10 + n; yield r } }
        fn pair(a: int, b: int) -> int { a * 10 + b }
        fn mix(h: int, n: int) -> int { mod(h * 31 + n, 1000003) }
        fn run() -> int {
            let mut h = 7;
            let mut a = 3;
            let mut b = 8;
            let mut i = 0;
            let mut q = P { a: 2, b: 6 };
            let mut o = O { p: P { a: 1, b: 8 }, c: 5 };
            let mut ps = [P { a: 3, b: 5 }, P { a: 9, b: 2 }];
            h = mix(h, pair(({ q.b = 9; a }), ({ i = 1; 2 })));
            h = mix(h, (b->[mut1](a))->[rdv1](a));
            h = mix(h, q.a);
            h = mix(h, q.b);
            h = mix(h, o.p.a);
            h = mix(h, o.p.b);
            h = mix(h, o.c);
            h = mix(h, ps[1].b);
            h
        }
        run()
    "# });
    // rdv1's input is 3 before mut1 increments a. The second mix receives 83.
    assert_val_eq!(value, int(553745));
}

/// The inputs of the destination of an assignment are values: an argument of a call in an
/// index, and an argument that an access of the destination takes by value, are read where
/// they are written, after the right-hand side.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_through_a_member_that_yields_is_read_where_a_destination_writes_it() {
    let declarations = indoc! { r#"
        subscript leave(v: int) -> int { ref { if v == 0 { panic("inner") }; let n = v; yield n } }
        subscript slot(a: &mut [int], i: int) -> int {
            mut { let mut n = a[i]; yield n; a[i] = n; panic("outer") }
        }
        fn call(a: int) -> int { panic("outer") }
    "# };
    for source in [
        "let mut a = [1, 2]; let y = 0; a[call(y->[leave])] = 3",
        "let mut a = [1, 2]; let y = 0; a->[slot](y->[leave]) = 3",
        "let mut a = [1, 2]; let y = 0; a->[slot](y->[leave]) += 3",
    ] {
        assert_eq!(
            experimental_session().fail_run(&format!("{declarations}{source}")),
            SourceFailureKind::Aborted(Some("inner".into())),
            "{source}"
        );
    }
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript noisy(v: int, log: &mut int) -> int {
            ref { log = log * 10 + 1; let n = v; yield n }
        }
        subscript slot(a: &mut [int], i: int, log: &mut int) -> int {
            mut { log = log * 10 + 4; let mut n = a[i]; yield n; a[i] = n; log = log * 10 + 5 }
        }
        let mut a = [1, 2];
        let mut log = 0;
        let y = 0;
        a->[slot](y->[noisy](log), log) = { log = log * 10 + 3; 7 };
        (a[0], log)
    "# });
    assert_val_eq!(value, expected_tuple([int(7), int(3145)]));
}

/// A call evaluates its callee and its arguments in the order they are written, and an argument
/// through a member that yields runs that member to its `yield` there; the member holds what it
/// borrowed no longer when the next argument is evaluated.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_through_a_member_that_yields_keeps_the_order_of_arguments() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript noisy(v: int, log: &mut int) -> int {
            ref { log = log * 10 + 3; let n = v; yield n }
        }
        fn add(a: int, b: int, c: int, log: &mut int) -> int { log = log * 10 + 6; a + b + c }
        let mut log = 0;
        let x = 10;
        let r = ({ log = log * 10 + 1; add })(
            { log = log * 10 + 2; 1 },
            x->[noisy](log),
            { log = log * 10 + 5; 2 },
            log
        );
        (r, log)
    "# });
    assert_val_eq!(value, expected_tuple([int(13), int(12356)]));
}

/// An argument taken by value is read before a later argument opens the same storage as a
/// mutable place, in a call as in an access.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_through_a_member_is_read_before_a_later_mutable_argument_opens() {
    let declarations = indoc! { r#"
        struct P { a: int, b: int }
        subscript P.slow(self) -> int {
            ref { let n = self.a; yield n }
            mut { let mut n = self.b; yield n; self.b = n }
        }
        fn g(m: int, c: &mut int) -> int { c = c + m; c }
        subscript s(v: int, m: int, c: &mut int) -> int { ref { c = c + m; let n = c; yield n } }
    "# };
    for call in ["g(q.slow, q.slow)", "0->[s](q.slow, q.slow)"] {
        let value = run_experimental_subscript_source(&format!(
            "{declarations}let mut q = P {{ a: 2, b: 8 }}; let r = {call}; (r, q.a, q.b)"
        ));
        assert_val_eq!(value, expected_tuple([int(10), int(2), int(10)]), "{call}");
    }
}

/// An access that returns a place reads an argument taken by value within the accessor that
/// yields it, as a call does: what uses the place is evaluated within that accessor too, and
/// where the place is what a member returns, it passes through the accessor.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_access_that_returns_a_place_reads_a_yielded_argument_in_place() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript key(v: int) -> [int] { ref { let n = [v, v, v]; yield n } }
        subscript at(xs: &mut [int], key: [int]) -> int {
            ref { xs[len(key) - 3] }
            mut { xs[len(key) - 3] }
        }
        subscript through(xs: &mut [int], y: int) -> int { mut { xs->[at](y->[key]) } }
        fn show(a: int) -> int { a * 2 }
        fn bump(a: &mut int) { a = a + 1 }
        let mut xs = [10, 20];
        let y = 1;
        let a = show(xs->[at](y->[key]));
        let k = xs->[at](y->[key]);
        bump(xs->[at](y->[key]));
        xs->[at](y->[key]) += 5;
        xs->[through](y) += 100;
        (a, k, xs)
    "# });
    assert_val_eq!(
        value,
        expected_tuple([int(20), int(10), expected_array_infer([int(116), int(20)])])
    );
}

/// An accessor that a later access of the chain takes as a place to write stays open through
/// that access, and ends with it where the value of the chain is read: `part` writes back
/// before the second argument reads `x`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_read_through_a_chain_ends_the_accessors_that_it_wrote_through() {
    let declarations = indoc! { r#"
        subscript part(v: &mut int) -> int { mut { let mut n = v; yield n; v = n } }
        subscript tick(v: &mut int) -> int { ref { v = v + 1; let n = v; yield n } }
        fn pair(a: int, b: int) -> (int, int) { (a, b) }
        fn late(f) { let mut x = 3; f(x->[part]->[tick], x) }
    "# };
    for source in [
        "let mut x = 3; pair(x->[part]->[tick], x)",
        "late(pair)",
        "let mut x = 3; let a = x->[part]->[tick]; (a, x)",
    ] {
        let value = run_experimental_subscript_source(&format!("{declarations}{source}"));
        assert_val_eq!(value, expected_tuple([int(4), int(4)]), "{source}");
    }
}

/// A value read through an accessor that is open for writing ends that accessor where it is
/// read, whether the last member of the chain yields the value or returns its place, and
/// whether the accessor acts after its `yield` or only holds what the call then uses.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_read_through_a_chain_ends_what_holds_what_its_use_needs() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript part(v: &mut int, log: &mut int) -> int {
            mut { let mut n = v; yield n; v = n; log = log * 10 + 1 }
        }
        subscript calm(v: &mut int, log: &mut int) -> int {
            mut { log = log * 10 + 3; let mut n = v; yield n }
        }
        subscript whole(v: &mut int) -> int { ref { v } }
        subscript tick(v: &mut int) -> int { ref { let n = v; yield n } }
        fn pair(a: int, b: int, log: &mut int) -> int { log = log * 10 + 2; a + b }
        let mut x = 3;
        let mut log = 0;
        let a = pair(x->[part](log)->[tick], 1, log);
        let b = pair(x->[part](log)->[whole], 1, log);
        let c = pair(x->[calm](log)->[tick], 1, log);
        let d = pair(x->[calm](log)->[whole], 1, log);
        (a + b + c + d, log)
    "# });
    assert_val_eq!(value, expected_tuple([int(16), int(12123232)]));

    // Within a chain, part keeps log until the last step completes.
    for last in ["tick", "whole"] {
        let source = formatdoc! { r#"
            subscript part(v: &mut int, log: &mut int) -> int {{
                mut {{ let mut n = v; yield n; v = n; log = log * 10 + 1 }}
            }}
            subscript whole(v: &mut int) -> int {{ ref {{ v }} }}
            subscript tick(v: &mut int) -> int {{ ref {{ let n = v; yield n }} }}
            subscript next(v: int, log: &mut int) -> int {{
                ref {{ log = log * 10 + 4; let n = v + 1; yield n }}
            }}
            let mut x = 3;
            let mut log = 0;
            let a = x->[part](log)->[{last}]->[next](log);
            (a, log)
        "# };
        experimental_session()
            .fail_compilation(&source)
            .expect_exclusive_access_overlap();
        let split = source
            .replace("let a = x->[part]", "let tmp = x->[part]")
            .replace("->[next](log)", "; let a = tmp->[next](log)");
        assert_val_eq!(
            run_experimental_subscript_source(&split),
            expected_tuple([int(4), int(14)]),
            "{last}"
        );
    }
}

/// What uses an argument that is only read is not held while the accessors that the argument
/// is read through end: they end before it. A value that leaves it needs no `Value` for
/// them, as one that leaves what uses a mutable place does.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn what_uses_a_value_read_through_a_chain_is_not_held_by_that_chain() {
    for (use_, held) in [
        (
            "three(x->[part](1)->[tick], { if b { return make() }; 1 })",
            false,
        ),
        (
            "three(x->[part](1)->[whole], { if b { return make() }; 1 })",
            false,
        ),
        (
            "7->[reads](x->[part](1)->[tick], { if b { return make() }; 1 })",
            false,
        ),
        (
            "7->[reads](x->[part](1)->[whole], { if b { return make() }; 1 })",
            false,
        ),
        ("both(x->[part](1), { if b { return make() }; 1 })", true),
    ] {
        let source = formatdoc! { r#"
            subscript part(v: &mut int, d: int) -> int {{
                mut {{ let mut n = v; yield n; v = idiv(n, d) }}
            }}
            subscript tick(v: &mut int) -> int {{ ref {{ let n = v; yield n }} }}
            subscript whole(v: &mut int) -> int {{ ref {{ v }} }}
            subscript reads(v: int, a: int, b: int) -> int {{ ref {{ let n = v + a + b; yield n }} }}
            fn three(a: int, b: int) -> int {{ a + b }}
            fn both(a: &mut int, b: int) -> int {{ a + b }}
            pub fn go<R>(b: bool, make: () -> R) -> R {{
                let mut x = 3;
                let n = {use_};
                make()
            }}
        "# };
        let mut session = TestSession::new();
        session.allow_experimental();
        let signature = signature(&mut session, &source, "go");
        assert_eq!(signature.contains("R: Value"), held, "{use_}: {signature}");
    }
}

/// A field of a type that is not known is read in place, as a stored one is: the slide of its
/// `ref` member is quiet, so nothing is copied and no `Value` is asked.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_field_of_an_unknown_type_passed_by_value_asks_no_value() {
    let mut session = experimental_session();
    let source = indoc! { r#"
        subscript after<T>(base: int, items: [T]) -> int { ref { let n = base + len(items); yield n } }
        fn count(v) { len(v.data) }
        fn longer(a, b) { len(a.data) > len(b.data) }
        fn through(v) { 1->[after](v.data) }
    "# };
    assert_eq!(
        signature(&mut session, source, "count"),
        "fn count<A, B ! e₀>(v: A) -> int ! e₀ where B: SizedSeq, A: { data: B (ref ! e₀), … }"
    );
    let longer = signature(&mut session, source, "longer");
    assert!(!longer.contains("Value"), "{longer}");
    // An access takes its arguments as a call does.
    assert_eq!(
        signature(&mut session, source, "through"),
        "fn through<A, B ! e₀>(v: A) -> int ! e₀ where [B]: SizedSeq, A: { data: [B] (ref ! e₀), … }"
    );
    let value = session.run(&format!(
        "{source}(count({{ data: [1, 2, 3] }}), through({{ data: [1, 2] }}))"
    ));
    assert_val_eq!(value, expected_tuple([int(3), int(3)]));
}

/// A value that leaves while an argument taken by value is evaluated after one through a member
/// that yields is not held, in a call or in an access: a member that serves reads cannot fail
/// after its `yield`, whatever fails before it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_that_leaves_is_not_held_across_a_place_that_is_only_read() {
    let declarations = indoc! { r#"
        subscript early(v: int) -> int { ref { if v == 0 { panic("early") }; let n = v; yield n } }
        subscript quiet(v: [int]) -> int { ref { let n = v[0]; yield n } }
        subscript reads(v: int, a: int, b: int) -> int { ref { let n = v + a + b; yield n } }
        fn readf(v: int, a: int, b: int) -> int { v + a + b }
    "# };
    for call in [
        "readf(0, x->[early], { if b { return make() }; 1 })",
        "0->[reads](x->[early], { if b { return make() }; 1 })",
        "readf(0, xs->[quiet], { if b { return make() }; 1 })",
        "0->[reads](xs->[quiet], { if b { return make() }; 1 })",
    ] {
        let source = formatdoc! { r#"
            {declarations}
            pub fn go<R>(b: bool, make: () -> R) -> R {{
                let x = 3;
                let xs = [3];
                let n = {call};
                make()
            }}
        "# };
        let mut session = experimental_session();
        assert_eq!(
            signature(&mut session, &source, "go"),
            "fn go<R ! e₀>(b: bool, make: () -> R ! e₀) -> R ! (fallible, e₀)",
            "{call}"
        );
        let value = session.run(&format!("{source}(go(true, || [1, 2]), go(false, || [3]))"));
        assert_val_eq!(
            value,
            expected_tuple([
                expected_array_infer([int(1), int(2)]),
                expected_array_infer([int(3)])
            ]),
            "{call}"
        );
    }
}

/// A place that a call takes mutably is selected where it is written, and stays what was
/// selected while the arguments after it are evaluated: none of them may replace what it is
/// selected within, whether through a function or through a member that is only read. Reading
/// that storage, or writing the selected place itself, leaves it where it is.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_place_stays_selected_while_later_arguments_are_evaluated() {
    let declarations = indoc! { r#"
        subscript clear(xs: &mut [int]) -> int { ref { xs = []; let n = 0; yield n } }
        subscript it(xs: &mut [int]) -> [int] { mut { xs } }
        subscript reset(xs: &mut [int]) -> int { ref { xs = [3]; xs[0] } }
        subscript key(y: int) -> int { ref { let n = y; yield n } }
        fn empty(xs: &mut [int]) -> int { xs = []; 0 }
        fn grow(xs: &mut [int]) -> int { xs = [7, 8, 9]; 2 }
        fn set(a: &mut int, b: int) { a = b }
        fn set3(a: &mut int, b: int, c: int) { a = b + c }
        fn add(a: &mut int, b: int) { a += b }
    "# };
    for call in [
        "let mut xs = [1]; set(xs[0], xs->[clear]); xs",
        "let mut xs = [1]; set(xs[0], xs->[it]->[clear]); xs",
        "let mut xs = [1, 2]; set(xs[1], xs->[reset]); xs",
        "let mut xs = [1]; set(xs[0], empty(xs)); xs",
        "let mut xs = [1]; set(xs[0], grow(xs)); xs",
        "let mut xs = [1, 2]; set3(xs[0], empty(xs), 3->[key]); xs",
        "let mut xs = [1]; let mut i = 0; set(xs[i], { i = grow(xs); 5 }); xs",
    ] {
        experimental_session()
            .fail_compilation(&format!("{declarations}{call}"))
            .expect_exclusive_access_overlap();
    }
    for (call, expected) in [
        ("let mut xs = [1, 2]; set(xs[0], len(xs)); xs", [2, 2]),
        (
            "let mut xs = [1, 2]; add(xs[0], { xs[0] = 3; 10 }); xs",
            [13, 2],
        ),
        (
            "let mut xs = [1, 2]; set3(xs[0], len(xs), 3->[key]); xs",
            [5, 2],
        ),
    ] {
        let value = run_experimental_subscript_source(&format!("{declarations}{call}"));
        assert_val_eq!(value, expected_array_infer(expected.map(int)), "{call}");
    }
}

/// An argument that is only read ends the accessors that it is read through where it is
/// written, also when a temporary of the access that gives it lies between them: what uses the
/// argument does not run within them, and a value that leaves it needs no `Value` for them.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_value_read_through_a_chain_with_a_temporary_ends_that_chain() {
    let declarations = indoc! { r#"
        subscript part(v: int) -> int { mut { let mut n = v; yield n; panic("slide") } }
        subscript read(v: &mut int, a: int, b: int) -> int { ref { v } }
        subscript key(v: int) -> int { ref { let n = v; yield n } }
        fn body(a: int) -> int { panic("body") }
        fn through<R>(f: (int) -> R) -> R { f(1->[part]->[read](2, 0->[key])) }
    "# };
    for call in [
        "body(1->[part]->[read](2, 0->[key]))",
        "let x = 2; body(1->[part]->[read](x, 0->[key]))",
        "through(|x| [x])",
    ] {
        let error = experimental_session().fail_run(&format!("{declarations}{call}"));
        assert_eq!(
            error,
            SourceFailureKind::Aborted(Some("slide".into())),
            "{call}"
        );
    }
    let mut session = experimental_session();
    let through = signature(&mut session, declarations, "through");
    assert!(!through.contains("Value"), "{through}");
}

/// An accessor that is open for a mutable argument stays open until its call ends, whatever
/// the arguments after it are: one that is only read through a member, and one that leaves
/// the call, do not end it earlier.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_mutable_argument_stays_open_whatever_the_arguments_after_it_are() {
    let declarations = indoc! { r#"
        subscript part(x: int) -> int { mut { let mut n = x; yield n; panic("slide") } }
        subscript key(y: int) -> int { ref { let n = y; yield n } }
        fn three(x: &mut int, y: int, z: int) {}
    "# };
    for call in [
        "three(0->[part], 1->[key], { if true { panic(\"body\") }; 3 })",
        "three(0->[part], 1, { if true { panic(\"body\") }; 3 })",
    ] {
        let mut session = experimental_session();
        let error = session
            .try_run(&format!("{declarations}{call}"))
            .expect_err("the body and the slide both fail");
        let failure = error
            .failure_during_cleanup()
            .unwrap_or_else(|| panic!("the slide fails during cleanup: {call}"));
        assert_eq!(
            failure.initial().kind(),
            SourceFailureKind::Aborted(Some("body".into())),
            "{call}"
        );
        assert_eq!(
            failure.during_cleanup().kind(),
            SourceFailureKind::Aborted(Some("slide".into())),
            "{call}"
        );
    }
    // What the accessor holds is not read while it is open, also by what leaves the call.
    for second in ["y->[key]", "y"] {
        experimental_session()
            .fail_compilation(&formatdoc! { r#"
                subscript part(x: &mut int) -> int {{ mut {{ let mut n = x; yield n; x = 42 }} }}
                subscript key(y: int) -> int {{ ref {{ let n = y; yield n }} }}
                fn three(x: &mut int, y: int, z: int) {{}}
                fn leave(x: &mut int, y: int) -> int {{
                    three(x->[part], {second}, return x)
                }}
                let mut x = 1;
                (leave(x, 2), x)
            "# })
            .expect_exclusive_access_overlap();
    }
}

/// A subscript whose type is inferred from a read is read through a member that ends where it
/// yields, as one whose type is written is: the two types are the same, and reading through
/// either asks no `Value`.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_inferred_from_a_read_is_one_that_is_written_as_read() {
    let declarations = indoc! { r#"
        fn ignore<T>(a: T) -> int { 7 }
        fn inferred(s, x: int) { let n: int = x->[s]; s }
        fn written(s: subscript(int) -> int ref) -> int { 1->[s] }
        fn reads(s, x) { ignore(x->[s]) }
        fn reads_written<T>(s: subscript(int) -> T ref, x: int) -> int { ignore(x->[s]) }
        subscript key(v: int) -> int { ref { v } }
    "# };
    let mut session = experimental_session();
    for name in ["reads", "reads_written"] {
        let signature = signature(&mut session, declarations, name);
        assert!(!signature.contains("Value"), "{signature}");
    }
    let value = session.run(&format!("{declarations}written(inferred(key, 1))"));
    assert_val_eq!(value, int(1));
}

/// Whether a place that is bound before a call is copied is decided once: no `Value` is asked
/// for a copy that is not made, as that of a receiver whose access has ended when what
/// writes it runs.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn no_value_is_asked_for_a_copy_that_is_not_made() {
    let declarations = indoc! { r#"
        subscript key(y: int) -> int { ref { let n = y; yield n } }
        subscript read<T>(x: T, y: int) -> int { ref { let n = y; yield n } }
        subscript part(x: int) -> int { mut { let mut n = x; yield n; if n == 0 { panic("slide") } } }
        subscript whole(v: &mut int) -> int { ref { v } }
        fn second<T>(n: int, x: &mut T) -> int { n }
        fn through_member<T>(x: &mut T, a: int) -> int { second(x->[read](a->[key]), x) }
        fn through_local<T>(x: &mut T, a: int) -> int { second(x->[read](a), x) }
        fn early<R>(f: (int) -> R) -> R { f(1->[part]->[whole]) }
        fn late(f) { f(1->[part]->[whole]) }
    "# };
    let mut session = experimental_session();
    for name in ["through_member", "through_local", "early", "late"] {
        let signature = signature(&mut session, declarations, name);
        assert!(!signature.contains("Value"), "{signature}");
    }
    let value = session.run(&formatdoc! { r#"
        {declarations}
        let mut x = 3;
        (through_member(x, 1), through_local(x, 1), early(|x| x), late(|x| x))
    "# });
    assert_val_eq!(value, expected_tuple([int(1), int(1), int(1), int(1)]));
}

/// A receiver that is a value of its own overlaps nothing: an argument read through a member
/// of it goes with one that is taken mutably.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_argument_read_from_a_value_of_its_own_goes_with_a_mutable_one() {
    let declarations = indoc! { r#"
        subscript part(x: &mut int) -> int { mut { let mut n = x; yield n; x = n } }
        subscript key(y: int) -> int { ref { let n = y; yield n } }
        fn set(x: &mut int, y: int) { x = y }
        fn set_last(y: int, x: &mut int) { x = y }
    "# };
    for call in [
        "let mut x = 1; set(x->[part], 2->[key]); x",
        "let mut x = 1; let y = 2; set(x->[part], y->[key]); x",
        "let mut x = 1; set_last(2->[key], x->[part]); x",
    ] {
        let value = run_experimental_subscript_source(&format!("{declarations}{call}"));
        assert_val_eq!(value, int(2), "{call}");
    }
}

/// A quiet member releases its extra mutable arguments at yield. Its frame
/// can stay open through a later step without copying the receiver.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_quiet_member_releases_its_arguments_while_its_frame_stays_open() {
    let declarations = indoc! { r#"
        subscript view(v: &mut [int], log: &mut int) -> [int] {
            ref { log = log * 10 + 1; let n = v; yield n }
        }
        subscript at0(t: [int], log: &mut int) -> int { ref { log = log * 10 + 3; t[0] } }
        subscript view_of<T>(v: &mut T, log: &mut int) -> T {
            ref { log = log * 10 + 1; let n = v; yield n }
        }
        subscript same<T>(t: T, log: &mut int) -> T { ref { log = log * 10 + 3; t } }
        fn show(a: int, log: &mut int) -> int { log = log * 10 + 2; a }
        fn size<T>(a: T, log: &mut int) -> int { log = log * 10 + 2; 1 }
        fn generic<T>(x: &mut T, log: &mut int) -> int {
            size(x->[view_of](log)->[same](log), log)
        }
        fn indirect<T>(s: subscript(&mut T, &mut int) -> T ref, x: &mut T, log: &mut int) -> int {
            size(x->[s](log)->[same](log), log)
        }
    "# };
    let value = run_experimental_subscript_source(&formatdoc! { r#"
        {declarations}
        let mut x = [3, 4];
        let mut log = 0;
        let a = show(x->[view](log)->[at0](log), log);
        let b = x->[view](log)->[at0](log);
        let c = generic(x, log);
        (a + b + c, log)
    "# });
    assert_val_eq!(value, expected_tuple([int(7), int(13213132)]));
    let mut session = experimental_session();
    let generic = signature(&mut session, declarations, "generic");
    assert!(!generic.contains("T: Value"), "{generic}");
    let indirect = signature(&mut session, declarations, "indirect");
    assert!(!indirect.contains("T: Value"), "{indirect}");
    // An addressor cannot keep a suspended member alive.
    assert_invalid_subscript_definition(
        &formatdoc! { r#"
            {declarations}
            subscript wrap(v: &mut [int], log: &mut int) -> int {{
                ref {{ v->[view](log)->[at0](log) }}
            }}
            0
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("wrap")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBePlace,
    );
}

/// A subscript or a function that is held in a `let mut` is known by its type only, and how it
/// takes what it is given is then known late. What is only read on the way is decided as it is
/// for one that is named: read where it is written, and a copy where what follows can tell.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_held_subscript_reads_what_it_is_given_as_a_named_one_does() {
    let declarations = indoc! { r#"
        struct P { a: int, b: int }
        struct O { p: P, c: int }
        subscript O.part(self) -> P { ref { self.p } mut { self.p } }
        subscript val2(v: &mut int, m: int, n: int) -> int {
            ref { let r = v * 100 + m * 10 + n; yield r }
            mut { v = v * 100 + m * 10 + n; v }
        }
        subscript rdv(v: int, c: &mut int) -> int {
            ref { c += 1; let n = v; yield n }
            mut { c += 2; let mut n = v; yield n }
        }
        subscript rdv1(v: int, n: int) -> int {
            ref { let r = v * 10 + n; yield r }
            mut { let mut r = v * 10 + n; yield r }
        }
        fn two(a: &mut int, b: &mut int) -> int { a += 1; b += 2; a + b }
    "# };
    let state = indoc! { r#"
        let mut a = 3;
        let mut b = 8;
        let mut xs = [4, 7];
        let mut ps = [P { a: 3, b: 5 }, P { a: 9, b: 2 }];
        let mut o = O { p: P { a: 1, b: 8 }, c: 5 };
        let mut held_val2 = val2;
        let mut held_rdv = rdv;
        let mut held_two = two;
    "# };
    for (named, held, expected) in [
        // The index sets a to 5 before rdv reads its receiver. It then increments
        // ps[0].a to 4 and yields 6, giving 5 * 100 + 4 * 10 + 6.
        (
            "a->[val2](({ a = 7; 4 }), (a)->[rdv](ps[{ a = 5; 0 }].a)) += 1; (a, ps[0].a)",
            "a->[held_val2](({ a = 7; 4 }), (a)->[rdv](ps[{ a = 5; 0 }].a)) += 1; (a, ps[0].a)",
            [546, 4],
        ),
        // A receiver that is only read, on the way to a place that the call takes mutably, is
        // a copy if the call writes it.
        (
            "let e = two((o.part.b)->[rdv1](xs[0]), o.part.b); (e, o.p.b)",
            "let e = held_two((o.part.b)->[rdv1](xs[0]), o.part.b); (e, o.p.b)",
            [95, 10],
        ),
        // The receiver of a destination that is only read opens with it, and is a copy if what
        // the access takes mutably is the same place.
        (
            "o.c->[rdv](o.c) = b; (o.c, 0)",
            "o.c->[held_rdv](o.c) = b; (o.c, 0)",
            [7, 0],
        ),
        (
            "xs[{ a = 4; 1 }]->[rdv](xs[0]) = 5; (xs[0], a)",
            "xs[{ a = 4; 1 }]->[held_rdv](xs[0]) = 5; (xs[0], a)",
            [6, 4],
        ),
    ] {
        for form in [named, held] {
            let value = run_experimental_subscript_source(&format!("{declarations}{state}{form}"));
            assert_val_eq!(value, expected_tuple(expected.map(int)), "{form}");
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn chain_prepares_all_inputs_before_opening_its_first_member() {
    let source = indoc! { r#"
        subscript mark(v: int, log: &mut int) -> int { ref { log = log * 10 + 1; v } }
        subscript first(v: int, k: int) -> int { ref { v } }
        subscript same(v: int) -> int { ref { v } }
        let mut log = 0;
        let mut xs = [1];
        let n = 7->[mark](log)->[first]({ log = log * 10 + 2; 0 });
        let a = xs[0]->[same]->[first]({ xs[0] = 3; 0 });
        (n, log, a, (1, 2).0->[same])
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([7, 21, 3, 1].map(int))
    );
    let source = indoc! { r#"
        subscript fail(v: int) -> int { ref { if v == 0 { panic("access") }; v } }
        subscript first(v: int, k: int) -> int { ref { v } }
        0->[fail]->[first](panic("argument"))
    "# };
    assert_eq!(
        experimental_session().fail_run(source),
        SourceFailureKind::Aborted(Some("argument".into()))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn chain_closes_yielded_members_and_mutable_inputs_in_reverse_order() {
    for (source, initial, cleanup) in [
        (
            indoc! { r#"
            subscript part(x: &mut int) -> int { mut { let mut n = x; yield n; panic("part") } }
            subscript through(v: &mut int) -> int { ref { v } }
            subscript last(v: int) -> int { ref { if v == 1 { panic("last") }; v } }
            let mut x = 1;
            x->[part]->[through]->[last]
        "# },
            "last",
            "part",
        ),
        (
            indoc! { r#"
            subscript part(v: int) -> int {
                mut { let mut n = v; yield n; if v == 1 { panic("first") }; panic("second") }
            }
            subscript read(v: int, k: &mut int) -> int { ref { v } }
            0->[read](1->[part])->[read](2->[part])
        "# },
            "second",
            "first",
        ),
        (
            indoc! { r#"
            subscript part(v: int) -> int {
                mut { let mut n = v; yield n; if n == 11 { panic("first") }; panic("second") }
            }
            fn change(a: &mut int, b: &mut int) { a += 10; b += 20 }
            change(1->[part], 2->[part])
        "# },
            "second",
            "first",
        ),
    ] {
        let error = experimental_session()
            .try_run(source)
            .expect_err("both steps fail");
        let failure = error
            .failure_during_cleanup()
            .expect("the outer slide also fails");
        assert_eq!(
            failure.initial().kind(),
            SourceFailureKind::Aborted(Some(initial.into()))
        );
        assert_eq!(
            failure.during_cleanup().kind(),
            SourceFailureKind::Aborted(Some(cleanup.into()))
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn chain_observes_arguments_during_preparation_and_receivers_at_opening() {
    let source = indoc! { r#"
        subscript remember(v: int, a: int, out: &mut int) -> int {
            mut { let mut n = 0; yield n; out = 10 * v + a }
        }
        subscript change(n: &mut int, k: &mut int, j: int) -> int { mut { k = 9; n } }
        let mut x = 1;
        let mut seen = 0;
        x->[remember](x, seen)->[change](x, { x = 2; 0 }) = 5;
        (x, seen)
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(9), int(21)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assignment_releases_prepared_inputs_on_return_and_after_the_write() {
    let source = indoc! { r#"
        subscript part(x: &mut int) -> int { mut { let mut n = x; yield n; x = n + 10 } }
        subscript key(v: int) -> int { ref { let n = v; yield n } }
        subscript slot(v: &mut int, a: &mut int, q: int, k: int) -> int { mut { a = q + k; v } }
        fn g(x: &mut int, dst: &mut int, stop: bool) -> int {
            let mut s = slot;
            dst->[s](x->[part], dst->[key], { if stop { return 7 }; 0 }) = { dst = 9; 3 };
            8
        }
        let mut x = 1;
        let mut dst = 0;
        (g(x, dst, STOP), x, dst)
    "# };
    for (stop, expected) in [("true", [7, 11, 9]), ("false", [8, 19, 3])] {
        assert_val_eq!(
            run_experimental_subscript_source(&source.replace("STOP", stop)),
            expected_tuple(expected.map(int))
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn two_suspended_arguments_write_back_through_an_addressor() {
    let value = run_experimental_subscript_source(indoc! { r#"
        subscript part(x: &mut int) -> int { mut { let mut n = x; yield n; x = n } }
        subscript next(x: &mut int) -> int { mut { x } }
        fn f(x: &mut int, y: &mut int) { x = 4; y = 5 }
        let mut a = 1;
        let mut b = 2;
        f(a->[part]->[next], b->[part]);
        (a, b)
    "# });
    assert_val_eq!(value, expected_tuple([4, 5].map(int)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_quiet_member_finishes_using_an_element_before_the_next_operand() {
    let source = indoc! { r#"
        subscript view(v: int, k: &mut int) -> int { ref { let n = k; yield n } }
        fn pair(a: int, b: int) -> (int, int) { (a, b) }
        let mut xs = [1];
        pair(0->[view](xs[0]), { xs = []; 2 })
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(1), int(2)])
    );
    let declarations = indoc! { r#"
        fn take<T>(a: T, b: int) -> int { b }
        fn element<T>(s: subscript(int, &mut int) -> T ref, xs: &mut [int]) -> int {
            take(0->[s](xs[0]), { xs = []; 7 })
        }
        fn field<T>(s: subscript(int, &mut int) -> T ref, p: &mut (int, int)) -> int {
            take(0->[s](p.0), p.1)
        }
        subscript slot<T>(v: &mut int, k: T) -> int { mut { v } }
        fn set<T>(a: &mut int, b: &mut T) { a = 7 }
        fn returned<T>(v: &mut int, x: &mut T) { set(v->[slot](x), x) }
    "# };
    let mut session = experimental_session();
    for name in ["element", "field", "returned"] {
        let signature = signature(&mut session, declarations, name);
        assert!(!signature.contains("Value"), "{signature}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn copying_a_receiver_gives_the_returned_place_a_new_root() {
    let source = indoc! { r#"
        subscript read(v: int, k: &mut int) -> int { ref { k = 9; v } }
        let mut x = 1;
        let a = x->[read](x);
        (a, x)
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(1), int(9)])
    );
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript read(v: int, k: &mut int) -> int { ref { k = 9; v } }
            subscript outer(v: &mut int) -> int { ref { v->[read](v) } }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("outer")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_return_during_destination_preparation_crosses_only_open_slides() {
    let source = indoc! { r#"
        subscript part(x: &mut int) -> int {
            mut { let mut n = x; yield n; x = idiv(n, x) }
        }
        subscript set(v: &mut int, a: &mut int, k: int) -> int { mut { a = k; v } }
        pub fn go<R>(b: bool, make: () -> R) -> R {
            let mut x = 1;
            let mut dst = 0;
            let mut s = set;
            dst->[s](x->[part], INPUT) = RHS;
            make()
        }
    "# };
    let early = "{ if b { return make() }; 1 }";
    for (input, rhs, held) in [(early, "3", true), ("1", early, false)] {
        let source = source.replace("INPUT", input).replace("RHS", rhs);
        let signature = signature(&mut experimental_session(), &source, "go");
        assert_eq!(signature.contains("R: Value"), held, "{signature}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_member_can_write_through_a_suspended_receiver_and_argument() {
    let source = indoc! { r#"
        subscript part(x: &mut int) -> int {
            mut { let mut n = x; yield n; x = n }
        }
        subscript s(a: &mut int, b: &mut int) -> int {
            mut { a += 1; b += 10; let mut n = a + b; yield n; a = n }
        }
        let mut x = 1;
        let mut y = 2;
        x->[part]->[s](y->[part]) = 100;
        (x, y)
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(100), int(12)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn assigning_through_a_by_value_receiver_reads_the_ascribed_tuple() {
    let source = indoc! { r#"
        fn one() -> int { 1 }
        subscript local(v: () -> int ! fallible, k: &mut int) -> int {
            mut { k = v(); let mut n = k; yield n }
        }
        let mut k = 0;
        let p: (() -> int ! (), int) = (one, 0);
        (p: (() -> int ! fallible, int)).0->[local](k) = 9;
        k
    "# };
    assert_val_eq!(run_experimental_subscript_source(source), int(1));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_writable_yield_from_a_by_value_receiver_has_its_own_storage() {
    let source = indoc! { r#"
        subscript local(v: int, k: &mut int) -> int {
            mut { k += 2; let mut n = v; yield n }
        }
        let mut x = 1;
        HOLD
        x->[MEMBER](x) += 5;
        x
    "# };
    for (hold, member) in [
        ("", "local"),
        ("let s = local;", "s"),
        ("let mut s = local;", "s"),
    ] {
        let source = source.replace("HOLD", hold).replace("MEMBER", member);
        assert_val_eq!(run_experimental_subscript_source(&source), int(3));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn suspended_arguments_release_once_if_a_later_argument_returns() {
    let source = indoc! { r#"
        subscript part(x: &mut int) -> int {
            mut { let mut n = x; yield n; x = n + 10 }
        }
        fn change(a: &mut int, b: &mut int, k: int) { a += k; b += k }
        fn go(x: &mut int, y: &mut int, stop: bool) -> int {
            let mut s = part;
            change(x->[s], y->[s], { if stop { return 7 }; 3 });
            8
        }
        let mut x = 1;
        let mut y = 2;
        (go(x, y, STOP), x, y)
    "# };
    for (stop, expected) in [("true", [7, 11, 12]), ("false", [8, 14, 15])] {
        assert_val_eq!(
            run_experimental_subscript_source(&source.replace("STOP", stop)),
            expected_tuple(expected.map(int))
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn suspended_arguments_cannot_share_their_writeback_target() {
    experimental_session()
        .fail_compilation(indoc! { r#"
        subscript part(x: &mut int) -> int {
            mut { let mut n = x; yield n; x = n }
        }
        fn change(a: &mut int, b: &mut int) { a += 1; b += 2 }
        let mut x = 1;
        change(x->[part], x->[part])
    "# })
        .expect_mutable_paths_overlap();

    // Even independent yielded locals can write back to the same argument.
    experimental_session()
        .fail_compilation(indoc! { r#"
        subscript part(v: int, x: &mut int) -> int {
            mut { let mut n = v; yield n; x = n }
        }
        fn change(a: &mut int, b: &mut int) { a += 1; b += 2 }
        let mut x = 1;
        change(1->[part](x), 2->[part](x))
    "# })
        .expect_exclusive_access_overlap();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_read_in_a_destination_can_finish_before_the_next_member_writes() {
    let source = indoc! { r#"
        subscript read(v: &mut int) -> int {
            ref { let n = v; yield n }
            mut { let mut n = v; yield n; v = n }
        }
        subscript next(v: int, k: &mut int) -> int {
            mut { k += v; let mut n = v; yield n }
        }
        let mut x = 3;
        HOLD
        x->[READ]->[NEXT](x) = 9;
        x
    "# };
    for (hold, read, next) in [
        ("", "read", "next"),
        ("let r = read; let s = next;", "r", "s"),
        ("let mut r = read; let mut s = next;", "r", "s"),
    ] {
        let program = source
            .replace("HOLD", hold)
            .replace("READ", read)
            .replace("NEXT", next);
        assert_val_eq!(run_experimental_subscript_source(&program), int(6));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_by_value_receiver_preserves_its_read_before_a_write_through_another_argument() {
    let members = indoc! { r#"
        subscript id(v: int) -> int { ref { v } }
        subscript quiet(v: int) -> int { ref { let n = v; yield n } }
        subscript next(v: int, k: &mut int) -> int {
            ref { k += v; let n = v; yield n }
            mut { k += v; let mut n = v; yield n }
        }
        fn add(v: int, k: &mut int) -> int { k += v; v }
        let mut x = 3;
    "# };
    for expr in [
        "x->[id]->[next](x)",
        "x->[quiet]->[next](x)",
        "add(x->[id], x)",
        "{ let mut s = id; x->[s]->[next](x) }",
    ] {
        let source = format!("{members} let y = {expr}; (x, y)");
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple([int(6), int(3)])
        );
    }
    let source = format!("{members} x->[id]->[next](x) = 9; x");
    assert_val_eq!(run_experimental_subscript_source(&source), int(6));

    let index = indoc! { r#"
        subscript next(v: int, k: &mut [int]) -> int {
            ref { k[0] += v; let n = v; yield n }
        }
        let mut x = [3];
        let y = x[0]->[next](x);
        (x[0], y)
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(index),
        expected_tuple([int(6), int(3)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_read_of_an_opaque_projection_can_be_copied_before_a_later_member() {
    let members = indoc! { r#"
        struct P { a: int, b: int }
        struct O { p: P, c: int }
        subscript P.item(self) -> int { ref { self.a } mut { self.b } }
        subscript O.part(self) -> P { ref { self.p } mut { self.p } }
        subscript read(v: int) -> int { ref { let n = v; yield n } }
        subscript next(v: int, k: &mut int) -> int {
            ref { k += 1; let n = v; yield n }
        }
        let mut o = O { p: P { a: 1, b: 8 }, c: 5 };
        let s = read;
    "# };
    for (expr, expected) in [
        ("o.part.item->[next](o.c)", [1, 8, 6]),
        ("o.part.item->[next](o.p.b)", [1, 9, 5]),
        ("o.part.b->[s]->[next](o.part.item)", [8, 9, 5]),
    ] {
        let source = format!("{members} let y = {expr}; (y, o.p.b, o.c)");
        assert_val_eq!(
            run_experimental_subscript_source(&source),
            expected_tuple(expected.map(int))
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_indirect_mutable_selection_must_survive_later_arguments() {
    let source = indoc! { r#"
        subscript first(v: &mut [int]) -> int { mut { v[0] } }
        subscript local(v: &mut [int]) -> int { mut { let mut n = v[0]; yield n } }
        fn change(v: &mut int, k: int, z: int) { v += 1 }
        let mut member = first;
        if false { member = local };
        let mut xs = [1];
        change(xs->[member], { xs = REPLACEMENT; 0 }, 0);
        xs
    "# };
    for replacement in ["[7]", "[]"] {
        experimental_session()
            .fail_compilation(&source.replace("REPLACEMENT", replacement))
            .expect_exclusive_access_overlap();
    }
    experimental_session()
        .fail_compilation(indoc! { r#"
        subscript at(v: &mut [string], i: int) -> string { ref { v[i] } mut { v[i] } }
        subscript local(v: &mut [string], i: int) -> string {
            ref { let n = v[i]; yield n }
            mut { let mut n = v[i]; yield n }
        }
        fn change(v: &mut string, k: int, z: int) -> string { v = f"{v}!"; v }
        let mut member = at;
        if false { member = local };
        let mut xs = ["a string that needs storage of its own"];
        let y = change(xs->[member](0), { xs = []; 0 }, 0);
        (y, xs)
    "# })
        .expect_exclusive_access_overlap();

    // A separate array can be replaced before its own selection opens.
    let source = indoc! { r#"
        subscript first(v: &mut [int]) -> int { mut { v[0] } }
        subscript local(v: &mut [int]) -> int { mut { let mut n = v[0]; yield n } }
        fn change(a: &mut int, k: int, b: &mut int) { a += 1; b += 10 }
        let mut member = first;
        if false { member = local };
        let mut xs = [1];
        let mut ys = [2];
        change(xs->[member], { ys = [5]; 0 }, ys->[member]);
        (xs[0], ys[0])
    "# };
    assert_val_eq!(
        run_experimental_subscript_source(source),
        expected_tuple([int(2), int(15)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_of_a_field_has_the_direct_signature() {
    let mut session = experimental_session();
    for (direct, bound) in [
        ("len(v.data)", "let d = v.data; len(d)"),
        (
            "let d: [_] = v.data; len(d)",
            "let d = (v.data: [_]); len(d)",
        ),
        ("v.data", "let d = v.data; d"),
    ] {
        let publish = |session: &mut TestSession, body: &str| {
            signature(session, &format!("fn go(v) {{ {body} }}"), "go")
        };
        assert_eq!(publish(&mut session, bound), publish(&mut session, direct));
    }
    assert_val_eq!(
        session.run("fn go(v) { let d = v.data; len(d) } go({data: [1, 2]})"),
        int(2)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_copies_only_on_paths_that_reach_a_use() {
    let mut session = experimental_session();
    for (body, copy) in [
        ("touch(x); see(old)", true),
        ("let n = see(old); touch(x); n", false),
        ("if b { touch(x); return 0 }; see(old)", false),
        ("if b { touch(x) }; see(old)", true),
        ("if b { touch(x); 0 } else { see(old) }", false),
        ("match b { true => { touch(x); 0 }, _ => see(old) }", false),
        ("loop { see(old); touch(x); break 0 }", false),
        ("loop { if b { break see(old) }; touch(x); continue }", true),
        ("loop { touch(x); break }; see(old)", true),
        (
            "loop { let n = x; see(n); touch(x); if b { break 0 } }",
            false,
        ),
        ("both(old, x)", true),
        ("let again = old; touch(x); see(again)", true),
        ("first(old, { if b { touch(x); return 0 }; 0 })", false),
    ] {
        let source = formatdoc! { r#"
            fn see<T>(v: T) -> int {{ 1 }}
            fn touch<T>(v: &mut T) {{ () }}
            fn both<T>(v: T, w: &mut T) -> int {{ 2 }}
            fn first<T>(v: T, n: int) -> int {{ n }}
            fn go<T>(x: &mut T, b: bool) -> int {{ let old = x; {body} }}
        "# };
        let published = signature(&mut session, &source, "go");
        assert_eq!(
            published.contains("T: Value"),
            copy,
            "{body} in {published}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_keeps_the_value_seen_by_each_consumer() {
    let source = indoc! { r#"
        fn set(a: &mut int, b: int) { a = b }
        fn early(xs: &mut [int], stop: bool) -> int {
            set(xs[0], { if stop { xs = []; return 0 }; 7 });
            xs[0]
        }
        fn first<T>(v: T, n: int) -> T { v }
        subscript at(xs: &mut [int], i: int) -> int { ref mut { xs[i] } }
        let mut xs = [1, 2];
        let mut index = 0;
        let i = index;
        xs[i] = { index = 1; 9 };
        let a = xs[0];
        let s = at;
        let j = index;
        xs->[s](j) = { index = 0; 8 };
        let b = xs[1];
        let c = first(j, { index = 2; 0 });
        let d = xs[0];
        xs[0] = 4;
        let read = || d;
        let old = xs[0];
        let again = old;
        xs[0] = 5;
        (a, b, c, read(), again, early(xs, false), early(xs, true))
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([9, 8, 1, 9, 4, 7, 0].map(int))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_and_mutable_binding_annotations_accept_subtypes() {
    let source = indoc! { r#"
        struct P { n: int }
        subscript addr(p: P) -> int { ref { p.n } }
        fn one() -> int { 1 }
        let s = addr;
        let a: subscript(P) -> int ref ! () = s;
        let mut b: subscript(P) -> int ref ! () = s;
        let f = one;
        let g: () -> int ! fallible = f;
        let mut h: () -> int ! fallible = f;
        let p = P { n: 2 };
        (p->[a], p->[b], g(), h())
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([2, 2, 1, 1].map(int))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_holds_nested_accessors_in_declaration_order() {
    let source = formatdoc! { r#"
        {PROBE}
        subscript view(x: int) -> int {{
            ref {{ let guard = Probe(x + 1); yield guard.0 }}
        }}
        subscript outer(x: int) -> int {{
            ref {{ let inner = x->[view]; let guard = Probe(inner + 1); yield guard.0 }}
        }}
        fn go() -> int {{
            let first = Probe(1);
            let a = 1->[outer];
            let middle = Probe(4);
            let b = 4->[view]->[view];
            let last = Probe(7);
            a + b + testing::tracked_drop_log()
        }}
        testing::reset_tracked_drops();
        let n = go();
        (n, testing::tracked_drop_log())
    "# };
    let mut session = experimental_session();
    session.allow_unsafe();
    assert_val_eq!(session.run(&source), expected_tuple([int(9), int(7654321)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_unwinds_partial_initializers_and_abandons_poisoned_frames() {
    for (body, poison) in [
        ("let n = x->[view]->[fail]; n", false),
        ("let n = x->[nested]; effects_unsafe { idiv(n, 0) }", true),
    ] {
        let source = formatdoc! { r#"
            {PROBE}
            subscript view(x: int) -> int {{
                ref {{ let guard = Probe(x); yield guard.0 }}
            }}
            subscript nested(x: int) -> int {{
                ref {{ let n = x->[view]; let guard = Probe(n + 1); yield guard.0 }}
            }}
            subscript fail(x: int) -> int {{
                ref {{ let bad = idiv(x, 0); yield bad }}
            }}
            fn go(x: int) -> int {{ {body} }}
            testing::reset_tracked_drops();
            go(7)
        "# };
        for mode in RunMode::ALL {
            let mut session = experimental_session();
            session.allow_unsafe();
            session.run_modes([mode]);
            if poison {
                assert_eq!(
                    session.try_run(&source).unwrap_err().kind(),
                    RuntimeErrorKind::EffectViolation
                );
            } else {
                assert_eq!(session.fail_run(&source), SourceFailureKind::DivisionByZero);
            }
            assert_val_eq!(
                session.run("testing::tracked_drop_log()"),
                int(if poison { 0 } else { 7 }),
                "{mode:?}"
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_releases_storage_before_the_quiet_frame() {
    let declarations = indoc! { r#"
        fn see<T>(x: T) -> int { 1 }
        fn touch<T>(x: &mut T) { () }
        fn cross<T>(s: subscript(&mut T) -> T ref, x: &mut T, y: &mut T) -> int {
            let a = x->[s];
            let b = y->[s];
            let n = see(a);
            touch(x);
            n + see(b)
        }
        fn read<T>(s: subscript(int, &mut T) -> int ref, x: &mut T) -> int {
            let a = 1->[s](x);
            touch(x);
            a
        }
        subscript view(x: &mut int) -> int { ref { let n = x + 1; yield n } }
        subscript tick(v: int, x: &mut int) -> int { ref { x += 1; let n = v + x; yield n } }
    "# };
    let mut session = experimental_session();
    for name in ["cross", "read"] {
        let published = signature(&mut session, declarations, name);
        assert!(!published.contains("Value"), "{published}");
    }
    let value = session.run(&format!(
        "{declarations}
        let mut x = 3;
        let mut y = 1;
        (cross(view, x, y), read(tick, x), x)"
    ));
    assert_val_eq!(value, expected_tuple([2, 5, 4].map(int)));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_finishes_writeback_at_the_read_and_preserves_values_across_yield() {
    let source = indoc! { r#"
        subscript clamped(v: &mut int, seen: &mut int) -> int {
            mut {
                let mut n = v;
                let old = n;
                yield n;
                seen = old;
                v = if n > 10 { 10 } else { n }
            }
        }
        subscript read(v: &mut int) -> int { ref { v } }
        let mut x = 12;
        let mut seen = 0;
        let a = x->[clamped](seen)->[read];
        let before = x;
        x->[clamped](seen) = 3;
        (before, a, seen, x)
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([10, 12, 10, 3].map(int))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_follows_aliases_to_the_addressor_receiver() {
    let source = indoc! { r#"
        subscript head(v: [int]) -> int { ref { let a = v; let b = a[0]; b } }
        subscript id(v: int) -> int { ref { let a = v; a } }
        fn make() -> [int] { [7, 8] }
        let n = make()->[head]->[id];
        n
    "# };
    assert_val_eq!(experimental_session().run(source), int(7));

    // An indirect member can yield a local that dies when outer returns.
    assert_invalid_subscript_definition(
        indoc! { r#"
            subscript outer(v: int, s: subscript(int) -> int ref ! ()) -> int {
                ref { let n = v->[s]; n }
            }
        "# },
        SubscriptDefinitionSubject::SubscriptMember(ustr("outer")),
        InvalidSubscriptDefinitionKind::AddressorReturnMustBeRootedInBaseParameter,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_binding_ends_held_accessors_on_every_loop_exit() {
    let source = formatdoc! { r#"
        {PROBE}
        subscript view(n: int) -> int {{
            ref {{ let guard = Probe(n); yield guard.0 }}
        }}
        fn go() -> int {{
            // Keep the loop at run time so its drops are counted there.
            let mut i = testing::tracked_drop_log();
            let n = loop {{
                i += 1;
                let value = i->[view];
                if i == 1 {{ continue }};
                break value
            }};
            let last = (n + 1)->[view];
            return last
        }}
        testing::reset_tracked_drops();
        let n = go();
        (n, testing::tracked_drop_log())
    "# };
    let mut session = experimental_session();
    session.allow_unsafe();
    assert_val_eq!(session.run(&source), expected_tuple([int(3), int(123)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn match_payload_follows_an_addressor_receiver() {
    let source = indoc! { r#"
        subscript view(v: &mut Option<int>) -> Option<int> { ref { v } }
        let mut v: Option<int> = Some(1);
        let w = v->[view];
        match w { Some(x) => { v = None; x }, None => 6 }
    "# };
    assert_val_eq!(experimental_session().run(source), int(1));
}

/// A member that serves reads yields a value: a binding of any place can be yielded, with
/// the value it had at the `let`, whether or not a write forces a copy.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_yields_the_value_of_an_immutable_binding() {
    // The caller also writes the source while it still uses the yielded value.
    for (write, after) in [("", 1), ("v += 1;", 2)] {
        for (inputs, access) in [
            ("v: &mut int", "x->[tick]"),
            ("base: int, v: &mut int", "0->[tick](x)"),
        ] {
            let source = formatdoc! { r#"
                subscript tick({inputs}) -> int {{ ref {{ let n = v; {write} yield n }} }}
                let mut x = 1;
                let r = {access};
                let seen = x;
                x = 9;
                (r, seen, x)
            "# };
            assert_val_eq!(
                experimental_session().run(&source),
                expected_tuple([1, after, 9].map(int))
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_yields_a_binding_of_a_part_a_chain_or_an_access() {
    let source = indoc! { r#"
        struct P { a: [int] }
        subscript P.first(self) -> int { ref { let n = self.a; yield n[0] } }
        subscript second<T>(v: T, w: &mut T) -> T { ref { let a = w; let b = a; yield b } }
        subscript view(v: int) -> int { ref { let n = v + 1; yield n } }
        subscript named(v: int, w: int) -> int { ref { let p = w->[view]; yield p } }
        subscript held(v: int, s: subscript(int) -> int ref) -> int { ref { let p = v->[s]; yield p } }
        let mut p = P { a: [4] };
        let first = p.first;
        p.a = [5];
        let mut s = "a";
        let t = "z"->[second](s);
        s = "b";
        (first, p.first, if t == "a" { 1 } else { 0 }, 0->[named](6), 7->[held](view))
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([4, 5, 1, 7, 8].map(int))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_of_a_second_parameter_suggests_a_mutable_copy() {
    let mut session = experimental_session();
    let source = "subscript second(x: &mut int, v: &mut int) -> int { mut { yield v } }";
    assert_invalid_yield(source, InvalidYieldKind::NotAccessorOwned);
    let error = session.fail_compilation(source);
    let reports = error.diagnostics(session.source_table());
    assert!(
        reports[0]
            .help
            .as_deref()
            .is_some_and(|help| help.contains("`let mut n = v; yield n`"))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn member_that_serves_writes_cannot_yield_an_immutable_binding() {
    for member in ["mut", "ref mut"] {
        experimental_session()
            .fail_compilation(&format!(
                "subscript cell(v: &mut int) -> int {{ {member} {{ let n = v; yield n }} }}"
            ))
            .expect_mutability_must_be(MutabilityMustBeWhat::Mutable);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_subscript_ascription_can_discard_write_access_only_on_a_read() {
    let declarations = indoc! { r#"
        struct P { n: int }
        subscript addr(p: &mut P) -> int { ref mut { p.n } }
        subscript val(p: &mut P) -> int { ref { let n = p.n; yield n } }
        type Read = subscript(&mut P) -> int ref ! ();
        fn replace(s: &mut Read) { s = val }
        let mut s: subscript(&mut P) -> int ref mut ! () = addr;
        let mut p = P { n: 7 };
    "# };
    let mut session = experimental_session();
    assert_val_eq!(
        session.run(&format!("{declarations} let t = (s: Read); p->[t]")),
        int(7)
    );
    for write in [
        "(s: Read) = val",
        "replace((s: Read))",
        "let mut k = replace; k((s: Read))",
    ] {
        let error = session.fail_compilation(&format!("{declarations} {write}"));
        assert!(
            matches!(
                error.into_inner(),
                CompilationErrorImpl::TypeMismatch { .. }
            ),
            "{write}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_keeps_an_accessor_on_its_own_receiver_alive() {
    // An indirect member may yield its own local. Neither a write to the
    // receiver nor a prior snapshot should decide whether p can be yielded.
    for body in [
        "let mut x = v; let p = x->[s]; yield p",
        "let mut x = v; let p = x->[s]; x = 9; yield p",
        "let mut x = v; let p = x->[place]->[s]; yield p",
    ] {
        let source = formatdoc! { r#"
            subscript view(v: int) -> int {{ ref {{ let n = v + 1; yield n }} }}
            subscript place(v: &mut int) -> int {{ ref {{ v }} mut {{ v }} }}
            subscript outer(v: int, s: subscript(int) -> int ref) -> int {{
                ref {{ {body} }}
            }}
            3->[outer](view)
        "# };
        assert_val_eq!(experimental_session().run(&source), int(4), "{body}");
    }
    for result in ["yield p", "let b = p; yield b"] {
        let source = formatdoc! { r#"
            subscript view(v: int) -> int {{ ref {{ let n = v + 1; yield n }} }}
            subscript outer(v: &mut int, s: subscript(int) -> int ref) -> int {{
                ref {{ let a = v; v += 1; let p = a->[s]; {result} }}
            }}
            let mut v = 3;
            v->[outer](view)
        "# };
        assert_val_eq!(experimental_session().run(&source), int(4), "{result}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_yields_part_of_an_indirect_access_on_a_local() {
    let source = indoc! { r#"
        subscript arr(v: [int]) -> [int] { ref { let n = [v[0] + 1]; yield n } }
        subscript outer(v: int, s: subscript([int]) -> [int] ref) -> int {
            ref { let mut x = [v]; let p = x->[s]; yield p[0] }
        }
        3->[outer](arr)
    "# };
    assert_val_eq!(experimental_session().run(source), int(4));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_lends_its_receiver_directly_or_through_bindings() {
    for body in ["yield v", "let n = v; yield n"] {
        let declarations = formatdoc! { r#"
            subscript scalar(v: int) -> int {{ ref {{ {body} }} }}
            subscript array(v: [int]) -> [int] {{ ref {{ {body} }} }}
            subscript view<T>(v: T) -> T {{ ref {{ {body} }} }}
            subscript named<T>(v: T) -> T {{ ref {{ let n = v->[view]; yield n }} }}
            subscript held<T>(v: T, s: subscript(T) -> T ref) -> T {{
                ref {{ let n = v->[s]; yield n }}
            }}
            fn see<T>(v: T) -> int {{ 1 }}
            fn read<T>(v: T) -> int {{ see(v->[view]) + see(v->[named]) + see(v->[held](view)) }}
        "# };
        let mut session = experimental_session();
        let published = signature(&mut session, &declarations, "read");
        assert!(!published.contains("Value"), "{published}");
        let source = formatdoc! { r#"
            {declarations}
            let mut xs = [3, 4];
            let a = xs->[array];
            let b = xs->[view];
            let c = xs->[named];
            let d = xs->[held](view);
            xs = [];
            (3->[scalar], a[1], b[0], c[1], d[0], read(a))
        "# };
        assert_val_eq!(
            session.run(&source),
            expected_tuple([3, 4, 3, 4, 3, 3].map(int)),
            "{body}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_member_copies_from_a_second_parameter_even_through_a_held_accessor() {
    for write in ["", "w = [8];"] {
        for access in ["w", "w->[view]", "w->[s]"] {
            let source = formatdoc! { r#"
                subscript view<T>(v: T) -> T {{ ref {{ yield v }} }}
                subscript second(v: int, w: &mut [int], s: subscript([int]) -> [int] ref) -> int {{
                    ref {{ let a = {access}; let n = a[0]; {write} yield n }}
                }}
                let mut xs = [3];
                let n = 0->[second](xs, view);
                xs = [];
                n
            "# };
            assert_val_eq!(
                experimental_session().run(&source),
                int(3),
                "{access} {write}"
            );
        }
    }
    let declarations = indoc! { r#"
        subscript second<T>(v: int, w: T) -> T { ref { yield w } }
        fn see<T>(v: T) -> int { 1 }
        fn read<T>(v: T) -> int { see(0->[second](v)) }
    "# };
    let published = signature(&mut experimental_session(), declarations, "read");
    assert!(published.contains("T: Value"), "{published}");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ref_yield_keeps_nested_accessors_open_until_the_caller_finishes() {
    let source = formatdoc! { r#"
        {PROBE}
        subscript guard(v: int) -> int {{ ref {{ let g = Probe(v + 1); yield g.0 }} }}
        subscript outer(v: int, s: subscript(int) -> int ref) -> int {{
            ref {{ let a = v->[guard]; let b = a->[s]; yield b }}
        }}
        fn go() -> int {{
            let n = 1->[outer](guard);
            n + testing::tracked_drop_log()
        }}
        testing::reset_tracked_drops();
        let n = go();
        (n, testing::tracked_drop_log())
    "# };
    let mut session = experimental_session();
    session.allow_unsafe();
    assert_val_eq!(session.run(&source), expected_tuple([int(3), int(32)]));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_observes_the_callers_write_to_the_receiver() {
    let source = indoc! { r#"
        subscript cell(x: &mut int, seen: &mut int) -> int {
            mut { let old = x; yield x; seen = old }
        }
        subscript first(xs: &mut [int]) -> int { ref mut { yield xs[0] } }
        fn put(x: &mut int, v: int) { x = v }
        let mut xs = [2];
        let mut seen = 0;
        put(xs->[first]->[cell](seen), 9);
        (xs->[first], seen)
    "# };
    assert_val_eq!(
        experimental_session().run(source),
        expected_tuple([int(9), int(2)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_reloads_the_element_after_the_callers_write() {
    let source = indoc! { r#"
        subscript cell(xs: &mut [int], seen: &mut int) -> int {
            mut {
                let prior = xs[0];
                yield xs[0];
                seen = prior * 10 + xs[0]
            }
        }
        let mut xs = [1];
        let mut seen = 0;
        xs->[cell](seen) = 5;
        seen
    "# };
    assert_val_eq!(experimental_session().run(source), int(15));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_recomputes_the_address_in_a_replaced_nested_array() {
    let source = indoc! { r#"
        subscript cell(v: &mut [[int]], seen: &mut int) -> [[int]] {
            mut {
                seen = v[1][0];
                yield v;
                seen += v[1][0]
            }
        }
        let mut xs = [[1, 2], [3, 4]];
        let mut seen = 0;
        xs->[cell](seen) = [[6], [7, 8]];
        seen
    "# };
    assert_val_eq!(experimental_session().run(source), int(10));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_invalidates_a_call_that_reads_the_receiver() {
    let source = indoc! { r#"
        #[inline(never)]
        fn sum(v: (int, int)) -> int { v.0 + v.1 }
        subscript cell(v: &mut (int, int), seen: &mut int) -> (int, int) {
            mut {
                seen = sum(v);
                yield v;
                seen += sum(v)
            }
        }
        let mut pair = (1, 2);
        let mut seen = 0;
        pair->[cell](seen) = (7, 8);
        seen
    "# };
    assert_val_eq!(experimental_session().run(source), int(18));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn writable_yield_protects_the_receiver_for_named_and_held_members() {
    let declarations = indoc! { r#"
        subscript first(xs: &mut [int]) -> int { mut { yield xs[0] } }
        subscript local(v: &mut int) -> int { mut { let mut n = v; yield n } }
        subscript m(v: &mut int, w: &mut int) -> int { mut { w += 1; yield v } }
        fn put(x: &mut int, v: int) { x = v }
        let mut xs = [3];
        let mut x = 2;
    "# };
    for (hold, first, local) in [
        ("", "first", "local"),
        ("let f = first; let r = local;", "f", "r"),
    ] {
        experimental_session()
            .fail_compilation(&format!(
                "{declarations} {hold} put(xs->[{first}], {{ xs = []; 7 }})"
            ))
            .expect_exclusive_access_overlap();
        experimental_session()
            .fail_compilation(&format!("{declarations} {hold} x->[{local}]->[m](x) = 9"))
            .expect_mutable_paths_overlap();
    }
    let source = format!("{declarations} let mut n = x; n->[m](x) = 9; (n, x)");
    assert_val_eq!(
        experimental_session().run(&source),
        expected_tuple([int(9), int(3)])
    );
}
