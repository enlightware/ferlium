// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ferlium::{
    compiler::error::{CompilationErrorImpl, CompilerLimitKind},
    format::{FormatWith, FormatWithData},
    std::{
        array::array_type,
        data_value,
        logic::bool_type,
        math::{float_type, int_type},
        string::string_type,
    },
    types::effects::{EffType, PrimitiveEffect, effect, effects},
    types::r#type::{FnType, Type, record_type, tuple_type, variant_type},
};

use indoc::indoc;

use ustr::ustr;

use crate::harness::{TestSession, float, int, string};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn primitive() {
    let mut session = TestSession::new();
    assert_eq!(session.resolve_defined_type("()").unwrap(), Type::unit());
    assert_eq!(session.resolve_defined_type("bool").unwrap(), bool_type());
    assert_eq!(session.resolve_defined_type("int").unwrap(), int_type());
    assert_eq!(session.resolve_defined_type("float").unwrap(), float_type());
    assert_eq!(
        session.resolve_defined_type("string").unwrap(),
        string_type()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn tuple() {
    let mut session = TestSession::new();
    assert_eq!(
        session.resolve_defined_type("(int,)").unwrap(),
        tuple_type([int_type()])
    );
    assert_eq!(
        session.resolve_defined_type("(int, int)").unwrap(),
        tuple_type([int_type(), int_type()])
    );
    assert_eq!(
        session.resolve_defined_type("(int, int, int)").unwrap(),
        tuple_type([int_type(), int_type(), int_type()])
    );
    assert_eq!(
        session.resolve_defined_type("(int, float)").unwrap(),
        tuple_type([int_type(), float_type()])
    );
    assert_eq!(
        session
            .resolve_defined_type("(int, (bool, string))")
            .unwrap(),
        tuple_type([int_type(), tuple_type([bool_type(), string_type()])])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn record() {
    let mut session = TestSession::new();
    assert_eq!(
        session.resolve_defined_type("{a: int}").unwrap(),
        record_type([("a", int_type())])
    );
    assert_eq!(
        session.resolve_defined_type("{a: int,}").unwrap(),
        record_type([("a", int_type())])
    );
    assert_eq!(
        session.resolve_defined_type("{a: int, b: bool}").unwrap(),
        record_type([("a", int_type()), ("b", bool_type())])
    );
    assert_eq!(
        session.resolve_defined_type("{a: int, b: bool, }").unwrap(),
        record_type([("a", int_type()), ("b", bool_type())])
    );
    assert_eq!(
        session.resolve_defined_type("{b: bool, a: int}").unwrap(),
        record_type([("a", int_type()), ("b", bool_type())])
    );
    assert_eq!(
        session.resolve_defined_type("{b: bool, a: int}").unwrap(),
        session.resolve_defined_type("{a: int, b: bool}").unwrap(),
    );
    assert_eq!(
        session
            .resolve_defined_type("{a: int, b: { c: bool, d: float } }")
            .unwrap(),
        record_type([
            ("a", int_type()),
            ("b", record_type([("c", bool_type()), ("d", float_type())]))
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant() {
    let mut session = TestSession::new();
    assert_eq!(
        session.resolve_defined_type("Some(int)|None").unwrap(),
        variant_type([("Some", tuple_type([int_type()])), ("None", Type::unit()),])
    );
    assert_eq!(
        session
            .resolve_defined_type("RGB (int, int, int) | Color(string)")
            .unwrap(),
        variant_type([
            ("RGB", tuple_type([int_type(), int_type(), int_type()])),
            ("Color", tuple_type([string_type()])),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parentheses() {
    let mut session = TestSession::new();
    assert_eq!(session.resolve_defined_type("int").unwrap(), int_type());
    assert_eq!(session.resolve_defined_type("(int)").unwrap(), int_type());
    assert_eq!(session.resolve_defined_type("((int))").unwrap(), int_type());
    assert_eq!(
        session.resolve_defined_type("(((int)))").unwrap(),
        int_type()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn fn_type() {
    let mut session = TestSession::new();
    assert_eq!(
        session.resolve_defined_type("() -> ()").unwrap(),
        Type::function_by_val_with_effects([], Type::unit(), EffType::empty())
    );
    assert_eq!(
        session.resolve_defined_type("(int) -> int").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty())
    );
    assert_eq!(
        session.resolve_defined_type("((int)) -> int").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty())
    );
    assert_eq!(
        session.resolve_defined_type("(int) -> (int)").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty())
    );
    assert_eq!(
        session.resolve_defined_type("(int) -> (int,)").unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            tuple_type([int_type()]),
            EffType::empty()
        )
    );
    assert_eq!(
        session.resolve_defined_type("(int, float) -> ()").unwrap(),
        Type::function_by_val_with_effects(
            [int_type(), float_type()],
            Type::unit(),
            EffType::empty()
        )
    );
    assert_eq!(
        session
            .resolve_defined_type("((int, float)) -> ()")
            .unwrap(),
        Type::function_by_val_with_effects(
            [tuple_type([int_type(), float_type()])],
            Type::unit(),
            EffType::empty()
        )
    );
    assert_eq!(
        session
            .resolve_defined_type("((int, float)) -> (bool, string)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [tuple_type([int_type(), float_type()])],
            tuple_type([bool_type(), string_type()]),
            EffType::empty()
        )
    );
    assert_eq!(
        session.resolve_defined_type("(&mut [int]) -> int").unwrap(),
        Type::function_type(FnType::new_mut_resolved(
            [(array_type(int_type()), true)],
            int_type(),
            EffType::empty()
        ))
    );
    assert_eq!(
        session
            .resolve_defined_type("(&mut [float], &mut int) -> ()")
            .unwrap(),
        Type::function_type(FnType::new_mut_resolved(
            [(array_type(float_type()), true), (int_type(), true)],
            Type::unit(),
            EffType::empty()
        ))
    );

    assert_eq!(
        session.resolve_holed_type("() -> ()").unwrap(),
        Type::function_by_val_with_effects([], Type::unit(), EffType::single_variable_id(0))
    );
    assert_eq!(
        session.resolve_holed_type("(int) -> int").unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("((int)) -> int").unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("(int) -> (int)").unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("(int) -> (int,)").unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            tuple_type([int_type()]),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("(int, float) -> ()").unwrap(),
        Type::function_by_val_with_effects(
            [int_type(), float_type()],
            Type::unit(),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("((int, float)) -> ()").unwrap(),
        Type::function_by_val_with_effects(
            [tuple_type([int_type(), float_type()])],
            Type::unit(),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session
            .resolve_holed_type("((int, float)) -> (bool, string)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [tuple_type([int_type(), float_type()])],
            tuple_type([bool_type(), string_type()]),
            EffType::single_variable_id(0)
        )
    );
    assert_eq!(
        session.resolve_holed_type("(&mut [int]) -> int").unwrap(),
        Type::function_type(FnType::new_mut_resolved(
            [(array_type(int_type()), true)],
            int_type(),
            EffType::single_variable_id(0)
        ))
    );
    assert_eq!(
        session
            .resolve_holed_type("(&mut [float], &mut int) -> ()")
            .unwrap(),
        Type::function_type(FnType::new_mut_resolved(
            [(array_type(float_type()), true), (int_type(), true)],
            Type::unit(),
            EffType::single_variable_id(0)
        ))
    );
    assert_eq!(
        session.resolve_defined_type("((int) -> int ! ())").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty())
    );
    assert_eq!(
        session
            .resolve_defined_type("((int) -> int ! fallible)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            effect(PrimitiveEffect::Fallible)
        )
    );
    assert_eq!(
        session
            .resolve_defined_type("((int) -> int ! (write, read))")
            .unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            effects(&[PrimitiveEffect::Read, PrimitiveEffect::Write])
        )
    );
    assert_eq!(
        session.resolve_holed_type("((int) -> int ! ())").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty())
    );
    assert_eq!(
        session.resolve_defined_type("(int) -> int ! read").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), effect(PrimitiveEffect::Read))
    );
    assert_eq!(
        session
            .resolve_defined_type("(int) -> int ! (read, write)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            int_type(),
            effects(&[PrimitiveEffect::Read, PrimitiveEffect::Write])
        )
    );
    assert_eq!(
        session.resolve_holed_type("((int) -> int ! read)").unwrap(),
        Type::function_by_val_with_effects([int_type()], int_type(), effect(PrimitiveEffect::Read))
    );
    assert_eq!(
        session
            .resolve_defined_type("() -> (int) -> int ! read")
            .unwrap(),
        Type::function_by_val_with_effects(
            [],
            Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty()),
            effect(PrimitiveEffect::Read)
        )
    );
    assert_eq!(
        session
            .resolve_defined_type("(int) -> ((int) -> int ! read)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [int_type()],
            Type::function_by_val_with_effects(
                [int_type()],
                int_type(),
                effect(PrimitiveEffect::Read)
            ),
            EffType::empty()
        )
    );
    assert!(
        format!(
            "{}",
            FormatWithData::new(
                &session
                    .resolve_defined_type("((int) -> int ! unknown)")
                    .unwrap_err(),
                session.source_table(),
            )
        )
        .contains("Cannot find effect `unknown`")
    );
    assert_eq!(
        session
            .resolve_defined_type("(() -> ((int) -> int) ! read)")
            .unwrap(),
        Type::function_by_val_with_effects(
            [],
            Type::function_by_val_with_effects([int_type()], int_type(), EffType::empty()),
            effect(PrimitiveEffect::Read)
        )
    );

    assert!(
        format!(
            "{}",
            FormatWithData::new(
                &session.resolve_defined_type("(&mut int)").unwrap_err(),
                session.source_table(),
            )
        )
        .starts_with(
            "Parsing failed: types outside function arguments cannot be &mut in `&mut int`"
        )
    );
    assert!(
        format!(
            "{}",
            FormatWithData::new(
                &session.resolve_defined_type("(&mut int,)").unwrap_err(),
                session.source_table(),
            )
        )
        .starts_with(
            "Parsing failed: types outside function arguments cannot be &mut in `&mut int`"
        )
    );
    assert!(
        format!(
            "{}",
            FormatWithData::new(
                &session
                    .resolve_defined_type("(bool, float, &mut int)")
                    .unwrap_err(),
                session.source_table(),
            )
        )
        .starts_with(
            "Parsing failed: types outside function arguments cannot be &mut in `&mut int`"
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_types() {
    let mut session = TestSession::new();
    assert_eq!(
        session.resolve_holed_type("_").unwrap(),
        Type::variable_id(0)
    );
    assert_eq!(
        session.resolve_holed_type("(int, _)").unwrap(),
        tuple_type([int_type(), Type::variable_id(0)])
    );
    // Each hole is a variable of its own.
    assert_eq!(
        session.resolve_holed_type("(_, _)").unwrap(),
        tuple_type([Type::variable_id(0), Type::variable_id(1)])
    );
    assert_eq!(
        session
            .resolve_holed_type("(&mut [_], &mut int) -> _")
            .unwrap(),
        Type::function_type(FnType::new_mut_resolved(
            [(array_type(Type::variable_id(0)), true), (int_type(), true)],
            Type::variable_id(1),
            EffType::single_variable_id(0)
        ))
    );
}

/// Each `_` of a written type is inferred on its own, and is one type wherever an alias repeats
/// it: in a `let`, an ascription, and the parameters and the result of a function.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn each_hole_of_a_written_type_is_one_type() {
    let mut session = TestSession::new();
    let result = session.run(indoc! { r#"
        type Pair<T> = (T, T);
        type Keyed<K, V> = (K, V, K);
        fn first(p: ([_], [_])) -> ([_], [_]) {
            p
        }
        fn same(p: Pair<[_]>) -> Pair<_> {
            (p.0[0], p.1[0])
        }
        let a: ([_], [_]) = ([1], ["a"]);
        let b: Pair<_> = (2, 3);
        let c: Keyed<_, _> = (4, "b", 5);
        let d = first(([6], ["c"]));
        (a.0[0], a.1[0], b.0 + b.1, c.0 + c.2, c.1, (([7], ["d"]): ([_], [_])).0[0], d.0[0], same(([8], [9])).1)
    "# });
    assert_val_eq!(
        result,
        tuple!(
            int(1),
            string("a"),
            int(5),
            int(9),
            string("b"),
            int(7),
            int(6),
            int(9)
        ),
    );
    for src in [
        "type Pair<T> = (T, T); let a: Pair<_> = (1, \"a\"); a",
        "type Pair<T> = (T, T); fn f(a: Pair<_>) { a } f((1, \"a\"))",
        "type Pair<T> = (T, T); ((1, \"a\"): Pair<_>)",
        "type Keyed<K, V> = (K, V, K); let a: Keyed<_, _> = (1, \"a\", \"b\"); a",
    ] {
        session.fail_compilation(src);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn complex_type() {
    let mut session = TestSession::new();
    assert_eq!(
        session
            .resolve_defined_type("[{name: string, age: int, nick: Some(string) | None}]")
            .unwrap(),
        array_type(record_type([
            ("name", string_type()),
            ("age", int_type()),
            (
                "nick",
                variant_type([
                    ("Some", tuple_type([string_type()])),
                    ("None", Type::unit()),
                ])
            )
        ]))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn variant_type_ascription() {
    let mut session = TestSession::new();
    let result = session.run(indoc! { r#"
        fn score(value) -> int {
            match value {
                Some { value } => value,
                Pair(x, y) => x + y,
                Empty => 0,
            }
        }

        let record: Some { value: int } | Pair(int, int) | Empty = Some { value: 40 };
        let tuple: Some { value: int } | Pair(int, int) | Empty = Pair(1, 2);
        let unit: Some { value: int } | Pair(int, int) | Empty = Empty;

        (
            score(record),
            score(tuple),
            score(unit),
        )
    "# });
    assert_val_eq!(result, tuple!(int(40), int(3), int(0)),);

    // Limitation: to avoid a conflict, return types instantiate the grammar without record variants.
    let err = session.fail_compilation(indoc! { r#"
        fn invalid() -> Some { value: int } | Pair(int, int) {
            Empty
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::ParsingFailed(_) => {}
        other => {
            panic!("expected parsing failure for record-style variant return types, got {other:?}")
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ret_type_overloading() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            fn f() { let a = 0; a }
            ((f(): int), (f(): float))
        "# }),
        tuple!(int(0), float(0.0)),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn returning_data_value_array_is_properly_unified() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! { r#"
        fn make_data_value_array() -> DataValue {
            DataValue::Array([])
        }
    "# });

    let fn_def = &module
        .get_function(ustr("make_data_value_array"))
        .unwrap()
        .definition;
    assert_eq!(
        fn_def.ty_scheme.ty().ret,
        data_value::data_value_type(),
        "Expected return type to be DataValue"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn data_value_type_in_function_signature() {
    let mut session = TestSession::new();
    // Test that DataValue is preserved in function signatures instead of appearing unfolded.
    let module_id = session
        .compile(indoc! { r#"
        fn process_data_value(v: DataValue) -> DataValue {
            v
        }

        fn process_data_value_entries(entries: [(string, DataValue)]) -> DataValue {
            entries[0].1
        }
    "# })
        .module_id;

    // Check first function
    let module = session.session().expect_fresh_module(module_id);
    let fn_def1 = &module
        .get_function(ustr("process_data_value"))
        .unwrap()
        .definition;
    let sig1 = fn_def1
        .ty_scheme
        .ty()
        .clone()
        .format_with(&session.std_module_env())
        .to_string();

    // The signature should contain "DataValue", not the unfolded type.
    assert!(
        sig1.contains("DataValue"),
        "Expected 'DataValue' in signature, got: {}",
        sig1
    );
    assert!(
        !sig1.contains("Array ([Self])"),
        "Type alias should not be unfolded, got: {}",
        sig1
    );

    // Check second function
    let fn_def2 = &module
        .get_function(ustr("process_data_value_entries"))
        .unwrap()
        .definition;
    let sig2 = fn_def2
        .ty_scheme
        .ty()
        .format_with(&session.std_module_env())
        .to_string();

    let arg_ty = fn_def2.ty_scheme.ty().args[0].ty;
    let arg_ty_data = arg_ty.data();
    if let Some(arr) = arg_ty_data.as_native() {
        let elem_data = arr.arguments[0].data();
        if let Some(tup) = elem_data.as_tuple() {
            assert_eq!(
                tup[1],
                data_value::data_value_type(),
                "Tuple element should be the canonical DataValue type from std"
            );
        } else {
            panic!("Expected array element to be a tuple");
        }
    }

    // The signature should contain "DataValue", not the unfolded type.
    assert!(
        sig2.contains("DataValue"),
        "Expected 'DataValue' in signature, got: {}",
        sig2
    );
    assert!(
        !sig2.contains("Array ([Self])"),
        "Type alias should not be unfolded, got: {}",
        sig2
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_for_specified() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct S(string)
            struct Wrapper<T>(T)
            impl Ord for S {
                fn cmp(self, other: S) {
                    cmp(len(self.0), len(other.0))
                }
            }
            impl Cast for <S, int> {
                fn cast(self) -> S {
                    S(f"hello {self}")
                }
            }
            impl<T> Cast for <From = T, To = Wrapper<T>> {
                fn cast(self) -> Wrapper<T> {
                    Wrapper(self)
                }
            }
            let left = ((1: int) as S).0;
            let wrapped: Wrapper<int> = cast(2);
            let right = wrapped.0;
            f"{left} / {right}"
        "# }),
        string("hello 1 / 2")
    );
}

/// A written impl claims the applications its head matches, and only these: a cast between two
/// types leaves the identity cast of each.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_written_cast_leaves_the_identity_casts_of_its_types() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Celsius(float)
            struct Fahrenheit(float)
            impl Cast for <To = Celsius, From = Fahrenheit> {
                fn cast(f: Fahrenheit) -> Celsius { Celsius((f.0 - 32.0) * 5.0 / 9.0) }
            }
            let c = Celsius(1.5) as Celsius;
            let f = Fahrenheit(2.5) as Fahrenheit;
            let d = Fahrenheit(212.0) as Celsius;
            c.0 + f.0 + d.0
        "# }),
        float(104.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_where_clause_is_used_for_selection() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Wrapper<T>(T)

            impl<T> SizedSeq for Wrapper<T>
            where
                T: Iterator<Item = int>
            {
                fn len(self) {
                    3
                }
            }

            impl SizedSeq for Wrapper<int> {
                fn len(self) {
                    self.0
                }
            }

            len(Wrapper(0..3 |> iter())) + len(Wrapper(5))
        "# }),
        int(8)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_orphan_rule() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        impl Ord for int {
            fn cmp(self, other: int) {
                cmp(self, other)
            }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::TraitImplOrphanRuleViolation { .. } => {}
        other => panic!("expected TraitImplOrphanRuleViolation, got {other:?}"),
    }

    session
        .try_compile_module("a", "pub struct ForeignCounter(int)")
        .unwrap();
    let err = session
        .try_compile_module(
            "b",
            indoc! { r#"
                impl SizedSeq for a::ForeignCounter {
                    fn len(counter: a::ForeignCounter) {
                        counter.0
                    }
                }
            "# },
        )
        .expect_err("expected orphan rule violation for foreign named type");
    match err.into_inner() {
        CompilationErrorImpl::TraitImplOrphanRuleViolation { .. } => {}
        other => panic!("expected TraitImplOrphanRuleViolation, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_concrete_trait_impls_are_rejected() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        struct S(int)

        impl Ord for S {
            fn cmp(self, other: S) {
                cmp(self.0, other.0)
            }
        }

        impl Ord for S {
            fn cmp(self, other: S) {
                cmp(other.0, self.0)
            }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_trait_impls_are_shown_with_their_written_generics() {
    // The existing impl declares `U` before `T`, and the new one an effect generic.
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        trait Tr<Self> { fn go(x: Self) -> int; }
        struct P<A, B>(A, B)
        struct Cb<! F>(() -> int ! F)
        impl<U, T ! X> Tr for P<(T, Cb<! X>), U> where T: Num {
            fn go(x: P<(T, Cb<! X>), U>) -> int { 1 }
        }
        impl<V ! Y> Tr for P<(V, Cb<! Y>), V> where V: Num {
            fn go(x: P<(V, Cb<! Y>), V>) -> int { 2 }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls {
            input_tys,
            existing_impl,
            ..
        } => {
            assert_eq!(input_tys, ["Self = P<(V, Cb<! Y>), V>"]);
            assert_eq!(
                existing_impl.to_string(),
                "impl<U, T ! X> Tr for P<(T, Cb<! X>), U> where T: Num"
            );
        }
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_trait_impls_are_shown_with_what_inference_adds() {
    // The existing impl is shown as the listing of its module shows it: with the generics, the
    // outputs and the requirements that inference adds to its header.
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        struct Wrap<I>(I)
        impl<I> Iterator for Wrap<I> { fn next(it) { next(it.0) } }
        impl<J> Iterator for Wrap<J> { fn next(it) { next(it.0) } }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { existing_impl, .. } => {
            assert_eq!(
                existing_impl.to_string(),
                "impl<I, B ! e₀> Iterator for <Self = Wrap<I> |-> Item = B ! NextEffect = e₀> where I: Iterator <Item = B ! NextEffect = e₀>, I: Value"
            );
        }
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_trait_impls_with_where_clauses_are_rejected() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        struct CounterIter {
            next: int,
            end: int,
        }

        impl Iterator for CounterIter {
            fn next(it: &mut CounterIter) -> None | Some(int) {
                if it.next < it.end {
                    let current = it.next;
                    it.next += 1;
                    Some(current)
                } else {
                    None
                }
            }
        }

        struct Wrapper<T>(T)

        impl<T> SizedSeq for Wrapper<T>
            where
                T: Iterator<Item = int>
            {
                fn len(self) {
                    0
                }
            }

        impl SizedSeq for Wrapper<CounterIter> {
            fn len(self) {
                0
            }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn overlapping_blanket_trait_impls_are_rejected() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        struct Wrapper<T>(T)

        impl<T> Cast for <From = T, To = Wrapper<T>> {
            fn cast(self) -> Wrapper<T> {
                Wrapper(self)
            }
        }

        impl Cast for <From = int, To = Wrapper<int>> {
            fn cast(self) -> Wrapper<int> {
                Wrapper(self + 1)
            }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impls_differing_only_in_outputs_overlap() {
    // Inputs select at most one impl, so different outputs do not make impls disjoint,
    // whichever impl is declared first.
    let to_int = r#"impl<T> Convert for <Self = W<T> |-> Output = int> {
            fn convert(x: W<T>) -> int { 1 }
        }"#;
    let to_string = r#"impl<T> Convert for <Self = W<T> |-> Output = string> {
            fn convert(x: W<T>) -> string { "different" }
        }"#;
    for (first, second) in [(to_int, to_string), (to_string, to_int)] {
        let mut session = TestSession::new();
        let err = session.fail_compilation(&format!(
            "trait Convert<Self |-> Output> {{ fn convert(x: Self) -> Output; }}
            struct W<T>(T)
            {first}
            {second}"
        ));
        match err.into_inner() {
            CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
            other => panic!("expected OverlappingTraitImpls, got {other:?}"),
        }
    }
}

fn expect_overlap(source: &str) {
    let mut session = TestSession::new();
    match session.fail_compilation(source).into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constraints_on_type_variables_do_not_make_impls_disjoint() {
    // Another module may implement both `P` and `Q` for its own type, so these impls overlap
    // whether or not this module implements `P` or `Q`, and in either declaration order.
    let header = "trait P<Self> {}
        trait Q<Self> {}
        trait R<Self> { fn r(x: Self) -> int; }
        struct W<T>(T)";
    let r_impls = "impl<T> R for W<T> where T: P { fn r(x: W<T>) -> int { 1 } }
        impl<T> R for W<T> where T: Q { fn r(x: W<T>) -> int { 2 } }";
    let p_q_impls = "impl<T> P for T {}
        impl<T> Q for T {}";
    expect_overlap(&format!("{header}\n{r_impls}\n{p_q_impls}"));
    expect_overlap(&format!("{header}\n{p_q_impls}\n{r_impls}"));
    expect_overlap(&format!("{header}\n{r_impls}"));
}

/// `Repr` has no impl: selection gives it from the type's head, and so must coherence. Otherwise
/// two impls that both apply to `B<X, int>` would be accepted, and which one runs could depend on
/// the order of the calls.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn representation_prerequisites_overlap_as_selection_decides_them() {
    expect_overlap(indoc! { r#"
        trait Pick<Self> { fn pick(x: Self) -> int; }
        struct X(int)
        struct B<T, U>(T, U)
        impl<T> Pick for B<T, int> where T: Repr<Is = (int,)> { fn pick(x: B<T, int>) -> int { 2 } }
        impl<U> Pick for B<X, U> { fn pick(x: B<X, U>) -> int { 4 } }
    "# });
    // A representation that differs keeps them apart.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            trait Pick<Self> { fn pick(x: Self) -> int; }
            struct X(int)
            struct Y(bool)
            struct B<T, U>(T, U)
            impl<T> Pick for B<T, int> where T: Repr<Is = (int,)> {
                fn pick(x: B<T, int>) -> int { 2 }
            }
            impl<U> Pick for B<Y, U> { fn pick(x: B<Y, U>) -> int { 4 } }
            pick(B(X(1), 1)) * 10 + pick(B(Y(true), 1))
        "# }),
        int(24)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_prerequisites_on_type_variables_do_not_make_impls_disjoint() {
    // `[A]: P` has a concrete head, but its only candidate needs `A: Q`, which another module may
    // provide together with `A: S`.
    expect_overlap(indoc! { r#"
        trait P<Self> {}
        trait Q<Self> {}
        trait S<Self> {}
        trait R<Self> { fn r(x: Self) -> int; }
        struct W<T>(T)
        impl<T> P for [T] where T: Q {}
        impl<A> R for W<A> where [A]: P { fn r(x: W<A>) -> int { 1 } }
        impl<A> R for W<A> where A: S { fn r(x: W<A>) -> int { 2 } }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impls_overlap_through_prerequisites_satisfied_later_in_the_module() {
    // Both `R` impls apply to `[int]` once `P` and `Q` are implemented for it, whether those
    // impls come before or after the `R` impls.
    let header = "trait P<Self> {}
        trait Q<Self> {}
        trait R<Self> { fn r(x: Self) -> int; }";
    let r_impls = "impl<A> R for [A] where [A]: P { fn r(x: [A]) -> int { 1 } }
        impl<A> R for [A] where [A]: Q { fn r(x: [A]) -> int { 2 } }";
    let p_q_impls = "impl P for [int] {}
        impl Q for [int] {}";
    expect_overlap(&format!("{header}\n{r_impls}\n{p_q_impls}"));
    expect_overlap(&format!("{header}\n{p_q_impls}\n{r_impls}"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constraints_with_concrete_heads_make_impls_disjoint() {
    // Only this module may implement `Small` or `Big` for arrays, and no array has both.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            trait Small<Self> {}
            trait Big<Self> {}
            trait R<Self> { fn r(x: Self) -> int; }
            impl Small for [int] {}
            impl Small for [bool] {}
            impl Big for [float] {}
            impl<A> R for [A] where [A]: Small { fn r(x: [A]) -> int { 1 } }
            impl<A> R for [A] where [A]: Big { fn r(x: [A]) -> int { 2 } }
            r([1.5])
        "# }),
        int(2)
    );
}

/// Two `R` impls whose prerequisites ask `W<T>` for `trait_name` with the `read` and `write`
/// output effects, after `prelude` declaring the traits and the impls for `W<T>`.
fn effect_prerequisite_impls(prelude: &str, trait_name: &str) -> [String; 2] {
    let header = format!(
        "trait R<Self> {{ fn r(x: Self) -> int; }}
        struct W<T>(T)
        struct B<T>(T)
        {prelude}"
    );
    let read = format!(
        "impl<T> R for B<T> where W<T>: {trait_name}<! E = read> {{ fn r(x: B<T>) -> int {{ 1 }} }}"
    );
    let write = format!(
        "impl<T> R for B<T> where W<T>: {trait_name}<! E = write> {{ fn r(x: B<T>) -> int {{ 2 }} }}"
    );
    [
        format!("{header}\n{read}\n{write}\n0"),
        format!("{header}\n{write}\n{read}\n0"),
    ]
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effect_prerequisites_overlap_by_resolution_polarities() {
    // A pure source satisfies both a `read` and a `write` bound on a performed effect.
    for source in effect_prerequisite_impls(
        "trait Source<Self |-> ! E> { fn source(x: Self) -> int ! E; }
        impl<T> Source for <Self = W<T> |-> ! E = ()> { fn source(x: W<T>) -> int { 0 } }",
        "Source",
    ) {
        expect_overlap(&source);
    }
    // Accepting `read` and `write` callbacks satisfies both bounds on a received effect.
    for source in effect_prerequisite_impls(
        "trait Apply<Self |-> ! E> { fn apply(x: Self, f: () -> int ! E) -> int; }
        impl<T> Apply for <Self = W<T> |-> ! E = (read, write)> {
            fn apply(x: W<T>, f: () -> int ! (read, write)) -> int { 0 }
        }",
        "Apply",
    ) {
        expect_overlap(&source);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effect_prerequisites_that_no_provider_meets_are_errors() {
    // The provider applies to `W<T>`, so its output effect is that of the requirement, which
    // neither a `read` nor a `write` bound fits: each impl requires what cannot hold.
    for (prelude, trait_name) in [
        // Accepting only pure callbacks satisfies neither a `read` nor a `write` bound.
        (
            "trait Apply<Self |-> ! E> { fn apply(x: Self, f: () -> int ! E) -> int; }
            impl<T> Apply for <Self = W<T> |-> ! E = ()> { fn apply(x: W<T>, f: () -> int) -> int { 0 } }",
            "Apply",
        ),
        // An effect both performed and received must be equal, not a sub-effect.
        (
            "trait Both<Self |-> ! E> { fn both(x: Self, f: () -> int ! E) -> int ! E; }
            impl<T> Both for <Self = W<T> |-> ! E = ()> { fn both(x: W<T>, f: () -> int) -> int { f() } }",
            "Both",
        ),
    ] {
        for source in effect_prerequisite_impls(prelude, trait_name) {
            match TestSession::new().fail_compilation(&source).into_inner() {
                CompilationErrorImpl::TraitOutputEffectMismatch { .. } => {}
                other => panic!("expected TraitOutputEffectMismatch, got {other:?}"),
            }
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ground_effect_prerequisites_keep_effect_polymorphic_providers() {
    // The provider accepts callbacks of any effect, so `W<int>` meets the `read` requirement and
    // both `R` impls apply to `B<int>`, in either order.
    let header = "trait Apply<Self |-> ! E> { fn apply(x: Self, f: () -> int ! E) -> int; }
        trait R<Self> { fn r(x: Self) -> int; }
        struct W<T>(T)
        struct B<T>(T)
        impl<T ! E> Apply for <Self = W<T> |-> ! E = E> { fn apply(x: W<T>, f: () -> int ! E) -> int { 0 } }";
    let generic = "impl<T> R for B<T> where W<T>: Apply<! E = read> { fn r(x: B<T>) -> int { 1 } }";
    let concrete = "impl R { fn r(x: B<int>) -> int { 2 } }";
    expect_overlap(&format!("{header}\n{generic}\n{concrete}"));
    expect_overlap(&format!("{header}\n{concrete}\n{generic}"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ever_growing_prerequisites_are_undecided_not_disjoint() {
    // `[T]: P` requires `[[T]]: P`, and so on: the goals grow until their types exceed the height
    // limit, which is an error at the prerequisite that grows, and coherence never concludes that
    // the `R` impls are disjoint.
    let expect_too_high = |source: &str| {
        let mut session = TestSession::new();
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::CompilerLimitExceeded(limit) => {
                assert_eq!(limit.kind, CompilerLimitKind::TypeHeight);
                let at = &source[limit.span.start_usize()..limit.span.end_usize()];
                assert_eq!(at, "[[T]]: P");
            }
            other => panic!("expected a type height limit, got {other:?}"),
        }
    };
    expect_too_high(indoc! { r#"
        trait P<Self> {}
        trait Q<Self> {}
        trait R<Self> {}
        impl<T> R for [T] where [T]: P {}
        impl<T> R for [T] where [T]: Q {}
        impl<T> Q for [T] {}
        impl<T> P for [T] where [[T]]: P {}
    "# });
    // The same when the competing impl makes the prerequisite ground.
    expect_too_high(indoc! { r#"
        trait P<Self> {}
        trait R<Self> {}
        impl<T> R for [T] where [T]: P {}
        impl R for [int] {}
        impl<T> P for [T] where [[T]]: P {}
    "# });
}

/// A chain of distinct goals longer than the recursion limit, whose types stay small, is an error
/// at the impl: the search runs out before it can tell whether the impls overlap. Here they do
/// not, as nothing ends the chain, yet exhaustion is no evidence of that either.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn prerequisite_chains_beyond_the_recursion_limit_are_errors() {
    let n = 200;
    let traits = (0..=n)
        .map(|i| format!("trait P{i}<Self> {{}}"))
        .collect::<Vec<_>>()
        .join("\n");
    let chain = (0..n)
        .map(|i| format!("impl<T> P{i} for [T] where [T]: P{} {{}}", i + 1))
        .collect::<Vec<_>>()
        .join("\n");
    let concrete = "impl R for [int] {}";
    let source = format!(
        "trait R<Self> {{}}\n{traits}\nimpl<T> R for [T] where [T]: P0 {{}}\n{concrete}\n{chain}\n0"
    );
    match TestSession::new().fail_compilation(&source).into_inner() {
        CompilationErrorImpl::TraitSolverRecursionLimitExceeded { fn_span, .. } => {
            let at = &source[fn_span.start_usize()..fn_span.end_usize()];
            assert_eq!(at, concrete);
        }
        other => panic!("expected the recursion limit, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn prerequisite_chains_as_high_as_types_allow_are_undecided() {
    // `P` holds for any nesting of `W` around `int`, so both `R` impls apply to `B<W<…<int>…>>`,
    // and checking it must not prove the impls disjoint. Aliases nest `W` deeper than source may
    // nest a type, as deep as a type may be: `B<D126>` has the largest height. The height limit
    // keeps such a chain within the recursion limit; ever larger goals reach the height limit, as
    // above.
    let aliases = (1..=126)
        .map(|depth| format!("type D{depth} = W<D{}>;", depth - 1))
        .collect::<Vec<_>>()
        .join("\n");
    expect_overlap(&format!(
        "trait P<Self> {{}}
        trait R<Self> {{}}
        struct W<T>(T)
        struct B<T>(T)
        type D0 = int;
        {aliases}
        impl P for int {{}}
        impl<T> P for W<T> where T: P {{}}
        impl<T> R for B<T> where T: P {{}}
        impl R for B<D126> {{}}"
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_outputs_must_be_determined_by_inputs() {
    // `T: Default` restricts `T` but does not determine it from `Self = int`.
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        trait Make<Self |-> Out> { fn make(x: Self) -> Out; }
        impl<T> Make for <Self = int |-> Out = T> where T: Default {
            fn make(x: int) -> T { default() }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::TraitImplOutputNotDetermined { .. } => {}
        other => panic!("expected TraitImplOutputNotDetermined, got {other:?}"),
    }

    // Constraint outputs determine variables only from an input-derived start.
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        trait Link<Self |-> Out> { fn link(x: Self) -> Out; }
        trait Make<Self |-> Out> { fn make(x: Self) -> Out; }
        impl<A, B> Make for <Self = int |-> Out = A> where A: Link<Out = B>, B: Link<Out = A> {
            fn make(x: int) -> A { make(x) }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::TraitImplOutputNotDetermined { .. } => {}
        other => panic!("expected TraitImplOutputNotDetermined, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_impl_outputs_can_be_determined_through_constraint_outputs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            trait First<Self |-> Out> { fn first(x: Self) -> Out; }
            struct Wrap<I>(I)
            impl<I, T> First for <Self = Wrap<I> |-> Out = Option<T>> where I: Iterator<Item = T> {
                fn first(x: Wrap<I>) -> Option<T> {
                    let mut it = x.0;
                    next(it)
                }
            }
            match first(Wrap(iter([3, 4]))) {
                Some(x) => x,
                None => 0,
            }
        "# }),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impls_with_inferred_field_requirements_overlap() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        trait Get<Self> { fn get(s: Self) -> int; }
        struct W<T>(T)
        impl<T> Get for <Self = T> {
            fn get(s) { s.v }
        }
        impl<T> Get for <Self = W<T>> where T: Get {
            fn get(s) { get(s.0) }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impl_overlap_accounts_for_trait_output_bindings() {
    let mut session = TestSession::new();
    session.compile(indoc! { r#"
        trait Adapter<Self |-> Output> {
            fn adapt(value: Self) -> Output;
        }

        impl<I, T> Adapter for <Self = I |-> Output = I>
        where
            I: Iterator<Item = T>
        {
            fn adapt(value: I) -> I {
                value
            }
        }

        impl<A> Adapter for <Self = [A] |-> Output = ArrayIterator<A>>
        where nothing {
            fn adapt(value: [A]) -> ArrayIterator<A> {
                iter(value)
            }
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn matching_trait_output_bindings_still_reject_real_overlap() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! { r#"
        trait Adapter<Self |-> Output> {
            fn adapt(value: Self) -> Output;
        }

        struct CounterIter {
            next: int,
            end: int,
        }

        impl Iterator for CounterIter {
            fn next(it: &mut CounterIter) -> None | Some(int) {
                if it.next < it.end {
                    let current = it.next;
                    it.next += 1;
                    Some(current)
                } else {
                    None
                }
            }
        }

        impl<I, T> Adapter for <Self = I |-> Output = I>
        where
            I: Iterator<Item = T>
        {
            fn adapt(value: I) -> I {
                value
            }
        }

        impl Adapter for <Self = CounterIter |-> Output = CounterIter> {
            fn adapt(value: CounterIter) -> CounterIter {
                value
            }
        }
    "# });
    match err.into_inner() {
        CompilationErrorImpl::OverlappingTraitImpls { .. } => {}
        other => panic!("expected OverlappingTraitImpls, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_variant_value_derivation() {
    let mut session = TestSession::new();
    let code = indoc! { r#"
        fn buggy(s: string) -> DataValue {
            (deserialize(parse_json(s)) : DataValue)
        }
    "# };
    session.compile(code);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_method_circular_deps() {
    let mut session = TestSession::new();
    session.compile(indoc! { r#"
        struct S(string)
        impl Ord for S {
            fn cmp(self, other: S) {
                cmp(ls(self.0), ls(other.0))
            }
        }
        fn ls(s: string) -> int {
            len(s)
        }
        fn test() {
            let a = S("hello");
            let b = S("world!");
            cmp(a, b)
        }
    "# });
}

/// `never` names the bottom type, so a variant tag or type name spelled the same would display like it.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn never_is_reserved() {
    let mut session = TestSession::new();
    for (source, span) in [
        ("fn f(x: never) { 0 }", 8..13),
        ("let a: [never] = []; 0", 8..13),
        ("let x: never | Foo = Foo; 0", 7..12),
        ("type T = A | never(int); 0", 13..18),
        ("enum E { never } 0", 9..14),
        ("never", 0..5),
        ("never(1)", 0..5),
        ("never { a: 1 }", 0..5),
        ("match Foo { never => 0, _ => 1 }", 12..17),
        ("type never = int; let x: never = 1; x", 5..10),
        ("struct never; never", 7..12),
        ("enum never { A } 0", 5..10),
        ("fn f<never>(x: never) { x } 0", 5..10),
        ("struct S<never>(never) 0", 9..14),
        (
            "trait Tr<Self> { fn m(x: Self) -> int; } impl Tr for never { fn m(x) { 0 } } 0",
            53..58,
        ),
        (
            "trait Tr<Self> { fn m(x: Self) -> int; } impl Tr for [never] { fn m(x) { 0 } } 0",
            54..59,
        ),
    ] {
        let error = session.fail_compilation(source).into_inner();
        let CompilationErrorImpl::ReservedName {
            name,
            span: error_span,
        } = error
        else {
            panic!("unexpected diagnostic for {source}: {error:?}")
        };
        assert_eq!(name, ustr("never"), "{source}");
        assert_eq!(error_span.as_range(), span, "{source}");
    }
    // The name stays free outside variants.
    assert_val_eq!(session.run("let never = 1; never"), int(1));
    assert_val_eq!(session.run("#[inline(never)] fn f() { 2 } f()"), int(2));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_unconstrained_type_defaults_to_never_wherever_it_appears() {
    // The type of `z` is determined by nothing, inside or outside a function or a closure.
    let r = "fn r(f1, n: int) -> int { 0 }\n";
    let r_written = "fn r<A>(f1: (A) -> int, n: int) -> int { 0 }\n";
    let recursive = "fn r(f0, f1, n: int) -> int { if n > 0 { r(f0, |z| 0, n - 1) } else { 0 } }\n";
    let method = "trait T<Self> { fn m(x: Self) -> int; }\n";
    for (src, expected) in [
        (format!("{r}r(|z| 2, 0)"), 0),
        (format!("{r}fn h() -> int {{ r(|z| 2, 0) }}\nh()"), 0),
        (format!("{r_written}r(|z| 2, 0)"), 0),
        (format!("{r_written}{{ let k = || r(|z| 2, 0); k() }}"), 0),
        (format!("{recursive}r(|z| z + 2, |z| 2, 2)"), 0),
        (
            format!("{recursive}{{ let k = || r(|z| z + 2, |z| 2, 2); k() }}"),
            0,
        ),
        ("fn h() -> int { let g = |z| 0; 0 }\nh()".to_string(), 0),
        (
            "fn h() -> int { let k = || { let g = |z| 0; 0 }; k() }\nh()".to_string(),
            0,
        ),
        (
            format!("{method}impl T for int {{ fn m(x) {{ let g = |z| 0; x }} }}\nm(3)"),
            3,
        ),
        // Cloned and dropped through the tuple's `Value`, which does not depend on `z`.
        (
            "fn h() -> int { let t = (|z| 0, 1); let u = t; let v = t; v.1 + u.1 }\nh()"
                .to_string(),
            2,
        ),
        ("fn r(x) -> int { 0 }\nr(None)".to_string(), 0),
    ] {
        assert_val_eq!(TestSession::new().run(&src), int(expected), "{src}");
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_type_that_an_obligation_depends_on_stays_ambiguous() {
    // `Value` of an array, or a trait, depends on the element type, which nothing determines.
    for src in [
        "let a = []; len(a)",
        "{ let k = || { let a = []; len(a) }; k() }",
        "let f = || []; let a = f(); ()",
        "let a = [|z| 0]; len(a)",
        "[] == []",
        "fn h() -> int { let v = if true { 1 } else { [] }; 0 }\nh()",
    ] {
        TestSession::new()
            .fail_compilation(src)
            .expect_unbound_ty_var();
    }
    // A later use determines the element type first.
    assert_val_eq!(
        TestSession::new().run("let mut a = []; array_append(a, 1); a[0]"),
        int(1)
    );
    // A custom `Value` impl reached through a derived tuple depends on its member's type.
    let mut session = TestSession::new();
    session.allow_unsafe();
    session
        .fail_compilation(
            "struct Wrap<T>(T)
impl<T> Value for Wrap<T> where T: Value {
    fn eq(x: Wrap<T>, y: Wrap<T>) -> bool { true }
    fn to_string(x: Wrap<T>) -> string { \"Wrap\" }
    fn hash(x: Wrap<T>, state: &mut hasher) {}
    fn clone(x: Wrap<T>) -> Wrap<T> { Wrap(x.0) }
    fn drop(x: &mut Wrap<T>) {}
}
fn r(x, n: int) -> int { 0 }
r((Wrap(|z| 0),), 0)",
        )
        .expect_unbound_ty_var();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn types_of_signatures_are_not_defaulted() {
    // A written generic captured by a closure stays generic.
    assert_val_eq!(
        TestSession::new().run(
            "fn f<T>(x: T) -> int { let k = || { let a: [T] = []; len(a) }; k() }\nf(1) + f(\"a\")"
        ),
        int(0)
    );
    // Signatures of a recursive group stay generic, whatever the order of declaration.
    let f = "fn f(x, n: int) -> int { if n > 0 { g(x, n - 1) } else { 0 } }\n";
    let g = "fn g(y, n: int) -> int { if n > 0 { f(y, n - 1) } else { 0 } }\n";
    for group in [format!("{f}{g}"), format!("{g}{f}")] {
        assert_val_eq!(
            TestSession::new().run(&format!("{group}f(1, 2) + g(\"a\", 2)")),
            int(0),
            "{group}"
        );
    }
    // A type that nothing determines at a call to a sibling is `never`, as at a call outside
    // the group.
    let f = "fn f(n: int) -> int { if n > 0 { g(|z| 0, n - 1) } else { 0 } }\n";
    let g = "fn g(h, n: int) -> int { if n > 0 { f(n - 1) } else { 0 } }\n";
    for group in [format!("{f}{g}"), format!("{g}{f}")] {
        assert_val_eq!(
            TestSession::new().run(&format!("{group}f(2)")),
            int(0),
            "{group}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn defaulting_a_literal_keeps_a_signature_that_its_output_reaches_generic() {
    // The signature does not reach the literal's type, which defaults to `int`, but it reaches the
    // output of `make`, and through `combine` the type of `x`, which stays generic.
    let src = indoc! { r#"
        trait Make<T |-> O> { fn make(x: T) -> O; }
        impl Make for <T = int |-> O = int> { fn make(x) { x } }
        trait Combine<A, C> { fn combine(a: A, c: C) -> C; }
        impl Combine for <int, int> { fn combine(a, c) { c } }
        impl Combine for <int, float> { fn combine(a, c) { c } }
        fn f(x) { combine(make(1), x + 1) }
    "# };
    let mut session = TestSession::new();
    assert_val_eq!(session.run(&format!("{src}f(2.5)")), float(3.5));
    assert_val_eq!(session.run(&format!("{src}f(2)")), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn diagnostics_name_the_generics_that_the_source_writes() {
    let mismatch = |src: &str| match TestSession::new().fail_compilation(src).into_inner() {
        CompilationErrorImpl::TypeMismatch {
            current_ty,
            expected_ty,
            ..
        } => (current_ty, expected_ty),
        other => panic!("expected TypeMismatch, got {other:?}"),
    };
    // An effect generic.
    assert_eq!(
        mismatch("struct Cb<! E>(() -> int ! E)\nfn g<! E>(x: Cb<! E>) -> int { x }"),
        ("Cb<! E>".into(), "int".into())
    );
    // The type of `x` is the class of `Left` and `Right`: an error is named by the generics of
    // the function that it is in.
    let pair = |left: &str, right: &str| {
        format!(
            "struct W<T>(T)
            fn left<Left>(x: W<Left>) -> W<Left> {{ {left}right(x) }}
            fn right<Right>(x: W<Right>) -> W<Right> {{ {right}left(x) }}"
        )
    };
    assert_eq!(
        mismatch(&pair("", "let z: int = x; ")),
        ("W<Right>".into(), "int".into())
    );
    assert_eq!(
        mismatch(&pair("let z: int = x; ", "")),
        ("W<Left>".into(), "int".into())
    );
    // An unknown whose letter is a written name, or names a type, is marked.
    assert_eq!(
        mismatch("fn f<B>(x: [B], y: [_]) -> ([B], int) { y }"),
        ("[?B]".into(), "([B], int)".into())
    );
    assert_eq!(
        mismatch("fn f<B>(x: [B], y: [_]) -> ([B], [_]) { y }"),
        ("[?B]".into(), "([B], [C])".into())
    );
    assert_eq!(
        mismatch("struct A(int)\nfn f(x, y: A) { let z: int = (x, y); 0 }"),
        ("(?A, A)".into(), "int".into())
    );
    // A written name stays taken when inference merges its generic with another.
    assert_eq!(
        mismatch(
            "struct W<T>(T)
            fn f<Elem, C>(x: W<Elem>, y: W<C>, z) { let same: W<Elem> = y; let wrong: int = (x, y, z); 0 }"
        ),
        ("(W<Elem>, W<Elem>, ?C)".into(), "int".into())
    );
    // The generics of a subscript name types in its shared header too.
    let mut session = TestSession::new();
    session.allow_experimental();
    let error = session.fail_compilation(
        "trait Get<Self |-> Out> { fn get(x: Self) -> Out; }
        struct W<T>(T)
        subscript foo<Elem>(slot: &mut int, x: Elem) -> int
        where Elem: Get<Out = W<Elem>>, Elem: Get<Out = int> {
            ref { yield slot }
            mut { yield slot }
        }",
    );
    match error.into_inner() {
        CompilationErrorImpl::TypeMismatch {
            current_ty,
            expected_ty,
            ..
        } => assert!(
            [&current_ty, &expected_ty].contains(&&"W<Elem>".to_string()),
            "{current_ty} vs {expected_ty}"
        ),
        other => panic!("expected TypeMismatch, got {other:?}"),
    }
    // The final checks of an impl name its generics.
    match TestSession::new()
        .fail_compilation(
            "trait Get<Self |-> Out> { fn get(x: Self) -> Out; }
            struct W<T>(T)
            impl<Elem, Other> Get for <Self = W<Elem> |-> Out = W<Other>> { fn get(x) { get(x) } }",
        )
        .into_inner()
    {
        CompilationErrorImpl::TraitImplOutputNotDetermined { output_ty, .. } => {
            assert_eq!(output_ty, "W<Other>")
        }
        other => panic!("expected TraitImplOutputNotDetermined, got {other:?}"),
    }
    assert_eq!(
        mismatch(
            "trait K<Self> { const C: Self; fn id(v: Self) -> Self; }
            struct W<T>(T)
            impl<Elem> K for W<Elem> { const C = 1; fn id(v) { v } }"
        ),
        ("int".into(), "W<Elem>".into())
    );
}
