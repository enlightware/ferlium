// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use indoc::indoc;
use test_log::test;

use crate::harness::{
    TestSession, bool, float, int, none, some, string, unit, variant_0, variant_raw, variant_t1,
};
use ferlium::{compiler::error::SourceFailureKind, hir::value::Value};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn serde_serialize() {
    let mut session = TestSession::new();
    // basic types
    assert_val_eq!(session.run("serialize(())"), variant_0("Unit"));
    assert_val_eq!(
        session.run("serialize(true)"),
        variant_t1("Bool", bool(true))
    );
    assert_val_eq!(session.run("serialize(1)"), variant_t1("Int", int(1)));
    assert_val_eq!(
        session.run("serialize(1.0)"),
        variant_t1("Float", float(1.0))
    );
    assert_val_eq!(
        session.run(r#"serialize("hello")"#),
        variant_t1("String", string("hello"))
    );
    assert_val_eq!(
        session.run("serialize([1])"),
        variant_t1("Array", array![variant_t1("Int", int(1))])
    );
    assert_val_eq!(
        session.run("serialize([1.0])"),
        variant_t1("Array", array![variant_t1("Float", float(1.0))])
    );

    // variants
    assert_val_eq!(
        session.run("serialize(None)"),
        variant_raw("Variant", tuple!(string("None"), variant_0("Unit")))
    );
    assert_val_eq!(
        session.run("serialize(Some(1.0))"),
        variant_raw(
            "Variant",
            tuple!(
                string("Some"),
                variant_t1("Tuple", array![variant_t1("Float", float(1.0))])
            )
        )
    );

    // tuples
    assert_val_eq!(
        session.run("serialize((1, ))"),
        variant_t1("Tuple", array![variant_t1("Int", int(1))])
    );
    assert_val_eq!(
        session.run("serialize((1, 2))"),
        variant_t1(
            "Tuple",
            array![variant_t1("Int", int(1)), variant_t1("Int", int(2))]
        )
    );
    assert_val_eq!(
        session.run("serialize((1, 2.0, true))"),
        variant_t1(
            "Tuple",
            array![
                variant_t1("Int", int(1)),
                variant_t1("Float", float(2.)),
                variant_t1("Bool", bool(true))
            ]
        )
    );

    // records
    assert_val_eq!(
        session.run("serialize({a: 1, })"),
        variant_t1(
            "Record",
            array![tuple!(string("a"), variant_t1("Int", int(1)))]
        )
    );
    assert_val_eq!(
        session.run("serialize({a: 1, b: 2})"),
        variant_t1(
            "Record",
            array![
                tuple!(string("a"), variant_t1("Int", int(1))),
                tuple!(string("b"), variant_t1("Int", int(2)))
            ]
        )
    );
    assert_val_eq!(
        session.run("serialize({a: 1, b: 2.0, c: true})"),
        variant_t1(
            "Record",
            array![
                tuple!(string("a"), variant_t1("Int", int(1))),
                tuple!(string("b"), variant_t1("Float", float(2.))),
                tuple!(string("c"), variant_t1("Bool", bool(true)))
            ]
        )
    );

    // named types, by default serialize as their inner type
    assert_val_eq!(
        session.run("struct Age(float) serialize(Age(1.0))"),
        session.run("serialize((1.0, ))")
    );
    assert_val_eq!(
        session.run(
            "struct Person { name: string, age: float } serialize( Person { name: \"Alice\", age: 30.0 })"
        ),
        session.run("serialize({name: \"Alice\", age: 30.0})")
    );
    assert_val_eq!(
        session.run("enum SimpleColor { Red, Green, Blue } serialize(SimpleColor::Blue)"),
        session.run("serialize(Blue)")
    )
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn serde_deserialize() {
    let mut session = TestSession::new();
    // basic types
    assert_val_eq!(
        session.run("(deserialize(serialize(())) : ())"),
        Value::unit()
    );
    assert_val_eq!(
        session.run("(deserialize(serialize(true)) : bool)"),
        bool(true)
    );
    assert_val_eq!(session.run("(deserialize(serialize(1)): int)"), int(1));
    assert_val_eq!(
        session.run("(deserialize(serialize(1.0)): float)"),
        float(1.0)
    );
    assert_val_eq!(
        session.run(r#"(deserialize(serialize("hello")): string)"#),
        string("hello")
    );
    assert_val_eq!(
        session
            .run("(deserialize(DataValue::Array([DataValue::Int(1), DataValue::Int(1)])): [int])"),
        int_a![1, 1]
    );
    assert_val_eq!(
        session.run(
            "(deserialize(DataValue::Array([DataValue::Int(1), DataValue::Int(1)])): [float])"
        ),
        array![float(1.0), float(1.0)]
    );

    // variants
    // TODO: once https://github.com/enlightware/ferlium/issues/75 is fixed
    // add (deserialize(serialize(None)): None)
    assert_val_eq!(
        session.run("(deserialize(serialize(None)): None | Some(int))"),
        none()
    );
    assert_val_eq!(
        session.run("(deserialize(serialize(Some(1))): None | Some(int))"),
        some(int(1))
    );
    assert_val_eq!(
        session.run("(deserialize(serialize(Some((1: int)))): None | Some(int))"),
        some(int(1))
    );

    // tuples
    assert_val_eq!(
        session.run("(deserialize(serialize( (1, ) )): (int, ))"),
        tuple!(int(1))
    );
    assert_val_eq!(
        session.run("(deserialize(serialize( (1, 1, true) )): (int, float, bool))"),
        tuple!(int(1), float(1.0), bool(true))
    );

    // records
    assert_val_eq!(
        session.run("(deserialize(serialize( {a: 1, } )): {a: int})"),
        tuple!(int(1))
    );
    assert_val_eq!(
        session.run("(deserialize(serialize( {a: 1, } )): {a: float})"),
        tuple!(float(1.0))
    );
    assert_val_eq!(
        session.run("(deserialize(serialize( { b: true, a: 1 } )): {a: int, b: bool})"),
        tuple!(int(1), bool(true))
    );

    // named types, by default de-serialize as their inner type
    assert_val_eq!(
        session.run("struct Age(float) (deserialize(serialize(Age(1.0))): Age)"),
        session.run("struct Age(float) (deserialize(serialize((1.0, ))): Age)")
    );
    assert_val_eq!(
        session.run(
            "struct Person { name: string, age: float } (deserialize(serialize( Person { name: \"Alice\", age: 30.0 })): Person)"
        ),
        session.run(
            "struct Person { name: string, age: float } (deserialize(serialize({name: \"Alice\", age: 30.0})): Person)"
        )
    );
    assert_val_eq!(
        session.run(
            "enum SimpleColor { Red, Green, Blue } (deserialize(serialize(SimpleColor::Blue)): SimpleColor)"
        ),
        session.run("enum SimpleColor { Red, Green, Blue } (deserialize(serialize(Blue)): SimpleColor)")
    );

    // errors
    session
        .fail_compilation(r#"deserialize(1)"#)
        .expect_trait_impl_not_found("Num", &["Self = DataValue"]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn serialize_with_type_ascription() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("fn test() -> DataValue { DataValue::Array([serialize(0)]) } test()"),
        variant_t1("Array", array![variant_t1("Int", int(0))])
    );
}

// Exercises the three `deserialize` shapes (variant, record, array) that materialize an owned
// `DataValue` local. Round-trips string content through each.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn json_roundtrip_variant_record_array_with_strings() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"(json_decode(json_encode(Some("hi"))): None | Some(string))"#),
        some(string("hi"))
    );
    assert_val_eq!(
        session.run(
            r#"(json_decode(json_encode({ tag: "x", items: ["a", "b"] })): { items: [string], tag: string }).tag"#
        ),
        string("x")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
#[allow(clippy::approx_constant)]
fn json_serialization_roundtrip() {
    let mut session = TestSession::new();
    // bool, low-level JSON functions
    assert_val_eq!(
        session.run("(deserialize(parse_json(to_json(serialize(true)))): bool)"),
        bool(true)
    );
    // bool
    assert_val_eq!(
        session.run("(json_decode(json_encode(true)): bool)"),
        bool(true)
    );
    // unit
    assert_val_eq!(
        session.run("(json_decode(json_encode(())): ())"),
        Value::unit()
    );
    // int
    assert_val_eq!(session.run("(json_decode(json_encode(42)): int)"), int(42));
    // float
    assert_val_eq!(
        session.run("(json_decode(json_encode(3.14)): float)"),
        float(3.14)
    );
    // string
    assert_val_eq!(
        session.run(r#"(json_decode(json_encode("hello")): string)"#),
        string("hello")
    );
    assert_val_eq!(
        session.run(
            r#"to_json(DataValue::Record([("quoted key", DataValue::String("hello \"world\"\n"))]))"#
        ),
        string(r#"{"quoted key":"hello \"world\"\n"}"#)
    );
    // Duplicate object keys remain distinct DataValue record entries.
    assert_val_eq!(
        session.run(r#"parse_json("{\"a\":1,\"a\":2}")"#),
        variant_t1(
            "Record",
            array![
                tuple!(string("a"), variant_t1("Int", int(1))),
                tuple!(string("a"), variant_t1("Int", int(2)))
            ]
        )
    );
    // array of ints
    assert_val_eq!(
        session.run("(json_decode(json_encode([1, 2, 3])): [int])"),
        int_a![1, 2, 3]
    );
    // array of floats
    assert_val_eq!(
        session.run("(json_decode(json_encode([1.5, 2.5, 3.5])): [float])"),
        float_a![1.5, 2.5, 3.5]
    );
    // None variant
    assert_val_eq!(
        session.run("(json_decode(json_encode(None)): None | Some(int))"),
        none()
    );
    // Some(int) variant
    assert_val_eq!(
        session.run("(json_decode(json_encode(Some((42: int)))): None | Some(int))"),
        some(int(42))
    );
    // tuple
    assert_val_eq!(
        session.run("(json_decode(json_encode((1, 2.0, true))): (int, float, bool))"),
        tuple!(int(1), float(2.0), bool(true))
    );
    // record
    assert_val_eq!(
        session.run(r#"(json_decode(json_encode({a: 1, b: true})): {a: int, b: bool})"#),
        tuple!(int(1), bool(true))
    );
    // raw JSON parsing - simple object
    assert_val_eq!(
        session.run(r#"(json_decode("{\"a\": 1, \"b\": true}"): {a: int, b: bool})"#),
        tuple!(int(1), bool(true))
    );
    // complex object roundtrip with nested array
    assert_val_eq!(
        session.run(indoc! { r#"
            (
                json_decode(json_encode({name: "Alice", age: 30, is_student: false, scores: [85.5, 92.0, 78.0]})):
                {age: int, is_student: bool, name: string, scores: [float]}
            )
        "# }),
        tuple!(int(30), bool(false), string("Alice"), float_a![85.5, 92.0, 78.0])
    );
    // raw JSON parsing - complex object with nested array
    let json_str =
        r#"{"name": "Alice", "age": 30, "is_student": false, "scores": [85.5, 92.0, 78.0]}"#;
    assert_val_eq!(
        session.run(&format!(
            r#"(json_decode("{}"): {{age: int, is_student: bool, name: string, scores: [float]}})"#,
            json_str.replace('"', "\\\"")
        )),
        tuple!(
            int(30),
            bool(false),
            string("Alice"),
            float_a![85.5, 92.0, 78.0]
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn json_rejects_non_finite_float() {
    let mut session = TestSession::new();
    assert_eq!(
        session.fail_run(r#"json_decode("1e999")"#),
        SourceFailureKind::InvalidArgument("Invalid number in JSON: 1e999".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn json_parses_standard_string_escapes() {
    let mut session = TestSession::new();
    let escaped = r#""\"\\\/\b\f\n\r\t""#;
    assert_val_eq!(
        session.run(&format!("(json_decode({escaped:?}): string)")),
        string("\"\\/\u{8}\u{c}\n\r\t")
    );
    assert_val_eq!(
        session.run(&format!("to_json(parse_json({escaped:?}))")),
        string(r#""\"\\/\b\f\n\r\t""#)
    );

    let controls = r#""\u0001\u007f\u009f""#;
    assert_val_eq!(
        session.run(&format!("to_json(parse_json({controls:?}))")),
        string(controls)
    );

    let surrogate_pair = r#""\uD834\uDD1E""#;
    assert_val_eq!(
        session.run(&format!("(json_decode({surrogate_pair:?}): string)")),
        string("𝄞")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn json_parses_standard_numbers() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"parse_json("-0")"#),
        variant_t1("Int", int(0))
    );
    assert_val_eq!(
        session.run(r#"parse_json("1e2")"#),
        variant_t1("Float", float(100.0))
    );
    assert_val_eq!(
        session.run(r#"parse_json("-2.5E-1")"#),
        variant_t1("Float", float(-0.25))
    );
    // Integers outside the target int range retain the native parser's float fallback.
    assert_val_eq!(
        session.run(r#"parse_json("9223372036854775808")"#),
        variant_t1("Float", float(9_223_372_036_854_776_000.0))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn json_rejects_non_json_syntax() {
    let mut session = TestSession::new();
    let invalid_inputs = [
        "",
        "+1",
        "-",
        "-.1",
        "01",
        "1.",
        "1e",
        "1e+",
        "[1,]",
        r#"{"a": 1,}"#,
        "truex",
        "\"\n\"",
        r#""\x""#,
        r#""\uD800""#,
        r#""\uDC00""#,
        "\u{a0}null",
    ];
    for input in invalid_inputs {
        assert!(
            matches!(
                session.fail_run(&format!("parse_json({input:?})")),
                SourceFailureKind::InvalidArgument(_)
            ),
            "accepted invalid JSON input {input:?}"
        );
    }

    assert_eq!(
        session.fail_run(r#"parse_json("1.x")"#),
        SourceFailureKind::InvalidArgument("Invalid number in JSON: 1.x".into())
    );
    assert_eq!(
        session.fail_run(r#"parse_json("-.1")"#),
        SourceFailureKind::InvalidArgument("Invalid number in JSON: -.1".into())
    );

    let long_invalid_number = format!("1.{}", "x".repeat(64));
    assert_eq!(
        session.fail_run(&format!("parse_json({long_invalid_number:?})")),
        SourceFailureKind::InvalidArgument(format!(
            "Invalid number in JSON: 1.{}...",
            "x".repeat(32)
        ))
    );

    let nested = format!("{}0{}", "[".repeat(16), "]".repeat(16));
    assert_eq!(
        session.fail_run(&format!("parse_json({nested:?})")),
        SourceFailureKind::InvalidArgument("JSON nesting limit exceeded".into())
    );

    let nested_value = format!(
        "{}DataValue::Int(0){}",
        "DataValue::Array([".repeat(16),
        "])".repeat(16)
    );
    assert_eq!(
        session.fail_run(&format!("to_json({nested_value})")),
        SourceFailureKind::InvalidArgument("JSON nesting limit exceeded".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn data_text_serialization_roundtrip() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run("to_data_text(serialize((1, 2)))"),
        string("(1, 2)")
    );
    assert_val_eq!(
        session.run("to_data_text(serialize([1, 2]))"),
        string("[1, 2]")
    );
    assert_val_eq!(
        session.run("to_data_text(serialize(Some((42: int))))"),
        string("Some(42)")
    );
    assert_val_eq!(
        session.run(r#"(data_text_decode("Some(42)"): Option<int>)"#),
        some(int(42))
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            (data_text_decode("{ // comment
                port: 8080,
                enabled: true,
            }"): {enabled: bool, port: int})"#
        }),
        tuple!(bool(true), int(8080))
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let decoded: HashSet<int> = data_text_decode("set { 1, 2, }");
            len(decoded)
        "# }),
        int(2)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let decoded: HashMap<string, int> = data_text_decode("map { \"a\" => 1, \"b\" => 2, }");
            len(decoded) == 2
                and map_get(decoded, "a") == Some(1)
                and map_get(decoded, "b") == Some(2)
        "# }),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn data_text_codec_source_like_shapes() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("set {}"))"#),
        string("set {}")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("map {}"))"#),
        string("map {}")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("(1,)"))"#),
        string("(1,)")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("(1)"))"#),
        string("1")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("{\"host-name\": \"localhost\"}"))"#),
        string(r#"{ "host-name": "localhost" }"#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("{enabled: true, port: 8080}"))"#),
        string(r#"{ enabled: true, port: 8080 }"#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("\"hello\\nworld\""))"#),
        string(r#""hello\nworld""#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(DataValue::String("quote: \", slash: \\, tab: \t"))"#),
        string(r#""quote: \", slash: \\, tab: \t""#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(DataValue::String("newline: \n, carriage: \r"))"#),
        string(r#""newline: \n, carriage: \r""#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(DataValue::String("nul: \u{0}, unit: \u{1f}"))"#),
        string(r#""nul: \u{0}, unit: \u{1f}""#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("\"nul: \\u{0}, unit: \\u{1f}\""))"#),
        string(r#""nul: \u{0}, unit: \u{1f}""#)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("\"\\u{1F600}\""))"#),
        string("\"😀\"")
    );
    assert_val_eq!(
        session.run(r#"parse_data_text("\"\\u{2126}\"") == DataValue::String("Ω")"#),
        bool(true)
    );
    assert_val_eq!(
        session.run(r#"parse_data_text("\"\\u{1100}\\u{1161}\"") == DataValue::String("가")"#),
        bool(true)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("\"👩‍💻\""))"#),
        string("\"👩‍💻\"")
    );
    assert_val_eq!(
        session.run(
            r#"parse_data_text(to_data_text(DataValue::String("\"\u{301}\\\u{301}"))) == DataValue::String("\"\u{301}\\\u{301}")"#,
        ),
        bool(true)
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("{\"a\\u{338}\": 1}"))"#),
        string("{ \"a̸\": 1 }")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("{élève٢: 1}"))"#),
        string("{ élève٢: 1 }")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("Some({ value: 1 })"))"#),
        string("Some({ value: 1 })")
    );
    assert_val_eq!(
        session.run(r#"to_data_text(parse_data_text("/* before */ [1, /* between */ 2]"))"#),
        string("[1, 2]")
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let decoded: HashSet<int> = data_text_decode("set {}");
            len(decoded)
        "# }),
        int(0)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let decoded: HashMap<string, int> = data_text_decode("map {}");
            len(decoded)
        "# }),
        int(0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn data_text_reports_invalid_input() {
    let mut session = TestSession::new();

    assert_eq!(
        session.fail_run(r#"parse_data_text("[1)")"#),
        SourceFailureKind::InvalidArgument("Expected `]` at byte 2".into())
    );
    assert_eq!(
        session.fail_run(r#"parse_data_text("\"\\u{D800}\"")"#),
        SourceFailureKind::InvalidArgument("Invalid unicode scalar value at byte 9".into())
    );
    assert_eq!(
        session.fail_run(r#"parse_data_text("999999999999999999999999")"#),
        SourceFailureKind::InvalidArgument("Invalid int literal at byte 24".into())
    );
    assert_eq!(
        session.fail_run("parse_data_text(\"a\\u{338}\")"),
        SourceFailureKind::InvalidArgument("Expected end of input at byte 1".into())
    );

    let nested = format!("{}0{}", "[".repeat(16), "]".repeat(16));
    assert_eq!(
        session.fail_run(&format!(r#"parse_data_text("{nested}")"#)),
        SourceFailureKind::Aborted(Some("Data text nesting limit exceeded".into()))
    );

    let nested_value = format!(
        "{}DataValue::Int(0){}",
        "DataValue::Array([".repeat(16),
        "])".repeat(16)
    );
    assert_eq!(
        session.fail_run(&format!("to_data_text({nested_value})")),
        SourceFailureKind::Aborted(Some("Data text nesting limit exceeded".into()))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn data_value_variant_record_payload_is_direct() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            let value = DataValue::Variant {
                name: "Some",
                payload: DataValue::String("hello"),
            };
            to_data_text(value)
        "# }),
        string(r#"Some("hello")"#)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            {
                let value = DataValue::Variant {
                    name: "Some",
                    payload: DataValue::String("hello"),
                };
                ();
            }
        "# }),
        unit()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn set_and_map_serialization_roundtrip() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            let mut values = hash_set_new();
            set_insert(values, 1);
            set_insert(values, 2);
            let text = data_text_encode(values);
            let decoded: HashSet<int> = data_text_decode(text);
            len(decoded) == 2 and set_contains(decoded, 1) and set_contains(decoded, 2)
        "# }),
        bool(true)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut values = hash_map_new();
            map_insert(values, "a", 1);
            map_insert(values, "b", 2);
            let text = data_text_encode(values);
            let decoded: HashMap<string, int> = data_text_decode(text);
            len(decoded) == 2
                and map_get(decoded, "a") == Some(1)
                and map_get(decoded, "b") == Some(2)
        "# }),
        bool(true)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut values = hash_set_new();
            set_insert(values, 1);
            data_text_encode(values)
        "# }),
        string("set { 1 }")
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            let mut values = hash_map_new();
            map_insert(values, "a", 1);
            data_text_encode(values)
        "# }),
        string(r#"map { "a" => 1 }"#)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_types_serialization_roundtrip() {
    let mut session = TestSession::new();
    // A named type has its own derived impl, which it finds again among its members.
    assert_val_eq!(
        session.run(indoc! { r#"
            enum List { Nil, Cons(int, List) }
            let list = List::Cons(1, List::Cons(2, List::Nil));
            let decoded: List = deserialize(serialize(list));
            decoded == list and data_text_encode(serialize(list)) == data_text_encode(serialize(decoded))
        "# }),
        bool(true)
    );
    // Also when generic, and through another named type.
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Tree<T> { Leaf, Node(Tree<T>, T, Tree<T>) }
            struct Forest<T> { name: string, trees: [Tree<T>] }
            let tree = Tree::Node(Tree::Leaf, 5, Tree::Node(Tree::Leaf, 7, Tree::Leaf));
            let forest = Forest { name: "f", trees: [tree, Tree::Leaf] };
            let decoded: Forest<int> = deserialize(serialize(forest));
            decoded == forest
        "# }),
        bool(true)
    );
    // Mutually recursive types.
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Expr { Lit(int), Block(Stmts) }
            enum Stmts { Done, Then(Expr, Stmts) }
            let expr = Expr::Block(Stmts::Then(Expr::Lit(1), Stmts::Then(Expr::Lit(2), Stmts::Done)));
            let decoded: Expr = deserialize(serialize(expr));
            decoded == expr
        "# }),
        bool(true)
    );
}
