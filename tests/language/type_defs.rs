// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ferlium::compiler::error::{
    AttributeTarget, CompilationErrorImpl, DuplicatedFieldContext, DuplicatedVariantContext,
    GenericParamsOwner, InvalidAttributeKind, InvalidEnumDefaultAttributeKind,
    InvalidGenericParamsKind, InvalidTraitConstraintKind,
};
use ferlium::format::FormatWith;
use ferlium::hir::interpreter::eval_function;
use ferlium::hir::value::Value;
use ferlium::module::id::Id;
use ferlium::std::logic::bool_type;
use ferlium::std::math::{float_type, int_type};
use ferlium::std::string::string_type;
use ferlium::types::r#type::{Type, TypeDefProductDocs, TypeDefShapeDocs, TypeVar};
use ferlium::{CompilerSession, SourceId, ast, parse_module_and_expr};
use test_log::test;

use indoc::indoc;
use ustr::ustr;

use crate::harness::{TestSession, bool, float, int, string, variant_raw, variant_unit};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

fn parse_module_ast(src: &str) -> ast::PModule {
    parse_module_and_expr(src, SourceId::from_index(1), true)
        .unwrap_or_else(|errors| panic!("module should parse cleanly, got {errors:?}"))
        .0
}

fn parse_type_ast(src: &str) -> ast::PType {
    CompilerSession::default()
        .parse_defined_type("test", src)
        .unwrap_or_else(|error| panic!("type should parse cleanly, got {error:?}"))
        .0
}

fn run_and_format(session: &mut TestSession, src: &str) -> String {
    let module_and_expr = session.compile(src);
    let expr = module_and_expr
        .expr
        .expect("expected an expression to evaluate in formatting regression");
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
    session.value_to_string(module_and_expr.module_id, value, ty)
}

fn format_compiled_module(session: &mut TestSession, src: &str) -> String {
    let module_id = session.compile(src).module_id;
    let module = session.session().expect_fresh_module(module_id);
    module.format_with(&session.session().modules()).to_string()
}

fn join_src(parts: &[&str]) -> String {
    parts.join("\n\n")
}

fn assert_compiled_fn_type(session: &mut TestSession, src: &str, fn_name: &str, expected_ty: &str) {
    let function = session.compile_and_get_fn_def(src, fn_name);
    assert!(
        function.ty_scheme.ty_quantifiers.is_empty(),
        "expected a concrete function type, got {}",
        function.ty_scheme.display(&session.std_module_env()),
    );
    assert_eq!(
        function
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        expected_ty,
    );
}

fn option_type_def_src() -> &'static str {
    indoc! { r#"
        enum Option<A> {
            None,
            Some(A),
        }
    "# }
}

fn witnessed_type_def_src() -> &'static str {
    indoc! { r#"
        struct Witnessed<Input, Output>
        where
            Input: testing::TestAssoc<Output = Output>
        (Input)
    "# }
}

fn map_iterator_type_def_src() -> &'static str {
    indoc! { r#"
        struct MapIterator<I, T, O>
        where
            I: Iterator<Item = T>
        {
            iterator: I,
            mapper: (T) -> O,
        }
    "# }
}

fn zip_iterator_type_def_src() -> &'static str {
    indoc! { r#"
        struct ZipIterator<L, R, A, B>
        where
            L: Iterator<Item = A>,
            R: Iterator<Item = B>
        {
            left: L,
            right: R,
        }
    "# }
}

fn map_iterator_impl_src() -> &'static str {
    indoc! { r#"
        impl Iterator for MapIterator<I, T, O> {
            fn next(it: &mut MapIterator<I, T, O>) -> None | Some(O) {
                match next(it.iterator) {
                    Some(data) => Some(it.mapper(data)),
                    None => None,
                }
            }
        }
    "# }
}

fn map_iterator_impl_with_explicit_binders_src() -> &'static str {
    indoc! { r#"
        impl<I, T, O> Iterator for MapIterator<I, T, O> {
            fn next(it: &mut MapIterator<I, T, O>) -> None | Some(O) {
                match next(it.iterator) {
                    Some(data) => Some(it.mapper(data)),
                    None => None,
                }
            }
        }
    "# }
}

fn map_iterator_impl_with_explicit_outputs_src() -> &'static str {
    indoc! { r#"
        impl<I, T, O> Iterator for <Self = MapIterator<I, T, O> |-> Item = O> {
            fn next(it: &mut MapIterator<I, T, O>) -> None | Some(O) {
                match next(it.iterator) {
                    Some(data) => Some(it.mapper(data)),
                    None => None,
                }
            }
        }
    "# }
}

fn map_iterator_impl_with_where_clause_src() -> &'static str {
    indoc! { r#"
        impl<I, T, O> Iterator for MapIterator<I, T, O>
        where
            I: Iterator<Item = T>
        {
            fn next(it: &mut MapIterator<I, T, O>) -> None | Some(O) {
                match next(it.iterator) {
                    Some(data) => Some(it.mapper(data)),
                    None => None,
                }
            }
        }
    "# }
}

fn zip_iterator_impl_src() -> &'static str {
    indoc! { r#"
        impl Iterator for ZipIterator<L, R, A, B> {
            fn next(it: &mut ZipIterator<L, R, A, B>) -> None | Some((A, B)) {
                match next(it.left) {
                    Some(left) => match next(it.right) {
                        Some(right) => Some((left, right)),
                        None => None,
                    },
                    None => None,
                }
            }
        }
    "# }
}

fn collect_expected_path_segments<S, I>(expected: I) -> Vec<ustr::Ustr>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    expected
        .into_iter()
        .map(|segment| ustr(segment.as_ref()))
        .collect()
}

trait PathAssert: std::fmt::Debug {
    fn kind_name(&self) -> &'static str;
    fn path_segments(&self) -> Option<Vec<ustr::Ustr>>;
}

impl<T> PathAssert for &T
where
    T: PathAssert + ?Sized,
{
    fn kind_name(&self) -> &'static str {
        (*self).kind_name()
    }

    fn path_segments(&self) -> Option<Vec<ustr::Ustr>> {
        (*self).path_segments()
    }
}

impl PathAssert for ast::Path {
    fn kind_name(&self) -> &'static str {
        "path"
    }

    fn path_segments(&self) -> Option<Vec<ustr::Ustr>> {
        Some(self.segments.iter().map(|(name, _)| *name).collect())
    }
}

impl PathAssert for ast::PType {
    fn kind_name(&self) -> &'static str {
        "path type"
    }

    fn path_segments(&self) -> Option<Vec<ustr::Ustr>> {
        match self {
            ast::PType::Path(path) => Some(path.segments.iter().map(|(name, _)| *name).collect()),
            _ => None,
        }
    }
}

fn assert_path_matches<T>(value: &T, expected: &[ustr::Ustr])
where
    T: PathAssert + ?Sized,
{
    match value.path_segments() {
        Some(actual) => assert_eq!(actual, expected),
        None => panic!(
            "expected a {} for {expected:?}, got {value:?}",
            value.kind_name()
        ),
    }
}

fn assert_path_is_impl<T, S, I>(value: &T, expected: I)
where
    T: PathAssert + ?Sized,
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let expected = collect_expected_path_segments(expected);
    assert_path_matches(value, &expected);
}

macro_rules! assert_path_is {
    ($value:expr, $expected:expr) => {{
        assert_path_is_impl(&$value, $expected);
    }};
}

fn expect_applied_path<S, I>(ty: &ast::PType, expected: I) -> &[ast::PTypeSpan]
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let expected = collect_expected_path_segments(expected);
    match ty {
        ast::PType::AppliedPath { path, args, .. } => {
            assert_path_matches(path, &expected);
            args
        }
        other => panic!("expected an applied path type for {expected:?}, got {other:?}"),
    }
}

fn assert_applied_path_matches<S1, I1, S2, I2, J>(
    ty: &ast::PType,
    expected_path: I1,
    expected_args: J,
) where
    I1: IntoIterator<Item = S1>,
    S1: AsRef<str>,
    J: IntoIterator<Item = I2>,
    I2: IntoIterator<Item = S2>,
    S2: AsRef<str>,
{
    let args = expect_applied_path(ty, expected_path);
    let expected_args = expected_args
        .into_iter()
        .map(collect_expected_path_segments)
        .collect::<Vec<_>>();
    assert_eq!(args.len(), expected_args.len());
    for (arg, expected_arg) in args.iter().zip(&expected_args) {
        assert_path_matches(&arg.0, expected_arg);
    }
}

macro_rules! assert_applied_path_is {
    ($ty:expr, $expected_path:expr, $expected_args:expr) => {{
        assert_applied_path_matches(&$ty, $expected_path, $expected_args);
    }};
}

#[derive(Debug)]
enum ExpectedConstraintInput {
    Unnamed(Vec<ustr::Ustr>),
    Named {
        name: ustr::Ustr,
        ty: Vec<ustr::Ustr>,
    },
}

#[derive(Debug)]
struct ExpectedConstraint {
    trait_name: Vec<ustr::Ustr>,
    input_types: Vec<ExpectedConstraintInput>,
    output_types: Vec<(ustr::Ustr, Vec<ustr::Ustr>)>,
}

fn unnamed_constraint_input<S, I>(ty: I) -> ExpectedConstraintInput
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    ExpectedConstraintInput::Unnamed(collect_expected_path_segments(ty))
}

fn named_constraint_input<S, I>(name: &str, ty: I) -> ExpectedConstraintInput
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    ExpectedConstraintInput::Named {
        name: ustr(name),
        ty: collect_expected_path_segments(ty),
    }
}

fn output_binding<S, I>(name: &str, ty: I) -> (ustr::Ustr, Vec<ustr::Ustr>)
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    (ustr(name), collect_expected_path_segments(ty))
}

fn constraint<S1, I1, I2, I3>(
    trait_name: I1,
    input_types: I2,
    output_types: I3,
) -> ExpectedConstraint
where
    I1: IntoIterator<Item = S1>,
    S1: AsRef<str>,
    I2: IntoIterator<Item = ExpectedConstraintInput>,
    I3: IntoIterator<Item = (ustr::Ustr, Vec<ustr::Ustr>)>,
{
    ExpectedConstraint {
        trait_name: collect_expected_path_segments(trait_name),
        input_types: input_types.into_iter().collect(),
        output_types: output_types.into_iter().collect(),
    }
}

fn assert_type_def_constraints<S, I, C>(
    type_def: &ast::PTypeDef,
    expected_params: I,
    constraints: C,
) where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
    C: IntoIterator<Item = ExpectedConstraint>,
{
    assert_eq!(
        type_def
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        collect_expected_path_segments(expected_params)
    );

    let constraints = constraints.into_iter().collect::<Vec<_>>();
    assert_eq!(type_def.where_clause.len(), constraints.len());
    for (actual, expected) in type_def.where_clause.iter().zip(constraints) {
        assert_path_matches(&actual.trait_name, &expected.trait_name);
        assert_eq!(actual.input_types.len(), expected.input_types.len());
        for (actual_input, expected_input) in actual.input_types.iter().zip(expected.input_types) {
            match expected_input {
                ExpectedConstraintInput::Unnamed(tys) => {
                    assert!(actual_input.name.is_none());
                    assert_path_matches(&actual_input.ty.0, &tys);
                }
                ExpectedConstraintInput::Named { name, ty: tys } => {
                    assert_eq!(actual_input.name.unwrap().0, name);
                    assert_path_matches(&actual_input.ty.0, &tys);
                }
            }
        }

        assert_eq!(actual.output_types.len(), expected.output_types.len());
        for (actual_output, (expected_name, expected_tys)) in
            actual.output_types.iter().zip(expected.output_types)
        {
            assert_eq!(actual_output.name.0, expected_name);
            assert_path_matches(&actual_output.ty.0, &expected_tys);
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn define_enum_types() {
    let mut session = TestSession::new();
    let mod_src = indoc! { r#"
        // Basic unit variants
        enum SimpleColor {
            Red,
            Green,
            Blue
        }

        // Single-type variants
        enum Option {
            Some(int),
            None
        }
        enum Option2 {
            Some(int),
            None,
        }

        // Multi-type tuple variants
        enum Player {
            Basic(string),
            Positioned(string, int, int),
            FullData(string, int, int, float)
        }

        // Record-style variants
        enum Event {
            Click { x: int, y: int },
            KeyPress { key: string, shift: bool },
            Resize { width: int, height: int }
        }

        // Mixed variants in same enum
        enum Message {
            Quit,
            Move { x: int, y: int },
            Write(string),
            ChangeColor(int, int, int),
            Callback((int) -> int)
        }
        // Empty enum
        enum Empty {}
    "# };
    let module_id = session.compile(mod_src).module_id;
    let module = session.session().expect_fresh_module(module_id);

    let simple_color = module.get_type_def(ustr("SimpleColor")).unwrap();
    assert_eq!(simple_color.name, ustr("SimpleColor"));
    let simple_color = simple_color.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(
        simple_color,
        [
            (ustr("Blue"), Type::unit()),
            (ustr("Green"), Type::unit()),
            (ustr("Red"), Type::unit()),
        ]
    );

    let option_type = module.get_type_def(ustr("Option")).unwrap();
    assert_eq!(option_type.name, ustr("Option"));
    let option_type = option_type.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(
        option_type,
        [
            (ustr("None"), Type::unit()),
            (ustr("Some"), Type::tuple([int_type()])),
        ]
    );

    let option2_type = module.get_type_def(ustr("Option2")).unwrap();
    assert_eq!(option2_type.name, ustr("Option2"));
    let option2_type = option2_type.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(option2_type, option_type);

    let player_type = module.get_type_def(ustr("Player")).unwrap();
    assert_eq!(player_type.name, ustr("Player"));
    let player_type = player_type.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(
        player_type,
        [
            (ustr("Basic"), Type::tuple([string_type()])),
            (
                ustr("FullData"),
                Type::tuple([string_type(), int_type(), int_type(), float_type()])
            ),
            (
                ustr("Positioned"),
                Type::tuple([string_type(), int_type(), int_type()])
            ),
        ]
    );

    let event_type = module.get_type_def(ustr("Event")).unwrap();
    assert_eq!(event_type.name, ustr("Event"));
    let event_type = event_type.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(
        event_type,
        [
            (
                ustr("Click"),
                Type::record([(ustr("x"), int_type()), (ustr("y"), int_type())])
            ),
            (
                ustr("KeyPress"),
                Type::record([(ustr("key"), string_type()), (ustr("shift"), bool_type())])
            ),
            (
                ustr("Resize"),
                Type::record([(ustr("height"), int_type()), (ustr("width"), int_type())])
            ),
        ]
    );

    let message_type = module.get_type_def(ustr("Message")).unwrap();
    assert_eq!(message_type.name, ustr("Message"));
    let message_type = message_type.shape_ty().data().as_variant().unwrap().clone();
    assert_eq!(
        message_type,
        [
            (
                ustr("Callback"),
                Type::tuple([Type::function_by_val([int_type()], int_type())]),
            ),
            (
                ustr("ChangeColor"),
                Type::tuple([int_type(), int_type(), int_type()])
            ),
            (
                ustr("Move"),
                Type::record([(ustr("x"), int_type()), (ustr("y"), int_type())])
            ),
            (ustr("Quit"), Type::unit()),
            (ustr("Write"), Type::tuple([string_type()])),
        ]
    );

    let empty_type = module.get_type_def(ustr("Empty")).unwrap();
    assert_eq!(empty_type.name, ustr("Empty"));
    assert!(empty_type.shape_ty().data().is_never());

    assert_eq!(
        session
            .fail_compilation("enum Invalid { A, B, A }")
            .into_inner()
            .into_duplicated_variant()
            .unwrap()
            .3,
        DuplicatedVariantContext::Enum
    );
    assert_eq!(
        session
            .fail_compilation("enum Invalid { A, B, A(int) }")
            .into_inner()
            .into_duplicated_variant()
            .unwrap()
            .3,
        DuplicatedVariantContext::Enum
    );
    assert_eq!(
        session
            .fail_compilation("enum Invalid { A, B, A { a: int } }")
            .into_inner()
            .into_duplicated_variant()
            .unwrap()
            .3,
        DuplicatedVariantContext::Enum
    );
    assert_eq!(
        session
            .fail_compilation("enum Invalid { A, B { a: T | T(int) } }")
            .into_inner()
            .into_duplicated_variant()
            .unwrap()
            .3,
        DuplicatedVariantContext::Variant
    );

    match session
        .fail_compilation("enum Invalid { bool(int) }")
        .into_inner()
    {
        CompilationErrorImpl::VariantNameConflictsWithType { name, .. } => {
            assert_eq!(name, ustr("bool"));
        }
        error => panic!("expected VariantNameConflictsWithType, got {error:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_generic_type_definitions() {
    let module = parse_module_ast(indoc! { r#"
        struct Box<T>(T)
        struct Pair<A, B>(A, B)
        struct Entry<K, V> { key: K, value: V }

        enum Option<T> {
            Some(T),
            None,
        }

        enum Result<T, E> {
            Ok(T),
            Err(E),
        }
    "# });

    assert_eq!(module.type_defs.len(), 5);

    let box_def = &module.type_defs[0];
    assert_eq!(
        box_def
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("T")]
    );
    assert!(box_def.where_clause.is_empty());
    match &box_def.shape {
        ast::PType::Tuple(fields) => {
            assert_eq!(fields.len(), 1);
            assert_path_is!(&fields[0].0, ["T"]);
        }
        other => panic!("expected tuple struct shape, got {other:?}"),
    }

    let entry_def = &module.type_defs[2];
    assert_eq!(
        entry_def
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("K"), ustr("V")]
    );
    match &entry_def.shape {
        ast::PType::Record(fields) => {
            assert_eq!(fields.len(), 2);
            assert_eq!(fields[0].0.0, ustr("key"));
            assert_path_is!(&fields[0].1.0, ["K"]);
            assert_eq!(fields[1].0.0, ustr("value"));
            assert_path_is!(&fields[1].1.0, ["V"]);
        }
        other => panic!("expected record struct shape, got {other:?}"),
    }

    let option_def = &module.type_defs[3];
    assert_eq!(
        option_def
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("T")]
    );
    match &option_def.shape {
        ast::PType::Variant(variants) => {
            assert_eq!(variants.len(), 2);
            assert_eq!(variants[0].0.0, ustr("Some"));
            match &variants[0].1.0 {
                ast::PType::Tuple(fields) => {
                    assert_eq!(fields.len(), 1);
                    assert_path_is!(&fields[0].0, ["T"]);
                }
                other => panic!("expected tuple payload, got {other:?}"),
            }
            assert_eq!(variants[1].0.0, ustr("None"));
            assert_eq!(variants[1].1.0, ast::PType::Unit);
        }
        other => panic!("expected enum shape, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_generic_type_use_sites() {
    let box_ty = parse_type_ast("Box<int>");
    assert_applied_path_is!(&box_ty, ["Box"], [["int"]]);

    let pair_ty = parse_type_ast("Pair<int, string>");
    assert_applied_path_is!(&pair_ty, ["Pair"], [["int"], ["string"]]);

    let nested_ty = parse_type_ast("testing::Option<Pair<int, string>>");
    let nested_args = expect_applied_path(&nested_ty, ["testing", "Option"]);
    assert_eq!(nested_args.len(), 1);
    assert_applied_path_is!(&nested_args[0].0, ["Pair"], [["int"], ["string"]]);

    match parse_type_ast("Callback<(int) -> int ! read>") {
        ast::PType::AppliedPath {
            args, effect_args, ..
        } => {
            assert_eq!(args.len(), 1);
            assert!(
                matches!(args[0].0, ast::PType::Function(_)),
                "expected angle-level ! to bind as a type effect argument"
            );
            assert_eq!(effect_args.len(), 1);
            assert_eq!(effect_args[0].name.0, ustr("read"));
        }
        other => panic!("expected applied path type, got {other:?}"),
    }

    match parse_type_ast("Callback<((int) -> int ! read)>") {
        ast::PType::AppliedPath {
            args, effect_args, ..
        } => {
            assert_eq!(args.len(), 1);
            assert!(effect_args.is_empty());
            let ast::PType::Function(fn_ty) = &args[0].0 else {
                panic!(
                    "expected effectful function type argument, got {:?}",
                    args[0].0
                );
            };
            assert!(matches!(fn_ty.effects, ast::PFnEffects::Explicit(_)));
        }
        other => panic!("expected applied path type, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_doc_commented_type_definitions() {
    let module = parse_module_ast(indoc! { r#"
        /// An optional value.
        enum Option<T> {
            Some(T),
            None,
        }

        /// Stores one value.
        struct Box<T>(T)
    "# });

    assert_eq!(module.type_defs.len(), 2);
    assert_eq!(
        module.type_defs[0].doc_comments,
        vec!["An optional value.".to_string()]
    );
    assert_eq!(
        module.type_defs[1].doc_comments,
        vec!["Stores one value.".to_string()]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_type_definition_field_doc_comments() {
    let module = parse_module_ast(indoc! { r#"
        struct User {
            /// Stable user id.
            id: int,
            /// Display name.
            name: string,
        }

        struct Pair(
            /// Left value.
            int,
            /// Right value.
            string,
        )

        enum Result<T, E> {
            /// Success.
            Ok(
                /// Success value.
                T,
            ),
            /// Failure.
            Err {
                /// Error value.
                error: E,
            },
        }
    "# });

    assert_eq!(module.type_defs.len(), 3);
    assert_eq!(
        module.type_defs[0].shape_docs,
        TypeDefShapeDocs::Struct(TypeDefProductDocs::Record(vec![
            (ustr("id"), Some("Stable user id.".to_string())),
            (ustr("name"), Some("Display name.".to_string())),
        ]))
    );
    assert_eq!(
        module.type_defs[1].shape_docs,
        TypeDefShapeDocs::Struct(TypeDefProductDocs::Tuple(vec![
            Some("Left value.".to_string()),
            Some("Right value.".to_string()),
        ]))
    );
    let TypeDefShapeDocs::Enum(variants) = &module.type_defs[2].shape_docs else {
        panic!("expected enum docs");
    };
    assert_eq!(variants[0].name, ustr("Ok"));
    assert_eq!(variants[0].doc.as_deref(), Some("Success."));
    assert_eq!(
        variants[0].payload,
        TypeDefProductDocs::Tuple(vec![Some("Success value.".to_string())])
    );
    assert_eq!(variants[1].name, ustr("Err"));
    assert_eq!(variants[1].doc.as_deref(), Some("Failure."));
    assert_eq!(
        variants[1].payload,
        TypeDefProductDocs::Record(vec![(ustr("error"), Some("Error value.".to_string()))])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_generic_types_in_function_signatures() {
    let module = parse_module_ast(indoc! { r#"
        fn demo(value: Option<string>) -> Pair<int, string> {
            value
        }
    "# });

    let function = &module.functions[ast::FunctionAstIndex::new(0)];
    let (_, arg_ty, _) = function.args[0].ty.as_ref().unwrap();
    assert_applied_path_is!(arg_ty, ["Option"], [["string"]]);

    let (ret_ty, _) = function.ret_ty.as_ref().unwrap();
    assert_applied_path_is!(ret_ty, ["Pair"], [["int"], ["string"]]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_generic_trait_impl_headers() {
    let module = parse_module_ast(indoc! { r#"
        struct InferredIterator<I, T, O> {
            iterator: I,
            mapper: (T) -> O,
        }

        struct ExplicitIterator<I, T, O> {
            iterator: I,
            mapper: (T) -> O,
        }

        struct S(string)

        impl<I, T, O> Iterator for InferredIterator<I, T, O> {
            fn next(it: &mut InferredIterator<I, T, O>) -> None | Some(O) {
                None
            }
        }

        impl<I, T, O> Iterator for <Self = ExplicitIterator<I, T, O> |-> Item = O> {
            fn next(it: &mut ExplicitIterator<I, T, O>) -> None | Some(O) {
                None
            }
        }

        impl Cast for <int, S> {
            fn cast(self) -> S {
                self
            }
        }
    "# });

    let inferred_header = &module.impls[ast::ImplAstIndex::new(0)];
    assert_eq!(
        inferred_header
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("I"), ustr("T"), ustr("O")]
    );
    let inferred_for_trait = inferred_header.for_trait.as_ref().unwrap();
    assert_eq!(inferred_for_trait.input_types.len(), 1);
    assert!(inferred_for_trait.output_types.is_empty());
    assert!(inferred_for_trait.input_types[0].name.is_none());
    assert_applied_path_is!(
        &inferred_for_trait.input_types[0].ty.0,
        ["InferredIterator"],
        [["I"], ["T"], ["O"]]
    );

    let explicit_header = &module.impls[ast::ImplAstIndex::new(1)];
    assert_eq!(
        explicit_header
            .generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("I"), ustr("T"), ustr("O")]
    );
    let explicit_for_trait = explicit_header.for_trait.as_ref().unwrap();
    assert_eq!(explicit_for_trait.input_types.len(), 1);
    assert_eq!(
        explicit_for_trait.input_types[0].name.unwrap().0,
        ustr("Self")
    );
    assert_applied_path_is!(
        &explicit_for_trait.input_types[0].ty.0,
        ["ExplicitIterator"],
        [["I"], ["T"], ["O"]]
    );
    assert_eq!(explicit_for_trait.output_types.len(), 1);
    assert_eq!(explicit_for_trait.output_types[0].name.0, ustr("Item"));
    assert_path_is!(&explicit_for_trait.output_types[0].ty.0, ["O"]);

    let specified_multi_input = &module.impls[ast::ImplAstIndex::new(2)];
    assert!(specified_multi_input.generic_params.is_empty());
    let specified_for_trait = specified_multi_input.for_trait.as_ref().unwrap();
    assert_eq!(specified_for_trait.input_types.len(), 2);
    assert!(
        specified_for_trait
            .input_types
            .iter()
            .all(|input| input.name.is_none())
    );
    assert_path_is!(&specified_for_trait.input_types[0].ty.0, ["int"]);
    assert_path_is!(&specified_for_trait.input_types[1].ty.0, ["S"]);
    assert!(specified_for_trait.output_types.is_empty());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_trait_impl_where_clauses() {
    let module = parse_module_ast(indoc! { r#"
        struct TransformIter<I, T, O> {
            iterator: I,
            mapper: (T) -> O,
        }

        impl<I, T, O> Iterator for <Self = TransformIter<I, T, O> |-> Item = O>
        where
            I: Iterator<Item = T>
        {
            fn next(it: &mut TransformIter<I, T, O>) -> None | Some(O) {
                None
            }
        }
    "# });

    let imp = &module.impls[ast::ImplAstIndex::new(0)];
    assert_eq!(
        imp.generic_params
            .type_params()
            .iter()
            .map(|(name, _)| *name)
            .collect::<Vec<_>>(),
        vec![ustr("I"), ustr("T"), ustr("O")]
    );

    let for_trait = imp.for_trait.as_ref().unwrap();
    assert_eq!(for_trait.input_types.len(), 1);
    assert_eq!(for_trait.input_types[0].name.unwrap().0, ustr("Self"));
    assert_applied_path_is!(
        &for_trait.input_types[0].ty.0,
        ["TransformIter"],
        [["I"], ["T"], ["O"]]
    );
    assert_eq!(for_trait.output_types.len(), 1);
    assert_eq!(for_trait.output_types[0].name.0, ustr("Item"));
    assert_path_is!(&for_trait.output_types[0].ty.0, ["O"]);

    assert_eq!(imp.where_clause.len(), 1);
    let constraint = &imp.where_clause[0];
    assert_path_is!(&constraint.trait_name, ["Iterator"]);
    assert_eq!(constraint.input_types.len(), 1);
    assert!(constraint.input_types[0].name.is_none());
    assert_path_is!(&constraint.input_types[0].ty.0, ["I"]);
    assert_eq!(constraint.output_types.len(), 1);
    assert_eq!(constraint.output_types[0].name.0, ustr("Item"));
    assert_path_is!(&constraint.output_types[0].ty.0, ["T"]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_type_def_where_clauses() {
    let src = indoc! { r#"
        struct ZipIterator<L, R, A, B>
        where
            L: Iterator<Item = A>,
            R: Iterator<Item = B>
        {
            left: L,
            right: R,
        }

        enum StreamState<I, T>
        where
            I: Iterator<Item = T>
        {
            Ready(I),
            Done,
        }
    "# };
    let src = join_src(&[map_iterator_type_def_src(), witnessed_type_def_src(), src]);
    let module = parse_module_ast(&src);

    assert_type_def_constraints(
        &module.type_defs[0],
        ["I", "T", "O"],
        [constraint(
            ["Iterator"],
            [unnamed_constraint_input(["I"])],
            [output_binding("Item", ["T"])],
        )],
    );

    assert_type_def_constraints(
        &module.type_defs[1],
        ["Input", "Output"],
        [constraint(
            ["testing", "TestAssoc"],
            [unnamed_constraint_input(["Input"])],
            [output_binding("Output", ["Output"])],
        )],
    );

    assert_type_def_constraints(
        &module.type_defs[2],
        ["L", "R", "A", "B"],
        [
            constraint(
                ["Iterator"],
                [unnamed_constraint_input(["L"])],
                [output_binding("Item", ["A"])],
            ),
            constraint(
                ["Iterator"],
                [unnamed_constraint_input(["R"])],
                [output_binding("Item", ["B"])],
            ),
        ],
    );

    assert_type_def_constraints(
        &module.type_defs[3],
        ["I", "T"],
        [constraint(
            ["Iterator"],
            [unnamed_constraint_input(["I"])],
            [output_binding("Item", ["T"])],
        )],
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parse_multi_parameter_type_def_where_clauses() {
    let module = parse_module_ast(indoc! { r#"
        struct NamedCast<From, To>
        where
            Cast<From = From, To = To>
        {
            value: From,
        }

        struct Convertible<From, To, Via>
        where
            Convert<From = From, To = To |-> Via = Via>
        {
            value: From,
        }

        struct MultiOutput<Left, Right, Combined, Error>
        where
            Combine<Left = Left, Right = Right |-> Output = Combined, Error = Error>
        {
            left: Left,
            right: Right,
        }
    "# });

    assert_type_def_constraints(
        &module.type_defs[0],
        ["From", "To"],
        [constraint(
            ["Cast"],
            [
                named_constraint_input("From", ["From"]),
                named_constraint_input("To", ["To"]),
            ],
            [],
        )],
    );

    assert_type_def_constraints(
        &module.type_defs[1],
        ["From", "To", "Via"],
        [constraint(
            ["Convert"],
            [
                named_constraint_input("From", ["From"]),
                named_constraint_input("To", ["To"]),
            ],
            [output_binding("Via", ["Via"])],
        )],
    );

    assert_type_def_constraints(
        &module.type_defs[2],
        ["Left", "Right", "Combined", "Error"],
        [constraint(
            ["Combine"],
            [
                named_constraint_input("Left", ["Left"]),
                named_constraint_input("Right", ["Right"]),
            ],
            [
                output_binding("Output", ["Combined"]),
                output_binding("Error", ["Error"]),
            ],
        )],
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_trait_constraint_bindings_report_structured_errors() {
    let mut session = TestSession::new();

    match session
        .fail_compilation("struct Bad<From, To> where Cast<Src = From, To = To> (From)")
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitConstraint {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, "Cast");
            assert_eq!(
                kind,
                InvalidTraitConstraintKind::UnknownInputBinding { name: ustr("Src") }
            );
        }
        other => panic!("expected InvalidTraitConstraint, got {other:?}"),
    }

    match session
        .fail_compilation("struct Bad<From, To> where Cast<From = From, From = To> (From)")
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitConstraint {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, "Cast");
            assert_eq!(
                kind,
                InvalidTraitConstraintKind::DuplicateInputBinding { name: ustr("From") }
            );
        }
        other => panic!("expected InvalidTraitConstraint, got {other:?}"),
    }

    match session
        .fail_compilation("struct Bad<From, To> where Cast<From = From> (From)")
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitConstraint {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, "Cast");
            assert_eq!(
                kind,
                InvalidTraitConstraintKind::MissingInputBindings {
                    names: vec![ustr("To")]
                }
            );
        }
        other => panic!("expected InvalidTraitConstraint, got {other:?}"),
    }

    match session
        .fail_compilation("struct Bad<From, To> where From: Cast<To = To> (From)")
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitConstraint {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, "Cast");
            assert_eq!(
                kind,
                InvalidTraitConstraintKind::ExpectedNamedInputs { expected_count: 2 }
            );
        }
        other => panic!("expected InvalidTraitConstraint, got {other:?}"),
    }
}

/// A type parameter hides the module's types of its name, whether applied or not; applying it is
/// an error, as it takes no arguments.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn applied_type_parameters_hide_module_types_of_their_name() {
    let error = TestSession::new()
        .fail_compilation(
            "enum T<! E> { End, R(() -> int ! E) }\nfn f<T>(x: T, y: T<! read>) -> int { 1 }",
        )
        .into_inner();
    match error {
        CompilationErrorImpl::WrongNumberOfEffectArguments {
            type_name,
            expected: 0,
            got: 1,
            ..
        } => assert_eq!(type_name, ustr("T")),
        other => panic!("expected WrongNumberOfEffectArguments, got {other:?}"),
    }
    let error = TestSession::new()
        .fail_compilation("struct T<U>(U)\nfn f<T>(x: T, y: T<int>) -> int { 1 }")
        .into_inner();
    assert!(
        matches!(
            error,
            CompilationErrorImpl::WrongNumberOfArguments {
                expected: 0,
                got: 1,
                ..
            }
        ),
        "{error:?}"
    );
}

/// In a type declaration, a type parameter hides the module's type of its name, so it makes no
/// recursive reference to it: not to the declaration itself, nor to another declaration, with
/// which it would otherwise make a recursive group.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_parameters_hide_module_types_in_declarations() {
    for src in [
        "struct Box<Box>(Box)\nfn f(x: Box<int>) -> int { x.0 }\nf(Box(3))",
        "struct A<B>(B)\nstruct B { x: A<int> }\nfn f(x: B) -> int { x.x.0 }\nf(B { x: A(3) })",
        "enum R<T> { End, Next(R<T>), Hold(T) }\n\
         enum T { Leaf, Go(R<int>) }\n\
         fn f(x: T) -> int { match x { T::Leaf => 0, T::Go(r) => 3 } }\n\
         f(T::Go(R::Hold(2)))",
    ] {
        assert_val_eq!(TestSession::new().run(src), int(3));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn duplicate_generic_params_report_structured_errors() {
    let mut session = TestSession::new();

    match session.fail_compilation("struct Bad<T, T>(T)").into_inner() {
        CompilationErrorImpl::InvalidGenericParams { owner, kind, .. } => {
            assert_eq!(owner, GenericParamsOwner::TypeDef { name: ustr("Bad") });
            assert_eq!(
                kind,
                InvalidGenericParamsKind::DuplicateParam { name: ustr("T") }
            );
        }
        other => panic!("expected InvalidGenericParams, got {other:?}"),
    }

    match session
        .fail_compilation(indoc! { r#"
            struct Wrapper<T>(T)

            impl<T, T> Cast for <From = T, To = Wrapper<T>> {
                fn cast(self) -> Wrapper<T> {
                    Wrapper(self)
                }
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidGenericParams { owner, kind, .. } => {
            assert_eq!(
                owner,
                GenericParamsOwner::TraitImpl {
                    trait_name: ustr("Cast")
                }
            );
            assert_eq!(
                kind,
                InvalidGenericParamsKind::DuplicateParam { name: ustr("T") }
            );
        }
        other => panic!("expected InvalidGenericParams, got {other:?}"),
    }

    match session
        .fail_compilation(indoc! { r#"
            fn keep<T, T>(value: T) -> T {
                value
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidGenericParams { owner, kind, .. } => {
            assert_eq!(owner, GenericParamsOwner::Function { name: ustr("keep") });
            assert_eq!(
                kind,
                InvalidGenericParamsKind::DuplicateParam { name: ustr("T") }
            );
        }
        other => panic!("expected InvalidGenericParams, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn user_defined_generic_type_defs_lower_to_type_schemes() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! { r#"
        enum Option<A> {
            None,
            Some(A),
        }
    "# });

    let option_def = module.get_type_def(ustr("Option")).unwrap();
    assert_eq!(
        option_def.param_names().collect::<Vec<_>>(),
        vec![ustr("A")]
    );
    assert_eq!(option_def.shape.ty_quantifiers, vec![TypeVar::new(0)]);
    assert!(option_def.shape.constraints.is_empty());
    let option_shape = option_def.shape_ty().data().clone().into_variant().unwrap();
    assert_eq!(
        option_shape,
        [
            (ustr("None"), Type::unit()),
            (ustr("Some"), Type::tuple([Type::variable_id(0)])),
        ]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_named_type_from_user_definition() {
    let mut session = TestSession::new();

    let make_some_src = join_src(&[
        option_type_def_src(),
        indoc! { r#"
            fn make_some() {
                Option::Some("hello")
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &make_some_src,
        "make_some",
        "() -> test::Option<string>",
    );

    let unwrap_or_zero_src = join_src(&[
        option_type_def_src(),
        indoc! { r#"
            fn unwrap_or_zero(value) {
                match value {
                    Some(inner) => inner,
                    None => 0,
                }
            }

            unwrap_or_zero(Option::Some(41))
        "# },
    ]);
    assert_val_eq!(session.run(&unwrap_or_zero_src), int(41));

    let annotated_value_src = join_src(&[
        option_type_def_src(),
        indoc! { r#"
            let value: Option<int> = Option::Some(41);
            match value {
                Some(inner) => inner,
                None => 0,
            }
        "# },
    ]);
    assert_val_eq!(session.run(&annotated_value_src), int(41));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_alias_constructors_infer_the_full_structural_type() {
    let mut session = TestSession::new();
    for (src, expected) in [
        ("Ordering::Less", "Ordering"),
        ("std::Option::Some(42)", "Option<int>"),
        ("let x: Option<bool> = Option::None; x", "Option<bool>"),
        (
            "type Maybe<T> = Option<T>; (Maybe::Some(true), Maybe::Some(1))",
            "(Option<bool>, Option<int>)",
        ),
        ("let x: Less | Other = Less; x", "Less | Other"),
    ] {
        let ty = session.run_value(src).ty;
        assert_eq!(ty, session.resolve_defined_type(expected).unwrap(), "{src}");
    }
    session.fail_compilation("let x: Less | Other = Ordering::Less; x");
    session.fail_compilation("fn f(x) { match x { Ordering::Less => 1, _ => 0 } } f(Other)");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_alias_patterns_and_recursive_payloads() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            type List<T> = Nil | Cons { head: T, tail: List<T> };
            fn first(xs) {
                match xs {
                    List::Cons { head, tail } => Option::Some(head),
                    List::Nil => Option::None,
                }
            }
            match first(List::Cons { head: 42, tail: List::Nil }) {
                Option::Some(x) => x,
                None => 0,
            }
        "# }),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_alias_rejects_unknown_tags_and_wrong_payloads() {
    let mut session = TestSession::new();
    for src in [
        "Option::Missing",
        "Option::Missing(1)",
        "Option::Missing { x: 1 }",
        "match Ordering::Less { Ordering::Missing => 1, _ => 0 }",
    ] {
        let CompilationErrorImpl::InvalidVariantName { name, .. } =
            session.fail_compilation(src).into_inner()
        else {
            panic!("expected invalid variant name for {src}");
        };
        assert_eq!(name.start_usize(), src.find("Missing").unwrap());
    }
    for src in [
        "Option::Some",
        "Option::Some(1, 2)",
        "Option::None(1)",
        "type Flag = Set(bool) | Unset; Flag::Set(1)",
        "type Flag = Set { value: bool } | Unset; Flag::Set { other: true }",
        "type Flag = Set { value: bool } | Unset; Flag::Set(true)",
        "type Pair = (int, int); Pair::First",
    ] {
        session.fail_compilation(src);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_enum_patterns_infer_named_generic_type() {
    let mut session = TestSession::new();

    let unwrap_or_src = join_src(&[
        option_type_def_src(),
        indoc! { r#"
            fn unwrap_or(default, value) {
                match value {
                    Option::Some(inner) => inner,
                    Option::None => default,
                }
            }

            unwrap_or(0, Option::Some(41))
        "# },
    ]);
    assert_val_eq!(session.run(&unwrap_or_src), int(41));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_enum_patterns_infer_named_recursive_type() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Tree<T> {
                Leaf(T),
                Node(Tree<T>, Tree<T>),
            }

            fn sum(tree) {
                match tree {
                    Tree::Leaf(v) => v,
                    Tree::Node(l, r) => sum(l) + sum(r),
                }
            }

            sum(Tree::Node(Tree::Node(Tree::Leaf(2), Tree::Leaf(3)), Tree::Leaf(4)))
        "# }),
        int(9)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn qualified_enum_pattern_rejects_unknown_variant() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! { r#"
            enum Option<T> {
                None,
                Some(T),
            }

            match Option::Some(1) {
                Option::Missing => 0,
                _ => 1,
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidVariantName { valid, .. } => {
            assert_eq!(valid, ["None", "Some"]);
        }
        error => panic!("expected invalid variant name, got {error:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constrained_named_type_from_user_definition() {
    let mut session = TestSession::new();

    let make_bool_src = join_src(&[
        witnessed_type_def_src(),
        indoc! { r#"
            fn make_bool() {
                Witnessed(true)
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &make_bool_src,
        "make_bool",
        "() -> test::Witnessed<bool, string>",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn multi_parameter_trait_constraints_from_user_definition() {
    let mut session = TestSession::new();

    let make_cast_box = session.compile_and_get_fn_def(
        indoc! { r#"
            struct CastBox<From, To>
            where
                Cast<From = From, To = To>
            (From)

            fn make_cast_box() {
                let value: CastBox<int, float> = CastBox(1);
                value
            }
        "# },
        "make_cast_box",
    );
    assert!(make_cast_box.ty_scheme.ty_quantifiers.is_empty());
    assert_eq!(
        make_cast_box
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        "() -> test::CastBox<int, float>"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_struct_patterns_from_user_definition() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            struct Box<T>(T)

            let Box(value) = Box(41);
            value
        "# }),
        int(41)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn map_iterator_named_type_from_user_definition() {
    let mut session = TestSession::new();

    let build_map_iterator_src = join_src(&[
        map_iterator_type_def_src(),
        map_iterator_impl_src(),
        indoc! { r#"
            fn build_map_iterator() {
                MapIterator {
                    iterator: iter(["a", "bc"]),
                    mapper: |x| len(x),
                }
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &build_map_iterator_src,
        "build_map_iterator",
        "() -> test::MapIterator<ArrayIterator<string>, string, int>",
    );

    let run_map_iterator_src = join_src(&[
        &build_map_iterator_src,
        indoc! { r#"
            let mut total = 0;
            for score in build_map_iterator() {
                total += score;
            };
            total
        "# },
    ]);
    assert_val_eq!(session.run(&run_map_iterator_src), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_impl_with_explicit_binders_for_user_defined_map_iterator() {
    let mut session = TestSession::new();

    let build_map_iterator_src = join_src(&[
        map_iterator_type_def_src(),
        map_iterator_impl_with_explicit_binders_src(),
        indoc! { r#"
            fn build_map_iterator() {
                MapIterator {
                    iterator: iter(["a", "bc"]),
                    mapper: |x| len(x),
                }
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &build_map_iterator_src,
        "build_map_iterator",
        "() -> test::MapIterator<ArrayIterator<string>, string, int>",
    );

    let run_map_iterator_src = join_src(&[
        &build_map_iterator_src,
        indoc! { r#"
            let mut total = 0;
            for score in build_map_iterator() {
                total += score;
            };
            total
        "# },
    ]);
    assert_val_eq!(session.run(&run_map_iterator_src), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_impl_with_explicit_outputs_for_user_defined_map_iterator() {
    let mut session = TestSession::new();

    let build_map_iterator_src = join_src(&[
        map_iterator_type_def_src(),
        map_iterator_impl_with_explicit_outputs_src(),
        indoc! { r#"
            fn build_map_iterator() {
                MapIterator {
                    iterator: iter(["a", "bc"]),
                    mapper: |x| len(x),
                }
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &build_map_iterator_src,
        "build_map_iterator",
        "() -> test::MapIterator<ArrayIterator<string>, string, int>",
    );

    let run_map_iterator_src = join_src(&[
        &build_map_iterator_src,
        indoc! { r#"
            let mut total = 0;
            for score in build_map_iterator() {
                total += score;
            };
            total
        "# },
    ]);
    assert_val_eq!(session.run(&run_map_iterator_src), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_impl_with_where_clause_for_user_defined_map_iterator() {
    let mut session = TestSession::new();

    let build_map_iterator_src = join_src(&[
        map_iterator_type_def_src(),
        map_iterator_impl_with_where_clause_src(),
        indoc! { r#"
            fn build_map_iterator() {
                MapIterator {
                    iterator: iter(["a", "bc"]),
                    mapper: |x| len(x),
                }
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &build_map_iterator_src,
        "build_map_iterator",
        "() -> test::MapIterator<ArrayIterator<string>, string, int>",
    );

    let run_map_iterator_src = join_src(&[
        &build_map_iterator_src,
        indoc! { r#"
            let mut total = 0;
            for score in build_map_iterator() {
                total += score;
            };
            total
        "# },
    ]);
    assert_val_eq!(session.run(&run_map_iterator_src), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn grammar_extractor_covers_advanced_generic_type_syntax() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Option<T> {
                None,
                Some(T),
            }

            struct Wrapper<T>(T)

            struct MapIterator<I, T, O>
            where
                I: Iterator<Item = T>
            {
                iterator: I,
                mapper: (T) -> O,
            }

            enum StreamState<I, T>
            where
                I: Iterator<Item = T>
            {
                Ready(I),
                Done,
            }

            impl<T> Cast for <From = T, To = Wrapper<T>> {
                fn cast(self) -> Wrapper<T> {
                    Wrapper(self)
                }
            }

            impl<I, T, O> Iterator for <Self = MapIterator<I, T, O> |-> Item = O> {
                fn next(it: &mut MapIterator<I, T, O>) -> None | Some(O) {
                    match next(it.iterator) {
                        Some(data) => Some(it.mapper(data)),
                        None => None,
                    }
                }
            }

            let wrapped: Wrapper<int> = cast(2);
            let state = StreamState::Ready(iter([wrapped.0, 40]));
            let result: Option<int> = match state {
                Ready(iterator) => {
                    let mut total = 0;
                    let values = MapIterator {
                        iterator,
                        mapper: |x| x + 1,
                    };
                    for value in values {
                        total += value;
                    };
                    Option::Some(total)
                },
                Done => Option::None,
            };

            match result {
                Some(value) => value,
                None => 0,
            }
        "# }),
        int(44)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_impl_for_user_defined_zip_iterator() {
    let mut session = TestSession::new();

    let build_zip_iterator_src = join_src(&[
        zip_iterator_type_def_src(),
        zip_iterator_impl_src(),
        indoc! { r#"
            fn build_zip_iterator() {
                ZipIterator {
                    left: iter([1 as int, 20 as int]),
                    right: iter(["a", "bbb"]),
                }
            }
        "# },
    ]);
    assert_compiled_fn_type(
        &mut session,
        &build_zip_iterator_src,
        "build_zip_iterator",
        "() -> test::ZipIterator<ArrayIterator<int>, ArrayIterator<string>, int, string> ! fallible",
    );

    let run_zip_iterator_src = join_src(&[
        &build_zip_iterator_src,
        indoc! { r#"
            fn pair_score(pair) {
                pair.0 + len(pair.1)
            }

            let mut total = 0;
            for score in build_zip_iterator() {
                total += pair_score(score)
            };
            total
        "# },
    ]);
    assert_val_eq!(session.run(&run_zip_iterator_src), int(25));
}

/// An output effect that the header leaves unwritten is what the methods perform: their own
/// effects and those of the requirements they use, without a variable of its own.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_unwritten_output_effect_is_what_the_methods_perform() {
    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            struct Countdown<T> { n: int, tag: T }

            impl<T> Iterator for Countdown<T> {
                fn next(it: &mut Countdown<T>) -> Option<int> {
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
        "# },
    );
    for header in [
        "impl<T> Iterator for <Self = Countdown<T> |-> Item = int ! NextEffect = fallible>",
        "impl<I ! e₀> Iterator for <Self = Wrap<I> |-> Item = int ! NextEffect = e₀> where I: Iterator <Item = int ! NextEffect = e₀>",
    ] {
        assert!(
            rendered.contains(header),
            "expected {header}, got:\n{rendered}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_impl_headers_use_source_syntax() {
    let mut session = TestSession::new();

    let rendered = format_compiled_module(
        &mut session,
        &join_src(&[
            indoc! { r#"
                struct S(string)

                impl Ord for S {
                    fn cmp(self, other: S) {
                        cmp(len(self.0), len(other.0))
                    }
                }
            "# },
            map_iterator_type_def_src(),
            map_iterator_impl_with_explicit_outputs_src(),
            indoc! { r#"
                struct TransformIter<I, T, O> {
                    iterator: I,
                    mapper: (T) -> O,
                }

                struct PureIterHolder<I, T>
                where
                    I: Iterator<Item = T ! NextEffect = ()>
                (I)

                impl<I, T, O> Iterator for TransformIter<I, T, O>
                where
                    I: Iterator<Item = T>
                {
                    fn next(it: &mut TransformIter<I, T, O>) -> None | Some(O) {
                        match next(it.iterator) {
                            Some(data) => Some(it.mapper(data)),
                            None => None,
                        }
                    }
                }
            "# },
            indoc! { r#"
                struct ReadWriteIter(())

                impl Iterator for <Self = ReadWriteIter |-> Item = int ! NextEffect = (read, write)> {
                    fn next(it: &mut ReadWriteIter) -> None | Some(int) {
                        effects::read();
                        effects::write();
                        None
                    }
                }
            "# },
            indoc! { r#"
                struct EffectBox<! E> {
                    f: () -> () ! E,
                }
            "# },
            indoc! { r#"
                trait Effectful<Self |-> ! InputEffect, OutputEffect> {
                    fn run(value: Self, callback: () -> () ! InputEffect) ! OutputEffect;
                }
            "# },
        ]),
    );

    assert!(
        rendered.contains("impl Ord for S ("),
        "expected unary-input impl sugar, got:\n{rendered}"
    );
    assert!(
        rendered.contains(
            "impl<I, T, O ! e₀> Iterator for <Self = MapIterator<I, T, O> |-> Item = O ! NextEffect = e₀>"
        ),
        "expected explicit output impl header, got:\n{rendered}"
    );
    assert!(
        rendered.contains(
            "impl<I, T, O ! e₀> Iterator for <Self = TransformIter<I, T, O> |-> Item = O ! NextEffect = e₀>"
        ) && rendered.contains("struct PureIterHolder<I, T> where I: Iterator <Item = T ! NextEffect = ()>"),
        "expected impl where clause in module formatting, got:\n{rendered}"
    );
    assert!(
        rendered.contains(
            "impl Iterator for <Self = ReadWriteIter |-> Item = int ! NextEffect = (read, write)>"
        ),
        "expected multi-effect output binding to be parenthesized, got:\n{rendered}"
    );
    assert!(
        rendered.contains("struct EffectBox<! E> { f: () -> () ! E }"),
        "expected type definition effect generic syntax to be preserved, got:\n{rendered}"
    );
    assert!(
        rendered
            .contains("fn run(value: Self, callback: () -> () ! InputEffect) -> () ! OutputEffect"),
        "expected trait method display to use associated effect names, got:\n{rendered}"
    );
}

/// An impl shows a method that it shares with others, a function generic over what each applies
/// it to, at its own types; the function keeps its generics.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_impls_show_a_shared_method_at_their_own_types() {
    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            fn inc(x: int) -> int { x + 1 }
            fn neg(x: float) -> float { 0.0 - x }
            fn both() -> int {
                let a = [inc];
                let b = a;
                let c = [neg];
                let d = c;
                (b[0])(1)
            }
        "# },
    );
    for expected in [
        "fn eq(left: (int) -> int, right: (int) -> int) -> bool",
        "fn eq(left: (float) -> float, right: (float) -> float) -> bool",
        "fn $_ferlium_function_value_eq<A>(left: A, right: A) -> bool",
    ] {
        assert!(
            rendered.contains(expected),
            "expected {expected}, got:\n{rendered}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_type_defs_include_doc_comments() {
    let mut session = TestSession::new();

    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            /// An optional value.
            enum Option<T> {
                Some(T),
                None,
            }

            /// Stores one value.
            struct Box<T>(T)
        "# },
    );

    assert!(
        rendered.contains("/// An optional value.\nenum Option<T>"),
        "expected enum doc comments in module formatting, got:\n{rendered}"
    );
    assert!(
        rendered.contains("/// Stores one value.\nstruct Box<T>"),
        "expected struct doc comments in module formatting, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_type_defs_include_field_doc_comments() {
    let mut session = TestSession::new();

    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            struct User {
                /// Stable user id.
                id: int,
                /// Display name.
                name: string,
            }

            struct Pair(
                /// Left value.
                int,
                /// Right value.
                string,
            )

            enum Result<T, E> {
                /// Success.
                Ok(
                    /// Success value.
                    T,
                ),
                /// Failure.
                Err {
                    /// Error value.
                    error: E,
                },
            }
        "# },
    );

    assert!(
        rendered.contains(
            "struct User {\n    /// Stable user id.\n    id: int,\n    /// Display name.\n    name: string,\n}"
        ),
        "expected record struct field docs in module formatting, got:\n{rendered}"
    );
    assert!(
        rendered.contains(
            "struct Pair (\n    /// Left value.\n    int,\n    /// Right value.\n    string,\n)"
        ),
        "expected tuple struct field docs in module formatting, got:\n{rendered}"
    );
    assert!(
        rendered.contains("/// Success.\n    Ok(\n        /// Success value.\n        T,\n    ),"),
        "expected tuple variant docs in module formatting, got:\n{rendered}"
    );
    assert!(
        rendered.contains(
            "/// Failure.\n    Err {\n        /// Error value.\n        error: E,\n    },"
        ),
        "expected record variant docs in module formatting, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_functions_preserve_source_generic_names() {
    let mut session = TestSession::new();

    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            fn f<X>(x: X, y) {
                (x, y)
            }
        "# },
    );
    assert!(
        rendered.contains("fn f<X, B>(x: X, y: B) -> (X, B) where ")
            && rendered.contains("X: Value")
            && rendered.contains("B: Value"),
        "expected source generic name plus generated name in signature, got:\n{rendered}"
    );

    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            fn f<B>(x: B, y) {
                (x, y)
            }
        "# },
    );
    assert!(
        rendered.contains("fn f<B, C>(x: B, y: C) -> (B, C) where ")
            && rendered.contains("B: Value")
            && rendered.contains("C: Value"),
        "expected generated generic name to skip the source name, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("fn f<B, B>"),
        "generated generic name should not collide with source generic name:\n{rendered}"
    );

    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            fn f<X>(y, x: X) {
                (y, x)
            }
        "# },
    );
    assert!(
        rendered.contains("fn f<X, B>(y: B, x: X) -> (B, X) where ")
            && rendered.contains("X: Value")
            && rendered.contains("B: Value"),
        "expected explicit generic to stay first even when inferred arguments appear first, got:\n{rendered}"
    );

    let function = session.compile_and_get_fn_def(
        indoc! { r#"
            fn f<X>(y, x: X) {
                (y, x)
            }
        "# },
        "f",
    );
    assert_eq!(function.generic_params[0].0, ustr("X"));
    assert_eq!(function.ty_scheme.ty_quantifiers[0], TypeVar::new(0));
    assert_eq!(function.ty_scheme.ty.args[1].ty, Type::variable_id(0));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn compiled_aliases_and_type_defs_preserve_source_generic_names() {
    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            type Pair<X, Y> = (X, Y);
        "# },
    );

    assert!(
        rendered.contains("Pair<X, Y>: (X, Y)"),
        "expected alias display to preserve source generic names, got:\n{rendered}"
    );

    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            struct Boxed<Item>(Item)

            enum Tree<T> {
                Leaf(T),
                Node(Tree<T>, Tree<T>),
            }

            struct Witnessed<Input, Output>
            where
                Input: Value
            (Input)
        "# },
    );

    assert!(
        rendered.contains("struct Boxed<Item> (Item,)"),
        "expected struct display to preserve source generic names, got:\n{rendered}"
    );
    assert!(
        rendered.contains("enum Tree<T> { Leaf (T,), Node (Tree<T>, Tree<T>) }"),
        "expected enum display to preserve source generic names, got:\n{rendered}"
    );
    assert!(
        rendered.contains("struct Witnessed<Input, Output> where Input: Value (Input,)"),
        "expected constrained struct display to preserve source generic names, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_to_string_user_defined_generic_enum_values() {
    let mut session = TestSession::new();
    let src = join_src(&[
        option_type_def_src(),
        indoc! { r#"
            Option::Some(32)
        "# },
    ]);

    assert_eq!(run_and_format(&mut session, &src), "Option::Some (32)");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_named_type_from_rust_definition() {
    let mut session = TestSession::new();

    let make_some = session.compile_and_get_fn_def(
        indoc! { r#"
            fn make_some() {
                testing::Option::Some("hello")
            }
        "# },
        "make_some",
    );
    assert!(
        make_some.ty_scheme.ty_quantifiers.is_empty(),
        "constructor should infer a concrete named type, got {}",
        make_some.ty_scheme.display(&session.std_module_env()),
    );
    assert_eq!(
        make_some
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        "() -> testing::Option<string>"
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            fn unwrap_or_zero(value) {
                match value {
                    Some(inner) => inner,
                    None => 0,
                }
            }

            unwrap_or_zero(testing::Option::Some(41))
        "# }),
        int(41)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn unwrap_or_zero(value) {
                match value {
                    Some(inner) => inner,
                    None => 0,
                }
            }

            unwrap_or_zero(testing::Option::None)
        "# }),
        int(0)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            fn unwrap_or_zero(value) {
                match value {
                    testing::Option::Some(inner) => inner,
                    testing::Option::None => 0,
                }
            }

            unwrap_or_zero(testing::Option::Some(41))
        "# }),
        int(41)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constrained_named_type_from_rust_definition() {
    let mut session = TestSession::new();

    let make_string = session.compile_and_get_fn_def(
        indoc! { r#"
            fn make_string() {
                testing::Witnessed("hello")
            }
        "# },
        "make_string",
    );
    assert!(
        make_string.ty_scheme.ty_quantifiers.is_empty(),
        "constraint-instantiated constructor should not stay polymorphic, got {}",
        make_string.ty_scheme.display(&session.std_module_env()),
    );
    assert_eq!(
        make_string
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        "() -> testing::Witnessed<string, int>"
    );

    let make_bool = session.compile_and_get_fn_def(
        indoc! { r#"
            fn make_bool() {
                testing::Witnessed(true)
            }
        "# },
        "make_bool",
    );
    assert!(
        make_bool.ty_scheme.ty_quantifiers.is_empty(),
        "constraint-instantiated constructor should not stay polymorphic, got {}",
        make_bool.ty_scheme.display(&session.std_module_env()),
    );
    assert_eq!(
        make_bool
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        "() -> testing::Witnessed<bool, string>"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn structured_trait_improvement_uses_trait_policy_not_trait_name() {
    let mut session = TestSession::new();

    assert_compiled_fn_type(
        &mut session,
        indoc! { r#"
            struct DemandsWitness<A>
            where
                A: testing::TestWitnessedProject<Output = int>
            (A)

            fn project_witness(value: testing::Witnessed<string, _>) {
                DemandsWitness(value)
            }
        "# },
        "project_witness",
        "(testing::Witnessed<string, int>) -> test::DemandsWitness<testing::Witnessed<string, int>>",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn map_iterator_named_type_from_rust_definition() {
    let mut session = TestSession::new();

    let build_map_iterator = session.compile_and_get_fn_def(
        indoc! { r#"
            fn build_map_iterator() {
                testing::MapIterator {
                    iterator: iter(["a", "bc"]),
                    mapper: |x| len(x),
                }
            }
        "# },
        "build_map_iterator",
    );
    assert!(
        build_map_iterator.ty_scheme.ty_quantifiers.is_empty(),
        "constructor should infer a concrete named type, got {}",
        build_map_iterator
            .ty_scheme
            .display(&session.std_module_env()),
    );
    assert_eq!(
        build_map_iterator
            .ty_scheme
            .ty()
            .format_with(&session.std_module_env())
            .to_string(),
        "() -> testing::MapIterator<ArrayIterator<string>, string, int>"
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            let it = testing::MapIterator {
                iterator: iter(["a", "bc"]),
                mapper: |x| len(x),
            };
            it.mapper("abc")
        "# }),
        int(3)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_record_enum_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Message {
                Quit,
                Move { x: int, y: int },
            }

            Message::Move { y: 30 + 10, x: 30 }
        "# }),
        variant_raw("Move", tuple!(int(30), int(40)))
    );

    let mod_src = indoc! { "
        enum Message {
            Quit,
            Flag { v0: bool, v1: bool }
        }
    " };
    assert_val_eq!(
        session.run(&format!(
            "{mod_src} Message::Flag {{ v1: false, v0: true }}"
        )),
        variant_raw("Flag", tuple!(bool(true), bool(false)))
    );

    assert_eq!(
        *session
            .fail_compilation(&format!(r#"{mod_src} Message::Flag {{ v0: true }}"#))
            .as_missing_struct_field()
            .unwrap()
            .1,
        "v1"
    );
    assert_eq!(
        *session
            .fail_compilation(&format!(
                r#"{mod_src} Message::Flag {{ v1: false, v0: true, v2: false }}"#
            ))
            .as_invalid_struct_field()
            .unwrap()
            .1,
        "v2"
    );
    session
        .fail_compilation(&format!(
            r#"{mod_src} Message::Flag {{ v1: false, v0: 1.0 }}"#
        ))
        .expect_type_mismatch("float", "bool");

    // shorthand syntax when variable name matches field name
    session.run(&format!(
        r#"{mod_src} let v0 = true; let v1 = false; Message::Flag {{ v0, v1 }}"#
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_tuple_enum_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Player {
                Basic(string),
                Positioned(int, int),
            }

            Player::Positioned(30 + 10, 0)
        "# }),
        variant_raw("Positioned", tuple!(int(40), int(0)))
    );

    let mod_src = indoc! { "
        enum Player {
            Basic(string),
            State(bool)
        }
    " };
    assert_val_eq!(
        session.run(&format!(r#"{mod_src} Player::Basic("ok")"#)),
        variant_raw("Basic", tuple!(string("ok")))
    );
    assert_val_eq!(
        session.run(&format!("{mod_src} Player::State(false)")),
        variant_raw("State", tuple!(bool(false)))
    );
    session
        .fail_compilation(&format!("{mod_src} Player::State(1.0)"))
        .expect_type_mismatch("float", "bool");
    session
        .fail_compilation(&format!("{mod_src} Player::State()"))
        .expect_wrong_number_of_arguments(1, 0);
    session
        .fail_compilation(&format!("{mod_src} Player::State(true, 1.0)"))
        .expect_wrong_number_of_arguments(1, 2);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_mix_enum_values() {
    let mut session = TestSession::new();
    let mod_src = indoc! { r#"
        enum Message {
            Quit,
            Move { x: int, y: int },
            Write(string),
            ChangeColor(int, int, int),
        }
    "# };

    assert_val_eq!(
        session.run(&format!("{mod_src} Message::Quit")),
        variant_unit("Quit")
    );

    assert_val_eq!(
        session.run(&format!("{mod_src} Message::Move {{ x: 30, y: 40 }}")),
        variant_raw("Move", tuple!(int(30), int(40)))
    );

    assert_val_eq!(
        session.run(&format!(r#"{mod_src} Message::Write("Hello, world!")"#)),
        variant_raw("Write", tuple!(string("Hello, world!"))),
    );

    assert_val_eq!(
        session.run(&format!("{mod_src} Message::ChangeColor(255, 0, 0)")),
        variant_raw("ChangeColor", tuple!(int(255), int(0), int(0)))
    );

    // A callable case makes the entire enum unsuitable for host export, even when inactive.
    // Keep its execution in script, separate from the named-enum export checks above.
    assert_val_eq!(
        session.run(indoc! {r#"
            enum Message { Quit, Callback((int) -> int) }
            fn observe(message: Message) {
                match message {
                    Message::Quit => Quit,
                    Message::Callback(f) => Callback(f(41)),
                }
            }
            observe(Message::Callback(|x| x + 1))
        "#}),
        variant_raw("Callback", tuple!(int(42)))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_enum_values() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! { r#"
            enum List {
                Nil,
                Cons(int, List),
            }

            let xs = List::Cons(1, List::Cons(2, List::Nil));
            match xs {
                Cons(a, tail) => match tail {
                    Cons(b, tail2) => match tail2 {
                        Nil => a + b,
                        Cons(c, rest) => c,
                    },
                    Nil => 0,
                },
                Nil => 0,
            }
        "# }),
        int(3)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            enum A {
                End,
                Next(B),
            }
            enum B {
                Back(A),
            }

            let value = A::Next(B::Back(A::End));
            match value {
                Next(b) => match b {
                    Back(a) => match a {
                        End => 1,
                        Next(next) => 0,
                    },
                },
                End => 0,
            }
        "# }),
        int(1)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            enum GList<T> {
                Nil,
                Cons(T, GList<T>),
            }

            let xs = GList::Cons(1, GList::Nil);
            match xs {
                Cons(a, tail) => a,
                Nil => 0,
            }
        "# }),
        int(1)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            enum Tree {
                Leaf,
                Node(NodeData),
            }
            struct NodeData {
                left: Tree,
                right: Tree,
            }

            let tree = Tree::Node(NodeData { left: Tree::Leaf, right: Tree::Leaf });
            match tree {
                Node(data) => match data.left {
                    Leaf => 1,
                    Node(next) => 0,
                },
                Leaf => 0,
            }
        "# }),
        int(1)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            type AliasTree = Leaf | Node(AliasNodeData);
            struct AliasNodeData {
                left: AliasTree,
                right: AliasTree,
            }

            let tree: AliasTree = Node(AliasNodeData { left: Leaf, right: Leaf });
            match tree {
                Node(data) => match data.left {
                    Leaf => 1,
                    Node(next) => 0,
                },
                Leaf => 0,
            }
        "# }),
        int(1)
    );

    assert_val_eq!(
        session.run(indoc! { r#"
            type Payload<T> = GenericNodeData<T>;
            enum GenericTree<T> {
                Leaf,
                Node(Payload<T>),
            }
            struct GenericNodeData<T> {
                value: T,
                left: GenericTree<T>,
                right: GenericTree<T>,
            }

            let tree: GenericTree<int> = GenericTree::Node(
                GenericNodeData {
                    value: 9,
                    left: GenericTree::Leaf,
                    right: GenericTree::Leaf,
                }
            );
            match tree {
                Node(data) => data.value,
                Leaf => 0,
            }
        "# }),
        int(9)
    );

    session
        .fail_compilation(indoc! { r#"
            enum Weird<T> {
                Done,
                Next(Weird<(T, T)>),
            }
        "# })
        .expect_non_regular_recursive_generic_shape("Weird");

    session
        .fail_compilation(indoc! { r#"
            enum A<T> {
                End,
                Next(B<(T, T)>),
            }
            enum B<T> {
                Back(A<T>),
            }
        "# })
        .expect_non_regular_recursive_generic_shape("B");

    session
        .fail_compilation(indoc! { r#"
            type Payload<T> = GenericNodeData<(T, T)>;
            enum GenericTree<T> {
                Leaf,
                Node(Payload<T>),
            }
            struct GenericNodeData<T> {
                left: GenericTree<T>,
            }
        "# })
        .expect_non_regular_recursive_generic_shape("GenericNodeData");

    session
        .fail_compilation(indoc! { r#"
            type Payload<T> = GenericTree<T>;
            enum GenericTree<T> {
                Leaf,
                Node(GenericNodeData<(T, T)>),
            }
            struct GenericNodeData<T> {
                left: Payload<T>,
            }
        "# })
        .expect_non_regular_recursive_generic_shape("GenericNodeData");

    session
        .fail_compilation(indoc! { r#"
            type BadAlias = BadData;
            struct BadData {
                next: BadAlias,
            }
        "# })
        .expect_infinite_type_product_cycle("BadAlias");
}

/// A recursive group passes its effect parameters unchanged, as its type parameters: each
/// permutation or fixed effect in a recursive reference would make another instance of the group.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_types_pass_their_effect_parameters_unchanged() {
    let mut session = TestSession::new();
    // A parameter can occur several times, and other effects anywhere but in a recursive reference.
    assert_val_eq!(
        session.run(indoc! { r#"
            enum A<! E> { End, R(() -> int ! E), S(() -> bool ! E), T(() -> int ! read), Go(B<! E>) }
            enum B<! E> { Stop, Back(A<! E>) }
            fn f(x: A<! read>) -> int { 0 }
            f(A::End)
        "# }),
        int(0)
    );
    for src in [
        "enum A<! E> { End, R(() -> int ! E), Next(A<! read>) }",
        "enum A<! E, F> { End, R(() -> int ! E), S(() -> int ! F), Next(A<! F, E>) }",
        "enum A<! E> { End, R(() -> int ! E), Go(B) }\nenum B { Stop, Back(A<! read>) }",
    ] {
        session
            .fail_compilation(src)
            .expect_non_regular_recursive_generic_shape("A");
    }
}

/// A primitive effect's name always means that effect, so no effect parameter can take it: the
/// parameter could never be referred to, and a recursive reference naming it would fix the effect.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn effect_parameters_cannot_take_the_name_of_a_primitive_effect() {
    let mut session = TestSession::new();
    for (src, owner, name) in [
        (
            "enum A<! read> { End, Next(A<! read>) }\n\
             fn wrap(x: A<! read>) -> A<! write> { A::Next(x) }",
            GenericParamsOwner::TypeDef { name: ustr("A") },
            "read",
        ),
        (
            "fn f<! fallible>(g: () -> int ! fallible) -> int { g() }",
            GenericParamsOwner::Function { name: ustr("f") },
            "fallible",
        ),
        (
            "trait Run<Self |-> ! read> { fn run(x: Self) -> int ! read; }",
            GenericParamsOwner::Trait { name: ustr("Run") },
            "read",
        ),
    ] {
        match session.fail_compilation(src).into_inner() {
            CompilationErrorImpl::InvalidGenericParams {
                owner: error_owner,
                kind,
                ..
            } => {
                assert_eq!(error_owner, owner, "{src}");
                assert_eq!(
                    kind,
                    InvalidGenericParamsKind::PrimitiveEffectParam { name: ustr(name) },
                    "{src}"
                );
            }
            other => panic!("expected InvalidGenericParams for {src}, got {other:?}"),
        }
    }
}

/// A use of a type alias gives it no effect argument, so an effect parameter would stay an effect
/// that nothing chooses.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_aliases_take_no_effect_parameters() {
    let mut session = TestSession::new();
    for src in [
        "type R<! E> = End | Next(() -> int ! E);",
        "type R<T, ! E> = (T, () -> int ! E);",
        "type R<! E> = End | Next(R);",
        "type A<! E> = End | Next(B);\ntype B = End | Next(A);",
        // Not the recursive reference, which could not pass the parameter on.
        "type R<T, ! E> = End | Next(T, R<T>);",
    ] {
        let error = session.fail_compilation(src);
        let CompilationErrorImpl::InvalidGenericParams {
            owner, kind, span, ..
        } = error.into_inner()
        else {
            panic!("expected InvalidGenericParams for {src}");
        };
        assert!(
            matches!(owner, GenericParamsOwner::TypeAlias { .. }),
            "{src}"
        );
        assert_eq!(
            kind,
            InvalidGenericParamsKind::AliasEffectParam { name: ustr("E") },
            "{src}"
        );
        assert_eq!(span.start_usize(), src.find("E>").unwrap(), "{src}");
    }
    // An alias may hold effects all the same.
    assert_val_eq!(
        session
            .run("type Reader = () -> int ! read;\nfn call(f: Reader) -> int { f() }\ncall(|| 1)"),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_alias_instantiation_preserves_arguments_on_cycle_edges() {
    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            type Tree<T> = Leaf(T) | Node(Tree<T>, Tree<T>);

            fn sum<T>(tree: Tree<T>) {
                match tree {
                    Leaf(v) => v,
                    Node(l, r) => sum(l) + sum(r),
                }
            }
        "# },
    );

    assert!(
        rendered.contains("fn sum<T>(tree: Tree<T>) -> T"),
        "recursive generic alias should keep a single type argument in the signature, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("Tree<G>"),
        "recursive edge kept an uninstantiated type variable:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursive_generic_enum_instantiation_preserves_arguments_on_cycle_edges() {
    let mut session = TestSession::new();
    let rendered = format_compiled_module(
        &mut session,
        indoc! { r#"
            enum Tree<T> {
                Leaf(T),
                Node(Tree<T>, Tree<T>),
            }

            fn sum<T>(tree: Tree<T>) {
                match tree {
                    Leaf(v) => v,
                    Node(l, r) => sum(l) + sum(r),
                }
            }
        "# },
    );

    assert!(
        rendered.contains("Node (Tree<T>, Tree<T>)"),
        "recursive generic enum should keep a single type argument on recursive edges, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("Tree<G>"),
        "recursive edge kept an uninstantiated type variable:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_projections() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Action {
                Quit,
                Jump(float),
                Move { x: float, y: float },
            }

            let f = |a| match a {
                Quit => 0.0,
                Jump(h) => h,
                Move { y, x } => x - y,
            };

            f(Action::Move { x: 30.0, y: 40.0 }) + f(Action::Jump(5.0)) + f(Action::Quit)
        "# }),
        float(-5.0)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Action {
                Move1 { x: float, y: float },
                Move2 { x: float, y: float },
            }

            let f = |a| match a {
                Move1 { x, .. } => x,
                Move2 { y, .. } => -y,
            };

            f(Action::Move1 { x: 30.0, y: 40.0 }) + f(Action::Move2 { x: 30.0, y: 40.0 })
        "# }),
        float(-10.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn define_struct_types() {
    let mut session = TestSession::new();
    let mod_src = indoc! { r#"
        // Empty struct
        struct Empty {}

        // Struct with fields
        struct Person {
            name: string,
            age: int,
            is_active: bool
        }

        // Struct with fields
        struct Person2 {
            name: string,
            age: int,
            is_active: bool,
        }

        // Newtype struct
        struct Email(string)

        // Tuple struct
        struct Point(int, int)

        // Tuple struct
        struct Point2(int, int,)

        // Struct with function pointer
        struct Callable {
            callback: (string) -> ()
        }
    "# };
    let module_id = session.compile(mod_src).module_id;
    let module = session.session().expect_fresh_module(module_id);

    let empty_type = module.get_type_def(ustr("Empty")).unwrap();
    assert_eq!(empty_type.name, ustr("Empty"));
    let empty_type_shape = empty_type.shape_ty().data().as_record().unwrap().clone();
    assert_eq!(empty_type_shape, vec![]);

    let person_type = module.get_type_def(ustr("Person")).unwrap();
    assert_eq!(person_type.name, ustr("Person"));
    let person_type_shape = person_type.shape_ty().data().as_record().unwrap().clone();
    assert_eq!(
        person_type_shape,
        vec![
            (ustr("age"), int_type()),
            (ustr("is_active"), bool_type()),
            (ustr("name"), string_type()),
        ]
    );

    let person2_type = module.get_type_def(ustr("Person2")).unwrap();
    assert_eq!(person2_type.name, ustr("Person2"));
    let person2_type_shape = person2_type.shape_ty().data().as_record().unwrap().clone();
    assert_eq!(person2_type_shape, person_type_shape);

    let email_type = module.get_type_def(ustr("Email")).unwrap();
    assert_eq!(email_type.name, ustr("Email"));
    let email_type_shape = email_type.shape_ty().data().as_tuple().unwrap().clone();
    assert_eq!(email_type_shape, vec![string_type()]);

    let point_type = module.get_type_def(ustr("Point")).unwrap();
    assert_eq!(point_type.name, ustr("Point"));
    let point_type_shape = point_type.shape_ty().data().as_tuple().unwrap().clone();
    assert_eq!(point_type_shape, vec![int_type(), int_type()]);

    let point2_type = module.get_type_def(ustr("Point2")).unwrap();
    assert_eq!(point2_type.name, ustr("Point2"));
    let point2_type_shape = point2_type.shape_ty().data().as_tuple().unwrap().clone();
    assert_eq!(point2_type_shape, vec![int_type(), int_type()]);

    let callable_type = module.get_type_def(ustr("Callable")).unwrap();
    assert_eq!(callable_type.name, ustr("Callable"));
    let callable_type_shape = callable_type.shape_ty().data().as_record().unwrap().clone();
    assert_eq!(
        callable_type_shape,
        vec![(
            ustr("callback"),
            Type::function_by_val([string_type()], Type::unit())
        ),]
    );

    assert_eq!(
        session
            .fail_compilation("struct Invalid { a: int, a: int }")
            .into_inner()
            .into_duplicated_field()
            .unwrap()
            .3,
        DuplicatedFieldContext::Struct
    );
    assert_eq!(
        session
            .fail_compilation("struct Invalid { a: int, b: string, a: float }")
            .into_inner()
            .into_duplicated_field()
            .unwrap()
            .3,
        DuplicatedFieldContext::Struct
    );
    assert_eq!(
        session
            .fail_compilation("struct Invalid { a: int, b: { a: int, a: float } }")
            .into_inner()
            .into_duplicated_field()
            .unwrap()
            .3,
        DuplicatedFieldContext::Record
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_record_struct_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Person {
                name: string,
                age: int,
                is_active: bool
            }

            Person {
                name: "Alice",
                age: 20 + 10,
                is_active: true
            }
        "# }),
        tuple!(int(30), bool(true), string("Alice"))
    );

    let mod_src = "struct Person { name: string, is_active: bool }";
    assert_val_eq!(
        session.run(&format!(
            r#"{mod_src} Person {{ name: "Alice", is_active: true }}"#
        )),
        tuple!(bool(true), string("Alice"))
    );

    assert_eq!(
        *session
            .fail_compilation(&format!(r#"{mod_src} Person {{ name: "Alice" }}"#))
            .as_missing_struct_field()
            .unwrap()
            .1,
        "is_active"
    );
    assert_eq!(
        *session
            .fail_compilation(&format!(
                r#"{mod_src} Person {{ name: "Alice", is_active: true, age: 20.2 }}"#
            ))
            .as_invalid_struct_field()
            .unwrap()
            .1,
        "age"
    );
    session
        .fail_compilation(&format!(
            r#"{mod_src} Person {{ name: "Alice", is_active: 1.2 }}"#
        ))
        .expect_type_mismatch("float", "bool");

    // shorthand syntax when variable name matches field name
    session.run(&format!(
        r#"{mod_src} let name = "Alice"; let is_active = true; Person {{ name, is_active }}"#
    ));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_empty_struct_values() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"struct Empty; Empty"#), Value::unit());
    assert_val_eq!(
        session.run(r#"struct Empty2 {} Empty2 {}"#),
        Value::empty_tuple()
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_unit_like_generic_struct_values() {
    for constructor in ["Tag", "Tag()"] {
        let mut session = TestSession::new();
        assert_val_eq!(
            session.run(&format!(
                r#"
                struct Tag<T>;
                trait Kind<Self> {{ fn kind(x: Self) -> int; }}
                impl Kind for Tag<int> {{ fn kind(x: Tag<int>) -> int {{ 1 }} }}
                impl Kind for Tag<bool> {{ fn kind(x: Tag<bool>) -> int {{ 2 }} }}

                #[inline(never)]
                fn make<T>(x: T) -> (Tag<T>, Tag<T>) {{
                    let a: Tag<T> = {constructor};
                    (a, a)
                }}
                let a = make(0);
                let b = make(true);
                (kind(a.0), kind(a.1), kind(b.0), kind(b.1), a.0 == a.1, to_string(b.0))
                "#,
            )),
            tuple!(int(1), int(1), int(2), int(2), bool(true), string("Tag ()")),
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn create_tuple_struct_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"struct Email(string) Email(string_concat("h", "i"))"#),
        tuple!(string("hi"))
    );
    assert_val_eq!(
        session.run(r#"struct Email(string) Email("hi")"#),
        tuple!(string("hi"))
    );

    assert_val_eq!(
        session.run(r#"struct Email((string, )) Email((string_concat("h", "i"), ))"#),
        tuple!(tuple!(string("hi")))
    );
    assert_val_eq!(
        session.run(r#"struct Email((string, )) Email(("hi", ))"#),
        tuple!(tuple!(string("hi")))
    );

    assert_val_eq!(
        session.run(r#"struct Point(int, int) Point(1 + 0, 2)"#),
        tuple!(int(1), int(2))
    );
    assert_val_eq!(
        session.run(r#"struct Point(float, float) Point(1.0, 2.0)"#),
        tuple!(float(1.0), float(2.0))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn struct_projections() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"struct Email(string) Email("hi").0"#),
        string("hi")
    );

    assert_val_eq!(
        session.run(r#"struct Person(string, int) Person("John", 30).0"#),
        string("John")
    );

    assert_val_eq!(
        session.run(
            r#"struct Person { name: string, age: int } Person { name: "John", age: 30 }.name"#
        ),
        string("John")
    );

    assert_val_eq!(
        session.run(r#"struct Age(int) struct Person(string, Age) Person("John", Age(30)).0"#),
        string("John")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn struct_destructuring() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Pair(int, int)
            let Pair(x, y) = Pair(1, 2);
            (x, y)
        "# }),
        tuple!(int(1), int(2))
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Vec3(int, int, int)
            let Vec3(x, ..) = Vec3(1, 2, 3);
            x
        "# }),
        int(1)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Point { x: int, y: int, z: int }
            let Point { x: mut horizontal, mut y, .. } = Point { x: 1, y: 2, z: 3 };
            horizontal = horizontal + y;
            y = y + 10;
            horizontal + y
        "# }),
        int(15)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Point { x: int, y: int }
            let ((feet, inches), Point { x, y }) = ((3, 10), Point { x: 3, y: -10 });
            (feet, inches, x, y)
        "# }),
        tuple!(int(3), int(10), int(3), int(-10))
    );

    assert_eq!(
        *session
            .fail_compilation(indoc! { r#"
                struct Point { x: int, y: int, z: int }
                let Point { x, y } = Point { x: 1, y: 2, z: 3 };
                x
            "# })
            .as_missing_struct_field()
            .unwrap()
            .1,
        "z"
    );
    assert_eq!(
        *session
            .fail_compilation(indoc! { r#"
                struct Point { x: int, y: int, z: int }
                let Point { x, w, .. } = Point { x: 1, y: 2, z: 3 };
                x
            "# })
            .as_invalid_struct_field()
            .unwrap()
            .1,
        "w"
    );
    session
        .fail_compilation(indoc! { r#"
            struct Vec3(int, int, int)
            let Vec3(x, y) = Vec3(1, 2, 3);
            x
        "# })
        .expect_wrong_number_of_arguments(3, 2);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn projections_through_repr_in_match() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct S(bool)
            let s = S(true);
            match s {
                (true,) => 1,
                (false,) => 2
            }
        "# }),
        int(1)
    );
    assert_val_eq!(
        session.run(indoc! { r#"
            struct S { x: bool }
            let s = S { x: true };
            match s {
                { x: true } => 1,
                { x: false } => 2
            }
        "# }),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn same_module_references() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Age(int)
            struct Name(string)
            struct Person { name: Name, age: Age }

            fn get_name(person: Person) { person.name }
            fn get_age(person: Person) { person.age }
            fn get_data(person: Person) { (get_name(person).0, get_age(person).0) }

            get_data(Person { name: Name("John"), age: Age(30) })
        "# }),
        tuple!(string("John"), int(30))
    );

    session
        .fail_compilation("struct A { a: A }")
        .expect_infinite_type_product_cycle("A");
    session
        .fail_compilation("enum A { X(A) }")
        .expect_infinite_type_sum_cycle_without_terminating_variant("A");
    session
        .fail_compilation("enum A { X(B) } struct B { a: A }")
        .expect_infinite_type_sum_cycle_without_terminating_variant("B");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn imported_type_def_diagnostics_use_module_qualified_names() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "A",
            indoc! { r#"
                pub struct S(int)
                pub struct Person { name: string }
            "# },
        )
        .unwrap();
    session
        .try_compile_module("B", "pub struct S(int)")
        .unwrap();

    match session
        .try_compile_module(
            "C_mismatch",
            indoc! { r#"
                fn take_a(value: A::S) {}
                take_a(B::S(1))
            "# },
        )
        .unwrap_err()
        .into_inner()
    {
        CompilationErrorImpl::NamedTypeMismatch {
            current_decl,
            expected_decl,
            ..
        } => {
            assert_eq!(current_decl.0, "B::S");
            assert_eq!(expected_decl.0, "A::S");
        }
        error => panic!("expected named type mismatch, got {error:?}"),
    }

    match session
        .try_compile_module("C_invalid_field", r#"A::Person { name: "Alice", age: 30 }"#)
        .unwrap_err()
        .into_inner()
    {
        CompilationErrorImpl::InvalidStructField { type_def, .. } => {
            assert_eq!(type_def.0, "A::Person");
        }
        error => panic!("expected invalid struct field, got {error:?}"),
    }

    match session
        .try_compile_module("C_missing_field", "A::Person {}")
        .unwrap_err()
        .into_inner()
    {
        CompilationErrorImpl::MissingStructField { type_def, .. } => {
            assert_eq!(type_def.0, "A::Person");
        }
        error => panic!("expected missing struct field, got {error:?}"),
    }

    match session
        .try_compile_module("C_wrong_product", r#"A::Person("Alice")"#)
        .unwrap_err()
        .into_inner()
    {
        CompilationErrorImpl::IsNotCorrectProductType { type_def, .. } => {
            assert_eq!(type_def.0, "A::Person");
        }
        error => panic!("expected product type error, got {error:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_annotations() {
    let mut session = TestSession::new();
    let mod_src = indoc! { r#"
        struct Age(int)
        struct Person1 { age: Age }
        struct Person2 { age: Age }

        fn age(d) { d.age.0 }
        fn age1(d: Person1) { d.age.0 }
    "# };
    assert_val_eq!(
        session.run(&format!(r"{mod_src} age(Person1 {{ age: Age(30) }})")),
        int(30)
    );
    assert_val_eq!(
        session.run(&format!(r"{mod_src} age1(Person1 {{ age: Age(30) }})")),
        int(30)
    );
    assert_val_eq!(
        session.run(&format!(r"{mod_src} age(Person2 {{ age: Age(30) }})")),
        int(30)
    );
    assert_val_eq!(
        session.run(&format!(r"{mod_src} age({{ age: Age(30) }})")),
        int(30)
    );
    let error = session
        .fail_compilation(&format!(r"{mod_src} age1(Person2 {{ age: Age(30) }})"))
        .into_inner()
        .into_named_type_mismatch()
        .unwrap();
    assert_eq!(
        (error.0.0.as_str(), error.2.0.as_str()),
        ("Person2", "Person1")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn double_newtype() {
    let mut session = TestSession::new();
    let mod_src = indoc! { r#"
        struct Person(string)
        struct Creature(Person)
    "# };
    assert_val_eq!(
        session.run(&format!(r#"{mod_src} Creature(Person("Alice")).0.0"#)),
        string("Alice")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_default_attribute_selects_default_variant() {
    let mut session = TestSession::new();
    let type_def = session
        .compile_and_get_module(indoc! { r#"
            enum SimpleColor {
                Red,
                #[default]
                Green,
                Blue,
            }
        "# })
        .get_type_def(ustr("SimpleColor"))
        .unwrap();
    assert_eq!(type_def.default_variant, Some(ustr("Green")));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_default_attribute_rejects_multiple_default_variants() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            enum SimpleColor {
                #[default]
                Red,
                #[default]
                Green,
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidEnumDefaultAttribute {
            type_name, kind, ..
        } => {
            assert_eq!(type_name, ustr("SimpleColor"));
            assert_eq!(
                kind,
                InvalidEnumDefaultAttributeKind::MultipleDefaultVariants {
                    first_variant: ustr("Red"),
                    second_variant: ustr("Green"),
                }
            );
        }
        other => panic!("expected invalid enum default attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_default_attribute_rejects_arguments() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            enum SimpleColor {
                #[default(note = "nope")]
                Red,
                Green,
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidAttribute {
            attribute_name,
            target,
            kind,
            ..
        } => {
            assert_eq!(attribute_name, ustr("default"));
            assert_eq!(
                target,
                AttributeTarget::EnumVariant {
                    type_name: ustr("SimpleColor"),
                    variant_name: ustr("Red"),
                }
            );
            assert_eq!(kind, InvalidAttributeKind::HasArguments);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_default_attribute_rejects_duplicate_on_variant() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            enum SimpleColor {
                #[default]
                #[default]
                Red,
                Green,
            }
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidAttribute {
            attribute_name,
            target,
            kind,
            ..
        } => {
            assert_eq!(attribute_name, ustr("default"));
            assert_eq!(
                target,
                AttributeTarget::EnumVariant {
                    type_name: ustr("SimpleColor"),
                    variant_name: ustr("Red"),
                }
            );
            assert_eq!(kind, InvalidAttributeKind::Duplicate);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constructor_diagnostics_distinguish_expected_and_supplied_shapes() {
    let mut session = TestSession::new();
    for (src, expected, supplied) in [
        (
            "Option::Some { x: 1 }",
            "positional arguments in parentheses",
            "named fields in braces",
        ),
        (
            "enum E { Move { x: int } } E::Move(1)",
            "named fields in braces",
            "positional arguments in parentheses",
        ),
        (
            "struct Point { x: int } Point",
            "named fields in braces",
            "no arguments",
        ),
        (
            "Ordering::Less { x: 1 }",
            "no arguments",
            "named fields in braces",
        ),
        (
            "struct Point { x: int } let Point(x) = Point { x: 1 }; x",
            "named fields in braces",
            "positional arguments in parentheses",
        ),
        (
            "struct Box(int) let Box { x } = Box(1); x",
            "positional arguments in parentheses",
            "named fields in braces",
        ),
    ] {
        let error = session.fail_compilation(src);
        let reports = error.diagnostics(session.source_table());
        let message = &reports[0].message;
        assert!(
            message.ends_with(&format!("expects {expected}, found {supplied}")),
            "{src}: {message}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn struct_alias_construction_and_destructuring_keep_nominal_identity() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Marker;
            type Token = Marker;
            struct Pair<A, B>(A, B)
            type Flipped<X, Y> = Pair<Y, X>;
            type Flagged<T> = Flipped<bool, T>;
            struct Point<T> { x: T, y: T }
            type Pixel = Point<int>;
            let marker: Marker = Token;
            let pair: Pair<int, bool> = Flagged(4, true);
            let Flagged(x, flag) = pair;
            let point: Point<int> = Pixel { x, y: 3 };
            let Pixel { x, y } = point;
            if flag { x + y } else { 0 }
        "# }),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_alias_constructors_and_patterns_keep_type_arguments() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            enum Event<T> { Empty, Write(T), Move { x: T } }
            type Input<T> = Event<T>;
            type Action = Input<int>;
            fn read(event) {
                match event {
                    Action::Empty => 0,
                    Input::Write(n) => n,
                    Event::Move { x } => x,
                }
            }
            let other: Event<bool> = Input::Write(true);
            read(Action::Empty) + read(Input::Write(2)) + read(Action::Move { x: 3 })
        "# }),
        int(5)
    );
    session
        .fail_compilation("enum E { A, B } type F = E; fn f(x) { match x { F::A => 1 } }")
        .expect_missing_match_variants("F", &["B"]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nominal_aliases_enforce_specializations_and_constraints() {
    let mut session = TestSession::new();
    for src in [
        "struct S<T>(T) type I = S<int>; I(true)",
        "struct S<T>(T) type I = S<int>; let I(x) = S(true); x",
        "struct Pair<A, B>(A, B) type Same<T> = Pair<T, T>; Same(true, \"x\")",
        "enum E<T> { A(T), B } type F = E<int>; F::A(true)",
        "enum E<T> { A(T), B } type F = E<int>; let v: E<bool> = F::B; v",
        "enum E<T> { A(T), B } type F = E<int>; fn f(x: E<bool>) { match x { F::B => 1, _ => 2 } }",
        "enum E { A } type F = E; F::Missing",
        "struct Cb<! E>(() -> int ! E) type Reader = Cb<! read>; Reader(|| idiv(1, 1))",
    ] {
        session.fail_compilation(src);
    }
    let src = join_src(&[
        witnessed_type_def_src(),
        "type Test = Witnessed<bool, int>; Test(true)",
    ]);
    session.fail_compilation(&src);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn constructor_diagnostics_use_the_written_alias() {
    let mut session = TestSession::new();
    for (source, expected) in [
        (
            "struct S { x: int } type T = S; type U = S; T",
            "`T` expects named fields in braces, found no arguments",
        ),
        (
            "struct S { x: int } type T = S; type U = S; U {}",
            "Field `x` from `U` is missing here",
        ),
        (
            "struct S { x: int } type T = S; T { x: 1, y: 2 }",
            "Field `y` does not exist in `T`",
        ),
        (
            "enum E { A(int) } type F = E; F::A",
            "Variant `A` of `F` expects positional arguments in parentheses, found no arguments",
        ),
        (
            "type Arr = [int]; Arr(1)",
            "Representation of `Arr` is private",
        ),
    ] {
        let error = session.fail_compilation(source);
        assert_eq!(
            error.diagnostics(session.source_table())[0].message,
            expected,
            "{source}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unknown_variant_diagnostics_use_the_qualifier_and_highlight_the_tag() {
    let mut session = TestSession::new();
    let error = session.fail_compilation("enum Empty {} Empty::Missing");
    assert_eq!(
        error.diagnostics(session.source_table())[0].message,
        "Variant name `Missing` does not exist for variant type `Empty`"
    );
    for (source, qualifier) in [
        ("enum E { A, B } type F = E; E::Missing", "E"),
        ("enum E { A, B } type F = E; F::Missing(1)", "F"),
        ("type F = A | B; F::Missing { x: 1 }", "F"),
        (
            "enum E { A, B } type F = E; match E::A { F::Missing => 0, _ => 1 }",
            "F",
        ),
    ] {
        let error = session.fail_compilation(source);
        let reports = error.diagnostics(session.source_table());
        assert_eq!(
            reports[0].message,
            format!(
                "Variant name `Missing` does not exist for variant type `{qualifier}`, \
                 valid names are `A, B`"
            )
        );
        let span = reports[0].labels()[0].location;
        assert_eq!(&source[span.start_usize()..span.end_usize()], "Missing");
    }
}
