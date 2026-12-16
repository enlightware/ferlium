// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ferlium::{
    SourceId, ast,
    compiler::error::{AttributeTarget, CompilationErrorImpl, InvalidAttributeKind, UnsafeFeature},
    module::id::Id,
    parse_module_and_expr,
};
use indoc::indoc;
use test_log::test;
use ustr::ustr;

use crate::harness::TestSession;

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

fn parse_module_ast(src: &str) -> ast::PModule {
    parse_module_and_expr(src, SourceId::from_index(1), true)
        .unwrap_or_else(|errors| panic!("module should parse cleanly, got {errors:?}"))
        .0
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn type_def_attributes_are_preserved_in_hir_metadata() {
    let mut session = TestSession::new();
    let mut attrs = |code, name| {
        session
            .compile_and_get_module(code)
            .get_type_def(ustr(name))
            .unwrap()
            .attributes
            .clone()
    };

    let attributes = attrs(
        indoc! { r#"
            enum SimpleColor { Red, Green, Blue }
        "# },
        "SimpleColor",
    );
    assert!(attributes.is_empty());

    let attributes = attrs(
        indoc! { r#"
            #[flag]
            enum SimpleColor { Red, Green, Blue }
        "# },
        "SimpleColor",
    );
    assert_eq!(attributes.len(), 1);
    assert_eq!(attributes[0].path.0, ustr("flag"));

    let attributes = attrs(
        indoc! { r#"
            #[flag]
            #[path(name = "value")]
            #[multi(name1 = "value1", name2 = "value2")]
            enum SimpleColor { Red, Green, Blue }
        "# },
        "SimpleColor",
    );
    assert_multi_attributes(&attributes);

    let attributes = attrs(
        indoc! { r#"
            #[flag]
            #[path(name = "value")]
            #[multi(name1 = "value1", name2 = "value2")]
            struct Person {
                name: string,
                age: int,
                is_active: bool
            }
        "# },
        "Person",
    );
    assert_multi_attributes(&attributes);

    let attributes = attrs(
        indoc! { r#"
            #[private_repr]
            pub struct Secret {
                value: int,
            }
        "# },
        "Secret",
    );
    assert_eq!(attributes.len(), 1);
    assert_eq!(attributes[0].path.0, ustr("private_repr"));
}

fn assert_multi_attributes(attributes: &[ast::Attribute]) {
    assert_eq!(attributes.len(), 3);
    assert_eq!(attributes[0].path.0, ustr("flag"));
    assert_eq!(attributes[1].path.0, ustr("path"));
    assert_eq!(attributes[1].items.len(), 1);
    assert_eq!(
        attributes[1].items[0].as_name_value().unwrap().0.0,
        ustr("name")
    );
    assert_eq!(
        attributes[1].items[0].as_name_value().unwrap().1.0,
        ustr("value")
    );
    assert_eq!(attributes[2].path.0, ustr("multi"));
    assert_eq!(attributes[2].items.len(), 2);
    let item1 = attributes[2].items[0].as_name_value().unwrap();
    assert_eq!(item1.0.0, ustr("name1"));
    assert_eq!(item1.1.0, ustr("value1"));
    let item2 = attributes[2].items[1].as_name_value().unwrap();
    assert_eq!(item2.0.0, ustr("name2"));
    assert_eq!(item2.1.0, ustr("value2"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enum_variant_attributes_are_parsed() {
    let module = parse_module_ast(indoc! { r#"
        enum TrafficLight {
            #[default]
            Red,
            #[doc(name = "ignored")]
            Yellow,
            Green,
        }
    "# });

    let type_def = &module.type_defs[0];
    assert_eq!(type_def.variant_attributes.len(), 3);
    assert_eq!(type_def.variant_attributes[0].len(), 1);
    assert_eq!(type_def.variant_attributes[0][0].path.0, ustr("default"));
    assert!(type_def.variant_attributes[0][0].items.is_empty());
    assert_eq!(type_def.variant_attributes[1].len(), 1);
    assert_eq!(type_def.variant_attributes[1][0].path.0, ustr("doc"));
    assert_eq!(type_def.variant_attributes[2].len(), 0);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn function_attributes_are_parsed() {
    let module = parse_module_ast(indoc! { r#"
        #[flag]
        #[path(name = "value")]
        fn with_attributes() {}
    "# });

    let attributes = &module.functions[ast::FunctionAstIndex::new(0)].attributes;
    assert_eq!(attributes.len(), 2);
    assert_eq!(attributes[0].path.0, ustr("flag"));
    assert_eq!(attributes[1].path.0, ustr("path"));
    assert_eq!(attributes[1].items.len(), 1);
    assert_eq!(
        attributes[1].items[0].as_name_value().unwrap().0.0,
        ustr("name")
    );
    assert_eq!(
        attributes[1].items[0].as_name_value().unwrap().1.0,
        ustr("value")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn function_attributes_are_preserved_in_hir_metadata() {
    let mut session = TestSession::new();
    let attributes = session
        .compile_and_get_module(indoc! { r#"
            #[flag]
            fn with_attributes() {}
        "# })
        .get_function(ustr("with_attributes"))
        .unwrap()
        .definition
        .attributes
        .clone();

    assert_eq!(attributes.len(), 1);
    assert_eq!(attributes[0].path.0, ustr("flag"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inline_attribute_rejects_unsupported_arguments() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            #[inline(always)]
            fn f() {}
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidAttribute {
            attribute_name,
            target,
            kind,
            ..
        } => {
            assert_eq!(attribute_name, ustr("inline"));
            assert_eq!(target, AttributeTarget::Function { name: ustr("f") });
            assert_eq!(kind, InvalidAttributeKind::UnsupportedArguments);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn inline_attribute_requires_an_argument() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            #[inline]
            fn f() {}
        "# })
        .into_inner()
    {
        CompilationErrorImpl::InvalidAttribute {
            attribute_name,
            target,
            kind,
            ..
        } => {
            assert_eq!(attribute_name, ustr("inline"));
            assert_eq!(target, AttributeTarget::Function { name: ustr("f") });
            assert_eq!(kind, InvalidAttributeKind::MissingArguments);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn private_repr_attribute_rejects_arguments() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            #[private_repr(reason = "hidden")]
            pub struct Secret {
                value: int,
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
            assert_eq!(attribute_name, ustr("private_repr"));
            assert_eq!(
                target,
                AttributeTarget::TypeDef {
                    name: ustr("Secret")
                }
            );
            assert_eq!(kind, InvalidAttributeKind::HasArguments);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn private_repr_attribute_rejects_duplicates() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            #[private_repr]
            #[private_repr]
            pub struct Secret {
                value: int,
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
            assert_eq!(attribute_name, ustr("private_repr"));
            assert_eq!(
                target,
                AttributeTarget::TypeDef {
                    name: ustr("Secret")
                }
            );
            assert_eq!(kind, InvalidAttributeKind::Duplicate);
        }
        other => panic!("expected invalid attribute error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn no_fuel_check_attribute_is_rejected_in_user_code() {
    let mut session = TestSession::new();
    match session
        .fail_compilation(indoc! { r#"
            #[no_fuel_check]
            fn f() {}
        "# })
        .into_inner()
    {
        CompilationErrorImpl::UnsafeFeatureUseNotAllowed { feature, .. } => {
            assert_eq!(
                feature,
                UnsafeFeature::FunctionAttribute(ustr("no_fuel_check"))
            );
        }
        other => panic!("expected unsafe feature error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trusted_source_can_use_unsafe_features() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    session.compile(indoc! { r#"
        #[no_derive_value]
        struct Storage(int)

        #[no_derive_value]
        enum Chain { End, Link(Chain) }

        #[no_fuel_check]
        fn initialize(target: &mut int) {
            builtin::init_place(target, 1);
        }
    "# });
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn sealed_attribute_takes_no_arguments_and_appears_once() {
    for (source, expected) in [
        (
            "#[sealed(strict)]\npub trait T<Self> { fn t(x: Self) -> int; }",
            InvalidAttributeKind::HasArguments,
        ),
        (
            "#[sealed]\n#[sealed]\npub trait T<Self> { fn t(x: Self) -> int; }",
            InvalidAttributeKind::Duplicate,
        ),
    ] {
        let mut session = TestSession::new();
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::InvalidAttribute {
                attribute_name,
                target,
                kind,
                ..
            } => {
                assert_eq!(attribute_name, ustr("sealed"));
                assert_eq!(target, AttributeTarget::Trait { name: ustr("T") });
                assert_eq!(kind, expected);
            }
            other => panic!("expected invalid attribute error, got {other:?}"),
        }
    }
}
