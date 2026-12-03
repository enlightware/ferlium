// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;
use ustr::ustr;

use crate::effects::test_mod as test_mod_for_effects;

use crate::harness::{
    TestSession, assert_some_value_eq, bool, expected_array, expected_tuple, float, int, none,
    some, string, unit, variant_0, variant_t1,
};
use ferlium::{
    SourceTable,
    compiler::error::{CompilationErrorImpl, SourceFailureKind},
    format::FormatWith,
    hir::value::{LiteralValue, Value},
    hir::{ENodeArena, ENodeId, NodeKind},
    module::{
        ConcreteTraitImplKey, Module, ShowModuleWithOptions, SubscriptMemberKind,
        TraitDictionaryEntry, YieldProvenance,
    },
    std::{core_traits_names::VALUE_TRAIT_NAME, std_module},
    types::effects::{EffType, PrimitiveEffect, effect, effects, no_effects},
};

use ferlium::std::array::array_type;
use ferlium::std::data_value::{data_value_type, data_value_type_def};
use ferlium::std::logic::bool_type;
use ferlium::std::math::{Int, float_type, int_type};
use ferlium::std::string::string_type;
use ferlium::types::r#trait::Trait;
use ferlium::types::r#type::{Type, tuple_type};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_literal_equality_preserves_normalization_and_mutation() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            fn compare(value: string) {
                (value == "cafe\u{301}", "caf\u{e9}" == value,
                 value != "caf\u{e9}", value == "", value == "other")
            }
            let mut value = "caf\u{e9}";
            let before = compare(value);
            string_push_str(value, "!");
            (before, compare(value), compare(""))
            "#,
        ),
        expected_tuple(vec![
            expected_tuple(vec![
                bool(true),
                bool(true),
                bool(false),
                bool(false),
                bool(false)
            ]),
            expected_tuple(vec![
                bool(false),
                bool(false),
                bool(true),
                bool(false),
                bool(false)
            ]),
            expected_tuple(vec![
                bool(false),
                bool(false),
                bool(true),
                bool(true),
                bool(false)
            ]),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn typed_native_entries_through_interpreters_and_dictionaries() {
    let mut session = TestSession::new();
    for name in [
        "string_trim",
        "string_concat",
        "string_push_str",
        "round",
        "not",
    ] {
        let module = session.session().std_module();
        let function = module
            .get_function_by_id(module.get_local_function_id(ustr(name)).unwrap())
            .unwrap();
        let entry = function.code.native_entry().expect("migrated std entry");
        entry.signature().validate(&function.definition).unwrap();
    }
    assert_val_eq!(
        session.run(
            r#"
            fn apply(f, value) { f(value) }
            fn duplicate<T>(value: T) where nothing { (value, value) }
            let mut original = " ab ";
            let trimmed = apply(string_trim, original);
            string_push_str(original, trimmed);
            let (left, right) = duplicate(trimmed);
            let mut parts = ("a", "b");
            string_push_str(parts.0, parts.1);
            (string_concat(left, right), original, not(false), round(1.6), 1.25 + 2.5,
             string_concat(trimmed, trimmed), parts)
        "#
        ),
        crate::harness::expected_tuple(vec![
            string("abab"),
            string(" ab ab"),
            bool(true),
            int(2),
            float(3.75),
            string("abab"),
            crate::harness::expected_tuple(vec![string("ab"), string("b")]),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn print_std_formats_empty_associated_effect_bindings() {
    let session = TestSession::new();
    let rendered = session
        .session()
        .std_module()
        .format_with(&ShowModuleWithOptions::public(session.session().modules()))
        .to_string();

    assert!(
        rendered.contains(
            "impl Seq for <Self = string |-> Item = string, Iter = string_iterator ! IterEffect = ()>"
        ),
        "expected empty associated effect binding in printed std, got:\n{rendered}"
    );
    assert!(
        !rendered.contains("IterEffect = >"),
        "printed std must not render an empty associated effect binding without a value:\n{rendered}"
    );

    let rendered_all = session
        .session()
        .std_module()
        .format_with(&ShowModuleWithOptions::new(
            session.session().modules(),
            false,
            true,
        ))
        .to_string();
    assert!(
        rendered_all.contains("fn Value<std::string_iterator>::eq#impl:"),
        "expected generated string iterator impl function name to use the public alias, got:\n{rendered_all}"
    );
    assert!(
        rendered_all.contains("fn Value<std::string_split_iterator>::eq#impl:"),
        "expected generated string split iterator impl function name to use the public alias, got:\n{rendered_all}"
    );
    assert!(
        !rendered_all.contains("fn Value<ferlium::types::type::BareNativeTypeImpl<ferlium::std::string::StringIterator>>::"),
        "generated string iterator impl function names should not leak Rust native type names:\n{rendered_all}"
    );
    assert!(
        !rendered_all.contains("fn Value<ferlium::types::type::BareNativeTypeImpl<ferlium::std::string::StringSplitIterator>>::"),
        "generated string split iterator impl function names should not leak Rust native type names:\n{rendered_all}"
    );
}

fn assert_compiled_fn_signature(
    session: &mut TestSession,
    src: &str,
    fn_name: &str,
    expected_arg_tys: &[Type],
    expected_ret: Type,
    expected_effects: EffType,
) {
    let function = session.compile_and_get_fn_def(src, fn_name);
    let scheme = &function.ty_scheme;
    assert!(
        scheme.ty_quantifiers.is_empty(),
        "expected no type quantifiers, got {}",
        scheme.display(&session.std_module_env()),
    );
    assert!(
        scheme.eff_quantifiers.is_empty(),
        "expected no effect quantifiers, got {}",
        scheme.display(&session.std_module_env()),
    );
    assert!(
        scheme.constraints.is_empty(),
        "expected no retained constraints, got {}",
        scheme.display(&session.std_module_env()),
    );
    let fn_ty = scheme.ty();
    assert_eq!(
        fn_ty.args_ty().collect::<Vec<_>>(),
        expected_arg_tys,
        "argument type mismatch for function {fn_name}",
    );
    assert_eq!(
        fn_ty.ret, expected_ret,
        "return type mismatch for function {fn_name}",
    );
    assert_eq!(
        fn_ty.effects, expected_effects,
        "effect mismatch for function {fn_name}",
    );
}

fn assert_std_value_layout<T>(module: &Module, ty: Type) {
    let value_trait_id = module
        .get_trait_id_str(VALUE_TRAIT_NAME)
        .expect("std Value trait should be registered");
    assert_value_layout(
        module,
        value_trait_id,
        module.trait_def(value_trait_id),
        ty,
        std::mem::size_of::<T>() as isize,
        std::mem::align_of::<T>() as isize,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn public_data_value_has_a_public_owner_generated_value_impl() {
    let session = TestSession::new();
    let module = session.session().std_module();
    let value_trait_id = module
        .get_trait_id_str(VALUE_TRAIT_NAME)
        .expect("std Value trait should be registered");
    let key = ConcreteTraitImplKey::new(value_trait_id, vec![data_value_type()]);
    let impl_id = *module
        .get_concrete_impl_by_key(&key)
        .expect("DataValue should have an owner-generated Value implementation");

    let type_name = module.type_def_name(data_value_type_def());
    assert!(
        module.get_impl_data(impl_id).unwrap().public,
        "the implementation of a public named type should be reusable by consumers; \
         DataValue visibility is {:?}",
        module.symbol_visibility(type_name)
    );
}

fn assert_value_layout(
    module: &Module,
    value_trait_id: ferlium::module::TraitId,
    value_trait_def: &Trait,
    ty: Type,
    size: isize,
    align: isize,
) {
    let size_index = value_trait_def
        .associated_const_index(ustr("SIZE"))
        .unwrap();
    let align_index = value_trait_def
        .associated_const_index(ustr("ALIGN"))
        .unwrap();
    let key = ConcreteTraitImplKey::new(value_trait_id, vec![ty]);
    let impl_id = *module
        .get_concrete_impl_by_key(&key)
        .expect("expected std Value impl");
    let imp = module.get_impl_data(impl_id).unwrap();

    assert_eq!(
        imp.associated_const_value(size_index),
        Some(LiteralValue::new_native(size))
    );
    assert_eq!(
        imp.associated_const_value(align_index),
        Some(LiteralValue::new_native(align))
    );

    assert_eq!(
        imp.dictionary_value
            .entry(value_trait_def.dictionary_associated_const_index(size_index)),
        TraitDictionaryEntry::Function(imp.associated_const_getter(size_index).unwrap())
    );
    assert_eq!(
        imp.dictionary_value
            .entry(value_trait_def.dictionary_associated_const_index(align_index)),
        TraitDictionaryEntry::Function(imp.associated_const_getter(align_index).unwrap())
    );
}

#[derive(Clone, Copy)]
struct ExpectedLayout {
    size: usize,
    align: usize,
}

impl ExpectedLayout {
    fn native<T>() -> Self {
        Self {
            size: std::mem::size_of::<T>(),
            align: std::mem::align_of::<T>(),
        }
    }

    fn product(fields: impl IntoIterator<Item = Self>) -> Self {
        let mut size = 0;
        let mut align = 1;
        for field in fields {
            size = align_to(size, field.align);
            size += field.size;
            align = align.max(field.align);
        }
        Self {
            size: align_to(size, align),
            align,
        }
    }
}

fn align_to(offset: usize, align: usize) -> usize {
    let rem = offset % align;
    if rem == 0 {
        offset
    } else {
        offset + (align - rem)
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn std_value_impls_store_layout_associated_consts() {
    let mut source_table = SourceTable::default();
    let module = std_module(&mut source_table);

    assert_std_value_layout::<()>(&module, Type::unit());
    assert_std_value_layout::<bool>(&module, bool_type());
    assert_std_value_layout::<Int>(&module, int_type());
    assert_std_value_layout::<ferlium::std::math::Float>(&module, float_type());
    assert_std_value_layout::<ferlium::std::string::String>(&module, string_type());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_value_impls_materialize_layout_associated_consts() {
    let mut session = TestSession::new();
    let output = session.compile("[1] == [1]");
    let module = session.session().expect_fresh_module(output.module_id);

    let array_layout = ExpectedLayout::product([
        ExpectedLayout::native::<Int>(),
        ExpectedLayout::native::<usize>(),
        ExpectedLayout::native::<Int>(),
        ExpectedLayout::native::<Int>(),
    ]);
    let value_trait_id = session.std_trait(VALUE_TRAIT_NAME);
    assert_value_layout(
        module,
        value_trait_id,
        session.session().std_module().trait_def(value_trait_id),
        array_type(int_type()),
        array_layout.size as isize,
        array_layout.align as isize,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_clone_and_drop_cannot_be_called_explicitly() {
    let mut session = TestSession::new();

    for (source, expected_method) in [("drop(1)", "drop"), ("let f = clone; f", "clone")] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::CompilerOnlyTraitMethodUse {
                trait_ref,
                method_name,
                ..
            } => {
                assert_eq!(trait_ref, "Value");
                assert_eq!(method_name, ustr(expected_method));
            }
            other => panic!("expected CompilerOnlyTraitMethodUse error, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn immutable_native_inputs_borrow_places_without_cloning() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let left = testing::clone_tracked_payload(value);
            let right = testing::clone_tracked_payload(value);
            left + right + testing::clone_tracked_clone_count()
            "#
        ),
        int(14)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn ferlium_function_inputs_follow_interpreter_calling_convention() {
    let mut session = TestSession::new();
    // The clone counter deliberately violates the `Value` ownership law. Keep this calling-
    // convention test on the borrowing backends, where the exact clone count is meaningful.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            fn payload_wrapper(value) {
                testing::clone_tracked_payload(value)
            }

            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            payload_wrapper(value) * 10 + testing::clone_tracked_clone_count()
            "#
        ),
        int(70)
    );
    assert_val_eq!(
        session.run(
            r#"
            fn append_wrapper<A>(array: &mut [A], value: A)
            where nothing {
                array_append(array, value);
            }

            let value = testing::make_clone_tracked();
            let mut array = [];
            testing::reset_clone_tracked_clones();
            append_wrapper(array, value);
            testing::clone_tracked_clone_count()
            "#
        ),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_let_initialization_uses_value_clone() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This dispatch probe deliberately violates clone's value-preservation contract.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            struct Probe(int)

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: Probe) -> string {
                    to_string(value.0)
                }

                fn hash(value: Probe, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: Probe) -> Probe {
                    Probe(source.0 + 10)
                }

                fn drop(target: &mut Probe) {}
            }

            let original = Probe(32);
            let mut cloned = original;
            (original.0, cloned.0)
            "#
        ),
        tuple!(int(32), int(42))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_let_initialization_uses_value_clone_of_a_tag() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    // This dispatch probe deliberately violates clone's value-preservation contract.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            enum Light { Red, Green }

            impl Value for Light {
                fn eq(left: Light, right: Light) -> bool {
                    to_string(left) == to_string(right)
                }

                fn to_string(value: Light) -> string {
                    match value {
                        Light::Red => "red",
                        Light::Green => "green",
                    }
                }

                fn hash(value: Light, state: &mut hasher) {}

                fn clone(source: Light) -> Light {
                    match source {
                        Light::Red => Light::Green,
                        Light::Green => Light::Red,
                    }
                }

                fn drop(target: &mut Light) {}
            }

            let original = Light::Red;
            let mut cloned = original;
            (to_string(original), to_string(cloned))
            "#
        ),
        tuple!(string("red"), string("green"))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_tag_with_a_custom_value_clone_is_copied_through_it() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(
            r#"
            enum Light { Red, Green }

            impl Value for Light {
                fn eq(left: Light, right: Light) -> bool {
                    to_string(left) == to_string(right)
                }

                fn to_string(value: Light) -> string {
                    match value {
                        Light::Red => "red",
                        Light::Green => "green",
                    }
                }

                fn hash(value: Light, state: &mut hasher) {}

                fn clone(source: Light) -> Light {
                    match source {
                        Light::Red => Light::Red,
                        Light::Green => Light::Green,
                    }
                }

                fn drop(target: &mut Light) {}
            }

            let original = black_box(Light::Green);
            let mut cloned = original;
            (to_string(original), to_string(cloned))
            "#
        ),
        tuple!(string("green"), string("green"))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mutable_let_clone_does_not_clone_more_than_needed() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            let original = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let mut cloned = original;
            testing::clone_tracked_payload(cloned) == 7
                and testing::clone_tracked_clone_count() < 3
            "#
        ),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_uses_value_clone() {
    let mut session = TestSession::new();
    // Exact clone counts test dispatch in unoptimized modes; ownership rewrites may remove clones.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            let mut array = [value];
            testing::reset_clone_tracked_clones();
            let item = array[0];
            testing::clone_tracked_payload(item) * 10 + testing::clone_tracked_clone_count()
            "#
        ),
        int(71)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_shared_ref_call_does_not_clone() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            let array = [value];
            testing::reset_clone_tracked_clones();
            testing::clone_tracked_payload(array[0]) * 10
                + testing::clone_tracked_clone_count()
            "#
        ),
        int(70)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_representation_fields_are_private() {
    let mut session = TestSession::new();
    for source in [
        "let array = [1, 2]; array.len",
        "let mut array = [1, 2]; array.len = 3",
        "let array = [1, 2]; array.capacity",
        "let array = [1, 2]; array.start",
        "let array = [1, 2]; array.data",
    ] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::PrivateReprAccess { .. } => {}
            other => panic!("expected private array representation field access, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_function_is_std_internal() {
    let mut session = TestSession::new();
    for source in [
        "std::array_index([1], 0)",
        "let f = std::array_index; f([1], 0)",
    ] {
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::InvalidVariantConstructor { .. } => {}
            other => panic!("expected hidden std function to be rejected, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_return_preserves_place_tail() {
    fn find_return_value(arena: &ENodeArena, node: ENodeId) -> Option<ENodeId> {
        match &arena[node].kind {
            NodeKind::Return(value) => Some(*value),
            NodeKind::Block(block) => block
                .body
                .iter()
                .find_map(|node| find_return_value(arena, *node)),
            _ => None,
        }
    }

    fn tail_node(arena: &ENodeArena, node: ENodeId) -> ENodeId {
        match &arena[node].kind {
            NodeKind::Block(block) => block
                .body
                .last()
                .copied()
                .map_or(node, |tail| tail_node(arena, tail)),
            _ => node,
        }
    }

    fn is_place_reference(arena: &ENodeArena, node: ENodeId) -> bool {
        match &arena[node].kind {
            NodeKind::LoadLocal(_) | NodeKind::Project(_) => true,
            NodeKind::FunctionApply(app) => app.ty.returns_place(),
            NodeKind::StaticApply(app) => app.ty.returns_place(),
            NodeKind::WithPlace(node) => is_place_reference(arena, node.body),
            NodeKind::Block(block) => block
                .body
                .last()
                .is_some_and(|tail| is_place_reference(arena, *tail)),
            _ => false,
        }
    }

    let mut source_table = SourceTable::default();
    let module = std_module(&mut source_table);
    let subscript = module
        .get_subscript(ustr("array_index"))
        .expect("std array_index subscript should exist");
    let array_index_id = subscript
        .ref_member
        .as_ref()
        .expect("array_index should have a ref member")
        .function;
    let array_index = module
        .get_function_by_id(array_index_id)
        .expect("std array_index subscript member should be valid");
    assert!(array_index.definition.returns_place());
    let entry = array_index.get_code_entry().unwrap();
    let return_value = find_return_value(&module.hir_arena, entry).unwrap();
    assert!(is_place_reference(&module.hir_arena, return_value));
    let tail = tail_node(&module.hir_arena, return_value);
    assert!(
        !matches!(module.hir_arena[tail].kind, NodeKind::CloneValue(_)),
        "array_index place return should not materialize its place tail with CloneValue"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_is_registered_as_source_addressor_subscript() {
    let mut source_table = SourceTable::default();
    let module = std_module(&mut source_table);
    let subscript = module
        .get_subscript(ustr("array_index"))
        .expect("array_index source subscript should be registered");

    let ref_member = subscript.ref_member.as_ref().unwrap();
    let mut_member = subscript.mut_member.as_ref().unwrap();
    assert_eq!(ref_member.function, mut_member.function);
    let array_index_id = ref_member.function;
    let array_index = module
        .get_function_by_id(array_index_id)
        .expect("std array_index subscript member function id should be valid");
    let function_name = module
        .get_function_name_by_id(array_index_id)
        .expect("array_index subscript member function should be named");
    assert!(
        function_name
            .as_str()
            .starts_with("array_index::ref_mut#subscript:"),
        "expected generated array_index subscript member name, got {function_name}"
    );
    let signature = subscript.expect_resolved_signature();
    for kind in [SubscriptMemberKind::Ref, SubscriptMemberKind::Mut] {
        assert_eq!(
            signature.member_args(kind),
            array_index.definition.ty_scheme.ty.args
        );
    }
    assert_eq!(signature.ret, array_index.definition.ty_scheme.ty.ret);
    assert_eq!(signature.arg_names, array_index.definition.arg_names);
    assert_eq!(
        signature.generic_params,
        array_index.definition.generic_params
    );
    assert_eq!(ref_member.function, array_index_id);
    assert_eq!(mut_member.function, array_index_id);
    assert_eq!(ref_member.provenance, YieldProvenance::AddressorPlace);
    assert_eq!(mut_member.provenance, YieldProvenance::AddressorPlace);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn buffer_slot_is_registered_as_native_addressor_subscript() {
    let mut source_table = SourceTable::default();
    let module = std_module(&mut source_table);
    assert!(
        module.get_function(ustr("buffer_slot")).is_none(),
        "buffer_slot should be a private subscript, not a named function"
    );

    let subscript = module
        .get_subscript(ustr("buffer_slot"))
        .expect("buffer_slot native subscript should be registered");
    let ref_member = subscript.ref_member.as_ref().unwrap();
    let mut_member = subscript.mut_member.as_ref().unwrap();
    assert_eq!(ref_member.function, mut_member.function);
    assert_eq!(ref_member.provenance, YieldProvenance::AddressorPlace);
    assert_eq!(mut_member.provenance, YieldProvenance::AddressorPlace);

    let buffer_slot = module
        .get_function_by_id(ref_member.function)
        .expect("buffer_slot subscript member function id should be valid");
    let function_name = module
        .get_function_name_by_id(ref_member.function)
        .expect("buffer_slot subscript member function should be named");
    assert!(
        function_name
            .as_str()
            .starts_with("buffer_slot::ref_mut#subscript:"),
        "expected generated buffer_slot subscript member name, got {function_name}"
    );
    let signature = subscript.expect_resolved_signature();
    for kind in [SubscriptMemberKind::Ref, SubscriptMemberKind::Mut] {
        assert_eq!(
            signature.member_args(kind),
            buffer_slot.definition.ty_scheme.ty.args
        );
    }
    assert_eq!(signature.ret, buffer_slot.definition.ty_scheme.ty.ret);
    assert_eq!(signature.arg_names, buffer_slot.definition.arg_names);
    assert_eq!(
        signature.generic_params,
        buffer_slot.definition.generic_params
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_array_index_shared_ref_call_does_not_clone() {
    let mut session = TestSession::new();
    // Exact lifecycle counts are instrumentation, not observable Value semantics.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            testing::clone_tracked_payload([value][0]) * 10
                + testing::clone_tracked_clone_count()
            "#
        ),
        int(71)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_array_index_let_uses_value_clone() {
    let mut session = TestSession::new();
    // Exact lifecycle counts are instrumentation, not observable Value semantics.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let item = [value][0];
            testing::clone_tracked_payload(item) * 10
                + testing::clone_tracked_clone_count()
            "#
        ),
        int(72)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_tuple_projection_shared_ref_call_does_not_clone() {
    let mut session = TestSession::new();
    // Optimization may borrow instead of cloning, so only the interpreters count clones.
    session.without_optimized_mode();
    // Read the original after the temporary so its construction requires an independent clone.
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let observed = testing::clone_tracked_payload((value,).0) * 10
                + testing::clone_tracked_clone_count();
            observed + testing::clone_tracked_payload(value) * 100
            "#
        ),
        int(771)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_tuple_projection_let_uses_value_clone() {
    let mut session = TestSession::new();
    // Optimization may borrow instead of cloning, so only the interpreters count clones.
    session.without_optimized_mode();
    // Read the original after the temporary so its construction requires an independent clone.
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let item = (value,).0;
            let observed = testing::clone_tracked_payload(item) * 10
                + testing::clone_tracked_clone_count();
            observed + testing::clone_tracked_payload(value) * 100
            "#
        ),
        int(772)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_record_projection_shared_ref_call_does_not_clone() {
    let mut session = TestSession::new();
    // Optimization may borrow instead of cloning, so only the interpreters count clones.
    session.without_optimized_mode();
    // Read the original after the temporary so its construction requires an independent clone.
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let observed = testing::clone_tracked_payload({item: value}.item) * 10
                + testing::clone_tracked_clone_count();
            observed + testing::clone_tracked_payload(value) * 100
            "#
        ),
        int(771)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_record_projection_let_uses_value_clone() {
    let mut session = TestSession::new();
    // Optimization may borrow instead of cloning, so only the interpreters count clones.
    session.without_optimized_mode();
    // Read the original after the temporary so its construction requires an independent clone.
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            testing::reset_clone_tracked_clones();
            let item = {item: value}.item;
            let observed = testing::clone_tracked_payload(item) * 10
                + testing::clone_tracked_clone_count();
            observed + testing::clone_tracked_payload(value) * 100
            "#
        ),
        int(772)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn temporary_tuple_projection_moves_a_last_use_owned_value() {
    use crate::harness::RunMode;

    let mut session = TestSession::new();
    // This counter deliberately observes ownership optimizations, so compare only optimized
    // execution modes. The borrowing projection needs no clone after the final value moves.
    session.run_modes(
        RunMode::ALL
            .into_iter()
            .filter(|mode| !matches!(mode, RunMode::Hir | RunMode::Mir)),
    );
    assert_val_eq!(
        session.run(
            r#"
        let value = testing::make_clone_tracked();
        testing::reset_clone_tracked_clones();
        testing::clone_tracked_payload((value,).0) * 10
            + testing::clone_tracked_clone_count()
    "#
        ),
        int(70)
    );
}

/// A temporary argument, dropped right after the call, moves into an owned-ABI variant of the
/// callee, even when a loop rather than a return follows the call.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_temporary_argument_moves_into_a_callee_before_a_loop() {
    use crate::harness::RunMode;

    let mut session = TestSession::new();
    // This counter deliberately observes ownership optimizations, so compare only optimized
    // execution modes.
    session.run_modes(
        RunMode::ALL
            .into_iter()
            .filter(|mode| !matches!(mode, RunMode::Hir | RunMode::Mir)),
    );
    assert_val_eq!(
        session.run(
            r#"
        #[inline(never)]
        fn wrap(value) { (value, 0) }
        testing::reset_clone_tracked_clones();
        let pair = wrap(testing::make_clone_tracked());
        let mut total = 0;
        for i in 0..2 {
            total += testing::clone_tracked_payload(pair.0)
        };
        total * 10 + testing::clone_tracked_clone_count()
    "#
        ),
        int(140)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_append_and_concat_use_value_clone() {
    let mut session = TestSession::new();
    // The test-only clone counter makes `clone(x); drop(x)` observably different from moving `x`,
    // violating the `Value` ownership law. This test checks the borrowing implementations rather
    // than optimizations that are entitled to rely on that law.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            let mut array = [];
            testing::reset_clone_tracked_clones();
            array_append(array, value);
            testing::clone_tracked_clone_count()
            "#
        ),
        int(1)
    );
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            let array = [value];
            testing::reset_clone_tracked_clones();
            let combined = concat(array, array);
            len(combined) * 10 + testing::clone_tracked_clone_count()
            "#
        ),
        int(22)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_value_clone_uses_element_value_clone() {
    let mut session = TestSession::new();
    // Exact clone counts test dispatch in unoptimized modes; ownership rewrites may remove clones.
    session.without_optimized_mode();
    assert_val_eq!(
        session.run(
            r#"
            let value = testing::make_clone_tracked();
            let array = [value];
            testing::reset_clone_tracked_clones();
            let mut cloned = array;
            len(cloned) * 10 + testing::clone_tracked_clone_count()
            "#
        ),
        int(11)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_drop_drops_elements() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(
            r#"
            struct Probe(int)

            impl Value for Probe {
                fn eq(left: Probe, right: Probe) -> bool {
                    left.0 == right.0
                }

                fn to_string(value: Probe) -> string {
                    to_string(value.0)
                }

                fn hash(value: Probe, state: &mut hasher) {
                    hash(value.0, state)
                }

                fn clone(source: Probe) -> Probe {
                    Probe(source.0)
                }

                fn drop(target: &mut Probe) {
                    testing::record_tracked_drop(target.0);
                }
            }

            testing::reset_tracked_drops();
            {
                let values = [Probe(1), Probe(2)];
                ();
            };
            testing::tracked_drop_log()
            "#
        ),
        int(21)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trivial_copy_cannot_be_implemented_from_ferlium_source() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(
        r#"
        struct Local(int)
        impl TrivialCopy for Local {}
        "#,
    );
    match err.into_inner() {
        CompilationErrorImpl::TraitImplNativeOnly { .. } => {}
        other => panic!("expected TraitImplNativeOnly, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn range_iterators() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let r = 0..2; let mut it = iter(r); (next(it), next(it))"),
        tuple!(variant_t1("Some", int(0)), variant_t1("Some", int(1)))
    );
    assert_val_eq!(session.run("len(3..3)"), int(0));
    assert_val_eq!(session.run("len(3..4)"), int(1));
    assert_val_eq!(session.run("len(3..2)"), int(1));
    assert_val_eq!(session.run("is_empty(3..3)"), bool(true));
    assert_val_eq!(session.run("is_empty(3..4)"), bool(false));
    assert_val_eq!(session.run("is_empty(3..2)"), bool(false));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_append() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let mut a = []; array_append(a, 1); a"),
        int_a![1]
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_append(a, 1); a"),
        int_a![1, 1]
    );
    assert_val_eq!(
        session.run("let mut a = [2]; array_append(a, 1); a"),
        int_a![2, 1]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_index_read_in_generic_function_snapshots_before_assignment() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc::indoc! { r#"
            fn swap(a, i, j) {
                let temp = a[i];
                a[i] = a[j];
                a[j] = temp
            }
            let mut a = [2, 1];
            swap(a, 0, 1);
            a
        "# }),
        int_a![1, 2]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_prepend() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let mut a = []; array_prepend(a, 1); a"),
        int_a![1]
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_prepend(a, 1); a"),
        int_a![1, 1]
    );
    assert_val_eq!(
        session.run("let mut a = [2]; array_prepend(a, 1); a"),
        int_a![1, 2]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_peek() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let a: [int] = []; (array_peek_front(a), array_peek_back(a))"),
        tuple!(none(), none())
    );
    assert_val_eq!(
        session.run("let a = [1]; (array_peek_front(a), array_peek_back(a), a)"),
        tuple!(some(int(1)), some(int(1)), int_a![1])
    );
    assert_val_eq!(
        session.run("let a = [1, 2, 3]; (array_peek_front(a), array_peek_back(a), a)"),
        tuple!(some(int(1)), some(int(3)), int_a![1, 2, 3])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_pop_back() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let mut a: [int] = []; array_pop_back(a)"),
        none()
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_pop_back(a); a"),
        int_a![]
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_pop_back(a)"),
        some(int(1))
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2]; array_pop_back(a); a"),
        int_a![1]
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2]; array_pop_back(a)"),
        some(int(2))
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2, 3]; array_pop_back(a); a"),
        int_a![1, 2]
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2, 3]; array_pop_back(a)"),
        some(int(3))
    );
}

/// Deque operations against `VecDeque`, in sequences that make arrays reallocate from each end:
/// random mixes, a queue of steady length drifting towards the back, growth at both ends in turn,
/// and refilling an emptied array. String elements check that moves keep ownership intact.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_deque_operations_match_a_model() {
    #[derive(Clone, Copy)]
    enum Op {
        Append,
        Prepend,
        PopFront,
        PopBack,
    }
    let mut ops = Vec::new();
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    for _ in 0..160 {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ops.push(match (state >> 33) % 6 {
            0 | 1 => Op::Append,
            2 | 3 => Op::Prepend,
            4 => Op::PopFront,
            _ => Op::PopBack,
        });
    }
    for _ in 0..40 {
        ops.extend([Op::Append, Op::PopFront]);
    }
    for _ in 0..30 {
        ops.extend([Op::Prepend, Op::Append]);
    }
    ops.extend([Op::PopBack; 80]);
    ops.extend([Op::Append, Op::Append, Op::Prepend]);

    let mut model = std::collections::VecDeque::new();
    let mut popped = Vec::new();
    let mut src = String::from("let mut a: [string] = [];\nlet mut popped: [string] = [];\n");
    for (k, op) in ops.into_iter().enumerate() {
        let element = format!("s{k}");
        let statement = match op {
            Op::Append => {
                model.push_back(element.clone());
                format!("array_append(a, \"{element}\");")
            }
            Op::Prepend => {
                model.push_front(element.clone());
                format!("array_prepend(a, \"{element}\");")
            }
            Op::PopFront => {
                popped.extend(model.pop_front());
                "match array_pop_front(a) { Some(v) => array_append(popped, v), None => () };"
                    .to_string()
            }
            Op::PopBack => {
                popped.extend(model.pop_back());
                "match array_pop_back(a) { Some(v) => array_append(popped, v), None => () };"
                    .to_string()
            }
        };
        src.push_str(&statement);
        src.push('\n');
    }
    src.push_str(
        "let mut b = a;\n\
         array_prepend(b, \"front\");\n\
         array_append(b, \"back\");\n\
         let mut joined = \"\";\n\
         for s in a { string_push_str(joined, s); };\n\
         (a, popped, (a[0], a[-1]), b, array_slice(a, 1, -1), a == b, joined)",
    );

    let model: Vec<_> = model.into_iter().collect();
    let strings =
        |values: &[String]| expected_array(string_type(), values.iter().map(|value| string(value)));
    let mut cloned = vec!["front".to_string()];
    cloned.extend(model.iter().cloned());
    cloned.push("back".to_string());
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(&src),
        expected_tuple([
            strings(&model),
            strings(&popped),
            expected_tuple([string(&model[0]), string(&model[model.len() - 1])]),
            strings(&cloned),
            strings(&model[1..model.len() - 1]),
            bool(false),
            string(&model.concat()),
        ])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_reallocation_moves_managed_ranges_between_offsets() {
    let mut session = TestSession::new();
    let source = r#"
        #[inline(never)] fn push<A>(values: &mut [A], value: A) where nothing {
            array_append(values, value);
        }
        let mut values = [["a"], ["b"], ["c"], ["d"]];
        array_pop_front(values); array_pop_front(values); array_pop_front(values);
        push(values, ["e"]); push(values, ["f"]);
        array_prepend(values, ["g"]); array_prepend(values, ["h"]);
        let mut result = "";
        for row in values {
            for value in row { string_push_str(result, value); };
        };
        result
    "#;
    // Back growth reallocates from start 3 to 1, then 1 to 1; front growth shifts 0 to 4.
    // Nested managed elements exercise byte offsets and preserve ownership through all transfers.
    assert_val_eq!(session.run(source), string("hgdef"));
}

/// Reallocation sizes the full end from the length: pure growth at one end doubles like a vector,
/// and a queue of steady length or growth at both ends in turn keeps capacity within three times
/// the length.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_reallocation_keeps_capacity_bounded() {
    let mut session = TestSession::new();
    // The array record's fields in their normalized order: capacity, data, len, start.
    let mut layout = |src: &str| {
        let value = session.run(src);
        let fields = value.as_tuple().expect("an array is a record");
        let int = |index: usize| *fields[index].as_primitive_ty::<isize>().unwrap();
        (int(0), int(2), int(3))
    };
    assert_eq!(
        layout("let mut a = []; for i in 0..100 { array_append(a, i) }; a"),
        (128, 100, 0)
    );
    assert_eq!(
        layout("let mut a = []; for i in 0..100 { array_prepend(a, i) }; a"),
        (128, 100, 28)
    );
    let (capacity, len, _) = layout(
        "let mut a = [0, 1, 2, 3]; for i in 0..1000 { array_append(a, i); array_pop_front(a); }; a",
    );
    assert!(len == 4 && capacity <= 3 * len, "queue capacity {capacity}");
    let (capacity, len, _) =
        layout("let mut a = []; for i in 0..100 { array_prepend(a, i); array_append(a, i) }; a");
    assert!(
        len == 200 && capacity <= 3 * len,
        "two-ended capacity {capacity}"
    );
    // Draining preserves the position; refilling at either end reuses the existing capacity.
    for (pop, start) in [("array_pop_back", 0), ("array_pop_front", 4)] {
        let drained = format!("let mut a = [0, 1, 2, 3]; for i in 0..4 {{ {pop}(a); }};");
        assert_eq!(layout(&format!("{drained} a")), (4, 0, start));
        for push in ["array_append", "array_prepend"] {
            for pop in ["array_pop_back", "array_pop_front"] {
                let (capacity, len, _) = layout(&format!(
                    "{drained} for i in 0..100 {{ {push}(a, i); {pop}(a); }}; a"
                ));
                assert_eq!((capacity, len), (4, 0), "{push} followed by {pop}");
            }
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_pop_front() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let mut a: [int] = []; array_pop_front(a)"),
        none()
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_pop_front(a); a"),
        int_a![]
    );
    assert_val_eq!(
        session.run("let mut a = [1]; array_pop_front(a)"),
        some(int(1))
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2]; array_pop_front(a); a"),
        int_a![2]
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2]; array_pop_front(a)"),
        some(int(1))
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2, 3]; array_pop_front(a); a"),
        int_a![2, 3]
    );
    assert_val_eq!(
        session.run("let mut a = [1, 2, 3]; array_pop_front(a)"),
        some(int(1))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn len_on_arrays() {
    let mut session = TestSession::new();
    session
        .fail_compilation("let a = []; len(a)")
        .expect_unbound_ty_var();
    assert_val_eq!(session.run("let a = [1]; len(a)"), int(1));
    assert_val_eq!(session.run("let a = [1, 2]; len(a)"), int(2));
    assert_val_eq!(session.run("let a = [[1], [1, 1]]; len(a)"), int(2));
    assert_val_eq!(session.run("let a = [1, 1, 1]; len(a)"), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_slice() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("array_slice([1, 2, 3], 0, 0)"), int_a![]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], 1, 1)"), int_a![]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], 0, 2)"), int_a![1, 2]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], 1, 10)"), int_a![2, 3]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], -2, 3)"), int_a![2, 3]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], 0, -1)"), int_a![1, 2]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], -2, -1)"), int_a![2]);
    assert_val_eq!(session.run("array_slice([1, 2, 3], 3, 5)"), int_a![]);
    assert_val_eq!(session.run("slice([1, 2, 3], 0, 2)"), int_a![1, 2]);
    assert_val_eq!(session.run("slice([1, 2, 3], -2, 3)"), int_a![2, 3]);
    assert_val_eq!(session.run("slice([1, 2, 3], 0, -1)"), int_a![1, 2]);
    assert_val_eq!(session.run("slice([1, 2, 3], -2, -1)"), int_a![2]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn any_on_arrays() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("any(([]: [int]), |x| x == 1)"), bool(false));
    assert_val_eq!(session.run("any([1], |x| x == 1)"), bool(true));
    assert_val_eq!(session.run("any([1, 2, 3], |x| x == 1)"), bool(true));
    assert_val_eq!(session.run("any([1, 2, 3], |x| x >= 2)"), bool(true));
    assert_val_eq!(session.run("any([1, 2, 3], |x| x >= 4)"), bool(false));
    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() { let a = [(1: int)]; any(a, |v| { v >= 1 }) }",
        "f",
        no_effects(),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let a = [(1: int)]; any(a, |v| { effects::read(); v >= 1 }) }",
        "f",
        effect(Read),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn all_on_arrays() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("all(([]: [int]), |x| x == 1)"), bool(true));
    assert_val_eq!(session.run("all([1], |x| x == 1)"), bool(true));
    assert_val_eq!(session.run("all([1, 2, 3], |x| x == 1)"), bool(false));
    assert_val_eq!(session.run("all([1, 2, 3], |x| x >= 1)"), bool(true));
    assert_val_eq!(session.run("all([1, 2, 3], |x| x >= 2)"), bool(false));
    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() { let a = [(1: int)]; all(a, |v| { v >= 1 }) }",
        "f",
        no_effects(),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let a = [(1: int)]; all(a, |v| { effects::read(); v >= 1 }) }",
        "f",
        effect(Read),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_iterators() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("let a = [1, 2, 3]; let mut it = iter(a); (next(it), next(it))"),
        tuple!(variant_t1("Some", int(1)), variant_t1("Some", int(2)))
    );
    assert_val_eq!(
        session.run("let a = [1.0, 2.0, 3.0]; let mut it = iter(a); (next(it), next(it))"),
        tuple!(
            variant_t1("Some", float(1.0)),
            variant_t1("Some", float(2.0))
        )
    );
    assert_val_eq!(
        session.run(
            r#"let a = ["hello", "world"]; let mut it = iter(a); (next(it), next(it), next(it))"#
        ),
        tuple!(
            variant_t1("Some", string("hello")),
            variant_t1("Some", string("world")),
            variant_0("None")
        )
    );
    assert_val_eq!(session.run("len(([]: [int]))"), int(0));
    assert_val_eq!(session.run("len([1, 2])"), int(2));
    assert_val_eq!(session.run("len([true, false, true])"), int(3));
    assert_val_eq!(session.run("is_empty(([]: [int]))"), bool(true));
    assert_val_eq!(session.run("is_empty([1, 2])"), bool(false));
    assert_val_eq!(session.run("is_empty([true, false, true])"), bool(false));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_iteration_payload_lifetimes() {
    let mut session = TestSession::new();
    for (source, expected) in [
        (
            "fn lengths(rows: [[int]]) -> int { let mut n = 0; for row in rows { n += len(row) }; n } lengths([[1, 2], [], [3]])",
            3,
        ),
        (
            "fn lengths(rows: [[int]]) -> int { let mut n = 0; for row in rows { n += len(row) }; n } lengths([])",
            0,
        ),
        (
            r#"fn lengths(rows: [string]) -> int { fold(rows, 0, |n, row| n + len(row)) } lengths(["ab", "", "c"])"#,
            3,
        ),
        (
            "fn lengths(rows: [[int]]) -> int { fold(rows, 0, |n, row| n + len(row)) } lengths([[1, 2], [], [3]])",
            3,
        ),
        (
            "fn lengths(rows: [[int]]) -> int { let mut n = 0; for row in rows { if len(row) == 0 { continue }; n += len(row); if n > 2 { break } }; n } lengths([[], [1, 2], [3], [4, 5]])",
            3,
        ),
        (
            "fn first(rows: [[int]]) -> int { for row in rows { if len(row) > 0 { return len(row) } }; 0 } first([[], [1, 2], [3]])",
            2,
        ),
        // An iterator retains its snapshot when the source changes during traversal.
        (
            "let mut rows = [[1], [2, 3]]; let mut n = 0; for row in rows { rows[1] = [4]; n += len(row) }; n + len(rows[1])",
            4,
        ),
        // A yielded value can escape its iterator and mutate independently.
        (
            "fn first(rows: [[int]]) -> [int] { for row in rows { return row }; [] } let mut rows = [[1, 2]]; let mut row = first(rows); row[0] = 7; rows[0][1] = 9; row[0] + row[1] + rows[0][0] + rows[0][1]",
            19,
        ),
        // Distinct managed cases exercise the general variant path, beyond Option.
        (
            r#"fn choose(flag: bool, a: string, b: [int]) { if flag { Text(a) } else { Rows(b) } } fn size(flag: bool, a: string, b: [int]) -> int { match choose(flag, a, b) { Text(s) => len(s), Rows(r) => len(r) } } size(true, "abc", [1]) + size(false, "abc", [1])"#,
            4,
        ),
    ] {
        assert_val_eq!(session.run(source), int(expected));
    }
    assert_eq!(
        session.fail_run("fn lengths(rows: [[int]], d: int) -> int { let mut n = 0; for row in rows { n += idiv(len(row), d) }; n } lengths([[1, 2]], 0)"),
        SourceFailureKind::DivisionByZero,
    );
    assert_eq!(
        session.fail_run(r#"fn consume(a: string, d: int) -> int { let value = Some((a, idiv(1, d))); match value { Some(pair) => len(pair.0) + pair.1, _ => 0 } } consume("abc", 0)"#),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn filtered_managed_payload_lifetimes() {
    let mut session = TestSession::new();
    for (source, expected) in [
        (
            "let mut n = 0; for row in iter([[1, 2], [], [3]]) |> filter(|row| len(row) > 0) { n += len(row) }; n",
            3,
        ),
        (
            "let mut n = 0; for row in iter(([]: [[int]])) |> filter(|row| len(row) > 0) { n += len(row) }; n",
            0,
        ),
        (
            "let mut n = 0; for row in iter(([[], []]: [[int]])) |> filter(|row| len(row) > 0) { n += len(row) }; n",
            0,
        ),
        (
            r#"iter(["ab", "", "c"]) |> filter(|row| len(row) > 0) |> map(|row| len(row)) |> sum()"#,
            3,
        ),
        (
            "let mut n = 0; for row in iter([[], [1], [2, 3], [4, 5, 6]]) |> filter(|row| len(row) > 0) { if len(row) == 1 { continue }; n += len(row); break }; n",
            2,
        ),
        // Accepted results keep independent ownership when they escape and the source changes.
        (
            "fn first(rows: [[int]]) -> [int] { for row in iter(rows) |> filter(|row| len(row) > 0) { return row }; [] } let mut rows = [[], [1, 2]]; let mut row = first(rows); row[0] = 7; rows[1][1] = 9; row[0] + row[1] + rows[1][0] + rows[1][1]",
            19,
        ),
        // Iteration must retain its original snapshot across source mutation.
        (
            "let mut rows = [[1], [2, 3]]; let mut n = 0; for row in iter(rows) |> filter(|row| len(row) > 0) { rows[1] = [4]; n += len(row) }; n + len(rows[1])",
            4,
        ),
    ] {
        assert_val_eq!(session.run(source), int(expected));
    }
    assert_eq!(
        session.fail_run("fn f(d: int) -> int { let mut n = 0; for row in iter([[1], [2, 3]]) |> filter(|row| len(row) > 0) { n += idiv(len(row), d) }; n } f(0)"),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn mapped_managed_payload_lifetimes() {
    let mut session = TestSession::new();
    for (source, expected) in [
        (
            "fn f(rows: [[int]]) -> int { iter(rows) |> map(|row| len(row)) |> sum() } f([[1, 2], [], [3]])",
            3,
        ),
        (
            "fn f(rows: [[int]]) -> int { iter(rows) |> filter(|row| len(row) > 0) |> map(|row| len(row)) |> sum() } f([[1, 2], [], [3]])",
            3,
        ),
        (
            "fn f(rows: [[int]]) -> int { let mut n = 0; for l in iter(rows) |> map(|row| len(row)) { n += l }; n } f([[1, 2], [], [3]])",
            3,
        ),
        (
            "fn f(rows: [[int]]) -> int { let lengths = rows |> map(|row| len(row)); len(lengths) + lengths[0] } f([[1, 2], [], [3]])",
            5,
        ),
        (
            "fn f(rows: [[int]]) -> int { iter(rows) |> filter(|row| len(row) > 0) |> map(|row| len(row)) |> sum() } f([])",
            0,
        ),
        // A mapped element can escape the pipeline and mutate independently of its source.
        (
            "fn first(rows: [[int]]) -> [int] { for row in iter(rows) |> filter(|row| len(row) > 0) |> map(|row| row) { return row }; [] } let mut rows = [[], [1, 2]]; let mut row = first(rows); row[0] = 7; rows[1][1] = 9; row[0] + row[1] + rows[1][0] + rows[1][1]",
            19,
        ),
        // The pipeline keeps its snapshot while the loop body replaces the source.
        (
            "let mut rows = [[1], [2, 3]]; let mut n = 0; for l in iter(rows) |> filter(|row| len(row) > 0) |> map(|row| len(row)) { rows[1] = [4]; n += l }; n + len(rows[1])",
            4,
        ),
        (
            "fn f(rows: [[int]], d: int) -> int { iter(rows) |> filter(|row| len(row) > 0) |> map(|row| idiv(len(row), d)) |> sum() } f([[1, 2], [], [3, 4]], 2)",
            2,
        ),
    ] {
        assert_val_eq!(session.run(source), int(expected));
    }
    // An accepted element is still owned by the pipeline when the mapping callback fails.
    assert_eq!(
        session.fail_run("fn f(rows: [[int]], d: int) -> int { iter(rows) |> filter(|row| len(row) > 0) |> map(|row| idiv(len(row), d)) |> sum() } f([[], [1, 2]], 0)"),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_traversal_entry_lifetimes() {
    let mut session = TestSession::new();
    let table = "fn table() -> map<int, [int]> { let mut t: map<int, [int]> = empty(); map_insert(t, 1, [1, 2]); map_insert(t, 2, []); map_insert(t, 3, [3]); t }";
    for (body, expected) in [
        (
            "fn f(t: map<int, [int]>) -> int { let mut n = 0; for (k, v) in t { n += k + len(v) }; n } f(table())",
            9,
        ),
        (
            "fn f(t: map<int, [int]>) -> int { fold(t, 0, |n, e| n + e.0 + len(e.1)) } f(table())",
            9,
        ),
        (
            "fn f(t: map<int, [int]>) -> int { let mut n = 0; for (k, v) in t { n += k + len(v) }; n } f(empty())",
            0,
        ),
        // A value can escape the traversal and mutate independently of the map.
        (
            "fn first(t: map<int, [int]>) -> [int] { for (k, v) in t { if len(v) > 1 { return v } }; [] } let mut t = table(); let mut v = first(t); v[0] = 7; let w = match map_get(t, 1) { Some(w) => w, None => [] }; v[0] + w[0]",
            8,
        ),
        // The traversal keeps its snapshot while the loop body changes the map.
        (
            "let mut t = table(); let mut n = 0; for (k, v) in t { map_insert(t, k + 10, [k]); n += 1 }; n + len(t)",
            9,
        ),
    ] {
        assert_val_eq!(session.run(&format!("{table} {body}")), int(expected));
    }
    assert_eq!(
        session.fail_run(&format!(
            "{table} fn f(t: map<int, [int]>, d: int) -> int {{ let mut n = 0; for (k, v) in t {{ n += idiv(len(v), d) }}; n }} f(table(), 0)"
        )),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn filter_predicate_failure_propagates() {
    let mut session = TestSession::new();
    // The failure occurs in the predicate, not in the consuming loop body.
    // Regression: the blanket thunk lost the predicate's effect variable, so optimized
    // execution treated the call as infallible and panicked instead of propagating the failure.
    assert_eq!(
        session.fail_run(
            r#"
            fn f(d: int) -> int {
                let mut n = 0;
                for row in iter([[1], [2, 3]]) |> filter(|row| idiv(len(row), d) > 0) {
                    n += len(row)
                };
                n
            }
            f(0)
            "#,
        ),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zip_keeps_independent_adaptor_effects() {
    let mut session = TestSession::new();
    // Regression: the generic zip body defaulted the effects of its calls to the two source
    // iterators to pure, as they are determined only by the impl constraints. Only the right
    // predicate fails, so its failure must propagate through that call.
    let code = r#"
        fn f(d: int) -> int {
            let left = iter([[1], [2, 3]]) |> filter(|row| len(row) > 0);
            let right = iter([[4], [5, 6]]) |> filter(|row| idiv(len(row), d) > 0);
            let mut n = 0;
            for (a, b) in zip(left, right) {
                n += len(a) + len(b)
            };
            n
        }
    "#;
    assert_eq!(
        session.fail_run(&format!("{code} f(0)")),
        SourceFailureKind::DivisionByZero,
    );
    assert_val_eq!(session.run(&format!("{code} f(1)")), int(6));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn filter_source_failure_propagates() {
    let mut session = TestSession::new();
    // The failure occurs in the filtered source, whose effect only the filter impl's
    // constraint determines.
    assert_eq!(
        session.fail_run(
            r#"
            fn f(d: int) -> int {
                let mut n = 0;
                for x in iter([[1], [2, 3]]) |> map(|row| idiv(len(row), d)) |> filter(|x| x > 0) {
                    n += x
                };
                n
            }
            f(0)
            "#,
        ),
        SourceFailureKind::DivisionByZero,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_casts() {
    let mut session = TestSession::new();
    // Identity casts
    assert_val_eq!(session.run("([1, 2, 3]: [int]) as [int]"), int_a![1, 2, 3]);
    assert_val_eq!(
        session.run("([1.0, 2.4, 3.0]: [float]) as [float]"),
        float_a![1.0, 2.4, 3.0]
    );
    // Inner type casts
    assert_val_eq!(
        session.run("([1, 2, 3]: [int]) as [float]"),
        float_a![1.0, 2.0, 3.0]
    );
    assert_val_eq!(
        session.run("([1.0, 2.4, 3.0]: [float]) as [int]"),
        int_a![1, 2, 3]
    );
    // In functions
    assert_val_eq!(
        session.run("fn f(v) { v as [float] } f([1.0, 2.4, 3.0])"),
        float_a![1.0, 2.4, 3.0]
    );
    assert_val_eq!(
        session.run("fn f(v) { v as [int] } f([1.0, 2.4, 3.0])"),
        int_a![1, 2, 3]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reducing_fns() {
    let mut session = TestSession::new();
    // The inferred predicate result keeps this generic until MIR instantiation, covering generic
    // boolean match lowering.
    assert_val_eq!(session.run("0..2 |> any(|x| x > 1)"), bool(false));
    assert_val_eq!(session.run("0..2 |> iter() |> any(|x| x > 1)"), bool(false));
    assert_val_eq!(session.run("0..2 |> any(|x| x >= 1)"), bool(true));
    assert_val_eq!(session.run("0..2 |> iter() |> any(|x| x >= 1)"), bool(true));
    assert_val_eq!(session.run("[0, 1] |> any(|x| x > 1)"), bool(false));
    assert_val_eq!(
        session.run("[0, 1] |> iter() |> any(|x| x > 1)"),
        bool(false)
    );
    assert_val_eq!(session.run("[0, 1] |> any(|x| x >= 1)"), bool(true));
    assert_val_eq!(
        session.run("[0, 1] |> iter() |> any(|x| x >= 1)"),
        bool(true)
    );
    assert_val_eq!(session.run("0..2 |> all(|x| x > 0)"), bool(false));
    assert_val_eq!(session.run("0..2 |> iter() |> all(|x| x > 0)"), bool(false));
    assert_val_eq!(session.run("0..2 |> all(|x| x >= 0)"), bool(true));
    assert_val_eq!(session.run("0..2 |> iter() |> all(|x| x >= 0)"), bool(true));
    assert_val_eq!(session.run("[0, 1] |> all(|x| x > 0)"), bool(false));
    assert_val_eq!(
        session.run("[0, 1] |> iter() |> all(|x| x > 0)"),
        bool(false)
    );
    assert_val_eq!(session.run("[0, 1] |> all(|x| x >= 0)"), bool(true));
    assert_val_eq!(
        session.run("[0, 1] |> iter() |> all(|x| x >= 0)"),
        bool(true)
    );
    assert_val_eq!(session.run("2..5 |> count()"), int(3));
    assert_val_eq!(session.run("2..5 |> iter() |> count()"), int(3));
    assert_val_eq!(session.run("[2, 5] |> count()"), int(2));
    assert_val_eq!(session.run("[2, 5] |> iter() |> count()"), int(2));
    assert_val_eq!(session.run("[2, 5] |> iter() |> iter() |> count()"), int(2));
    assert_val_eq!(session.run("2..5 |> sum()"), int(9));
    assert_val_eq!(session.run("2..5 |> iter() |> sum()"), int(9));
    assert_val_eq!(session.run("[2, 5] |> sum()"), int(7));
    assert_val_eq!(session.run("[2, 5] |> iter() |> sum()"), int(7));
    assert_val_eq!(session.run("[2.5, 5] |> sum()"), float(7.5));
    assert_val_eq!(session.run("[2.5, 5] |> iter() |> sum()"), float(7.5));
    assert_val_eq!(session.run("[0, 1, 3] |> find(|x| x > 1)"), some(int(3)));
    assert_val_eq!(
        session.run("[0, 1, 3] |> iter() |> find(|x| x > 1)"),
        some(int(3))
    );
    assert_val_eq!(session.run("[0, 1, 3] |> find(|x| x < 0)"), none());
    assert_val_eq!(
        session.run("[0, 1, 3] |> iter() |> find(|x| x < 0)"),
        none()
    );
    assert_val_eq!(
        session.run("[0, 1, 3] |> position(|x| x > 1)"),
        some(int(2))
    );
    assert_val_eq!(
        session.run("[0, 1, 3] |> iter() |> position(|x| x > 1)"),
        some(int(2))
    );
    assert_val_eq!(session.run("[0, 1, 3] |> position(|x| x < 0)"), none());
    assert_val_eq!(
        session.run("[0, 1, 3] |> iter() |> position(|x| x < 0)"),
        none()
    );
    assert_val_eq!(session.run("[3, 1, 2] |> minimum()"), int(1));
    assert_val_eq!(session.run("[3, 1, 2] |> iter() |> minimum()"), int(1));
    assert_val_eq!(session.run("[3.0, 1.0, 2.0] |> minimum()"), float(1.0));
    assert_val_eq!(
        session.run("[3.0, 1.0, 2.0] |> iter() |> minimum()"),
        float(1.0)
    );
    assert_val_eq!(session.run("[3, 1, 2] |> maximum()"), int(3));
    assert_val_eq!(session.run("[3, 1, 2] |> iter() |> maximum()"), int(3));
    assert_val_eq!(session.run("[3.0, 1.0, 2.0] |> maximum()"), float(3.0));
    assert_val_eq!(
        session.run("[3.0, 1.0, 2.0] |> iter() |> maximum()"),
        float(3.0)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn eager_iterator_adaptors_improve_outputs_from_known_input() {
    use PrimitiveEffect::Fallible;

    let int_array = array_type(int_type());
    let mut session = TestSession::new();
    assert_compiled_fn_signature(
        &mut session,
        "pub fn f(x: [int]) { map(x, |v| v + 1) }",
        "f",
        &[int_array],
        int_array,
        effect(Fallible),
    );

    let int_array = array_type(int_type());
    assert_compiled_fn_signature(
        &mut session,
        "pub fn f(x: [int]) { filter(x, |v| v > 0) }",
        "f",
        &[int_array],
        int_array,
        effect(Fallible),
    );

    let int_array = array_type(int_type());
    assert_compiled_fn_signature(
        &mut session,
        "pub fn f(x: [int]) { filter_map(x, |v| Some(v)) }",
        "f",
        &[int_array],
        int_array,
        effect(Fallible),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn map() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("[0, 1, 2] |> map(|x| x + 1)"), int_a![1, 2, 3]);
    assert_val_eq!(
        session.run("let xs = [0, 1, 2] |> map(|x| x + 1); xs"),
        int_a![1, 2, 3]
    );
    assert_val_eq!(
        session.run(
            "let mut it = [0, 1, 2] |> iter() |> map(|x| x + 1); (next(it), next(it), next(it), next(it))"
        ),
        tuple!(some(int(1)), some(int(2)), some(int(3)), none())
    );
    session.fail_compilation(
        "let iterator = iter([0, 1, 2]); MapIterator { iterator, mapper: |x| x + 1 }",
    );
    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() -> [int] { [0, 1, 2] |> map(|x| x + 1) }",
        "f",
        effect(Fallible),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() -> [int] { [0, 1, 2] |> map(|x| { effects::read(); x + 1 }) }",
        "f",
        effects(&[Fallible, Read]),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let ignored = [0, 1, 2] |> iter() |> map(|x| { effects::read(); x + 1 }); () }",
        "f",
        no_effects(),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() -> Option<int> { let mut it = [0, 1, 2] |> iter() |> map(|x| { effects::read(); x + 1 }); next(it) }",
        "f",
        effect(Read),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() -> Option<int> { let mut it = split_iterator([1, 0, 2], 0) |> map(|part| len(part)); next(it) }",
        "f",
        effect(Fallible),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn filter() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("[0, 1, 2] |> filter(|x| x > 0)"), int_a![1, 2]);
    assert_val_eq!(
        session.run(
            "let mut it = [0, 1, 2] |> iter() |> filter(|x| x > 0); (next(it), next(it), next(it))"
        ),
        tuple!(some(int(1)), some(int(2)), none())
    );
    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() -> [int] { [0, 1, 2] |> filter(|x| { effects::read(); x > 0 }) }",
        "f",
        effects(&[Fallible, Read]),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let ignored = [0, 1, 2] |> iter() |> filter(|x| { effects::read(); x > 0 }); () }",
        "f",
        no_effects(),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() -> Option<int> { let mut it = [0, 1, 2] |> iter() |> filter(|x| { effects::read(); x > 0 }); next(it) }",
        "f",
        effects(&[Fallible, Read]),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn filter_map() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("[0, 1, 2] |> filter_map(|x| if x > 0 { Some(x * x) } else { None })"),
        int_a![1, 4]
    );
    assert_val_eq!(
        session.run(
            "let mut it = [0, 1, 2] |> iter() |> filter_map(|x| if x > 0 { Some(x * x) } else { None }); (next(it), next(it), next(it))"
        ),
        tuple!(some(int(1)), some(int(4)), none())
    );
    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() -> [int] { [0, 1, 2] |> filter_map(|x| { effects::read(); Some(x) }) }",
        "f",
        effects(&[Fallible, Read]),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let ignored = [0, 1, 2] |> iter() |> filter_map(|x| { effects::read(); Some(x) }); () }",
        "f",
        no_effects(),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() -> Option<int> { let mut it = [0, 1, 2] |> iter() |> filter_map(|x| { effects::read(); Some(x) }); next(it) }",
        "f",
        effects(&[Fallible, Read]),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn zip() {
    let mut session = TestSession::new();
    // zip of two arrays
    assert_val_eq!(
        session.run("([0, 1, 2] |> zip([10, 11, 12]) |> collect(): [_])"),
        array![
            tuple!(int(0), int(10)),
            tuple!(int(1), int(11)),
            tuple!(int(2), int(12))
        ]
    );
    // stops at shorter sequence
    assert_val_eq!(
        session.run("([0, 1] |> zip([10, 11, 12]) |> collect(): [_])"),
        array![tuple!(int(0), int(10)), tuple!(int(1), int(11))]
    );
    assert_val_eq!(
        session.run("([0, 1, 2] |> zip([10, 11]) |> collect(): [_])"),
        array![tuple!(int(0), int(10)), tuple!(int(1), int(11))]
    );
    // zip of two ranges via lazy iterator
    assert_val_eq!(
        session.run("let mut it = zip(0..3, 10..13); (next(it), next(it), next(it), next(it))"),
        tuple!(
            some(tuple!(int(0), int(10))),
            some(tuple!(int(1), int(11))),
            some(tuple!(int(2), int(12))),
            none()
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn enumerate() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("([10, 20, 30] |> enumerate() |> collect(): [_])"),
        array![
            tuple!(int(0), int(10)),
            tuple!(int(1), int(20)),
            tuple!(int(2), int(30))
        ]
    );
    // via iterator
    assert_val_eq!(
        session
            .run("let mut it = [10, 20] |> iter() |> enumerate(); (next(it), next(it), next(it))"),
        tuple!(
            some(tuple!(int(0), int(10))),
            some(tuple!(int(1), int(20))),
            none()
        )
    );
    // on a range
    assert_val_eq!(
        session.run("(5..8 |> enumerate() |> collect(): [_])"),
        array![
            tuple!(int(0), int(5)),
            tuple!(int(1), int(6)),
            tuple!(int(2), int(7))
        ]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn take() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("(0..10 |> take(3) |> collect(): [int])"),
        int_a![0, 1, 2]
    );
    // take more than available
    assert_val_eq!(
        session.run("([1, 2] |> take(5) |> collect(): [int])"),
        int_a![1, 2]
    );
    // take zero
    assert_val_eq!(
        session.run("([1, 2, 3] |> take(0) |> collect(): [int])"),
        int_a![]
    );
    // via iterator
    assert_val_eq!(
        session.run("let mut it = [0, 1, 2] |> iter() |> take(2); (next(it), next(it), next(it))"),
        tuple!(some(int(0)), some(int(1)), none())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn skip() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("(0..5 |> skip(2) |> collect(): [int])"),
        int_a![2, 3, 4]
    );
    // skip zero
    assert_val_eq!(
        session.run("([1, 2, 3] |> skip(0) |> collect(): [int])"),
        int_a![1, 2, 3]
    );
    // skip more than available
    assert_val_eq!(
        session.run("([1, 2] |> skip(5) |> collect(): [int])"),
        int_a![]
    );
    // via iterator
    assert_val_eq!(
        session
            .run("let mut it = [0, 1, 2, 3] |> iter() |> skip(2); (next(it), next(it), next(it))"),
        tuple!(some(int(2)), some(int(3)), none())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn chain() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("(chain([1, 2], [3, 4, 5]) |> collect(): [int])"),
        int_a![1, 2, 3, 4, 5]
    );
    // chain with empty first
    assert_val_eq!(
        session.run("(chain(([]: [int]), [1, 2]) |> collect(): [int])"),
        int_a![1, 2]
    );
    // chain with empty second
    assert_val_eq!(
        session.run("(chain([1, 2], ([]: [int])) |> collect(): [int])"),
        int_a![1, 2]
    );
    // chain of two ranges
    assert_val_eq!(
        session.run("(chain(0..3, 3..6) |> collect(): [int])"),
        int_a![0, 1, 2, 3, 4, 5]
    );
    // via iterator
    assert_val_eq!(
        session.run(
            "let mut it = chain([0, 1], [2, 3]); (next(it), next(it), next(it), next(it), next(it))"
        ),
        tuple!(
            some(int(0)),
            some(int(1)),
            some(int(2)),
            some(int(3)),
            none()
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn reverse() {
    let mut session = TestSession::new();
    use PrimitiveEffect::*;

    assert_val_eq!(
        session.run("let mut values = [1, 2, 3]; reverse(values); values"),
        int_a![3, 2, 1]
    );
    assert_val_eq!(
        session.run(r#"let mut values = ["a", "b", "c"]; reverse(values); values"#),
        array![string("c"), string("b"), string("a")]
    );
    assert_val_eq!(session.run("reversed([1, 2, 3])"), int_a![3, 2, 1]);
    assert_val_eq!(
        session.run("let values = [1, 2, 3]; (values, reversed(values))"),
        tuple!(int_a![1, 2, 3], int_a![3, 2, 1])
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let mut values = [3, 1, 2]; reverse(values) }",
        "f",
        effect(Fallible),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { reversed([3, 1, 2]) }",
        "f",
        effect(Fallible),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn sort() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run("let mut values = [3, 1, 2, 1]; sort(values); values"),
        int_a![1, 1, 2, 3]
    );
    assert_val_eq!(
        session.run(r#"let mut values = ["b", "a", "c"]; sort(values); values"#),
        array![string("a"), string("b"), string("c")]
    );
    assert_val_eq!(
        session
            .run(r#"let mut values = [(1, "b"), (0, "x"), (1, "a")]; sort_by(values, |left, right| cmp(left.0, right.0)); values"#),
        array![
            tuple!(int(0), string("x")),
            tuple!(int(1), string("b")),
            tuple!(int(1), string("a"))
        ]
    );
    assert_val_eq!(session.run("sorted([3, 1, 2, 1])"), int_a![1, 1, 2, 3]);
    assert_val_eq!(
        session.run("let values = [3, 1, 2, 1]; (values, sorted(values))"),
        tuple!(int_a![3, 1, 2, 1], int_a![1, 1, 2, 3])
    );
    assert_val_eq!(
        session.run(
            r#"sorted_by([(1, "b"), (0, "x"), (1, "a")], |left, right| cmp(left.0, right.0))"#
        ),
        array![
            tuple!(int(0), string("x")),
            tuple!(int(1), string("b")),
            tuple!(int(1), string("a"))
        ]
    );

    use PrimitiveEffect::*;
    test_mod_for_effects(
        &mut session,
        "fn f() { let mut values = [3, 1, 2]; sort(values) }",
        "f",
        effect(Fallible),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { let mut values = [3, 1, 2]; sort_by(values, |left, right| cmp(left, right)) }",
        "f",
        effect(Fallible),
    );
    test_mod_for_effects(
        &mut session,
        "fn f() { sorted([3, 1, 2]) }",
        "f",
        effect(Fallible),
    );
    session
        .fail_compilation(
            "fn f() { let mut values = [1, 2]; sort_by(values, |left, right| { effects::read(); cmp(left, right) }) }",
        )
        .expect_invalid_effect_inclusion(effect(Read), effect(Fallible));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn collect() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("([1, 2, 3] |> collect(): [_])"),
        int_a![1, 2, 3]
    );
    assert_val_eq!(
        session.run("([1, 2, 3] |> iter() |> collect(): [_])"),
        int_a![1, 2, 3]
    );
    assert_val_eq!(
        session.run("([1, 2, 3] |> iter() |> map(|x| x as float) |> collect(): [_])"),
        float_a![1.0, 2.0, 3.0]
    );
    assert_val_eq!(
        session.run("let ys: [_] = [1, 2, 3] |> iter() |> map(|x| x as float) |> collect(); ys"),
        float_a![1.0, 2.0, 3.0]
    );
    assert_val_eq!(session.run("(0..3 |> collect(): [int])"), int_a![0, 1, 2]);
    assert_val_eq!(
        session.run(
            "let values = ([1, 2, 3] |> iter() |> collect(): set<_>);
             (len(values), set_contains(values, 2), set_contains(values, 4))"
        ),
        tuple!(int(3), bool(true), bool(false))
    );
    assert_val_eq!(
        session.run(
            "let values = ([(1, \"one\"), (2, \"two\")] |> iter() |> collect(): map<_, _>);
             (len(values), map_get(values, 1), map_get(values, 3))"
        ),
        tuple!(int(2), some(string("one")), none())
    );
    session
        .fail_compilation("[1, 2, 3] |> iter() |> collect()")
        .expect_unbound_ty_var();
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn set_and_map_literals() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = set { 1, 2, 3, 2 };
             (len(values), set_contains(values, 2), set_contains(values, 4))"
        ),
        tuple!(int(3), bool(true), bool(false))
    );
    assert_val_eq!(
        session.run(
            "let values = map { 1 => \"one\", 2 => \"two\", 1 => \"uno\" };
             (len(values), map_get(values, 1), map_get(values, 2), map_get(values, 3))"
        ),
        tuple!(int(2), some(string("uno")), some(string("two")), none())
    );
    assert_val_eq!(
        session.run(
            "fn f(value) { value }
             let values = set { f(\"hi\"), f(\"ho\") };
             (len(values), set_contains(values, f(\"hi\")))"
        ),
        tuple!(int(2), bool(true))
    );
    assert_val_eq!(
        session.run(
            "fn key(value) { value + 1 }
             fn label(value) { value }
             let values = map { key(0) => label(\"hi\"), key(1) => label(\"lo\") };
             (len(values), map_get(values, key(0)), map_get(values, key(1)))"
        ),
        tuple!(int(2), some(string("hi")), some(string("lo")))
    );
    assert_val_eq!(
        session.run(
            "let values: set<int> = set {};
             let labels: map<int, string> = map {};
             (len(values), len(labels))"
        ),
        tuple!(int(0), int(0))
    );
    assert_val_eq!(
        session.run(
            "fn iter(value) { \"local iter\" }
             fn collect(value) { \"local collect\" }
             fn empty() { \"local empty\" }
             let values = set { 1, 2 };
             let empty_values: set<int> = set {};
             (len(values), len(empty_values))"
        ),
        tuple!(int(2), int(0))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn plain_join_is_inferred_as_generic_function() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("join([\"a\", \"b\", \"c\"], \",\")"),
        string("a,b,c")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn join_accepts_iterator_input() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("join([\"a\", \"b\", \"c\"] |> iter(), \",\")"),
        string("a,b,c")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn join_uses_empty_for_empty_sequences() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("(join([], \",\"): string)"), string(""));
    assert_val_eq!(session.run("(join([], [0]): [int])"), int_a![]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn join_works_on_arrays_of_arrays() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("join([[1], [2], [3]], [0])"),
        int_a![1, 0, 2, 0, 3]
    );
    assert_val_eq!(session.run("(join([], [0]): [int])"), int_a![]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_split() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"split(",a,,", ",")"#),
        array![string(""), string("a"), string(""), string("")]
    );
    assert_val_eq!(
        session.run(r#"join(split_iterator(",a,,", ","), ",")"#),
        string(",a,,")
    );
    assert_val_eq!(
        session.run(
            r#"let mut it = split_iterator(",a,,", ","); (next(it), next(it), next(it), next(it), next(it))"#
        ),
        tuple!(
            variant_t1("Some", string("")),
            variant_t1("Some", string("a")),
            variant_t1("Some", string("")),
            variant_t1("Some", string("")),
            variant_0("None")
        )
    );
    assert_val_eq!(
        session.run(r#"split("a🇫🇷b🇫🇷c", "🇫🇷")"#),
        array![string("a"), string("b"), string("c")]
    );
    assert_val_eq!(
        session.run(r#"split("a👩‍💻b👩‍💻c", "👩‍💻")"#),
        array![string("a"), string("b"), string("c")]
    );
    assert_val_eq!(session.run(r#"split("a🇫🇷b", "🇫")"#), array![string("a🇫🇷b")]);
    assert_val_eq!(
        session.run(r#"split("cafe\u{0301}-caf\u{00E9}", "e\u{0301}")"#),
        array![string("caf"), string("-caf"), string("")]
    );
    assert_eq!(
        session.fail_run(r#"split("abc", "")"#),
        SourceFailureKind::InvalidArgument("separator must not be empty".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn array_split() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run("split([1, 0, 0, 2, 0, 0, 3], [0, 0])"),
        array![int_a![1], int_a![2], int_a![3]]
    );
    assert_val_eq!(
        session.run("split([0, 1, 0, 2, 0], 0)"),
        array![int_a![], int_a![1], int_a![2], int_a![]]
    );
    assert_val_eq!(
        session.run(
            "let mut it = split_iterator([0, 1, 0, 2, 0], 0); (next(it), next(it), next(it), next(it), next(it))"
        ),
        tuple!(
            variant_t1("Some", int_a![]),
            variant_t1("Some", int_a![1]),
            variant_t1("Some", int_a![2]),
            variant_t1("Some", int_a![]),
            variant_0("None")
        )
    );
    assert_val_eq!(
        session.run("join(split_iterator([1, 0, 2, 0, 3], 0), [0])"),
        int_a![1, 0, 2, 0, 3]
    );
    assert_eq!(
        session.fail_run("split([1, 2], [])"),
        SourceFailureKind::InvalidArgument("separator must not be empty".into())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn default() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("(default(): ())"), unit());
    assert_val_eq!(session.run("(default(): bool)"), bool(false));
    assert_val_eq!(session.run("(default(): int)"), int(0));
    assert_val_eq!(session.run("(default(): float)"), float(0.0));
    assert_val_eq!(session.run("(default(): string)"), string(""));
    assert_val_eq!(session.run("(default(): [int])"), int_a![]);
    assert_val_eq!(
        session.run("(default(): (int, bool, string))"),
        tuple!(int(0), bool(false), string(""))
    );
    assert_val_eq!(
        session.run("(default(): {items: [int], name: string})"),
        tuple!(int_a![], string(""))
    );
    assert_val_eq!(
        session.run("struct Pair(int, string) (default(): Pair)"),
        tuple!(int(0), string(""))
    );
    assert_val_eq!(
        session.run("struct Struct { name: string, toys: [int]} (default(): Struct)"),
        tuple!(string(""), int_a![])
    );
    assert_val_eq!(
        session
            .run("enum TrafficLight { #[default] Red, Yellow, Green } (default(): TrafficLight)"),
        variant_0("Red")
    );
    assert_val_eq!(
        session.run("enum MaybeInt { None, #[default] Some(int) } (default(): MaybeInt)"),
        variant_t1("Some", int(0))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn default_value_for_type() {
    let mut session = TestSession::new();
    let mut def_val = |ty| session.default_value_for_type(ty);
    assert_some_value_eq(def_val(Type::unit()), Value::unit());
    assert_some_value_eq(def_val(bool_type()), bool(false));
    assert_some_value_eq(def_val(int_type()), int(0));
    assert_some_value_eq(def_val(float_type()), float(0.0));
    assert_some_value_eq(def_val(string_type()), string(""));
    assert_some_value_eq(def_val(array_type(int_type())), int_a![]);
    assert_some_value_eq(def_val(array_type(float_type())), float_a![]);
    assert_some_value_eq(
        def_val(tuple_type([int_type(), bool_type()])),
        tuple!(int(0), bool(false)),
    );
    assert_some_value_eq(
        def_val(Type::record([
            (ustr("a"), int_type()),
            (ustr("b"), bool_type()),
        ])),
        tuple!(int(0), bool(false)),
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn empty() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run("(empty(): string)"), string(""));
    assert_val_eq!(session.run("(empty(): [int])"), int_a![]);
    assert_val_eq!(
        session.run("(empty(): (string, [int]))"),
        tuple!(string(""), int_a![])
    );
    assert_val_eq!(
        session.run("(empty(): {items: [int], name: string})"),
        tuple!(int_a![], string(""))
    );
    assert_val_eq!(
        session.run("struct Pair(string, [int]) (empty(): Pair)"),
        tuple!(string(""), int_a![])
    );
    assert_val_eq!(
        session.run("struct Struct { name: string, toys: [int]} (empty(): Struct)"),
        tuple!(string(""), int_a![])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn contains_and_contains_substring() {
    let mut session = TestSession::new();
    // strings
    assert_val_eq!(
        session.run("contains_substring(\"hello world\", \"world\")"),
        bool(true)
    );
    assert_val_eq!(
        session.run("contains_substring(\"hello world\", \"world!\")"),
        bool(false)
    );
    assert_val_eq!(
        session.run("contains_substring(\"hello world\", \"\")"),
        bool(true)
    );
    assert_val_eq!(session.run("contains_substring(\"\", \"\")"), bool(true));
    assert_val_eq!(session.run("contains_substring(\"\", \"a\")"), bool(false));
    // arrays
    assert_val_eq!(session.run("contains([1, 2, 3], 2)"), bool(true));
    assert_val_eq!(session.run("contains([1, 2, 3], 4)"), bool(false));
    assert_val_eq!(session.run("contains([], 1)"), bool(false));
    assert_val_eq!(session.run("contains([-3.0], 1.0)"), bool(false));
    assert_val_eq!(session.run("contains([-3.0, 3.0, 1.0], 1.0)"), bool(true));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_trim_and_prefix_suffix() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"string_trim("")"#), string(""));
    assert_val_eq!(session.run(r#"string_trim("  hello  ")"#), string("hello"));
    assert_val_eq!(
        session.run("string_trim(\"\\n\\t hello \\u{00A0}\")"),
        string("hello")
    );
    assert_val_eq!(
        session.run(r#"string_trim("  café 🇫🇷  ")"#),
        string("café 🇫🇷")
    );
    assert_val_eq!(
        session.run(r#"string_starts_with("hello", "he")"#),
        bool(true)
    );
    assert_val_eq!(
        session.run(r#"string_starts_with("hello", "")"#),
        bool(true)
    );
    assert_val_eq!(session.run(r#"string_starts_with("", "")"#), bool(true));
    assert_val_eq!(session.run(r#"string_starts_with("", "a")"#), bool(false));
    assert_val_eq!(
        session.run(r#"string_starts_with("hello", "lo")"#),
        bool(false)
    );
    assert_val_eq!(
        session.run("string_starts_with(\"caf\\u{00E9}\", \"cafe\\u{0301}\")"),
        bool(true)
    );
    assert_val_eq!(
        session.run(r#"string_ends_with("hello", "lo")"#),
        bool(true)
    );
    assert_val_eq!(session.run(r#"string_ends_with("hello", "")"#), bool(true));
    assert_val_eq!(session.run(r#"string_ends_with("", "")"#), bool(true));
    assert_val_eq!(session.run(r#"string_ends_with("", "a")"#), bool(false));
    assert_val_eq!(
        session.run(r#"string_ends_with("hello", "he")"#),
        bool(false)
    );
    assert_val_eq!(
        session.run("string_ends_with(\"caf\\u{00E9}\", \"fe\\u{0301}\")"),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn scalar_parsers() {
    let mut session = TestSession::new();

    assert_val_eq!(session.run(r#"parse_int("42")"#), some(int(42)));
    assert_val_eq!(session.run(r#"parse_int(" 42")"#), none());
    assert_val_eq!(
        session.run(r#"parse_int("999999999999999999999999999999")"#),
        none()
    );

    assert_val_eq!(session.run(r#"parse_float("3.5")"#), some(float(3.5)));
    assert_val_eq!(session.run(r#"parse_float("NaN")"#), none());
    assert_val_eq!(session.run(r#"parse_float("inf")"#), none());

    assert_val_eq!(session.run(r#"parse_bool("true")"#), some(bool(true)));
    assert_val_eq!(session.run(r#"parse_bool("false")"#), some(bool(false)));
    assert_val_eq!(session.run(r#"parse_bool("True")"#), none());
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hashing() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut h = hasher_new();
             hasher_write_int(h, 123);
             let h = hasher_finish(h);
             let as_int = h as int;
             as_int == (h as int)"
        ),
        bool(true)
    );

    let mut run_hash = |src| {
        let value = session.run_value(src);
        session.value_to_inspect_text(value.module_id, value.value, value.ty)
    };

    let ordered_12 = run_hash(
        "let mut h = hasher_new(); hasher_write_int(h, 1); hasher_write_int(h, 2); hasher_finish(h)",
    );
    let ordered_12_again = run_hash(
        "let mut h = hasher_new(); hasher_write_int(h, 1); hasher_write_int(h, 2); hasher_finish(h)",
    );
    let ordered_21 = run_hash(
        "let mut h = hasher_new(); hasher_write_int(h, 2); hasher_write_int(h, 1); hasher_finish(h)",
    );

    assert_eq!(ordered_12, ordered_12_again);
    assert_ne!(ordered_12, ordered_21);

    let unordered_12 = run_hash(
        "fn hash_int(x) { let mut h = hasher_new(); hasher_write_int(h, x); hasher_finish(h) }
         let h1 = hash_int(1);
         let h2 = hash_int(2);
         let mut acc = unordered_hasher_new();
         unordered_hasher_add(acc, h1);
         unordered_hasher_add(acc, h2);
         unordered_hasher_finish(acc)",
    );
    let unordered_21 = run_hash(
        "fn hash_int(x) { let mut h = hasher_new(); hasher_write_int(h, x); hasher_finish(h) }
         let h1 = hash_int(1);
         let h2 = hash_int(2);
         let mut acc = unordered_hasher_new();
         unordered_hasher_add(acc, h2);
         unordered_hasher_add(acc, h1);
         unordered_hasher_finish(acc)",
    );
    let unordered_with_duplicate = run_hash(
        "fn hash_int(x) { let mut h = hasher_new(); hasher_write_int(h, x); hasher_finish(h) }
         let h1 = hash_int(1);
         let h2 = hash_int(2);
         let mut acc = unordered_hasher_new();
         unordered_hasher_add(acc, h1);
         unordered_hasher_add(acc, h2);
         unordered_hasher_add(acc, h1);
         unordered_hasher_finish(acc)",
    );

    assert_eq!(unordered_12, unordered_21);
    assert_ne!(unordered_12, unordered_with_duplicate);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn value_hashing() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut via_value = hasher_new();
             hash(1, via_value);
             let via_value = hasher_finish(via_value);
             let mut direct = hasher_new();
             hasher_write_int(direct, 1);
             let direct = hasher_finish(direct);
             via_value == direct"
        ),
        bool(true)
    );

    assert_val_eq!(
        session.run(
            "let mut left = hasher_new();
             hash([1, 2], left);
             let left = hasher_finish(left);
             let mut right = hasher_new();
             hash([1, 2], right);
             let right = hasher_finish(right);
             left == right"
        ),
        bool(true)
    );
    assert_val_eq!(
        session.run(
            "let mut left = hasher_new();
             hash([1, 2], left);
             let left = hasher_finish(left);
             let mut right = hasher_new();
             hash([2, 1], right);
             let right = hasher_finish(right);
             left == right"
        ),
        bool(false)
    );

    assert_val_eq!(
        session.run(
            "struct Pair(int, int)
             let mut left = hasher_new();
             hash(Pair(1, 2), left);
             let left = hasher_finish(left);
             let mut right = hasher_new();
             hash(Pair(1, 2), right);
             let right = hasher_finish(right);
             left == right"
        ),
        bool(true)
    );
    assert_val_eq!(
        session.run(
            "enum Entry { Int(int), Flag(bool) }
             let mut left = hasher_new();
             hash(Int(1), left);
             let left = hasher_finish(left);
             let mut right = hasher_new();
             hash(Flag(true), right);
             let right = hasher_finish(right);
             left == right"
        ),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_insert_and_lookup() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut values: set<int> = empty();
             let inserted_first = set_insert(values, 1);
             let inserted_second = set_insert(values, 2);
             let inserted_duplicate = set_insert(values, 1);
             (inserted_first, inserted_second, inserted_duplicate, len(values), set_contains(values, 2), set_contains(values, 3))"
        ),
        tuple!(
            bool(true),
            bool(true),
            bool(false),
            int(2),
            bool(true),
            bool(false)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_equality_and_hash_ignore_insertion_order() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut left: set<int> = empty();
             set_insert(left, 1);
             set_insert(left, 2);
             let mut right: set<int> = empty();
             set_insert(right, 2);
             set_insert(right, 1);
             let mut left_hasher = hasher_new();
             hash(left, left_hasher);
             let left_hash = hasher_finish(left_hasher);
             let mut right_hasher = hasher_new();
             hash(right, right_hasher);
             let right_hash = hasher_finish(right_hasher);
             (left == right, left_hash == right_hash)"
        ),
        tuple!(bool(true), bool(true))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_collect_and_map() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = ([1, 2, 3] |> iter() |> collect(): set<_>);
             let squares = (values |> iter() |> map(|value| value * value) |> collect(): set<_>);
             (squares |> iter() |> collect(): [_]) |> sorted()"
        ),
        int_a![1, 4, 9]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_grows_and_preserves_elements() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = (0..40 |> iter() |> collect(): set<int>);
             let items = ((values |> iter() |> collect(): [_]) |> sorted());
             (len(values), items[0], items[17], items[39], set_contains(values, 40))"
        ),
        tuple!(int(40), int(0), int(17), int(39), bool(false))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_deduplicates_set_elements() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let one_two = ([1, 2] |> iter() |> collect(): set<_>);
             let two_one = ([2, 1] |> iter() |> collect(): set<_>);
             let one_three = ([1, 3] |> iter() |> collect(): set<_>);
             let mut values: set<set<int>> = empty();
             let inserted_first = set_insert(values, one_two);
             let inserted_duplicate = set_insert(values, two_one);
             let inserted_distinct = set_insert(values, one_three);
             (inserted_first, inserted_duplicate, inserted_distinct, len(values), set_contains(values, two_one), set_contains(values, one_three))"
        ),
        tuple!(
            bool(true),
            bool(false),
            bool(true),
            int(2),
            bool(true),
            bool(true)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_deduplicates_map_elements() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let first = ([(1, \"one\"), (2, \"two\")] |> iter() |> collect(): map<_, _>);
             let equivalent = ([(2, \"two\"), (1, \"one\")] |> iter() |> collect(): map<_, _>);
             let changed = ([(1, \"one\"), (2, \"dos\")] |> iter() |> collect(): map<_, _>);
             let mut values: set<map<int, string>> = empty();
             let inserted_first = set_insert(values, first);
             let inserted_duplicate = set_insert(values, equivalent);
             let inserted_distinct = set_insert(values, changed);
             (inserted_first, inserted_duplicate, inserted_distinct, len(values), set_contains(values, equivalent), set_contains(values, changed))"
        ),
        tuple!(
            bool(true),
            bool(false),
            bool(true),
            int(2),
            bool(true),
            bool(true)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_insert_replace_and_lookup() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut values: map<int, string> = empty();
             let first = map_insert(values, 1, \"one\");
             let second = map_insert(values, 1, \"uno\");
             map_insert(values, 2, \"two\");
             (first, second, len(values), map_get(values, 1), map_get(values, 3), map_contains_key(values, 2), map_contains_key(values, 3))"
        ),
        tuple!(
            none(),
            some(string("one")),
            int(2),
            some(string("uno")),
            none(),
            bool(true),
            bool(false)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_equality_and_hash_ignore_insertion_order() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let mut left: map<int, string> = empty();
             map_insert(left, 1, \"one\");
             map_insert(left, 2, \"two\");
             let mut right: map<int, string> = empty();
             map_insert(right, 2, \"two\");
             map_insert(right, 1, \"one\");
             let mut left_hasher = hasher_new();
             hash(left, left_hasher);
             let left_hash = hasher_finish(left_hasher);
             let mut right_hasher = hasher_new();
             hash(right, right_hasher);
             let right_hash = hasher_finish(right_hasher);
             (left == right, left_hash == right_hash)"
        ),
        tuple!(bool(true), bool(true))
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_collect_and_map() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = ([(1, 10), (2, 20), (3, 30)] |> iter() |> collect(): map<_, _>);
             let swapped = (values |> iter() |> map(|entry| (entry.1, entry.0)) |> collect(): map<_, _>);
             (len(swapped), map_get(swapped, 10), map_get(swapped, 20), map_get(swapped, 30), map_get(swapped, 40))"
        ),
        tuple!(int(3), some(int(1)), some(int(2)), some(int(3)), none())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_collect_replaces_duplicate_keys() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = ([(1, \"one\"), (2, \"two\"), (1, \"uno\")] |> iter() |> collect(): map<_, _>);
             (len(values), map_get(values, 1), map_get(values, 2), map_get(values, 3))"
        ),
        tuple!(int(2), some(string("uno")), some(string("two")), none())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_grows_and_preserves_entries() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let values = (0..40 |> iter() |> map(|x| (x, x * x)) |> collect(): map<_, _>);
             (len(values), map_get(values, 0), map_get(values, 17), map_get(values, 39), map_get(values, 40))"
        ),
        tuple!(int(40), some(int(0)), some(int(289)), some(int(1521)), none())
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_looks_up_set_keys() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let one_two = ([1, 2] |> iter() |> collect(): set<_>);
             let two_one = ([2, 1] |> iter() |> collect(): set<_>);
             let one_three = ([1, 3] |> iter() |> collect(): set<_>);
             let mut values: map<set<int>, string> = empty();
             map_insert(values, one_two, \"hit\");
             (len(values), map_get(values, two_one), map_get(values, one_three), map_contains_key(values, two_one), map_contains_key(values, one_three))"
        ),
        tuple!(
            int(1),
            some(string("hit")),
            none(),
            bool(true),
            bool(false)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_looks_up_map_keys() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(
            "let first = ([(1, \"one\"), (2, \"two\")] |> iter() |> collect(): map<_, _>);
             let equivalent = ([(2, \"two\"), (1, \"one\")] |> iter() |> collect(): map<_, _>);
             let changed = ([(1, \"one\"), (2, \"dos\")] |> iter() |> collect(): map<_, _>);
             let mut values: map<map<int, string>, string> = empty();
             map_insert(values, first, \"hit\");
             (len(values), map_get(values, equivalent), map_get(values, changed), map_contains_key(values, equivalent), map_contains_key(values, changed))"
        ),
        tuple!(
            int(1),
            some(string("hit")),
            none(),
            bool(true),
            bool(false)
        )
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn concat() {
    let mut session = TestSession::new();
    // strings
    assert_val_eq!(
        session.run(r#"concat("hello", "world")"#),
        string("helloworld")
    );
    assert_val_eq!(session.run(r#"concat("foo", " bar")"#), string("foo bar"));
    assert_val_eq!(session.run(r#"concat("", "")"#), string(""));
    assert_val_eq!(session.run(r#"concat("a", "")"#), string("a"));
    assert_val_eq!(session.run(r#"concat("", "b")"#), string("b"));
    // arrays
    assert_val_eq!(session.run("concat([], [])"), int_a![]);
    assert_val_eq!(session.run("(concat([], []): [int])"), int_a![]);
    assert_val_eq!(session.run("concat([1], [])"), int_a![1]);
    assert_val_eq!(session.run("concat([], [1])"), int_a![1]);
    assert_val_eq!(session.run("concat([1], [2])"), int_a![1, 2]);
    assert_val_eq!(session.run("concat([1, 2], [3])"), int_a![1, 2, 3]);
    assert_val_eq!(session.run("concat([1], [2, 3])"), int_a![1, 2, 3]);
    assert_val_eq!(session.run("concat([1, 2], [3, 4])"), int_a![1, 2, 3, 4]);
    assert_val_eq!(
        session.run("concat([1, 2], [3, 4, 5])"),
        int_a![1, 2, 3, 4, 5]
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_concat() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"string_concat("", "")"#), string(""));
    assert_val_eq!(
        session.run(r#"string_concat("hello", "world")"#),
        string("helloworld")
    );
    assert_val_eq!(
        session.run(r#"string_concat("hello", " world")"#),
        string("hello world")
    );
    assert_val_eq!(
        session.run(r#"string_concat("hello ", "world")"#),
        string("hello world")
    );
    assert_val_eq!(
        session.run(r#"string_concat("hello ", " world")"#),
        string("hello  world")
    );
    assert_val_eq!(
        session.run(r#"string_concat("hello ", "world!")"#),
        string("hello world!")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_push_str() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"let mut s = ""; string_push_str(s, ""); s"#),
        string("")
    );
    assert_val_eq!(
        session.run(r#"let mut s = ""; string_push_str(s, "hello"); s"#),
        string("hello")
    );
    assert_val_eq!(
        session.run(r#"let mut s = "hello"; string_push_str(s, " world"); s"#),
        string("hello world")
    );
    assert_val_eq!(
        session.run(r#"let mut s = "hello"; string_push_str(s, " world!"); s"#),
        string("hello world!")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_replace() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"string_replace("hello world", "world", "world!")"#),
        string("hello world!")
    );
    assert_val_eq!(
        session.run(r#"string_replace("hello world", "world", "")"#),
        string("hello ")
    );
    assert_val_eq!(
        session.run(r#"string_replace("hello world", "world", "world")"#),
        string("hello world")
    );
    assert_val_eq!(
        session.run(r#"string_replace("hello world", "world", "world!!")"#),
        string("hello world!!")
    );
    assert_val_eq!(
        session.run(r#"string_replace("hello world and other world are cool", "world", "home")"#),
        string("hello home and other home are cool")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_slice() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"string_slice("hello", 0, 0)"#), string(""));
    assert_val_eq!(session.run(r#"string_slice("hello", 3, 0)"#), string(""));
    assert_val_eq!(
        session.run(r#"string_slice("hello", 0, 5)"#),
        string("hello")
    );
    assert_val_eq!(
        session.run(r#"string_slice("hello", 0, 15)"#),
        string("hello")
    );
    assert_val_eq!(
        session.run(r#"string_slice("hello", -5, 5)"#),
        string("hello")
    );
    assert_val_eq!(
        session.run(r#"string_slice("hello", 0, 4)"#),
        string("hell")
    );
    assert_val_eq!(
        session.run(r#"string_slice("hello", 0, -1)"#),
        string("hell")
    );
    assert_val_eq!(session.run(r#"string_slice("hello", 1, 4)"#), string("ell"));
    assert_val_eq!(
        session.run(r#"string_slice("hello", 1, -1)"#),
        string("ell")
    );
    assert_val_eq!(
        session.run(r#"string_slice("hello", -4, -2)"#),
        string("el")
    );

    // unicode - now using grapheme-based indices (character positions)
    // "农" is 1 grapheme cluster (1 character)
    assert_val_eq!(session.run(r#"string_slice("农", 0, 1)"#), string("农"));
    assert_val_eq!(session.run(r#"string_slice("农", 0, 10)"#), string("农")); // clamps to length
    assert_val_eq!(session.run(r#"string_slice("农", 1, 2)"#), string("")); // past end
    // "a农" is 2 grapheme clusters
    assert_val_eq!(session.run(r#"string_slice("a农", 0, 1)"#), string("a"));
    assert_val_eq!(session.run(r#"string_slice("a农", 1, 2)"#), string("农"));
    assert_val_eq!(session.run(r#"string_slice("a农", 0, 2)"#), string("a农"));
    // "café" with combining accent (e + combining acute) is 4 graphemes
    assert_val_eq!(
        session.run("string_slice(\"cafe\\u{0301}\", 0, 4)"),
        string("cafe\u{0301}")
    );
    assert_val_eq!(
        session.run("string_slice(\"cafe\\u{0301}\", 3, 4)"),
        string("e\u{0301}")
    );
    // flag emoji (2 regional indicators = 1 grapheme)
    assert_val_eq!(session.run(r#"string_slice("🇫🇷", 0, 1)"#), string("🇫🇷"));
    assert_val_eq!(session.run(r#"string_slice("a🇫🇷b", 1, 2)"#), string("🇫🇷"));
    assert_val_eq!(session.run(r#"slice("hello", 1, 4)"#), string("ell"));
    assert_val_eq!(session.run(r#"slice("hello", 0, -1)"#), string("hell"));
    assert_val_eq!(session.run(r#"slice("hello", -4, -2)"#), string("el"));
    assert_val_eq!(session.run(r#"slice("a🇫🇷b", 1, 2)"#), string("🇫🇷"));
    assert_val_eq!(session.run(r#"slice("a🇫🇷b", -2, -1)"#), string("🇫🇷"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_len() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"string_len("")"#), int(0));
    assert_val_eq!(session.run(r#"string_len("hello")"#), int(5));
    // unicode - grapheme-based counting
    assert_val_eq!(session.run(r#"string_len("农")"#), int(1)); // 1 grapheme, 3 bytes
    assert_val_eq!(session.run(r#"string_len("农历新年")"#), int(4)); // 4 graphemes
    assert_val_eq!(session.run("string_len(\"cafe\\u{0301}\")"), int(4)); // e + combining accent = 1 grapheme
    assert_val_eq!(session.run(r#"string_len("🇫🇷")"#), int(1)); // flag = 1 grapheme, 2 code points, 8 bytes
    assert_val_eq!(session.run(r#"string_len("a🇫🇷b")"#), int(3)); // a + flag + b = 3 graphemes
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_byte_len() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(r#"string_byte_len("")"#), int(0));
    assert_val_eq!(session.run(r#"string_byte_len("hello")"#), int(5));
    // unicode - byte counting
    assert_val_eq!(session.run(r#"string_byte_len("农")"#), int(3)); // 1 grapheme, 3 bytes
    assert_val_eq!(session.run(r#"string_byte_len("农历新年")"#), int(12)); // 4 graphemes, 12 bytes
    assert_val_eq!(session.run(r#"string_byte_len("🇫🇷")"#), int(8)); // flag = 1 grapheme, 8 bytes
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_iter() {
    let mut session = TestSession::new();
    // Basic iteration
    assert_val_eq!(
        session.run(
            r#"let s = "abc"; let mut it = string_iter(s); (string_iterator_next(it), string_iterator_next(it), string_iterator_next(it))"#
        ),
        tuple!(
            variant_t1("Some", string("a")),
            variant_t1("Some", string("b")),
            variant_t1("Some", string("c"))
        )
    );
    // Exhausted iterator
    assert_val_eq!(
        session.run(
            r#"let s = "ab"; let mut it = string_iter(s); (string_iterator_next(it), string_iterator_next(it), string_iterator_next(it))"#
        ),
        tuple!(
            variant_t1("Some", string("a")),
            variant_t1("Some", string("b")),
            variant_0("None")
        )
    );
    // Unicode - grapheme clusters
    assert_val_eq!(
        session.run(
            r#"let s = "a农b"; let mut it = string_iter(s); (string_iterator_next(it), string_iterator_next(it), string_iterator_next(it))"#
        ),
        tuple!(
            variant_t1("Some", string("a")),
            variant_t1("Some", string("农")),
            variant_t1("Some", string("b"))
        )
    );
    // Flag emoji as single grapheme
    assert_val_eq!(
        session.run(r#"let mut it = string_iter("🇫🇷"); string_iterator_next(it)"#),
        variant_t1("Some", string("🇫🇷"))
    );
    // Empty string
    assert_val_eq!(
        session.run(r#"let mut it = string_iter(""); string_iterator_next(it)"#),
        variant_0("None")
    );
    // Through Seq/SizedSeq traits
    assert_val_eq!(session.run(r#"len("")"#), int(0));
    assert_val_eq!(session.run(r#"len("hello")"#), int(5));
    assert_val_eq!(session.run(r#"len("héllo 🇫🇷, 农")"#), int(10));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_case_conversion() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(r#"uppercase("hello World!")"#),
        string("HELLO WORLD!")
    );
    // cspell:disable-next-line
    assert_val_eq!(session.run(r#"uppercase("tschüß")"#), string("TSCHÜSS"));
    assert_val_eq!(
        session.run(r#"lowercase("hello World!")"#),
        string("hello world!")
    );
    assert_val_eq!(session.run(r#"uppercase("农历新年")"#), string("农历新年"));
    assert_val_eq!(session.run(r#"lowercase("农历新年")"#), string("农历新年"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn string_normalization() {
    let mut session = TestSession::new();
    // Strings are stored in NFC form. U+0065 (e) + U+0301 (combining acute) in
    // NFD is 3 bytes; its NFC precomposed form U+00E9 (é) is 2 bytes.
    // string_byte_len distinguishes the two forms.
    //
    // The literal cases below also guard `String::from_static`, which skips normalization because
    // `StaticStr::new` already normalized when the literal was interned. Moving normalization out
    // of either one breaks these.
    assert_val_eq!(
        session.run("string_byte_len(\"e\\u{0301}\")"),
        int(2) // NFC: U+00E9 → 2 bytes, not NFD 3 bytes
    );
    // A string literal with a combining mark is equal to the precomposed form.
    assert_val_eq!(session.run("\"e\\u{0301}\" == \"\\u{00E9}\""), bool(true));
    // string_concat: combining mark at the junction is absorbed into NFC.
    // "cafe" + "\u{0301}" → NFC "caf\u{00E9}" = 5 bytes, not un-normalized 6.
    assert_val_eq!(
        session.run("string_byte_len(string_concat(\"cafe\", \"\\u{0301}\"))"),
        int(5)
    );
    assert_val_eq!(
        session.run("string_concat(\"cafe\", \"\\u{0301}\") == \"caf\\u{00E9}\""),
        bool(true)
    );
    // string_push_str: combining mark appended to a base character normalizes.
    assert_val_eq!(
        session.run("let mut s = \"cafe\"; string_push_str(s, \"\\u{0301}\"); string_byte_len(s)"),
        int(5)
    );
    assert_val_eq!(
        session
            .run("let mut s = \"cafe\"; string_push_str(s, \"\\u{0301}\"); s == \"caf\\u{00E9}\""),
        bool(true)
    );
    // Hangul composition also crosses an append boundary even though both scalars have
    // canonical combining class zero.
    assert_val_eq!(
        session.run(
            "let mut s = \"\\u{1100}\"; string_push_str(s, \"\\u{1161}\"); s == \"\\u{AC00}\"",
        ),
        bool(true)
    );
    // string_replace: the replacement result is NFC normalized.
    // Replacing "e" with NFD "e\u{0301}" in "hello" yields NFC "h\u{00E9}llo" = 6 bytes.
    assert_val_eq!(
        session.run("string_byte_len(string_replace(\"hello\", \"e\", \"e\\u{0301}\"))"),
        int(6)
    );
    assert_val_eq!(
        session.run("string_replace(\"hello\", \"e\", \"e\\u{0301}\") == \"h\\u{00E9}llo\""),
        bool(true)
    );
    // uppercase and lowercase keep the result in NFC.
    // U+00E9 (é) uppercases to U+00C9 (É), which is 2 bytes in UTF-8.
    assert_val_eq!(
        session.run("string_byte_len(uppercase(\"e\\u{0301}\"))"),
        int(2)
    );
    assert_val_eq!(
        session.run("uppercase(\"e\\u{0301}\") == \"\\u{00C9}\""),
        bool(true)
    );
    assert_val_eq!(
        session.run("lowercase(\"E\\u{0301}\") == \"\\u{00E9}\""),
        bool(true)
    );
    // string_slice of an NFC string stays NFC.
    assert_val_eq!(
        session.run("string_byte_len(string_slice(\"caf\\u{00E9}\", 3, 4))"),
        int(2) // the é slice is still the 2-byte NFC form
    );
}

/// `builtin::init_place` writes into storage holding no value, so calling it on a place that does
/// hold one leaks that value silently — no drop runs. It requires trusted-source permission,
/// independently of `effects_unsafe`: the obligation is about memory, not effects.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn init_place_builtin_is_rejected_in_user_code() {
    let mut session = TestSession::new();
    match session
        .fail_compilation("let mut a = [1]; builtin::init_place(a[0], 2)")
        .into_inner()
    {
        CompilationErrorImpl::UnsafeFeatureUseNotAllowed { feature, .. } => {
            assert_eq!(
                feature,
                ferlium::compiler::error::UnsafeFeature::Function(ustr("builtin::init_place"))
            );
        }
        other => panic!("expected UnsafeFeatureUseNotAllowed error, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_collections_drop_owned_storage() {
    let mut session = TestSession::new();
    // A host read keeps construction and destruction at runtime in every backend.
    for source in [
        "let mut set = hash_set_new(); set_insert(set, to_string(@props::my_scope.my_var)); let copy = set; len(copy)",
        "let mut map = hash_map_new(); map_insert(map, to_string(@props::my_scope.my_var), [to_string(@props::my_scope.my_var)]); let copy = map; len(copy)",
    ] {
        assert_val_eq!(session.run(source), int(1));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test::wasm_bindgen_test)]
fn native_integer_extremes_and_fallible_first_class_calls() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(&format!(
        "let minimum = -{} - 1; (idiv(minimum, -1) == minimum, idiv_euclid(minimum, -1) == minimum, rem(minimum, -1), mod(minimum, -1), abs(minimum) == minimum)", isize::MAX
    )), crate::harness::expected_tuple(vec![bool(true), bool(true), int(0), int(0), bool(true)]));
    assert_val_eq!(
        session.run("fn apply(f, a, b) { f(a, b) } apply(idiv, 9, 2)"),
        int(4)
    );
    assert_eq!(
        session.fail_run("fn apply(f, a, b) { f(a, b) } apply(idiv, 9, 0)"),
        SourceFailureKind::DivisionByZero
    );
}

const HASH_COLLECTION_BUILDERS: &str = r#"
fn set_of(values: [int]) -> set<int> {
    let mut result: set<int> = empty();
    for value in values {
        set_insert(result, value);
    };
    result
}
fn map_of(values: [int]) -> map<int, int> {
    let mut result: map<int, int> = empty();
    for value in values {
        map_insert(result, value, value * 10);
    };
    result
}
"#;

// Keep each independent program schedulable by nextest while exercising every backend.
fn run_hash_collection(term: impl AsRef<str>) -> Value {
    TestSession::new().run(&format!("{HASH_COLLECTION_BUILDERS}\n{}", term.as_ref()))
}

const ASCENDING: &str = "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]";
const DESCENDING: &str = "[20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]";

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_equality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!("set_of({ASCENDING}) == set_of({DESCENDING})")),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_inequality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!("set_of({ASCENDING}) != set_of({DESCENDING})")),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_equality_rejects_different_elements() {
    assert_val_eq!(
        run_hash_collection("set_of([1, 2]) == set_of([1, 3])"),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_equality_rejects_different_lengths() {
    assert_val_eq!(
        run_hash_collection("set_of([1, 2]) == set_of([1])"),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_equality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!("map_of({ASCENDING}) == map_of({DESCENDING})")),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_inequality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!("map_of({ASCENDING}) != map_of({DESCENDING})")),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_equality_rejects_different_keys() {
    assert_val_eq!(
        run_hash_collection("map_of([1, 2]) == map_of([1, 3])"),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_equality_rejects_different_lengths() {
    assert_val_eq!(
        run_hash_collection("map_of([1, 2]) == map_of([1])"),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_equality_rejects_different_values() {
    assert_val_eq!(
        run_hash_collection("let mut a = map_of([1]); map_insert(a, 1, 11); a == map_of([1])"),
        bool(false)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_collections_render_their_elements() {
    let run = |term: &str| TestSession::new().run(&format!("{HASH_COLLECTION_BUILDERS}\n{term}"));
    assert_val_eq!(run("to_string(set_of([1]))"), string("{ 1 }"));
    assert_val_eq!(run("to_string(map_of([1]))"), string("{ (1, 10) }"));
    assert_val_eq!(run("to_string(set_of([]))"), string("{  }"));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_hash_ignores_insertion_order() {
    // Equal collections are one key of a set.
    assert_val_eq!(
        run_hash_collection(format!(
            "let mut sets: set<_> = empty();
             set_insert(sets, set_of({ASCENDING}));
             set_insert(sets, set_of({DESCENDING}));
             len(sets)"
        )),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_hash_ignores_insertion_order() {
    // Equal collections are one key of a set.
    assert_val_eq!(
        run_hash_collection(format!(
            "let mut sets: set<_> = empty();
             set_insert(sets, map_of({ASCENDING}));
             set_insert(sets, map_of({DESCENDING}));
             len(sets)"
        )),
        int(1)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_clone_preserves_value_semantics() {
    assert_val_eq!(
        run_hash_collection(
            "let mut a = set_of([1]); let b = a; set_insert(a, 2); (len(a), len(b))"
        ),
        expected_tuple([int(2), int(1)])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_generic_equality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!(
            "fn same<T>(a: T, b: T) -> bool where nothing {{ a == b }}
             same(set_of({ASCENDING}), set_of({DESCENDING}))"
        )),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_set_tuple_equality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!(
            "(1, set_of({ASCENDING})) == (1, set_of({DESCENDING}))"
        )),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn hash_map_array_equality_ignores_insertion_order() {
    assert_val_eq!(
        run_hash_collection(format!("[map_of({ASCENDING})] == [map_of({DESCENDING})]")),
        bool(true)
    );
}
