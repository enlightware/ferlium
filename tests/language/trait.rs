// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use test_log::test;

use ferlium::{
    compiler::error::{
        CompilationErrorImpl, InvalidDefaultMethodKind, InvalidTraitAssociatedConstImplKind,
        InvalidTraitDefinitionKind, MissingRequirement,
    },
    format::FormatWith,
    hir::{
        ENodeArena, ENodeId, NodeKind,
        function::{ArgConvention, CallableDefinition, Function},
        native_functions::NativeFnR,
        value::LiteralValue,
    },
    module::{LocalDecls, Module, ModuleId, Path, TraitDictionaryEntry, TraitId},
    types::{
        effects::{PrimitiveEffect, effect, no_effects},
        r#trait::{
            Trait, TraitAssociatedConst, TraitAssociatedConstIndex, TraitDictionaryEntryIndex,
            TraitMethodIndex,
        },
        r#type::{FnType, Type, TypeVar},
    },
};
use indoc::indoc;
use ustr::ustr;

use crate::harness::{TestSession, bool, int, string};

#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::*;

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn user_defined_trait_impls_are_callable() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Double<Self> {
                fn double(value: Self) -> Self;
            }

            impl Double for int {
                fn double(value: int) -> int {
                    value * 2
                }
            }

            double(21)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn user_defined_trait_methods_are_callable_through_trait_path() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Double<Self> {
                fn double(value: Self) -> Self;
            }

            impl Double for int {
                fn double(value: int) -> int {
                    value * 2
                }
            }

            Double::double(21)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn functions_shadow_unqualified_trait_methods() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Pick<Self> {
                fn pick(value: Self) -> int;
            }

            impl Pick for int {
                fn pick(value: int) -> int {
                    1
                }
            }

            fn pick(value: int) -> int {
                value + 41
            }

            pick(1) * 10 + Pick::pick(1)
        "#}),
        int(421)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn unqualified_trait_method_ambiguity_is_an_error() {
    let mut session = TestSession::new();
    let err = session
        .fail_compilation(indoc! {r#"
            trait Left<Self> {
                fn pick(value: Self) -> int;
            }

            trait Right<Self> {
                fn pick(value: Self) -> int;
            }

            impl Left for int {
                fn pick(value: int) -> int {
                    1
                }
            }

            impl Right for int {
                fn pick(value: int) -> int {
                    2
                }
            }

            pick(0)
        "#})
        .into_inner();

    match err {
        CompilationErrorImpl::AmbiguousTraitMethod {
            method_name,
            trait_refs,
            ..
        } => {
            assert_eq!(method_name, ustr("pick"));
            assert_eq!(trait_refs.len(), 2);
            assert!(trait_refs.iter().any(|name| name == "Left"));
            assert!(trait_refs.iter().any(|name| name == "Right"));
        }
        other => panic!("expected AmbiguousTraitMethod, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn std_trait_methods_are_first_class_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            fn f1(a) {
                let my_f = add;
                my_f(a, a)
            }

            f1(21)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn first_class_trait_methods_can_be_passed_as_arguments() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            fn apply2(f, left, right) {
                f(left, right)
            }

            apply2(add, 20, 22)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_call_site_records_how_it_instantiated_its_callee() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! {r#"
        fn twice_it<T>(x: T) -> T
        where
            T: Num
        {
            x + x
        }

        fn concrete(n: int) -> int { twice_it(n) }

        fn forwarding<U>(y: U) -> U
        where
            U: Num
        {
            twice_it(y)
        }

        concrete(21)
    "#});

    // The instantiation is recorded per call site, in the type environment of the function
    // containing it — so a concrete caller records a concrete type, while a generic caller records
    // its *own* quantifier. That second case is what lets specialization cascade: instantiating the
    // outer function rewrites the inner call's recorded argument along with everything else.
    // Collected before rendering: the module borrow has to end before the session can hand out a
    // `ModuleEnv`, and a `Type` is a cheap interned handle.
    let instantiations: Vec<Vec<Type>> = module
        .hir_arena
        .iter()
        .filter_map(|(_, node)| match &node.kind {
            NodeKind::StaticApply(app) if !app.inst_data.ty_args.is_empty() => {
                Some(app.inst_data.ty_args.clone())
            }
            _ => None,
        })
        .collect();

    let env = session.session().module_env();
    let recorded: Vec<String> = instantiations
        .iter()
        .map(|ty_args| {
            ty_args
                .iter()
                .map(|ty| ty.format_with(&env).to_string())
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect();

    assert!(
        recorded.iter().any(|args| args == "int"),
        "`concrete` calls `twice_it` at int, so that call must record `int`; recorded: {recorded:?}"
    );
    // Rendered `A` rather than the source's `U`: generalization normalizes a function's quantifiers,
    // so the recorded argument is `forwarding`'s first quantifier under its canonical name.
    assert!(
        recorded.iter().any(|args| args == "A"),
        "`forwarding` calls `twice_it` at its own quantifier, so that call must record a type \
         variable; recorded: {recorded:?}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_method_function_argument_keeps_source_place_passing() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! {r#"
        trait Describe<Self> {
            fn describe(value: Self) -> int;
        }

        struct Probe(int)

        impl Describe for Probe {
            fn describe(value: Probe) -> int {
                value.0
            }
        }

        fn apply<T>(f: (T) -> int, value: T) -> int
        where nothing {
            f(value)
        }

        fn run<T>(value: T) -> int
        where
            T: Describe
        {
            apply(describe, value)
        }

        run(Probe(42))
    "#});

    let method_locals = module
        .hir_arena
        .iter()
        .filter_map(|(_, node)| {
            if let NodeKind::StoreLocal(store) = &node.kind
                && store_value_materializes_dictionary_method(&module.hir_arena, store.value)
            {
                Some(store.id)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    let apply = module.get_local_function_id(ustr("apply")).unwrap();
    let mut saw_let_local_arg = false;
    for (_, node) in module.hir_arena.iter() {
        let NodeKind::StaticApply(app) = &node.kind else {
            continue;
        };
        if app.function.module != module.module_id() || app.function.function != apply {
            continue;
        }
        let argument = app.arguments.first().unwrap();
        // Materialization is scoped in an argument block. Check its final place read and the
        // exact local holding the method, not an unrelated generated string/hash call.
        let value = match &module.hir_arena[argument.value].kind {
            NodeKind::Block(block) => *block.body.last().unwrap(),
            _ => argument.value,
        };
        saw_let_local_arg |= argument.passing == ArgConvention::Let
            && matches!(&module.hir_arena[value].kind, NodeKind::LoadLocal(load) if method_locals.contains(&load.id));
    }

    assert!(
        !method_locals.is_empty(),
        "generic trait method values passed as arguments should be materialized explicitly",
    );
    assert!(
        saw_let_local_arg,
        "materialized generic trait method values should use Let access from a local",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_dictionary_closes_over_prerequisite_evidence() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Describe<Self> {
                fn describe(value: Self) -> int;
            }

            impl Describe for int {
                fn describe(value: int) -> int { value }
            }

            struct Wrapper<T>(T)

            impl<T> Describe for Wrapper<T>
            where
                T: Describe
            {
                fn describe(value: Wrapper<T>) -> int {
                    describe(value.0) + 1
                }
            }

            fn forward<T>(value: T) -> int
            where
                T: Describe
            {
                describe(value)
            }

            fn invoke<T>(function: (T) -> int, value: T) -> int
            where nothing {
                function(value)
            }

            describe(Wrapper(40))
                + forward(Wrapper(1))
                + invoke(describe, Wrapper(1))
        "#}),
        int(45)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn closed_dictionary_clones_and_drops_a_closure_environment() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Describe<Self> {
                fn describe(value: Self) -> int;
            }

            impl Describe for int {
                fn describe(value: int) -> int { value }
            }

            struct Wrapper<T>(T)

            impl<T> Describe for Wrapper<T>
            where
                T: Describe
            {
                fn describe(value: Wrapper<T>) -> int {
                    describe(value.0) + 1
                }
            }

            fn duplicate<T>(value: T) -> (T, T)
            where nothing {
                (value, value)
            }

            let wrapped = Wrapper(40);
            let functions = duplicate(|offset| describe(wrapped) + offset);
            functions.0(1) + functions.1(2)
        "#}),
        int(85)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn capturing_blanket_dictionary_is_selected_across_modules() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "base",
            indoc! {r#"
                pub trait Describe<Self> {
                    fn describe(value: Self) -> int;
                }

                impl Describe for int {
                    fn describe(value: int) -> int { value }
                }

                pub struct Wrapper<T>(T)

                impl<T> Describe for Wrapper<T>
                where
                    T: Describe
                {
                    fn describe(value: Wrapper<T>) -> int {
                        describe(value.0) + 1
                    }
                }

                pub fn forward<T>(value: T) -> int
                where
                    T: Describe
                {
                    describe(Wrapper(value))
                }
            "#},
        )
        .unwrap();
    session
        .try_compile_module(
            "user",
            "pub fn result() -> int { base::Describe::describe(base::Wrapper(40))\
                 + base::forward(1) }",
        )
        .unwrap();

    assert_val_eq!(session.run("user::result()"), int(43));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_callers_with_different_evidence_prefixes_clone_closed_functions() {
    let mut session = TestSession::new();
    let source = indoc! {r#"
        trait Mark<Self> {
            fn mark(value: Self) -> int;
        }

        impl Mark for int {
            fn mark(value: int) -> int { value }
        }

        fn first<T>(value: T) -> ((int) -> T, (int) -> T)
        where nothing {
            let function = |ignored| value;
            (function, function)
        }

        fn second<T>(value: T) -> ((int) -> T, (int) -> T)
        where
            T: Mark
        {
            mark(value);
            let function = |ignored| value;
            (function, function)
        }

        let a = first(20);
        let b = second(21);
        a.0(0) + a.1(0) + b.0(0) + b.1(0)
    "#};
    assert_val_eq!(session.run(source), int(82));
}

fn store_value_materializes_dictionary_method(arena: &ENodeArena, value: ENodeId) -> bool {
    match &arena[value].kind {
        NodeKind::GetDictionaryFunction(_) => true,
        NodeKind::CloneValue(clone) => {
            matches!(arena[clone.source].kind, NodeKind::GetDictionaryFunction(_))
        }
        _ => false,
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn generic_trait_method_call_uses_concrete_dictionary_method_signature() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            fn cmp_wrapper<A>(left: A, right: A) -> int
            where
                A: Ord
            {
                match cmp(left, right) {
                    Greater => 42,
                    _ => 0,
                }
            }

            cmp_wrapper(1, 0)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn user_defined_trait_methods_are_first_class_values() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Double<Self> {
                fn double(value: Self) -> Self;
            }

            impl Double for int {
                fn double(value: int) -> int {
                    value * 2
                }
            }

            let my_double = double;
            my_double(21)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn user_defined_traits_store_outputs_constraints_and_effects() {
    let mut session = TestSession::new();
    let mod_src = indoc! {r#"
        trait Project<Self |-> Output>
        where
            Self: testing::TestAssoc<Output = Output>
        {
            fn project_via_trait(value: Self) -> Output ! fallible;
        }

        impl Project for <Self = string |-> Output = int> {
            fn project_via_trait(value: string) -> int {
                testing::TestAssoc::project(value)
            }
        }
    "#};
    let module_id = session.compile(mod_src).module_id;
    let module = session.session().expect_fresh_module(module_id);
    let project_trait = module
        .trait_iter()
        .find(|(_, trait_def)| trait_def.name == ustr("Project"))
        .expect("expected user-defined trait to be stored in the module");
    let project_trait = project_trait.1;

    assert_eq!(project_trait.input_type_names, vec![ustr("Self")]);
    assert_eq!(project_trait.output_type_names, vec![ustr("Output")]);
    assert_eq!(project_trait.constraints.len(), 1);
    assert_eq!(
        project_trait.methods[TraitMethodIndex::new(0)]
            .1
            .ty_scheme
            .ty
            .effects,
        effect(PrimitiveEffect::Fallible)
    );
    let spans = project_trait
        .spans
        .as_ref()
        .expect("expected user-defined trait spans to be stored in the module");
    assert!(!spans.name.is_synthesized());
    assert!(!spans.span.is_synthesized());
    assert_eq!(spans.input_type_names.len(), 1);
    assert_eq!(spans.output_type_names.len(), 1);
    assert_eq!(spans.constraints.len(), 1);
    assert_eq!(spans.methods.len(), 1);
    assert!(!spans.methods[0].name.is_synthesized());
    assert_eq!(spans.methods[0].args.len(), 1);
    assert!(spans.methods[0].ret_ty.is_some());

    let rendered = module.format_with(&session.session().modules()).to_string();
    assert!(
        rendered.contains("trait Project <Self ↦ Output>"),
        "expected rendered trait header in module output, got:\n{rendered}"
    );
    assert!(
        rendered.contains("fn project_via_trait(value: Self) -> Output ! fallible"),
        "expected rendered trait method signature in module output, got:\n{rendered}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parent_trait_constraints_are_impl_obligations() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Parent<Self> {
                fn parent_value(value: Self) -> int;
            }

            trait Child<Self>: Parent<Self> {
                fn child_value(value: Self) -> int;
            }

            impl Parent for int {
                fn parent_value(value: int) -> int {
                    value
                }
            }

            impl Child for int {
                fn child_value(value: int) -> int {
                    parent_value(value) + 1
                }
            }

            child_value(41)
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parent_trait_constraints_must_hold_for_concrete_impls() {
    let mut session = TestSession::new();
    let err = session.fail_compilation(indoc! {r#"
        trait Parent<Self> {
            fn parent_value(value: Self) -> int;
        }

        trait Child<Self>: Parent<Self> {
            fn child_value(value: Self) -> int;
        }

        impl Child for int {
            fn child_value(value: int) -> int {
                42
            }
        }
    "#});

    match err.into_inner() {
        CompilationErrorImpl::TraitImplNotFound { trait_ref, .. } => {
            assert_eq!(trait_ref, "Parent");
        }
        other => panic!("expected TraitImplNotFound for Parent, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parent_trait_constraints_gate_blanket_impl_selection() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            struct Box<T>(T)

            trait Parent<Self> {
                fn parent_value(value: Self) -> int;
            }

            trait Child<Self>: Parent<Self> {
                fn child_value(value: Self) -> int;
            }

            impl<T> Parent for Box<T> {
                fn parent_value(value: Box<T>) -> int {
                    41
                }
            }

            impl<T> Child for Box<T> {
                fn child_value(value: Box<T>) -> int {
                    parent_value(value) + 1
                }
            }

            child_value(Box(0))
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_structural_field_constraint_matches_named_struct() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait ReadX<Self> {
                fn read_x(value: Self) -> int;
            }

            impl<T> ReadX for T {
                fn read_x(value: T) -> int {
                    value.x
                }
            }

            struct Point {
                x: int,
                y: string,
            }

            read_x(Point { x: 42, y: "ignored" })
        "#}),
        int(42)
    );
}

/// A blanket impl of a pure method may only use evidence whose effects are pure.
///
/// `before_match` runs in the method body before it reads the first item, and `next_item` is the
/// item `Ratio`'s iterator yields.
fn pure_method_over_iterator_source(before_match: &str, next_item: &str) -> String {
    format!(
        indoc! {r#"
            trait First<Self> {{
                fn first(value: Self) -> int;
            }}

            impl<T> First for T {{
                fn first(value: T) -> int {{
                    let mut iterator = value;
                    {};
                    match next(iterator) {{
                        Some(item) => item,
                        None => 0,
                    }}
                }}
            }}

            struct Ratio {{
                divisor: int,
            }}

            impl Iterator for Ratio {{
                fn next(iterator: &mut Ratio) -> None | Some(int) {{
                    Some({})
                }}
            }}

            first(Ratio {{ divisor: 0 }})
        "#},
        before_match, next_item
    )
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_of_pure_method_accepts_pure_iterator_evidence() {
    let mut session = TestSession::new();
    for before_match in ["()", "next(iterator)"] {
        assert_val_eq!(
            session.run(&pure_method_over_iterator_source(
                before_match,
                "iterator.divisor"
            )),
            int(0)
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_of_pure_method_rejects_fallible_iterator_evidence() {
    // Read once, the method's effect is the evidence's; read twice, it is a union of variables.
    for before_match in ["()", "next(iterator)"] {
        // The impl is selected by its types, so its effects are wrong rather than the impl absent.
        let error = TestSession::new().fail_compilation(&pure_method_over_iterator_source(
            before_match,
            "idiv(1, iterator.divisor)",
        ));
        assert!(
            matches!(
                &*error,
                CompilationErrorImpl::TraitImplEffectsMismatch { .. }
                    | CompilationErrorImpl::TraitImplOutputEffectsMismatch { .. }
            ),
            "{error:?}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn blanket_impl_of_pure_method_rejects_failure_beside_iterator_evidence() {
    TestSession::new()
        .fail_compilation(&pure_method_over_iterator_source(
            "idiv(1, 0)",
            "iterator.divisor",
        ))
        .expect_trait_method_effect_mismatch(
            "First",
            "first",
            &no_effects(),
            &effect(PrimitiveEffect::Fallible),
        );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn parent_trait_constraints_support_multi_input_traits() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Left<A> {
                fn left(value: A) -> int;
            }

            trait Right<B> {
                fn right(value: B) -> int;
            }

            trait Pair<A, B>: Left<A>, Right<B> {
                fn pair(left_value: A, right_value: B) -> int;
            }

            impl Left for int {
                fn left(value: int) -> int {
                    value
                }
            }

            impl Right for string {
                fn right(value: string) -> int {
                    2
                }
            }

            impl Pair for <int, string> {
                fn pair(left_value: int, right_value: string) -> int {
                    left(left_value) + right(right_value)
                }
            }

            pair(40, "ignored")
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn where_clauses_accept_positional_trait_inputs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Combine<Left, Right> {
                fn combine(left: Left, right: Right) -> int;
            }

            impl Combine for <int, string> {
                fn combine(left: int, right: string) -> int {
                    left + 2
                }
            }

            fn use_combine<Left, Right>(left: Left, right: Right) -> int
            where
                Combine<Left, Right>
            {
                combine(left, right)
            }

            use_combine(40, "ignored")
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn where_clauses_accept_positional_trait_inputs_with_named_outputs() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            struct IntSource(int)

            trait Produce<Self |-> Item> {
                fn produce(value: Self) -> Item;
            }

            impl Produce for <Self = IntSource |-> Item = int> {
                fn produce(value: IntSource) -> int {
                    value.0
                }
            }

            fn use_produce<Source>(source: Source) -> int
            where
                Produce<Source |-> Item = int>
            {
                produce(source)
            }

            use_produce(IntSource(42))
        "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_parent_that_a_body_uses_is_read_from_the_written_requirement() {
    let mut session = TestSession::new();
    let module = session.compile_and_get_module(indoc! {r#"
        trait Parent<Self> {
            fn parent_value(value: Self) -> int;
        }

        trait Child<Self>: Parent<Self> {
            fn child_value(value: Self) -> int;
        }

        fn needs_both<T>(value: T) -> int
        where
            T: Child
        {
            parent_value(value)
        }
    "#});
    let def = &module
        .get_function(ustr("needs_both"))
        .expect("expected needs_both function")
        .definition;
    let trait_names = def
        .ty_scheme
        .constraints
        .iter()
        .filter_map(|constraint| {
            constraint.as_have_trait().map(|(_, trait_id, _, _, _, _)| {
                module
                    .try_trait_name(*trait_id)
                    .expect("constraint trait should be defined")
            })
        })
        .collect::<Vec<_>>();

    // The dictionary of `Child` holds that of `Parent`: `Parent` is not a parameter.
    assert_eq!(trait_names, [ustr("Child")]);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn concrete_impl_stores_associated_const_values() {
    extern "C" fn unit_identity(_: &()) {}

    let method = CallableDefinition::new_infer_quantifiers(
        FnType::new_by_val([Type::variable_id(0)], Type::variable_id(0), no_effects()),
        ["value"],
        "Returns the value.",
    );
    let trait_def = Trait::new_with_self_input_type(
        "Layout",
        "Compiler-only layout metadata.",
        Vec::<&str>::new(),
        [("identity", method)],
    )
    .with_associated_consts([
        TraitAssociatedConst::new("SIZE", Type::primitive::<isize>(), "Size in bytes."),
        TraitAssociatedConst::new("ALIGN", Type::primitive::<isize>(), "Alignment in bytes."),
    ]);
    let mut module = Module::new(ModuleId::new(0), Path::single_str("$trait_impl_test"));
    let trait_id = TraitId::new(ModuleId::new(0), module.add_trait(trait_def.clone()));
    let impl_id = module.add_concrete_impl_for_trait_def(
        trait_id,
        &trait_def,
        [Type::unit()],
        [],
        [
            LiteralValue::new_native(0isize),
            LiteralValue::new_native(1isize),
        ],
        [(
            Box::new(NativeFnR::new(unit_identity)) as Function,
            LocalDecls::new(),
        )],
    );
    let imp = module
        .get_impl_data(impl_id)
        .expect("concrete impl should be registered");

    assert_eq!(
        trait_def.dictionary_method_index(TraitMethodIndex::new(0)),
        TraitDictionaryEntryIndex::new(0)
    );
    assert_eq!(
        trait_def.associated_const_index(ustr("SIZE")),
        Some(TraitAssociatedConstIndex::new(0))
    );
    assert_eq!(
        trait_def.associated_const_index(ustr("ALIGN")),
        Some(TraitAssociatedConstIndex::new(1))
    );
    assert_eq!(
        trait_def.dictionary_associated_const_index(TraitAssociatedConstIndex::new(0)),
        TraitDictionaryEntryIndex::new(1)
    );
    assert_eq!(
        trait_def.dictionary_associated_const_index(TraitAssociatedConstIndex::new(1)),
        TraitDictionaryEntryIndex::new(2)
    );
    assert_eq!(
        imp.associated_const_value(TraitAssociatedConstIndex::new(0)),
        Some(LiteralValue::new_native(0isize))
    );
    assert_eq!(
        imp.associated_const_value(TraitAssociatedConstIndex::new(1)),
        Some(LiteralValue::new_native(1isize))
    );
    assert_eq!(module.function_count(), 3);

    for (index, expected_name) in [
        (TraitAssociatedConstIndex::new(0), ">::SIZE#impl:"),
        (TraitAssociatedConstIndex::new(1), ">::ALIGN#impl:"),
    ] {
        let getter = imp.associated_const_getter(index).unwrap();
        let actual_name = module.get_function_name_by_id(getter).unwrap();
        assert!(
            actual_name.starts_with("Layout<") && actual_name.contains(expected_name),
            "expected `{actual_name}` to identify `Layout{expected_name}`"
        );
        let function = module.get_function_by_id(getter).unwrap();
        let entry = function
            .get_code_entry()
            .expect("associated constant getter should be an ordinary HIR function");
        assert!(matches!(
            module.hir_arena[entry].kind,
            NodeKind::Immediate(_)
        ));
    }

    assert!(matches!(
        imp.dictionary_value
            .entry(TraitDictionaryEntryIndex::new(0)),
        TraitDictionaryEntry::Function(_)
    ));
    assert_eq!(
        imp.dictionary_value
            .entry(TraitDictionaryEntryIndex::new(1)),
        TraitDictionaryEntry::Function(
            imp.associated_const_getter(TraitAssociatedConstIndex::new(0))
                .unwrap()
        )
    );
    assert_eq!(
        imp.dictionary_value
            .entry(TraitDictionaryEntryIndex::new(2)),
        TraitDictionaryEntry::Function(
            imp.associated_const_getter(TraitAssociatedConstIndex::new(1))
                .unwrap()
        )
    );

    let int_ty = Type::primitive::<isize>();
    assert_eq!(
        trait_def.get_dictionary_type_for_tys(&[Type::unit()], &[], &[]),
        imp.dictionary_ty,
        "trait-side and implementation-side dictionary types must agree"
    );
    let dictionary_ty_data = imp.dictionary_ty.data();
    let dictionary_tys = dictionary_ty_data.as_tuple().unwrap();
    assert!(dictionary_tys[0].data().as_function().is_some());
    assert_eq!(dictionary_tys[1].data().as_function().unwrap().ret, int_ty);
    assert_eq!(dictionary_tys[2].data().as_function().unwrap().ret, int_ty);
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_items_share_one_namespace() {
    let sources = [
        indoc! {r#"
            trait Duplicate<Self> {
                fn item(value: Self) -> int;
                fn item(value: Self) -> int;
            }
        "#},
        indoc! {r#"
            trait Duplicate<Self> {
                const item: int;
                const item: int;
            }
        "#},
        indoc! {r#"
            trait Duplicate<Self> {
                fn item(value: Self) -> int;
                const item: int;
            }
        "#},
    ];

    for source in sources {
        let mut session = TestSession::new();
        match session.fail_compilation(source).into_inner() {
            CompilationErrorImpl::InvalidTraitDefinition {
                trait_name,
                kind,
                span,
            } => {
                assert_eq!(trait_name, ustr("Duplicate"));
                assert_eq!(
                    kind,
                    InvalidTraitDefinitionKind::DuplicateItem { name: ustr("item") }
                );
                assert_eq!(span.start_usize(), source.rfind("item").unwrap());
            }
            other => panic!("expected InvalidTraitDefinition, got {other:?}"),
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn source_traits_can_define_literal_associated_consts() {
    let mut session = TestSession::new();

    assert_val_eq!(
        session.run(indoc! {r#"
            trait HasConst<Self> {
                const C: Self;
                fn id(value: Self) -> Self;
            }

            impl HasConst for int {
                const C = 7;

                fn id(value: int) -> int {
                    value
                }
            }

            HasConst::<int>::C
        "#}),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn managed_associated_consts_are_materialized_by_concrete_and_dictionary_getters() {
    let mut session = TestSession::new();
    let source = indoc! {r#"
        trait Greeting<Self> {
            const TEXT: string;
        }

        impl Greeting for int {
            const TEXT = "hello";
        }

        fn generic<T>(value: T) -> string
        where
            T: Greeting
        {
            Greeting::<T>::TEXT
        }

        let concrete = Greeting::<int>::TEXT;
        let through_dictionary = generic(0);
        string_concat(concrete, through_dictionary)
    "#};

    assert_val_eq!(session.run(source), string("hellohello"));

    let module = session.compile_and_get_module(source);
    assert!(module.iter_named_functions().any(|(name, _)| {
        name.starts_with("Greeting<std::int>::TEXT#impl:") && !name.contains("getter")
    }));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn source_trait_impl_rejects_unknown_associated_const() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! {r#"
            trait HasConst<Self> {
                const C: Self;
                fn id(value: Self) -> Self;
            }

            impl HasConst for int {
                const D = 7;
                fn id(value: int) -> int { value }
            }
        "#})
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitAssociatedConstImpl {
            trait_ref, kind, ..
        } => {
            assert_eq!(trait_ref, "HasConst");
            assert_eq!(
                kind,
                InvalidTraitAssociatedConstImplKind::Unknown { name: ustr("D") }
            );
        }
        other => panic!("expected InvalidTraitAssociatedConstImpl, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn source_trait_impl_rejects_duplicate_associated_const() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! {r#"
            trait HasConst<Self> {
                const C: Self;
                fn id(value: Self) -> Self;
            }

            impl HasConst for int {
                const C = 7;
                const C = 8;
                fn id(value: int) -> int { value }
            }
        "#})
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitAssociatedConstImpl {
            trait_ref, kind, ..
        } => {
            assert_eq!(trait_ref, "HasConst");
            assert_eq!(
                kind,
                InvalidTraitAssociatedConstImplKind::Duplicate { name: ustr("C") }
            );
        }
        other => panic!("expected InvalidTraitAssociatedConstImpl, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn source_trait_impl_rejects_missing_associated_const() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! {r#"
            trait HasConsts<Self> {
                const C: Self;
                const D: Self;
                fn id(value: Self) -> Self;
            }

            impl HasConsts for int {
                const C = 7;
                fn id(value: int) -> int { value }
            }
        "#})
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitAssociatedConstImpl {
            trait_ref, kind, ..
        } => {
            assert_eq!(trait_ref, "HasConsts");
            assert_eq!(
                kind,
                InvalidTraitAssociatedConstImplKind::Missing {
                    names: vec![ustr("D")]
                }
            );
        }
        other => panic!("expected InvalidTraitAssociatedConstImpl, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_trait_methods_report_structured_errors() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! {r#"
            trait Factory<Self> {
                fn make() -> int;
            }
        "#})
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitDefinition {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, ustr("Factory"));
            assert_eq!(
                kind,
                InvalidTraitDefinitionKind::MissingInputTypeVarInMethod {
                    method_name: ustr("make"),
                    ty_var: TypeVar::new(0),
                }
            );
        }
        other => panic!("expected InvalidTraitDefinition, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_trait_constraint_order_reports_structured_errors() {
    let mut session = TestSession::new();

    match session
        .fail_compilation(indoc! {r#"
            trait Sequence<Self |-> Item, Iter>
            where
                Iter: Iterator<Item = Item>,
                Self: testing::TestAssoc<Output = Iter>
            {
                fn first(value: Self) -> Item;
            }
        "#})
        .into_inner()
    {
        CompilationErrorImpl::InvalidTraitDefinition {
            trait_name, kind, ..
        } => {
            assert_eq!(trait_name, ustr("Sequence"));
            assert_eq!(
                kind,
                InvalidTraitDefinitionKind::UnreachableConstraintInputTypeVar {
                    method_name: ustr("first"),
                    constraint_index: 0,
                }
            );
        }
        other => panic!("expected InvalidTraitDefinition, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_concrete_and_headerless() {
    for header in ["impl Size for int", "impl Size"] {
        let mut session = TestSession::new();
        let code = format!(
            r#"
            trait Size<Self> {{
                fn size(x: Self) -> int;
                fn double(x: Self) -> int {{ size(x) * 2 }}
            }}
            {header} {{ fn size(x: int) -> int {{ x }} }}
            double(21)
        "#
        );
        assert_val_eq!(session.run(&code), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_generic_and_sibling_calls() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { size(x) * 2 }
            fn quadruple(x: Self) -> int;
        }
        impl<T> Size for [T] where nothing {
            fn size(x: [T]) -> int { len(x) }
            fn quadruple(x: [T]) -> int { double(x) * 2 }
        }
        quadruple([1, 2, 3])
    "#}),
        int(12)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_override_through_generic_caller() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { size(x) * 2 }
        }
        impl Size for int {
            fn size(x: int) -> int { x }
            fn double(x: int) -> int { x * 3 }
        }
        fn use_size<T>(x: T) -> int where T: Size { double(x) }
        use_size(14)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_resolves_private_helpers_in_defining_module() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "base",
            indoc! {r#"
        fn twice(x: int) -> int { x * 2 }
        pub trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { twice(size(x)) }
        }
    "#},
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! {r#"
        use base::Size;
        struct Counter(int)
        fn twice(x: int) -> int { 999 }
        impl Size for Counter { fn size(x: Counter) -> int { x.0 } }
        Size::double(Counter(21))
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_cross_module_blanket_dictionary() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "base",
            indoc! {r#"
        pub trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { size(x) * 2 }
        }
        impl<T> Size for [T] where nothing {
            fn size(x: [T]) -> int { len(x) }
        }
    "#},
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! {r#"
        use base::Size;
        fn via_dictionary<T>(x: T) -> int where T: Size { Size::double(x) }
        via_dictionary([1, 2, 3])
    "#}),
        int(6)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_checked_without_an_impl() {
    let mut session = TestSession::new();
    for (source, expected_reason) in [
        (
            "trait Bad<Self> { fn bad(x: Self) -> int { x + 1 } }",
            InvalidDefaultMethodKind::SpecializedTypeParameter,
        ),
        (
            "trait Bad<Self> { fn bad(x: Self) -> Self { -x } }",
            InvalidDefaultMethodKind::UndeclaredConstraint,
        ),
    ] {
        let error = session.fail_compilation(source).into_inner();
        let CompilationErrorImpl::InvalidTraitDefinition {
            trait_name,
            kind:
                InvalidTraitDefinitionKind::InvalidDefaultMethod {
                    method_name,
                    reason,
                    ..
                },
            span,
        } = error
        else {
            panic!("unexpected diagnostic: {error:?}")
        };
        assert_eq!(trait_name, ustr("Bad"));
        assert_eq!(method_name, ustr("bad"));
        assert_eq!(reason, expected_reason);
        assert_eq!(
            span.as_range(),
            source.find("fn bad").unwrap()..source.len() - 2
        );
    }
    // A declared effect parameter is checked like a declared effect.
    for source in [
        "trait Bad<Self> { fn bad(x: Self) { effects::write() } }",
        "trait Bad<Self |-> ! E> { fn bad(x: Self) ! E { effects::write() } }",
    ] {
        let error = session.fail_compilation(source).into_inner();
        let CompilationErrorImpl::TraitMethodEffectMismatch {
            method_name, span, ..
        } = error
        else {
            panic!("unexpected diagnostic: {error:?}")
        };
        assert_eq!(method_name, ustr("bad"));
        assert_eq!(
            span.as_range(),
            source.find("fn bad").unwrap()..source.len() - 2
        );
    }

    let source = "trait Bad<Self> { fn bad(x: Self) -> bool { 1 } }";
    let error = session.fail_compilation(source).into_inner();
    let CompilationErrorImpl::TraitImplNotFound {
        trait_ref, fn_span, ..
    } = error
    else {
        panic!("unexpected diagnostic: {error:?}")
    };
    assert_eq!(trait_ref, "Num");
    assert_eq!(&source[fn_span.as_range()], "1");
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_parent_constraint_and_mutable_argument() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Step<Self>: Num<Self>, Value<Self> {
            fn step(x: &mut Self) { x = -x; }
        }
        impl Step for int {}
        let mut x = -42;
        step(x);
        x
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_output_type_and_effect() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Get<Self |-> Item ! E> {
            fn get(x: Self) -> Item ! E;
            fn again(x: Self) -> Item ! E { get(x) }
        }
        impl Get for <Self = int |-> Item = int ! E = fallible> {
            fn get(x: int) -> int { if x > 0 { x } else { panic("expected positive x") } }
        }
        again(42)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_missing_required_method() {
    let mut session = TestSession::new();
    let error = session.fail_compilation(indoc! {r#"
        trait Size<Self> {
            fn size(x: Self) -> int;
            fn double(x: Self) -> int { size(x) * 2 }
        }
        impl Size for int {}
    "#});
    assert!(
        matches!(error.into_inner(), CompilationErrorImpl::TraitMethodImplsMissing { missings, .. } if missings == [ustr("size")])
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_l2_module_functions_can_use_local_blanket_impls() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Size<Self> {
                fn size(x: Self) -> int;
                fn double(x: Self) -> int { size(x) * 2 }
            }
            impl<T> Size for [T] where nothing {
                fn size(x: [T]) -> int { len(x) }
            }
            fn local_use(x: [int]) -> int { double(x) }
            local_use([1, 2, 3])
        "#}),
        int(6)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_recursive_dispatch_obeys_call_depth_limit() {
    let mut session = TestSession::new();
    for source in [
        "trait Loop<Self> { fn cycle(x: Self) -> int { cycle(x) } } impl Loop for int {} cycle(1)",
        "trait Loop<Self> { fn cycle(x: Self) -> int; } fn callback(x: int) -> int { cycle(x) } fn bridge(f: (int) -> int, x: int) -> int { f(x) } impl Loop for int { fn cycle(x: int) -> int { bridge(callback, x) } } cycle(1)",
        "trait Loop<Self> { fn cycle(x: Self) -> int; fn other(x: Self) -> int { 0 } } fn callback(x: int) -> int { cycle(x) } fn bridge(f: (int) -> int, x: int) -> int { f(x) } impl Loop for int { fn cycle(x: int) -> int { bridge(callback, x) } } cycle(1)",
        "trait Loop<Self> { fn cycle(x: Self) -> int { callback() } } fn callback() -> int { cycle(1) } impl Loop for int {} cycle(1)",
        "trait Parent<Self> { fn parent(x: Self) -> int; } trait Child<Self>: Parent<Self> { fn child(x: Self) -> int { parent(x) } } impl Parent for int { fn parent(x: int) -> int { child(x) } } impl Child for int {} child(1)",
        "trait Other<Self> { fn other(x: Self) -> int; } trait Loop<Self> where Self: Other { fn cycle(x: Self) -> int { other_helper(x) } } fn other_helper<T>(x: T) -> int where T: Other { other(x) } impl Other for int { fn other(x: int) -> int { cycle(x) } } impl Loop for int {} cycle(1)",
        // A generic function reads `Parent` from the slot of the static `Child<int>`.
        "trait Parent<Self> { fn parent(x: Self) -> int; } trait Child<Self>: Parent<Self> { fn child(x: Self) -> int; } fn via<T>(x: T) -> int where T: Child { parent(x) } impl Parent for int { fn parent(x: int) -> int { via(x) } } impl Child for int { fn child(x: int) -> int { 0 } } via(1)",
        "trait Loop<Self> { fn a(x: Self) -> int { b(x) } fn b(x: Self) -> int; } impl Loop for int { fn b(x: int) -> int { a(x) } } a(1)",
        "trait Loop<Self> { fn a(x: Self) -> int; fn b(x: Self) -> int; } impl<T> Loop for [T] where nothing { fn a(x: [T]) -> int { b(x) } fn b(x: [T]) -> int { a(x) } } a([1])",
    ] {
        assert_recursion_is_bounded(&mut session, source);
    }
}

fn assert_recursion_is_bounded(session: &mut TestSession, source: &str) {
    use ferlium::{
        ExecutionTarget, MirOptimization,
        compiler::error::{RuntimeErrorKind, SandboxViolationKind},
        execution::ReferenceInterpreterLimits,
    };

    let output = session.compile(source);
    let entry = output.expr.unwrap();
    for optimization in [MirOptimization::Disabled, MirOptimization::Enabled] {
        session.session_mut().set_mir_optimization(optimization);
        for target in ExecutionTarget::ALL {
            let error = session
                .session_mut()
                .run_entry_with_limits(
                    target,
                    output.module_id,
                    entry,
                    vec![],
                    ReferenceInterpreterLimits::default()
                        .with_call_depth_limit(8)
                        .with_fuel_limit(Some(200)),
                )
                .expect_err("recursive trait calls must be bounded");
            assert_eq!(
                error.kind(),
                RuntimeErrorKind::SandboxViolation(SandboxViolationKind::CallDepthLimitExceeded {
                    limit: 8
                })
            );
        }
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursion_through_imported_evidence_is_bounded() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "base",
            r#"
        pub trait Loop<Self> {
            fn cycle(x: Self) -> int;
            fn again(x: Self) -> int { cycle(x) }
        }
        pub fn invoke<T>(x: T) -> int where T: Loop { again(x) }
    "#,
        )
        .unwrap();
    assert_recursion_is_bounded(
        &mut session,
        r#"
        use base::Loop;
        struct Item(int)
        impl Loop for Item {
            fn cycle(x: Item) -> int { base::invoke(x) }
        }
        cycle(Item(0))
    "#,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursion_through_value_ne_default_is_bounded() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_recursion_is_bounded(
        &mut session,
        r#"
        struct Probe(int)
        impl Value for Probe {
            fn eq(a: Probe, b: Probe) -> bool { not (a != b) }
            fn to_string(p: Probe) -> string { "Probe" }
            fn hash(p: Probe, h: &mut hasher) {}
            fn clone(p: Probe) -> Probe { Probe(p.0) }
            fn drop(p: &mut Probe) {}
        }
        Probe(1) == Probe(2)
    "#,
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn recursion_through_ownership_operations_is_bounded() {
    let mut session = TestSession::new();
    session.allow_unsafe();
    for (clone, drop, entry) in [
        // Keep the source alive and mutate the copy so ownership optimization cannot replace
        // the deliberately recursive clone with a move or a read-only borrow.
        (
            "copy(x)",
            "()",
            "let source = Probe(1); let mut duplicate = copy(source); duplicate.0 += 1; source.0 + duplicate.0",
        ),
        ("Probe(x.0)", "make_temporary()", "make_temporary()"),
    ] {
        let source = format!(
            r#"
            struct Probe(int)
            fn copy<T>(x: T) -> T where nothing {{ x }}
            fn make_temporary() {{ let temporary = Probe(0); () }}
            impl Value for Probe {{
                fn eq(x: Probe, y: Probe) -> bool {{ x.0 == y.0 }}
                fn to_string(x: Probe) -> string {{ "Probe" }}
                fn hash(x: Probe, state: &mut hasher) {{}}
                fn clone(x: Probe) -> Probe {{ {clone} }}
                fn drop(x: &mut Probe) {{ {drop} }}
            }}
            {entry}
        "#
        );
        assert_recursion_is_bounded(&mut session, &source);
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_effect_polymorphic_blanket_impl() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Execute<Self |-> ! E> {
            fn execute(x: Self) -> int ! E;
            fn again(x: Self) -> int ! E { execute(x) }
        }
        struct Action<! F> { f: () -> int ! F }
        impl<! F> Execute for <Self = Action<! F> |-> ! E = F> {
            fn execute(x: Action<! F>) -> int { x.f() }
        }
        again(Action { f: || 21 }) + again(Action { f: || idiv(42, 2) })
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_effect_parameter_only_in_evidence() {
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "base",
            indoc! {r#"
        pub trait Source<Self |-> ! E> {
            fn get(x: Self) -> int ! E;
            fn plain(x: Self) -> int;
        }
        pub trait Adapter<Self |-> ! E> where Self: Source<! E = E> {
            fn adapted(x: Self) -> int ! E;
            fn tag(x: Self) -> int { plain(x) }
        }
        impl<T ! F> Adapter for <Self = T |-> ! E = F>
        where T: Source<! E = F> {
            fn adapted(x: T) -> int { get(x) }
        }
        impl Source for <Self = int |-> ! E = fallible> {
            fn get(x: int) -> int { if x > 0 { x } else { panic("expected positive x") } }
            fn plain(x: int) -> int { x }
        }
    "#},
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! {r#"
        use base::*;
        fn call(x: int) -> int { adapted(x) + tag(x) }
        call(21)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_first_class_method_uses_override_and_associated_const() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Measure<Self> {
            const FACTOR: int;
            fn measure(x: Self) -> int { 1 }
            fn scaled(x: Self) -> int { measure(x) * Measure::<Self>::FACTOR }
        }
        impl Measure for int {
            const FACTOR = 2;
            fn measure(x: int) -> int { x }
        }
        let f = Measure::scaled;
        f(21)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_unbound_parent_effect() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Source<Self |-> ! E> {
            fn get(x: Self) -> int ! E;
            fn plain(x: Self) -> int;
        }
        trait Tagged<Self>: Source<Self> {
            fn tag(x: Self) -> int { plain(x) }
        }
        impl Source for <Self = int |-> ! E = fallible> {
            fn get(x: int) -> int { if x > 0 { x } else { panic("expected positive x") } }
            fn plain(x: int) -> int { x }
        }
        impl Tagged for int {}
        tag(42)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_trait_default_needs_the_value_that_its_trait_declares() {
    // A default uses only its trait's contract, so that every implementation may keep it: copying
    // `Self` needs a `Value` that the trait declares, and the error is at the default.
    let source = "trait Replace<Self> { fn replace(x: &mut Self, y: Self) { x = y; } }";
    let error = TestSession::new().fail_compilation(source).into_inner();
    let CompilationErrorImpl::InvalidTraitDefinition {
        kind:
            InvalidTraitDefinitionKind::InvalidDefaultMethod {
                reason: InvalidDefaultMethodKind::UndeclaredConstraint,
                ..
            },
        span,
        ..
    } = error
    else {
        panic!("unexpected diagnostic: {error:?}")
    };
    assert_eq!(
        span.as_range(),
        source.find("fn replace").unwrap()..source.len() - 2
    );
    for header in [
        "trait Replace<Self> where Self: Value",
        "trait Replace<Self>: Value<Self>",
    ] {
        assert_val_eq!(
            TestSession::new().run(&format!(
                "{header} {{ fn replace(x: &mut Self, y: Self) {{ x = y; }} }}
                impl Replace for int {{}}
                let mut x = 0;
                replace(x, 42);
                x"
            )),
            int(42)
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_default_that_uses_a_declared_value_serves_impls_of_other_modules() {
    // `size` calls `twice` through the implementation, and drops the array that it gets;
    // generic implementations get the `Value` of their type from their variables.
    let mut session = TestSession::new();
    session
        .try_compile_module(
            "shape",
            indoc! {r#"
        pub trait Twice<Self> where Self: Value {
            fn twice(x: Self) -> [Self] { [x, x] }
            fn size(x: Self) -> int { len(twice(x)) }
        }
    "#},
        )
        .unwrap();
    assert_val_eq!(
        session.run(indoc! {r#"
        use shape::Twice;
        struct P(int)
        impl Twice for P {}
        struct W<T>(T)
        impl<T> Twice for W<T> where nothing {}
        fn sized<T>(x: T) -> int where nothing { Twice::size(W(x)) }
        Twice::size(P(1)) + sized("a") + len(Twice::twice(W([1])))
    "#}),
        int(6)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_trait_default_cannot_read_fields_of_its_types() {
    // No trait requires a field of its implementations, so a default cannot read one: the trait
    // declares a method for it instead.
    let error = TestSession::new()
        .fail_compilation(indoc! {r#"
            trait Weigh<Self> {
                fn weight(x: Self) -> int;
                fn total(x: Self) -> int { weight(x) + x.mass }
            }
        "#})
        .into_inner();
    assert!(
        matches!(
            error,
            CompilationErrorImpl::InvalidTraitDefinition {
                kind: InvalidTraitDefinitionKind::InvalidDefaultMethod {
                    reason: InvalidDefaultMethodKind::UndeclaredConstraint,
                    ..
                },
                ..
            }
        ),
        "unexpected diagnostic: {error:?}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_ancestor_effects_are_independent() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        trait Source<Self |-> ! E> {
            fn get(x: Self) -> int ! E;
            fn plain(x: Self) -> int;
        }
        trait Other<Self |-> ! E> {
            fn set(x: Self) ! E;
            fn other_plain(x: Self) -> int;
        }
        trait Parent<Self>: Source<Self> { fn parent(x: Self); }
        trait Tagged<Self>: Parent<Self> where Self: Other {
            fn tag(x: Self) -> int { plain(x) + other_plain(x) }
        }
        impl Source for <Self = int |-> ! E = fallible> {
            fn get(x: int) -> int { if x > 0 { x } else { panic("expected positive x") } }
            fn plain(x: int) -> int { x }
        }
        impl Other for <Self = int |-> ! E = write> {
            fn set(x: int) { effects::write() }
            fn other_plain(x: int) -> int { x }
        }
        impl Parent for int { fn parent(x: int) {} }
        impl Tagged for int {}
        tag(21)
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_leaf_methods_keep_their_dictionary_abi() {
    use ferlium::{
        module::{ConcreteTraitImplKey, id::Id},
        types::type_scheme::PubTypeConstraint,
    };
    let mut session = TestSession::new();
    for (header, ty_name, argument_ty, body, argument) in [
        ("impl Measure for int", "int", "int", "x", "21"),
        (
            "impl<T> Measure for [T] where T: Value",
            "[int]",
            "[T]",
            "len(x)",
            "[1, 2, 3]",
        ),
    ] {
        let code = format!(
            r#"
            trait Measure<Self> {{
                fn leaf(x: Self) -> int;
                fn doubled(x: Self) -> int {{ leaf(x) * 2 }}
            }}
            {header} {{ fn leaf(x: {argument_ty}) -> int {{ {body} }} }}
            doubled({argument})
        "#
        );
        let ty = session.resolve_defined_type(ty_name).unwrap();
        let output = session.compile(&code);
        let module = session.session().expect_fresh_module(output.module_id);
        let trait_id = module.get_trait_id_str("Measure").unwrap();
        // A declared implementation is found by its inputs, a generated one by its application.
        let impl_id = module
            .get_concrete_impl_by_key(&ConcreteTraitImplKey::new(trait_id, vec![ty]))
            .or_else(|| module.get_generated_impl(trait_id, &[ty], &[], &[]))
            .unwrap();
        let implementation = module.get_impl_data(*impl_id).unwrap();
        let leaf = TraitDictionaryEntryIndex::from_index(0);
        let doubled = TraitDictionaryEntryIndex::from_index(1);
        assert!(
            !implementation
                .dictionary_value
                .entry_uses_self_dictionary(leaf)
        );
        assert!(
            implementation
                .dictionary_value
                .entry_uses_self_dictionary(doubled)
        );
        let leaf_function = module
            .get_function_by_id(implementation.methods[TraitMethodIndex::new(0)])
            .unwrap();
        assert!(!leaf_function.definition.ty_scheme.constraints.iter().any(|constraint| {
            matches!(constraint, PubTypeConstraint::HaveTrait { trait_id: id, .. } if *id == trait_id)
        }));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_given_owners_survive_constraint_deduplication() {
    use ferlium::module::id::Id;
    let mut session = TestSession::new();
    let source = indoc! {r#"
        trait Size<Self> {
            fn size(x: Self) -> int;
            fn first(x: Self) -> int;
            fn second(x: Self) -> int;
        }
        impl<T> Size for [T] where nothing {
            fn size(x: [T]) -> int { len(x) }
            fn first(x: [T]) -> int { size(x) }
            fn second(x: [T]) -> int { let f = || size(x); f() }
        }
        first([1]) + second([1, 2])
    "#};
    let output = session.compile(source);
    let ty = session.resolve_defined_type("[int]").unwrap();
    let module = session.session().expect_fresh_module(output.module_id);
    let trait_id = module.get_trait_id_str("Size").unwrap();
    let impl_id = module
        .get_generated_impl(trait_id, &[ty], &[], &[])
        .unwrap();
    let dictionary = &module.get_impl_data(*impl_id).unwrap().dictionary_value;
    assert!(!dictionary.entry_uses_self_dictionary(TraitDictionaryEntryIndex::from_index(0)));
    assert!(dictionary.entry_uses_self_dictionary(TraitDictionaryEntryIndex::from_index(1)));
    assert!(dictionary.entry_uses_self_dictionary(TraitDictionaryEntryIndex::from_index(2)));
    assert_val_eq!(session.run(source), int(3));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_given_used_by_generic_operator() {
    let mut session = TestSession::new();
    assert_val_eq!(session.run(indoc! {r#"
        struct Wrapped<T> { value: T }
        impl<T> Num for Wrapped<T> where T: Num {
            fn add(left: Wrapped<T>, right: Wrapped<T>) -> Wrapped<T> { left - (-right) }
            fn sub(left: Wrapped<T>, right: Wrapped<T>) -> Wrapped<T> { Wrapped { value: left.value - right.value } }
            fn mul(left: Wrapped<T>, right: Wrapped<T>) -> Wrapped<T> { Wrapped { value: left.value * right.value } }
            fn neg(x: Wrapped<T>) -> Wrapped<T> { Wrapped { value: -x.value } }
            fn abs(x: Wrapped<T>) -> Wrapped<T> { Wrapped { value: abs(x.value) } }
            fn signum(x: Wrapped<T>) -> Wrapped<T> { Wrapped { value: signum(x.value) } }
            fn from_int(x: int) -> Wrapped<T> { Wrapped { value: from_int(x) } }
        }
        (Wrapped { value: 21 } + Wrapped { value: 21 }).value
    "#}), int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_given_used_by_generic_for_loop() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
        struct Bag<T> { data: [T], nested: bool }
        impl<T> Seq for <Self = Bag<T> |-> Item = T, Iter = ArrayIterator<T>> where nothing {
            fn iter(bag: Bag<T>) -> ArrayIterator<T> {
                if bag.nested {
                    let inner = Bag { data: bag.data, nested: false };
                    for item in inner { };
                };
                iter(bag.data)
            }
        }
        let mut sum = 0;
        let bag = Bag { data: [21, 21], nested: true };
        for item in bag { sum += item; };
        sum
    "#}),
        int(42)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_diamond_shares_ancestor_evidence() {
    use ferlium::types::type_scheme::PubTypeConstraint;
    let mut session = TestSession::new();
    let source = indoc! {r#"
        trait D<Self |-> ! E> { fn get(x: Self) -> int; fn act(x: Self) ! E; }
        trait B<Self>: D<Self> { fn b(x: Self); }
        trait C<Self>: D<Self> { fn c(x: Self); }
        trait A<Self>: B<Self>, C<Self> { fn answer(x: Self) -> int { get(x) } }
        impl D for <Self = int |-> ! E = write> {
            fn get(x: int) -> int { x }
            fn act(x: int) { effects::write() }
        }
        impl B for int { fn b(x: int) {} }
        impl C for int { fn c(x: int) {} }
        impl A for int {}
        answer(42)
    "#};
    let output = session.compile(source);
    let module = session.session().expect_fresh_module(output.module_id);
    let ancestor = module.get_trait_id_str("D").unwrap();
    let default = module.get_trait_str("A").unwrap().default_methods[TraitMethodIndex::new(0)]
        .as_ref()
        .unwrap();
    let function = module
        .get_function_by_id(default.function.function)
        .unwrap();
    assert_eq!(function.definition.ty_scheme.constraints.iter().filter(|constraint| {
        matches!(constraint, PubTypeConstraint::HaveTrait { trait_id, .. } if *trait_id == ancestor)
    }).count(), 1);
    assert_val_eq!(session.run(source), int(42));
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_multi_input_givens() {
    for implementation in [
        "impl Pair for <int, string> { fn pair(a: int, b: string) -> int { a } }",
        "impl Pair { fn pair(a: int, b: string) -> int { a } }",
        "impl<T> Pair for <int, [T]> where nothing { fn pair(a: int, b: [T]) -> int { a } }",
    ] {
        let argument = if implementation.contains("impl<T>") {
            "[1]"
        } else {
            "\"b\""
        };
        let mut session = TestSession::new();
        assert_val_eq!(session.run(&format!(
            "trait Pair<A, B> {{ fn pair(a: A, b: B) -> int; fn twice(a: A, b: B) -> int {{ pair(a, b) * 2 }} }} {implementation} twice(21, {argument})"
        )), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_reversed_same_trait_given() {
    for methods in [
        "Convert<A, B>, Convert<B, A>",
        "Convert<B, A>, Convert<A, B>",
    ] {
        let mut session = TestSession::new();
        assert_val_eq!(
            session.run(&format!(
                r#"
            trait Convert<A, B> {{ fn to(a: A) -> B; }}
            trait Round<A, B> where {methods}, A: Value, B: Value {{ fn round_trip(a: A, b: B) -> A {{ let intermediate: B = to(a); to(intermediate) }} }}
            impl Convert for <int, string> {{ fn to(a: int) -> string {{ "answer" }} }}
            impl Convert for <string, int> {{ fn to(a: string) -> int {{ 42 }} }}
            impl Round for <int, string> {{}}
            let result: int = round_trip(1, "");
            result
        "#
            )),
            int(42)
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_default_headerless_body_determines_self() {
    for methods in [
        "fn base(x) { x + 1 } fn sibling(x) { base(x) }",
        "fn sibling(x) { base(x) } fn base(x) { x + 1 }",
    ] {
        let mut session = TestSession::new();
        assert_val_eq!(session.run(&format!(
            "trait Size<Self> {{ fn base(x: Self) -> int; fn sibling(x: Self) -> int; fn defaulted(x: Self) -> int {{ sibling(x) }} }} impl Size {{ {methods} }} defaulted(41)"
        )), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn trait_improvement_keeps_generic_inputs_with_matching_heads() {
    let declarations = r#"
        struct Wrapped<T> { value: T }
        trait Extract<Self |-> Item> { fn extract(value: Self) -> Item ! fallible; }
    "#;
    let implementations = [
        r#"impl Extract for <Self = int |-> Item = int> {
            fn extract(value: int) -> int { value }
        }"#,
        r#"impl<T> Extract for <Self = [T] |-> Item = T> where nothing {
            fn extract(value: [T]) -> T { value[0] }
        }"#,
        r#"impl<T> Extract for <Self = Wrapped<T> |-> Item = T> where nothing {
            fn extract(value: Wrapped<T>) -> T { value.value }
        }"#,
    ];
    let body = r#"
        fn from_array(x) { extract([x]) }
        fn from_wrapper(x) { extract(Wrapped { value: x }) }
        from_array(20) + from_wrapper(22)
    "#;
    for order in [[0, 1, 2], [2, 1, 0]] {
        let source = [
            declarations,
            implementations[order[0]],
            implementations[order[1]],
            implementations[order[2]],
            body,
        ]
        .join("\n");
        assert_val_eq!(TestSession::new().run(&source), int(42));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_outputs_the_type_of_a_field() {
    // The field bounds the output of the implementation from below, and the output is the
    // least type that the body allows, also for a type that has subtypes, as a function has.
    let declarations = indoc! { r#"
        struct Wrapper<T>(T)
        struct Inside<T> { inner: T }
        struct Unary { value: (int) -> int }
        struct Binary { first: (int) -> int, second: (int) -> int }

        trait Get<Self |-> R> { fn get(x: Self) -> R; }
        impl<T, R> Get for <Self = Wrapper<T> |-> R = R> {
            fn get(x) { x.0.value }
        }
        trait Deep<Self |-> R> { fn deep(x: Self) -> R; }
        impl<T, R> Deep for <Self = Wrapper<T> |-> R = R> {
            fn deep(x) { x.0.inner.value }
        }
        trait Pick<Self |-> R> { fn pick(x: Self, first: bool) -> R; }
        impl<T, R> Pick for <Self = Wrapper<T> |-> R = R> {
            fn pick(x, first) {
                if first {
                    x.0.first
                } else {
                    x.0.second
                }
            }
        }
        trait Twice<Self |-> R> { fn twice(x: Self) -> R; }
        impl<T, R> Twice for <Self = Wrapper<Wrapper<T>> |-> R = R> {
            fn twice(x) { get(x.0) }
        }
        trait Thrice<Self |-> R> { fn thrice(x: Self) -> R; }
        impl<T, R> Thrice for <Self = Wrapper<Wrapper<Wrapper<T>>> |-> R = R> {
            fn thrice(x) { twice(x.0) }
        }
    "# };
    let uses = indoc! { r#"
        fn direct() -> int { get(Wrapper(Unary { value: |x| x + 1 }))(3) }
        fn bound() -> int { let f = get(Wrapper(Unary { value: |x| x + 1 })); f(3) }
        fn returned() { get(Wrapper(Unary { value: |x| x + 1 })) }
        fn nested() -> int { deep(Wrapper(Inside { inner: Unary { value: |x| x * 2 } }))(4) }
        fn picked() -> (int, int) {
            let both = Binary { first: |x| x + 1, second: |x| x * 10 };
            (pick(Wrapper(both), true)(3), pick(Wrapper(both), false)(3))
        }
        fn through() -> int {
            thrice(Wrapper(Wrapper(Wrapper(Unary { value: |x| x - 1 }))))(4)
        }
    "# };
    let result = "to_string((direct(), bound(), returned()(3), nested(), picked(), through()))";
    for source in [
        format!("{declarations}{uses}{result}"),
        format!("{uses}{declarations}{result}"),
    ] {
        assert_val_eq!(
            TestSession::new().run(&source),
            string("(4, 4, 4, 8, (4, 30), 3)")
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_outputs_the_type_of_fields_read_through_one_another() {
    // The output waits for every field that may still bound it: a field that is read on the
    // value of another field is known only once the type of that other field is chosen.
    let declarations = indoc! { r#"
        struct Wrapper<T>(T)
        struct Box<T>(T)
        fn inc(x: int) -> int { x + 1 }
        fn divide(x: int) -> int { idiv(4, x) }

        trait Pick<Self |-> R> { fn pick(x: Self, first: bool) -> R; }
        impl<T, R> Pick for <Self = Wrapper<T> |-> R = R> {
            fn pick(x, first) {
                if first {
                    x.0.first
                } else {
                    x.0.second.inner
                }
            }
        }
        trait Swapped<Self |-> R> { fn swapped(x: Self, first: bool) -> R; }
        impl<T, R> Swapped for <Self = Wrapper<T> |-> R = R> {
            fn swapped(x, first) {
                if first {
                    x.0.second.inner
                } else {
                    x.0.first
                }
            }
        }
        trait Joined<Self |-> R> { fn joined(x: Self, first: bool) -> R; }
        impl<T, R> Joined for <Self = Wrapper<T> |-> R = R> {
            fn joined(x, first) {
                let record = if first {
                    x.0.second
                } else {
                    x.0.third.a
                };
                record.inner
            }
        }
        trait Every<Self |-> R> { fn every(x: Self) -> [R]; }
        impl<T, R> Every for <Self = Wrapper<T> |-> R = R> {
            fn every(x) { [x.0.first, x.0.second.inner, x.0.third.a.inner] }
        }
        trait Open<Self |-> R> { fn open(x: Self) -> R; }
        impl<T, R> Open for <Self = Box<T> |-> R = R> {
            fn open(x) { x.0.inner }
        }
        trait Opened<Self |-> R> { fn opened(x: Self, first: bool) -> R; }
        impl<T, R> Opened for <Self = Wrapper<T> |-> R = R> {
            fn opened(x, first) {
                if first {
                    x.0.first
                } else {
                    open(Box(x.0.second))
                }
            }
        }
    "# };
    let uses = indoc! { r#"
        fn fields() { { first: inc, second: { inner: divide }, third: { a: { inner: inc } } } }
        fn other() { { first: divide, second: { inner: inc }, third: { a: { inner: divide } } } }
        fn picked() -> (int, int, int, int) {
            (
                pick(Wrapper(fields()), true)(2),
                pick(Wrapper(fields()), false)(2),
                pick(Wrapper(other()), true)(2),
                pick(Wrapper(other()), false)(2),
            )
        }
        fn in_reverse() -> (int, int) {
            (swapped(Wrapper(fields()), true)(2), swapped(Wrapper(other()), true)(2))
        }
        fn of_a_join() -> (int, int) {
            (joined(Wrapper(fields()), true)(2), joined(Wrapper(fields()), false)(2))
        }
        fn of_all() -> int {
            let all = every(Wrapper(fields()));
            all[0](2) + all[1](2) + all[2](2)
        }
        fn through() -> (int, int) {
            (opened(Wrapper(fields()), false)(2), opened(Wrapper(other()), false)(2))
        }
    "# };
    let result = "to_string((picked(), in_reverse(), of_a_join(), of_all(), through()))";
    for source in [
        format!("{declarations}{uses}{result}"),
        format!("{uses}{declarations}{result}"),
    ] {
        assert_val_eq!(
            TestSession::new().run(&source),
            string("((3, 2, 2, 3), (2, 3), (2, 3), 8, (2, 3))")
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_function_applies_the_output_of_an_implementation() {
    // The generic function requires an output that is a function of an argument still to be
    // known. The implementation is found from its inputs, and its output, the type of a
    // field, then tells that argument.
    let declarations = indoc! { r#"
        struct Wrapper<T>(T)
        fn inc(x: int) -> int { x + 1 }
        fn divide(x: int) -> int { idiv(4, x) }
        fn apply(f: (int) -> int) -> int { f(2) }

        trait Get<Self |-> R> { fn get(x: Self) -> R; }
        impl<T, R> Get for <Self = Wrapper<T> |-> R = R> {
            fn get(x) { x.0.value }
        }
        trait Pick<Self |-> R> { fn pick(x: Self, first: bool) -> R; }
        impl<T, R> Pick for <Self = Wrapper<T> |-> R = R> {
            fn pick(x, first) {
                if first {
                    x.0.first
                } else {
                    x.0.second.inner
                }
            }
        }
    "# };
    let uses = indoc! { r#"
        fn applied(w, first) { pick(w, first)(2) }
        fn through(w, first) { applied(w, first) + 1 }
        fn element(w) { get(w).1(2) }
        fn passed(w) { get(w)(inc) }
        fn repeated(w, n) {
            if n == 0 {
                0
            } else {
                get(w)(n) + repeated(w, n - 1)
            }
        }
        fn fields() { { first: inc, second: { inner: divide } } }
        fn all() -> (int, int, int, int, int, int) {
            (
                applied(Wrapper(fields()), true),
                applied(Wrapper(fields()), false),
                through(Wrapper(fields()), true),
                element(Wrapper({ value: (inc, divide) })),
                passed(Wrapper({ value: apply })),
                repeated(Wrapper({ value: inc }), 3),
            )
        }
    "# };
    for source in [
        format!("{declarations}{uses}to_string(all())"),
        format!("{uses}{declarations}to_string(all())"),
    ] {
        assert_val_eq!(
            TestSession::new().run(&source),
            string("(3, 2, 4, 2, 3, 9)")
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_reads_through_a_named_type_whose_representation_is_new() {
    // The representation of `Tagged<(int, bool)>` is a type that nothing has made before the
    // implementation asks for it.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Wrapper<T>(T)
            struct Tagged<A>(A, string)

            trait First<Self |-> R> { fn first(x: Self) -> R; }
            impl<T, R> First for <Self = Wrapper<T> |-> R = R> {
                fn first(x) { x.0.0 }
            }

            first(Wrapper(Tagged((7, true), "t"))).0
        "# }),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn an_implementation_reads_the_elements_of_a_tuple() {
    // An element of a tuple is required as a field is, and a use of the implementation gives
    // the evidence of each.
    let declarations = indoc! { r#"
        struct Wrapper<T>(T)

        trait Pick<Self |-> R> { fn pick(x: Self, first: bool) -> R; }
        impl<T, R> Pick for <Self = Wrapper<T> |-> R = R> {
            fn pick(x, first) {
                if first {
                    x.0.0
                } else {
                    x.0.1
                }
            }
        }
        trait Total<Self |-> R> { fn total(x: Self) -> R; }
        impl<T, R> Total for <Self = Wrapper<T> |-> R = R> {
            fn total(x) { x.0.0 + x.0.1.0 + x.0.1.1 }
        }
        trait Mixed<Self |-> R> { fn mixed(x: Self) -> R; }
        impl<T, R> Mixed for <Self = Wrapper<T> |-> R = R> {
            fn mixed(x) {
                if x.0.flag.0 {
                    x.0.pair.1
                } else {
                    x.0.other.0.name
                }
            }
        }
        trait Third<Self |-> R> { fn third(x: Self) -> R; }
        impl<T, R> Third for <Self = Wrapper<Wrapper<T>> |-> R = R> {
            fn third(x) { x.0.0.2 }
        }
        trait Deep<Self |-> R> { fn deep(x: Self) -> R; }
        impl<T, R> Deep for <Self = Wrapper<T> |-> R = R> {
            fn deep(x) { third(Wrapper(Wrapper(x.0.1))) }
        }
        trait Bump<Self> { fn bump(x: &mut Self); }
        impl<T> Bump for <Self = Wrapper<T>> {
            fn bump(x) { x.0.1 = x.0.1 + 1 }
        }
    "# };
    let uses = indoc! { r#"
        fn picked() -> (int, int) { (pick(Wrapper((1, 2)), true), pick(Wrapper((1, 2)), false)) }
        fn totals() -> (int, float) {
            (total(Wrapper((1, (2, 3)))), total(Wrapper((1.5, (2.0, 3.0)))))
        }
        fn of_a_record() -> string {
            mixed(Wrapper({ flag: (false, 1), pair: (1, "a"), other: ({ name: "b" }, 2) }))
        }
        fn generic(a, b) { pick(Wrapper((a, b)), true) }
        fn through() -> float { deep(Wrapper((1, (1, "a", 2.5)))) }
        fn written() -> int {
            let mut w = Wrapper(("a", 1));
            bump(w);
            bump(w);
            w.0.1
        }
    "# };
    let result =
        "to_string((picked(), totals(), of_a_record(), generic(4, 5), through(), written()))";
    for source in [
        format!("{declarations}{uses}{result}"),
        format!("{uses}{declarations}{result}"),
    ] {
        assert_val_eq!(
            TestSession::new().run(&source),
            string("((1, 2), (6, 6.5), b, 4, 2.5, 3)")
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_function_knows_the_output_of_an_implementation() {
    // The implementation applies whatever the generic is, so its output is known in the
    // function up to that generic, and a part of it can be the result. A literal given for
    // the generic then takes its default, as nothing unknown is left that names it.
    let declarations = indoc! { r#"
        struct Wrapper<T>(T)
        struct Pair<A> { value: (A, int) }
        struct Single<A> { value: A }
        fn inc(x: int) -> int { x + 1 }

        trait Get<Self |-> R> { fn get(x: Self) -> R; }
        impl<T, R> Get for <Self = Wrapper<T> |-> R = R> {
            fn get(x) { x.0.value }
        }
    "# };
    let uses = indoc! { r#"
        fn element<A>(a: A) -> A { get(Wrapper(Pair { value: (a, 1) })).0 }
        fn of_any<A>(a: A) -> A { get(Wrapper(Single { value: (a, 1) })).0 }
        fn field<A>(a: A) -> A { get(Wrapper(Single { value: { inner: a } })).inner }
        fn bound<A>(a: A) -> A {
            let mut pair = get(Wrapper(Pair { value: (a, 1) }));
            pair.1 = pair.1 + 1;
            pair.0
        }
        fn in_a_lambda<A>(a: A) -> A {
            let second = |x| get(Wrapper(Single { value: (x, a) })).1;
            second(1)
        }
        fn applied<A>(a: A) -> int { get(Wrapper(Single { value: (inc, a) })).0(2) }
        fn twice<A>(a: A) -> A {
            get(Wrapper(Single { value: get(Wrapper(Single { value: (a, 2) })) })).0
        }
        fn first<A>(a: A, n: int) -> A {
            if n == 0 {
                get(Wrapper(Pair { value: (a, 1) })).0
            } else {
                second(a, n - 1)
            }
        }
        fn second<A>(a: A, n: int) -> A {
            if n == 0 {
                get(Wrapper(Single { value: (a, 1.5) })).0
            } else {
                third(a, n - 1)
            }
        }
        fn third<A>(a: A, n: int) -> A {
            if n == 0 {
                get(Wrapper(Single { value: { inner: a } })).inner
            } else {
                first(a, n - 1)
            }
        }
    "# };
    let result = indoc! { r#"
        to_string((
            (element(5), element("a")),
            (of_any(5), of_any(1.5)),
            (field(5), field("a")),
            bound(5),
            in_a_lambda(5),
            applied("a"),
            twice(5),
            (first(5, 4), second("a", 5), third(2.5, 6)),
        ))
    "# };
    for source in [
        format!("{declarations}{uses}{result}"),
        format!("{uses}{declarations}{result}"),
    ] {
        assert_val_eq!(
            TestSession::new().run(&source),
            string("((5, a), (5, 1.5), (5, a), 5, 5, 3, 5, (5, a, 2.5))")
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_function_knows_the_output_of_an_implementation_that_reads_an_element() {
    // The implementation reads an element of its type parameter, through the representation
    // of that type, which its head tells: the implementation applies whatever the generic
    // inside is, so its output is known in the function.
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! { r#"
            struct Wrapper<T>(T)
            struct Tagged<A>(A, string)
            fn inc(x: int) -> int { x + 1 }

            trait First<Self |-> R> { fn first(x: Self) -> R; }
            impl<T, R> First for <Self = Wrapper<T> |-> R = R> {
                fn first(x) { x.0.0 }
            }

            fn part<A>(a: A) -> A { first(Wrapper(((a, 1), 2))).0 }
            fn named<A>(a: A) -> A { first(Wrapper(Tagged((a, 1), "t"))).0 }
            fn applied<A>(a: A) -> int { first(Wrapper((inc, a)))(2) }
            fn bound<A>(a: A) -> A {
                let mut pair = first(Wrapper(((a, 1), a)));
                pair.1 = pair.1 + 1;
                pair.0
            }
            fn in_a_lambda<A>(a: A) -> A {
                let pick = |x| first(Wrapper(((a, x), x))).0;
                pick(1)
            }

            to_string((part("p"), named(2.5), applied(true), bound(4), in_a_lambda("l")))
        "# }),
        string("(p, 2.5, 3, 4, l)")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_generic_function_keeps_a_requirement_that_two_implementations_can_answer() {
    // Both implementations can apply to the type of the function, which names its generic:
    // each is tried, with the output that it would give, and neither is kept, so the output
    // stays generic in the function and each use finds its own.
    let wrapper = "struct W<T>(T)\ntrait Get<Self |-> R> { fn get(x: Self) -> R; }\n";
    let of_int = indoc! { r#"
        impl<T, R> Get for <Self = W<(int, T)> |-> R = R> {
            fn get(x) { x.0.1.value }
        }
    "# };
    let of_string = indoc! { r#"
        impl<T, R> Get for <Self = W<(string, T)> |-> R = R> {
            fn get(x) { x.0.1.other }
        }
    "# };
    let uses = indoc! { r#"
        fn written<A>(a: A) { get(W((a, { value: 1, other: "s" }))) }
        fn inferred(a) { get(W((a, { value: 1, other: "s" }))) }
    "# };
    let result = r#"to_string(((written(1), written("a")), (inferred(1), inferred("a"))))"#;
    for source in [
        format!("{wrapper}{of_int}{of_string}{uses}{result}"),
        format!("{wrapper}{of_string}{of_int}{uses}{result}"),
        format!("{uses}{wrapper}{of_int}{of_string}{result}"),
        format!("{uses}{wrapper}{of_string}{of_int}{result}"),
    ] {
        assert_val_eq!(TestSession::new().run(&source), string("((1, s), (1, s))"));
    }
}

fn missing_requirement_of_default_method(source: &str) -> Option<MissingRequirement> {
    let error = TestSession::new().fail_compilation(source).into_inner();
    let CompilationErrorImpl::InvalidTraitDefinition {
        kind:
            InvalidTraitDefinitionKind::InvalidDefaultMethod {
                missing_constraint, ..
            },
        ..
    } = error
    else {
        panic!("unexpected diagnostic: {error:?}")
    };
    missing_constraint
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_default_method_suggests_a_where_clause_that_works() {
    for (header, method, clause) in [
        (
            "trait Tr<Self>",
            "fn go(x: Self) -> Self { x + x }",
            "Self: Num",
        ),
        // Quantifiers follow the method's signature, not the trait's parameters.
        (
            "trait Tr<A, B>",
            "fn go(b: B, a: A) -> B { b + b }",
            "B: Num",
        ),
        (
            "trait Tr<Self |-> Out>",
            "fn go(s: Self, o: Out) -> Out { o + o }",
            "Out: Num",
        ),
        (
            "trait Tr<Self>",
            "fn go(x: Self) -> (Self, Self) { (x, x) }",
            "Self: Value",
        ),
    ] {
        assert_eq!(
            missing_requirement_of_default_method(&format!("{header} {{ {method} }}")),
            Some(MissingRequirement::WhereClause(clause.to_string())),
        );
        TestSession::new().compile(&format!("{header} where {clause} {{ {method} }}"));
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn invalid_default_method_does_not_suggest_a_clause_without_source_syntax() {
    // The output effect of `Other` is the effect variable of the default method.
    assert!(matches!(
        missing_requirement_of_default_method(indoc! {r#"
            trait Other<Self |-> ! F> { fn o(x: Self) -> int ! F; }
            trait Tr<Self |-> ! E> { fn go(x: Self) -> int ! E { o(x) } }
        "#}),
        Some(MissingRequirement::Description(_))
    ));
    // A field has no `where` syntax.
    assert!(matches!(
        missing_requirement_of_default_method("trait Tr<Self> { fn go(x: Self) -> int { x.foo } }"),
        Some(MissingRequirement::Description(_))
    ));
}

/// Two types whose impls of `Show` require one another, `R` having `prerequisites`.
fn show_circle(prerequisites: &str) -> String {
    format!(
        "trait Show<Self> {{ fn show(x: Self) -> string; }}
        trait Tag<Self> {{ fn tag(x: Self) -> int; }}
        struct S(int)
        impl Tag for S {{ fn tag(x) {{ 0 }} }}
        struct L<T>(T)
        struct R<T>(T)
        impl<T> Show for L<T> where R<T>: Show {{ fn show(x: L<T>) -> string {{ \"L\" }} }}
        impl<T> Show for R<T> where {prerequisites} {{
            fn show(x: R<T>) -> string {{ \"R\" }}
        }}\n"
    )
}

fn expect_impl_not_found(session: &mut TestSession, src: &str, trait_name: &str, input: &str) {
    match session.fail_compilation(src).into_inner() {
        CompilationErrorImpl::TraitImplNotFound {
            trait_ref,
            input_tys,
            ..
        } => {
            assert_eq!(trait_ref, trait_name, "{src}");
            assert_eq!(input_tys, [input], "{src}");
        }
        other => panic!("expected no {trait_name} impl for {input}, got {other:?}"),
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impls_of_a_trait_without_outputs_may_require_one_another() {
    let mut session = TestSession::new();
    let src = show_circle("L<T>: Show");
    for (expr, expected) in [
        ("show(L(1))", "L"),
        ("show(R(1))", "R"),
        ("fn f(x) { show(L(x)) } f(true)", "L"),
    ] {
        assert_val_eq!(session.run(&format!("{src}{expr}")), string(expected));
    }
    // The methods of the circle call one another.
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Steps<Self> { fn steps(x: Self) -> int; }
            struct Even<T>(int, T)
            struct Odd<T>(int, T)
            impl<T> Steps for Even<T> where Odd<T>: Steps {
                fn steps(x: Even<T>) -> int {
                    if x.0 == 0 {
                        0
                    } else {
                        let next: Odd<T> = Odd(x.0 - 1, x.1);
                        1 + steps(next)
                    }
                }
            }
            impl<T> Steps for Odd<T> where Even<T>: Steps {
                fn steps(x: Odd<T>) -> int {
                    let next: Even<T> = Even(x.0 - 1, x.1);
                    1 + steps(next)
                }
            }
            steps(Even(4, ()))
        "#}),
        int(4)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_failing_prerequisite_fails_a_circle_of_impls() {
    let mut session = TestSession::new();
    // The failing prerequisite is solved before the one that closes the circle, or after it:
    // asking again for what the circle made wait does not hide the failure.
    for prerequisites in ["T: Tag, L<T>: Show", "L<T>: Show, T: Tag"] {
        let src = show_circle(prerequisites);
        assert_val_eq!(session.run(&format!("{src}show(L(S(1)))")), string("L"));
        assert_val_eq!(session.run(&format!("{src}show(R(S(1)))")), string("R"));
        expect_impl_not_found(
            &mut session,
            &format!("{src}show(L(1))"),
            "Show",
            "Self = L<int>",
        );
        expect_impl_not_found(
            &mut session,
            &format!("{src}show(R(1))"),
            "Show",
            "Self = R<int>",
        );
    }
    // Also for a trait without methods, which has no evidence to build.
    let src = indoc! {r#"
        trait Mark<Self> {}
        trait Tag<Self> { fn tag(x: Self) -> int; }
        struct S(int)
        impl Tag for S { fn tag(x) { 0 } }
        struct L<T>(T)
        struct R<T>(T)
        impl<T> Mark for L<T> where R<T>: Mark {}
        impl<T> Mark for R<T> where T: Tag, L<T>: Mark {}
        fn need<T>(x: T) -> int where T: Mark { 1 }
    "#};
    assert_val_eq!(session.run(&format!("{src}need(L(S(1)))")), int(1));
    expect_impl_not_found(
        &mut session,
        &format!("{src}need(L(1))"),
        "Mark",
        "Self = L<int>",
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impls_of_a_trait_with_outputs_may_not_require_one_another() {
    // The circle would have to give the outputs that it needs.
    let mut session = TestSession::new();
    expect_impl_not_found(
        &mut session,
        indoc! {r#"
            trait Conv<Self |-> Out> { fn conv(x: Self) -> Out; }
            struct L<T>(T)
            struct R<T>(T)
            impl<T> Conv for <Self = L<T> |-> Out = int> where R<T>: Conv<Out = int> {
                fn conv(x: L<T>) -> int { 1 }
            }
            impl<T> Conv for <Self = R<T> |-> Out = int> where L<T>: Conv<Out = int> {
                fn conv(x: R<T>) -> int { 2 }
            }
            conv(L(1))
        "#},
        "Conv",
        "Self = L<int>",
    );
}

/// Requesting the application with outputs first, or the one without, must not change the
/// outcome: the first request would otherwise decide for the second.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_through_a_trait_with_outputs_holds_in_no_order() {
    let src = indoc! {r#"
        trait Show<Self> { fn show(x: Self) -> int; }
        trait Conv<Self |-> Out> { fn conv(x: Self) -> Out; }
        struct L<T>(T)
        struct R<T>(T)
        impl<T> Show for L<T> where R<T>: Conv<Out = int> { fn show(x: L<T>) -> int { 1 } }
        impl<T> Conv for <Self = R<T> |-> Out = int> where L<T>: Show {
            fn conv(x: R<T>) -> int { 2 }
        }
    "#};
    for expr in [
        "show(L(1))",
        "conv(R(1))",
        "show(L(1)) + conv(R(1))",
        "conv(R(1)) + show(L(1))",
    ] {
        let mut session = TestSession::new();
        let error = session
            .fail_compilation(&format!("{src}{expr}"))
            .into_inner();
        assert!(
            matches!(error, CompilationErrorImpl::TraitImplNotFound { .. }),
            "{expr}: {error:?}"
        );
    }
}

/// A selection kept while the circle it rests on was still open holds elsewhere only if the path
/// back to that circle may close one: otherwise the order of the fields would decide.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_kept_selection_does_not_hide_a_longer_circle_through_outputs() {
    let src = |fields: [&str; 2]| {
        format!(
            "trait Conv<Self |-> Out> {{ fn conv(x: Self) -> Out; }}
            struct B<T>(T, () -> int)
            struct C<T>(T, () -> int)
            struct D<T>(T)
            struct A<T> {{ {0}: B<T>, {1}: C<T> }}
            impl<T> Serialize for B<T> where A<T>: Serialize {{
                fn serialize(x: B<T>) -> DataValue {{ serialize(2) }}
            }}
            impl<T> Serialize for C<T> where D<T>: Conv<Out = int> {{
                fn serialize(x: C<T>) -> DataValue {{ serialize(3) }}
            }}
            impl<T> Conv for <Self = D<T> |-> Out = int> where B<T>: Serialize {{
                fn conv(x: D<T>) -> int {{ 5 }}
            }}
            fn cb() -> int {{ 0 }}
            ",
            fields[0], fields[1]
        )
    };
    for (fields, expr) in [
        (["b", "c"], "serialize(A { b: B(1, cb), c: C(1, cb) })"),
        (["b", "a"], "serialize(A { b: B(1, cb), a: C(1, cb) })"),
        (["b", "c"], "conv(D(1))"),
    ] {
        let mut session = TestSession::new();
        let error = session
            .fail_compilation(&format!("{}{expr}", src(fields)))
            .into_inner();
        assert!(
            matches!(error, CompilationErrorImpl::TraitImplNotFound { .. }),
            "{expr}: {error:?}"
        );
    }
}

/// Which impl serves an application, and whether it holds, does not depend on which call is
/// compiled first: here the circle through `Conv` is rejected in both orders.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_through_outputs_is_rejected_whichever_call_comes_first() {
    let src = indoc! {r#"
        trait Conv<Self |-> Out> { fn conv(x: Self) -> Out; }
        struct B<T>(T)
        struct C<T>(T, () -> int)
        struct D<T>(T)
        struct A<T> { b: B<T>, c: C<T> }
        impl<T> Serialize for B<T> where A<T>: Serialize {
            fn serialize(x: B<T>) -> DataValue { serialize(2) }
        }
        impl<T> Serialize for C<T> where D<T>: Conv<Out = int> {
            fn serialize(x: C<T>) -> DataValue { serialize(3) }
        }
        impl<T> Conv for <Self = D<T> |-> Out = int> where B<T>: Serialize {
            fn conv(x: D<T>) -> int { 5 }
        }
        fn cb() -> int { 0 }
    "#};
    for expr in [
        "(serialize(A { b: B(1), c: C(1, cb) }), serialize(B(1)))",
        "(serialize(B(1)), serialize(A { b: B(1), c: C(1, cb) }))",
    ] {
        let mut session = TestSession::new();
        let error = session
            .fail_compilation(&format!("{src}{expr}"))
            .into_inner();
        assert!(
            matches!(error, CompilationErrorImpl::TraitImplNotFound { .. }),
            "{expr}: {error:?}"
        );
    }
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_impls_may_have_prerequisites_with_outputs_outside_it() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Show<Self> { fn show(x: Self) -> int; }
            trait Conv<Self |-> Out> { fn conv(x: Self) -> Out; }
            impl Conv for <Self = int |-> Out = int> { fn conv(x: int) -> int { x } }
            struct L<T>(T)
            struct R<T>(T)
            impl<T> Show for L<T> where T: Conv<Out = int>, R<T>: Show {
                fn show(x: L<T>) -> int { conv(x.0) }
            }
            impl<T> Show for R<T> where L<T>: Show { fn show(x: R<T>) -> int { 2 } }
            show(L(1)) + show(R(3))
        "#}),
        int(3)
    );
}

/// A derived default is built from its payload's before it exists: one that needs itself is a
/// cycle, even in a function that is never called.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_derived_default_that_needs_itself_is_a_cycle() {
    let mut session = TestSession::new();
    let error = session
        .fail_compilation(indoc! {r#"
            enum Tree { Leaf, #[default] Node(Tree) }
            fn f() -> Tree { default() }
            1
        "#})
        .into_inner();
    assert!(
        matches!(error, CompilationErrorImpl::TraitSolverCycleDetected { .. }),
        "{error:?}"
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_impls_through_a_derived_impl_keeps_associated_constants() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Show<Self> { const C: int; fn show(x: Self) -> int; }
            struct W<T>(T)
            struct M<T>(T)
            struct D<T> { m: M<T> }
            impl<T> Show for W<T> where D<T>: Serialize, T: Serialize {
                const C = 3;
                fn show(x: W<T>) -> int { 4 }
            }
            impl<T> Serialize for M<T> where W<T>: Show, T: Serialize {
                fn serialize(x: M<T>) -> DataValue { serialize(x.0) }
            }
            show(W(1)) + Show::<W<int>>::C
                + if serialize(D { m: M(5) }) == serialize({ m: 5 }) { 0 } else { 100 }
        "#}),
        int(7)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impls_requiring_one_another_give_their_parents() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Named<Self> { fn name(x: Self) -> string; }
            trait Show<Self>: Named<Self> { fn show(x: Self) -> string; }
            struct L<T>(T)
            struct R<T>(T)
            impl<T> Named for L<T> { fn name(x: L<T>) -> string { "l" } }
            impl<T> Named for R<T> { fn name(x: R<T>) -> string { "r" } }
            impl<T> Show for L<T> where R<T>: Show { fn show(x: L<T>) -> string { "L" } }
            impl<T> Show for R<T> where L<T>: Show { fn show(x: R<T>) -> string { "R" } }
            fn both<T>(x: T) -> string where T: Show {
                let named = name(x);
                let shown = show(x);
                f"{named}{shown}"
            }
            let left = both(L(1));
            let right = both(R(1));
            f"{left} {right}"
        "#}),
        string("lL rR")
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_impls_may_pass_through_a_derived_value() {
    // `Show` of `W<D>` needs `Value` of `D`, which is derived from the custom `Value` of
    // `M<W<D>>`, which needs `Show` of `W<D>`.
    let mut session = TestSession::new();
    session.allow_unsafe();
    assert_val_eq!(
        session.run(indoc! {r#"
            trait Show<Self> { fn show(x: Self) -> string; }
            struct W<T>(T)
            struct M<T>(T)
            enum D { Leaf, Node([M<W<D>>]) }
            impl<T> Value for M<T> where T: Value, T: Show {
                fn eq(x: M<T>, y: M<T>) -> bool { true }
                fn to_string(x: M<T>) -> string { show(x.0) }
                fn hash(x: M<T>, state: &mut hasher) {}
                fn clone(x: M<T>) -> M<T> { M(x.0) }
                fn drop(x: &mut M<T>) {}
            }
            impl<T> Show for W<T> where T: Value { fn show(x: W<T>) -> string { to_string(x.0) } }
            show(W(Node([M(W(Leaf))])))
        "#}),
        string("Node ([Leaf])")
    );
}

/// Each type has its own impl, whichever is asked for first: none is replaced by a derived one
/// because it was asked for while the other was being selected.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn impls_requiring_one_another_are_not_replaced_by_derived_ones() {
    let impls = indoc! {r#"
        struct L<T>(T)
        struct R<T>(T)
        impl<T> Serialize for L<T> where R<T>: Serialize, T: Serialize {
            fn serialize(x: L<T>) -> DataValue { serialize(1) }
        }
        impl<T> Serialize for R<T> where L<T>: Serialize, T: Serialize {
            fn serialize(x: R<T>) -> DataValue { serialize(2) }
        }
    "#};
    for uses in [
        "serialize(L(0)) == serialize(1) and serialize(R(0)) == serialize(2)",
        "serialize(R(0)) == serialize(2) and serialize(L(0)) == serialize(1)",
    ] {
        let mut session = TestSession::new();
        assert_val_eq!(session.run(&format!("{impls}{uses}")), bool(true), "{uses}");
    }
}

/// The derived impl of `D` asks for the impl of `L` while that one is being selected.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_circle_of_impls_may_pass_through_a_derived_impl() {
    let mut session = TestSession::new();
    assert_val_eq!(
        session.run(indoc! {r#"
            struct L<T>(T)
            struct D<T> { l: L<T> }
            impl<T> Serialize for L<T> where D<T>: Serialize, T: Serialize {
                fn serialize(x: L<T>) -> DataValue { serialize(x.0) }
            }
            struct Plain { l: int }
            serialize(L(1)) == serialize(1)
                and serialize(D { l: L(2) }) == serialize(Plain { l: 2 })
        "#}),
        bool(true)
    );
}

#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn a_definition_does_not_build_a_circle_of_impls_for_generic_types() {
    let src = show_circle("L<T>: Show");
    // The requirement is left to the callers, which know the types.
    for f in [
        "fn f(x) { show(L(x)) }",
        "fn f<T>(x: T) -> string where .. { show(L(x)) }",
        "fn f<T>(x: T) -> string where L<T>: Show { show(L(x)) }",
    ] {
        let mut session = TestSession::new();
        assert_val_eq!(session.run(&format!("{src}{f} f(1)")), string("L"));
    }
    // The definition has to build the evidence itself, for any `T`.
    let mut session = TestSession::new();
    assert!(matches!(
        session
            .fail_compilation(&format!(
                "{src}fn f<T>(x: T) -> string where nothing {{ show(L(x)) }}"
            ))
            .into_inner(),
        CompilationErrorImpl::UndeclaredRequirement { .. }
    ));
    assert!(matches!(
        session
            .fail_compilation(&format!("{src}pub fn f(x) {{ show(L(x)) }}"))
            .into_inner(),
        CompilationErrorImpl::PrivateRequirementInPublicContract { .. }
    ));
}

/// Each level solves its prerequisite once: solving it again per level doubles the work.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_prerequisites_are_solved_once() {
    const DEPTH: usize = 24;
    let mut session = TestSession::new();
    let nested = "W(".repeat(DEPTH) + "1" + &")".repeat(DEPTH);
    let src = format!(
        "trait Show<Self> {{ fn show(x: Self) -> string; }}
        impl Show for int {{ fn show(x: int) -> string {{ \"int\" }} }}
        struct W<T>(T)
        impl<T> Show for W<T> where T: Show {{ fn show(x: W<T>) -> string {{ show(x.0) }} }}
        show({nested})"
    );
    assert_val_eq!(session.run(&src), string("int"));

    // A circle of as many impls.
    let mut src = String::from("trait Show<Self> { fn show(x: Self) -> string; }\n");
    for i in 0..DEPTH {
        let next = (i + 1) % DEPTH;
        src += &format!(
            "struct A{i}<T>(T)
            impl<T> Show for A{i}<T> where A{next}<T>: Show {{
                fn show(x: A{i}<T>) -> string {{ \"A{i}\" }}
            }}\n"
        );
    }
    assert_val_eq!(session.run(&(src + "show(A0(1))")), string("A0"));
}

/// So do nested applications of a trait with outputs, when inferring types as when building
/// dictionaries.
#[test]
#[cfg_attr(target_arch = "wasm32", wasm_bindgen_test)]
fn nested_applications_with_outputs_are_solved_once() {
    const DEPTH: usize = 24;
    let mut session = TestSession::new();
    let nested = "W(".repeat(DEPTH) + "1" + &")".repeat(DEPTH);
    let src = format!(
        "trait Conv<Self |-> Out> {{ fn conv(x: Self) -> Out; }}
        impl Conv for <Self = int |-> Out = int> {{ fn conv(x: int) -> int {{ x }} }}
        struct W<T>(T)
        impl<T, O> Conv for <Self = W<T> |-> Out = W<O>> where T: Conv<Out = O> {{
            fn conv(x: W<T>) -> W<O> {{ W(conv(x.0)) }}
        }}
        let converted = conv({nested});
        1"
    );
    assert_val_eq!(session.run(&src), int(1));

    // A lazy chain of iterator adaptors, each a type around the one before.
    let adaptors = " |> skip(1) |> take(100)".repeat(4);
    let src = format!(
        "fn f(values: [int]) -> [int] {{ values |> iter(){adaptors} |> collect() }}
        f([1, 2, 3, 4, 5, 6])"
    );
    assert_val_eq!(session.run(&src), int_a![5, 6]);
}
