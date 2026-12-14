// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use crate::{
    CompilationCapabilities, LintLevel, LintLevels, Modules, add_code_to_module_with_capabilities,
    check_extended_module_coherence,
    format::FormatWithData,
    module::{Module, ModuleId},
    parser::location::SourceTable,
};

macro_rules! prelude {
    ($name:literal) => {
        ($name, include_str!(concat!("prelude/", $name)))
    };
}

fn add_chunks(
    mut to: Module,
    source_table: &mut SourceTable,
    module_id: ModuleId,
    chunks: impl IntoIterator<Item = (&'static str, &'static str)>,
    failure_context: &str,
) -> Module {
    let other_modules = Modules::default();
    let capabilities = CompilationCapabilities {
        allow_experimental: true,
        ..CompilationCapabilities::default()
    };
    for (name, code) in chunks {
        to = add_code_to_module_with_capabilities(
            name,
            code,
            to,
            module_id,
            &other_modules,
            source_table,
            capabilities,
            LintLevels {
                capitalization: LintLevel::Deny,
                discarded_call_result: LintLevel::Deny,
            },
        )
        .unwrap_or_else(|e| {
            panic!(
                "Failed to {failure_context}: {}",
                FormatWithData::new(&e, source_table)
            )
        });
    }
    to
}

pub fn declare_traits(to: Module, source_table: &mut SourceTable, module_id: ModuleId) -> Module {
    add_chunks(
        to,
        source_table,
        module_id,
        [prelude!("core_traits.fer")],
        "declare traits to module",
    )
}

pub fn add_ferlium_core(to: Module, source_table: &mut SourceTable, module_id: ModuleId) -> Module {
    // The prelude code is split into multiple files to allow dependencies between
    // trait implementations while keeping std construction as one ordered step.
    add_chunks(
        to,
        source_table,
        module_id,
        [
            // Comparison operators are needed by the array primitives below.
            prelude!("comparison.fer"),
            // Compiler controls are ordinary source functions with identities recognized later.
            prelude!("compiler_controls.fer"),
            // Defines the array type and primitives used by array indexing.
            // The compiler depends on array being the first type def in std (index 0).
            prelude!("array_type.fer"),
            // Core trait implementations.
            prelude!("core_impls.fer"),
            // Defines the Ferlium Array implementation.
            prelude!("array.fer"),
            // These functions depend on array iterator being available.
            prelude!("core_impls_dependent.fer"),
            // HashSet and HashMap are ordinary collection types; serde impls are loaded later.
            prelude!("hash_collections.fer"),
            // DataValue is the serialization data model; native serde registration follows it.
            prelude!("data_value.fer"),
        ],
        "add Ferlium core to module",
    )
}

pub fn add_ferlium_serialization_prelude(
    to: Module,
    source_table: &mut SourceTable,
    module_id: ModuleId,
) -> Module {
    let codes = [
        // Defines serialize/deserialize, which the JSON wrappers below use.
        prelude!("serde_impl.fer"),
        // JSON defines shared lexical helpers used by data text below.
        prelude!("json.fer"),
        prelude!("data_text.fer"),
    ];
    let std = add_chunks(
        to,
        source_table,
        module_id,
        codes,
        "add serialization prelude to module",
    );
    // This is the last source added to std.
    check_extended_module_coherence(&std, &Modules::default()).unwrap_or_else(|e| {
        panic!(
            "Std impls are not coherent: {}",
            FormatWithData::new(&e, source_table)
        )
    });
    std
}
