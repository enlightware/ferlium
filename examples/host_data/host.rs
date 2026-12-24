// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::cell::Cell;

use ferlium::{
    CompilerSession, Path,
    hir::{
        function::Function,
        native_functions::{
            NativeAddressorMut, NativeAddressorRef, NativeDropFn, NativeFn0, NativeFnRM,
            NativeFnRR, NativeOutFn0, NativeOutFnR,
        },
        value::{LiteralValue, NativeValueType},
    },
    module::Module,
    std::{core_traits_names::VALUE_TRAIT_NAME, hash::Hasher, string::String},
    types::{
        effects::{PrimitiveEffect, effect, no_effects},
        r#type::Type,
    },
};

// One label at a stable address for the entire run. Only the host sees the mark.
thread_local! {
    pub static TEXT: Cell<String> = Cell::default();
    pub static HOLDERS: Cell<usize> = const { Cell::new(0) };
    pub static CHANGES: Cell<usize> = const { Cell::new(0) };
}

#[derive(Debug)]
struct Guard(*mut String);
impl NativeValueType for Guard {}

fn acquire() -> Guard {
    Guard::hold(TEXT.with(Cell::as_ptr))
}

impl Guard {
    fn hold(text: *mut String) -> Self {
        HOLDERS.set(HOLDERS.get() + 1);
        Self(text)
    }
}

impl Clone for Guard {
    fn clone(&self) -> Self {
        Self::hold(self.0)
    }
}

fn release(_: Guard) {
    HOLDERS.set(HOLDERS.get() - 1);
}

// A poisoned run can skip Value::drop. Discard the whole run's marks after it stops.
pub fn revoke() {
    HOLDERS.set(0);
}

fn read(guard: &Guard) -> *const String {
    guard.0
}

fn write(guard: &mut Guard) -> *mut String {
    guard.0
}

/// # Safety
/// Run only trusted scripts. If they write, all accesses must go through one label's
/// projection. Run synchronously on this thread, with no host access to the text
/// during the run. No guards may escape.
pub unsafe fn register(session: &mut CompilerSession) {
    let path = Path::single_str("host");
    let mut module = Module::new(session.modules().next_id(), path.clone());
    module.add_native_type::<Guard>("Guard", "Holds the label in use.");
    let value = session
        .std_module()
        .get_trait_id_str(VALUE_TRAIT_NAME)
        .unwrap();
    module.add_concrete_impl_for_trait_def_no_locals(
        value,
        session.std_module().trait_def(value),
        [Type::primitive::<Guard>()],
        [],
        [
            LiteralValue::new_native(size_of::<Guard>() as isize),
            LiteralValue::new_native(align_of::<Guard>() as isize),
        ],
        [
            // All guards refer to the same label, regardless of the holder count.
            Box::new(NativeFnRR::from_rust(|_: &Guard, _: &Guard| true)) as Function,
            Box::new(NativeOutFnR::from_rust(|_: &Guard| String::new("Label"))),
            Box::new(NativeFnRM::from_rust(|_: &Guard, h: &mut Hasher| {
                h.write_u8(0)
            })),
            Box::new(NativeOutFnR::from_rust(Guard::clone)),
            // SAFETY: registered only as Value::drop for Guard.
            Box::new(unsafe { NativeDropFn::from_rust(release) }),
        ],
    );
    module.add_function(
        "acquire".into(),
        NativeOutFn0::from_rust(acquire).description(
            [],
            "Mark the label in use.",
            effect(PrimitiveEffect::Read),
        ),
    );
    module.add_function(
        "changed".into(),
        NativeFn0::from_rust(|| CHANGES.set(CHANGES.get() + 1)).description(
            [],
            "Notify the host after editing.",
            effect(PrimitiveEffect::Write),
        ),
    );
    // SAFETY: the label outlives every guard. The single root gives exclusive access
    // for writes, and any replacement string is valid.
    unsafe {
        module.add_native_member(
            "text".into(),
            Some(NativeAddressorRef::from_rust(read).description(["self"], "", no_effects())),
            Some(NativeAddressorMut::from_rust(write).description(["self"], "", no_effects())),
        );
    }
    session.register_module(path, module);
}
