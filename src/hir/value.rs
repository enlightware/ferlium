// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    any::Any,
    fmt::{self, Display},
    hash::Hash,
    mem::{self, ManuallyDrop},
};

use dyn_clone::DynClone;
use dyn_eq::DynEq;
use dyn_hash::DynHash;
use enum_as_inner::EnumAsInner;
use ustr::Ustr;

use crate::{
    FxHashSet,
    containers::{B, IntoSVec2, SVec2, b},
    format::{
        FormatWith, write_identifier, write_with_separator, write_with_separator_and_format_fn,
    },
    hir::function::NativeTrivialCopy,
    module::{FunctionId, ModuleEnv, SubscriptId, TraitDictionaryId},
    std::string::{StaticStr, String as NativeString},
    types::r#type::{Type, TypeKind},
};

// Support for primitive values

/// Native types implement this when they need a Rust-side literal/string representation.
pub trait NativeDisplay {
    /// Format the native value, without type information.
    fn fmt_repr(&self, f: &mut fmt::Formatter) -> fmt::Result;

    /// Format the native value when converted to a string.
    fn fmt_in_to_string(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.fmt_repr(f)
    }
}

impl NativeDisplay for () {
    fn fmt_repr(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "()")
    }
}

pub trait NativeValueType: Any + fmt::Debug + 'static {}

impl<T: Any + fmt::Debug + NativeDisplay + 'static> NativeValueType for T {}

pub trait NativeValue: NativeValueType {
    fn as_any(&self) -> &dyn Any;
    fn as_mut_any(&mut self) -> &mut dyn Any;
    fn into_any(self: B<Self>) -> B<dyn Any>;
    /// Move the host value into matching, aligned, uninitialized ABI storage.
    ///
    /// # Safety
    /// `output` must have the layout of the concrete value and exclusive write access.
    unsafe fn move_to(self: B<Self>, output: *mut u8);
}

impl<T: NativeValueType> NativeValue for T {
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn as_mut_any(&mut self) -> &mut dyn Any {
        self
    }

    fn into_any(self: B<Self>) -> B<dyn Any> {
        self
    }

    unsafe fn move_to(self: B<Self>, output: *mut u8) {
        // SAFETY: the caller provides matching uninitialized storage; moving out frees only Box.
        unsafe { output.cast::<T>().write(*self) };
    }
}

/// A native value that can be hashed and compared for equality.
/// This is required for values to be used as literal values in patterns, etc.
pub trait LiteralNativeValue:
    Any + fmt::Debug + DynClone + DynEq + DynHash + NativeDisplay + 'static
{
    fn as_any(&self) -> &dyn Any;
    fn native_type(&self) -> Type;
    fn matches_native_value(&self, value: &dyn NativeValue) -> Option<bool>;
    fn into_native_value(self: B<Self>) -> B<dyn NativeValue>;
}

impl<T: NativeValue + NativeTrivialCopy + Hash + Eq + NativeDisplay> LiteralNativeValue for T {
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn native_type(&self) -> Type {
        Type::primitive::<T>()
    }

    fn matches_native_value(&self, value: &dyn NativeValue) -> Option<bool> {
        value
            .as_any()
            .downcast_ref::<T>()
            .map(|value| self == value)
    }

    fn into_native_value(self: B<Self>) -> B<dyn NativeValue> {
        self
    }
}

dyn_clone::clone_trait_object!(LiteralNativeValue);
dyn_eq::eq_trait_object!(LiteralNativeValue);
dyn_hash::hash_trait_object!(LiteralNativeValue);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompoundValueType {
    Tuple,
    Record(B<SVec2<Ustr>>),
}

/// Hidden constraint evidence captured by first-class capabilities.
///
/// Typeclass constraints are represented as dictionaries. Projection
/// constraints are represented as first-class subscript capabilities.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HiddenEvidenceArgValue {
    TraitDictionary(ClosedTraitDictionary),
    Subscript(B<SubscriptValue>),
    VariantPayloadStorage(VariantPayloadStorage),
}

/// Runtime evidence for one instantiated trait application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedTraitDictionary {
    pub definition: TraitDictionaryId,
    pub captures: Vec<HiddenEvidenceArgValue>,
}

impl ClosedTraitDictionary {
    pub fn bare(definition: TraitDictionaryId) -> Self {
        Self {
            definition,
            captures: Vec::new(),
        }
    }
}

/// Whether a variant case payload occurs directly in its union slot or through an owning pointer
/// in the canonical Ferlium ABI.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VariantPayloadStorage {
    Inline,
    Indirect,
}

impl VariantPayloadStorage {
    /// The high bit of a concrete ABI tag distinguishes an owning indirect payload from an inline
    /// union payload. The remaining 31 bits are the session-local symbolic tag identity.
    pub(crate) const INDIRECT_TAG_BIT: u32 = 1 << 31;

    pub(crate) fn is_indirect(self) -> bool {
        matches!(self, Self::Indirect)
    }

    pub(crate) fn from_indirect(indirect: bool) -> Self {
        if indirect {
            Self::Indirect
        } else {
            Self::Inline
        }
    }

    pub(crate) fn encode_tag_id(self, tag_id: u32) -> u32 {
        assert_eq!(
            tag_id & Self::INDIRECT_TAG_BIT,
            0,
            "variant tag identity exceeds the 31-bit ABI space"
        );
        tag_id
            | if self.is_indirect() {
                Self::INDIRECT_TAG_BIT
            } else {
                0
            }
    }

    pub(crate) fn decode_tag(raw_tag: u32) -> (u32, Self) {
        (
            raw_tag & !Self::INDIRECT_TAG_BIT,
            Self::from_indirect(raw_tag & Self::INDIRECT_TAG_BIT != 0),
        )
    }
}

/// Runtime representation of a first-class function.
///
/// Function values carry a code identity plus two hidden argument groups:
/// constraint evidence captured while instantiating generic functions, and the
/// owned source-level closure environment. Only the closure environment is
/// managed by `Value::clone`/`Value::drop`; hidden evidence arguments are not
/// Ferlium values.
#[derive(Debug)]
pub struct FunctionValue {
    pub function: FunctionId,
    /// Hidden dictionary/evidence arguments supplied separately from value arguments.
    pub hidden_args: Vec<HiddenEvidenceArgValue>,
    /// Owned source-level closure environment, stored as a tuple value.
    pub closure_env: Value,
    pub closure_env_len: usize,
    /// Runtime `Value` dictionary metadata for cloning/dropping `closure_env`.
    /// `None` means `closure_env_len == 0`.
    pub closure_env_value_dictionary: Option<ClosedTraitDictionary>,
}

impl FunctionValue {
    pub fn bare(function: FunctionId) -> Self {
        Self {
            function,
            hidden_args: Vec::new(),
            closure_env: Value::uninit(),
            closure_env_len: 0,
            closure_env_value_dictionary: None,
        }
    }

    pub fn closure(
        function: FunctionId,
        hidden_args: Vec<HiddenEvidenceArgValue>,
        captures: Vec<Value>,
        closure_env_value_dictionary: Option<ClosedTraitDictionary>,
    ) -> Self {
        let closure_env_len = captures.len();
        debug_assert_eq!(closure_env_value_dictionary.is_some(), closure_env_len > 0);
        Self {
            function,
            hidden_args,
            closure_env: if captures.is_empty() {
                Value::uninit()
            } else {
                Value::tuple(captures)
            },
            closure_env_len,
            closure_env_value_dictionary,
        }
    }

    pub fn closure_env_values(&self) -> &[Value] {
        if self.closure_env_len == 0 {
            &[]
        } else {
            self.closure_env.as_tuple().unwrap()
        }
    }
}

/// Runtime representation of a first-class subscript capability.
///
/// Subscript values carry implementation identity plus captured hidden evidence.
/// Receiver and index/application arguments belong to subscript application,
/// not to the value itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscriptValue {
    pub subscript: SubscriptId,
    /// Hidden dictionary/evidence arguments supplied separately from value arguments.
    /// Generic structural projection uses this to capture generated subscript evidence.
    pub hidden_args: Vec<HiddenEvidenceArgValue>,
}

impl SubscriptValue {
    pub fn bare(subscript: SubscriptId) -> Self {
        Self {
            subscript,
            hidden_args: Vec::new(),
        }
    }
}

/// A value in the system.
///
/// Runtime duplication must go through generated Ferlium `Value::clone`
/// dispatch, while literals use [`LiteralValue`] and are converted into fresh
/// runtime values when evaluated.
#[derive(Debug)]
pub enum Value {
    /// Internal uninitialized storage used while `Value::clone` writes into a target.
    Uninit,
    /// A native value, a pointer to the underlying Rust value
    Native(ManuallyDrop<B<dyn NativeValue>>),
    /// A variant with its canonical payload-storage mode.
    ///
    /// The interpreter always keeps a present payload in a Rust `Box<Value>` for ownership and
    /// recursive-Rust-type reasons. `storage` instead describes the Ferlium ABI representation:
    /// whether the case payload occurs inline or through an owning indirection. It remains present
    /// while MIR builds an uninitialized shell and fills its payload in place.
    Variant {
        tag: Ustr,
        storage: VariantPayloadStorage,
        payload: Option<ManuallyDrop<B<Value>>>,
    },
    /// A tuple of values, or the data of a record
    Tuple(ManuallyDrop<B<SVec2<Value>>>),
    /// A first-class function
    Function(ManuallyDrop<B<FunctionValue>>),
    /// A first-class subscript capability
    Subscript(ManuallyDrop<B<SubscriptValue>>),
}

/// A shared read of either a boxed value or a native member. This never owns storage.
#[derive(Clone, Copy, Debug)]
pub enum ValueRef<'a> {
    Boxed(&'a Value),
    Native(&'a dyn NativeValue),
}

impl<'a> From<&'a Value> for ValueRef<'a> {
    fn from(value: &'a Value) -> Self {
        Self::Boxed(value)
    }
}

impl<'a> ValueRef<'a> {
    pub fn as_boxed(self) -> Option<&'a Value> {
        match self {
            Self::Boxed(value) => Some(value),
            Self::Native(_) => None,
        }
    }

    pub fn as_native(self) -> Option<&'a dyn NativeValue> {
        match self {
            Self::Boxed(Value::Native(value)) => Some(value.as_ref()),
            Self::Native(value) => Some(value),
            Self::Boxed(_) => None,
        }
    }

    pub fn as_primitive_ty<T: 'static>(self) -> Option<&'a T> {
        self.as_native()?.as_any().downcast_ref()
    }

    pub fn is_uninit(self) -> bool {
        matches!(self, Self::Boxed(Value::Uninit))
    }
}

impl Value {
    pub fn uninit() -> Self {
        Self::Uninit
    }

    pub fn unit() -> Self {
        Self::native::<()>(())
    }

    pub fn is_unit(&self) -> bool {
        self.as_primitive_ty::<()>().is_some()
    }

    pub fn native<T: NativeValue + 'static>(value: T) -> Self {
        Self::Native(ManuallyDrop::new(b(value)))
    }

    pub fn native_box(value: B<dyn NativeValue>) -> Self {
        Self::Native(ManuallyDrop::new(value))
    }

    pub fn tuple_variant(tag: Ustr, values: impl IntoSVec2<Value>) -> Self {
        Self::raw_variant(tag, Self::tuple(values))
    }

    /// Construct a non-recursive variant payload.
    ///
    /// Native bindings use this helper for their statically known non-recursive result types.
    /// Compiler-evaluated variant nodes use [`Self::variant_with_storage`] instead.
    pub fn raw_variant(tag: Ustr, value: Value) -> Self {
        Self::variant_with_storage(tag, VariantPayloadStorage::Inline, value)
    }

    pub fn variant_with_storage(tag: Ustr, storage: VariantPayloadStorage, value: Value) -> Self {
        Self::Variant {
            tag,
            storage,
            payload: Some(ManuallyDrop::new(b(value))),
        }
    }

    /// A variant case carrying nothing, which allocates nothing.
    pub fn unit_variant(tag: Ustr) -> Self {
        Self::Variant {
            tag,
            storage: VariantPayloadStorage::Inline,
            payload: None,
        }
    }

    /// Construct the uninitialized shell used by MIR's in-place variant construction.
    pub(crate) fn variant_shell(tag: Ustr, storage: VariantPayloadStorage) -> Self {
        Self::Variant {
            tag,
            storage,
            payload: None,
        }
    }

    pub fn tuple(values: impl IntoSVec2<Value>) -> Self {
        Self::Tuple(ManuallyDrop::new(b(values.into_svec2())))
    }

    pub fn empty_tuple() -> Self {
        Self::tuple(Vec::<Value>::new())
    }

    pub fn function(function: FunctionId) -> Self {
        Self::function_value(FunctionValue::bare(function))
    }

    pub fn function_value(function: FunctionValue) -> Self {
        Self::Function(ManuallyDrop::new(b(function)))
    }

    pub fn subscript(subscript: SubscriptId) -> Self {
        Self::subscript_value(SubscriptValue::bare(subscript))
    }

    pub fn subscript_value(subscript: SubscriptValue) -> Self {
        Self::Subscript(ManuallyDrop::new(b(subscript)))
    }

    pub fn is_tuple(&self) -> bool {
        matches!(self, Self::Tuple(_))
    }

    pub fn as_native(&self) -> Option<&B<dyn NativeValue>> {
        match self {
            Self::Native(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_native_mut(&mut self) -> Option<&mut B<dyn NativeValue>> {
        match self {
            Self::Native(value) => Some(value),
            _ => None,
        }
    }

    pub fn into_native(self) -> Option<B<dyn NativeValue>> {
        match self {
            Self::Native(value) => Some(ManuallyDrop::into_inner(value)),
            _ => None,
        }
    }

    /// This variant's tag, if it is one.
    pub fn variant_tag(&self) -> Option<Ustr> {
        match self {
            Self::Variant { tag, .. } => Some(*tag),
            _ => None,
        }
    }

    /// This variant's canonical Ferlium ABI payload-storage mode, if it is a variant.
    pub fn variant_payload_storage(&self) -> Option<VariantPayloadStorage> {
        match self {
            Self::Variant { storage, .. } => Some(*storage),
            _ => None,
        }
    }

    /// This variant's payload, absent when the case carries nothing.
    pub fn variant_payload(&self) -> Option<&Value> {
        match self {
            Self::Variant { payload, .. } => payload.as_deref().map(|payload| &**payload),
            _ => None,
        }
    }

    /// This variant's payload slot for writing, materialized if the case had none.
    ///
    /// A payload-free case stores no slot, so a first write has to create one — which is what the
    /// MIR emitter does when it fills a freshly built variant shell.
    pub fn variant_payload_mut(&mut self) -> Option<&mut Value> {
        match self {
            Self::Variant { payload, .. } => {
                let payload = payload.get_or_insert_with(|| ManuallyDrop::new(b(Value::Uninit)));
                Some(&mut **payload)
            }
            _ => None,
        }
    }

    /// This variant's tag and payload, consuming it.
    pub fn into_variant(self) -> Option<(Ustr, VariantPayloadStorage, Option<Value>)> {
        match self {
            Self::Variant {
                tag,
                storage,
                payload,
            } => Some((
                tag,
                storage,
                payload.map(|payload| *ManuallyDrop::into_inner(payload)),
            )),
            _ => None,
        }
    }

    pub fn as_tuple(&self) -> Option<&B<SVec2<Value>>> {
        match self {
            Self::Tuple(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_tuple_mut(&mut self) -> Option<&mut B<SVec2<Value>>> {
        match self {
            Self::Tuple(value) => Some(value),
            _ => None,
        }
    }

    pub fn into_tuple(self) -> Option<B<SVec2<Value>>> {
        match self {
            Self::Tuple(value) => Some(ManuallyDrop::into_inner(value)),
            _ => None,
        }
    }

    pub fn into_tuple_element(self, index: usize) -> Option<Value> {
        match self {
            Self::Tuple(values) => {
                take_nth_discarding_rest(ManuallyDrop::into_inner(values), index)
            }
            other => {
                other.discard_storage();
                None
            }
        }
    }

    pub fn into_projected_value(self, index: usize) -> Option<Value> {
        match self {
            Self::Tuple(values) => {
                take_nth_discarding_rest(ManuallyDrop::into_inner(values), index)
            }
            // A payload-free case projects to unit, the value it conceptually holds.
            Self::Variant { payload, .. } if index == 0 => {
                Some(payload.map_or_else(Value::unit, |payload| *ManuallyDrop::into_inner(payload)))
            }
            other => {
                other.discard_storage();
                None
            }
        }
    }

    pub fn as_function(&self) -> Option<&B<FunctionValue>> {
        match self {
            Self::Function(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_function_mut(&mut self) -> Option<&mut B<FunctionValue>> {
        match self {
            Self::Function(value) => Some(value),
            _ => None,
        }
    }

    pub fn into_function(self) -> Option<B<FunctionValue>> {
        match self {
            Self::Function(value) => Some(ManuallyDrop::into_inner(value)),
            _ => None,
        }
    }

    pub fn as_subscript(&self) -> Option<&B<SubscriptValue>> {
        match self {
            Self::Subscript(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_subscript_mut(&mut self) -> Option<&mut B<SubscriptValue>> {
        match self {
            Self::Subscript(value) => Some(value),
            _ => None,
        }
    }

    pub fn into_subscript(self) -> Option<B<SubscriptValue>> {
        match self {
            Self::Subscript(value) => Some(ManuallyDrop::into_inner(value)),
            _ => None,
        }
    }

    /// Reclaim the boxed interpreter storage for a value whose logical
    /// Ferlium-level drop has already run, without invoking `Value::drop` again.
    pub fn discard_storage(self) {
        match self {
            Self::Uninit => {}
            Self::Native(value) => drop(ManuallyDrop::into_inner(value)),
            Self::Variant { payload, .. } => {
                if let Some(payload) = payload {
                    ManuallyDrop::into_inner(payload).discard_storage();
                }
            }
            Self::Tuple(values) => {
                let values = ManuallyDrop::into_inner(values);
                for value in *values {
                    value.discard_storage();
                }
            }
            Self::Function(value) => {
                let mut value = ManuallyDrop::into_inner(value);
                let closure_env = mem::replace(&mut value.closure_env, Value::uninit());
                closure_env.discard_storage();
            }
            Self::Subscript(value) => {
                drop(ManuallyDrop::into_inner(value));
            }
        }
    }

    pub fn into_primitive_ty<T: 'static>(self) -> Option<T> {
        use Value::*;
        match self {
            Uninit => panic!("attempted to read an uninitialized value"),
            Native(value) => Some(
                *ManuallyDrop::into_inner(value)
                    .into_any()
                    .downcast::<T>()
                    .ok()?,
            ),
            _ => None,
        }
    }

    pub fn as_primitive_ty<T: 'static>(&self) -> Option<&T> {
        match self {
            Self::Uninit => panic!("attempted to read an uninitialized value"),
            Self::Native(value) => NativeValue::as_any(value.as_ref()).downcast_ref::<T>(),
            _ => None,
        }
    }

    pub fn as_primitive_ty_mut<T: 'static>(&mut self) -> Option<&mut T> {
        match self {
            Self::Uninit => panic!("attempted to mutably read an uninitialized value"),
            Self::Native(value) => value.as_mut().as_mut_any().downcast_mut::<T>(),
            _ => None,
        }
    }
}

/// Take the value at `index` out of `values`, discarding the storage of every other element.
#[allow(clippy::boxed_local)]
fn take_nth_discarding_rest(values: B<SVec2<Value>>, index: usize) -> Option<Value> {
    let mut result = None;
    for (i, value) in values.into_iter().enumerate() {
        if i == index {
            debug_assert!(result.is_none());
            result = Some(value);
        } else {
            value.discard_storage();
        }
    }
    result
}

/// A literal value is a native value that can be hashed.
#[derive(Debug, Clone, PartialEq, Eq, EnumAsInner, Hash)]
pub enum LiteralValue {
    Native(B<dyn LiteralNativeValue>),
    Tuple(B<SVec2<LiteralValue>>),
    /// Symbolic variant tag retained in cached HIR/MIR pattern data. A backend resolves it through
    /// the compilation session's compact tag table when materializing a discriminant.
    VariantTag(Ustr),
}

/// A pattern literal and runtime value do not have compatible representations.
/// This indicates invalid typed HIR rather than an ordinary pattern mismatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IncompatibleLiteralShape;

impl LiteralValue {
    pub fn new_native<T: LiteralNativeValue + 'static>(value: T) -> Self {
        Self::Native(b(value))
    }

    pub(crate) fn new_variant_tag(tag: Ustr) -> Self {
        Self::VariantTag(tag)
    }

    pub fn new_tuple(values: impl Into<SVec2<LiteralValue>>) -> Self {
        Self::Tuple(b(values.into()))
    }

    pub fn into_value(self) -> Value {
        use LiteralValue::*;
        match self {
            Native(value) => Value::native_box(value.into_native_value()),
            Tuple(args) => Value::tuple(args.into_iter().map(Self::into_value).collect::<Vec<_>>()),
            VariantTag(tag) => panic!("symbolic variant tag .{tag} is pattern data, not a value"),
        }
    }

    /// Compare immutable pattern data with a runtime value without converting
    /// owned runtime data into a literal representation.
    pub fn try_matches_runtime_value<'a>(
        &self,
        value: impl Into<ValueRef<'a>>,
    ) -> Result<bool, IncompatibleLiteralShape> {
        let value = value.into();
        match self {
            Self::Native(expected) => {
                let actual = value.as_native().ok_or(IncompatibleLiteralShape)?;
                if let Some(expected) =
                    LiteralNativeValue::as_any(expected.as_ref()).downcast_ref::<StaticStr>()
                {
                    // The MIR static-string equality rewrite requires this to agree with
                    // Value<string>::eq against String::from_static(expected).
                    return actual
                        .as_any()
                        .downcast_ref::<NativeString>()
                        .map(|actual| expected.as_str() == actual.as_ref())
                        .ok_or(IncompatibleLiteralShape);
                }
                expected
                    .matches_native_value(actual)
                    .ok_or(IncompatibleLiteralShape)
            }
            Self::Tuple(expected) => {
                let actual = value
                    .as_boxed()
                    .and_then(Value::as_tuple)
                    .ok_or(IncompatibleLiteralShape)?;
                if expected.len() != actual.len() {
                    return Err(IncompatibleLiteralShape);
                }
                expected.iter().zip(actual.iter()).try_fold(
                    true,
                    |all_equal, (expected, actual)| {
                        let equal = expected.try_matches_runtime_value(actual)?;
                        Ok(all_equal && equal)
                    },
                )
            }
            Self::VariantTag(_) => Err(IncompatibleLiteralShape),
        }
    }

    pub(crate) fn native_type(&self) -> Option<Type> {
        match self {
            Self::Native(value) => Some(value.native_type()),
            Self::Tuple(_) | Self::VariantTag(_) => None,
        }
    }

    /// Whether copying this literal tree directly produces the declared runtime
    /// representation, without any materializer calls.
    pub(crate) fn has_representation_type(&self, ty: Type) -> bool {
        self.has_representation_type_with(ty, &mut |_| None, &mut FxHashSet::default())
    }

    /// Whether this literal tree is the run-time representation of `ty`, after
    /// unfolding named types through `env`.
    pub(crate) fn has_representation_type_in(&self, ty: Type, env: &ModuleEnv<'_>) -> bool {
        self.has_representation_type_with(
            ty,
            &mut |ty| {
                // The universe lock is not reentrant, and `instantiated_shape` interns types, so
                // the read guard from `data()` has to be released before calling it.
                let named = match &*ty.data() {
                    TypeKind::Named(named) => named.clone(),
                    _ => return None,
                };
                Some(named.instantiated_shape(env))
            },
            &mut FxHashSet::default(),
        )
    }

    fn has_representation_type_with(
        &self,
        ty: Type,
        named_shape: &mut impl FnMut(Type) -> Option<Type>,
        active: &mut FxHashSet<Type>,
    ) -> bool {
        if let Some(shape) = named_shape(ty) {
            if !active.insert(ty) {
                return false;
            }
            let result = self.has_representation_type_with(shape, named_shape, active);
            active.remove(&ty);
            return result;
        }

        let kind = ty.data().clone();
        match self {
            Self::Native(_) if self.as_primitive_ty::<()>().is_some() => {
                self.native_type() == Some(ty)
                    || matches!(&kind, TypeKind::Tuple(fields) if fields.is_empty())
                    || matches!(&kind, TypeKind::Record(fields) if fields.is_empty())
            }
            Self::Native(_) => self.native_type() == Some(ty),
            Self::Tuple(values) => {
                if !active.insert(ty) {
                    return false;
                }
                let member_tys = match kind {
                    TypeKind::Tuple(member_tys) => member_tys,
                    TypeKind::Record(fields) => fields.into_iter().map(|(_, ty)| ty).collect(),
                    _ => {
                        active.remove(&ty);
                        return false;
                    }
                };
                let result = values.len() == member_tys.len()
                    && values.iter().zip(member_tys).all(|(value, ty)| {
                        value.has_representation_type_with(ty, named_shape, active)
                    });
                active.remove(&ty);
                result
            }
            Self::VariantTag(_) => false,
        }
    }

    pub fn as_primitive_ty<T: 'static>(&self) -> Option<&T> {
        match self {
            Self::Native(value) => LiteralNativeValue::as_any(value.as_ref()).downcast_ref::<T>(),
            Self::Tuple(_) | Self::VariantTag(_) => None,
        }
    }
}

/// Render a pattern in source syntax. Records and tuples share the same
/// literal representation, so each nested value needs its own type.
impl FormatWith<Type> for LiteralValue {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, ty: &Type) -> fmt::Result {
        let Self::Tuple(values) = self else {
            return self.fmt(f);
        };
        match &*ty.data() {
            TypeKind::Record(fields) if fields.len() == values.len() => {
                f.write_str("{ ")?;
                write_with_separator_and_format_fn(
                    fields.iter().zip(values.iter()),
                    ", ",
                    |((name, ty), value), f| {
                        write_identifier(f, name.as_str())?;
                        f.write_str(": ")?;
                        value.fmt_with(f, ty)
                    },
                    f,
                )?;
                f.write_str(" }")
            }
            TypeKind::Tuple(types) if types.len() == values.len() => {
                f.write_str("(")?;
                write_with_separator(
                    values
                        .iter()
                        .zip(types)
                        .map(|(value, ty)| value.format_with(ty)),
                    ", ",
                    f,
                )?;
                if types.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            _ => self.fmt(f),
        }
    }
}

impl Display for LiteralValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use LiteralValue::*;
        match self {
            Native(value) => value.fmt_repr(f),
            Tuple(tuple) => {
                write!(f, "(")?;
                write_with_separator(tuple.iter(), ", ", f)?;
                write!(f, ")")
            }
            VariantTag(tag) => tag.fmt(f),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{
        mem::size_of,
        sync::atomic::{AtomicUsize, Ordering},
    };

    use ustr::ustr;

    use super::*;
    use crate::module::{LocalFunctionId, LocalImplId, LocalSubscriptId, ModuleId, id::Id};

    static RUST_DROP_COUNT: AtomicUsize = AtomicUsize::new(0);

    #[derive(Debug)]
    struct RustDropTracked;

    impl Drop for RustDropTracked {
        fn drop(&mut self) {
            RUST_DROP_COUNT.fetch_add(1, Ordering::Relaxed);
        }
    }

    impl NativeDisplay for RustDropTracked {
        fn fmt_repr(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "<rust-drop-tracked>")
        }
    }

    fn reset_rust_drop_count() {
        RUST_DROP_COUNT.store(0, Ordering::Relaxed);
    }

    fn rust_drop_count() -> usize {
        RUST_DROP_COUNT.load(Ordering::Relaxed)
    }

    #[test]
    fn value_as_primitive_ty_mut() {
        let v = 42isize;
        let mut a = Value::native(v);
        let mut b = v;
        assert_eq!(a.as_primitive_ty_mut::<isize>(), Some(&mut b));
        a.discard_storage();
    }

    #[test]
    fn variant_payload_storage_uses_the_tag_high_bit() {
        let id = 17;
        assert_eq!(VariantPayloadStorage::Inline.encode_tag_id(id), id);
        let raw = VariantPayloadStorage::Indirect.encode_tag_id(id);
        assert_eq!(
            VariantPayloadStorage::decode_tag(raw),
            (id, VariantPayloadStorage::Indirect)
        );
    }

    #[test]
    fn symbolic_variant_tags_render_without_a_prefix() {
        assert_eq!(
            LiteralValue::new_variant_tag(ustr("Some")).to_string(),
            "Some"
        );
    }

    #[test]
    #[cfg(not(miri))]
    fn rust_drop_does_not_own_value_payload_lifetime() {
        reset_rust_drop_count();
        {
            let _value = Value::native(RustDropTracked);
        }
        assert_eq!(rust_drop_count(), 0);
    }

    /// `Value` is copied and moved constantly, so its width is worth pinning. The variant arm holds
    /// a `Ustr` beside a niche-optimized `Option<Box<_>>`, which is exactly the two words
    /// `Native`'s fat pointer already needs. The enum adds one more word on both supported pointer
    /// widths.
    #[test]
    #[cfg_attr(target_arch = "wasm32", wasm_bindgen_test::wasm_bindgen_test)]
    fn a_value_is_no_wider_than_its_fat_pointer_arm() {
        assert_eq!(size_of::<Value>(), 3 * size_of::<usize>());
    }

    /// A case carrying nothing stores no payload at all — the point of holding the tag outside the
    /// box. Every integer comparison produces one of these.
    #[test]
    fn a_payload_free_variant_allocates_nothing() {
        let value = Value::unit_variant(ustr("Less"));
        assert!(matches!(value, Value::Variant { payload: None, .. }));
        assert!(value.variant_payload().is_none());
    }

    #[test]
    fn discard_storage_recursively_reclaims_runtime_payloads() {
        reset_rust_drop_count();
        let dictionary = TraitDictionaryId {
            module_id: ModuleId::from_index(0),
            impl_id: LocalImplId::from_index(0),
        };
        let value = Value::tuple([
            Value::native(RustDropTracked),
            Value::raw_variant(ustr("Payload"), Value::native(RustDropTracked)),
            Value::function_value(FunctionValue::closure(
                FunctionId::new(ModuleId::from_index(0), LocalFunctionId::from_index(0)),
                Vec::new(),
                vec![Value::native(RustDropTracked)],
                Some(ClosedTraitDictionary::bare(dictionary)),
            )),
            Value::subscript(SubscriptId::new(
                ModuleId::from_index(0),
                LocalSubscriptId::from_index(0),
            )),
        ]);

        assert_eq!(rust_drop_count(), 0);
        value.discard_storage();
        assert_eq!(rust_drop_count(), 3);
    }

    #[test]
    fn subscript_value_hidden_args_can_hold_nested_subscript_evidence() {
        let outer = SubscriptId::new(ModuleId::from_index(0), LocalSubscriptId::from_index(0));
        let inner = SubscriptId::new(ModuleId::from_index(0), LocalSubscriptId::from_index(1));
        let value = SubscriptValue {
            subscript: outer,
            hidden_args: vec![HiddenEvidenceArgValue::Subscript(b(SubscriptValue::bare(
                inner,
            )))],
        };

        let cloned = value.clone();
        assert_eq!(cloned, value);

        Value::subscript_value(value).discard_storage();
        Value::subscript_value(cloned).discard_storage();
    }

    #[test]
    fn owned_projection_discards_unselected_tuple_storage() {
        reset_rust_drop_count();
        let value = Value::tuple([
            Value::native(RustDropTracked),
            Value::native(RustDropTracked),
            Value::native(RustDropTracked),
        ]);

        let selected = value.into_projected_value(1).unwrap();

        assert_eq!(rust_drop_count(), 2);
        selected.discard_storage();
        assert_eq!(rust_drop_count(), 3);
    }
}
