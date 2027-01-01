// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{fmt, hash::Hash, marker::PhantomData, mem::swap};

#[doc(hidden)]
pub use nonmax::NonMaxU32 as IdRepr;

use crate::FxHashMap;

/// A positional index that does not fit the compact representation an id type uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IndexOutOfRange;

impl fmt::Display for IndexOutOfRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "index does not fit in this id type")
    }
}

/// An ID that can be used as an index into a collection
pub trait Id: Copy {
    fn from_index(index: usize) -> Self;
    fn as_index(self) -> usize;
}

// Small helper macro to declare compact newtype ID wrappers with common derives and helpers.
#[macro_export]
macro_rules! define_id_type {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(transparent)]
        pub struct $name($crate::module::id::IdRepr);

        impl $name {
            /// Creates an ID from its compact integer representation.
            ///
            /// Panics if `index` is `u32::MAX`, which is reserved as the niche for `Option<Self>`.
            #[inline]
            pub const fn new(index: u32) -> Self {
                match $crate::module::id::IdRepr::new(index) {
                    Some(index) => Self(index),
                    None => panic!(concat!(
                        stringify!($name),
                        " cannot represent u32::MAX"
                    )),
                }
            }

            /// Returns the compact integer representation of this ID.
            #[inline]
            pub const fn as_u32(self) -> u32 {
                self.0.get()
            }
        }

        /// Fallible widening back from a positional index.
        impl std::convert::TryFrom<usize> for $name {
            type Error = $crate::module::id::IndexOutOfRange;

            #[inline]
            fn try_from(index: usize) -> Result<Self, Self::Error> {
                let index = u32::try_from(index).map_err(|_| $crate::module::id::IndexOutOfRange)?;
                $crate::module::id::IdRepr::new(index)
                    .map(Self)
                    .ok_or($crate::module::id::IndexOutOfRange)
            }
        }

        impl $crate::module::id::Id for $name {
            #[inline]
            fn from_index(index: usize) -> Self {
                let index = match <u32 as std::convert::TryFrom<usize>>::try_from(index) {
                    Ok(index) => index,
                    Err(_) => panic!(concat!(
                        stringify!($name),
                        " index does not fit in u32"
                    )),
                };
                Self::new(index)
            }

            #[inline]
            fn as_index(self) -> usize {
                self.as_u32() as usize
            }
        }

        impl Default for $name {
            #[inline]
            fn default() -> Self {
                Self::new(0)
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                std::fmt::Display::fmt(&self.as_u32(), f)
            }
        }

        impl std::hash::Hash for $name {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
                std::hash::Hash::hash(&self.as_u32(), state);
            }
        }

        impl From<$name> for usize {
            fn from(id: $name) -> Self {
                id.as_u32() as usize
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use std::{
        hash::{DefaultHasher, Hash, Hasher},
        mem::size_of,
    };

    use super::*;

    define_id_type!(TestId);

    #[cfg(feature = "serde")]
    fn assert_serde<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}

    #[test]
    #[cfg(feature = "serde")]
    fn defined_id_types_derive_serde_when_feature_is_enabled() {
        assert_serde::<TestId>();
    }

    #[test]
    #[cfg(feature = "serde")]
    fn defined_id_types_preserve_the_u32_wire_representation() {
        use serde_test::{Token, assert_de_tokens_error, assert_tokens};

        let id = TestId::new(42);
        assert_tokens(
            &id,
            &[Token::NewtypeStruct { name: "TestId" }, Token::U32(42)],
        );
        assert_de_tokens_error::<TestId>(
            &[
                Token::NewtypeStruct { name: "TestId" },
                Token::U32(u32::MAX),
            ],
            "out of range integral type conversion attempted",
        );
    }

    #[test]
    fn defined_id_types_round_trip_indices() {
        let id = TestId::from_index((u32::MAX - 1) as usize);
        assert_eq!(id.as_u32(), u32::MAX - 1);
        assert_eq!(id.as_index(), (u32::MAX - 1) as usize);
        assert_eq!(TestId::default(), TestId::new(0));
    }

    #[test]
    fn defined_id_types_have_a_compact_optional_representation() {
        assert_eq!(size_of::<TestId>(), size_of::<u32>());
        assert_eq!(size_of::<Option<TestId>>(), size_of::<u32>());
    }

    #[test]
    fn defined_id_types_preserve_u32_hashing() {
        fn hash(value: impl Hash) -> u64 {
            let mut hasher = DefaultHasher::new();
            value.hash(&mut hasher);
            hasher.finish()
        }

        assert_eq!(hash(TestId::new(42)), hash(42_u32));
    }

    #[test]
    #[should_panic(expected = "TestId cannot represent u32::MAX")]
    fn defined_id_types_reject_the_reserved_value() {
        TestId::new(u32::MAX);
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    #[should_panic(expected = "TestId index does not fit in u32")]
    fn defined_id_types_reject_indices_larger_than_u32() {
        TestId::from_index(u32::MAX as usize + 1);
    }

    #[test]
    fn id_vecs_are_indexed_and_enumerated_by_their_ids() {
        let mut values = IdVec::<TestId, &str>::new();
        let first = values.push("a");
        let second = values.push("b");
        assert_eq!((first.as_index(), second.as_index()), (0, 1));
        values[second] = "c";
        assert_eq!(values[first], "a");
        assert_eq!(values.next_id(), TestId::from_index(2));
        assert_eq!(values.position(|value| *value == "c"), Some(second));
        assert_eq!(
            values.iter_enumerated().collect::<Vec<_>>(),
            [(first, &"a"), (second, &"c")]
        );
        assert_eq!(values.ids().rev().collect::<Vec<_>>(), [second, first]);
    }
}

/// A helper struct for collections indexed by an ID type, providing both vector storage and name-to-ID mapping.
#[derive(Debug, Clone)]
pub struct NamedIndexed<N: Clone + Eq + Hash, I: Id, T> {
    data: Vec<(T, Option<N>)>,
    name_to_id: FxHashMap<N, I>,
}
impl<N: Clone + Eq + Hash, I: Id, T> NamedIndexed<N, I, T> {
    pub fn new() -> Self {
        Self {
            data: Vec::new(),
            name_to_id: FxHashMap::default(),
        }
    }

    /// Insert a new entry with a name, returning its assigned ID.
    /// If the name already exists, it is re-associated with the new ID,
    /// but the old entry remains in the data vector (and can be accessed by its ID).
    pub fn insert(&mut self, name: N, value: T) -> I {
        let id = I::from_index(self.data.len());
        self.data.push((value, Some(name.clone())));
        self.name_to_id.insert(name, id);
        id
    }

    /// Insert a new entry without a name, returning its assigned ID.
    pub fn insert_anonymous(&mut self, value: T) -> I {
        let id = I::from_index(self.data.len());
        self.data.push((value, None));
        id
    }

    /// Replace the value associated with a name, returning the ID and the old value if it existed.
    pub fn replace(&mut self, name: N, mut value: T) -> (I, Option<T>) {
        let cur_index = self.name_to_id.get(&name).copied();
        match cur_index {
            Some(id) => {
                let old_data = &mut self.data[id.as_index()];
                swap(&mut old_data.0, &mut value);
                (id, Some(value))
            }
            None => (self.insert(name, value), None),
        }
    }

    /// Keep the len first data and drop the rest.
    pub fn truncate(&mut self, len: usize) {
        self.name_to_id.retain(|_k, v| v.as_index() < len);
        self.data.truncate(len);
    }

    /// Get the next ID that would be assigned to a new entry.
    pub fn next_id(&self) -> I {
        I::from_index(self.data.len())
    }

    pub fn get(&self, id: I) -> Option<&T> {
        self.data.get(id.as_index()).map(|(data, _)| data)
    }

    pub fn get_mut(&mut self, id: I) -> Option<&mut T> {
        self.data.get_mut(id.as_index()).map(|(data, _)| data)
    }

    pub fn get_by_name(&self, name: &N) -> Option<(I, &T)> {
        self.name_to_id
            .get(name)
            .and_then(|&id| self.get(id).map(|data| (id, data)))
    }

    pub fn get_mut_by_name(&mut self, name: &N) -> Option<(I, &mut T)> {
        let id = *self.name_to_id.get(name)?;
        self.get_mut(id).map(|data| (id, data))
    }

    pub fn get_name(&self, id: I) -> Option<&N> {
        self.data
            .get(id.as_index())
            .and_then(|(_, name)| name.as_ref())
    }

    pub fn iter(&self) -> impl Iterator<Item = &(T, Option<N>)> {
        self.data.iter()
    }

    pub fn enumerate(&self) -> impl Iterator<Item = (I, &T, Option<&N>)> {
        self.data
            .iter()
            .enumerate()
            .map(|(index, (data, name))| (I::from_index(index), data, name.as_ref()))
    }

    pub fn iter_ids(&self) -> impl Iterator<Item = I> {
        (0..self.data.len()).map(I::from_index)
    }

    pub fn enumerates(&self) -> impl Iterator<Item = (I, &T, &Option<N>)> {
        self.data
            .iter()
            .enumerate()
            .map(|(index, (data, name))| (I::from_index(index), data, name))
    }

    pub fn iter_names(&self) -> impl Iterator<Item = &N> {
        self.name_to_id.keys()
    }

    /// Get a value by name, returning only the value (without the ID).
    pub fn get_value_by_name(&self, name: &N) -> Option<&T> {
        self.get_by_name(name).map(|(_, v)| v)
    }

    /// Get the ID of an entry by its name.
    pub fn get_id_by_name(&self, name: &N) -> Option<I> {
        self.name_to_id.get(name).copied()
    }

    /// Iterate over all named entries, yielding `(&name, &value)` pairs.
    pub fn iter_named(&self) -> impl Iterator<Item = (&N, &T)> {
        self.data
            .iter()
            .filter_map(|(data, name_opt)| name_opt.as_ref().map(|name| (name, data)))
    }

    /// Find the name of an entry by a predicate on its value.
    pub fn find_name_by_value(&self, pred: impl Fn(&T) -> bool) -> Option<&N> {
        self.data.iter().find_map(
            |(data, name_opt)| {
                if pred(data) { name_opt.as_ref() } else { None }
            },
        )
    }
}
impl<N: Clone + Eq + Hash, I: Id, T> Default for NamedIndexed<N, I, T> {
    fn default() -> Self {
        Self::new()
    }
}

/// A vector indexed by an id type: what it holds for each id, in the order of the ids.
/// It serializes as its vector.
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(
        transparent,
        bound(
            serialize = "T: serde::Serialize",
            deserialize = "T: serde::Deserialize<'de>"
        )
    )
)]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IdVec<I: Id, T> {
    data: Vec<T>,
    #[cfg_attr(feature = "serde", serde(skip))]
    _id: PhantomData<fn(I) -> I>,
}

impl<I: Id, T> IdVec<I, T> {
    pub fn new() -> Self {
        Self::from(Vec::new())
    }

    /// A vector holding `value` for each of `len` ids.
    pub fn from_elem(value: T, len: usize) -> Self
    where
        T: Clone,
    {
        Self::from(vec![value; len])
    }

    /// Grows the vector with `value` until it holds `id`.
    pub fn grow_to(&mut self, id: I, value: T)
    where
        T: Clone,
    {
        if self.data.len() <= id.as_index() {
            self.data.resize(id.as_index() + 1, value);
        }
    }

    /// An empty vector with room for `capacity` values.
    pub fn with_capacity(capacity: usize) -> Self {
        Self::from(Vec::with_capacity(capacity))
    }

    pub fn len(&self) -> usize {
        self.data.len()
    }

    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Adds `value` at the next id, which it returns.
    pub fn push(&mut self, value: T) -> I {
        let id = I::from_index(self.data.len());
        self.data.push(value);
        id
    }

    pub fn get(&self, id: I) -> Option<&T> {
        self.data.get(id.as_index())
    }

    pub fn get_mut(&mut self, id: I) -> Option<&mut T> {
        self.data.get_mut(id.as_index())
    }

    /// Removes the last value, and gives it.
    pub fn pop(&mut self) -> Option<T> {
        self.data.pop()
    }

    /// Keeps the values before `id`.
    pub fn truncate(&mut self, id: I) {
        self.data.truncate(id.as_index())
    }

    /// Removes the values from `id` on, and gives them.
    pub fn split_off(&mut self, id: I) -> Vec<T> {
        self.data.split_off(id.as_index())
    }

    pub fn last(&self) -> Option<&T> {
        self.data.last()
    }

    pub fn last_mut(&mut self) -> Option<&mut T> {
        self.data.last_mut()
    }

    /// The values from `id` on.
    pub fn starting_at(&self, id: I) -> &[T] {
        &self.data[id.as_index()..]
    }

    /// The values, for code that does not tell them by their ids.
    pub fn as_slice(&self) -> &[T] {
        &self.data
    }

    /// Exchanges the values of `a` and `b`.
    pub fn swap(&mut self, a: I, b: I) {
        self.data.swap(a.as_index(), b.as_index())
    }

    /// The values, mutably, for code that does not tell them by their ids.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.data
    }

    /// Whether some value equals `value`.
    pub fn contains(&self, value: &T) -> bool
    where
        T: PartialEq,
    {
        self.data.contains(value)
    }

    /// The id of the first value that `predicate` accepts.
    pub fn position(&self, predicate: impl FnMut(&T) -> bool) -> Option<I> {
        self.data.iter().position(predicate).map(I::from_index)
    }

    /// The id of the last value that `predicate` accepts.
    pub fn rposition(&self, predicate: impl FnMut(&T) -> bool) -> Option<I> {
        self.data.iter().rposition(predicate).map(I::from_index)
    }

    /// The id that the next value pushed gets.
    pub fn next_id(&self) -> I {
        I::from_index(self.data.len())
    }

    /// The ids, in order.
    pub fn ids(&self) -> impl DoubleEndedIterator<Item = I> + ExactSizeIterator + use<I, T> {
        (0..self.data.len()).map(I::from_index)
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.data.iter()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.data.iter_mut()
    }

    /// The values with their ids, in order.
    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> {
        self.data
            .iter()
            .enumerate()
            .map(|(index, value)| (I::from_index(index), value))
    }

    /// The values with their ids, in order, taking them.
    pub fn into_iter_enumerated(self) -> impl DoubleEndedIterator<Item = (I, T)> {
        self.data
            .into_iter()
            .enumerate()
            .map(|(index, value)| (I::from_index(index), value))
    }

    /// The values, mutably, with their ids, in order.
    pub fn iter_enumerated_mut(&mut self) -> impl DoubleEndedIterator<Item = (I, &mut T)> {
        self.data
            .iter_mut()
            .enumerate()
            .map(|(index, value)| (I::from_index(index), value))
    }
}

impl<I: Id, T> Default for IdVec<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Id, T, const N: usize> From<[T; N]> for IdVec<I, T> {
    fn from(data: [T; N]) -> Self {
        Self::from(Vec::from(data))
    }
}

impl<I: Id, T> From<Vec<T>> for IdVec<I, T> {
    fn from(data: Vec<T>) -> Self {
        Self {
            data,
            _id: PhantomData,
        }
    }
}

impl<I: Id, T> FromIterator<T> for IdVec<I, T> {
    fn from_iter<It: IntoIterator<Item = T>>(iter: It) -> Self {
        Self::from(iter.into_iter().collect::<Vec<_>>())
    }
}

impl<I: Id, T> std::ops::Index<I> for IdVec<I, T> {
    type Output = T;

    fn index(&self, id: I) -> &T {
        &self.data[id.as_index()]
    }
}

impl<I: Id, T> std::ops::IndexMut<I> for IdVec<I, T> {
    fn index_mut(&mut self, id: I) -> &mut T {
        &mut self.data[id.as_index()]
    }
}

impl<I: Id, T> Extend<T> for IdVec<I, T> {
    fn extend<It: IntoIterator<Item = T>>(&mut self, iter: It) {
        self.data.extend(iter)
    }
}

impl<'a, I: Id, T> IntoIterator for &'a IdVec<I, T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.data.iter()
    }
}

impl<'a, I: Id, T> IntoIterator for &'a mut IdVec<I, T> {
    type Item = &'a mut T;
    type IntoIter = std::slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.data.iter_mut()
    }
}

impl<I: Id, T> IntoIterator for IdVec<I, T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.data.into_iter()
    }
}
