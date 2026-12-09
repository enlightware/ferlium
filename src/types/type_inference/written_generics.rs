// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! The generics that the declarations of an inference write, kept to name the variables of the
//! types of its errors.

use ustr::Ustr;

use crate::{
    compiler::{
        diagnostics::error_locations,
        error::{InternalCompilationError, WrittenNames},
    },
    parser::location::Location,
    types::{
        effects::EffectVar,
        r#type::{Type, TypeVar},
    },
};

/// The generics that the declarations of an inference write, in the order in which they write
/// them, each with the variable that stands for it.
#[derive(Debug, Clone, Default)]
pub(crate) struct WrittenGenerics {
    tys: Vec<WrittenGeneric<Type>>,
    effs: Vec<WrittenGeneric<EffectVar>>,
}

#[derive(Debug, Clone)]
struct WrittenGeneric<V> {
    /// Where the name is in scope: the declaration that writes it, or all the inference.
    scope: Option<Location>,
    name: Ustr,
    var: V,
}

impl WrittenGenerics {
    pub(super) fn add(
        &mut self,
        scope: Option<Location>,
        tys: impl IntoIterator<Item = (Ustr, Type)>,
        effs: impl IntoIterator<Item = (Ustr, EffectVar)>,
    ) {
        let tys = tys.into_iter();
        self.tys
            .extend(tys.map(|(name, var)| WrittenGeneric { scope, name, var }));
        let effs = effs.into_iter();
        self.effs
            .extend(effs.map(|(name, var)| WrittenGeneric { scope, name, var }));
    }

    /// `error`, with the variables of its types named by the generics in scope `at`, or else
    /// where it is found, as `inference` has these variables now, if nothing named them yet.
    pub(super) fn name_error(
        &self,
        error: InternalCompilationError,
        at: Option<Location>,
        inference: &mut impl WrittenVariables,
    ) -> InternalCompilationError {
        let at = at.or_else(|| error_locations(&error).first().copied());
        error.with_written_names(|| self.names_at(at, inference))
    }

    /// The names that the generics in scope `at` give to the variables that stand for them, as
    /// `inference` has these variables now.
    pub(super) fn names_at(
        &self,
        at: Option<Location>,
        inference: &mut impl WrittenVariables,
    ) -> WrittenNames {
        let in_scope = |scope: Option<Location>| {
            scope.is_none_or(|scope| at.is_some_and(|at| scope.contains(at)))
        };
        let mut names = WrittenNames::default();
        for generic in self.tys.iter().filter(|generic| in_scope(generic.scope)) {
            names.reserved.push(generic.name);
            if let Some(var) = inference.type_variable(generic.var) {
                names.tys.entry(var).or_insert(generic.name);
            }
        }
        for generic in self.effs.iter().filter(|generic| in_scope(generic.scope)) {
            names.reserved.push(generic.name);
            names.effs.entry(generic.var).or_insert(generic.name);
            let class = inference.effect_class(generic.var);
            names.effs.entry(class).or_insert(generic.name);
        }
        names
    }
}

/// What an inference has made of the variables that written generics stand for.
pub(super) trait WrittenVariables {
    /// The variable that `ty`, which stood for a type generic, is now, if it is still one.
    fn type_variable(&mut self, ty: Type) -> Option<TypeVar>;

    /// The variable that represents the class of effect variable `var`.
    fn effect_class(&mut self, var: EffectVar) -> EffectVar;
}
