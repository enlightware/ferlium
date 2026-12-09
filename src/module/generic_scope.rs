// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Which generics a callable sees, by the names its source gives them, and which of them and of
//! its requirements are its own.
//!
//! Some of these facts are implicit in what is published, others are known only to inference and
//! are recorded where it produces them. [`GenericScope`] answers them all, so that no consumer
//! knows which is which.

use std::{borrow::Cow, hash::Hash};

use itertools::Itertools;
use ustr::Ustr;

use crate::{
    FxHashMap, FxHashSet,
    ast::UstrSpan,
    compiler::error::WrittenNames,
    format::{
        escape_identifier, format_generic_param_list, type_variable_index_to_string_latin,
        type_variable_subscript,
    },
    hir::function::CallableDefinition,
    module::{
        BlanketTraitImplSubKey, LocalFunctionId, Module, ModuleEnv, SelectableImpl, TraitImpl,
        WrittenWhereClause, id::Id,
    },
    types::{
        effects::EffectVar,
        r#trait::Trait,
        r#type::{Type, TypeDisplayEnv, TypeVar},
        type_scheme::PubTypeConstraint,
    },
};

/// The generics that a source names, in the order in which it writes them, each with the variable
/// that it is in what is published.
///
/// A function and a trait declare theirs, which are their first variables, in order: their names
/// are derived, by [`GenericNames::leading`]. An impl may name its generics without declaring
/// them, and inference then fills them as it does a hole: one may be no variable any more, or the
/// same as another. So the names of an impl are recorded, where its methods are published.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GenericNames {
    pub tys: Vec<(Ustr, Option<TypeVar>)>,
    pub effs: Vec<(Ustr, Option<EffectVar>)>,
}

impl GenericNames {
    /// Of generics that are the first variables, in order.
    pub(crate) fn leading(
        tys: impl IntoIterator<Item = Ustr>,
        effs: impl IntoIterator<Item = Ustr>,
    ) -> Self {
        let tys = tys.into_iter().enumerate();
        let effs = effs.into_iter().enumerate();
        Self {
            tys: tys
                .map(|(index, name)| (name, Some(TypeVar::new(index as u32))))
                .collect(),
            effs: effs
                .map(|(index, name)| (name, Some(EffectVar::new(index as u32))))
                .collect(),
        }
    }

    /// Of the generics that a definition declares as `tys` and `effs`.
    pub(crate) fn declared(tys: &[UstrSpan], effs: &[UstrSpan]) -> Self {
        let names = |params: &[UstrSpan]| params.iter().map(|(name, _)| *name).collect_vec();
        Self::leading(names(tys), names(effs))
    }

    /// Of the generics that `definition` declares.
    fn of_definition(definition: &CallableDefinition) -> Self {
        Self::declared(
            &definition.generic_params,
            &definition.generic_effect_params,
        )
    }

    /// Of the generics of `trait_def`: its input then output types, and its output effects.
    pub(crate) fn of_trait(trait_def: &Trait) -> Self {
        let tys = trait_def
            .input_type_names
            .iter()
            .chain(&trait_def.output_type_names);
        Self::leading(tys.copied(), trait_def.output_effect_names.iter().copied())
    }

    /// The names that the source writes for the variables that are still these generics.
    pub(crate) fn written(&self) -> WrittenNames {
        let ty_names = self.tys.iter().map(|(name, _)| *name);
        let eff_names = self.effs.iter().map(|(name, _)| *name);
        WrittenNames {
            tys: written_var_names(&self.tys),
            effs: written_var_names(&self.effs),
            reserved: ty_names.chain(eff_names).collect(),
        }
    }

    /// A name for each named type variable and each of `vars`, as read in `env`: the first that
    /// the source gives it, or else the first letter that names no other, nor a type of `env`,
    /// which it would hide.
    pub fn ty_var_names(
        &self,
        vars: impl IntoIterator<Item = TypeVar>,
        env: &ModuleEnv<'_>,
    ) -> FxHashMap<TypeVar, Ustr> {
        let fresh = |var: TypeVar, offset| {
            Ustr::from(&type_variable_index_to_string_latin(var.name() + offset))
        };
        var_names(&self.tys, vars, fresh, |name| env.names_type(name))
    }

    /// A name for each named effect variable and each of `vars`: the first that the source gives
    /// it, or else the first `eₙ` that names no other.
    pub fn eff_var_names(
        &self,
        vars: impl IntoIterator<Item = EffectVar>,
    ) -> FxHashMap<EffectVar, Ustr> {
        let fresh = |var: EffectVar, offset| {
            Ustr::from(&format!(
                "e{}",
                type_variable_subscript(var.name() + offset)
            ))
        };
        var_names(&self.effs, vars, fresh, |_| false)
    }
}

/// A name for each variable of `named` and of `vars`: its first one in `named`, or else the first
/// that `fresh` makes, from the variable and a growing offset, that names no other and that is
/// not `taken`.
fn var_names<V: Copy + Ord + Hash>(
    named: &[(Ustr, Option<V>)],
    vars: impl IntoIterator<Item = V>,
    fresh: impl Fn(V, u32) -> Ustr,
    taken: impl Fn(Ustr) -> bool,
) -> FxHashMap<V, Ustr> {
    let mut used = named
        .iter()
        .map(|(name, _)| *name)
        .collect::<FxHashSet<_>>();
    let mut names = written_var_names(named);
    for var in vars.into_iter().sorted() {
        if names.contains_key(&var) {
            continue;
        }
        let name = (0..)
            .map(|offset| fresh(var, offset))
            .find(|name| !used.contains(name) && !taken(*name))
            .expect("some name is free");
        used.insert(name);
        names.insert(var, name);
    }
    names
}

/// The first name that `named` gives to each of its variables.
fn written_var_names<V: Copy + Hash + Eq>(named: &[(Ustr, Option<V>)]) -> FxHashMap<V, Ustr> {
    let mut names = FxHashMap::default();
    for (name, var) in named {
        if let Some(var) = var {
            names.entry(*var).or_insert(*name);
        }
    }
    names
}

/// Those of `vars` that the names of `named` before `first_own` do not name, in the order in
/// which a list of generics shows them: those that `named` names, in its order, then the others.
/// Also returns how many `named` names.
fn quantifiers<V: Copy + Ord + Hash>(
    named: &[(Ustr, Option<V>)],
    first_own: usize,
    vars: &[V],
) -> (Vec<V>, usize) {
    let vars_of = |named: &[(Ustr, Option<V>)]| {
        let vars = named.iter().filter_map(|(_, var)| *var);
        vars.unique().collect::<Vec<_>>()
    };
    let outer = vars_of(&named[..first_own]);
    let mut own = vars_of(&named[first_own..]);
    own.retain(|var| vars.contains(var) && !outer.contains(var));
    let written_count = own.len();
    let others = vars.iter().copied().sorted().dedup();
    let others = others.filter(|var| !outer.contains(var) && !own.contains(var));
    let others = others.collect::<Vec<_>>();
    own.extend(others);
    (own, written_count)
}

/// The generics that a callable or an impl sees, named as its source writes them, and what of
/// them is its own.
pub(crate) struct GenericScope<'a> {
    /// Where its names are read: one that no source writes hides no type of it.
    env: ModuleEnv<'a>,
    ty_var_names: FxHashMap<TypeVar, Ustr>,
    eff_var_names: FxHashMap<EffectVar, Ustr>,
    /// The variable that each type generic that the source names is, in its order.
    named_tys: Vec<Option<TypeVar>>,
    /// Its own type quantifiers, as a list of generics shows them: the written ones first.
    own_tys: Vec<TypeVar>,
    written_ty_count: usize,
    /// Its own effect quantifiers, likewise.
    own_effs: Vec<EffectVar>,
    written_eff_count: usize,
    own_requirements: &'a [PubTypeConstraint],
    /// Its `where` clause as written, if it writes one, and the requirements that it states.
    written_where: Option<(&'a WrittenWhereClause, Cow<'a, [PubTypeConstraint]>)>,
}

/// What a binder binds itself among the generics that it sees: those that its source names from
/// these positions on, the ones before being those of an outer binder, and the ones that no source
/// names; and its requirements.
struct Own<'a> {
    first_ty_name: usize,
    first_eff_name: usize,
    requirements: &'a [PubTypeConstraint],
}

impl<'a> Own<'a> {
    /// Of a binder with no outer one: all the names are its own.
    fn outermost(requirements: &'a [PubTypeConstraint]) -> Self {
        Self {
            first_ty_name: 0,
            first_eff_name: 0,
            requirements,
        }
    }
}

impl<'a> GenericScope<'a> {
    /// The scope, read in `env`, of a binder with no outer one, whose source names `names`: it
    /// quantifies `ty_vars` and `eff_vars`, and requires `requirements`.
    pub(crate) fn of_binder(
        names: &GenericNames,
        ty_vars: &[TypeVar],
        eff_vars: &[EffectVar],
        requirements: &'a [PubTypeConstraint],
        env: &ModuleEnv<'a>,
    ) -> Self {
        let own = Own::outermost(requirements);
        Self::new(names, ty_vars, eff_vars, Some(own), env)
    }

    /// The scope, read in `env`, of a method signature of `trait_def`: the generics of the trait,
    /// then its own, which follow them among its variables.
    pub(crate) fn of_trait_method(
        trait_def: &Trait,
        definition: &'a CallableDefinition,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let outer = GenericNames::of_trait(trait_def);
        let own = Own {
            first_ty_name: outer.tys.len(),
            first_eff_name: outer.effs.len(),
            requirements: &definition.ty_scheme.constraints,
        };
        let method = GenericNames::of_definition(definition);
        fn names<V>(outer: &[(Ustr, V)], method: &[(Ustr, V)]) -> Vec<Ustr> {
            let names = outer.iter().chain(method).map(|(name, _)| *name);
            names.collect()
        }
        let names = GenericNames::leading(
            names(&outer.tys, &method.tys),
            names(&outer.effs, &method.effs),
        );
        Self::of_callable(&names, definition, Some(own), env)
    }

    /// The scope, read in `env`, of the function `id` of `module`. A method has no generics nor requirements of
    /// its own: its quantifiers are those of its impl, and its requirements are those of its impl
    /// and, if it uses it, its impl itself. Nor has a lambda, which sees what the function in
    /// whose body it is written sees.
    pub(crate) fn of_function(
        module: &'a Module,
        id: LocalFunctionId,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let function = &module.functions[id.as_index()];
        let binder = enclosing_function(module, id).unwrap_or(id);
        let outer = &module.functions[binder.as_index()].definition;
        if let Some(imp) = defining_impl(module, binder) {
            return Self::of_callable(&imp.generic_names, &function.definition, None, env);
        }
        let names = GenericNames::of_definition(outer);
        if binder != id {
            return Self::of_callable(&names, &function.definition, None, env);
        }
        let own = Own::outermost(&outer.ty_scheme.constraints);
        let mut scope = Self::of_callable(&names, outer, Some(own), env);
        let spans = function.spans.as_ref();
        let written = spans.and_then(|spans| spans.where_clause.as_ref());
        scope.written_where = written.map(|written| (written, (&written.requirements[..]).into()));
        scope
    }

    /// The scope, read in `env`, of the impl `imp`: its generics, and its requirements, which are
    /// those of the key `blanket` by which the solver selects it. A concrete impl, which has no
    /// such key, has no generics, and so no requirements.
    pub(crate) fn of_impl(
        imp: &'a TraitImpl,
        blanket: Option<&'a BlanketTraitImplSubKey>,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let (ty_vars, eff_vars) = impl_vars(blanket);
        let requirements = blanket.map_or(&[][..], |key| &key.constraints);
        let names = &imp.generic_names;
        let mut scope = Self::of_binder(names, &ty_vars, &eff_vars, requirements, env);
        // The impl is given to its methods, so its clause may write it. That gives the impl
        // nothing: what its trait asks of its parameters is still required of them.
        let written = imp.header.as_ref();
        let written = written.and_then(|header| header.where_clause.as_ref());
        scope.written_where = written.map(|written| {
            let stated = written.requirements.iter();
            let stated = stated.filter(|requirement| !imp.is_head(requirement));
            (written, stated.cloned().collect())
        });
        scope
    }

    /// The scope, read in `env`, of an impl that names its generics `names` and has
    /// `ty_var_count` type and `eff_var_count` effect variables, without its requirements.
    pub(crate) fn of_impl_variables(
        names: &GenericNames,
        ty_var_count: u32,
        eff_var_count: u32,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let (ty_vars, eff_vars) = var_ranges(ty_var_count, eff_var_count);
        Self::of_binder(names, &ty_vars, &eff_vars, &[], env)
    }

    fn of_callable(
        names: &GenericNames,
        definition: &'a CallableDefinition,
        own: Option<Own<'a>>,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let scheme = &definition.ty_scheme;
        let eff_vars = scheme.eff_quantifiers.iter().copied().collect_vec();
        Self::new(names, &scheme.ty_quantifiers, &eff_vars, own, env)
    }

    /// The scope, read in `env`, of what sees the generics named `names` and quantifies `ty_vars`
    /// and `eff_vars`, of which it owns `own`.
    fn new(
        names: &GenericNames,
        ty_vars: &[TypeVar],
        eff_vars: &[EffectVar],
        own: Option<Own<'a>>,
        env: &ModuleEnv<'a>,
    ) -> Self {
        let ty_var_names = names.ty_var_names(ty_vars.iter().copied(), env);
        let eff_var_names = names.eff_var_names(eff_vars.iter().copied());
        let ((own_tys, written_ty_count), (own_effs, written_eff_count), own_requirements) =
            match own {
                Some(own) => (
                    quantifiers(&names.tys, own.first_ty_name, ty_vars),
                    quantifiers(&names.effs, own.first_eff_name, eff_vars),
                    own.requirements,
                ),
                None => Default::default(),
            };
        Self {
            env: *env,
            ty_var_names,
            eff_var_names,
            named_tys: names.tys.iter().map(|(_, var)| *var).collect(),
            own_tys,
            written_ty_count,
            own_effs,
            written_eff_count,
            own_requirements,
            written_where: None,
        }
    }

    /// The name of each type variable in scope.
    pub(crate) fn ty_var_names(&self) -> &FxHashMap<TypeVar, Ustr> {
        &self.ty_var_names
    }

    /// The name of each effect variable in scope.
    pub(crate) fn eff_var_names(&self) -> &FxHashMap<EffectVar, Ustr> {
        &self.eff_var_names
    }

    /// Whether `ty` is the type generic that the source names in position `generic`, left as
    /// itself: the variable that bears its name. A function declares its generics, which stay
    /// themselves. An impl may name them without declaring them, and inference then fills them as
    /// it does a hole: with another type, or with the variable that an earlier one names.
    pub(crate) fn is_written_generic(&self, generic: TypeVar, ty: Type) -> bool {
        let named = &self.named_tys;
        let var = named.get(generic.name() as usize).copied().flatten();
        var.is_some_and(|var| {
            ty == Type::variable(var)
                && named.iter().position(|named| *named == Some(var))
                    == Some(generic.name() as usize)
        })
    }

    /// Whether each type generic that the source names is left as itself: a variable that no
    /// other name names. If not, no list of generics can declare them as the source uses them.
    pub(crate) fn keeps_written_generics(&self) -> bool {
        let named = &self.named_tys;
        named.iter().all(Option::is_some) && named.iter().all_unique()
    }

    /// An environment that shows types with these names, where they are read.
    pub(crate) fn type_display_env(&self) -> TypeDisplayEnv<'_, 'a> {
        TypeDisplayEnv::new(&self.env, &self.ty_var_names).with_eff_var_names(&self.eff_var_names)
    }

    /// The list of its own generics as a source declares them, none if it has none.
    pub(crate) fn own_generic_param_list(&self) -> Option<String> {
        let name = |name: &Ustr| escape_identifier(name.as_str());
        let tys = self.own_tys.iter().map(|var| name(&self.ty_var_names[var]));
        let effs = self.own_effs.iter();
        let effs = effs.map(|var| name(&self.eff_var_names[var]));
        format_generic_param_list(&tys.collect_vec(), &effs.collect_vec())
    }

    /// Its own type quantifiers, the written ones first, in order.
    pub(crate) fn own_ty_quantifiers(&self) -> &[TypeVar] {
        &self.own_tys
    }

    /// Its own effect quantifiers, the written ones first, in order.
    pub(crate) fn own_eff_quantifiers(&self) -> &[EffectVar] {
        &self.own_effs
    }

    /// Its own type quantifiers that its source does not write.
    pub(crate) fn inferred_ty_quantifiers(&self) -> &[TypeVar] {
        &self.own_tys[self.written_ty_count..]
    }

    /// Its own effect quantifiers that its source does not write.
    pub(crate) fn inferred_eff_quantifiers(&self) -> &[EffectVar] {
        &self.own_effs[self.written_eff_count..]
    }

    /// Its own requirements.
    pub(crate) fn own_requirements(&self) -> &'a [PubTypeConstraint] {
        self.own_requirements
    }

    /// Its `where` clause as written, if it writes one.
    pub(crate) fn written_where(&self) -> Option<&'a WrittenWhereClause> {
        self.written_where.as_ref().map(|(written, _)| *written)
    }

    /// The requirements that its written `where` clause states: those that it writes, but for
    /// the impl itself in the clause of an impl.
    pub(crate) fn stated_requirements(&self) -> &[PubTypeConstraint] {
        self.written_where
            .as_ref()
            .map_or(&[], |(_, stated)| stated)
    }
}

/// The variables of an impl that the solver selects by the key `blanket`, if it has one.
fn impl_vars(blanket: Option<&BlanketTraitImplSubKey>) -> (Vec<TypeVar>, Vec<EffectVar>) {
    let (ty_count, eff_count) = blanket.map_or((0, 0), |key| (key.ty_var_count, key.eff_var_count));
    var_ranges(ty_count, eff_count)
}

/// The first `ty_count` type and `eff_count` effect variables, as an impl numbers its own.
fn var_ranges(ty_count: u32, eff_count: u32) -> (Vec<TypeVar>, Vec<EffectVar>) {
    (
        (0..ty_count).map(TypeVar::new).collect(),
        (0..eff_count).map(EffectVar::new).collect(),
    )
}

/// The impl of `module` that defines the function `id` as one of its methods, if any: one that
/// the solver selects by a key, and whose variables are what the method quantifies. A dictionary
/// materialized from a blanket impl lists the methods of that impl without defining them. Nor does
/// an impl define a function that it shares with others, which is generic over what each applies
/// it to, as the `Value` impls of function types do.
fn defining_impl(module: &Module, id: LocalFunctionId) -> Option<&TraitImpl> {
    let scheme = &module.functions[id.as_index()].definition.ty_scheme;
    let defines = |selectable: &SelectableImpl<'_>| {
        let (ty_vars, eff_vars) = impl_vars(selectable.blanket);
        selectable.imp.methods.contains(&id)
            && scheme.ty_quantifiers == ty_vars
            && scheme.eff_quantifiers.len() == eff_vars.len()
    };
    let mut impls = module.impls.selectable();
    impls.find(defines).map(|selectable| selectable.imp)
}

/// The function in whose body the function `id` of `module`, a lambda, is written: recorded, as
/// nothing published tells it.
fn enclosing_function(module: &Module, id: LocalFunctionId) -> Option<LocalFunctionId> {
    let function = &module.functions[id.as_index()];
    function.spans.as_ref().and_then(|spans| spans.enclosing)
}
