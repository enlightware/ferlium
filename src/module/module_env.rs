// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{cell::RefCell, fmt};

use ustr::{Ustr, ustr};

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::{self, UstrSpan},
    compiler::{CompilationCapabilities, MirOptimization, error::InternalCompilationError},
    format::{FormatWith, escape_identifier, write_identifier},
    hir::function::CallableDefinition,
    internal_compilation_error,
    mir::InlineSites,
    module::{
        FunctionId, GenericScope, Module, ModuleFunction, ModuleId, Modules, ProjectionEntry,
        ProjectionKey, ProjectionOrigin, ProjectionReceiverKey, SubscriptId,
        SubscriptMemberFunctionKind, TraitId, Traits, TypeDefId, TypeDefSlots, Visibility,
        disambiguated_subscript_member_function_name, id::Id, path::Path,
        stable_generated_name_hash, type_alias_name::find_generic_alias_name_with,
    },
    std::{STD_MODULE_ID, core_traits_names::TRIVIAL_COPY_TRAIT_NAME},
    types::{
        effects::{EffType, EffectVar},
        r#trait::{Trait, TraitAssociatedConstIndex, TraitMethodIndex},
        r#type::{
            BareNativeTypeB, FnArgType, NativeType, SubscriptMemberConvention, Type,
            TypeAliasEntry, TypeAliases, TypeDef, TypeDefSlot, TypeVar,
        },
        type_properties::{TypeDefEnv, TypePropertyEnv, trivial_copy_impl_key},
        type_scheme::PubTypeConstraint,
        typing_env::TraitMethodDescription,
    },
};

/// A written constructor alias and its expanded type before instantiation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstructorAlias {
    pub name: UstrSpan,
    pub ty: Type,
}

/// A nominal constructor, with the expanded type when reached through an alias.
/// The alias can fix, repeat or reorder arguments of the original declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NamedConstructor {
    pub def: TypeDefId,
    pub alias: Option<ConstructorAlias>,
}

#[derive(Debug, Clone, Copy)]
pub enum TypeDefLookupResult {
    Enum(NamedConstructor, Ustr),
    Struct(NamedConstructor),
    VariantAlias(ConstructorAlias, Ustr),
}

fn unavailable_type_def<T>(id: TypeDefId) -> T {
    panic!("Type definition #{}:{} is unavailable", id.module, id.index)
}

fn unavailable_trait<T>(id: TraitId) -> T {
    panic!("Trait #{}:{} is unavailable", id.module, id.index)
}

/// Compiled named modules in the environment, preserving registry order.
pub(crate) fn named_modules_in_environment<'a>(
    modules: &'a Modules,
    environment: &'a FxHashSet<ModuleId>,
) -> impl Iterator<Item = (&'a Path, &'a Module)> {
    modules.iter_named().filter_map(|(path, entry)| {
        let module = entry.module()?;
        environment
            .contains(&module.module_id())
            .then_some((path, module))
    })
}

fn visible_projection_entry(
    module: &Module,
    current_module: ModuleId,
    key: ProjectionKey,
    entry: ProjectionEntry,
) -> Option<ProjectionEntry> {
    (module.module_id() == current_module || entry.visibility == Visibility::Public)
        .then_some(entry)
        .filter(|entry| entry.origin == ProjectionOrigin::Explicit)
        .filter(|_| module.get_projection_subscript(key).is_some())
}

#[derive(Clone, Copy, Debug)]
pub struct ModuleEnv<'m> {
    pub(crate) current: &'m Module,
    pub(crate) modules: &'m Modules,
    unsafe_allowed: bool,
}

/// What the path of a written type names.
pub(crate) enum TypeItem<'a> {
    Alias(&'a TypeAliasEntry),
    TypeDef(TypeDefId),
    BareNative(BareNativeTypeB),
}

impl TypeItem<'_> {
    fn named_constructor(&self, name: UstrSpan) -> Option<NamedConstructor> {
        match self {
            Self::TypeDef(def) => Some(NamedConstructor {
                def: *def,
                alias: None,
            }),
            Self::Alias(entry) => Some(NamedConstructor {
                def: entry.ty.data().as_named()?.def,
                alias: Some(ConstructorAlias { name, ty: entry.ty }),
            }),
            Self::BareNative(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ModuleIdentity<'m> {
    pub(crate) id: ModuleId,
    pub(crate) path: &'m Path,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct CurrentTypeItems<'m> {
    pub(crate) module: ModuleIdentity<'m>,
    pub(crate) type_aliases: &'m TypeAliases,
    pub(crate) type_defs: &'m TypeDefSlots,
    pub(crate) traits: &'m Traits,
    pub(crate) projection_subscripts: &'m FxHashMap<ProjectionKey, ProjectionEntry>,
    pub(crate) environment: &'m FxHashSet<ModuleId>,
}

impl<'m> CurrentTypeItems<'m> {
    pub(crate) fn new(
        module: ModuleIdentity<'m>,
        type_aliases: &'m TypeAliases,
        type_defs: &'m TypeDefSlots,
        traits: &'m Traits,
        projection_subscripts: &'m FxHashMap<ProjectionKey, ProjectionEntry>,
        environment: &'m FxHashSet<ModuleId>,
    ) -> Self {
        Self {
            module,
            type_aliases,
            type_defs,
            traits,
            projection_subscripts,
            environment,
        }
    }

    pub(crate) fn new_from_module(current: &'m Module) -> Self {
        Self::new(
            ModuleIdentity {
                id: current.module_id(),
                path: current.path(),
            },
            &current.type_aliases,
            &current.type_defs,
            &current.traits,
            &current.projection_subscripts,
            &current.environment,
        )
    }

    pub(crate) fn type_def(self, id: TypeDefId) -> Option<&'m TypeDef> {
        if id.module == self.module.id {
            self.type_defs.get(id.index).map(TypeDefSlot::def)
        } else {
            None
        }
    }

    pub(crate) fn trait_def(self, id: TraitId) -> Option<&'m Trait> {
        if id.module == self.module.id {
            self.traits.get(id.index)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct QualifiedNameEnv<'m> {
    pub(crate) current: CurrentTypeItems<'m>,
    pub(crate) modules: &'m Modules,
    /// The names of the type and effect variables that a readable name writes, if a source names
    /// them; a variable without a name is written by its position, as an identity writes them all.
    var_names: Option<VarNames<'m>>,
    /// Whether this writes an identity, which tells apart types that a readable name does not:
    /// a subscript member that yields quietly from one that yields.
    pub(crate) writes_identity: bool,
}

type VarNames<'m> = (&'m FxHashMap<TypeVar, Ustr>, &'m FxHashMap<EffectVar, Ustr>);

impl<'m> QualifiedNameEnv<'m> {
    pub(crate) fn new(current: CurrentTypeItems<'m>, modules: &'m Modules) -> Self {
        Self {
            current,
            modules,
            var_names: None,
            writes_identity: false,
        }
    }

    /// This environment, writing the variables of `scope` by their names in readable names.
    pub(crate) fn naming_variables_of<'s>(self, scope: &'s GenericScope<'_>) -> QualifiedNameEnv<'s>
    where
        'm: 's,
    {
        QualifiedNameEnv {
            current: self.current,
            modules: self.modules,
            var_names: Some((scope.ty_var_names(), scope.eff_var_names())),
            writes_identity: false,
        }
    }

    /// This environment, writing every variable by its position, as an identity does: a name
    /// given in a source does not make an item another one.
    fn positional(self) -> Self {
        Self {
            var_names: None,
            writes_identity: true,
            ..self
        }
    }

    pub(crate) fn fmt_type_var(&self, var: TypeVar, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.var_names.and_then(|(tys, _)| tys.get(&var)) {
            Some(name) => write_identifier(f, name.as_str()),
            None => write!(f, "{var}"),
        }
    }

    pub(crate) fn fmt_effect_var(&self, var: EffectVar, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.var_names.and_then(|(_, effs)| effs.get(&var)) {
            Some(name) => write_identifier(f, name.as_str()),
            None => write!(f, "{var}"),
        }
    }

    pub(crate) fn new_from_module(current: &'m Module, modules: &'m Modules) -> Self {
        Self::new(CurrentTypeItems::new_from_module(current), modules)
    }

    fn format_module_prefix(&self, module_id: ModuleId) -> String {
        if module_id == self.current.module.id {
            self.current.module.path.to_string()
        } else {
            self.modules
                .get_name(module_id)
                .map(ToString::to_string)
                .unwrap_or_else(|| format!("#{module_id}"))
        }
    }

    pub(crate) fn type_def_name(&self, id: TypeDefId) -> Option<Ustr> {
        if id.module == self.current.module.id {
            self.current.type_defs.get(id.index).map(TypeDefSlot::name)
        } else {
            self.modules
                .get(id.module)
                .and_then(|entry| entry.module())
                .and_then(|module| module.try_type_def_name(id))
        }
    }

    pub(crate) fn format_type_def_id(&self, id: TypeDefId) -> String {
        let name = self
            .type_def_name(id)
            .map(|name| name.to_string())
            .unwrap_or_else(|| format!("#{}", id.index));
        format!("{}::{name}", self.format_module_prefix(id.module))
    }

    pub(crate) fn trait_name(&self, id: TraitId) -> Option<Ustr> {
        if id.module == self.current.module.id {
            self.current
                .traits
                .get(id.index)
                .map(|trait_def| trait_def.name)
        } else {
            self.modules
                .get(id.module)
                .and_then(|entry| entry.module())
                .and_then(|module| module.try_trait_name(id))
        }
    }

    pub(crate) fn format_trait_id(&self, id: TraitId, fallback: Ustr) -> String {
        let name = self.trait_name(id).unwrap_or(fallback).to_string();
        format!("{}::{name}", self.format_module_prefix(id.module))
    }

    fn format_item_name_readable(&self, module_id: ModuleId, name: &str) -> String {
        if module_id == self.current.module.id {
            name.to_owned()
        } else {
            format!("{}::{name}", self.format_module_prefix(module_id))
        }
    }

    fn format_type_def_id_readable(&self, id: TypeDefId) -> String {
        let name = self
            .type_def_name(id)
            .map(|name| name.to_string())
            .unwrap_or_else(|| format!("#{}", id.index));
        self.format_item_name_readable(id.module, &name)
    }

    fn format_trait_id_readable(&self, id: TraitId, fallback: Ustr) -> String {
        let name = self.trait_name(id).unwrap_or(fallback);
        self.format_item_name_readable(id.module, name.as_str())
    }

    pub(crate) fn bare_native_name(&self, native: &BareNativeTypeB) -> Option<String> {
        if let Some(name) = self.current.type_aliases.get_bare_native_name(native) {
            return Some(format!(
                "{}::{name}",
                self.format_module_prefix(self.current.module.id)
            ));
        }

        named_modules_in_environment(self.modules, self.current.environment).find_map(
            |(mod_path, module)| {
                module
                    .type_aliases
                    .get_bare_native_name(native)
                    .map(|ty_name| format!("{mod_path}::{ty_name}"))
            },
        )
    }

    pub(crate) fn native_type_name(&self, native: &NativeType) -> Option<String> {
        if let Some(name) = self.current.type_aliases.get_native_name(native) {
            return Some(format!(
                "{}::{name}",
                self.format_module_prefix(self.current.module.id)
            ));
        }

        named_modules_in_environment(self.modules, self.current.environment).find_map(
            |(mod_path, module)| {
                module
                    .type_aliases
                    .get_native_name(native)
                    .map(|ty_name| format!("{mod_path}::{ty_name}"))
            },
        )
    }

    pub(crate) fn format_type(&self, ty: Type) -> String {
        ty.format_with(self).to_string()
    }

    fn format_effect(eff: &EffType) -> String {
        match eff.as_single() {
            Some(effect) => effect.to_string(),
            None if eff.is_empty() => "()".to_string(),
            None => format!("({eff})"),
        }
    }

    fn format_constraint(&self, constraint: &PubTypeConstraint) -> String {
        match constraint {
            PubTypeConstraint::TupleAtIndexIs {
                tuple_ty,
                index,
                element_ty,
                ..
            } => format!(
                "tuple-at-index({}, {}, {})",
                self.format_type(*tuple_ty),
                index,
                self.format_type(*element_ty)
            ),
            PubTypeConstraint::ProjectionSubscriptIs {
                requirement,
                field,
                subscript_ty,
                ..
            } => format!(
                "projection-subscript({:?}, {}, {}, {})",
                requirement,
                self.format_type(subscript_ty.receiver_ty()),
                field,
                self.format_type(Type::subscript_type(subscript_ty.clone()))
            ),
            PubTypeConstraint::TypeHasVariant {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => format!(
                "type-has-variant({}, {}, {})",
                self.format_type(*variant_ty),
                tag,
                self.format_type(*payload_ty)
            ),
            PubTypeConstraint::VariantPayloadLayout {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => format!(
                "variant-payload-layout({}, {}, {})",
                self.format_type(*variant_ty),
                tag,
                self.format_type(*payload_ty)
            ),
            PubTypeConstraint::VariantPayloadStorage {
                variant_ty,
                tag,
                payload_ty,
                ..
            } => format!(
                "variant-payload-storage({}, {}, {})",
                self.format_type(*variant_ty),
                tag,
                self.format_type(*payload_ty)
            ),
            PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } => format!(
                "have-trait({}, inputs=[{}], outputs=[{}], effects=[{}])",
                self.format_trait_id(*trait_id, ustr("#trait")),
                self.format_type_list(input_tys),
                self.format_type_list(output_tys),
                Self::format_effect_list(output_effs)
            ),
        }
    }

    fn format_type_list(&self, tys: &[Type]) -> String {
        tys.iter()
            .map(|ty| self.format_type(*ty))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn format_fn_arg_list(&self, args: &[FnArgType]) -> String {
        args.iter()
            .map(|arg| arg.format_with(self).to_string())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn format_effect_list(effs: &[EffType]) -> String {
        effs.iter()
            .map(Self::format_effect)
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn format_constraint_list(&self, constraints: &[PubTypeConstraint]) -> String {
        constraints
            .iter()
            .map(|constraint| self.format_constraint(constraint))
            .collect::<Vec<_>>()
            .join("; ")
    }

    fn impl_name(&self, trait_id: TraitId, trait_def: &Trait, input_tys: &[Type]) -> String {
        let mut s = format!(
            "{}<",
            self.format_trait_id_readable(trait_id, trait_def.name)
        );
        for (i, ty) in input_tys.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(&self.format_type(*ty));
        }
        s.push('>');
        s
    }

    pub(crate) fn qualified_impl_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: &[Type],
    ) -> String {
        format!(
            "{}::{}",
            self.format_module_prefix(self.current.module.id),
            self.impl_name(trait_id, trait_def, input_tys)
        )
    }

    fn qualified_trait_item_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        item_name: Ustr,
        input_tys: &[Type],
    ) -> String {
        format!(
            "{}::{item_name}",
            self.impl_name(trait_id, trait_def, input_tys)
        )
    }

    pub(crate) fn qualified_method_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        index: TraitMethodIndex,
        input_tys: &[Type],
    ) -> String {
        self.qualified_trait_item_name(trait_id, trait_def, trait_def.method(index).0, input_tys)
    }

    pub(crate) fn qualified_associated_const_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        index: TraitAssociatedConstIndex,
        input_tys: &[Type],
    ) -> String {
        self.qualified_trait_item_name(
            trait_id,
            trait_def,
            trait_def.associated_const(index).name,
            input_tys,
        )
    }

    pub(crate) fn qualified_named_subscript_name(&self, module_id: ModuleId, name: Ustr) -> String {
        self.format_item_name_readable(module_id, name.as_str())
    }

    pub(crate) fn qualified_projection_subscript_name(&self, key: ProjectionKey) -> String {
        let receiver = match key.receiver {
            ProjectionReceiverKey::Structural(ty) => self.format_type(ty),
            ProjectionReceiverKey::Nominal(type_def) => self.format_type_def_id_readable(type_def),
        };
        format!("{receiver}.{}", key.field)
    }

    /// Qualifies a readable subscript name with the module that owns its symbolic MIR identity.
    pub(crate) fn fully_qualified_subscript_name(
        &self,
        module_id: ModuleId,
        readable_name: &str,
    ) -> String {
        format!("{}::{readable_name}", self.format_module_prefix(module_id))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn disambiguated_impl_method_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        index: TraitMethodIndex,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        ty_var_count: u32,
        eff_var_count: u32,
        constraints: &[PubTypeConstraint],
    ) -> String {
        let readable_name = self.qualified_method_name(trait_id, trait_def, index, input_tys);
        let canonical = self.positional();
        let canonical_identity = format!(
            "trait={}; method={}; inputs=[{}]; outputs=[{}]; effects=[{}]; ty_vars={}; eff_vars={}; constraints=[{}]",
            canonical.format_trait_id(trait_id, trait_def.name),
            trait_def.method(index).0,
            canonical.format_type_list(input_tys),
            canonical.format_type_list(output_tys),
            Self::format_effect_list(output_effs),
            ty_var_count,
            eff_var_count,
            canonical.format_constraint_list(constraints)
        );
        format!(
            "{readable_name}#impl:{:08x}",
            stable_generated_name_hash(&canonical_identity)
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn disambiguated_impl_associated_const_name(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        index: TraitAssociatedConstIndex,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        ty_var_count: u32,
        eff_var_count: u32,
        constraints: &[PubTypeConstraint],
    ) -> String {
        let associated_const = trait_def.associated_const(index);
        let readable_name =
            self.qualified_associated_const_name(trait_id, trait_def, index, input_tys);
        let canonical = self.positional();
        let canonical_identity = format!(
            "trait={}; associated_const={}; inputs=[{}]; outputs=[{}]; effects=[{}]; ty_vars={}; eff_vars={}; constraints=[{}]",
            canonical.format_trait_id(trait_id, trait_def.name),
            associated_const.name,
            canonical.format_type_list(input_tys),
            canonical.format_type_list(output_tys),
            Self::format_effect_list(output_effs),
            ty_var_count,
            eff_var_count,
            canonical.format_constraint_list(constraints)
        );
        format!(
            "{readable_name}#impl:{:08x}",
            stable_generated_name_hash(&canonical_identity)
        )
    }

    /// The names of the getters of the associated constants of an impl.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn impl_associated_const_names(
        &self,
        trait_id: TraitId,
        trait_def: &Trait,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        ty_var_count: u32,
        eff_var_count: u32,
        constraints: &[PubTypeConstraint],
    ) -> Vec<Ustr> {
        (0..trait_def.associated_const_count())
            .map(TraitAssociatedConstIndex::from_index)
            .map(|index| {
                self.disambiguated_impl_associated_const_name(
                    trait_id,
                    trait_def,
                    index,
                    input_tys,
                    output_tys,
                    output_effs,
                    ty_var_count,
                    eff_var_count,
                    constraints,
                )
                .into()
            })
            .collect()
    }

    pub(crate) fn disambiguated_subscript_member_name(
        &self,
        readable_subscript_name: &str,
        member_kind: SubscriptMemberFunctionKind,
        definition: &CallableDefinition,
        provenance: SubscriptMemberConvention,
    ) -> String {
        let ty_scheme = &definition.ty_scheme;
        let fn_ty = &ty_scheme.ty;
        let canonical_identity = format!(
            "subscript={}; member={}; args=[{}]; return={}; effects=[{}]; result={:?}; provenance={:?}; ty_vars={}; eff_vars={}; constraints=[{}]",
            readable_subscript_name,
            member_kind.keyword(),
            self.format_fn_arg_list(&fn_ty.args),
            self.format_type(fn_ty.ret),
            Self::format_effect(&fn_ty.effects),
            definition.result_convention,
            provenance,
            ty_scheme.ty_quantifiers.len(),
            ty_scheme.eff_quantifiers.len(),
            self.format_constraint_list(&ty_scheme.constraints)
        );
        disambiguated_subscript_member_function_name(
            readable_subscript_name,
            member_kind,
            &canonical_identity,
        )
    }
}

impl<'m> ModuleEnv<'m> {
    pub(crate) fn new(current: &'m Module, modules: &'m Modules) -> Self {
        Self {
            current,
            modules,
            unsafe_allowed: CompilationCapabilities::default().allows_unsafe(current.module_id()),
        }
    }

    /// The inline chains of `module`'s MIR, which its bodies' spans index.
    pub(crate) fn inline_sites(self, module: ModuleId) -> &'m RefCell<InlineSites> {
        self.modules
            .get(module)
            .unwrap_or_else(|| panic!("module {module} is not registered"))
            .artifacts()
            .inline_sites()
    }

    pub(crate) fn with_capabilities(mut self, capabilities: CompilationCapabilities) -> Self {
        self.unsafe_allowed = capabilities.allows_unsafe(self.current.module_id());
        self
    }

    pub(crate) fn allows_unsafe(&self) -> bool {
        self.unsafe_allowed
    }

    /// Resolve a module identity while treating the completed candidate module as current.
    ///
    /// Backend lowering uses this before the candidate replaces the registry placeholder.
    pub(crate) fn module_by_id(&self, module_id: ModuleId) -> Option<&'m Module> {
        if module_id == self.current.module_id() {
            Some(self.current)
        } else {
            self.modules.get(module_id).and_then(|entry| entry.module())
        }
    }

    /// The generated name of the specialization `id` names, if it names one.
    ///
    /// Specializations live in the optimized MIR artifacts rather than the module's function table,
    /// so this is the only way to put a name on one. Returns `None` while a module is being
    /// optimized — its optimized artifacts are not installed yet — which is correct: only
    /// already-declared functions are named at that point.
    pub(crate) fn specialization_name(&self, id: FunctionId) -> Option<Ustr> {
        let entry = self.modules.get(id.module)?;
        entry.module()?;
        Some(
            entry
                .artifacts()
                .mir(MirOptimization::Enabled)?
                .specialization(id.function)?
                .name,
        )
    }

    pub fn type_alias_name(&self, ty: Type) -> Option<String> {
        self.type_alias_name_with(ty, |ty| ty.format_with(self).to_string())
    }

    /// The alias that a source writes here for `ty`, with its arguments that `format_type`
    /// writes, if one names it: one of this module, or else one of a module it uses.
    pub fn type_alias_name_with(
        &self,
        ty: Type,
        mut format_type: impl FnMut(Type) -> String,
    ) -> Option<String> {
        if let Some(name) = self.current.type_aliases.get_name(ty) {
            return Some(escape_identifier(name.as_str()));
        }
        let any = |_| true;
        if let Some(alias_name) =
            find_generic_alias_name_with(self.current, ty, any, &mut format_type)
        {
            return Some(alias_name.rendered);
        }
        self.used_type_alias_name_with(ty, format_type)
    }

    /// The alias of a module used here that a source writes here for `ty`, with its arguments
    /// that `format_type` writes, if one names it. An alias is only one spelling of a type: one
    /// that this module cannot reach is no spelling here.
    pub(crate) fn used_type_alias_name_with(
        &self,
        ty: Type,
        mut format_type: impl FnMut(Type) -> String,
    ) -> Option<String> {
        let here = self.current.module_id();
        if let Some(name) = named_modules_in_environment(self.modules, &self.current.environment)
            .find_map(|(_, module)| {
                let reachable = |name| module.is_symbol_accessible_from(name, here);
                let ty_name = module.type_aliases.get_name_where(ty, reachable)?;
                let rendered = escape_identifier(ty_name.as_str());
                Some(self.written_alias_name(ty_name, module.module_id(), rendered))
            })
        {
            return Some(name);
        }

        named_modules_in_environment(self.modules, &self.current.environment)
            .filter_map(|(_, module)| {
                let reachable = |name| module.is_symbol_accessible_from(name, here);
                let alias_name =
                    find_generic_alias_name_with(module, ty, reachable, &mut format_type)?;
                let module_id = module.module_id();
                let rendered =
                    self.written_alias_name(alias_name.name, module_id, alias_name.rendered);
                Some((alias_name.score, rendered))
            })
            .max_by(|left, right| left.0.cmp(&right.0).then_with(|| right.1.cmp(&left.1)))
            .map(|(_, rendered)| rendered)
    }

    pub fn bare_native_name(&self, native: &BareNativeTypeB) -> Option<String> {
        if let Some(name) = self.current.type_aliases.get_bare_native_name(native) {
            return Some(escape_identifier(name.as_str()));
        }
        named_modules_in_environment(self.modules, &self.current.environment).find_map(
            |(_, module)| {
                let name = module.type_aliases.get_bare_native_name(native)?;
                Some(self.written_bare_native_name(name, module.module_id()))
            },
        )
    }

    pub fn type_alias_type(
        &self,
        path: &ast::Path,
    ) -> Result<Option<Type>, InternalCompilationError> {
        Ok(self
            .get_module_member(&path.segments, &|name, module| {
                module.get_type_alias(ustr(name))
            })?
            .and_then(|(_, entry)| entry.generic_params.is_empty().then_some(entry.ty)))
    }

    /// Like [`Self::type_alias_type`], but also returns the source [`ModuleId`] when the alias
    /// is defined in another module (`None` means it belongs to the current module).
    /// Returns the full [`TypeAliasEntry`] to support generic aliases.
    pub fn type_alias_with_module<'a>(
        &'a self,
        path: &'a ast::Path,
    ) -> Result<Option<(Option<ModuleId>, &'a TypeAliasEntry)>, InternalCompilationError> {
        self.get_module_member(&path.segments, &|name, module| {
            module.get_type_alias(ustr(name))
        })
    }

    /// Look up a bare native type alias by path, returning the bare native type and the source
    /// module id (None means the current module).
    pub fn bare_native_type_alias_with_module(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, BareNativeTypeB)>, InternalCompilationError> {
        self.get_module_member(&path.segments, &|name, module| {
            module.get_bare_native_type_alias(ustr(name))
        })
    }

    /// Return whether an unsafe item is unavailable from the module currently being compiled.
    pub fn is_unsafe_item_unavailable_in_current_context(
        &self,
        module_id: Option<ModuleId>,
        name: Ustr,
    ) -> bool {
        if self.allows_unsafe() {
            return false;
        }

        let Some(module_id) = module_id else {
            return false;
        };
        if module_id != STD_MODULE_ID {
            return false;
        }

        self.modules
            .get(module_id)
            .and_then(|entry| entry.module())
            .is_some_and(|module| module.is_unsafe_item(name))
    }

    /// Look up all kinds of type together so an explicit import takes precedence
    /// over a wildcard import even when one names an alias and the other an enum.
    pub(crate) fn type_item<'a>(
        &'a self,
        path: &'a ast::Path,
    ) -> Result<Option<(Option<ModuleId>, TypeItem<'a>)>, InternalCompilationError> {
        self.type_item_for_segments(&path.segments)
    }

    fn type_item_for_segments<'a>(
        &'a self,
        segments: &'a [UstrSpan],
    ) -> Result<Option<(Option<ModuleId>, TypeItem<'a>)>, InternalCompilationError> {
        self.get_module_member(segments, &|name, module| {
            let name = ustr(name);
            if let Some(entry) = module.get_type_alias(name) {
                return Some(TypeItem::Alias(entry));
            }
            if let Some(id) = module.get_type_def_id(name) {
                return Some(TypeItem::TypeDef(id));
            }
            module
                .get_bare_native_type_alias(name)
                .map(TypeItem::BareNative)
        })
    }

    /// Whether the unqualified `name` names a type here.
    pub(crate) fn names_type(&self, name: Ustr) -> bool {
        let path = ast::Path::single(name, Location::new_synthesized());
        // A name that several used modules give names one too.
        !matches!(self.type_item(&path), Ok(None))
    }

    /// The name that a written type gives to the named type `id` here: its own if that names it
    /// here, or else the one that its module qualifies.
    pub(crate) fn written_type_def_name(&self, id: TypeDefId) -> Option<String> {
        let name = self.try_type_def_name(id)?;
        let escaped = escape_identifier(name.as_str());
        Some(self.written_item_name(name, escaped, id.module, |path| {
            matches!(self.type_item(path), Ok(Some((_, TypeItem::TypeDef(def)))) if def == id)
        }))
    }

    /// The name that a written type gives here to the alias `name` of `module`, which `rendered`
    /// writes with its arguments.
    fn written_alias_name(&self, name: Ustr, module: ModuleId, rendered: String) -> String {
        self.written_item_name(name, rendered, module, |path| {
            matches!(self.type_item(path), Ok(Some((found, TypeItem::Alias(_))))
                if found.unwrap_or(self.current.module_id()) == module)
        })
    }

    /// The name that a written type gives here to the bare native alias `name` of `module`.
    fn written_bare_native_name(&self, name: Ustr, module: ModuleId) -> String {
        let escaped = escape_identifier(name.as_str());
        self.written_item_name(name, escaped, module, |path| {
            matches!(self.type_item(path), Ok(Some((found, TypeItem::BareNative(_))))
                if found.unwrap_or(self.current.module_id()) == module)
        })
    }

    /// The name that a source gives here to the trait `id`.
    pub(crate) fn written_trait_name(&self, id: TraitId) -> String {
        let name = self.trait_name(id);
        let escaped = escape_identifier(name.as_str());
        self.written_item_name(
            name,
            escaped,
            id.module,
            |path| matches!(self.trait_id_with_module(path), Ok(Some((_, found))) if found == id),
        )
    }

    /// How a source writes here the item `name` of `module`, which `rendered` writes escaped: by
    /// its name if that names it here, as `names` tells of a path, or else after the path of its
    /// module. An item private to its module gets that path too: no path names it here, and its
    /// name alone could name another item.
    fn written_item_name(
        &self,
        name: Ustr,
        rendered: String,
        module: ModuleId,
        names: impl Fn(&ast::Path) -> bool,
    ) -> String {
        let bare = ast::Path::single(name, Location::new_synthesized());
        if module == self.current.module_id() || names(&bare) {
            return rendered;
        }
        match self.modules.get_name(module) {
            Some(path) if !path.segments.is_empty() => {
                let prefix = path.segments.iter();
                let prefix = prefix.map(|segment| escape_identifier(segment.as_str()));
                prefix.chain([rendered]).collect::<Vec<_>>().join("::")
            }
            _ => rendered,
        }
    }

    pub fn type_def_with_module(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, TypeDefId)>, InternalCompilationError> {
        self.get_module_member(&path.segments, &|name, module| {
            module.get_type_def_id(ustr(name))
        })
    }

    fn type_def_module(&self, id: TypeDefId) -> Option<&Module> {
        if id.module == self.current.module_id() {
            Some(self.current)
        } else {
            self.modules.get(id.module).and_then(|entry| entry.module())
        }
    }

    pub fn type_def_name(&self, id: TypeDefId) -> Ustr {
        self.try_type_def_name(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def_name(&self, id: TypeDefId) -> Option<Ustr> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def_name(id))
    }

    pub fn type_def_param_names(&self, id: TypeDefId) -> impl ExactSizeIterator<Item = Ustr> + '_ {
        self.try_type_def_param_names(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def_param_names(
        &self,
        id: TypeDefId,
    ) -> Option<impl ExactSizeIterator<Item = Ustr> + '_> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def_param_names(id))
    }

    pub fn type_def_param_spans(
        &self,
        id: TypeDefId,
    ) -> impl ExactSizeIterator<Item = Location> + '_ {
        self.try_type_def_param_spans(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def_param_spans(
        &self,
        id: TypeDefId,
    ) -> Option<impl ExactSizeIterator<Item = Location> + '_> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def_param_spans(id))
    }

    pub fn type_def_effect_param_count(&self, id: TypeDefId) -> usize {
        self.try_type_def_effect_param_count(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def_effect_param_count(&self, id: TypeDefId) -> Option<usize> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def_effect_param_count(id))
    }

    pub fn type_def_span(&self, id: TypeDefId) -> Location {
        self.try_type_def_span(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def_span(&self, id: TypeDefId) -> Option<Location> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def_span(id))
    }

    pub fn type_def(&self, id: TypeDefId) -> &TypeDef {
        self.try_type_def(id)
            .unwrap_or_else(|| unavailable_type_def(id))
    }

    pub fn try_type_def(&self, id: TypeDefId) -> Option<&TypeDef> {
        self.type_def_module(id)
            .and_then(|module| module.try_type_def(id))
    }

    /// The module that defines the subscript `subscript_id`.
    pub fn subscript_owner_module(&self, subscript_id: SubscriptId) -> &'m Module {
        if subscript_id.module == self.current.module_id() {
            self.current
        } else {
            self.modules
                .get(subscript_id.module)
                .and_then(|entry| entry.module())
                .expect("subscript module should be loaded")
        }
    }

    /// Resolve an explicit projection implementation visible from the current module.
    pub fn projection_subscript(&self, key: ProjectionKey) -> Option<SubscriptId> {
        self.current
            .get_projection_subscript(key)
            .filter(|entry| entry.origin == ProjectionOrigin::Explicit)
            .map(|entry| SubscriptId::new(self.current.module_id(), entry.subscript))
            .or_else(|| {
                let lookup = |module_id| {
                    if !self.current.environment.contains(&module_id) {
                        return None;
                    }
                    let module = self.modules.get(module_id)?.module()?;
                    visible_projection_entry(
                        module,
                        self.current.module_id(),
                        key,
                        module.get_projection_subscript(key)?,
                    )
                    .map(|entry| SubscriptId::new(module_id, entry.subscript))
                };
                match key.receiver {
                    ProjectionReceiverKey::Nominal(def) => lookup(def.module),
                    ProjectionReceiverKey::Structural(_) => self
                        .modules
                        .enumerate()
                        .find_map(|(module_id, _, _)| lookup(module_id)),
                }
            })
    }

    fn reject_inaccessible_private_repr(
        &self,
        named: NamedConstructor,
        access_span: Location,
    ) -> Result<(), InternalCompilationError> {
        if named.def.module != self.current.module_id()
            && self.type_def(named.def).has_private_repr()
        {
            return Err(internal_compilation_error!(PrivateReprAccess {
                type_def: named.def,
                alias: named.alias.map(|alias| alias.name),
                access_span,
            }));
        }
        Ok(())
    }

    pub fn type_def_for_construction(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, TypeDefLookupResult)>, InternalCompilationError> {
        // Resolve the qualifier exactly as in a type annotation, including local shadowing.
        let Some((&(tag, tag_span), qualifier)) = path.segments.split_last() else {
            return Ok(None);
        };
        let mut unmatched = None;
        if let Some(&name) = qualifier.last()
            && let Some((module_id, item)) = self.type_item_for_segments(qualifier)?
        {
            if let Some(named) = item.named_constructor(name) {
                let def = self.type_def(named.def);
                // An enum with no tags has the representation `never`.
                if def.is_enum() || def.shape_ty() == Type::never() {
                    if def.shape_ty().variant_payload(tag).is_some() {
                        self.reject_inaccessible_private_repr(
                            named,
                            path.span().unwrap_or(def.span),
                        )?;
                        return Ok(Some((module_id, TypeDefLookupResult::Enum(named, tag))));
                    }
                    unmatched = Some((name, def.shape_ty(), Some(named)));
                }
            } else if let TypeItem::Alias(alias) = item
                && alias.ty.data().is_variant()
            {
                if alias.ty.variant_payload(tag).is_some() {
                    let alias = ConstructorAlias { name, ty: alias.ty };
                    return Ok(Some((
                        module_id,
                        TypeDefLookupResult::VariantAlias(alias, tag),
                    )));
                }
                unmatched = Some((name, alias.ty, None));
            }
        }
        // The qualifier may also name a module that exports a struct.
        if let Some((module_id, item)) = self.type_item(path)?
            && let Some(named) = item.named_constructor((tag, tag_span))
            && self.type_def(named.def).is_struct_like()
        {
            self.reject_inaccessible_private_repr(
                named,
                path.span().unwrap_or(self.type_def(named.def).span),
            )?;
            return Ok(Some((module_id, TypeDefLookupResult::Struct(named))));
        }

        if let Some((name, ty, named)) = unmatched {
            // An unknown tag must not reveal the alternatives of a private enum.
            if let Some(named) = named {
                self.reject_inaccessible_private_repr(named, path.span().unwrap_or(tag_span))?;
            }
            return Err(internal_compilation_error!(InvalidVariantName {
                name: tag_span,
                qualifier: Some(name),
                ty,
                valid: (),
            }));
        }
        Ok(None)
    }

    pub fn type_def_type(
        &self,
        path: &ast::Path,
    ) -> Result<Option<Type>, InternalCompilationError> {
        Ok(self.type_def_with_module(path)?.and_then(|(_, type_def)| {
            (self.type_def_param_names(type_def).len() == 0).then(|| Type::named(type_def, vec![]))
        }))
    }

    /// Like [`Self::type_def_type`], but also returns the source [`ModuleId`] when the type
    /// is defined in another module (`None` means it belongs to the current module).
    pub fn type_def_type_with_module(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, Type)>, InternalCompilationError> {
        Ok(self
            .type_def_with_module(path)?
            .and_then(|(module_id, type_def)| {
                (self.type_def_param_names(type_def).len() == 0)
                    .then(|| (module_id, Type::named(type_def, vec![])))
            }))
    }

    /// Get a function from the current module, or other ones, return the ID of the module if other.
    pub fn get_function(
        &'m self,
        path: &'m [UstrSpan],
    ) -> Result<Option<(Option<ModuleId>, &'m ModuleFunction)>, InternalCompilationError> {
        self.get_module_member(path, &|name, module| module.get_function(ustr(name)))
    }

    /// Get a function from the current module, or other ones, return the ID of the module if other.
    pub fn get_program_function(
        &'m self,
        path: &'m [UstrSpan],
    ) -> Result<Option<(Option<ModuleId>, &'m ModuleFunction)>, InternalCompilationError> {
        self.get_module_member(path, &|name, module| module.get_function(ustr(name)))
    }

    /// Resolve a function path to the source module and local function name, applying visibility rules.
    pub fn function_name_with_module(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, Ustr)>, InternalCompilationError> {
        self.find_member_by_path(&path.segments, &|name, module, require_accessible| {
            if require_accessible
                && !module.is_symbol_accessible_from(ustr(name), self.current.module_id())
            {
                return None;
            }

            let name = ustr(name);
            module.get_local_function_id(name).is_some().then_some(name)
        })
    }

    /// Resolve a subscript path to the source module and local subscript name, applying visibility rules.
    pub fn subscript_name_with_module(
        &self,
        path: &ast::Path,
    ) -> Result<Option<(Option<ModuleId>, Ustr)>, InternalCompilationError> {
        self.find_member_by_path(&path.segments, &|name, module, require_accessible| {
            if require_accessible
                && !module.is_symbol_accessible_from(ustr(name), self.current.module_id())
            {
                return None;
            }

            let name = ustr(name);
            module
                .get_local_subscript_id(name)
                .is_some()
                .then_some(name)
        })
    }

    /// Get the trait definition associated to a trait id.
    pub fn trait_def(&self, id: TraitId) -> &Trait {
        self.try_trait_def(id)
            .unwrap_or_else(|| unavailable_trait(id))
    }

    pub fn try_trait_def(&self, id: TraitId) -> Option<&Trait> {
        if let Some(trait_def) = self.current.try_trait_def(id) {
            return Some(trait_def);
        }
        self.modules
            .get(id.module)
            .and_then(|entry| entry.module())
            .and_then(|module| module.try_trait_def(id))
    }

    pub fn trait_name(&self, id: TraitId) -> Ustr {
        self.try_trait_name(id)
            .unwrap_or_else(|| unavailable_trait(id))
    }

    pub fn try_trait_name(&self, id: TraitId) -> Option<Ustr> {
        if let Some(name) = self.current.try_trait_name(id) {
            return Some(name);
        }
        self.modules
            .get(id.module)
            .and_then(|entry| entry.module())
            .and_then(|module| module.try_trait_name(id))
    }

    pub fn get_trait_id(
        &'m self,
        name: UstrSpan,
    ) -> Result<Option<TraitId>, InternalCompilationError> {
        Ok(self
            .trait_id_with_module(&ast::Path::single_tuple(name))?
            .map(|(_, trait_id)| trait_id))
    }

    pub fn trait_id_with_module<'a>(
        &'a self,
        path: &'a ast::Path,
    ) -> Result<Option<(Option<ModuleId>, TraitId)>, InternalCompilationError> {
        self.get_module_member(&path.segments, &|name, module| {
            module.get_trait_id(ustr(name))
        })
    }

    /// Look up a trait in the registered std module by its fully-qualified module id.
    pub fn expect_std_trait_id(&self, name: &str) -> TraitId {
        if self.current.module_id() == STD_MODULE_ID {
            if let Some(id) = self.current.get_trait_id_str(name) {
                return id;
            }
        }
        Module::expect_std_trait_id(self.modules, name)
    }

    /// Get a trait method from the current module, or other ones, return the ID of the module if other.
    pub fn get_trait_method(
        &'m self,
        path: &'m ast::Path,
    ) -> Result<Option<(Option<ModuleId>, TraitMethodDescription<'m>)>, InternalCompilationError>
    {
        match path.segments.as_slice() {
            [] => Ok(None),
            [(method_name, span)] => self.get_unqualified_trait_method(*method_name, *span),
            segments => {
                let ((method_name, _), trait_segments) = segments.split_last().unwrap();
                let Some((module_id, trait_id)) = self
                    .get_module_member(trait_segments, &|name, module| {
                        module.get_trait_id(ustr(name))
                    })?
                else {
                    return Ok(None);
                };
                Ok(self
                    .trait_method_in_trait(trait_id, *method_name)
                    .map(|method| (module_id, method)))
            }
        }
    }

    fn get_unqualified_trait_method(
        &'m self,
        method_name: Ustr,
        span: Location,
    ) -> Result<Option<(Option<ModuleId>, TraitMethodDescription<'m>)>, InternalCompilationError>
    {
        let mut matches = Vec::new();
        self.collect_trait_methods_from_module(None, self.current, method_name, &mut matches);

        for (trait_name, use_data) in &self.current.uses.explicits {
            if let Some((module_id, entry)) = self.modules.get_by_name(&use_data.module)
                && let Some(module) = entry.module()
                && let Some(trait_id) = module.get_trait_id(*trait_name)
                && module.is_trait_accessible_from(trait_id, self.current.module_id(), self.modules)
                && let Some(method) = Self::trait_method_in_definition(
                    trait_id,
                    module.trait_def(trait_id),
                    method_name,
                )
            {
                matches.push((Some(module_id), method));
            }
        }

        for use_data in &self.current.uses.wildcards {
            if let Some((module_id, entry)) = self.modules.get_by_name(&use_data.module)
                && let Some(module) = entry.module()
            {
                self.collect_trait_methods_from_module(
                    Some(module_id),
                    module,
                    method_name,
                    &mut matches,
                );
            }
        }

        matches.sort_by_key(|(_, (trait_id, _, _))| (trait_id.module.0, trait_id.index.0));
        matches.dedup_by_key(|(_, (trait_id, _, _))| *trait_id);

        match matches.len() {
            0 => Ok(None),
            1 => Ok(matches.pop()),
            _ => Err(internal_compilation_error!(AmbiguousTraitMethod {
                method_name,
                trait_refs: matches
                    .into_iter()
                    .map(|(_, (trait_id, _, _))| trait_id)
                    .collect(),
                span,
            })),
        }
    }

    fn collect_trait_methods_from_module(
        &'m self,
        module_id: Option<ModuleId>,
        module: &'m Module,
        method_name: Ustr,
        matches: &mut Vec<(Option<ModuleId>, TraitMethodDescription<'m>)>,
    ) {
        for (trait_id, trait_def) in module.trait_iter() {
            if module_id.is_some()
                && !module.is_trait_accessible_from(
                    trait_id,
                    self.current.module_id(),
                    self.modules,
                )
            {
                continue;
            }
            if let Some(method) = Self::trait_method_in_definition(trait_id, trait_def, method_name)
            {
                matches.push((module_id, method));
            }
        }
    }

    fn trait_method_in_trait(
        &'m self,
        trait_id: TraitId,
        method_name: Ustr,
    ) -> Option<TraitMethodDescription<'m>> {
        let trait_def = self.trait_def(trait_id);
        Self::trait_method_in_definition(trait_id, trait_def, method_name)
    }

    fn trait_method_in_definition(
        trait_id: TraitId,
        trait_def: &'m Trait,
        method_name: Ustr,
    ) -> Option<TraitMethodDescription<'m>> {
        trait_def
            .methods
            .iter_enumerated()
            .find_map(|(index, function)| {
                if function.0 == method_name {
                    Some((trait_id, index, &function.1))
                } else {
                    None
                }
            })
    }

    /// Get a member of a module, by first looking in the current module, and then in others, considering the path.
    fn get_module_member<'a, T>(
        &'a self,
        segments: &'a [UstrSpan],
        getter: &impl Fn(/*name*/ &'a str, /*current*/ &'a Module) -> Option<T>,
    ) -> Result<Option<(Option<ModuleId>, T)>, InternalCompilationError> {
        self.find_member_by_path(segments, &|name, module, require_accessible| {
            if require_accessible
                && !module.is_symbol_accessible_from(ustr(name), self.current.module_id())
            {
                return None;
            }
            getter(name, module)
        })
    }

    fn find_member_by_path<'a, T>(
        &'a self,
        segments: &'a [UstrSpan],
        getter: &impl Fn(&'a str, &'a Module, bool) -> Option<T>,
    ) -> Result<Option<(Option<ModuleId>, T)>, InternalCompilationError> {
        // If the name is not qualified, look in the current module.
        if let [(name, _)] = segments {
            return self.find_unqualified_member(name, getter);
        }
        // The name is qualified, split between path and symbol name.
        if let Some(path) = segments.split_last() {
            let ((sym_name, _), module) = path;
            // Special case when compiling std.
            if let [single_segment] = module
                && single_segment.0 == "std"
                && self.current.module_id() == STD_MODULE_ID
            {
                return self.find_unqualified_member(sym_name, getter);
            }
            // Look into the foreign module, if it exists.
            let path = Path::from_ast_segments(module);
            Ok(
                if let Some((foreign_id, foreign_entry)) = self.modules.get_by_name(&path)
                    && let Some(module) = foreign_entry.module()
                    && let Some(t) = getter(sym_name, module, true)
                {
                    Some((Some(foreign_id), t))
                } else {
                    None
                },
            )
        } else {
            Ok(None)
        }
    }

    fn find_unqualified_member<'a, T>(
        &'a self,
        name: &'a str,
        getter: &impl Fn(&'a str, &'a Module, bool) -> Option<T>,
    ) -> Result<Option<(Option<ModuleId>, T)>, InternalCompilationError> {
        self.current.find_member(name, self.modules, getter)
    }
}

/// Answers from installed modules only, so it is valid once a module has been installed — which is
/// when the MIR optimizer asks. Mid-compilation a module's own `TrivialCopy` impls are not yet
/// visible here, and the trait solver is what sees them.
impl TypePropertyEnv for ModuleEnv<'_> {
    fn has_trivial_copy_impl(&self, ty: Type) -> bool {
        let trait_id = Module::expect_std_trait_id(self.modules, TRIVIAL_COPY_TRAIT_NAME);
        let key = trivial_copy_impl_key(trait_id, ty);
        // Through `module_by_id` so that optimizing std itself, where the impls live in `current`
        // rather than in the registry, answers the same way.
        self.module_by_id(trait_id.module)
            .is_some_and(|module| module.impls.concrete_key_to_id.contains_key(&key))
    }
}

impl TypeDefEnv for ModuleEnv<'_> {
    fn type_def(&self, id: TypeDefId) -> &TypeDef {
        ModuleEnv::type_def(self, id)
    }
}
