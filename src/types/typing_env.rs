// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::mem;

use derive_new::new;
use ustr::{Ustr, ustr};

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::{self, DExprArena, UstrSpan},
    compiler::{
        CompilationCapabilities,
        diagnostics::CompilationWarning,
        error::{InternalCompilationError, UnsafeFeature},
    },
    hir::{
        LoopId, NodeArena, NodeId, UNodeId,
        function::{ArgConvention, CallableDefinition},
    },
    module::{
        FunctionId, LocalDecl, LocalDeclId, LocalDecls, LocalFunctionId, Module, ModuleEnv,
        ModuleId, SubscriptDefinition, SubscriptId, SubscriptMemberKind, TraitId,
        TypeDefLookupResult, UModuleFunction,
    },
    std::{
        STD_MODULE_ID,
        array::array_type as std_array_type,
        value::{VALUE_CLONE_METHOD_INDEX, VALUE_DROP_METHOD_INDEX, is_value_trait},
    },
    types::{
        mutability::MutType,
        r#trait::{Trait, TraitMethodIndex},
        r#type::{CallResultConvention, SubscriptMemberType, SubscriptType, Type, TypeVar},
        type_inference::substitution::InstSubst,
        type_scheme::ConstraintOrigin,
    },
};

/// A trait method description as result of a lookup in the typing environment.
/// The tuple contains the trait id, the method index in the trait, and the method definition.
pub type TraitMethodDescription<'a> = (TraitId, TraitMethodIndex, &'a CallableDefinition);

/// Returns whether a trait method may only be called by compiler-generated HIR.
pub(super) fn is_compiler_callable_only_method(
    trait_id: TraitId,
    trait_def: &Trait,
    method_index: TraitMethodIndex,
) -> bool {
    is_value_trait(trait_id, trait_def)
        && matches!(
            method_index,
            VALUE_CLONE_METHOD_INDEX | VALUE_DROP_METHOD_INDEX
        )
}

pub type GetFunctionData<'a> = (
    &'a CallableDefinition,
    FunctionId,
    Option<ModuleId>,
    Option<Vec<ArgConvention>>,
);
pub type GetFunctionWithPathData<'a> = (ast::Path, GetFunctionData<'a>);
pub type GetSubscriptData<'a> = (&'a SubscriptDefinition, SubscriptId, Option<ModuleId>);

#[derive(Debug, Clone, Copy)]
pub(crate) struct SubscriptMemberTypingContext {
    pub(crate) name: Ustr,
    pub(crate) requires_mutable_place: bool,
}

/// Whether what runs after an accessor yielded may fail, as far as is known where the access
/// is built, for each member that the access may take.
#[derive(Debug, Clone, Copy)]
pub(crate) struct SlideFailure {
    pub(crate) by_value: bool,
    pub(crate) mutable: bool,
}

impl SlideFailure {
    /// The same whichever member the access takes.
    pub(crate) fn uniform(may_fail: bool) -> Self {
        Self {
            by_value: may_fail,
            mutable: may_fail,
        }
    }

    /// Whether the slide may fail for a member that the access may take.
    pub(crate) fn any(self) -> bool {
        self.by_value || self.mutable
    }

    /// Whether the slide may fail for `member`.
    pub(crate) fn of(self, member: SubscriptMemberKind) -> bool {
        match member {
            SubscriptMemberKind::Ref => self.by_value,
            SubscriptMemberKind::Mut => self.mutable,
        }
    }

    /// Whether the slide of each member of the subscript that `owner` defines as `subscript`
    /// may fail, as far as its signature tells.
    pub(crate) fn of_declared(owner: &Module, subscript: &SubscriptDefinition) -> Self {
        subscript
            .type_scheme(owner)
            .map_or(Self::uniform(true), |scheme| Self::of_members(&scheme.ty))
    }

    /// Whether the slide of each member of a subscript of type `subscript` may fail, as far as
    /// the type tells. An access takes no member that the type lacks.
    pub(crate) fn of_members(subscript: &SubscriptType) -> Self {
        let may_fail = |member: &Option<SubscriptMemberType>| {
            member.as_ref().is_some_and(Self::member_may_fail)
        };
        Self {
            by_value: may_fail(&subscript.ref_member),
            mutable: may_fail(&subscript.mut_member),
        }
    }

    /// Whether what runs after `member` yielded may fail. A member that returns a place yields
    /// nothing: what can fail in it runs before the place is given.
    pub(crate) fn member_may_fail(member: &SubscriptMemberType) -> bool {
        member.result_convention.requires_yield_driver() && !member.effects.cannot_fail()
    }
}

/// A value that is held while slides run, to be dropped if one fails, whose failure is not
/// known where the value is built: its `Value` is needed if all the facts of `fails_if` hold.
/// These are known once types are solved, at the latest once they are published.
#[derive(Debug, Clone)]
pub struct HeldValue {
    pub value: UNodeId,
    pub fails_if: Vec<LateFact>,
}

/// A fact that decides whether a slide may fail, known only once types are solved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LateFact {
    /// This mode is mutable: the access chain of an argument taken so stays open around what
    /// uses it, and an access taken so takes its mutable member.
    Mutable(MutType),
    /// This mode is by value: an access taken so takes its `ref` member.
    ByValue(MutType),
    /// The slide of an access through a field of a type not known where it is written may
    /// fail: the access takes a subscript whose member may fail after yielding, or goes through
    /// evidence. Which it takes is known once the requirement of the access is answered.
    FieldSlideMayFail {
        requirement: ConstraintOrigin,
        access_mode: MutType,
    },
}

/// What runs once an accessor open around what is being built ends: a value that leaves
/// crosses it before it arrives.
#[derive(Debug, Clone)]
pub(crate) enum OpenSlide {
    /// The slide of an accessor that may fail, for a member that its access `access` may take.
    /// A value that crosses it is held until it has run, so that it can be dropped if it fails.
    MayFail {
        failure: SlideFailure,
        access: MutType,
    },
    /// A slide that may fail if all the facts of `fails_if` hold, which are known only once
    /// types are solved: that of an access through a field of a type not known yet, or one of
    /// the access chain of an argument whose mode is not known yet, which is open only if the
    /// argument is taken as a mutable place. A value that crosses it is held as `HeldValue`.
    Late { fails_if: Vec<LateFact> },
}

#[derive(Debug, new)]
pub struct LoopFrame {
    pub(crate) label: LoopId,
    pub(crate) source_label: Option<UstrSpan>,
    pub(crate) result_ty: TypeVar,
    pub(crate) local_scope_start: usize,
    pub(crate) saw_break: bool,
    /// The number of `TypingEnv::open_slides` when the loop was entered.
    pub(crate) open_slides: usize,
}

#[derive(Debug, Clone)]
pub(crate) struct YieldTypingContext {
    pub(crate) expected_ty: Type,
    pub(crate) expected_span: Location,
    pub(crate) requires_mutable_place: bool,
    pub(crate) yielded_nodes: Vec<NodeId>,
}

impl YieldTypingContext {
    pub(crate) fn new(
        expected_ty: Type,
        expected_span: Location,
        requires_mutable_place: bool,
    ) -> Self {
        Self {
            expected_ty,
            expected_span,
            requires_mutable_place,
            yielded_nodes: Vec::new(),
        }
    }
}

/// A lambda captures only names actually referenced. Spelling suggestions also need
/// the other bindings that a corrected call would capture, including shadowing ones.
#[derive(Clone, Copy)]
pub(crate) struct LocalScope<'a> {
    pub(crate) locals: &'a LocalDecls,
    pub(crate) visible: &'a [LocalDeclId],
    pub(crate) parent: Option<&'a LocalScope<'a>>,
}

impl<'a> LocalScope<'a> {
    pub(crate) fn bindings(self) -> impl Iterator<Item = &'a LocalDecl> {
        std::iter::successors(Some(self), |scope| scope.parent.copied())
            .flat_map(|scope| scope.visible.iter().rev().map(move |id| &scope.locals[*id]))
    }
}

/// A typing environment, mapping local variable names to types.
#[derive(new)]
#[allow(clippy::too_many_arguments)]
pub struct TypingEnv<'m> {
    /// All local variables in the current function, including those from outer scopes.
    /// The index of a local variable in this vector is its LocalDeclId.
    pub(crate) all_locals: &'m mut LocalDecls,
    /// The local variables existing in this environment.
    pub(crate) cur_locals: Vec<LocalDeclId>,
    #[new(default)]
    pub(crate) outer_scope: Option<&'m LocalScope<'m>>,
    /// Module functions available for spelling suggestions, including later inference groups.
    #[new(default)]
    pub(crate) source_functions: Option<&'m FxHashMap<Ustr, (usize, Location)>>,
    /// Module dependencies discovered during type checking.
    pub(crate) new_deps: &'m mut FxHashSet<ModuleId>,
    /// The program and the module we are currently compiling.
    pub(crate) module_env: ModuleEnv<'m>,
    /// The expected return type of the enclosing function (for type-checking `return` statements).
    pub(crate) expected_return_ty: Option<(Type, Location)>,
    /// The enclosing function's result convention; typing uses `return_requires_place`.
    expected_return_convention: CallResultConvention,
    /// Source or synthetic name of the function currently being inferred.
    #[new(default)]
    pub(crate) function_name: Option<Ustr>,
    /// The function of the module currently being inferred, whose generics are in scope in its
    /// lambdas, if this is one.
    #[new(default)]
    pub(crate) function_id: Option<LocalFunctionId>,
    /// Source subscript member currently being inferred.
    #[new(default)]
    pub(crate) subscript_member: Option<SubscriptMemberTypingContext>,
    /// The substitution to use for explicit generic parameters in current annotations.
    pub(crate) annotation_subst: Option<&'m InstSubst>,
    /// The active loop frames, used for type-checking loop control flow.
    pub(crate) loop_frames: Vec<LoopFrame>,
    /// Whether compiler-inserted fuel checks should be emitted for loops.
    pub(crate) fuel_checks_enabled: bool,
    /// Newly-created module functions from lambdas
    pub(crate) lambda_functions: &'m mut Vec<UModuleFunction>,
    /// The next index for a new module function created from a lambda
    pub(crate) base_local_function_index: u32,
    /// The desugared expression arena, used to look up child expression nodes by ID.
    pub(crate) ast_arena: &'m DExprArena,
    /// The HIR node arena, used to allocate HIR nodes during type inference.
    pub(crate) ir_arena: &'m mut NodeArena,
    /// Scoped projection aliases belong to this function's arena, not the shared type solver.
    #[new(default)]
    pub(crate) place_aliases: FxHashMap<LocalDeclId, NodeId>,
    /// Non-fatal source diagnostics discovered while this compilation attempt emits HIR.
    pub(crate) warnings: &'m mut Vec<CompilationWarning>,
    #[new(default)]
    pub(crate) compilation_capabilities: CompilationCapabilities,
    #[new(default)]
    pub(crate) yield_context: Option<YieldTypingContext>,
    /// The slides open around what is being built, innermost last.
    #[new(default)]
    pub(crate) open_slides: Vec<OpenSlide>,
    /// The values held while slides run whose failure is known only once types are solved.
    #[new(default)]
    pub(crate) held_values: Vec<HeldValue>,
}

impl<'m> TypingEnv<'m> {
    /// Whether a non-diverging `return` must expose an existing caller-rooted
    /// place rather than produce a value. Its referent type must be preserved,
    /// since the caller may write through the returned place. This is a semantic
    /// requirement, independent of how ordinary values are transported by the ABI.
    pub(crate) fn return_requires_place(&self) -> bool {
        self.expected_return_convention.returns_place()
    }

    pub fn current_module_id(&self) -> ModuleId {
        self.module_env.current.module_id()
    }

    pub fn array_type(&mut self, element_ty: Type) -> Type {
        if self.current_module_id() != STD_MODULE_ID {
            self.new_deps.insert(STD_MODULE_ID);
        }
        std_array_type(element_ty)
    }

    pub fn get_all_locals_and_drop(self) -> LocalDecls {
        mem::take(self.all_locals)
    }

    pub fn push_local(&mut self, local: LocalDecl) -> LocalDeclId {
        let id = LocalDecl::push_with_next_slot(self.all_locals, local);
        self.cur_locals.push(id);
        id
    }

    pub fn collect_lambda_module_function(&mut self, function: UModuleFunction) -> LocalFunctionId {
        let base_index = self.base_local_function_index;
        let index = base_index + self.lambda_functions.len() as u32;
        self.lambda_functions.push(function);
        LocalFunctionId::new(index)
    }

    pub(crate) fn local_scope(&self) -> LocalScope<'_> {
        LocalScope {
            locals: self.all_locals,
            visible: &self.cur_locals,
            parent: self.outer_scope,
        }
    }

    pub fn has_variable_name(&self, name: Ustr) -> bool {
        self.cur_locals
            .iter()
            .any(|local| self.all_locals[*local].name.0 == name)
    }

    pub fn get_variable_id(&self, name: &str) -> Option<LocalDeclId> {
        self.cur_locals
            .iter()
            .rev()
            .position(|local| self.all_locals[*local].name.0 == name)
            .map(|rev_index| self.cur_locals.len() - 1 - rev_index)
            .map(|index| self.cur_locals[index])
    }

    fn function_id(&mut self, module_id: ModuleId, function_id: LocalFunctionId) -> FunctionId {
        if module_id != self.current_module_id() {
            self.new_deps.insert(module_id);
        }
        FunctionId::new(module_id, function_id)
    }

    pub fn get_function(
        &mut self,
        path: &ast::Path,
    ) -> Result<Option<GetFunctionData<'_>>, InternalCompilationError> {
        if path.is_empty() {
            return Ok(None);
        }

        let (module_id_opt, function_name) =
            match self.module_env.function_name_with_module(path)? {
                Some(k) => k,
                None => return Ok(None),
            };
        if self
            .module_env
            .is_unsafe_item_unavailable_in_current_context(module_id_opt, function_name)
        {
            return Err(
                InternalCompilationError::new_unsafe_feature_use_not_allowed(
                    UnsafeFeature::Function(function_name),
                    path.span().unwrap_or_else(Location::new_synthesized),
                ),
            );
        }

        Ok(if let Some(module_id) = module_id_opt {
            let source_module = self
                .module_env
                .modules
                .get(module_id)
                .unwrap()
                .module()
                .unwrap();
            let id = source_module.get_local_function_id(function_name).unwrap();
            let function = source_module.get_function_by_id(id).unwrap();
            Some((
                &function.definition,
                self.function_id(module_id, id),
                Some(module_id),
                function.code.runtime_argument_passing().map(<[_]>::to_vec),
            ))
        } else {
            let id = self
                .module_env
                .current
                .get_local_function_id(function_name)
                .unwrap();
            let function = self.module_env.current.get_function_by_id(id).unwrap();
            Some((
                &function.definition,
                self.function_id(self.current_module_id(), id),
                None,
                function.code.runtime_argument_passing().map(<[_]>::to_vec),
            ))
        })
    }

    pub fn get_subscript(
        &mut self,
        path: &ast::Path,
    ) -> Result<Option<GetSubscriptData<'_>>, InternalCompilationError> {
        if path.is_empty() {
            return Ok(None);
        }

        let (module_id_opt, subscript_name) =
            match self.module_env.subscript_name_with_module(path)? {
                Some(k) => k,
                None => return Ok(None),
            };
        if self
            .module_env
            .is_unsafe_item_unavailable_in_current_context(module_id_opt, subscript_name)
        {
            return Err(
                InternalCompilationError::new_unsafe_feature_use_not_allowed(
                    UnsafeFeature::Subscript(subscript_name),
                    path.span().unwrap_or_else(Location::new_synthesized),
                ),
            );
        }

        Ok(if let Some(module_id) = module_id_opt {
            let source_module = self
                .module_env
                .modules
                .get(module_id)
                .unwrap()
                .module()
                .unwrap();
            let id = source_module
                .get_local_subscript_id(subscript_name)
                .expect("resolved subscript should exist");
            let subscript = source_module.get_subscript_by_id(id).unwrap();
            self.new_deps.insert(module_id);
            Some((subscript, SubscriptId::new(module_id, id), Some(module_id)))
        } else {
            let id = self
                .module_env
                .current
                .get_local_subscript_id(subscript_name)
                .expect("resolved subscript should exist");
            let subscript = self.module_env.current.get_subscript_by_id(id).unwrap();
            Some((
                subscript,
                SubscriptId::new(self.current_module_id(), id),
                None,
            ))
        })
    }

    pub fn subscript_owner_module(&self, subscript_id: SubscriptId) -> &Module {
        self.module_env.subscript_owner_module(subscript_id)
    }

    pub fn get_std_function(
        &mut self,
        function_name: Ustr,
        span: Location,
    ) -> Result<GetFunctionWithPathData<'_>, InternalCompilationError> {
        let path = ast::Path::new(vec![(ustr("std"), span), (function_name, span)]);
        let function = if let Some(id) = self
            .module_env
            .current
            .get_local_function_id(function_name)
            .filter(|_| self.current_module_id() == STD_MODULE_ID)
        {
            let function = self.module_env.current.get_function_by_id(id).unwrap();
            (
                &function.definition,
                self.function_id(self.current_module_id(), id),
                None,
                function.code.runtime_argument_passing().map(<[_]>::to_vec),
            )
        } else {
            let source_module = self
                .module_env
                .modules
                .get(STD_MODULE_ID)
                .unwrap()
                .module()
                .unwrap();
            let id = source_module
                .get_local_function_id(function_name)
                .unwrap_or_else(|| panic!("std function {function_name} should be available"));
            let function = source_module
                .get_function(function_name)
                .unwrap_or_else(|| panic!("std function {function_name} should be available"));
            (
                &function.definition,
                self.function_id(STD_MODULE_ID, id),
                Some(STD_MODULE_ID),
                function.code.runtime_argument_passing().map(<[_]>::to_vec),
            )
        };
        Ok((path, function))
    }

    /// The std subscript `subscript_name`, whether std is being compiled or not.
    pub fn get_std_subscript(
        &mut self,
        subscript_name: Ustr,
        span: Location,
    ) -> (ast::Path, SubscriptId, SubscriptDefinition) {
        let path = ast::Path::new(vec![(ustr("std"), span), (subscript_name, span)]);
        if self.current_module_id() != STD_MODULE_ID {
            self.new_deps.insert(STD_MODULE_ID);
        }
        let (id, definition) = {
            let owner = if self.current_module_id() == STD_MODULE_ID {
                self.module_env.current
            } else {
                self.module_env
                    .modules
                    .get(STD_MODULE_ID)
                    .and_then(|entry| entry.module())
                    .expect("std should be loaded")
            };
            let id = owner
                .get_local_subscript_id(subscript_name)
                .unwrap_or_else(|| panic!("std subscript {subscript_name} should be available"));
            let definition = owner
                .get_subscript_by_id(id)
                .expect("std subscript id should be valid")
                .clone();
            (SubscriptId::new(STD_MODULE_ID, id), definition)
        };
        (path, id, definition)
    }

    pub fn get_type_def(
        &mut self,
        path: &ast::Path,
    ) -> Result<Option<TypeDefLookupResult>, InternalCompilationError> {
        let result = self.module_env.type_def_for_construction(path)?;
        Ok(result.map(|td| {
            if let Some(module_id) = td.0 {
                self.new_deps.insert(module_id);
            }
            td.1
        }))
    }
}
