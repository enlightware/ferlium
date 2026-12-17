// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use itertools::Itertools;
use strsim::osa_distance;
use ustr::Ustr;

use crate::{
    Location, ast,
    format::{is_identifier, is_keyword},
    module::Module,
    types::{
        r#type::TypeKind,
        typing_env::{TypingEnv, is_compiler_callable_only_method},
    },
};

/// Enumerate spellings only. Resolve close matches through normal lookup so shadowing,
/// conflicting imports and compiler-only methods have the same meaning as at a call.
fn candidate_names(env: &TypingEnv<'_>) -> impl Iterator<Item = Ustr> {
    fn names(module: &Module) -> impl Iterator<Item = Ustr> {
        module
            .iter_named_function_ids()
            .map(|(name, _)| name)
            .chain(
                module
                    .trait_iter()
                    .flat_map(|(_, t)| t.methods.iter().map(|m| m.0)),
            )
    }
    let modules = env.module_env.modules;
    let current = env.module_env.current;
    let uses = &current.uses;
    let locals = env.local_scope().bindings().map(|local| local.name.0);
    let wildcards = uses
        .wildcards
        .iter()
        .filter_map(|item| modules.get_by_name(&item.module)?.1.module());
    let imported_methods = uses
        .explicits
        .iter()
        .filter_map(|(name, item)| {
            modules
                .get_by_name(&item.module)?
                .1
                .module()?
                .get_trait(*name)
        })
        .flat_map(|t| t.methods.iter().map(|m| m.0));
    locals
        .chain(
            env.source_functions
                .into_iter()
                .flat_map(|fns| fns.keys().copied()),
        )
        .chain(names(current))
        .chain(uses.explicits.keys().copied())
        .chain(imported_methods)
        .chain(wildcards.flat_map(names))
        .unique()
}

/// Unlike inference, a speculative lookup must not register module dependencies.
pub(super) fn callable_definition(
    env: &TypingEnv<'_>,
    name: Ustr,
    arity: usize,
) -> Option<Location> {
    // Only suggest names that can be called without an r# prefix.
    if !is_identifier(&name) || is_keyword(&name) {
        return None;
    }
    if let Some(local) = env
        .local_scope()
        .bindings()
        .find(|local| local.name.0 == name)
    {
        return match &*local.ty.data() {
            TypeKind::Function(ty) if ty.args.len() == arity => Some(local.name.1),
            _ => None,
        };
    }
    if let Some(&(count, location)) = env.source_functions.and_then(|fns| fns.get(&name)) {
        return (count == arity).then_some(location);
    }
    let modules = &env.module_env;
    let path = ast::Path::single(name, Location::new_synthesized());
    if let Some((module, function)) = modules.get_function(&path.segments).ok()? {
        if function.definition.ty_scheme.ty.args.len() != arity
            || modules.is_unsafe_item_unavailable_in_current_context(module, name)
        {
            return None;
        }
        return Some(
            function
                .spans
                .as_ref()
                .map_or_else(Location::new_synthesized, |spans| spans.name),
        );
    }
    let (_, (id, index, method)) = modules.get_trait_method(&path).ok()??;
    let trait_def = modules.trait_def(id);
    if method.ty_scheme.ty.args.len() != arity
        || is_compiler_callable_only_method(id, trait_def, index)
    {
        return None;
    }
    Some(
        trait_def
            .spans
            .as_ref()
            .and_then(|spans| spans.methods.get(usize::from(index)))
            .map_or_else(Location::new_synthesized, |method| method.name),
    )
}

pub(super) fn suggest_callable(
    env: &TypingEnv<'_>,
    name: Ustr,
    arity: usize,
) -> Option<ast::UstrSpan> {
    let len = name.chars().count();
    if len < 3 {
        return None;
    }
    let mut limit = len / 3;
    let mut best = None;
    for candidate in candidate_names(env) {
        if candidate == name || candidate.chars().count().abs_diff(len) > limit {
            continue;
        }
        // Optimal string alignment counts an adjacent swap as one edit.
        let distance = osa_distance(&name, &candidate);
        if distance > limit {
            continue;
        }
        let Some(location) = callable_definition(env, candidate, arity) else {
            continue;
        };
        if distance == limit && best.is_some() {
            // No exact match is possible. Only a strictly closer spelling can break a tie.
            if distance == 1 {
                return None;
            }
            limit -= 1;
            best = None;
        } else {
            limit = distance;
            best = Some((candidate, location));
        }
    }
    best
}
