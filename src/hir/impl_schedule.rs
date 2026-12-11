// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! The order in which a module's impls, and the functions they use, are inferred.
//!
//! Every impl not emitted yet is pending. An item whose inference consulted a pending impl that
//! could change a decision, such as "no impl applies" or "this is the only candidate", is blocked:
//! its attempt is undone and retried once another item has been committed. So each committed item
//! is inferred as it would be against the complete module, whatever the source order.

use std::{collections::BTreeSet, rc::Rc};

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::{
        self, FunctionAstIndex, ImplAstIndex, ModuleImplementationAstIndex, Path, WhereClauseKind,
    },
    compiler::{diagnostics::CompilationWarning, error::InternalCompilationError},
    desugar::ModuleImplementationDependencies,
    hir::{
        emit_functions::same_trait_application,
        emit_hir::{EmissionCtx, ModuleEmission},
    },
    internal_compilation_error,
    module::{Module, ModuleEnv, PendingImpl, PendingImpls, PendingInterface, TraitId, id::Id},
    types::{
        r#trait::{Trait, TraitMethodIndex},
        type_scheme::PubTypeConstraint,
        type_visitor::{collect_effect_vars, collect_ty_vars},
    },
};

/// An item scheduled with the impls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Candidate {
    /// A source impl.
    Impl(ImplAstIndex),
    /// An implementation SCC that impls reach, a helper, by index.
    Helper(usize),
}

struct CandidateInfo {
    candidate: Candidate,
    /// The helpers that must be committed before this candidate is attempted.
    requires: Vec<usize>,
    span: Location,
}

/// The impls of a module and their helpers, to be emitted in an order where no pending impl can
/// change their inference.
pub(super) struct ImplSchedule {
    /// In source order.
    candidates: Vec<CandidateInfo>,
    /// Whether each implementation SCC is a helper.
    helpers: Vec<bool>,
    /// What each source impl's header says before it is emitted. `None` for impls whose
    /// interface is registered before any emission, and for impls of unknown traits, whose
    /// emission fails.
    pending: Vec<Option<PendingImpl>>,
}

impl ImplSchedule {
    pub(super) fn new(
        output: &Module,
        emission: &ModuleEmission<'_>,
        dependencies: &ModuleImplementationDependencies,
    ) -> Self {
        let source = emission.source;
        let env = ModuleEnv::new(output, emission.others);
        let default_functions = emission
            .trait_defaults
            .iter()
            .map(|(function, method)| (*method, *function))
            .collect::<FxHashMap<_, _>>();

        // An impl requires the SCCs its methods name, and those of the defaults it inherits.
        let mut pending = Vec::with_capacity(source.impls.len());
        let mut impl_requires = Vec::with_capacity(source.impls.len());
        for (position, imp) in source.impls.iter().enumerate() {
            let index = ImplAstIndex::from_index(position);
            let mut requires = dependencies.impls[position].clone();
            let trait_id = env
                .trait_id_with_module(&Path::single_tuple(imp.trait_name))
                .ok()
                .flatten()
                .map(|(_, trait_id)| trait_id);
            if let Some(trait_id) = trait_id {
                let trait_def = env.trait_def(trait_id);
                for (method_index, (name, _)) in trait_def.methods.iter().enumerate() {
                    let written = imp
                        .functions
                        .iter()
                        .any(|function| function.name.0 == *name);
                    let default = default_functions
                        .get(&(trait_id, TraitMethodIndex::new(method_index as u32)))
                        .copied();
                    if let (false, Some(default)) = (written, default) {
                        requires.push(dependencies.function_sccs[default.as_index()]);
                    }
                }
            }
            requires.sort_unstable();
            requires.dedup();
            impl_requires.push(requires);
            let is_stub = emission.concrete_impl_stubs.contains_key(&index);
            pending.push(trait_id.filter(|_| !is_stub).map(|trait_id| {
                PendingImpl {
                    index,
                    trait_id,
                    input_tys: imp
                        .for_trait
                        .as_ref()
                        .map(|for_trait| for_trait.input_tys()),
                    interface: pending_interface(imp, trait_id, env.trait_def(trait_id)),
                }
            }));
        }

        // Helpers are the SCCs that impls reach.
        let mut helpers = vec![false; emission.sccs.len()];
        let mut stack = impl_requires.iter().flatten().copied().collect::<Vec<_>>();
        while let Some(scc) = stack.pop() {
            if !helpers[scc] {
                helpers[scc] = true;
                stack.extend(dependencies.sccs[scc].iter().copied());
            }
        }

        let mut candidates = impl_requires
            .into_iter()
            .enumerate()
            .map(|(position, requires)| CandidateInfo {
                candidate: Candidate::Impl(ImplAstIndex::from_index(position)),
                requires,
                span: source.impls[position].span,
            })
            .chain(
                helpers
                    .iter()
                    .enumerate()
                    .filter(|(_, helper)| **helper)
                    .map(|(scc, _)| CandidateInfo {
                        candidate: Candidate::Helper(scc),
                        requires: dependencies.sccs[scc].clone(),
                        span: scc_span(source, &emission.sccs[scc]),
                    }),
            )
            .collect::<Vec<_>>();
        candidates.sort_by_key(|info| info.span.start());
        Self {
            candidates,
            helpers,
            pending,
        }
    }

    /// Whether the implementation SCC at `scc` is emitted by the schedule.
    pub(super) fn is_helper(&self, scc: usize) -> bool {
        self.helpers[scc]
    }

    /// Emit the impls and their helpers. At each step, attempt the first candidate in source
    /// order whose required helpers are committed and that has not been blocked since the last
    /// commit. Every commit enables a candidate, so this ends after at most `n` sweeps of at most
    /// `n` attempts.
    ///
    /// A candidate may also wait for impls that could decide an output of its contract. Once no
    /// candidate can progress, a waiting candidate stops waiting for the impls that cannot be
    /// inferred before it: those that need it, through the helpers they require, the impls
    /// that block them and those they wait for. These impls are then inferred after it, so it
    /// never sees them, whatever the order. It fails when no wait can end that way.
    pub(super) fn run(
        &self,
        ctx: &mut EmissionCtx<'_>,
        emission: &ModuleEmission<'_>,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<(), InternalCompilationError> {
        let mut remaining = self.candidates.iter().collect::<Vec<_>>();
        let mut committed = vec![false; self.helpers.len()];
        let mut blocked = FxHashMap::<Candidate, Vec<ImplAstIndex>>::default();
        // The candidates that only wait, and the impls each no longer waits for.
        let mut waiting = FxHashMap::<Candidate, Vec<ImplAstIndex>>::default();
        let mut released = FxHashMap::<Candidate, BTreeSet<ImplAstIndex>>::default();
        // For each impl, the candidates released from waiting for it, which come before it.
        let mut after = FxHashMap::<ImplAstIndex, Vec<Candidate>>::default();
        // The resource limit that a blocked attempt reached, if any.
        let mut limits = FxHashMap::<Candidate, InternalCompilationError>::default();
        loop {
            let is_remaining =
                |candidate: &Candidate| remaining.iter().any(|info| info.candidate == *candidate);
            let Some(position) = remaining.iter().position(|info| {
                !blocked.contains_key(&info.candidate)
                    && !waiting.contains_key(&info.candidate)
                    && info.requires.iter().all(|scc| committed[*scc])
                    && !matches!(info.candidate, Candidate::Impl(index)
                        if after.get(&index).is_some_and(|first| first.iter().any(is_remaining)))
            }) else {
                let cyclic = acyclic_releases(
                    cyclic_waits(&remaining, &blocked, &waiting, &after, &committed),
                    &after,
                );
                if cyclic.is_empty() {
                    break;
                }
                for (candidate, impls) in cyclic {
                    waiting.remove(&candidate);
                    for index in &impls {
                        after.entry(*index).or_default().push(candidate);
                    }
                    released.entry(candidate).or_default().extend(impls);
                }
                continue;
            };
            let candidate = remaining[position].candidate;
            // An impl is never visible while it is inferred, whatever the order, so its own
            // header cannot make its inference order dependent.
            let pending = remaining
                .iter()
                .filter(|info| info.candidate != candidate)
                .filter_map(|info| match info.candidate {
                    Candidate::Impl(index) => self.pending[index.as_index()].clone(),
                    Candidate::Helper(_) => None,
                })
                .collect::<Vec<_>>();
            let mut attempt_warnings = Vec::new();
            if pending.is_empty() {
                self.emit(ctx, emission, candidate, &mut attempt_warnings)?;
            } else {
                let replaced_functions = match candidate {
                    Candidate::Impl(index) => emission
                        .concrete_impl_stubs
                        .get(&index)
                        .map(|stub| stub.method_ids.as_slice())
                        .unwrap_or_default(),
                    Candidate::Helper(_) => &[],
                };
                let checkpoint = ctx.output.checkpoint(replaced_functions);
                let pending = Rc::new(
                    PendingImpls::new(pending)
                        .releasing_waits(released.get(&candidate).cloned().unwrap_or_default()),
                );
                ctx.output.impls.pending = pending.clone();
                let result = self.emit(ctx, emission, candidate, &mut attempt_warnings);
                let blockers = pending.blockers();
                let waits = pending.waits();
                if !blockers.is_empty() || !waits.is_empty() {
                    log::trace!(
                        "Emission of {candidate:?} blocked by impls {blockers:?}, waits for {waits:?}"
                    );
                    ctx.output.restore(checkpoint);
                    if blockers.is_empty() {
                        waiting.insert(candidate, waits);
                    } else {
                        blocked.insert(candidate, blockers);
                    }
                    // A pending impl may still answer the query that reached a resource limit
                    // first, so the attempt is retried; if it never can be, the limit is the error.
                    match result {
                        Err(error) if error.is_resource_limit() => {
                            limits.insert(candidate, error);
                        }
                        _ => {
                            limits.remove(&candidate);
                        }
                    }
                    continue;
                }
                limits.remove(&candidate);
                ctx.output.impls.pending = Rc::default();
                result?;
            }
            warnings.extend(attempt_warnings);
            match candidate {
                // Only the impls that blocked an attempt can change its outcome.
                Candidate::Impl(index) => {
                    blocked.retain(|_, blockers| !blockers.contains(&index));
                    waiting.retain(|_, waits| !waits.contains(&index));
                }
                Candidate::Helper(scc) => committed[scc] = true,
            }
            remaining.remove(position);
        }
        if remaining.is_empty() {
            return Ok(());
        }
        // Waiting no longer helps: an attempt that reached a resource limit fails with it, rather
        // than as a dependency on the impls that blocked it.
        if let Some(limit) = remaining
            .iter()
            .find_map(|info| limits.remove(&info.candidate))
        {
            return Err(limit);
        }
        let blocked = remaining
            .iter()
            .filter_map(|info| {
                let blockers = blocked
                    .get(&info.candidate)
                    .or_else(|| waiting.get(&info.candidate))?;
                Some((
                    info.span,
                    blockers
                        .iter()
                        .map(|index| emission.source.impls[index.as_index()].span)
                        .collect(),
                ))
            })
            .collect();
        Err(internal_compilation_error!(
            InferenceBlockedByPendingImpls { blocked }
        ))
    }

    fn emit(
        &self,
        ctx: &mut EmissionCtx<'_>,
        emission: &ModuleEmission<'_>,
        candidate: Candidate,
        warnings: &mut Vec<CompilationWarning>,
    ) -> Result<(), InternalCompilationError> {
        match candidate {
            Candidate::Impl(index) => emission.emit_impl(ctx, index, warnings),
            Candidate::Helper(scc) => emission.emit_scc(ctx, scc, warnings),
        }
    }
}

/// The interface of a generic impl that its source tells in full, so that inference cannot change
/// it: a header with all its types, whose inputs name every type generic, and a complete `where`
/// clause without holes. A generic that the inputs do not name is determined: an implementation
/// that applies to a requirement of the clause may give it a type. Where the clause writes the
/// impl's own head, that requirement is no prerequisite, as in its declaration.
fn pending_interface(
    imp: &ast::DTraitImpl,
    trait_id: TraitId,
    trait_def: &Trait,
) -> Option<PendingInterface> {
    let for_trait = imp.for_trait.as_ref()?;
    let generics = imp.generic_params.type_params().len() as u32;
    let effect_generics = imp.generic_params.effect_params().len() as u32;
    if generics + effect_generics == 0
        || !imp.implicit_type_params.is_empty()
        || imp.where_kind != WhereClauseKind::Complete
        || for_trait.output_types.len() != trait_def.output_type_count() as usize
        || for_trait.output_effects.len() != trait_def.output_effect_count() as usize
    {
        return None;
    }
    let input_tys = for_trait.input_tys();
    let output_tys = for_trait.output_tys();
    let output_effs = for_trait.output_effs();
    let named = collect_ty_vars(&input_tys);
    if (0..generics).any(|generic| !named.iter().any(|var| var.name() == generic)) {
        return None;
    }
    // Every variable is a generic: a hole is one that inference fills.
    let mut head = input_tys.clone();
    head.extend(output_tys.iter().copied());
    let ty_vars = collect_ty_vars(&head)
        .into_iter()
        .chain(collect_ty_vars(&imp.where_clause));
    let effect_vars = collect_effect_vars(&head)
        .into_iter()
        .chain(output_effs.iter().flat_map(|eff| eff.inner_vars()))
        .chain(collect_effect_vars(&imp.where_clause));
    if ty_vars.into_iter().any(|var| var.name() >= generics)
        || effect_vars
            .into_iter()
            .any(|var| var.name() >= effect_generics)
    {
        return None;
    }
    let own_head = PubTypeConstraint::new_have_trait(
        trait_id,
        input_tys.clone(),
        output_tys.clone(),
        output_effs.clone(),
        imp.span,
    );
    let mut constraints = Vec::new();
    for requirement in &imp.where_clause {
        if !same_trait_application(&own_head, requirement) {
            constraints.push(requirement.clone());
        } else if !matches!(requirement, PubTypeConstraint::HaveTrait { output_tys: tys, output_effs: effs, .. }
            if *tys == output_tys && *effs == output_effs)
        {
            // It gives the impl other outputs than its header: inference reports it.
            return None;
        }
    }
    Some(PendingInterface {
        input_tys,
        output_tys,
        output_effs,
        constraints,
        ty_var_count: generics,
        eff_var_count: effect_generics,
    })
}

/// The waits that cannot end: for each waiting candidate, the impls it waits for that cannot
/// progress before it does. A candidate that cannot progress needs, before it, the helpers it
/// requires that are not committed, the impls that block it, the impls it waits for, and for
/// an impl, the candidates released from waiting for it.
fn cyclic_waits(
    remaining: &[&CandidateInfo],
    blocked: &FxHashMap<Candidate, Vec<ImplAstIndex>>,
    waiting: &FxHashMap<Candidate, Vec<ImplAstIndex>>,
    after: &FxHashMap<ImplAstIndex, Vec<Candidate>>,
    committed: &[bool],
) -> Vec<(Candidate, Vec<ImplAstIndex>)> {
    let needs = remaining
        .iter()
        .map(|info| {
            let mut needs = info
                .requires
                .iter()
                .filter(|scc| !committed[**scc])
                .map(|scc| Candidate::Helper(*scc))
                .collect::<Vec<_>>();
            for impls in [blocked.get(&info.candidate), waiting.get(&info.candidate)]
                .into_iter()
                .flatten()
            {
                needs.extend(impls.iter().map(|index| Candidate::Impl(*index)));
            }
            if let Candidate::Impl(index) = info.candidate {
                needs.extend(after.get(&index).into_iter().flatten().copied());
            }
            (info.candidate, needs)
        })
        .collect::<FxHashMap<_, _>>();
    let reaches = |from: Candidate, to: Candidate| {
        let mut seen = FxHashSet::default();
        let mut stack = vec![from];
        while let Some(candidate) = stack.pop() {
            if candidate == to {
                return true;
            }
            if seen.insert(candidate) {
                stack.extend(needs.get(&candidate).into_iter().flatten().copied());
            }
        }
        false
    };
    remaining
        .iter()
        .filter_map(|info| {
            let impls = waiting
                .get(&info.candidate)?
                .iter()
                .copied()
                .filter(|index| reaches(Candidate::Impl(*index), info.candidate))
                .collect::<Vec<_>>();
            (!impls.is_empty()).then_some((info.candidate, impls))
        })
        .collect()
}

/// The releases among `releases` that order no candidate before itself, with the orders that
/// `after` already sets: a candidate released from an impl is inferred before it, so two
/// candidates each released from the other, through a chain of such orders, depend on each other.
fn acyclic_releases(
    releases: Vec<(Candidate, Vec<ImplAstIndex>)>,
    after: &FxHashMap<ImplAstIndex, Vec<Candidate>>,
) -> Vec<(Candidate, Vec<ImplAstIndex>)> {
    // `before[c]`: the impls that must be inferred after `c`.
    let mut before = FxHashMap::<Candidate, Vec<Candidate>>::default();
    for (index, first) in after {
        for candidate in first {
            before
                .entry(*candidate)
                .or_default()
                .push(Candidate::Impl(*index));
        }
    }
    for (candidate, impls) in &releases {
        let later = before.entry(*candidate).or_default();
        later.extend(impls.iter().map(|index| Candidate::Impl(*index)));
    }
    let reaches = |from: Candidate, to: Candidate| {
        let mut seen = FxHashSet::default();
        let mut stack = before.get(&from).cloned().unwrap_or_default();
        while let Some(candidate) = stack.pop() {
            if candidate == to {
                return true;
            }
            if seen.insert(candidate) {
                stack.extend(before.get(&candidate).into_iter().flatten().copied());
            }
        }
        false
    };
    releases
        .into_iter()
        .filter(|(candidate, _)| !reaches(*candidate, *candidate))
        .collect()
}

/// Where an implementation SCC starts in the source.
fn scc_span(source: &ast::DModule, scc: &ast::ModuleImplementationScc) -> Location {
    scc.implementations
        .iter()
        .map(|implementation| match *implementation {
            ModuleImplementationAstIndex::Function(index) => function_span(source, index),
            ModuleImplementationAstIndex::SubscriptMember { subscript, .. } => {
                source.subscripts[subscript.as_index()].span
            }
        })
        .min_by_key(Location::start)
        .expect("an implementation SCC is not empty")
}

fn function_span(source: &ast::DModule, index: FunctionAstIndex) -> Location {
    source.functions[index.as_index()].span
}
