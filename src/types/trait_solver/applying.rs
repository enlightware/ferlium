// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! The implementation that applies to a trait application, which decides its outputs.
//!
//! An implementation applies when the application is an instance of its head and its
//! prerequisites hold for every instantiation of the application: through implementations, or
//! through the contract of the code being inferred. Its outputs are then the application's,
//! whoever supplies its evidence. Coherence lets at most one implementation apply where the
//! contract holds; if another applies or could, neither decides.
//!
//! The search is a trial, which narrows nothing and is rolled back. It answers with a proof:
//! the candidate that applies and, for each of its prerequisites, what provides it. A proof
//! says nothing of the state that it was found in, so it can be built in any: inference builds
//! it, as it builds evidence, with every relation that it holds, and what fails there is an
//! error, never a reason to look further. The search builds proofs too, in its trial: that is
//! the only way it learns anything from a prerequisite.
//!
//! What provides a prerequisite depends on its inputs alone: its types, and, as a requirement
//! of the contract provides only with the same inputs, effects included, their effects. A
//! prerequisite reads its inputs in the state that the head and the proofs of the other
//! prerequisites give, never its own: what a prerequisite gives does not change what it asked
//! for. Every prerequisite reads in turn what the others gave the turn before, until none
//! reads anything new. So the answers are those of the prerequisites taken together, which no
//! order changes. If the turns do not settle, as when two prerequisites keep changing what
//! the other reads, the search cannot tell.
//!
//! Types decide whether a candidate applies: effects never select an implementation, and a
//! relation between effects that fails in the trial is left to inference. The effects of the
//! head are the application's. Another effect of the candidate is, where a prerequisite reads
//! it, the least that the proofs of the others give it. A type that proofs give to a type
//! variable of the candidate has effects of its own at each place, which each of them gives
//! to, as if the candidate wrote that type out. What effects must fit in is checked when
//! inference builds the proof. In the trial, the effects made before it are atoms, so it never
//! narrows them.
//!
//! A prerequisite may read an input that is still a variable of the candidate: it is then
//! provided only by what provides it whatever that variable is, as for the variables of the
//! application. So what it gives holds once the variable is given, which its own outputs may
//! do. A candidate with an input that nothing gives does not apply: no evidence could be
//! built for it.
//!
//! So the search asks two questions, and keeps them apart. Whether a candidate applies is
//! asked for every instantiation, and proven: nothing that existed before is narrowed. Whether
//! a candidate could apply is asked of the others, for some instantiation of the variables
//! that may still be given: those of the candidates, and those that inference is yet to
//! solve, as opposed to the written generics that the callers choose. That one is told from
//! types alone and errs on the side of yes: a prerequisite that one thing only could provide
//! is followed, which gives its types to the others; one that several could, or that is on a
//! circle, could hold. An implementation decides only if it applies and no other could. So an
//! answer is the same whether it is asked for before a variable is given or after: giving a
//! variable only turns a could into a yes or a no.
//!
//! An answer, positive or not, reports the pending implementations that it rests on, which the
//! item then waits for. Circles hold as for selection, and an answer is reused only where its
//! proof does not cross the path that asks for it again, and in the state that holds the
//! variables of its application: what is found where a prerequisite reads is forgotten with
//! that state. A search that reaches the nesting limit, or looks into too many applications,
//! is a resource limit, never an answer.

use std::{collections::BTreeSet, mem, rc::Rc};

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::ImplAstIndex,
    compiler::error::InternalCompilationError,
    internal_compilation_error,
    module::{LocalFunctionId, TraitId},
    std::core_traits_names::VALUE_TRAIT_NAME,
    types::{
        effect_polarity::EffectPolarity,
        effects::{EffType, EffectVar},
        mutability::MutType,
        r#type::{Type, TypeKind, TypeVar},
        type_inference::{effect_solver::EffectRelating, unify::UnifiedTypeInference},
        type_like::{TypeLike, instantiate_types},
        type_mapper::{BitmapInstantiationMapper, EffectErasingMapper, TypeMapper},
        type_scheme::PubTypeConstraint,
    },
};

use itertools::Itertools;

use super::{
    TRAIT_SOLVER_RECURSION_LIMIT, TraitSolver, improvement::TraitImprovementCandidate,
    matching::input_head_may_match,
};

/// Whether a candidate applies to an application: whether it does for every instantiation of
/// it.
enum Applies {
    Yes(Rc<Proof>),
    /// It does not, as the application is.
    No,
    /// The search reached its depth limit before it could tell.
    Undecided,
    /// The search cannot tell: its prerequisites keep changing what the others read, or read
    /// an effect that cannot be read.
    Blocked,
}

/// Whether a candidate could apply to an application once the variables that may still be
/// given are, see [`ApplyingSearch::chosen`]. It is told from types alone, and `Yes` wherever
/// the search does not rule it out: an answer that giving those variables cannot turn from
/// `No` to `Yes`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Could {
    Yes,
    No,
    /// The search reached its depth limit before it could tell.
    Undecided,
}

/// What could provide a prerequisite once the variables that may still be given are, see
/// [`Could`].
#[derive(Clone)]
enum Options {
    /// Nothing could.
    None,
    /// Only the requirement of the contract of this index could.
    Contract(usize),
    /// Only this implementation could.
    Candidate(Rc<TraitImprovementCandidate>),
    /// Several could, or something that the search does not look into.
    Many,
    /// The search reached its depth limit before it could tell.
    Undecided,
}

/// A prerequisite of an implementation that the search supposes to apply, see
/// [`TraitSolver::could_apply`].
struct Supposed {
    prerequisite: PubTypeConstraint,
    depth: usize,
    /// The applications that it is a prerequisite of, outermost first, see
    /// [`ApplyingSearch::supposing`].
    under: Vec<(Application, Vec<Type>)>,
    /// Whether the one thing that could provide it was found, and followed.
    followed: bool,
}

/// What a search found to provide an application.
#[derive(Clone)]
enum Tried {
    Provided(Provider),
    /// Nothing provides it as it is, whatever its variables are: no implementation applies,
    /// or one does and another could once the variables that may still be given are, or two
    /// do, and then neither decides.
    NoProvider,
    /// The search reached its depth limit before it could tell.
    Undecided,
    /// The search cannot tell, see [`Applies::Blocked`].
    Blocked,
}

/// What a prerequisite was last tried with, and what that gave.
struct Attempt {
    /// Its inputs as it read them, in the state that the head and the proofs of the other
    /// prerequisites gave, effects included; `None` if their effects could not be read.
    reads: Option<Vec<Type>>,
    tried: Tried,
}

/// What the search answers for an application, see [`TraitSolver::applying_impl_proof`].
pub(crate) enum Applying {
    /// An implementation applies, by this proof.
    Proven(AppliedProof),
    /// None applies.
    Nothing,
    /// The search cannot tell, see [`Applies::Blocked`].
    Unknown,
}

/// How many applications a search looks into before it gives up, as it does past the nesting
/// limit: implementations whose prerequisites grow in several directions, or require one
/// another in many circles, make a search that the nesting limit alone does not end.
const APPLYING_SEARCH_WORK_LIMIT: usize = 10_000;

/// The pending implementations that an answer rests on: once inferred, one of them could change
/// it.
type RestsOn = BTreeSet<ImplAstIndex>;

/// An application, as the search knows it: a trait and its inputs, in which the type variables
/// made in the trial that are still to be given are named by the place where they first show.
/// Nothing is known of such a variable but where it shows, and what is found for an
/// application is found for every instantiation of it, or for some: so two applications that
/// differ by the names of these variables are one. A chain of prerequisites that makes new
/// variables at each step then returns to an application that it met, as one that makes none
/// does.
type Application = (TraitId, Vec<Type>);

/// Names the type variables made from `first` on by the place where they first show in what
/// it maps, see [`Application`].
struct NamingByPlace {
    first: TypeVar,
    shown: Vec<TypeVar>,
}

impl TypeMapper for NamingByPlace {
    fn map_type(&mut self, ty: Type) -> Type {
        let TypeKind::Variable(var) = *ty.data() else {
            return ty;
        };
        if var < self.first {
            return ty;
        }
        let place = self.shown.iter().position(|shown| *shown == var);
        let place = place.unwrap_or_else(|| {
            self.shown.push(var);
            self.shown.len() - 1
        });
        Type::variable(TypeVar::new(self.first.name() + place as u32))
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, eff_ty: &EffType) -> EffType {
        eff_ty.clone()
    }
}

/// An application being proven.
struct ProvingFrame {
    application: Application,
    /// Whether its trait allows impls to require one another in a circle, which then holds.
    may_close_circle: bool,
    /// The positions in the stack of the applications still being proven that its answer asked
    /// for, or that what it asked for rests on.
    heads: Vec<usize>,
    /// The applications that its answer met, below it.
    visited: FxHashSet<Application>,
}

/// Where an answer is kept: its application and its nesting depth.
type KeptAt = (Application, usize);

/// Where what could provide an application is kept: the application, the output types asked
/// of it, and what the variables that the search met first are in the trial, if it gave them
/// anything, as the contract then states other applications.
type OptionsAt = (Application, Vec<Type>, Option<Vec<Type>>);

/// A state of the trial that a prerequisite is looked for in, which stays as it is meanwhile.
struct Scope {
    /// The first effect variable that the state does not hold.
    first_effect_var: EffectVar,
    /// For each application met at a nesting depth whose variables the state holds, and no
    /// state around it does, what the search found: that depends only on the application,
    /// the contract, the implementations and that state, so it is found once. An answer that
    /// rests on an application still being proven holds on its path only, and is not kept.
    found: FxHashMap<KeptAt, Kept>,
}

/// What a search found for an application, kept for the next time it meets it.
struct Kept {
    found: Tried,
    rests_on: RestsOn,
    /// The applications that finding it met: it holds again where none is being proven.
    visited: FxHashSet<Application>,
}

/// The proof that a search found for an application, with the contract that it read, see
/// [`TraitSolver::build_applied`].
pub(crate) struct AppliedProof {
    proof: Rc<Proof>,
    contract: Vec<PubTypeConstraint>,
}

/// Why an implementation applies to an application: what provides each of its prerequisites.
/// It names no variable, so it can be built in any state.
struct Proof {
    candidate: TraitImprovementCandidate,
    /// What provides each prerequisite of the candidate, by its index.
    prerequisites: Vec<(usize, Provider)>,
}

/// What provides a prerequisite.
#[derive(Clone)]
enum Provider {
    /// Nothing that has anything to relate: it is `Value`, or what a payload's layout or
    /// storage takes, or an application being proven, which a circle returns to.
    Holding,
    /// The representation of its input.
    Representation,
    /// The requirement of the contract of this index, see [`ApplyingSearch::contract`].
    Contract(usize),
    /// An implementation that applies to it.
    Implementation(Rc<Proof>),
}

/// The building of proofs in one state of an inference.
struct Building<'a> {
    /// The requirements of the contract, see [`ApplyingSearch::contract`].
    contract: &'a [PubTypeConstraint],
    /// Whether a search builds them, see [`TraitSolver::build_provider`].
    in_trial: bool,
    /// The outputs of the proofs built so far, by their inputs: a proof that several rest on
    /// is built once.
    built: FxHashMap<(*const Proof, Vec<Type>), AppliedOutputs>,
}

impl<'a> Building<'a> {
    fn new(contract: &'a [PubTypeConstraint], in_trial: bool) -> Self {
        Self {
            contract,
            in_trial,
            built: FxHashMap::default(),
        }
    }
}

/// One search for the implementation that applies to an application, through the
/// prerequisites of its candidates.
struct ApplyingSearch {
    /// The first type variable that the trial makes: those from it on are its own.
    first_ty_var: TypeVar,
    /// The states that prerequisites are being looked for in, outermost first, after the one
    /// that the search started in.
    scopes: Vec<Scope>,
    /// The requirements of the contract, in the order that proofs name them by.
    contract: Vec<PubTypeConstraint>,
    /// For each of them, whether another states the output effects of its application
    /// differently, see [`TraitSolver::contract_of`]: no prerequisite reads it yet.
    unsettled: Vec<bool>,
    /// The type variables that existed before the search and that it could meet: those of the
    /// application and of the contract. An implementation applies for every instantiation of
    /// them, so the search never narrows them to tell that one does.
    met: Vec<Type>,
    /// Those of them that the callers choose, the written generics that nothing determines:
    /// nothing gives them anything more. Any other variable may still be given: one that
    /// inference is yet to solve, or one of an implementation being applied.
    chosen: Vec<Type>,
    /// The applications being proven, outermost first.
    proving: Vec<ProvingFrame>,
    /// What the search found that could provide an application, with the pending
    /// implementations that it rests on.
    options: FxHashMap<OptionsAt, (Options, RestsOn)>,
    /// The applications that the search is telling whether something could provide,
    /// outermost first, each with its inputs as the trial had them.
    supposing: Vec<(Application, Vec<Type>)>,
    /// How many times it met one of them again and took it that something could provide it,
    /// and how many times that nothing could, see [`TraitSolver::met_again`].
    circles_supposed: usize,
    circles_refused: usize,
    /// How many applications the search looked into, each time it did: a search that looks
    /// into more than [`APPLYING_SEARCH_WORK_LIMIT`] does not tell.
    work: usize,
}

impl ApplyingSearch {
    /// The scope that keeps what is found for an application of inputs `input_tys`: the
    /// outermost whose state holds all their effect variables, if any does. Their type
    /// variables are those that existed before the search, which every state holds as they
    /// were, or are still to be given, which no state knows anything of.
    fn scope_of(&self, input_tys: &[Type]) -> Option<usize> {
        let mut effect_vars = FxHashSet::default();
        for ty in input_tys {
            ty.fill_with_inner_effect_vars(&mut effect_vars);
        }
        self.scopes
            .iter()
            .position(|scope| effect_vars.iter().all(|var| *var < scope.first_effect_var))
    }

    /// The application of `trait_id` to `input_tys`, as the trial has them, and `output_tys`
    /// with it, as the search knows them, see [`Application`].
    fn known_as(
        &self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
    ) -> (Application, Vec<Type>) {
        let mut naming = NamingByPlace {
            first: self.first_ty_var,
            shown: Vec::new(),
        };
        let input_tys = input_tys.iter().map(|ty| ty.map(&mut naming)).collect();
        let output_tys = output_tys.iter().map(|ty| ty.map(&mut naming)).collect();
        ((trait_id, input_tys), output_tys)
    }

    /// Record that the answer under way asked for the application proven at `start` of the
    /// stack, or for what rests on it.
    fn rest_on(&mut self, start: usize) {
        let heads = &mut self.frame_mut().heads;
        if !heads.contains(&start) {
            heads.push(start);
        }
    }

    /// Whether each application from the one proven at `start` of the stack to the top may be
    /// on a circle, so that asking for that application from here closes one that holds.
    fn path_may_close_circle(&self, start: usize) -> bool {
        self.proving[start..]
            .iter()
            .all(|frame| frame.may_close_circle)
    }

    /// The frame of the application being proven.
    fn frame(&self) -> &ProvingFrame {
        self.proving.last().expect("an application being proven")
    }

    /// See [`Self::frame`].
    fn frame_mut(&mut self) -> &mut ProvingFrame {
        self.proving
            .last_mut()
            .expect("an application being proven")
    }
}

/// The outputs of an implementation that applies to an application, in the variables of the
/// inference that it was applied in.
#[derive(Clone)]
pub(crate) struct AppliedOutputs {
    pub(crate) output_tys: Vec<Type>,
    pub(crate) output_effs: Vec<EffType>,
}

/// A candidate with fresh variables for its generics.
struct CandidateInstance {
    head_inputs: Vec<Type>,
    outputs: AppliedOutputs,
    prerequisites: Vec<PubTypeConstraint>,
}

impl CandidateInstance {
    fn new(candidate: &TraitImprovementCandidate, ty_inf: &mut UnifiedTypeInference) -> Self {
        match candidate {
            TraitImprovementCandidate::Concrete {
                input_tys,
                output_tys,
                output_effs,
            } => Self {
                head_inputs: input_tys.clone(),
                outputs: AppliedOutputs {
                    output_tys: output_tys.clone(),
                    output_effs: output_effs.clone(),
                },
                prerequisites: Vec::new(),
            },
            TraitImprovementCandidate::Blanket {
                input_tys,
                output_tys,
                output_effs,
                ty_var_count,
                eff_var_count,
                constraints,
            } => {
                let subst = (
                    ty_inf.fresh_type_var_subst(*ty_var_count),
                    ty_inf.fresh_effect_var_subst(*eff_var_count),
                );
                let mut mapper = BitmapInstantiationMapper::new(&subst);
                Self {
                    head_inputs: instantiate_types(input_tys, &mut mapper),
                    outputs: AppliedOutputs {
                        output_tys: instantiate_types(output_tys, &mut mapper),
                        output_effs: output_effs
                            .iter()
                            .map(|eff| mapper.map_effect_type(eff))
                            .collect(),
                    },
                    prerequisites: instantiate_types(constraints, &mut mapper),
                }
            }
        }
    }
}

/// Whether an implementation head `head` can have `query` as an instance: a variable of the
/// query is not an instance of anything but a variable. Effects and nested types are left to
/// the full match.
fn head_may_have_instance(head: Type, query: Type) -> bool {
    use TypeKind::*;
    match (&*head.data(), &*query.data()) {
        (Variable(_), _) => true,
        (_, Variable(_)) => false,
        _ => super::matching::input_head_may_match(head, query),
    }
}

/// The most turns in which the prerequisites of a candidate with `count` of them read what
/// the others gave: each can wait for every other once, and be read once more.
fn turns(count: usize) -> usize {
    2 * count + 2
}

impl TraitSolver<'_> {
    /// The proof that an implementation applies to the application of `trait_id` to
    /// `input_tys`, if one does. The search narrows nothing and leaves `ty_inf` as it was:
    /// [`Self::build_applied`] then gives the outputs. The contract is that of `reader`, a
    /// function that the application is of.
    ///
    /// Whatever the answer, the pending implementations that it rests on are recorded as
    /// waits. A search that reaches its depth limit is an error, never an answer.
    pub(crate) fn applying_impl_proof(
        &mut self,
        ty_inf: &mut UnifiedTypeInference,
        reader: Option<LocalFunctionId>,
        trait_id: TraitId,
        input_tys: &[Type],
        span: Location,
    ) -> Result<Applying, InternalCompilationError> {
        let first_effect_var = ty_inf.next_effect_var();
        let (contract, unsettled) = self.contract_of(ty_inf, reader, span)?;
        let mut search = ApplyingSearch {
            first_ty_var: ty_inf.next_type_var(),
            scopes: vec![Scope {
                first_effect_var,
                found: FxHashMap::default(),
            }],
            contract,
            unsettled,
            met: ty_inf.applying_protected_roots(input_tys)?,
            chosen: ty_inf.rigid_declared_roots()?,
            proving: Vec::new(),
            options: FxHashMap::default(),
            supposing: Vec::new(),
            circles_supposed: 0,
            circles_refused: 0,
            work: 0,
        };
        let mut rests_on = RestsOn::new();
        let holds = {
            let mut trial = ty_inf.speculate();
            let relating = trial.set_effect_relating(EffectRelating::Trial {
                first: first_effect_var,
            });
            let holds = self.applying_impl_outputs_at(
                &mut search,
                &mut trial,
                trait_id,
                input_tys,
                span,
                0,
                &[],
                &mut rests_on,
            );
            trial.set_effect_relating(relating);
            holds
        };
        self.impls.pending.wait_for(rests_on);
        match holds? {
            Tried::Provided(Provider::Implementation(proof)) => {
                Ok(Applying::Proven(AppliedProof {
                    proof,
                    contract: search.contract,
                }))
            }
            Tried::Provided(_) => unreachable!("an application met first closes no circle"),
            Tried::NoProvider => Ok(Applying::Nothing),
            Tried::Blocked => Ok(Applying::Unknown),
            Tried::Undecided => Err(internal_compilation_error!(
                TraitSolverRecursionLimitExceeded {
                    trait_ref: trait_id,
                    input_tys: ty_inf.substitute_in_types(input_tys)?,
                    fn_span: span,
                }
            )),
        }
    }

    /// The outputs of the implementation that `proven` has apply to the application of inputs
    /// `input_tys`: the proof is built in `ty_inf` as evidence is. That links the outputs to
    /// the application's inputs, and to the contract's outputs that its prerequisites take;
    /// what fails there is an error, or a condition given to the callers.
    pub(crate) fn build_applied(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        proven: &AppliedProof,
        input_tys: &[Type],
        span: Location,
    ) -> Result<AppliedOutputs, InternalCompilationError> {
        let mut building = Building::new(&proven.contract, false);
        let input_tys = ty_inf.substitute_in_types(input_tys)?;
        self.build_proof(ty_inf, &mut building, &proven.proof, &input_tys, span)
    }

    /// The requirements of the contract of `reader` as a search takes them, and for each,
    /// whether it is unsettled. Those of one trait with the same inputs are one, with their
    /// fixed output effects together as inference combines such bounds: an effect that the
    /// implementation performs fits all of them, one that it receives includes all of them.
    ///
    /// Which is written first must not matter to what a prerequisite reads, now or once
    /// inference gives more types. So a requirement is unsettled, and waits to be read, where
    /// another one of the same application states an output effect differently with a
    /// variable, until inference makes them one or refuses them; and where another one that
    /// may still become the same application states a different bound, as the bounds would
    /// then combine.
    fn contract_of(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        reader: Option<LocalFunctionId>,
        span: Location,
    ) -> Result<(Vec<PubTypeConstraint>, Vec<bool>), InternalCompilationError> {
        let requirements = ty_inf.contract_requirements_of(reader);
        let mut contract: Vec<PubTypeConstraint> = Vec::new();
        let mut unsettled: Vec<bool> = Vec::new();
        for requirement in ty_inf.substitute_in_constraints(&requirements)? {
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_effs,
                ..
            } = &requirement
            else {
                contract.push(requirement);
                unsettled.push(false);
                continue;
            };
            let same = contract.iter_mut().position(|stated| {
                matches!(stated, PubTypeConstraint::HaveTrait {
                    trait_id: stated_trait,
                    input_tys: stated_inputs,
                    ..
                } if stated_trait == trait_id && stated_inputs == input_tys)
            });
            let Some(same) = same else {
                contract.push(requirement);
                unsettled.push(false);
                continue;
            };
            let PubTypeConstraint::HaveTrait {
                output_effs: stated_effs,
                ..
            } = &mut contract[same]
            else {
                unreachable!("the same application is a trait application")
            };
            let polarities = self.output_effect_polarities(*trait_id);
            for (index, (stated, effect)) in stated_effs.iter_mut().zip(output_effs).enumerate() {
                if stated.has_variables() || effect.has_variables() {
                    unsettled[same] |= stated != effect;
                    continue;
                }
                let combined = polarities
                    .get(index)
                    .and_then(|polarity| polarity.combined_bounds(stated, effect));
                if let Some(combined) = combined {
                    *stated = combined;
                }
            }
        }
        // Once solving has nothing left to do, no two requirements become one any more.
        if !ty_inf.waits_ended() {
            let chosen = ty_inf.rigid_declared_roots()?;
            for first in 0..contract.len() {
                for second in first + 1..contract.len() {
                    let (
                        PubTypeConstraint::HaveTrait {
                            trait_id: first_trait,
                            input_tys: first_inputs,
                            output_effs: first_effs,
                            ..
                        },
                        PubTypeConstraint::HaveTrait {
                            trait_id: second_trait,
                            input_tys: second_inputs,
                            output_effs: second_effs,
                            ..
                        },
                    ) = (&contract[first], &contract[second])
                    else {
                        continue;
                    };
                    let other_bounds = first_effs.iter().zip(second_effs).any(|(first, second)| {
                        first != second && !first.has_variables() && !second.has_variables()
                    });
                    if first_trait != second_trait || !other_bounds {
                        continue;
                    }
                    if ty_inf.could_become_same_inputs(
                        first_inputs,
                        second_inputs,
                        &chosen,
                        span,
                    )? {
                        unsettled[first] = true;
                        unsettled[second] = true;
                    }
                }
            }
        }
        Ok((contract, unsettled))
    }

    /// Build `proof` that an implementation applies to an application of inputs `input_tys`,
    /// as evidence is built: instantiate the implementation, make its head the inputs, and
    /// relate each of its prerequisites to what provides it, effects included. Gives its
    /// outputs.
    fn build_proof(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        building: &mut Building,
        proof: &Proof,
        input_tys: &[Type],
        span: Location,
    ) -> Result<AppliedOutputs, InternalCompilationError> {
        let key = (proof as *const Proof, input_tys.to_vec());
        if let Some(outputs) = building.built.get(&key) {
            return Ok(outputs.clone());
        }
        let instance = CandidateInstance::new(&proof.candidate, ty_inf);
        // The application is an instance of the head, as in the trial: what the head names is
        // the application's, so an output that the head names is too.
        for (head, query) in instance.head_inputs.iter().zip(input_tys) {
            Self::unify_selected_by_types(ty_inf, *head, *query, input_tys[0], span)?;
        }
        for (index, provider) in &proof.prerequisites {
            let prerequisite = &instance.prerequisites[*index];
            self.build_provider(ty_inf, building, prerequisite, provider, span)?;
        }
        building.built.insert(key, instance.outputs.clone());
        Ok(instance.outputs)
    }

    /// Relate `prerequisite` to what provides it, as evidence is built. A requirement of the
    /// contract provides with the same inputs, effects included: inference makes them so. A
    /// search read them so, in a state where they were, and learns nothing from them: what a
    /// prerequisite read is not what it gives.
    fn build_provider(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        building: &mut Building,
        prerequisite: &PubTypeConstraint,
        provider: &Provider,
        span: Location,
    ) -> Result<(), InternalCompilationError> {
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            ..
        } = prerequisite
        else {
            return Ok(());
        };
        // The inputs as the application has them: an error names them.
        let input_tys = &ty_inf.substitute_in_types(input_tys)?;
        let provided = match provider {
            Provider::Holding => return Ok(()),
            Provider::Representation => {
                if let Some(repr) = self.repr_of_head_for(*trait_id, input_tys, span)? {
                    ty_inf.unify_same_type_with_sub_effects(repr, span, output_tys[0], span)?;
                }
                return Ok(());
            }
            Provider::Contract(given) => {
                let PubTypeConstraint::HaveTrait {
                    input_tys: given_inputs,
                    output_tys,
                    output_effs,
                    ..
                } = &building.contract[*given]
                else {
                    unreachable!("a requirement of the contract that provides is an application")
                };
                if !building.in_trial {
                    for (current, expected) in input_tys.iter().zip(given_inputs) {
                        ty_inf.unify_same_type(*current, span, *expected, span)?;
                    }
                }
                AppliedOutputs {
                    output_tys: output_tys.clone(),
                    output_effs: output_effs.clone(),
                }
            }
            Provider::Implementation(proof) => {
                self.build_proof(ty_inf, building, proof, input_tys, span)?
            }
        };
        self.relate_applied_outputs(
            ty_inf,
            *trait_id,
            input_tys,
            &provided,
            output_tys,
            output_effs,
            span,
        )
    }

    /// Whether an implementation may apply to the application of `trait_id` to `input_tys`:
    /// one has a head that the application may be an instance of. If none may, the answer rests
    /// on the pending implementations that could, which are recorded as waits.
    pub(crate) fn may_have_applying_impl(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
    ) -> Result<bool, InternalCompilationError> {
        let input_tys = ty_inf.substitute_in_types(input_tys)?;
        let accepts = |heads: &[Type]| {
            heads
                .iter()
                .zip(&input_tys)
                .all(|(&head, &query)| head_may_have_instance(head, query))
        };
        let may_apply = self.has_candidates_with_heads(trait_id, accepts)
            || self
                .impls
                .pending
                .interfaces(trait_id)
                .any(|interface| accepts(&interface.input_tys));
        if !may_apply {
            let pending = &self.impls.pending;
            pending.wait_for(
                pending
                    .instances_of(trait_id, &input_tys)
                    .collect::<Vec<_>>(),
            );
        }
        Ok(may_apply)
    }

    /// The implementations whose head the application of `trait_id` to `input_tys` may be an
    /// instance of: the visible ones, and the pending ones whose interface is known. If
    /// `once_given`, those whose head it may only be an instance of once its variables are
    /// given, instead.
    fn applying_candidates(
        &self,
        trait_id: TraitId,
        input_tys: &[Type],
        once_given: bool,
    ) -> Vec<TraitImprovementCandidate> {
        let accepts = |heads: &[Type]| {
            let heads = || heads.iter().zip(input_tys);
            let as_it_is = heads().all(|(&head, &query)| head_may_have_instance(head, query));
            if once_given {
                !as_it_is && heads().all(|(&head, &query)| input_head_may_match(head, query))
            } else {
                as_it_is
            }
        };
        let mut candidates = self.candidates_with_heads(trait_id, accepts);
        candidates.extend(
            self.impls
                .pending
                .interfaces(trait_id)
                .filter(|interface| accepts(&interface.input_tys))
                .map(|interface| TraitImprovementCandidate::Blanket {
                    input_tys: interface.input_tys.clone(),
                    output_tys: interface.output_tys.clone(),
                    output_effs: interface.output_effs.clone(),
                    ty_var_count: interface.ty_var_count,
                    eff_var_count: interface.eff_var_count,
                    constraints: interface.constraints.clone(),
                }),
        );
        candidates
    }

    /// What provides the application of `trait_id` to `input_tys`, met `depth` prerequisites
    /// deep in a trial, where the variables of `outer` are not to be narrowed either: the
    /// implementation that applies, as [`Self::applying_impl_proof`], or the circle that it
    /// closes. The trial is left as it was. Adds the pending implementations that the answer
    /// rests on to `rests_on`.
    #[allow(clippy::too_many_arguments)]
    fn applying_impl_outputs_at(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        span: Location,
        depth: usize,
        outer: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<Tried, InternalCompilationError> {
        let input_tys = ty_inf.substitute_in_types(input_tys)?;
        // A pending implementation that may have the application as an instance could apply
        // too, which would change the answer, whatever it is.
        rests_on.extend(self.impls.pending.instances_of(trait_id, &input_tys));
        let (application, _) = search.known_as(trait_id, &input_tys, &[]);
        if let Some(frame) = search.proving.last_mut() {
            frame.visited.insert(application.clone());
        }
        // A circle of prerequisites holds if each application on it may be on one, as
        // selecting implementations has it; the answers on the way depend on that path.
        if let Some(start) = search
            .proving
            .iter()
            .position(|frame| frame.application == application)
        {
            search.rest_on(start);
            return Ok(if search.path_may_close_circle(start) {
                Tried::Provided(Provider::Holding)
            } else {
                Tried::NoProvider
            });
        }
        search.work += 1;
        if depth > TRAIT_SOLVER_RECURSION_LIMIT || search.work > APPLYING_SEARCH_WORK_LIMIT {
            return Ok(Tried::Undecided);
        }
        let index = search.proving.len();
        search.proving.push(ProvingFrame {
            application,
            may_close_circle: self.trait_def(trait_id).allows_recursive_impls(),
            heads: Vec::new(),
            visited: FxHashSet::default(),
        });
        let found = self.applying_impl_of(
            search, ty_inf, trait_id, &input_tys, span, depth, outer, rests_on,
        );
        let frame = search.proving.pop().expect("the frame of this application");
        // What this answer rested on and met below it, the answer that asked for it did too.
        for start in frame.heads.into_iter().filter(|&start| start < index) {
            search.rest_on(start);
        }
        if let Some(parent) = search.proving.last_mut() {
            parent.visited.extend(frame.visited);
        }
        found
    }

    /// The implementation that applies to the application of `trait_id` to `input_tys`, which
    /// is being proven, see [`Self::applying_impl_outputs_at`].
    #[allow(clippy::too_many_arguments)]
    fn applying_impl_of(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        span: Location,
        depth: usize,
        outer: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<Tried, InternalCompilationError> {
        let mut candidates = self.applying_candidates(trait_id, input_tys, false);
        if candidates.is_empty() {
            return Ok(Tried::NoProvider);
        }
        // What applying must not narrow: the application's inputs, what the enclosing
        // applications must not narrow, and what the search met.
        let protected = ty_inf.variable_roots(
            input_tys
                .iter()
                .flat_map(|ty| ty.inner_ty_vars())
                .map(Type::variable)
                .chain(outer.iter().copied())
                .chain(search.met.iter().copied()),
        )?;
        let scope = search.scope_of(input_tys);
        let key = (search.frame().application.clone(), depth);
        // A kept answer holds again unless what finding it met is being proven now: a circle
        // through it would close differently.
        let kept = scope
            .and_then(|scope| search.scopes[scope].found.get(&key))
            .filter(|kept| {
                !search
                    .proving
                    .iter()
                    .any(|frame| kept.visited.contains(&frame.application))
            });
        if let Some(kept) = kept {
            rests_on.extend(kept.rests_on.iter().copied());
            let (found, visited) = (kept.found.clone(), kept.visited.clone());
            search.frame_mut().visited.extend(visited);
            return Ok(found);
        }
        // Effects do not select an implementation: which one applies is found from types
        // alone, so it is the same wherever the search meets the application. Coherence lets
        // at most one apply where the contract holds; two only apply where it cannot, and then
        // neither decides. Every candidate is tried, so what the answer rests on does not
        // depend on their order.
        let mut found_rests_on = RestsOn::new();
        let mut applying = None;
        let mut appliers = 0;
        let mut others = Vec::new();
        for (index, candidate) in candidates.iter().enumerate() {
            let mut candidate_rests_on = RestsOn::new();
            let mut speculation = ty_inf.speculate();
            let applies = self.apply_candidate(
                search,
                &mut speculation,
                candidate,
                input_tys,
                span,
                depth,
                &protected,
                &mut candidate_rests_on,
            )?;
            drop(speculation);
            match applies {
                Applies::Yes(proof) => {
                    appliers += 1;
                    applying = Some(proof);
                    found_rests_on.extend(candidate_rests_on);
                }
                applies => others.push((index, applies, candidate_rests_on)),
            }
        }
        // Two that apply decide nothing, whatever the others do. Below that, a candidate that
        // does not apply matters only if it could once the variables that may still be given
        // are. Where one applies, two then do: it does not decide, so that the answer is the
        // same whether it is asked for before they are given or after. Where none does, the
        // answer rests on what that candidate rests on, and is unknown where the search
        // cannot tell of it.
        let (mut could, mut undecided, mut blocked) = (false, false, false);
        if appliers == 1 {
            // So could one whose head the application is not an instance of yet.
            found_rests_on.extend(self.impls.pending.meeting(trait_id, input_tys));
            let first = candidates.len();
            candidates.extend(self.applying_candidates(trait_id, input_tys, true));
            others.extend(
                (first..candidates.len()).map(|index| (index, Applies::No, RestsOn::new())),
            );
        }
        for (index, applies, candidate_rests_on) in others {
            let matters = match appliers {
                0 => !matches!(applies, Applies::No) || !candidate_rests_on.is_empty(),
                1 => true,
                _ => false,
            };
            if !matters {
                continue;
            }
            let mut could_rest_on = RestsOn::new();
            match self.could_apply(
                search,
                &mut ty_inf.speculate(),
                &candidates[index],
                input_tys,
                &[],
                span,
                depth,
                &mut could_rest_on,
            )? {
                Could::No => continue,
                Could::Undecided => undecided = true,
                Could::Yes => {
                    could = true;
                    match applies {
                        Applies::Undecided => undecided = true,
                        Applies::Blocked => blocked = true,
                        Applies::Yes(_) | Applies::No => {}
                    }
                }
            }
            found_rests_on.extend(candidate_rests_on);
            found_rests_on.extend(could_rest_on);
        }
        let found = match (appliers, applying) {
            (2.., _) => Tried::NoProvider,
            _ if undecided => Tried::Undecided,
            (1, Some(proof)) if !could => Tried::Provided(Provider::Implementation(proof)),
            (1, _) => Tried::NoProvider,
            _ if blocked => Tried::Blocked,
            _ => Tried::NoProvider,
        };
        let frame = search.frame();
        let index = search.proving.len() - 1;
        let provisional = frame.heads.iter().any(|&start| start < index);
        if let Some(scope) = scope
            && !provisional
        {
            let kept = Kept {
                found: found.clone(),
                rests_on: found_rests_on.clone(),
                visited: frame.visited.clone(),
            };
            search.scopes[scope].found.insert(key, kept);
        }
        rests_on.extend(found_rests_on);
        Ok(found)
    }

    /// Whether `candidate` applies to the application: match its head against it and find
    /// what provides its prerequisites, in the trial `ty_inf`, which the caller rolls back,
    /// without narrowing the variables of `protected`. Adds what the answer rests on to
    /// `rests_on`.
    ///
    /// What provides its prerequisites is found in turns, see [`Self::read_in_turns`]. Once a
    /// turn changes nothing, the candidate applies if the proofs of all hold together and give
    /// every input.
    #[allow(clippy::too_many_arguments)]
    fn apply_candidate(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        candidate: &TraitImprovementCandidate,
        input_tys: &[Type],
        span: Location,
        depth: usize,
        protected: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<Applies, InternalCompilationError> {
        let CandidateInstance {
            head_inputs,
            prerequisites,
            ..
        } = CandidateInstance::new(candidate, ty_inf);
        // The application is an instance of the head: the head's variables are its types and
        // effects. Types decide whether it is: a relation between effects that fails is left
        // to building the proof.
        if !ty_inf.try_unify_same_types(head_inputs.iter().zip(input_tys), span)?
            || !ty_inf.roots_still_distinct_variables(protected)?
        {
            return Ok(Applies::No);
        }
        // The effects of the head are the application's, whatever the prerequisites give them.
        let head_effects = ty_inf.unread_effect_classes(&head_inputs, &[])?;
        ty_inf.read_effects_at_least_solution(&head_effects);

        // The prerequisites that read what the head alone gives: no other changes that, so
        // they are tried once.
        let mut by_head = Vec::with_capacity(prerequisites.len());
        for (prerequisite, open) in
            prerequisites
                .iter()
                .zip(Self::open_inputs(ty_inf, &prerequisites, protected)?)
        {
            let reads_effects = match prerequisite {
                PubTypeConstraint::HaveTrait { input_tys, .. } => {
                    !ty_inf.unread_effect_classes(input_tys, &[])?.is_empty()
                }
                _ => false,
            };
            by_head.push(open.is_empty() && !reads_effects);
        }
        let (attempts, settled) = self.read_in_turns(
            search,
            ty_inf,
            &prerequisites,
            &by_head,
            span,
            depth,
            protected,
            rests_on,
        )?;
        let (mut undecided, mut blocked) = (false, !settled);
        for (index, attempt) in attempts.iter().enumerate() {
            match attempt.tried {
                Tried::Provided(_) => {}
                // What it read no longer changes: nothing provides it.
                Tried::NoProvider if settled || by_head[index] => return Ok(Applies::No),
                Tried::NoProvider => {}
                Tried::Undecided => undecided = true,
                Tried::Blocked => blocked = true,
            }
        }
        if undecided {
            return Ok(Applies::Undecided);
        }
        if blocked {
            return Ok(Applies::Blocked);
        }
        let mut state = ty_inf.speculate();
        let holds = self.build_providers(
            &search.contract,
            &mut state,
            &prerequisites,
            attempts.iter().map(Some),
            |_| true,
            protected,
            span,
        )?;
        // An input that nothing gives: no evidence could be built.
        let given = holds
            && Self::open_inputs(&mut state, &prerequisites, protected)?
                .iter()
                .all(|open| open.is_empty());
        drop(state);
        if !given {
            return Ok(Applies::No);
        }
        let prerequisites = attempts
            .into_iter()
            .enumerate()
            .filter_map(|(index, attempt)| match attempt.tried {
                Tried::Provided(provider) => Some((index, provider)),
                _ => None,
            })
            .collect();
        Ok(Applies::Yes(Rc::new(Proof {
            candidate: candidate.clone(),
            prerequisites,
        })))
    }

    /// Whether `candidate` could apply to the application of inputs `input_tys` once the
    /// variables that may still be given are, see [`Could`]: its head could match, its output
    /// types could be `output_tys`, those that are asked of it, and something could then
    /// provide each of its prerequisites. Where only one thing could provide a prerequisite,
    /// that gives its outputs, and, if it is an implementation, its own prerequisites, which
    /// are looked at with the others, until nothing more follows: so the answer does not
    /// depend on the order of the prerequisites, of the candidate or of what it applies
    /// through.
    ///
    /// Makes the trial `ty_inf` what the candidate applying would make it, as far as that
    /// follows. Adds to `rests_on` the pending implementations that it could apply through.
    #[allow(clippy::too_many_arguments)]
    fn could_apply(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        candidate: &TraitImprovementCandidate,
        input_tys: &[Type],
        output_tys: &[Type],
        span: Location,
        depth: usize,
        rests_on: &mut RestsOn,
    ) -> Result<Could, InternalCompilationError> {
        let mut supposed = Vec::new();
        let under = search.supposing.clone();
        if !Self::suppose(
            search,
            ty_inf,
            candidate,
            input_tys,
            output_tys,
            span,
            depth,
            &under,
            &mut supposed,
        )? {
            return Ok(Could::No);
        }
        let mut through = RestsOn::new();
        loop {
            let (mut follows, mut undecided) = (false, false);
            // Following a prerequisite adds those of what provides it, which this turn looks
            // at too.
            let mut index = 0;
            while index < supposed.len() {
                let Supposed {
                    prerequisite,
                    depth,
                    under,
                    followed,
                } = &mut supposed[index];
                index += 1;
                if *followed {
                    continue;
                }
                // It is looked at under the applications that it is a prerequisite of.
                mem::swap(&mut search.supposing, under);
                let options =
                    self.options(search, ty_inf, prerequisite, span, *depth, &mut through);
                mem::swap(&mut search.supposing, under);
                match options? {
                    Options::None => return Ok(Could::No),
                    Options::Many => {}
                    Options::Undecided => undecided = true,
                    only => {
                        if !Self::follow(search, ty_inf, index - 1, only, span, &mut supposed)? {
                            return Ok(Could::No);
                        }
                        supposed[index - 1].followed = true;
                        follows = true;
                    }
                }
            }
            if !follows {
                rests_on.extend(through);
                return Ok(if undecided {
                    Could::Undecided
                } else {
                    Could::Yes
                });
            }
        }
    }

    /// Suppose that `candidate` provides the application of inputs `input_tys` and outputs
    /// `output_tys`, itself a prerequisite of the applications `under`: make the trial
    /// `ty_inf` what its head and outputs make it, if they could be the application's, and
    /// add its prerequisites to `supposed`.
    #[allow(clippy::too_many_arguments)]
    fn suppose(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        candidate: &TraitImprovementCandidate,
        input_tys: &[Type],
        output_tys: &[Type],
        span: Location,
        depth: usize,
        under: &[(Application, Vec<Type>)],
        supposed: &mut Vec<Supposed>,
    ) -> Result<bool, InternalCompilationError> {
        let CandidateInstance {
            head_inputs,
            outputs,
            prerequisites,
        } = CandidateInstance::new(candidate, ty_inf);
        let same = head_inputs
            .iter()
            .zip(input_tys)
            .chain(outputs.output_tys.iter().zip(output_tys));
        if !Self::could_be_same(search, ty_inf, same, span)? {
            return Ok(false);
        }
        supposed.extend(prerequisites.into_iter().map(|prerequisite| Supposed {
            prerequisite,
            depth: depth + 1,
            under: under.to_vec(),
            followed: false,
        }));
        Ok(true)
    }

    /// Whether each of `pairs` could be one type once the variables that may still be given
    /// are, all at once: makes them so in the trial `ty_inf` if they could.
    fn could_be_same<'a>(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        pairs: impl Iterator<Item = (&'a Type, &'a Type)>,
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        Ok(ty_inf.try_unify_same_types(pairs, span)?
            && Self::contract_could_hold(search, ty_inf, span)?)
    }

    /// Whether the requirements of the contract could hold together as the trial `ty_inf` has
    /// them, once it gave some of their variables: those that it made the same application
    /// have the same output types, as an application has one implementation. That makes them
    /// so in the trial, which may make others the same application in turn. So which of them
    /// is written first does not matter to what the trial takes from them.
    fn contract_could_hold(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        // Giving types only makes more requirements the same application: when a turn makes
        // none, the outputs of those that are were all made the same by the turn before.
        let mut applications = usize::MAX;
        loop {
            if ty_inf.substitute_in_types(&search.met)? == search.met {
                break;
            }
            let mut stated: FxHashMap<Application, &[Type]> = FxHashMap::default();
            let mut same = Vec::new();
            for requirement in &search.contract {
                let PubTypeConstraint::HaveTrait {
                    trait_id,
                    input_tys,
                    output_tys,
                    ..
                } = requirement
                else {
                    continue;
                };
                let application = (*trait_id, ty_inf.substitute_in_types(input_tys)?);
                match stated.get(&application) {
                    Some(first) => same.extend(first.iter().zip(output_tys)),
                    None => {
                        stated.insert(application, output_tys);
                    }
                }
            }
            if same.is_empty() || stated.len() == applications {
                break;
            }
            applications = stated.len();
            if !ty_inf.try_unify_same_types(same, span)? {
                return Ok(false);
            }
        }
        ty_inf.roots_still_distinct_variables(&search.chosen)
    }

    /// Make the trial `ty_inf` what `only`, the one thing that could provide the prerequisite
    /// of `index` in `supposed`, makes it, if that could be, see [`Self::could_apply`]: a
    /// requirement of the contract gives its outputs, and an implementation its prerequisites
    /// too.
    fn follow(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        index: usize,
        only: Options,
        span: Location,
        supposed: &mut Vec<Supposed>,
    ) -> Result<bool, InternalCompilationError> {
        let Supposed {
            prerequisite,
            depth,
            under,
            ..
        } = &supposed[index];
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            ..
        } = ty_inf.substitute_in_constraint(prerequisite)?
        else {
            return Ok(true);
        };
        match only {
            Options::Contract(given) => {
                let PubTypeConstraint::HaveTrait {
                    input_tys: given_inputs,
                    output_tys: given_outputs,
                    ..
                } = &search.contract[given]
                else {
                    unreachable!("a requirement of the contract that provides is an application")
                };
                let same = given_inputs
                    .iter()
                    .zip(&input_tys)
                    .chain(given_outputs.iter().zip(&output_tys));
                Self::could_be_same(search, ty_inf, same, span)
            }
            Options::Candidate(candidate) => {
                let (application, _) = search.known_as(trait_id, &input_tys, &[]);
                let mut under = under.clone();
                under.push((application, input_tys.clone()));
                let depth = *depth;
                Self::suppose(
                    search,
                    ty_inf,
                    &candidate,
                    &input_tys,
                    &output_tys,
                    span,
                    depth,
                    &under,
                    supposed,
                )
            }
            Options::None | Options::Many | Options::Undecided => {
                unreachable!("only one thing that could provide is followed")
            }
        }
    }

    /// What could provide `prerequisite` as the trial `ty_inf` has it, once the variables
    /// that may still be given are, see [`Could`]: a requirement of the contract that it
    /// could be, an implementation that could apply, or what the search does not look into,
    /// as one that is pending or derived. Adds to `rests_on` the pending implementations
    /// that the answer rests on.
    fn options(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        prerequisite: &PubTypeConstraint,
        span: Location,
        depth: usize,
        rests_on: &mut RestsOn,
    ) -> Result<Options, InternalCompilationError> {
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            ..
        } = ty_inf.substitute_in_constraint(prerequisite)?
        else {
            return Ok(Options::Many);
        };
        // The compiler provides these by the structure of the input, which an input still to
        // be given may get.
        if trait_id == self.std_trait_id(VALUE_TRAIT_NAME)
            || !self.trait_def(trait_id).derivers.is_empty()
            || self.is_repr_trait(trait_id)
        {
            return Ok(Options::Many);
        }
        if depth > TRAIT_SOLVER_RECURSION_LIMIT {
            return Ok(Options::Undecided);
        }
        // The requirement of the contract with the same inputs provides it, whatever else
        // could: an implementation that applies too gives the same outputs.
        if let Some(given) = Self::contract_provider(search, ty_inf, trait_id, &input_tys)? {
            return Ok(Options::Contract(given));
        }
        let met = ty_inf.substitute_in_types(&search.met)?;
        let (application, known_outputs) = search.known_as(trait_id, &input_tys, &output_tys);
        let key = (
            application.clone(),
            known_outputs,
            (met != search.met).then_some(met),
        );
        if let Some((options, through)) = search.options.get(&key) {
            rests_on.extend(through.iter().copied());
            return Ok(options.clone());
        }
        if let Some(options) = self.met_again(search, ty_inf, &application, &input_tys)? {
            return Ok(options);
        }
        search.work += 1;
        if search.work > APPLYING_SEARCH_WORK_LIMIT {
            return Ok(Options::Undecided);
        }
        let circles = (search.circles_supposed, search.circles_refused);
        search.supposing.push((application, input_tys.clone()));
        let mut through = RestsOn::new();
        let options = self.options_now(
            search,
            ty_inf,
            trait_id,
            &input_tys,
            &output_tys,
            span,
            depth,
            &mut through,
        );
        search.supposing.pop();
        let options = options?;
        // What rested on an application being looked for holds on that path only: that
        // something could provide, where a circle was taken to hold, and anything, where one
        // was not.
        let supposed = search.circles_supposed != circles.0;
        let refused = search.circles_refused != circles.1;
        if !refused && (matches!(options, Options::None) || !supposed) {
            search
                .options
                .insert(key, (options.clone(), through.clone()));
        }
        rests_on.extend(through);
        Ok(options)
    }

    /// What could provide `application`, of inputs `input_tys` in the trial `ty_inf`, if the
    /// search is already telling that of it, see [`ApplyingSearch::supposing`]. Where it is
    /// the same application, that is a circle of prerequisites, which holds as selecting
    /// implementations has it: if each application on it may be on one, something could
    /// provide it, and otherwise nothing does on this path. Where it is another instance of
    /// it, by the variables still to be given, something could, as far as that goes.
    fn met_again(
        &self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        application: &Application,
        input_tys: &[Type],
    ) -> Result<Option<Options>, InternalCompilationError> {
        let mut instance = false;
        for start in 0..search.supposing.len() {
            let (supposed, supposed_inputs) = &search.supposing[start];
            if supposed != application {
                continue;
            }
            instance = true;
            if !ty_inf.knows_same_types(supposed_inputs, input_tys)? {
                continue;
            }
            let may_close = search.supposing[start..]
                .iter()
                .all(|((trait_id, _), _)| self.trait_def(*trait_id).allows_recursive_impls());
            if !may_close {
                search.circles_refused += 1;
                return Ok(Some(Options::None));
            }
            break;
        }
        if instance {
            search.circles_supposed += 1;
        }
        Ok(instance.then_some(Options::Many))
    }

    /// As [`Self::options`], for an application that is not being looked for and that no
    /// requirement of the contract states.
    #[allow(clippy::too_many_arguments)]
    fn options_now(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        span: Location,
        depth: usize,
        rests_on: &mut RestsOn,
    ) -> Result<Options, InternalCompilationError> {
        let mut found = Vec::new();
        for (index, constraint) in search.contract.iter().enumerate() {
            let PubTypeConstraint::HaveTrait {
                trait_id: given_trait,
                input_tys: given_inputs,
                output_tys: given_outputs,
                ..
            } = constraint
            else {
                continue;
            };
            if *given_trait != trait_id {
                continue;
            }
            let same = given_inputs
                .iter()
                .zip(input_tys)
                .chain(given_outputs.iter().zip(output_tys));
            if Self::could_be_same(search, &mut ty_inf.speculate(), same, span)? {
                found.push(Options::Contract(index));
            }
        }
        let mut candidates = self.applying_candidates(trait_id, input_tys, false);
        candidates.extend(self.applying_candidates(trait_id, input_tys, true));
        // A variable that may still be given could be a type that any of them serves.
        let chosen = ty_inf.variable_roots(search.chosen.iter().copied())?;
        let open = |ty: &Type| ty.data().is_variable() && !chosen.contains(ty);
        if !candidates.is_empty() && input_tys.iter().all(open) {
            return Ok(Options::Many);
        }
        // Every one is looked at, so what the answer rests on does not depend on their order.
        let mut undecided = false;
        for candidate in candidates {
            match self.could_apply(
                search,
                &mut ty_inf.speculate(),
                &candidate,
                input_tys,
                output_tys,
                span,
                depth,
                rests_on,
            )? {
                Could::No => {}
                Could::Undecided => undecided = true,
                Could::Yes => found.push(Options::Candidate(Rc::new(candidate))),
            }
        }
        let pending = self
            .impls
            .pending
            .meeting(trait_id, input_tys)
            .collect::<Vec<_>>();
        let unknown = undecided || !pending.is_empty();
        rests_on.extend(pending);
        Ok(match (found.len(), unknown) {
            (0, false) => Options::None,
            (0, true) if undecided => Options::Undecided,
            (1, false) => found.pop().expect("one was found"),
            _ => Options::Many,
        })
    }

    /// Find what provides each of `prerequisites` of a candidate whose head is matched in the
    /// trial `ty_inf`, in turns: in each, every prerequisite reads its inputs in the state
    /// that the head and the proofs that the others had the turn before give, and is tried
    /// again if it reads something new. `by_head` tells those that read what the head alone
    /// gives, which are tried once. Gives the last attempt of each, if any, whether a turn
    /// left them all as they were, and the pending implementations that the attempts rested
    /// on.
    #[allow(clippy::too_many_arguments)]
    fn read_in_turns(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        prerequisites: &[PubTypeConstraint],
        by_head: &[bool],
        span: Location,
        depth: usize,
        protected: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<(Vec<Attempt>, bool), InternalCompilationError> {
        let count = prerequisites.len();
        // In the first turn, nothing is built, and each is tried with what the head gives.
        let mut attempts: Vec<Option<Attempt>> = (0..count).map(|_| None).collect();
        let mut settled = false;
        for _ in 0..turns(count) {
            let mut tried = Vec::new();
            for index in 0..count {
                if by_head[index] && attempts[index].is_some() {
                    continue;
                }
                let mut state = ty_inf.speculate();
                let holds = self.build_providers(
                    &search.contract,
                    &mut state,
                    prerequisites,
                    attempts.iter().map(Option::as_ref),
                    |other| other != index,
                    protected,
                    span,
                )?;
                // The others do not hold together as they are: they are yet to change, or the
                // candidate does not apply.
                if !holds {
                    continue;
                }
                let reads = Self::read_inputs(&mut state, &prerequisites[index])?;
                if attempts[index]
                    .as_ref()
                    .is_some_and(|attempt| attempt.reads == reads)
                {
                    continue;
                }
                let mut attempt_rests_on = RestsOn::new();
                let found = match &reads {
                    Some(_) => {
                        // The state stays as it is while the prerequisite is looked for.
                        search.scopes.push(Scope {
                            first_effect_var: state.next_effect_var(),
                            found: FxHashMap::default(),
                        });
                        let found = self.find_provider(
                            search,
                            &mut state,
                            &prerequisites[index],
                            span,
                            depth,
                            protected,
                            &mut attempt_rests_on,
                        );
                        search.scopes.pop();
                        found?
                    }
                    None => Tried::Blocked,
                };
                drop(state);
                rests_on.extend(attempt_rests_on);
                tried.push((
                    index,
                    Attempt {
                        reads,
                        tried: found,
                    },
                ));
            }
            if tried.is_empty() {
                settled = true;
                break;
            }
            for (index, attempt) in tried {
                attempts[index] = Some(attempt);
            }
        }
        let attempts = attempts
            .into_iter()
            .map(|attempt| attempt.expect("every prerequisite is tried in the first turn"))
            .collect();
        Ok((attempts, settled))
    }

    /// Build, in the trial `ty_inf`, the proofs that the last attempts of the prerequisites
    /// that `which` accepts found, in their order: what they give is what the trial knows
    /// from then on.
    #[allow(clippy::too_many_arguments)]
    fn build_providers<'a>(
        &self,
        contract: &[PubTypeConstraint],
        ty_inf: &mut UnifiedTypeInference,
        prerequisites: &[PubTypeConstraint],
        attempts: impl Iterator<Item = Option<&'a Attempt>>,
        which: impl Fn(usize) -> bool,
        protected: &[Type],
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        let mut building = Building::new(contract, true);
        for (index, attempt) in attempts.enumerate() {
            let Some(Attempt {
                tried: Tried::Provided(provider),
                ..
            }) = attempt
            else {
                continue;
            };
            if !which(index) {
                continue;
            }
            let built =
                self.build_provider(ty_inf, &mut building, &prerequisites[index], provider, span);
            if InternalCompilationError::attempt(built)?.is_none() {
                return Ok(false);
            }
        }
        ty_inf.roots_still_distinct_variables(protected)
    }

    /// The inputs of `prerequisite` as it reads them in the trial `ty_inf`: its types as they
    /// are given, and the effects that they hold at their least solution, which they keep in
    /// that trial: what the prerequisite gives them there is checked against it, as for an
    /// effect generic. `None` if an inclusion that is still a disjunction could give them
    /// more.
    fn read_inputs(
        ty_inf: &mut UnifiedTypeInference,
        prerequisite: &PubTypeConstraint,
    ) -> Result<Option<Vec<Type>>, InternalCompilationError> {
        let PubTypeConstraint::HaveTrait { input_tys, .. } = prerequisite else {
            return Ok(Some(Vec::new()));
        };
        let effects = ty_inf.unread_effect_classes(input_tys, &[])?;
        if !effects.is_empty() {
            let Some(upstream) = ty_inf.effects_upstream_if_settled(&effects) else {
                return Ok(None);
            };
            ty_inf.read_effects_at_least_solution(&upstream);
        }
        Ok(Some(ty_inf.normalize_types(input_tys)?))
    }

    /// For each of `prerequisites`, its open inputs: the variables of its input types but those
    /// of `protected`, which the application leaves open. They are variables of the candidate
    /// that a prerequisite is still to give.
    fn open_inputs(
        ty_inf: &mut UnifiedTypeInference,
        prerequisites: &[PubTypeConstraint],
        protected: &[Type],
    ) -> Result<Vec<Vec<Type>>, InternalCompilationError> {
        let left_open = ty_inf
            .substitute_in_types(protected)?
            .into_iter()
            .collect::<FxHashSet<_>>();
        prerequisites
            .iter()
            .map(|prerequisite| {
                let PubTypeConstraint::HaveTrait { input_tys, .. } = prerequisite else {
                    return Ok(Vec::new());
                };
                Ok(ty_inf
                    .substitute_in_types(input_tys)?
                    .iter()
                    .flat_map(|ty| ty.inner_ty_vars())
                    .map(Type::variable)
                    .filter(|var| !left_open.contains(var))
                    .unique()
                    .collect())
            })
            .collect()
    }

    /// What provides a prerequisite of an implementation being applied, for every
    /// instantiation of the application and of the variables that its inputs still are, in a
    /// trial that has read them: it is `Value`, or the contract states it, or an
    /// implementation applies to it. Its outputs are not looked at: building what provides it
    /// relates them. Adds what the answer rests on to `rests_on`.
    #[allow(clippy::too_many_arguments)]
    fn find_provider(
        &mut self,
        search: &mut ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        constraint: &PubTypeConstraint,
        span: Location,
        depth: usize,
        protected: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<Tried, InternalCompilationError> {
        let constraint = ty_inf.substitute_in_constraint(constraint)?;
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            ..
        } = constraint
        else {
            // What a payload's layout or storage takes holds for any type.
            return Ok(match constraint {
                PubTypeConstraint::VariantPayloadLayout { .. }
                | PubTypeConstraint::VariantPayloadStorage { .. } => {
                    Tried::Provided(Provider::Holding)
                }
                _ => Tried::NoProvider,
            });
        };
        // `Value` holds for every type: the compiler provides it, and the callers do for a
        // type variable.
        if trait_id == self.std_trait_id(VALUE_TRAIT_NAME) {
            return Ok(Tried::Provided(Provider::Holding));
        }
        if let Ok(Some(_)) = self.repr_of_head_for(trait_id, &input_tys, span) {
            return Ok(Tried::Provided(Provider::Representation));
        }
        if let Some(given) = Self::contract_provider(search, ty_inf, trait_id, &input_tys)? {
            return Ok(if search.unsettled[given] {
                Tried::Blocked
            } else {
                Tried::Provided(Provider::Contract(given))
            });
        }
        self.applying_impl_outputs_at(
            search,
            ty_inf,
            trait_id,
            &input_tys,
            span,
            depth + 1,
            protected,
            rests_on,
        )
    }

    /// The requirement of the contract that provides the application of `trait_id` to
    /// `input_tys` in a trial, by its index, as evidence is taken from the contract: the one
    /// with the same inputs, effects included.
    fn contract_provider(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
    ) -> Result<Option<usize>, InternalCompilationError> {
        for (index, constraint) in search.contract.iter().enumerate() {
            let PubTypeConstraint::HaveTrait {
                trait_id: given_trait,
                input_tys: given_inputs,
                ..
            } = constraint
            else {
                continue;
            };
            if *given_trait == trait_id && ty_inf.knows_same_types(given_inputs, input_tys)? {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    /// Make `current` and `expected` the same type, effects included, for an implementation
    /// that the types of an application of first input `input_ty` selected: types that differ
    /// only in effects are not a reason to look for another one.
    fn unify_selected_by_types(
        ty_inf: &mut UnifiedTypeInference,
        current: Type,
        expected: Type,
        input_ty: Type,
        span: Location,
    ) -> Result<(), InternalCompilationError> {
        let mut speculation = ty_inf.speculate();
        let unified = speculation.unify_same_type(current, span, expected, span);
        if InternalCompilationError::attempt(unified)?.is_some() {
            speculation.keep();
            return Ok(());
        }
        drop(speculation);
        let erased = instantiate_types(
            &ty_inf.substitute_in_types(&[current, expected])?,
            &mut EffectErasingMapper,
        );
        let mut speculation = ty_inf.speculate();
        let unified = speculation.unify_same_type(erased[0], span, erased[1], span);
        if InternalCompilationError::attempt(unified)?.is_some() {
            return Err(internal_compilation_error!(TraitImplEffectsMismatch {
                input_ty,
                fn_span: span,
            }));
        }
        drop(speculation);
        ty_inf.unify_same_type(current, span, expected, span)
    }

    /// Relate the outputs of an application of `trait_id` that an implementation or the
    /// contract provides to the requested ones, as resolving an application does: the output
    /// types are equal, effects included, and the output effects relate by their polarity.
    /// Output effects are bounds: one that a written effect generic takes part in may hold for
    /// some choices of the callers only, so if it does not hold for all, it is their condition,
    /// checked where they choose.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn relate_applied_outputs(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        provided: &AppliedOutputs,
        output_tys: &[Type],
        output_effs: &[EffType],
        span: Location,
    ) -> Result<(), InternalCompilationError> {
        for (provided, requested) in provided.output_tys.iter().zip(output_tys) {
            Self::unify_selected_by_types(ty_inf, *requested, *provided, input_tys[0], span)?;
        }
        let polarities = self.output_effect_polarities(trait_id);
        for (index, (provided, requested)) in
            provided.output_effs.iter().zip(output_effs).enumerate()
        {
            let polarity = polarities
                .get(index)
                .copied()
                .unwrap_or(EffectPolarity::Invariant);
            let origin = self.output_effect_origin(trait_id, index, span);
            let mut speculation = ty_inf.speculate();
            let related = speculation.relate_trait_output_effect(
                provided,
                requested,
                polarity,
                span,
                origin.clone(),
            );
            if InternalCompilationError::attempt(related)?.is_some() {
                speculation.keep();
                continue;
            }
            drop(speculation);
            if !ty_inf.effects_mention_written_generics(&[provided, requested]) {
                ty_inf.relate_trait_output_effect(provided, requested, polarity, span, origin)?;
            }
        }
        Ok(())
    }
}
