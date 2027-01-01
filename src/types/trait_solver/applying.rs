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

use std::{collections::BTreeSet, iter, mem, rc::Rc};

use crate::{
    FxHashMap, FxHashSet, Location,
    ast::ImplAstIndex,
    compiler::error::InternalCompilationError,
    define_id_type, internal_compilation_error,
    module::{
        LocalFunctionId, TraitId,
        id::{Id, IdVec},
    },
    std::core_traits_names::VALUE_TRAIT_NAME,
    types::{
        effect_polarity::EffectPolarity,
        effects::{EffType, EffectVar},
        mutability::MutType,
        r#type::{Type, TypeKind, TypeVar},
        type_inference::{
            effect_solver::EffectRelating, effect_trials::TrialInclusion,
            unify::UnifiedTypeInference,
        },
        type_like::{TypeLike, instantiate_types},
        type_mapper::{BitmapInstantiationMapper, EffectErasingMapper, TypeMapper},
        type_scheme::PubTypeConstraint,
        type_visitor::have_effect_places,
    },
};

use itertools::Itertools;

use super::{
    ImplConstraintId, TRAIT_SOLVER_RECURSION_LIMIT, TraitSolver,
    improvement::TraitImprovementCandidate, matching::input_head_may_match,
};

define_id_type!(
    /// The index of a [`Requirement`] in a [`Contract`].
    RequirementId
);

/// A requirement of a contract, as a search takes it, see [`TraitSolver::contract_of`].
struct Requirement {
    stated: PubTypeConstraint,
    /// Whether another one states the output effects of its application differently: no
    /// prerequisite reads it yet.
    is_unsettled: bool,
}

/// The requirements that a search reads, in the order that proofs name them by.
type Contract = IdVec<RequirementId, Requirement>;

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
    /// Only this requirement of the contract could, or others that differ from it by effects only.
    Contract(RequirementId),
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
    under: Vec<Supposing>,
    /// Whether the one thing that could provide it was found, and followed.
    followed: bool,
}

/// `tys` without their effects: what selects an implementation.
fn structures(tys: &[Type]) -> Vec<Type> {
    instantiate_types(tys, &mut EffectErasingMapper)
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
    /// prerequisites gave, effects included, and, if one of these effects was not known, what the
    /// trial stated of effects.
    reads: (Vec<Type>, Option<Vec<TrialInclusion>>),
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

/// How many times one search may ask what could provide an application, also where it kept the
/// answer: more than [`APPLYING_SEARCH_WORK_LIMIT`], as that is quicker than looking into one.
const APPLYING_SEARCH_ASKED_LIMIT: usize = 100_000;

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
#[derive(Clone)]
struct NamingByPlace {
    first: TypeVar,
    shown: Vec<TypeVar>,
}

impl NamingByPlace {
    /// The structures of `tys`, without their effects.
    fn structures(&mut self, tys: &[Type]) -> Vec<Type> {
        structures(&tys.iter().map(|ty| ty.map(self)).collect::<Vec<_>>())
    }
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

define_id_type!(
    /// An application being proven, by its place in [`ApplyingSearch::proving`].
    ProvingFrameId
);

/// An application being proven.
struct ProvingFrame {
    application: Application,
    /// Whether its trait allows impls to require one another in a circle, which then holds.
    may_close_circle: bool,
    /// The applications still being proven that its answer asked for, or that what it asked for
    /// rests on.
    heads: Vec<ProvingFrameId>,
    /// The applications that its answer met, below it.
    visited: FxHashSet<Application>,
}

/// Where an answer is kept: its application and its nesting depth.
type KeptAt = (Application, usize);

/// An application that the search is telling whether something could provide, as the trial had it
/// when it started to.
#[derive(Clone)]
struct Supposing {
    trait_id: TraitId,
    input_tys: Vec<Type>,
    /// The outputs asked of it.
    output_tys: Vec<Type>,
}

/// Where what could provide an application is kept, by the structures of its types. Variables of the
/// trial are named by their place in all of these together.
#[derive(PartialEq, Eq, Hash)]
struct OptionsAt {
    trait_id: TraitId,
    inputs: Vec<Type>,
    /// The outputs asked of it.
    outputs: Vec<Type>,
    /// What the variables that the search met first are in the trial, as the contract then states
    /// other applications.
    met: Vec<Type>,
    /// Its nesting depth, as the search stops at a limit.
    depth: usize,
}

/// What could provide an application, as searches found it on different paths to it, see
/// [`ApplyingSearch::supposing`]. A path matters only where the search met it again. So an answer
/// holds on any path of which the search could have met the same.
#[derive(Default)]
struct KeptOptions {
    /// The applications that the searches looked for, by their shapes, see [`ShapeMapper`]. Taking
    /// those of all searches only tells more paths apart.
    looked_for: FxHashSet<Application>,
    /// The answers, by what looking for these could meet again of the path.
    by_path: FxHashMap<Vec<OnPath>, KeptAnswer>,
}

struct KeptAnswer {
    options: Options,
    /// The pending implementations that it rests on.
    rests_on: RestsOn,
    path: Vec<OnPath>,
}

impl KeptOptions {
    fn get(&self, path: &[OnPath], open: Type) -> Option<&KeptAnswer> {
        self.by_path.get(&could_meet(path, &self.looked_for, open))
    }

    /// Keep `answer`, for which the search looked for `looked_for`.
    fn insert(&mut self, answer: KeptAnswer, looked_for: FxHashSet<Application>, open: Type) {
        if !looked_for.is_subset(&self.looked_for) {
            self.looked_for.extend(looked_for);
            let answers = mem::take(&mut self.by_path).into_values();
            let by_path = answers.map(|answer| {
                let could_meet = could_meet(&answer.path, &self.looked_for, open);
                (could_meet, answer)
            });
            self.by_path = by_path.collect();
        }
        let could_meet = could_meet(&answer.path, &self.looked_for, open);
        self.by_path.insert(could_meet, answer);
    }
}

/// An application on the path to another one that is looked for, as far as looking for the latter
/// can tell.
#[derive(Clone, PartialEq, Eq, Hash)]
struct OnPath {
    trait_id: TraitId,
    /// Its structures, with the variables of the trial named after those of the [`OptionsAt`] of the
    /// other one. Those that the latter does not have cannot show in what it looks for, so
    /// it does not matter which of them the applications on the path share.
    inputs: Vec<Type>,
    outputs: Vec<Type>,
    /// The shapes of its inputs.
    shapes: Vec<Type>,
    /// Whether all applications from it on may be on a circle.
    may_close: bool,
}

/// Maps types to their shapes: what is known of them for good, in every state of a search. That is
/// their structure, with the same variable wherever one may still be given.
struct ShapeMapper<'a> {
    /// The variables that the callers choose, and what each is in the trial.
    chosen: &'a [Type],
    roots: Vec<Type>,
    open: Type,
}

impl TypeMapper for ShapeMapper<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        if !ty.data().is_variable() {
            return ty;
        }
        let chosen = self.roots.iter().position(|root| *root == ty);
        chosen.map_or(self.open, |index| self.chosen[index])
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, _eff_ty: &EffType) -> EffType {
        EffType::empty()
    }
}

/// Those of `path` that looking for `looked_for` could meet again, in any state that the trial can
/// come to from now on, see [`could_shapes_meet`] for `open`.
fn could_meet(path: &[OnPath], looked_for: &FxHashSet<Application>, open: Type) -> Vec<OnPath> {
    let could_meet = |on: &&OnPath| {
        looked_for.iter().any(|(trait_id, shapes)| {
            let mut pairs = shapes.iter().zip(&on.shapes);
            *trait_id == on.trait_id && pairs.all(|(a, b)| could_shapes_meet(*a, *b, open))
        })
    };
    path.iter().filter(could_meet).cloned().collect()
}

/// Whether types of the shapes `a` and `b` could become the same, where `open` stands for any type.
/// Errs on the side of yes.
fn could_shapes_meet(a: Type, b: Type, open: Type) -> bool {
    if a == b || a == open || b == open || a.is_global_recursive() || b.is_global_recursive() {
        return true;
    }
    if a.data().is_variable() || b.data().is_variable() || !input_head_may_match(a, b) {
        return false;
    }
    let inner = |ty: Type| {
        let mut inner = Vec::new();
        ty.data().for_each_inner_type(|ty| inner.push(ty));
        inner
    };
    let mut pairs = inner(a).into_iter().zip(inner(b));
    pairs.all(|(a, b)| could_shapes_meet(a, b, open))
}

define_id_type!(
    /// A state of the trial, see [`ApplyingSearch::scopes`].
    ScopeId
);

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
    contract: Contract,
}

/// Why an implementation applies to an application: what provides each of its prerequisites.
/// It names no variable, so it can be built in any state.
struct Proof {
    candidate: TraitImprovementCandidate,
    /// What provides each prerequisite of the candidate.
    prerequisites: Vec<(ImplConstraintId, Provider)>,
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
    Contract(RequirementId),
    /// An implementation that applies to it.
    Implementation(Rc<Proof>),
}

/// The building of proofs in one state of an inference.
struct Building<'a> {
    /// The requirements of the contract, see [`ApplyingSearch::contract`].
    contract: &'a Contract,
    /// Whether a search builds them, see [`TraitSolver::build_provider`].
    in_trial: bool,
    /// The outputs of the proofs built so far, by their inputs: a proof that several rest on
    /// is built once.
    built: FxHashMap<(*const Proof, Vec<Type>), AppliedOutputs>,
}

impl<'a> Building<'a> {
    fn new(contract: &'a Contract, in_trial: bool) -> Self {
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
    scopes: IdVec<ScopeId, Scope>,
    contract: Contract,
    /// The type variables that existed before the search and that it could meet: those of the
    /// application and of the contract. An implementation applies for every instantiation of
    /// them, so the search never narrows them to tell that one does.
    met: Vec<Type>,
    /// Those of them that the callers choose, the written generics that nothing determines:
    /// nothing gives them anything more. Any other variable may still be given: one that
    /// inference is yet to solve, or one of an implementation being applied.
    chosen: Vec<Type>,
    /// The applications being proven, outermost first.
    proving: IdVec<ProvingFrameId, ProvingFrame>,
    /// What the search found that could provide an application.
    options: FxHashMap<OptionsAt, KeptOptions>,
    /// The applications that the search is telling whether something could provide,
    /// outermost first.
    supposing: Vec<Supposing>,
    /// The applications that the answer under way looked for, see [`KeptOptions`].
    looked_for: FxHashSet<Application>,
    /// How many applications the search looked into, each time it did: a search that looks
    /// into more than [`APPLYING_SEARCH_WORK_LIMIT`] does not tell.
    work: usize,
    /// How many times it asked what could provide one, see [`APPLYING_SEARCH_ASKED_LIMIT`].
    asked: usize,
}

impl ApplyingSearch {
    /// The scope that keeps what is found for an application of inputs `input_tys`: the
    /// outermost whose state holds all their effect variables, if any does. Their type
    /// variables are those that existed before the search, which every state holds as they
    /// were, or are still to be given, which no state knows anything of.
    fn scope_of(&self, input_tys: &[Type]) -> Option<ScopeId> {
        let mut effect_vars = FxHashSet::default();
        for ty in input_tys {
            ty.fill_with_inner_effect_vars(&mut effect_vars);
        }
        self.scopes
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
        let mut naming = self.naming_by_place();
        let input_tys = input_tys.iter().map(|ty| ty.map(&mut naming)).collect();
        let output_tys = output_tys.iter().map(|ty| ty.map(&mut naming)).collect();
        ((trait_id, input_tys), output_tys)
    }

    /// What stands for any type in shapes, see [`ShapeMapper`]: no variable that the callers choose.
    fn open(&self) -> Type {
        Type::variable(self.first_ty_var)
    }

    /// The shapes of `tys` as the trial `ty_inf` has them, see [`ShapeMapper`].
    fn shapes(
        &self,
        ty_inf: &mut UnifiedTypeInference,
        tys: &[Type],
    ) -> Result<Vec<Type>, InternalCompilationError> {
        let mut mapper = ShapeMapper {
            chosen: &self.chosen,
            roots: ty_inf.substitute_in_types(&self.chosen)?,
            open: self.open(),
        };
        Ok(tys.iter().map(|ty| ty.map(&mut mapper)).collect())
    }

    fn naming_by_place(&self) -> NamingByPlace {
        NamingByPlace {
            first: self.first_ty_var,
            shown: Vec::new(),
        }
    }

    /// Record that the answer under way asked for the application proven at `start` of the
    /// stack, or for what rests on it.
    fn rest_on(&mut self, start: ProvingFrameId) {
        let heads = &mut self.frame_mut().heads;
        if !heads.contains(&start) {
            heads.push(start);
        }
    }

    /// Whether each application from the one proven at `start` of the stack to the top may be
    /// on a circle, so that asking for that application from here closes one that holds.
    fn path_may_close_circle(&self, start: ProvingFrameId) -> bool {
        self.proving
            .starting_at(start)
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
    prerequisites: Prerequisites,
}

/// The constraints of a candidate, in its fresh variables.
type Prerequisites = IdVec<ImplConstraintId, PubTypeConstraint>;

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
                prerequisites: IdVec::new(),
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
                    prerequisites: instantiate_types(constraints, &mut mapper).into(),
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
        let contract = self.contract_of(ty_inf, reader, span)?;
        let mut search = ApplyingSearch {
            first_ty_var: ty_inf.next_type_var(),
            scopes: IdVec::from([Scope {
                first_effect_var,
                found: FxHashMap::default(),
            }]),
            contract,
            met: ty_inf.applying_protected_roots(input_tys)?,
            chosen: ty_inf.rigid_declared_roots()?,
            proving: IdVec::new(),
            options: FxHashMap::default(),
            supposing: Vec::new(),
            looked_for: FxHashSet::default(),
            work: 0,
            asked: 0,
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

    /// The requirements of the contract of `reader` as a search takes them. Those of one trait
    /// with the same inputs are one, see [`UnifiedTypeInference::identify_types`], with their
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
    ) -> Result<Contract, InternalCompilationError> {
        let requirements = ty_inf.contract_requirements_of(reader);
        let mut contract = Contract::new();
        let settled = |stated| Requirement {
            stated,
            is_unsettled: false,
        };
        for requirement in ty_inf.substitute_in_constraints(&requirements)? {
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_effs,
                ..
            } = &requirement
            else {
                contract.push(settled(requirement));
                continue;
            };
            let identity = ty_inf.identify_types(input_tys)?;
            let mut same = None;
            for (id, Requirement { stated, .. }) in contract.iter_enumerated() {
                if let PubTypeConstraint::HaveTrait {
                    trait_id: stated_trait,
                    input_tys: stated_inputs,
                    ..
                } = stated
                    && stated_trait == trait_id
                    && ty_inf.identify_types(stated_inputs)? == identity
                {
                    same = Some(id);
                    break;
                }
            }
            let Some(same) = same else {
                contract.push(settled(requirement));
                continue;
            };
            let Requirement {
                stated:
                    PubTypeConstraint::HaveTrait {
                        output_effs: stated_effs,
                        ..
                    },
                is_unsettled,
            } = &mut contract[same]
            else {
                unreachable!("the same application is a trait application")
            };
            let polarities = self.output_effect_polarities(*trait_id);
            for (index, (stated, effect)) in stated_effs.iter_mut().zip(output_effs).enumerate() {
                if stated.has_variables() || effect.has_variables() {
                    *is_unsettled |=
                        ty_inf.identify_effect(stated) != ty_inf.identify_effect(effect);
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
        if ty_inf.waits_ended() {
            return Ok(contract);
        }
        let chosen = ty_inf.rigid_declared_roots()?;
        for first in contract.ids() {
            for second in contract.ids().skip(first.as_index() + 1) {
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
                ) = (&contract[first].stated, &contract[second].stated)
                else {
                    continue;
                };
                let other_bounds = first_effs.iter().zip(second_effs).any(|(first, second)| {
                    first != second && !first.has_variables() && !second.has_variables()
                });
                if first_trait != second_trait || !other_bounds {
                    continue;
                }
                if ty_inf.could_become_same_inputs(first_inputs, second_inputs, &chosen, span)? {
                    contract[first].is_unsettled = true;
                    contract[second].is_unsettled = true;
                }
            }
        }
        Ok(contract)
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
        for (id, provider) in &proof.prerequisites {
            let prerequisite = &instance.prerequisites[*id];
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
                } = &building.contract[*given].stated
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
        let proven = search.proving.push(ProvingFrame {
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
        for start in frame.heads {
            if start.as_index() < proven.as_index() {
                search.rest_on(start);
            }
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
            // Effects do not select an implementation, so this search does not relate them.
            let mut trial = ty_inf.speculate();
            let relating = trial.set_effect_relating(EffectRelating::Nothing);
            let could_apply = self.could_apply(
                search,
                &mut trial,
                &candidates[index],
                input_tys,
                &[],
                span,
                depth,
                &mut could_rest_on,
            );
            trial.set_effect_relating(relating);
            drop(trial);
            match could_apply? {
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
        let top = search.proving.len() - 1;
        let provisional = frame.heads.iter().any(|start| start.as_index() < top);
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
        let head_effects = ty_inf.open_effect_vars_in_trial(&head_inputs)?;
        ty_inf.fix_effects_in_trial(head_effects);

        // The prerequisites that read what the head alone gives: no other changes that, so
        // they are tried once.
        let mut by_head = IdVec::with_capacity(prerequisites.len());
        for (prerequisite, open) in
            prerequisites
                .iter()
                .zip(Self::open_inputs(ty_inf, &prerequisites, protected)?)
        {
            let reads_effects = match prerequisite {
                PubTypeConstraint::HaveTrait { input_tys, .. } => {
                    !ty_inf.open_effect_vars_in_trial(input_tys)?.is_empty()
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
        for (id, attempt) in attempts.iter_enumerated() {
            match attempt.tried {
                Tried::Provided(_) => {}
                // What it read no longer changes: nothing provides it.
                Tried::NoProvider if settled || by_head[id] => return Ok(Applies::No),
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
            attempts.iter_enumerated(),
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
            .into_iter_enumerated()
            .filter_map(|(id, attempt)| match attempt.tried {
                Tried::Provided(provider) => Some((id, provider)),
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
            let stated = supposed.iter().map(|supposed| &supposed.prerequisite);
            if !Self::could_hold_together(search, ty_inf, stated)? {
                return Ok(Could::No);
            }
            // All are looked at in one state before any is followed, so their order does not matter.
            let mut undecided = false;
            let mut follows = Vec::new();
            for (index, prerequisite) in supposed.iter_mut().enumerate() {
                let Supposed {
                    prerequisite,
                    depth,
                    under,
                    followed,
                } = prerequisite;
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
                    Options::Undecided => undecided = true,
                    only @ (Options::Contract(_) | Options::Candidate(_)) => {
                        follows.push((index, only));
                    }
                    Options::Many => {}
                }
            }
            if follows.is_empty() {
                rests_on.extend(through);
                return Ok(if undecided {
                    Could::Undecided
                } else {
                    Could::Yes
                });
            }
            for (index, only) in follows {
                supposed[index].followed = true;
                if !Self::follow(search, ty_inf, index, only, span, &mut supposed)? {
                    return Ok(Could::No);
                }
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
        under: &[Supposing],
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
            && Self::could_hold_together(search, ty_inf, iter::empty())?)
    }

    /// Whether the requirements of the contract and `supposed` could hold together as the trial
    /// `ty_inf` has them: relates their outputs in the trial, see
    /// [`UnifiedTypeInference::try_relate_output_structures`]. So which of them is written first
    /// does not matter to what the trial takes from them.
    fn could_hold_together<'a>(
        search: &'a ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        supposed: impl Iterator<Item = &'a PubTypeConstraint>,
    ) -> Result<bool, InternalCompilationError> {
        let mut supposed = supposed.peekable();
        // The requirements alone were related before the search, as they are stated.
        if supposed.peek().is_some() || ty_inf.substitute_in_types(&search.met)? != search.met {
            let stated = search.contract.iter().map(|given| &given.stated);
            if !ty_inf.try_relate_output_structures(stated.chain(supposed))? {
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
                } = &search.contract[given].stated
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
                let mut under = under.clone();
                under.push(Supposing {
                    trait_id,
                    input_tys: input_tys.clone(),
                    output_tys: output_tys.clone(),
                });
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
        // A requirement of the contract provides it, whatever else could. Nothing more follows from
        // that: their outputs are related already, see [`Self::could_hold_together`].
        if Self::is_given(search, ty_inf, trait_id, &input_tys)? {
            return Ok(Options::Many);
        }
        search.asked += 1;
        if search.asked > APPLYING_SEARCH_ASKED_LIMIT {
            return Ok(Options::Undecided);
        }
        let shapes = search.shapes(ty_inf, &input_tys)?;
        search.looked_for.insert((trait_id, shapes));
        if let Some(options) = self.met_again(search, ty_inf, trait_id, &input_tys, &output_tys)? {
            return Ok(options);
        }
        let met = ty_inf.substitute_in_types(&search.met)?;
        let mut naming = search.naming_by_place();
        let key = OptionsAt {
            trait_id,
            met: naming.structures(&met),
            inputs: naming.structures(&input_tys),
            outputs: naming.structures(&output_tys),
            depth,
        };
        let path = self.path(search, ty_inf, &naming)?;
        let open = search.open();
        if let Some(kept) = search.options.get(&key)
            && let Some(answer) = kept.get(&path, open)
        {
            rests_on.extend(answer.rests_on.iter().copied());
            search.looked_for.extend(kept.looked_for.iter().cloned());
            return Ok(answer.options.clone());
        }
        search.work += 1;
        if search.work > APPLYING_SEARCH_WORK_LIMIT {
            return Ok(Options::Undecided);
        }
        search.supposing.push(Supposing {
            trait_id,
            input_tys: input_tys.clone(),
            output_tys: output_tys.clone(),
        });
        let looked_for_before = mem::take(&mut search.looked_for);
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
        let looked_for = mem::replace(&mut search.looked_for, looked_for_before);
        search.looked_for.extend(looked_for.iter().cloned());
        let options = options?;
        let answer = KeptAnswer {
            options: options.clone(),
            rests_on: through.clone(),
            path,
        };
        let kept = search.options.entry(key).or_default();
        kept.insert(answer, looked_for, open);
        rests_on.extend(through);
        Ok(options)
    }

    /// The applications that the search is telling whether something could provide, as the path to
    /// one whose variables `naming` names. Sorted, as nothing else of their order matters.
    fn path(
        &self,
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        naming: &NamingByPlace,
    ) -> Result<Vec<OnPath>, InternalCompilationError> {
        let mut path = Vec::new();
        // Innermost first, as a circle has all from where it starts.
        let mut may_close = true;
        for supposing in search.supposing.iter().rev() {
            may_close &= self.trait_def(supposing.trait_id).allows_recursive_impls();
            let input_tys = ty_inf.substitute_in_types(&supposing.input_tys)?;
            let output_tys = ty_inf.substitute_in_types(&supposing.output_tys)?;
            let mut naming = naming.clone();
            path.push(OnPath {
                trait_id: supposing.trait_id,
                inputs: naming.structures(&input_tys),
                outputs: naming.structures(&output_tys),
                shapes: search.shapes(ty_inf, &input_tys)?,
                may_close,
            });
        }
        path.sort_by(|a, b| {
            let index = |on: &OnPath| (on.trait_id.module.as_index(), on.trait_id.index.as_index());
            (index(a), &a.inputs, &a.outputs).cmp(&(index(b), &b.inputs, &b.outputs))
        });
        Ok(path)
    }

    /// What could provide the application of `trait_id` to `input_tys`, with the outputs `output_tys`
    /// asked of it, if the search is already telling that of it, see
    /// [`ApplyingSearch::supposing`].
    ///
    /// Where it is the same application, that is a circle of prerequisites, which holds as
    /// selecting implementations has it: if each application on it may be on one, something
    /// could provide it. Otherwise nothing does on this path, and refusing it loses nothing: what
    /// proves the application within its own proof proves it without the circle too. Inputs
    /// with a place for an effect can be those of another application, though, which shows in
    /// its outputs: so it is the same one only if they are the same too.
    ///
    /// Where it is another instance of it, by the variables still to be given, something could,
    /// as far as that goes.
    ///
    /// All are compared as the trial has them now, without their effects: as these do not select
    /// an implementation, the same ones would be looked at again, whatever the effects are.
    fn met_again(
        &self,
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
    ) -> Result<Option<Options>, InternalCompilationError> {
        // Variables of the trial that the contract has are the same for both.
        let met = ty_inf.substitute_in_types(&search.met)?;
        let by_place = |tys: &[Type]| {
            let mut naming = search.naming_by_place();
            naming.structures(&met);
            naming.structures(tys)
        };
        let asked = by_place(input_tys);
        let mut met_again = false;
        for (start, supposing) in search.supposing.iter().enumerate() {
            if supposing.trait_id != trait_id {
                continue;
            }
            let inputs = ty_inf.substitute_in_types(&supposing.input_tys)?;
            if by_place(&inputs) != asked {
                continue;
            }
            met_again = true;
            if structures(&inputs) != structures(input_tys) {
                continue;
            }
            // Without one, equal inputs have equal outputs wherever all applications hold together.
            if have_effect_places(input_tys) {
                let outputs = ty_inf.substitute_in_types(&supposing.output_tys)?;
                if structures(&outputs) != structures(output_tys) {
                    continue;
                }
            }
            let may_close = search.supposing[start..]
                .iter()
                .all(|on| self.trait_def(on.trait_id).allows_recursive_impls());
            if !may_close {
                return Ok(Some(Options::None));
            }
        }
        Ok(met_again.then_some(Options::Many))
    }

    /// Whether a requirement of the contract is the application of `trait_id` to `input_tys`, as far
    /// as structures tell: if they have a place for an effect, it can be another one.
    fn is_given(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
    ) -> Result<bool, InternalCompilationError> {
        if have_effect_places(input_tys) {
            return Ok(false);
        }
        for Requirement { stated, .. } in &search.contract {
            if let PubTypeConstraint::HaveTrait {
                trait_id: given_trait,
                input_tys: given_inputs,
                ..
            } = stated
                && *given_trait == trait_id
                && ty_inf.substitute_in_types(given_inputs)? == input_tys
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The requirements of the contract that could be the application of `trait_id` to
    /// `input_tys` with outputs `output_tys`, one of each structure.
    fn requirements_for(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        span: Location,
    ) -> Result<Vec<RequirementId>, InternalCompilationError> {
        let mut of_trait = Vec::new();
        for (id, Requirement { stated, .. }) in search.contract.iter_enumerated() {
            let PubTypeConstraint::HaveTrait {
                trait_id: given_trait,
                input_tys: given_inputs,
                output_tys: given_outputs,
                ..
            } = stated
            else {
                continue;
            };
            if *given_trait == trait_id {
                let inputs = structures(&ty_inf.substitute_in_types(given_inputs)?);
                let outputs = structures(&ty_inf.substitute_in_types(given_outputs)?);
                let stated = (inputs, outputs);
                if of_trait.iter().all(|(_, other)| *other != stated) {
                    of_trait.push((id, stated));
                }
            }
        }
        let mut found = Vec::new();
        for (id, (inputs, outputs)) in of_trait {
            let same = inputs
                .iter()
                .zip(input_tys)
                .chain(outputs.iter().zip(output_tys));
            if Self::could_be_same(search, &mut ty_inf.speculate(), same, span)? {
                found.push(id);
            }
        }
        Ok(found)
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
        let given = Self::requirements_for(search, ty_inf, trait_id, input_tys, output_tys, span)?;
        let mut found = given.into_iter().map(Options::Contract).collect::<Vec<_>>();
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
        prerequisites: &Prerequisites,
        by_head: &IdVec<ImplConstraintId, bool>,
        span: Location,
        depth: usize,
        protected: &[Type],
        rests_on: &mut RestsOn,
    ) -> Result<(IdVec<ImplConstraintId, Attempt>, bool), InternalCompilationError> {
        // In the first turn, nothing is built, and each is tried with what the head gives.
        let mut attempts: IdVec<ImplConstraintId, Option<Attempt>> =
            prerequisites.iter().map(|_| None).collect();
        let mut settled = false;
        for _ in 0..turns(prerequisites.len()) {
            let mut tried = Vec::new();
            for id in prerequisites.ids() {
                if by_head[id] && attempts[id].is_some() {
                    continue;
                }
                let mut state = ty_inf.speculate();
                let others = attempts
                    .iter_enumerated()
                    .filter(|(other, _)| *other != id)
                    .filter_map(|(other, attempt)| Some((other, attempt.as_ref()?)));
                let holds = self.build_providers(
                    &search.contract,
                    &mut state,
                    prerequisites,
                    others,
                    protected,
                    span,
                )?;
                // The others do not hold together as they are: they are yet to change, or the
                // candidate does not apply.
                if !holds {
                    continue;
                }
                let reads = Self::read_inputs(&mut state, &prerequisites[id])?;
                if attempts[id]
                    .as_ref()
                    .is_some_and(|attempt| attempt.reads == reads)
                {
                    continue;
                }
                let mut attempt_rests_on = RestsOn::new();
                let (inputs, _) = &reads;
                let mut prerequisite = prerequisites[id].clone();
                if let PubTypeConstraint::HaveTrait { input_tys, .. } = &mut prerequisite {
                    input_tys.clone_from(inputs);
                }
                // The state stays as it is while the prerequisite is looked for: all its variables
                // are given there. So what is found holds whatever an effect that is not known is.
                let first = state.next_effect_var();
                search.scopes.push(Scope {
                    first_effect_var: first,
                    found: FxHashMap::default(),
                });
                let relating = state.set_effect_relating(EffectRelating::Trial { first });
                let found = self.find_provider(
                    search,
                    &mut state,
                    &prerequisite,
                    span,
                    depth,
                    protected,
                    &mut attempt_rests_on,
                );
                state.set_effect_relating(relating);
                search.scopes.pop();
                let found = found?;
                drop(state);
                rests_on.extend(attempt_rests_on);
                tried.push((
                    id,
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
            for (id, attempt) in tried {
                attempts[id] = Some(attempt);
            }
        }
        let attempts = attempts
            .into_iter()
            .map(|attempt| attempt.expect("every prerequisite is tried in the first turn"))
            .collect();
        Ok((attempts, settled))
    }

    /// Build, in the trial `ty_inf`, the proofs that `attempts`, the last ones of some of the
    /// prerequisites, found, in their order: what they give is what the trial knows from then on.
    #[allow(clippy::too_many_arguments)]
    fn build_providers<'a>(
        &self,
        contract: &Contract,
        ty_inf: &mut UnifiedTypeInference,
        prerequisites: &Prerequisites,
        attempts: impl Iterator<Item = (ImplConstraintId, &'a Attempt)>,
        protected: &[Type],
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        let mut building = Building::new(contract, true);
        for (id, attempt) in attempts {
            let Tried::Provided(provider) = &attempt.tried else {
                continue;
            };
            let built =
                self.build_provider(ty_inf, &mut building, &prerequisites[id], provider, span);
            if InternalCompilationError::attempt(built)?.is_none() {
                return Ok(false);
            }
        }
        ty_inf.roots_still_distinct_variables(protected)
    }

    /// The input types of `prerequisite` as the trial `ty_inf` reads them. An effect that it does not
    /// know stays as it is stated, and comes with what the trial states of effects.
    fn read_inputs(
        ty_inf: &mut UnifiedTypeInference,
        prerequisite: &PubTypeConstraint,
    ) -> Result<(Vec<Type>, Option<Vec<TrialInclusion>>), InternalCompilationError> {
        let PubTypeConstraint::HaveTrait { input_tys, .. } = prerequisite else {
            return Ok((Vec::new(), None));
        };
        let (inputs, is_known) = ty_inf.read_types_in_trial(input_tys)?;
        Ok((
            inputs,
            (!is_known).then(|| ty_inf.effects_stated_in_trial()),
        ))
    }

    /// For each of `prerequisites`, its open inputs: the variables of its input types but those
    /// of `protected`, which the application leaves open. They are variables of the candidate
    /// that a prerequisite is still to give.
    fn open_inputs(
        ty_inf: &mut UnifiedTypeInference,
        prerequisites: &Prerequisites,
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
        let (given, could_be_given) =
            Self::contract_provider(search, ty_inf, trait_id, &input_tys, span)?;
        if let Some(given) = given {
            return Ok(if search.contract[given].is_unsettled {
                Tried::Blocked
            } else {
                Tried::Provided(Provider::Contract(given))
            });
        }
        let found = self.applying_impl_outputs_at(
            search,
            ty_inf,
            trait_id,
            &input_tys,
            span,
            depth + 1,
            protected,
            rests_on,
        )?;
        Ok(match found {
            Tried::NoProvider if could_be_given => Tried::Blocked,
            found => found,
        })
    }

    /// The requirement of the contract that provides the application of `trait_id` to
    /// `input_tys` in a trial, as evidence is taken from the contract: the one
    /// with the same inputs, effects included. If there is none, whether one could be, as the
    /// trial does not know an effect.
    fn contract_provider(
        search: &ApplyingSearch,
        ty_inf: &mut UnifiedTypeInference,
        trait_id: TraitId,
        input_tys: &[Type],
        span: Location,
    ) -> Result<(Option<RequirementId>, bool), InternalCompilationError> {
        let mut could_be_given = false;
        for (id, Requirement { stated, .. }) in search.contract.iter_enumerated() {
            let PubTypeConstraint::HaveTrait {
                trait_id: given_trait,
                input_tys: given_inputs,
                ..
            } = stated
            else {
                continue;
            };
            if *given_trait != trait_id {
                continue;
            }
            match ty_inf.are_same_types_in_trial(given_inputs, input_tys, span)? {
                Some(true) => return Ok((Some(id), false)),
                Some(false) => {}
                None => could_be_given = true,
            }
        }
        Ok((None, could_be_given))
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
