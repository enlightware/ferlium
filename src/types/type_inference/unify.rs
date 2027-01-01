// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{
    borrow::Cow,
    collections::hash_map::Entry,
    mem,
    ops::{Deref, DerefMut},
};

use ena::unify::{InPlace, Snapshot};
use indexmap::{IndexMap, IndexSet};
use itertools::Itertools;
use nonmax::NonMaxU32;
use rustc_hash::FxBuildHasher;
use ustr::Ustr;

use super::{
    constraints::{EffectConstraint, MutConstraint, TypeConstraint},
    effect_solver::{EffectConstraintOrigin, EffectRelating, EffectSolver, EffectSolverSnapshot},
    effect_trials::TrialInclusion,
    evidence_uses::{EvidenceUses, GivenId},
    expr::{FieldCall, GroupReference, IndexAccess, TypeInference},
    ground_bounds::{Required, is_maximal},
    selection::SelectionStats,
    speculation::{Snapshotting, Speculation},
    tables::{ConstraintsSnapshot, Revision, RevisionedConstraints, RevisionedTable},
    type_bounds::{TypeBound, TypeBounds},
    written_generics::{WrittenGenerics, WrittenVariables},
};
use crate::{
    FxHashMap, FxHashSet,
    compiler::error::{
        ADTAccessType, CompilationErrorImpl, FieldAccessSite, InfiniteTypeKind,
        InternalCompilationError, InvalidRecordFieldContext, InvalidSubscriptUseKind,
        MutabilityMustBeContext, MutabilityMustBeWhat, WrittenNames,
    },
    define_id_type,
    format::FormatWith,
    hir::{
        NodeArena,
        r#match::{VariantMatch, is_definitely_uninhabited},
        value::LiteralValue,
    },
    internal_compilation_error,
    module::{
        FunctionId, LocalFunctionId, SubscriptId, SubscriptMemberKind, TraitId,
        id::{Id, IdVec},
    },
    parser::location::Location,
    std::{
        array::array_type_def,
        core_traits_names::{FROM_ITERATOR_TRAIT_NAME, REPR_TRAIT_NAME, VALUE_TRAIT_NAME},
        value::{
            TypeLayoutEnv, is_compiler_provided_value_trait_application,
            normalize_variant_payload_storage, type_has_static_layout,
        },
    },
    types::{
        effect_polarity::{EffectPolarity, EffectVarPolarities},
        effects::{EffType, EffectVar, EffectsInstSubst, no_effects},
        mutability::{MutType, MutVal, MutVar, MutVarKey},
        recursive_equation::{RecursiveEquationError, try_intern_recursive_equation},
        r#trait::{FreshVariables, implied_outputs},
        trait_solver::{
            Applying, ConstraintAssumptions, DeclaredFieldUse, TraitSolver,
            alpha_canonicalize_types_with_counts, output_effect_fits,
        },
        r#type::{
            ArgumentId, FnType, SubscriptArgType, SubscriptMemberConvention, SubscriptMemberType,
            SubscriptType, TyVarKey, Type, TypeInstSubst, TypeKind, TypeVar, store_type,
        },
        type_inference::substitution::InstSubst,
        type_like::{TypeLike, instantiate_types},
        type_mapper::{BitmapInstantiationMapper, EffectErasingMapper, TypeMapper},
        type_properties::TypeDefEnv,
        type_scheme::{ConstraintOrigin, ObligationId, PubTypeConstraint},
        type_substitution::map_type_recursive,
        type_visitor::{OncePerType, TypeInnerVisitor, have_effect_places},
    },
};

/// Where code outside the inferred code meets its effects. They are read once inference has settled
/// all that it knows: a row read before could name a variable that adds nothing to it.
#[derive(Default)]
pub(crate) struct ObservableEffects {
    /// Types whose effects are all observed, as those of a signature are.
    pub(crate) tys: Vec<Type>,
    pub(crate) effs: Vec<EffType>,
    /// Types of values that are only used: the effects that they perform are not observed.
    pub(crate) values: Vec<Type>,
}

/// Reads the effects of types in a trial, see [`EffectSolver::read_in_trial`].
struct TrialReadingMapper<'a> {
    effects: &'a mut EffectSolver,
    is_known: bool,
}

impl TypeMapper for TrialReadingMapper<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        ty
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, eff_ty: &EffType) -> EffType {
        match self.effects.read_in_trial(eff_ty) {
            Some(row) => row,
            None => {
                self.is_known = false;
                eff_ty.clone()
            }
        }
    }
}

/// Writes the rows of a type in their full form, see [`EffectSolver::read_fully`].
struct FullReadingMapper<'a>(&'a mut EffectSolver);

impl TypeMapper for FullReadingMapper<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        ty
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, eff_ty: &EffType) -> EffType {
        self.0.read_fully(eff_ty)
    }
}

/// Writes the rows of a type in a short form, see [`EffectSolver::read_shortly`].
struct ShortReadingMapper<'a>(&'a mut EffectSolver);

impl TypeMapper for ShortReadingMapper<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        ty
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, eff_ty: &EffType) -> EffType {
        self.0.read_shortly(eff_ty)
    }
}

/// Gives a type effects of its own, see [`UnifiedTypeInference::with_own_effects_in_trial`].
struct OwnEffects<'a> {
    effects: &'a mut EffectSolver,
    /// Each fresh variable, with the row that it stands in place of.
    rows: Vec<(EffType, EffType)>,
    /// The recursive type whose members are being mapped, if any.
    mapping: Option<NonMaxU32>,
}

impl OwnEffects<'_> {
    /// `ty` with a fresh variable for each of its rows, at each place: a type that occurs
    /// twice gets two, in a recursive type too. Only the members of a recursive type are
    /// mapped once, as they are met again endlessly.
    fn give(&mut self, ty: Type) -> Type {
        if ty.is_global_recursive() {
            let outer = self.mapping.replace(ty.world().expect("a stored type"));
            let own = map_type_recursive(ty, self);
            self.mapping = outer;
            return own;
        }
        let mut kind = {
            let data = ty.data();
            match &*data {
                TypeKind::Variable(_) | TypeKind::Never => return ty,
                kind => kind.clone(),
            }
        };
        let mut changed = false;
        kind.for_each_inner_type_mut(|child| {
            let own = self.give(*child);
            changed |= own != *child;
            *child = own;
        });
        let mut rows = Vec::new();
        match &mut kind {
            TypeKind::Function(function) => rows.push(&mut function.effects),
            TypeKind::Subscript(subscript) => rows.extend(
                [&mut subscript.ref_member, &mut subscript.mut_member]
                    .into_iter()
                    .flatten()
                    .map(|member| &mut member.effects),
            ),
            TypeKind::Named(named) => rows.extend(&mut named.effect_params),
            _ => {}
        }
        for row in rows {
            *row = self.map_effect_type(row);
            changed = true;
        }
        if changed { store_type(kind) } else { ty }
    }
}

impl TypeMapper for OwnEffects<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        ty
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, row: &EffType) -> EffType {
        let own = self.effects.fresh_var_ty();
        self.rows.push((own.clone(), row.clone()));
        own
    }

    fn map_in_recursive_type(&mut self, ty: Type) -> Option<Type> {
        (ty.world() != self.mapping).then(|| self.give(ty))
    }
}

/// Whether the unification should target a subtype or the same type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubOrSameType {
    /// Directional value compatibility, including bottom-to-any subtyping.
    SubType,
    /// Equal type structure and mutability, with directional callable effects.
    SameTypeWithSubEffects,
    /// Equal types at every position. Whatever else a meet or join decides may differ: the
    /// modes of arguments, the effects of callables, and which members a subscript has and
    /// whether they give their result as a place or by yielding. So a variable takes the other
    /// side's type with effects of its own.
    SameShape,
    /// Equality throughout the type, including callable effects and mutability.
    SameType,
}

define_id_type!(
    /// A use of a subscript that a type declares for a field, see
    /// [`UnifiedTypeInference::field_uses`].
    FieldUseId
);

/// A trait application, and the functions whose contract it was answered through: its trait,
/// input types, output types and output effects.
type AppliedImplKey = (
    TraitId,
    Vec<Type>,
    Vec<Type>,
    Vec<EffType>,
    Vec<Option<LocalFunctionId>>,
);

#[derive(Debug, PartialEq, Eq)]
enum GivenMatch {
    /// A given answers the application.
    Resolved,
    /// Only requirements known without evidence are equal to the application: they gave it
    /// their outputs, and it is answered as if they were absent.
    Improved,
    /// The application may still become equal to a requirement of the contract.
    Deferred,
    /// The application may still become the implementation being inferred, which is its own
    /// answer.
    DeferredToOwnImpl,
    /// A given answers the application, and another one may still become the same and change
    /// the bound that they give to an output effect of it.
    BoundWaits,
    Absent,
}

/// The mode of a parameter of a callee whose type is not known where it is called: solving
/// types decides it. Its call and argument tell an error that it takes part in whether that
/// argument is by value only because nothing decided its mode.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OpenMode {
    pub(crate) mode: MutVar,
    pub(crate) call_span: Location,
    pub(crate) argument: ArgumentId,
    /// The subscript whose receiver this is the mode of.
    pub(crate) receiver_of: Option<AccessedSubscript>,
}

/// The subscript that an access goes through.
#[derive(Debug, Clone, Copy)]
pub(crate) struct AccessedSubscript {
    pub(crate) ty: Type,
    /// The access, which selects the member.
    pub(crate) access: MutType,
}

/// An inequality between two mutability variables that are both unknown: `current` is at least
/// `target`.
#[derive(Debug, Clone)]
struct MutInequality {
    current: MutVar,
    current_span: Location,
    target: MutVar,
    target_span: Location,
    ctx: MutabilityMustBeContext,
}

/// The reverse type relation of an argument that its callee writes back, waiting for the mode
/// of the parameter to be known: it holds only if the mode is mutable.
#[derive(Debug, Clone)]
struct WriteBack {
    mode: MutVar,
    current: Type,
    current_span: Location,
    expected: Type,
    expected_span: Location,
    sub_or_same: SubOrSameType,
}

/// A constraint that waits for the mode that tells which of its two forms holds, see
/// [`TypeConstraint::ByMode`].
#[derive(Debug, Clone)]
struct ByMode {
    mode: MutVar,
    by_value: TypeConstraint,
    mutable: TypeConstraint,
}

pub(crate) struct UnifiedTypeInferenceSnapshot {
    mut_inequalities: Vec<MutInequality>,
    write_backs: Vec<WriteBack>,
    by_mode: Vec<ByMode>,
    field_sites_len: usize,
    bounds: TypeBounds,
    bottom_sources: FxHashMap<Type, Location>,
    evidence_uses: EvidenceUses,
    ty_unification_table: Snapshot<InPlace<TyVarKey>>,
    mut_unification_table: Snapshot<InPlace<MutVarKey>>,
    effects: EffectSolverSnapshot,
    remaining_ty_constraints: ConstraintsSnapshot,
    obligations_len: usize,
    expanded_value_applications_len: usize,
    field_references_len: usize,
    first_new_field_use: FieldUseId,
    field_answers_len: usize,
    applied_impls_len: usize,
    stated_by_code_len: usize,
    implied_types_len: usize,
    trial_partners_len: usize,
}

/// Equality state, retained bounds and public obligations during inference.
#[derive(Default, Debug, Clone)]
pub struct UnifiedTypeInference {
    // Projection lookup can still fail after numeric defaulting.
    field_calls: Vec<FieldCall>,
    // The input of a match can be selected only when publishing a function.
    variant_matches: Vec<VariantMatch>,
    /// The pairs of members of recursive types that a trial made the same, see
    /// [`Self::relate_trial_partners`], and the two recursive types being made the same, by
    /// their worlds, with where their pairs start.
    trial_partners: Vec<(Type, Type)>,
    trial_instance: Option<((NonMaxU32, NonMaxU32), usize)>,
    pub(super) selection_stats: SelectionStats,
    pub(super) constraints_normalized_at: Option<(Revision, Revision, Revision, Revision)>,
    /// Only immutable successful pairs; deliberately survives speculative rollback.
    pub(super) checked_bounds: FxHashSet<(Type, Type)>,
    pub(super) bounds: TypeBounds,
    pub(super) bottom_sources: FxHashMap<Type, Location>,
    pub(super) publication_inputs: Vec<Type>,
    ty_coverage_constraints: Vec<(Location, Type, Vec<LiteralValue>)>,
    pub(super) given_constraints: IdVec<GivenId, PubTypeConstraint>,
    /// See [`TypeInference::own_impls`].
    own_impls: Vec<GivenId>,
    /// See [`TypeInference::derived_constraints`].
    pub(super) derived_constraints: Vec<PubTypeConstraint>,
    /// See [`TypeInference::contract_constraints`].
    contract_constraints: Vec<PubTypeConstraint>,
    /// See [`TypeInference::published_contract`].
    published_contract: Vec<(Option<LocalFunctionId>, Vec<PubTypeConstraint>)>,
    pub(super) declared_generics: Vec<Type>,
    /// See [`TypeInference::determined_generics`].
    determined_generics: Vec<Type>,
    /// For each determined generic, the written requirements that have it in an output, by
    /// their trait and inputs as written: an implementation that applies to one fixes it, see
    /// [`Self::is_determined_by_impls`].
    determined_by: Vec<Vec<(TraitId, Vec<Type>)>>,
    /// The applications that an implementation applies to, as they were once it gave them its
    /// outputs: applying it to them again would learn nothing.
    applied_impls: IndexSet<AppliedImplKey>,
    /// Whether solving has nothing left to do, so that a requirement that may still become one
    /// of the contract never will: it no longer waits, see [`Self::finish_type_bounds`].
    pub(super) waits_ended: bool,
    /// Whether a requirement waited to know whether it is one of the contract.
    pub(super) waited: bool,
    /// What the code being inferred asks of traits with output effects: each such obligation
    /// as the code states it, before inference gives its variables values, see
    /// [`Self::record_stated`]. One stays when its obligation is solved, so what a function
    /// states for a trait application depends neither on what is solved yet nor on what
    /// inference learned first, see [`Self::stated_outputs`].
    stated_by_code: StatedByCode,
    /// Applications implied by calls whose output types can make other applications equal.
    /// Those with output effects also occur in `stated_by_code`, which keeps their rows.
    implied_types: Vec<PubTypeConstraint>,
    /// Bounds on the group's shared applications, fixed before settlement starts.
    group_bounds: FxHashMap<(TraitId, Vec<Type>, usize), GroupBounds>,
    /// The revision of the obligations that remain which `stated_by_code` is recorded for.
    stated_at: Option<Revision>,
    /// See [`TypeInference::written_generics`].
    written_generics: WrittenGenerics,
    pub(super) evidence_uses: EvidenceUses,
    pub(super) ty_unification_table: RevisionedTable<TyVarKey>,
    /// Remaining constraints that cannot be solved, will be part of the resulting type scheme
    pub(super) remaining_ty_constraints: RevisionedConstraints,
    /// The compiler-derived `Value` applications whose leaves are requirements of their own: such
    /// an application holds whenever its leaves do, so it ties none of its variables to another
    /// for defaulting.
    pub(super) derived_value_applications: Vec<(TraitId, Type)>,
    pub(super) mut_unification_table: RevisionedTable<MutVarKey>,
    /// The inequalities between mutability variables that are still both unknown.
    mut_inequalities: Vec<MutInequality>,
    /// See [`TypeInference::open_modes`].
    open_modes: Vec<OpenMode>,
    /// The write-back relations whose mode is not known yet.
    write_backs: Vec<WriteBack>,
    /// The constraints whose mode is not known yet.
    by_mode: Vec<ByMode>,
    /// The arguments, by their call and index, whose mode is by value because nothing decided
    /// it, for the error that they may take part in.
    defaulted_arguments: FxHashSet<(Location, ArgumentId)>,
    pub(super) effects: EffectSolver,
    /// Constraints of the implementations that resolved trait applications, still to solve.
    obligations: Vec<PubTypeConstraint>,
    /// Inputs of the `Value` applications whose implementation's prerequisites are already among
    /// the obligations: an equal application reuses that expansion, so that recursive `Value`
    /// impls expand once. This guards expansion only; it proves nothing.
    expanded_value_applications: Vec<Vec<Type>>,
    /// Whether equal trait applications share their outputs only within one function: the
    /// bodies of a recursive group are inferred together, and each has effects of its own.
    applications_per_function: bool,
    /// In a recursive group, the functions whose output effects take their rows: each once it
    /// has the requirements of the functions that it names, see [`Self::let_effects_take`].
    /// Elsewhere, every function's take them.
    effects_taking: Option<Vec<LocalFunctionId>>,
    /// The number of trait applications that were answered other than by a given: by an
    /// implementation, or by the structure of their inputs.
    answered_applications: usize,
    /// The member functions of each subscript of the recursive group whose bodies are inferred
    /// against their shapes.
    group_subscripts: FxHashMap<SubscriptId, Vec<FunctionId>>,
    /// The accesses to a field whose receiver was not known when they were typed, each as its
    /// body made it. Equal requirements are merged, and an access stays one use: if its
    /// requirement is answered with a subscript of the group, it is a reference of its own.
    field_sites: Vec<FieldSite>,
    /// The references to these members that the requirements on fields made, when they were
    /// answered with a subscript of the group, each with the function that made it.
    field_references: Vec<(Option<LocalFunctionId>, GroupReference)>,
    /// The uses of the subscripts that types declare for fields, one for each requirement on
    /// a field that was answered with such a subscript, with the instance made for it.
    field_uses: IdVec<FieldUseId, DeclaredFieldUse>,
    /// The answers to the requirements on fields, each with the identity of the requirement
    /// that it answered: its use if it is a subscript that the type declares, and `None` if it is
    /// the field that the type stores.
    field_answers: Vec<(ConstraintOrigin, Option<FieldUseId>)>,
}

/// What the solver answered a requirement on a field with.
#[derive(Debug, Clone, Copy)]
pub(crate) enum FieldAnswer<'a> {
    /// The field that the type stores.
    Stored,
    /// The use of the subscript that the type declares for the field.
    Declared(&'a DeclaredFieldUse),
}

/// An access to a field whose receiver was not known when it was typed.
#[derive(Debug, Clone)]
struct FieldSite {
    /// The requirement that the access made.
    origin: ConstraintOrigin,
    /// The function whose body makes the access.
    owner: Option<LocalFunctionId>,
    span: Location,
    /// Whether the access is to change the field.
    mutable: bool,
}

/// Lexical owner for deferred obligations. Restores the enclosing owner on every
/// exit, including early returns and unwinding.
pub(crate) struct ConstraintOwnerScope<'a> {
    inference: &'a mut UnifiedTypeInference,
    previous: Option<LocalFunctionId>,
}

impl Deref for ConstraintOwnerScope<'_> {
    type Target = UnifiedTypeInference;
    fn deref(&self) -> &Self::Target {
        self.inference
    }
}

impl DerefMut for ConstraintOwnerScope<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.inference
    }
}

impl Drop for ConstraintOwnerScope<'_> {
    fn drop(&mut self) {
        self.inference
            .evidence_uses
            .replace_active_owner(self.previous);
    }
}

/// A trait application of one constraint pass: its trait, its inputs, and the function that it
/// is of when each function has its own.
type HaveTraitKey = (TraitId, Vec<Type>, Option<LocalFunctionId>);

/// A trait application that a constraint states, of a function if each has its own.
pub(super) struct Application {
    trait_id: TraitId,
    function: Option<LocalFunctionId>,
    inputs: Vec<Type>,
    outputs: Vec<Type>,
    span: Location,
}

impl Application {
    fn stated_by(
        constraint: &PubTypeConstraint,
        function: Option<LocalFunctionId>,
    ) -> Option<Self> {
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            span,
            ..
        } = constraint
        else {
            return None;
        };
        Some(Self {
            trait_id: *trait_id,
            function,
            inputs: input_tys.clone(),
            outputs: output_tys.clone(),
            span: span.use_site,
        })
    }
}

/// Keep the first of those of `applications` that are `equal`, see
/// [`UnifiedTypeInference::equal_applications`].
fn remove_equal(applications: &mut Vec<Application>, equal: &[(usize, usize)]) {
    let removed = equal.iter().map(|(_, index)| *index);
    let removed = removed.collect::<FxHashSet<_>>();
    let mut index = 0..;
    applications.retain(|_| index.next().is_some_and(|index| !removed.contains(&index)));
}

/// An application of a trait that may still become another: its inputs and, per output
/// effect, what requirements state for it, see [`StatedOutputs`].
struct Joining {
    inputs: Vec<Type>,
    effects: Vec<Vec<EffType>>,
    bounds: Vec<Vec<EffType>>,
}

/// What the requirements of a function state for the output effects of one application of a
/// trait, see [`UnifiedTypeInference::stated_outputs`].
#[derive(Default)]
struct StatedOutputs {
    /// Per output effect, the rows stated with a variable, as inference knows them now, with
    /// the sites of their requirements: they are the one effect of the application.
    effects: Vec<Vec<(EffType, Location)>>,
    /// Per output effect, the rows stated fixed, which bound that effect.
    bounds: Vec<Vec<(EffType, Location)>>,
    /// The applications that may still become this one, each with what is stated for it, which
    /// would come together.
    joining: Vec<Joining>,
}

/// The obligations that the code states, in the order that they were recorded.
type StatedByCode = IndexMap<ObligationId, StatedObligation, FxBuildHasher>;

/// An obligation as the code states it, see [`UnifiedTypeInference::record_stated`].
#[derive(Debug, Clone)]
struct StatedObligation {
    obligation: PubTypeConstraint,
    /// The functions that state it, which merging it with an equal one later does not change.
    by: Vec<Option<LocalFunctionId>>,
}

/// Requirements paired with the functions whose contracts they are read through.
type Statements = Vec<(Vec<Option<LocalFunctionId>>, PubTypeConstraint)>;

/// A row with variables by which a requirement states one of its output effects.
struct StatedRow<'a> {
    /// The effect that the row is, see [`UnifiedTypeInference::identify_effect`].
    effect: EffType,
    /// The functions whose contracts the requirement is read through.
    functions: &'a [Option<LocalFunctionId>],
    trait_id: TraitId,
    input_tys: &'a [Type],
    /// The index of the output effect.
    slot: usize,
}

/// One output effect of a trait application: the trait, its inputs, the index of the effect,
/// and the function that the application is of.
type EffectSlot = (TraitId, Vec<Type>, usize, Option<LocalFunctionId>);

/// A stated bound participates in choosing an output effect. A limit inferred
/// from a body only restricts the choice, leaving the row polymorphic.
#[derive(Default, Debug, Clone)]
struct GroupBounds {
    stated: Vec<(EffType, Location)>,
    limits: Vec<(EffectPolarity, EffType, Location)>,
}

/// The output effects that requirements state with rows that are one effect, see
/// [`UnifiedTypeInference::gather_effect_class`].
struct EffectClass {
    /// Limits from the other uses of the same applications within a recursive group.
    limits: Vec<(EffectPolarity, EffType, Location)>,
    members: Vec<EffectSlot>,
    /// What is stated for each member.
    stated: Vec<StatedOutputs>,
    /// The effects that are to be one, see [`UnifiedTypeInference::identify_effect`], each with a
    /// row that states it.
    effects: IndexMap<EffType, EffType>,
}

/// An output effect that cannot take its row yet: an application of the inputs `could_be` may
/// still become that of `slot`, and its bounds change the row.
struct EffectWaits {
    slot: EffectSlot,
    could_be: Vec<Type>,
}

/// An output effect that a trait requirement states: its trait, its inputs and the index of
/// the effect, and the site of the requirement.
type StatedEffect = ((TraitId, Vec<Type>, usize), Location);

/// What the equal trait applications of one constraint pass state of their output effects.
struct HaveTraitOutputs {
    /// Per output effect, the first one stated with a variable, as inference knows it now.
    learned: Vec<Option<(EffType, Location)>>,
    /// Per output effect, the fixed bounds.
    bounds: Vec<Vec<(EffType, Location)>>,
    span: Location,
    /// The rank of the application among those of the pass.
    order: usize,
    /// The functions that its requirements in the pass are of.
    owners: Vec<Option<LocalFunctionId>>,
}

/// The polarity of the output effect of this index of a trait that has `polarities`.
fn polarity_of(polarities: &[EffectPolarity], index: usize) -> EffectPolarity {
    polarities
        .get(index)
        .copied()
        .unwrap_or(EffectPolarity::Invariant)
}

/// Whether the row that an output effect takes changes once the fixed rows `joined` of
/// another application, which come together, are bounds of it too. It takes its fixed bounds
/// `own`, combined by `polarity`.
fn changes_taken_row<'a>(
    own: impl Iterator<Item = &'a EffType> + Clone,
    joined: impl Iterator<Item = &'a EffType>,
    polarity: EffectPolarity,
) -> bool {
    let mut joined = joined.peekable();
    if joined.peek().is_none() {
        return false;
    }
    // Without a combined bound, invariant ones differ.
    combined_bound(own.clone().chain(joined), polarity) != combined_bound(own, polarity)
}

/// The bound that fixed `bounds` of one output effect make together, if they make one: an
/// implementation's performed effect fits all of them, so they intersect; a received one
/// includes all of them, so they unite; invariant ones make one when they are equal.
fn combined_bound<'a>(
    bounds: impl IntoIterator<Item = &'a EffType>,
    polarity: EffectPolarity,
) -> Option<EffType> {
    let mut bounds = bounds.into_iter();
    let mut combined = bounds.next()?.clone();
    for bound in bounds {
        combined = match polarity.combined_bounds(&combined, bound) {
            Some(combined) => combined,
            None if *bound == combined => combined,
            None => return None,
        };
    }
    Some(combined)
}

/// Canonical constraints and same-family indexes for one unification pass.
pub(super) struct ConstraintPassAggregation<'a> {
    pub(super) constraints: Vec<Cow<'a, PubTypeConstraint>>,
    tuples_at_index_is: FxHashMap<Type, FxHashMap<usize, (Type, Location)>>,
    records_field_is: FxHashMap<Type, FxHashMap<Ustr, (Type, Location)>>,
    variants_are: FxHashMap<Type, FxHashMap<Ustr, (Type, Location)>>,
}

impl ConstraintPassAggregation<'_> {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            constraints: Vec::with_capacity(capacity),
            tuples_at_index_is: FxHashMap::default(),
            records_field_is: FxHashMap::default(),
            variants_are: FxHashMap::default(),
        }
    }

    pub(super) fn is_ty_adt(&self, ty: Type) -> bool {
        self.tuples_at_index_is.contains_key(&ty)
            || self.records_field_is.contains_key(&ty)
            || self.variants_are.contains_key(&ty)
    }
}

fn is_array(ty: Type) -> bool {
    ty.data()
        .as_named()
        .is_some_and(|named| named.def == array_type_def())
}

fn invalid_index_receiver(
    error: &InternalCompilationError,
    indices: &[IndexAccess],
) -> Option<InternalCompilationError> {
    let CompilationErrorImpl::TypeMismatch {
        current_ty,
        current_span,
        expected_ty,
        expected_span,
        ..
    } = &**error
    else {
        return None;
    };
    if current_span != expected_span
        || !is_array(*expected_ty)
        || is_array(*current_ty)
        || current_ty.data().is_variable()
    {
        return None;
    }
    let index = indices
        .iter()
        .find(|index| index.receiver_span == *current_span)?;
    Some(internal_compilation_error!(InvalidIndexReceiver {
        ty: *current_ty,
        span: index.span
    }))
}

impl UnifiedTypeInference {
    /// `error`, with the variables of its types named by the generics written where it is found.
    pub(crate) fn name_error(
        &mut self,
        error: InternalCompilationError,
    ) -> InternalCompilationError {
        self.name_error_in(error, None)
    }

    /// `error`, with the variables of its types named by the generics written at `owner`, the
    /// declaration that the error is about.
    pub(crate) fn name_error_at(
        &mut self,
        error: InternalCompilationError,
        owner: Location,
    ) -> InternalCompilationError {
        self.name_error_in(error, Some(owner))
    }

    /// The names that the generics written at `owner` give to the variables of its types now.
    pub(crate) fn written_names_at(&mut self, owner: Location) -> WrittenNames {
        let written = mem::take(&mut self.written_generics);
        let names = written.names_at(Some(owner), self);
        self.written_generics = written;
        names
    }

    fn name_error_in(
        &mut self,
        error: InternalCompilationError,
        at: Option<Location>,
    ) -> InternalCompilationError {
        let written = mem::take(&mut self.written_generics);
        let error = written.name_error(error, at, self);
        self.written_generics = written;
        error
    }

    pub(crate) fn given_used_by(&self, owner: LocalFunctionId, given: GivenId) -> bool {
        self.evidence_uses.used_by(owner, given)
    }

    /// Whether functions own `requirement` and `function` is not one of them. A requirement
    /// that no function owns is of all those whose types reach it.
    pub(crate) fn is_requirement_of_others(
        &self,
        requirement: &PubTypeConstraint,
        function: LocalFunctionId,
    ) -> bool {
        self.evidence_uses
            .owned_by_others(requirement.origin(), function)
    }

    /// The number of constraints queued so far by the answers to other constraints.
    pub(crate) fn obligation_count(&self) -> usize {
        self.obligations.len()
    }

    /// The number of subtype bounds between types that are still pending.
    pub(crate) fn bound_count(&self) -> usize {
        self.bounds.relations().count()
    }

    /// Take the constraints queued since there were `count` of them: what the answers to
    /// constraints solved since then require.
    pub(crate) fn take_obligations_from(&mut self, count: usize) -> Vec<PubTypeConstraint> {
        self.obligations.split_off(count)
    }

    /// The references to the bodies of the subscripts of the group that the requirements on
    /// fields made, each with the function that made it.
    /// The uses of declared fields made so far, in the variables of this inference.
    pub(crate) fn field_uses(&self) -> &[DeclaredFieldUse] {
        self.field_uses.as_slice()
    }

    /// The answer to the requirement on a field identified by `origin`, if it has one yet. The
    /// answer to a requirement is that of every requirement that was merged with it.
    pub(crate) fn field_answer(&self, origin: ConstraintOrigin) -> Option<FieldAnswer<'_>> {
        let (_, answer) = self
            .field_answers
            .iter()
            .find(|(answered, _)| self.evidence_uses.same(*answered, origin))?;
        Some(match answer {
            Some(field_use) => FieldAnswer::Declared(&self.field_uses[*field_use]),
            None => FieldAnswer::Stored,
        })
    }

    /// The type variables that the instances of these uses still hold, each with the place of
    /// the requirement that its use answered.
    pub(crate) fn field_use_ty_vars(
        &mut self,
    ) -> Result<Vec<(TypeVar, Location)>, InternalCompilationError> {
        let field_uses = self.field_uses.clone();
        let mut vars = Vec::new();
        for field_use in &field_uses {
            let span = field_use.span;
            let ty_args = self
                .substitute_in_types(&field_use.ty_args)
                .map_err(|error| error.locate_limit(span))?;
            vars.extend(
                ty_args
                    .into_iter()
                    .flat_map(|ty| ty.inner_ty_vars())
                    .map(|var| (var, span)),
            );
        }
        Ok(vars)
    }

    pub(crate) fn take_field_references(
        &mut self,
    ) -> Vec<(Option<LocalFunctionId>, GroupReference)> {
        mem::take(&mut self.field_references)
    }

    /// The number of trait applications answered so far other than by a given.
    pub(crate) fn answered_applications(&self) -> usize {
        self.answered_applications
    }

    pub(crate) fn constraint_owner_scope(
        &mut self,
        owner: LocalFunctionId,
    ) -> ConstraintOwnerScope<'_> {
        let previous = self.evidence_uses.replace_active_owner(Some(owner));
        ConstraintOwnerScope {
            inference: self,
            previous,
        }
    }

    /// Keep one of the requirements of `constraints` that are equal and stated alike: those
    /// that are equal now but state their output effects with other rows, such as a variable
    /// and a fixed row, or two variables, are two statements while inference reads them, see
    /// `stated_by_code`.
    pub(super) fn deduplicate_constraints_in_place(
        &mut self,
        constraints: &mut Vec<PubTypeConstraint>,
    ) {
        self.deduplicate(constraints, true);
    }

    /// Keep one of the remaining requirements that are equal, however they are stated: once
    /// solving is done, they are published.
    pub(crate) fn deduplicate_published_constraints(
        &mut self,
    ) -> Result<(), InternalCompilationError> {
        // As they are published: two that differed by effects that are now the same are equal.
        self.normalize_remaining_constraints()?;
        let mut constraints = self.remaining_ty_constraints.take();
        self.deduplicate(&mut constraints, false);
        self.remaining_ty_constraints.replace(constraints);
        Ok(())
    }

    /// Keep one of the requirements of `constraints` that are equal, also when they are not
    /// stated alike if not `as_stated`. Then, one is kept for those of other functions only
    /// if its functions are all of them, which keeps what each function states its own.
    fn deduplicate(&mut self, constraints: &mut Vec<PubTypeConstraint>, as_stated: bool) {
        let mut owners = constraints
            .iter()
            .map(|constraint| self.evidence_uses.owners(constraint.origin()))
            .collect::<Vec<_>>();
        let mut kept_of = FxHashMap::<(PubTypeConstraint, Vec<EffType>), Vec<usize>>::default();
        let mut keep = vec![true; constraints.len()];
        for index in 0..constraints.len() {
            let stated = if as_stated {
                self.stated_rows(&constraints[index]).to_vec()
            } else {
                Vec::new()
            };
            let kept = kept_of
                .entry((constraints[index].clone(), stated))
                .or_default();
            // One of no function is of every function.
            let includes = |of: &[Option<LocalFunctionId>],
                            functions: &[Option<LocalFunctionId>]| {
                of.contains(&None) || functions.iter().all(|function| of.contains(function))
            };
            let into = kept
                .iter()
                .copied()
                .find(|kept| as_stated || includes(&owners[*kept], &owners[index]));
            let mut merged = Vec::new();
            match into {
                Some(into) => merged.push((into, index)),
                None => {
                    kept.retain(|kept| {
                        let into_this = includes(&owners[index], &owners[*kept]);
                        if into_this {
                            merged.push((index, *kept));
                        }
                        !into_this
                    });
                    kept.push(index);
                }
            }
            for (into, removed) in merged {
                keep[removed] = false;
                let (into_origin, removed_origin) =
                    (constraints[into].origin(), constraints[removed].origin());
                if into_origin.obligation().is_some() || removed_origin.obligation().is_some() {
                    self.evidence_uses.merge(into_origin, removed_origin);
                }
                owners[into] = self.evidence_uses.owners(into_origin);
            }
        }
        let mut keep = keep.into_iter();
        constraints.retain(|_| keep.next().unwrap_or(true));
    }

    /// Apply functional-dependency equalities before publishing a checked contract, of the
    /// function `owner` where the functions being inferred have theirs.
    /// A diamond may reach the same trait/input pair with distinct fresh outputs.
    pub(crate) fn coalesce_constraint_outputs(
        &mut self,
        constraints: &mut Vec<PubTypeConstraint>,
        owner: Option<LocalFunctionId>,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<(), InternalCompilationError> {
        // A list that is reduced for one function is of that function.
        let owner = owner.or(self.evidence_uses.active_owner());
        loop {
            let before = constraints.clone();
            let applications = self.distinct_applications(&before)?;
            self.aggregate_constraints_for_pass(constraints.iter(), owner, polarities)?;
            self.substitute_in_constraints_in_place(constraints)?;
            // What is published is one requirement however its code stated it.
            self.deduplicate(constraints, false);
            if *constraints == before && !self.have_some_become_one(&applications)? {
                return Ok(());
            }
        }
    }

    /// The functions of a recursive group all reach each other and share one
    /// instance of their types. An application whose inputs have no effect variables
    /// is the same at every reference. Collect its constant bounds before taking
    /// any effects, so provisional choices cannot feed themselves through recursion.
    pub(crate) fn collect_group_bounds(
        &mut self,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<(), InternalCompilationError> {
        self.record_stated_by_code();
        for stated in self.obligations_stated_by_code() {
            let PubTypeConstraint::HaveTrait {
                input_tys,
                trait_id,
                output_effs,
                span,
                ..
            } = stated
            else {
                continue;
            };
            let inputs = self.normalize_types(&input_tys)?;
            if inputs.iter().any(|ty| !ty.inner_effect_vars().is_empty()) {
                continue;
            }
            let polarities = polarities(trait_id);
            for (slot, row) in output_effs.into_iter().enumerate() {
                let key = (trait_id, inputs.clone(), slot);
                if !row.has_variables() {
                    self.group_bounds
                        .entry(key)
                        .or_default()
                        .stated
                        .push((row, span.use_site));
                    continue;
                }
                let polarity = polarity_of(&polarities, slot);
                if let Some(bound) = self.known_bound(&row, polarity)
                    && !bound.has_variables()
                {
                    self.group_bounds.entry(key).or_default().limits.push((
                        polarity,
                        bound,
                        span.use_site,
                    ));
                }
            }
        }
        Ok(())
    }

    /// Let the output effects of `function` of a recursive group take their rows: it has the
    /// requirements of the functions that it names, which state them too.
    pub(crate) fn let_effects_take(&mut self, function: LocalFunctionId) {
        if let Some(taking) = &mut self.effects_taking
            && !taking.contains(&function)
        {
            taking.push(function);
        }
    }

    /// Reconcile the supplied evidence, and the requirements known without it, after
    /// signature equalities are known and before solving body obligations: those of one
    /// application state its outputs together, whichever comes first, the published ones of
    /// the contract with them.
    ///
    /// The requirements are kept as the contract states them, and read through what inference
    /// knows: an output effect that one states with a variable is the effect of its
    /// application, whatever that variable has become since, where one stated fixed is a
    /// bound, see [`Self::aggregate_constraints_for_pass`].
    pub(super) fn normalize_given_outputs(
        &mut self,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<(), InternalCompilationError> {
        // With those that the contract writes, whose bounds the others of their applications
        // take: else the first one that a pass answers would give them its own.
        let held = self
            .given_constraints
            .iter()
            .chain(&self.derived_constraints)
            .chain(&self.contract_constraints)
            .cloned()
            .collect::<Vec<_>>();
        self.reconcile_stated(&held, None, polarities)?;
        // The published requirements of a declaration are one contract to what reads them: each
        // is of that declaration, whatever function an application of the bodies is of. They
        // state with the held requirements of its function, such as those that the instances
        // of other functions imply.
        let per_function = mem::replace(&mut self.applications_per_function, false);
        let result = (|| {
            for index in 0..self.published_contract.len() {
                let (owner, contract) = &self.published_contract[index];
                let owner = *owner;
                let contract = contract
                    .iter()
                    .filter(|stated| matches!(stated, PubTypeConstraint::HaveTrait { .. }))
                    .cloned()
                    .chain(
                        held.iter()
                            .filter(|held| is_of(&self.evidence_uses.owners(held.origin()), owner))
                            .cloned(),
                    )
                    .collect::<Vec<_>>();
                self.reconcile_stated(&contract, owner, polarities)?;
            }
            Ok(())
        })();
        self.applications_per_function = per_function;
        result
    }

    /// Aggregate the requirements `stated` of the contract of `owner`, as they are stated,
    /// until inference learns nothing more from them: what one pass learns may make two of them
    /// the same application.
    fn reconcile_stated(
        &mut self,
        stated: &[PubTypeConstraint],
        owner: Option<LocalFunctionId>,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<(), InternalCompilationError> {
        if stated.is_empty() {
            return Ok(());
        }
        // A single written requirement can equate its output types with those
        // implied by a call. An output effect stated with a variable can also
        // take its row from what the function states elsewhere.
        let mut with_outputs = self
            .implied_types
            .iter()
            .filter_map(PubTypeConstraint::trait_with_output_types)
            .collect::<FxHashSet<_>>();
        let several = stated.iter().any(|requirement| match requirement {
            PubTypeConstraint::HaveTrait {
                trait_id,
                output_tys,
                output_effs,
                ..
            } => {
                output_effs.iter().any(EffType::has_variables)
                    || (!(output_tys.is_empty() && output_effs.is_empty())
                        && !with_outputs.insert(*trait_id))
            }
            _ => true,
        });
        if !several {
            return Ok(());
        }
        let mut known = self.substitute_in_constraints(stated)?;
        loop {
            let applications = self.distinct_applications(stated)?;
            self.aggregate_constraints_for_pass(stated, owner, polarities)?;
            let now = self.substitute_in_constraints(stated)?;
            if now == known && !self.have_some_become_one(&applications)? {
                return Ok(());
            }
            known = now;
        }
    }

    pub fn new_with_ty_vars(count: u32) -> Self {
        let mut unified_ty_inf = Self::default();
        unified_ty_inf.add_ty_vars(count);
        unified_ty_inf
    }

    /// The type variable that the next one made will be: variables are numbered in the order
    /// they are made.
    pub(crate) fn next_type_var(&self) -> TypeVar {
        TypeVar::new(self.ty_unification_table.len() as u32)
    }

    /// The effect variable that the next one made will be, see [`Self::next_type_var`].
    pub(crate) fn next_effect_var(&self) -> EffectVar {
        EffectVar::new(self.effect_var_count())
    }

    pub(crate) fn fresh_type_var(&mut self) -> TypeVar {
        self.ty_unification_table.new_key(None)
    }

    pub fn add_ty_vars(&mut self, count: u32) {
        for _ in 0..count {
            self.ty_unification_table.new_key(None);
        }
    }

    /// Reserves the first `count` mutability variables, all unknown, for types that hold modes
    /// that are still open.
    pub(crate) fn add_mut_vars(&mut self, count: u32) {
        for _ in self.mut_unification_table.len() as u32..count {
            self.mut_unification_table.new_key(None);
        }
    }

    pub(crate) fn fresh_type_var_subst(&mut self, count: u32) -> TypeInstSubst {
        (0..count)
            .map(|old_var| (TypeVar::new(old_var), Type::variable(self.fresh_type_var())))
            .collect()
    }

    pub(crate) fn fresh_effect_var(&mut self) -> EffectVar {
        self.effects.fresh_var()
    }

    /// Ends the solving of the explicit mutability constraints: carries the known mutabilities
    /// along the inequalities, then makes constant every variable that solving types cannot
    /// decide. Those are all but the open modes and the variables that are at least one of them.
    fn settle_explicit_mutability(&mut self) -> Result<(), InternalCompilationError> {
        let carried = self.propagate_mut_inequalities();
        let mut open = FxHashSet::default();
        for open_mode in self.open_modes.clone() {
            if let MutType::Variable(root) =
                self.normalize_mut_type(MutType::Variable(open_mode.mode))
            {
                open.insert(root);
            }
        }
        let mut grown = !open.is_empty();
        while grown {
            grown = false;
            for index in 0..self.mut_inequalities.len() {
                let (current, target) = {
                    let inequality = &self.mut_inequalities[index];
                    (inequality.current, inequality.target)
                };
                let current = self.mut_unification_table.find(current);
                let target = self.mut_unification_table.find(target);
                if open.contains(&target) && open.insert(current) {
                    grown = true;
                }
            }
        }
        for var in 0..self.mut_unification_table.len() {
            let var = MutVarKey::new(var as u32);
            if self.mut_unification_table.probe_value(var).is_none()
                && !open.contains(&self.mut_unification_table.find(var))
            {
                self.mut_unification_table
                    .unify_var_value(var, Some(MutVal::constant()))
                    .expect("Cannot unify free mutability variable");
            }
        }
        if open.is_empty() {
            self.open_modes.clear();
        }
        carried.and(self.propagate_mut_inequalities())
    }

    /// Carries the known mutabilities along the inequalities, to a fixed point: what is at least
    /// a mutable is mutable, and a constant is at least constants only. An inequality with a
    /// known side then holds whatever comes, and is forgotten.
    pub(super) fn propagate_mut_inequalities(&mut self) -> Result<(), InternalCompilationError> {
        let mut first_error = None;
        loop {
            if self.mut_inequalities.is_empty() {
                break;
            }
            let mut progress = false;
            let mut kept = Vec::new();
            for inequality in mem::take(&mut self.mut_inequalities) {
                let current = self.mut_unification_table.probe_value(inequality.current);
                let target = self.mut_unification_table.probe_value(inequality.target);
                match (current, target) {
                    (None, None) => {
                        if self.mut_unification_table.find(inequality.current)
                            != self.mut_unification_table.find(inequality.target)
                        {
                            kept.push(inequality);
                        }
                    }
                    (Some(current), Some(target)) => {
                        if current < target {
                            let by_default =
                                self.is_by_default(inequality.current_span, inequality.ctx);
                            first_error.get_or_insert(internal_compilation_error!(
                                MutabilityMustBe {
                                    source_span: inequality.current_span,
                                    reason_span: inequality.target_span,
                                    what: MutabilityMustBeWhat::Mutable,
                                    ctx: inequality.ctx,
                                    by_default,
                                }
                            ));
                        }
                    }
                    (None, Some(target)) => {
                        if target.is_mutable() {
                            self.mut_unification_table
                                .unify_var_value(inequality.current, Some(MutVal::mutable()))
                                .expect("an unknown mutability takes any value");
                            progress = true;
                        }
                    }
                    (Some(current), None) => {
                        if inequality.ctx == MutabilityMustBeContext::Value
                            && self.is_open_receiver(inequality.target)
                        {
                            kept.push(inequality);
                        } else if !current.is_mutable() {
                            self.mut_unification_table
                                .unify_var_value(inequality.target, Some(MutVal::constant()))
                                .expect("an unknown mutability takes any value");
                            progress = true;
                        }
                    }
                }
            }
            self.mut_inequalities = kept;
            if !progress {
                break;
            }
        }
        first_error.map_or(Ok(()), Err)
    }

    /// Whether some modes may still be open.
    pub(super) fn has_open_modes(&self) -> bool {
        !self.open_modes.is_empty()
    }

    /// The mode that `mode` has if nothing decides it: by value, but the receiver of a write is
    /// taken as `&mut` unless the type of the subscript says otherwise.
    pub(super) fn mode_default(
        &mut self,
        mode: MutVar,
    ) -> Result<MutVal, InternalCompilationError> {
        for open in self.open_modes.clone() {
            let Some(subscript) = open.receiver_of else {
                continue;
            };
            if self.mut_unification_table.find(open.mode) != mode
                || self.normalize_mut_type(subscript.access) != MutType::mutable()
            {
                continue;
            }
            if !self.takes_written_receiver_by_value(subscript.ty)? {
                return Ok(MutVal::mutable());
            }
        }
        Ok(MutVal::constant())
    }

    /// Whether what is known of the type of a subscript says that its `mut` member takes its
    /// receiver by value: the type itself, or while it is not known, what is given for it and
    /// what it is given for.
    fn takes_written_receiver_by_value(
        &mut self,
        subscript: Type,
    ) -> Result<bool, InternalCompilationError> {
        let subscript = self.normalize_type(subscript)?;
        let mut known = vec![subscript];
        for bound in self.bounds.relations() {
            if bound.lower == subscript {
                known.push(bound.upper);
            } else if bound.upper == subscript {
                known.push(bound.lower);
            }
        }
        for ty in known {
            let ty = self.normalize_type(ty)?;
            let data = ty.data();
            let Some(subscript) = data.as_subscript() else {
                continue;
            };
            let receiver = match (&subscript.mut_member, subscript.args.first()) {
                (Some(_), Some(receiver)) => receiver.mut_ty(SubscriptMemberKind::Mut),
                _ => continue,
            };
            if self.normalize_mut_type(receiver) == MutType::constant() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Gives `mode`, which nothing decided, the value `default`.
    pub(super) fn default_mode(&mut self, mode: MutVar, default: MutVal) {
        for open in self.open_modes.clone() {
            if self.mut_unification_table.find(open.mode) == mode && !default.is_mutable() {
                self.defaulted_arguments
                    .insert((open.call_span, open.argument));
            }
        }
        self.mut_unification_table
            .unify_var_value(mode, Some(default))
            .expect("an unknown mutability takes any value");
    }

    /// Whether `mode` is the open mode of the receiver of an access, which the subscript decides
    /// and not the place.
    fn is_open_receiver(&mut self, mode: MutVar) -> bool {
        let root = self.mut_unification_table.find(mode);
        (0..self.open_modes.len()).any(|index| {
            let open = self.open_modes[index];
            open.receiver_of.is_some() && self.mut_unification_table.find(open.mode) == root
        })
    }

    /// Whether the argument that `ctx` tells of the call at `span` takes a value only because
    /// nothing decided its mode.
    fn is_by_default(&self, span: Location, ctx: MutabilityMustBeContext) -> bool {
        match ctx {
            MutabilityMustBeContext::FnTypeArg(argument) => {
                self.defaulted_arguments.contains(&(span, argument))
            }
            MutabilityMustBeContext::Value => false,
        }
    }

    /// Records that no mode is open any more.
    pub(super) fn forget_open_modes(&mut self) {
        self.open_modes.clear();
    }

    /// The kept inequalities, as the current roots of their greater and lesser sides.
    pub(super) fn mut_inequality_roots(&mut self) -> Vec<(MutVar, MutVar)> {
        let sides = self
            .mut_inequalities
            .iter()
            .map(|inequality| (inequality.current, inequality.target))
            .collect::<Vec<_>>();
        sides
            .into_iter()
            .map(|(current, target)| {
                (
                    self.mut_unification_table.find(current),
                    self.mut_unification_table.find(target),
                )
            })
            .collect()
    }

    /// The write-backs that wait: their mode and the two types that they would relate.
    pub(super) fn waiting_write_backs(&self) -> Vec<(MutVar, Type, Type)> {
        self.write_backs
            .iter()
            .map(|write_back| (write_back.mode, write_back.current, write_back.expected))
            .collect()
    }

    /// Ends the solving of modes, which are all known once types are published: no
    /// inequality can fail then, and the write-backs whose mode is by value hold nothing.
    pub(crate) fn close_modes(&mut self) {
        debug_assert!(
            self.by_mode.is_empty(),
            "a constraint still waits for a mode when solving ends"
        );
        debug_assert!(
            self.open_modes
                .iter()
                .all(|open| self.mut_unification_table.probe_value(open.mode).is_some()),
            "a mode is still open when solving ends"
        );
        self.mut_inequalities.clear();
        self.write_backs.clear();
        self.open_modes.clear();
    }

    /// Relates back the type of an argument that its callee can write: only a callee that can
    /// write needs it. While the mode of the parameter is not known, the relation waits.
    #[allow(clippy::too_many_arguments)]
    fn relate_write_back(
        &mut self,
        mode: MutType,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
        sub_or_same: SubOrSameType,
        active: &mut FxHashSet<(Type, Type, SubOrSameType)>,
    ) -> Result<(), InternalCompilationError> {
        match self.normalize_mut_type(mode) {
            MutType::Resolved(value) if value.is_mutable() => self.unify_sub_or_same_type(
                current,
                current_span,
                expected,
                expected_span,
                sub_or_same,
                active,
            ),
            MutType::Resolved(_) => Ok(()),
            MutType::Variable(mode) => {
                self.write_backs.push(WriteBack {
                    mode,
                    current,
                    current_span,
                    expected,
                    expected_span,
                    sub_or_same,
                });
                Ok(())
            }
        }
    }

    /// Applies the write-back relations whose mode became known, and returns whether any did.
    pub(super) fn release_write_backs(&mut self) -> Result<bool, InternalCompilationError> {
        if self.write_backs.is_empty() {
            return Ok(false);
        }
        let mut released = false;
        for write_back in mem::take(&mut self.write_backs) {
            match self.normalize_mut_type(MutType::Variable(write_back.mode)) {
                MutType::Variable(_) => self.write_backs.push(write_back),
                MutType::Resolved(value) => {
                    released = true;
                    if value.is_mutable() {
                        self.unify_sub_or_same_type(
                            write_back.current,
                            write_back.current_span,
                            write_back.expected,
                            write_back.expected_span,
                            write_back.sub_or_same,
                            &mut FxHashSet::default(),
                        )?;
                    }
                }
            }
        }
        Ok(released)
    }

    /// A fresh effect variable that solving may not constrain, standing for one fixed elsewhere.
    /// The variables that the written generic parameters currently stand for.
    pub(crate) fn declared_generic_roots(&mut self) -> Result<Vec<Type>, InternalCompilationError> {
        if self.declared_generics.is_empty() {
            return Ok(Vec::new());
        }
        let generics = self.declared_generics.clone();
        Ok(self
            .substitute_in_types(&generics)?
            .into_iter()
            .filter(|ty| ty.data().is_variable())
            .unique()
            .collect())
    }

    /// Whether `roots`, as given by [`Self::declared_generic_roots`], are still distinct variables
    /// and no subtype bound will restrict them to a shape.
    pub(crate) fn declared_generics_intact(
        &mut self,
        roots: &[Type],
    ) -> Result<bool, InternalCompilationError> {
        if roots.is_empty() {
            return Ok(true);
        }
        if InternalCompilationError::attempt(self.propagate_type_bounds())?.is_none() {
            return Ok(false);
        }
        let roots = self.substitute_in_types(roots)?;
        if !roots.iter().all(|ty| ty.data().is_variable()) || !roots.iter().all_unique() {
            return Ok(false);
        }
        let restricts = |generic: Type, other: Type| {
            roots.contains(&generic) && {
                let other = other.data();
                !other.is_variable() && !other.is_never()
            }
        };
        let bounds = self.bounds.relations().copied().collect::<Vec<_>>();
        for bound in bounds {
            let lower = self.substitute_in_type(bound.lower)?;
            let upper = self.substitute_in_type(bound.upper)?;
            if restricts(lower, upper) || restricts(upper, lower) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether solving has nothing left to do: no type is given any more.
    pub(crate) fn waits_ended(&self) -> bool {
        self.waits_ended
    }

    /// Whether inference may still make the inputs `first` and `second` of one trait the same,
    /// so that two requirements become one application: they unify without making one of the
    /// written generics `chosen` another type. Nothing is kept of the attempt.
    ///
    /// Until it cannot, what the two state together is not known: the bounds that they give to
    /// an output effect would combine.
    pub(crate) fn could_become_same_inputs(
        &mut self,
        first: &[Type],
        second: &[Type],
        chosen: &[Type],
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        let mut trial = self.speculate();
        Ok(trial.try_unify_same_types(first.iter().zip(second), span)?
            && trial.roots_still_distinct_variables(chosen)?)
    }

    /// Make each of `pairs` the same type, and tell whether they all could be: it stops at the
    /// first that cannot, with those before it made the same, for a trial that the caller
    /// rolls back.
    pub(crate) fn try_unify_same_types<'a>(
        &mut self,
        pairs: impl IntoIterator<Item = (&'a Type, &'a Type)>,
        span: Location,
    ) -> Result<bool, InternalCompilationError> {
        for (left, right) in pairs {
            let unified = self.unify_same_type(*left, span, *right, span);
            if InternalCompilationError::attempt(unified)?.is_none() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The written requirements, the given ones first, then those that they imply.
    pub(crate) fn contract_requirements(&self) -> Vec<PubTypeConstraint> {
        self.contract_requirements_of(None)
    }

    /// The requirements of the contract of the function `reader`, see
    /// [`Self::contract_requirements`]: all of them for no function, as where the functions
    /// being inferred share one contract. In a recursive group, each function has its
    /// contract: another function states its requirements in its own terms, also where the
    /// types of both are one while the group is inferred.
    pub(crate) fn contract_requirements_of(
        &self,
        reader: Option<LocalFunctionId>,
    ) -> Vec<PubTypeConstraint> {
        self.contract_entries()
            .filter(|(function, _)| reader.is_none() || function.is_none() || *function == reader)
            .map(|(_, requirement)| requirement.clone())
            .collect()
    }

    /// Each requirement of the contract, in the order of [`Self::contract_requirements`], with
    /// the function whose contract it is of, if functions have theirs.
    fn contract_entries(
        &self,
    ) -> impl Iterator<Item = (Option<LocalFunctionId>, &PubTypeConstraint)> {
        let held = self
            .given_constraints
            .iter()
            .chain(&self.derived_constraints)
            .chain(&self.contract_constraints)
            .map(|requirement| (None, requirement));
        let published = self
            .published_contract
            .iter()
            .flat_map(|(function, contract)| contract.iter().map(|stated| (*function, stated)));
        held.chain(published)
    }

    /// The variables that applying an implementation to an application of `input_tys` must not
    /// narrow: those of the application's inputs, and those of the contract, as inference has
    /// them now.
    pub(crate) fn applying_protected_roots(
        &mut self,
        input_tys: &[Type],
    ) -> Result<Vec<Type>, InternalCompilationError> {
        let mut roots = input_tys
            .iter()
            .flat_map(|ty| ty.inner_ty_vars())
            .map(Type::variable)
            .collect::<Vec<_>>();
        let contract = self.contract_requirements();
        for constraint in self.substitute_in_constraints(&contract)? {
            roots.extend(constraint.inner_ty_vars().into_iter().map(Type::variable));
        }
        self.variable_roots(roots)
    }

    /// Those of `tys` that are still variables as inference has them now, each once.
    pub(crate) fn variable_roots(
        &mut self,
        tys: impl IntoIterator<Item = Type>,
    ) -> Result<Vec<Type>, InternalCompilationError> {
        let tys = tys.into_iter().collect::<Vec<_>>();
        Ok(self
            .substitute_in_types(&tys)?
            .into_iter()
            .filter(|ty| ty.data().is_variable())
            .unique()
            .collect())
    }

    /// Whether `roots`, distinct variables when they were taken, still are.
    pub(crate) fn roots_still_distinct_variables(
        &mut self,
        roots: &[Type],
    ) -> Result<bool, InternalCompilationError> {
        let roots = self.substitute_in_types(roots)?;
        Ok(roots.iter().all(|ty| ty.data().is_variable()) && roots.iter().all_unique())
    }

    /// Whether `effects` mention a written effect generic, which the callers choose.
    pub(crate) fn effects_mention_written_generics(&mut self, effects: &[&EffType]) -> bool {
        let mut vars = FxHashSet::default();
        for eff in effects {
            self.substitute_in_effect_type(eff)
                .fill_with_inner_effect_vars(&mut vars);
        }
        vars.into_iter()
            .any(|var| self.effects.rigid_name(var).is_some())
    }

    /// The effect variables of `tys` that what the current trial still states can change. The types are read as they are bound: the effects
    /// that they hold are those that were related, not what these are solved to.
    pub(crate) fn open_effect_vars_in_trial(
        &mut self,
        tys: &[Type],
    ) -> Result<FxHashSet<EffectVar>, InternalCompilationError> {
        let mut vars = FxHashSet::default();
        for ty in self.substitute_type_variables_in_types(tys)? {
            ty.fill_with_inner_effect_vars(&mut vars);
        }
        vars.retain(|var| self.effects.is_open_in_trial(*var));
        Ok(vars)
    }

    /// The types `tys` in the one form of those that inference knows to be the same, effects
    /// included, see [`EffectSolver::read_fully`].
    ///
    /// The inputs of an application identify it in this form: what is one application has one set of
    /// outputs, however its inputs are written.
    pub(crate) fn identify_types(
        &mut self,
        tys: &[Type],
    ) -> Result<Vec<Type>, InternalCompilationError> {
        let tys = self.normalize_types(tys)?;
        if tys.iter().all(|ty| ty.inner_effect_vars().is_empty()) {
            return Ok(tys);
        }
        Ok(instantiate_types(
            &tys,
            &mut FullReadingMapper(&mut self.effects),
        ))
    }

    /// The types `tys` with their rows in a short form, for a message: that of
    /// [`Self::identify_types`] names all that is within them.
    fn shorten_types(&mut self, tys: &[Type]) -> Vec<Type> {
        instantiate_types(tys, &mut ShortReadingMapper(&mut self.effects))
    }

    /// Whether one of `requirements` is of the application that `constraint` is of.
    pub(crate) fn states_same_application(
        &mut self,
        requirements: &[PubTypeConstraint],
        constraint: &PubTypeConstraint,
    ) -> Result<bool, InternalCompilationError> {
        let Some((_, trait_id, inputs, ..)) = constraint.as_have_trait() else {
            return Ok(false);
        };
        let identity = self.identify_types(inputs)?;
        for requirement in requirements {
            if let Some((_, other, inputs, ..)) = requirement.as_have_trait()
                && other == trait_id
                && self.identify_types(inputs)? == identity
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The pairs of `applications` that are equal, by their indices: the first of several equal
    /// ones, and each other. All are read in one state.
    fn equal_applications(
        &mut self,
        applications: &[Application],
    ) -> Result<Vec<(usize, usize)>, InternalCompilationError> {
        // Equal ones are equal without their effects, which is quicker to tell.
        let mut similar = FxHashMap::<_, Vec<usize>>::default();
        for (index, application) in applications.iter().enumerate() {
            let inputs = self
                .normalize_types(&application.inputs)
                .map_err(|error| error.locate_limit(application.span))?;
            let erased = instantiate_types(&inputs, &mut EffectErasingMapper);
            let key = (application.trait_id, application.function, erased);
            similar.entry(key).or_default().push(index);
        }
        let mut equal = Vec::new();
        for indices in similar.into_values().filter(|indices| indices.len() > 1) {
            let mut first_of = FxHashMap::default();
            for index in indices {
                match first_of.entry(self.identify_types(&applications[index].inputs)?) {
                    Entry::Occupied(first) => equal.push((*first.get(), index)),
                    Entry::Vacant(entry) => {
                        entry.insert(index);
                    }
                }
            }
        }
        equal.sort_by_key(|(_, index)| *index);
        Ok(equal)
    }

    /// Give equal ones of `applications` equal output types, as the outputs of a trait are a
    /// function of its inputs, until that makes no other ones equal. Returns the distinct ones.
    fn equate_outputs(
        &mut self,
        mut applications: Vec<Application>,
    ) -> Result<Vec<Application>, InternalCompilationError> {
        loop {
            let equal = self.equal_applications(&applications)?;
            if equal.is_empty() {
                return Ok(applications);
            }
            self.equate_outputs_of(&mut applications, &equal)?;
        }
    }

    /// Give the pairs `equal` of `applications` equal output types, and keep the first of each.
    fn equate_outputs_of(
        &mut self,
        applications: &mut Vec<Application>,
        equal: &[(usize, usize)],
    ) -> Result<(), InternalCompilationError> {
        for (first, other) in equal {
            let (first, other) = (&applications[*first], &applications[*other]);
            assert_eq!(first.outputs.len(), other.outputs.len());
            for (expected, actual) in first.outputs.iter().zip(&other.outputs) {
                self.unify_same_type(*actual, other.span, *expected, first.span)?;
            }
        }
        remove_equal(applications, equal);
        Ok(())
    }

    /// Relate the output types of `applications`: those of equal ones are equal, and those of
    /// ones that differ only by effects have the same structure, see
    /// [`Self::unify_same_structures`]. Either can make others equal, so this repeats until none is.
    fn relate_outputs(
        &mut self,
        mut applications: Vec<Application>,
    ) -> Result<(), InternalCompilationError> {
        loop {
            applications = self.equate_outputs(applications)?;
            self.unify_same_structures(&applications)?;
            if !self.have_some_become_one(&applications)? {
                return Ok(());
            }
        }
    }

    /// Relate the output types of the applications that `stated` states, as far as the structures of
    /// their inputs tell, if they can be: else returns false, and what was related so far stays.
    /// Those of the same structure have outputs of one structure, and equal ones if that structure
    /// has no place for an effect: if it has, they can differ by effects, and so can their outputs.
    pub(crate) fn try_relate_output_structures<'a>(
        &mut self,
        stated: impl Iterator<Item = &'a PubTypeConstraint>,
    ) -> Result<bool, InternalCompilationError> {
        let applications = stated.filter_map(|stated| Application::stated_by(stated, None));
        let related = self.relate_output_structures(applications.collect());
        Ok(InternalCompilationError::attempt(related)?.is_some())
    }

    fn relate_output_structures(
        &mut self,
        mut applications: Vec<Application>,
    ) -> Result<(), InternalCompilationError> {
        let mut are_structures_related = false;
        loop {
            // Each step can give an input a place for an effect, so they are split again after it.
            let (with_effects, mut without) = self.split_by_effect_places(applications)?;
            let equal = self.equal_applications(&without)?;
            if equal.is_empty() && are_structures_related {
                return Ok(());
            }
            self.equate_outputs_of(&mut without, &equal)?;
            applications = without;
            applications.extend(with_effects);
            are_structures_related = equal.is_empty();
            if are_structures_related {
                self.unify_same_structures(&applications)?;
            }
        }
    }

    /// Those of `applications` whose inputs have a place for an effect, and the others.
    fn split_by_effect_places(
        &mut self,
        applications: Vec<Application>,
    ) -> Result<(Vec<Application>, Vec<Application>), InternalCompilationError> {
        let (mut with, mut without) = (Vec::new(), Vec::new());
        for application in applications {
            let inputs = self.normalize_types(&application.inputs)?;
            if have_effect_places(&inputs) {
                with.push(application);
            } else {
                without.push(application);
            }
        }
        Ok((with, without))
    }

    /// The distinct applications that `stated` and the calls of the code state, see
    /// [`Self::have_some_become_one`].
    pub(super) fn distinct_applications<'a>(
        &mut self,
        stated: impl IntoIterator<Item = &'a PubTypeConstraint>,
    ) -> Result<Vec<Application>, InternalCompilationError> {
        let mut applications = Vec::new();
        for constraint in stated {
            applications.extend(Application::stated_by(constraint, None));
        }
        for constraint in &self.implied_types {
            applications.extend(Application::stated_by(constraint, None));
        }
        let equal = self.equal_applications(&applications)?;
        remove_equal(&mut applications, &equal);
        Ok(applications)
    }

    /// The functions that `constraint` is of in a pass for `owner`: a shared requirement contributes
    /// to each of its functions, and one with no owner belongs to the function of the pass, if it
    /// has one.
    fn owners_in_pass(
        &self,
        constraint: &PubTypeConstraint,
        owner: Option<LocalFunctionId>,
    ) -> Vec<Option<LocalFunctionId>> {
        match (owner, self.evidence_uses.owners(constraint.origin())) {
            (Some(owner), owners) if owners == [None] => vec![Some(owner)],
            (_, owners) => owners,
        }
    }

    /// As [`Self::owners_in_pass`], if each function has its own applications.
    fn functions_of_pass(
        &self,
        constraint: &PubTypeConstraint,
        owner: Option<LocalFunctionId>,
    ) -> Vec<Option<LocalFunctionId>> {
        if self.applications_per_function {
            self.owners_in_pass(constraint, owner)
        } else {
            vec![None]
        }
    }

    /// Whether `slot`, as inference knows it now, is one of `taken`. What was learned since they were
    /// taken may identify their inputs by more.
    fn is_taken(
        &mut self,
        taken: &[EffectSlot],
        slot: &EffectSlot,
    ) -> Result<bool, InternalCompilationError> {
        let (trait_id, inputs, index, function) = slot;
        for (other, other_inputs, other_index, other_function) in taken {
            if (other, other_index, other_function) == (trait_id, index, function)
                && self.identify_types(other_inputs)? == *inputs
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether some of `applications`, which were distinct, are now one: then what they state of
    /// their outputs is to be put together. That they are can be learned without any change to how
    /// a constraint is written. Equal ones stay equal, so this ends.
    pub(super) fn have_some_become_one(
        &mut self,
        applications: &[Application],
    ) -> Result<bool, InternalCompilationError> {
        Ok(!self.equal_applications(applications)?.is_empty())
    }

    /// As [`Self::identify_types`], for an effect.
    pub(crate) fn identify_effect(&mut self, effect: &EffType) -> EffType {
        self.effects.read_fully(effect)
    }

    /// Whether the types of `a` and of `b` are the same in the current trial, effects included, or
    /// `None` if it does not know. It can know it of effects that no row says, see
    /// [`super::effect_trials`].
    pub(crate) fn are_same_types_in_trial(
        &mut self,
        a: &[Type],
        b: &[Type],
        span: Location,
    ) -> Result<Option<bool>, InternalCompilationError> {
        let (a, b) = (self.normalize_types(a)?, self.normalize_types(b)?);
        if a == b {
            return Ok(Some(true));
        }
        let erase = |tys: &[Type]| instantiate_types(tys, &mut EffectErasingMapper);
        if erase(&a) != erase(&b) {
            return Ok(Some(false));
        }
        // What relating them would state is the question.
        let mut trial = self.speculate();
        let first = trial.effects.next_trial_inclusion();
        if !trial.try_unify_same_types(a.iter().zip(&b), span)? {
            return Ok(Some(false));
        }
        let asked = trial.effects.take_trial_inclusions_from(first);
        Ok(trial.effects.holds_in_trial(&asked))
    }

    /// What the current trial states of effects.
    pub(crate) fn effects_stated_in_trial(&self) -> Vec<TrialInclusion> {
        self.effects.trial_inclusions().to_vec()
    }

    /// Fix the effect variables `vars` in a trial, see [`EffectSolver::fix_in_trial`].
    pub(crate) fn fix_effects_in_trial(&mut self, vars: FxHashSet<EffectVar>) {
        self.effects.fix_in_trial(vars);
    }

    /// `tys` with their effects as the current trial reads them, and whether it knows them all. One
    /// that it does not know stays as it is stated.
    pub(crate) fn read_types_in_trial(
        &mut self,
        tys: &[Type],
    ) -> Result<(Vec<Type>, bool), InternalCompilationError> {
        let tys = self.substitute_type_variables_in_types(tys)?;
        let mut reader = TrialReadingMapper {
            effects: &mut self.effects,
            is_known: true,
        };
        let read = instantiate_types(&tys, &mut reader);
        let is_known = reader.is_known;
        Ok((self.normalize_types(&read)?, is_known))
    }

    /// Set which effect relations are made, and return which were before.
    pub(crate) fn set_effect_relating(&mut self, relating: EffectRelating) -> EffectRelating {
        self.effects.set_relating(relating)
    }

    pub(crate) fn fresh_rigid_effect_var(&mut self) -> EffectVar {
        self.effects.fresh_rigid_var(None)
    }

    pub(crate) fn fresh_effect_var_subst(&mut self, count: u32) -> EffectsInstSubst {
        (0..count)
            .map(|old_var| {
                (
                    EffectVar::new(old_var),
                    EffType::single_variable(self.fresh_effect_var()),
                )
            })
            .collect()
    }

    /// Start speculating on this inference, see `Speculation`.
    pub(crate) fn speculate(&mut self) -> Speculation<'_, Self> {
        Speculation::new(self)
    }

    pub(crate) fn snapshot(&mut self) -> UnifiedTypeInferenceSnapshot {
        UnifiedTypeInferenceSnapshot {
            mut_inequalities: self.mut_inequalities.clone(),
            write_backs: self.write_backs.clone(),
            by_mode: self.by_mode.clone(),
            field_sites_len: self.field_sites.len(),
            bounds: self.bounds.clone(),
            bottom_sources: self.bottom_sources.clone(),
            evidence_uses: self.evidence_uses.clone(),
            ty_unification_table: self.ty_unification_table.snapshot(),
            mut_unification_table: self.mut_unification_table.snapshot(),
            effects: self.effects.snapshot(),
            remaining_ty_constraints: self.remaining_ty_constraints.snapshot(),
            obligations_len: self.obligations.len(),
            expanded_value_applications_len: self.expanded_value_applications.len(),
            field_references_len: self.field_references.len(),
            first_new_field_use: self.field_uses.next_id(),
            field_answers_len: self.field_answers.len(),
            applied_impls_len: self.applied_impls.len(),
            stated_by_code_len: self.stated_by_code.len(),
            implied_types_len: self.implied_types.len(),
            trial_partners_len: self.trial_partners.len(),
        }
    }

    pub(crate) fn rollback_to(&mut self, snapshot: UnifiedTypeInferenceSnapshot) {
        self.mut_inequalities = snapshot.mut_inequalities;
        self.write_backs = snapshot.write_backs;
        self.by_mode = snapshot.by_mode;
        self.field_sites.truncate(snapshot.field_sites_len);
        self.bounds = snapshot.bounds;
        self.bottom_sources = snapshot.bottom_sources;
        self.evidence_uses = snapshot.evidence_uses;
        self.ty_unification_table
            .rollback_to(snapshot.ty_unification_table);
        self.mut_unification_table
            .rollback_to(snapshot.mut_unification_table);
        self.effects.rollback_to(snapshot.effects);
        self.remaining_ty_constraints
            .rollback_to(snapshot.remaining_ty_constraints);
        self.obligations.truncate(snapshot.obligations_len);
        self.expanded_value_applications
            .truncate(snapshot.expanded_value_applications_len);
        self.trial_partners.truncate(snapshot.trial_partners_len);
        self.field_references
            .truncate(snapshot.field_references_len);
        self.field_uses.truncate(snapshot.first_new_field_use);
        self.field_answers.truncate(snapshot.field_answers_len);
        self.applied_impls.truncate(snapshot.applied_impls_len);
        self.implied_types.truncate(snapshot.implied_types_len);
        self.stated_by_code.truncate(snapshot.stated_by_code_len);
        self.stated_at = None;
    }

    /// Keep the changes since `snapshot`, which a snapshot further out can still undo.
    pub(crate) fn commit(&mut self, snapshot: UnifiedTypeInferenceSnapshot) {
        self.ty_unification_table
            .commit(snapshot.ty_unification_table);
        self.mut_unification_table
            .commit(snapshot.mut_unification_table);
        self.effects.commit(snapshot.effects);
    }

    /// The snapshots of the unification tables not yet rolled back or committed.
    #[cfg(test)]
    pub(crate) fn open_snapshots(&self) -> usize {
        self.ty_unification_table.open_snapshots()
            + self.mut_unification_table.open_snapshots()
            + self.effects.open_snapshots()
    }

    pub fn unify_type_inference(
        ty_inf: TypeInference,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Self, InternalCompilationError> {
        let TypeInference {
            given_constraints,
            own_impls,
            derived_constraints,
            contract_constraints,
            published_contract,
            implied_outputs,
            declared_generics,
            determined_generics,
            written_generics,
            evidence_uses,
            ty_unification_table,
            ty_constraints,
            mut_unification_table,
            mut_constraints,
            ty_coverage_constraints,
            variant_matches,
            indices,
            field_calls,
            mut effects,
            applications_per_function,
            group_subscripts,
            open_modes,
            ..
        } = ty_inf;
        let effect_constraints = effects.drain_constraints();
        let mut unified_ty_inf = UnifiedTypeInference {
            field_calls,
            variant_matches,
            trial_partners: Vec::new(),
            trial_instance: None,
            selection_stats: SelectionStats::default(),
            constraints_normalized_at: None,
            checked_bounds: FxHashSet::default(),
            bounds: TypeBounds::default(),
            bottom_sources: FxHashMap::default(),
            publication_inputs: Vec::new(),
            ty_coverage_constraints,
            given_constraints,
            own_impls,
            derived_constraints,
            contract_constraints,
            published_contract,
            declared_generics,
            determined_generics,
            determined_by: Vec::new(),
            applied_impls: IndexSet::default(),
            waits_ended: false,
            waited: false,
            stated_by_code: StatedByCode::default(),
            implied_types: Vec::new(),
            group_bounds: FxHashMap::default(),
            stated_at: None,
            written_generics,
            evidence_uses,
            ty_unification_table: ty_unification_table.into(),
            remaining_ty_constraints: RevisionedConstraints::default(),
            derived_value_applications: Vec::new(),
            mut_unification_table: mut_unification_table.into(),
            mut_inequalities: vec![],
            open_modes,
            write_backs: vec![],
            by_mode: vec![],
            defaulted_arguments: FxHashSet::default(),
            effects,
            obligations: vec![],
            expanded_value_applications: vec![],
            applications_per_function,
            effects_taking: applications_per_function.then(Vec::new),
            answered_applications: 0,
            group_subscripts,
            field_sites: vec![],
            field_references: vec![],
            field_uses: IdVec::new(),
            field_answers: vec![],
        };
        unified_ty_inf.determined_by = unified_ty_inf
            .determined_generics
            .iter()
            .map(|generic| {
                let generic = generic.data().as_variable().copied();
                let in_output = |output_tys: &[Type]| {
                    output_tys
                        .iter()
                        .flat_map(|ty| ty.inner_ty_vars())
                        .any(|var| Some(var) == generic)
                };
                unified_ty_inf
                    .contract_entries()
                    .filter_map(|(_, requirement)| match requirement {
                        PubTypeConstraint::HaveTrait {
                            trait_id,
                            input_tys,
                            output_tys,
                            ..
                        } if in_output(output_tys) => Some((*trait_id, input_tys.clone())),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        // Keep source/inference order stable. Constraint equality deliberately ignores spans, so
        // iterating a hash set here made the diagnostic span and dictionary order depend on the
        // process-local identities assigned by the type interner.
        let mut remaining_constraints = Vec::new();
        // Case-qualified payload layouts and storages are evidence obligations with no outputs,
        // so they cannot improve inference. Normalize them once after the semantic fixed point
        // instead of revisiting potentially large recursive `Value<B>` applications on every pass.
        let mut variant_layout_constraints = Vec::new();

        // First, resolve the explicit mutability constraints, which solving types reads, saving
        // the first error and continuing. Later phases rely on mutability, so that error is
        // reported before them.
        let mut mutability_error = None;
        for constraint in mut_constraints {
            use MutConstraint::*;
            let result = match constraint {
                SameMut {
                    current,
                    current_span,
                    expected,
                    expected_span,
                } => unified_ty_inf.unify_mut_must_be_at_least_or_equal(
                    current,
                    current_span,
                    expected,
                    expected_span,
                    MutabilityMustBeContext::Value,
                    SubOrSameType::SameTypeWithSubEffects,
                ),
                MutBeAtLeast {
                    current,
                    current_span,
                    target,
                    reason_span,
                } => unified_ty_inf.unify_mut_must_be_at_least_or_equal(
                    current,
                    current_span,
                    target,
                    reason_span,
                    MutabilityMustBeContext::Value,
                    SubOrSameType::SubType,
                ),
            };
            if let Err(error) = result {
                mutability_error.get_or_insert(error);
            }
        }
        if let Err(error) = unified_ty_inf.settle_explicit_mutability() {
            mutability_error.get_or_insert(error);
        }
        // A constraint that depends on a mode takes the form that the mode tells, or waits.
        let ty_constraints = ty_constraints
            .into_iter()
            .filter_map(|constraint| unified_ty_inf.settle_by_mode(constraint))
            .collect::<Vec<_>>();
        // Before any requirement is merged with another: each has the function that made it.
        for constraint in implied_outputs {
            unified_ty_inf.record_implied(constraint);
        }
        for constraint in &ty_constraints {
            if let TypeConstraint::Pub(constraint) = constraint {
                unified_ty_inf.record_field_site(constraint);
                unified_ty_inf.record_stated(constraint);
            }
        }

        // Then, solve the types. If that succeeds or reports a mutability error, the saved one
        // takes precedence; any other error is reported.
        let solved = (|| -> Result<Vec<PubTypeConstraint>, InternalCompilationError> {
            // Equality and directional constraints share generation, but unknown
            // subtype endpoints remain in the bounds graph until selection.
            for constraint in ty_constraints {
                match constraint {
                    TypeConstraint::Pub(cst) => {
                        if matches!(
                            cst,
                            PubTypeConstraint::VariantPayloadLayout { .. }
                                | PubTypeConstraint::VariantPayloadStorage { .. }
                        ) {
                            variant_layout_constraints.push(cst);
                        } else {
                            remaining_constraints.push(cst);
                        }
                    }
                    constraint => unified_ty_inf.unify_type_relation(constraint)?,
                }
            }
            while unified_ty_inf.release_write_backs()? {}
            unified_ty_inf.propagate_type_bounds()?;

            // Then, solve all effect equalities.
            for constraint in effect_constraints {
                use EffectConstraint::*;
                match constraint {
                    SameEffect {
                        current,
                        current_span,
                        expected,
                        expected_span,
                    } => unified_ty_inf.unify_same_effect(
                        &current,
                        current_span,
                        &expected,
                        expected_span,
                    )?,
                }
            }

            // Bounds and public constraints share one fixed point. Trait outputs
            // remain blockers until that pass has either resolved or deferred them.
            unified_ty_inf
                .remaining_ty_constraints
                .replace(remaining_constraints);
            unified_ty_inf.resolve_remaining_constraints_to_fixed_point(trait_solver, arena)?;
            let mut remaining_constraints = unified_ty_inf.remaining_ty_constraints.take();

            if !variant_layout_constraints.is_empty() {
                unified_ty_inf
                    .substitute_in_constraints_in_place(&mut variant_layout_constraints)?;
                for constraint in variant_layout_constraints {
                    let kept = match &constraint {
                        PubTypeConstraint::VariantPayloadLayout {
                            payload_ty,
                            payload_span,
                            ..
                        } => (!type_has_static_layout(
                            *payload_ty,
                            payload_span.use_site,
                            trait_solver,
                        ))
                        .then_some(constraint),
                        PubTypeConstraint::VariantPayloadStorage { .. } => unified_ty_inf
                            .normalize_variant_payload_storage(&constraint, trait_solver)?,
                        _ => unreachable!("only variant layout and storage evidence is deferred"),
                    };
                    remaining_constraints.extend(kept);
                }
                unified_ty_inf.deduplicate_constraints_in_place(&mut remaining_constraints);
            }

            // Create minimalist types for orphan variant constraints.
            // FIXME: something is missing here
            // remaining_constraints = unified_ty_inf.simplify_variant_constraints(remaining_constraints);

            // Effects that several variables could take are left open: what is learned later may
            // decide them.
            unified_ty_inf.effects.settle_disjunctions()?;
            Ok(remaining_constraints)
        })();
        let remaining_constraints = match (solved, mutability_error) {
            (Err(error), Some(mutability_error))
                if matches!(*error, CompilationErrorImpl::MutabilityMustBe { .. }) =>
            {
                return Err(unified_ty_inf.name_error(mutability_error));
            }
            (Err(error), _) | (Ok(_), Some(error)) => {
                let error = unified_ty_inf
                    .missing_match_variants(&error, trait_solver)
                    .or_else(|| invalid_index_receiver(&error, &indices))
                    .or_else(|| FieldCall::refine(&error, &unified_ty_inf.field_calls))
                    .unwrap_or(error);
                return Err(unified_ty_inf.name_error(error));
            }
            (Ok(remaining_constraints), None) => remaining_constraints,
        };

        // FIXME: think whether we should have an intermediate struct without the remaining_constraints in it.
        unified_ty_inf
            .remaining_ty_constraints
            .replace(remaining_constraints);
        Ok(unified_ty_inf)
    }

    /// A closed match infers its input from the arms. Only refine a failed
    /// relation when the arms form a strict subset of the actual tags.
    /// As in unification, compare tags before checking payloads.
    pub(crate) fn missing_match_variants(
        &mut self,
        error: &InternalCompilationError,
        env: &impl TypeDefEnv,
    ) -> Option<InternalCompilationError> {
        let CompilationErrorImpl::TypeMismatch {
            current_ty,
            expected_ty,
            expected_span,
            ..
        } = &**error
        else {
            return None;
        };
        let site = *self
            .variant_matches
            .iter()
            .find(|m| m.alternatives_span == *expected_span)?;
        // A nested payload mismatch can have the very same source spans.
        if self.normalize_type(*expected_ty).ok()? != self.normalize_type(site.variant_ty).ok()? {
            return None;
        }
        let condition = self.normalize_type(site.condition_ty).ok()?;
        // Lowering can omit uninhabited cases only when the enum is
        // already known there. Solving can reveal its name later.
        let can_omit = site.condition_ty.data().is_named();
        let mut covered = expected_ty
            .data()
            .as_variant()?
            .iter()
            .map(|(tag, _)| *tag)
            .collect::<FxHashSet<_>>();
        let actual = current_ty.data().as_variant()?.clone();
        let mut missing = Vec::new();
        for (tag, payload) in actual {
            if !covered.remove(&tag) && !(can_omit && is_definitely_uninhabited(payload, env)) {
                missing.push(tag);
            }
        }
        // An unknown tag needs the original type mismatch, even if a tag is also missing.
        if missing.is_empty() || !covered.is_empty() {
            return None;
        }
        let ty = if condition.data().is_named() {
            condition
        } else {
            *current_ty
        };
        Some(internal_compilation_error!(MissingMatchVariants {
            span: site.match_span,
            ty,
            missing
        }))
    }

    /// Coverage needs the selected scrutinee type, including upper-only bounds
    /// such as a generic input matched against boolean literals. Keep these
    /// immutable checks until publication has resolved those bounds.
    pub(super) fn validate_type_coverage(&mut self) -> Result<(), InternalCompilationError> {
        for (span, ty, values) in self.ty_coverage_constraints.clone() {
            let ty = self.normalize_type(ty)?;
            let all_values = ty.data().all_values().ok_or_else(|| {
                internal_compilation_error!(TypeValuesCannotBeEnumerated { span, ty })
            })?;
            let mut uncovered = all_values.iter().filter(|value| !values.contains(value));
            if let Some(value) = uncovered.next() {
                return Err(internal_compilation_error!(NonExhaustivePattern {
                    span,
                    ty,
                    missing: value.format_with(&ty).to_string(),
                    has_more: uncovered.next().is_some(),
                }));
            }
        }
        Ok(())
    }

    /// Solve a type relation, a constraint other than a public one.
    fn unify_type_relation(
        &mut self,
        constraint: TypeConstraint,
    ) -> Result<(), InternalCompilationError> {
        use TypeConstraint::*;
        match constraint {
            SameType {
                current,
                current_span,
                expected,
                expected_span,
            } => self.unify_sub_or_same_type(
                current,
                current_span,
                expected,
                expected_span,
                SubOrSameType::SameType,
                &mut FxHashSet::default(),
            ),
            SameTypeWithSubEffects {
                current,
                current_span,
                expected,
                expected_span,
            } => self.unify_same_type_with_sub_effects(
                current,
                current_span,
                expected,
                expected_span,
            ),
            SubType {
                current,
                current_span,
                expected,
                expected_span,
            } => self.unify_sub_type(current, current_span, expected, expected_span),
            Pub(_) => unreachable!("public constraints are solved later"),
            ByMode { .. } => unreachable!("a constraint that depends on a mode is settled first"),
            Fail(error) => Err(error),
        }
    }

    /// The form of `constraint` that holds: itself, unless it depends on a mode. If that mode
    /// is not known yet, the constraint waits for it and nothing is returned.
    fn settle_by_mode(&mut self, constraint: TypeConstraint) -> Option<TypeConstraint> {
        let TypeConstraint::ByMode {
            mode,
            by_value,
            mutable,
        } = constraint
        else {
            return Some(constraint);
        };
        match self.normalize_mut_type(mode) {
            MutType::Resolved(value) if value.is_mutable() => self.settle_by_mode(*mutable),
            MutType::Resolved(_) => self.settle_by_mode(*by_value),
            MutType::Variable(mode) => {
                self.by_mode.push(ByMode {
                    mode,
                    by_value: *by_value,
                    mutable: *mutable,
                });
                None
            }
        }
    }

    /// Records the access that made `constraint`, if it is a requirement on a field and
    /// subscripts of the group are being inferred.
    fn record_field_site(&mut self, constraint: &PubTypeConstraint) {
        if self.group_subscripts.is_empty() {
            return;
        }
        let PubTypeConstraint::ProjectionSubscriptIs {
            origin,
            field_span,
            subscript_ty,
            ..
        } = constraint
        else {
            return;
        };
        if origin.obligation().is_none() {
            return;
        }
        let owner = self
            .evidence_uses
            .owners(*origin)
            .into_iter()
            .flatten()
            .next();
        self.field_sites.push(FieldSite {
            origin: *origin,
            owner,
            span: field_span.use_site,
            mutable: subscript_ty.mut_member.is_some(),
        });
    }

    /// Applies the constraints whose mode became known, and returns whether any did.
    pub(super) fn release_by_mode(&mut self) -> Result<bool, InternalCompilationError> {
        if self.by_mode.is_empty() {
            return Ok(false);
        }
        let mut released = false;
        for waiting in mem::take(&mut self.by_mode) {
            let constraint = TypeConstraint::ByMode {
                mode: MutType::Variable(waiting.mode),
                by_value: Box::new(waiting.by_value),
                mutable: Box::new(waiting.mutable),
            };
            let Some(constraint) = self.settle_by_mode(constraint) else {
                continue;
            };
            released = true;
            match constraint {
                TypeConstraint::Pub(constraint) => {
                    self.record_field_site(&constraint);
                    self.record_stated(&constraint);
                    let stated = self.stated_rows(&constraint);
                    if let Some(existing) = self.remaining_ty_constraints.iter().find(|existing| {
                        **existing == constraint && self.stated_rows(existing) == stated
                    }) {
                        self.evidence_uses
                            .merge(existing.origin(), constraint.origin());
                    } else {
                        self.remaining_ty_constraints.push(constraint);
                    }
                }
                constraint => self.unify_type_relation(constraint)?,
            }
        }
        Ok(released)
    }

    /// The modes that constraints wait for, each with what its constraint relates once the
    /// mode is known: types, and the requirements among its forms.
    pub(super) fn constraints_waiting_for_modes(
        &self,
    ) -> Vec<(MutVar, Vec<Type>, Vec<PubTypeConstraint>)> {
        fn collect(
            constraint: &TypeConstraint,
            tys: &mut Vec<Type>,
            requirements: &mut Vec<PubTypeConstraint>,
        ) {
            use TypeConstraint::*;
            match constraint {
                SameType {
                    current, expected, ..
                }
                | SameTypeWithSubEffects {
                    current, expected, ..
                }
                | SubType {
                    current, expected, ..
                } => tys.extend([*current, *expected]),
                Pub(constraint) => requirements.push(constraint.clone()),
                ByMode {
                    by_value, mutable, ..
                } => {
                    collect(by_value, tys, requirements);
                    collect(mutable, tys, requirements);
                }
                Fail(_) => {}
            }
        }
        self.by_mode
            .iter()
            .map(|waiting| {
                let mut tys = Vec::new();
                let mut requirements = Vec::new();
                collect(&waiting.by_value, &mut tys, &mut requirements);
                collect(&waiting.mutable, &mut tys, &mut requirements);
                (waiting.mode, tys, requirements)
            })
            .collect()
    }

    /// The requirements that wait for a mode, each as the form that it takes if its mode is by
    /// value: its other form relates the same types.
    pub(super) fn requirements_waiting_for_modes(
        &mut self,
    ) -> Result<Vec<(MutVar, PubTypeConstraint)>, InternalCompilationError> {
        let waiting = self
            .by_mode
            .iter()
            .filter_map(|waiting| match &waiting.by_value {
                TypeConstraint::Pub(constraint) => Some((waiting.mode, constraint.clone())),
                _ => None,
            })
            .collect::<Vec<_>>();
        waiting
            .into_iter()
            .map(|(mode, constraint)| Ok((mode, self.substitute_in_constraint(&constraint)?)))
            .collect()
    }

    pub fn unify_sub_type(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_sub_or_same_type(
            current,
            current_span,
            expected,
            expected_span,
            SubOrSameType::SubType,
            &mut FxHashSet::default(),
        )
    }

    pub(crate) fn unify_same_type(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_sub_or_same_type(
            current,
            current_span,
            expected,
            expected_span,
            SubOrSameType::SameType,
            &mut FxHashSet::default(),
        )
    }

    pub fn unify_same_type_with_sub_effects(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_sub_or_same_type(
            current,
            current_span,
            expected,
            expected_span,
            SubOrSameType::SameTypeWithSubEffects,
            &mut FxHashSet::default(),
        )
    }

    /// Whether `current` relates to `expected` by `relation` for every instantiation of their
    /// unknowns that satisfies the relations `assumed`. Each unknown becomes a variable of a fresh
    /// inference, which relates the assumed pairs, then the two: `Some(true)` if that holds without
    /// deciding anything more about them, `Some(false)` if it fails although they may be anything
    /// else, and `None` if the answer depends on them.
    pub(super) fn relates_for_every_instantiation(
        assumed: &[Required],
        current: Type,
        expected: Type,
        relation: SubOrSameType,
    ) -> Option<bool> {
        let types: Vec<_> = assumed
            .iter()
            .flat_map(|assumed| [assumed.left, assumed.right])
            .chain([current, expected])
            .collect();
        let (tys, [ty_vars, mut_vars, effect_vars]) = alpha_canonicalize_types_with_counts(&types);
        let mut inference = Self::new_with_ty_vars(ty_vars);
        inference.add_mut_vars(mut_vars);
        let effect_vars: Vec<_> = (0..effect_vars)
            .map(|_| inference.fresh_effect_var())
            .collect();
        let span = Location::new_synthesized();
        for (assumed, pair) in assumed.iter().zip(tys.chunks(2)) {
            let holds = inference.unify_sub_or_same_type(
                pair[0],
                span,
                pair[1],
                span,
                assumed.relation,
                &mut FxHashSet::default(),
            );
            match holds {
                Err(error) if error.is_resource_limit() => return None,
                Err(_) => return Some(false),
                Ok(()) => {}
            }
        }
        let knowledge = |inference: &mut Self| {
            (
                inference.ty_unification_table.revision(),
                inference.mut_unification_table.revision(),
                inference.bounds.relations().count(),
                inference.mut_inequalities.len(),
                inference.write_backs.len(),
                inference.by_mode.len(),
                effect_vars
                    .iter()
                    .map(|&var| inference.effects.knowledge(var))
                    .collect::<Vec<_>>(),
            )
        };
        let before = knowledge(&mut inference);
        let [current, expected] = [tys[tys.len() - 2], tys[tys.len() - 1]];
        match inference.unify_sub_or_same_type(
            current,
            span,
            expected,
            span,
            relation,
            &mut FxHashSet::default(),
        ) {
            Err(error) if error.is_resource_limit() => None,
            Err(_) => Some(false),
            Ok(()) => (before == knowledge(&mut inference)).then_some(true),
        }
    }

    /// Relates `current` and `expected` by [`SubOrSameType::SameShape`].
    pub(super) fn unify_same_shape(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_sub_or_same_type(
            current,
            current_span,
            expected,
            expected_span,
            SubOrSameType::SameShape,
            &mut FxHashSet::default(),
        )
    }

    fn unify_sub_or_same_type(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
        sub_or_same: SubOrSameType,
        active: &mut FxHashSet<(Type, Type, SubOrSameType)>,
    ) -> Result<(), InternalCompilationError> {
        if current == expected {
            return Ok(());
        }
        let current_ty = self.normalize_type(current)?;
        let expected_ty = self.normalize_type(expected)?;
        if current_ty == expected_ty {
            return Ok(());
        }
        // Only recursive worlds can close a cycle. Keep the ordered, normalized pair
        // and its relation: contravariance reverses the pair, and named arguments
        // strengthen subtyping to equality. Neither may reuse the weaker assumption.
        let recursive = current_ty.is_global_recursive() && expected_ty.is_global_recursive();
        let key = (current_ty, expected_ty, sub_or_same);
        if recursive && !active.insert(key) {
            return Ok(());
        }
        let mut related = Ok(());
        let mut entered = None;
        if recursive && sub_or_same == SubOrSameType::SameType && self.effects.in_trial() {
            // Two recursive types met at a place are made the same there: their members are
            // related among themselves, not with those of the same types met at another.
            let worlds = (
                current_ty.world().expect("a stored type"),
                expected_ty.world().expect("a stored type"),
            );
            if self.trial_instance.map(|(worlds, _)| worlds) != Some(worlds) {
                let start = self.trial_partners.len();
                entered = Some((self.trial_instance.replace((worlds, start)), start));
            }
            related =
                self.relate_trial_partners(current_ty, current_span, expected_ty, expected_span);
        }
        let result = related.and_then(|()| {
            self.unify_type_structure(
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                sub_or_same,
                active,
            )
        });
        if let Some((outer, start)) = entered {
            self.trial_partners.truncate(start);
            self.trial_instance = outer;
        }
        // These are assumptions on the current path, not cached results. Remove them
        // on success and failure; later comparisons may observe new variable bindings.
        if recursive {
            active.remove(&key);
        }
        result
    }

    fn unify_type_structure(
        &mut self,
        current_ty: Type,
        current_span: Location,
        expected_ty: Type,
        expected_span: Location,
        sub_or_same: SubOrSameType,
        active: &mut FxHashSet<(Type, Type, SubOrSameType)>,
    ) -> Result<(), InternalCompilationError> {
        let cur_data = { current_ty.data().clone() };
        let exp_data = { expected_ty.data().clone() };
        use SubOrSameType::*;
        use TypeKind::*;
        match (cur_data, exp_data) {
            // Bottom supplies no value and imposes no restriction on a supertype,
            // even when that supertype is still unknown. Equality is different:
            // the variable cases below must bind it to Never. Likewise, a variable
            // constrained to be a subtype of Never must itself become Never.
            (Never, Variable(_)) if sub_or_same == SubType => {
                // Bottom imposes no restriction. Preserve only the provenance
                // needed by eligible fallback; do not propagate trivial edges.
                self.bottom_sources
                    .entry(expected_ty)
                    .or_insert(current_span);
                Ok(())
            }
            (_, Variable(var)) if sub_or_same == SubType && is_maximal(current_ty) => {
                // This is incorporation, not selection: no other supertype is
                // possible, even after instantiating invariant named arguments.
                self.unify_type_variable(
                    var,
                    expected_span,
                    current_ty,
                    current_span,
                    true,
                    SameType,
                )
            }
            (Variable(_), _) | (_, Variable(_))
                if sub_or_same == SubType && expected_ty != Type::never() =>
            {
                self.bounds.insert(TypeBound {
                    lower: current_ty,
                    lower_span: current_span,
                    upper: expected_ty,
                    upper_span: expected_span,
                });
                Ok(())
            }
            (Never, _) if sub_or_same == SubType => Ok(()),
            (Variable(cur), Variable(exp)) => self
                .ty_unification_table
                .unify_var_var(cur, exp)
                .map_err(|_| {
                    internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same: SameTypeWithSubEffects,
                    })
                }),
            (Variable(var), _) => self.unify_type_variable(
                var,
                current_span,
                expected_ty,
                expected_span,
                false,
                sub_or_same,
            ),
            (_, Variable(var)) => self.unify_type_variable(
                var,
                expected_span,
                current_ty,
                current_span,
                true,
                sub_or_same,
            ),
            (Native(cur), Native(exp)) => {
                if cur.bare_ty != exp.bare_ty {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same: SameTypeWithSubEffects,
                    }));
                }
                for (cur_arg_ty, exp_arg_ty) in cur.arguments.into_iter().zip(exp.arguments) {
                    self.unify_sub_or_same_type(
                        cur_arg_ty,
                        current_span,
                        exp_arg_ty,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                }
                Ok(())
            }
            (Variant(cur), Variant(exp)) => {
                if cur.len() != exp.len() {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same,
                    }));
                }
                for (cur_variant, exp_variant) in cur.into_iter().zip(exp) {
                    if cur_variant.0 != exp_variant.0 {
                        return Err(internal_compilation_error!(TypeMismatch {
                            current_ty,
                            current_span,
                            expected_ty,
                            expected_span,
                            sub_or_same,
                        }));
                    }
                    self.unify_sub_or_same_type(
                        cur_variant.1,
                        current_span,
                        exp_variant.1,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                }
                Ok(())
            }
            (Tuple(cur), Tuple(exp)) => {
                if cur.len() != exp.len() {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same,
                    }));
                }
                for (cur_el_ty, exp_el_ty) in cur.into_iter().zip(exp) {
                    self.unify_sub_or_same_type(
                        cur_el_ty,
                        current_span,
                        exp_el_ty,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                }
                Ok(())
            }
            (Record(cur), Record(exp)) => {
                if cur.len() != exp.len() {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same,
                    }));
                }
                for (cur_field, exp_field) in cur.into_iter().zip(exp) {
                    if cur_field.0 != exp_field.0 {
                        return Err(internal_compilation_error!(TypeMismatch {
                            current_ty,
                            current_span,
                            expected_ty,
                            expected_span,
                            sub_or_same,
                        }));
                    }
                    self.unify_sub_or_same_type(
                        cur_field.1,
                        current_span,
                        exp_field.1,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                }
                Ok(())
            }
            (Function(cur), Function(exp)) => {
                if cur.args.len() != exp.args.len() {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same,
                    }));
                }
                for ((index, cur_arg), exp_arg) in cur.args.iter().enumerate().zip(exp.args.iter())
                {
                    // Contravariance of argument types.
                    self.unify_mut_must_be_at_least_or_equal(
                        exp_arg.mut_ty,
                        expected_span,
                        cur_arg.mut_ty,
                        current_span,
                        MutabilityMustBeContext::FnTypeArg(ArgumentId::from_index(index)),
                        sub_or_same,
                    )?;
                    self.unify_sub_or_same_type(
                        exp_arg.ty,
                        current_span,
                        cur_arg.ty,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                    // Only a callee that can write needs the reverse check. A read-only
                    // implementation stays contravariant even when the expected contract
                    // permits writes; making that case invariant would break transitivity.
                    if matches!(sub_or_same, SubType | SameTypeWithSubEffects) {
                        self.relate_write_back(
                            cur_arg.mut_ty,
                            cur_arg.ty,
                            current_span,
                            exp_arg.ty,
                            expected_span,
                            sub_or_same,
                            active,
                        )?;
                    }
                }
                match sub_or_same {
                    SameType => self.unify_same_effect(
                        &cur.effects,
                        current_span,
                        &exp.effects,
                        expected_span,
                    )?,
                    // Covariant effects.
                    SubType | SameTypeWithSubEffects => self.add_effect_inclusion(
                        &cur.effects,
                        current_span,
                        &exp.effects,
                        expected_span,
                    )?,
                    SameShape => {}
                }
                // Covariance of return type.
                self.unify_sub_or_same_type(
                    cur.ret,
                    current_span,
                    exp.ret,
                    expected_span,
                    sub_or_same,
                    active,
                )
            }
            (Subscript(cur), Subscript(exp)) => {
                if cur.args.len() != exp.args.len()
                    || (sub_or_same != SameShape && !cur.can_satisfy_members(&exp))
                    || (sub_or_same == SameType && !exp.can_satisfy_members(&cur))
                {
                    return Err(internal_compilation_error!(TypeMismatch {
                        current_ty,
                        current_span,
                        expected_ty,
                        expected_span,
                        sub_or_same,
                    }));
                }
                // The members that the expected type has are those that can be used: each
                // relates the passing of the arguments as a function does.
                for ((index, cur_arg), exp_arg) in cur.args.iter().enumerate().zip(exp.args.iter())
                {
                    // Contravariance of argument types.
                    for kind in exp.member_kinds() {
                        self.unify_mut_must_be_at_least_or_equal(
                            exp_arg.mut_ty(kind),
                            expected_span,
                            cur_arg.mut_ty(kind),
                            current_span,
                            MutabilityMustBeContext::FnTypeArg(ArgumentId::from_index(index)),
                            sub_or_same,
                        )?;
                    }
                    self.unify_sub_or_same_type(
                        exp_arg.ty,
                        current_span,
                        cur_arg.ty,
                        expected_span,
                        sub_or_same,
                        active,
                    )?;
                    // As for functions, write-back depends on the actual callee's access,
                    // not on the expected contract permitting mutable access.
                    if matches!(sub_or_same, SubType | SameTypeWithSubEffects) {
                        let modes = exp.member_kinds().map(|kind| cur_arg.mut_ty(kind));
                        for mode in modes.dedup() {
                            self.relate_write_back(
                                mode,
                                cur_arg.ty,
                                current_span,
                                exp_arg.ty,
                                expected_span,
                                sub_or_same,
                                active,
                            )?;
                        }
                    }
                }
                self.unify_subscript_member_effects(
                    cur.ref_member.as_ref(),
                    current_span,
                    exp.ref_member.as_ref(),
                    expected_span,
                    sub_or_same,
                )?;
                self.unify_subscript_member_effects(
                    cur.mut_member.as_ref(),
                    current_span,
                    exp.mut_member.as_ref(),
                    expected_span,
                    sub_or_same,
                )?;
                // An exposed mutable result permits replacement of the stored
                // value, so its complete type (including nested effects) must
                // agree. Forgetting mutable access still permits covariance.
                // Unlike argument write-back, this depends on the EXPECTED
                // capability: it controls the writes the consumer may perform.
                let result_relation = if exp.mut_member.is_some() && sub_or_same != SameShape {
                    SameType
                } else {
                    sub_or_same
                };
                self.unify_sub_or_same_type(
                    cur.ret,
                    current_span,
                    exp.ret,
                    expected_span,
                    result_relation,
                    active,
                )
            }
            (Named(cur), Named(exp)) => {
                if cur.def != exp.def {
                    return Err(internal_compilation_error!(NamedTypeMismatch {
                        current_decl: cur.def,
                        current_span,
                        expected_decl: exp.def,
                        expected_span,
                    }));
                }
                assert_eq!(
                    cur.params.len(),
                    exp.params.len(),
                    "A Named type must have the same number of arguments for all its instances"
                );
                for (cur_el_ty, exp_el_ty) in cur.params.into_iter().zip(exp.params) {
                    // A parameter may occur in negative or mutable positions in the
                    // definition. Without variance analysis, named type arguments are invariant.
                    self.unify_sub_or_same_type(
                        cur_el_ty,
                        current_span,
                        exp_el_ty,
                        expected_span,
                        SameType,
                        active,
                    )?;
                }
                assert_eq!(
                    cur.effect_params.len(),
                    exp.effect_params.len(),
                    "A Named type must have the same number of effect arguments for all its instances"
                );
                for (cur_eff, exp_eff) in cur.effect_params.into_iter().zip(exp.effect_params) {
                    self.unify_same_effect(&cur_eff, current_span, &exp_eff, expected_span)?;
                }
                Ok(())
            }
            _ => Err(internal_compilation_error!(TypeMismatch {
                current_ty,
                current_span,
                expected_ty,
                expected_span,
                sub_or_same,
            })),
        }
    }

    /// Bind `var` to `ty`; `var_is_supertype` tells whether values of type `ty` flow into `var`.
    fn unify_type_variable(
        &mut self,
        var: TypeVar,
        var_span: Location,
        ty: Type,
        ty_span: Location,
        var_is_supertype: bool,
        sub_or_same: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        let ty = if ty.contains_any_type_var(var) {
            // A recursive type equation: intern it as a recursive type when it
            // satisfies the same rules as declared recursive types; otherwise
            // it denotes an infinite type.
            try_intern_recursive_equation(var, ty).map_err(|error| {
                let kind = match error {
                    RecursiveEquationError::TooLarge(error) => {
                        return InternalCompilationError::type_limit_exceeded(error)
                            .locate_limit(ty_span);
                    }
                    RecursiveEquationError::UnguardedCycle => {
                        InfiniteTypeKind::TypeVariableCycle { ty_var: var, ty }
                    }
                    RecursiveEquationError::NoTerminatingPayload => {
                        InfiniteTypeKind::TypeVariableSumCycleWithoutTerminatingVariant {
                            ty_var: var,
                            ty,
                        }
                    }
                };
                internal_compilation_error!(InfiniteType {
                    kind,
                    span: ty_span
                })
            })?
        } else if sub_or_same == SubOrSameType::SameType {
            if self.effects.in_trial() {
                self.with_own_effects_in_trial(ty, ty_span)?
            } else {
                ty
            }
        } else if sub_or_same == SubOrSameType::SameShape {
            // The shape leaves effects free: the variable gets effects of its own, whichever side
            // it is on.
            self.fresh_callable_effects(ty)
        } else {
            // A variable bound to a callable gets its own effect variable, related to the
            // callable's by inclusion in the direction of the subtyping, so that the other values
            // related to `var` do not share effects with this callable.
            self.effects
                .generalize_effectful_callable_type(ty, var_is_supertype)
        };
        self.ty_unification_table
            .unify_var_value(var, Some(ty))
            .map_err(|(l, r)| {
                internal_compilation_error!(TypeMismatch {
                    current_ty: l,
                    current_span: var_span,
                    expected_ty: r,
                    expected_span: ty_span,
                    sub_or_same: SubOrSameType::SameTypeWithSubEffects
                })
            })
    }

    /// Keep the same-type relation of a trial transitive between members of recursive types:
    /// `current` and `expected` are being made the same, so each is made the same as what
    /// the other was already made the same as. In inference, making effects equal does that.
    /// In a trial, an effect holds what it is given, and two rows that differ are left as they
    /// are: a recursive type that a type variable was given, with effects of its own for each
    /// of its members, would keep them apart where another type given to that variable has
    /// one member for two of its own, or not, by which came first. Related so, its members
    /// that any type given to the variable makes one hold the same effects, in any order.
    /// That is so within the two recursive types being made the same at one place: a type
    /// held at two places has effects of its own at each.
    fn relate_trial_partners(
        &mut self,
        current: Type,
        current_span: Location,
        expected: Type,
        expected_span: Location,
    ) -> Result<(), InternalCompilationError> {
        let start = self.trial_instance.map_or(0, |(_, start)| start);
        let partners = &self.trial_partners[start..];
        if partners.contains(&(current, expected)) || partners.contains(&(expected, current)) {
            return Ok(());
        }
        let mut same = Vec::new();
        for &(left, right) in partners {
            for (ty, partner) in [(left, right), (right, left)] {
                if partner == expected && ty != current {
                    same.push((ty, current));
                }
                if partner == current && ty != expected {
                    same.push((ty, expected));
                }
            }
        }
        self.trial_partners.push((current, expected));
        for (left, right) in same {
            self.unify_same_type(left, current_span, right, expected_span)?;
        }
        Ok(())
    }

    /// `ty` for a type variable that a trial binds to it, with effects of its own: a fresh
    /// variable in place of each effect row, at each place, which is given that row. So the
    /// variable holds what every relation that gives it this type gives, whichever comes
    /// first, as if each had written the type out. A recursive type gets one variable for each
    /// row of its members.
    fn with_own_effects_in_trial(
        &mut self,
        ty: Type,
        span: Location,
    ) -> Result<Type, InternalCompilationError> {
        let mut own = OwnEffects {
            effects: &mut self.effects,
            rows: Vec::new(),
            mapping: None,
        };
        let ty = own.give(ty);
        for (own, row) in own.rows {
            self.effects.unify_same_effect(&own, span, &row, span)?;
        }
        Ok(ty)
    }

    fn unify_tuple_project(
        &mut self,
        tuple_ty: Type,
        tuple_span: Location,
        index: usize,
        index_span: Location,
        element_ty: Type,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        let tuple_ty = self.normalize_type(tuple_ty)?;
        let element_ty = self.normalize_type(element_ty)?;
        let tuple_data = { tuple_ty.data().clone() };
        match tuple_data {
            // A type variable may or may not be a tuple, defer the unification
            TypeKind::Variable(_) => Ok(Some(PubTypeConstraint::new_tuple_at_index_is(
                tuple_ty, tuple_span, index, index_span, element_ty,
            ))),
            // A tuple, verify length and element type
            TypeKind::Tuple(tys) => {
                if let Some(ty) = tys.get(index) {
                    self.unify_same_type_with_sub_effects(*ty, tuple_span, element_ty, index_span)?;
                    Ok(None)
                } else {
                    Err(internal_compilation_error!(InvalidTupleIndex {
                        index,
                        index_span,
                        tuple_length: tys.len(),
                        tuple_span,
                    }))
                }
            }
            // Not a tuple, error
            _ => Err(internal_compilation_error!(InvalidTupleProjection {
                expr_ty: tuple_ty,
                expr_span: tuple_span,
                index_span,
            })),
        }
    }

    fn structural_projection_subscript_type(
        &mut self,
        receiver_ty: Type,
        field: Ustr,
        site: FieldAccessSite,
        ctx: InvalidRecordFieldContext,
        trait_solver: &mut TraitSolver<'_>,
    ) -> Result<Option<SubscriptType>, InternalCompilationError> {
        let receiver_ty = self.normalize_type(receiver_ty)?;
        let receiver_data = receiver_ty.data().clone();
        let field_ty = match receiver_data {
            TypeKind::Variable(_) => return Ok(None),
            TypeKind::Record(record) => record
                .iter()
                .find_map(|(name, ty)| (*name == field).then_some(*ty))
                .ok_or_else(|| {
                    internal_compilation_error!(InvalidRecordField {
                        field,
                        record_ty: receiver_ty,
                        site,
                        ctx: InvalidRecordFieldContext::StructuralField,
                    })
                })?,
            TypeKind::Named(named) => {
                trait_solver.reject_inaccessible_private_repr(named.def, site.span())?;
                let shape = trait_solver
                    .type_def(named.def)
                    .instantiated_shape_with_effects(&named.params, &named.effect_params);
                let shape_data = shape.data();
                shape_data
                    .as_record()
                    .and_then(|record| {
                        record
                            .iter()
                            .find_map(|(name, ty)| (*name == field).then_some(*ty))
                    })
                    .ok_or_else(|| {
                        internal_compilation_error!(InvalidRecordField {
                            field,
                            record_ty: receiver_ty,
                            site,
                            ctx,
                        })
                    })?
            }
            _ => {
                return Err(internal_compilation_error!(InvalidRecordFieldAccess {
                    field,
                    record_ty: receiver_ty,
                    site,
                    ctx,
                }));
            }
        };
        let member =
            SubscriptMemberType::new(no_effects(), SubscriptMemberConvention::AddressorPlace);
        Ok(Some(SubscriptType::new(
            vec![SubscriptArgType::access(receiver_ty)],
            field_ty,
            Some(member.clone()),
            Some(member),
        )))
    }

    fn unify_type_has_variant(
        &mut self,
        ty: Type,
        variant_span: Location,
        tag: Ustr,
        payload_ty: Type,
        payload_span: Location,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        let ty = self.normalize_type(ty)?;
        let payload_ty = self.normalize_type(payload_ty)?;
        let data = { ty.data().clone() };
        match data {
            // A type variable may or may not be a variant, defer the unification
            TypeKind::Variable(_) => Ok(Some(PubTypeConstraint::new_type_has_variant(
                ty,
                variant_span,
                tag,
                payload_ty,
                payload_span,
            ))),
            // A variant, verify payload type
            TypeKind::Variant(variants) => {
                if let Some(ty) = variants
                    .iter()
                    .find_map(|(name, ty)| if *name == tag { Some(ty) } else { None })
                {
                    self.unify_same_type_with_sub_effects(
                        *ty,
                        payload_span,
                        payload_ty,
                        payload_span,
                    )?;
                    Ok(None)
                } else {
                    Err(internal_compilation_error!(InvalidVariantName {
                        name: payload_span,
                        qualifier: None,
                        ty,
                        valid: ()
                    }))
                }
            }
            // Not a variant, error
            _ => Err(internal_compilation_error!(InvalidVariantType {
                name: payload_span,
                ty,
            })),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn match_given(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        span: Location,
        origin: ConstraintOrigin,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<GivenMatch, InternalCompilationError> {
        // Equal trait/input applications denote the same evidence. Reconcile every
        // matching given's outputs, rather than letting list order select a contract.
        // A requirement known without evidence gives its outputs alike, but answers nothing.
        let identity = self.identify_types(input_tys)?;
        let mut matches = Vec::new();
        let mut potential_inputs = Vec::new();
        let mut potential_own_impls = Vec::new();
        let given_count = self.given_constraints.len();
        for index in 0..given_count + self.derived_constraints.len() {
            let id = (index < given_count).then(|| GivenId::from_index(index));
            let given = match id {
                Some(id) => &self.given_constraints[id],
                None => &self.derived_constraints[index - given_count],
            };
            // A row counts as the given states it, see [`Self::stated_outputs`].
            let stated_fixed = match given {
                PubTypeConstraint::HaveTrait {
                    trait_id: given_trait,
                    output_effs,
                    ..
                } if *given_trait == trait_id => output_effs
                    .iter()
                    .map(|row| !row.has_variables())
                    .collect::<Vec<_>>(),
                _ => continue,
            };
            let given = self.substitute_in_constraint(&given.clone())?;
            let functions = self.evidence_uses.owners(given.origin());
            let PubTypeConstraint::HaveTrait {
                input_tys: given_inputs,
                output_tys: given_outputs,
                output_effs: given_effects,
                ..
            } = given
            else {
                continue;
            };
            debug_assert_eq!(given_inputs.len(), input_tys.len());
            debug_assert_eq!(given_outputs.len(), output_tys.len());
            debug_assert_eq!(given_effects.len(), output_effs.len());
            if self.identify_types(&given_inputs)? == identity {
                matches.push((id, given_outputs, given_effects, stated_fixed, functions));
            } else {
                potential_own_impls.push(id.is_some_and(|id| self.own_impls.contains(&id)));
                potential_inputs.push(given_inputs);
            }
        }
        if !matches.is_empty() {
            let mut answered = false;
            for (given, given_outputs, ..) in &matches {
                for (actual, expected) in output_tys.iter().zip(given_outputs) {
                    self.unify_same_type_with_sub_effects(*actual, span, *expected, span)?;
                }
                if let Some(given) = given {
                    self.evidence_uses.record(origin, *given);
                    answered = true;
                }
            }
            // The request as it states its rows, see `stated_by_code`.
            let mut request = PubTypeConstraint::new_have_trait(
                trait_id,
                input_tys.to_vec(),
                output_tys.to_vec(),
                output_effs.to_vec(),
                span,
            );
            request.set_origin(origin);
            let stated_rows = self.stated_rows(&request).to_vec();
            if let PubTypeConstraint::HaveTrait { output_effs, .. } = &mut request {
                output_effs.clone_from(&stated_rows);
            }
            let statements = self.statements([&request]);
            let mut waits = false;
            // Each function that the application is of has its own contract. In it, the rows
            // that state an output effect with a variable, the request's and those of the
            // givens, are one effect, which takes its row from what the function states, see
            // [`Self::take_effect_class`]. Without one, the evidence has the fixed rows of the
            // givens, which a fixed request fits.
            for owner in self.evidence_uses.owners(origin) {
                let group = matches
                    .iter()
                    .filter(|(.., functions)| {
                        functions.contains(&owner) || functions.contains(&None)
                    })
                    .collect::<Vec<_>>();
                let mut taken = Vec::new();
                for (index, (actual, stated_row)) in
                    output_effs.iter().zip(&stated_rows).enumerate()
                {
                    let mut effect = stated_row.has_variables().then(|| actual.clone());
                    let mut bounds = Vec::new();
                    for (_, _, given_effects, stated_fixed, _) in &group {
                        let expected = &given_effects[index];
                        if stated_fixed[index] {
                            bounds.push((expected.clone(), span));
                        } else if let Some(effect) = &effect {
                            self.unify_same_effect(effect, span, expected, span)?;
                        } else {
                            effect = Some(expected.clone());
                        }
                    }
                    let polarity = || polarity_of(&polarities(trait_id), index);
                    let Some(effect) = effect else {
                        let combining = if bounds.len() > 1 {
                            polarity()
                        } else {
                            EffectPolarity::Invariant
                        };
                        if let Some((bound, bound_site)) =
                            self.combine_effect_bounds(&bounds, combining)?
                            && *actual != bound
                            && !output_effect_fits(&bound, actual, polarity())
                        {
                            self.unify_same_effect(actual, span, &bound, bound_site)?;
                        }
                        continue;
                    };
                    let slot = (trait_id, self.identify_types(input_tys)?, index, owner);
                    if self.is_taken(&taken, &slot)? {
                        continue;
                    }
                    // A written generic that waits stays as it is written.
                    let learned = self.substitute_in_effect_type(&effect);
                    let may_wait = !(self.waits_ended && self.effects.all_rigid(&learned));
                    let waiting = self.take_effect_class(
                        &statements,
                        slot,
                        (&effect, span),
                        owner,
                        span,
                        polarities,
                        may_wait,
                        &mut taken,
                    )?;
                    let Some(waiting) = waiting else {
                        continue;
                    };
                    if !self.waits_ended {
                        waits = true;
                        continue;
                    }
                    let written_by = self.requirement_stating(&learned)?;
                    return Err(self.effect_not_chosen(waiting, span, written_by));
                }
            }
            if waits {
                self.waited = true;
                return Ok(GivenMatch::BoundWaits);
            }
            return Ok(if answered {
                GivenMatch::Resolved
            } else {
                GivenMatch::Improved
            });
        }
        // Once solving has nothing left to do, no application becomes a given's.
        if self.waits_ended {
            return Ok(GivenMatch::Absent);
        }
        let mut deferred = None;
        for (given_inputs, own_impl) in potential_inputs.into_iter().zip(potential_own_impls) {
            // Probe compatibility without learning input equalities from evidence.
            // In particular Convert<A, ?b> must not force ?b to a given's B.
            let declared_roots = self.declared_generic_roots()?;
            let mut speculation = self.speculate();
            let mut compatible = true;
            for (actual, expected) in input_tys.iter().zip(&given_inputs) {
                let unified =
                    speculation.unify_same_type_with_sub_effects(*actual, span, *expected, span);
                // A compiler limit does not tell that the given does not match.
                if InternalCompilationError::attempt(unified)?.is_none() {
                    compatible = false;
                    break;
                }
            }
            // A written generic stands for every type, so it can never become a query's type.
            let compatible = compatible && speculation.declared_generics_intact(&declared_roots)?;
            drop(speculation);
            if compatible {
                if own_impl {
                    return Ok(GivenMatch::DeferredToOwnImpl);
                }
                deferred = Some(GivenMatch::Deferred);
            }
        }
        Ok(deferred.unwrap_or(GivenMatch::Absent))
    }

    #[allow(clippy::too_many_arguments)]
    fn unify_have_trait(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        span: Location,
        origin: ConstraintOrigin,
        assumptions: ConstraintAssumptions<'_>,
        is_ty_adt: impl Fn(Type) -> bool,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        let mut input_tys = self.normalize_types(input_tys)?;
        let mut output_tys = self.normalize_types(output_tys)?;
        let mut output_effs = self.substitute_in_effect_types(output_effs);
        match self.match_given(
            trait_id,
            &input_tys,
            &output_tys,
            &output_effs,
            span,
            origin,
            &|id| trait_solver.output_effect_polarities(id),
        )? {
            GivenMatch::Resolved => return Ok(None),
            GivenMatch::DeferredToOwnImpl | GivenMatch::BoundWaits => {
                self.waited = true;
                return Ok(Some(PubTypeConstraint::new_have_trait(
                    trait_id,
                    input_tys,
                    output_tys,
                    output_effs,
                    span,
                )));
            }
            GivenMatch::Deferred => {
                // An implementation that applies answers the application, as it would answer
                // the requirement of the contract that the application may become: coherence
                // makes them one. Otherwise the application waits to know which it is.
                if !self.apply_impl(
                    trait_id,
                    &input_tys,
                    &output_tys,
                    &output_effs,
                    &self.evidence_uses.owners(origin),
                    span,
                    trait_solver,
                )? {
                    self.waited = true;
                    return Ok(Some(PubTypeConstraint::new_have_trait(
                        trait_id,
                        input_tys,
                        output_tys,
                        output_effs,
                        span,
                    )));
                }
                self.normalize_types_in_place(&mut input_tys)?;
                self.normalize_types_in_place(&mut output_tys)?;
                self.substitute_in_effect_types_in_place(&mut output_effs);
            }
            GivenMatch::Improved => {
                self.normalize_types_in_place(&mut input_tys)?;
                self.normalize_types_in_place(&mut output_tys)?;
                self.substitute_in_effect_types_in_place(&mut output_effs);
                // An application that mentions what the caller chooses is the caller's to
                // supply: an implementation selected here could fix it. Another one is local
                // to this use, and is answered as any other.
                if self.is_callers(trait_id, &input_tys, &output_tys, &output_effs)? {
                    return Ok(Some(PubTypeConstraint::new_have_trait(
                        trait_id,
                        input_tys,
                        output_tys,
                        output_effs,
                        span,
                    )));
                }
            }
            GivenMatch::Absent => {}
        }
        let readers = self.evidence_uses.owners(origin);
        let kept = self.answer_trait_application(
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            &readers,
            span,
            assumptions,
            is_ty_adt,
            trait_solver,
            arena,
        )?;
        if kept.is_none() {
            self.answered_applications += 1;
        } else if !self.implied_types.is_empty() {
            // A given or a concrete implementation already supplies the parents.
            // Looking them up earlier could make this call wait for an unrelated
            // implementation still being inferred.
            let parents = self
                .implied_types
                .iter()
                .filter(|parent| self.evidence_uses.same(origin, parent.origin()))
                .map(|parent| (readers.clone(), parent.clone()))
                .collect();
            // The fixed-point loop sees that an implementation gave them outputs, see
            // [`Self::applied_impl_count`].
            self.improve_by_impls(parents, trait_solver)?;
        }
        Ok(kept)
    }

    /// Give the application of `trait_id` to `input_tys` the outputs of the implementation
    /// that applies to it, if one does: an output of a trait is a function of its inputs.
    /// Returns whether one applies. A written generic that this fixes is an error, unless the
    /// inputs of the declaration determine it: then it is what the implementation gives, where
    /// a written requirement has it in an output.
    ///
    /// The application is of the functions `readers`. Each of them answers it through its own
    /// contract, see [`Self::contract_requirements_of`], all in the state that inference is
    /// in, so their order does not matter. What they give are the outputs of the one
    /// application: an implementation applies if it does for each of them, and where none
    /// applies for one of them, that is the answer, whatever the others can tell.
    #[allow(clippy::too_many_arguments)]
    fn apply_impl(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        readers: &[Option<LocalFunctionId>],
        span: Location,
        trait_solver: &mut TraitSolver<'_>,
    ) -> Result<bool, InternalCompilationError> {
        // An implementation decides outputs: an application without any has none to decide.
        if output_tys.is_empty() && output_effs.is_empty() {
            return Ok(false);
        }
        if !trait_solver.may_have_applying_impl(self, trait_id, input_tys)? {
            return Ok(false);
        }
        let key = self.applied_impl_key(trait_id, input_tys, output_tys, output_effs, readers)?;
        if self.applied_impls.contains(&key) {
            return Ok(true);
        }
        let rigid = self.rigid_declared_roots()?;
        let each = if readers.contains(&None) {
            &[None]
        } else {
            readers
        };
        let (mut proofs, mut nothing, mut unknown) = (Vec::new(), false, false);
        for reader in each {
            match trait_solver.applying_impl_proof(self, *reader, trait_id, input_tys, span)? {
                Applying::Proven(proof) => proofs.push(proof),
                Applying::Nothing => nothing = true,
                Applying::Unknown => unknown = true,
            }
        }
        if nothing {
            return Ok(false);
        }
        // Inference may still tell: the application waits until solving has nothing left to do.
        if unknown {
            if self.waits_ended {
                return Err(internal_compilation_error!(ApplyingImplUnknown {
                    trait_ref: trait_id,
                    input_tys: self.substitute_in_types(input_tys)?,
                    fn_span: span,
                }));
            }
            self.waited = true;
            return Ok(false);
        }
        let mut speculation = self.speculate();
        for proof in &proofs {
            let applied = trait_solver.build_applied(&mut speculation, proof, input_tys, span)?;
            trait_solver.relate_applied_outputs(
                &mut speculation,
                trait_id,
                input_tys,
                &applied,
                output_tys,
                output_effs,
                span,
            )?;
        }
        if let Some((generic, fixed_to)) = speculation.first_narrowed_root(&rigid)? {
            // Two written generics that are made one: the one that the application has as an
            // output is the one that is fixed, to the other.
            let (generic, fixed_to) = if rigid.contains(&fixed_to) {
                let is_output = |generic: Type| {
                    key.2
                        .iter()
                        .flat_map(|ty| ty.inner_ty_vars())
                        .any(|var| Type::variable(var) == generic)
                };
                if is_output(fixed_to) && !is_output(generic) {
                    (fixed_to, generic)
                } else {
                    (generic, fixed_to)
                }
            } else {
                (generic, speculation.substitute_in_type(fixed_to)?)
            };
            drop(speculation);
            return Err(internal_compilation_error!(GenericFixedByImpl {
                generic,
                fixed_to,
                requirement: PubTypeConstraint::new_have_trait(
                    trait_id,
                    input_tys.to_vec(),
                    output_tys.to_vec(),
                    output_effs.to_vec(),
                    span,
                ),
                span,
            }));
        }
        speculation.keep();
        let key = self.applied_impl_key(trait_id, input_tys, output_tys, output_effs, readers)?;
        self.applied_impls.insert(key);
        Ok(true)
    }

    fn applied_impl_key(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        readers: &[Option<LocalFunctionId>],
    ) -> Result<AppliedImplKey, InternalCompilationError> {
        Ok((
            trait_id,
            self.substitute_in_types(input_tys)?,
            self.substitute_in_types(output_tys)?,
            self.substitute_in_effect_types(output_effs),
            readers.to_vec(),
        ))
    }

    /// The number of applications that were given the outputs of an implementation. When it grows,
    /// inference may have learned something that no constraint shows, such as that two effects are
    /// equal, which can make another implementation apply. An application counts again when its types
    /// were learned further, so that this ends relies on inference learning only finitely much.
    pub(super) fn applied_impl_count(&self) -> usize {
        self.applied_impls.len()
    }

    /// Give the written requirements, and those that they imply, the outputs of the
    /// implementations that apply to them.
    pub(super) fn improve_contract_by_impls(
        &mut self,
        trait_solver: &mut TraitSolver<'_>,
    ) -> Result<(), InternalCompilationError> {
        let requirements = self
            .contract_entries()
            .map(|(function, constraint)| (vec![function], constraint.clone()))
            .collect();
        self.improve_by_impls(requirements, trait_solver)
    }

    fn improve_by_impls(
        &mut self,
        requirements: Statements,
        trait_solver: &mut TraitSolver<'_>,
    ) -> Result<(), InternalCompilationError> {
        if requirements.is_empty() {
            return Ok(());
        }
        let own_impls = self
            .own_impls
            .iter()
            .map(|id| self.given_constraints[*id].clone())
            .collect::<Vec<_>>();
        let own_impls = self.substitute_in_constraints(&own_impls)?;
        for (readers, constraint) in requirements {
            let constraint = self.substitute_in_constraint(&constraint)?;
            // A clause may write the implementation's own head.
            if self.states_same_application(&own_impls, &constraint)? {
                continue;
            }
            let span = constraint.use_site();
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_tys,
                output_effs,
                ..
            } = constraint
            else {
                continue;
            };
            self.apply_impl(
                trait_id,
                &input_tys,
                &output_tys,
                &output_effs,
                &readers,
                span,
                trait_solver,
            )?;
        }
        Ok(())
    }

    /// The roots of the declared generics that nothing determines: those that the caller
    /// chooses.
    pub(crate) fn rigid_declared_roots(&mut self) -> Result<Vec<Type>, InternalCompilationError> {
        let determined = self.substitute_in_types(&self.determined_generics.clone())?;
        Ok(self
            .declared_generic_roots()?
            .into_iter()
            .filter(|root| !determined.contains(root))
            .collect())
    }

    /// The first of `roots`, distinct variables when they were taken, that is no longer a
    /// variable of its own, with what it is now: a type, or another of `roots`.
    fn first_narrowed_root(
        &mut self,
        roots: &[Type],
    ) -> Result<Option<(Type, Type)>, InternalCompilationError> {
        let now = self.substitute_in_types(roots)?;
        for (index, ty) in now.iter().enumerate() {
            if !ty.data().is_variable() {
                return Ok(Some((roots[index], *ty)));
            }
            if let Some(other) = now[..index].iter().position(|other| other == ty) {
                return Ok(Some((roots[index], roots[other])));
            }
        }
        Ok(None)
    }

    /// Whether an implementation applies to a written requirement that has the declared
    /// generic `generic` in an output: it gives it what it is. The body alone may not
    /// specialize a generic that the inputs of the declaration determine. That is told from
    /// the requirements and the applications as inference has them in the end, so it does
    /// not depend on what was solved first.
    pub(crate) fn is_determined_by_impls(
        &mut self,
        generic: Type,
    ) -> Result<bool, InternalCompilationError> {
        let Some(index) = self
            .determined_generics
            .iter()
            .position(|determined| *determined == generic)
        else {
            return Ok(false);
        };
        let mut applied = FxHashSet::default();
        for (trait_id, input_tys, ..) in self.applied_impls.clone() {
            applied.insert((trait_id, self.identify_types(&input_tys)?));
        }
        for (trait_id, input_tys) in self.determined_by[index].clone() {
            if applied.contains(&(trait_id, self.identify_types(&input_tys)?)) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether these types or effects mention what the caller chooses: a written generic or
    /// effect generic, or a type or effect of the written requirements that the derived
    /// constraints follow from, as inference has them now, wherever it is nested.
    fn mentions_contract(
        &mut self,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Result<bool, InternalCompilationError> {
        let mut ty_roots = self.declared_generic_roots()?;
        let mut effect_vars = FxHashSet::default();
        if !self.contract_constraints.is_empty() {
            let contract = self.substitute_in_constraints(&self.contract_constraints.clone())?;
            for constraint in &contract {
                ty_roots.extend(constraint.inner_ty_vars().into_iter().map(Type::variable));
                constraint.fill_with_inner_effect_vars(&mut effect_vars);
            }
        }
        let effect_roots = effect_vars
            .into_iter()
            .map(|var| self.effects.class_root(var))
            .collect::<FxHashSet<_>>();
        let mut mentioned = FxHashSet::default();
        for ty in input_tys.iter().chain(output_tys) {
            if ty
                .inner_ty_vars()
                .into_iter()
                .any(|var| ty_roots.contains(&Type::variable(var)))
            {
                return Ok(true);
            }
            ty.fill_with_inner_effect_vars(&mut mentioned);
        }
        for eff in output_effs {
            eff.fill_with_inner_effect_vars(&mut mentioned);
        }
        Ok(mentioned.into_iter().any(|var| {
            self.effects.rigid_name(var).is_some()
                || effect_roots.contains(&self.effects.class_root(var))
        }))
    }

    /// Whether an application that derived constraints gave their outputs to is the caller's
    /// to supply: it, or a derived constraint equal to it, mentions the contract. The derived
    /// constraint states the application as the contract does, which the application relates
    /// to by sub-effects: an effect of the contract nested in an output type may appear in the
    /// derived constraint only.
    fn is_callers(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
    ) -> Result<bool, InternalCompilationError> {
        if self.mentions_contract(input_tys, output_tys, output_effs)? {
            return Ok(true);
        }
        let identity = self.identify_types(input_tys)?;
        let derived = self.substitute_in_constraints(&self.derived_constraints.clone())?;
        for derived in &derived {
            if let PubTypeConstraint::HaveTrait {
                trait_id: derived_trait,
                input_tys: derived_inputs,
                output_tys: derived_outputs,
                output_effs: derived_effs,
                ..
            } = derived
                && *derived_trait == trait_id
                && self.identify_types(derived_inputs)? == identity
                && self.mentions_contract(derived_inputs, derived_outputs, derived_effs)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `constraint` is an application that a derived constraint gave its outputs to,
    /// and that the caller supplies: see [`Self::is_callers`].
    pub(crate) fn is_callers_application(
        &mut self,
        constraint: &PubTypeConstraint,
    ) -> Result<bool, InternalCompilationError> {
        if self.derived_constraints.is_empty() {
            return Ok(false);
        }
        let PubTypeConstraint::HaveTrait {
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            ..
        } = self.substitute_in_constraint(constraint)?
        else {
            return Ok(false);
        };
        let derived = self.substitute_in_constraints(&self.derived_constraints.clone())?;
        let improved = self.states_same_application(&derived, constraint)?;
        Ok(improved && self.is_callers(trait_id, &input_tys, &output_tys, &output_effs)?)
    }

    /// Answers a trait application that no given answers, by the structure of its inputs or
    /// by an implementation, if its inputs are known enough; returns it if they are not.
    #[allow(clippy::too_many_arguments)]
    fn answer_trait_application(
        &mut self,
        trait_id: TraitId,
        mut input_tys: Vec<Type>,
        mut output_tys: Vec<Type>,
        mut output_effs: Vec<EffType>,
        readers: &[Option<LocalFunctionId>],
        span: Location,
        assumptions: ConstraintAssumptions<'_>,
        is_ty_adt: impl Fn(Type) -> bool,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        let repr_trait_id = trait_solver.std_trait_id(REPR_TRAIT_NAME);

        // Look for the special case of a Repr trait constraint where the target
        // is either definitely not a named type or is a tuple, a record or a variant.
        // This is needed to avoid creating functions where tuples and records would
        // unify indirectly through the Repr constraint, which could never be instantiated.
        if trait_id == repr_trait_id {
            let input_ty = input_tys[0];
            let repr = match trait_solver.repr_of_head(input_ty, span)? {
                None if is_ty_adt(input_ty) => Some(input_ty),
                repr => repr,
            };
            if let Some(repr) = repr {
                self.unify_same_type_with_sub_effects(repr, span, output_tys[0], span)?;
                return Ok(None);
            }
        }

        // Normal case.
        // Is the trait fully resolved?
        let resolved = input_tys.iter().all(|ty| ty.is_trait_input_resolved());
        Ok(if resolved {
            let trait_def = trait_solver.trait_def(trait_id);
            if output_tys.is_empty()
                && output_effs.is_empty()
                && is_compiler_provided_value_trait_application(
                    trait_id,
                    trait_def,
                    &input_tys,
                    &output_tys,
                    trait_solver,
                )
            {
                // The compiler provides the dictionary, but its members may have source impls
                // that restrict their effects.
                self.check_effects_through_derivation(
                    trait_id,
                    &input_tys,
                    span,
                    trait_solver,
                    arena,
                )?;
                return Ok(None);
            }
            // Fully resolved, validate the trait implementation.
            self.resolve_trait_application(
                trait_id,
                &input_tys,
                &output_tys,
                &output_effs,
                span,
                trait_solver,
                arena,
            )?;
            None
        } else {
            // An implementation that applies decides the outputs, whatever the inputs become.
            if self.apply_impl(
                trait_id,
                &input_tys,
                &output_tys,
                &output_effs,
                readers,
                span,
                trait_solver,
            )? {
                self.normalize_types_in_place(&mut input_tys)?;
                self.normalize_types_in_place(&mut output_tys)?;
                self.substitute_in_effect_types_in_place(&mut output_effs);
            }
            // Partially resolved, we can progress a bit.
            if TraitSolver::input_tys_can_drive_improvement(&input_tys) {
                let _ = trait_solver.try_improve_trait_application(
                    self,
                    trait_id,
                    &input_tys,
                    Some(&output_tys),
                    Some(&output_effs),
                    assumptions,
                    span,
                    arena,
                )?;
                self.normalize_types_in_place(&mut input_tys)?;
                self.normalize_types_in_place(&mut output_tys)?;
                self.substitute_in_effect_types_in_place(&mut output_effs);
            }
            if input_tys.iter().all(|ty| ty.is_trait_input_resolved()) {
                self.resolve_trait_application(
                    trait_id,
                    &input_tys,
                    &output_tys,
                    &output_effs,
                    span,
                    trait_solver,
                    arena,
                )?;
                None
            } else {
                // Not fully resolved, defer the unification.
                Some(PubTypeConstraint::new_have_trait(
                    trait_id,
                    input_tys,
                    output_tys,
                    output_effs,
                    span,
                ))
            }
        })
    }

    pub(super) fn unify_constraint_pass(
        &mut self,
        constraints: &[&PubTypeConstraint],
        is_ty_adt: impl Fn(Type) -> bool,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Vec<PubTypeConstraint>, InternalCompilationError> {
        let mut new_constraints = Vec::with_capacity(constraints.len());
        let mut ordered_constraints = constraints.iter().copied().enumerate().collect::<Vec<_>>();
        ordered_constraints.sort_by_key(|(_, constraint)| {
            (
                constraint_solve_priority(constraint, trait_solver),
                constraint_solve_specificity(constraint),
            )
        });
        let structural_count = ordered_constraints.partition_point(|(_, constraint)| {
            constraint_solve_priority(constraint, trait_solver) < 10
        });
        let mut deferred_structure = false;
        let mut retry_structure = false;
        for (position, &(constraint_index, constraint)) in ordered_constraints.iter().enumerate() {
            // A structural constraint can be deferred before another one reveals its receiver,
            // such as a tuple index before the `Repr` of a named type. Retry it before trait
            // improvement can specialize its still-unrelated output.
            // The enclosing fixed-point loop resumes us with the remaining constraints.
            if position == structural_count && retry_structure {
                new_constraints.extend(
                    ordered_constraints[position..]
                        .iter()
                        .map(|(_, constraint)| (*constraint).clone()),
                );
                break;
            }
            let unified_constraint = self.unify_pub_constraint(
                constraint,
                ConstraintAssumptions::excluding(constraints, constraint_index),
                &is_ty_adt,
                trait_solver,
                arena,
            )?;
            if let Some(new_constraint) = unified_constraint {
                deferred_structure |= position < structural_count;
                new_constraints.push(new_constraint);
            } else if position < structural_count && deferred_structure {
                retry_structure = true;
            }
            if self.applications_per_function {
                // What an implementation requires is of the function that needed it.
                for obligation in &mut self.obligations {
                    obligation.set_origin(self.evidence_uses.derive(constraint.origin()));
                }
            }
            new_constraints.append(&mut self.obligations);
        }
        Ok(new_constraints)
    }

    /// Put what `constraint` states of the output effects of its application together with what
    /// earlier ones in this pass do. `identity` is that of its inputs when the pass started. Its
    /// output types are related already, see [`Self::equate_outputs`].
    fn aggregate_trait(
        &mut self,
        constraint: &PubTypeConstraint,
        identity: &[Type],
        owner: Option<LocalFunctionId>,
        have_traits: &mut FxHashMap<HaveTraitKey, HaveTraitOutputs>,
    ) -> Result<(), InternalCompilationError> {
        let PubTypeConstraint::HaveTrait {
            origin,
            trait_id,
            output_effs,
            span,
            ..
        } = constraint
        else {
            unreachable!("trait application")
        };
        let output_effects = self.substitute_in_effect_types(output_effs);
        let stated_rows = self.stated_rows(constraint).to_vec();
        let owners = self.owners_in_pass(constraint, owner);
        let site = span.use_site;
        for function in self.functions_of_pass(constraint, owner) {
            let key = (*trait_id, identity.to_vec(), function);
            let order = have_traits.len();
            let outputs = have_traits.entry(key).or_insert_with(|| HaveTraitOutputs {
                learned: vec![None; output_effs.len()],
                bounds: vec![Vec::new(); output_effs.len()],
                span: site,
                order,
                owners: Vec::new(),
            });
            for owner in &owners {
                if !outputs.owners.contains(owner) {
                    outputs.owners.push(*owner);
                }
            }
            assert_eq!(outputs.learned.len(), output_effs.len());
            // A row that the requirement states with a variable is the effect of
            // the application, whatever inference made of that variable since: it
            // equals the combined bound, where a row stated fixed adds to it.
            // A function that did not state it, but whose requirement was merged
            // with it, has it as the row it is.
            let states = self.stated_by(*origin).is_none_or(|by| is_of(by, function));
            for (index, effect) in output_effects.iter().enumerate() {
                let equation =
                    stated_rows[index].has_variables() && (states || effect.has_variables());
                if !equation {
                    outputs.bounds[index].push((effect.clone(), site));
                    continue;
                }
                // The effect is the variable that states it: once effects are final,
                // the requirement holds that variable read through its ceiling.
                let effect = if states {
                    self.substitute_in_effect_type(&stated_rows[index])
                } else {
                    effect.clone()
                };
                if let Some((learned, learned_site)) = &outputs.learned[index] {
                    self.unify_same_effect(&effect, site, learned, *learned_site)?;
                } else {
                    outputs.learned[index] = Some((effect, site));
                }
            }
        }
        Ok(())
    }

    /// Aggregate same-family public constraints before running one unification pass.
    ///
    /// Equal trait applications have the same outputs, so their output types are equated, and
    /// so are the output effects that the constraints hold with a variable: each is the effect
    /// of its application. Fixed output effects are bounds: they are combined by their
    /// `polarities` and the effect of the application is the combined bound, whatever their
    /// order. A constraint is read as it is passed: one kept as it was stated still holds its
    /// variable once inference gave it a value, so that the effect is checked against the
    /// bounds that join its application later. What the function that an application is of
    /// states for it elsewhere counts with the pass, see [`Self::stated_outputs`]: that
    /// function is `owner` for a list that is one function's, or else that of the constraint.
    ///
    /// Applications that differ only by effects have the same implementation, as effects do not
    /// select one: their output types have the same structure, and effects of their own, see
    /// [`Self::unify_same_structures`].
    pub(super) fn aggregate_constraints_for_pass<'a>(
        &mut self,
        constraints: impl IntoIterator<Item = &'a PubTypeConstraint>,
        owner: Option<LocalFunctionId>,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Result<ConstraintPassAggregation<'a>, InternalCompilationError> {
        let constraints = constraints.into_iter().collect::<Vec<_>>();
        let mut aggregation = ConstraintPassAggregation::with_capacity(constraints.len());
        let mut projection_indices = FxHashMap::<(Type, Ustr), usize>::default();
        let mut pending_projection = false;
        let mut have_traits = FxHashMap::default();
        // Which applications are equal comes first: what is stated of one is then put together.
        // Calls imply type equalities. Their effects are already recorded as statements and they
        // require no evidence here.
        let implied = self.implied_types.iter();
        let implied = implied.filter(|c| is_of(&self.evidence_uses.owners(c.origin()), owner));
        let stated = implied
            .chain(constraints.iter().copied())
            .flat_map(|constraint| {
                let functions = self.functions_of_pass(constraint, owner).into_iter();
                functions.filter_map(|function| Application::stated_by(constraint, function))
            })
            .collect::<Vec<_>>();
        self.relate_outputs(stated)?;
        // The pass then learns more, so how it tells them apart is read before.
        let mut identities = Vec::with_capacity(constraints.len());
        for constraint in &constraints {
            let inputs = constraint.as_have_trait().map(|(_, _, inputs, ..)| inputs);
            identities.push(
                inputs
                    .map(|inputs| self.identify_types(inputs))
                    .transpose()?,
            );
        }
        for (constraint, identity) in constraints.into_iter().zip(identities) {
            use PubTypeConstraint::*;
            match constraint {
                TupleAtIndexIs {
                    origin: _,
                    tuple_ty,
                    tuple_span,
                    index,
                    index_span,
                    element_ty,
                } => {
                    let tuple_ty = self.normalize_type(*tuple_ty)?;
                    let element_ty = self.normalize_type(*element_ty)?;
                    // tuple_span and index_span *must* originate from the same module
                    let span = Location::fuse([tuple_span.use_site, index_span.use_site]).unwrap();
                    if let Some(variant) = aggregation.variants_are.get(&tuple_ty) {
                        let variant_span = variant.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::Variant,
                            variant_span,
                            ADTAccessType::TupleProject,
                            span,
                        ));
                    } else if let Some(record) = aggregation.records_field_is.get(&tuple_ty) {
                        let record_span = record.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::RecordAccess,
                            record_span,
                            ADTAccessType::TupleProject,
                            span,
                        ));
                    } else if let Some(tuple) = aggregation.tuples_at_index_is.get_mut(&tuple_ty) {
                        if let Some((expected_ty, expected_span)) = tuple.get(index) {
                            self.unify_same_type_with_sub_effects(
                                element_ty,
                                span,
                                *expected_ty,
                                *expected_span,
                            )?;
                        } else {
                            tuple.insert(*index, (element_ty, span));
                        }
                    } else {
                        let tuple = FxHashMap::from_iter([(*index, (element_ty, span))]);
                        aggregation.tuples_at_index_is.insert(tuple_ty, tuple);
                    }
                    aggregation.constraints.push(Cow::Borrowed(constraint));
                }
                ProjectionSubscriptIs {
                    origin: _,
                    requirement,
                    receiver_span,
                    field,
                    field_span,
                    subscript_ty,
                } => {
                    pending_projection |= requirement.accepts_user_defined_projection();
                    let mut subscript_ty = subscript_ty.clone();
                    self.substitute_in_subscript_type_in_place(&mut subscript_ty)?;
                    let receiver_ty = self.normalize_type(subscript_ty.receiver_ty())?;
                    let element_ty = self.normalize_type(subscript_ty.ret)?;
                    let span = field_span.use_site;
                    if let Some(variant) = aggregation.variants_are.get(&receiver_ty) {
                        let variant_span = variant.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::Variant,
                            variant_span,
                            ADTAccessType::RecordAccess,
                            span,
                        ));
                    } else if let Some(tuple) = aggregation.tuples_at_index_is.get(&receiver_ty) {
                        let tuple_span = tuple.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::TupleProject,
                            tuple_span,
                            ADTAccessType::RecordAccess,
                            span,
                        ));
                    } else if let Some(record) = aggregation.records_field_is.get_mut(&receiver_ty)
                    {
                        if let Some((expected_ty, expected_span)) = record.get(field) {
                            self.unify_same_type_with_sub_effects(
                                element_ty,
                                span,
                                *expected_ty,
                                *expected_span,
                            )?;
                        } else {
                            record.insert(*field, (element_ty, span));
                        }
                    } else {
                        let record = FxHashMap::from_iter([(*field, (element_ty, span))]);
                        aggregation.records_field_is.insert(receiver_ty, record);
                    }

                    let key = (receiver_ty, *field);
                    let Some(&existing_index) = projection_indices.get(&key) else {
                        projection_indices.insert(key, aggregation.constraints.len());
                        aggregation.constraints.push(Cow::Owned(
                            PubTypeConstraint::ProjectionSubscriptIs {
                                origin: constraint.origin(),
                                requirement: *requirement,
                                receiver_span: receiver_span.clone(),
                                field: *field,
                                field_span: field_span.clone(),
                                subscript_ty,
                            },
                        ));
                        continue;
                    };

                    let PubTypeConstraint::ProjectionSubscriptIs {
                        receiver_span: existing_receiver_span,
                        field_span: existing_field_span,
                        subscript_ty: existing_subscript_ty,
                        ..
                    } = aggregation.constraints[existing_index].as_ref()
                    else {
                        unreachable!("projection index should reference a projection constraint");
                    };
                    let existing_receiver_span = existing_receiver_span.use_site;
                    let existing_field_span = existing_field_span.use_site;
                    self.evidence_uses.merge(
                        aggregation.constraints[existing_index].origin(),
                        constraint.origin(),
                    );
                    let existing_subscript_ty = existing_subscript_ty.clone();
                    self.unify_projection_subscript_signature(
                        &existing_subscript_ty,
                        existing_receiver_span,
                        &subscript_ty,
                        receiver_span.use_site,
                    )?;
                    self.unify_projection_subscript_members(
                        &existing_subscript_ty,
                        existing_field_span,
                        &subscript_ty,
                        field_span.use_site,
                    )?;

                    let PubTypeConstraint::ProjectionSubscriptIs {
                        requirement: existing_requirement,
                        subscript_ty: existing_subscript_ty,
                        ..
                    } = aggregation.constraints[existing_index].to_mut()
                    else {
                        unreachable!("projection index should reference a projection constraint");
                    };
                    *existing_requirement = existing_requirement.merge(*requirement);
                    merge_projection_subscript_member_requirements(
                        existing_subscript_ty,
                        subscript_ty,
                    );
                }
                TypeHasVariant {
                    origin: _,
                    variant_ty,
                    variant_span,
                    tag,
                    payload_ty,
                    payload_span,
                } => {
                    let variant_ty = self.normalize_type(*variant_ty)?;
                    let payload_ty = self.normalize_type(*payload_ty)?;
                    // We observed that sometimes variant_span and payload_span come from different modules.
                    // So we just use variant_span here.
                    let span = variant_span.use_site;
                    if let Some(tuple) = aggregation.tuples_at_index_is.get(&variant_ty) {
                        let index_span = tuple.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::TupleProject,
                            index_span,
                            ADTAccessType::Variant,
                            span,
                        ));
                    } else if let Some(record) = aggregation.records_field_is.get(&variant_ty) {
                        let record_span = record.iter().next().unwrap().1.1;
                        return Err(InternalCompilationError::new_inconsistent_adt(
                            ADTAccessType::RecordAccess,
                            record_span,
                            ADTAccessType::Variant,
                            span,
                        ));
                    } else if let Some(variants) = aggregation.variants_are.get_mut(&variant_ty) {
                        if let Some((expected_ty, expected_span)) = variants.get(tag) {
                            self.unify_same_type_with_sub_effects(
                                payload_ty,
                                payload_span.use_site,
                                *expected_ty,
                                *expected_span,
                            )?;
                        } else {
                            variants.insert(*tag, (payload_ty, span));
                        }
                    } else {
                        let variant =
                            FxHashMap::from_iter([(*tag, (payload_ty, payload_span.use_site))]);
                        aggregation.variants_are.insert(variant_ty, variant);
                    }
                    aggregation.constraints.push(Cow::Borrowed(constraint));
                }
                VariantPayloadLayout { .. } | VariantPayloadStorage { .. } => {
                    aggregation.constraints.push(Cow::Borrowed(constraint));
                }
                HaveTrait { .. } => {
                    let identity = identity.expect("this is a trait application");
                    self.aggregate_trait(constraint, &identity, owner, &mut have_traits)?;
                    aggregation.constraints.push(Cow::Borrowed(constraint));
                }
            }
        }
        // The rows that the requirements of one application state with a variable are its one
        // effect, which takes its row from what the function that the application is of
        // states, the pass with it, see [`Self::take_effect_class`]. Until solving has nothing
        // left to do, one waits for the applications that may still change its row. Inference
        // does not choose one that still waits then: the source writes it.
        let mut ordered = have_traits.into_iter().collect::<Vec<_>>();
        if ordered
            .iter()
            .all(|(_, outputs)| outputs.learned.iter().all(Option::is_none))
        {
            return Ok(aggregation);
        }
        // A field can still contribute bounds through a declared subscript.
        // Choose rows once its receiver is known or the field stays abstract.
        if pending_projection && !self.waits_ended {
            self.waited = true;
            return Ok(aggregation);
        }
        ordered.sort_by_key(|(_, outputs)| outputs.order);
        let statements = self.statements(
            aggregation
                .constraints
                .iter()
                .map(|constraint| constraint.as_ref()),
        );
        let mut taken = Vec::new();
        for ((trait_id, inputs, function), outputs) in &ordered {
            // A list of several functions' applications that is no one's states no contract.
            let of = match (function.or(owner), &outputs.owners[..]) {
                (Some(function), _) => Some(function),
                (None, [single]) => *single,
                (None, _) => continue,
            };
            for (slot, learned) in outputs.learned.iter().enumerate() {
                let Some((effect, site)) = learned else {
                    continue;
                };
                // What the pass learned since may identify them by more.
                let start = (*trait_id, self.identify_types(inputs)?, slot, of);
                if self.is_taken(&taken, &start)? {
                    continue;
                }
                // A written generic that waits stays as it is written.
                let learned = self.substitute_in_effect_type(effect);
                let rigid = self.effects.all_rigid(&learned);
                let may_wait = !(self.waits_ended && rigid);
                let waiting = self.take_effect_class(
                    &statements,
                    start,
                    (effect, *site),
                    of,
                    outputs.span,
                    polarities,
                    may_wait,
                    &mut taken,
                )?;
                let Some(waiting) = waiting else {
                    continue;
                };
                if !self.waits_ended {
                    self.waited = true;
                    continue;
                }
                let written_by = self
                    .requirement_stating(&learned)?
                    .or_else(|| self.pass_requirement_stating(&learned, &ordered));
                return Err(self.effect_not_chosen(waiting, outputs.span, written_by));
            }
        }
        Ok(aggregation)
    }

    /// The error for an output effect that still waits once solving ended. The application
    /// waiting for another bound can differ from the one where the author can write the effect.
    fn effect_not_chosen(
        &mut self,
        EffectWaits { slot, could_be }: EffectWaits,
        span: Location,
        written_by: Option<StatedEffect>,
    ) -> InternalCompilationError {
        let (trait_ref, inputs, effect, _) = slot;
        let span = written_by.as_ref().map_or(span, |written| written.1);
        let written_by = written_by.map(|((trait_ref, inputs, effect), _)| {
            (trait_ref, self.shorten_types(&inputs), effect)
        });
        internal_compilation_error!(OutputEffectNotChosen {
            trait_ref,
            input_tys: self.shorten_types(&inputs),
            effect,
            could_be_input_tys: self.shorten_types(&could_be),
            span,
            written_by,
        })
    }

    /// When the contract names no requirement for this effect, look for one in the
    /// pass that states it without a bound.
    fn pass_requirement_stating(
        &mut self,
        learned: &EffType,
        applications: &[(HaveTraitKey, HaveTraitOutputs)],
    ) -> Option<StatedEffect> {
        let learned = self.identify_effect(learned);
        let mut states_alone = |outputs: &HaveTraitOutputs| {
            (0..outputs.learned.len()).find(|index| {
                outputs.bounds[*index].is_empty()
                    && outputs.learned[*index]
                        .as_ref()
                        .is_some_and(|(stated, _)| self.identify_effect(stated) == learned)
            })
        };
        applications
            .iter()
            .find_map(|((by_trait, by_inputs, _), by)| {
                Some(((*by_trait, by_inputs.clone(), states_alone(by)?), by.span))
            })
    }

    /// The identity of an obligation that the obligation of `origin` gives rise to, see
    /// [`EvidenceUses::derive`]: it states its own rows, see `stated_by_code`.
    pub(crate) fn derive_origin(&mut self, origin: ConstraintOrigin) -> ConstraintOrigin {
        self.evidence_uses.derive(origin)
    }

    fn record_implied(&mut self, constraint: PubTypeConstraint) {
        self.record_stated(&constraint);
        if constraint.trait_with_output_types().is_some() {
            self.implied_types.push(constraint);
        }
    }

    /// Record `obligation` of the code in `stated_by_code` if it is on a trait with output
    /// effects and new. The code states it where it enters solving; one that solving adds is
    /// recorded when it first remains, see [`Self::record_stated_by_code`].
    pub(super) fn record_stated(&mut self, obligation: &PubTypeConstraint) {
        record_stated(&mut self.stated_by_code, &self.evidence_uses, obligation);
    }

    /// Record the obligations that remain and are new, see [`Self::record_stated`].
    pub(super) fn record_stated_by_code(&mut self) {
        let revision = self.remaining_ty_constraints.revision();
        if self.stated_at == Some(revision) {
            return;
        }
        self.stated_at = Some(revision);
        for obligation in self.remaining_ty_constraints.iter() {
            record_stated(&mut self.stated_by_code, &self.evidence_uses, obligation);
        }
    }

    /// The obligations of `stated_by_code`, in the order that they were recorded.
    fn obligations_stated_by_code(&self) -> Vec<PubTypeConstraint> {
        let stated = self.stated_by_code.values();
        stated.map(|stated| stated.obligation.clone()).collect()
    }

    /// What the code states for the obligation of `origin`, if it is recorded.
    fn stated(&self, origin: ConstraintOrigin) -> Option<&StatedObligation> {
        self.stated_by_code.get(&origin.obligation()?)
    }

    /// The functions that state the obligation of `origin`, if it is recorded, see
    /// [`StatedObligation::by`].
    fn stated_by(&self, origin: ConstraintOrigin) -> Option<&[Option<LocalFunctionId>]> {
        self.stated(origin).map(|stated| stated.by.as_slice())
    }

    /// The output effects of `obligation` as it was stated, see `stated_by_code`, or as it is
    /// if it was not recorded.
    pub(super) fn stated_rows<'a>(&'a self, obligation: &'a PubTypeConstraint) -> &'a [EffType] {
        let PubTypeConstraint::HaveTrait {
            origin,
            output_effs,
            ..
        } = obligation
        else {
            return &[];
        };
        match self.stated(*origin).map(|stated| &stated.obligation) {
            Some(PubTypeConstraint::HaveTrait {
                output_effs: stated,
                ..
            }) if stated.len() == output_effs.len() => stated,
            _ => output_effs,
        }
    }

    /// What the functions being inferred state about applications of traits with output
    /// effects: the requirements of their contracts and those of their code, solved or not,
    /// and the requirements `pass`, each with the functions that it is of. A requirement states
    /// its rows as it is written: the effect of its application where a row has a variable,
    /// whatever inference learned of that variable since, else a bound of it.
    fn statements<'a>(
        &mut self,
        pass: impl IntoIterator<Item = &'a PubTypeConstraint>,
    ) -> Statements {
        self.record_stated_by_code();
        // The functions that a requirement is of: that of the contract which holds it, or
        // those of its obligation.
        let functions_of =
            |function: Option<LocalFunctionId>, requirement: &PubTypeConstraint| match function {
                Some(function) => vec![Some(function)],
                None => self.evidence_uses.owners(requirement.origin()),
            };
        let of_contract = self
            .contract_entries()
            .filter(|(_, requirement)| requirement.has_output_effects())
            .map(|(function, requirement)| {
                (functions_of(function, requirement), requirement.clone())
            });
        let mut statements = of_contract.collect::<Vec<_>>();
        for asked in self.obligations_stated_by_code() {
            self.push_statement(asked, &mut statements);
        }
        for requirement in pass {
            if !requirement.has_output_effects() {
                continue;
            }
            let mut stated = requirement.clone();
            if let PubTypeConstraint::HaveTrait { output_effs, .. } = &mut stated {
                *output_effs = self.stated_rows(requirement).to_vec();
            }
            self.push_statement(stated, &mut statements);
        }
        statements
    }

    /// Push to `statements` what the obligation of the code `stated`, as it was stated, states
    /// for each function that it is of: its rows as stated for the functions that stated it,
    /// and as they are now for a function whose requirement was merged with it, as the
    /// aggregation reads them, see [`StatedObligation::by`].
    fn push_statement(&mut self, stated: PubTypeConstraint, statements: &mut Statements) {
        let owners = self.evidence_uses.owners(stated.origin());
        let Some(by) = self.stated_by(stated.origin()).map(<[_]>::to_vec) else {
            statements.push((owners, stated));
            return;
        };
        let others = owners
            .into_iter()
            .filter(|owner| !by.contains(owner))
            .collect::<Vec<_>>();
        if !others.is_empty() {
            let mut now = stated.clone();
            if let PubTypeConstraint::HaveTrait { output_effs, .. } = &mut now {
                *output_effs = self.substitute_in_effect_types(output_effs);
            }
            statements.push((others, now));
        }
        statements.push((by, stated));
    }

    /// What the requirements `statements` of the function `owner` state for the output effects
    /// of the application of the trait to `inputs`, and for those of each application that may
    /// still become it, see [`Self::could_become_same_inputs`] and [`is_of`].
    ///
    /// A row that is the effect of its application is no bound of it: were that application
    /// to become this one, the two effects would be one, which keeps the row that this one
    /// takes or is an error, and gives no other row.
    fn stated_outputs(
        &mut self,
        statements: &Statements,
        trait_id: TraitId,
        inputs: &[Type],
        owner: Option<LocalFunctionId>,
        span: Location,
    ) -> Result<StatedOutputs, InternalCompilationError> {
        let requirements = statements.iter().filter(|(functions, requirement)| matches!(requirement, PubTypeConstraint::HaveTrait { trait_id: other, .. } if *other == trait_id) && is_of(functions, owner));
        let mut stated = StatedOutputs::default();
        let mut chosen = None;
        for (_, requirement) in requirements {
            let PubTypeConstraint::HaveTrait {
                input_tys,
                output_effs,
                span: site,
                ..
            } = requirement
            else {
                continue;
            };
            let other_inputs = self.identify_types(input_tys)?;
            if other_inputs == inputs {
                stated.effects.resize(output_effs.len(), Vec::new());
                stated.bounds.resize(output_effs.len(), Vec::new());
                for (slot, row) in output_effs.iter().cloned().enumerate() {
                    if row.has_variables() {
                        let row = self.substitute_in_effect_type(&row);
                        stated.effects[slot].push((row, site.use_site));
                    } else {
                        stated.bounds[slot].push((row, site.use_site));
                    }
                }
                continue;
            }
            let joining = match stated
                .joining
                .iter()
                .position(|joining| joining.inputs == other_inputs)
            {
                Some(position) => position,
                None => {
                    if chosen.is_none() {
                        chosen = Some(self.rigid_declared_roots()?);
                    }
                    let chosen = chosen.as_deref().unwrap_or_default();
                    if !self.could_become_same_inputs(inputs, &other_inputs, chosen, span)? {
                        continue;
                    }
                    stated.joining.push(Joining {
                        inputs: other_inputs,
                        effects: Vec::new(),
                        bounds: Vec::new(),
                    });
                    stated.joining.len() - 1
                }
            };
            let joining = &mut stated.joining[joining];
            joining.effects.resize(output_effs.len(), Vec::new());
            joining.bounds.resize(output_effs.len(), Vec::new());
            for (slot, row) in output_effs.iter().enumerate() {
                if row.has_variables() {
                    let row = self.substitute_in_effect_type(row);
                    joining.effects[slot].push(row);
                } else {
                    joining.bounds[slot].push(row.clone());
                }
            }
        }
        Ok(stated)
    }

    /// The rows with variables by which the requirements `statements` state their output effects.
    fn stated_rows_with_variables<'s>(&mut self, statements: &'s Statements) -> Vec<StatedRow<'s>> {
        let mut stated = Vec::new();
        for (functions, requirement) in statements {
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_effs,
                ..
            } = requirement
            else {
                continue;
            };
            for (slot, row) in output_effs.iter().enumerate() {
                if row.has_variables() {
                    stated.push(StatedRow {
                        effect: self.identify_effect(row),
                        functions,
                        trait_id: *trait_id,
                        input_tys,
                        slot,
                    });
                }
            }
        }
        stated
    }

    /// The output effects that the requirements `statements` state with a row that is one
    /// effect with `effect`, from `start` if it has it, each with what its function states for
    /// it, and the rows that state that effect, whatever function states them: the functions of a
    /// recursive group share the effects that they do not generalize. A requirement of no function
    /// is of `owner`. The rows that state one output effect with a variable are one effect, which
    /// may make more output effects of the class.
    fn gather_effect_class(
        &mut self,
        statements: &Statements,
        effect: &EffType,
        start: Option<EffectSlot>,
        owner: Option<LocalFunctionId>,
        span: Location,
    ) -> Result<EffectClass, InternalCompilationError> {
        let stated_rows = self.stated_rows_with_variables(statements);
        let mut class = EffectClass {
            limits: Vec::new(),
            members: start.into_iter().collect(),
            stated: Vec::new(),
            effects: IndexMap::from_iter([(
                self.identify_effect(effect),
                self.substitute_in_effect_type(effect),
            )]),
        };
        let mut scanned = 0;
        loop {
            while class.stated.len() < class.members.len() {
                let (trait_id, inputs, slot, function) = class.members[class.stated.len()].clone();
                let mut stated =
                    self.stated_outputs(statements, trait_id, &inputs, function, span)?;
                // Only applications already equal share bounds. A hole in another
                // function's contract cannot make this one wait.
                if let Some(bounds) = self.group_bounds.get(&(trait_id, inputs, slot)) {
                    if stated.bounds.len() <= slot {
                        stated.bounds.resize_with(slot + 1, Vec::new);
                    }
                    stated.bounds[slot].extend_from_slice(&bounds.stated);
                    class.limits.extend_from_slice(&bounds.limits);
                }
                for (other, _) in stated.effects.get(slot).into_iter().flatten() {
                    let identity = self.identify_effect(other);
                    let effect = class.effects.entry(identity);
                    effect.or_insert_with(|| other.clone());
                }
                class.stated.push(stated);
            }
            if scanned == class.effects.len() {
                return Ok(class);
            }
            while scanned < class.effects.len() {
                let (identity, _) = class.effects.get_index(scanned).expect("in range");
                scanned += 1;
                for row in stated_rows.iter().filter(|row| row.effect == *identity) {
                    let inputs = self.identify_types(row.input_tys)?;
                    for function in row.functions {
                        let member = (row.trait_id, inputs.clone(), row.slot, function.or(owner));
                        if !class.members.contains(&member) {
                            class.members.push(member);
                        }
                    }
                }
            }
        }
    }

    /// The fixed bounds that the output effects of `class` have, by polarity, invariant ones
    /// first: which keeps the row that the class takes independent of their order.
    fn class_bounds(
        class: &EffectClass,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
    ) -> Vec<(EffectPolarity, Vec<(EffType, Location)>)> {
        let mut by_polarity = [
            EffectPolarity::Invariant,
            EffectPolarity::Positive,
            EffectPolarity::Negative,
        ]
        .map(|polarity| (polarity, Vec::new()));
        for ((trait_id, _, slot, _), stated) in class.members.iter().zip(&class.stated) {
            let polarity = polarity_of(&polarities(*trait_id), *slot);
            let bounds = stated.bounds.get(*slot).into_iter().flatten().cloned();
            let group = by_polarity.iter_mut().find(|(other, _)| *other == polarity);
            group.expect("all polarities are listed").1.extend(bounds);
        }
        by_polarity.into()
    }

    /// Take the row of the effect `effect`, which the output effect `start` has, from what the
    /// requirements `statements` of the function `owner` state. Every output effect that they
    /// state with a row that is one effect with it is of its class, see
    /// [`Self::gather_effect_class`]: the effect takes the bounds of all of them, combined by
    /// polarity, see [`Self::combine_effect_bounds`]: the code works with any evidence that
    /// fits them, so it is the row that they combine to, also one that inference already knows.
    /// It waits while an application that may still become one of them could
    /// change the row that it takes, with what it states and the class of its effect, if it
    /// `may_wait`. The output effects that it took are added to `taken`.
    #[allow(clippy::too_many_arguments)]
    fn take_effect_class(
        &mut self,
        statements: &Statements,
        mut start: EffectSlot,
        (effect, site): (&EffType, Location),
        owner: Option<LocalFunctionId>,
        span: Location,
        polarities: &dyn Fn(TraitId) -> Vec<EffectPolarity>,
        may_wait: bool,
        taken: &mut Vec<EffectSlot>,
    ) -> Result<Option<EffectWaits>, InternalCompilationError> {
        if let Some(taking) = &self.effects_taking
            && !owner.is_some_and(|owner| taking.contains(&owner))
        {
            return Ok(None);
        }
        // A limit can change what is known to be equal, so the class is gathered again after it: all
        // that follows is read in one state.
        let mut related = 0;
        let class = loop {
            let class =
                self.gather_effect_class(statements, effect, Some(start.clone()), owner, span)?;
            if class.limits.len() == related {
                break class;
            }
            related = class.limits.len();
            for (polarity, limit, source) in class.limits {
                self.relate_trait_output_effect(
                    effect,
                    &limit,
                    polarity,
                    source,
                    EffectConstraintOrigin::Inference,
                )?;
            }
            start.1 = self.identify_types(&start.1)?;
        };
        let inferred = !self.holds_an_application_of(&class.members)?;
        let by_polarity = Self::class_bounds(&class, polarities);
        // Without a bound, it has nothing to take and stays as it is, a generic one if the
        // function does not fix it otherwise, whatever may join it.
        if by_polarity.iter().all(|(_, bounds)| bounds.is_empty()) {
            for other in class.effects.values() {
                self.unify_same_effect(other, site, effect, site)?;
            }
            return Ok(None);
        }
        // Where inference writes the contract, what the code already knows of the effect bounds
        // it too, as a statement does: an effect that is performed fits its ceiling, one that is
        // received holds its least atoms. A requirement that a complete clause holds fixes its
        // application, which the code must fit. This narrows nothing that has no bound, which
        // stays generic.
        if may_wait {
            for ((trait_id, inputs, slot, function), stated) in
                class.members.iter().zip(&class.stated)
            {
                let polarity = polarity_of(&polarities(*trait_id), *slot);
                let own = &by_polarity
                    .iter()
                    .find(|(other, _)| *other == polarity)
                    .expect("all polarities are listed")
                    .1;
                for joining in &stated.joining {
                    let mut rows = joining.bounds.get(*slot).cloned().unwrap_or_default();
                    for other in joining.effects.get(*slot).into_iter().flatten() {
                        let identity = self.identify_effect(other);
                        if class.effects.contains_key(&identity) {
                            continue;
                        }
                        if inferred && let Some(known) = self.known_bound(other, polarity) {
                            rows.push(known);
                        }
                        let other =
                            self.gather_effect_class(statements, other, None, *function, span)?;
                        let other = Self::class_bounds(&other, polarities);
                        let other = other.into_iter().find(|(other, _)| *other == polarity);
                        let other = other.into_iter().flat_map(|(_, bounds)| bounds);
                        rows.extend(other.map(|(bound, _)| bound));
                    }
                    // What the take would combine: also what inference knows of the effect.
                    let mut own = own
                        .iter()
                        .map(|(bound, _)| bound.clone())
                        .collect::<Vec<_>>();
                    if inferred && !own.is_empty() {
                        for effect in class.effects.values() {
                            own.extend(self.known_bound(effect, polarity));
                        }
                    }
                    if changes_taken_row(own.iter(), rows.iter(), polarity) {
                        return Ok(Some(EffectWaits {
                            slot: (*trait_id, inputs.clone(), *slot, *function),
                            could_be: joining.inputs.clone(),
                        }));
                    }
                }
            }
        }
        for other in class.effects.values() {
            self.unify_same_effect(other, site, effect, site)?;
        }
        taken.extend(class.members);
        for (polarity, mut bounds) in by_polarity {
            if inferred
                && !bounds.is_empty()
                && let Some(known) = self.known_bound(effect, polarity)
            {
                bounds.push((known, site));
            }
            let Some((bound, bound_site)) = self.combine_effect_bounds(&bounds, polarity)? else {
                continue;
            };
            self.unify_same_effect(effect, site, &bound, bound_site)?;
        }
        Ok(None)
    }

    /// What inference knows of the effect `effect` of the polarity `polarity` that bounds it as
    /// a stated row would: the ceiling of one that is performed, the least atoms of one that is
    /// received, if they say anything.
    fn known_bound(&mut self, effect: &EffType, polarity: EffectPolarity) -> Option<EffType> {
        match polarity {
            EffectPolarity::Positive => self.effect_ceiling(effect),
            EffectPolarity::Negative => {
                Some(self.effect_least_atoms(effect)).filter(|least| !least.is_empty())
            }
            EffectPolarity::Invariant => None,
        }
    }

    /// Whether a requirement that the declaration holds, as a complete clause or an
    /// implementation does, is of the application of one of `members`.
    fn holds_an_application_of(
        &mut self,
        members: &[EffectSlot],
    ) -> Result<bool, InternalCompilationError> {
        let held = self
            .given_constraints
            .iter()
            .chain(&self.derived_constraints)
            .chain(&self.contract_constraints)
            .cloned()
            .collect::<Vec<_>>();
        for requirement in held {
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                ..
            } = requirement
            else {
                continue;
            };
            let input_tys = self.identify_types(&input_tys)?;
            if members
                .iter()
                .any(|(member, inputs, _, _)| *member == trait_id && *inputs == input_tys)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The first requirement of the contract that states the effect `row`, as inference knows
    /// it now, with a variable: its trait, its inputs and the index of that output effect, and
    /// its site. Those that the source writes come first, then those that they imply.
    fn requirement_stating(
        &mut self,
        row: &EffType,
    ) -> Result<Option<StatedEffect>, InternalCompilationError> {
        let written = self.contract_constraints.iter();
        let published = self
            .published_contract
            .iter()
            .flat_map(|(_, contract)| contract);
        let implied = self
            .given_constraints
            .iter()
            .chain(&self.derived_constraints);
        let requirements = written
            .chain(published)
            .chain(implied)
            .cloned()
            .collect::<Vec<_>>();
        let identity = self.identify_effect(row);
        for requirement in requirements {
            let PubTypeConstraint::HaveTrait {
                trait_id,
                input_tys,
                output_effs,
                span,
                ..
            } = requirement
            else {
                continue;
            };
            let stated = output_effs.iter().position(|effect| {
                effect.has_variables() && self.identify_effect(effect) == identity
            });
            if let Some(effect) = stated {
                let input_tys = self.normalize_types(&input_tys)?;
                return Ok(Some(((trait_id, input_tys, effect), span.use_site)));
            }
        }
        Ok(None)
    }

    /// Give the same structure to the output types of the trait applications whose inputs have
    /// the same structure, the effects in them staying unrelated. Each application is its
    /// trait, its input types, its output types and its site.
    ///
    /// Two types have the same structure when they are equal once their effects are removed.
    /// Such applications have one implementation, as effects do not select one, so their outputs
    /// are its output types at different effects. This holds again for the applications that
    /// take these outputs as inputs, so the relation is closed under the applications.
    ///
    /// The structures are solved apart from the types. Each type is read without its effects, a
    /// twin variable standing for each of its unknown parts, and the readings of the outputs of
    /// applications whose inputs have the same reading are unified as types are: this refuses
    /// the structures that no type has, and accepts the recursive ones that a type can have. A
    /// variable whose twin is then known takes a copy of that structure, see
    /// [`Self::structure_copy`]. Nothing is kept from one pass to the next, as the applications
    /// relate these copies again.
    fn unify_same_structures(
        &mut self,
        applications: &[Application],
    ) -> Result<(), InternalCompilationError> {
        let mut structures = Vec::new();
        let mut erased_inputs = FxHashSet::default();
        let mut differ_only_by_effects = false;
        for application in applications.iter().filter(|a| !a.outputs.is_empty()) {
            let inputs = self.normalize_types(&application.inputs)?;
            let outputs = self.normalize_types(&application.outputs)?;
            let erased = instantiate_types(&inputs, &mut EffectErasingMapper);
            differ_only_by_effects |= !erased_inputs.insert((application.trait_id, erased));
            structures.push((application.trait_id, inputs, outputs, application.span));
        }
        if !differ_only_by_effects {
            return Ok(());
        }
        let mut reading = StructureReading {
            inference: self,
            twins: FxHashMap::default(),
            read: Vec::new(),
        };
        let structures = structures
            .iter()
            .map(|(trait_id, inputs, outputs, site)| {
                let inputs = reading.read(inputs, *site)?;
                Ok((*trait_id, inputs, reading.read(outputs, *site)?, *site))
            })
            .collect::<Result<Vec<_>, InternalCompilationError>>()?;
        let read = reading.read;
        // Unifying outputs can give two other applications inputs of the same reading, which
        // were visited before if the applications do not come in the order of their dependencies.
        loop {
            let mut firsts: FxHashMap<(TraitId, Vec<Type>), usize> = FxHashMap::default();
            let mut progress = false;
            for (index, (trait_id, inputs, outputs, site)) in structures.iter().enumerate() {
                let first = match firsts.entry((*trait_id, self.normalize_types(inputs)?)) {
                    Entry::Occupied(first) => *first.get(),
                    Entry::Vacant(first) => {
                        first.insert(index);
                        continue;
                    }
                };
                let (_, _, first_outputs, first_site) = &structures[first];
                for (first_output, output) in first_outputs.iter().zip(outputs) {
                    let first_output = self.normalize_type(*first_output)?;
                    let output = self.normalize_type(*output)?;
                    if first_output != output {
                        self.unify_same_type(first_output, *first_site, output, *site)?;
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
        for (var, twin, site) in read {
            let structure = self.normalize_type(Type::variable(twin))?;
            if let Some(copy) = self.structure_copy(structure) {
                self.unify_same_type(Type::variable(var), site, copy, site)?;
            }
        }
        Ok(())
    }

    /// The most general type of a structure read by [`StructureReading`], if it is known and
    /// finite: the structure with a new effect at each place, and a new type variable for each
    /// part that is not copied.
    ///
    /// An unknown part is not copied, and neither is a recursive one: it stands for an infinite
    /// tree, whose effects can repeat with any period when it has some, so a copy with a finite
    /// number of effects may not be the most general. Such a part stays a variable that the
    /// pairs keep checking against the structure, until its own implementation or its uses give
    /// its type.
    fn structure_copy(&mut self, structure: Type) -> Option<Type> {
        let mut kind = { structure.data().clone() };
        if kind.as_variable().is_some() || structure.is_global_recursive() {
            return None;
        }
        kind.for_each_inner_type_mut(|part| {
            *part = match self.structure_copy(*part) {
                Some(copy) => copy,
                None => Type::variable(self.fresh_type_var()),
            };
        });
        Some(kind.map(&mut FreshEffects { inference: self }))
    }

    /// Combine fixed bounds on one output effect: an implementation's performed effect fits all
    /// of them, so they intersect; a received one includes all of them, so they unite; invariant
    /// ones must be equal. The site is that of a bound equal to the result, if any.
    fn combine_effect_bounds(
        &mut self,
        bounds: &[(EffType, Location)],
        polarity: EffectPolarity,
    ) -> Result<Option<(EffType, Location)>, InternalCompilationError> {
        let Some((first, first_site)) = bounds.first() else {
            return Ok(None);
        };
        let Some(combined) = combined_bound(bounds.iter().map(|(bound, _)| bound), polarity) else {
            // Invariant ones that differ: this reports the first that does.
            for (bound, site) in &bounds[1..] {
                self.unify_same_effect(bound, *site, first, *first_site)?;
            }
            return Ok(Some((first.clone(), *first_site)));
        };
        let site = bounds
            .iter()
            .find(|(bound, _)| *bound == combined)
            .map_or(*first_site, |(_, site)| *site);
        Ok(Some((combined, site)))
    }

    fn unify_projection_subscript_signature(
        &mut self,
        existing: &SubscriptType,
        existing_span: Location,
        incoming: &SubscriptType,
        incoming_span: Location,
    ) -> Result<(), InternalCompilationError> {
        if existing.args.len() != incoming.args.len() {
            return Err(internal_compilation_error!(Internal {
                error: "Projection subscript constraints should have matching arity".into(),
                span: incoming_span,
            }));
        }
        for (index, (existing_arg, incoming_arg)) in
            existing.args.iter().zip(&incoming.args).enumerate()
        {
            self.unify_same_type_with_sub_effects(
                existing_arg.ty,
                existing_span,
                incoming_arg.ty,
                incoming_span,
            )?;
            // The requirements are merged into one, see
            // `merge_projection_subscript_member_requirements`: a member of both takes each
            // argument alike in both.
            let shared = existing
                .member_kinds()
                .filter(|&kind| incoming.member(kind).is_some());
            for kind in shared {
                self.unify_mut_must_be_at_least_or_equal(
                    existing_arg.mut_ty(kind),
                    existing_span,
                    incoming_arg.mut_ty(kind),
                    incoming_span,
                    MutabilityMustBeContext::FnTypeArg(ArgumentId::from_index(index)),
                    SubOrSameType::SameTypeWithSubEffects,
                )?;
            }
        }
        self.unify_same_type_with_sub_effects(
            existing.ret,
            existing_span,
            incoming.ret,
            incoming_span,
        )
    }

    fn unify_projection_subscript_members(
        &mut self,
        existing: &SubscriptType,
        existing_span: Location,
        incoming: &SubscriptType,
        incoming_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.unify_projection_subscript_member(
            existing.ref_member.as_ref(),
            existing_span,
            incoming.ref_member.as_ref(),
            incoming_span,
        )?;
        self.unify_projection_subscript_member(
            existing.mut_member.as_ref(),
            existing_span,
            incoming.mut_member.as_ref(),
            incoming_span,
        )
    }

    fn unify_projection_subscript_member(
        &mut self,
        existing: Option<&SubscriptMemberType>,
        existing_span: Location,
        incoming: Option<&SubscriptMemberType>,
        incoming_span: Location,
    ) -> Result<(), InternalCompilationError> {
        let (Some(existing), Some(incoming)) = (existing, incoming) else {
            return Ok(());
        };
        self.unify_same_effect(
            &existing.effects,
            existing_span,
            &incoming.effects,
            incoming_span,
        )
    }

    /// Normalize a storage obligation with the current substitution, see
    /// [`normalize_variant_payload_storage`].
    pub(crate) fn normalize_variant_payload_storage(
        &mut self,
        constraint: &PubTypeConstraint,
        env: &impl TypeLayoutEnv,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        normalize_variant_payload_storage(&self.substitute_in_constraint(constraint)?, env)
    }

    pub(crate) fn unify_pub_constraint(
        &mut self,
        constraint: &PubTypeConstraint,
        assumptions: ConstraintAssumptions<'_>,
        is_ty_adt: impl Fn(Type) -> bool,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        let mut result = self.unify_pub_constraint_inner(
            constraint,
            assumptions,
            is_ty_adt,
            trait_solver,
            arena,
        )?;
        if let Some(constraint_out) = &mut result {
            constraint_out.set_origin(constraint.origin());
        }
        Ok(result)
    }

    fn unify_pub_constraint_inner(
        &mut self,
        constraint: &PubTypeConstraint,
        assumptions: ConstraintAssumptions<'_>,
        is_ty_adt: impl Fn(Type) -> bool,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        if let PubTypeConstraint::VariantPayloadLayout {
            origin: _,
            variant_ty,
            tag,
            payload_ty,
            payload_span,
        } = constraint
        {
            let payload_ty = self.normalize_type(*payload_ty)?;
            if type_has_static_layout(payload_ty, payload_span.use_site, trait_solver) {
                return Ok(None);
            }
            return Ok(Some(PubTypeConstraint::VariantPayloadLayout {
                origin: Default::default(),
                variant_ty: self.normalize_type(*variant_ty)?,
                tag: *tag,
                payload_ty,
                payload_span: payload_span.clone(),
            }));
        }
        if let PubTypeConstraint::VariantPayloadStorage { .. } = constraint {
            return self.normalize_variant_payload_storage(constraint, trait_solver);
        }
        if let PubTypeConstraint::HaveTrait {
            origin: _,
            trait_id,
            input_tys,
            output_tys,
            output_effs,
            span,
        } = constraint
        {
            return self.unify_have_trait(
                *trait_id,
                input_tys,
                output_tys,
                output_effs,
                span.use_site,
                constraint.origin(),
                assumptions,
                is_ty_adt,
                trait_solver,
                arena,
            );
        }
        if let PubTypeConstraint::ProjectionSubscriptIs {
            origin: _,
            requirement,
            receiver_span,
            field,
            field_span,
            subscript_ty,
        } = constraint
        {
            let mut subscript_ty = subscript_ty.clone();
            self.substitute_in_subscript_type_in_place(&mut subscript_ty)?;
            let receiver_ty = subscript_ty.receiver_ty();
            if matches!(&*receiver_ty.data(), TypeKind::Variable(_)) {
                return Ok(Some(PubTypeConstraint::ProjectionSubscriptIs {
                    origin: Default::default(),
                    requirement: *requirement,
                    receiver_span: receiver_span.clone(),
                    field: *field,
                    field_span: field_span.clone(),
                    subscript_ty,
                }));
            }
            let actual_subscript_ty = if requirement.accepts_user_defined_projection()
                && let Some((subscript, scheme)) =
                    trait_solver.projection_subscript_scheme(receiver_ty, *field)
            {
                // A use of the subscript, as one by name: an instance of its scheme, whose
                // requirements are of what uses it.
                let subst = (
                    scheme
                        .ty_quantifiers
                        .iter()
                        .map(|var| (*var, Type::variable(self.fresh_type_var())))
                        .collect::<TypeInstSubst>(),
                    scheme
                        .eff_quantifiers
                        .iter()
                        .sorted()
                        .map(|var| (*var, EffType::single_variable(self.fresh_effect_var())))
                        .collect::<EffectsInstSubst>(),
                );
                let mut mapper = BitmapInstantiationMapper::new(&subst);
                for requirement in &scheme.constraints {
                    let mut requirement = requirement.map(&mut mapper);
                    requirement.instantiate_location(field_span.use_site);
                    requirement.set_origin(self.derive_origin(constraint.origin()));
                    for mut implied in
                        implied_outputs(&requirement, &|id| trait_solver.trait_def(id), self)
                    {
                        implied.set_origin(self.derive_origin(constraint.origin()));
                        self.record_implied(implied);
                    }
                    self.obligations.push(requirement);
                }
                let actual = scheme.ty.map(&mut mapper);
                // A member that the subscript lacks is told by its name, as for a use where
                // the type of the receiver is known.
                for (kind, required, declared) in [
                    (
                        SubscriptMemberKind::Ref,
                        &subscript_ty.ref_member,
                        &actual.ref_member,
                    ),
                    (
                        SubscriptMemberKind::Mut,
                        &subscript_ty.mut_member,
                        &actual.mut_member,
                    ),
                ] {
                    if required.is_some() && declared.is_none() {
                        return Err(internal_compilation_error!(InvalidSubscriptUse {
                            name: *field,
                            kind: InvalidSubscriptUseKind::MissingMember(kind),
                            span: field_span.use_site,
                        }));
                    }
                }
                // The use keeps this instance to elaboration, as a use by name does.
                let field_use = self.field_uses.push(DeclaredFieldUse {
                    field: *field,
                    span: field_span.use_site,
                    required: subscript_ty.clone(),
                    subscript,
                    of_group: self.group_subscripts.contains_key(&subscript),
                    ty_args: scheme
                        .ty_quantifiers
                        .iter()
                        .map(|quantifier| subst.0[quantifier])
                        .collect(),
                    eff_args: scheme
                        .eff_quantifiers
                        .iter()
                        .sorted()
                        .map(|quantifier| subst.1[quantifier].clone())
                        .collect(),
                });
                self.field_answers
                    .push((constraint.origin(), Some(field_use)));
                if let Some(functions) = self.group_subscripts.get(&subscript) {
                    // The subscript is of the group being inferred: each access that made
                    // this requirement is a reference to the body that it takes, of the
                    // function that makes the access.
                    let origin = constraint.origin();
                    let mut sites = self
                        .field_sites
                        .iter()
                        .filter(|site| self.evidence_uses.same(site.origin, origin))
                        .map(|site| (site.owner, site.span, site.mutable))
                        .collect::<Vec<_>>();
                    if sites.is_empty() {
                        // No body made it, as what an implementation requires: it is of the
                        // functions that needed it.
                        let members = [
                            (subscript_ty.ref_member.is_some(), false),
                            (subscript_ty.mut_member.is_some(), true),
                        ];
                        for owner in self.evidence_uses.owners(origin) {
                            for (used, mutable) in members {
                                if used {
                                    sites.push((owner, field_span.use_site, mutable));
                                }
                            }
                        }
                    }
                    let mut functions = functions.iter();
                    let mut function = || {
                        *functions
                            .next()
                            .expect("each body of a subscript of the group has its function")
                    };
                    let ref_body = actual.ref_member.as_ref();
                    let ref_body = ref_body.map(|member| (function(), &member.effects));
                    let mut_body = actual.mut_member.as_ref();
                    let mut_body = mut_body.map(|member| (function(), &member.effects));
                    for (owner, span, mutable) in sites {
                        let (kind, body) = if mutable {
                            (SubscriptMemberKind::Mut, mut_body)
                        } else {
                            (SubscriptMemberKind::Ref, ref_body)
                        };
                        let Some((function, effects)) = body else {
                            continue;
                        };
                        self.field_references.push((
                            owner,
                            GroupReference {
                                function,
                                fn_ty: FnType::new(
                                    actual.member_args(kind),
                                    actual.ret,
                                    effects.clone(),
                                ),
                                span,
                            },
                        ));
                    }
                }
                Some(actual)
            } else {
                let ctx = if requirement.accepts_user_defined_projection() {
                    InvalidRecordFieldContext::ProjectionFallback
                } else {
                    InvalidRecordFieldContext::StructuralField
                };
                self.field_answers.push((constraint.origin(), None));
                // A requirement instantiated at a use reads its field in the generic function
                // that the use instantiates, whose source this use does not show.
                let site = if field_span.use_site == field_span.def_site {
                    FieldAccessSite::Access {
                        field_span: field_span.use_site,
                        record_span: receiver_span.use_site,
                    }
                } else {
                    FieldAccessSite::RequiredBy(field_span.use_site)
                };
                self.structural_projection_subscript_type(
                    receiver_ty,
                    *field,
                    site,
                    ctx,
                    trait_solver,
                )
                .map_err(|error| FieldCall::refine(&error, &self.field_calls).unwrap_or(error))?
            };
            let actual_subscript_ty =
                actual_subscript_ty.expect("resolved projection receiver should produce evidence");
            self.unify_sub_type(
                Type::subscript_type(actual_subscript_ty),
                receiver_span.use_site,
                Type::subscript_type(subscript_ty),
                field_span.use_site,
            )?;
            return Ok(None);
        }
        self.unify_structural_pub_constraint(constraint)
    }

    pub(crate) fn unify_structural_pub_constraint(
        &mut self,
        constraint: &PubTypeConstraint,
    ) -> Result<Option<PubTypeConstraint>, InternalCompilationError> {
        use PubTypeConstraint::*;
        match constraint {
            TupleAtIndexIs {
                origin: _,
                tuple_ty,
                tuple_span,
                index,
                index_span,
                element_ty,
            } => self.unify_tuple_project(
                *tuple_ty,
                tuple_span.use_site,
                *index,
                index_span.use_site,
                *element_ty,
            ),
            TypeHasVariant {
                origin: _,
                variant_ty,
                variant_span,
                tag,
                payload_ty,
                payload_span,
            } => self.unify_type_has_variant(
                *variant_ty,
                variant_span.use_site,
                *tag,
                *payload_ty,
                payload_span.use_site,
            ),
            ProjectionSubscriptIs {
                origin: _,
                requirement,
                receiver_span,
                field,
                field_span,
                subscript_ty,
            } => {
                let mut subscript_ty = subscript_ty.clone();
                self.substitute_in_subscript_type_in_place(&mut subscript_ty)?;
                let receiver_ty = subscript_ty.receiver_ty();
                if matches!(&*receiver_ty.data(), TypeKind::Variable(_)) {
                    Ok(Some(PubTypeConstraint::ProjectionSubscriptIs {
                        origin: Default::default(),
                        requirement: *requirement,
                        receiver_span: receiver_span.clone(),
                        field: *field,
                        field_span: field_span.clone(),
                        subscript_ty,
                    }))
                } else {
                    Ok(None)
                }
            }
            VariantPayloadLayout { .. } | VariantPayloadStorage { .. } | HaveTrait { .. } => {
                unreachable!("evidence and trait constraints are handled by the caller")
            }
        }
    }

    fn unify_mut_must_be_at_least_or_equal(
        &mut self,
        current: MutType,
        current_span: Location,
        target: MutType,
        target_span: Location,
        ctx: MutabilityMustBeContext,
        sub_or_same: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        // The same shape relates no modes.
        if sub_or_same == SubOrSameType::SameShape {
            return Ok(());
        }
        let current_mut = self.normalize_mut_type(current);
        let target_mut = self.normalize_mut_type(target);
        // A mode that is by value because nothing decided it can be decided by an annotation.
        let by_default = self.is_by_default(current_span, ctx);
        // Note: here is the truth table of the constant/mutable relationship between
        // current and target, when sub_or_same is SubType:
        //            | cur cst | cur mut
        // -----------|---------|---------
        // target cst |   ok    |   ok
        // target mut |   err   |   ok
        // For either same-type relation, the table is a perfect diagonal.
        use MutType::*;
        use MutabilityMustBeWhat::*;
        match (current_mut, target_mut) {
            (Variable(current), Variable(target)) => {
                if sub_or_same == SubOrSameType::SubType {
                    // An inequality keeps its direction: making the two one would give the
                    // lesser the bounds of the greater.
                    if current != target {
                        self.mut_inequalities.push(MutInequality {
                            current,
                            current_span,
                            target,
                            target_span,
                            ctx,
                        });
                    }
                    return Ok(());
                }
                self.mut_unification_table
                    .unify_var_var(current, target)
                    .map_err(|_| {
                        internal_compilation_error!(MutabilityMustBe {
                            source_span: current_span,
                            reason_span: target_span,
                            what: Equal,
                            ctx,
                            by_default: false,
                        })
                    })?;
                self.propagate_mut_inequalities()
            }
            (Variable(current), Resolved(target)) => {
                self.unify_mut_current_variable(
                    current,
                    current_span,
                    target,
                    target_span,
                    ctx,
                    sub_or_same,
                )?;
                self.propagate_mut_inequalities()
            }
            (Resolved(current), Variable(target))
                if sub_or_same == SubOrSameType::SubType
                    && ctx == MutabilityMustBeContext::Value
                    && self.is_open_receiver(target) =>
            {
                let var = self.mut_unification_table.new_key(Some(current));
                self.mut_inequalities.push(MutInequality {
                    current: var,
                    current_span,
                    target,
                    target_span,
                    ctx,
                });
                Ok(())
            }
            (Resolved(current), Variable(target)) => {
                self.unify_mut_target_variable(
                    current,
                    current_span,
                    target,
                    target_span,
                    ctx,
                    sub_or_same,
                )?;
                self.propagate_mut_inequalities()
            }
            (Resolved(current), Resolved(target)) => {
                use SubOrSameType::*;
                if match sub_or_same {
                    // Check mutability value coercion.
                    SubType => current < target,
                    // Must be exactly the same.
                    SameTypeWithSubEffects | SameType => current != target,
                    SameShape => false,
                } {
                    Err(internal_compilation_error!(MutabilityMustBe {
                        source_span: current_span,
                        reason_span: target_span,
                        what: match sub_or_same {
                            SubType => Mutable,
                            SameTypeWithSubEffects | SameShape | SameType => Equal,
                        },
                        ctx,
                        by_default,
                    }))
                } else {
                    Ok(())
                }
            }
        }
    }

    pub fn unify_mut_current_variable(
        &mut self,
        current: MutVar,
        source_span: Location,
        target: MutVal,
        reason_span: Location,
        ctx: MutabilityMustBeContext,
        sub_or_same: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        use MutabilityMustBeWhat::*;
        use SubOrSameType::*;
        match sub_or_same {
            SubType => {
                // Target is resolved, if it is constant, we are done as anything can be used as constant.
                if target == MutVal::constant() {
                    Ok(())
                } else {
                    // If it is mutable, current must be mutable as well.
                    self.mut_unification_table
                        .unify_var_value(current, Some(MutVal::mutable()))
                        .map_err(|_| {
                            internal_compilation_error!(MutabilityMustBe {
                                source_span,
                                reason_span,
                                what: Mutable,
                                ctx,
                                by_default: false,
                            })
                        })
                }
            }
            SameShape => Ok(()),
            SameTypeWithSubEffects | SameType => self
                .mut_unification_table
                .unify_var_value(current, Some(target))
                .map_err(|_| {
                    internal_compilation_error!(MutabilityMustBe {
                        source_span,
                        reason_span,
                        what: Equal,
                        ctx,
                        by_default: false,
                    })
                }),
        }
    }

    pub fn unify_mut_target_variable(
        &mut self,
        current: MutVal,
        reason_span: Location,
        target: MutVar,
        source_span: Location,
        ctx: MutabilityMustBeContext,
        sub_or_same: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        use MutabilityMustBeWhat::*;
        use SubOrSameType::*;
        match sub_or_same {
            SubType => {
                // Current is resolved, if it is mutable, we are done as it can be used for anything.
                if current == MutVal::mutable() {
                    Ok(())
                } else {
                    // If it is constant, target must be constant as well.
                    self.mut_unification_table
                        .unify_var_value(target, Some(MutVal::constant()))
                        .map_err(|_| {
                            internal_compilation_error!(MutabilityMustBe {
                                source_span,
                                reason_span,
                                what: Constant,
                                ctx,
                                by_default: false,
                            })
                        })
                }
            }
            SameShape => Ok(()),
            SameTypeWithSubEffects | SameType => self
                .mut_unification_table
                .unify_var_value(target, Some(current))
                .map_err(|_| {
                    internal_compilation_error!(MutabilityMustBe {
                        source_span,
                        reason_span,
                        what: Equal,
                        ctx,
                        by_default: false,
                    })
                }),
        }
    }

    /// Derivation erases the effects of its input, so that its dictionaries can be shared. An impl
    /// from source that a derivation needs for a member may however require something of these
    /// effects: apply such impls here, where the real effects are known. A derivable trait has no
    /// output and a member's impl cannot perform an effect its trait does not expose, so what
    /// remains is valid for every effect.
    fn check_effects_through_derivation(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        span: Location,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        if input_tys.iter().all(|ty| ty.inner_effect_vars().is_empty()) {
            return Ok(());
        }
        let trait_def = trait_solver.trait_def(trait_id);
        if trait_def.derivers.is_empty()
            || trait_def.output_type_count() != 0
            || !trait_def.output_effect_names.is_empty()
        {
            return Ok(());
        }
        let derivers = trait_def.derivers.clone();
        let members_of = |ty: Type, trait_solver: &TraitSolver<'_>| {
            derivers
                .iter()
                .flat_map(|deriver| deriver.derived_members(ty, trait_solver))
                .collect::<Vec<_>>()
        };
        let mut seen = FxHashSet::default();
        let mut pending = input_tys
            .iter()
            .flat_map(|ty| members_of(*ty, trait_solver))
            .collect::<Vec<_>>();
        while let Some(ty) = pending.pop() {
            if ty.inner_effect_vars().is_empty() || !seen.insert(ty) {
                continue;
            }
            let member = [ty];
            if trait_solver
                .resolve_application_symbolically(trait_id, &member, &[], &[], span)?
                .is_some()
            {
                self.resolve_trait_application(
                    trait_id,
                    &member,
                    &[],
                    &[],
                    span,
                    trait_solver,
                    arena,
                )?;
            } else {
                pending.extend(members_of(ty, trait_solver));
            }
        }
        Ok(())
    }

    /// Whether a `Value` application with these normalized inputs is already expanded.
    fn is_expanded_value_application(
        &mut self,
        inputs: &[Type],
    ) -> Result<bool, InternalCompilationError> {
        // Normalization does not touch the table, so set it aside rather than copy its rows.
        let expanded = mem::take(&mut self.expanded_value_applications);
        let mut found = Ok(false);
        for row in &expanded {
            match self.normalize_types(row) {
                Ok(row) if row == inputs => {
                    found = Ok(true);
                    break;
                }
                Ok(_) => {}
                Err(error) => {
                    found = Err(error);
                    break;
                }
            }
        }
        self.expanded_value_applications = expanded;
        found
    }

    /// Resolve a trait application whose inputs are known: relate its outputs to those of the
    /// implementation the solver selects, output effects by their polarity. A blanket
    /// implementation is instantiated here, its constraints becoming obligations, so that its
    /// outputs keep their variables; other implementations have constant outputs.
    #[allow(clippy::too_many_arguments)]
    fn resolve_trait_application(
        &mut self,
        trait_id: TraitId,
        input_tys: &[Type],
        output_tys: &[Type],
        output_effs: &[EffType],
        span: Location,
        trait_solver: &mut TraitSolver<'_>,
        arena: &mut NodeArena,
    ) -> Result<(), InternalCompilationError> {
        // `Value` has no outputs: an application equal to one already expanded has nothing to add.
        let value_application = if trait_id == trait_solver.std_trait_id(VALUE_TRAIT_NAME) {
            Some(self.normalize_types(input_tys)?)
        } else {
            None
        };
        if let Some(inputs) = &value_application
            && self.is_expanded_value_application(inputs)?
        {
            return Ok(());
        }
        let (impl_output_tys, impl_output_effs) = match trait_solver
            .resolve_application_symbolically(trait_id, input_tys, output_tys, output_effs, span)?
        {
            Some(application) => {
                if let Some(inputs) = value_application {
                    self.expanded_value_applications.push(inputs);
                }
                let mut subst: InstSubst = Default::default();
                let mut add_fresh_vars =
                    |ty_vars: Vec<TypeVar>, eff_vars: FxHashSet<EffectVar>, this: &mut Self| {
                        for var in ty_vars {
                            if var.name() >= application.type_var_base
                                && !subst.0.contains_key(&var)
                            {
                                subst.0.insert(var, Type::variable(this.fresh_type_var()));
                            }
                        }
                        for var in eff_vars {
                            if var.name() >= application.effect_var_base
                                && !subst.1.contains_key(&var)
                            {
                                subst
                                    .1
                                    .insert(var, EffType::single_variable(this.fresh_effect_var()));
                            }
                        }
                    };
                for ty in &application.output_tys {
                    add_fresh_vars(ty.inner_ty_vars(), ty.inner_effect_vars(), self);
                }
                for eff in &application.output_effs {
                    let mut vars = FxHashSet::default();
                    eff.fill_with_inner_effect_vars(&mut vars);
                    add_fresh_vars(vec![], vars, self);
                }
                for obligation in &application.obligations {
                    let mut vars = FxHashSet::default();
                    obligation.fill_with_inner_effect_vars(&mut vars);
                    add_fresh_vars(obligation.inner_ty_vars(), vars, self);
                }
                for ty in &application.input_tys {
                    add_fresh_vars(ty.inner_ty_vars(), ty.inner_effect_vars(), self);
                }
                let mut mapper = BitmapInstantiationMapper::new(&subst);
                // Selection saw the inputs in a scratch solver: their effects must really fit the
                // impl, which may require two of them to be equal.
                for (imp_input_ty, input_ty) in application.input_tys.iter().zip(input_tys) {
                    let imp_input_ty = imp_input_ty.map(&mut mapper);
                    self.unify_same_type_with_sub_effects(imp_input_ty, span, *input_ty, span)?;
                }
                let impl_output_tys = instantiate_types(&application.output_tys, &mut mapper);
                let impl_output_effs = application
                    .output_effs
                    .iter()
                    .map(|eff| mapper.map_effect_type(eff))
                    .collect::<Vec<_>>();
                // What the impl requires, this application must provide: report it here.
                let obligations = application
                    .obligations
                    .iter()
                    .map(|obligation| {
                        obligation
                            .map(&mut mapper)
                            .instantiate_location_cloned(span)
                    })
                    .collect::<Vec<_>>();
                self.obligations.extend(obligations);
                (impl_output_tys, impl_output_effs)
            }
            None => {
                self.check_effects_through_derivation(
                    trait_id,
                    input_tys,
                    span,
                    trait_solver,
                    arena,
                )?;
                // `Value` has no outputs, and its effects are only known once inference is over:
                // select it here by the types, and check its effects when its dictionary is
                // elaborated, where open effects have taken their least solution.
                let erased_input_tys;
                let input_tys = if trait_id == trait_solver.std_trait_id(VALUE_TRAIT_NAME)
                    && input_tys
                        .iter()
                        .any(|ty| !ty.inner_effect_vars().is_empty())
                {
                    erased_input_tys = instantiate_types(input_tys, &mut EffectErasingMapper);
                    &erased_input_tys[..]
                } else {
                    input_tys
                };
                trait_solver.solve_application_outputs(
                    trait_id,
                    input_tys,
                    output_tys,
                    output_effs,
                    span,
                    arena,
                )?
            }
        };
        assert_eq!(output_tys.len(), impl_output_tys.len());
        // The output types are those of the implementation, effects included: unlike its
        // output effects, they have no polarity by which a request could differ from them.
        for (cur_ty, exp_ty) in output_tys.iter().zip(impl_output_tys.iter()) {
            self.unify_same_type(*cur_ty, span, *exp_ty, span)?;
        }
        assert_eq!(output_effs.len(), impl_output_effs.len());
        let polarities = trait_solver.output_effect_polarities(trait_id);
        for (index, ((cur_eff, exp_eff), polarity)) in output_effs
            .iter()
            .zip(impl_output_effs.iter())
            .zip(polarities)
            .enumerate()
        {
            let origin = trait_solver.output_effect_origin(trait_id, index, span);
            self.relate_trait_output_effect(exp_eff, cur_eff, polarity, span, origin)?;
        }
        Ok(())
    }

    /// Relate an implementation's output effect to the requested one by the output's polarity:
    /// an effect the methods perform may be smaller than requested, one they receive larger.
    pub(crate) fn relate_trait_output_effect(
        &mut self,
        impl_eff: &EffType,
        requested_eff: &EffType,
        polarity: EffectPolarity,
        span: Location,
        origin: EffectConstraintOrigin,
    ) -> Result<(), InternalCompilationError> {
        match polarity {
            EffectPolarity::Positive => self.effects.add_effect_inclusion_with_origin(
                impl_eff,
                span,
                requested_eff,
                span,
                origin,
            ),
            EffectPolarity::Negative => self.effects.add_effect_inclusion_with_origin(
                requested_eff,
                span,
                impl_eff,
                span,
                origin,
            ),
            EffectPolarity::Invariant => self.effects.unify_same_effect_with_origin(
                impl_eff,
                span,
                requested_eff,
                span,
                origin,
            ),
        }
    }

    /// Make current and target the same effect type.
    pub fn unify_same_effect(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.effects
            .unify_same_effect(current, current_span, target, target_span)
    }

    pub fn add_effect_inclusion(
        &mut self,
        current: &EffType,
        current_span: Location,
        target: &EffType,
        target_span: Location,
    ) -> Result<(), InternalCompilationError> {
        self.effects
            .add_effect_inclusion(current, current_span, target, target_span)
    }

    fn unify_subscript_member_effects(
        &mut self,
        current: Option<&SubscriptMemberType>,
        current_span: Location,
        target: Option<&SubscriptMemberType>,
        target_span: Location,
        sub_or_same: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        let Some(target) = target else {
            return Ok(());
        };
        let Some(current) = current else {
            return Ok(());
        };
        match sub_or_same {
            SubOrSameType::SameType => {
                self.unify_same_effect(&current.effects, current_span, &target.effects, target_span)
            }
            SubOrSameType::SubType | SubOrSameType::SameTypeWithSubEffects => self
                .add_effect_inclusion(&current.effects, current_span, &target.effects, target_span),
            SubOrSameType::SameShape => Ok(()),
        }
    }

    pub fn finalize_effects(&mut self) -> Result<(), InternalCompilationError> {
        self.effects.finalize()
    }

    /// The atoms that `eff` holds at least, see [`EffectSolver::least_atoms`].
    pub(super) fn effect_least_atoms(&mut self, eff: &EffType) -> EffType {
        self.effects.least_atoms(eff)
    }

    /// The largest row that `eff` may be, see [`EffectSolver::ceiling_of`].
    pub(super) fn effect_ceiling(&mut self, eff: &EffType) -> Option<EffType> {
        self.effects.ceiling_of(eff)
    }

    /// Add the effects that every solution has, see [`EffectSolver::settle_disjunctions`].
    pub(crate) fn settle_effect_disjunctions(&mut self) -> Result<(), InternalCompilationError> {
        self.effects.settle_disjunctions()
    }

    /// Finalize effects to read them as published, see [`EffectSolver::finalize_for_reading`].
    pub(crate) fn finalize_effects_for_reading(&mut self) -> Result<(), InternalCompilationError> {
        self.effects.finalize_for_reading()
    }

    /// The number of effect variables, which is the name of the next fresh one.
    pub(crate) fn effect_var_count(&self) -> u32 {
        self.effects.var_count()
    }

    /// Fix the effect variables named from `start` on, which nothing else observes, at their
    /// least solution.
    pub(crate) fn minimize_effects_from(
        &mut self,
        start: u32,
    ) -> Result<(), InternalCompilationError> {
        let observable = (0..start).map(EffectVar::new).collect();
        self.effects.minimize_except(&observable)
    }

    fn observable_effect_vars(
        &mut self,
        observable: &ObservableEffects,
    ) -> Result<FxHashSet<EffectVar>, InternalCompilationError> {
        let mut vars = FxHashSet::default();
        for ty in self.substitute_in_types(&observable.tys)? {
            ty.fill_with_inner_effect_vars(&mut vars);
        }
        for eff in &observable.effs {
            let eff = self.substitute_in_effect_type(eff);
            eff.fill_with_inner_effect_vars(&mut vars);
        }
        for ty in self.substitute_in_types(&observable.values)? {
            let mut polarities = EffectVarPolarities::default();
            polarities.visit(ty, true);
            let performed = polarities.positive_only();
            let mut given = ty.inner_effect_vars();
            given.retain(|var| !performed.contains(var));
            vars.extend(given);
        }
        Ok(vars)
    }

    /// Fix the effect variables that nothing outside the inferred code determines at their
    /// least solution.
    ///
    /// The determined variables are the least set that holds those of `observable`; the outputs of
    /// a requirement whose inputs are all determined, as a caller's implementation gives them; and
    /// what a requirement on the structure of a type names. Variables are the same up to the
    /// equalities that the solver holds; a bound does not determine.
    ///
    /// A variable that is not determined and that an input of a requirement names is
    /// ambiguous: no call says what it is. It takes its least solution, with the variables
    /// that no requirement names, unless it is a written generic, which is an error. Once it
    /// has its solution, the outputs of its requirement are determined in turn, so an output
    /// is only given a solution when requirements determine one another in a circle.
    pub(crate) fn minimize_unobservable_effects(
        &mut self,
        observable: &ObservableEffects,
    ) -> Result<(), InternalCompilationError> {
        self.effects.settle_disjunctions()?;
        self.normalize_remaining_constraints()?;
        // Per requirement on types still to know, or that the caller supplies, the classes of
        // its inputs and of its outputs.
        let constraints = self.remaining_ty_constraints.to_vec();
        let mut applications = Vec::new();
        for constraint in &constraints {
            if constraint.inner_ty_vars().is_empty() && !self.is_callers_application(constraint)? {
                continue;
            }
            let mut inputs = FxHashSet::default();
            let mut outputs = FxHashSet::default();
            match constraint {
                PubTypeConstraint::HaveTrait {
                    input_tys,
                    output_tys,
                    output_effs,
                    ..
                } => {
                    for ty in input_tys {
                        ty.fill_with_inner_effect_vars(&mut inputs);
                    }
                    for ty in output_tys {
                        ty.fill_with_inner_effect_vars(&mut outputs);
                    }
                    for eff in output_effs {
                        eff.fill_with_inner_effect_vars(&mut outputs);
                    }
                }
                _ => constraint.fill_with_inner_effect_vars(&mut outputs),
            }
            let inputs = inputs.into_iter().sorted().collect::<Vec<_>>();
            applications.push((inputs, outputs, constraint.use_site()));
        }
        for (inputs, outputs, _) in &mut applications {
            for var in inputs.iter_mut() {
                *var = self.effects.class_root(*var);
            }
            *outputs = outputs
                .iter()
                .map(|var| self.effects.class_root(*var))
                .collect();
        }
        // The variables that are determined, or ambiguous with their solution chosen.
        let mut known = FxHashSet::default();
        for var in self.observable_effect_vars(observable)? {
            known.extend(self.effects.live_vars(var));
        }
        let mut ambiguous = FxHashSet::default();
        loop {
            loop {
                let count = known.len();
                for (inputs, outputs, _) in &applications {
                    if inputs.iter().all(|var| known.contains(var)) {
                        known.extend(outputs.iter().copied());
                    }
                }
                if known.len() == count {
                    break;
                }
            }
            // The inputs still unknown: those that no requirement gives, or all of them if
            // requirements only give them to one another.
            let mut pending = Vec::new();
            for (inputs, _, site) in &applications {
                for var in inputs {
                    if !known.contains(var) && !pending.iter().any(|(other, _)| other == var) {
                        pending.push((*var, *site));
                    }
                }
            }
            if pending.is_empty() {
                break;
            }
            let given = |var: &EffectVar| {
                applications
                    .iter()
                    .any(|(_, outputs, _)| outputs.contains(var))
            };
            if pending.iter().any(|(var, _)| !given(var)) {
                pending.retain(|(var, _)| !given(var));
            }
            for (var, site) in pending {
                if let Some(name) = self.effects.rigid_name(var) {
                    return Err(internal_compilation_error!(AmbiguousEffectGeneric {
                        name,
                        span: site,
                    }));
                }
                ambiguous.insert(var);
                known.insert(var);
            }
        }
        let determined = known
            .into_iter()
            .filter(|var| !ambiguous.contains(var))
            .collect();
        self.effects.minimize_except(&determined)
    }

    /// Reject a type whose effects would combine two declared effect variables in one row, which
    /// no effect set can express.
    pub(crate) fn check_declared_effects_not_combined(
        &mut self,
        ty: &FnType,
        span: Location,
    ) -> Result<(), InternalCompilationError> {
        struct Rows(Vec<EffType>);
        impl TypeInnerVisitor for Rows {
            fn visit_eff_ty(&mut self, eff_ty: &EffType) {
                self.0.push(eff_ty.clone());
            }
        }
        let mut rows = OncePerType::new(Rows(Vec::new()));
        ty.visit(&mut rows);
        for row in rows.visitor.0 {
            if let Some((first, second)) = self.effects.combined_declared_variables(&row) {
                return Err(internal_compilation_error!(EffectVariablesCombined {
                    first,
                    second,
                    span,
                }));
            }
        }
        Ok(())
    }

    /// Whether effects are read through their publication view, see
    /// [`Self::finalize_effects`].
    pub(crate) fn effects_finalized(&self) -> bool {
        self.effects.is_finalized()
    }

    /// Return to reading effects as before [`Self::finalize_effects`], for a
    /// solver whose inference goes on after a query read its published effects.
    pub(crate) fn restore_effects_finalized(&mut self, finalized: bool) {
        self.effects.set_finalized(finalized);
    }
}

/// Reads the structure of types for [`UnifiedTypeInference::unify_same_structures`]: the types
/// without their effects, a twin variable standing for each type variable.
struct StructureReading<'a> {
    inference: &'a mut UnifiedTypeInference,
    twins: FxHashMap<TypeVar, TypeVar>,
    /// Each variable read, its twin, and the site of the types that first held it.
    read: Vec<(TypeVar, TypeVar, Location)>,
}

impl StructureReading<'_> {
    fn read(
        &mut self,
        tys: &[Type],
        site: Location,
    ) -> Result<Vec<Type>, InternalCompilationError> {
        let tys = self
            .inference
            .normalize_types(tys)
            .map_err(|error| error.locate_limit(site))?;
        let read = self.read.len();
        let tys = instantiate_types(&tys, self);
        for (_, _, read_site) in &mut self.read[read..] {
            *read_site = site;
        }
        Ok(tys)
    }
}

impl TypeMapper for StructureReading<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        let var = { ty.data().as_variable().copied() };
        let Some(var) = var else {
            return ty;
        };
        let twin = *self.twins.entry(var).or_insert_with(|| {
            let twin = self.inference.fresh_type_var();
            self.read.push((var, twin, Location::new_synthesized()));
            twin
        });
        Type::variable(twin)
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, _eff_ty: &EffType) -> EffType {
        EffType::empty()
    }
}

/// Gives a new effect to each effect place of one type constructor, leaving its parts as they
/// are, for [`UnifiedTypeInference::structure_copy`].
struct FreshEffects<'a> {
    inference: &'a mut UnifiedTypeInference,
}

impl TypeMapper for FreshEffects<'_> {
    fn map_type(&mut self, ty: Type) -> Type {
        ty
    }

    fn map_mut_type(&mut self, mut_ty: MutType) -> MutType {
        mut_ty
    }

    fn map_effect_type(&mut self, _eff_ty: &EffType) -> EffType {
        EffType::single_variable(self.inference.fresh_effect_var())
    }

    fn affects_type(&mut self, _ty: Type) -> bool {
        false
    }
}

/// Merges two requirements of one projection, whose arguments and results are the same types.
/// A member that only `incoming` has comes with how it takes the arguments.
fn merge_projection_subscript_member_requirements(
    existing: &mut SubscriptType,
    incoming: SubscriptType,
) {
    let mut args = mem::take(&mut existing.args);
    for (arg, incoming_arg) in args.iter_mut().zip(&incoming.args) {
        if existing.ref_member.is_none() && incoming.ref_member.is_some() {
            arg.ref_mut_ty = incoming_arg.ref_mut_ty;
        }
        if existing.mut_member.is_none() && incoming.mut_member.is_some() {
            arg.mut_mut_ty = incoming_arg.mut_mut_ty;
        }
    }
    let mut ref_member = existing.ref_member.take();
    let mut mut_member = existing.mut_member.take();
    merge_subscript_member_requirement(&mut ref_member, incoming.ref_member);
    merge_subscript_member_requirement(&mut mut_member, incoming.mut_member);
    *existing = SubscriptType::new(args, existing.ret, ref_member, mut_member);
}

fn merge_subscript_member_requirement(
    existing: &mut Option<SubscriptMemberType>,
    incoming: Option<SubscriptMemberType>,
) {
    match (existing, incoming) {
        (_, None) => {}
        (slot @ None, Some(incoming)) => *slot = Some(incoming),
        (Some(existing), Some(incoming)) => {
            // Both requirements hold: the member must satisfy the stronger convention.
            existing.result_convention =
                existing.result_convention.meet(incoming.result_convention);
        }
    }
}

fn constraint_solve_priority(constraint: &PubTypeConstraint, trait_solver: &TraitSolver<'_>) -> u8 {
    match constraint {
        PubTypeConstraint::TupleAtIndexIs { .. } | PubTypeConstraint::TypeHasVariant { .. } => 0,
        PubTypeConstraint::HaveTrait { trait_id, .. }
            if *trait_id == trait_solver.std_trait_id(REPR_TRAIT_NAME) =>
        {
            1
        }
        PubTypeConstraint::ProjectionSubscriptIs { .. } => 5,
        PubTypeConstraint::VariantPayloadLayout { .. }
        | PubTypeConstraint::VariantPayloadStorage { .. } => 95,
        PubTypeConstraint::HaveTrait {
            output_tys,
            output_effs,
            ..
        } if !output_tys.is_empty() || !output_effs.is_empty() => 10,
        PubTypeConstraint::HaveTrait { trait_id, .. }
            if *trait_id == trait_solver.std_trait_id(FROM_ITERATOR_TRAIT_NAME) =>
        {
            20
        }
        PubTypeConstraint::HaveTrait { trait_id, .. }
            if *trait_id == trait_solver.std_trait_id(VALUE_TRAIT_NAME) =>
        {
            90
        }
        PubTypeConstraint::HaveTrait { .. } => 50,
    }
}

/// Prefer shaped trait inputs over bare variables at the same solver priority. A structural
/// requirement can decompose into obligations for its members (for example `Value<(A,)>` needs
/// `Value<A>`), while solving the bare obligation first cannot make the structural one progress.
/// This is semantic ordering and deliberately does not inspect interned type identities.
fn constraint_solve_specificity(constraint: &PubTypeConstraint) -> u8 {
    match constraint {
        PubTypeConstraint::HaveTrait { input_tys, .. }
            if input_tys
                .iter()
                .any(|ty| !matches!(&*ty.data(), TypeKind::Variable(_))) =>
        {
            0
        }
        _ => 1,
    }
}

impl Snapshotting for UnifiedTypeInference {
    type Snapshot = UnifiedTypeInferenceSnapshot;
    fn snapshot(&mut self) -> Self::Snapshot {
        UnifiedTypeInference::snapshot(self)
    }
    fn rollback_to(&mut self, snapshot: Self::Snapshot) {
        UnifiedTypeInference::rollback_to(self, snapshot);
    }
    fn commit(&mut self, snapshot: Self::Snapshot) {
        UnifiedTypeInference::commit(self, snapshot);
    }
}

#[cfg(test)]
mod effect_class_tests {
    use super::*;
    use crate::{
        module::{LocalTraitId, ModuleId},
        types::effects::{PrimitiveEffect, effect},
    };

    #[test]
    fn effects_that_a_limit_makes_equal_take_their_bounds_together() {
        let mut inference = UnifiedTypeInference::new_with_ty_vars(0);
        let span = Location::new_synthesized();
        let trait_id = TraitId::new(ModuleId::new(0), LocalTraitId::new(0));
        let first = Type::unit();
        let second = Type::tuple([first]);
        let limited = EffType::single_variable(inference.fresh_effect_var());
        let pure = EffType::single_variable(inference.fresh_effect_var());
        inference
            .unify_same_effect(&pure, span, &EffType::empty(), span)
            .unwrap();
        let states = |input, row: &EffType| {
            let row = vec![row.clone()];
            (
                vec![None],
                PubTypeConstraint::new_have_trait(trait_id, vec![input], vec![], row, span),
            )
        };
        let statements = vec![
            states(first, &limited),
            states(first, &effect(PrimitiveEffect::Read)),
            states(second, &pure),
        ];
        let limit = (EffectPolarity::Positive, EffType::empty(), span);
        let bounds = inference
            .group_bounds
            .entry((trait_id, vec![first], 0))
            .or_default();
        bounds.limits.push(limit);

        let mut taken = Vec::new();
        let waits = inference
            .take_effect_class(
                &statements,
                (trait_id, vec![first], 0, None),
                (&limited, span),
                None,
                span,
                &|_| vec![EffectPolarity::Positive],
                true,
                &mut taken,
            )
            .unwrap();
        assert!(waits.is_none());
        let inputs = taken.iter().map(|(_, inputs, ..)| inputs[0]);
        assert_eq!(inputs.collect_vec(), [first, second]);
    }
}

#[cfg(test)]
mod never_tests {
    use super::*;
    use crate::{
        std::{logic::bool_type, math::int_type},
        types::{
            effects::{PrimitiveEffect, effect},
            r#type::FnArgType,
        },
    };

    fn relate(
        inference: &mut UnifiedTypeInference,
        current: Type,
        expected: Type,
        relation: SubOrSameType,
    ) -> Result<(), InternalCompilationError> {
        let span = Location::new_synthesized();
        inference.unify_sub_or_same_type(
            current,
            span,
            expected,
            span,
            relation,
            &mut FxHashSet::default(),
        )
    }

    #[test]
    fn never_is_bottom_only_for_subtyping() {
        use SubOrSameType::*;
        for relation in [SubType, SameTypeWithSubEffects, SameType] {
            for other in [int_type(), Type::tuple(vec![Type::never()])] {
                let mut inference = UnifiedTypeInference::default();
                assert_eq!(
                    relate(&mut inference, Type::never(), other, relation).is_ok(),
                    relation == SubType,
                );
                assert!(relate(&mut inference, other, Type::never(), relation).is_err());
            }
            assert!(
                relate(
                    &mut UnifiedTypeInference::default(),
                    Type::never(),
                    Type::never(),
                    relation,
                )
                .is_ok()
            );
        }
    }

    #[test]
    fn never_inference_respects_direction_and_constraint_order() {
        use SubOrSameType::*;
        let unknown = Type::variable_id(0);
        for relation in [SubType, SameTypeWithSubEffects, SameType] {
            for never_first in [false, true] {
                // A bottom lower bound leaves the variable free; equality or an
                // upper bound of bottom fixes it, whichever constraint is first.
                for bottom_on_left in [false, true] {
                    let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
                    let bottom_relation = if bottom_on_left {
                        (Type::never(), unknown, relation)
                    } else {
                        (unknown, Type::never(), relation)
                    };
                    let integer_relation = (unknown, int_type(), SameType);
                    let constraints = if never_first {
                        [bottom_relation, integer_relation]
                    } else {
                        [integer_relation, bottom_relation]
                    };
                    let result = constraints
                        .into_iter()
                        .try_for_each(|(a, b, r)| relate(&mut inference, a, b, r));
                    let unconstrained = relation == SubType && bottom_on_left;
                    assert_eq!(result.is_ok(), unconstrained);
                    if unconstrained {
                        assert_eq!(inference.substitute_in_type(unknown).unwrap(), int_type());
                    }
                }
            }
            for (a, b) in [(unknown, Type::never()), (Type::never(), unknown)] {
                let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
                relate(&mut inference, a, b, relation).unwrap();
                let expected = if relation == SubType && a == Type::never() {
                    unknown
                } else {
                    Type::never()
                };
                assert_eq!(inference.substitute_in_type(unknown).unwrap(), expected);
            }
        }
    }

    #[test]
    fn never_callable_variance_preserves_effects_and_mutable_arguments() {
        use SubOrSameType::*;
        let bottom_result = Type::nullary_function_by_val(Type::never());
        let bool_result = Type::nullary_function_by_val(bool_type());
        let mut inference = UnifiedTypeInference::default();
        relate(&mut inference, bottom_result, bool_result, SubType).unwrap();
        assert!(relate(&mut inference, bool_result, bottom_result, SubType).is_err());
        for relation in [SameTypeWithSubEffects, SameType] {
            assert!(relate(&mut inference, bottom_result, bool_result, relation).is_err());
        }
        let fallible_bottom = Type::function_by_val_with_effects(
            [],
            Type::never(),
            effect(PrimitiveEffect::Fallible),
        );
        assert!(relate(&mut inference, fallible_bottom, bool_result, SubType).is_err());

        let accepting = |ty, mutable| {
            Type::function_type(FnType::new(
                vec![FnArgType::new(
                    ty,
                    MutType::resolved(if mutable {
                        MutVal::mutable()
                    } else {
                        MutVal::constant()
                    }),
                )],
                Type::unit(),
                no_effects(),
            ))
        };
        relate(
            &mut inference,
            accepting(int_type(), false),
            accepting(Type::never(), false),
            SubType,
        )
        .unwrap();
        assert!(
            relate(
                &mut inference,
                accepting(Type::never(), false),
                accepting(int_type(), false),
                SubType
            )
            .is_err()
        );
        for (a, b) in [(int_type(), Type::never()), (Type::never(), int_type())] {
            assert!(
                relate(
                    &mut inference,
                    accepting(a, true),
                    accepting(b, true),
                    SubType
                )
                .is_err()
            );
        }
    }
}

#[cfg(test)]
mod callable_subtyping_tests {
    use super::*;
    use crate::{
        std::{logic::bool_type, math::int_type},
        types::{
            effects::{PrimitiveEffect::Fallible, effect},
            r#type::FnArgType,
        },
    };

    fn accepting(
        arg: Type,
        mutable: impl Into<MutType>,
        effects: EffType,
        subscript: bool,
    ) -> Type {
        let args = vec![FnArgType::new(arg, mutable.into())];
        if subscript {
            Type::subscript_type(SubscriptType::new(
                args.into_iter().map(SubscriptArgType::from).collect(),
                Type::unit(),
                Some(SubscriptMemberType::new(
                    effects,
                    SubscriptMemberConvention::AddressorPlace,
                )),
                None,
            ))
        } else {
            Type::function_type(FnType::new(args, Type::unit(), effects))
        }
    }

    fn relates(current: Type, expected: Type, relation: SubOrSameType) -> bool {
        let span = Location::new_synthesized();
        UnifiedTypeInference::default()
            .unify_sub_or_same_type(
                current,
                span,
                expected,
                span,
                relation,
                &mut FxHashSet::default(),
            )
            .is_ok()
    }

    #[test]
    fn callable_subtyping_matches_read_write_model_and_is_transitive() {
        // A finite interpretation independent of structural comparison: bits stand
        // for observable values/behaviors. The callback sets contain a divergent
        // behavior, then an integer-returning one, then a failing one.
        let arguments = [
            (Type::never(), 0_u8),
            (int_type(), 0b00001),
            (bool_type(), 0b00010),
            (Type::nullary_function_by_val(Type::never()), 0b00100),
            (Type::nullary_function_by_val(int_type()), 0b01100),
            (
                Type::function_by_val_with_effects([], int_type(), effect(Fallible)),
                0b11100,
            ),
        ];
        for subscript in [false, true] {
            let mut cases = Vec::new();
            for (argument, values) in arguments {
                for mutable in [false, true] {
                    for fallible in [false, true] {
                        let effects = if fallible {
                            effect(Fallible)
                        } else {
                            no_effects()
                        };
                        cases.push((
                            accepting(argument, mutable, effects, subscript),
                            values,
                            mutable.then_some(values),
                            fallible,
                        ));
                    }
                }
            }
            let mut relation = vec![vec![false; cases.len()]; cases.len()];
            for (i, &(actual, reads, writes, fails)) in cases.iter().enumerate() {
                for (j, &(expected, inputs, outputs, may_fail)) in cases.iter().enumerate() {
                    let can_read = inputs & !reads == 0;
                    let can_write = writes
                        .is_none_or(|writes| outputs.is_some_and(|outputs| writes & !outputs == 0));
                    let modeled = can_read && can_write && (!fails || may_fail);
                    relation[i][j] = relates(actual, expected, SubOrSameType::SubType);
                    assert_eq!(
                        relation[i][j], modeled,
                        "read/write model disagrees for {actual:?} <: {expected:?}"
                    );
                }
            }
            for (i, row) in relation.iter().enumerate() {
                assert!(row[i]);
                for (j, &ij) in row.iter().enumerate() {
                    for (k, &jk) in relation[j].iter().enumerate() {
                        assert!(
                            !ij || !jk || row[k],
                            "non-transitive callable relation: {:?} <: {:?} <: {:?}",
                            cases[i].0,
                            cases[j].0,
                            cases[k].0
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn a_write_back_waits_for_the_mode_of_its_callable() {
        for subscript in [false, true] {
            for mutable in [false, true] {
                let mut inference = UnifiedTypeInference::default();
                let actual_mut = inference.mut_unification_table.new_key(None);
                let expected_mut = inference.mut_unification_table.new_key(None);
                let actual = accepting(
                    int_type(),
                    MutType::variable(actual_mut),
                    no_effects(),
                    subscript,
                );
                let expected = accepting(
                    Type::never(),
                    MutType::variable(expected_mut),
                    no_effects(),
                    subscript,
                );
                let span = Location::new_synthesized();
                // Reading widens `never` to `int`; writing `int` back to `never` does not hold,
                // which matters only once the callable is known to write.
                inference
                    .unify_sub_type(actual, span, expected, span)
                    .unwrap();
                let mode = if mutable {
                    MutVal::mutable()
                } else {
                    MutVal::constant()
                };
                inference
                    .mut_unification_table
                    .unify_var_value(actual_mut, Some(mode))
                    .unwrap();
                assert_eq!(inference.release_write_backs().is_err(), mutable);
            }
        }
    }

    #[test]
    fn callable_mutability_coercion_does_not_weaken_equality() {
        for subscript in [false, true] {
            let read = accepting(int_type(), false, no_effects(), subscript);
            let write = accepting(int_type(), true, no_effects(), subscript);
            assert!(relates(read, write, SubOrSameType::SubType));
            assert!(!relates(write, read, SubOrSameType::SubType));
            for relation in [
                SubOrSameType::SameType,
                SubOrSameType::SameTypeWithSubEffects,
            ] {
                assert!(!relates(read, write, relation));
                assert!(!relates(write, read, relation));
            }
        }
    }

    #[test]
    fn subscript_mutable_results_preserve_storage_type() {
        let narrow = Type::nullary_function_by_val(Type::never());
        let wide = Type::nullary_function_by_val(int_type());
        let fallible = Type::function_by_val_with_effects([], int_type(), effect(Fallible));
        for convention in [
            SubscriptMemberConvention::AddressorPlace,
            SubscriptMemberConvention::YieldedOnce,
        ] {
            let member = SubscriptMemberType::new(no_effects(), convention);
            let accessor = |ret, writable: bool| {
                Type::subscript_type(SubscriptType::new(
                    vec![FnArgType::new_by_val(Type::unit()).into()],
                    ret,
                    Some(member.clone()),
                    writable.then(|| member.clone()),
                ))
            };
            for (narrow, wide) in [(narrow, wide), (wide, fallible)] {
                assert!(!relates(
                    accessor(narrow, true),
                    accessor(wide, true),
                    SubOrSameType::SubType
                ));
                assert!(!relates(
                    accessor(narrow, true),
                    accessor(wide, true),
                    SubOrSameType::SameTypeWithSubEffects
                ));
                assert!(relates(
                    accessor(narrow, true),
                    accessor(wide, false),
                    SubOrSameType::SubType
                ));
                assert!(relates(
                    accessor(narrow, true),
                    accessor(narrow, true),
                    SubOrSameType::SubType
                ));
            }
        }
    }
}

#[cfg(test)]
mod recursive_tests {
    use super::*;
    use crate::{
        module::{LocalTypeDefId, ModuleId, TypeDefId},
        std::{logic::bool_type, math::int_type},
        types::{
            effects::{PrimitiveEffect, effect},
            r#type::{NamedType, store_types},
        },
    };
    use ustr::ustr;

    fn tail_first_list(payload: Type) -> Type {
        store_types(&[
            TypeKind::Variant(vec![
                (ustr("Nil"), Type::unit()),
                (ustr("Cons"), Type::new_local(1)),
            ]),
            TypeKind::Tuple(vec![Type::new_local(0), payload]),
        ])[0]
    }

    #[test]
    fn recursive_comparison_observes_inferred_payloads() {
        let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
        let span = Location::new_synthesized();
        let unknown = Type::variable_id(0);
        let generic = tail_first_list(unknown);
        let integers = tail_first_list(int_type());
        let booleans = tail_first_list(bool_type());

        inference
            .unify_same_type_with_sub_effects(generic, span, integers, span)
            .unwrap();
        assert_eq!(inference.substitute_in_type(unknown).unwrap(), int_type());
        assert_eq!(inference.substitute_in_type(generic).unwrap(), integers);
        // A later comparison sees the binding, and a failed comparison must not
        // leave a cycle assumption that would make a retry succeed.
        for _ in 0..2 {
            assert!(
                inference
                    .unify_sub_type(generic, span, booleans, span)
                    .is_err()
            );
        }
    }

    #[test]
    fn recursive_comparison_distinguishes_subtyping_from_equality() {
        // A<T> = Done | Next(Box<A<T>>, T). The named type's definition is not
        // consulted when comparing its arguments, so a synthetic id suffices.
        let recursive = |payload| {
            store_types(&[
                TypeKind::Variant(vec![
                    (ustr("Done"), Type::unit()),
                    (ustr("Next"), Type::new_local(1)),
                ]),
                TypeKind::Tuple(vec![Type::new_local(2), payload]),
                TypeKind::Named(NamedType {
                    def: TypeDefId::new(ModuleId::new(0), LocalTypeDefId::new(0)),
                    params: vec![Type::new_local(0)],
                    effect_params: vec![],
                }),
            ])[0]
        };
        let pure = Type::nullary_function_by_val(int_type());
        let fallible =
            Type::function_by_val_with_effects([], int_type(), effect(PrimitiveEffect::Fallible));
        let span = Location::new_synthesized();
        let mut inference = UnifiedTypeInference::default();
        inference
            .unify_sub_type(pure, span, fallible, span)
            .unwrap();
        // Traversing Box strengthens the active pair's relation. Skipping that
        // comparison would incorrectly allow the covariant callback widening.
        assert!(
            inference
                .unify_sub_type(recursive(pure), span, recursive(fallible), span)
                .is_err()
        );
    }
}

#[cfg(test)]
mod given_tests {
    use super::*;
    use crate::{
        module::{LocalTraitId, ModuleId, id::Id},
        types::effects::{Effect, PrimitiveEffect},
    };

    fn trait_id() -> TraitId {
        TraitId::new(ModuleId::new(0), LocalTraitId::new(0))
    }

    fn given(inputs: Vec<Type>, outputs: Vec<Type>) -> PubTypeConstraint {
        PubTypeConstraint::new_have_trait(
            trait_id(),
            inputs,
            outputs,
            vec![],
            Location::new_synthesized(),
        )
    }

    #[test]
    fn requirements_that_make_earlier_ones_equal_are_related_with_them() {
        let read = EffType::single_primitive(PrimitiveEffect::Read);
        let function = |effect| Type::function_by_val_with_effects([], Type::unit(), effect);
        // The last two make `x` and `y` equal without a change to how they are written, and so the
        // first two one application, whose outputs differ.
        let stated = |inference: &mut UnifiedTypeInference| {
            let x = function(read.union(&inference.effects.fresh_var_ty()));
            let y = function(read.union(&inference.effects.fresh_var_ty()));
            vec![
                given(vec![x], vec![function(EffType::empty())]),
                given(vec![y], vec![function(read.clone())]),
                given(vec![Type::unit()], vec![x]),
                given(vec![Type::unit()], vec![y]),
            ]
        };
        for order in (0..4).permutations(4) {
            let mut inference = UnifiedTypeInference::default();
            let requirements = stated(&mut inference);
            let ordered = order.iter().map(|index| requirements[*index].clone());
            let mut ordered = ordered.collect::<Vec<_>>();
            let mut other = inference.clone();
            assert!(
                inference
                    .reconcile_stated(&ordered, None, &|_| vec![])
                    .is_err(),
                "{order:?}"
            );
            assert!(
                other
                    .coalesce_constraint_outputs(&mut ordered, None, &|_| vec![])
                    .is_err(),
                "{order:?}"
            );
        }
    }

    #[test]
    fn installed_givens_reconcile_transitive_outputs_without_changing_ids() {
        let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
        let first = Type::variable_id(0);
        let second = Type::variable_id(1);
        let boolean = Type::primitive::<bool>();
        // The first equality makes the final pair's inputs equal on a later pass.
        inference.given_constraints = IdVec::from([
            given(vec![Type::unit()], vec![first]),
            given(vec![Type::unit()], vec![boolean]),
            given(vec![first], vec![second]),
            given(vec![boolean], vec![Type::unit()]),
        ]);
        inference.normalize_given_outputs(&|_| Vec::new()).unwrap();
        assert_eq!(inference.substitute_in_type(first).unwrap(), boolean);
        assert_eq!(inference.substitute_in_type(second).unwrap(), Type::unit());
        assert_eq!(inference.given_constraints.len(), 4);
        // They are kept as stated, and read through what inference knows.
        let givens = inference
            .substitute_in_constraints(inference.given_constraints.clone().as_slice())
            .unwrap();
        assert_eq!(givens[0], given(vec![Type::unit()], vec![boolean]));
        assert_eq!(givens[2], given(vec![boolean], vec![Type::unit()]));
    }

    #[test]
    fn installed_givens_reject_conflicting_unused_outputs() {
        let mut inference = UnifiedTypeInference {
            given_constraints: IdVec::from([
                given(vec![Type::unit()], vec![Type::unit()]),
                given(vec![Type::unit()], vec![Type::primitive::<bool>()]),
            ]),
            ..Default::default()
        };
        assert!(inference.normalize_given_outputs(&|_| Vec::new()).is_err());
        assert_eq!(inference.given_constraints.len(), 2);
    }

    #[test]
    fn possible_given_defers_without_binding_independent_inputs() {
        let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
        let unknown = Type::variable_id(0);
        let declared = Type::variable_id(1);
        inference
            .given_constraints
            .push(given(vec![Type::unit(), declared], vec![]));
        assert_eq!(
            inference
                .match_given(
                    trait_id(),
                    &[Type::unit(), unknown],
                    &[],
                    &[],
                    Location::new_synthesized(),
                    Default::default(),
                    &|_| Vec::new()
                )
                .unwrap(),
            GivenMatch::Deferred
        );
        assert_eq!(inference.substitute_in_type(unknown).unwrap(), unknown);
        assert_eq!(inference.substitute_in_type(declared).unwrap(), declared);
        assert!(!inference.given_used_by(LocalFunctionId::from_index(0), GivenId::new(0)));
        inference
            .unify_same_type_with_sub_effects(
                unknown,
                Location::new_synthesized(),
                declared,
                Location::new_synthesized(),
            )
            .unwrap();
        let inputs = inference.normalize_types(&[Type::unit(), unknown]).unwrap();
        assert_eq!(
            inference
                .match_given(
                    trait_id(),
                    &inputs,
                    &[],
                    &[],
                    Location::new_synthesized(),
                    Default::default(),
                    &|_| Vec::new()
                )
                .unwrap(),
            GivenMatch::Resolved
        );
    }

    /// Whether `E`, a written effect that one of two requirements determines, is ambiguous, whatever
    /// the order of `statements` and the moments at which the requirements are read again. The first
    /// requirement takes the effect `input` and gives `E`, the second takes `E` and gives `x`. Callers
    /// observe `seen`. Effects are given as `(atoms, variables)`, with `x` the variable 0.
    fn is_ambiguous_in_every_order(
        statements: &[EffectStatement],
        input: TestRow,
        seen: TestRow,
    ) -> bool {
        let span = Location::new_synthesized();
        let count = statements.len();
        let mut answers = FxHashSet::default();
        for (order, schedule) in (0..count)
            .permutations(count)
            .cartesian_product(0..1usize << count)
        {
            let mut inf = UnifiedTypeInference::new_with_ty_vars(2);
            let vars = [(); 3].map(|_| inf.effects.fresh_var());
            let written = inf.effects.fresh_rigid_var(Some(ustr::ustr("E")));
            let written = EffType::single_variable(written);
            let row = |(atoms, of): TestRow| {
                let mut row = EffType::multiple_primitive(atoms);
                for var in of {
                    row.insert(Effect::Variable(vars[*var]));
                }
                row
            };
            let callable =
                |effects: EffType| Type::function_type(FnType::new(vec![], Type::unit(), effects));
            let applications = [(row(input), written.clone()), (written, row((&[], &[0])))];
            for (index, (input, output)) in applications.into_iter().enumerate() {
                let inputs = vec![Type::variable_id(index as u32), callable(input)];
                let constraint = PubTypeConstraint::new_have_trait(
                    trait_id(),
                    inputs,
                    vec![],
                    vec![output],
                    span,
                );
                inf.remaining_ty_constraints.push(constraint);
            }
            for (step, index) in order.into_iter().enumerate() {
                match statements[index] {
                    EffectStatement::Within(lower, upper) => inf
                        .effects
                        .add_effect_inclusion(&row(lower), span, &row(upper), span)
                        .unwrap(),
                    EffectStatement::Equal(a, b) => {
                        // Types are related as inference has read them.
                        let [a, b] = [a, b].map(|side| {
                            let ty = callable(row(side));
                            inf.substitute_in_type(ty).unwrap()
                        });
                        inf.unify_same_type(a, span, b, span).unwrap();
                    }
                }
                if schedule >> step & 1 == 1 {
                    inf.normalize_remaining_constraints().unwrap();
                }
            }
            let observable = ObservableEffects {
                tys: vec![callable(row(seen))],
                ..ObservableEffects::default()
            };
            let result = inf.minimize_unobservable_effects(&observable);
            answers.insert(match result {
                Ok(()) => false,
                Err(error) => {
                    let is_ambiguous =
                        matches!(&*error, CompilationErrorImpl::AmbiguousEffectGeneric { .. });
                    assert!(is_ambiguous, "{error:?}");
                    true
                }
            });
        }
        assert_eq!(answers.len(), 1, "it depends on the order: {statements:?}");
        answers.contains(&true)
    }

    type TestRow = (&'static [PrimitiveEffect], &'static [usize]);

    #[derive(Clone, Copy, Debug)]
    enum EffectStatement {
        Within(TestRow, TestRow),
        Equal(TestRow, TestRow),
    }

    #[test]
    fn whether_a_written_effect_is_ambiguous_depends_on_no_order() {
        use EffectStatement::*;
        const READ: &[PrimitiveEffect] = &[PrimitiveEffect::Read];
        let [x, a, b]: [TestRow; 3] = [(&[], &[0]), (&[], &[1]), (&[], &[2])];
        let read: TestRow = (READ, &[]);
        let read_or_x: TestRow = (READ, &[0]);
        // `a = (read, x)` with `x ⊆ read` is `read`: nothing is unknown.
        let covered = [Equal(a, read_or_x), Within(x, read)];
        assert!(!is_ambiguous_in_every_order(&covered, a, a));
        // `x` is `read`.
        let fixed = [
            Within(x, a),
            Within(a, read),
            Within(read, a),
            Within(read, x),
        ];
        assert!(!is_ambiguous_in_every_order(&fixed, x, a));
        // `x` is `b`, which callers observe, also once both hold `read`.
        let equal = [Within(read, x), Within(read, b), Equal(x, b)];
        assert!(!is_ambiguous_in_every_order(&equal, x, b));
        // Callers observe `read`, to which `x` adds nothing: it is `a` or `b`, both within `read`.
        let hidden = [
            Within(a, read),
            Within(x, (&[], &[1, 2])),
            Within(b, (&[], &[])),
        ];
        assert!(is_ambiguous_in_every_order(&hidden, x, read_or_x));
    }

    #[test]
    fn duplicate_givens_reconcile_every_output_in_both_orders() {
        for reverse in [false, true] {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
            let output = Type::variable_id(0);
            let query_output = Type::variable_id(1);
            inference.given_constraints = IdVec::from([
                given(vec![Type::unit()], vec![output]),
                given(vec![Type::unit()], vec![Type::primitive::<bool>()]),
            ]);
            if reverse {
                inference.given_constraints.as_mut_slice().reverse();
            }
            assert_eq!(
                inference
                    .match_given(
                        trait_id(),
                        &[Type::unit()],
                        &[query_output],
                        &[],
                        Location::new_synthesized(),
                        Default::default(),
                        &|_| Vec::new()
                    )
                    .unwrap(),
                GivenMatch::Resolved
            );
            assert_eq!(
                inference.substitute_in_type(output).unwrap(),
                Type::primitive::<bool>()
            );
            assert_eq!(
                inference.substitute_in_type(query_output).unwrap(),
                Type::primitive::<bool>()
            );
        }
    }

    #[test]
    fn incompatible_duplicate_givens_are_rejected_in_both_orders() {
        for reverse in [false, true] {
            let mut inference = UnifiedTypeInference::new_with_ty_vars(1);
            inference.given_constraints = IdVec::from([
                given(vec![Type::unit()], vec![Type::unit()]),
                given(vec![Type::unit()], vec![Type::primitive::<bool>()]),
            ]);
            if reverse {
                inference.given_constraints.as_mut_slice().reverse();
            }
            assert!(
                inference
                    .match_given(
                        trait_id(),
                        &[Type::unit()],
                        &[Type::variable_id(0)],
                        &[],
                        Location::new_synthesized(),
                        Default::default(),
                        &|_| Vec::new()
                    )
                    .is_err()
            );
        }
    }

    #[test]
    fn exact_given_use_is_attributed_to_its_identity() {
        let mut inference = UnifiedTypeInference {
            given_constraints: IdVec::from([
                given(vec![Type::unit()], vec![]),
                given(vec![Type::primitive::<bool>()], vec![]),
            ]),
            ..Default::default()
        };
        inference.evidence_uses.enable();
        let origin = inference.evidence_uses.fresh_origin();
        let owner = LocalFunctionId::from_index(0);
        inference.evidence_uses.register(origin, owner);
        assert_eq!(
            inference
                .match_given(
                    trait_id(),
                    &[Type::primitive::<bool>()],
                    &[],
                    &[],
                    Location::new_synthesized(),
                    origin,
                    &|_| Vec::new()
                )
                .unwrap(),
            GivenMatch::Resolved
        );
        assert!(inference.given_used_by(owner, GivenId::new(1)));
        assert!(!inference.given_used_by(owner, GivenId::new(0)));
    }
}

impl FreshVariables for UnifiedTypeInference {
    fn fresh_type(&mut self) -> Type {
        Type::variable(self.fresh_type_var())
    }

    fn fresh_effect(&mut self) -> EffType {
        EffType::single_variable(self.fresh_effect_var())
    }
}

impl WrittenVariables for UnifiedTypeInference {
    fn type_variable(&mut self, ty: Type) -> Option<TypeVar> {
        // A type too large to substitute is left unnamed: naming is not worth an error.
        let ty = self.substitute_in_type(ty).ok()?;
        ty.data().as_variable().copied()
    }

    fn effect_class(&mut self, var: EffectVar) -> EffectVar {
        self.effects.class_root(var)
    }
}

/// Record `obligation` of the code in `stated_by_code` if it is on a trait with output effects and
/// new, see [`UnifiedTypeInference::record_stated`].
fn record_stated(
    stated_by_code: &mut StatedByCode,
    evidence_uses: &EvidenceUses,
    obligation: &PubTypeConstraint,
) {
    let PubTypeConstraint::HaveTrait {
        origin,
        output_effs,
        ..
    } = obligation
    else {
        return;
    };
    let Some(id) = origin.obligation() else {
        return;
    };
    if !output_effs.is_empty() {
        stated_by_code
            .entry(id)
            .or_insert_with(|| StatedObligation {
                obligation: obligation.clone(),
                by: evidence_uses.owners(*origin),
            });
    }
}

/// Whether a requirement of the functions `functions` is of the function `owner`: one of no
/// function is of every function, and every requirement is of no function.
fn is_of(functions: &[Option<LocalFunctionId>], owner: Option<LocalFunctionId>) -> bool {
    owner.is_none() || functions.contains(&owner) || functions.contains(&None)
}
