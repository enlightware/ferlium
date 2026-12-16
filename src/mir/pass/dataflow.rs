// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! What value analysis knows at each point of a function: which storage slots hold which
//! compile-time constants or bounded sets of possible outcomes.
//!
//! Analysis only — nothing here rewrites MIR. It answers one question for the folding pass: at this
//! call site, is every argument place fully known? Finite outcome domains also let it answer
//! which branches remain possible without evaluating opaque native functions.
//!
//! The model has two layers, because MIR is storage-explicit:
//!
//! - **Places.** A [`Root`] is an `alloca` result or a parameter. Root and field paths are interned
//!   as compact [`PlaceId`]s, so `store 5 to %r1.0` is known independently of `%r1.1` without
//!   cloning or hashing projection vectors in every flow state.
//! - **Registers.** Immutable register-to-place bindings (`alloca`, `subfield`) live once in the
//!   [`Analysis`]; only flow-dependent materialized values (`load`) live in each [`State`].
//!
//! **Escape is computed once, flow-insensitively, before the dataflow runs.** A root whose place
//! reaches any context this analysis does not model — a call argument, a `store` of the pointer
//! itself, an operation with no transfer function — is marked escaped, and escaped roots are never
//! tracked anywhere in the function. That is coarser than a flow-sensitive escape analysis and
//! deliberately so: the cost of being wrong here is unsound folding, while the cost of being coarse
//! is an unfolded call. The set of *modelled* operations is the whitelist; everything else escapes
//! its place operands.
//!
//! Folding and finite-domain branch simplification consume the same facts. An unreachable block
//! or edge is distinct from a reachable state with no known values and contributes nothing at joins.
#![allow(dead_code)]

use std::{borrow::Cow, cmp::Reverse, collections::BinaryHeap, hash::Hash, rc::Rc};

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use ustr::Ustr;

use crate::{
    define_id_type,
    emit_mir::lower_static_evidence,
    graph,
    hir::{
        function::{ArgConvention, arg_convention_at},
        value::LiteralValue,
    },
    mir::{
        self, BlockId, Function, Operation, OperationKind,
        terminator::TerminatorKind,
        value::ConstantId,
        value::{Constant, ParameterId, StaticEvidence, ValueId, same_literal_representation},
    },
    module::{
        FunctionId, ModuleEnv, ParentAccessor, ProjectionIndex, TraitDictionaryEntry,
        TraitDictionaryId,
        id::{Id, IdVec},
    },
    std::math::Int,
    types::{
        r#trait::TraitDictionaryEntryIndex,
        r#type::{CallImplType, Type, TypeKind},
    },
};

/// A root of addressable storage the analysis can track.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Root {
    /// Storage allocated by an `alloca` or `runtime_alloc` in this function.
    Alloca(ValueId),
    /// Storage owned by the caller and named by a parameter.
    Parameter(ParameterId),
    /// The cell a `dict_entry` materializes its entry into. Not storage the function allocated, but
    /// a place all the same, and the one devirtualization reads: an entry of a constant dictionary
    /// is a known function.
    DictEntry(ValueId),
}

define_id_type!(
    /// An interned storage path within one dataflow analysis.
    PlaceId
);

struct Place {
    root: Root,
    children: Vec<PlaceId>,
    depth: usize,
}

/// Immutable register-to-storage structure.
///
/// A dynamic `subfield` still has a known root, which escape analysis and diagnostics need, but no
/// exact [`PlaceId`] the folding analysis may safely read.
#[derive(Clone, PartialEq, Eq, Debug)]
enum PlaceBinding {
    Exact(PlaceId),
    Root(Root),
}

#[derive(Default)]
pub(crate) struct PlaceBindings {
    registers: FxHashMap<ValueId, PlaceBinding>,
    parameters: Vec<PlaceId>,
    places: Vec<Place>,
}

struct PlaceBuilder {
    bindings: PlaceBindings,
    roots: FxHashMap<Root, PlaceId>,
    fields: FxHashMap<(PlaceId, ProjectionIndex), PlaceId>,
}

impl PlaceBuilder {
    fn new(func: &Function) -> Self {
        let mut builder = Self {
            bindings: PlaceBindings::default(),
            roots: FxHashMap::default(),
            fields: FxHashMap::default(),
        };
        for index in 0..func.parameters().len() {
            let parameter = builder.intern_root(Root::Parameter(ParameterId::from_index(index)));
            builder.bindings.parameters.push(parameter);
        }
        builder
    }

    fn intern_root(&mut self, root: Root) -> PlaceId {
        if let Some(place) = self.roots.get(&root) {
            return *place;
        }
        let place = PlaceId::from_index(self.bindings.places.len());
        self.bindings.places.push(Place {
            root,
            children: Vec::new(),
            depth: 0,
        });
        self.roots.insert(root, place);
        place
    }

    fn intern_field(&mut self, parent: PlaceId, index: ProjectionIndex) -> PlaceId {
        if let Some(place) = self.fields.get(&(parent, index)) {
            return *place;
        }
        let place = PlaceId::from_index(self.bindings.places.len());
        self.bindings.places.push(Place {
            root: self.bindings.places[parent.as_index()].root,
            children: Vec::new(),
            depth: self.bindings.places[parent.as_index()].depth + 1,
        });
        self.bindings.places[parent.as_index()].children.push(place);
        self.fields.insert((parent, index), place);
        place
    }

    fn finish(self) -> PlaceBindings {
        self.bindings
    }
}

impl PlaceBindings {
    fn place_of(&self, operand: &mir::Value) -> Option<PlaceId> {
        match operand {
            mir::Value::Register(id) => match self.registers.get(id)? {
                PlaceBinding::Exact(place) => Some(*place),
                PlaceBinding::Root(_) => None,
            },
            mir::Value::Parameter(id) => self.parameters.get(id.as_index()).copied(),
            _ => None,
        }
    }

    pub(crate) fn root_of(&self, operand: &mir::Value) -> Option<Root> {
        match operand {
            mir::Value::Register(id) => self.root_of_register(*id),
            mir::Value::Parameter(id) => Some(Root::Parameter(*id)),
            _ => None,
        }
    }

    pub(crate) fn depth_of(&self, operand: &mir::Value) -> Option<usize> {
        match operand {
            mir::Value::Register(id) => match self.registers.get(id)? {
                PlaceBinding::Exact(place) => Some(self.places[place.as_index()].depth),
                PlaceBinding::Root(_) => None,
            },
            mir::Value::Parameter(id) => self
                .parameters
                .get(id.as_index())
                .map(|place| self.places[place.as_index()].depth),
            _ => None,
        }
    }

    pub(crate) fn root_of_register(&self, id: ValueId) -> Option<Root> {
        match self.registers.get(&id)? {
            PlaceBinding::Exact(place) => Some(self.root_of_place(*place)),
            PlaceBinding::Root(root) => Some(*root),
        }
    }

    fn root_of_place(&self, place: PlaceId) -> Root {
        self.places[place.as_index()].root
    }

    fn children(&self, place: PlaceId) -> &[PlaceId] {
        &self.places[place.as_index()].children
    }
}

/// A compile-time constant the analysis can carry.
///
/// Every flow state copy clones its facts, so heap payloads are shared rather than owned. Keeping
/// each payload within 24 bytes also gives this enum a tag word of its own: an inline
/// `StaticEvidence` would lend its tag byte as a niche for both this enum and [`Fact`], and
/// decoding and copying that packed layout made cloning facts slower despite the smaller size.
#[derive(Clone, Eq, Debug)]
pub(crate) enum Const {
    /// A trivially-copyable value, in the form a MIR constant pool holds.
    Literal(Rc<LiteralValue>),
    /// A known function, as a `dict_entry` on a constant dictionary resolves to.
    Function(FunctionId),
    /// A known trait dictionary.
    Dictionary(TraitDictionaryId),
    /// Recursively static hidden evidence.
    Evidence(Rc<StaticEvidence>),
    /// A dictionary entry function together with its closed hidden evidence.
    ClosedFunction {
        function: FunctionId,
        hidden_evidence: Rc<[StaticEvidence]>,
    },
    /// A symbolic discriminant, kept independent of compilation-session numeric tag ids.
    VariantTag(Ustr),
    /// A fresh array construction whose statically `TrivialCopy` elements are all known.
    Array {
        element_ty: Type,
        elements: Rc<[LiteralValue]>,
    },
}

impl PartialEq for Const {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Literal(left), Self::Literal(right)) => {
                Rc::ptr_eq(left, right) || same_literal_representation(left, right)
            }
            (Self::Function(left), Self::Function(right)) => left == right,
            (Self::Dictionary(left), Self::Dictionary(right)) => left == right,
            (Self::Evidence(left), Self::Evidence(right)) => left == right,
            (Self::VariantTag(left), Self::VariantTag(right)) => left == right,
            (
                Self::ClosedFunction {
                    function: left,
                    hidden_evidence: left_evidence,
                },
                Self::ClosedFunction {
                    function: right,
                    hidden_evidence: right_evidence,
                },
            ) => left == right && left_evidence == right_evidence,
            (
                Self::Array {
                    element_ty: left_ty,
                    elements: left,
                },
                Self::Array {
                    element_ty: right_ty,
                    elements: right,
                },
            ) => {
                left_ty == right_ty
                    && (Rc::ptr_eq(left, right)
                        || (left.len() == right.len()
                            && left
                                .iter()
                                .zip(right.iter())
                                .all(|(left, right)| same_literal_representation(left, right))))
            }
            _ => false,
        }
    }
}

impl Const {
    pub(crate) fn literal(value: LiteralValue) -> Self {
        Self::Literal(Rc::new(value))
    }
}

/// What is known about one storage slot, or about a materialized value.
///
/// Known integer values and variant tags may join into bounded sets of outcomes; exceeding the
/// bound yields `Unknown`. Other disagreeing facts, including `Uninit`, join to `Unknown`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(crate) enum Fact {
    /// Nothing is known; the slot may hold anything.
    #[default]
    Unknown,
    /// The slot holds no value (never initialized, cleared, or moved out).
    Uninit,
    /// The slot holds this constant.
    Known(Const),
    /// A bounded set of possible integer values or semantic variant tags.
    /// Must include every possible runtime outcome: consumers may eliminate excluded branches.
    Outcomes(Rc<[Outcome]>),
}

impl Fact {
    fn join(&self, other: &Fact) -> Fact {
        if self == other {
            self.clone()
        } else if let (Some(ours), Some(theirs)) = (self.outcomes(), other.outcomes()) {
            Self::from_outcomes(ours.chain(theirs))
        } else {
            Fact::Unknown
        }
    }

    pub(crate) fn known(&self) -> Option<&Const> {
        match self {
            Fact::Known(value) => Some(value),
            _ => None,
        }
    }
}

/// The analysis state at one program point.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(crate) struct State {
    places: FxHashMap<PlaceId, Fact>,
    /// Flow-dependent facts for registers that hold materialized values. Registers that name
    /// places are structural and live once in [`Analysis::register_places`].
    registers: FxHashMap<ValueId, Fact>,
    tests: FxHashMap<ValueId, EqualityTest>,
    origins: FxHashMap<ValueId, Subject>,
}

impl State {
    /// The fact for a slot. Absent means `Unknown`: an untracked slot is one nothing is known about.
    pub(crate) fn place(&self, place: PlaceId) -> Fact {
        self.places.get(&place).cloned().unwrap_or_default()
    }

    /// Whether a slot's contents are known, without materializing the fact.
    ///
    /// A fact carries a cloned literal or array recipe, which is wasted when the question is only
    /// whether there is one. Asked at every call site of the most common calls in a body.
    pub(crate) fn place_is_known(&self, place: PlaceId) -> bool {
        self.places
            .get(&place)
            .is_some_and(|fact| fact.known().is_some())
    }

    pub(crate) fn register(&self, id: ValueId) -> Option<&Fact> {
        self.registers.get(&id)
    }

    fn set_place(&mut self, place: PlaceId, fact: Fact, bindings: &PlaceBindings) {
        // Writing a slot says nothing about the slots inside it, which the write replaced.
        self.forget_within(place, bindings);
        self.places.insert(place, fact);
    }

    fn forget_within(&mut self, place: PlaceId, bindings: &PlaceBindings) {
        // Conservatively invalidate all predicates/reads rooted in this storage. A materialized
        // value keeps its own domain, but must no longer refine the overwritten place.
        let root = bindings.root_of_place(place);
        self.invalidate_subjects(|subject| matches!(subject, Subject::Place(place) if bindings.root_of_place(place) == root));
        fn remove_subtree(
            facts: &mut FxHashMap<PlaceId, Fact>,
            bindings: &PlaceBindings,
            place: PlaceId,
        ) {
            facts.remove(&place);
            for child in bindings.children(place) {
                remove_subtree(facts, bindings, *child);
            }
        }
        remove_subtree(&mut self.places, bindings, place);
    }

    /// Joins `other` into this state, returning whether anything changed.
    ///
    /// Joining in place keeps a merge that changes nothing, the common case at a converging loop
    /// header, from allocating and comparing a whole new state.
    fn join_from(&mut self, other: &State) -> bool {
        fn join_facts<K: Copy + Eq + Hash>(
            facts: &mut FxHashMap<K, Fact>,
            theirs: &FxHashMap<K, Fact>,
            keep_unknown: bool,
        ) -> bool {
            let mut changed = false;
            facts.retain(|key, fact| {
                // A fact tracked on one edge and absent on the other is Unknown on that edge.
                let Some(theirs) = theirs.get(key) else {
                    changed = true;
                    return false;
                };
                if fact != theirs {
                    let joined = fact.join(theirs);
                    // A subset of our outcomes joins back to them.
                    if joined != *fact {
                        *fact = joined;
                        changed = true;
                    }
                }
                // A slot's Unknown is its absence; a register keeps its entry.
                keep_unknown || *fact != Fact::Unknown
            });
            changed
        }
        fn keep_agreeing<K: Eq + Hash, V: PartialEq>(
            ours: &mut FxHashMap<K, V>,
            theirs: &FxHashMap<K, V>,
        ) -> bool {
            let before = ours.len();
            ours.retain(|key, value| theirs.get(key) == Some(value));
            ours.len() != before
        }
        // Every operand is evaluated: `|` does not short-circuit.
        join_facts(&mut self.places, &other.places, false)
            | join_facts(&mut self.registers, &other.registers, true)
            | keep_agreeing(&mut self.tests, &other.tests)
            | keep_agreeing(&mut self.origins, &other.origins)
    }
}

/// The result of analysing a function: the state on entry to each block.
pub(crate) struct Analysis {
    /// `None` is unreachable (the bottom of the flow lattice), not an unknown value fact.
    entry_states: IdVec<BlockId, Option<State>>,
    escaped: FxHashSet<Root>,
    /// Immutable structural bindings, discovered once before the fixpoint rather than copied into
    /// every flow state.
    register_places: PlaceBindings,
}

impl Analysis {
    /// Whether `root` is tracked at all. An escaped root is `Unknown` everywhere.
    pub(crate) fn is_escaped(&self, root: Root) -> bool {
        self.escaped.contains(&root)
    }

    /// The root a register names, if this function's structure gives it one.
    pub(crate) fn root_of_register(&self, id: ValueId) -> Option<Root> {
        self.register_places.root_of_register(id)
    }

    /// The slot an operand names, independent of flow state.
    pub(crate) fn place_of(&self, operand: &mir::Value) -> Option<PlaceId> {
        self.register_places.place_of(operand)
    }

    /// What reading `operand` yields: the contents of the slot a place names, or the value an
    /// operand carries itself, such as a scalar call argument passed by value.
    pub(crate) fn read_fact(
        &self,
        operand: &mir::Value,
        constants: &IdVec<ConstantId, Constant>,
        state: &State,
    ) -> Fact {
        match self.place_of(operand) {
            Some(place) if !self.is_escaped(self.root_of_place(place)) => state.place(place),
            Some(_) => Fact::Unknown,
            None => value_operand_fact(operand, constants, state),
        }
    }

    /// Whether [`Self::read_fact`] is known, without materializing the fact.
    pub(crate) fn read_is_known(&self, operand: &mir::Value, state: &State) -> bool {
        match self.place_of(operand) {
            Some(place) => {
                !self.is_escaped(self.root_of_place(place)) && state.place_is_known(place)
            }
            None => match operand {
                mir::Value::Register(id) => state
                    .register(*id)
                    .is_some_and(|fact| fact.known().is_some()),
                mir::Value::Constant(_) => true,
                _ => false,
            },
        }
    }

    /// The slot an operand names when its contents remain within the analysis model.
    ///
    /// Structural bindings deliberately include escaped places so diagnostics can explain why a
    /// fact is unavailable. Consumers must use this narrower lookup before reading or injecting a
    /// fact: an escaped place can be mutated by an operation the transfer function does not model.
    pub(crate) fn tracked_place_of(&self, operand: &mir::Value) -> Option<PlaceId> {
        let place = self.place_of(operand)?;
        (!self.is_escaped(self.root_of_place(place))).then_some(place)
    }

    pub(crate) fn root_of_place(&self, place: PlaceId) -> Root {
        self.register_places.root_of_place(place)
    }

    /// Records a fact the folding pass established by rewriting an operation.
    pub(crate) fn set_place_known(&self, state: &mut State, place: PlaceId, fact: Fact) {
        debug_assert!(
            !self.is_escaped(self.root_of_place(place)),
            "folding must not inject facts for escaped places"
        );
        state.set_place(place, fact, &self.register_places);
    }
    /// Records `fact` for the register `id` defines, for a pass replacing its definition.
    pub(crate) fn set_register_known(&self, state: &mut State, id: ValueId, fact: Fact) {
        state.registers.insert(id, fact);
    }

    /// The state on entry to `block`.
    pub(crate) fn entry_state(&self, block: BlockId) -> State {
        self.entry_states
            .get(block)
            .and_then(Option::as_ref)
            .cloned()
            .unwrap_or_default()
    }

    /// Applies one operation's transfer function to `state`.
    ///
    /// The per-block entry states are the fixpoint; everything inside a block is recomputed by
    /// stepping from its entry state. The folding pass walks blocks this way rather than through a
    /// callback, because it also needs to *inject* facts — a call it decides to fold makes its
    /// result place known for the rest of the walk.
    pub(crate) fn step(
        &self,
        func: &Function,
        env: ModuleEnv<'_>,
        operation: &Operation,
        state: &mut State,
    ) {
        transfer(
            operation,
            func,
            env,
            &self.escaped,
            &self.register_places,
            state,
        );
    }
}

// --- Finite outcome domains ---

// Native adapters seed domains, not comparison laws. Branches restrict domains, copies retain
// them, and joins take their union. Predicates refer only to unmodified storage or materialized
// registers; writes invalidate their provenance, including across loop iterations.

const MAX_OUTCOMES: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Outcome {
    Int(Int),
    Tag(Ustr),
}

impl Outcome {
    fn from_const(value: &Const) -> Option<Self> {
        match value {
            Const::Literal(value) => value.as_primitive_ty::<Int>().copied().map(Self::Int),
            Const::VariantTag(tag) => Some(Self::Tag(*tag)),
            _ => None,
        }
    }

    pub(crate) fn pattern(value: &LiteralValue) -> Option<Self> {
        value
            .as_variant_tag()
            .copied()
            .map(Self::Tag)
            .or_else(|| value.as_primitive_ty::<Int>().copied().map(Self::Int))
    }

    pub(crate) fn constant(&self) -> Const {
        match self {
            Self::Int(value) => Const::literal(LiteralValue::new_native(*value)),
            Self::Tag(tag) => Const::VariantTag(*tag),
        }
    }
}

impl Fact {
    pub(crate) fn variant_tags(&self) -> Option<impl Iterator<Item = Ustr> + '_> {
        let values = self.outcomes()?;
        if !values.clone().all(|value| matches!(value, Outcome::Tag(_))) {
            return None;
        }
        Some(values.map(|value| match value {
            Outcome::Tag(tag) => tag,
            _ => unreachable!("the domain contains only tags"),
        }))
    }
    /// Read a domain without allocating, including the singleton represented by `Known`.
    pub(crate) fn outcomes(&self) -> Option<impl Iterator<Item = Outcome> + Clone + '_> {
        let (one, many) = match self {
            Self::Known(value) => (Some(Outcome::from_const(value)?), &[][..]),
            Self::Outcomes(values) => (None, values.as_ref()),
            _ => return None,
        };
        Some(one.into_iter().chain(many.iter().copied()))
    }

    fn from_outcomes(values: impl IntoIterator<Item = Outcome>) -> Self {
        // Temporary inline storage does not enlarge Fact. Immutable shared domains make the
        // much more frequent state copies and place reads independent of the set's size.
        let mut values: SmallVec<[Outcome; MAX_OUTCOMES]> = values.into_iter().collect();
        values.sort_unstable();
        values.dedup();
        match values.as_slice() {
            [value] => Self::Known(value.constant()),
            [] => Self::Unknown, // No domain supplied; restrictions handle impossible edges first.
            _ if values.len() <= MAX_OUTCOMES => Self::Outcomes(values.as_slice().into()),
            _ => Self::Unknown,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Subject {
    Place(PlaceId),
    Register(ValueId),
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct EqualityTest {
    subject: Subject,
    pattern: Outcome,
}

impl State {
    fn subject(&self, value: &mir::Value, bindings: &PlaceBindings) -> Option<Subject> {
        if let Some(place) = bindings.place_of(value) {
            return Some(Subject::Place(place));
        }
        let mir::Value::Register(id) = value else {
            return None;
        };
        Some(
            self.origins
                .get(id)
                .copied()
                .unwrap_or(Subject::Register(*id)),
        )
    }

    fn invalidate_subjects(&mut self, invalid: impl Fn(Subject) -> bool) {
        self.tests.retain(|_, test| !invalid(test.subject));
        self.origins.retain(|_, subject| !invalid(*subject));
    }

    fn remember_read(&mut self, result: ValueId, source: &mir::Value, bindings: &PlaceBindings) {
        if let Some(subject) = self.subject(source, bindings) {
            self.origins.insert(result, subject);
        }
    }

    fn compare_outcomes(
        &mut self,
        result: ValueId,
        operation: &Operation,
        scrutinee: &Fact,
        bindings: &PlaceBindings,
    ) -> Option<Fact> {
        let mir::Value::Pattern(pattern) = &operation.operands[1] else {
            return None;
        };
        let pattern = Outcome::pattern(pattern)?;
        let values = scrutinee.outcomes()?;
        let contains = values.clone().any(|value| value == pattern);
        if !contains || values.clone().count() == 1 {
            return Some(Fact::Known(Const::literal(LiteralValue::new_native(
                contains,
            ))));
        }
        if let Some(subject) = self.subject(&operation.operands[0], bindings) {
            self.tests.insert(result, EqualityTest { subject, pattern });
        }
        None
    }

    /// Compute the restriction before copying state: impossible edges return `None`, unchanged
    /// edges stay borrowed, and only a genuinely narrowed domain requires an owned state.
    fn restrict(&self, subject: Subject, keep: impl Fn(&Outcome) -> bool) -> Option<Cow<'_, Self>> {
        let fact = match subject {
            Subject::Place(place) => self.places.get(&place),
            Subject::Register(id) => self.registers.get(&id),
        };
        let Some(fact) = fact else {
            return Some(Cow::Borrowed(self));
        };
        let Some(values) = fact.outcomes() else {
            return Some(Cow::Borrowed(self));
        };
        let count = values.clone().count();
        let restricted: SmallVec<[Outcome; MAX_OUTCOMES]> = values.filter(keep).collect();
        if restricted.is_empty() {
            return None;
        }
        if restricted.len() == count {
            return Some(Cow::Borrowed(self));
        }
        let fact = Fact::from_outcomes(restricted);
        let mut state = self.clone();
        match subject {
            Subject::Place(place) => {
                state.places.insert(place, fact.clone());
            }
            Subject::Register(id) => {
                state.registers.insert(id, fact.clone());
            }
        }
        // Materialized copies of this still-current value carry the same restriction.
        for (id, origin) in &state.origins {
            if *origin == subject {
                state.registers.insert(*id, fact.clone());
            }
        }
        Some(Cow::Owned(state))
    }

    /// An infeasible edge contributes bottom (`None`), not `State::default()` (unknown facts).
    /// Later widening at a loop header can make this edge reachable and enqueue it normally.
    fn on_edge<'a>(
        &'a self,
        terminator: &TerminatorKind,
        successor: BlockId,
        bindings: &PlaceBindings,
    ) -> Option<Cow<'a, Self>> {
        let mut state = Cow::Borrowed(self);
        match terminator {
            TerminatorKind::CondBr {
                condition: mir::Value::Register(id),
                then_target,
                else_target,
            } if then_target != else_target => {
                if let Some(Fact::Known(Const::Literal(value))) = self.register(*id)
                    && let Some(taken) = value.as_primitive_ty::<bool>()
                    && *taken != (successor == *then_target)
                {
                    return None;
                }
                if let Some(test) = self.tests.get(id) {
                    state = self.restrict(test.subject, |value| {
                        (value == &test.pattern) == (successor == *then_target)
                    })?;
                }
            }
            TerminatorKind::SwitchVariant {
                tag,
                cases,
                default,
            } => {
                if let Some(subject) = self.subject(tag, bindings) {
                    state = self.restrict(subject, |value| {
                        let Outcome::Tag(tag) = value else {
                            return true;
                        };
                        cases
                            .iter()
                            .find_map(|(case, target)| (case == tag).then_some(*target))
                            .unwrap_or(*default)
                            == successor
                    })?;
                }
            }
            TerminatorKind::Invoke {
                operation, error, ..
            } if successor == *error => {
                if let Some(result) = call_result_operand(operation)
                    && let Some(place) = bindings.place_of(result)
                {
                    state.to_mut().set_place(place, Fact::Unknown, bindings);
                }
            }
            _ => {}
        }
        Some(state)
    }
}

/// A variant's closed case set is guaranteed by its type, regardless of who produces it.
fn type_fact(mut ty: Type, env: ModuleEnv<'_>) -> Fact {
    let mut visited = FxHashSet::default();
    loop {
        let def = match &*ty.data() {
            TypeKind::Named(named) => named.def,
            TypeKind::Variant(cases) => return variant_fact(cases),
            _ => return Fact::Unknown,
        };
        // Substitution rewrites payloads, never tags, so the definition's own shape answers
        // unless it is itself a variable or a named type. Instantiating a record shape only to
        // discard it dominated this function's cost.
        match &*env.type_def(def).shape_ty().data() {
            TypeKind::Variant(cases) => return variant_fact(cases),
            TypeKind::Variable(_) | TypeKind::Named(_) => {}
            _ => return Fact::Unknown,
        }
        if !visited.insert(ty) {
            break;
        }
        let named = ty.data().as_named().cloned().expect("checked above");
        ty = named.instantiated_shape(&env);
    }
    Fact::Unknown
}

fn variant_fact(cases: &[(Ustr, Type)]) -> Fact {
    if cases.len() <= MAX_OUTCOMES {
        Fact::from_outcomes(cases.iter().map(|(tag, _)| Outcome::Tag(*tag)))
    } else {
        Fact::Unknown
    }
}

/// Seed only unconditional parameter-type invariants, never facts specific to the first visit.
/// `analyze` also uses this state directly for a one-block function with a self back-edge.
fn entry_state(
    func: &Function,
    env: ModuleEnv<'_>,
    bindings: &PlaceBindings,
    escaped: &FxHashSet<Root>,
) -> State {
    let mut state = State::default();
    for (index, parameter) in func.parameters().iter().enumerate() {
        if parameter.kind.is_visible() {
            let place = bindings.parameters[index];
            if !escaped.contains(&bindings.root_of_place(place)) {
                let fact = type_fact(parameter.ty, env);
                if fact != Fact::Unknown {
                    state.places.insert(place, fact);
                }
            }
        }
    }
    state
}

// --- Dataflow solver ---

/// Runs the analysis to fixpoint over `func`.
pub(crate) fn analyze(func: &Function, env: ModuleEnv<'_>) -> Analysis {
    let (escaped, register_places) = escaping_roots(func, &|_| false);
    let initial = entry_state(func, env, &register_places, &escaped);

    let block_count = func.blocks().count();
    // The consumer replays operations from each settled entry. A one-block function's only entry
    // contains only parameter-type guarantees, even when its terminator loops back to itself:
    // no back-edge fact can strengthen those unconditional entry guarantees.
    // There is no successor state for the solver to discover, so avoid duplicating that replay.
    if block_count == 1 {
        return Analysis {
            entry_states: IdVec::from(vec![Some(initial)]),
            escaped,
            register_places,
        };
    }
    let successor_lists: Vec<Vec<usize>> = func
        .blocks()
        .map(|block| {
            func.block(block)
                .terminator()
                .successors()
                .map(|successor| successor.as_index())
                .collect()
        })
        .collect();

    // Forward dataflow converges fastest when definitions precede their uses and loop back edges
    // come last. Block ids are only construction order after edits, so derive the priority from the
    // actual CFG rather than relying on their current numbering.
    let entry = func.entry();
    let mut reverse_postorder = func.block_table(usize::MAX);
    for (priority, block) in graph::reverse_postorder(&successor_lists, entry.as_index())
        .into_iter()
        .enumerate()
    {
        reverse_postorder[BlockId::from_index(block)] = priority;
    }

    let mut entry_states = func.block_table(None);
    entry_states[entry] = Some(initial);
    let mut queued = func.block_table(false);
    queued[entry] = true;
    // The heap holds block positions, as ids have no order.
    let mut worklist = BinaryHeap::from([Reverse((reverse_postorder[entry], entry.as_index()))]);

    // Only a changed entry can change a block's exit. Priority keeps forward edges ahead of loop
    // back edges; `queued` coalesces several changed predecessors into one transfer.
    while let Some(Reverse((_, block_index))) = worklist.pop() {
        let block_id = BlockId::from_index(block_index);
        queued[block_id] = false;
        let mut state = entry_states[block_id]
            .clone()
            .expect("only a reachable block is queued");
        let block = func.block(block_id);
        for operation in block.operations() {
            transfer(operation, func, env, &escaped, &register_places, &mut state);
        }
        let terminator = &block.terminator().kind;
        if let TerminatorKind::Invoke { operation, .. } = terminator {
            transfer(operation, func, env, &escaped, &register_places, &mut state);
        }
        let mut state = Some(state);
        let mut successors = block.terminator().successors().peekable();
        while let Some(successor) = successors.next() {
            let exit = state
                .as_ref()
                .expect("the exit state is taken at the last edge");
            let Some(edge) = exit.on_edge(terminator, successor, &register_places) else {
                continue;
            };
            let changed = match (&mut entry_states[successor], edge) {
                (Some(existing), edge) => existing.join_from(&edge),
                (entry, Cow::Owned(edge)) => {
                    *entry = Some(edge);
                    true
                }
                // The last edge that leaves the state unchanged takes it instead of copying it.
                (entry, Cow::Borrowed(_)) if successors.peek().is_none() => {
                    *entry = state.take();
                    true
                }
                (entry, Cow::Borrowed(edge)) => {
                    *entry = Some(edge.clone());
                    true
                }
            };
            if !changed {
                continue;
            }
            if !queued[successor] {
                queued[successor] = true;
                worklist.push(Reverse((
                    reverse_postorder[successor],
                    successor.as_index(),
                )));
            }
        }
    }

    Analysis {
        entry_states,
        escaped,
        register_places,
    }
}

/// The transfer function for one operation.
///
/// Only the operations listed here are modelled; anything else has already caused its place
/// operands to escape (see [`escaping_roots`]), so it needs no case.
fn transfer(
    operation: &Operation,
    func: &Function,
    env: ModuleEnv<'_>,
    escaped: &FxHashSet<Root>,
    register_places: &PlaceBindings,
    state: &mut State,
) {
    let place_of = |operand| register_places.place_of(operand);
    let tracked = |place| !escaped.contains(&register_places.root_of_place(place));
    if let Some(result) = operation.result_id() {
        state.invalidate_subjects(|subject| subject == Subject::Register(result));
        state.tests.remove(&result);
        state.origins.remove(&result);
    }
    match &operation.kind {
        OperationKind::Alloca { .. } | OperationKind::RuntimeAlloc { .. } => {
            let Some(result) = operation.result_id() else {
                return;
            };
            let root = Root::Alloca(result);
            if escaped.contains(&root) {
                return;
            }
            let place = place_of(&mir::Value::Register(result))
                .expect("the structural scan interns every allocation");
            state.forget_within(place, register_places);
            state.places.insert(place, Fact::Uninit);
        }
        OperationKind::RuntimeDealloc => {
            if let Some(place) = place_of(&operation.operands[0]) {
                state.forget_within(place, register_places);
            }
        }
        OperationKind::Store => {
            let Some(place) = place_of(&operation.operands[1]) else {
                return;
            };
            if !tracked(place) {
                return;
            }
            // A value parameter's slot holds the value it arrived with.
            let fact = match &operation.operands[0] {
                mir::Value::Parameter(id) if func.parameters()[*id].is_value() => {
                    match place_of(&operation.operands[0]) {
                        Some(source) if tracked(source) => state.place(source),
                        _ => Fact::Unknown,
                    }
                }
                source => value_operand_fact(source, func.constants(), state),
            };
            state.set_place(place, fact, register_places);
        }
        OperationKind::BuildArray { element_ty } => {
            let Some((destination, elements)) = operation.operands.split_last() else {
                return;
            };
            let Some(place) = place_of(destination) else {
                return;
            };
            if !tracked(place) {
                return;
            }
            let elements = elements
                .iter()
                .map(|operand| {
                    let fact = match place_of(operand) {
                        Some(place) if tracked(place) => state.place(place),
                        Some(_) => Fact::Unknown,
                        None => value_operand_fact(operand, func.constants(), state),
                    };
                    match fact {
                        Fact::Known(Const::Literal(literal)) => Some(Rc::unwrap_or_clone(literal)),
                        _ => None,
                    }
                })
                .collect::<Option<Vec<_>>>();
            let fact = elements.map_or(Fact::Unknown, |elements| {
                Fact::Known(Const::Array {
                    element_ty: *element_ty,
                    elements: elements.into(),
                })
            });
            state.set_place(place, fact, register_places);
        }
        OperationKind::Clear => {
            if let Some(place) = place_of(&operation.operands[0])
                && tracked(place)
            {
                state.set_place(place, Fact::Uninit, register_places);
            }
        }
        OperationKind::Load => {
            let Some(result) = operation.result_id() else {
                return;
            };
            let fact = match place_of(&operation.operands[0]) {
                Some(place) if tracked(place) => state.place(place),
                _ => Fact::Unknown,
            };
            state.registers.insert(result, fact);
            state.remember_read(result, &operation.operands[0], register_places);
        }
        OperationKind::Variant { tag, .. } => {
            let Some(result) = operation.result_id() else {
                return;
            };
            state
                .registers
                .insert(result, Fact::Known(Const::VariantTag(*tag)));
        }
        OperationKind::ExtractTag => {
            let Some(result) = operation.result_id() else {
                return;
            };
            // The variant is read in place, or as a tag value.
            let variant = match place_of(&operation.operands[0]) {
                Some(place) if tracked(place) => state.place(place),
                Some(_) => Fact::Unknown,
                None => value_operand_fact(&operation.operands[0], func.constants(), state),
            };
            let fact = match variant {
                fact @ (Fact::Known(Const::VariantTag(_)) | Fact::Outcomes(_)) => fact,
                _ => Fact::Unknown,
            };
            state.registers.insert(result, fact);
            state.remember_read(result, &operation.operands[0], register_places);
        }
        OperationKind::ExtractPayloadIndirection | OperationKind::IsInitialized => {
            let Some(result) = operation.result_id() else {
                return;
            };
            state.registers.insert(result, Fact::Unknown);
        }
        // Derived immutable register-to-place bindings were discovered before the fixpoint.
        OperationKind::Subfield { .. }
        | OperationKind::AddressOffset { .. }
        | OperationKind::AddressOffsetPlace { .. } => {}
        OperationKind::MoveRange { .. } => {
            // A range changes part of each allocation, not one complete pointee value.
            for operand in &operation.operands[..2] {
                if let Some(place) = place_of(operand).filter(|place| tracked(*place)) {
                    state.set_place(place, Fact::Unknown, register_places);
                }
            }
        }
        OperationKind::Memcpy | OperationKind::Move | OperationKind::MoveBytes { .. } => {
            let source = place_of(&operation.operands[0]);
            let destination = place_of(&operation.operands[1]);
            // Identity transfers preserve field facts and read provenance as well as the value.
            // Compare resolved places: distinct projection registers can name the same storage.
            if source.is_some() && source == destination {
                return;
            }
            let fact = match &source {
                Some(place) if tracked(*place) => state.place(*place),
                _ => Fact::Unknown,
            };
            if let Some(place) = destination
                && tracked(place)
            {
                state.set_place(place, fact, register_places);
            }
            // A move leaves its source moved-out; a memcpy preserves it.
            if matches!(
                operation.kind,
                OperationKind::Move | OperationKind::MoveBytes { .. }
            ) && let Some(place) = source
                && tracked(place)
            {
                state.set_place(place, Fact::Uninit, register_places);
            }
        }
        OperationKind::Replace => {
            let source = place_of(&operation.operands[0]).filter(|place| tracked(*place));
            let destination = place_of(&operation.operands[1]).filter(|place| tracked(*place));
            // Read both facts before either write invalidates storage and its read provenance.
            let new_value = source.map(|place| state.place(place)).unwrap_or_default();
            let old_value = destination
                .map(|place| state.place(place))
                .unwrap_or_default();
            if let Some(place) = destination {
                state.set_place(place, new_value, register_places);
            }
            if let Some(place) = source {
                state.set_place(place, old_value, register_places);
            }
        }
        OperationKind::CompareEqual => {
            let Some(result) = operation.result_id() else {
                return;
            };
            // Operands are `[scrutinee, pattern]`, the scrutinee read non-consumingly — as a value,
            // or as the pointee of a place.
            let scrutinee = match place_of(&operation.operands[0]) {
                Some(place) if tracked(place) => state.place(place),
                Some(_) => Fact::Unknown,
                None => value_operand_fact(&operation.operands[0], func.constants(), state),
            };
            let outcomes = state.compare_outcomes(result, operation, &scrutinee, register_places);
            let fact =
                outcomes.unwrap_or_else(|| match (scrutinee.known(), &operation.operands[1]) {
                    (Some(Const::VariantTag(actual)), mir::Value::Pattern(pattern))
                        if pattern.as_variant_tag().is_some() =>
                    {
                        Fact::Known(Const::literal(LiteralValue::new_native(
                            pattern.as_variant_tag() == Some(actual),
                        )))
                    }
                    (Some(Const::Literal(literal)), mir::Value::Pattern(pattern)) => {
                        // Compared exactly as the interpreter does, rather than by comparing literal
                        // trees: pattern matching has representation rules of its own (a `StaticStr`
                        // pattern matches a `String` value), and this must not disagree with them.
                        let value = LiteralValue::clone(literal).into_value();
                        let equal = pattern.try_matches_runtime_value(&value);
                        value.discard_storage();
                        match equal {
                            Ok(equal) => {
                                Fact::Known(Const::literal(LiteralValue::new_native(equal)))
                            }
                            Err(_) => Fact::Unknown,
                        }
                    }
                    _ => Fact::Unknown,
                });
            state.registers.insert(result, fact);
        }
        OperationKind::DictEntry { entry_index, .. } => {
            let Some(result) = operation.result_id() else {
                return;
            };
            // The entry of a *constant* dictionary is a statically known function — this is what
            // makes devirtualization fall out of inlining, once inlining has bound a callee's
            // dictionary parameter to a constant.
            let fact = match &operation.operands[0] {
                mir::Value::Dictionary(definition) => {
                    declared_dictionary_entry(*definition, *entry_index, env)
                }
                mir::Value::Evidence(evidence) => dictionary_entry(evidence, *entry_index, env),
                _ => None,
            }
            .map(|(function, hidden_evidence)| {
                if hidden_evidence.is_empty() {
                    Fact::Known(Const::Function(function))
                } else {
                    Fact::Known(Const::ClosedFunction {
                        function,
                        hidden_evidence: hidden_evidence.into(),
                    })
                }
            })
            .unwrap_or_default();
            let place = place_of(&mir::Value::Register(result))
                .expect("the structural scan interns every dictionary entry");
            state.forget_within(place, register_places);
            state.places.insert(place, fact);
        }
        OperationKind::Call { ty, .. } => {
            // The callee replaces its result slot or defines its result register. Only the type or
            // adapter's result-domain contract is known without evaluating it; no effects or
            // operand laws follow.
            if let Some(result) = operation.result_id() {
                state.registers.insert(result, type_fact(ty.ret(), env));
            } else if let Some(result) = call_result_operand(operation)
                && let Some(place) = place_of(result)
                && tracked(place)
            {
                let fact = type_fact(ty.ret(), env);
                state.set_place(place, fact, register_places);
            }
        }
        // A clone writes its destination through the callee, so that slot is unknown afterwards —
        // the same reasoning as a call's result place, which is what a clone was until it became an
        // operation of its own.
        OperationKind::Clone { .. } => {
            if let Some(place) = place_of(&operation.operands[1])
                && tracked(place)
            {
                state.set_place(place, Fact::Unknown, register_places);
            }
        }
        OperationKind::Drop { .. } | OperationKind::DropInitialized { .. } => {
            if let Some(place) = place_of(&operation.operands[0])
                && tracked(place)
            {
                state.set_place(place, Fact::Uninit, register_places);
            }
        }
        _ => {
            // Not modelled: the escape scan has escaped every place this operation touches, so
            // there is nothing left to invalidate. A result register, if any, is an unknown value.
            if let Some(result) = operation.result_id() {
                state.registers.insert(result, Fact::Unknown);
            }
        }
    }
}

/// Resolves one entry of a dictionary, from module metadata alone — exactly as the interpreter
/// does when it executes a `dict_entry`.
pub(super) fn dictionary_entry(
    dictionary: &StaticEvidence,
    entry: TraitDictionaryEntryIndex,
    env: ModuleEnv<'_>,
) -> Option<(FunctionId, Vec<StaticEvidence>)> {
    let StaticEvidence::Dictionary {
        definition,
        captures,
        ..
    } = dictionary
    else {
        return None;
    };
    dictionary_entry_of(*definition, captures, || dictionary.clone(), entry, env)
}

/// Resolves one entry of a [`mir::Value::Dictionary`], whose evidence is only built when an entry
/// captures the dictionary itself.
fn declared_dictionary_entry(
    definition: TraitDictionaryId,
    entry: TraitDictionaryEntryIndex,
    env: ModuleEnv<'_>,
) -> Option<(FunctionId, Vec<StaticEvidence>)> {
    let this = || {
        StaticEvidence::declared_dictionary(definition, env)
            .expect("the impl was found to resolve its entry")
    };
    dictionary_entry_of(definition, &[], this, entry, env)
}

fn dictionary_entry_of(
    definition: TraitDictionaryId,
    captures: &[StaticEvidence],
    this: impl FnMut() -> StaticEvidence,
    entry: TraitDictionaryEntryIndex,
    env: ModuleEnv<'_>,
) -> Option<(FunctionId, Vec<StaticEvidence>)> {
    let module = env.module_by_id(definition.module_id)?;
    let dictionary_definition = &module.get_impl_data(definition.impl_id)?.dictionary_value;
    let TraitDictionaryEntry::Function(function) = dictionary_definition.entry(entry);
    let hidden_evidence = dictionary_definition.project_entry_captures(entry, captures, this)?;
    Some((
        FunctionId {
            module: definition.module_id,
            function,
        },
        hidden_evidence,
    ))
}

/// The captures of a dictionary known at compile time, borrowed where they are written.
enum KnownCaptures<'a> {
    /// The operands of the `build_dictionary` that builds it.
    Operands(&'a [mir::Value]),
    /// The captures of its static evidence.
    Static(Cow<'a, [StaticEvidence]>),
}

impl<'a> KnownCaptures<'a> {
    /// Capture `index`, which a known dictionary gives.
    fn capture(self, index: usize) -> Option<KnownValue<'a>> {
        Some(match self {
            Self::Operands(operands) => KnownValue::Operand(operands.get(index)?),
            Self::Static(Cow::Borrowed(captures)) => {
                KnownValue::Static(Cow::Borrowed(captures.get(index)?))
            }
            Self::Static(Cow::Owned(mut captures)) => {
                (index < captures.len()).then_some(())?;
                KnownValue::Static(Cow::Owned(captures.swap_remove(index)))
            }
        })
    }

    /// Capture `index` as an operand.
    fn value(&self, index: usize) -> Option<mir::Value> {
        match self {
            Self::Operands(operands) => operands.get(index).cloned(),
            Self::Static(captures) => captures
                .get(index)
                .map(|capture| mir::Value::Evidence(Box::new(capture.clone()))),
        }
    }
}

/// A value that may be a dictionary known at compile time.
enum KnownValue<'a> {
    Operand(&'a mir::Value),
    Static(Cow<'a, StaticEvidence>),
}

/// The definition and captures of the dictionary that `value` is, when known at compile time.
fn dictionary<'a>(
    value: KnownValue<'a>,
    definition_of: &dyn Fn(mir::ValueId) -> Option<&'a Operation>,
    env: ModuleEnv<'_>,
) -> Option<(TraitDictionaryId, KnownCaptures<'a>)> {
    let operand = match value {
        KnownValue::Operand(operand) => operand,
        KnownValue::Static(Cow::Borrowed(StaticEvidence::Dictionary {
            definition,
            captures,
            ..
        })) => return Some((*definition, KnownCaptures::Static(Cow::Borrowed(captures)))),
        KnownValue::Static(Cow::Owned(StaticEvidence::Dictionary {
            definition,
            captures,
            ..
        })) => {
            return Some((
                definition,
                KnownCaptures::Static(Cow::Owned(captures.into_vec())),
            ));
        }
        KnownValue::Static(_) => return None,
    };
    match operand {
        mir::Value::Dictionary(id) => Some((*id, KnownCaptures::Operands(&[]))),
        mir::Value::Evidence(evidence) => dictionary(
            KnownValue::Static(Cow::Borrowed(evidence)),
            definition_of,
            env,
        ),
        mir::Value::Register(id) => {
            let operation = definition_of(*id)?;
            match operation.kind {
                OperationKind::BuildDictionary { definition, .. } => {
                    Some((definition, KnownCaptures::Operands(&operation.operands)))
                }
                // A parent slot of a known dictionary is what its accessor gives: a capture, or
                // a static dictionary.
                OperationKind::DictParent { index, .. } => {
                    let (holder, captures) = dictionary(
                        KnownValue::Operand(&operation.operands[0]),
                        definition_of,
                        env,
                    )?;
                    let parent = env
                        .module_by_id(holder.module_id)?
                        .get_impl_data(holder.impl_id)?
                        .dictionary_value
                        .parents()
                        .get(index.as_index())?;
                    let parent = match parent {
                        ParentAccessor::Capture(capture) => captures.capture(capture.as_index())?,
                        ParentAccessor::Pending(_) | ParentAccessor::Static(_) => {
                            KnownValue::Static(Cow::Owned(lower_static_evidence(
                                parent.static_evidence()?,
                            )))
                        }
                    };
                    dictionary(parent, definition_of, env)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Resolves direct functions and dictionary entries, preserving dynamic evidence captures.
pub(crate) fn resolve_dictionary_callee<'a>(
    value: &mir::Value,
    definition_of: &dyn Fn(mir::ValueId) -> Option<&'a Operation>,
    env: ModuleEnv<'_>,
) -> Option<(FunctionId, Vec<mir::Value>)> {
    if let mir::Value::Function(id) = value {
        return Some((*id, vec![]));
    }
    let mir::Value::Register(id) = value else {
        return None;
    };
    let operation = definition_of(*id)?;
    let OperationKind::DictEntry { entry_index, .. } = operation.kind else {
        return None;
    };
    let (id, captures) = dictionary(
        KnownValue::Operand(&operation.operands[0]),
        definition_of,
        env,
    )?;
    let definition = &env
        .module_by_id(id.module_id)?
        .get_impl_data(id.impl_id)?
        .dictionary_value;
    let TraitDictionaryEntry::Function(function) = definition.entry(entry_index);
    let captures = definition.project_entry_captures_with(
        entry_index,
        |capture| captures.value(capture.as_index()),
        || operation.operands[0].clone(),
    )?;
    Some((FunctionId::new(id.module_id, function), captures))
}

pub(super) fn static_evidence_operand(
    value: &mir::Value,
    env: ModuleEnv<'_>,
) -> Option<StaticEvidence> {
    match value {
        mir::Value::Dictionary(definition) => StaticEvidence::declared_dictionary(*definition, env),
        mir::Value::Subscript(definition) => Some(StaticEvidence::bare_subscript(*definition)),
        mir::Value::Evidence(evidence) => Some((**evidence).clone()),
        _ => None,
    }
}

/// The fact for an operand used as a materialized value.
fn value_operand_fact(
    operand: &mir::Value,
    constants: &IdVec<ConstantId, Constant>,
    state: &State,
) -> Fact {
    match operand {
        mir::Value::Register(id) => state.registers.get(id).cloned().unwrap_or_default(),
        // A pool constant is the base case of the whole analysis: `let x = 5` lowers to a store of
        // one, and everything folding knows grows from there.
        mir::Value::Constant(id) => {
            Fact::Known(Const::literal(constants[*id].representation.clone()))
        }
        mir::Value::Function(id) => Fact::Known(Const::Function(*id)),
        mir::Value::Dictionary(id) => Fact::Known(Const::Dictionary(*id)),
        mir::Value::Evidence(evidence) => {
            Fact::Known(Const::Evidence(Rc::new((**evidence).clone())))
        }
        // Compile-time pattern data belongs to `comp_eq`, and a subscript is evidence rather than
        // data; a parameter naming a materialized value cannot occur, parameters being places.
        mir::Value::Subscript(_) | mir::Value::Pattern(_) | mir::Value::Parameter(_) => {
            Fact::Unknown
        }
    }
}

/// The constant field index a `subfield` selects, if it is one.
///
/// Both forms have to be accepted. Lowering emits the index as a **constant-pool reference**
/// (`subfield @c0 from %r0`), while hand-built MIR and patterns carry it inline. Recognizing only
/// the inline form silently disabled every field-sensitive answer this analysis can give: the
/// transfer function fell back to an unknown value for *every* `subfield`, and the escape scan read
/// the same `None` as "dynamic index" and escaped the base root.
pub(crate) fn field_index(operand: &mir::Value, func: &Function) -> Option<ProjectionIndex> {
    let literal = match operand {
        mir::Value::Pattern(literal) => literal,
        mir::Value::Constant(id) => &func.constant(*id).representation,
        _ => return None,
    };
    literal
        .as_primitive_ty::<isize>()
        .and_then(|index| u32::try_from(*index).ok())
        .and_then(|index| ProjectionIndex::try_from(index as usize).ok())
}

/// Roots that reach a context the analysis does not model, and are therefore never tracked.
///
/// Conservative by construction: the modelled operations below are a whitelist, and every other use
/// of a place escapes its root. A root also escapes if it is reached other than through an `alloca`,
/// a `runtime_alloc`, or a parameter — an operand this scan cannot resolve to a root escapes nothing
/// precisely because nothing was tracked for it in the first place.
///
/// `mutations_modelled` names the operations whose writes through a place the *caller's* transfer
/// function describes, so that the place stays tracked instead of escaping. Answering true is a
/// claim about the callee on two counts — its writes are accounted for, and it captures no pointer
/// it was given — and folding makes it for nothing, because knowing which slots a callee wrote does
/// not make their new contents known. [`relations`](super::relations) makes it for the std
/// functions whose semantics the optimizer resolves, and for `drop`, which ends a value's life
/// without writing another one anywhere the caller cannot see.
pub(crate) fn escaping_roots(
    func: &Function,
    mutations_modelled: &dyn Fn(&Operation) -> bool,
) -> (FxHashSet<Root>, PlaceBindings) {
    // Register-to-place bindings are immutable MIR structure. Discover the complete paths once so
    // neither escape analysis nor the flow solver has to reconstruct and copy them.
    let mut place_builder = PlaceBuilder::new(func);
    for block_id in func.blocks() {
        for operation in func.block(block_id).operations() {
            match (&operation.kind, operation.result_id()) {
                (
                    OperationKind::Alloca { .. } | OperationKind::RuntimeAlloc { .. },
                    Some(result),
                ) => {
                    let place = place_builder.intern_root(Root::Alloca(result));
                    place_builder
                        .bindings
                        .registers
                        .insert(result, PlaceBinding::Exact(place));
                }
                (OperationKind::DictEntry { .. }, Some(result)) => {
                    let place = place_builder.intern_root(Root::DictEntry(result));
                    place_builder
                        .bindings
                        .registers
                        .insert(result, PlaceBinding::Exact(place));
                }
                (OperationKind::Subfield { .. }, Some(result)) => {
                    if let Some(root) = place_builder.bindings.root_of(&operation.operands[0]) {
                        let binding = match (
                            place_builder.bindings.place_of(&operation.operands[0]),
                            field_index(&operation.operands[1], func),
                        ) {
                            (Some(base), Some(index)) => {
                                PlaceBinding::Exact(place_builder.intern_field(base, index))
                            }
                            _ => PlaceBinding::Root(root),
                        };
                        place_builder.bindings.registers.insert(result, binding);
                    }
                }
                (
                    OperationKind::AddressOffset { .. } | OperationKind::AddressOffsetPlace { .. },
                    Some(result),
                ) => {
                    if let Some(root) = place_builder.bindings.root_of(&operation.operands[0]) {
                        place_builder
                            .bindings
                            .registers
                            .insert(result, PlaceBinding::Root(root));
                    }
                }
                _ => {}
            }
        }
    }
    let register_places = place_builder.finish();

    // A `BuildArray` destination and a slot initialized with a bare function are compiler-known,
    // self-contained values. Their later semantic drop ends the lifetime but does not make earlier
    // contents escape, so keep precisely these roots trackable through that drop. The array plus
    // mapper pair is the resource-valued fold consumer; applying the same relaxation to every
    // dropped root was measured before one existed and added 25.6% analysis work for no folds.
    let mut self_contained_roots = FxHashSet::default();
    for block_id in func.blocks() {
        for operation in func.block(block_id).operations() {
            let destination = match operation.kind {
                OperationKind::BuildArray { .. } => operation.operands.last(),
                OperationKind::Store
                    if matches!(operation.operands[0], mir::Value::Function(_)) =>
                {
                    operation.operands.get(1)
                }
                _ => None,
            };
            if let Some(destination) = destination
                && let Some(root) = register_places.root_of(destination)
            {
                self_contained_roots.insert(root);
            }
        }
    }

    let mut escaped = FxHashSet::default();
    let escape_operand = |operand: &mir::Value, escaped: &mut FxHashSet<Root>| {
        // A value parameter is no storage, so passing or storing it exposes nothing.
        if let mir::Value::Parameter(id) = operand
            && func.parameters()[*id].is_value()
        {
            return;
        }
        if let Some(root) = register_places.root_of(operand) {
            escaped.insert(root);
        }
    };

    let scan = |operation: &Operation, escaped: &mut FxHashSet<Root>| {
        match &operation.kind {
            // Modelled: these consume places in ways the transfer functions describe exactly.
            OperationKind::Alloca { .. } | OperationKind::RuntimeAlloc { .. } => {}
            // The operation consumes the address without exposing it elsewhere.
            OperationKind::RuntimeDealloc => {}
            // `comp_eq` borrows its scrutinee for a literal snapshot and never moves it, so the
            // place stays tracked; its second operand is compile-time pattern data.
            OperationKind::Load
            | OperationKind::Clear
            | OperationKind::CompareEqual
            | OperationKind::ExtractTag
            | OperationKind::ExtractPayloadIndirection
            | OperationKind::IsInitialized => {}
            // Optional storage evidence is read without escaping its place.
            OperationKind::Variant { .. } => {}
            // Elements are borrowed and the trailing destination is modelled exactly.
            OperationKind::BuildArray { .. } => {}
            // Its operand is evidence rather than storage, and its result is a place this analysis
            // roots itself.
            OperationKind::DictEntry { .. } => {}
            OperationKind::Subfield { .. } => {
                // A dynamic field index would name a slot the analysis cannot distinguish.
                if field_index(&operation.operands[1], func).is_none() {
                    escape_operand(&operation.operands[0], escaped);
                }
            }
            // A byte offset has no semantic field identity. Stop tracking the complete allocation
            // rather than treating writes through the derived address as writes to an unrelated
            // logical field.
            OperationKind::AddressOffset { .. } | OperationKind::AddressOffsetPlace { .. } => {
                escape_operand(&operation.operands[0], escaped);
            }
            OperationKind::Store => {
                // The destination is modelled, but storing a *pointer* lets it reach anywhere.
                escape_operand(&operation.operands[0], escaped);
            }
            OperationKind::Memcpy | OperationKind::Move | OperationKind::Replace => {
                // Both places are modelled; a dynamic move additionally reads a witness place.
                for operand in operation.operands.iter().skip(2) {
                    escape_operand(operand, escaped);
                }
            }
            // Source and destination ownership are modelled above; the remaining operand is a
            // materialized integer extent, not evidence or a place that can escape.
            OperationKind::MoveBytes { .. } | OperationKind::MoveRange { .. } => {}
            OperationKind::Call { .. } => match call_operands(operation) {
                // An argument that is only read does not escape, and the callee reads its function
                // value and evidence by reference. What a call does change is its result place,
                // which the transfer function kills. Any other argument may be written.
                Some(call) => {
                    for (operand, argument_use) in &call.arguments {
                        if *argument_use != ArgumentUse::Read && !mutations_modelled(operation) {
                            escape_operand(operand, escaped);
                        }
                    }
                }
                None => {
                    for operand in operation.operands.iter() {
                        escape_operand(operand, escaped);
                    }
                }
            },
            // The source is read the way a `Let` argument is and the destination written the way a
            // call's result place is, so neither escapes — exactly as when a clone was spelled as a
            // call. The callee is read by reference.
            OperationKind::Clone { .. } => {}
            OperationKind::Drop { .. } | OperationKind::DropInitialized { .. } => {
                let target = &operation.operands[0];
                if !mutations_modelled(operation)
                    && register_places
                        .root_of(target)
                        .is_none_or(|root| !self_contained_roots.contains(&root))
                {
                    escape_operand(target, escaped);
                }
                for operand in operation.operands.iter().skip(1) {
                    escape_operand(operand, escaped);
                }
            }
            // Everything else — projections, drops, closure building, comparisons — takes its
            // places outside what this analysis models.
            _ => {
                for operand in operation.operands.iter() {
                    escape_operand(operand, escaped);
                }
            }
        }
    };

    for block_id in func.blocks() {
        let block = func.block(block_id);
        for operation in block.operations() {
            scan(operation, &mut escaped);
        }
        match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => scan(operation, &mut escaped),
            TerminatorKind::CondBr { condition, .. } => {
                escape_operand(condition, &mut escaped);
            }
            TerminatorKind::SwitchVariant { tag, .. } => escape_operand(tag, &mut escaped),
            TerminatorKind::Yield { place, .. } => escape_operand(place, &mut escaped),
            TerminatorKind::Goto { .. }
            | TerminatorKind::Return { .. }
            | TerminatorKind::PropagateError
            | TerminatorKind::EffectViolation
            | TerminatorKind::FailureDuringCleanup
            | TerminatorKind::InvariantFailure { .. } => {}
        }
    }
    (escaped, register_places)
}

/// How a call uses a visible argument, as its convention tells: a call that returns a place
/// returns one in its base, which it only reads, and its caller can then write there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ArgumentUse {
    /// Only read, and only during the call.
    Read,
    /// Only read during the call, but the returned place may be in it: it can be written through
    /// that place later.
    Lent,
    /// May be written during the call, and later if the call returns a place.
    Written,
}

impl ArgumentUse {
    /// The use of an argument that a call passes under `convention`.
    pub(crate) fn new(convention: ArgConvention) -> Self {
        match convention {
            ArgConvention::MutableRef => Self::Written,
            ArgConvention::Base => Self::Lent,
            ArgConvention::Let => Self::Read,
        }
    }

    /// The use of the visible argument at `index` of a call of type `ty`.
    pub(crate) fn of(ty: &CallImplType, index: usize) -> Self {
        Self::new(arg_convention_at(
            &ty.fn_ty.args,
            index,
            ty.result_convention,
        ))
    }
}

/// How a `call` operation uses each of its operands.
///
/// The layout is `[callee, extras.., args.., ret]`, matching the callee's parameter order
/// (`@extra`, `@arg`, `@ret`); the number of hidden evidence operands follows from the visible
/// argument count in the call's type. A call defining its result as a register has no `ret`.
pub(crate) struct CallOperands<'a> {
    pub callee: &'a mir::Value,
    /// The hidden evidence.
    pub extras: &'a [mir::Value],
    /// The value captures a direct call to a lambda passes, each a read-only `let` argument.
    pub captures: &'a [mir::Value],
    /// Visible arguments, paired with how the call uses them.
    pub arguments: Vec<(&'a mir::Value, ArgumentUse)>,
    /// The caller-provided result place, if the call writes its result through one.
    pub result: Option<&'a mir::Value>,
}

/// Returns the caller-provided result-place operand's index of a `call`, if it has one.
///
/// Use this for comparisons of operand positions. Consumers that only need the result place
/// should use [`call_result_operand`] to avoid constructing visible argument/convention pairs.
pub(crate) fn call_result_operand_index(operation: &Operation) -> Option<usize> {
    let OperationKind::Call { ty, .. } = &operation.kind else {
        return None;
    };
    let index = operation.call_result_place_index()?;
    // callee + extras + args + ret
    operation
        .operands
        .len()
        .checked_sub(ty.fn_ty.args.len() + 2)?;
    Some(index)
}

/// Returns the caller-provided result place of a `call` without constructing argument/convention
/// pairs.
pub(crate) fn call_result_operand(operation: &Operation) -> Option<&mir::Value> {
    call_result_operand_index(operation).map(|index| &operation.operands[index])
}

/// The operands of a `call`, or `None` for any other operation.
pub(crate) fn call_operands(operation: &Operation) -> Option<CallOperands<'_>> {
    let OperationKind::Call { ty, .. } = &operation.kind else {
        return None;
    };
    let operands = &operation.operands;
    let visible = ty.fn_ty.args.len();
    let result = usize::from(operation.kind.call_has_result_place());
    let leading = operands.len().checked_sub(visible + result + 1)?;
    let captures = operation.call_captures();
    let extras = leading.checked_sub(captures)?;
    Some(CallOperands {
        callee: &operands[0],
        extras: &operands[1..1 + extras],
        captures: &operands[1 + extras..1 + leading],
        arguments: operands[1 + leading..1 + leading + visible]
            .iter()
            .enumerate()
            .map(|(index, argument)| (argument, ArgumentUse::of(ty, index)))
            .collect(),
        result: (result == 1).then(|| &operands[1 + leading + visible]),
    })
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;

    use super::*;
    use crate::{
        CompilerSession, ExecutionTarget, Location,
        compiler::MirOptimization,
        containers::b,
        hir::{
            native_functions::{NativeFnNN, NativeVariantFnNN},
            value::VariantPayloadStorage,
        },
        mir::{Operation, builder::FunctionBuilder, terminator::Terminator},
        module::{LocalFunctionId, Module, ModuleId, Path, Visibility},
        std::{logic::bool_type, math::int_type},
        types::{effects::no_effects, r#type::Type},
        ustr,
    };

    fn compile(session: &mut CompilerSession, src: &str) -> ModuleId {
        session
            .compile_for(ExecutionTarget::Mir, src, "test", Path::single_str("test"))
            .expect("test source must compile")
            .module_id
    }

    fn body<'a>(session: &'a CompilerSession, module: ModuleId, name: &str) -> &'a Function {
        let id = session
            .expect_fresh_module(module)
            .get_local_function_id(ustr(name))
            .unwrap_or_else(|| panic!("no function named {name}"));
        session
            .mir_artifacts_for(module, MirOptimization::Disabled)
            .expect("MIR must be prepared")
            .get(id)
            .expect("function must have a MIR body")
    }

    fn allocas(func: &Function) -> impl Iterator<Item = ValueId> + '_ {
        func.blocks()
            .flat_map(|block| func.block(block).operations().iter())
            .filter_map(|operation| match operation.kind {
                OperationKind::Alloca { .. } => operation.result_id(),
                _ => None,
            })
    }

    /// Every fact the analysis holds at the end of the entry block, for a single-block function.
    fn entry_block_exit(func: &Function, env: ModuleEnv<'_>) -> (Analysis, State) {
        let analysis = analyze(func, env);
        let mut state = analysis.entry_state(func.entry());
        for operation in func.block(func.entry()).operations() {
            analysis.step(func, env, operation, &mut state);
        }
        (analysis, state)
    }

    /// A literal stored into a local is known; the place holding a call result is not, because
    /// nothing folds calls yet.
    #[test]
    fn a_stored_literal_is_known() {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let env = session.module_env();

        let mut builder = FunctionBuilder::new("known".into(), Default::default());
        let block = builder.add_block();
        let slot = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let constant = builder.add_constant(int_type(), LiteralValue::new_native(5isize), &env);
        builder.append_operation(
            block,
            Operation::store(span, mir::Value::Constant(constant), slot.clone()),
        );
        let loaded = builder
            .append_operation(block, Operation::load(span, slot.clone()))
            .unwrap();
        builder.set_terminator(block, Terminator::ret(span));
        let func = builder.finish(env);

        let (analysis, state) = entry_block_exit(&func, env);
        let key = analysis.place_of(&slot).expect("the alloca names a place");
        let expected = Fact::Known(Const::literal(LiteralValue::new_native(5isize)));
        assert_eq!(state.place(key), expected);
        let mir::Value::Register(slot) = slot else {
            panic!("`alloca` defines a register");
        };
        assert_eq!(
            state.register(slot),
            None,
            "structural place bindings must not be copied into flow states"
        );
        // And loading it carries the same fact into a register.
        let mir::Value::Register(loaded) = loaded else {
            panic!("`load` defines a register");
        };
        assert_eq!(state.register(loaded), Some(&expected));
    }

    #[test]
    fn a_constructed_variant_tag_compares_symbolically() {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let env = session.module_env();
        let tag = ustr("Some");
        let variant_ty = Type::variant([(tag, Type::unit())]);

        let mut builder = FunctionBuilder::new("known_variant_tag".into(), Default::default());
        let block = builder.add_block();
        let slot = builder
            .append_operation(block, Operation::alloca(span, variant_ty))
            .unwrap();
        let shell = builder
            .append_operation(
                block,
                Operation::variant(
                    span,
                    tag,
                    variant_ty,
                    Type::unit(),
                    Some(VariantPayloadStorage::Inline),
                    None,
                    None,
                ),
            )
            .unwrap();
        builder.append_operation(block, Operation::store(span, shell, slot.clone()));
        let extracted = builder
            .append_operation(block, Operation::extract_tag(span, slot))
            .unwrap();
        let equal = builder
            .append_operation(
                block,
                Operation::compare_eq(
                    span,
                    extracted,
                    mir::Value::Pattern(b(LiteralValue::new_variant_tag(tag))),
                ),
            )
            .unwrap();
        builder.set_terminator(block, Terminator::ret(span));
        let func = builder.finish(env);

        let (_, state) = entry_block_exit(&func, env);
        let mir::Value::Register(equal) = equal else {
            panic!("compare_eq defines a register")
        };
        assert_eq!(
            state.register(equal),
            Some(&Fact::Known(Const::literal(LiteralValue::new_native(true))))
        );
    }

    /// A `Let` argument place does not escape: the convention is immutable and non-escaping, and
    /// keeping those places tracked is precisely what lets a call fold.
    #[test]
    fn a_let_argument_place_does_not_escape() {
        let mut session = CompilerSession::new();
        let module = compile(&mut session, "fn f() -> int { 2 + 3 }");
        let func = body(&session, module, "f");

        let analysis = analyze(func, session.module_env());
        let escaped = allocas(func)
            .filter(|id| analysis.is_escaped(Root::Alloca(*id)))
            .count();
        assert_eq!(
            escaped, 0,
            "`2 + 3` passes every place by `Let`, so none of them may escape"
        );
    }

    /// A place reaching an operation with no transfer function escapes, and stays untracked for the
    /// whole function. `drop` is one: it hands the place to a `Value::drop` implementation.
    #[test]
    fn a_place_reaching_an_unmodelled_operation_escapes() {
        let mut session = CompilerSession::new();
        let module = compile(
            &mut session,
            "fn f() -> string { string_concat(\"ab\", \"cd\") }",
        );
        let func = body(&session, module, "f");

        let analysis = analyze(func, session.module_env());
        let escaped = allocas(func)
            .filter(|id| analysis.is_escaped(Root::Alloca(*id)))
            .count();
        assert!(
            escaped > 0,
            "the string temporaries are dropped, which this analysis does not model"
        );
    }

    /// Lowering emits a `subfield`'s index as a constant-pool reference, not an inline literal, so
    /// the analysis has to resolve the pool to track fields at all. Reading only the inline form
    /// silently disabled every field-sensitive answer — and, through the escape scan, escaped the
    /// base of every `subfield` as though its index were dynamic.
    #[test]
    fn a_field_index_from_the_constant_pool_is_resolved() {
        let mut session = CompilerSession::new();
        let module = compile(
            &mut session,
            "struct S { a: int, b: int }\nfn f() -> int { let s = S { a: 1, b: 2 }; s.a }",
        );
        let func = body(&session, module, "f");

        let analysis = analyze(func, session.module_env());
        let escaped = allocas(func)
            .filter(|id| analysis.is_escaped(Root::Alloca(*id)))
            .count();
        assert_eq!(
            escaped, 0,
            "a constant field index is not a dynamic one, so nothing may escape"
        );

        let (block, field) = func
            .blocks()
            .find_map(|block| {
                func.block(block)
                    .operations()
                    .iter()
                    .find_map(|operation| match operation.kind {
                        OperationKind::Subfield { .. } => operation.result_id(),
                        _ => None,
                    })
                    .map(|field| (block, field))
            })
            .expect("field access must contain a subfield");
        let key = analysis
            .place_of(&mir::Value::Register(field))
            .expect("the structural scan resolves the subfield");
        assert!(
            analysis
                .register_places
                .places
                .iter()
                .any(|place| place.children.contains(&key)),
            "the subfield must be interned below its base place"
        );

        let mut state = analysis.entry_state(block);
        for operation in func.block(block).operations() {
            analysis.step(func, session.module_env(), operation, &mut state);
        }
        assert_eq!(
            state.register(field),
            None,
            "subfield bindings must not be copied into flow states"
        );
    }

    /// A move leaves its source moved-out, which the folding pass must not mistake for a value.
    #[test]
    fn a_move_leaves_its_source_uninitialized() {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let env = session.module_env();

        let mut builder = FunctionBuilder::new("moved".into(), Default::default());
        let block = builder.add_block();
        let source = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        let destination = builder
            .append_operation(block, Operation::alloca(span, int_type()))
            .unwrap();
        // A move reads its source, so it must be initialized first — the verifier enforces it.
        let constant = builder.add_constant(int_type(), LiteralValue::new_native(1isize), &env);
        builder.append_operation(
            block,
            Operation::store(span, mir::Value::Constant(constant), source.clone()),
        );
        builder.append_operation(
            block,
            Operation::move_value(span, source.clone(), destination.clone()),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let func = builder.finish(env);

        let (analysis, state) = entry_block_exit(&func, env);
        let source_key = analysis.place_of(&source).expect("a tracked source place");
        assert_eq!(state.place(source_key), Fact::Uninit);
    }

    #[test]
    fn replace_transfers_both_values_before_invalidating_either() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("replace_facts".into(), Default::default());
        let block = builder.add_block();
        let mut places = Vec::new();
        for value in [1isize, 2] {
            let place = builder
                .append_operation(block, Operation::alloca(span, int_type()))
                .unwrap();
            let constant = builder.add_constant(int_type(), LiteralValue::new_native(value), &env);
            builder.append_operation(
                block,
                Operation::store(span, mir::Value::Constant(constant), place.clone()),
            );
            places.push(place);
        }
        builder.append_operation(
            block,
            Operation::replace(span, places[0].clone(), places[1].clone(), None),
        );
        builder.set_terminator(block, Terminator::ret(span));
        let func = builder.finish(env);
        let (analysis, state) = entry_block_exit(&func, env);
        for (place, expected) in places.iter().zip([2isize, 1]) {
            assert_eq!(
                state.place(analysis.place_of(place).unwrap()),
                Fact::Known(Const::literal(LiteralValue::new_native(expected)))
            );
        }
    }

    #[test]
    fn a_managed_array_assignment_preserves_its_known_length() {
        let mut session = CompilerSession::new();
        // BuildArray storage stays tracked through drop; arbitrary managed slots are deliberately
        // still excluded by the separate escape census.
        let source = "fn choose() -> int {\n\
                let mut value = [1];\n\
                value = [2, 3];\n\
                if len(value) == 2 { 20 } else { 10 }\n\
            }";
        let module = compile(&mut session, source);
        let raw = body(&session, module, "choose");
        assert!(raw.blocks().any(|block| {
            raw.block(block)
                .operations()
                .iter()
                .any(|op| matches!(op.kind, OperationKind::Replace))
        }));
        session.set_mir_optimization(MirOptimization::Enabled);
        session
            .prepare_execution_target(ExecutionTarget::Mir, module)
            .expect("MIR preparation failed");
        let id = session
            .expect_fresh_module(module)
            .get_local_function_id(ustr("choose"))
            .unwrap();
        let optimized = session
            .mir_artifacts_for(module, MirOptimization::Enabled)
            .unwrap()
            .get(id)
            .unwrap();
        assert!(optimized.blocks().all(|block| !matches!(
            optimized.block(block).terminator().kind,
            TerminatorKind::SwitchVariant { .. } | TerminatorKind::CondBr { .. }
        )));
        assert!(
            optimized
                .constants()
                .iter()
                .any(|constant| constant.representation == LiteralValue::new_native(20isize))
        );
    }

    /// An entry of a *constant* dictionary is a known function — the fact devirtualization reads.
    ///
    /// Constant dictionary operands do not appear in emitted MIR: a `dict_entry` reads a
    /// dictionary *parameter*, which only becomes constant once inlining substitutes the caller's
    /// operand for it. So this is exercised on a hand-built function until inlining lands.
    #[test]
    fn an_entry_of_a_constant_dictionary_is_a_known_function() {
        let mut session = CompilerSession::new();
        // Harvest a real dictionary from lowered MIR rather than fabricating one.
        let module = compile(
            &mut session,
            "fn addg(a, b) { a + b }\nfn main() -> int { addg(1, 2) }",
        );
        let dictionary = body(&session, module, "main")
            .blocks()
            .flat_map(|block| {
                body(&session, module, "main")
                    .block(block)
                    .operations()
                    .to_vec()
            })
            .find_map(|operation| {
                operation.operands.iter().find_map(|operand| match operand {
                    mir::Value::Dictionary(id) => Some(*id),
                    _ => None,
                })
            })
            .expect("the generic call passes a constant dictionary");

        let span = Location::new_synthesized();
        let env = session.module_env();
        let mut builder = FunctionBuilder::new("entry".into(), Default::default());
        let block = builder.add_block();
        let entry = builder
            .append_operation(
                block,
                Operation::dict_entry(
                    span,
                    mir::Value::Dictionary(dictionary),
                    session
                        .expect_fresh_module(dictionary.module_id)
                        .get_impl_data(dictionary.impl_id)
                        .unwrap()
                        .trait_id,
                    TraitDictionaryEntryIndex::new(0),
                    int_type(),
                ),
            )
            .unwrap();
        builder.set_terminator(block, Terminator::ret(span));
        let func = builder.finish(env);

        let (analysis, state) = entry_block_exit(&func, env);
        let key = analysis.place_of(&entry).expect("the entry names a place");
        assert!(
            matches!(state.place(key), Fact::Known(Const::Function(_))),
            "an entry of a constant dictionary must resolve: {:?}",
            state.place(key)
        );
    }

    /// Facts that disagree on two paths join to `Unknown`.
    #[test]
    fn disagreeing_paths_join_to_unknown() {
        assert_eq!(
            Fact::Known(Const::Function(FunctionId {
                module: ModuleId::new(0),
                function: LocalFunctionId::new(0),
            }))
            .join(&Fact::Uninit),
            Fact::Unknown
        );
        assert_eq!(Fact::Uninit.join(&Fact::Uninit), Fact::Uninit);
    }

    #[test]
    fn interned_places_share_paths_and_invalidate_only_the_written_subtree() {
        let mut builder = PlaceBuilder {
            bindings: PlaceBindings::default(),
            roots: FxHashMap::default(),
            fields: FxHashMap::default(),
        };
        let root = builder.intern_root(Root::Alloca(ValueId::from_index(0)));
        let field = builder.intern_field(root, ProjectionIndex::from_index(0));
        let same_field = builder.intern_field(root, ProjectionIndex::from_index(0));
        let nested = builder.intern_field(field, ProjectionIndex::from_index(0));
        let sibling = builder.intern_field(root, ProjectionIndex::from_index(1));
        assert_eq!(field, same_field, "identical paths must share one place id");
        let bindings = builder.finish();

        let known = |value| Fact::Known(Const::literal(LiteralValue::new_native(value)));
        let mut state = State::default();
        state.places.insert(root, known(1isize));
        state.places.insert(field, known(2isize));
        state.places.insert(nested, known(3isize));
        state.places.insert(sibling, known(4isize));

        state.set_place(field, Fact::Uninit, &bindings);
        assert_eq!(state.place(root), known(1isize));
        assert_eq!(state.place(field), Fact::Uninit);
        assert!(!state.places.contains_key(&nested));
        assert_eq!(state.place(sibling), known(4isize));

        state.set_place(root, known(5isize), &bindings);
        assert_eq!(state.places.len(), 1);
        assert_eq!(state.place(root), known(5isize));
    }

    /// A back edge can invalidate the fact first propagated from the entry. The worklist must then
    /// revisit the header and its successors rather than treating their first states as settled.
    #[test]
    fn a_loop_back_edge_revisits_changed_entries() {
        let session = CompilerSession::new();
        let span = Location::new_synthesized();
        let env = session.module_env();

        let mut builder = FunctionBuilder::new("loop_join".into(), Default::default());
        let entry = builder.add_block();
        let header = builder.add_block();
        let body = builder.add_block();
        let exit = builder.add_block();
        let slot = builder
            .append_operation(entry, Operation::alloca(span, int_type()))
            .unwrap();
        let one = builder.add_constant(int_type(), LiteralValue::new_native(1isize), &env);
        let two = builder.add_constant(int_type(), LiteralValue::new_native(2isize), &env);
        let condition = builder.add_constant(bool_type(), LiteralValue::new_native(true), &env);
        builder.append_operation(
            entry,
            Operation::store(span, mir::Value::Constant(one), slot.clone()),
        );
        builder.set_terminator(entry, Terminator::goto(span, header));
        builder.set_terminator(
            header,
            Terminator::cond_br(span, mir::Value::Constant(condition), body, exit),
        );
        builder.append_operation(
            body,
            Operation::store(span, mir::Value::Constant(two), slot.clone()),
        );
        builder.set_terminator(body, Terminator::goto(span, header));
        builder.set_terminator(exit, Terminator::ret(span));
        let func = builder.finish(env);

        let analysis = analyze(&func, env);
        let state = analysis.entry_state(header);
        let key = analysis.place_of(&slot).expect("the alloca names a place");
        assert_eq!(
            state.place(key),
            Fact::Outcomes([Outcome::Int(1), Outcome::Int(2)].into())
        );
    }

    // --- Finite outcome domains ---

    fn codes() -> Fact {
        Fact::from_outcomes(vec![Outcome::Int(-1), Outcome::Int(0), Outcome::Int(1)])
    }

    #[test]
    fn outcome_joins_are_bounded_unions() {
        let one = Fact::from_outcomes(vec![Outcome::Int(1)]);
        let zero = Fact::from_outcomes(vec![Outcome::Int(0)]);
        assert_eq!(
            one.join(&zero),
            Fact::Outcomes([Outcome::Int(0), Outcome::Int(1)].into())
        );
        assert_eq!(codes().join(&Fact::Unknown), Fact::Unknown);
        assert_eq!(codes().join(&Fact::Uninit), Fact::Unknown);
        let wide = (0..MAX_OUTCOMES as isize).map(Outcome::Int);
        assert_eq!(
            Fact::from_outcomes(wide).join(&Fact::from_outcomes(vec![Outcome::Int(99)])),
            Fact::Unknown
        );
    }

    #[test]
    fn outcome_predicates_do_not_follow_overwritten_storage() {
        let place = PlaceId::from_index(0);
        let slot = ValueId::from_index(0);
        let read = ValueId::from_index(1);
        let test = ValueId::from_index(2);
        let mut bindings = PlaceBindings::default();
        bindings.places.push(Place {
            root: Root::Alloca(slot),
            children: vec![],
            depth: 0,
        });
        bindings.registers.insert(slot, PlaceBinding::Exact(place));
        let mut state = State::default();
        state.places.insert(place, codes());
        state.registers.insert(read, codes());
        state.remember_read(read, &mir::Value::Register(slot), &bindings);
        state.tests.insert(
            test,
            EqualityTest {
                subject: Subject::Place(place),
                pattern: Outcome::Int(-1),
            },
        );
        let yes = BlockId::from_index(1);
        let no = BlockId::from_index(2);
        let branch = TerminatorKind::CondBr {
            condition: mir::Value::Register(test),
            then_target: yes,
            else_target: no,
        };
        assert_eq!(
            state.on_edge(&branch, no, &bindings).unwrap().place(place),
            Fact::Outcomes([Outcome::Int(0), Outcome::Int(1)].into())
        );
        state.set_place(place, Fact::from_outcomes(vec![Outcome::Int(2)]), &bindings);
        assert!(state.tests.is_empty());
        assert!(state.origins.is_empty());
        assert_eq!(
            state.on_edge(&branch, yes, &bindings).unwrap().place(place),
            Fact::from_outcomes(vec![Outcome::Int(2)])
        );
        // The old loaded value remains usable, but a test of it only refines that snapshot.
        state.tests.insert(
            test,
            EqualityTest {
                subject: Subject::Register(read),
                pattern: Outcome::Int(-1),
            },
        );
        let edge = state.on_edge(&branch, yes, &bindings).unwrap();
        assert_eq!(
            edge.registers[&read],
            Fact::from_outcomes(vec![Outcome::Int(-1)])
        );
        assert_eq!(
            edge.place(place),
            Fact::from_outcomes(vec![Outcome::Int(2)])
        );
        // Re-executing a register definition in a loop invalidates tests of its previous value.
        state.invalidate_subjects(|subject| subject == Subject::Register(read));
        assert!(state.tests.is_empty());
    }

    #[test]
    fn impossible_restrictions_mark_the_edge_unreachable() {
        let place = PlaceId::from_index(0);
        let read = ValueId::from_index(1);
        let less = Outcome::Tag(ustr("Less"));
        let fact = Fact::from_outcomes([less]);
        let mut state = State::default();
        state.places.insert(place, fact.clone());
        state.registers.insert(read, fact.clone());
        state.origins.insert(read, Subject::Place(place));
        assert!(
            state
                .restrict(Subject::Place(place), |value| *value != less)
                .is_none()
        );
        let yes = BlockId::from_index(1);
        let no = BlockId::from_index(2);
        let branch = TerminatorKind::SwitchVariant {
            tag: mir::Value::Register(read),
            cases: vec![(ustr("Less"), yes)],
            default: no,
        };
        assert!(
            state
                .on_edge(&branch, no, &PlaceBindings::default())
                .is_none()
        );
        assert!(matches!(
            state.on_edge(&branch, yes, &PlaceBindings::default()),
            Some(Cow::Borrowed(_))
        ));
    }

    #[test]
    fn unreachable_predecessors_do_not_weaken_join_facts() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("unreachable_join".into(), Default::default());
        let root = builder.add_block();
        let dead = builder.add_block();
        let join = builder.add_block();
        let slot = builder
            .append_operation(root, Operation::alloca(span, int_type()))
            .unwrap();
        let one = mir::Value::Constant(builder.add_constant(
            int_type(),
            LiteralValue::new_native(1isize),
            &env,
        ));
        let two = mir::Value::Constant(builder.add_constant(
            int_type(),
            LiteralValue::new_native(2isize),
            &env,
        ));
        builder.append_operation(root, Operation::store(span, one, slot.clone()));
        let test = builder
            .append_operation(
                root,
                Operation::compare_eq(
                    span,
                    slot.clone(),
                    mir::Value::Pattern(Box::new(LiteralValue::new_native(1isize))),
                ),
            )
            .unwrap();
        builder.set_terminator(root, Terminator::cond_br(span, test, join, dead));
        builder.append_operation(dead, Operation::store(span, two, slot.clone()));
        builder.set_terminator(dead, Terminator::goto(span, join));
        builder.set_terminator(join, Terminator::ret(span));
        let func = builder.finish(env);
        let analysis = analyze(&func, env);
        assert!(analysis.entry_states[dead].is_none());
        assert_eq!(
            analysis
                .entry_state(join)
                .place(analysis.place_of(&slot).unwrap()),
            Fact::Known(Const::literal(LiteralValue::new_native(1isize)))
        );
    }

    #[test]
    fn loop_widening_can_make_an_initially_impossible_edge_reachable() {
        let session = CompilerSession::new();
        let env = session.module_env();
        let span = Location::new_synthesized();
        let mut builder = FunctionBuilder::new("widening_edge".into(), Default::default());
        let root = builder.add_block();
        let header = builder.add_block();
        let body = builder.add_block();
        let exit = builder.add_block();
        let slot = builder
            .append_operation(root, Operation::alloca(span, int_type()))
            .unwrap();
        let zero = mir::Value::Constant(builder.add_constant(
            int_type(),
            LiteralValue::new_native(0isize),
            &env,
        ));
        let one = mir::Value::Constant(builder.add_constant(
            int_type(),
            LiteralValue::new_native(1isize),
            &env,
        ));
        builder.append_operation(root, Operation::store(span, zero, slot.clone()));
        builder.set_terminator(root, Terminator::goto(span, header));
        let test = builder
            .append_operation(
                header,
                Operation::compare_eq(
                    span,
                    slot.clone(),
                    mir::Value::Pattern(Box::new(LiteralValue::new_native(0isize))),
                ),
            )
            .unwrap();
        builder.set_terminator(header, Terminator::cond_br(span, test, body, exit));
        builder.append_operation(body, Operation::store(span, one, slot.clone()));
        builder.set_terminator(body, Terminator::goto(span, header));
        builder.set_terminator(exit, Terminator::ret(span));
        let func = builder.finish(env);
        let analysis = analyze(&func, env);
        assert!(analysis.entry_states[exit].is_some());
        assert_eq!(
            analysis
                .entry_state(exit)
                .place(analysis.place_of(&slot).unwrap()),
            Fact::Known(Const::literal(LiteralValue::new_native(1isize)))
        );
    }

    #[test]
    fn untracked_subjects_do_not_clobber_materialized_facts() {
        let place = PlaceId::from_index(0);
        let read = ValueId::from_index(1);
        let mut state = State::default();
        state.registers.insert(read, codes());
        state.origins.insert(read, Subject::Place(place));
        let original = state.clone();
        let edge = state.restrict(Subject::Place(place), |_| true).unwrap();
        assert!(matches!(edge, Cow::Borrowed(_)));
        assert_eq!(*edge, original);
        state.places.insert(place, Fact::Unknown);
        let edge = state.restrict(Subject::Place(place), |_| true).unwrap();
        assert!(matches!(edge, Cow::Borrowed(_)));
        assert_eq!(edge.register(read), Some(&codes()));
    }

    #[test]
    fn restrictions_copy_only_when_the_domain_narrows() {
        let place = PlaceId::from_index(0);
        let read = ValueId::from_index(1);
        let mut state = State::default();
        state.places.insert(place, codes());
        state.registers.insert(read, codes());
        state.origins.insert(read, Subject::Place(place));
        assert!(matches!(
            state.restrict(Subject::Place(place), |_| true),
            Some(Cow::Borrowed(_))
        ));
        assert!(state.restrict(Subject::Place(place), |_| false).is_none());
        let narrowed = state
            .restrict(Subject::Place(place), |value| *value == Outcome::Int(0))
            .unwrap();
        assert!(matches!(narrowed, Cow::Owned(_)));
        let zero = Fact::from_outcomes([Outcome::Int(0)]);
        assert_eq!(narrowed.place(place), zero);
        assert_eq!(narrowed.register(read), Some(&zero));
        assert_eq!(state.place(place), codes());
        assert_eq!(state.register(read), Some(&codes()));
    }

    fn host_session() -> CompilerSession {
        let mut session = CompilerSession::new();
        session.set_mir_optimization(MirOptimization::Enabled);
        let path = Path::single_str("host_ordering");
        let mut host = Module::new(session.modules().next_id(), path.clone());
        // Deliberately not a std identity, and ordered in the opposite direction.
        let compare = NativeVariantFnNN::from_rust(|a: isize, b: isize| b.cmp(&a))
            .description(["a", "b"], "Host comparison", no_effects())
            .add_to(&mut host, ustr("compare"), Visibility::Public);
        host.add_function(
            ustr("ordinary"),
            NativeFnNN::from_rust(isize::wrapping_sub).description(
                ["a", "b"],
                "Unrestricted result",
                no_effects(),
            ),
        );
        NativeVariantFnNN::from_rust(|_: isize, _: isize| Ordering::Less)
            .description(["a", "b"], "No ordering laws", no_effects())
            .add_to(&mut host, ustr("not_reflexive"), Visibility::Public);
        let id = session.register_module(path, host);
        assert!(
            session
                .known_callees()
                .resolve(
                    FunctionId {
                        module: id,
                        function: compare
                    },
                    |_| None
                )
                .is_none()
        );
        session
    }

    fn optimized(session: &mut CompilerSession, source: &str) -> String {
        let id = session
            .compile_for(
                ExecutionTarget::Mir,
                source,
                "outcomes",
                Path::single_str("outcomes"),
            )
            .expect("comparison fixture compiles")
            .module_id;
        session.emit_mir_module(id)
    }

    #[test]
    fn semantic_ordering_outcomes_do_not_depend_on_the_producer() {
        let mut session = host_session();
        let body = optimized(
            &mut session,
            "fn classify(value: Ordering) -> int {
            match value { Less => 10, _ => match value { Less => 987654, _ => 20 } }
        }",
        );
        assert!(
            !body.contains("987654"),
            "an excluded variant remains excluded:\n{body}"
        );
    }

    #[test]
    fn host_ordering_wrappers_inline_without_assuming_ordering_laws() {
        let mut session = host_session();
        let source = "fn compare(a: int, b: int) -> Ordering { host_ordering::compare(a, b) }
        fn below(a: int, b: int) -> bool { match compare(a, b) { Less => true, _ => false } }
        fn reflexive(a: int) -> Ordering { host_ordering::not_reflexive(a, a) }
        fn main() { (below(9, 2), below(2, 9), below(3, 3), reflexive(5)) }";
        let body = optimized(&mut session, source);
        let below = body
            .split("fn below(")
            .nth(1)
            .unwrap()
            .split("\nfn ")
            .next()
            .unwrap();
        assert!(below.contains("call host_ordering::compare"), "{below}");
        assert!(
            !below.contains("variant "),
            "the semantic native result requires no variant construction:\n{below}"
        );
        let optimized = session.eval_mir("run_optimized_outcomes", source);
        session.set_mir_optimization(MirOptimization::Disabled);
        let raw = session.eval_mir("run_raw_outcomes", source);
        assert_eq!(optimized, raw);
        assert_eq!(optimized, "(true, false, false, Less)");
    }
}
