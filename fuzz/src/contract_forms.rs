// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Generator and oracle for contracts that must mean the same however they are written.
//!
//! A program declares traits with an output type or an output effect, parent traits whose
//! `where` clauses imply requirements on them, blanket implementations with prerequisites, and
//! one function, or two that call each other, whose `where` clause names them. An output of a
//! requirement is written, left to infer with `_`, or omitted for an effect, and so is the
//! return type.
//!
//! Two things must not change what the compiler answers, which is whether the program compiles
//! and the signatures that its functions publish:
//!
//! - the order of the implementations and functions, of the prerequisites of an
//!   implementation, of the requirements that a parent implies and of those that a clause
//!   writes;
//! - writing what was inferred: where the program compiles, each output left to infer can be
//!   written with one of the values that it may take, and all of them together, without
//!   changing a signature.
//!
//! The second holds only where inference gave every hole a value that the source can write: a
//! program that publishes a generic that it does not declare is not checked for it.
//!
//! A program that is rejected is checked for the converse on each pair of its holes: where
//! writing either of them compiles to the signatures that writing both gives, each is inferred
//! from the other, so leaving both to infer must compile too. This does not hold where the
//! error asks to write more: where the compiler cannot tell which implementation applies,
//! where an output effect decides which requirements are the same, and where it infers a
//! requirement that the clause does not declare, as for a number that stays generic.

use arbitrary::{Result, Unstructured};
use ferlium::{CompilerSession, format::FormatWith, module::Path};
use std::fmt::Write;

/// A type that the source writes for an output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ground {
    Int,
    Bool,
}

impl Ground {
    fn name(self) -> &'static str {
        match self {
            Ground::Int => "int",
            Ground::Bool => "bool",
        }
    }

    fn value(self) -> &'static str {
        match self {
            Ground::Int => "1",
            Ground::Bool => "true",
        }
    }
}

/// An output type of a requirement of a clause, or a return type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutTy {
    /// `_`, left to infer.
    Hole,
    Ground(Ground),
    /// The generic `R` of the function.
    Generic,
}

/// An output effect of a requirement of a clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutEff {
    /// Not written, left to infer.
    Omitted,
    Pure,
    Fallible,
    /// The effect generic `G` of the function.
    Generic,
}

/// An output effect that a parent trait or an implementation states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatedEff {
    Pure,
    Fallible,
    /// The effect that the item leaves open: the output effect `K` of a parent, the effect
    /// generic `E` of an implementation.
    Own,
}

/// The second argument of `W` in a requirement that a parent or an implementation states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// The type that the item leaves open: the output `M` of a parent, the generic `B` of an
    /// implementation.
    Own,
    Ground(Ground),
    /// A callback of this effect, so that an effect decides which requirements are of one
    /// application.
    Callback(StatedEff),
}

/// One of the two traits with an output effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Performer {
    Perf,
    Pin,
}

impl Performer {
    fn name(self) -> &'static str {
        match self {
            Performer::Perf => "Perf",
            Performer::Pin => "Pin",
        }
    }

    fn output(self) -> &'static str {
        match self {
            Performer::Perf => "O",
            Performer::Pin => "I",
        }
    }
}

/// A requirement that a parent trait implies, or a prerequisite of an implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stated {
    /// `Src` of the type itself, whose output is the open type of the item.
    Source,
    /// `Perf` or `Pin` of `W` of the type and a slot.
    Performs(Performer, Slot, StatedEff),
}

/// A parent trait `P<n>`, with the output effect `K` if a requirement that it implies uses
/// it, and a method.
#[derive(Clone, Debug)]
pub struct Parent {
    /// Whether it has the output `M`, which its method returns: else what it leaves open is
    /// `int`.
    pub output: bool,
    pub implied: Vec<Stated>,
}

/// A blanket implementation of `Pick`, of output `out`.
#[derive(Clone, Debug)]
pub struct PickImpl {
    pub out: Ground,
    pub prerequisites: Vec<Stated>,
}

/// A requirement that the clause of a function writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Requirement {
    /// `A: P<n><M = .., ! K = ..>`.
    Parent(usize, OutTy, OutEff),
    /// `A: Pick<Out = ..>`.
    Pick(OutTy),
    /// `A: Src<Out = ..>`.
    Source(OutTy),
    /// `W<A, ..>: Perf<! O = ..>`, or `Pin`.
    Performs(Performer, Ground, OutEff),
}

/// What a function computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Body {
    One,
    Pick,
    /// `perf(W(x, 1))`, or `pin`.
    Perform(Performer),
    /// Calls the method of a parent, as an `int`, then picks.
    ParentThenPick(usize),
    /// Calls the method of a parent, as an `int`, then performs.
    ParentThenPerform(usize, Performer),
    /// Statements that each state something of an output effect, then `1`: their order is
    /// one of those in which a program is written.
    Uses([Option<Use>; 3]),
}

/// A statement of a body that states the output effect of a performer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// `lo_perf(W(x, (1: int)))`, or `hi_`, or `_pin`: a function that asks for the pure
    /// effect, if `true`, or for the fallible one.
    Asks(Performer, bool),
    /// `perf(W(x, (1: int)))`, or `pin`.
    Perform(Performer),
    /// `let a: int = p<n>(x)`.
    Parent(usize),
    /// `perf(W(x, p<n>(x)))`, or `pin`: of what the method of a parent returns.
    PerformParent(usize, Performer),
}

/// A function `test` or `other`.
#[derive(Clone, Debug)]
pub struct Function {
    pub requirements: Vec<Requirement>,
    /// Whether the clause ends with `..`.
    pub partial: bool,
    pub ret: OutTy,
    pub body: Body,
}

#[derive(Clone, Debug)]
pub struct ContractProgram {
    pub parents: Vec<Parent>,
    /// The output of the blanket implementation of `Src`, if there is one.
    pub source: Option<Ground>,
    pub picks: Vec<PickImpl>,
    /// One function, or two that call each other.
    pub functions: Vec<Function>,
}

/// The orders in which a program is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// Whether the implementations come after the functions.
    pub impls_last: bool,
    /// Whether the implementations, the functions, the prerequisites of each implementation
    /// and the requirements that each parent implies are reversed.
    pub reversed: bool,
    /// By how much the requirements of each clause and the statements of each body are
    /// rotated.
    pub clause_rotation: usize,
}

pub const ORDERS: [Order; 4] = [
    Order {
        impls_last: false,
        reversed: false,
        clause_rotation: 0,
    },
    Order {
        impls_last: true,
        reversed: false,
        clause_rotation: 1,
    },
    Order {
        impls_last: false,
        reversed: true,
        clause_rotation: 0,
    },
    Order {
        impls_last: true,
        reversed: true,
        clause_rotation: 2,
    },
];

/// An output that a clause or a return type leaves to infer, by its function and its place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hole {
    Return(usize),
    /// The output type of a requirement.
    Type(usize, usize),
    /// The output effect of a requirement.
    Effect(usize, usize),
}

/// What is written in place of a hole.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Written {
    Type(OutTy),
    Effect(OutEff),
}

const GROUNDS: [Ground; 2] = [Ground::Int, Ground::Bool];
const PERFORMERS: [Performer; 2] = [Performer::Perf, Performer::Pin];
const STATED_EFFS: [StatedEff; 3] = [StatedEff::Pure, StatedEff::Fallible, StatedEff::Own];
const OUT_TYS: [OutTy; 5] = [
    OutTy::Hole,
    OutTy::Hole,
    OutTy::Ground(Ground::Int),
    OutTy::Ground(Ground::Bool),
    OutTy::Generic,
];
const OUT_EFFS: [OutEff; 5] = [
    OutEff::Omitted,
    OutEff::Omitted,
    OutEff::Pure,
    OutEff::Fallible,
    OutEff::Generic,
];

const RETURNS: [OutTy; 5] = [
    OutTy::Hole,
    OutTy::Hole,
    OutTy::Hole,
    OutTy::Ground(Ground::Int),
    OutTy::Generic,
];

fn pick<T: Copy>(u: &mut Unstructured, choices: &[T]) -> Result<T> {
    Ok(*u.choose(choices)?)
}

fn stated(u: &mut Unstructured) -> Result<Stated> {
    if u.ratio(1, 4)? {
        return Ok(Stated::Source);
    }
    let slot = match u.int_in_range(0..=5)? {
        0 | 1 => Slot::Own,
        2 | 3 => Slot::Callback(pick(u, &STATED_EFFS)?),
        _ => Slot::Ground(pick(u, &GROUNDS)?),
    };
    Ok(Stated::Performs(
        pick(u, &PERFORMERS)?,
        slot,
        pick(u, &STATED_EFFS)?,
    ))
}

fn stated_list(u: &mut Unstructured, most: usize) -> Result<Vec<Stated>> {
    let mut list = Vec::new();
    for _ in 0..u.int_in_range(0..=most)? {
        let stated = stated(u)?;
        if !list.contains(&stated) {
            list.push(stated);
        }
    }
    Ok(list)
}

impl Function {
    fn generate(u: &mut Unstructured, parents: usize) -> Result<Self> {
        let mut requirements = Vec::new();
        for _ in 0..u.int_in_range(0..=4)? {
            let requirement = match u.int_in_range(0..=5)? {
                0 | 1 if parents > 0 => Requirement::Parent(
                    u.int_in_range(0..=parents - 1)?,
                    pick(u, &OUT_TYS[..4])?,
                    pick(u, &OUT_EFFS)?,
                ),
                2 => Requirement::Pick(pick(u, &OUT_TYS)?),
                3 => Requirement::Source(pick(u, &OUT_TYS[..4])?),
                _ => Requirement::Performs(
                    pick(u, &PERFORMERS)?,
                    pick(u, &GROUNDS)?,
                    pick(u, &OUT_EFFS)?,
                ),
            };
            requirements.push(requirement);
        }
        let parent = |u: &mut Unstructured| u.int_in_range(0..=parents.max(1) - 1);
        let use_ = |u: &mut Unstructured| {
            Ok(match u.int_in_range(0..=4)? {
                0 | 1 => Use::Asks(pick(u, &PERFORMERS)?, u.arbitrary()?),
                3 if parents > 0 => Use::Parent(parent(u)?),
                4 if parents > 0 => Use::PerformParent(parent(u)?, pick(u, &PERFORMERS)?),
                _ => Use::Perform(pick(u, &PERFORMERS)?),
            })
        };
        let body = match u.int_in_range(0..=8)? {
            0 => Body::One,
            1 | 2 => Body::Pick,
            3 => Body::Perform(pick(u, &PERFORMERS)?),
            4 if parents > 0 => Body::ParentThenPick(parent(u)?),
            5 if parents > 0 => Body::ParentThenPerform(parent(u)?, pick(u, &PERFORMERS)?),
            6..=8 => {
                let mut uses = [None; 3];
                for slot in uses.iter_mut().take(u.int_in_range(1..=3)?) {
                    *slot = Some(use_(u)?);
                }
                Body::Uses(uses)
            }
            _ => Body::One,
        };
        Ok(Self {
            requirements,
            partial: u.ratio(2, 3)?,
            ret: pick(u, &RETURNS)?,
            body,
        })
    }

    /// Whether the function declares the generic `R`: it writes it.
    fn declares_generic(&self) -> bool {
        self.ret == OutTy::Generic
            || self.requirements.iter().any(|requirement| {
                matches!(
                    requirement,
                    Requirement::Pick(OutTy::Generic) | Requirement::Source(OutTy::Generic)
                )
            })
    }

    /// Whether the function declares the effect generic `G`: it writes it, in a requirement of
    /// one of `parents` that has an output effect, or of a trait that has one.
    fn declares_effect_generic(&self, parents: &[Parent]) -> bool {
        self.requirements
            .iter()
            .any(|requirement| match *requirement {
                Requirement::Parent(parent, _, eff) => {
                    eff == OutEff::Generic && parents[parent].has_effect()
                }
                Requirement::Performs(_, _, eff) => eff == OutEff::Generic,
                Requirement::Pick(_) | Requirement::Source(_) => false,
            })
    }
}

impl Stated {
    /// Whether it names the effect that its item leaves open.
    fn names_own_effect(&self) -> bool {
        matches!(
            self,
            Stated::Performs(_, _, StatedEff::Own)
                | Stated::Performs(_, Slot::Callback(StatedEff::Own), _)
        )
    }
}

impl Parent {
    fn has_effect(&self) -> bool {
        self.implied.iter().any(Stated::names_own_effect)
    }
}

/// `list` in the order that `reversed` tells.
fn ordered<T>(list: &[T], reversed: bool) -> Vec<&T> {
    if reversed {
        list.iter().rev().collect()
    } else {
        list.iter().collect()
    }
}

/// A requirement stated on `subject`, with `own_ty` and `own_eff` for what the item leaves open.
fn render_stated(stated: Stated, subject: &str, own_ty: &str, own_eff: &str) -> String {
    match stated {
        Stated::Source => format!("{subject}: Src<Out = {own_ty}>"),
        Stated::Performs(performer, slot, eff) => {
            let effect = |eff| match eff {
                StatedEff::Pure => "()",
                StatedEff::Fallible => "fallible",
                StatedEff::Own => own_eff,
            };
            let slot = match slot {
                Slot::Own => own_ty.to_string(),
                Slot::Ground(ground) => ground.name().to_string(),
                Slot::Callback(eff) => format!("(() -> int ! {})", effect(eff)),
            };
            let eff = effect(eff);
            format!(
                "W<{subject}, {slot}>: {}<! {} = {eff}>",
                performer.name(),
                performer.output()
            )
        }
    }
}

fn out_ty(ty: OutTy) -> &'static str {
    match ty {
        OutTy::Hole => "_",
        OutTy::Ground(ground) => ground.name(),
        OutTy::Generic => "R",
    }
}

/// The output effect `name` written as `eff`, after `separator`, or nothing if it is omitted.
fn out_eff(separator: &str, name: &str, eff: OutEff) -> String {
    let eff = match eff {
        OutEff::Omitted => return String::new(),
        OutEff::Pure => "()",
        OutEff::Fallible => "fallible",
        OutEff::Generic => "G",
    };
    format!("{separator}! {name} = {eff}")
}

impl ContractProgram {
    pub fn generate(u: &mut Unstructured) -> Result<Self> {
        let mut parents = Vec::new();
        for _ in 0..u.int_in_range(0..=3)? {
            parents.push(Parent {
                output: u.ratio(2, 3)?,
                implied: stated_list(u, 3)?,
            });
        }
        let source = if u.ratio(2, 3)? {
            Some(pick(u, &GROUNDS)?)
        } else {
            None
        };
        let mut picks = Vec::new();
        for _ in 0..u.int_in_range(0..=2)? {
            let mut prerequisites = stated_list(u, 3)?;
            // An effect generic of an implementation is one that a prerequisite gives.
            let given = prerequisites
                .iter()
                .any(|stated| matches!(stated, Stated::Performs(_, _, StatedEff::Own)));
            if !given {
                for stated in &mut prerequisites {
                    if let Stated::Performs(_, slot @ Slot::Callback(StatedEff::Own), _) = stated {
                        *slot = Slot::Callback(StatedEff::Pure);
                    }
                }
                let mut distinct = Vec::new();
                for stated in prerequisites {
                    if !distinct.contains(&stated) {
                        distinct.push(stated);
                    }
                }
                prerequisites = distinct;
            }
            picks.push(PickImpl {
                out: pick(u, &GROUNDS)?,
                prerequisites,
            });
        }
        let mut functions = vec![Function::generate(u, parents.len())?];
        if u.ratio(1, 3)? {
            functions.push(Function::generate(u, parents.len())?);
        }
        Ok(Self {
            parents,
            source,
            picks,
            functions,
        })
    }

    /// The outputs that the functions leave to infer.
    pub fn holes(&self) -> Vec<Hole> {
        let mut holes = Vec::new();
        for (function, declared) in self.functions.iter().enumerate() {
            if declared.ret == OutTy::Hole {
                holes.push(Hole::Return(function));
            }
            for (index, requirement) in declared.requirements.iter().enumerate() {
                let (ty, eff) = match *requirement {
                    Requirement::Parent(parent, ty, eff) => {
                        let parent = &self.parents[parent];
                        (
                            parent.output.then_some(ty),
                            parent.has_effect().then_some(eff),
                        )
                    }
                    Requirement::Pick(ty) | Requirement::Source(ty) => (Some(ty), None),
                    Requirement::Performs(_, _, eff) => (None, Some(eff)),
                };
                if ty == Some(OutTy::Hole) {
                    holes.push(Hole::Type(function, index));
                }
                if eff == Some(OutEff::Omitted) {
                    holes.push(Hole::Effect(function, index));
                }
            }
        }
        holes
    }

    /// What may be written in place of `hole`: every value that inference can give it and
    /// that the function can write.
    pub fn candidates(&self, hole: Hole) -> Vec<Written> {
        let (Hole::Return(function) | Hole::Type(function, _) | Hole::Effect(function, _)) = hole;
        let function = &self.functions[function];
        match hole {
            Hole::Return(_) | Hole::Type(..) => GROUNDS
                .iter()
                .map(|ground| OutTy::Ground(*ground))
                .chain(function.declares_generic().then_some(OutTy::Generic))
                .map(Written::Type)
                .collect(),
            Hole::Effect(..) => [OutEff::Pure, OutEff::Fallible]
                .into_iter()
                .chain(
                    function
                        .declares_effect_generic(&self.parents)
                        .then_some(OutEff::Generic),
                )
                .map(Written::Effect)
                .collect(),
        }
    }

    /// The program with `written` in place of the holes that it names.
    pub fn filled(&self, written: &[(Hole, Written)]) -> Self {
        let mut program = self.clone();
        for (hole, value) in written {
            match (*hole, *value) {
                (Hole::Return(function), Written::Type(ty)) => program.functions[function].ret = ty,
                (Hole::Type(function, index), Written::Type(ty)) => {
                    match &mut program.functions[function].requirements[index] {
                        Requirement::Parent(_, out, _)
                        | Requirement::Pick(out)
                        | Requirement::Source(out) => *out = ty,
                        Requirement::Performs(..) => unreachable!("it has no output type"),
                    }
                }
                (Hole::Effect(function, index), Written::Effect(eff)) => {
                    match &mut program.functions[function].requirements[index] {
                        Requirement::Parent(_, _, out) | Requirement::Performs(_, _, out) => {
                            *out = eff
                        }
                        _ => unreachable!("it has no output effect"),
                    }
                }
                _ => unreachable!("a hole is written with a value of its kind"),
            }
        }
        program
    }

    /// The names of the functions.
    pub fn function_names(&self) -> &'static [&'static str] {
        &["test", "other"][..self.functions.len()]
    }

    fn render_requirement(&self, requirement: Requirement) -> String {
        match requirement {
            Requirement::Parent(index, ty, eff) => {
                let parent = &self.parents[index];
                let mut outputs = Vec::new();
                if parent.output {
                    outputs.push(format!("M = {}", out_ty(ty)));
                }
                if parent.has_effect() {
                    outputs.push(out_eff("", "K", eff));
                }
                outputs.retain(|output| !output.is_empty());
                if outputs.is_empty() {
                    format!("A: P{index}")
                } else {
                    format!("A: P{index}<{}>", outputs.join(", "))
                }
            }
            Requirement::Pick(ty) => format!("A: Pick<Out = {}>", out_ty(ty)),
            Requirement::Source(ty) => format!("A: Src<Out = {}>", out_ty(ty)),
            Requirement::Performs(performer, ground, eff) => {
                let outputs = out_eff("", performer.output(), eff);
                let outputs = if outputs.is_empty() {
                    outputs
                } else {
                    format!("<{outputs}>")
                };
                format!("W<A, {}>: {}{outputs}", ground.name(), performer.name())
            }
        }
    }

    fn render_function(&self, index: usize, order: Order) -> String {
        let function = &self.functions[index];
        let names = self.function_names();
        let group = names.len() > 1;
        let mut generics = String::from("A");
        if function.declares_generic() {
            generics.push_str(", R");
        }
        if function.declares_effect_generic(&self.parents) {
            generics.push_str(", ! G");
        }
        let mut requirements = function
            .requirements
            .iter()
            .map(|requirement| self.render_requirement(*requirement))
            .collect::<Vec<_>>();
        if !requirements.is_empty() {
            let rotation = order.clause_rotation % requirements.len();
            requirements.rotate_left(rotation);
        }
        if function.partial {
            requirements.push("..".into());
        }
        let clause = if requirements.is_empty() {
            String::new()
        } else {
            format!(" where {}", requirements.join(", "))
        };
        let perform = |performer: Performer| match performer {
            Performer::Perf => "perf(W(x, (1: int)))",
            Performer::Pin => "pin(W(x, (1: int)))",
        };
        let body = match function.body {
            Body::One => "1".to_string(),
            Body::Pick => "pick(x)".to_string(),
            Body::Perform(performer) => perform(performer).to_string(),
            Body::ParentThenPick(parent) => format!("let a: int = p{parent}(x); pick(x)"),
            Body::ParentThenPerform(parent, performer) => {
                format!("let a: int = p{parent}(x); {}", perform(performer))
            }
            Body::Uses(uses) => {
                let mut statements = uses
                    .iter()
                    .flatten()
                    .map(|use_| match *use_ {
                        Use::Asks(performer, pure) => format!(
                            "{}_{}(W(x, (1: int)))",
                            if pure { "lo" } else { "hi" },
                            performer.name().to_lowercase()
                        ),
                        Use::Perform(performer) => perform(performer).to_string(),
                        Use::Parent(parent) => format!("let a: int = p{parent}(x)"),
                        Use::PerformParent(parent, performer) => {
                            format!("{}(W(x, p{parent}(x)))", performer.name().to_lowercase())
                        }
                    })
                    .collect::<Vec<_>>();
                let rotation = order.clause_rotation % statements.len().max(1);
                statements.rotate_left(rotation);
                statements.push("1".into());
                statements.join("; ")
            }
        };
        let (arguments, body) = if group {
            let other = names[1 - index];
            (
                "x: A, n: int",
                format!("if n == 0 {{ {body} }} else {{ {other}(x, n - 1) }}"),
            )
        } else {
            ("x: A", body)
        };
        format!(
            "fn {}<{generics}>({arguments}) -> {}{clause} {{ {body} }}\n",
            names[index],
            out_ty(function.ret),
        )
    }

    pub fn render(&self, order: Order) -> String {
        let mut source = String::from(
            "struct W<A, F>(A, F)\n\
             trait Perf<Self |-> ! O> { fn perf(x: Self) -> int ! O; }\n\
             trait Pin<Self |-> ! I> { fn pin(x: Self) -> int ! I; }\n\
             trait Src<Self |-> Out> { fn so(x: Self) -> Out; }\n\
             trait Pick<Self |-> Out> { fn pick(x: Self) -> Out; }\n\
             fn lo_perf<T>(x: T) -> int where T: Perf<! O = ()> { 1 }\n\
             fn hi_perf<T>(x: T) -> int where T: Perf<! O = fallible> { 1 }\n\
             fn lo_pin<T>(x: T) -> int where T: Pin<! I = ()> { 1 }\n\
             fn hi_pin<T>(x: T) -> int where T: Pin<! I = fallible> { 1 }\n",
        );
        for (index, parent) in self.parents.iter().enumerate() {
            let own_ty = if parent.output { "M" } else { "int" };
            let outputs = match (parent.output, parent.has_effect()) {
                (true, true) => " |-> M, ! K",
                (true, false) => " |-> M",
                (false, true) => " |-> ! K",
                (false, false) => "",
            };
            let implied = ordered(&parent.implied, order.reversed)
                .into_iter()
                .map(|implied| render_stated(*implied, "Self", own_ty, "K"))
                .collect::<Vec<_>>();
            let clause = if implied.is_empty() {
                String::new()
            } else {
                format!(" where {}", implied.join(", "))
            };
            writeln!(
                source,
                "trait P{index}<Self{outputs}>{clause} {{ fn p{index}(x: Self) -> {own_ty}; }}"
            )
            .unwrap();
        }
        let mut impls = Vec::new();
        if let Some(out) = self.source {
            impls.push(format!(
                "impl<A> Src for <Self = A |-> Out = {}> {{ fn so(x: A) -> {} {{ {} }} }}\n",
                out.name(),
                out.name(),
                out.value()
            ));
        }
        for pick in &self.picks {
            let uses = |own: fn(&Stated) -> bool| pick.prerequisites.iter().any(own);
            let mut generics = String::from("A");
            if uses(|stated| matches!(stated, Stated::Source | Stated::Performs(_, Slot::Own, _))) {
                generics.push_str(", B");
            }
            if uses(Stated::names_own_effect) {
                generics.push_str(", ! E");
            }
            let prerequisites = ordered(&pick.prerequisites, order.reversed)
                .into_iter()
                .map(|prerequisite| render_stated(*prerequisite, "A", "B", "E"))
                .collect::<Vec<_>>();
            let clause = if prerequisites.is_empty() {
                String::new()
            } else {
                format!(" where {}", prerequisites.join(", "))
            };
            impls.push(format!(
                "impl<{generics}> Pick for <Self = A |-> Out = {}>{clause} {{ fn pick(x: A) -> {} {{ {} }} }}\n",
                pick.out.name(),
                pick.out.name(),
                pick.out.value()
            ));
        }
        let functions = (0..self.functions.len())
            .map(|index| self.render_function(index, order))
            .collect::<Vec<_>>();
        let (first, second) = if order.impls_last {
            (functions, impls)
        } else {
            (impls, functions)
        };
        for items in [first, second] {
            for item in ordered(&items, order.reversed) {
                source.push_str(item);
            }
        }
        source.push_str("0\n");
        source
    }
}

/// What the compiler answers for a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// It is rejected; carries the error's variant name and its rendering.
    Rejected { category: String, message: String },
    /// It compiles; carries the signature that each function publishes, see [`canonical`], and
    /// whether one of them has a generic that the source does not declare.
    Compiled {
        signatures: Vec<String>,
        generalized: bool,
    },
}

/// The errors that ask to write more, whatever can be inferred once more is written.
const ASKS_TO_WRITE_MORE: [&str; 3] = [
    "ApplyingImplUnknown",
    "OutputEffectNotChosen",
    "UndeclaredRequirement",
];

/// The generics that a function of a program can declare.
const DECLARED: [&str; 3] = ["A", "R", "G"];

/// `text` with each name that `rename` knows replaced by what it gives.
fn renamed(text: &str, mut rename: impl FnMut(&str) -> Option<String>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut name = String::new();
    for c in text.chars().chain([' ']) {
        if c.is_alphanumeric() || c == '_' {
            name.push(c);
            continue;
        }
        match rename(&name) {
            Some(other) => out.push_str(&other),
            None => out.push_str(&name),
        }
        name.clear();
        out.push(c);
    }
    out.pop();
    out
}

/// A published signature in a form that does not depend on what the order of the source
/// decides without changing its meaning: the names of the generics that inference adds, and the
/// order of the requirements, which are sorted. Of the numberings of the added generics, the
/// one that gives the least text is kept, so two requirements that differ only by those names
/// do not number them by their order. Tells whether inference added a generic.
fn canonical(signature: &str) -> (String, bool) {
    let list_start = signature.find('<').map_or(0, |index| index + 1);
    let list_end = signature.find(">(").unwrap_or(list_start);
    let inferred = signature[list_start..list_end]
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|name| !name.is_empty() && !DECLARED.contains(name))
        .collect::<Vec<_>>();
    // Without its generics, which the numbering tells.
    let name = &signature[..list_start.saturating_sub(1)];
    let rest = signature[list_end..].trim_start_matches('>');
    let (head, clause) = rest.split_once(" where ").unwrap_or((rest, ""));
    // The requirements, split at the commas that are in no bracket.
    let mut requirements = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for (index, c) in clause.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' if !clause[..index].ends_with('-') => depth -= 1,
            ',' if depth == 0 => {
                requirements.push(clause[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    requirements.push(clause[start..].trim());
    let with_numbers = |numbers: &[usize]| {
        let rename = |text: &str| {
            renamed(text, |name| {
                let index = inferred.iter().position(|other| *other == name)?;
                Some(format!("?{}", numbers[index]))
            })
        };
        let mut renamed_requirements = requirements.iter().map(|r| rename(r)).collect::<Vec<_>>();
        renamed_requirements.sort();
        format!(
            "{name}{} where {}",
            rename(head),
            renamed_requirements.join(", ")
        )
    };
    // Every numbering of a few generics, else the order in which they come.
    let mut numbers = (0..inferred.len()).collect::<Vec<_>>();
    let mut least = with_numbers(&numbers);
    if inferred.len() <= 7 {
        while next_permutation(&mut numbers) {
            least = least.min(with_numbers(&numbers));
        }
    }
    (least, !inferred.is_empty())
}

/// Turn `numbers` into the next of its permutations in lexicographic order, if there is one.
fn next_permutation(numbers: &mut [usize]) -> bool {
    let Some(pivot) = (1..numbers.len())
        .rev()
        .find(|i| numbers[i - 1] < numbers[*i])
    else {
        return false;
    };
    let successor = (pivot..numbers.len())
        .rev()
        .find(|i| numbers[*i] > numbers[pivot - 1])
        .expect("the pivot has a greater element after it");
    numbers.swap(pivot - 1, successor);
    numbers[pivot..].reverse();
    true
}

/// Compiles `source` and reads the signatures that `functions` publish.
pub fn answer(source: &str, functions: &[&str]) -> Answer {
    let mut session = CompilerSession::new();
    let output = match session.compile(source, "program.fer", Path::single_str("program")) {
        Ok(output) => output,
        Err(error) => {
            let message = format!("{:?}", error.into_inner());
            let category = message
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .next()
                .unwrap_or_default()
                .to_string();
            assert!(
                category != "Internal",
                "internal compiler error ({message}) on:\n{source}"
            );
            return Answer::Rejected { category, message };
        }
    };
    let module = session.expect_fresh_module(output.module_id);
    let rendered = module.format_with(&session.modules()).to_string();
    let mut generalized = false;
    let signatures = functions
        .iter()
        .map(|name| {
            let with_generics = format!("fn {name}<");
            let line = rendered
                .lines()
                .map(str::trim)
                .find(|line| line.starts_with(&with_generics))
                .unwrap_or_else(|| panic!("no function {name} in module:\n{rendered}"));
            let line = match line.rfind(" (#") {
                Some(index) => line[..index].trim_end(),
                None => line,
            };
            let (signature, adds_generic) = canonical(line);
            generalized |= adds_generic;
            signature
        })
        .collect();
    Answer::Compiled {
        signatures,
        generalized,
    }
}

/// What checking one program found, when it found nothing wrong.
#[derive(Debug)]
pub enum FormsReport {
    Rejected {
        category: String,
        message: String,
    },
    /// It compiles; carries how many holes were written, or `None` if it publishes a generic
    /// that it does not declare.
    Compiled {
        written: Option<usize>,
    },
}

/// Checks that no two holes of `program`, which is rejected with `message`, are each inferred
/// when the other is written: that writing one or the other compiles to what writing both
/// gives. Panics on a finding.
fn check_holes_inferred_from_each_other(
    program: &ContractProgram,
    base_source: &str,
    message: &str,
) {
    let names = program.function_names();
    let holes = program.holes();
    if holes.len() < 2 {
        return;
    }
    // Each way of writing one hole that compiles, with what it gives.
    let mut singles = Vec::new();
    for hole in holes {
        for value in program.candidates(hole) {
            let source = program.filled(&[(hole, value)]).render(ORDERS[0]);
            let alone = answer(&source, names);
            if matches!(alone, Answer::Compiled { .. }) {
                singles.push((hole, value, alone));
            }
        }
    }
    for (index, (first, first_value, first_alone)) in singles.iter().enumerate() {
        for (second, second_value, second_alone) in &singles[index + 1..] {
            if first == second || first_alone != second_alone {
                continue;
            }
            let written = [(*first, *first_value), (*second, *second_value)];
            let source = program.filled(&written).render(ORDERS[0]);
            assert!(
                answer(&source, names) != *first_alone,
                "each of {first:?} and {second:?} is inferred when the other is written, but \
                 the program is rejected when neither is ({message}):\n{base_source}\nwith both \
                 written, {first_alone:?}:\n{source}"
            );
        }
    }
}

/// Checks that `program` gets the same answer in every order, with what was inferred written,
/// and with what can be inferred left out; panics on a finding.
pub fn check_contract_forms(program: &ContractProgram) -> FormsReport {
    let names = program.function_names();
    let base_source = program.render(ORDERS[0]);
    let base = answer(&base_source, names);
    for order in &ORDERS[1..] {
        let source = program.render(*order);
        let other = answer(&source, names);
        let same = match (&base, &other) {
            (Answer::Rejected { .. }, Answer::Rejected { .. }) => true,
            (base, other) => base == other,
        };
        assert!(
            same,
            "the order of the declarations changed the answer ({base:?} versus {other:?}):\n\
             {base_source}\n{order:?}:\n{source}"
        );
    }
    match &base {
        Answer::Rejected { category, message } => {
            if !ASKS_TO_WRITE_MORE.contains(&category.as_str()) {
                check_holes_inferred_from_each_other(program, &base_source, message);
            }
            return FormsReport::Rejected {
                category: category.clone(),
                message: message.clone(),
            };
        }
        Answer::Compiled { generalized, .. } => {
            if *generalized {
                return FormsReport::Compiled { written: None };
            }
        }
    }
    let mut written = Vec::new();
    for hole in program.holes() {
        let mut tried = String::new();
        let found = program.candidates(hole).into_iter().find(|value| {
            let source = program.filled(&[(hole, *value)]).render(ORDERS[0]);
            let other = answer(&source, names);
            write!(tried, "\n{value:?}: {other:?}\n{source}").unwrap();
            other == base
        });
        let Some(value) = found else {
            panic!(
                "writing what was inferred for {hole:?} changed the answer from {base:?}:\n\
                 {base_source}\nEach value gives:{tried}"
            );
        };
        written.push((hole, value));
    }
    if written.len() > 1 {
        let source = program.filled(&written).render(ORDERS[0]);
        let other = answer(&source, names);
        assert!(
            other == base,
            "writing everything that was inferred changed the answer ({base:?} versus \
             {other:?}):\n{base_source}\nwritten:\n{source}"
        );
    }
    FormsReport::Compiled {
        written: Some(written.len()),
    }
}
