// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Generator of programs that pass places and values to functions and subscripts.
//!
//! The arguments are places that are stored, indexed, returned by a member or yielded by one,
//! accesses through subscripts, calls, and blocks that write what other arguments read. What is
//! called is used by name, held in a local, held in a mutable local, or received as a parameter:
//! its modes are then known at once, late, or from a type. All that are accepted must behave alike on
//! every backend, and all but the last, whose type says less than a body, be accepted alike.
//!
//! Mixed subscript values can select an element or yield a local. A later argument replaces
//! either the selected array or a different array. Match cases read a payload after
//! replacing the matched value. The original payload is known independently of the compiler.
//!
//! Two shapes are left out, as they are open bugs: a subscript that takes its receiver as `&mut`
//! after another member in a chain, and an argument that leaves the function.

use crate::effect_oracle::{Outcome, Report, check_source};
use arbitrary::{Result, Unstructured};
use std::{collections::BTreeSet, fmt::Write};

const PRELUDE: &str = r#"struct P { a: int, b: int }
struct O { p: P, c: int }
subscript P.item(self) -> int { ref { self.a } mut { self.b } }
subscript P.slow(self) -> int { ref { let n = self.a; yield n } mut { let mut n = self.b; yield n; self.b = n } }
subscript O.part(self) -> P { ref { self.p } mut { self.p } }
subscript val1(v: &mut int, n: int) -> int { ref { let r = v * 10 + n; yield r } mut { v = v * 10 + n; v } }
subscript mut1(v: &mut int, c: &mut int) -> int { ref { c += 1; v } mut { c += 2; v } }
subscript val2(v: &mut int, m: int, n: int) -> int { ref { let r = v * 100 + m * 10 + n; yield r } mut { v = v * 100 + m * 10 + n; v } }
subscript mix2(v: &mut int, m: int, c: &mut int) -> int { ref { c += 1; let r = v * 10 + m; yield r } mut { c += 2; v = v * 10 + m; v } }
subscript rdv(v: int, c: &mut int) -> int { ref { c += 1; let n = v; yield n } mut { c += 2; let mut n = v; yield n } }
subscript rdv1(v: int, n: int) -> int { ref { let r = v * 10 + n; yield r } mut { let mut r = v * 10 + n; yield r } }
subscript cell(v: &mut int) -> int { ref { v } mut { v } }
subscript late(v: &mut int) -> int { ref { let n = v; yield n } mut { let mut n = v; yield n; v = n + 10 } }
fn rd(x: int) -> int { x }
fn wr(x: &mut int) -> int { x += 1; x }
fn pair(a: int, b: int) -> int { a * 10 + b }
fn both(a: int, b: &mut int) -> int { b += 5; a }
fn htob(a: &mut int, b: int) -> int { a += 5; b }
fn two(a: &mut int, b: &mut int) -> int { a += 1; b += 2; a + b }
fn mix(h: int, n: int) -> int { mod(h * 31 + n, 1000003) }
"#;

const ARRAY_MEMBERS: &str = r#"subscript at(v: &mut [int], i: int) -> int { ref mut { v[i] } }
subscript local(v: &mut [int], i: int) -> int {
    ref { let n = v[i]; yield n }
    mut { let mut n = v[i]; yield n }
}
"#;

/// How a parameter is passed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Passing {
    Value,
    Mutable,
}

use Passing::{Mutable, Value};

/// The subscripts of the prelude, with their receiver first.
const SUBSCRIPTS: [(&str, &[Passing]); 8] = [
    ("val1", &[Mutable, Value]),
    ("mut1", &[Mutable, Mutable]),
    ("val2", &[Mutable, Value, Value]),
    ("mix2", &[Mutable, Value, Mutable]),
    ("rdv", &[Value, Mutable]),
    ("rdv1", &[Value, Value]),
    ("cell", &[Mutable]),
    ("late", &[Mutable]),
];

const FUNCTIONS: [(&str, &[Passing]); 6] = [
    ("rd", &[Value]),
    ("wr", &[Mutable]),
    ("pair", &[Value, Value]),
    ("both", &[Value, Mutable]),
    ("htob", &[Mutable, Value]),
    ("two", &[Mutable, Mutable]),
];

/// Places that go through no member of a type.
const STORED: [&str; 10] = [
    "a",
    "b",
    "o.c",
    "q.a",
    "ps[1].b",
    "xs[0]",
    "xs[i]",
    "xs[{ i = 1; 0 }]",
    "xs[{ q.a = 4; 0 }]",
    "ps[{ a = 5; 0 }].a",
];

/// Places that go through members of a type.
const MEMBERS: [&str; 5] = ["q.item", "q.slow", "o.part.item", "o.part.b", "ps[i].slow"];

const VALUES: [&str; 6] = [
    "2",
    "i",
    "({ i = 1; 2 })",
    "({ a = 7; 4 })",
    "({ q.b = 9; a })",
    "({ xs[0] = 9; b })",
];

/// How a program holds the functions and subscripts that it uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holding {
    Name,
    Let,
    LetMut,
    Parameter,
}

pub const HOLDINGS: [Holding; 4] = [
    Holding::Name,
    Holding::Let,
    Holding::LetMut,
    Holding::Parameter,
];

/// Statements, in which `@name` stands for a function or subscript of the prelude.
#[derive(Clone, Debug)]
pub struct ArgumentModesProgram {
    statements: Vec<String>,
    used: BTreeSet<&'static str>,
    expected: Expected,
}

/// Some inputs have a known answer even if all four holdings agree on a mistake.
#[derive(Clone, Copy, Debug)]
enum Expected {
    Agreement,
    Overlap(bool),
    Payload(isize),
}

struct Generator<'a, 'b> {
    u: &'a mut Unstructured<'b>,
    used: BTreeSet<&'static str>,
}

impl Generator<'_, '_> {
    fn stored(&mut self) -> Result<String> {
        Ok(self.u.choose(&STORED)?.to_string())
    }

    fn place(&mut self, depth: u8) -> Result<String> {
        Ok(
            match self.u.int_in_range(0..=if depth == 0 { 4 } else { 7 })? {
                0..=2 => self.stored()?,
                3..=4 => self.u.choose(&MEMBERS)?.to_string(),
                _ => self.access(depth - 1)?,
            },
        )
    }

    fn value(&mut self, depth: u8) -> Result<String> {
        Ok(
            match self.u.int_in_range(0..=if depth == 0 { 4 } else { 7 })? {
                0..=1 => self.place(depth)?,
                2..=4 => self.u.choose(&VALUES)?.to_string(),
                5..=6 => self.access(depth - 1)?,
                _ => self.call(depth - 1)?,
            },
        )
    }

    fn argument(&mut self, passing: Passing, depth: u8) -> Result<String> {
        match passing {
            Value => self.value(depth),
            Mutable => self.place(depth),
        }
    }

    fn access(&mut self, depth: u8) -> Result<String> {
        let &(name, params) = self.u.choose(&SUBSCRIPTS)?;
        self.used.insert(name);
        let receiver = match params[0] {
            Value => format!("({})", self.value(depth)?),
            Mutable => self.stored()?,
        };
        let mut arguments = Vec::new();
        for &passing in &params[1..] {
            arguments.push(self.argument(passing, depth)?);
        }
        Ok(if arguments.is_empty() {
            format!("{receiver}->[@{name}]")
        } else {
            format!("{receiver}->[@{name}]({})", arguments.join(", "))
        })
    }

    fn call(&mut self, depth: u8) -> Result<String> {
        let &(name, params) = self.u.choose(&FUNCTIONS)?;
        self.used.insert(name);
        let mut arguments = Vec::new();
        for &passing in params {
            arguments.push(self.argument(passing, depth)?);
        }
        Ok(format!("@{name}({})", arguments.join(", ")))
    }

    fn statement(&mut self) -> Result<String> {
        Ok(match self.u.int_in_range(0..=5)? {
            0 => format!("h = mix(h, {});", self.access(2)?),
            1 => format!("h = mix(h, {});", self.call(2)?),
            2 => format!("let e = {}; h = mix(h, e);", self.value(2)?),
            3 => format!("{} = {};", self.access(1)?, self.value(1)?),
            4 => format!("{} += {};", self.access(1)?, self.value(1)?),
            _ => format!("{} += {};", self.place(2)?, self.value(1)?),
        })
    }
}

impl ArgumentModesProgram {
    pub fn generate(u: &mut Unstructured) -> Result<Self> {
        if u.ratio(1, 8)? {
            Self::generate_mixed(u)
        } else if u.ratio(1, 7)? {
            Self::generate_match(u)
        } else {
            Self::generate_original(u)
        }
    }

    /// Keep the original census stream reproducible for comparisons across revisions.
    pub fn generate_original(u: &mut Unstructured) -> Result<Self> {
        let count = u.int_in_range(1..=3)?;
        let mut generator = Generator {
            u,
            used: BTreeSet::new(),
        };
        let mut statements = Vec::with_capacity(count);
        for _ in 0..count {
            statements.push(generator.statement()?);
        }
        Ok(Self {
            statements,
            used: generator.used,
            expected: Expected::Agreement,
        })
    }

    pub fn generate_mixed(u: &mut Unstructured) -> Result<Self> {
        let (first, second) = *u.choose(&[("at", "local"), ("local", "at")])?;
        let switch = u.arbitrary::<bool>()?;
        let receiver = *u.choose(&["values", "xs"])?;
        let index = *u.choose(&["0", "1", "i"])?;
        let replacement = *u.choose(&["[]", "[9]", "[9, 8]"])?;
        let consumer = *u.choose(&["pair", "htob"])?;
        // The binding must support both members, even if the assignment never runs.
        // The addressor can still select an element through the yielded interface.
        Ok(Self {
            used: BTreeSet::from([first, second, consumer]),
            statements: vec![
                "let mut values = [3, 6];".into(),
                format!("let mut member = @{first}; if {switch} {{ member = @{second} }};"),
                format!(
                    "h = @{consumer}({receiver}->[member]({index}), {{ values = {replacement}; 2 }});"
                ),
                "h = mix(h, len(values));".into(),
            ],
            expected: Expected::Overlap(receiver == "values" && consumer == "htob"),
        })
    }

    pub fn generate_match(u: &mut Unstructured) -> Result<Self> {
        let n = u.int_in_range(1..=100)?;
        let (ty, initial, replacement, index) = *u.choose(&[
            ("int", "n", "Some(0)", ""),
            ("[int]", "[n]", "Some([0])", "[0]"),
            ("[int]", "[n]", "None", "[0]"),
        ])?;
        let (setup, source) = *u.choose(&[
            ("", "v"),
            ("let mut vs = [v];", "vs[0]"),
            ("let mut vs = [v, v];", "vs[i]"),
        ])?;
        let alias = u.arbitrary::<bool>()?;
        let bind = if alias {
            format!("let w = {source};")
        } else {
            String::new()
        };
        let scrutinee = if alias { "w" } else { source };
        let (bind_payload, read) = *u.choose(&[("", "x"), ("let y = x;", "y")])?;
        // Do not read the scrutinee again. Such a read can force a snapshot
        // and hide a missing dependency from the payload to its source.
        Ok(Self {
            used: BTreeSet::from(["rd"]),
            statements: vec![
                format!("let n = {n}; let mut v: Option<{ty}> = Some({initial});"),
                format!("{setup} {bind}"),
                format!(
                    "h = match {scrutinee} {{ Some(x) => {{ {bind_payload} {source} = {replacement}; \
                     @rd({read}{index}) }}, None => 0 }};"
                ),
            ],
            expected: Expected::Payload(n),
        })
    }

    pub fn render(&self, holding: Holding) -> String {
        let prefix = match holding {
            Holding::Name => "",
            Holding::Let | Holding::LetMut | Holding::Parameter => "held_",
        };
        let keyword = match holding {
            Holding::Let => Some("let"),
            Holding::LetMut => Some("let mut"),
            Holding::Name | Holding::Parameter => None,
        };
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        let mut body = String::new();
        for &name in &self.used {
            if let Some(keyword) = keyword {
                writeln!(body, "\t{keyword} {prefix}{name} = {name};").unwrap();
            }
            if holding == Holding::Parameter {
                parameters.push(format!("{prefix}{name}: {}", callable_type(name)));
                arguments.push(name);
            }
        }
        body.push_str(
            "\tlet mut h = 7;\n\tlet mut xs = [4, 7];\n\tlet mut a = 3;\n\tlet mut b = 8;\n\tlet mut i = 0;\n\
             \tlet mut q = P { a: 2, b: 6 };\n\tlet mut o = O { p: P { a: 1, b: 8 }, c: 5 };\n\
             \tlet mut ps = [P { a: 3, b: 5 }, P { a: 9, b: 2 }];\n",
        );
        for statement in &self.statements {
            writeln!(body, "\t{}", statement.replace('@', prefix)).unwrap();
        }
        // Match cases return only the observed payload. For other programs
        // the result depends on all the state.
        if !matches!(self.expected, Expected::Payload(_)) {
            for state in [
                "xs[0]", "xs[1]", "a", "b", "i", "q.a", "q.b", "o.p.a", "o.p.b", "o.c", "ps[0].a",
                "ps[0].b", "ps[1].a", "ps[1].b",
            ] {
                writeln!(body, "\th = mix(h, {state});").unwrap();
            }
        }
        let members = if matches!(self.expected, Expected::Overlap(_)) {
            ARRAY_MEMBERS
        } else {
            ""
        };
        format!(
            "{PRELUDE}{members}fn run({}) -> int {{\n{body}\th\n}}\nrun({})\n",
            parameters.join(", "),
            arguments.join(", ")
        )
    }
}

/// The type of a function or subscript of the prelude.
fn callable_type(name: &str) -> String {
    if matches!(name, "at" | "local") {
        return "subscript(&mut [int], int) -> int ref ! fallible mut ! fallible".into();
    }
    let render = |params: &[Passing]| {
        let params: Vec<_> = params
            .iter()
            .map(|passing| match passing {
                Value => "int",
                Mutable => "&mut int",
            })
            .collect();
        params.join(", ")
    };
    let find = |table: &[(&str, &'static [Passing])]| {
        table
            .iter()
            .find(|(candidate, _)| *candidate == name)
            .map(|(_, params)| render(params))
    };
    if let Some(params) = find(&SUBSCRIPTS) {
        format!("subscript({params}) -> int ref mut")
    } else {
        let params = find(&FUNCTIONS).expect("a function or a subscript of the prelude");
        format!("({params}) -> int")
    }
}

/// Compiles and runs `program` with each holding; panics on a finding. Gives the report of the
/// program that uses names.
pub fn check_argument_modes(program: &ArgumentModesProgram) -> Report {
    let check = |source: &str| {
        let report = check_source(source);
        let expected = match (program.expected, &report) {
            (Expected::Agreement, _) => true,
            (Expected::Overlap(true), Report::Rejected { category, .. }) => {
                category == "ExclusiveAccessOverlap"
            }
            (
                expectation,
                Report::Ran {
                    outcome: Outcome::Value { value, .. },
                    ..
                },
            ) => match expectation {
                Expected::Overlap(false) => true,
                Expected::Payload(n) => *value == n,
                _ => false,
            },
            _ => false,
        };
        assert!(
            expected,
            "expected {:?}, got {report:?}:\n{source}",
            program.expected
        );
        report
    };
    let base_source = program.render(Holding::Name);
    let base = check(&base_source);
    for holding in &HOLDINGS[1..] {
        let source = program.render(*holding);
        match (&base, &check(&source)) {
            (
                Report::Ran {
                    outcome: expected, ..
                },
                Report::Ran { outcome, .. },
            ) => assert_eq!(
                outcome, expected,
                "{holding:?} changes the outcome of:\n{base_source}\ninto that of:\n{source}"
            ),
            (Report::Rejected { .. }, Report::Rejected { .. }) => {}
            // The type of a parameter says less than the body of what is named.
            _ if *holding == Holding::Parameter => {}
            (expected, found) => panic!(
                "{holding:?} changes whether the program is accepted, {expected:?} into \
                 {found:?}:\n{base_source}\n{source}"
            ),
        }
    }
    base
}
