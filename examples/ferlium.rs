// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use ferlium::repl;
use ferlium::{FxHashMap, FxHashSet};
use std::io::{self, IsTerminal, Read};
use std::ops::Deref;
use std::{env, fs};

use ariadne::{Label, Source};
use ferlium::compiler::error::{
    CALLABLE_ARGUMENT_HINT, CompilationError, CompilationErrorImpl, LocatedError,
    MUTABILITY_BY_DEFAULT_HINT, MutabilityMustBeWhat, UNBOUND_INDEX_ELEMENT, invalid_index_message,
    undeclared_assignment_message,
};
use ferlium::format::FormatWith;
use ferlium::ide::{AnnotationData, Compiler as IdeCompiler};
use ferlium::module::id::Id;
use ferlium::module::{LocalFunctionId, ModuleId, Path, ShowModuleWithOptions, UseData, Uses};
use ferlium::std::string::String as FerliumString;
use ferlium::{
    CompilationOutput, CompilerSession, DiagnosticSeverity, ExecutionTarget, Location,
    MirOptimization, SourceId, SourceTable, SubOrSameType, parse_module_and_expr,
};
use rustyline::DefaultEditor;
use rustyline::{config::Configurer, error::ReadlineError};

use ferlium::execution::{DEFAULT_INTERACTIVE_FUEL_LIMIT, ReferenceInterpreterLimits};

/// A wrapper around location to implement ariadne::Span
#[derive(Debug, Clone, Copy)]
struct Span(Location);
impl ariadne::Span for Span {
    type SourceId = SourceId;

    fn source(&self) -> &Self::SourceId {
        self.0.source_id_ref()
    }

    fn start(&self) -> usize {
        self.0.start_usize()
    }

    fn end(&self) -> usize {
        self.0.end_usize()
    }
}

/// A wrapper around SourceTable to implement ariadne::Cache
struct Cache<'src> {
    cache: FxHashMap<SourceId, Source<&'src String>>,
    source_table: &'src SourceTable,
}
impl Cache<'_> {
    pub fn new(source_table: &SourceTable) -> Cache<'_> {
        Cache {
            cache: FxHashMap::default(),
            source_table,
        }
    }
}
impl<'src> ariadne::Cache<SourceId> for Cache<'src> {
    type Storage = &'src String;

    fn fetch(&mut self, id: &SourceId) -> Result<&Source<Self::Storage>, impl std::fmt::Debug> {
        let entry = self.cache.entry(*id).or_insert_with(|| {
            let source = self
                .source_table
                .get_source_text(*id)
                .expect("Source not found in source table for ariadne cache");
            Source::from(source)
        });
        Ok::<&Source<Self::Storage>, std::convert::Infallible>(entry)
    }

    fn display<'id>(&self, id: &'id SourceId) -> Option<impl std::fmt::Display + 'id> {
        self.source_table.get_source_name(*id).cloned()
    }
}

fn span_union_range(span1: Location, span2: Location) -> Span {
    assert_eq!(span1.source_id(), span2.source_id());
    Span(Location::new(
        span1.start().min(span2.start()),
        span1.end().max(span2.end()),
        span1.source_id(),
    ))
}

fn pretty_print_parse_errors(errors: &[LocatedError], source_table: &SourceTable) {
    use ariadne::{Color, Report, ReportKind};
    let mut cache = Cache::new(source_table);
    for (text, span) in errors {
        let span = Span(*span);
        Report::build(ReportKind::Error, span)
            .with_config(ariadne::Config::default().with_index_type(ariadne::IndexType::Byte))
            .with_message(format!("Parse error: {text}.",))
            .with_label(Label::new(span).with_color(Color::Blue))
            .finish()
            .eprint(&mut cache)
            .unwrap();
    }
}

fn pretty_print_checking_error(error: &CompilationError, src: &str, source_table: &SourceTable) {
    use CompilationErrorImpl::*;
    use ariadne::{Color, Fmt, Report, ReportKind};
    let mut cache = Cache::new(source_table);
    let mut report_at = |location: Location, message: String| {
        let span = Span(location);
        Report::build(ReportKind::Error, span)
            .with_config(ariadne::Config::default().with_index_type(ariadne::IndexType::Byte))
            .with_message(message)
            .with_label(Label::new(span).with_color(Color::Blue))
            .finish()
            .eprint(&mut cache)
            .unwrap();
    };
    match error.deref() {
        ParsingFailed(errors) => {
            pretty_print_parse_errors(errors, source_table);
        }
        TypeNotFound(span) => {
            let name = &src[span.as_range()];
            let span = Span(*span);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Cannot find type `{}` in this scope.",
                    name.fg(Color::Blue)
                ))
                .with_label(Label::new(span).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        WrongNumberOfArguments {
            expected,
            expected_span,
            got,
            got_span,
        } => {
            let expected_span = Span(*expected_span);
            let got_span = Span(*got_span);
            Report::build(ReportKind::Error, expected_span)
                .with_message(format!(
                    "Wrong number of arguments: expected {} but found {}.",
                    expected.fg(Color::Blue),
                    got.fg(Color::Magenta)
                ))
                .with_label(Label::new(expected_span).with_color(Color::Blue))
                .with_label(Label::new(got_span).with_color(Color::Magenta))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        UnboundIndexElement { span } => report_at(*span, UNBOUND_INDEX_ELEMENT.to_owned()),
        InvalidIndexReceiver { ty, span } => report_at(*span, invalid_index_message(ty)),
        InvalidFieldCall { field, span, kind } => report_at(*span, kind.message(*field)),
        UndeclaredAssignment {
            name,
            span,
            needs_mut,
        } => report_at(*span, undeclared_assignment_message(*name, *needs_mut)),
        MutabilityMustBe {
            source_span,
            reason_span,
            what,
            ctx,
            by_default,
        } => {
            let source = &src[source_span.as_range()];
            let reason = &src[reason_span.as_range()];
            let subject = ctx.subject(&source.fg(Color::Blue).to_string());
            let span = span_union_range(*source_span, *reason_span);
            let source_span = Span(*source_span);
            let reason_span = Span(*reason_span);
            use MutabilityMustBeWhat::*;
            let callable_mismatch = ctx.callable_mismatch(
                &source.fg(Color::Blue).to_string(),
                &reason.fg(Color::Green).to_string(),
                *by_default,
            );
            match what {
                Mutable if callable_mismatch.is_some() => Report::build(ReportKind::Error, span)
                    .with_message(format!("{}.", callable_mismatch.unwrap()))
                    .with_label(
                        Label::new(source_span)
                            .with_message(
                                "A callable that takes this argument by value is expected here.",
                            )
                            .with_color(Color::Blue),
                    )
                    .with_label(
                        Label::new(reason_span)
                            .with_message("This one takes it as mutable.")
                            .with_color(Color::Green)
                            .with_order(1),
                    )
                    .with_help(if *by_default {
                        MUTABILITY_BY_DEFAULT_HINT
                    } else {
                        CALLABLE_ARGUMENT_HINT
                    })
                    .finish()
                    .eprint(&mut cache)
                    .unwrap(),
                Mutable => {
                    let mut report = Report::build(ReportKind::Error, span)
                        .with_message(format!("{subject} must be mutable."))
                        .with_label(
                            Label::new(source_span)
                                .with_message("This expression is just a value.")
                                .with_color(Color::Blue),
                        )
                        .with_label(
                            Label::new(reason_span)
                                .with_message("But it must be mutable due to this.")
                                .with_color(Color::Green)
                                .with_order(1),
                        );
                    if *by_default {
                        report = report.with_help(MUTABILITY_BY_DEFAULT_HINT);
                    }
                    report.finish().eprint(&mut cache).unwrap()
                }
                Constant => Report::build(ReportKind::Error, span)
                    .with_message(format!("{subject} must be constant."))
                    .with_label(
                        Label::new(source_span)
                            .with_message("This expression is mutable.")
                            .with_color(Color::Blue),
                    )
                    .with_label(
                        Label::new(reason_span)
                            .with_message("But it must be constant due to this.")
                            .with_color(Color::Green)
                            .with_order(1),
                    )
                    .finish()
                    .eprint(&mut cache)
                    .unwrap(),
                Equal => Report::build(ReportKind::Error, span)
                    .with_message(format!(
                        "{subject} must have the same mutability as {}.",
                        reason.fg(Color::Green),
                    ))
                    .with_label(
                        Label::new(source_span)
                            .with_message("There.")
                            .with_color(Color::Blue),
                    )
                    .with_label(
                        Label::new(reason_span)
                            .with_message("And here.")
                            .with_color(Color::Green)
                            .with_order(1),
                    )
                    .finish()
                    .eprint(&mut cache)
                    .unwrap(),
            }
        }
        TypeMismatch {
            current_ty,
            current_span,
            expected_ty,
            expected_span,
            sub_or_same,
        } => {
            let span = span_union_range(*current_span, *expected_span);
            let current_span = Span(*current_span);
            let expected_span = Span(*expected_span);
            use SubOrSameType::*;
            let extra_reason = match sub_or_same {
                SubType => "not a subtype",
                SameTypeWithSubEffects | SameShape | SameType => "not the same type",
            };
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Type {} is incompatible with type {} (i.e. {}).",
                    current_ty.fg(Color::Magenta),
                    expected_ty.fg(Color::Blue),
                    extra_reason
                ))
                .with_label(Label::new(current_span).with_color(Color::Magenta))
                .with_label(Label::new(expected_span).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        UnboundTypeVar { ty_var, ty, span } => {
            let span = Span(*span);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Unbound type variable {} in type {}.",
                    ty_var.fg(Color::Blue),
                    ty.fg(Color::Blue)
                ))
                .with_label(Label::new(span).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        InvalidTupleIndex {
            index,
            index_span,
            tuple_length,
            tuple_span,
        } => {
            let span = span_union_range(*index_span, *tuple_span);
            let index_span = Span(*index_span);
            let tuple_span = Span(*tuple_span);
            let colored_index = (*index).fg(Color::Blue);
            Report::build(ReportKind::Error, span)
                .with_message(format!("Tuple index {colored_index} is out of bounds."))
                .with_label(
                    Label::new(index_span)
                        .with_message(format!("Index is {colored_index}."))
                        .with_color(Color::Blue),
                )
                .with_label(
                    Label::new(tuple_span)
                        .with_message(format!(
                            "But tuple has only {} elements.",
                            (*tuple_length).fg(Color::Blue)
                        ))
                        .with_color(Color::Green)
                        .with_order(1),
                )
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        InvalidTupleProjection {
            expr_ty,
            expr_span,
            index_span,
        } => {
            let span = span_union_range(*expr_span, *index_span);
            let expr_span = Span(*expr_span);
            let index_span = Span(*index_span);
            let colored_ty = expr_ty.fg(Color::Blue);
            Report::build(ReportKind::Error, span)
                .with_message(format!("Type {colored_ty} cannot be projected as a tuple."))
                .with_label(
                    Label::new(expr_span)
                        .with_message(format!("This expression has type {colored_ty}."))
                        .with_color(Color::Blue),
                )
                .with_label(
                    Label::new(index_span)
                        .with_message(format!(
                            "But a tuple is needed due to projection {}.",
                            "here".fg(Color::Green)
                        ))
                        .with_color(Color::Green)
                        .with_order(1),
                )
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        DuplicatedField {
            first_occurrence,
            second_occurrence,
            ctx,
            ..
        } => {
            let name = &src[first_occurrence.as_range()];
            let span = span_union_range(*first_occurrence, *second_occurrence);
            let first_occurrence = Span(*first_occurrence);
            let second_occurrence = Span(*second_occurrence);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Duplicated field \"{}\" in {}.",
                    name.fg(Color::Blue),
                    ctx.as_str(),
                ))
                .with_label(Label::new(first_occurrence).with_color(Color::Blue))
                .with_label(Label::new(second_occurrence).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        InvalidVariantConstructor { span } => {
            let name = &src[span.as_range()];
            let span = Span(*span);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Invalid variant constructor path {}.",
                    name.fg(Color::Blue)
                ))
                .with_label(Label::new(span).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        InconsistentADT {
            a_type,
            a_span,
            b_type,
            b_span,
        } => {
            let span = span_union_range(*a_span, *b_span);
            let a_span = Span(*a_span);
            let b_span = Span(*b_span);
            let a_ty = a_type.adt_kind().fg(Color::Blue);
            let b_ty = b_type.adt_kind().fg(Color::Magenta);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Data type {a_ty} is different than data type {b_ty}."
                ))
                .with_label(
                    Label::new(a_span)
                        .with_message(format!("type is {a_ty} here"))
                        .with_color(Color::Blue),
                )
                .with_label(
                    Label::new(b_span)
                        .with_message(format!("but type is {b_ty} here"))
                        .with_color(Color::Magenta),
                )
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        MutablePathsOverlap {
            a_span,
            b_span,
            fn_span,
        } => {
            let a_name = &src[a_span.as_range()];
            let b_name = &src[b_span.as_range()];
            let fn_name = &src[fn_span.as_range()];
            let span = span_union_range(*a_span, *b_span);
            let a_span = Span(*a_span);
            let b_span = Span(*b_span);
            let fn_span = Span(*fn_span);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Mutable paths {} and {} overlap when calling {}.",
                    a_name.fg(Color::Blue),
                    b_name.fg(Color::Blue),
                    fn_name.fg(Color::Green)
                ))
                .with_label(Label::new(a_span).with_color(Color::Blue))
                .with_label(Label::new(b_span).with_color(Color::Blue))
                .with_label(Label::new(fn_span).with_color(Color::Green))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        UndefinedVarInStringFormatting {
            var_span,
            string_span,
        } => {
            let var_name = &src[var_span.as_range()];
            let string = &src[string_span.as_range()];
            let span = span_union_range(*var_span, *string_span);
            let var_span = Span(*var_span);
            let string_span = Span(*string_span);
            Report::build(ReportKind::Error, span)
                .with_message(format!(
                    "Undefined variable {} used in string formatting {}.",
                    var_name.fg(Color::Blue),
                    string.fg(Color::Blue)
                ))
                .with_label(Label::new(var_span).with_color(Color::Blue))
                .with_label(Label::new(string_span))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        Unsupported { span, reason } => {
            let span = Span(*span);
            Report::build(ReportKind::Error, span)
                .with_message(format!("Unsupported feature: {reason}."))
                .with_label(Label::new(span).with_color(Color::Blue))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
        // `process_input` already printed that compilation failed.
        _ => eprintln!("{}", error.format_with(source_table)),
    }
}

fn print_help() {
    println!("Available commands:");
    println!("\\help: Shows this help message.");
    println!(
        "\\fuel N|off: Shows or sets the execution fuel limit (default {DEFAULT_INTERACTIVE_FUEL_LIMIT})."
    );
    println!(
        "\\module MOD_NAME?: Shows a module by name, or the current module if no name is given."
    );
    println!(
        "\\function FN_NAME_OR_INDEX MOD_NAME?: Shows the code of a function given by its name or index, in a given module."
    );
    println!("\\function MOD_NAME::FN_NAME: Shows the code of a function using a qualified name.");
    println!(
        "\\opt on|off: Shows or sets MIR optimization (partial evaluation). With MIR enabled, both the raw and the optimized MIR are shown."
    );
    println!("\\history: Shows the modules in this session's history.");
    println!(
        "\\mir [MODULE] [raw]: Shows semantic MIR using the current optimization setting, or raw MIR."
    );
    println!(
        "\\physical-mir [MODULE] [raw]: Shows physical MIR using the current optimization setting, or raw MIR."
    );
    println!("\\load FILE: Compiles and runs a file as a submission.");
    println!("\\run: Runs the last successfully compiled expression again.");
    println!("\\reset: Clears the session.");
    println!("\\quit or CTRL-D: Exits the REPL.");
    println!("\nNote: expression locals do not persist across REPL inputs.");
}

extern "C" fn console_print(message: &FerliumString) {
    println!("{}", message.as_ref());
}

#[derive(Clone, Copy)]
struct InspectionOptions {
    module: bool,
    mir: bool,
    physical_mir: bool,
    optimization_report: bool,
}

/// Process a single input: parse, compile module, and evaluate expression if present.
/// Returns Ok(module) if successful and Err(exit_code) if there was a failure.
#[allow(clippy::too_many_arguments)]
fn process_input(
    name: &str,
    input: &str,
    fill_use_until: usize,
    session: &mut CompilerSession,
    is_repl: bool,
    target: ExecutionTarget,
    fuel_limit: Option<usize>,
    inspection: InspectionOptions,
) -> Result<CompilationOutput, i32> {
    // Parse the input once to get the list of symbols this module defines.
    let source_id = session.source_table().next_id();
    let parsed = parse_module_and_expr(input, source_id, false);
    let local_symbols = parsed.as_ref().map_or_else(
        |_| FxHashSet::default(),
        |(module, _, _)| module.own_symbols().map(|(sym, _)| sym).collect(),
    );

    let mut uses = Uses::new_with_std();
    if is_repl {
        uses.wildcards.push(UseData::new(
            Path::single_str("console"),
            Location::new_synthesized(),
        ));
    }
    let uses = repl::submission_uses(session, &local_symbols, fill_use_until, uses);

    // Compile the input to a module and an expression (if any)
    let path = Path::single_str(name);
    let result = session.compile_to_for(target, input, name, path.clone(), uses);
    if let Some(id) = session.modules().id_by_path(&path)
        && let Some(info) = session.modules().info(id)
    {
        use ariadne::{Color, Config, IndexType, Report, ReportKind};
        let mut cache = Cache::new(session.source_table());
        for diagnostic in info.diagnostics().iter().filter(|d| d.supplemental) {
            let (kind, color) = match diagnostic.severity {
                DiagnosticSeverity::Warning => (ReportKind::Warning, Color::Yellow),
                DiagnosticSeverity::Error => (ReportKind::Error, Color::Red),
            };
            let span = Span(diagnostic.location);
            Report::build(kind, span)
                .with_config(Config::default().with_index_type(IndexType::Byte))
                .with_message(&diagnostic.message)
                .with_label(Label::new(span).with_color(color))
                .finish()
                .eprint(&mut cache)
                .unwrap();
        }
    }
    let CompilationOutput { module_id, expr } = result.map_err(|e| {
        eprintln!("Compilation error:");
        pretty_print_checking_error(&e, input, session.source_table());
        1
    })?;

    // Inspection remains available after a runtime error, as in the Wasm frontend.
    let execution = if let Some(expr) = expr {
        run_expression(session, module_id, expr, target, fuel_limit)
    } else {
        Ok(())
    };

    if inspection.module {
        match repl::module_text(session, module_id, None) {
            Ok(text) => println!("{text}"),
            Err(error) => {
                eprintln!("Inspection error: {error}");
                if !is_repl {
                    return Err(2);
                }
            }
        }
    }
    if inspection.mir {
        match repl::mir_text(session, module_id) {
            Ok(text) => println!("{text}"),
            Err(error) => {
                eprintln!("Inspection error: {error}");
                if !is_repl {
                    return Err(2);
                }
            }
        }
    }
    if inspection.physical_mir {
        let before = session.physical_mir_optimization();
        session.set_physical_mir_optimization(session.mir_optimization());
        let text = repl::physical_mir_text(session, module_id);
        session.set_physical_mir_optimization(before);
        match text {
            Ok(text) => println!("{text}"),
            Err(error) => {
                eprintln!("Inspection error: {error}");
                if !is_repl {
                    return Err(2);
                }
            }
        }
    }
    if inspection.optimization_report {
        let report = session.optimization_report(module_id);
        let module = session.expect_fresh_module(module_id);
        let module_env = session.modules().env_for(module);
        println!("Optimization report:\n{}", report.format_with(&module_env));
    }

    if !is_repl {
        execution?;
    }
    Ok(CompilationOutput { module_id, expr })
}

fn run_expression(
    session: &mut CompilerSession,
    module_id: ModuleId,
    expr: LocalFunctionId,
    target: ExecutionTarget,
    fuel_limit: Option<usize>,
) -> Result<(), i32> {
    let ty = session
        .expect_fresh_module(module_id)
        .get_function_by_id(expr)
        .unwrap()
        .definition
        .ty_scheme
        .ty
        .ret;
    // Evaluate expression
    let result = {
        let limits = ReferenceInterpreterLimits::default().with_fuel_limit(fuel_limit);
        session.run_entry_with_limits(target, module_id, expr, vec![], limits)
    };
    match result {
        Ok(value) => {
            let rendered =
                match session.value_to_inspect_text_with_fuel(module_id, value, ty, fuel_limit) {
                    Ok(rendered) => rendered,
                    Err(error) => {
                        eprintln!("Formatting error:\n{error}");
                        return Err(2);
                    }
                };
            let module = session.expect_fresh_module(module_id);
            let module_env = session.modules().env_for(module);
            println!("{}: {}", rendered, ty.format_with(&module_env));
        }
        Err(error) => {
            eprintln!(
                "{}",
                error.format_with(&(session.source_table(), session.modules()))
            );
            return Err(2);
        }
    }
    Ok(())
}

fn annotated_source(input: &str, annotations: &[AnnotationData]) -> String {
    let char_to_byte = |char_pos: usize| {
        input
            .char_indices()
            .map(|(index, _)| index)
            .nth(char_pos)
            .unwrap_or(input.len())
    };
    let mut grouped = Vec::<(usize, String)>::new();
    for annotation in annotations {
        if let Some((_, hint)) = grouped.last_mut().filter(|(pos, _)| *pos == annotation.pos) {
            hint.push_str(&annotation.hint);
        } else {
            grouped.push((annotation.pos, annotation.hint.clone()));
        }
    }
    let mut output = input.to_string();
    for (pos, hint) in grouped.into_iter().rev() {
        output.insert_str(char_to_byte(pos), &hint);
    }
    output
}

fn print_pipe_annotations(input: &str, allow_experimental: bool) -> i32 {
    let mut compiler = IdeCompiler::new();
    compiler.set_allow_experimental(allow_experimental);
    if let Some(errors) = compiler.compile(input) {
        for error in errors {
            eprintln!("{error}");
        }
        return 1;
    }
    let annotations = compiler.get_annotations();
    println!("{}", annotated_source(input, &annotations));
    0
}

fn process_pipe_input(
    inspection: InspectionOptions,
    print_annotations: bool,
    allow_experimental: bool,
    target: ExecutionTarget,
    optimization: MirOptimization,
) -> i32 {
    // Read all input from stdin
    let mut input = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut input) {
        eprintln!("Error reading from stdin: {e}");
        return 1;
    }

    if input.trim().is_empty() {
        eprintln!("No input provided");
        return 1;
    }

    if print_annotations {
        return print_pipe_annotations(&input, allow_experimental);
    }

    // Initialize ferlium contexts
    let mut session = CompilerSession::new();
    session.set_allow_experimental(allow_experimental);
    session.set_mir_optimization(optimization);

    // Process the input
    process_input(
        "<stdin>",
        &input,
        0,
        &mut session,
        false,
        target,
        None,
        inspection,
    )
    .map_or_else(|code| code, |_| 0)
}

/// Prints the optimization report for the standard library.
fn print_std_optimization_report() {
    let mut session = CompilerSession::new();
    session.set_mir_optimization(MirOptimization::Enabled);
    let module_id = session
        .modules()
        .get_by_path(&Path::single_str("std"))
        .expect("the standard library is always registered")
        .0;
    let report = session.optimization_report(module_id);
    let (_, module) = session
        .modules()
        .get_by_path(&Path::single_str("std"))
        .unwrap();
    let module_env = session.modules().env_for(module);
    println!(
        "Optimization report for std:\n{}",
        report.format_with(&module_env)
    );
}

fn main() {
    // Compiling source at the nesting limit needs more stack in a debug build than a main thread
    // has; the test `nesting_at_the_limit_compiles` measures it.
    let cli = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(run_cli)
        .expect("cannot start the command-line thread");
    if cli.join().is_err() {
        std::process::exit(101);
    }
}

fn run_cli() {
    let args: Vec<String> = env::args().collect();
    // Both REPLs default to optimized MIR. Reporting explicitly selects that mode.
    let optimization_report = args.iter().any(|arg| arg == "--optimization-report");
    // The same question about the standard library, which is where most of the code a program
    // calls actually lives — and the corpus the optimizer's budgets were sized against. It is a
    // one-shot query rather than a mode, so it answers and exits.
    if args.iter().any(|arg| arg == "--optimization-report-std") {
        print_std_optimization_report();
        return;
    }
    let mut optimized = true;
    let mut target = ExecutionTarget::Mir;
    let mut options = args.iter().skip(1);
    while let Some(option) = options.next() {
        if option == "--opt" {
            optimized = match options.next().map(String::as_str) {
                Some("on" | "yes") => true,
                Some("off" | "no") => false,
                _ => {
                    eprintln!("Usage: --opt on|off");
                    std::process::exit(1);
                }
            };
        } else if option == "--optimize" {
            optimized = true;
        } else if option == "--hir" {
            target = ExecutionTarget::Hir;
        }
    }
    if optimization_report {
        target = ExecutionTarget::Mir;
    }
    let optimization = MirOptimization::from(optimized || optimization_report);

    // Check for help flag
    let allow_experimental = args.iter().any(|arg| arg == "--allow-experimental");
    if args.iter().any(|arg| arg == "--help" || arg == "-h") {
        println!("Ferlium REPL - A functional programming language interpreter");
        println!();
        println!("Usage:");
        println!("  {} [--help|-h]        Show the help.", args[0]);
        println!(
            "  {} [--mir]            Inspect semantic MIR after execution.",
            args[0]
        );
        println!(
            "  {} [--hir]            Execute HIR instead of MIR.",
            args[0]
        );
        println!(
            "  {} [--opt on|off]     Select MIR optimization (default: on).",
            args[0]
        );
        println!("  {} [--optimize]       Alias for --opt on.", args[0]);
        println!(
            "  {} [--physical-mir]   Inspect physical MIR after execution.",
            args[0]
        );
        println!(
            "  {} [--optimization-report] Report what optimization folded and what it declined (implies --optimize).",
            args[0]
        );
        println!(
            "  {} [--print-std]      Print the standard library module.",
            args[0]
        );
        println!(
            "  {} [--print-std-all]  Print the standard library module with all functions.",
            args[0]
        );
        println!(
            "  {} [--print-std-full] Print the standard library module with all functions and their HIR.",
            args[0]
        );
        println!(
            "  {} [--print-module]   Inspect the provided-code module (HIR).",
            args[0]
        );
        println!(
            "  {} [--print-annotations] Print the IDE-annotated source (pipe mode only).",
            args[0]
        );
        println!(
            "  {} [--allow-experimental] Enable safe experimental language features.",
            args[0]
        );
        println!("  echo 'code' | {}", args[0]);
        println!();
        println!("Modes:");
        println!("  Interactive: Run without arguments to start the REPL");
        println!("  Pipe: Pipe ferlium code to stdin for batch processing");
        println!();
        println!("Examples:");
        println!("  {}                     # Start interactive REPL", args[0]);
        println!(
            "  echo '1 + 2' | {}      # Evaluate expression from pipe",
            args[0]
        );
        return;
    }

    // Check for print-std flags
    if args.len() > 1 {
        if args.iter().any(|arg| arg == "--print-std") {
            let session = CompilerSession::new();
            println!(
                "{}",
                session
                    .std_module()
                    .format_with(&ShowModuleWithOptions::public(session.modules()))
            );
            return;
        }
        if args.iter().any(|arg| arg == "--print-std-all") {
            let session = CompilerSession::new();
            println!(
                "{}",
                session
                    .std_module()
                    .format_with(&ShowModuleWithOptions::new(session.modules(), false, true))
            );
            return;
        }
        if args.iter().any(|arg| arg == "--print-std-full") {
            let session = CompilerSession::new();
            println!(
                "{}",
                session
                    .std_module()
                    .format_with(&ShowModuleWithOptions::new(session.modules(), true, true))
            );
            return;
        }
    }

    let inspection = InspectionOptions {
        module: args.iter().any(|arg| arg == "--print-module"),
        mir: args.iter().any(|arg| arg == "--mir"),
        physical_mir: args.iter().any(|arg| arg == "--physical-mir"),
        optimization_report,
    };

    // Check if we're being used in pipe mode (stdin is not a terminal)
    if !io::stdin().is_terminal() {
        // Pipe mode: read from stdin, process, and exit
        let print_annotations = args.iter().any(|arg| arg == "--print-annotations");
        std::process::exit(process_pipe_input(
            inspection,
            print_annotations,
            allow_experimental,
            target,
            optimization,
        ));
    }

    // Interactive REPL mode
    run_interactive_repl(allow_experimental, target, optimization, inspection);
}

fn record_history(editor: &mut DefaultEditor, line: &str, filename: &str) {
    if line.trim().is_empty() {
        return;
    }
    if let Err(error) = editor
        .add_history_entry(line)
        .and_then(|_| editor.save_history(filename))
    {
        println!("Failed to save history: {error:?}");
    }
}

fn run_interactive_repl(
    allow_experimental: bool,
    target: ExecutionTarget,
    optimization: MirOptimization,
    inspection: InspectionOptions,
) {
    // Logging
    env_logger::init();

    // ferlium emission and evaluation contexts
    let mut session = CompilerSession::new();
    session.set_allow_experimental(allow_experimental);
    session.set_mir_optimization(optimization);
    session.register_module(
        Path::single_str("console"),
        repl::console_module(session.modules().next_id(), console_print),
    );
    // Last module that compiled successfully, start with the std module.
    let mut last_module = ModuleId::from_index(0);
    let mut last_expr = None;
    let mut counter: usize = 0;
    let mut fuel_limit = Some(DEFAULT_INTERACTIVE_FUEL_LIMIT);

    // REPL loop
    println!("Ferlium REPL - Type \\help for help.");
    let mut rl = DefaultEditor::new().unwrap();
    rl.set_max_history_size(256).unwrap();
    let history_filename = "ferlium_history.txt";
    if rl.load_history(history_filename).is_err() {
        println!("No previous history.");
    }
    loop {
        println!();

        // Read input
        let readline = rl.readline(&format!("repl{counter} >> "));
        let src = match readline {
            Ok(mut line) => {
                record_history(&mut rl, &line, history_filename);
                let mut source_input = false;
                if let Some(path) = line
                    .trim()
                    .strip_prefix("\\load")
                    .filter(|suffix| suffix.is_empty() || suffix.starts_with(char::is_whitespace))
                {
                    if path.trim().is_empty() {
                        println!("Usage: \\load FILE");
                        continue;
                    }
                    source_input = true;
                    match fs::read_to_string(path.trim()) {
                        Ok(source) => line = source,
                        Err(error) => {
                            eprintln!("{error}");
                            continue;
                        }
                    }
                }
                if line.trim().is_empty() {
                    continue;
                }
                if let Some(command) = line.trim().strip_prefix('\\').filter(|_| !source_input) {
                    // a meta command
                    let args: Vec<_> = command.split_whitespace().collect();
                    if args.is_empty() {
                        println!("Unknown command \"{command}\". Type \\help for help.");
                        continue;
                    }
                    match args[0] {
                        "help" => {
                            print_help();
                        }
                        "opt" => {
                            if args.len() > 2 {
                                println!("Usage: \\opt [on|off]");
                                continue;
                            }
                            let setting = match args.get(1).copied() {
                                None => Some(session.mir_optimization()),
                                Some("on" | "yes") => Some(MirOptimization::Enabled),
                                Some("off" | "no") => Some(MirOptimization::Disabled),
                                Some(other) => {
                                    println!("Unknown optimization setting \"{other}\".");
                                    None
                                }
                            };
                            if let Some(setting) = setting {
                                session.set_mir_optimization(setting);
                                let state = match setting {
                                    MirOptimization::Enabled => "on",
                                    MirOptimization::Disabled => "off",
                                };
                                println!("MIR optimization: {state}");
                                if setting == MirOptimization::Enabled
                                    && target != ExecutionTarget::Mir
                                {
                                    println!(
                                        "Note: HIR execution is unaffected; optimization applies to MIR inspection and execution."
                                    );
                                }
                            }
                        }
                        "fuel" if args.len() > 2 => {
                            println!("Usage: \\fuel [N|off]");
                        }
                        "fuel" => match args.get(1).copied() {
                            None => match fuel_limit {
                                Some(limit) => println!("Execution fuel limit: {limit}"),
                                None => println!("Execution fuel limit: off"),
                            },
                            Some("off" | "none" | "unlimited") => {
                                fuel_limit = None;
                                println!("Execution fuel limit disabled.");
                            }
                            Some(value) => match value.parse::<usize>() {
                                Ok(limit) => {
                                    fuel_limit = Some(limit);
                                    println!("Execution fuel limit: {limit}");
                                }
                                _ => {
                                    println!(
                                        "Invalid fuel limit \"{value}\". Use a non-negative integer or off."
                                    );
                                }
                            },
                        },
                        "module" => {
                            if args.len() > 2 {
                                println!("Usage: \\module [MODULE]");
                                continue;
                            }
                            match repl::module_text(&session, last_module, args.get(1).copied()) {
                                Ok(text) => println!("{text}"),
                                Err(error) => println!("{error}"),
                            }
                        }
                        "function" => {
                            if args.len() > 3 {
                                println!("Usage: \\function FN_NAME_OR_INDEX [MOD_NAME]");
                                continue;
                            }
                            let Some(function) = args.get(1) else {
                                println!("Function id or name is required.");
                                continue;
                            };
                            match repl::function_text(
                                &session,
                                last_module,
                                function,
                                args.get(2).copied(),
                            ) {
                                Ok(text) => println!("{text}"),
                                Err(error) => println!("{error}"),
                            }
                        }
                        "history" => {
                            println!("{}", repl::history_text(&session, counter));
                        }
                        "mir" | "physical-mir" => {
                            let names: Vec<_> = args[1..]
                                .iter()
                                .copied()
                                .filter(|arg| *arg != "raw")
                                .collect();
                            let raw_count = args[1..].iter().filter(|arg| **arg == "raw").count();
                            if names.len() > 1 || raw_count > 1 {
                                println!("Usage: \\{} [MODULE] [raw]", args[0]);
                                continue;
                            }
                            if names.is_empty() && last_module == ModuleId::from_index(0) {
                                println!("no successfully compiled submission");
                                continue;
                            }
                            let module = match repl::selected_module(
                                &session,
                                last_module,
                                names.first().copied(),
                            ) {
                                Ok(module) => module,
                                Err(error) => {
                                    println!("{error}");
                                    continue;
                                }
                            };
                            let optimization = session.mir_optimization();
                            if raw_count == 1 {
                                session.set_mir_optimization(MirOptimization::Disabled);
                            }
                            if args[0] == "mir" {
                                match repl::mir_text(&mut session, module) {
                                    Ok(text) => println!("{text}"),
                                    Err(error) => println!("{error}"),
                                }
                            } else {
                                let physical_optimization = session.physical_mir_optimization();
                                session.set_physical_mir_optimization(session.mir_optimization());
                                match repl::physical_mir_text(&session, module) {
                                    Ok(text) => println!("{text}"),
                                    Err(error) => println!("{error}"),
                                }
                                session.set_physical_mir_optimization(physical_optimization);
                            }
                            session.set_mir_optimization(optimization);
                        }
                        "run" => {
                            if last_module == ModuleId::from_index(0) {
                                println!("no successfully compiled submission");
                            } else if let Some(expr) = last_expr {
                                let _ = run_expression(
                                    &mut session,
                                    last_module,
                                    expr,
                                    target,
                                    fuel_limit,
                                );
                            }
                        }
                        "reset" => {
                            let optimization = session.mir_optimization();
                            session = CompilerSession::new();
                            session.set_allow_experimental(allow_experimental);
                            session.set_mir_optimization(optimization);
                            session.register_module(
                                Path::single_str("console"),
                                repl::console_module(session.modules().next_id(), console_print),
                            );
                            last_module = ModuleId::from_index(0);
                            last_expr = None;
                            counter = 0;
                            println!("Session reset.");
                        }
                        "quit" => return,
                        _ => {
                            println!("Unknown command \"{command}\". Type \\help for help.");
                        }
                    };
                    continue;
                }
                line
            }
            Err(ReadlineError::Interrupted) => {
                println!("CTRL-C");
                return;
            }
            Err(ReadlineError::Eof) => {
                println!("CTRL-D");
                return;
            }
            Err(err) => {
                println!("Readline Error: {err:?}");
                return;
            }
        };

        // Process the input using the shared function
        let name = &format!("repl{counter}");
        let result = process_input(
            name,
            &src,
            counter,
            &mut session,
            true,
            target,
            fuel_limit,
            inspection,
        );
        if let Ok(output) = result {
            last_module = output.module_id;
            last_expr = output.expr;
        }
        counter += 1;
    }
}
