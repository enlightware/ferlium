// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::{fmt::Write, iter, mem};

use itertools::Itertools;
use ustr::Ustr;

use crate::{
    FxHashMap, FxHashSet, Location, Modules,
    compiler::MirArtifacts,
    containers,
    format::FormatWith,
    hir::{
        self, CallArgument, Case, ENode, ENodeArena, ENodeId, Elaborated, GetDictionary, LoopId,
        dictionary::{DictionaryReq, EvidenceBinding, EvidenceBindingSource, StaticEvidence},
        elaborated_node_is_place_reference,
        function::ArgConvention,
        value::LiteralValue,
    },
    mir::{
        self, BlockId, Instantiation, Operation, ResultTransport,
        builder::FunctionBuilder,
        operation::{
            SourceFallibility, accepts_value_argument, accepts_value_result, is_scalar_value_type,
        },
        results::{call_result_transport, definition_result_transport, zero_sized_result},
        ssa_construction::Variables,
        terminator::Terminator,
    },
    module::{
        self, EvidenceBindingId, ExtraParameterId, FunctionId, LocalDeclId, LocalFunctionId,
        LocalStorage, Module, ModuleEnv, ModuleId, ParentAccessor, ResolvedLocalClone,
        ResolvedLocalDrop, ResolvedTakeLocalValueMode, TraitDictionaryEntry, TraitDictionaryId,
        TraitId, TraitImpl, TraitImplId,
        id::{Id, IdVec},
    },
    std::{
        STD_MODULE_ID,
        core_traits_names::VALUE_TRAIT_NAME,
        logic::bool_type,
        math::int_type,
        value::{
            VALUE_ALIGN_ASSOC_CONST_INDEX, VALUE_CLONE_METHOD_INDEX, VALUE_DROP_METHOD_INDEX,
            VALUE_SIZE_ASSOC_CONST_INDEX, dynamic_product_member_layouts,
            function_value_method_name, product_member_types, type_has_static_layout,
            value_layout_associated_const_values, value_layout_getter_entry,
        },
    },
    types::{
        effects::{EffType, no_effects},
        mutability::MutType,
        r#trait::{TraitAssociatedConstIndex, TraitDictionaryEntryIndex, TraitMethodIndex},
        r#type::{
            CallImplType, CallResultConvention, FnType, SubscriptMemberConvention, Type, TypeKind,
        },
        type_like::TypeLike,
        type_properties::concrete_type_is_trivial_copy,
    },
};

/// A textual MIR dump together with best-effort links from rendered MIR ranges back to source.
///
/// The textual form intentionally remains suitable for tests and debugging. The source map is
/// separate metadata for IDE consumers; synthesized operations have no entry.
pub(crate) struct MirText {
    pub(crate) text: String,
    pub(crate) source_map: Vec<TextSourceMapEntry>,
}

/// A source link for one range of a rendered compiler artifact. Several links may share a range.
///
/// The offsets are `usize` while formatting because they index a Rust `String`; web-facing
/// consumers convert them to `u32` at their API boundary.
pub(crate) struct TextSourceMapEntry {
    pub(crate) from: usize,
    pub(crate) to: usize,
    pub(crate) span: Location,
    /// 0 when `span` is the source of the code itself, `n` when it is the `n`th call site, from the
    /// innermost outward, that the code was inlined through.
    pub(crate) inline_depth: u32,
}

/// The MIR form of static evidence.
pub(crate) fn lower_static_evidence(evidence: &StaticEvidence) -> mir::value::StaticEvidence {
    match evidence {
        StaticEvidence::Dictionary {
            definition,
            ty_args,
            captures,
        } => mir::value::StaticEvidence::dictionary(
            *definition,
            ty_args,
            captures.iter().map(lower_static_evidence).collect(),
        ),
        StaticEvidence::Subscript {
            definition,
            captures,
        } => mir::value::StaticEvidence::Subscript {
            definition: *definition,
            captures: captures
                .iter()
                .map(lower_static_evidence)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
        },
        StaticEvidence::VariantPayloadStorage(indirect) => {
            mir::value::StaticEvidence::VariantPayloadStorage(*indirect)
        }
    }
}

/// Whether a dictionary of `definition` with the type arguments `ty_args`, closed over static
/// captures, is static evidence.
///
/// It is unless its type depends on the enclosing body's type variables in a way its captures do not
/// record: the physical interpreter then needs that type at run time, so a `build_dictionary` carries
/// it until substitution makes it ground.
pub(crate) fn static_dictionary_type(
    definition: TraitDictionaryId,
    ty_args: &[Type],
    env: ModuleEnv<'_>,
) -> bool {
    ty_args.iter().all(Type::is_constant)
        || env
            .module_by_id(definition.module_id)
            .and_then(|module| module.get_impl_data(definition.impl_id))
            .is_some_and(|imp| imp.captures_determine_type(env))
}

/// The operand for `evidence`, in its compact form when it has one: a capture-free dictionary at its
/// impl's own type is a [`mir::Value::Dictionary`].
fn static_evidence_value(evidence: mir::value::StaticEvidence, env: ModuleEnv<'_>) -> mir::Value {
    match evidence {
        mir::value::StaticEvidence::Dictionary {
            definition,
            ref captures,
            ..
        } if captures.is_empty()
            && mir::value::StaticEvidence::declared_dictionary(definition, env).as_ref()
                == Some(&evidence) =>
        {
            mir::Value::Dictionary(definition)
        }
        mir::value::StaticEvidence::Subscript {
            definition,
            ref captures,
        } if captures.is_empty() => mir::Value::Subscript(definition),
        evidence => mir::Value::Evidence(Box::new(evidence)),
    }
}

/// Emits textual MIR and records the source span of each rendered operation and terminator.
pub(crate) fn emit_mir_with_source_map(
    module: &Module,
    others: &Modules,
    artifacts: &MirArtifacts,
) -> MirText {
    let mut functions: Vec<(Ustr, LocalFunctionId)> = module
        .function_ids()
        .filter_map(|id| {
            let f = module.get_function_by_id(id)?;
            // Only script functions have a body to lower.
            f.code.as_ref().as_script()?;
            // A subscript member resolves to its subscript's name; truly anonymous functions are skipped.
            let name = module.get_function_name_by_id(id)?;
            Some((name, id))
        })
        .collect();
    functions.sort_by_key(|(name, id)| (*name, id.as_index()));
    let env = ModuleEnv::new(module, others);
    let mut output = String::new();
    let mut source_map = Vec::new();
    for (_, f) in functions {
        let lowered = artifacts
            .get(f)
            .expect("every script function must have a MIR artifact");
        if !output.is_empty() {
            output.push('\n');
        }
        append_rendered_function(lowered, &env, &mut output, &mut source_map);
    }
    // Specialized bodies have no entry in the function table above — nothing in the source declared
    // them — so they are appended in creation order, each under the generated name saying which
    // original and which instantiation it came from. Without this a dump would show call sites
    // reaching bodies it never printed.
    for specialization in artifacts.specializations() {
        if !output.is_empty() {
            output.push('\n');
        }
        writeln!(
            output,
            "// specialization of {}",
            mir::Value::Function(specialization.original).format_with(&env)
        )
        .expect("writing to a string cannot fail");
        append_rendered_function(&specialization.body, &env, &mut output, &mut source_map);
    }
    MirText {
        text: output,
        source_map,
    }
}

/// Physical dumps include every body, including retained addressors and generated helpers that
/// have no script entry in the semantic module's function table.
pub(crate) fn emit_physical_mir_with_source_map(
    module: &Module,
    others: &Modules,
    artifacts: &mir::physical::BackendReadyMirArtifacts,
) -> MirText {
    let env = ModuleEnv::new(module, others);
    let mut text = MirText {
        text: String::new(),
        source_map: Vec::new(),
    };
    let mut functions = (0..artifacts.entry_count())
        .map(LocalFunctionId::from_index)
        .collect::<Vec<_>>();
    // Match the semantic dump's named-script order, then append other physical entries by id.
    functions.sort_by_key(|id| {
        let name = module
            .get_function_by_id(*id)
            .filter(|function| function.code.as_ref().as_script().is_some())
            .and_then(|_| module.get_function_name_by_id(*id));
        (name.is_none(), name, id.as_index())
    });
    for id in functions {
        if let Some(body) = artifacts.get(id) {
            if !text.text.is_empty() {
                text.text.push('\n');
            }
            writeln!(
                text.text,
                "// physical entry m{}:f{}",
                artifacts.module(),
                id
            )
            .expect("writing to a string cannot fail");
            let direct = artifacts.direct_entry(id);
            if direct != id {
                writeln!(
                    text.text,
                    "// direct entry m{}:f{}",
                    artifacts.module(),
                    direct
                )
                .expect("writing to a string cannot fail");
            }
            append_rendered_function(body, &env, &mut text.text, &mut text.source_map);
        }
    }
    text
}

fn append_rendered_function(
    function: &mir::Function,
    env: &ModuleEnv<'_>,
    output: &mut String,
    source_map: &mut Vec<TextSourceMapEntry>,
) {
    let rendered = function.render_with_source_map(env);
    let offset = output.len();
    output.push_str(&rendered.text);
    // Only optimized code has inline chains, so the table is not asked for until one appears.
    let mut sites = None;
    for entry in rendered.source_map {
        let (from, to) = (offset + entry.from, offset + entry.to);
        let span = entry.span;
        let call_sites: Vec<Location> = match span.inlined_at {
            None => Vec::new(),
            Some(_) => sites
                .get_or_insert_with(|| env.inline_sites(env.current.module_id()).borrow())
                .call_sites(span.inlined_at)
                .collect(),
        };
        source_map.extend(
            std::iter::once(span.location)
                .chain(call_sites)
                .zip(0..)
                .filter(|(span, _)| !span.is_synthesized())
                .map(|(span, inline_depth)| TextSourceMapEntry {
                    from,
                    to,
                    span,
                    inline_depth,
                }),
        );
    }
}

/// The MIR blocks involved in the lowering of a case in a match expression.
struct CaseBlocks {
    /// The condition blocks for value comparisons; empty when the case uses a tag switch. The
    /// first alternative is tested in the block that reads the scrutinee, which
    /// [`lower_case`](Emitter::lower_case) puts first once it has read it.
    heads: Vec<BlockId>,

    /// The body blocks for the conditions.
    bodies: Vec<BlockId>,

    /// The default case block.
    default: BlockId,

    /// The tail block of the case, which the alternatives join; none when each returns.
    tail: Option<BlockId>,
}

/// How a `match` lowers its alternatives.
enum ArmLowering {
    /// Into a destination, after which the alternatives join.
    Into(Option<mir::Value>),
    /// In return position, where each returns on its own; see `Emitter::lower_return`.
    Return,
}

fn case_dispatches_on_tag(case: &Case<Elaborated>) -> bool {
    case.alternatives
        .first()
        .is_some_and(|(pattern, _)| pattern.as_variant_tag().is_some())
}

/// Lowers elaborated HIR into MIR.
struct Emitter<'a> {
    /// Read-only access to the completed module and its dependencies.
    env: ModuleEnv<'a>,

    /// The context in which the emitter inserts new IR.
    context: InsertionContext,

    /// The HIR node arena.
    hir_arena: &'a ENodeArena,
}

/// Builds the MIR of the function `source` of `module` and returns the lowered function.
///
/// This is the shared entry point used both by the textual MIR dump (`emit_mir`) and by backends
/// (such as a future Wasm emitter) that consume the lowered `mir::Function` directly.
pub fn build_mir_function(source: LocalFunctionId, env: ModuleEnv<'_>) -> mir::Function {
    Emitter::build_mir_fn(source, env)
}

impl<'a> Emitter<'a> {
    /// Builds and returns the lowered MIR representation of `source`.
    ///
    /// A mutable scalar local whose place the body needs is a cell from its declaration: when
    /// building finds one it tracked as a value (see `variables`), it builds again without tracking
    /// it, so that its storage receives each value where it is defined, not where the place is first
    /// needed. Building reads the module only.
    fn build_mir_fn(source: LocalFunctionId, env: ModuleEnv<'a>) -> mir::Function {
        let mut place_locals = FxHashSet::default();
        loop {
            match Self::build_mir_fn_with(source, env, &place_locals) {
                Ok(function) => return function,
                Err(demoted) => place_locals.extend(demoted),
            }
        }
    }

    /// Builds the lowered MIR representation of `source`, tracking every mutable scalar local but
    /// `place_locals` as a value; `Err` with the tracked locals whose place the body needed, if any.
    fn build_mir_fn_with(
        source: LocalFunctionId,
        env: ModuleEnv<'a>,
        place_locals: &FxHashSet<LocalDeclId>,
    ) -> Result<mir::Function, Vec<LocalDeclId>> {
        let module = env.current;
        let others = env.modules;
        let f = module.get_function_by_id(source).unwrap();
        let syntax = f
            .code
            .as_ref()
            .as_script()
            .expect("function should be a script");

        let name = module.get_function_name_by_id(source).unwrap();
        let result_transport = definition_result_transport(&f.definition, env);
        let convention = if result_transport == ResultTransport::NoValue {
            CallResultConvention::NoValue
        } else {
            f.definition.return_convention()
        };
        let mut lowered = FunctionBuilder::new(name, convention);

        // The function signature is laid out as `[extra dictionary/evidence params..., runtime
        // args...]`. Extra parameters occupy the leading slots and the visible runtime arguments,
        // which are the leading `LocalDecl`s, follow them.
        let env = ModuleEnv::new(module, others);
        let extra = f.definition.ty_scheme.extra_parameters(env);

        // Record the extra parameters in signature order and which incoming dictionary parameter
        // witnesses the `Value` layout of each generic type, so allocations of generic storage can
        // carry their run-time layout witness.
        let mut extra_parameters: FxHashMap<ExtraParameterId, mir::Value> = FxHashMap::default();
        let value_trait_id = env.expect_std_trait_id(VALUE_TRAIT_NAME);
        let mut value_witnesses: Vec<(Type, mir::Value)> = vec![];
        for (id, req) in extra.requirements.iter_enumerated() {
            let parameter = mir::Value::Parameter(lowered.add_parameter(
                req.to_dict_type_in_env(&env),
                mir::ParameterKind::Dictionary,
            ));
            extra_parameters.insert(id, parameter.clone());
            if let DictionaryReq::TraitImpl {
                trait_id,
                input_tys,
                ..
            } = req
                && *trait_id == value_trait_id
                && let [ty] = input_tys[..]
            {
                value_witnesses.push((ty, parameter));
            }
        }

        // Bind the runtime argument locals. For a plain function these are exactly the visible
        // arguments; for a lowered closure (lambda) the captured-environment slots come first — they
        // are the leading `LocalDecl`s but are not part of the surface `arg_names` — followed by the
        // visible arguments. The closure's application passes each environment slot's place ahead of
        // the visible argument places, matching this order. A concrete scalar `Let` parameter arrives
        // as a value, as `doc/abi.md` passes it, and gets a local of its own only where the body
        // needs its place (see `place_of_local`); every other argument local is the place its
        // incoming pointer denotes. `parameter_passing`
        // describes only the visible arguments, so it is indexed relative to the first visible
        // argument.
        let runtime_arg_count = syntax.runtime_arg_count;
        let visible_arg_count = f.definition.arg_names.len();
        let capture_count = runtime_arg_count - visible_arg_count;
        assert!(
            capture_count == 0 || !f.definition.result_convention.returns_place(),
            "a function that returns a place captures nothing"
        );
        let mut locals: FxHashMap<LocalDeclId, mir::Value> = FxHashMap::default();
        let mut value_locals = FxHashMap::default();
        // The first locals are the captures, then the visible arguments. A captured-environment
        // slot is read-only: the call lends the environment (`doc/abi.md`).
        let conventions = iter::repeat_n(ArgConvention::Let, capture_count)
            .chain(f.parameter_passing[..visible_arg_count].iter().copied());
        for (id, passing) in f.locals.ids().zip(conventions) {
            let ty = f.locals[id].ty;
            let kind = mir::ParameterKind::visible(passing, ty, &env);
            let param = mir::Value::Parameter(lowered.add_parameter(ty, kind));
            if kind == mir::ParameterKind::Value {
                value_locals.insert(id, param);
            } else {
                locals.insert(id, param);
            }
        }

        // Only indirect results have a trailing output parameter.
        let return_type = f.definition.ty_scheme.ty.ret;
        let return_parameter = (result_transport == ResultTransport::Place).then(|| {
            mir::Value::Parameter(lowered.add_parameter(return_type, mir::ParameterKind::Return))
        });

        // Create the function's entry.
        let entry = lowered.add_block();
        let code = &module.hir_arena[syntax.entry_node_id];
        let span = code.span;
        match result_transport {
            ResultTransport::Value => lowered.set_value_result(return_type),
            ResultTransport::NoValue => lowered.set_no_value_result(return_type),
            ResultTransport::Place => {}
        }

        // Instantiate an emitter to generate the function's contents.
        let mut emitter = Emitter {
            env,
            context: InsertionContext {
                function: lowered,
                source,
                point: InsertionPoint::End(entry),
                span,
                locals,
                value_locals,
                deferred_locals: FxHashSet::default(),
                variables: Variables::default(),
                local_aliases: FxHashMap::default(),
                extra_parameters,
                evidence_bindings: FxHashMap::default(),
                evidence_traits: FxHashMap::default(),
                static_evidence: FxHashMap::default(),
                value_witnesses,
                static_layouts: FxHashMap::default(),
                loops: FxHashMap::default(),
                return_destination: return_parameter,
                result_transport,
                returns_place: f.definition.returns_place(),
                scopes: Vec::new(),
                pending_pads: Vec::new(),
                cleanup_unwind_target: CleanupUnwindTarget::CurrentScope,
                propagate_error_block: None,
                cannot_fail: f.definition.ty_scheme.ty.effects.cannot_fail(),
                failure_during_cleanup_block: None,
                effects_unsafe_scope_depth: None,
                effect_violation_block: None,
            },
            hir_arena: &module.hir_arena,
        };

        emitter.lower_function_evidence_bindings(&f.evidence_bindings);

        // Allocate frame storage for every `Owned` local and bind it to its `alloca` place.
        emitter.allocate_owned_locals(place_locals);

        // Lower the body, dispatching on the function's return convention.
        match convention {
            CallResultConvention::NoValue => emitter.lower_no_value_result(code),
            // A function returning its result as a value returns it from each path; any other
            // value-returning function stores its result into the return out-pointer.
            CallResultConvention::Value if result_transport == ResultTransport::Value => {
                emitter.lower_return(code)
            }
            CallResultConvention::Value => {
                let ret_dest = emitter.return_destination();
                emitter.lower_value_into(code, Some(ret_dest));
            }
            // An addressor function returns a caller-rooted place. Its body is `never`-typed and
            // ends in `return <place-expr>` (enforced at `CallableDefinition::returns_place`
            // validation); the embedded `Return` stores the place pointer into the return
            // out-pointer. Driving with no destination avoids a spurious value store.
            CallResultConvention::Subscript(SubscriptMemberConvention::AddressorPlace) => {
                emitter.lower_value_into(code, None);
            }
            // A member that yields is a suspendable accessor: its body is `never`-typed, runs its
            // ramp, and ends (in block-structured position) at a `Yield(place)` that exposes the
            // yielded place and suspends; the explicit resume block is the slide (epilogue), reached
            // when the driving `WithYielded` resumes via `end_project`. Like an addressor it
            // produces no value, so it is driven with no destination (the `Yield` itself exposes the
            // place; no spurious value store).
            CallResultConvention::Subscript(
                SubscriptMemberConvention::YieldedQuietly | SubscriptMemberConvention::YieldedOnce,
            ) => {
                emitter.lower_value_into(code, None);
            }
        }

        // Append the trailing return terminator.
        if !emitter.current_block_is_terminated() {
            emitter.terminate_return(emitter.context.span);
        }

        // Fill cleanup blocks after the body. Their identities can be referenced before their
        // operations and terminators are known because only the builder admits pending blocks.
        emitter.fill_pending_pads();

        let demoted = emitter.context.variables.demoted();
        if !demoted.is_empty() {
            return Err(demoted);
        }
        let env = emitter.env;
        Ok(emitter.context.function.finish(env))
    }

    /// Returns from the function, passing the result written into its local when it returns its
    /// result as a value.
    fn terminate_return(&mut self, span: Location) {
        let terminator = if self.context.result_transport == ResultTransport::Value {
            let result = self.return_destination();
            let result = self
                .insert(Operation::load(span, result))
                .expect("a load defines its value");
            Terminator::ret_value(span, result)
        } else {
            Terminator::ret(span)
        };
        self.terminate(terminator);
    }

    /// The return out-pointer, or the result local of a function returning its result as a value,
    /// allocated in the entry block when a path first needs it.
    fn return_destination(&mut self) -> mir::Value {
        if let Some(destination) = &self.context.return_destination {
            return destination.clone();
        }
        // Only direct results allocate a local lazily. Dead HIR paths can also request one
        // after a NoValue return has terminated the block.
        assert_ne!(self.context.result_transport, ResultTransport::Place);
        let ty = self
            .env
            .current
            .get_function_by_id(self.context.source)
            .unwrap()
            .definition
            .ty_scheme
            .ty
            .ret;
        let local = self
            .context
            .function
            .prepend_operation(
                BlockId::from_index(0),
                Operation::alloca(self.context.span, ty),
            )
            .expect("an alloca defines its place");
        self.context.return_destination = Some(local.clone());
        local
    }

    /// Returns the module-qualified identity of `f`.
    fn demand_function(&self, f: LocalFunctionId, module_identity: ModuleId) -> FunctionId {
        FunctionId::new(module_identity, f)
    }

    /// Resolves a [`FunctionId`] to the `(LocalFunctionId, ModuleId)` pair identifying the function
    /// within its defining module. `FunctionId` is module-qualified, so this just reads its fields.
    fn resolve_function(&self, function: FunctionId) -> (LocalFunctionId, ModuleId) {
        (function.function, function.module)
    }

    /// Builds an [`mir::Value`] referencing the given function.
    fn function_value(&self, function: FunctionId) -> mir::Value {
        let (fi, mi) = self.resolve_function(function);
        mir::Value::Function(self.demand_function(fi, mi))
    }

    /// Resolves a module-qualified [`TraitImplId`] to a canonical [`TraitDictionaryId`].
    fn dictionary_id(&self, dictionary: TraitImplId) -> TraitDictionaryId {
        TraitDictionaryId {
            module_id: dictionary.module,
            impl_id: dictionary.impl_id,
        }
    }

    fn static_evidence_node(&self, node: &ENode) -> Option<mir::value::StaticEvidence> {
        use hir::NodeKind as K;
        match &node.kind {
            K::GetDictionary(dictionary) => Some(mir::value::StaticEvidence::dictionary(
                self.dictionary_id(dictionary.dictionary),
                &dictionary.ty_args,
                dictionary
                    .captures
                    .iter()
                    .map(|capture| self.static_evidence_node(&self.hir_arena[*capture]))
                    .collect::<Option<_>>()?,
            )),
            K::LoadDictionary(binding) => self
                .context
                .static_evidence
                .get(&binding.extra_parameter)
                .cloned(),
            K::LoadSubscriptEvidence(binding) => self
                .context
                .static_evidence
                .get(&binding.extra_parameter)
                .cloned(),
            K::LoadVariantPayloadStorageEvidence(binding) => self
                .context
                .static_evidence
                .get(&binding.extra_parameter)
                .cloned(),
            K::GetSubscript(subscript) => Some(mir::value::StaticEvidence::bare_subscript(
                subscript.subscript,
            )),
            K::BuildSubscriptValue(subscript) => {
                let base = self.static_evidence_node(&self.hir_arena[subscript.subscript])?;
                let mir::value::StaticEvidence::Subscript { definition, .. } = base else {
                    return None;
                };
                Some(mir::value::StaticEvidence::Subscript {
                    definition,
                    captures: subscript
                        .evidence_captures
                        .iter()
                        .map(|capture| self.static_evidence_node(&self.hir_arena[*capture]))
                        .collect::<Option<Vec<_>>>()?
                        .into_boxed_slice(),
                })
            }
            K::Immediate(value) => value
                .as_primitive_ty::<bool>()
                .map(|indirect| mir::value::StaticEvidence::VariantPayloadStorage(*indirect)),
            _ => None,
        }
    }

    fn static_dictionary_entry(
        &self,
        evidence: &mir::value::StaticEvidence,
        entry_index: TraitDictionaryEntryIndex,
    ) -> Option<(FunctionId, Vec<mir::value::StaticEvidence>)> {
        let mir::value::StaticEvidence::Dictionary {
            definition,
            captures,
            ..
        } = evidence
        else {
            return None;
        };
        let module = self.env.module_by_id(definition.module_id)?;
        let dictionary = &module.get_impl_data(definition.impl_id)?.dictionary_value;
        let TraitDictionaryEntry::Function(function) = dictionary.entry(entry_index);
        let hidden_evidence =
            dictionary.project_entry_captures(entry_index, captures, || evidence.clone())?;
        Some((
            FunctionId::new(definition.module_id, function),
            hidden_evidence,
        ))
    }

    /// The arguments of the type parameters of the impl `definition` at the application
    /// `requirement` names.
    fn ty_args(&self, definition: TraitDictionaryId, requirement: &DictionaryReq) -> Box<[Type]> {
        let DictionaryReq::TraitImpl {
            input_tys,
            output_tys,
            ..
        } = requirement
        else {
            unreachable!("a constructed dictionary satisfies a trait requirement");
        };
        self.impl_data(definition).ty_args(input_tys, output_tys)
    }

    fn impl_data(&self, definition: TraitDictionaryId) -> &TraitImpl {
        self.env
            .module_by_id(definition.module_id)
            .and_then(|module| module.get_impl_data(definition.impl_id))
            .expect("dictionary definition must be available")
    }

    /// Materialize immutable function evidence once in the entry block.
    fn lower_function_evidence_bindings(
        &mut self,
        bindings: &IdVec<EvidenceBindingId, EvidenceBinding>,
    ) {
        for (id, binding) in bindings.iter_enumerated() {
            if let DictionaryReq::TraitImpl { trait_id, .. } = binding.requirement {
                self.context.evidence_traits.insert(id, trait_id);
            }
            let mut known_static = None;
            let value = match &binding.source {
                EvidenceBindingSource::Parameter(parameter) => {
                    self.context.extra_parameters[parameter].clone()
                }
                EvidenceBindingSource::Static(evidence) => {
                    let evidence = lower_static_evidence(evidence);
                    known_static = Some(evidence.clone());
                    static_evidence_value(evidence, self.env)
                }
                EvidenceBindingSource::ConstructedDictionary {
                    definition,
                    captures,
                } => {
                    let static_captures = captures
                        .iter()
                        .map(|capture| self.context.static_evidence.get(capture).cloned())
                        .collect::<Option<Vec<_>>>();
                    let ty_args = self.ty_args(*definition, &binding.requirement);
                    if let Some(captures) = static_captures
                        .filter(|_| static_dictionary_type(*definition, &ty_args, self.env))
                    {
                        let evidence = mir::value::StaticEvidence::dictionary(
                            *definition,
                            &ty_args,
                            captures.into_boxed_slice(),
                        );
                        known_static = Some(evidence.clone());
                        mir::Value::Evidence(Box::new(evidence))
                    } else {
                        let captures = captures
                            .iter()
                            .map(|capture| self.context.evidence_bindings[capture].clone())
                            .collect();
                        self.insert(Operation::build_dictionary(
                            self.context.span,
                            *definition,
                            captures,
                            binding.requirement.to_dict_type_in_env(&self.env),
                        ))
                        .expect("build_dictionary must produce evidence")
                    }
                }
                EvidenceBindingSource::ConstructedSubscript {
                    definition,
                    captures,
                } => {
                    let static_captures = captures
                        .iter()
                        .map(|capture| self.context.static_evidence.get(capture).cloned())
                        .collect::<Option<Vec<_>>>();
                    if let Some(captures) = static_captures {
                        let evidence = mir::value::StaticEvidence::Subscript {
                            definition: *definition,
                            captures: captures.into_boxed_slice(),
                        };
                        known_static = Some(evidence.clone());
                        mir::Value::Evidence(Box::new(evidence))
                    } else {
                        let captures = captures
                            .iter()
                            .map(|capture| self.context.evidence_bindings[capture].clone())
                            .collect();
                        self.insert(Operation::build_subscript_evidence(
                            self.context.span,
                            mir::Value::Subscript(*definition),
                            captures,
                            binding.requirement.to_dict_type_in_env(&self.env),
                        ))
                        .expect("build_subscript_evidence must produce evidence")
                    }
                }
                EvidenceBindingSource::Parent { dictionary, index } => {
                    if let Some(mir::value::StaticEvidence::Dictionary {
                        definition,
                        captures,
                        ..
                    }) = self.context.static_evidence.get(dictionary)
                    {
                        // The parent of static evidence is what its definition's accessor gives.
                        let parent = &self
                            .env
                            .module_by_id(definition.module_id)
                            .and_then(|module| module.get_impl_data(definition.impl_id))
                            .expect("static evidence has a definition")
                            .dictionary_value
                            .parents()[index.as_index()];
                        let evidence = match parent {
                            ParentAccessor::Capture(capture) => {
                                captures[capture.as_index()].clone()
                            }
                            ParentAccessor::Pending(_) | ParentAccessor::Static(_) => {
                                lower_static_evidence(
                                    parent.static_evidence().expect("a static parent accessor"),
                                )
                            }
                        };
                        known_static = Some(evidence.clone());
                        static_evidence_value(evidence, self.env)
                    } else {
                        let trait_id = self.context.evidence_traits[dictionary];
                        let dictionary = self.context.evidence_bindings[dictionary].clone();
                        self.insert(Operation::dict_parent(
                            self.context.span,
                            dictionary,
                            trait_id,
                            *index,
                            binding.requirement.to_dict_type_in_env(&self.env),
                        ))
                        .expect("dict_parent must produce evidence")
                    }
                }
            };
            if let DictionaryReq::TraitImpl {
                trait_id,
                input_tys,
                ..
            } = &binding.requirement
                && *trait_id == self.env.expect_std_trait_id(VALUE_TRAIT_NAME)
                && let [ty] = input_tys[..]
            {
                self.context.value_witnesses.push((ty, value.clone()));
            }
            self.context.evidence_bindings.insert(id, value);
            if let Some(evidence) = known_static {
                self.context.static_evidence.insert(id, evidence);
            }
        }
    }

    /// Lowers an indirect `Value::clone(source, target)` call dispatched through the dictionary
    /// extra parameter `dictionary`.
    ///
    /// `source` is the place of the value to clone, and `target` is the (uninitialized) destination
    /// place the clone initializes. `cloned_ty` is the cloned value's type `T`, used to resolve the
    /// dictionary's `clone` slot. The clone method returns `()`, so a throwaway unit return
    /// out-pointer is appended to the call per the ABI.
    fn lower_value_clone_via_dictionary(
        &mut self,
        span: Location,
        dictionary: EvidenceBindingId,
        cloned_ty: Type,
        source: mir::Value,
        target: mir::Value,
    ) {
        let (entry_index, method_ty) = self.value_method(VALUE_CLONE_METHOD_INDEX, cloned_ty);
        let method_place = self
            .context
            .static_evidence
            .get(&dictionary)
            .and_then(|evidence| self.static_dictionary_entry(evidence, entry_index))
            .and_then(|(function, hidden)| hidden.is_empty().then_some(function))
            .map(mir::Value::Function)
            .unwrap_or_else(|| {
                let dictionary = self.context.evidence_bindings[&dictionary].clone();
                self.insert(Operation::dict_entry(
                    span,
                    dictionary,
                    self.env.expect_std_trait_id(VALUE_TRAIT_NAME),
                    entry_index,
                    method_ty,
                ))
                .unwrap()
            });
        // The callee is the place of the `Value::clone` method entry; the clone reads the function
        // value by reference (never loaded into a register — the same callee contract as `call`).
        self.insert(Operation::clone_value(
            span,
            source,
            target,
            method_place,
            cloned_ty,
        ));
    }

    /// Returns the runtime dictionary entry index and function type of the `Value` trait method
    /// `method_index` (e.g. [`VALUE_DROP_METHOD_INDEX`] or [`VALUE_CLONE_METHOD_INDEX`]) for the
    /// type `ty`.
    fn value_method(
        &self,
        method_index: TraitMethodIndex,
        ty: Type,
    ) -> (TraitDictionaryEntryIndex, Type) {
        let value_trait_id = self.env.expect_std_trait_id(VALUE_TRAIT_NAME);
        let trait_def = self.env.trait_def(value_trait_id);
        let dict_ty = trait_def.get_dictionary_type_for_tys(&[ty], &[], &[]);
        let entry_index = trait_def.dictionary_method_index(method_index);
        let dict_ty_data = dict_ty.data();
        let method_ty = dict_ty_data
            .as_tuple()
            .expect("Value dictionary should be a tuple type")[entry_index.as_index()];
        (entry_index, method_ty)
    }

    /// Returns the `Value::drop` sibling of the statically resolved `Value::clone` method `clone`:
    /// the drop method of the same concrete `Value` impl. Elaboration resolves clone/drop dispatch
    /// per *local*; an emitter-synthesized clone-source temporary has no local to carry a drop
    /// resolution, so its drop is recovered from the impl the clone came from.
    fn value_drop_sibling_of_clone(&self, clone: FunctionId) -> FunctionId {
        let value_trait_id = self.env.expect_std_trait_id(VALUE_TRAIT_NAME);
        let module = self.env.module_by_id(clone.module).unwrap_or_else(|| {
            panic!("module {} is unavailable during MIR lowering", clone.module)
        });
        // The compiler-provided `Value` methods of function types are module-wide named
        // functions, not impl members; resolve the drop sibling by its well-known name.
        if module.get_function_name_by_id(clone.function)
            == Some(function_value_method_name(VALUE_CLONE_METHOD_INDEX))
        {
            let drop_fn = module
                .get_local_function_id(function_value_method_name(VALUE_DROP_METHOD_INDEX))
                .expect("a module with a function-value clone must also provide its drop");
            return self.demand_function(drop_fn, clone.module);
        }
        let impls = &module.impls;
        let drop_fn = impls
            .data
            .iter_enumerated()
            .filter(|(id, _)| {
                match impls.get_key_by_local_id(*id) {
                    Some(key) => key.trait_id() == value_trait_id,
                    // A generated (anonymous) dictionary impl — e.g. the compiler-provided
                    // `Value` impl of a function type — has no key; keep it as a candidate.
                    None => true,
                }
            })
            .find_map(|(_, imp)| {
                (imp.methods.get(VALUE_CLONE_METHOD_INDEX) == Some(&clone.function))
                    .then(|| imp.methods.get(VALUE_DROP_METHOD_INDEX).copied())
                    .flatten()
            })
            .unwrap_or_else(|| panic!("no Value impl provides the clone method {clone:?}"));
        self.demand_function(drop_fn, clone.module)
    }

    /// Lowers the source of a `Value::clone` to the place the clone reads, together with the drop
    /// obligation of the temporary backing it, if any.
    ///
    /// A place-yielding source is borrowed in place — nothing to drop. A value source (e.g. a
    /// nested clone) is materialized into a fresh temporary the clone borrows; the HIR interpreter
    /// transfers such a value into the callee's frame, but in the by-pointer MIR ABI every
    /// argument is borrowed, so the temporary stays owned by this frame and the caller must emit
    /// its init-guarded `drop` — derived from the clone dispatch (the same impl's `Value::drop`,
    /// or the same dictionary's drop entry) — after the clone call.
    fn lower_clone_source(
        &mut self,
        clone: &ResolvedLocalClone,
        node: &ENode,
    ) -> (mir::Value, Option<DropSpec>) {
        if self.node_yields_place(node) {
            return (self.lower_as_place(node), None);
        }
        let temp = self.alloca_storage(node.span, node.ty);
        self.lower_value_into(node, Some(temp.clone()));
        let spec = match clone {
            ResolvedLocalClone::TrivialCopy => None,
            ResolvedLocalClone::Static(f) => {
                Some(DropSpec::Static(self.value_drop_sibling_of_clone(*f)))
            }
            ResolvedLocalClone::Dictionary(extra) => Some(DropSpec::Dictionary(*extra)),
        };
        (temp, spec)
    }

    /// Resolves a `ResolvedLocalDrop` to a [`DropSpec`], or `None` when no semantic drop is needed.
    fn resolve_drop(&self, drop: ResolvedLocalDrop) -> Option<DropSpec> {
        match drop {
            ResolvedLocalDrop::Skip => None,
            ResolvedLocalDrop::Static(fid) => {
                let (fi, mi) = self.resolve_function(fid);
                Some(DropSpec::Static(self.demand_function(fi, mi)))
            }
            ResolvedLocalDrop::Dictionary(extra) => Some(DropSpec::Dictionary(extra)),
        }
    }

    /// Emits a single init-guarded `drop` operation for the obligation `(place, dropped_ty, spec)`,
    /// materializing the `Value::drop` callee (a constant for a static drop, or a dictionary load for
    /// a dictionary drop). Does nothing if the current block is already terminated.
    fn emit_drop(&mut self, span: Location, place: mir::Value, dropped_ty: Type, spec: DropSpec) {
        if self.current_block_is_terminated() {
            return;
        }
        let callee = match spec {
            DropSpec::Static(fref) => mir::Value::Function(fref),
            DropSpec::Dictionary(dictionary) => {
                let (entry_index, method_ty) =
                    self.value_method(VALUE_DROP_METHOD_INDEX, dropped_ty);
                self.context
                    .static_evidence
                    .get(&dictionary)
                    .and_then(|evidence| self.static_dictionary_entry(evidence, entry_index))
                    .and_then(|(function, hidden)| hidden.is_empty().then_some(function))
                    .map(mir::Value::Function)
                    .unwrap_or_else(|| {
                        let dictionary = self.context.evidence_bindings[&dictionary].clone();
                        self.insert(Operation::dict_entry(
                            span,
                            dictionary,
                            self.env.expect_std_trait_id(VALUE_TRAIT_NAME),
                            entry_index,
                            method_ty,
                        ))
                        .unwrap()
                    })
            }
        };
        self.insert(Operation::drop(span, place, callee, dropped_ty));
    }

    /// Builds the drop actions of the owned, non-`Skip` locals listed in `cleanup` (in declaration
    /// order).
    fn drop_actions(&mut self, cleanup: &[LocalDeclId]) -> Vec<CleanupAction> {
        let mut actions = Vec::new();
        for &local in cleanup {
            let decl = self.local_declaration(local);
            if matches!(decl.storage, LocalStorage::Accessor) {
                actions.push(CleanupAction::PendingProject(local));
                continue;
            }
            if !decl.owns_storage() {
                continue;
            }
            let drop = match decl.local_drop() {
                Some(d) => *d,
                None => continue,
            };
            let dropped_ty = decl.ty;
            if let Some(spec) = self.resolve_drop(drop) {
                let place = self.place_of_local(local);
                actions.push(CleanupAction::Drop(DropObligation {
                    place,
                    dropped_ty,
                    spec,
                }));
            }
        }
        actions
    }

    /// Pushes a new lexical scope whose drop obligations are the owned, non-`Skip` locals listed in
    /// `cleanup` (in declaration order).
    fn enter_scope(&mut self, cleanup: &[LocalDeclId]) {
        let actions = self.drop_actions(cleanup);
        self.context.scopes.push(Scope { actions, pad: None });
    }

    /// Emits a single cleanup action (a drop, or the `end_project` that runs an accessor slide). Does
    /// nothing if the current block is already terminated, mirroring `emit_drop`.
    fn emit_cleanup(&mut self, span: Location, action: CleanupAction) {
        match action {
            CleanupAction::PendingProject(_) => {}
            CleanupAction::Drop(o) => self.emit_drop(span, o.place, o.dropped_ty, o.spec),
            CleanupAction::EndProject { place, call_ty } => {
                if !self.current_block_is_terminated() {
                    let operation = Operation::end_project(span, place);
                    if call_ty.slide_may_fail() {
                        self.invoke(operation);
                    } else {
                        self.insert_infallible(operation);
                    }
                }
            }
        }
    }

    /// Pops the innermost scope, then emits its cleanup in reverse declaration order (normal scope
    /// exit). If an action raises, its error edge runs the still-pending actions from this scope,
    /// followed by the enclosing scopes, without retrying the action that already started.
    fn exit_scope(&mut self, span: Location) {
        let scope = self
            .context
            .scopes
            .pop()
            .expect("exit_scope without a matching enter_scope");
        let actions: Vec<CleanupAction> = scope.actions.into_iter().rev().collect();
        let outer = if self.context.effects_unsafe_scope_depth.is_none()
            && actions.iter().any(CleanupAction::is_source_fallible)
        {
            self.innermost_pad(span)
        } else {
            None
        };
        self.emit_inline_cleanup_actions(span, actions, outer);
    }

    /// Returns the lowering targets of the enclosing loop labelled `label`.
    fn loop_frame(&self, label: LoopId) -> LoopFrame {
        self.context
            .loops
            .get(&label)
            .expect("break/continue targets a loop not in scope")
            .clone()
    }

    /// Emits the drops of every scope above `to_depth` (innermost first), for a control transfer
    /// that unwinds out to the scope at depth `to_depth`.
    ///
    /// The scopes are left on the stack: the block becomes terminated by the transfer's following
    /// terminator, so the skipped `exit_scope` calls become no-ops on the dead edge.
    fn emit_unwind_drops(&mut self, span: Location, to_depth: usize) {
        debug_assert!(matches!(
            self.context.cleanup_unwind_target,
            CleanupUnwindTarget::CurrentScope
        ));
        let effects_unsafe_scope_depth = self.context.effects_unsafe_scope_depth;
        for depth in (to_depth..self.context.scopes.len()).rev() {
            // A scope opened before the enclosing `effects_unsafe` block keeps its error edges.
            if effects_unsafe_scope_depth.is_some_and(|block_depth| depth < block_depth) {
                self.context.effects_unsafe_scope_depth = None;
            }
            let actions: Vec<CleanupAction> = self.context.scopes[depth]
                .actions
                .iter()
                .rev()
                .cloned()
                .collect();
            let outer = if self.context.effects_unsafe_scope_depth.is_none()
                && actions.iter().any(CleanupAction::is_source_fallible)
            {
                self.context.scopes[..depth]
                    .iter()
                    .rposition(|scope| !scope.actions.is_empty())
                    .map(|outer_depth| self.allocate_pad(outer_depth, span))
            } else {
                None
            };
            self.emit_inline_cleanup_actions(span, actions, outer);
        }
        self.context.effects_unsafe_scope_depth = effects_unsafe_scope_depth;
    }

    /// Emits cleanup performed by a normal scope exit or control transfer.
    ///
    /// A source failure from one action becomes the primary failure. Its error edge enters a pad
    /// containing only the actions that have not started yet, then continues through `outer`.
    /// Cleanup inside that pad is already unwinding, so another source failure poisons execution.
    fn emit_inline_cleanup_actions(
        &mut self,
        span: Location,
        actions: Vec<CleanupAction>,
        outer: Option<BlockId>,
    ) {
        for (index, action) in actions.iter().cloned().enumerate() {
            // Within `effects_unsafe`, a failing action is an effect violation: no pad.
            if action.is_source_fallible() && self.context.effects_unsafe_scope_depth.is_none() {
                let remaining = actions[index + 1..].to_vec();
                let error_target = if remaining.is_empty() {
                    outer
                } else {
                    Some(self.allocate_actions_pad(remaining, outer, span))
                };
                self.context.cleanup_unwind_target = match error_target {
                    Some(target) => CleanupUnwindTarget::Pad(target),
                    None => CleanupUnwindTarget::PropagateWithoutPad,
                };
            }
            self.emit_cleanup(span, action);
        }
        self.context.cleanup_unwind_target = CleanupUnwindTarget::CurrentScope;
    }

    /// Emits the drops of *all* enclosing scopes, innermost first (the unwinding performed by a
    /// `return`).
    fn emit_return_drops(&mut self, span: Location) {
        self.emit_unwind_drops(span, 0);
    }

    /// Allocates (or returns the cached) cleanup pad the current exceptional edge should unwind to,
    /// plus the outer pads it chains to. The pad blocks are created empty here and recorded in
    /// `pending_pads`; their bodies are emitted at function finalization (see `fill_pending_pads`).
    /// Returns `None` when no enclosing scope has drop
    /// obligations — the frame has nothing to clean up, so the source failure propagates
    /// straight to the caller.
    fn innermost_pad(&mut self, span: Location) -> Option<BlockId> {
        let depth = self
            .context
            .scopes
            .iter()
            .rposition(|scope| !scope.actions.is_empty())?;
        Some(self.allocate_pad(depth, span))
    }

    /// Allocates the cleanup pad block for the scope at `depth` (memoized on the scope), recursively
    /// allocating the chain of enclosing pads, and records each in `pending_pads` for later filling.
    /// If cleanup completes, the chained pads, innermost first, drop every live frame local exactly
    /// once on the error path — mirroring the inline unwinding
    /// `emit_unwind_drops`/`emit_return_drops` perform for `break`/`return`, but reached via an
    /// explicit source-error edge.
    fn allocate_pad(&mut self, depth: usize, span: Location) -> BlockId {
        if let Some(pad) = self.context.scopes[depth].pad {
            return pad;
        }
        let pad = self.context.function.add_block();
        // Record the pad on its scope before recursing, so the (strictly outward) chain is memoized
        // against re-entry.
        self.context.scopes[depth].pad = Some(pad);

        // The pad of the nearest enclosing scope with obligations, if any.
        let outer = self.context.scopes[..depth]
            .iter()
            .rposition(|scope| !scope.actions.is_empty())
            .map(|outer_depth| self.allocate_pad(outer_depth, span));

        // Capture this scope's actions (reversed: last-declared runs first) while the scope is still
        // live; the body is emitted later by `fill_pending_pads`.
        let actions: Vec<CleanupAction> = self.context.scopes[depth]
            .actions
            .iter()
            .rev()
            .cloned()
            .collect();
        self.context.pending_pads.push(PendingPad {
            block: pad,
            actions,
            outer,
            span,
        });
        pad
    }

    /// Allocates an uncached pad for the pending suffix of an inline cleanup sequence.
    ///
    /// Unlike [`allocate_pad`](Self::allocate_pad), `actions` deliberately excludes the cleanup
    /// action whose primary failure enters this pad, so that action cannot be retried.
    fn allocate_actions_pad(
        &mut self,
        actions: Vec<CleanupAction>,
        outer: Option<BlockId>,
        span: Location,
    ) -> BlockId {
        debug_assert!(!actions.is_empty());
        let block = self.context.function.add_block();
        self.context.pending_pads.push(PendingPad {
            block,
            actions,
            outer,
            span,
        });
        block
    }

    /// Fills all deferred cleanup blocks at function finalization. A block runs its cleanup, then
    /// branches to its enclosing cleanup or terminates with `propagate_error`. A source-fallible
    /// cleanup action uses `failure_during_cleanup` as its error successor: a second source failure
    /// poisons the executor instead of starting a replacement unwind.
    fn fill_pending_pads(&mut self) {
        let pads = mem::take(&mut self.context.pending_pads);
        for pad in pads {
            self.context.point = InsertionPoint::End(pad.block);
            debug_assert!(matches!(
                self.context.cleanup_unwind_target,
                CleanupUnwindTarget::CurrentScope
            ));
            self.context.cleanup_unwind_target = CleanupUnwindTarget::FailureDuringCleanup;
            for action in pad.actions {
                self.emit_cleanup(pad.span, action);
            }
            self.context.cleanup_unwind_target = CleanupUnwindTarget::CurrentScope;
            match pad.outer {
                Some(outer_pad) => self.terminate(Terminator::goto(pad.span, outer_pad)),
                None => self.terminate(self.failure_exit(pad.span)),
            };
        }
    }

    /// Emits a call using its retained instantiated call-site type. A source-fallible call becomes
    /// an `invoke` with explicit normal and source-error successors, even when the error successor
    /// merely propagates. A proven source-infallible call remains an ordinary operation. Sandbox
    /// violations bypass both successors.
    ///
    /// A call carrying its result as a value (see [`accepts_value_result`]) is given no result
    /// place and returns the register it defines.
    fn emit_call(
        &mut self,
        span: Location,
        callee: mir::Value,
        arguments: Vec<mir::Value>,
        ty: &CallImplType,
        instantiation: Option<Instantiation>,
    ) -> Option<mir::Value> {
        let mut ty = ty.clone();
        let result_transport = call_result_transport(&ty, &self.env);
        if result_transport == ResultTransport::NoValue {
            ty.result_convention = CallResultConvention::NoValue;
        }
        let call = Operation::instantiated_call(span, callee, arguments, ty, instantiation);
        if result_transport == ResultTransport::Value {
            self.insert(call.with_value_result())
        } else {
            self.insert(call)
        }
    }

    /// The instantiation to record on a call, from the HIR call node's data.
    ///
    /// `None` when the callee is not generic, which is the common case and what keeps the operand
    /// off most operations. See `doc/generic-instantiation.md`.
    fn instantiation_of(inst_data: &hir::FnInstData) -> Option<Instantiation> {
        if inst_data.ty_args.is_empty() && inst_data.eff_args.is_empty() {
            return None;
        }
        Some(Instantiation {
            ty_args: inst_data.ty_args.clone(),
            eff_args: inst_data.eff_args.clone(),
        })
    }

    /// How a closure instantiates its generated lambda: the identity.
    ///
    /// A lambda is generalized together with its enclosing function and takes that function's
    /// quantifiers as its own, so the body building it, the enclosing function or another of its
    /// lambdas, names them in its own type environment. Its reference therefore records no type
    /// arguments. `None` for any other function.
    fn lambda_instantiation(&self, function: FunctionId) -> Option<Instantiation> {
        if function.module != self.env.current.module_id() {
            return None;
        }
        let module = self.env.current;
        if !Module::is_generated_lambda_name(module.get_function_name_by_id(function.function)?) {
            return None;
        }
        Instantiation::identity(
            &module
                .get_function_by_id(function.function)?
                .definition
                .ty_scheme,
        )
    }

    /// Emits a pinned sandbox guard. A violated guard leaves the MIR CFG through executor abort
    /// management, so it has neither a source-error successor nor a guest-cleanup edge.
    fn emit_runtime_check(&mut self, span: Location, call_depth: bool) {
        let check = if call_depth {
            Operation::check_call_depth(span)
        } else {
            Operation::check_fuel(span)
        };
        self.insert(check);
    }

    /// Emits a call to `callee` in value position: the result out-pointer — `destination`, or
    /// throwaway storage (allocated per `ty`'s result convention) when the call is discarded — is
    /// appended as the trailing argument and the call is emitted via
    /// [`emit_call`](Self::emit_call).
    fn emit_call_into(
        &mut self,
        node: &ENode,
        callee: mir::Value,
        mut arguments: Vec<mir::Value>,
        ty: &CallImplType,
        destination: Option<mir::Value>,
        instantiation: Option<Instantiation>,
    ) {
        let result_transport = call_result_transport(ty, &self.env);
        if result_transport == ResultTransport::NoValue {
            self.emit_call(node.span, callee, arguments, ty, instantiation);
            if let Some(destination) = destination {
                let value = self.zero_sized_constant(ty.fn_ty.ret);
                self.store(node.span, value, destination);
            }
            return;
        }
        if result_transport == ResultTransport::Value {
            let value = self
                .emit_call(node.span, callee, arguments, ty, instantiation)
                .expect("a value call defines its result");
            if let Some(destination) = destination {
                self.store(node.span, value, destination);
            }
            return;
        }
        arguments.push(destination.unwrap_or_else(|| self.allocate_result(node, ty)));
        self.emit_call(node.span, callee, arguments, ty, instantiation);
    }

    /// Emits a call to `callee` in place position: the result storage is allocated per `ty`'s
    /// result convention, appended as the trailing out-pointer argument, and the call is emitted
    /// via [`emit_call`](Self::emit_call). Returns the place of the result: the storage itself for
    /// a value-returning callee, or the loaded place pointer for a place-returning one.
    fn emit_call_as_place(
        &mut self,
        node: &ENode,
        callee: mir::Value,
        mut arguments: Vec<mir::Value>,
        ty: &CallImplType,
        instantiation: Option<Instantiation>,
    ) -> mir::Value {
        let result_storage = self.allocate_result(node, ty);
        let result_transport = call_result_transport(ty, &self.env);
        if result_transport == ResultTransport::NoValue {
            self.emit_call(node.span, callee, arguments, ty, instantiation);
            let value = self.zero_sized_constant(ty.fn_ty.ret);
            self.store(node.span, value, result_storage.clone());
            return result_storage;
        }
        if result_transport == ResultTransport::Value {
            let value = self
                .emit_call(node.span, callee, arguments, ty, instantiation)
                .expect("a value call defines its result");
            self.store(node.span, value, result_storage.clone());
            return result_storage;
        }
        arguments.push(result_storage.clone());
        self.emit_call(node.span, callee, arguments, ty, instantiation);
        if ty.returns_place() {
            self.insert(Operation::load(node.span, result_storage))
                .unwrap()
        } else {
            result_storage
        }
    }

    /// Products still need their construction and ownership transfers, even without transport.
    /// Unit has neither fields nor destruction obligations and needs no destination.
    fn lower_no_value_result(&mut self, node: &ENode) {
        let result_ty = self
            .env
            .current
            .get_function_by_id(self.context.source)
            .unwrap()
            .definition
            .ty_scheme
            .ty
            .ret;
        let destination = (result_ty != Type::unit()).then(|| self.return_destination());
        self.lower_value_into(node, destination);
    }

    fn zero_sized_constant(&mut self, ty: Type) -> mir::Value {
        self.immediate_constant(
            ty,
            zero_sized_result(ty, &self.env).expect("eligible zero-sized result"),
        )
    }

    /// Allocates frame storage for every
    /// [`LocalStorage::Owned`](crate::module::function::LocalStorage::Owned) local of the lowered function and
    /// binds it to its `alloca` place.
    ///
    /// Arguments, including a lowered closure's captured-environment slots, are `NonOwning` and keep
    /// their parameter binding, so locals already bound (the runtime arguments) are skipped here.
    /// Non-owning, non-argument locals (aliases) are bound to their initializer's place when their
    /// `StoreLocal` is lowered.
    ///
    /// A mutable owned scalar local is tracked as a value (see `variables`) unless it is one of
    /// `place_locals`.
    fn allocate_owned_locals(&mut self, place_locals: &FxHashSet<LocalDeclId>) {
        let f = self
            .env
            .current
            .get_function_by_id(self.context.source)
            .unwrap();
        let mut owned = Vec::new();
        for (id, l) in f.locals.iter_enumerated() {
            if !l.owns_storage()
                || self.context.locals.contains_key(&id)
                || self.context.value_locals.contains_key(&id)
            {
                continue;
            }
            if is_scalar_value_type(l.ty, &self.env)
                && matches!(l.clone, None | Some(ResolvedLocalClone::TrivialCopy))
            {
                if l.mut_ty == MutType::constant() {
                    self.context.deferred_locals.insert(id);
                    continue;
                }
                if !place_locals.contains(&id) {
                    self.context.variables.declare(id);
                    continue;
                }
            }
            owned.push((id, l.ty));
        }
        for (id, ty) in owned {
            let place = self.alloca_storage(self.context.span, ty);
            self.context.locals.insert(id, place);
        }
    }

    /// Returns the `Value` dictionary parameter (a place) witnessing the run-time layout of `ty`, if any.
    fn value_dictionary(&self, ty: Type) -> Option<mir::Value> {
        self.context
            .value_witnesses
            .iter()
            .find(|(t, _)| *t == ty)
            .map(|(_, w)| w.clone())
    }

    /// Returns whether `ty` has a statically known run-time layout, so that storage for it may be
    /// allocated with a plain `alloca` and a value of that type moved with direct `load`/`store`.
    ///
    /// A `Native` type such as `array<A>` (`[A]`) is statically sized even when generic: its
    /// representation is a fixed-layout struct whose size is independent of its type arguments. Only
    /// a value *of* a bare type variable — or an aggregate embedding one directly — has a layout that
    /// depends on a run-time witness (see [`type_has_static_layout`]).
    fn is_statically_sized(&mut self, ty: Type) -> bool {
        if let Some(is_static) = self.context.static_layouts.get(&ty) {
            return *is_static;
        }
        let is_static = type_has_static_layout(ty, self.context.span, &self.env);
        self.context.static_layouts.insert(ty, is_static);
        is_static
    }

    /// Returns `Value<ty>` when physical layout of `ty` depends on run-time evidence.
    fn dynamic_layout_witness(&mut self, ty: Type) -> Option<mir::Value> {
        if self.is_statically_sized(ty) {
            return None;
        }
        Some(self.value_dictionary(ty).unwrap_or_else(|| {
            panic!(
                "no Value dictionary witnesses the layout of generic type {}; available witnesses: {:?}",
                self.show(ty),
                self.context
                    .value_witnesses
                    .iter()
                    .map(|(ty, _)| self.show(*ty).to_string())
                    .collect::<Vec<_>>()
            )
        }))
    }

    /// Return the direct member-layout dictionaries needed to compute a product field offset.
    fn product_layout_witnesses(
        &self,
        aggregate_ty: Type,
        span: Location,
    ) -> Vec<(Type, mir::Value)> {
        dynamic_product_member_layouts(aggregate_ty, span, &self.env)
            .into_iter()
            .map(|member_ty| {
                let witness = self.value_dictionary(member_ty).unwrap_or_else(|| {
                    panic!(
                        "no Value dictionary witnesses member layout {} of aggregate {}",
                        self.show(member_ty),
                        self.show(aggregate_ty),
                    )
                });
                (member_ty, witness)
            })
            .collect()
    }

    fn product_subfield(
        &mut self,
        span: Location,
        source: mir::Value,
        index: mir::Value,
        field_ty: Type,
        aggregate_ty: Type,
    ) -> Operation {
        let witnesses = self.product_layout_witnesses(aggregate_ty, span);
        Operation::product_subfield(span, source, index, field_ty, aggregate_ty, witnesses)
    }

    /// Inserts an allocation of storage for an instance of `ty` and returns its address.
    ///
    /// Statically sized storage is allocated directly; storage whose size depends on a generic type
    /// variable carries the `Value` dictionary witnessing its run-time layout as operand.
    fn alloca_storage(&mut self, span: Location, ty: Type) -> mir::Value {
        if self.is_statically_sized(ty) {
            self.insert(Operation::alloca(span, ty)).unwrap()
        } else {
            let witness = self.value_dictionary(ty).unwrap_or_else(|| {
                panic!(
                    "no Value dictionary witnesses the layout of generic storage of type {}",
                    self.show(ty)
                )
            });
            self.insert(Operation::alloca_dynamic(span, ty, witness))
                .unwrap()
        }
    }

    /// Asserts that `ty` has a statically known layout, so that a value of that type may be moved
    /// with direct `load`/`store` operations.
    ///
    /// A value whose size depends on a bare type variable has no static layout: it must be allocated
    /// with `alloca_dynamic` and moved through its `Value` dictionary witness
    /// (`Value::clone`/`Value::drop`), never with direct `load`/`store`.
    fn assert_statically_sized(&mut self, ty: Type) {
        assert!(
            self.is_statically_sized(ty),
            "attempted direct load/store of a generic value of type {}; generic values must be moved through their Value dictionary witness",
            self.show(ty)
        );
    }

    /// Returns the declaration for `l` within the currently-lowered function.
    fn local_declaration(&self, l: LocalDeclId) -> &module::ELocalDecl {
        &self
            .env
            .current
            .get_function_by_id(self.context.source)
            .unwrap()
            .locals[l]
    }

    /// Returns the place (a pointer MIR value) backing the local `l`.
    ///
    /// Every local is bound to a place: an incoming by-pointer parameter, an `Owned` `alloca`, a
    /// non-owned alias, or, for a local bound to a value (see `value_locals`), a local of its own.
    /// That local is created the first time the body needs the place, and the value is stored into
    /// it where it is defined: right after the operation defining a register, or at the start of
    /// the entry block for a parameter or a constant. A body reading such a local only as a value
    /// has no storage for it.
    ///
    /// A tracked mutable local (see `variables`) is accessed through its place from now on: each
    /// block holding a value its storage does not hold yet writes it there first.
    fn place_of_local(&mut self, l: LocalDeclId) -> mir::Value {
        let l = self.aliased_local(l);
        if self.context.variables.is_declared(l) {
            let span = self.context.span;
            let place = self.variable_storage(l);
            for (block, value) in self.context.variables.demote(l) {
                self.context
                    .function
                    .append_operation(block, Operation::store(span, value, place.clone()));
            }
            return place;
        }
        if let Some(place) = self.context.locals.get(&l) {
            return place.clone();
        }
        let span = self.context.span;
        let ty = self.local_declaration(l).ty;
        let entry = BlockId::from_index(0);
        let value = self.context.value_locals.get(&l).cloned();
        assert!(
            value.is_some() || self.context.deferred_locals.contains(&l),
            "local must be bound in the current frame"
        );
        let function = &mut self.context.function;
        let place = function
            .prepend_operation(entry, Operation::alloca(span, ty))
            .expect("an alloca defines its place");
        match value {
            Some(mir::Value::Register(register)) => {
                function.insert_operation_after(
                    register,
                    Operation::store(span, mir::Value::Register(register), place.clone()),
                );
            }
            Some(value) => {
                function.insert_operation(entry, 1, Operation::store(span, value, place.clone()));
            }
            // Its storage is needed before its initialization, which then stores into it.
            None => {}
        }
        self.context.locals.insert(l, place.clone());
        place
    }

    /// Writes `value` into the mutable local `l`: its value in the current block while it is tracked,
    /// or else its storage, as when evaluating `value` needed its place.
    fn write_variable(&mut self, span: Location, l: LocalDeclId, value: mir::Value) {
        if self.context.variables.is_declared(l) {
            let InsertionPoint::End(block) = self.context.point;
            self.context.variables.write(l, block, value);
        } else {
            let place = self.place_of_local(l);
            self.store(span, value, place);
        }
    }

    /// The local that `l` stands for: itself, or the local it is bound to (see `local_aliases`).
    fn aliased_local(&self, l: LocalDeclId) -> LocalDeclId {
        self.context.local_aliases.get(&l).copied().unwrap_or(l)
    }

    /// The value the tracked mutable local `l` holds in the current block, if it holds one there.
    fn tracked_value(&self, l: LocalDeclId) -> Option<mir::Value> {
        let InsertionPoint::End(block) = self.context.point;
        self.context.variables.read(l, block)
    }

    /// The place of the local `l` for a copy of its whole value out of it. A tracked local with no
    /// value in the current block is copied from its storage, which holds its value there, and stays
    /// tracked.
    fn copied_place_of_local(&mut self, l: LocalDeclId) -> mir::Value {
        if self.context.variables.is_declared(l) {
            self.variable_storage(l)
        } else {
            self.place_of_local(l)
        }
    }

    /// The storage of the tracked mutable local `l`, created in the entry block on first need.
    fn variable_storage(&mut self, l: LocalDeclId) -> mir::Value {
        if let Some(place) = self.context.locals.get(&l) {
            return place.clone();
        }
        let ty = self.local_declaration(l).ty;
        let place = self
            .context
            .function
            .prepend_operation(
                BlockId::from_index(0),
                Operation::alloca(self.context.span, ty),
            )
            .expect("an alloca defines its place");
        self.context.locals.insert(l, place.clone());
        place
    }

    /// Writes into storage the values of tracked mutable locals that the current block's successors
    /// read there, before the block is terminated by `terminator`. A block leaving the function
    /// writes none: its values are dead.
    fn end_block_values(&mut self, terminator: &Terminator) {
        let InsertionPoint::End(block) = self.context.point;
        let values = self.context.variables.end_block(block);
        if terminator.successors().next().is_none() {
            return;
        }
        for (local, value) in values {
            let place = self.variable_storage(local);
            self.context
                .function
                .append_operation(block, Operation::store(terminator.span, value, place));
        }
    }

    /// Lowers an aggregate (tuple or record) into `destination` by projecting each field of the
    /// destination place and lowering the corresponding node into it.
    ///
    /// With no destination the aggregate is built for effects only (e.g. a tuple/record literal in
    /// non-tail statement position): it is materialized into a throwaway temporary so each field's
    /// side effects are still lowered. The temporary's own drop, if any, is emitted by the
    /// enclosing block's cleanup scope.
    fn lower_aggregate_into(
        &mut self,
        node: &ENode,
        fields: &[hir::ENodeId],
        destination: Option<mir::Value>,
    ) {
        let d = destination.unwrap_or_else(|| self.alloca_storage(node.span, node.ty));
        if fields.is_empty() {
            // A zero-field aggregate (an empty `struct`/record) has no field store to mark its
            // storage live, so the interpreter could not tell a constructed value from
            // uninitialized storage (both have an empty run-time shape) and would skip its
            // `Value::drop`. Store an empty-tuple literal explicitly — mirroring the HIR
            // interpreter's `build record {}`, which yields and stores a live empty aggregate.
            let empty = self.immediate_constant(node.ty, LiteralValue::new_tuple(vec![]));
            self.store(node.span, empty, d);
            return;
        }
        // A field is storage of its type in the aggregate, which the value it takes may only be
        // a subtype of: a subscript whose members are caller-rooted places in a field of
        // yielded ones.
        let member_tys = product_member_types(node.ty, &self.env);
        for (i, n) in fields.iter().enumerate() {
            let field = &self.hir_arena[*n];
            let index = self.int_constant(i as isize);
            let field_ty = member_tys
                .as_ref()
                .and_then(|tys| tys.get(i).copied())
                .unwrap_or(field.ty);
            let projection = self.product_subfield(field.span, d.clone(), index, field_ty, node.ty);
            let f = self.insert(projection).unwrap();
            self.lower_value_into(field, Some(f));
        }
    }

    /// Lowers an array literal `[e0, e1, …]` into `destination`.
    ///
    /// Mirrors the interpreter's `array_value_from_vec` (`std::array_type`): an `array<A>` is the
    /// record `{ capacity, data, len, start }` whose `data` is a heap `Buffer<A>`. For a statically
    /// `TrivialCopy` element type, `build_array` keeps that construction explicit in MIR so
    /// dataflow can retain the aggregate value. Other element types use the same std primitives the
    /// `.fer` array methods use: `buffer_with_capacity` allocates the backing storage, and each
    /// element is lowered in place into the slot yielded by `buffer_slot` (no temporary, no copy).
    fn lower_array_into(
        &mut self,
        node: &ENode,
        ids: &[hir::ENodeId],
        destination: Option<mir::Value>,
    ) {
        // With no destination the array is built for effects only (e.g. a literal in non-tail
        // statement position): it is materialized into a throwaway temporary so each element's side
        // effects are still lowered. The temporary's own drop, if any, is emitted by the enclosing
        // block's cleanup scope.
        let dest = destination.unwrap_or_else(|| self.alloca_storage(node.span, node.ty));
        let span = node.span;
        let len = ids.len();

        // Resolve the array record's instantiated shape so its fields are addressed by their
        // normalized (name-sorted) positions instead of a hard-coded layout. The named type and
        // the field list are cloned out of their type-universe read guards before any operation
        // is emitted: interning a new type takes a write lock, which would deadlock against a still
        // held read guard.
        let named = node
            .ty
            .data()
            .as_named()
            .cloned()
            .expect("an array literal must have a named array type");
        let element_ty = named.params[0];

        // `build_array` reads each operand by representation copy. That needs no `Value<A>`
        // dictionary exactly when A is statically `TrivialCopy`; for an unresolved or resource
        // element type, retain the in-place path below. Each expression is lowered left-to-right
        // to a place before the constructor runs, preserving source evaluation order.
        if concrete_type_is_trivial_copy(element_ty, &self.env) {
            let elements = ids
                .iter()
                .map(|id| self.lower_as_place(&self.hir_arena[*id]))
                .collect::<Vec<_>>();
            self.insert(Operation::build_array(span, element_ty, elements, dest));
            return;
        }

        let shape = named.instantiated_shape(&self.env);
        let fields = shape
            .data()
            .as_record()
            .cloned()
            .expect("the array shape must be a record");
        let field = |name: &str| {
            fields
                .iter()
                .position(|(n, _)| n.as_str() == name)
                .unwrap_or_else(|| panic!("the array record has no `{name}` field"))
        };
        let capacity_index = field("capacity");
        let data_index = field("data");
        let len_index = field("len");
        let start_index = field("start");

        // Allocate the backing buffer straight into the record's `data` field, i.e.
        // `data = buffer_with_capacity(N)` (the returned `Buffer<A>` is written through the call's
        // out-pointer).
        let data_index_value = self.int_constant(data_index as isize);
        let data_projection = self.product_subfield(
            span,
            dest.clone(),
            data_index_value,
            fields[data_index].1,
            node.ty,
        );
        let data_place = self.insert(data_projection).unwrap();
        let with_capacity = mir::Value::Function(self.demand_std_function("buffer_with_capacity"));
        let capacity_arg = self.int_constant(len as isize);
        // An empty Buffer allocates no backing storage, so its element layout is unobserved. Avoid
        // demanding a synthesized witness for composite generic element types solely to construct
        // `[]`; later growth goes through `array_reserve_back`, which passes its `Value<A>`
        // layout evidence normally.
        let (element_size, element_align) = if len == 0 {
            (self.int_constant(0), self.int_constant(1))
        } else {
            self.value_layout_arguments(span, element_ty)
        };
        self.insert(Operation::call(
            span,
            with_capacity,
            [
                capacity_arg,
                element_size.clone(),
                element_align,
                data_place.clone(),
            ],
            CallImplType::value(FnType::new_by_val(
                [int_type(), int_type(), int_type()],
                fields[data_index].1,
                no_effects(),
            )),
        ));

        // Fill each slot in place: `buffer_slot(data, i)` yields the slot's place (an
        // `AddressorPlace` return), into which element `i` is lowered directly.
        if len > 0 {
            let buffer_slot =
                mir::Value::Function(self.demand_std_subscript_mut_member("buffer_slot"));
            for (i, id) in ids.iter().enumerate() {
                let index_arg = self.int_constant(i as isize);
                let slot_out = self
                    .insert(Operation::alloca_place(span, element_ty))
                    .unwrap();
                self.insert(Operation::call(
                    span,
                    buffer_slot.clone(),
                    [
                        data_place.clone(),
                        index_arg,
                        element_size.clone(),
                        slot_out.clone(),
                    ],
                    CallImplType::new(
                        FnType::new_mut_resolved(
                            [
                                (fields[data_index].1, true),
                                (int_type(), false),
                                (int_type(), false),
                            ],
                            element_ty,
                            no_effects(),
                        ),
                        CallResultConvention::ADDRESSOR_PLACE,
                    ),
                ));
                let slot = self.insert(Operation::load(span, slot_out)).unwrap();
                self.lower_value_into(&self.hir_arena[*id], Some(slot));
            }
        }

        // Store the scalar header fields: a freshly built array is contiguous and full, so
        // `capacity == len == N` and `start == 0`.
        self.store_int_field(
            span,
            &dest,
            capacity_index,
            fields[capacity_index].1,
            node.ty,
            len as isize,
        );
        self.store_int_field(
            span,
            &dest,
            len_index,
            fields[len_index].1,
            node.ty,
            len as isize,
        );
        self.store_int_field(span, &dest, start_index, fields[start_index].1, node.ty, 0);
    }

    /// Returns the `FunctionId` of the std-library function named `name`. Used to synthesize
    /// calls to std primitives (e.g. the private `buffer_*` operations) that the lowered source
    /// need not itself import.
    fn demand_std_function(&self, name: &str) -> FunctionId {
        let std_module = self
            .env
            .module_by_id(STD_MODULE_ID)
            .expect("std module is unavailable during MIR lowering");
        let id = std_module
            .get_local_function_id(Ustr::from(name))
            .unwrap_or_else(|| panic!("std function `{name}` not found"));
        self.demand_function(id, STD_MODULE_ID)
    }

    /// Returns the `FunctionId` of the mutable member of the std-library addressor
    /// subscript named `name`. Used to synthesize slot-place calls (e.g. `buffer_slot`), which are
    /// registered as subscripts rather than plain functions.
    fn demand_std_subscript_mut_member(&self, name: &str) -> FunctionId {
        let std_module = self
            .env
            .module_by_id(STD_MODULE_ID)
            .expect("std module is unavailable during MIR lowering");
        let subscript = std_module
            .get_subscript(Ustr::from(name))
            .unwrap_or_else(|| panic!("std subscript `{name}` not found"));
        let member = subscript
            .mut_member
            .as_ref()
            .unwrap_or_else(|| panic!("std subscript `{name}` has no mut member"));
        self.demand_function(member.function, STD_MODULE_ID)
    }

    /// Materializes the physical `Value` layout arguments used by Buffer operations.
    ///
    /// Concrete layouts become ordinary integer constants. A generic element type obtains the
    /// same values by calling the `SIZE` and `ALIGN` getters in its forwarded `Value` dictionary.
    fn value_layout_arguments(&mut self, span: Location, ty: Type) -> (mir::Value, mir::Value) {
        if self.is_statically_sized(ty) {
            let [size, align] = value_layout_associated_const_values(ty, span, &self.env)
                .expect("a statically sized type must have a resolvable Value layout");
            return (self.int_constant(size), self.int_constant(align));
        }

        let dictionary = self.value_dictionary(ty).unwrap_or_else(|| {
            panic!(
                "no Value dictionary witnesses the layout of generic Buffer elements of type {}",
                self.show(ty)
            )
        });
        (
            self.value_layout_argument_via_dictionary(
                span,
                dictionary.clone(),
                VALUE_SIZE_ASSOC_CONST_INDEX,
            ),
            self.value_layout_argument_via_dictionary(
                span,
                dictionary,
                VALUE_ALIGN_ASSOC_CONST_INDEX,
            ),
        )
    }

    /// Calls one zero-argument `Value` associated-constant getter through `dictionary` and returns
    /// its `int` result.
    fn value_layout_argument_via_dictionary(
        &mut self,
        span: Location,
        dictionary: mir::Value,
        associated_const_index: TraitAssociatedConstIndex,
    ) -> mir::Value {
        let (entry_index, getter_fn_ty) =
            value_layout_getter_entry(&self.env, associated_const_index);
        let getter_place = self
            .insert(Operation::dict_entry(
                span,
                dictionary,
                self.env.expect_std_trait_id(VALUE_TRAIT_NAME),
                entry_index,
                Type::function_type(getter_fn_ty.clone()),
            ))
            .unwrap();
        self.emit_call(
            span,
            getter_place,
            Vec::new(),
            &CallImplType::value(getter_fn_ty),
            None,
        )
        .expect("a getter returns its `int` as a value")
    }

    /// Interns a typed Ferlium `int` in the function-local constant pool.
    fn int_constant(&mut self, value: isize) -> mir::Value {
        self.immediate_constant(int_type(), LiteralValue::new_native(value))
    }

    /// Stores the integer constant `value` into the `index`-th field (of type `ty`) of the record
    /// at `dest`.
    fn store_int_field(
        &mut self,
        span: Location,
        dest: &mir::Value,
        index: usize,
        ty: Type,
        aggregate_ty: Type,
        value: isize,
    ) {
        let index = self.int_constant(index as isize);
        let projection = self.product_subfield(span, dest.clone(), index, ty, aggregate_ty);
        let place = self.insert(projection).unwrap();
        let value = self.int_constant(value);
        self.insert(Operation::store(span, value, place));
    }

    /// Returns whether lowering `node` as a place yields an existing (aliased) place rather than
    /// materializing the value into a fresh temporary.
    ///
    /// This mirrors the place-producing arms of [`lower_as_place`](Self::lower_as_place): locals,
    /// dictionaries, projections, and `with`-place bindings are always places; a call is a place
    /// only when it returns one (`returns_place`); a block forwards to its tail. It is used to
    /// decide whether a block in place position must forward to its tail's place (to preserve place
    /// identity) instead of being materialized into a temporary.
    fn node_yields_place(&self, node: &ENode) -> bool {
        use hir::NodeKind as K;
        match &node.kind {
            K::LoadLocal(_)
            | K::LoadDictionary(_)
            | K::Project(_)
            | K::GetDictionaryFunction(_)
            | K::WithPlace(_) => true,
            K::FunctionApply(n) => n.ty.returns_place(),
            K::StaticApply(n) => n.ty.returns_place(),
            K::SubscriptApply(n) => n.ty.returns_place(),
            K::CallDictionaryFunction(n) => n.ty.returns_place(),
            // A non-trivial clone consumed as a place is elided in favor of its source's place
            // (mirroring `try_eval_node_as_place`): the consumer — a store-with-clone or an
            // enclosing clone — performs the single copy itself.
            K::CloneValue(n) => {
                matches!(
                    n.clone,
                    ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_)
                ) && self.node_yields_place(&self.hir_arena[n.source])
            }
            K::Block(n) => n
                .body
                .last()
                .is_some_and(|t| self.node_yields_place(&self.hir_arena[*t])),
            // Elaboration leaves a place as the body of an accessor that yields only if it is
            // not within what the accessor yields: such a place passes through. A clone of the
            // yielded value is not one, whatever its source.
            K::WithYielded(n) => elaborated_node_is_place_reference(self.hir_arena, n.body),
            _ => false,
        }
    }

    /// Lowers `node` as a place.
    ///
    /// If possible, lowers directly as a place, otherwise lowers a value into stack storage,
    /// returning its address.
    fn lower_as_place(&mut self, node: &ENode) -> mir::Value {
        use hir::NodeKind as K;
        match &node.kind {
            K::LoadLocal(n) => self.place_of_local(n.id),

            K::LoadDictionary(n) => {
                // A dictionary parameter is already a place.
                self.context.evidence_bindings[&n.extra_parameter].clone()
            }

            K::CloneValue(n)
                if matches!(
                    n.clone,
                    ResolvedLocalClone::Static(_) | ResolvedLocalClone::Dictionary(_)
                ) && self.node_yields_place(&self.hir_arena[n.source]) =>
            {
                // A non-trivial clone consumed as a place: forward the source's place, eliding
                // this clone (mirroring `try_eval_node_as_place`'s `CloneValue` arm). The
                // consumer — a store-with-clone or an enclosing clone — performs the single copy.
                self.lower_as_place(&self.hir_arena[n.source])
            }

            K::Project(n) => {
                let base_node = &self.hir_arena[n.value];
                debug_assert!(
                    !is_known_variant_type(base_node.ty, &self.env) || n.variant_payload,
                    "a projection from the known variant type {} was not marked as a variant payload",
                    self.show(base_node.ty)
                );
                debug_assert!(
                    !n.variant_payload || n.index.as_index() == 0,
                    "a variant payload projection must use physical projection index zero"
                );
                // A projection whose base is a dictionary extracts a dictionary entry (a method or
                // associated const — `TraitDictionaryEntry` has no nested-dictionary variant, so a
                // dictionary base is always a `GetDictionary`/`LoadDictionary` node). It lowers to
                // the symbolic `dict_entry`, not a tuple `project`: a forwarded dictionary is an
                // interned id, not a place to index into. A non-dictionary base (a tuple/record
                // place) keeps the ordinary `project`.
                if matches!(
                    base_node.kind,
                    hir::NodeKind::GetDictionary(_) | hir::NodeKind::LoadDictionary(_)
                ) {
                    let dict = self.lower_dictionary_operand(base_node);
                    self.insert(Operation::dict_entry(
                        node.span,
                        dict,
                        self.dictionary_trait(base_node),
                        TraitDictionaryEntryIndex::from_index(n.index.as_index()),
                        node.ty,
                    ))
                    .unwrap()
                } else {
                    let base = self.lower_as_place(base_node);
                    let index = self.int_constant(n.index.as_index() as isize);
                    let operation = if n.variant_payload {
                        Operation::variant_payload(
                            node.span,
                            base,
                            index,
                            node.ty,
                            self.dynamic_layout_witness(node.ty),
                        )
                    } else {
                        self.product_subfield(node.span, base, index, node.ty, base_node.ty)
                    };
                    self.insert(operation).unwrap()
                }
            }

            K::FunctionApply(_)
            | K::StaticApply(_)
            | K::SubscriptApply(_)
            | K::CallDictionaryFunction(_) => {
                let (callee, arguments, ty, instantiation) = self
                    .lower_call_parts(node)
                    .expect("an application is a call");
                self.emit_call_as_place(node, callee, arguments, &ty, instantiation)
            }

            K::GetDictionaryFunction(n) => {
                // A trait function taken as a first-class value through a (generic) dictionary: the
                // symbolic analog of projecting the function out of the witness table. `dict_entry`
                // yields the place of the bare function value, which the consumer reads
                // by reference at the call — exactly like a `project`ed method slot.
                let dictionary = self.lower_dictionary_operand(&self.hir_arena[n.dictionary]);
                self.insert(Operation::dict_entry(
                    node.span,
                    dictionary,
                    self.dictionary_trait(&self.hir_arena[n.dictionary]),
                    n.entry_index,
                    node.ty,
                ))
                .unwrap()
            }

            K::WithPlace(n) => {
                // An addressor subscript site: bind the accessor's place, then the body (a
                // `LoadLocal` of the binding, possibly projected) is itself a place.
                self.bind_local_to_place(n.binding, n.place);
                self.lower_as_place(&self.hir_arena[n.body])
            }

            K::Block(n) if self.node_yields_place(node) => {
                // A block in place position whose tail is itself a place (e.g., an addressor body
                // ending in `return effects_unsafe { buffer_slot(..) }`) is *that* place: open the
                // block's scope, lower the leading statements for their effects, then alias the
                // tail's place. Forwarding to the tail rather than materializing the block into a
                // temporary preserves place identity (the addressor must yield the real slot, not a
                // copy) and avoids allocating storage for a generic block type, which has no `Value`
                // layout witness. A value-tailed block does not match this guard and falls through
                // to the default arm, which materializes it into a temporary as before.
                let effects_unsafe = self.begin_effects_unsafe(n.effects_unsafe);
                let cleanup = n.cleanup.clone();
                self.enter_scope(&cleanup);
                let (tail, init) = n
                    .body
                    .split_last()
                    .expect("node_yields_place implies a non-empty block body");
                for s in init {
                    if self.current_block_is_terminated() {
                        break;
                    }
                    self.lower_value_into(&self.hir_arena[*s], None);
                }
                let place = if self.current_block_is_terminated() {
                    // Dead code: a leading statement terminated the block, so the tail place is
                    // unreachable. Return an arbitrary valid place (the return out-pointer) that is
                    // never consumed.
                    self.return_destination()
                } else {
                    self.lower_as_place(&self.hir_arena[*tail])
                };
                self.exit_scope(node.span);
                self.end_effects_unsafe(effects_unsafe);
                place
            }

            K::WithYielded(n) if self.node_yields_place(node) => {
                // A place that passes through an accessor that yields, rooted in storage that
                // outlives it: the accessor is open while the place is formed, and its
                // `end_project` leaves the place as it is.
                self.lower_with_yielded_enter(n);
                let place = self.lower_as_place(&self.hir_arena[n.body]);
                self.exit_scope(node.span);
                place
            }

            // A value-producing node — including a `WithYielded`, whose result is a *copy* of the
            // yielded value taken while the accessor is suspended, not the (transient) yielded place
            // itself — is materialized into a temporary place.
            _ => {
                let storage = self.alloca_storage(node.span, node.ty);
                self.lower_value_into(node, Some(storage.clone()));
                storage
            }
        }
    }

    /// Lowers the *enter* half of a [`hir::WithYielded`]: runs the accessor (a `StaticApply` of the
    /// `YieldedOnce` member) to its `yield` with a `project`, binds the non-owning `binding` local to
    /// the exposed place, and opens the dedicated scope whose `end_project` runs the accessor slide on
    /// exit. The caller then lowers `n.body` and `exit_scope`s. Mirrors `eval_with_yielded`.
    fn lower_with_yielded_enter(&mut self, n: &hir::WithYielded<Elaborated>) {
        // Unwrap block accessors: lower their leading statements now and keep their cleanup
        // locals in the projection scope, so they are dropped after the accessor slide runs
        // (mirroring `eval_block_accessor_until_yield`, which pushes the block cleanup onto the
        // epilogue). As for an ordinary block, the scope holds a block's locals from its first
        // statement on, so that a statement or an argument failing before the accessor is entered
        // drops what the earlier ones initialized. Nested blocks add theirs outermost-first; the
        // scope's reverse-order exit then drops innermost-first.
        self.enter_scope(&[]);
        // An `effects_unsafe` block around the accessor covers it until it yields; its slide runs
        // in the projection scope, after the block. The HIR interpreter reaches the same result
        // differently (`eval_with_yielded`, through `observed_error`): keep the two in step.
        let effects_unsafe = self.context.effects_unsafe_scope_depth;
        let mut accessor = &self.hir_arena[n.accessor];
        while let hir::NodeKind::Block(block) = &accessor.kind {
            self.begin_effects_unsafe(block.effects_unsafe);
            let (tail, prefix) = block
                .body
                .split_last()
                .expect("a WithYielded accessor block must contain an accessor call");
            for action in self.drop_actions(&block.cleanup) {
                self.context
                    .scopes
                    .last_mut()
                    .expect("the accessor scope is open")
                    .push_action(action);
            }
            for s in prefix {
                if self.current_block_is_terminated() {
                    break;
                }
                self.lower_value_into(&self.hir_arena[*s], None);
            }
            accessor = &self.hir_arena[*tail];
        }

        // Dead code: a leading statement terminated the block, so the accessor is never entered.
        // Bind the binding to an arbitrary valid place (never consumed); the caller's `exit_scope`
        // pops the open scope, whose cleanup no-ops on the terminated path.
        if self.current_block_is_terminated() {
            let dummy = self.return_destination();
            self.context.locals.insert(n.binding, dummy.clone());
            self.end_effects_unsafe(effects_unsafe);
            return;
        }

        let end = self.lower_project(accessor, n.binding);
        self.end_effects_unsafe(effects_unsafe);
        self.context
            .scopes
            .last_mut()
            .expect("open accessor scope")
            .push_action(end);
    }

    /// Only a successful ramp installs the obligation to end the projection.
    fn lower_project(&mut self, accessor: &ENode, binding: LocalDeclId) -> CleanupAction {
        let (callee, extra_arguments, visible_arguments, call_ty) = match &accessor.kind {
            // A statically known member: a constant function callee plus its evidence arguments.
            hir::NodeKind::StaticApply(app) => (
                self.function_value(app.function),
                &app.extra_arguments[..],
                &app.arguments,
                app.ty.clone(),
            ),
            // A member applied through subscript evidence: the resolved member function value
            // carries the subscript's captured hidden evidence itself, so no extra arguments.
            hir::NodeKind::SubscriptApply(app) => (
                self.lower_subscript_member(accessor, app),
                &[][..],
                &app.arguments,
                app.ty.clone(),
            ),
            other => panic!(
                "a WithYielded accessor must be a StaticApply or SubscriptApply of a YieldedOnce member, got {other:?}"
            ),
        };
        let mut arguments: Vec<mir::Value> = vec![];
        for x in extra_arguments {
            arguments.push(self.lower_extra_argument(&self.hir_arena[*x]));
        }
        arguments.extend(self.lower_arguments(visible_arguments, &call_ty));
        // Accessor-expression temporaries are live while the ramp runs: the open scope gives
        // `project` an error pad that drops them if the ramp fails. On success it becomes the
        // projection scope, where the same temporaries remain live until after the slide.
        // The exposed place's pointee type is the binding's (element) type. `project` runs the ramp
        // to the yield and binds the yielded place to its result register.
        //
        // A fallible `project` becomes an `invoke` whose explicit error successor drops the
        // caller's live temporaries before propagating.
        let element_ty = self.local_declaration(binding).ty;
        let place = self
            .insert(Operation::project(
                accessor.span,
                callee,
                arguments,
                element_ty,
                call_ty.clone(),
            ))
            .unwrap();
        self.context.locals.insert(binding, place.clone());
        CleanupAction::EndProject { place, call_ty }
    }

    /// A binding to a local stands for that local itself. This keeps a
    /// scalar in a register until a consumer actually needs its address.
    fn bind_local_to_place(&mut self, binding: LocalDeclId, source: ENodeId) {
        if let hir::NodeKind::LoadLocal(local) = &self.hir_arena[source].kind {
            let local = self.aliased_local(local.id);
            self.context.local_aliases.insert(binding, local);
            return;
        }
        let place = self.lower_as_place(&self.hir_arena[source]);
        self.context.locals.insert(binding, place);
    }

    /// Lowers a `Case` scrutinee to the operand its dispatch reads *non-consumingly*, and reports
    /// whether that operand is a place.
    ///
    /// An immediate stays a typed opaque constant. A variant-tag case reads its variant through a
    /// place once and produces an opaque semantic tag. Everything else is taken as its **place** (a
    /// borrow), never loaded/moved. The place form mirrors the HIR interpreter's `eval_case`, which
    /// reads the scrutinee through `target_ref`: the place stays live for the remaining alternatives
    /// and for the arm body (so a non-trivial scrutinee — string/tuple — is not consumed), and a
    /// bare-generic scrutinee needs no static-layout assertion because it is only borrowed.
    ///
    /// A tag needs none of that. `switch_variant` reads the opaque value that `extract_tag`
    /// computes while the variant itself stays live through its place.
    ///
    /// The place flag is what lets a boolean alternative head read the scrutinee instead of
    /// comparing it; see the `Case` lowering. An opaque tag's heads are variant-tag patterns, never
    /// booleans.
    fn lower_case_scrutinee(&mut self, node: &ENode, variant_tag_case: bool) -> (mir::Value, bool) {
        if variant_tag_case {
            // A tag value is read directly, any other variant in place.
            let variant = self
                .lower_scalar_value(node)
                .unwrap_or_else(|| self.lower_as_place(node));
            let tag = self
                .insert(Operation::extract_tag(node.span, variant))
                .unwrap();
            return (tag, false);
        }
        // A scalar scrutinee is read once, as a value, before any alternative's body runs.
        match self.lower_scalar_value(node) {
            Some(value) => (value, false),
            None => match &node.kind {
                hir::NodeKind::Immediate(value) => {
                    (self.immediate_constant(node.ty, value.clone()), false)
                }
                _ => (self.lower_as_place(node), true),
            },
        }
    }

    /// Lowers compile-time pattern data to an operand for `comp_eq`. Pattern values deliberately do
    /// not enter the HIR-immediate constant pool: they are matcher metadata, not runtime constants.
    fn lower_case_pattern(&mut self, pattern: &LiteralValue) -> mir::Value {
        mir::Value::Pattern(containers::b(pattern.clone()))
    }

    /// Lowers the visible `arguments` of a call of type `ty` to their call operands.
    ///
    /// A `Let` argument of a concrete scalar type is a value: a literal is a constant, a value
    /// parameter is passed as it arrived, and an existing place is read where the argument is
    /// evaluated, since a later argument may write it.
    /// A value materialized into a temporary is read just before the call, as nothing else writes
    /// it. Any other argument is a pointer to its storage.
    fn lower_arguments(
        &mut self,
        arguments: &[CallArgument<Elaborated>],
        ty: &CallImplType,
    ) -> Vec<mir::Value> {
        let mut operands = Vec::with_capacity(arguments.len());
        let mut temporaries = Vec::new();
        for (offset, argument) in arguments.iter().enumerate() {
            let node = &self.hir_arena[argument.value];
            if !accepts_value_argument(ty, None, offset, &self.env) {
                operands.push(self.lower_as_place(node));
                continue;
            }
            // A literal, a call's result register (read nowhere else) or a local read where the
            // argument is evaluated.
            if let Some(value) = self.lower_scalar_value(node) {
                operands.push(value);
                continue;
            }
            let place = self.lower_as_place(node);
            if self.node_yields_place(node) {
                operands.push(
                    self.insert(Operation::load(node.span, place))
                        .expect("a load defines its value"),
                );
            } else {
                temporaries.push((operands.len(), node.span));
                operands.push(place);
            }
        }
        for (index, span) in temporaries {
            let place = operands[index].clone();
            operands[index] = self
                .insert(Operation::load(span, place))
                .expect("a load defines its value");
        }
        operands
    }

    /// Returns the blocks created for `n`.
    fn create_case_blocks(&mut self, n: &Case<Elaborated>, joins: bool) -> CaseBlocks {
        let uses_tag_switch = case_dispatches_on_tag(n);
        let mut heads: Vec<BlockId> = vec![];
        let mut bodies: Vec<BlockId> = vec![];
        for i in 0..n.alternatives.len() {
            if !uses_tag_switch && i > 0 {
                heads.push(self.context.function.add_block());
            }
            bodies.push(self.context.function.add_block());
        }
        let default: BlockId = self.context.function.add_block();
        let tail = joins.then(|| self.context.function.add_block());
        CaseBlocks {
            heads,
            bodies,
            default,
            tail,
        }
    }

    /// Returns the symbolic MIR dictionary lowered from `n`: the canonical interned handle of the
    /// impl that satisfies it. The dictionary is kept symbolic (not materialized into a witness-table
    /// tuple); the MIR interpreter dispatches through the interned id, and a future
    /// tuple-lowering pass rebuilds the table from the impl arena.
    fn lower_dictionary(&mut self, span: Location, n: &GetDictionary<Elaborated>) -> mir::Value {
        let definition = self.dictionary_id(n.dictionary);
        if let Some(captures) = n
            .captures
            .iter()
            .map(|capture| self.static_evidence_node(&self.hir_arena[*capture]))
            .collect::<Option<_>>()
        {
            let evidence = mir::value::StaticEvidence::dictionary(definition, &n.ty_args, captures);
            return static_evidence_value(evidence, self.env);
        }
        let captures = n
            .captures
            .iter()
            .map(|capture| {
                let node = self.hir_arena[*capture].clone();
                self.lower_extra_argument(&node)
            })
            .collect();
        let imp = self.impl_data(definition);
        let ty = imp.instantiate(imp.dictionary_ty, &n.ty_args);
        self.insert(Operation::build_dictionary(span, definition, captures, ty))
            .unwrap()
    }

    /// Lowers a HIR dictionary node to a symbolic MIR dictionary operand.
    ///
    /// A static `GetDictionary` becomes a `Dictionary(id)` constant; a forwarded `LoadDictionary`
    /// becomes the `@extra` parameter slot it arrives in (a `Parameter`). The dictionary is never
    /// materialized into a witness-table tuple. (Dictionary entries are only methods and associated
    /// consts — `TraitDictionaryEntry` has no nested-dictionary variant — so a dictionary operand is
    /// always one of these two node kinds.)
    fn lower_dictionary_operand(&mut self, node: &ENode) -> mir::Value {
        use hir::NodeKind as K;
        match &node.kind {
            K::GetDictionary(d) => self.lower_dictionary(node.span, d),
            K::LoadDictionary(n) => self.context.evidence_bindings[&n.extra_parameter].clone(),
            other => panic!("expected a trait dictionary node, got {:?}", other),
        }
    }

    fn dictionary_trait(&self, node: &ENode) -> TraitId {
        match &node.kind {
            hir::NodeKind::GetDictionary(d) => {
                self.env
                    .module_by_id(d.dictionary.module)
                    .unwrap()
                    .get_impl_data(d.dictionary.impl_id)
                    .unwrap()
                    .trait_id
            }
            hir::NodeKind::LoadDictionary(d) => self.context.evidence_traits[&d.extra_parameter],
            _ => unreachable!("expected dictionary evidence"),
        }
    }

    /// Lowers a HIR subscript-evidence node to a symbolic MIR subscript operand.
    ///
    /// A static `GetSubscript` becomes a `Subscript(id)` constant; a forwarded
    /// `LoadSubscriptEvidence` becomes the `@extra` parameter slot it arrives in (a `Parameter`);
    /// any other node (e.g. a first-class subscript value bound to a local) is the place of the
    /// subscript value, read non-consumingly (mirroring `eval_subscript_value`). Like a
    /// dictionary, the subscript is never materialized into a member-table value here.
    fn lower_subscript_operand(&mut self, node: &ENode) -> mir::Value {
        use hir::NodeKind as K;
        match &node.kind {
            K::GetSubscript(n) => mir::Value::Subscript(n.subscript),
            K::LoadSubscriptEvidence(n) => {
                self.context.evidence_bindings[&n.extra_parameter].clone()
            }
            K::BuildSubscriptValue(n) => {
                if let Some(evidence) = self.static_evidence_node(node) {
                    return mir::Value::Evidence(Box::new(evidence));
                }
                let base = self.lower_subscript_operand(&self.hir_arena[n.subscript]);
                let captures = n
                    .evidence_captures
                    .iter()
                    .map(|capture| self.lower_extra_argument(&self.hir_arena[*capture]))
                    .collect();
                self.insert(Operation::build_subscript_evidence(
                    node.span, base, captures, node.ty,
                ))
                .expect("build_subscript_evidence produces closed evidence")
            }
            _ => self.lower_as_place(node),
        }
    }

    /// Lowers the callee of a subscript application: resolves the applied `ref`/`mut` member out of
    /// the symbolic subscript evidence with `subscript_member`, yielding the place of the member
    /// function value (which bundles the subscript's captured hidden evidence, so the `call`/
    /// `project` consuming it prepends that evidence exactly as for a closure).
    fn lower_subscript_member(
        &mut self,
        node: &ENode,
        n: &hir::SubscriptApplication<Elaborated>,
    ) -> mir::Value {
        let subscript = self.lower_subscript_operand(&self.hir_arena[n.subscript]);
        let member_ty = Type::function_type(n.ty.fn_ty.clone());
        self.insert(Operation::subscript_member(
            node.span,
            subscript,
            n.mut_member,
            member_ty,
        ))
        .unwrap()
    }

    /// Lowers a call's extra (evidence) argument to its MIR operand: a trait dictionary becomes a
    /// symbolic dictionary operand (`lower_dictionary_operand`), subscript evidence a symbolic
    /// subscript operand (`lower_subscript_operand`), while any other evidence is lowered as a
    /// place.
    fn lower_extra_argument(&mut self, node: &ENode) -> mir::Value {
        use hir::NodeKind as K;
        match &node.kind {
            K::GetDictionary(_) | K::LoadDictionary(_) => self.lower_dictionary_operand(node),
            K::GetSubscript(_) | K::LoadSubscriptEvidence(_) | K::BuildSubscriptValue(_) => {
                self.lower_subscript_operand(node)
            }
            K::LoadVariantPayloadStorageEvidence(n) => {
                self.context.evidence_bindings[&n.extra_parameter].clone()
            }
            // A payload storage known here is static evidence, as a dictionary known here is, so
            // that specialization can bind it.
            K::Immediate(_) => match self.static_evidence_node(node) {
                Some(evidence) => mir::Value::Evidence(Box::new(evidence)),
                None => self.lower_as_place(node),
            },
            _ => self.lower_as_place(node),
        }
    }

    /// Stores the register `value` into `dest` if a destination is present; a `None` `dest`
    /// discards the value.
    fn store_into_if_needed(
        &mut self,
        span: Location,
        value: mir::Value,
        destination: Option<mir::Value>,
    ) {
        if let Some(d) = destination {
            self.insert(Operation::store(span, value, d));
        }
    }

    /// Inserts a `store` operation to store `v` at `destination`.
    fn store(&mut self, span: Location, v: mir::Value, destination: mir::Value) {
        self.insert(Operation::store(span, v, destination));
    }

    /// Writes `()` into the result slot of a `()`-yielding tail (an assignment, a `let`, a closure-env
    /// drop) that produces no value itself, so a `()`-returning body ending in one still initializes
    /// its (husk) `@ret` where it keeps one. A no-op for a `None` destination (statement position) or a terminated block.
    fn store_unit_result(&mut self, span: Location, destination: Option<mir::Value>) {
        if !self.current_block_is_terminated()
            && let Some(destination) = destination
        {
            let unit = self.immediate_constant(Type::unit(), LiteralValue::new_native(()));
            self.store(span, unit, destination);
        }
    }

    /// Copies the pointee of the place `source` into `destination` as a single `memcpy` (the fused
    /// form of a `load` immediately followed by a `store` of the loaded value). A `None`
    /// `destination` discards the copy.
    fn memcpy_into_if_needed(
        &mut self,
        span: Location,
        source: mir::Value,
        destination: Option<mir::Value>,
    ) {
        if let Some(d) = destination {
            self.insert(Operation::memcpy(span, source, d));
        }
    }

    /// Moves the whole pointee of `source` into `destination`, choosing a plain `move` for a
    /// statically-sized value or a witnessed `move_dynamic` for a generic (dynamically-sized) one.
    ///
    /// Unlike a *copy*, a move transfers ownership wholesale and needs no `Value::clone`; a generic
    /// move is therefore a byte-move whose size the witness supplies (the interpreter moves the value
    /// shape-agnostically and ignores the witness).
    fn move_value_into(
        &mut self,
        span: Location,
        source: mir::Value,
        destination: mir::Value,
        ty: Type,
    ) {
        if self.is_statically_sized(ty) {
            self.insert(Operation::move_value(span, source, destination));
        } else {
            let witness = self.value_dictionary(ty).unwrap_or_else(|| {
                panic!(
                    "no Value dictionary witnesses the layout of the generic value of type {} moved out",
                    self.show(ty)
                )
            });
            self.insert(Operation::move_dynamic(span, source, destination, witness));
        }
    }

    fn replace_value_into(
        &mut self,
        span: Location,
        replacement: mir::Value,
        destination: mir::Value,
        ty: Type,
    ) {
        let witness = (!self.is_statically_sized(ty)).then(|| {
            self.value_dictionary(ty).unwrap_or_else(|| {
                panic!(
                    "no Value dictionary witnesses the layout of the generic replacement of type {}",
                    self.show(ty)
                )
            })
        });
        self.insert(Operation::replace(span, replacement, destination, witness));
    }

    /// Projects the function reference out of `n`'s dictionary place and lowers the call's runtime
    /// arguments to their place operands. Returns `(function, arguments)` ready
    /// to be completed with a result out-pointer and emitted as a `call`.
    fn lower_dictionary_function_target(
        &mut self,
        node: &ENode,
        n: &hir::CallDictionaryFunction<Elaborated>,
    ) -> (mir::Value, Vec<mir::Value>, Option<Instantiation>) {
        if let Some(evidence) = self.static_evidence_node(&self.hir_arena[n.dictionary])
            && let Some((function, hidden_evidence)) =
                self.static_dictionary_entry(&evidence, n.entry_index)
        {
            let mut arguments: Vec<mir::Value> = hidden_evidence
                .into_iter()
                .map(|evidence| mir::Value::Evidence(Box::new(evidence)))
                .collect();
            arguments.extend(self.lower_arguments(&n.arguments, &n.ty));
            let mir::value::StaticEvidence::Dictionary { definition, .. } = &evidence else {
                unreachable!("a dictionary entry comes from dictionary evidence");
            };
            let instantiation = self.dictionary_entry_instantiation(
                *definition,
                function,
                n.output_effs.as_deref(),
            );
            return (mir::Value::Function(function), arguments, instantiation);
        }
        let dictionary = self.lower_dictionary_operand(&self.hir_arena[n.dictionary]);
        let function_ty = Type::function_type(n.ty.fn_ty.clone());
        // The callee is the place of the function entry; the call reads the function value by
        // reference rather than loading it into a register (see the `call` contract).
        let function_place = self
            .insert(Operation::dict_entry(
                node.span,
                dictionary,
                self.dictionary_trait(&self.hir_arena[n.dictionary]),
                n.entry_index,
                function_ty,
            ))
            .unwrap();
        let arguments = self.lower_arguments(&n.arguments, &n.ty);
        (function_place, arguments, None)
    }

    /// The instantiation of a dictionary entry called directly, when it is generic over effects
    /// only.
    ///
    /// A dictionary serves every instantiation of its trait's output effects, so an entry such
    /// as a blanket implementation's method thunk quantifies the implementation's open output
    /// effects. Each such quantifier is the output effect at its position, which the call's trait
    /// application instantiates.
    fn dictionary_entry_instantiation(
        &self,
        definition: TraitDictionaryId,
        function: FunctionId,
        output_effs: Option<&[EffType]>,
    ) -> Option<Instantiation> {
        let scheme = &self
            .env
            .module_by_id(function.module)?
            .get_function_by_id(function.function)?
            .definition
            .ty_scheme;
        if !scheme.ty_quantifiers.is_empty() || scheme.eff_quantifiers.is_empty() {
            return None;
        }
        let impl_output_effs = &self
            .env
            .module_by_id(definition.module_id)?
            .get_impl_data(definition.impl_id)?
            .output_effs;
        let output_effs = output_effs?;
        assert_eq!(
            impl_output_effs.len(),
            output_effs.len(),
            "a trait application has one output effect per output of its implementation"
        );
        let eff_args = scheme
            .eff_quantifiers
            .iter()
            .sorted()
            .map(|quantifier| {
                let position = impl_output_effs
                    .iter()
                    .position(|effect| *effect == EffType::single_variable(*quantifier))?;
                Some(output_effs[position].clone())
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Instantiation {
            ty_args: Vec::new(),
            eff_args,
        })
    }

    /// Inserts an allocation of the result storage for a call to a function of type `f` and returns
    /// its address. `node` supplies the span and the concrete result type for the allocation.
    ///
    /// The allocation depends on `f`'s result convention:
    /// - [`CallResultConvention::Value`] and [`CallResultConvention::NoValue`] allocate a place for
    ///   a consumer needing addressable storage. A NoValue call itself receives no output place;
    ///   its success path initializes the consumer's place from the typed constant;
    /// - [`SubscriptMemberConvention::AddressorPlace`] allocates a slot holding the returned place
    ///   pointer (`alloca_place`).
    ///
    /// A convention that yields is never reached here: a yielded member is entered with a
    /// `project` (which exposes the yielded place as its own result register), never called for
    /// a result through this helper.
    fn allocate_result(&mut self, node: &ENode, f: &CallImplType) -> mir::Value {
        match f.result_convention {
            CallResultConvention::NoValue | CallResultConvention::Value => {
                self.alloca_storage(node.span, node.ty)
            }
            CallResultConvention::Subscript(SubscriptMemberConvention::AddressorPlace) => self
                .insert(Operation::alloca_place(node.span, node.ty))
                .unwrap(),
            CallResultConvention::Subscript(
                SubscriptMemberConvention::YieldedQuietly | SubscriptMemberConvention::YieldedOnce,
            ) => {
                panic!("a member that yields is entered via `project`, never called for a result")
            }
        }
    }

    /// Lowers a place-returning call in value position: the call's place result is resolved and
    /// its value is copied into the destination (trivial copy; non-trivial reads are wrapped in
    /// `CloneValue` by HIR). A `None` destination lowers the call for its effects only.
    /// Lowers a call node's callee and arguments, with the call-site type and the instantiation it
    /// records; `None` if `node` is no call.
    fn lower_call_parts(
        &mut self,
        node: &ENode,
    ) -> Option<(
        mir::Value,
        Vec<mir::Value>,
        CallImplType,
        Option<Instantiation>,
    )> {
        use hir::NodeKind as K;
        Some(match &node.kind {
            K::FunctionApply(n) => {
                // The callee is lowered as a *place*: a function value (in particular a closure) is
                // borrowed in place and read by reference at the call, so it survives repeated
                // calls (`f() + f()`) and is dropped once by its scope cleanup — mirroring the HIR
                // interpreter's `eval_apply`, which calls through a borrow of the function value.
                let f = self.lower_as_place(&self.hir_arena[n.function]);
                let arguments = self.lower_arguments(&n.arguments, &n.ty);
                (f, arguments, n.ty.clone(), None)
            }
            K::StaticApply(n) => {
                let f = self.function_value(n.function);
                let mut arguments: Vec<mir::Value> = vec![];
                for x in &n.extra_arguments {
                    arguments.push(self.lower_extra_argument(&self.hir_arena[*x]));
                }
                arguments.extend(self.lower_arguments(&n.arguments, &n.ty));
                (
                    f,
                    arguments,
                    n.ty.clone(),
                    Self::instantiation_of(&n.inst_data),
                )
            }
            K::SubscriptApply(n) => {
                // Resolve the applied member out of the subscript evidence; the member function
                // value carries the subscript's captured hidden evidence, so the call passes only
                // the visible arguments.
                let f = self.lower_subscript_member(node, n);
                let arguments = self.lower_arguments(&n.arguments, &n.ty);
                (f, arguments, n.ty.clone(), None)
            }
            K::CallDictionaryFunction(n) => {
                // Project the function out of the dictionary, then call it.
                let (function, arguments, instantiation) =
                    self.lower_dictionary_function_target(node, n);
                (function, arguments, n.ty.clone(), instantiation)
            }
            _ => return None,
        })
    }

    /// Lowers a `match`, its alternatives as `arms` says.
    fn lower_case(&mut self, node: &ENode, n: &Case<Elaborated>, arms: ArmLowering) {
        // Mirror the HIR interpreter's `eval_case`: read the scrutinee once. Variant cases
        // switch on an opaque tag; other cases compare the whole value against each whole
        // pattern (`comp_eq` does non-consuming `LiteralValue` equality). The scrutinee is
        // taken as a borrowable place — never loaded/moved — so a string/tuple stays live
        // across alternatives and into the arm body; an immediate stays a primitive
        // constant.
        // (We do *not* decompose composite patterns: the HIR compares the whole tuple
        // structurally, so the MIR does the same.)
        let variant_tag_case = case_dispatches_on_tag(n);
        debug_assert!(
            n.alternatives
                .iter()
                .all(|(pattern, _)| pattern.as_variant_tag().is_some() == variant_tag_case)
        );
        let joins = matches!(arms, ArmLowering::Into(_));
        let mut blocks = self.create_case_blocks(n, joins);
        let (scrutinee, scrutinee_is_place) =
            self.lower_case_scrutinee(&self.hir_arena[n.value], variant_tag_case);

        if variant_tag_case {
            let cases = n
                .alternatives
                .iter()
                .zip(&blocks.bodies)
                .map(|((pattern, _), target)| {
                    (
                        *pattern
                            .as_variant_tag()
                            .expect("variant case checked above"),
                        *target,
                    )
                })
                .collect();
            self.terminate(Terminator::switch_variant(
                node.span,
                scrutinee.clone(),
                cases,
                blocks.default,
            ));
        } else if n.alternatives.is_empty() {
            // With no alternatives (e.g. a single irrefutable arm), there are no condition
            // heads to test, so branch straight to the default block.
            self.terminate(Terminator::goto(node.span, blocks.default));
        } else {
            // The first alternative is tested right where the scrutinee was read.
            let InsertionPoint::End(current) = self.context.point;
            blocks.heads.insert(0, current);
        }

        // Lower the alternatives. Each alternative stores its value directly into `dest`.
        for (i, (c, a)) in n.alternatives.iter().enumerate() {
            let body = blocks.bodies[i];
            if !variant_tag_case {
                // Load the next alternative's condition if there's one. Otherwise, we've
                // reached the default case.
                let next = if i < n.alternatives.len() - 1 {
                    blocks.heads[i + 1]
                } else {
                    blocks.default
                };

                // Transfer control flow to the head of the match. Compare the whole
                // scrutinee against this alternative's whole pattern and branch to its body
                // on a match or to `next` otherwise.
                self.context.point = InsertionPoint::End(blocks.heads[i]);
                // `if`, and a `match` on a `bool`, both arrive here, and their head would
                // compare a boolean against a boolean pattern — a test whose answer is the
                // scrutinee itself. Branch on the scrutinee instead, read from its slot if it
                // has one, and let the branch carry the polarity.
                let (condition, then_target, else_target) = match c.as_primitive_ty::<bool>() {
                    Some(&expects_true) if self.hir_arena[n.value].ty == bool_type() => {
                        let loaded = if scrutinee_is_place {
                            self.insert(Operation::load(node.span, scrutinee.clone()))
                                .unwrap()
                        } else {
                            scrutinee.clone()
                        };
                        if expects_true {
                            (loaded, body, next)
                        } else {
                            (loaded, next, body)
                        }
                    }
                    _ => {
                        let pattern = self.lower_case_pattern(c);
                        let eq = self
                            .insert(Operation::compare_eq(node.span, scrutinee.clone(), pattern))
                            .unwrap();
                        (eq, body, next)
                    }
                };
                self.terminate(Terminator::cond_br(
                    node.span,
                    condition,
                    then_target,
                    else_target,
                ));
            }

            // Lower the body of the alternative into the destination. A
            // `break`/`continue`/`return` arm terminates its own block, so it needs no
            // branch to the tail.
            self.context.point = InsertionPoint::End(body);
            self.lower_arm(&self.hir_arena[*a], &arms);
            self.join_case_tail(node.span, blocks.tail);
        }

        // Default case.
        self.context.point = InsertionPoint::End(blocks.default);
        self.lower_arm(&self.hir_arena[n.default], &arms);
        self.join_case_tail(node.span, blocks.tail);

        // Tail. The value has already been stored into `dest`. In return position, every
        // alternative returned, and the current block stays terminated.
        if let Some(tail) = blocks.tail {
            self.context.point = InsertionPoint::End(tail);
        }
    }

    fn lower_arm(&mut self, node: &ENode, arms: &ArmLowering) {
        match arms {
            ArmLowering::Into(destination) => self.lower_value_into(node, destination.clone()),
            ArmLowering::Return => self.lower_return(node),
        }
    }

    /// Ends an alternative by joining the case's tail, unless it already left.
    fn join_case_tail(&mut self, span: Location, tail: Option<BlockId>) {
        if self.current_block_is_terminated() {
            return;
        }
        let tail = tail.expect("an alternative in return position returns");
        self.terminate(Terminator::goto(span, tail));
    }

    /// Lowers `node` in the return position of a function returning its result as a value: the
    /// tail of its body, or the operand of a `return`. Each path through a block's tail or a
    /// `match`'s alternatives returns its own value, rather than joining the others through the
    /// result local first. Before returning, the enclosing scopes drop their locals, as for a
    /// `return`.
    fn lower_return(&mut self, node: &ENode) {
        use hir::NodeKind as K;
        match &node.kind {
            K::Block(n) => {
                let effects_unsafe = self.begin_effects_unsafe(n.effects_unsafe);
                let cleanup = n.cleanup.clone();
                self.enter_scope(&cleanup);
                if let Some((tail, init)) = n.body.split_last() {
                    for s in init {
                        if self.current_block_is_terminated() {
                            break;
                        }
                        self.lower_value_into(&self.hir_arena[*s], None);
                    }
                    if !self.current_block_is_terminated() {
                        self.lower_return(&self.hir_arena[*tail]);
                    }
                } else {
                    self.return_value(node);
                }
                self.exit_scope(node.span);
                self.end_effects_unsafe(effects_unsafe);
            }
            K::Case(n) => self.lower_case(node, n, ArmLowering::Return),
            // A subscript site returns its body's value; returning runs the scoped accessor's
            // slide, as it drops the enclosing scopes' locals.
            K::WithPlace(n) => {
                self.bind_local_to_place(n.binding, n.place);
                self.lower_return(&self.hir_arena[n.body]);
            }
            K::WithYielded(n) => {
                self.lower_with_yielded_enter(n);
                self.lower_return(&self.hir_arena[n.body]);
                self.exit_scope(node.span);
            }
            // An explicit `return`, or anything else that does not complete, leaves on its own.
            _ if node.ty == Type::never() => self.lower_value_into(node, None),
            _ => self.return_value(node),
        }
    }

    /// Lowers a scalar `node` that produces its value without storage, returning that value: a
    /// literal, the register a value call defines, a read of a local (a copy, or a move out of
    /// an owned local, which for a scalar leaves nothing to drop), or a read of an existing place,
    /// such as a projection or the element a subscript yields. `None`, lowering nothing, for any
    /// other node.
    fn lower_scalar_value(&mut self, node: &ENode) -> Option<mir::Value> {
        use hir::NodeKind as K;
        if !is_scalar_value_type(node.ty, &self.env) {
            return None;
        }
        match &node.kind {
            K::CloneValue(n) if matches!(n.clone, ResolvedLocalClone::TrivialCopy) => {
                let source = &self.hir_arena[n.source];
                self.lower_scalar_value(source)
            }
            K::Immediate(value) => Some(self.immediate_constant(node.ty, value.clone())),
            // A case of a unit-only variant is its tag, so its shell is the whole value.
            K::Variant(n)
                if let Some(hir::VariantPayloadStorageSource::Static(storage)) =
                    n.payload_storage =>
            {
                let payload = &self.hir_arena[n.payload];
                self.lower_value_into(payload, None);
                self.insert(Operation::variant(
                    node.span,
                    n.tag,
                    node.ty,
                    payload.ty,
                    Some(storage),
                    None,
                    None,
                ))
            }
            K::LoadLocal(n) => self.load_local(node.span, n.id),
            K::TakeLocalValue(n)
                if matches!(
                    n.mode,
                    ResolvedTakeLocalValueMode::MoveOwned
                        | ResolvedTakeLocalValueMode::CloneBorrowed(
                            ResolvedLocalClone::TrivialCopy
                        )
                ) =>
            {
                self.load_local(node.span, n.id)
            }
            _ if self.node_yields_place(node) => {
                let place = self.lower_as_place(node);
                self.insert(Operation::load(node.span, place))
            }
            _ => self.lower_call_value(node),
        }
    }

    /// Copies the local `local` of type `ty` into `destination`: a local bound to a value stores
    /// that value, any other local is copied from its place.
    fn copy_local_into(
        &mut self,
        span: Location,
        local: LocalDeclId,
        ty: Type,
        destination: mir::Value,
    ) {
        let local = self.aliased_local(local);
        if let Some(value) = self.context.value_locals.get(&local) {
            let value = value.clone();
            self.store(span, value, destination);
            return;
        }
        if let Some(value) = self.tracked_value(local) {
            self.store(span, value, destination);
            return;
        }
        self.assert_statically_sized(ty);
        let source = self.copied_place_of_local(local);
        self.memcpy_into_if_needed(span, source, Some(destination));
    }

    /// Reads the scalar local `local`. A local bound to a value is never written, so it is read as
    /// that value; a tracked mutable local is read as the value it holds in the current block, or
    /// else from its storage, once per block.
    fn load_local(&mut self, span: Location, local: LocalDeclId) -> Option<mir::Value> {
        let local = self.aliased_local(local);
        if let Some(value) = self.context.value_locals.get(&local) {
            return Some(value.clone());
        }
        if self.context.variables.is_declared(local) {
            let InsertionPoint::End(block) = self.context.point;
            if let Some(value) = self.context.variables.read(local, block) {
                return Some(value);
            }
            let place = self.variable_storage(local);
            let value = self.insert(Operation::load(span, place))?;
            self.context.variables.remember(local, block, value.clone());
            return Some(value);
        }
        let place = self.place_of_local(local);
        self.insert(Operation::load(span, place))
    }

    /// Returns `node`'s value: a scalar value lowered without storage, a read of the place it
    /// yields, or else what it leaves in the result local.
    fn return_value(&mut self, node: &ENode) {
        let value = if let Some(value) = self.lower_scalar_value(node) {
            value
        } else if self.node_yields_place(node) {
            let place = self.lower_as_place(node);
            self.insert(Operation::load(node.span, place))
                .expect("a load defines its value")
        } else {
            let result = self.return_destination();
            self.lower_value_into(node, Some(result.clone()));
            if self.current_block_is_terminated() {
                return;
            }
            self.insert(Operation::load(node.span, result))
                .expect("a load defines its value")
        };
        if self.current_block_is_terminated() {
            return;
        }
        self.emit_return_drops(node.span);
        self.terminate(Terminator::ret_value(node.span, value));
    }

    /// Lowers a value-returning call node into `destination`, or for its effects alone.
    fn lower_call_into(&mut self, node: &ENode, destination: Option<mir::Value>) {
        let (callee, arguments, ty, instantiation) = self
            .lower_call_parts(node)
            .expect("an application is a call");
        self.emit_call_into(node, callee, arguments, &ty, destination, instantiation);
    }

    /// Lowers a call node carrying its result as a value, returning that value; `None`, lowering
    /// nothing, for any other node.
    fn lower_call_value(&mut self, node: &ENode) -> Option<mir::Value> {
        use hir::NodeKind as K;
        let ty = match &node.kind {
            K::FunctionApply(n) => &n.ty,
            K::StaticApply(n) => &n.ty,
            K::SubscriptApply(n) => &n.ty,
            K::CallDictionaryFunction(n) => &n.ty,
            _ => return None,
        };
        if !accepts_value_result(ty, &self.env) {
            return None;
        }
        let (callee, arguments, ty, instantiation) = self.lower_call_parts(node)?;
        self.emit_call(node.span, callee, arguments, &ty, instantiation)
    }

    fn lower_place_call_into(&mut self, node: &ENode, destination: Option<mir::Value>) {
        let place = self.lower_as_place(node);
        if destination.is_some() {
            self.assert_statically_sized(node.ty);
            self.memcpy_into_if_needed(node.span, place, destination);
        }
    }

    /// Lowers `node` in destination-passing style: the value produced by `node` is stored into the
    /// storage pointed to by `dest`. A `None` `dest` denotes a discarded result (effects only); a
    /// `()`-typed node also has nothing to store.
    fn lower_value_into(&mut self, node: &ENode, destination: Option<mir::Value>) {
        use hir::NodeKind as K;
        match &node.kind {
            K::Block(n) => {
                // Open a lexical scope holding this block's drop obligations, lower each statement
                // for its effects (the block's value is its tail node, lowered into the
                // destination), then drop the scope's owned locals on the way out. A local moved
                // into the destination (e.g. returned) has been left uninitialized, so its
                // init-guarded `drop` is skipped at run time.
                let effects_unsafe = self.begin_effects_unsafe(n.effects_unsafe);
                let cleanup = n.cleanup.clone();
                self.enter_scope(&cleanup);
                if let Some((tail, init)) = n.body.split_last() {
                    for s in init {
                        // A `break`/`continue`/`return` statement terminates the block; any
                        // following statements are unreachable and must not be emitted after a
                        // terminator.
                        if self.current_block_is_terminated() {
                            break;
                        }
                        self.lower_value_into(&self.hir_arena[*s], None);
                    }
                    if !self.current_block_is_terminated() {
                        self.lower_value_into(&self.hir_arena[*tail], destination);
                    }
                }
                self.exit_scope(node.span);
                self.end_effects_unsafe(effects_unsafe);
            }

            K::Case(n) => self.lower_case(node, n, ArmLowering::Into(destination)),

            K::Immediate(n) => {
                if let Some(destination) = destination {
                    let value = self.immediate_constant(node.ty, n.clone());
                    self.store(node.span, value, destination);
                }
            }

            K::Assign(n) => {
                // Prepare the replacement before installing it and dropping the detached old
                // value. A borrowed destination stays initialized even during destructor calls.
                //
                // The right-hand side may read any part of the destination it overwrites. It must be
                // completed in fresh storage even when the old value needs no semantic drop: direct
                // field-by-field aggregate construction could otherwise overwrite an early field
                // before a later field reads it (for example `a = (a.1, a.0)`). A later MIR
                // optimization may elide this temporary after proving non-aliasing. A scalar
                // produced as a value, which has nothing to drop, is already complete and is stored
                // directly.
                // A tracked mutable local takes the value as its own, without storage.
                if let K::LoadLocal(local) = &self.hir_arena[n.place].kind
                    && let local = self.aliased_local(local.id)
                    && self.context.variables.is_declared(local)
                    && matches!(n.drop, None | Some(ResolvedLocalDrop::Skip))
                    && let Some(value) = self.lower_scalar_value(&self.hir_arena[n.value])
                {
                    if self.current_block_is_terminated() {
                        return;
                    }
                    self.write_variable(self.hir_arena[n.value].span, local, value);
                    self.store_unit_result(node.span, destination);
                    return;
                }
                let place = self.lower_as_place(&self.hir_arena[n.place]);
                let dropped_ty = self.hir_arena[n.place].ty;
                let value_span = self.hir_arena[n.value].span;
                let value_ty = self.hir_arena[n.value].ty;
                if matches!(n.drop, None | Some(ResolvedLocalDrop::Skip))
                    && let Some(value) = self.lower_scalar_value(&self.hir_arena[n.value])
                {
                    if self.current_block_is_terminated() {
                        return;
                    }
                    self.store(value_span, value, place);
                    self.store_unit_result(node.span, destination);
                    return;
                }
                let temp = self.alloca_storage(value_span, value_ty);
                self.lower_value_into(&self.hir_arena[n.value], Some(temp.clone()));
                if self.current_block_is_terminated() {
                    return;
                }
                if let Some(spec) = n.drop.and_then(|drop| self.resolve_drop(drop)) {
                    self.replace_value_into(node.span, temp.clone(), place, value_ty);
                    // HIR assignment compatibility lets this slot hold the RHS and then the
                    // displaced destination value; destruction uses the destination's type.
                    self.emit_drop(node.span, temp, dropped_ty, spec);
                } else {
                    self.move_value_into(node.span, temp, place, value_ty);
                }
                // `Assign` yields `()`; in value/tail position initialize the destination slot.
                self.store_unit_result(node.span, destination);
            }

            K::LoadLocal(n) => {
                // A bare load in value position is a trivial-copy read (non-trivial reads are wrapped
                // in `CloneValue`/`TakeLocalValue` by HIR): copy the local's place into the dest.
                if let Some(destination) = destination {
                    self.copy_local_into(node.span, n.id, node.ty, destination);
                }
            }

            K::StoreLocal(n) => {
                if matches!(self.local_declaration(n.id).storage, LocalStorage::Accessor) {
                    let end = self.lower_project(&self.hir_arena[n.value], n.id);
                    let scope = self
                        .context
                        .scopes
                        .last_mut()
                        .expect("accessor belongs to a block");
                    // The block registered all drops up front. Keep this end
                    // between the drops declared before and after the let.
                    let slot = scope.actions.iter_mut().find(|action|
                        matches!(action, CleanupAction::PendingProject(id) if *id == n.id)
                    ).expect("accessor has a cleanup position");
                    *slot = end;
                    scope.pad = None;
                    self.store_unit_result(node.span, destination);
                    return;
                }
                // Initialize the local's storage. A non-owning local is an alias: bind it to the
                // place of its initializer (no store). Otherwise the local's `clone` dispatch
                // decides how the value is produced: `None`/`TrivialCopy` stores the produced
                // value directly; `Static`/`Dictionary` perform `Value::clone` into the target
                // (deferred).
                if !self.local_declaration(n.id).owns_storage() {
                    self.bind_local_to_place(n.id, n.value);
                    if node.ty != Type::never() {
                        self.store_unit_result(node.span, destination);
                    }
                    return;
                }
                // A deferred local binds the value its initializer produces; one needing its place
                // already, or initialized otherwise, gets storage.
                if self.context.deferred_locals.contains(&n.id)
                    && !self.context.locals.contains_key(&n.id)
                    && let Some(value) = self.lower_scalar_value(&self.hir_arena[n.value])
                {
                    self.context.value_locals.insert(n.id, value);
                    self.store_unit_result(node.span, destination);
                    return;
                }
                // A tracked mutable local takes its initial value as its own, without storage.
                if self.context.variables.is_declared(n.id)
                    && let Some(value) = self.lower_scalar_value(&self.hir_arena[n.value])
                {
                    if self.current_block_is_terminated() {
                        return;
                    }
                    self.write_variable(node.span, n.id, value);
                    self.store_unit_result(node.span, destination);
                    return;
                }
                let clone = self.local_declaration(n.id).clone;
                match clone {
                    None | Some(ResolvedLocalClone::TrivialCopy) => {
                        let place = self.place_of_local(n.id);
                        self.lower_value_into(&self.hir_arena[n.value], Some(place));
                    }
                    Some(ResolvedLocalClone::Static(f)) => {
                        // Clone the source place into the local's (uninitialized) owned storage
                        // through the statically known clone function `f`.
                        let clone = ResolvedLocalClone::Static(f);
                        let f = self.function_value(f);

                        let target = self.place_of_local(n.id);
                        let source_node = &self.hir_arena[n.value];
                        let (source, temp_drop) = self.lower_clone_source(&clone, source_node);

                        self.insert(Operation::clone_value(
                            node.span,
                            source.clone(),
                            target,
                            f,
                            self.local_declaration(n.id).ty,
                        ));
                        if let Some(spec) = temp_drop {
                            self.emit_drop(node.span, source, source_node.ty, spec);
                        }
                    }
                    Some(ResolvedLocalClone::Dictionary(dictionary)) => {
                        // Clone the source place into the local's (uninitialized) owned storage
                        // through the `Value::clone` method loaded from the dictionary parameter.
                        let cloned_ty = self.local_declaration(n.id).ty;
                        let target = self.place_of_local(n.id);
                        let source_node = &self.hir_arena[n.value];
                        let (source, temp_drop) = self.lower_clone_source(
                            &ResolvedLocalClone::Dictionary(dictionary),
                            source_node,
                        );
                        self.lower_value_clone_via_dictionary(
                            node.span,
                            dictionary,
                            cloned_ty,
                            source.clone(),
                            target,
                        );
                        if let Some(spec) = temp_drop {
                            self.emit_drop(node.span, source, source_node.ty, spec);
                        }
                    }
                }
                // `StoreLocal` yields `()`; in value/tail position initialize the destination slot.
                self.store_unit_result(node.span, destination);
            }

            K::CloneValue(n) => {
                match n.clone {
                    // A trivial copy: load the source place and store it into the destination. A later
                    // ABI pass may relax this to direct passing where physically possible.
                    ResolvedLocalClone::TrivialCopy => {
                        self.lower_value_into(&self.hir_arena[n.source], destination);
                    }
                    ResolvedLocalClone::Static(f) => {
                        // Clone the source place into the destination through the statically known
                        // clone function `f`. A `None` destination still needs target storage to
                        // clone into (as in the `Dictionary` arm below).
                        let clone = ResolvedLocalClone::Static(f);
                        let f = self.function_value(f);

                        let target =
                            destination.unwrap_or_else(|| self.alloca_storage(node.span, node.ty));
                        let source_node = &self.hir_arena[n.source];
                        let (source, temp_drop) = self.lower_clone_source(&clone, source_node);

                        self.insert(Operation::clone_value(
                            node.span,
                            source.clone(),
                            target,
                            f,
                            node.ty,
                        ));
                        if let Some(spec) = temp_drop {
                            self.emit_drop(node.span, source, source_node.ty, spec);
                        }
                    }
                    ResolvedLocalClone::Dictionary(dictionary) => {
                        // Materialize an owned snapshot by cloning the source place into a fresh
                        // target through the `Value::clone` method loaded from the dictionary
                        // parameter. A `None` destination still needs target storage to clone into.
                        let target =
                            destination.unwrap_or_else(|| self.alloca_storage(node.span, node.ty));
                        let source_node = &self.hir_arena[n.source];
                        let (source, temp_drop) = self.lower_clone_source(
                            &ResolvedLocalClone::Dictionary(dictionary),
                            source_node,
                        );
                        self.lower_value_clone_via_dictionary(
                            node.span,
                            dictionary,
                            node.ty,
                            source.clone(),
                            target,
                        );
                        if let Some(spec) = temp_drop {
                            self.emit_drop(node.span, source, source_node.ty, spec);
                        }
                    }
                }
            }

            K::DropValue(n) => {
                let target_node = &self.hir_arena[n.target];
                let dropped_ty = target_node.ty;
                let target = self.lower_as_place(target_node);
                if let Some(spec) = self.resolve_drop(n.drop) {
                    self.emit_drop(node.span, target, dropped_ty, spec);
                }
                self.store_unit_result(node.span, destination);
            }

            K::TakeLocalValue(n) => match n.mode {
                ResolvedTakeLocalValueMode::MoveOwned => {
                    // Move the owned value out: transfer the place into the destination, skipping the
                    // local's lexical drop (cleanup is deferred). A move transfers the value
                    // wholesale, so a generic (dynamically-sized) value needs no `Value::clone` —
                    // just a witnessed `move_dynamic`; a statically-sized one uses a plain `move`.
                    // A local bound to a value, or a tracked mutable local holding one in this
                    // block, stores its value.
                    if let Some(destination) = destination {
                        let local = self.aliased_local(n.id);
                        if let Some(value) = self.context.value_locals.get(&local) {
                            let value = value.clone();
                            self.store(node.span, value, destination);
                        } else if let Some(value) = self.tracked_value(local) {
                            self.store(node.span, value, destination);
                        } else {
                            let source = self.copied_place_of_local(local);
                            self.move_value_into(node.span, source, destination, node.ty);
                        }
                    }
                }
                ResolvedTakeLocalValueMode::CloneBorrowed(clone) => {
                    // Take a non-owning alias by cloning (or copying) its borrowed value into the
                    // destination, leaving the aliased storage intact. Mirrors `CloneValue`, but the
                    // source is the local's place. A `None` destination discards the result, so the
                    // clone (a pure `Value::clone`) is elided.
                    if let Some(destination) = destination {
                        match clone {
                            ResolvedLocalClone::TrivialCopy => {
                                self.copy_local_into(node.span, n.id, node.ty, destination);
                            }
                            ResolvedLocalClone::Static(f) => {
                                let f = self.function_value(f);
                                let source = self.place_of_local(n.id);
                                self.insert(Operation::clone_value(
                                    node.span,
                                    source,
                                    destination,
                                    f,
                                    node.ty,
                                ));
                            }
                            ResolvedLocalClone::Dictionary(dictionary) => {
                                let source = self.place_of_local(n.id);
                                self.lower_value_clone_via_dictionary(
                                    node.span,
                                    dictionary,
                                    node.ty,
                                    source,
                                    destination,
                                );
                            }
                        }
                    }
                }
            },

            K::StaticApply(n) => {
                if n.ty.returns_place() {
                    return self.lower_place_call_into(node, destination);
                }
                assert_eq!(node.ty, n.ty.ret());
                self.lower_call_into(node, destination);
            }

            K::GetDictionary(d) => {
                let dict = self.lower_dictionary(node.span, d);
                self.store_into_if_needed(node.span, dict, destination);
            }

            K::GetSubscript(n) => {
                if let Some(destination) = destination {
                    let subscript = self
                        .insert(Operation::build_subscript(
                            node.span,
                            mir::Value::Subscript(n.subscript),
                            node.ty,
                        ))
                        .expect("build_subscript produces a first-class value");
                    self.store(node.span, subscript, destination);
                }
            }

            K::BuildSubscriptValue(_) => {
                let Some(destination) = destination else {
                    return;
                };
                let evidence = self.lower_subscript_operand(node);
                let value = self
                    .insert(Operation::build_subscript(node.span, evidence, node.ty))
                    .expect("build_subscript produces a first-class value");
                self.store(node.span, value, destination);
            }

            K::CloneSubscriptValue(n) => {
                let Some(destination) = destination else {
                    return;
                };
                let source = self.lower_as_place(&self.hir_arena[n.source]);
                let value = self
                    .insert(Operation::clone_subscript_env(node.span, source, node.ty))
                    .expect("clone_subscript_env produces a first-class value");
                self.store(node.span, value, destination);
            }

            K::DropSubscriptValue(n) => {
                let target = self.lower_as_place(&self.hir_arena[n.target]);
                self.insert(Operation::drop_subscript_env(node.span, target));
                self.store_unit_result(node.span, destination);
            }

            K::SubscriptApply(n) => {
                if n.ty.returns_place() {
                    return self.lower_place_call_into(node, destination);
                }
                self.lower_call_into(node, destination);
            }

            K::GetFunction(n) => {
                // A first-class reference to a (non-generic) function: lower to a constant function
                // value and store it into the destination. A generic function used first-class is
                // wrapped by elaboration in a `BuildClosure` carrying its dictionary captures, so a
                // bare `GetFunction` never needs evidence here.
                let f = self.function_value(n.function);
                self.store_into_if_needed(node.span, f, destination);
            }

            K::BuildClosure(n) => {
                // Build a first-class closure value bundling the target function with its captured
                // environment. The target's body receives, as leading by-pointer parameters, first
                // its hidden `@extra` dictionaries and then the value captures; the closure carries
                // both and the MIR `call` prepends them at every application (see the interpreter).
                //
                // Hidden dictionary captures and the environment's own `Value` dictionary are kept
                // symbolic (a static `Dictionary(id)` or a forwarded `@extra` parameter), so both
                // statically-resolved and generic-forwarded closures lower uniformly.

                // The hidden dictionary/evidence captures the lambda body needs, in order.
                let hidden_dicts: Vec<mir::Value> = n
                    .dictionary_captures
                    .iter()
                    .map(|d| self.lower_extra_argument(&self.hir_arena[*d]))
                    .collect();

                // Resolve the target function reference out of the inner `GetFunction`.
                let function_node = &self.hir_arena[n.function];
                let hir::NodeKind::GetFunction(g) = &function_node.kind else {
                    panic!("BuildClosure.function must be a GetFunction");
                };
                let (fi, mi) = self.resolve_function(g.function);
                let fref = self.demand_function(fi, mi);
                let instantiation = Self::instantiation_of(&g.inst_data)
                    .or_else(|| self.lambda_instantiation(g.function));

                // The symbolic `Value` dictionary used to clone/drop the captured value environment
                // (`None` when there are no value captures).
                let env_dict = n
                    .captures_value_dictionary
                    .map(|d| self.lower_dictionary_operand(&self.hir_arena[d]));

                // Lower each capture to the place of its (already owned) value; the closure moves
                // them into its environment. A capture is consumed *by value*, so a clone capture
                // must materialize an owned temporary — the clone-as-place elision of
                // `lower_as_place` applies only to place consumers that copy for themselves.
                let captures: Vec<mir::Value> = n
                    .captures
                    .iter()
                    .map(|c| {
                        let capture = &self.hir_arena[*c];
                        if matches!(capture.kind, hir::NodeKind::CloneValue(_)) {
                            let temp = self.alloca_storage(capture.span, capture.ty);
                            self.lower_value_into(capture, Some(temp.clone()));
                            temp
                        } else {
                            self.lower_as_place(capture)
                        }
                    })
                    .collect();

                let closure = self
                    .insert(Operation::build_closure(
                        node.span,
                        fref,
                        hidden_dicts,
                        env_dict,
                        node.ty,
                        captures,
                        instantiation,
                    ))
                    .unwrap();
                self.store_into_if_needed(node.span, closure, destination);
            }

            K::CloneClosureEnv(n) => {
                // Deep-clone the captured environment of the source closure, yielding a fresh
                // closure value. This is the body of the generated `Value::clone` for a function
                // type; it is lowered value-returning, so the clone is stored into the destination.
                let source = self.lower_as_place(&self.hir_arena[n.source]);
                let cloned = self
                    .insert(Operation::clone_closure_env(node.span, source, node.ty))
                    .unwrap();
                self.store_into_if_needed(node.span, cloned, destination);
            }

            K::DropClosureEnv(n) => {
                // Drop the owned captured environment of the target closure — the body of the
                // generated `Value::drop` for a function type. It yields `()`.
                let target = self.lower_as_place(&self.hir_arena[n.target]);
                self.insert(Operation::drop_closure_env(node.span, target));
                self.store_unit_result(node.span, destination);
            }

            K::FunctionApply(n) => {
                if n.ty.returns_place() {
                    return self.lower_place_call_into(node, destination);
                }
                self.lower_call_into(node, destination);
            }

            K::Project(_) => {
                // A projection is a place: copy the field place into the destination (trivial copy;
                // non-trivial reads are wrapped in `CloneValue` by HIR). A bare projection reaching
                // here therefore has a statically sized field type — a generic field is only read
                // through the `Value` dictionary clone of its enclosing `CloneValue`, which lowers
                // the projection as a place (`lower_as_place`) instead.
                if destination.is_some() {
                    self.assert_statically_sized(node.ty);
                    let fp = self.lower_as_place(node);
                    self.memcpy_into_if_needed(node.span, fp, destination);
                }
            }

            K::Loop(n) => {
                // The loop's result is written into `dest` by `break` (or a throwaway temporary
                // when the result is discarded). It is allocated before the stack marker, so it
                // outlives the per-iteration storage reclaimed by `stack_restore`.
                let result = match &destination {
                    Some(dest) => dest.clone(),
                    None => self.alloca_storage(node.span, node.ty),
                };
                // Capture the stack top once before the loop. Every back-edge and exit resets to
                // this marker, so the body's temporaries are reclaimed each iteration. (Owned
                // locals are hoisted to the entry block, below the marker and are unaffected.)
                let marker = self.insert(Operation::stack_save(node.span)).unwrap();

                let head = self.context.function.add_block();
                let exit = self.context.function.add_block();
                self.context.loops.insert(
                    n.label,
                    LoopFrame {
                        head,
                        exit,
                        result,
                        marker: marker.clone(),
                        scope_depth: self.context.scopes.len(),
                    },
                );

                // Enter the loop body at its head block.
                self.terminate(Terminator::goto(node.span, head));
                self.context.point = InsertionPoint::End(head);

                // The body's value is discarded each iteration (the result flows through `break`).
                self.lower_value_into(&self.hir_arena[n.body], None);

                // Back-edge: a body that falls through reclaims its iteration's stack and loops.
                if !self.current_block_is_terminated() {
                    self.insert(Operation::stack_restore(node.span, marker));
                    self.terminate(Terminator::goto(node.span, head));
                }

                // Lowering continues after the loop, at its exit block.
                self.context.loops.remove(&n.label);
                self.context.point = InsertionPoint::End(exit);
            }

            K::Break(n) => {
                // Prepare the break value into the loop's result *before* unwinding (a returned
                // local has already been moved out by HIR, so its guarded drop is skipped). Then
                // drop the scopes entered inside the loop, reclaim the iteration's stack, and jump
                // to the loop exit.
                let frame = self.loop_frame(n.label);
                self.lower_value_into(&self.hir_arena[n.value], Some(frame.result));
                // The break value can itself diverge (e.g. `break return x`), terminating the
                // block. In that case the unwind, stack reset, and jump to the loop exit are
                // unreachable and must not be emitted after the terminator.
                if !self.current_block_is_terminated() {
                    self.emit_unwind_drops(node.span, frame.scope_depth);
                    self.insert(Operation::stack_restore(node.span, frame.marker));
                    self.terminate(Terminator::goto(node.span, frame.exit));
                }
            }

            K::Continue(n) => {
                // Drop the scopes entered inside the loop, reclaim the iteration's stack, and jump
                // back to the loop head.
                let frame = self.loop_frame(n.label);
                self.emit_unwind_drops(node.span, frame.scope_depth);
                self.insert(Operation::stack_restore(node.span, frame.marker));
                self.terminate(Terminator::goto(node.span, frame.head));
            }

            K::Variant(n) => {
                // Construct a tagged variant. With no destination the construction is discarded, so
                // only the payload's effects are lowered.
                let payload = &self.hir_arena[n.payload];
                let Some(dest) = destination else {
                    self.lower_value_into(payload, None);
                    return;
                };
                // Build the variant in place: store a tagged shell into the destination, then fill
                // its payload slot directly. Building in place (rather than materializing the
                // payload aggregate into a temporary that is then wrapped) means the payload — which
                // may be generic, e.g. the `(A,)` of `Some(a)` — is initialized directly in its final
                // location. The shell and payload-place projection still carry `Value<B>` when the
                // complete payload layout is dynamic, because physical lowering needs its size and
                // alignment even though MIR never allocates an intermediate `B`.
                let (storage, evidence) = match n
                    .payload_storage
                    .expect("elaborated variant must have payload-storage metadata")
                {
                    hir::VariantPayloadStorageSource::Static(storage) => (Some(storage), None),
                    hir::VariantPayloadStorageSource::Evidence(extra_parameter) => (
                        None,
                        Some(self.context.evidence_bindings[&extra_parameter].clone()),
                    ),
                };
                let layout_witness = self.dynamic_layout_witness(payload.ty);
                let shell = self
                    .insert(Operation::variant(
                        node.span,
                        n.tag,
                        node.ty,
                        payload.ty,
                        storage,
                        evidence,
                        layout_witness.clone(),
                    ))
                    .unwrap();
                self.store(node.span, shell, dest.clone());
                // A case carrying nothing has no payload to write, and writing unit would force the
                // runtime to materialize the payload slot the representation exists to avoid.
                if payload.ty != Type::unit() {
                    let payload_index = self.int_constant(0);
                    let payload_place = self
                        .insert(Operation::variant_payload(
                            node.span,
                            dest,
                            payload_index,
                            payload.ty,
                            layout_witness,
                        ))
                        .unwrap();
                    self.lower_value_into(payload, Some(payload_place));
                }
            }

            K::LoadDictionary(n) => {
                // A required dictionary/evidence resolves to its incoming extra parameter, which is a
                // place. Copy it into the destination if one is requested.
                if destination.is_some() {
                    let p = self.context.evidence_bindings[&n.extra_parameter].clone();
                    self.memcpy_into_if_needed(node.span, p, destination);
                }
            }

            K::LoadSubscriptEvidence(n) => {
                if let Some(destination) = destination {
                    let evidence = self.context.evidence_bindings[&n.extra_parameter].clone();
                    let value = self
                        .insert(Operation::build_subscript(node.span, evidence, node.ty))
                        .expect("build_subscript produces a first-class value");
                    self.store(node.span, value, destination);
                }
            }

            K::LoadVariantPayloadStorageEvidence(n) => {
                if destination.is_some() {
                    let evidence = self.context.evidence_bindings[&n.extra_parameter].clone();
                    let indirect = self
                        .insert(Operation::payload_storage_is_indirect(node.span, evidence))
                        .unwrap();
                    self.store_into_if_needed(node.span, indirect, destination);
                }
            }

            K::CallDictionaryFunction(n) => {
                // A place-returning dictionary function is resolved as a place and copied into the destination,
                // like any other place-returning call.
                if n.ty.returns_place() {
                    return self.lower_place_call_into(node, destination);
                }
                self.lower_call_into(node, destination);
            }

            K::CheckCallDepth => self.emit_runtime_check(node.span, true),

            K::CheckFuel => self.emit_runtime_check(node.span, false),

            K::Tuple(ns) => self.lower_aggregate_into(node, ns, destination),

            K::Record(ns) => self.lower_aggregate_into(node, ns, destination),

            K::Uninit => {
                self.insert(Operation::clear(
                    node.span,
                    destination.expect("discarded uninit construction is not yet implemented"),
                ));
            }

            K::WithPlace(n) => {
                // An addressor subscript site: bind the accessor's place, then lower the body
                // (which reads the binding) into the destination.
                self.bind_local_to_place(n.binding, n.place);
                self.lower_value_into(&self.hir_arena[n.body], destination);
            }

            K::WithYielded(n) => {
                // A scoped subscript site: `project` the accessor to its yield and bind the yielded
                // place, lower the body (which reads/writes the binding) into the destination, then
                // `exit_scope` emits the `end_project` that runs the accessor slide. The slide also
                // runs on a transfer or error out of the body (the scope's cleanup action is part of
                // the unwind/pad path). Mirrors `eval_with_yielded`.
                self.lower_with_yielded_enter(n);
                self.lower_value_into(&self.hir_arena[n.body], destination);
                self.exit_scope(node.span);
            }

            K::GetDictionaryFunction(_) => {
                // A trait function as a first-class value: take its `dict_entry` place (see
                // `lower_as_place`) and copy the (trivially-copyable, bare) function value into the
                // destination, like reading any other dictionary entry.
                if destination.is_some() {
                    let function_place = self.lower_as_place(node);
                    self.memcpy_into_if_needed(node.span, function_place, destination);
                }
            }
            K::Return(n) => {
                // `return <expr>` writes into the function's return out-pointer and terminates,
                // ignoring the ambient `destination`. Mirrors the interpreter's `eval_return`:
                // a place-returning function returns the `*T` place pointer; otherwise the value.
                let operand = &self.hir_arena[*n];
                if self.context.result_transport == ResultTransport::Value {
                    self.lower_return(operand);
                    return;
                }
                if self.context.result_transport == ResultTransport::NoValue {
                    self.lower_no_value_result(operand);
                    self.emit_return_drops(node.span);
                    self.terminate_return(node.span);
                    return;
                }
                let dest = self.return_destination();
                if self.context.returns_place {
                    let place = self.lower_as_place(operand);
                    self.store(node.span, place, dest);
                } else {
                    self.lower_value_into(operand, Some(dest));
                }
                // Unwind every enclosing scope: drop all owned locals (innermost first) before
                // returning. The result has already been moved into the out-pointer, so a returned
                // local reads as uninitialized and its guarded drop is skipped.
                self.emit_return_drops(node.span);
                self.terminate_return(node.span);
            }

            K::Yield(place_node) => {
                // Inside a `YieldedOnce` accessor body: expose the yielded place to the driving
                // `project` and suspend. The place flows out through the `yield` (not the return
                // out-pointer), so the ambient `destination` is irrelevant — the accessor is driven
                // with none. Mirrors the HIR interpreter's `eval_yield`. The operations emitted
                // after this (the slide) run only when `end_project` resumes the accessor.
                let place = self.lower_as_place(&self.hir_arena[*place_node]);
                let resume = self.context.function.add_block();
                self.terminate(Terminator::r#yield(node.span, place, resume));
                self.context.point = InsertionPoint::End(resume);
            }

            K::Array(ids) => self.lower_array_into(node, ids, destination),

            // These operations exist only before final HIR elaboration. Their `Never` payloads make
            // that invariant part of the phase type while keeping this match exhaustive, so adding
            // a future HIR node forces MIR lowering to handle it at compile time.
            K::FieldAccess(never)
            | K::TraitMethodApply(never)
            | K::GetTraitMethod(never)
            | K::GetTraitAssociatedConst(never)
            | K::GetTraitDictionary(never)
            | K::GetVariantPayloadStorage(never)
            | K::WithChain(never) => match *never {},
        }
    }

    /// Interns a typed HIR immediate representation in the current function's constant pool.
    fn immediate_constant(&mut self, ty: Type, representation: LiteralValue) -> mir::Value {
        mir::Value::Constant(
            self.context
                .function
                .add_constant(ty, representation, &self.env),
        )
    }

    /// Inserts an operation, turning a source-fallible one into the current block's `Invoke`
    /// terminator and continuing in its explicit normal successor.
    fn insert(&mut self, operation: Operation) -> Option<mir::Value> {
        match operation.source_fallibility() {
            SourceFallibility::Fallible => return self.invoke(operation),
            SourceFallibility::Infallible => {}
            SourceFallibility::FromOpenProjection => {
                panic!("end_project must be emitted with its accessor call type")
            }
        }
        self.insert_infallible(operation)
    }

    /// Inserts an operation whose context-dependent source fallibility has already been resolved.
    fn insert_infallible(&mut self, operation: Operation) -> Option<mir::Value> {
        let InsertionPoint::End(block) = self.context.point;
        self.context.function.append_operation(block, operation)
    }

    /// Emits a source-fallible operation with explicit normal and source-error successors.
    fn invoke(&mut self, operation: Operation) -> Option<mir::Value> {
        let span = operation.span;
        let normal = self.context.function.add_block();
        let error = match self.context.cleanup_unwind_target {
            // A failure within `effects_unsafe` is an effect violation where it is raised. A
            // second failure, in cleanup that already unwinds, poisons as it does elsewhere.
            CleanupUnwindTarget::FailureDuringCleanup => {
                self.failure_during_cleanup_block(span.location)
            }
            _ if self.context.effects_unsafe_scope_depth.is_some() => {
                self.effect_violation_block(span.location)
            }
            CleanupUnwindTarget::CurrentScope => self
                .innermost_pad(span.location)
                .unwrap_or_else(|| self.propagate_error_block(span.location)),
            CleanupUnwindTarget::Pad(target) => target,
            CleanupUnwindTarget::PropagateWithoutPad => self.propagate_error_block(span.location),
        };
        let terminator = Terminator::invoke(span, operation, normal, error);
        self.end_block_values(&terminator);
        let InsertionPoint::End(block) = self.context.point;
        let result = self.context.function.set_terminator(block, terminator);
        self.context.point = InsertionPoint::End(normal);
        result
    }

    /// Terminates the current block.
    fn terminate(&mut self, terminator: Terminator) {
        self.end_block_values(&terminator);
        let InsertionPoint::End(block) = self.context.point;
        self.context.function.set_terminator(block, terminator);
    }

    fn propagate_error_block(&mut self, span: Location) -> BlockId {
        if let Some(block) = self.context.propagate_error_block {
            return block;
        }
        let block = self.context.function.add_block();
        let exit = self.failure_exit(span);
        self.context.function.set_terminator(block, exit);
        self.context.propagate_error_block = Some(block);
        block
    }

    /// How a source failure leaves the function once its cleanup ran: propagated to the caller, or,
    /// where the function's type says it cannot fail, as an effect violation poisoning execution.
    /// The latter guards against an effect that inference missed: a failure within
    /// `effects_unsafe` never reaches this exit.
    fn failure_exit(&self, span: Location) -> Terminator {
        if self.context.cannot_fail {
            Terminator::effect_violation(span)
        } else {
            Terminator::propagate_error(span)
        }
    }

    fn effect_violation_block(&mut self, span: Location) -> BlockId {
        if let Some(block) = self.context.effect_violation_block {
            return block;
        }
        let block = self.context.function.add_block();
        self.context
            .function
            .set_terminator(block, Terminator::effect_violation(span));
        self.context.effect_violation_block = Some(block);
        block
    }

    /// Starts lowering a block, which is the body of `effects_unsafe` if `effects_unsafe` is set,
    /// before it opens its scope. Returns what [`Self::end_effects_unsafe`] restores.
    fn begin_effects_unsafe(&mut self, effects_unsafe: bool) -> Option<usize> {
        let saved = self.context.effects_unsafe_scope_depth;
        if effects_unsafe && saved.is_none() {
            self.context.effects_unsafe_scope_depth = Some(self.context.scopes.len());
        }
        saved
    }

    fn end_effects_unsafe(&mut self, saved: Option<usize>) {
        self.context.effects_unsafe_scope_depth = saved;
    }

    fn failure_during_cleanup_block(&mut self, span: Location) -> BlockId {
        if let Some(block) = self.context.failure_during_cleanup_block {
            return block;
        }
        let block = self.context.function.add_block();
        self.context
            .function
            .set_terminator(block, Terminator::failure_during_cleanup(span));
        self.context.failure_during_cleanup_block = Some(block);
        block
    }

    /// Returns whether the current insertion block already ends in a terminator (e.g. a `ret`
    /// emitted by an explicit `return`), so callers can avoid inserting after a terminator.
    fn current_block_is_terminated(&self) -> bool {
        match &self.context.point {
            InsertionPoint::End(b) => self.context.function.block_is_terminated(*b),
        }
    }

    /// Returns a textual representation of `x`.
    fn show<T: FormatWith<ModuleEnv<'a>>>(&self, x: T) -> String {
        format!("{}", x.format_with(&self.env))
    }
}

fn is_known_variant_type(ty: Type, env: &ModuleEnv<'_>) -> bool {
    let data = ty.data();
    match &*data {
        TypeKind::Variant(_) => true,
        TypeKind::Named(named) => {
            let named = named.clone();
            drop(data);
            is_known_variant_type(named.instantiated_shape(env), env)
        }
        _ => false,
    }
}

/// Construction state used while operations and terminators are emitted.
struct InsertionContext {
    /// The function being built.
    function: FunctionBuilder,

    /// The function we are lowering from.
    source: LocalFunctionId,

    /// The current pending block.
    point: InsertionPoint,

    /// The default source region for generated MIR.
    span: Location,

    /// The MIR places (pointer values) backing the function's locals, including explicit arguments
    /// (each passed by pointer) and any variables declared within the function.
    locals: FxHashMap<LocalDeclId, mir::Value>,

    /// The values of the locals bound to a value, which are never written: the value parameters
    /// (concrete scalar `Let` parameters), which arrive as values, and the deferred locals whose
    /// initializer produced a value. Such a local is bound in `locals` once the body needs its
    /// place (see `place_of_local`).
    value_locals: FxHashMap<LocalDeclId, mir::Value>,

    /// The immutable owned scalar locals given no storage up front: their initialization binds them
    /// to the value it produces, or, if it produces none, gives them storage.
    deferred_locals: FxHashSet<LocalDeclId>,

    /// The values of the mutable owned scalar locals within each block (see `ssa_construction`).
    /// Such a local gets storage only where a value leaves its block or the body needs its place;
    /// once the body needs its place, it is no longer tracked (see `place_of_local`).
    variables: Variables<LocalDeclId>,

    /// The non-owning locals bound to another local, which they stand for (see
    /// `bind_local_to_place`).
    local_aliases: FxHashMap<LocalDeclId, LocalDeclId>,

    /// The MIR values bound to extra parameters of the function.
    extra_parameters: FxHashMap<ExtraParameterId, mir::Value>,

    /// Values produced by the function's immutable evidence-binding graph.
    evidence_bindings: FxHashMap<EvidenceBindingId, mir::Value>,

    /// Declaration identities survive substitution so dictionary dispatch keeps a fixed ABI.
    evidence_traits: FxHashMap<EvidenceBindingId, TraitId>,

    /// Recursively static form of evidence bindings, when available.
    static_evidence: FxHashMap<EvidenceBindingId, mir::value::StaticEvidence>,

    /// The `Value` dictionary parameters witnessing the run-time layout of generic types, used to
    /// allocate storage whose size is known only at run time.
    value_witnesses: Vec<(Type, mir::Value)>,

    /// Per-function cache of layout classification. Product and named types can be recursive, and
    /// the same types are queried repeatedly while allocating locals and lowering projections.
    static_layouts: FxHashMap<Type, bool>,

    /// The lexically enclosing loops, keyed by `LoopId`, used to lower `break`/`continue`.
    loops: FxHashMap<LoopId, LoopFrame>,

    /// The return out-pointer (the last parameter) into which the function writes its result, or
    /// the local a `return` reads when the function returns its result as a value, until
    /// `Emitter::return_destination` allocates it.
    return_destination: Option<mir::Value>,
    /// How this function returns its result. NoValue expressions still run for effects.
    result_transport: ResultTransport,

    /// Whether the lowered function itself returns a place (`SubscriptMemberConvention::AddressorPlace`).
    /// When set, `return <expr>` lowers `<expr>` as a place and stores that pointer into the
    /// `**T` return out-pointer (mirrors the interpreter's `EvalCtx::returns_place`).
    returns_place: bool,

    /// The stack of active lexical scopes, innermost last. Each scope records the drop obligations
    /// of the locals it owns; the obligations are emitted as inline (init-guarded) `drop`
    /// operations at every control-transfer edge that unwinds the scope: a normal block exit
    /// drops its own scope, and a `return` drops all enclosing scopes.
    scopes: Vec<Scope>,

    /// Cleanup blocks whose bodies are deferred until function finalization. Each block captures its
    /// obligations and enclosing target when first referenced, then is filled through the builder
    /// after ordinary body lowering (see `fill_pending_pads`).
    pending_pads: Vec<PendingPad>,

    /// The error successor for a source-fallible operation emitted in the current context.
    cleanup_unwind_target: CleanupUnwindTarget,

    /// Shared terminal source-error exit, allocated lazily.
    propagate_error_block: Option<BlockId>,

    /// Whether the function's type says it cannot fail (see [`EffType::cannot_fail`]), so a source failure
    /// leaves it as an effect violation.
    cannot_fail: bool,

    /// Shared terminal double-failure exit, allocated lazily.
    failure_during_cleanup_block: Option<BlockId>,

    /// While an `effects_unsafe` block is lowered, the number of scopes open where it began, so
    /// scopes at this depth or deeper are the block's. A source failure within the block,
    /// including one from the cleanup of a scope it opened, leaves as an effect violation, without
    /// cleanup; the cleanup of the scopes around it, which a `return` or `break` from within the
    /// block runs, keeps its own error edges. Nested blocks keep the outermost depth.
    effects_unsafe_scope_depth: Option<usize>,

    /// Shared terminal effect-violation exit of `effects_unsafe` blocks, allocated lazily.
    effect_violation_block: Option<BlockId>,
}

/// How lowering selects an explicit source-error successor.
#[derive(Clone, Copy)]
enum CleanupUnwindTarget {
    /// Normal function-body emission: derive a pad from the active lexical scopes.
    CurrentScope,
    /// Inline cleanup: if this action raises as the primary error, enter a pad for its pending
    /// siblings and/or enclosing scopes.
    Pad(BlockId),
    /// Do not attach another cleanup edge. This is used for outermost inline cleanup, whose primary
    /// error propagates to the caller, and inside landing pads, where a secondary error causes hard
    /// abort instead of a replacement unwind.
    PropagateWithoutPad,
    /// A source failure raised while another failure is already unwinding poisons execution.
    FailureDuringCleanup,
}

/// A cleanup landing pad awaiting its body (see `InsertionContext::pending_pads`).
struct PendingPad {
    /// The (allocated, initially empty) pad block.
    block: BlockId,

    /// This scope's cleanup actions to run in the pad, already reversed (innermost-declared last runs
    /// first), captured when the pad was allocated and the scope was still live.
    actions: Vec<CleanupAction>,

    /// The pad of the nearest enclosing scope with obligations, branched to after this pad's actions;
    /// `None` for the outermost pad, which terminates with `propagate_error`.
    outer: Option<BlockId>,

    /// The span the pad's actions are attributed to (the first exceptional edge that needed it).
    span: Location,
}

/// A lexical scope's deferred cleanup actions (in declaration order).
struct Scope {
    /// The cleanup to run when the scope exits — owned-local drops, and, for the dedicated scope a
    /// `WithYielded` opens, the `end_project` that runs the accessor slide. Run in reverse order on
    /// every exit (normal, transfer, and the error pad), so the slide runs after the body's own
    /// drops, on every path — matching the HIR interpreter's epilogue-on-exit.
    actions: Vec<CleanupAction>,

    /// The cleanup landing pad for this scope, built lazily the first time an exceptional edge nested
    /// in it needs an unwind target (see `allocate_pad`). The pad runs this scope's actions (reverse
    /// declaration order, init-guarded) and then chains to the nearest enclosing scope's pad or, if
    /// none, terminates with `propagate_error`. `None` until built (a scope
    /// with no obligations, or one no exceptional edge unwinds through, never gets one).
    pad: Option<BlockId>,
}

impl Scope {
    /// Adds an obligation and invalidates any pad that captured the previous action set.
    fn push_action(&mut self, action: CleanupAction) {
        self.actions.push(action);
        // `allocate_pad` snapshots the current actions. A later exceptional edge must allocate a
        // fresh pad containing this new obligation rather than reuse that stale snapshot.
        self.pad = None;
    }
}

/// A single deferred cleanup action run on scope exit, transfer, and the error pad.
#[derive(Clone)]
enum CleanupAction {
    /// Before the initializer reaches its yield there is nothing to resume.
    PendingProject(LocalDeclId),
    /// Drop an owned local (init-guarded `Value::drop`).
    Drop(DropObligation),

    /// Close a scoped subscript: run the accessor slide and reclaim its frame (`end_project` of the
    /// place a `project` exposed). The projection binding is non-owning, so there is no drop.
    EndProject {
        place: mir::Value,
        call_ty: CallImplType,
    },
}

impl CleanupAction {
    /// Whether this action may start a source failure. Sandbox violations are executor exits and do
    /// not participate in the MIR source-error CFG.
    fn is_source_fallible(&self) -> bool {
        match self {
            Self::Drop(_) | Self::PendingProject(_) => false,
            Self::EndProject { call_ty, .. } => call_ty.slide_may_fail(),
        }
    }
}

/// The lowering targets of an enclosing loop, used to resolve `break`/`continue` to it.
#[derive(Clone)]
struct LoopFrame {
    /// The loop's head block, branched to by `continue` and by the body's back-edge.
    head: BlockId,

    /// The loop's exit block, branched to by `break`; lowering continues here after the loop.
    exit: BlockId,

    /// The place into which `break` writes the loop's result (the loop's destination, or a
    /// throwaway temporary when the result is discarded).
    result: mir::Value,

    /// The stack marker captured before the loop; every iteration is reset to it, and `break`/
    /// `continue` reset to it before transferring, so per-iteration temporaries do not leak.
    marker: mir::Value,

    /// The scope-stack depth at loop entry. A `break`/`continue` unwinds the scopes above this
    /// depth (the ones entered inside the loop body) before transferring.
    scope_depth: usize,
}

/// A single deferred drop: the place to drop, the type of its pointee (to resolve a dictionary
/// `Value::drop` method), and how to dispatch the drop.
#[derive(Clone)]
struct DropObligation {
    place: mir::Value,
    dropped_ty: Type,
    spec: DropSpec,
}

/// How a `Value::drop` is dispatched for a drop obligation.
#[derive(Clone, Copy)]
enum DropSpec {
    /// A concrete `Value::drop` implementation.
    Static(FunctionId),
    /// `Value::drop` loaded at run time from this hidden dictionary extra parameter.
    Dictionary(EvidenceBindingId),
}

/// Where an operation should be inserted in a basic block.
#[derive(Clone, Copy)]
enum InsertionPoint {
    /// The end of a basic block.
    End(BlockId),
}
