// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

use std::fmt::{self, Write};

use ustr::Ustr;

use crate::{
    define_id_type,
    format::FormatWith,
    hir::function::ArgConvention,
    mir::{
        self, DebugLocation, Operation, ParameterId, ResultTransport, ValueId, operation,
        role::ValueRoles,
        site::OperationSite,
        terminator::{Terminator, TerminatorKind},
        value::{Constant, ConstantId},
    },
    module::{
        FunctionId, LocalFunctionId, ModuleEnv,
        id::{Id, IdVec},
    },
    std::value::TypeLayoutEnv,
    types::r#type::{CallResultConvention, Type},
};

/// The origin of a MIR function parameter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ParameterKind {
    /// A source-visible runtime parameter passed as a place, and its semantic call convention.
    Place(ArgConvention),
    /// A source-visible `Let` parameter of a concrete scalar type, which the direct entry receives
    /// as a value (`doc/abi.md`).
    Value,
    /// An optimized-MIR-only visible parameter that takes ownership of the caller's value.
    /// The callee must leave its incoming place moved out on every exit.
    Owned,
    /// A pointer to a dictionary or other hidden evidence.
    Dictionary,
    /// The caller-allocated out-pointer through which the function returns its result.
    Return,
}

impl ParameterKind {
    /// The kind of a source-visible parameter of type `ty`: a value for a `Let` parameter of a
    /// concrete scalar type, as the direct entry receives it, and a place otherwise.
    pub(crate) fn visible(convention: ArgConvention, ty: Type, env: &impl TypeLayoutEnv) -> Self {
        if convention == ArgConvention::Let && operation::is_scalar_value_type(ty, env) {
            Self::Value
        } else {
            Self::Place(convention)
        }
    }

    /// Whether the parameter carries a source-visible argument, in whatever transport.
    pub fn is_visible(self) -> bool {
        matches!(self, Self::Place(_) | Self::Value | Self::Owned)
    }
}

/// A parameter in a MIR function signature.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Parameter {
    pub ty: Type,
    pub kind: ParameterKind,
}

impl Parameter {
    /// Whether the parameter arrives as a value rather than as a place.
    pub fn is_value(&self) -> bool {
        self.kind == ParameterKind::Value
    }
}

define_id_type!(
    /// The stable identity of a basic block within a MIR function.
    BlockId
);

/// A finalized MIR basic block.
///
/// Canonical blocks always contain zero or more non-terminating operations followed by exactly one
/// terminator. Forward declarations and temporarily unterminated blocks exist only in
/// [`FunctionBuilder`](crate::mir::builder::FunctionBuilder).
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct BasicBlock {
    operations: Vec<Operation>,
    terminator: Terminator,
}

impl BasicBlock {
    pub(crate) fn new(operations: Vec<Operation>, terminator: Terminator) -> Self {
        Self {
            operations,
            terminator,
        }
    }

    pub fn operations(&self) -> &[Operation] {
        &self.operations
    }

    pub fn terminator(&self) -> &Terminator {
        &self.terminator
    }

    /// Decomposes the block for editing. Canonical form is restored by
    /// [`FunctionEdit::finish`](crate::mir::edit::FunctionEdit::finish).
    pub(crate) fn into_parts(self) -> (Vec<Operation>, Terminator) {
        (self.operations, self.terminator)
    }
}

/// The body of each function of a module, by its id; a function without a script body has none.
pub type FunctionBodies = IdVec<LocalFunctionId, Option<Function>>;

/// A canonical Ferlium MIR function.
///
/// Plain immutable data: cloning one is what a pass does before opening it for editing, since the
/// raw stage must survive alongside the optimized one.
#[derive(Clone)]
pub struct Function {
    pub name: Ustr,
    result_convention: CallResultConvention,
    /// The result type when no output parameter carries it: a scalar returned as a value or
    /// an omitted zero-sized product. Physical helpers may omit this metadata.
    direct_result_type: Option<Type>,
    parameters: IdVec<ParameterId, Parameter>,
    constants: IdVec<ConstantId, Constant>,
    blocks: IdVec<BlockId, BasicBlock>,
}

/// One source-linked range in the textual rendering of a MIR function.
pub(crate) struct RenderedSourceMapEntry {
    pub(crate) from: usize,
    pub(crate) to: usize,
    pub(crate) span: DebugLocation,
}

/// A rendered MIR function with best-effort source links for its operations and terminators.
pub(crate) struct RenderedFunction {
    pub(crate) text: String,
    pub(crate) source_map: Vec<RenderedSourceMapEntry>,
}

impl Function {
    pub(crate) fn new(
        name: Ustr,
        result_convention: CallResultConvention,
        direct_result_type: Option<Type>,
        parameters: IdVec<ParameterId, Parameter>,
        constants: IdVec<ConstantId, Constant>,
        blocks: IdVec<BlockId, BasicBlock>,
    ) -> Self {
        Self {
            name,
            result_convention,
            direct_result_type,
            parameters,
            constants,
            blocks,
        }
    }

    pub fn result_convention(&self) -> CallResultConvention {
        self.result_convention
    }

    /// The result type, if each `return` passes the result as a value.
    pub fn value_result(&self) -> Option<Type> {
        (self.result_convention == CallResultConvention::Value)
            .then_some(self.direct_result_type)
            .flatten()
    }

    /// How this function's entry transports its result.
    pub fn result_transport(&self) -> ResultTransport {
        if self.result_convention == CallResultConvention::NoValue {
            ResultTransport::NoValue
        } else if self.value_result().is_some() {
            ResultTransport::Value
        } else {
            ResultTransport::Place
        }
    }

    /// Type of a result carried without an output parameter, including NoValue. Retained for
    /// typed callable adapters and to distinguish specializations returning different products.
    pub(crate) fn direct_result_type(&self) -> Option<Type> {
        self.direct_result_type
    }

    pub fn parameters(&self) -> &IdVec<ParameterId, Parameter> {
        &self.parameters
    }

    pub fn constant(&self, id: ConstantId) -> &Constant {
        &self.constants[id]
    }

    pub fn constants(&self) -> &IdVec<ConstantId, Constant> {
        &self.constants
    }

    /// The canonical blocks in storage order.
    #[cfg(feature = "std-snapshot")]
    pub(crate) fn block_slice(&self) -> &[BasicBlock] {
        self.blocks.as_slice()
    }

    pub fn blocks(&self) -> impl DoubleEndedIterator<Item = BlockId> + ExactSizeIterator + use<> {
        self.blocks.ids()
    }

    /// A table with `value` for each block.
    pub(crate) fn block_table<T: Clone>(&self, value: T) -> IdVec<BlockId, T> {
        IdVec::from_elem(value, self.blocks.len())
    }

    /// The number of non-terminating operations in this function.
    pub fn operation_count(&self) -> usize {
        self.blocks
            .iter()
            .map(|block| block.operations().len())
            .sum()
    }

    pub fn entry(&self) -> BlockId {
        assert!(
            !self.blocks.is_empty(),
            "a lowered function has an entry block"
        );
        BlockId::from_index(0)
    }

    pub fn block(&self, block: BlockId) -> &BasicBlock {
        &self.blocks[block]
    }

    /// The operation at `site`, an `invoke`'s operation taking the index past the block's
    /// operations.
    pub(crate) fn operation(&self, site: OperationSite) -> &Operation {
        let block = self.block(site.block);
        let index = site.index.as_index();
        if let Some(operation) = block.operations().get(index) {
            return operation;
        }
        assert_eq!(
            index,
            block.operations().len(),
            "an operation site names an operation or the invoke terminator"
        );
        match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => operation,
            _ => unreachable!("an operation site past the operations is the invoked one"),
        }
    }

    /// Renders this function and records the spans of each non-synthesized operation and
    /// terminator. Textual MIR consumers without source links use this same renderer through
    /// [`FormatWith`], keeping the two forms byte-identical.
    pub(crate) fn render_with_source_map(&self, env: &ModuleEnv<'_>) -> RenderedFunction {
        let mut text = String::new();
        let mut source_map = Vec::new();
        // Every definition states the role it takes. Derived per rendering,
        // which is a debugging path, so nothing pays for it otherwise.
        let roles = ValueRoles::derive(self);
        let annotate = |text: &mut String, result: ValueId| -> fmt::Result {
            let value = mir::Value::Register(result);
            match roles.get(&value, self.constants()) {
                Some(role) => write!(text, "{value}: {} = ", role.annotation(env)),
                // A role the derivation could not resolve means a malformed body, which is
                // exactly when a rendering is most needed: name the register and move on.
                None => write!(text, "{value} = "),
            }
        };
        let result = (|| -> fmt::Result {
            write!(text, "fn {}(", self.name)?;
            for (index, parameter) in self.parameters.iter().enumerate() {
                if index != 0 {
                    write!(text, ", ")?;
                }
                let kind = match parameter.kind {
                    ParameterKind::Place(ArgConvention::Let) => "arg let",
                    ParameterKind::Place(ArgConvention::Base) => "arg base",
                    ParameterKind::Place(ArgConvention::MutableRef) => "arg &mut",
                    ParameterKind::Value => "arg value",
                    ParameterKind::Owned => "arg owned",
                    ParameterKind::Dictionary => "extra",
                    ParameterKind::Return => "ret",
                };
                write!(
                    text,
                    "{}: @{} {}",
                    mir::Value::Parameter(ParameterId::from_index(index)),
                    kind,
                    parameter.ty.format_with(env)
                )?;
            }
            if self.result_convention == CallResultConvention::NoValue {
                write!(text, ") no_value:")?;
            } else if let Some(ty) = self.direct_result_type {
                write!(text, ") -> {}:", ty.format_with(env))?;
            } else {
                write!(text, "):")?;
            }

            for (index, constant) in self.constants.iter().enumerate() {
                write!(
                    text,
                    "\n  @c{}: {} = {}",
                    index,
                    constant.ty.format_with(env),
                    constant.representation
                )?;
            }

            if !self.blocks.is_empty() {
                writeln!(text)?;
                for block_id in self.blocks() {
                    writeln!(text, "  b{}:", block_id.as_u32())?;
                    let block = self.block(block_id);
                    for operation in block.operations() {
                        let from = text.len();
                        write!(text, "    ")?;
                        if let Some(result) = operation.result_id() {
                            annotate(&mut text, result)?;
                        }
                        writeln!(text, "{}", operation.format_with(env))?;
                        push_rendered_source_map_entry(
                            &mut source_map,
                            from,
                            text.len() - 1,
                            operation.span,
                        );
                    }
                    let terminator = block.terminator();
                    let from = text.len();
                    write!(text, "    ")?;
                    if let TerminatorKind::Invoke { operation, .. } = &terminator.kind
                        && let Some(result) = operation.result_id()
                    {
                        annotate(&mut text, result)?;
                    }
                    writeln!(text, "{}", terminator.format_with(env))?;
                    push_rendered_source_map_entry(
                        &mut source_map,
                        from,
                        text.len() - 1,
                        terminator.span,
                    );
                }
            }
            Ok(())
        })();
        result.expect("writing to a string cannot fail");
        RenderedFunction { text, source_map }
    }

    /// Visits every function this body names, wherever it names it.
    ///
    /// The read-only counterpart of
    /// [`FunctionEdit::visit_function_ids_mut`](crate::mir::edit::FunctionEdit::visit_function_ids_mut),
    /// and it must reach exactly the same places: a caller deciding which functions are reachable
    /// and a caller renumbering them have to agree, or a body is kept alive by a reference the
    /// rewrite cannot find, or worse, dropped despite one it could. Both halves are needed and
    /// neither subsumes the other — a callee arrives as an operand, while `build_closure` carries
    /// its function in the operation kind.
    pub(crate) fn visit_function_ids(&self, mut visit: impl FnMut(FunctionId)) {
        let mut visit_operand = |operand: &mir::Value| {
            if let mir::Value::Function(id) = operand {
                visit(*id);
            }
        };
        for block in &self.blocks {
            for operation in &block.operations {
                operation.operands.iter().for_each(&mut visit_operand);
            }
            match &block.terminator.kind {
                TerminatorKind::Invoke { operation, .. } => {
                    operation.operands.iter().for_each(&mut visit_operand)
                }
                TerminatorKind::CondBr { condition, .. } => visit_operand(condition),
                TerminatorKind::SwitchVariant { tag, .. } => visit_operand(tag),
                TerminatorKind::Yield { place, .. } => visit_operand(place),
                TerminatorKind::Return { value } => value.iter().for_each(&mut visit_operand),
                TerminatorKind::Goto { .. }
                | TerminatorKind::PropagateError
                | TerminatorKind::EffectViolation
                | TerminatorKind::FailureDuringCleanup
                | TerminatorKind::InvariantFailure { .. } => {}
            }
        }
        for block in &self.blocks {
            for operation in &block.operations {
                if let Some(id) = operation.kind.function_id() {
                    visit(id);
                }
            }
            if let TerminatorKind::Invoke { operation, .. } = &block.terminator.kind
                && let Some(id) = operation.kind.function_id()
            {
                visit(id);
            }
        }
    }

    /// Decomposes the function for editing. Canonical form is restored by either the checked
    /// [`FunctionEdit::finish`](crate::mir::edit::FunctionEdit::finish) boundary or the optimizer's
    /// internal unchecked finish before final artifact verification.
    pub(crate) fn into_parts(self) -> FunctionParts {
        FunctionParts {
            name: self.name,
            result_convention: self.result_convention,
            direct_result_type: self.direct_result_type,
            parameters: self.parameters,
            constants: self.constants,
            blocks: self.blocks,
        }
    }
}

/// The parts of a [`Function`], see [`Function::into_parts`].
pub(crate) struct FunctionParts {
    pub(crate) name: Ustr,
    pub(crate) result_convention: CallResultConvention,
    pub(crate) direct_result_type: Option<Type>,
    pub(crate) parameters: IdVec<ParameterId, Parameter>,
    pub(crate) constants: IdVec<ConstantId, Constant>,
    pub(crate) blocks: IdVec<BlockId, BasicBlock>,
}

impl FormatWith<ModuleEnv<'_>> for Function {
    fn fmt_with(&self, f: &mut fmt::Formatter<'_>, env: &ModuleEnv<'_>) -> fmt::Result {
        f.write_str(&self.render_with_source_map(env).text)
    }
}

fn push_rendered_source_map_entry(
    source_map: &mut Vec<RenderedSourceMapEntry>,
    from: usize,
    to: usize,
    span: DebugLocation,
) {
    if !span.is_synthesized() || span.inlined_at.is_some() {
        source_map.push(RenderedSourceMapEntry { from, to, span });
    }
}
