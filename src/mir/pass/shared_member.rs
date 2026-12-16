// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! One function for the reads and the writes through a subscript whose members are the same code.
//!
//! A `ref mut` body with an `&access` parameter is built for each member. Mostly, the two functions
//! only differ in how they take that parameter, and compute the same place. Optimized code then
//! calls the `ref` member for both, so that every later pass sees that a read and a write of one
//! element compute one place, and that computing the place of a write changes nothing. What may be
//! written through the place was checked with types.
//!
//! Which members are the same code is told once per module, from its raw bodies, callees first: a
//! member that calls members already told the same is compared as calling one function.

use rustc_hash::FxHashMap;

use crate::{
    containers::B,
    hir::function::ArgConvention,
    mir::{
        self, Function, FunctionBodies, Operation, OperationKind, ParameterKind,
        edit::FunctionEdit,
        function::BasicBlock,
        operation::accepts_value_argument,
        terminator::{Terminator, TerminatorKind},
    },
    module::{FunctionId, LocalFunctionId, ModuleEnv, id::Id},
    types::r#type::{CallImplType, CallResultConvention},
};

/// For each `mut` member of a module that is the same code as its `ref` member, that `ref` member.
#[derive(Clone, Default)]
pub(crate) struct SharedMembers {
    ref_member_of: FxHashMap<LocalFunctionId, LocalFunctionId>,
}

impl SharedMembers {
    /// `components` are the functions of the module, callees first, and `external` tells of the
    /// members of other modules.
    pub(crate) fn of_module(
        bodies: &FunctionBodies,
        components: &[Vec<LocalFunctionId>],
        env: ModuleEnv<'_>,
        external: &dyn Fn(FunctionId) -> Option<FunctionId>,
    ) -> Self {
        let module = env.current;
        let mut rank = vec![0; bodies.len()];
        for (index, component) in components.iter().enumerate() {
            for id in component {
                rank[id.as_index()] = index;
            }
        }
        let mut pairs = module
            .subscripts
            .iter()
            .filter_map(|subscript| {
                let ref_member = subscript.ref_member.as_ref()?.function;
                let mut_member = subscript.mut_member.as_ref()?.function;
                (ref_member != mut_member).then_some((ref_member, mut_member))
            })
            .collect::<Vec<_>>();
        pairs.sort_by_key(|(ref_member, mut_member)| {
            rank[ref_member.as_index()].max(rank[mut_member.as_index()])
        });

        let mut shared = Self::default();
        for (ref_member, mut_member) in pairs {
            let body = |id: LocalFunctionId| {
                let body = bodies[id].as_ref()?;
                (body.result_convention() == CallResultConvention::ADDRESSOR_PLACE).then_some(body)
            };
            let (Some(ref_body), Some(mut_body)) = (body(ref_member), body(mut_member)) else {
                continue;
            };
            let ref_member_of = |callee: FunctionId| {
                if callee.module == module.module_id() {
                    let member = shared.ref_member_of(callee.function)?;
                    Some(FunctionId::new(callee.module, member))
                } else {
                    external(callee)
                }
            };
            if same_code(ref_body, mut_body, &ref_member_of, env) {
                shared.ref_member_of.insert(mut_member, ref_member);
            }
        }
        shared
    }

    /// The `ref` member that is the same code as the `mut` member `id`.
    pub(crate) fn ref_member_of(&self, id: LocalFunctionId) -> Option<LocalFunctionId> {
        self.ref_member_of.get(&id).copied()
    }
}

/// Whether two functions are the same code, whether they take an argument by value or `&mut`.
fn same_code(
    left: &Function,
    right: &Function,
    ref_member_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    env: ModuleEnv<'_>,
) -> bool {
    let parameters = |function: &Function| {
        let kind = |kind| match kind {
            ParameterKind::Place(_) => ParameterKind::Place(ArgConvention::Let),
            kind => kind,
        };
        let parameters = function.parameters().iter();
        parameters
            .map(|parameter| (parameter.ty, kind(parameter.kind)))
            .collect::<Vec<_>>()
    };
    let block = |function: &Function, id| {
        let (mut operations, mut terminator) = function.block(id).clone().into_parts();
        for operation in operations.iter_mut().chain(invoked(&mut terminator)) {
            share_member(operation, ref_member_of, env);
        }
        BasicBlock::new(operations, terminator)
    };
    left.result_convention() == right.result_convention()
        && left.direct_result_type() == right.direct_result_type()
        && left.constants() == right.constants()
        && parameters(left) == parameters(right)
        && left.blocks().count() == right.blocks().count()
        && left.blocks().all(|id| block(left, id) == block(right, id))
}

/// The `ref` member to call instead of the `mut` member that `operation` calls, if they are the
/// same code, and the type of that call.
fn shared_member(
    operation: &Operation,
    ref_member_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    env: ModuleEnv<'_>,
) -> Option<(FunctionId, B<CallImplType>)> {
    let (OperationKind::Call { ty, metadata, .. }, Some(mir::Value::Function(callee))) =
        (&operation.kind, operation.operands.first())
    else {
        return None;
    };
    let ref_member = ref_member_of(*callee)?;
    let definition = &env
        .module_by_id(ref_member.module)
        .and_then(|module| module.get_function_by_id(ref_member.function))
        .expect("a member of a subscript is a function of its module")
        .definition;
    let mut shared_ty = ty.clone();
    for (arg, declared) in shared_ty
        .fn_ty
        .args
        .iter_mut()
        .zip(&definition.ty_scheme.ty.args)
    {
        arg.mut_ty = declared.mut_ty;
    }
    // A call of a generic member can pass by value, as a scalar, what it passes as `&mut` in a
    // place: the two calls then differ, although the members do not.
    let passed_alike = (0..ty.fn_ty.args.len()).all(|index| {
        accepts_value_argument(ty, metadata.as_deref(), index, &env)
            == accepts_value_argument(&shared_ty, metadata.as_deref(), index, &env)
    });
    passed_alike.then_some((ref_member, shared_ty))
}

/// Makes `operation` call the `ref` member if it calls a `mut` member that is the same code.
fn share_member(
    operation: &mut Operation,
    ref_member_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    env: ModuleEnv<'_>,
) {
    if let Some((ref_member, shared_ty)) = shared_member(operation, ref_member_of, env)
        && let OperationKind::Call { ty, .. } = &mut operation.kind
    {
        operation.operands[0] = mir::Value::Function(ref_member);
        *ty = shared_ty;
    }
}

fn invoked(terminator: &mut Terminator) -> Option<&mut Operation> {
    match &mut terminator.kind {
        TerminatorKind::Invoke { operation, .. } => Some(operation),
        _ => None,
    }
}

/// Calls the `ref` member wherever `func` calls a `mut` member that is the same code.
pub(crate) fn call_shared_members(
    func: &Function,
    ref_member_of: &dyn Fn(FunctionId) -> Option<FunctionId>,
    env: ModuleEnv<'_>,
) -> Option<Function> {
    let calls = func.blocks().any(|id| {
        let block = func.block(id);
        let invoked = match &block.terminator().kind {
            TerminatorKind::Invoke { operation, .. } => Some(operation),
            _ => None,
        };
        let mut operations = block.operations().iter().chain(invoked);
        operations.any(|operation| shared_member(operation, ref_member_of, env).is_some())
    });
    if !calls {
        return None;
    }
    let mut edit = FunctionEdit::new(func.clone());
    for id in func.blocks() {
        let block = edit.block_mut(id);
        let invoked = invoked(&mut block.terminator);
        for operation in block.operations.iter_mut().chain(invoked) {
            share_member(operation, ref_member_of, env);
        }
    }
    Some(edit.finish(env))
}
