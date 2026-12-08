// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Binary bounds of regular type graphs, including symbolic graphs whose
//! constructor decisions are already known. This module does not select
//! inference solutions: a computed join remains only a lower bound.
//!
//! Product states contain two input nodes and a polarity. Construction is
//! iterative, including failure propagation: an unrepresentable join can be
//! discovered after a recursive backedge has already been visited. Failed joins
//! invalidate enclosing joins and collapse enclosing meets to Never.

use std::mem;

use crate::{
    FxHashMap, FxHashSet, cached_primitive_ty,
    module::SubscriptMemberKind,
    types::{
        effects::EffType,
        mutability::MutType,
        r#type::{
            FnArgType, SubscriptArgType, SubscriptMemberType, SubscriptResultConvention,
            SubscriptType, Type, TypeKind, TypeLimitExceeded, store_types,
        },
        type_like::TypeLike,
    },
};

use super::unify::{SubOrSameType, UnifiedTypeInference};
#[cfg(test)]
use crate::parser::location::Location;

/// A sufficient, substitution-stable condition for `ty <: a` to force `a = ty`.
/// Named parameters (including effects) are invariant in `unify_type_structure`.
/// Revisit this predicate if named variance is introduced. Other products preserve
/// their constructor and are maximal when every covariant child is maximal.
/// Callables and bottom can widen; unknown leaves must remain undecided.
pub(super) fn is_maximal(ty: Type) -> bool {
    let kind = ty.data();
    match &*kind {
        TypeKind::Named(_) => return true,
        TypeKind::Native(native) if native.arguments.is_empty() => return true,
        TypeKind::Variable(_)
        | TypeKind::Never
        | TypeKind::Function(_)
        | TypeKind::Subscript(_) => {
            return false;
        }
        _ => {}
    }
    let mut pending = Vec::new();
    kind.for_each_inner_type(|child| pending.push(child));
    drop(kind);
    if pending.is_empty() {
        return true;
    }
    let mut visited = FxHashSet::from_iter([ty]);
    while let Some(child) = pending.pop() {
        if !visited.insert(child) {
            continue;
        }
        let kind = child.data();
        match &*kind {
            TypeKind::Named(_) => {}
            TypeKind::Variable(_)
            | TypeKind::Never
            | TypeKind::Function(_)
            | TypeKind::Subscript(_) => {
                return false;
            }
            _ => kind.for_each_inner_type(|child| pending.push(child)),
        }
    }
    true
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum BoundOperation {
    Join,
    Meet,
}

impl BoundOperation {
    fn dual(self) -> Self {
        match self {
            Self::Join => Self::Meet,
            Self::Meet => Self::Join,
        }
    }

    fn effects(self, left: &EffType, right: &EffType) -> EffType {
        match self {
            Self::Join => left.union(right),
            Self::Meet => left.intersection(right),
        }
    }
}

/// A relation between two types that a join or meet needs, and that depends on their unknowns: the
/// bound holds once the relation does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Required {
    pub(super) left: Type,
    pub(super) right: Type,
    pub(super) relation: SubOrSameType,
}

/// What a join or meet does when a question it asks depends on the unknowns of its operands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Need {
    /// The answer `false` has a fallback which holds for every instantiation, such as dropping a
    /// writable member: a choice that publication makes, see [`Product::publishing`].
    Optional,
    /// The state that asks has no fallback: the relation is required if the bound cannot exist
    /// without that state, see [`Required`]; otherwise it is optional, and the state fails if
    /// publication answers "no".
    Required,
}

/// Why a bound has no result yet, or none at all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BoundError {
    /// A constructor decision is unknown: the bound may have a result once it is known.
    Unresolved,
    /// Only answers that publication gives are unknown: the bound has a result then, see
    /// [`Product::publishing`].
    AwaitsPublication,
    /// The bound would be too large a type: a product of two recursive types has a member per
    /// pair of their members, so it can exceed the height limit although they do not.
    TooLarge(TypeLimitExceeded),
}

type EffectMeet<'a> = Option<&'a mut dyn FnMut(&EffType, &EffType) -> EffType>;

/// The members of two subscript types and of their bound.
#[derive(Clone, Copy)]
struct SubscriptMembers<'a> {
    left: &'a [SubscriptMemberKind],
    right: &'a [SubscriptMemberKind],
    bound: &'a [SubscriptMemberKind],
}

/// The exact lattice bound: `None` means the join is unrepresentable, while a
/// binary meet always has a result. Reject unknowns even in identical inputs:
/// equality does not make them ground.
#[cfg(test)]
pub(super) fn ground_bound(
    left: Type,
    right: Type,
    operation: BoundOperation,
) -> Result<Option<Type>, BoundError> {
    if !left.is_constant() || !right.is_constant() {
        return Err(BoundError::Unresolved);
    }
    bound_product(
        left,
        right,
        operation,
        BoundContext::default(),
        false,
        &mut Vec::new(),
    )
}

/// Stands for a meet of incompatible types while selection folds a variable's
/// upper bounds. A bound that is `Never` at the same position justifies it:
/// their meet is `Never`. Meeting anything else keeps it, so the fold's
/// outcome does not depend on the order of the bounds. It never escapes
/// selection.
struct CollapsedMeet;

pub(super) fn collapsed_meet() -> Type {
    cached_primitive_ty!(CollapsedMeet)
}

/// The bound that selection may choose for a variable. Unlike the lattice
/// meet, a meet of incompatible types is `collapsed_meet()` rather than
/// `Never`: `Never` is their only common subtype, and choosing it would use
/// bottom as an inference wildcard. A join's collapsed meet remains `Never`:
/// that `Never` is a callable argument. The relations that the bound requires beyond those that
/// `context` assumes are added to `required`.
pub(super) fn selected_bound(
    left: Type,
    right: Type,
    operation: BoundOperation,
    context: BoundContext<'_, '_>,
    required: &mut Vec<Required>,
) -> Result<Option<Type>, BoundError> {
    bound_product(left, right, operation, context, true, required)
}

/// How a join or meet is formed, apart from its operands.
#[derive(Default)]
pub(super) struct BoundContext<'a, 'b> {
    /// Gives the meet of two effects that contain variables; without it, such a meet leaves the
    /// bound unresolved.
    pub(super) effect_meet: EffectMeet<'a>,
    /// Whether types are being published, see [`Product::publishing`].
    pub(super) publishing: bool,
    /// The relations that the bound may assume to hold, see [`Required`].
    pub(super) assumed: &'b [Required],
}

/// A symbolic product is usable only when every constructor decision is known.
/// Identical symbolic leaves and bottom identities are exact for every
/// instantiation. An undecidable equality or meet blocks the whole operation;
/// it must not be mistaken for a failed join and collapse an enclosing meet.
fn bound_product(
    left: Type,
    right: Type,
    operation: BoundOperation,
    context: BoundContext<'_, '_>,
    mark_collapsed_meet: bool,
    required: &mut Vec<Required>,
) -> Result<Option<Type>, BoundError> {
    let BoundContext {
        effect_meet,
        publishing,
        assumed,
    } = context;
    let mut product = Product {
        effect_meet,
        publishing,
        assumed,
        ..Product::default()
    };
    let root = product.request(left, right, operation);
    if root.world().is_some() {
        return Ok(Some(root));
    }
    let mut index = 0;
    while index < product.states.len() {
        let (left, right, operation) = product.states[index];
        product.state = index;
        product.kinds[index] = product.expand(left, right, operation);
        index += 1;
    }
    if product.unresolved {
        return Err(BoundError::Unresolved);
    }
    // A relation that a state requires is required by the bound only if the bound cannot exist
    // without that state. Under a meet, a failed state is a collapse, reported unless another
    // bound justifies it. Under a join, a failed state removes the bound, unless an enclosing
    // meet takes `Never` instead: so a meet state, or a join state below one, has a fallback.
    let binding = match operation {
        BoundOperation::Meet => vec![true; product.states.len()],
        BoundOperation::Join => {
            let mut binding = vec![false; product.states.len()];
            let mut stack = vec![root.index() as usize];
            binding[root.index() as usize] = true;
            while let Some(index) = stack.pop() {
                if let Some(kind) = &product.kinds[index] {
                    kind.for_each_inner_type(|child| {
                        if child.world().is_none() {
                            let child = child.index() as usize;
                            if product.states[child].2 == BoundOperation::Join
                                && !mem::replace(&mut binding[child], true)
                            {
                                stack.push(child);
                            }
                        }
                    });
                }
            }
            binding
        }
    };
    for &(state, _) in &product.required {
        if !binding[state] {
            if publishing {
                product.kinds[state] = None;
            } else {
                product.awaits_publication = true;
            }
        }
    }
    if product.awaits_publication {
        return Err(BoundError::AwaitsPublication);
    }

    // Only failure of a join propagates: a failed meet has the valid result
    // Never. A queue visits each reverse edge at most once.
    let mut parents = vec![Vec::new(); product.states.len()];
    let mut failed = vec![false; product.states.len()];
    let mut queue = Vec::new();
    for (index, kind) in product.kinds.iter().enumerate() {
        if let Some(kind) = kind {
            kind.for_each_inner_type(|child| {
                if child.world().is_none() {
                    parents[child.index() as usize].push(index);
                }
            });
        } else {
            failed[index] = true;
            if product.states[index].2 == BoundOperation::Join {
                queue.push(index);
            }
        }
    }
    while let Some(child) = queue.pop() {
        for &parent in &parents[child] {
            if !failed[parent] {
                failed[parent] = true;
                if product.states[parent].2 == BoundOperation::Join {
                    queue.push(parent);
                }
            }
        }
    }
    let root_index = root.index() as usize;
    if failed[root_index] && operation == BoundOperation::Join {
        return Ok(None);
    }
    // Under a meet, every meet state shares the root's polarity, and a failed
    // join can only be absorbed by collapsing an enclosing meet.
    let collapsed = if mark_collapsed_meet && operation == BoundOperation::Meet {
        collapsed_meet().data().clone()
    } else {
        TypeKind::Never
    };
    // Only the states that the bound keeps require their relations.
    let mut kept = vec![false; product.states.len()];
    let mut stack = vec![root_index];
    kept[root_index] = true;
    while let Some(index) = stack.pop() {
        if let Some(kind) = product.kinds[index].as_ref().filter(|_| !failed[index]) {
            kind.for_each_inner_type(|child| {
                if child.world().is_none() && !mem::replace(&mut kept[child.index() as usize], true)
                {
                    stack.push(child.index() as usize);
                }
            });
        }
    }
    let kept_required = product
        .required
        .iter()
        .filter(|(state, _)| kept[*state] && !failed[*state])
        .map(|(_, relation)| *relation);
    let kept_required: Vec<_> = kept_required.collect();
    let kinds: Vec<_> = product
        .kinds
        .into_iter()
        .enumerate()
        .map(|(index, kind)| {
            if failed[index] {
                collapsed.clone()
            } else {
                kind.expect("successful product state has a constructor")
            }
        })
        .collect();
    // A collapsed meet disconnects its former children. Do not publish those
    // abandoned product states into the session's permanent type universe.
    let reachable = reachable_product(root, kinds);
    log::trace!(
        "type product: {} pair states, {} reachable nodes",
        product.states.len(),
        reachable.len()
    );
    let ty = store_types(&reachable)[0];
    ty.check_limits().map_err(BoundError::TooLarge)?;
    required.extend(kept_required);
    Ok(Some(ty))
}

/// Compact the finished graph, preserving global children and recursive edges.
/// Discovery assigns the root index zero before following any backedge.
fn reachable_product(root: Type, mut kinds: Vec<TypeKind>) -> Vec<TypeKind> {
    let root = root.index() as usize;
    let mut remapping = vec![None; kinds.len()];
    let mut reachable = vec![root];
    remapping[root] = Some(Type::new_local(0));
    let mut cursor = 0;
    while cursor < reachable.len() {
        kinds[reachable[cursor]].for_each_inner_type(|child| {
            if child.world().is_none() {
                let child = child.index() as usize;
                if remapping[child].is_none() {
                    remapping[child] = Some(Type::new_local(reachable.len() as u32));
                    reachable.push(child);
                }
            }
        });
        cursor += 1;
    }
    reachable
        .into_iter()
        .map(|index| {
            let mut kind = mem::replace(&mut kinds[index], TypeKind::Never);
            kind.for_each_inner_type_mut(|child| {
                if child.world().is_none() {
                    *child =
                        remapping[child.index() as usize].expect("reachable child has a new index");
                }
            });
            kind
        })
        .collect()
}

#[derive(Default)]
struct Product<'a, 'b> {
    effect_meet: EffectMeet<'a>,
    /// Whether types are being published: the unknowns that are left are then generic, and no
    /// later decision tells how they relate. So a question whose answer depends on them takes the
    /// answer `false` where that has a fallback which holds for every instantiation.
    publishing: bool,
    unresolved: bool,
    /// Whether, before publication, an answer was given as publication would give it.
    awaits_publication: bool,
    /// The relations assumed to hold, see [`selected_bound`].
    assumed: &'b [Required],
    /// The relations required so far, each with the state that requires it.
    required: Vec<(usize, Required)>,
    /// The state being expanded.
    state: usize,
    indices: FxHashMap<(Type, Type, BoundOperation), Type>,
    states: Vec<(Type, Type, BoundOperation)>,
    kinds: Vec<Option<TypeKind>>,
}

impl Product<'_, '_> {
    fn request(&mut self, left: Type, right: Type, operation: BoundOperation) -> Type {
        if left == right {
            return left;
        }
        if left == Type::never() || right == Type::never() {
            return match operation {
                BoundOperation::Join if left == Type::never() => right,
                BoundOperation::Join => left,
                BoundOperation::Meet => Type::never(),
            };
        }
        let key = (left, right, operation);
        if let Some(&ty) = self.indices.get(&key) {
            return ty;
        }
        let ty = Type::new_local(self.states.len() as u32);
        self.indices.insert(key, ty);
        self.states.push(key);
        self.kinds.push(None);
        ty
    }

    /// Whether `left` and `right` are the same type for every instantiation of their unknowns,
    /// see [`Self::relates`].
    fn same(&mut self, left: Type, right: Type, need: Need) -> Option<bool> {
        self.relates(left, right, SubOrSameType::SameType, need)
    }

    /// Whether `left` is a subtype of `right` for every instantiation of their unknowns, see
    /// [`Self::relates`].
    fn subtype(&mut self, left: Type, right: Type, need: Need) -> Option<bool> {
        self.relates(left, right, SubOrSameType::SubType, need)
    }

    /// Whether `left` relates to `right` by `relation` for every instantiation of their unknowns.
    /// If that depends on them, what `need` tells: an optional relation is `false`, and before
    /// publication the product is then only formed to tell whether publication can form it; a
    /// required relation is `true`, and the bound requires it.
    fn relates(
        &mut self,
        left: Type,
        right: Type,
        relation: SubOrSameType,
        need: Need,
    ) -> Option<bool> {
        match UnifiedTypeInference::relates_for_every_instantiation(
            self.assumed,
            left,
            right,
            relation,
        ) {
            None if need == Need::Optional => {
                self.awaits_publication |= !self.publishing;
                Some(false)
            }
            None => {
                let required = Required {
                    left,
                    right,
                    relation,
                };
                self.required.push((self.state, required));
                Some(true)
            }
            answer => answer,
        }
    }

    fn args(
        &mut self,
        left: &mut [FnArgType],
        right: &[FnArgType],
        operation: BoundOperation,
    ) -> Option<()> {
        if left.len() != right.len() {
            return None;
        }
        for (left, right) in left.iter_mut().zip(right) {
            if left.mut_ty.is_variable() || right.mut_ty.is_variable() {
                self.unresolved = true;
                return None;
            }
            let left_mut = left.mut_ty == MutType::mutable();
            let right_mut = right.mut_ty == MutType::mutable();
            match operation {
                BoundOperation::Join if left_mut || right_mut => {
                    // A writable implementation fixes both the read and write
                    // type. Every read-only contributor must accept that type.
                    let fixed = if left_mut { left.ty } else { right.ty };
                    let compatible = if left_mut && right_mut {
                        self.same(left.ty, right.ty, Need::Required)?
                    } else {
                        self.subtype(
                            fixed,
                            if left_mut { right.ty } else { left.ty },
                            Need::Required,
                        )?
                    };
                    if !compatible {
                        return None;
                    }
                    left.ty = fixed;
                    left.mut_ty = MutType::mutable();
                }
                // Arguments that both sides take mutably keep that mode if they have one type.
                BoundOperation::Meet
                    if left_mut
                        && right_mut
                        && (left.ty == right.ty
                            || self.same(left.ty, right.ty, Need::Optional)?) => {}
                _ => {
                    left.ty = self.request(left.ty, right.ty, operation.dual());
                    left.mut_ty = MutType::constant();
                }
            }
        }
        Some(())
    }

    /// The bound of the arguments of two subscript types, each related on the members that
    /// the expected type has, as `unify_type_structure` does.
    fn subscript_args(
        &mut self,
        left: &mut [SubscriptArgType],
        right: &[SubscriptArgType],
        members: SubscriptMembers<'_>,
        operation: BoundOperation,
    ) -> Option<()> {
        use SubscriptMemberKind::*;
        let mutable = |arg: &SubscriptArgType, kind| arg.mut_ty(kind) == MutType::mutable();
        let in_left = |kind| members.left.contains(&kind);
        let in_right = |kind| members.right.contains(&kind);
        for (left, right) in left.iter_mut().zip(right) {
            let modes = [
                left.ref_mut_ty,
                left.mut_mut_ty,
                right.ref_mut_ty,
                right.mut_mut_ty,
            ];
            if modes.iter().any(MutType::is_variable) {
                self.unresolved = true;
                return None;
            }
            let (ty, modes) = match operation {
                // In each member, the bound takes the argument mutably if either side does. A
                // side that takes it mutably in a member of the bound fixes its type, which the
                // other side accepts, see `shares_mutable_args`.
                BoundOperation::Join => {
                    let left_mut = members.bound.iter().any(|&kind| mutable(left, kind));
                    let right_mut = members.bound.iter().any(|&kind| mutable(right, kind));
                    let ty = if left_mut {
                        left.ty
                    } else if right_mut {
                        right.ty
                    } else {
                        self.request(left.ty, right.ty, BoundOperation::Meet)
                    };
                    let modes = [Ref, Mut].map(|kind| mutable(left, kind) || mutable(right, kind));
                    (ty, modes)
                }
                // In each member, the bound takes the argument mutably at most as each side that
                // has the member does, and then has the type of these sides. So a member of both
                // sides takes it mutably only if they have the same type, and a member of one
                // side only if the type of that side accepts the type of the other.
                BoundOperation::Meet => {
                    let cap = |kind| {
                        (in_left(kind) || in_right(kind))
                            && (!in_left(kind) || mutable(left, kind))
                            && (!in_right(kind) || mutable(right, kind))
                    };
                    if left.ty == right.ty || self.same(left.ty, right.ty, Need::Optional)? {
                        (left.ty, [Ref, Mut].map(cap))
                    } else {
                        let left_only = |kind| in_left(kind) && !in_right(kind);
                        let right_only = |kind| in_right(kind) && !in_left(kind);
                        let left_mut = [Ref, Mut]
                            .into_iter()
                            .any(|kind| left_only(kind) && cap(kind));
                        let right_mut = [Ref, Mut]
                            .into_iter()
                            .any(|kind| right_only(kind) && cap(kind));
                        let keep_left =
                            left_mut && self.subtype(right.ty, left.ty, Need::Optional)?;
                        let keep_right =
                            right_mut && self.subtype(left.ty, right.ty, Need::Optional)?;
                        let ty = if keep_left {
                            left.ty
                        } else if keep_right {
                            right.ty
                        } else {
                            self.request(left.ty, right.ty, BoundOperation::Join)
                        };
                        let modes = [Ref, Mut].map(|kind| {
                            cap(kind)
                                && ((keep_left && left_only(kind))
                                    || (keep_right && right_only(kind)))
                        });
                        (ty, modes)
                    }
                }
            };
            *left = SubscriptArgType {
                ty,
                ref_mut_ty: modes[0].into(),
                mut_mut_ty: modes[1].into(),
            };
        }
        Some(())
    }

    /// Whether a join of two subscript types can have the member `kind`: an argument that a
    /// side takes mutably there fixes its type, which the other side must accept, as for a
    /// function. `None` if that is not known yet.
    fn shares_mutable_args(
        &mut self,
        left: &[SubscriptArgType],
        right: &[SubscriptArgType],
        kind: SubscriptMemberKind,
    ) -> Option<bool> {
        for (left, right) in left.iter().zip(right) {
            let (left_mode, right_mode) = (left.mut_ty(kind), right.mut_ty(kind));
            if left_mode.is_variable() || right_mode.is_variable() {
                self.unresolved = true;
                return None;
            }
            let left_mut = left_mode == MutType::mutable();
            let right_mut = right_mode == MutType::mutable();
            if !(left_mut || right_mut) {
                continue;
            }
            let shared = match (left_mut, right_mut) {
                (true, true) => self.same(left.ty, right.ty, Need::Optional)?,
                (true, false) => self.subtype(left.ty, right.ty, Need::Optional)?,
                _ => self.subtype(right.ty, left.ty, Need::Optional)?,
            };
            if !shared {
                return Some(false);
            }
        }
        Some(true)
    }

    fn effect_bound(
        &mut self,
        left: &EffType,
        right: &EffType,
        operation: BoundOperation,
    ) -> Option<EffType> {
        if operation == BoundOperation::Meet
            && left != right
            && (left.has_variables() || right.has_variables())
        {
            if let Some(meet) = &mut self.effect_meet {
                Some(meet(left, right))
            } else {
                self.unresolved = true;
                None
            }
        } else {
            Some(operation.effects(left, right))
        }
    }

    fn member_bound(
        &mut self,
        left: &Option<SubscriptMemberType>,
        right: &Option<SubscriptMemberType>,
        operation: BoundOperation,
    ) -> Option<Option<SubscriptMemberType>> {
        let mut result = member_bound(left, right, operation);
        if let (Some(left), Some(right), Some(result)) = (left, right, &mut result) {
            result.effects = self.effect_bound(&left.effects, &right.effects, operation)?;
        }
        Some(result)
    }

    fn expand(&mut self, left: Type, right: Type, operation: BoundOperation) -> Option<TypeKind> {
        use TypeKind::*;
        let ground = left.is_constant() && right.is_constant();
        let mut left = left.data().clone();
        let right = right.data().clone();
        match (&mut left, &right) {
            (Variable(_), _) | (_, Variable(_)) => {
                self.unresolved = true;
                return None;
            }
            (Native(left), Native(right))
                if left.bare_ty == right.bare_ty
                    && left.arguments.len() == right.arguments.len() =>
            {
                for (left, right) in left.arguments.iter_mut().zip(&right.arguments) {
                    *left = self.request(*left, *right, operation);
                }
            }
            (Tuple(left), Tuple(right)) if left.len() == right.len() => {
                for (left, right) in left.iter_mut().zip(right) {
                    *left = self.request(*left, *right, operation);
                }
            }
            (Record(left), Record(right)) | (Variant(left), Variant(right))
                if left.len() == right.len()
                    && left
                        .iter()
                        .zip(right)
                        .all(|(left, right)| left.0 == right.0) =>
            {
                for (left, right) in left.iter_mut().zip(right) {
                    left.1 = self.request(left.1, right.1, operation);
                }
            }
            (Function(left), Function(right)) => {
                self.args(&mut left.args, &right.args, operation)?;
                left.ret = self.request(left.ret, right.ret, operation);
                left.effects = self.effect_bound(&left.effects, &right.effects, operation)?;
            }
            (Subscript(left), Subscript(right)) => {
                if left.args.len() != right.args.len() {
                    return None;
                }
                let left_members = left.member_kinds().collect::<Vec<_>>();
                let right_members = right.member_kinds().collect::<Vec<_>>();
                let left_writable = left.mut_member.is_some();
                let right_writable = right.mut_member.is_some();
                left.ref_member =
                    self.member_bound(&left.ref_member, &right.ref_member, operation)?;
                left.mut_member = if operation == BoundOperation::Join
                    && left_writable
                    && right_writable
                    && !self.same(left.ret, right.ret, Need::Optional)?
                {
                    // Differently typed storage cannot share a writable view.
                    None
                } else {
                    self.member_bound(&left.mut_member, &right.mut_member, operation)?
                };
                if operation == BoundOperation::Join {
                    // Nor can a member through which the sides cannot share an argument.
                    use SubscriptMemberKind::*;
                    if left.ref_member.is_some()
                        && !self.shares_mutable_args(&left.args, &right.args, Ref)?
                    {
                        left.ref_member = None;
                    }
                    if left.mut_member.is_some()
                        && !self.shares_mutable_args(&left.args, &right.args, Mut)?
                    {
                        left.mut_member = None;
                    }
                }
                let members = SubscriptMembers {
                    left: &left_members,
                    right: &right_members,
                    bound: &left.member_kinds().collect::<Vec<_>>(),
                };
                self.subscript_args(&mut left.args, &right.args, members, operation)?;
                left.ret = match operation {
                    BoundOperation::Meet if left_writable || right_writable => {
                        // A lower bound must retain every required mutable
                        // member, whose result storage type is fixed exactly.
                        let fixed = if left_writable { left.ret } else { right.ret };
                        let compatible = if left_writable && right_writable {
                            self.same(left.ret, right.ret, Need::Required)?
                        } else {
                            self.subtype(
                                fixed,
                                if left_writable { right.ret } else { left.ret },
                                Need::Required,
                            )?
                        };
                        if !compatible {
                            return None;
                        }
                        fixed
                    }
                    _ => self.request(left.ret, right.ret, operation),
                };
                // Built anew, as a type that lacks a member is built.
                **left = SubscriptType::new(
                    mem::take(&mut left.args),
                    left.ret,
                    left.ref_member.take(),
                    left.mut_member.take(),
                );
            }
            // Nominal parameters (including effects) are invariant. Equal
            // ground types were handled by request before constructing a state.
            (Named(left), Named(right)) if left.def == right.def => {
                if !ground {
                    self.unresolved = true;
                }
                return None;
            }
            _ => return None,
        }
        Some(left)
    }
}

#[cfg(test)]
fn ground_subtype(left: Type, right: Type) -> bool {
    let span = Location::new_synthesized();
    UnifiedTypeInference::default()
        .unify_sub_type(left, span, right, span)
        .is_ok()
}

fn member_bound(
    left: &Option<SubscriptMemberType>,
    right: &Option<SubscriptMemberType>,
    operation: BoundOperation,
) -> Option<SubscriptMemberType> {
    use BoundOperation::*;
    use SubscriptResultConvention::*;
    match (left, right) {
        (Some(left), Some(right)) => Some(SubscriptMemberType {
            effects: operation.effects(&left.effects, &right.effects),
            result_convention: match operation {
                Join if left.result_convention == AddressorPlace
                    && right.result_convention == AddressorPlace =>
                {
                    AddressorPlace
                }
                Join => YieldedOnce,
                Meet if left.result_convention == YieldedOnce
                    && right.result_convention == YieldedOnce =>
                {
                    YieldedOnce
                }
                Meet => AddressorPlace,
            },
        }),
        (left, right) => match operation {
            Join => None,
            Meet => left.as_ref().or(right.as_ref()).cloned(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        containers::b,
        std::{logic::bool_type, math::int_type},
        types::{
            effects::{EffectVar, PrimitiveEffect, effect, no_effects},
            r#type::{FnType, SubscriptType, TypeVar},
        },
    };
    use ustr::ustr;

    fn bound(left: Type, right: Type, operation: BoundOperation) -> Option<Type> {
        ground_bound(left, right, operation).unwrap()
    }

    #[test]
    fn maximal_bounds_preserve_invariant_unknowns_and_recursive_shapes() {
        use crate::std::array::array_type;
        let unknown = Type::variable_id(0);
        for ty in [
            int_type(),
            Type::unit(),
            array_type(unknown),
            array_type(Type::nullary_function_by_val(Type::never())),
            Type::tuple([int_type(), bool_type()]),
            recursive(&[int_type(), bool_type()]),
        ] {
            assert!(is_maximal(ty), "{ty:?}");
        }
        for ty in [
            unknown,
            Type::never(),
            Type::nullary_function_by_val(int_type()),
            Type::tuple([unknown]),
            Type::tuple([Type::never()]),
            recursive(&[int_type(), Type::never()]),
        ] {
            assert!(!is_maximal(ty), "{ty:?}");
        }
        let span = Location::new_synthesized();
        let mut inference = UnifiedTypeInference::new_with_ty_vars(2);
        let snapshot = inference.snapshot();
        inference
            .unify_sub_type(array_type(unknown), span, Type::variable_id(1), span)
            .unwrap();
        assert_eq!(
            inference.substitute_in_type(Type::variable_id(1)).unwrap(),
            array_type(unknown)
        );
        assert_eq!(inference.substitute_in_type(unknown).unwrap(), unknown);
        inference.rollback_to(snapshot);
        assert_eq!(
            inference.substitute_in_type(Type::variable_id(1)).unwrap(),
            Type::variable_id(1)
        );
    }

    #[test]
    fn ground_bounds_callable_read_write_model() {
        // Independent finite interpretation of read/write contracts. The three
        // callback behaviors are divergence, returning int, and returning bool;
        // primitive int/bool values occupy separate bits. This universe is
        // closed under representable binary joins and meets of argument types.
        let arguments = [
            (Type::never(), 0_u8),
            (int_type(), 1),
            (bool_type(), 2),
            (Type::nullary_function_by_val(Type::never()), 4),
            (Type::nullary_function_by_val(int_type()), 12),
            (Type::nullary_function_by_val(bool_type()), 20),
        ];
        let results = [(Type::never(), 0_u8), (int_type(), 1), (bool_type(), 2)];
        let effects = [
            no_effects(),
            effect(PrimitiveEffect::Read),
            effect(PrimitiveEffect::Fallible),
            effect(PrimitiveEffect::Read).union(&effect(PrimitiveEffect::Fallible)),
        ];
        let mut universe = vec![(Type::never(), None)];
        for (arg, read) in arguments {
            for mutable in [false, true] {
                for (ret, result) in results {
                    for (eff, effects) in effects.iter().enumerate() {
                        let ty = Type::function_type(FnType::new(
                            vec![FnArgType::new(
                                arg,
                                if mutable {
                                    MutType::mutable()
                                } else {
                                    MutType::constant()
                                },
                            )],
                            ret,
                            effects.clone(),
                        ));
                        universe.push((ty, Some((read, mutable, result, eff))));
                    }
                }
            }
        }
        let subset = |left, right| left & right == left;
        let relation: Vec<Vec<_>> = universe
            .iter()
            .map(|(_, left)| {
                universe
                    .iter()
                    .map(|(_, right)| match (left, right) {
                        (None, _) => true,
                        (_, None) => false,
                        (Some((lr, lm, lv, le)), Some((rr, rm, rv, re))) => {
                            (!lm || *rm)
                                && subset(*rr, *lr)
                                && (!lm || subset(*lr, *rr))
                                && subset(*lv, *rv)
                                && le & re == *le
                        }
                    })
                    .collect()
            })
            .collect();
        let indices: FxHashMap<_, _> = universe
            .iter()
            .enumerate()
            .map(|(i, (ty, _))| (*ty, i))
            .collect();
        for (a, (left, _)) in universe.iter().enumerate() {
            for (b, (right, _)) in universe.iter().enumerate() {
                assert_eq!(ground_subtype(*left, *right), relation[a][b]);
                for operation in [BoundOperation::Join, BoundOperation::Meet] {
                    let candidates: Vec<_> = (0..universe.len())
                        .filter(|&c| match operation {
                            BoundOperation::Join => relation[a][c] && relation[b][c],
                            BoundOperation::Meet => relation[c][a] && relation[c][b],
                        })
                        .collect();
                    let result = bound(*left, *right, operation);
                    match result {
                        Some(result) => {
                            let r = indices[&result];
                            assert!(
                                candidates.contains(&r),
                                "invalid {operation:?}: {left:?}, {right:?}"
                            );
                            assert!(
                                candidates.iter().all(|&c| match operation {
                                    BoundOperation::Join => relation[r][c],
                                    BoundOperation::Meet => relation[c][r],
                                }),
                                "non-extremal {operation:?}: {left:?}, {right:?}"
                            );
                        }
                        None => assert!(
                            candidates.is_empty(),
                            "missing {operation:?}: {left:?}, {right:?}"
                        ),
                    }
                    assert_eq!(result, bound(*right, *left, operation));
                }
            }
        }
    }

    fn recursive(payloads: &[Type]) -> Type {
        let mut graph = Vec::new();
        for (index, &payload) in payloads.iter().enumerate() {
            graph.push(TypeKind::Variant(vec![
                (ustr("End"), Type::unit()),
                (ustr("Step"), Type::new_local((2 * index + 1) as u32)),
            ]));
            graph.push(TypeKind::Tuple(vec![
                Type::new_local((2 * ((index + 1) % payloads.len())) as u32),
                payload,
            ]));
        }
        store_types(&graph)[0]
    }

    #[test]
    fn ground_bounds_recursive_products_preserve_distinct_states() {
        let bottom = recursive(&[Type::never()]);
        let alternating = recursive(&[int_type(), bool_type()]);
        assert_eq!(
            bound(bottom, alternating, BoundOperation::Join),
            Some(alternating)
        );
        assert_eq!(
            bound(bottom, alternating, BoundOperation::Meet),
            Some(bottom)
        );
        let left = recursive(&[int_type(), Type::never()]);
        let right = recursive(&[Type::never(), bool_type()]);
        assert_eq!(bound(left, right, BoundOperation::Join), Some(alternating));
        assert_eq!(bound(left, right, BoundOperation::Meet), Some(bottom));
        for operation in [BoundOperation::Join, BoundOperation::Meet] {
            assert_eq!(bound(left, right, operation), bound(right, left, operation));
            assert_eq!(bound(left, left, operation), Some(left));
            let unfolded = recursive(&[int_type(), Type::never(), int_type(), Type::never()]);
            assert_eq!(
                bound(unfolded, right, operation),
                bound(left, right, operation)
            );
        }
    }

    #[test_log::test]
    fn ground_bounds_coprime_recursive_stress() {
        // Coprime periods force a multiplicative product, with no unfolding
        // cutoff. The independent stream model also fixes the result period.
        let periods = |p: usize, q: usize| {
            let mut a = vec![Type::never(); p];
            let mut b = vec![Type::never(); q];
            a[0] = int_type();
            b[1] = int_type();
            let expected: Vec<_> = (0..p * q)
                .map(|i| {
                    if a[i % p] == int_type() || b[i % q] == int_type() {
                        int_type()
                    } else {
                        Type::never()
                    }
                })
                .collect();
            (recursive(&a), recursive(&b), expected)
        };
        // Two nodes per step: 2 × 5 × 7 members, within the height limit.
        let (left, right, expected) = periods(5, 7);
        let expected = recursive(&expected);
        for (left, right) in [(left, right), (right, left)] {
            assert_eq!(bound(left, right, BoundOperation::Join), Some(expected));
        }
        // 2 × 17 × 19 members are beyond it, although each input is within it.
        let (left, right, _) = periods(17, 19);
        assert!(matches!(
            ground_bound(left, right, BoundOperation::Join),
            Err(BoundError::TooLarge(TypeLimitExceeded::Height(_)))
        ));
        // So is an acyclic type around them, which inherits the height of their product.
        let wrap = |ty| TypeKind::Tuple(vec![ty]).store();
        assert!(matches!(
            ground_bound(wrap(left), wrap(right), BoundOperation::Join),
            Err(BoundError::TooLarge(TypeLimitExceeded::Height(_)))
        ));
    }

    #[test]
    fn ground_bounds_recursive_failures_propagate_through_backedges() {
        let left = recursive(&[int_type()]);
        let right = recursive(&[int_type(), bool_type()]);
        assert_eq!(bound(left, right, BoundOperation::Join), None);
        // A failed argument join collapses the enclosing function meet, but a
        // covariant tuple's Never child must not collapse its enclosing tuple.
        let left_fn = Type::function_by_val([left], int_type());
        let right_fn = Type::function_by_val([right], int_type());
        assert_eq!(
            bound(left_fn, right_fn, BoundOperation::Meet),
            Some(Type::never())
        );
        assert_eq!(
            bound(
                TypeKind::Tuple(vec![left_fn]).store(),
                TypeKind::Tuple(vec![right_fn]).store(),
                BoundOperation::Meet
            ),
            Some(TypeKind::Tuple(vec![Type::never()]).store()),
        );
    }

    #[test]
    fn ground_bounds_publication_prunes_abandoned_states_and_remaps_cycles() {
        // A collapsed meet is represented by node 3. Its old subtree (0, 1)
        // has become unreachable. Root 2 and the 2 <-> 4 cycle must be remapped
        // without changing the already interned global child.
        let graph = vec![
            TypeKind::Tuple(vec![Type::new_local(1)]),
            TypeKind::Tuple(vec![Type::new_local(0), bool_type()]),
            TypeKind::Tuple(vec![Type::new_local(3), Type::new_local(4), int_type()]),
            TypeKind::Never,
            TypeKind::Variant(vec![
                (ustr("End"), Type::unit()),
                (ustr("Next"), Type::new_local(2)),
            ]),
        ];
        let retained = reachable_product(Type::new_local(2), graph);
        assert_eq!(
            retained,
            vec![
                TypeKind::Tuple(vec![Type::new_local(1), Type::new_local(2), int_type()]),
                TypeKind::Never,
                TypeKind::Variant(vec![
                    (ustr("End"), Type::unit()),
                    (ustr("Next"), Type::new_local(0))
                ]),
            ]
        );
        assert_eq!(
            reachable_product(
                Type::new_local(1),
                vec![TypeKind::Tuple(vec![bool_type()]), TypeKind::Never]
            ),
            vec![TypeKind::Never]
        );
    }

    #[test]
    fn ground_bounds_contravariant_cycles_can_collapse_inside_a_product() {
        let recursive_callback = |ret| {
            store_types(&[
                TypeKind::Variant(vec![
                    (ustr("End"), Type::unit()),
                    (ustr("Step"), Type::new_local(1)),
                ]),
                TypeKind::Function(b(FnType::new(
                    vec![FnArgType::new_by_val(Type::new_local(0))],
                    ret,
                    no_effects(),
                ))),
            ])[0]
        };
        let left = recursive_callback(int_type());
        let right = recursive_callback(bool_type());
        assert_eq!(bound(left, right, BoundOperation::Join), None);
        let expected = Type::variant(vec![
            (ustr("End"), Type::unit()),
            (ustr("Step"), Type::never()),
        ]);
        assert_eq!(bound(left, right, BoundOperation::Meet), Some(expected));
        assert!(ground_subtype(expected, left));
        assert!(ground_subtype(expected, right));
    }

    #[test]
    fn ground_bounds_periodic_graphs_match_sequence_model() {
        // Model the infinite payload sequences, independently of graph pairing
        // and interning. A common period is enough to compare every position.
        // Three positions include coprime periods, repetition and phase shifts.
        let mut sequences = Vec::new();
        let atoms = [Type::never(), int_type(), bool_type()];
        for length in 1..=3 {
            for mut code in 0..3_usize.pow(length) {
                let mut sequence = Vec::new();
                for _ in 0..length {
                    sequence.push(atoms[code % 3]);
                    code /= 3;
                }
                sequences.push((recursive(&sequence), sequence));
            }
        }
        for (left, a) in &sequences {
            for (right, b) in &sequences {
                let period = a.len() * b.len();
                for op in [BoundOperation::Join, BoundOperation::Meet] {
                    let expected: Option<Vec<_>> = (0..period)
                        .map(|i| {
                            let a = a[i % a.len()];
                            let b = b[i % b.len()];
                            if a == b {
                                Some(a)
                            } else {
                                match op {
                                    BoundOperation::Meet => Some(Type::never()),
                                    BoundOperation::Join if a == Type::never() => Some(b),
                                    BoundOperation::Join if b == Type::never() => Some(a),
                                    BoundOperation::Join => None,
                                }
                            }
                        })
                        .collect();
                    let expected = expected.map(|sequence| recursive(&sequence));
                    assert_eq!(bound(*left, *right, op), expected, "{op:?}: {a:?}, {b:?}");
                }
            }
        }
    }

    #[test]
    fn ground_bounds_nominal_parameters_are_invariant() {
        use crate::std::array::array_type;
        let left = array_type(Type::nullary_function_by_val(Type::never()));
        let right = array_type(Type::nullary_function_by_val(int_type()));
        assert_eq!(bound(left, right, BoundOperation::Join), None);
        assert_eq!(
            bound(left, right, BoundOperation::Meet),
            Some(Type::never())
        );
        assert_eq!(bound(left, left, BoundOperation::Join), Some(left));
    }

    #[test]
    fn ground_bounds_subscripts_match_independent_read_write_model() {
        use SubscriptResultConvention::*;
        // The same independent value/behavior sets as the callable model. A
        // result contract allows reads from this set; a mutable member also
        // allows writing every member of the set, requiring reverse inclusion.
        let results = [
            (Type::never(), 0_u8),
            (int_type(), 1),
            (bool_type(), 2),
            (Type::nullary_function_by_val(Type::never()), 4),
            (Type::nullary_function_by_val(int_type()), 12),
            (Type::nullary_function_by_val(bool_type()), 20),
        ];
        // Member contracts independently record effect bits and whether the
        // result remains valid beyond a scoped yield (caller-rooted addressor).
        let members = [
            None,
            Some((0_u8, false)),
            Some((0, true)),
            Some((1, false)),
            Some((1, true)),
        ];
        let to_member = |member: Option<(u8, bool)>| {
            member.map(|(effects, addressor)| {
                SubscriptMemberType::new(
                    if effects == 0 {
                        no_effects()
                    } else {
                        effect(PrimitiveEffect::Fallible)
                    },
                    if addressor {
                        AddressorPlace
                    } else {
                        YieldedOnce
                    },
                )
            })
        };
        let mut universe = vec![(Type::never(), None)];
        for (ret, values) in results {
            for read in members {
                for write in members {
                    let ty = Type::subscript_type(SubscriptType::new(
                        vec![FnArgType::new_by_val(int_type()).into()],
                        ret,
                        to_member(read),
                        to_member(write),
                    ));
                    universe.push((ty, Some((values, read, write))));
                }
            }
        }
        let permits =
            |actual: Option<(u8, bool)>, expected: Option<(u8, bool)>| match (actual, expected) {
                (_, None) => true,
                (None, _) => false,
                (Some((ae, aa)), Some((ee, ea))) => ae & ee == ae && (!ea || aa),
            };
        let relation: Vec<Vec<_>> = universe
            .iter()
            .map(|(_, actual)| {
                universe
                    .iter()
                    .map(|(_, expected)| match (actual, expected) {
                        (None, _) => true,
                        (_, None) => false,
                        (Some((av, ar, aw)), Some((ev, er, ew))) => {
                            av & ev == *av
                                && (ew.is_none() || ev & av == *ev)
                                && permits(*ar, *er)
                                && permits(*aw, *ew)
                        }
                    })
                    .collect()
            })
            .collect();
        let indices: FxHashMap<_, _> = universe
            .iter()
            .enumerate()
            .map(|(i, (ty, _))| (*ty, i))
            .collect();
        for (a, &(left, _)) in universe.iter().enumerate() {
            for (b, &(right, _)) in universe.iter().enumerate() {
                // Compare the production comparator to the model as well: it
                // must not serve as its own oracle for writable result safety.
                assert_eq!(
                    ground_subtype(left, right),
                    relation[a][b],
                    "{left:?} <: {right:?}"
                );
                for op in [BoundOperation::Join, BoundOperation::Meet] {
                    let candidates: Vec<_> = (0..universe.len())
                        .filter(|&c| match op {
                            BoundOperation::Join => relation[a][c] && relation[b][c],
                            BoundOperation::Meet => relation[c][a] && relation[c][b],
                        })
                        .collect();
                    let result = bound(left, right, op);
                    if let Some(result) = result {
                        let r = indices[&result];
                        assert!(
                            candidates.contains(&r),
                            "invalid {op:?}: {left:?}, {right:?}"
                        );
                        assert!(
                            candidates.iter().all(|&c| match op {
                                BoundOperation::Join => relation[r][c],
                                BoundOperation::Meet => relation[c][r],
                            }),
                            "non-extremal {op:?}: {left:?}, {right:?}"
                        );
                    } else {
                        assert!(candidates.is_empty(), "missing {op:?}: {left:?}, {right:?}");
                    }
                    assert_eq!(result, bound(right, left, op));
                }
                for c in 0..universe.len() {
                    assert!(!relation[a][b] || !relation[b][c] || relation[a][c]);
                }
            }
        }
    }

    #[test]
    fn ground_bounds_subscript_arguments_match_per_member_model() {
        // Each member takes the argument by value or mutably, and the argument is related on
        // the members that the expected type has. The arguments are
        // those of the callable model; the result and what a present member gives are fixed.
        let arguments = [
            (Type::never(), 0_u8),
            (int_type(), 1),
            (bool_type(), 2),
            (Type::nullary_function_by_val(Type::never()), 4),
            (Type::nullary_function_by_val(int_type()), 12),
            (Type::nullary_function_by_val(bool_type()), 20),
        ];
        let member = SubscriptMemberType::new(no_effects(), SubscriptResultConvention::YieldedOnce);
        let flags = [[false, false], [false, true], [true, false], [true, true]];
        let mut universe = vec![(Type::never(), None)];
        for (arg, read) in arguments {
            for modes in flags {
                for members in flags {
                    let ty = Type::subscript_type(SubscriptType::new(
                        vec![SubscriptArgType {
                            ty: arg,
                            ref_mut_ty: modes[0].into(),
                            mut_mut_ty: modes[1].into(),
                        }],
                        int_type(),
                        members[0].then(|| member.clone()),
                        members[1].then(|| member.clone()),
                    ));
                    // A member that a type lacks takes the arguments as the other: the same
                    // type may come several times.
                    if universe.iter().all(|(other, _)| *other != ty) {
                        universe.push((ty, Some((read, modes, members))));
                    }
                }
            }
        }
        let subset = |left, right| left & right == left;
        let relation: Vec<Vec<_>> = universe
            .iter()
            .map(|(_, actual)| {
                universe
                    .iter()
                    .map(|(_, expected)| match (actual, expected) {
                        (None, _) => true,
                        (_, None) => false,
                        (Some((ar, am, ah)), Some((er, em, eh))) => {
                            let used = |k: usize| eh[k];
                            (0..2).all(|k| !used(k) || ah[k])
                                && (0..2).all(|k| !used(k) || !am[k] || em[k])
                                && subset(*er, *ar)
                                && ((0..2).all(|k| !used(k) || !am[k]) || subset(*ar, *er))
                        }
                    })
                    .collect()
            })
            .collect();
        let indices: FxHashMap<_, _> = universe
            .iter()
            .enumerate()
            .map(|(i, (ty, _))| (*ty, i))
            .collect();
        for (a, &(left, _)) in universe.iter().enumerate() {
            for (b, &(right, _)) in universe.iter().enumerate() {
                assert_eq!(
                    ground_subtype(left, right),
                    relation[a][b],
                    "{left:?} <: {right:?}"
                );
                for op in [BoundOperation::Join, BoundOperation::Meet] {
                    let candidates: Vec<_> = (0..universe.len())
                        .filter(|&c| match op {
                            BoundOperation::Join => relation[a][c] && relation[b][c],
                            BoundOperation::Meet => relation[c][a] && relation[c][b],
                        })
                        .collect();
                    let result = bound(left, right, op);
                    if let Some(result) = result {
                        let r = indices[&result];
                        assert!(
                            candidates.contains(&r),
                            "invalid {op:?}: {left:?}, {right:?}"
                        );
                        assert!(
                            candidates.iter().all(|&c| match op {
                                BoundOperation::Join => relation[r][c],
                                BoundOperation::Meet => relation[c][r],
                            }),
                            "non-extremal {op:?}: {left:?}, {right:?}"
                        );
                    } else {
                        assert!(candidates.is_empty(), "missing {op:?}: {left:?}, {right:?}");
                    }
                    assert_eq!(result, bound(right, left, op));
                }
            }
        }
    }

    #[test]
    fn ground_bounds_reject_unknowns_before_identity_shortcut() {
        for ty in [
            Type::variable(TypeVar::new(0)),
            Type::function_by_val_with_effects(
                [],
                int_type(),
                EffType::single_variable(EffectVar::new(0)),
            ),
        ] {
            assert_eq!(
                ground_bound(ty, ty, BoundOperation::Join),
                Err(BoundError::Unresolved)
            );
        }
    }

    #[test]
    fn ground_bounds_unresolved_argument_join_can_change_enclosing_meet_shape() {
        // A proposed symbolic meet of (a -> int) and (b -> int) cannot
        // unconditionally be (c -> int), a <: c, b <: c. Once a = int and
        // b = bool, c has no solution, but the original meet is Never.
        // Ground selection must precede emitting those leaf obligations, or
        // selection needs a transaction that can discard them on collapse.
        let a = Type::variable(TypeVar::new(0));
        let b = Type::variable(TypeVar::new(1));
        let callback = |arg| Type::function_by_val([arg], int_type());
        assert_eq!(
            ground_bound(callback(a), callback(b), BoundOperation::Meet),
            Err(BoundError::Unresolved)
        );
        assert_eq!(bound(int_type(), bool_type(), BoundOperation::Join), None);
        assert_eq!(
            bound(
                callback(int_type()),
                callback(bool_type()),
                BoundOperation::Meet
            ),
            Some(Type::never())
        );
        // The surrounding callable join is nevertheless representable. Losing
        // that fallback would reject a concrete P1-A case at the next depth.
        let outer = |arg| Type::function_by_val([arg], int_type());
        let result = bound(
            outer(callback(int_type())),
            outer(callback(bool_type())),
            BoundOperation::Join,
        )
        .unwrap();
        assert_eq!(result, outer(Type::never()));
        assert!(ground_subtype(outer(callback(int_type())), result));
        assert!(ground_subtype(outer(callback(bool_type())), result));
    }
}
