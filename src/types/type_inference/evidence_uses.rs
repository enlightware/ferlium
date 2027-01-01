// Copyright 2026 Enlightware GmbH
// SPDX-License-Identifier: Apache-2.0

//! Inference-local obligation identities and uses of individual givens. Locations
//! are diagnostic data only. Deduplication joins origins before discarding an
//! obligation, and solver snapshots include this provenance.

use std::rc::Rc;

use crate::{
    FxHashSet, define_id_type,
    module::{
        LocalFunctionId,
        id::{Id, IdVec},
    },
    types::type_scheme::{ConstraintOrigin, ObligationId},
};

define_id_type!(
    /// Stable index in the inference context's supplied-evidence list.
    GivenId
);

#[derive(Clone, Debug, Default)]
pub(super) struct EvidenceUses {
    /// Whether the functions that make obligations, and the givens that they use, are
    /// recorded. Obligations have identities either way.
    enabled: bool,
    // Probes usually only read provenance. Share it with snapshots until a
    // real update; lexical ownership and enablement remain local to each copy.
    data: Rc<EvidenceData>,
    active_owner: Option<LocalFunctionId>,
}

#[derive(Clone, Debug, Default)]
struct EvidenceData {
    /// The group of each obligation, which is that of its root, see [`OriginGroup::parent`].
    groups: IdVec<ObligationId, OriginGroup>,
    used: Vec<(ObligationId, GivenId)>,
}

#[derive(Clone, Debug)]
struct OriginGroup {
    /// Another obligation of the group, or this one if it is the root.
    parent: ObligationId,
    // An obligation that no function owns is an explicit contributor, preserved by union as
    // the owners are: a root is unowned or has owners.
    unowned: bool,
    owners: FxHashSet<LocalFunctionId>,
}

impl OriginGroup {
    fn size(&self) -> usize {
        self.owners.len() + usize::from(self.unowned)
    }
}

impl EvidenceUses {
    pub(super) fn enable(&mut self) {
        self.enabled = true;
    }

    pub(super) fn active_owner(&self) -> Option<LocalFunctionId> {
        self.active_owner
    }

    pub(super) fn replace_active_owner(
        &mut self,
        owner: Option<LocalFunctionId>,
    ) -> Option<LocalFunctionId> {
        std::mem::replace(&mut self.active_owner, owner)
    }

    pub fn fresh_origin(&mut self) -> ConstraintOrigin {
        let data = Rc::make_mut(&mut self.data);
        let parent = data.groups.next_id();
        ConstraintOrigin::new(data.groups.push(OriginGroup {
            parent,
            unowned: true,
            owners: FxHashSet::default(),
        }))
    }

    /// The identity of an obligation that the obligation of `origin` gives rise to, as a
    /// prerequisite of the implementation that solves it: an obligation of its own, of the
    /// same use of evidence, so it is of the same functions and its uses of givens are theirs.
    pub fn derive(&mut self, origin: ConstraintOrigin) -> ConstraintOrigin {
        let Some(parent) = origin.obligation() else {
            return origin;
        };
        let data = Rc::make_mut(&mut self.data);
        ConstraintOrigin::new(data.groups.push(OriginGroup {
            parent,
            unowned: false,
            owners: FxHashSet::default(),
        }))
    }

    fn ensure_origin(&mut self, origin: ConstraintOrigin) -> ObligationId {
        origin
            .obligation()
            .unwrap_or_else(|| self.fresh_origin().obligation().unwrap())
    }

    fn root(&self, mut obligation: ObligationId) -> ObligationId {
        // Keep queries read-only: path compression would detach shared snapshot data.
        while self.data.groups[obligation].parent != obligation {
            obligation = self.data.groups[obligation].parent;
        }
        obligation
    }

    pub fn register(&mut self, origin: ConstraintOrigin, owner: LocalFunctionId) {
        if !self.enabled {
            return;
        }
        let obligation = self.ensure_origin(origin);
        // Ownership is assigned once, before this obligation is solved or merged.
        debug_assert_eq!(self.root(obligation), obligation);
        let group = &mut Rc::make_mut(&mut self.data).groups[obligation];
        debug_assert!(group.unowned && group.owners.is_empty());
        group.unowned = false;
        group.owners.insert(owner);
    }

    /// Makes the obligations of `kept` and `removed` one, as when one is discarded for the
    /// other.
    pub fn merge(&mut self, kept: ConstraintOrigin, removed: ConstraintOrigin) {
        let left = self.ensure_origin(kept);
        let right = self.ensure_origin(removed);
        let mut left = self.root(left);
        let mut right = self.root(right);
        if left == right {
            return;
        }
        if self.data.groups[left].size() < self.data.groups[right].size() {
            std::mem::swap(&mut left, &mut right);
        }
        let data = Rc::make_mut(&mut self.data);
        data.groups[right].parent = left;
        let unowned = data.groups[right].unowned;
        let owners = std::mem::take(&mut data.groups[right].owners);
        data.groups[left].unowned |= unowned;
        data.groups[left].owners.extend(owners);
    }

    /// Whether the obligations of `a` and `b` are one, as two that were merged are.
    pub fn same(&self, a: ConstraintOrigin, b: ConstraintOrigin) -> bool {
        match (a.obligation(), b.obligation()) {
            (Some(a), Some(b)) => self.root(a) == self.root(b),
            _ => false,
        }
    }

    /// The functions that the obligation of `origin` is of, in a fixed order: `None` stands
    /// for no function.
    pub fn owners(&self, origin: ConstraintOrigin) -> Vec<Option<LocalFunctionId>> {
        let Some(obligation) = origin.obligation() else {
            return vec![None];
        };
        let group = &self.data.groups[self.root(obligation)];
        let mut owners = group.owners.iter().copied().collect::<Vec<_>>();
        owners.sort_by_key(|owner| owner.as_index());
        let unowned = group.unowned.then_some(None);
        unowned
            .into_iter()
            .chain(owners.into_iter().map(Some))
            .collect()
    }

    /// Whether functions own the obligation of `origin` and `owner` is not one of them.
    pub fn owned_by_others(&self, origin: ConstraintOrigin, owner: LocalFunctionId) -> bool {
        let Some(obligation) = origin.obligation() else {
            return false;
        };
        let group = &self.data.groups[self.root(obligation)];
        !group.unowned && !group.owners.contains(&owner)
    }

    pub fn record(&mut self, origin: ConstraintOrigin, given: GivenId) {
        if !self.enabled {
            return;
        }
        let obligation = self.ensure_origin(origin);
        Rc::make_mut(&mut self.data).used.push((obligation, given));
    }

    pub fn used_by(&self, owner: LocalFunctionId, given: GivenId) -> bool {
        self.data.used.iter().any(|(obligation, used_given)| {
            if *used_given != given {
                return false;
            }
            let group = &self.data.groups[self.root(*obligation)];
            // An obligation introduced outside a registered function scope must
            // never make a supplied dictionary disappear from the ABI.
            group.unowned || group.owners.contains(&owner)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{module::id::Id, types::type_inference::unify::UnifiedTypeInference};

    #[test]
    fn evidence_snapshots_share_data_across_no_ops_and_owner_changes() {
        let mut uses = EvidenceUses::default();
        let owner = LocalFunctionId::from_index(0);
        // Obligations have identities also while their owners are not recorded.
        let first = uses.fresh_origin();
        assert!(first.obligation().is_some());
        let disabled = uses.clone();
        uses.register(first, owner);
        uses.merge(first, first);
        uses.record(first, GivenId::new(0));
        uses.enable();
        uses.replace_active_owner(Some(owner));
        assert!(Rc::ptr_eq(&uses.data, &disabled.data));
        assert!(!disabled.enabled);
        assert_eq!(disabled.active_owner(), None);

        let origin = uses.fresh_origin();
        let unowned = uses.clone();
        uses.register(origin, owner);
        uses.record(origin, GivenId::new(0));
        assert!(!Rc::ptr_eq(&uses.data, &unowned.data));
        assert!(unowned.data.groups[origin.obligation().unwrap()].unowned);
        let snapshot = uses.clone();
        uses.merge(origin, origin);
        uses.enable();
        uses.replace_active_owner(None);
        assert!(uses.used_by(owner, GivenId::new(0)));
        assert!(Rc::ptr_eq(&uses.data, &snapshot.data));
        assert_eq!(snapshot.active_owner(), Some(owner));
    }

    #[test]
    fn nested_solver_snapshots_restore_evidence_merges_and_unowned_uses() {
        let mut inference = UnifiedTypeInference::default();
        let owner = LocalFunctionId::from_index;
        inference.evidence_uses.enable();
        let a = inference.evidence_uses.fresh_origin();
        let b = inference.evidence_uses.fresh_origin();
        inference.evidence_uses.register(a, owner(0));
        inference.evidence_uses.register(b, owner(1));
        inference.evidence_uses.record(a, GivenId::new(0));
        inference.evidence_uses.replace_active_owner(Some(owner(0)));
        let outer = inference.snapshot();

        inference.evidence_uses.merge(a, b);
        assert!(inference.given_used_by(owner(1), GivenId::new(0)));
        let c = inference.evidence_uses.fresh_origin();
        inference.evidence_uses.register(c, owner(2));
        inference.evidence_uses.record(c, GivenId::new(1));
        inference.evidence_uses.replace_active_owner(Some(owner(1)));
        let inner = inference.snapshot();

        inference.evidence_uses.merge(a, c);
        assert!(inference.given_used_by(owner(0), GivenId::new(1)));
        let unowned = inference.evidence_uses.fresh_origin();
        inference.evidence_uses.merge(a, unowned);
        assert!(inference.given_used_by(owner(3), GivenId::new(0)));
        assert!(inference.given_used_by(owner(3), GivenId::new(1)));
        inference.evidence_uses.replace_active_owner(None);
        inference.rollback_to(inner);

        assert_eq!(inference.evidence_uses.active_owner(), Some(owner(1)));
        assert!(inference.given_used_by(owner(1), GivenId::new(0)));
        assert!(inference.given_used_by(owner(2), GivenId::new(1)));
        assert!(!inference.given_used_by(owner(0), GivenId::new(1)));
        assert!(!inference.given_used_by(owner(3), GivenId::new(0)));
        inference.rollback_to(outer);

        assert_eq!(inference.evidence_uses.active_owner(), Some(owner(0)));
        assert!(inference.given_used_by(owner(0), GivenId::new(0)));
        assert!(!inference.given_used_by(owner(1), GivenId::new(0)));
        assert!(!inference.given_used_by(owner(2), GivenId::new(1)));
        assert_eq!(inference.evidence_uses.fresh_origin(), c);
    }

    #[test]
    fn deduplicated_evidence_retains_transitive_owners() {
        let mut uses = EvidenceUses::default();
        uses.enable();
        let origins = (0..3)
            .map(|index| {
                let origin = uses.fresh_origin();
                uses.register(origin, LocalFunctionId::from_index(index));
                origin
            })
            .collect::<Vec<_>>();
        uses.merge(origins[0], origins[1]);
        uses.record(origins[0], GivenId::new(0));
        uses.merge(origins[1], origins[2]);
        for index in 0..3 {
            assert!(uses.used_by(LocalFunctionId::from_index(index), GivenId::new(0)));
            assert!(!uses.used_by(LocalFunctionId::from_index(index), GivenId::new(1)));
        }
        assert!(!uses.used_by(LocalFunctionId::from_index(3), GivenId::new(0)));
    }

    #[test]
    fn obligations_at_the_same_location_keep_owners_separate() {
        use crate::{
            Location,
            module::{LocalTraitId, ModuleId, TraitId},
            types::type_inference::{constraints::TypeConstraint, expr::TypeInference},
            types::{r#type::Type, type_scheme::PubTypeConstraint},
        };
        let mut inference = TypeInference::default();
        let constraint = PubTypeConstraint::new_have_trait(
            TraitId::new(ModuleId::new(0), LocalTraitId::new(0)),
            vec![Type::unit()],
            vec![],
            vec![],
            Location::new_synthesized(),
        );
        let given = inference.add_given_constraint(constraint.clone());
        for index in 0..2 {
            let start = inference.constraint_scope_start();
            inference.add_pub_constraint(constraint.clone());
            inference.own_constraints_since(start, LocalFunctionId::from_index(index));
        }
        let TypeConstraint::Pub(first) = &inference.ty_constraints[0] else {
            panic!("public obligation");
        };
        inference.evidence_uses.record(first.origin(), given);
        assert!(
            inference
                .evidence_uses
                .used_by(LocalFunctionId::from_index(0), given)
        );
        assert!(
            !inference
                .evidence_uses
                .used_by(LocalFunctionId::from_index(1), given)
        );
    }

    #[test]
    fn unowned_evidence_remains_conservative_when_merged_with_known_use() {
        let mut uses = EvidenceUses::default();
        uses.enable();
        let a = uses.fresh_origin();
        let b = uses.fresh_origin();
        uses.register(a, LocalFunctionId::from_index(0));
        uses.record(a, GivenId::new(0));
        uses.merge(a, b);
        assert!(uses.used_by(LocalFunctionId::from_index(1), GivenId::new(0)));
    }

    #[test]
    fn owner_scope_restores_outer_owner_after_early_return() {
        fn nested(inference: &mut UnifiedTypeInference) -> Result<(), ()> {
            let scope = inference.constraint_owner_scope(LocalFunctionId::from_index(1));
            assert_eq!(
                scope.evidence_uses.active_owner(),
                Some(LocalFunctionId::from_index(1))
            );
            Err(())
        }
        let mut inference = UnifiedTypeInference::default();
        {
            let mut scope = inference.constraint_owner_scope(LocalFunctionId::from_index(0));
            assert!(nested(&mut scope).is_err());
            assert_eq!(
                scope.evidence_uses.active_owner(),
                Some(LocalFunctionId::from_index(0))
            );
        }
        assert_eq!(inference.evidence_uses.active_owner(), None);
    }

    #[test]
    fn rejected_solver_probe_does_not_retain_evidence_use() {
        let mut inference = UnifiedTypeInference::default();
        let owner = LocalFunctionId::from_index(0);
        inference.evidence_uses.enable();
        let origin = inference.evidence_uses.fresh_origin();
        inference.evidence_uses.register(origin, owner);
        let snapshot = inference.snapshot();
        inference.evidence_uses.record(origin, GivenId::new(0));
        assert!(inference.given_used_by(owner, GivenId::new(0)));
        inference.rollback_to(snapshot);
        assert!(!inference.given_used_by(owner, GivenId::new(0)));
    }
}
