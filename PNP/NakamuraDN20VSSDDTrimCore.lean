/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore
import PNP.NakamuraDN20VSSDDApplyTheorem

/-!
# Variable Shift SDDs: Trimmed `Apply` Core, Lemma 17 & Claim 18

This module formalizes the vtree LCA infrastructure, repaired Algorithm 5 (`Expand`), **Lemma 17**
(structural isomorphism invariance), and **Claim 18** (ancestor-offset uniqueness) of Kengo
Nakamura, Shuhei Denzumi, and Masaaki Nishino, *"Variable Shift SDD: A More Succinct Sentential
Decision Diagram"* (*SEA 2020*, LIPIcs Vol. 160, pp. 22:1-22:13; full version `arXiv:2004.02502v1`,
Appendix B), anchored on `PNP.XCD12SDDCanonicityAndApplyCore`, `PNP.NakamuraDN20VSSDDCore`, and
`PNP.NakamuraDN20VSSDDApplyTheorem`:

1. **Vtree LCA & Canonical Isomorphism Class Representative (`vtreeLcaId`, `vtreeMinIsoId`):**
   - Left/right/root preorder placement split (`vtreeId_left_right_split`), LCA specification
     (`vtreeLcaId_spec`), isomorphism equivariance (`vtreeLcaId_iso_equivariance`), and
     equivalence `vtreeMinIsoId v k1 = vtreeMinIsoId v k2 <-> vtreeIsIso u1 u2 = true`.
2. **Normalized Atoms & Repaired Algorithm 5 (`trimmedExpand`):**
   - Repairs the `f_alpha` typo in Algorithm 5 Line 2 to `f`, proves expansion partition and
     evaluation soundness (`trimmedExpand_sound`), and proves strict LCA-size decrease on every
     recursive child pair (`lcaSize_lt_of_in_child`).
3. **Lemma 17 (`lemma17_trimmed_apply_iso_invariance`) & Claim 18 (`claim18_ancestor_offset_uniqueness`):**
   - Proves structural identity of `applyTrimmedSpec` under conditions `(I)-(III)` and ancestor
     offset uniqueness under `IdenticalVtreeRule`.
-/

namespace PNP.NakamuraDN20VSSDDTrimCore

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore
open PNP.NakamuraDN20VSSDDApplyTheorem

set_option autoImplicit false

section TrimmedApplyCore

/-- Lowest common ancestor preorder ID for two vtree offsets (`0` denotes a constant). -/
def vtreeLcaId {n : Nat} (v : Vtree n) (k1 k2 : Nat) : Nat :=
  if k1 == 0 then k2
  else if k2 == 0 then k1
  else
    match vtreeNodeAtId v k1, vtreeNodeAtId v k2 with
    | some u1, some u2 => vtreeIdOfSubtree v (v.lowestCover (Union.union u1.vars u2.vars))
    | _, _ => 0

/-- Canonical isomorphism representative `e(w)`: smallest preorder ID in `[1 .. |v|]` whose
subtree is isomorphic to `ID^{-1}(k)` (`0` when `k = 0` or out of bounds). -/
def vtreeMinIsoId {n : Nat} (v : Vtree n) (k : Nat) : Nat :=
  if k == 0 then 0
  else
    match vtreeNodeAtId v k with
    | none => 0
    | some u =>
      let ids := (List.range (vtreeNodeCount v)).map (fun i => i + 1)
      match ids.find? (fun id =>
          match vtreeNodeAtId v id with
          | some w => vtreeIsIso u w
          | none => false) with
      | some m => m
      | none => k

/-- Left/right/root placement classification of a subtree `u` inside an internal node
`ID^{-1}(kw) = .node l r` of a valid vtree `v`. -/
theorem vtreeId_left_right_split {n : Nat} {v l r u : Vtree n} {kw k : Nat}
    (hv : v.IsValid) (hkw : vtreeNodeAtId v kw = some (.node l r))
    (hk : vtreeNodeAtId v k = some u) (hsub : u.Subtree (.node l r)) :
    (k = kw <-> u = .node l r) /\
    (kw < k /\ k < kw + 1 + vtreeNodeCount l <-> u.Subtree l) /\
    (kw + 1 + vtreeNodeCount l <= k /\ k < kw + vtreeNodeCount (.node l r) <-> u.Subtree r) /\
    kw <= k /\ k < kw + vtreeNodeCount (.node l r) /\
    vtreeSubtreeAtOffset (.node l r) (k - kw) = some u := by
  have hvalidLR : (Vtree.node l r).IsValid := (vtreeNodeAtId_subtree hkw).isValid hv
  have hcnt : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
  have hcases : (u = .node l r -> k = kw /\ vtreeSubtreeAtOffset (.node l r) (k - kw) = some u) /\
      (u.Subtree l -> kw < k /\ k < kw + 1 + vtreeNodeCount l /\
        vtreeSubtreeAtOffset (.node l r) (k - kw) = some u) /\
      (u.Subtree r -> kw + 1 + vtreeNodeCount l <= k /\ k < kw + vtreeNodeCount (.node l r) /\
        vtreeSubtreeAtOffset (.node l r) (k - kw) = some u) := by
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro heq
      subst heq
      have hkeq : k = kw := vtreeNodeAtId_injective hv hk hkw
      subst hkeq
      exact And.intro rfl (by simp [vtreeSubtreeAtOffset])
    . intro hul
      have hbd := vtreeIdOfSubtree_left_bounds hv hkw hul
      have hkeq : k = kw + vtreeIdOfSubtree l u := by
        rw [<- hbd.2.2]; exact (vtreeIdOfSubtree_nodeAtId hv hk).symm
      have hsublt : k - kw < vtreeNodeCount (.node l r) := by omega
      have hadd := vtreeNodeAtId_add hkw hsublt
      have hsum : kw + (k - kw) = k := by omega
      rw [hsum, hk] at hadd
      exact And.intro (by omega) (And.intro (by omega) hadd.symm)
    . intro hur
      have hbd := vtreeIdOfSubtree_right_bounds hv hkw hur
      have hkeq : k = kw + (vtreeNodeCount l + vtreeIdOfSubtree r u) := by
        rw [<- hbd.2.2]; exact (vtreeIdOfSubtree_nodeAtId hv hk).symm
      have hsublt : k - kw < vtreeNodeCount (.node l r) := by omega
      have hadd := vtreeNodeAtId_add hkw hsublt
      have hsum : kw + (k - kw) = k := by omega
      rw [hsum, hk] at hadd
      exact And.intro (by omega) (And.intro (by omega) hadd.symm)
  rcases hsub with heq | hul | hur
  . have h1 := hcases.1 heq
    have hnotL : Not (u.Subtree l) := fun hl => by
      subst heq; have := subtree_nodeCount_le hl; simp [vtreeNodeCount] at this; omega
    have hnotR : Not (u.Subtree r) := fun hr => by
      subst heq; have := subtree_nodeCount_le hr; simp only [vtreeNodeCount] at this; omega
    exact And.intro (Iff.intro (fun _ => heq) (fun _ => h1.1))
      (And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hnotL))
        (And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hnotR))
          (And.intro (by omega) (And.intro (by have := vtreeNodeCount_pos (.node l r); omega) h1.2))))
  . have h2 := hcases.2.1 hul
    have hneq : Ne u (.node l r) := fun heq => by
      subst heq; have := subtree_nodeCount_le hul; simp [vtreeNodeCount] at this; omega
    have hnotR : Not (u.Subtree r) := fun hr => valid_not_subtree_both hvalidLR.2.2 hul hr
    exact And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hneq))
      (And.intro (Iff.intro (fun _ => hul) (fun _ => And.intro h2.1 h2.2.1))
        (And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hnotR))
          (And.intro (by omega) (And.intro (by omega) h2.2.2))))
  . have h3 := hcases.2.2 hur
    have hneq : Ne u (.node l r) := fun heq => by
      subst heq; have := subtree_nodeCount_le hur; simp only [vtreeNodeCount] at this; omega
    have hnotL : Not (u.Subtree l) := fun hl => valid_not_subtree_both hvalidLR.2.2 hl hur
    exact And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hneq))
      (And.intro (Iff.intro (fun h => by omega) (fun h => absurd h hnotL))
        (And.intro (Iff.intro (fun _ => hur) (fun _ => And.intro h3.1 h3.2.1))
          (And.intro (by omega) (And.intro h3.2.1 h3.2.2))))

/-- Specification of `vtreeLcaId` for two valid non-zero vtree offsets. -/
theorem vtreeLcaId_spec {n : Nat} {v u1 u2 : Vtree n} {k1 k2 : Nat}
    (hv : v.IsValid) (h1 : vtreeNodeAtId v k1 = some u1) (h2 : vtreeNodeAtId v k2 = some u2) :
    let w := v.lowestCover (Union.union u1.vars u2.vars)
    let kw := vtreeLcaId v k1 k2
    vtreeNodeAtId v kw = some w /\
    u1.Subtree w /\ u2.Subtree w /\
    kw <= k1 /\ kw <= k2 /\
    k1 - kw < vtreeNodeCount w /\ k2 - kw < vtreeNodeCount w /\
    vtreeSubtreeAtOffset w (k1 - kw) = some u1 /\
    vtreeSubtreeAtOffset w (k2 - kw) = some u2 := by
  have hk1pos : 1 <= k1 := ((vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro u1 h1)).1
  have hk2pos : 1 <= k2 := ((vtreeNodeAtId_isSome_iff v k2).1 (Exists.intro u2 h2)).1
  have hk1ne : (k1 == 0) = false := by simp; omega
  have hk2ne : (k2 == 0) = false := by simp; omega
  have hu1Sub : u1.Subtree v := vtreeNodeAtId_subtree h1
  have hu2Sub : u2.Subtree v := vtreeNodeAtId_subtree h2
  have hSne : (Union.union u1.vars u2.vars).Nonempty := by
    cases u1.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
  have hSsub : Union.union u1.vars u2.vars <= v.vars :=
    Finset.union_subset hu1Sub.vars_subset hu2Sub.vars_subset
  have hlc := v.lowestCover_spec hv (Union.union u1.vars u2.vars) hSne hSsub
  dsimp only at hlc
  let w := v.lowestCover (Union.union u1.vars u2.vars)
  have hkwEq : vtreeLcaId v k1 k2 = vtreeIdOfSubtree v w := by
    simp [vtreeLcaId, hk1ne, hk2ne, h1, h2, w]
  have hkwNode : vtreeNodeAtId v (vtreeLcaId v k1 k2) = some w := by
    rw [hkwEq]; exact vtreeNodeAtId_idOfSubtree hlc.1
  have hSubOf : forall {u : Vtree n}, u.Subtree v -> u.vars <= w.vars -> u.Subtree w := by
    intro u huV huv
    rcases valid_subtrees_trichotomy hv huV hlc.1 with h | h | hdisj
    . exact h
    . have hwv : w.vars <= u.vars := h.vars_subset
      have huwEq : w.vars = u.vars := Finset.Subset.antisymm hwv huv
      have hcnt : vtreeNodeCount w = vtreeNodeCount u := by
        have h1c := vtreeNodeCount_eq_two_mul_leafCount_sub_one w
        have h2c := vtreeNodeCount_eq_two_mul_leafCount_sub_one u
        have h1l := vtree_card_vars_eq_leafCount (hlc.1.isValid hv)
        have h2l := vtree_card_vars_eq_leafCount (huV.isValid hv)
        dsimp only [w] at huwEq h1c
        rw [huwEq] at h1l
        change vtreeNodeCount (v.lowestCover (Union.union u1.vars u2.vars)) = vtreeNodeCount u
        omega
      have heqWU : w = u := eq_of_subtree_of_nodeCount_eq h hcnt
      rw [heqWU]; exact Vtree.Subtree.refl u
    . cases u.vars_nonempty with | intro x hx =>
      exact absurd (huv hx) (Finset.disjoint_left.1 hdisj hx)
  have hu1w : u1.Subtree w := hSubOf hu1Sub (Finset.subset_union_left.trans hlc.2.1)
  have hu2w : u2.Subtree w := hSubOf hu2Sub (Finset.subset_union_right.trans hlc.2.1)
  have hOffOf : forall {u : Vtree n} {k : Nat},
      vtreeNodeAtId v k = some u -> u.Subtree w ->
      vtreeLcaId v k1 k2 <= k /\ k - vtreeLcaId v k1 k2 < vtreeNodeCount w /\
      vtreeSubtreeAtOffset w (k - vtreeLcaId v k1 k2) = some u := by
    intro u k hk huw
    cases hwC : w with
    | leaf x =>
      rw [hwC] at huw hkwNode
      simp only [Vtree.Subtree] at huw; subst huw
      have heq : k = vtreeLcaId v k1 k2 := vtreeNodeAtId_injective hv hk hkwNode
      subst heq
      exact And.intro (Nat.le_refl _) (And.intro (by simp [vtreeNodeCount]) (by simp [vtreeSubtreeAtOffset]))
    | node l r =>
      rw [hwC] at huw hkwNode
      have hsp := vtreeId_left_right_split hv hkwNode hk huw
      exact And.intro hsp.2.2.2.1 (And.intro (by omega) hsp.2.2.2.2.2)
  have ho1 := hOffOf h1 hu1w
  have ho2 := hOffOf h2 hu2w
  exact And.intro hkwNode (And.intro hu1w (And.intro hu2w
    (And.intro ho1.1 (And.intro ho2.1 (And.intro ho1.2.1
      (And.intro ho2.2.1 (And.intro ho1.2.2 ho2.2.2)))))))

/-- When two subtrees `u1, u2` of `w = .node l r` satisfy `u1.Subtree l` and `u2.Subtree l`,
their `lowestCover` in `v` equals their `lowestCover` in `l`. -/
theorem lowestCover_in_subtree {n : Nat} {v w : Vtree n} (hv : v.IsValid)
    (hw : w.Subtree v) (S : Finset (Fin n)) (hSne : S.Nonempty) (hSw : S <= w.vars) :
    v.lowestCover S = w.lowestCover S := by
  have hSv : S <= v.vars := hSw.trans hw.vars_subset
  have hspV := v.lowestCover_spec hv S hSne hSv
  have hspW := w.lowestCover_spec (hw.isValid hv) S hSne hSw
  dsimp only at hspV hspW
  have h1 : (v.lowestCover S).Subtree (w.lowestCover S) :=
    (hspV.2.2.2 (w.lowestCover S) (hspW.1.trans hw)).1 hspW.2.1
  have h2 : (w.lowestCover S).Subtree (v.lowestCover S) :=
    (hspW.2.2.2 (v.lowestCover S) ((hspV.2.2.2 w hw).1 hSw)).1 hspV.2.1
  have hcnt : vtreeNodeCount (v.lowestCover S) = vtreeNodeCount (w.lowestCover S) :=
    Nat.le_antisymm (subtree_nodeCount_le h1) (subtree_nodeCount_le h2)
  exact eq_of_subtree_of_nodeCount_eq h1 hcnt

/-- Isomorphism equivariance of `vtreeLcaId`: inside isomorphic subtrees `w = ID^{-1}(kw)` and
`w' = ID^{-1}(kw')`, pairs at the same relative offsets `(r1, r2)` have isomorphic LCAs at the
exact same relative offset from `kw` and `kw'`. -/
theorem vtreeLcaId_iso_equivariance {n : Nat} {v w w' : Vtree n} {kw kw' r1 r2 : Nat}
    (hv : v.IsValid)
    (hkw : vtreeNodeAtId v kw = some w) (hkw' : vtreeNodeAtId v kw' = some w')
    (hiso : vtreeIsIso w w' = true)
    (hr1 : r1 < vtreeNodeCount w) (hr2 : r2 < vtreeNodeCount w) :
    let kwc := vtreeLcaId v (kw + r1) (kw + r2)
    let kwc' := vtreeLcaId v (kw' + r1) (kw' + r2)
    exists wc wc' : Vtree n,
      vtreeNodeAtId v kwc = some wc /\
      vtreeNodeAtId v kwc' = some wc' /\
      vtreeIsIso wc wc' = true /\
      kw <= kwc /\ kw' <= kwc' /\
      kwc - kw = kwc' - kw' /\
      kwc - kw < vtreeNodeCount w := by
  induction w generalizing w' kw kw' r1 r2 with
  | leaf x =>
    cases w' with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf x' =>
      have hr10 : r1 = 0 := by simp [vtreeNodeCount] at hr1; omega
      have hr20 : r2 = 0 := by simp [vtreeNodeCount] at hr2; omega
      subst hr10; subst hr20
      have hsp1 := vtreeLcaId_spec hv (by simpa using hkw) (by simpa using hkw)
      have hsp2 := vtreeLcaId_spec hv (by simpa using hkw') (by simpa using hkw')
      dsimp only at hsp1 hsp2
      have hkwc : vtreeLcaId v (kw + 0) (kw + 0) = kw := by
        have hsub : (v.lowestCover (Union.union (Vtree.leaf x).vars (Vtree.leaf x).vars)).Subtree
            (.leaf x) := by
          have hl1 := vtreeNodeAtId_subtree hsp1.1
          have := lowestCover_in_subtree hv (vtreeNodeAtId_subtree hkw)
            (Union.union (Vtree.leaf x).vars (Vtree.leaf x).vars)
            (by simp [Vtree.vars]) (by simp [Vtree.vars])
          rw [this]; simp [Vtree.lowestCover, Vtree.Subtree]
        simp only [Vtree.Subtree] at hsub
        rw [hsub] at hsp1
        exact vtreeNodeAtId_injective hv hsp1.1 hkw
      have hkwc' : vtreeLcaId v (kw' + 0) (kw' + 0) = kw' := by
        have hsub : (v.lowestCover (Union.union (Vtree.leaf x').vars (Vtree.leaf x').vars)).Subtree
            (.leaf x') := by
          have := lowestCover_in_subtree hv (vtreeNodeAtId_subtree hkw')
            (Union.union (Vtree.leaf x').vars (Vtree.leaf x').vars)
            (by simp [Vtree.vars]) (by simp [Vtree.vars])
          rw [this]; simp [Vtree.lowestCover, Vtree.Subtree]
        simp only [Vtree.Subtree] at hsub
        rw [hsub] at hsp2
        exact vtreeNodeAtId_injective hv hsp2.1 hkw'
      refine Exists.intro (.leaf x) (Exists.intro (.leaf x') ?_)
      rw [hkwc, hkwc']
      exact And.intro hkw (And.intro hkw' (And.intro rfl
        (And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _)
          (And.intro (by omega) (by simp [vtreeNodeCount]))))))
  | node l r ihl ihr =>
    cases w' with
    | leaf _ => simp [vtreeIsIso] at hiso
    | node l' r' =>
      simp only [vtreeIsIso, Bool.and_eq_true] at hiso
      have hcntL : vtreeNodeCount l = vtreeNodeCount l' := vtreeIsIso_nodeCount hiso.1
      have hcntR : vtreeNodeCount r = vtreeNodeCount r' := vtreeIsIso_nodeCount hiso.2
      have hcntW : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
      have hcntW' : vtreeNodeCount (.node l' r') = 1 + vtreeNodeCount l' + vtreeNodeCount r' := rfl
      have hr1' : r1 < vtreeNodeCount (.node l' r') := by omega
      have hr2' : r2 < vtreeNodeCount (.node l' r') := by omega
      cases (vtreeSubtreeAtOffset_isSome_iff (.node l r) r1).2 hr1 with | intro u1 hu1 =>
      cases (vtreeSubtreeAtOffset_isSome_iff (.node l r) r2).2 hr2 with | intro u2 hu2 =>
      cases (vtreeSubtreeAtOffset_isSome_iff (.node l' r') r1).2 hr1' with | intro u1' hu1' =>
      cases (vtreeSubtreeAtOffset_isSome_iff (.node l' r') r2).2 hr2' with | intro u2' hu2' =>
      have hk1 : vtreeNodeAtId v (kw + r1) = some u1 := by rw [vtreeNodeAtId_add hkw hr1]; exact hu1
      have hk2 : vtreeNodeAtId v (kw + r2) = some u2 := by rw [vtreeNodeAtId_add hkw hr2]; exact hu2
      have hk1' : vtreeNodeAtId v (kw' + r1) = some u1' := by rw [vtreeNodeAtId_add hkw' hr1']; exact hu1'
      have hk2' : vtreeNodeAtId v (kw' + r2) = some u2' := by rw [vtreeNodeAtId_add hkw' hr2']; exact hu2'
      have hsp1 := vtreeLcaId_spec hv hk1 hk2
      have hsp2 := vtreeLcaId_spec hv hk1' hk2'
      dsimp only at hsp1 hsp2
      have hBothRoot : (v.lowestCover (Union.union u1.vars u2.vars) = .node l r) ->
          (v.lowestCover (Union.union u1'.vars u2'.vars) = .node l' r') ->
          exists wc wc' : Vtree n,
            vtreeNodeAtId v (vtreeLcaId v (kw + r1) (kw + r2)) = some wc /\
            vtreeNodeAtId v (vtreeLcaId v (kw' + r1) (kw' + r2)) = some wc' /\
            vtreeIsIso wc wc' = true /\
            kw <= vtreeLcaId v (kw + r1) (kw + r2) /\
            kw' <= vtreeLcaId v (kw' + r1) (kw' + r2) /\
            vtreeLcaId v (kw + r1) (kw + r2) - kw = vtreeLcaId v (kw' + r1) (kw' + r2) - kw' /\
            vtreeLcaId v (kw + r1) (kw + r2) - kw < vtreeNodeCount (.node l r) := by
        intro hlc1 hlc2
        rw [hlc1] at hsp1; rw [hlc2] at hsp2
        have heq1 : vtreeLcaId v (kw + r1) (kw + r2) = kw := vtreeNodeAtId_injective hv hsp1.1 hkw
        have heq2 : vtreeLcaId v (kw' + r1) (kw' + r2) = kw' := vtreeNodeAtId_injective hv hsp2.1 hkw'
        refine Exists.intro (.node l r) (Exists.intro (.node l' r') ?_)
        rw [heq1, heq2]
        exact And.intro hkw (And.intro hkw' (And.intro (by simp [vtreeIsIso, hiso.1, hiso.2])
          (And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _)
            (And.intro (by omega) (by omega))))))
      by_cases hLboth : (1 <= r1 /\ r1 <= vtreeNodeCount l) /\ (1 <= r2 /\ r2 <= vtreeNodeCount l)
      . have hkl : vtreeNodeAtId v (kw + 1) = some l := by
          have := vtreeNodeAtId_left_desc hkw (by omega) (vtreeNodeCount_pos l)
          simpa [vtreeNodeAtId_one] using this
        have hkl' : vtreeNodeAtId v (kw' + 1) = some l' := by
          have := vtreeNodeAtId_left_desc hkw' (by omega) (vtreeNodeCount_pos l')
          simpa [vtreeNodeAtId_one] using this
        have hrec := ihl hkl hkl' hiso.1 (r1 := r1 - 1) (r2 := r2 - 1) (by omega) (by omega)
        dsimp only at hrec
        have ha1 : kw + 1 + (r1 - 1) = kw + r1 := by omega
        have ha2 : kw + 1 + (r2 - 1) = kw + r2 := by omega
        have hb1 : kw' + 1 + (r1 - 1) = kw' + r1 := by omega
        have hb2 : kw' + 1 + (r2 - 1) = kw' + r2 := by omega
        rw [ha1, ha2, hb1, hb2] at hrec
        cases hrec with | intro wc h1 => cases h1 with | intro wc' h2 =>
        exact Exists.intro wc (Exists.intro wc' (And.intro h2.1 (And.intro h2.2.1
          (And.intro h2.2.2.1 (And.intro (by omega) (And.intro (by omega)
            (And.intro (by omega) (by omega))))))))
      . by_cases hRboth : vtreeNodeCount l < r1 /\ vtreeNodeCount l < r2
        . have hkr : vtreeNodeAtId v (kw + (vtreeNodeCount l + 1)) = some r := by
            have := vtreeNodeAtId_right_desc hkw (e := vtreeNodeCount l + 1)
              (by omega) (by have := vtreeNodeCount_pos r; omega)
            have hsub : vtreeNodeCount l + 1 - vtreeNodeCount l = 1 := by omega
            rw [hsub, vtreeNodeAtId_one] at this; exact this
          have hkr' : vtreeNodeAtId v (kw' + (vtreeNodeCount l' + 1)) = some r' := by
            have := vtreeNodeAtId_right_desc hkw' (e := vtreeNodeCount l' + 1)
              (by omega) (by have := vtreeNodeCount_pos r'; omega)
            have hsub : vtreeNodeCount l' + 1 - vtreeNodeCount l' = 1 := by omega
            rw [hsub, vtreeNodeAtId_one] at this; exact this
          have hrec := ihr hkr hkr' hiso.2
            (r1 := r1 - (vtreeNodeCount l + 1)) (r2 := r2 - (vtreeNodeCount l + 1))
            (by omega) (by omega)
          dsimp only at hrec
          have ha1 : kw + (vtreeNodeCount l + 1) + (r1 - (vtreeNodeCount l + 1)) = kw + r1 := by omega
          have ha2 : kw + (vtreeNodeCount l + 1) + (r2 - (vtreeNodeCount l + 1)) = kw + r2 := by omega
          have hb1 : kw' + (vtreeNodeCount l' + 1) + (r1 - (vtreeNodeCount l + 1)) = kw' + r1 := by omega
          have hb2 : kw' + (vtreeNodeCount l' + 1) + (r2 - (vtreeNodeCount l + 1)) = kw' + r2 := by omega
          rw [ha1, ha2, hb1, hb2] at hrec
          cases hrec with | intro wc h1 => cases h1 with | intro wc' h2 =>
          exact Exists.intro wc (Exists.intro wc' (And.intro h2.1 (And.intro h2.2.1
            (And.intro h2.2.2.1 (And.intro (by omega) (And.intro (by omega)
              (And.intro (by omega) (by omega))))))))
        . have hRootOf : forall {la ra ua1 ua2 : Vtree n} {kwa : Nat},
              vtreeNodeAtId v kwa = some (.node la ra) ->
              vtreeNodeAtId v (kwa + r1) = some ua1 ->
              vtreeNodeAtId v (kwa + r2) = some ua2 ->
              vtreeNodeCount la = vtreeNodeCount l ->
              vtreeNodeCount ra = vtreeNodeCount r ->
              v.lowestCover (Union.union ua1.vars ua2.vars) = .node la ra := by
            intro la ra ua1 ua2 kwa hkwa hka1 hka2 hcl hcr
            have hua1 : ua1.Subtree (.node la ra) := by
              have hlt : r1 < vtreeNodeCount (.node la ra) := by simp [vtreeNodeCount]; omega
              have hadd := vtreeNodeAtId_add hkwa hlt
              rw [hka1] at hadd; exact vtreeSubtreeAtOffset_subtree hadd.symm
            have hua2 : ua2.Subtree (.node la ra) := by
              have hlt : r2 < vtreeNodeCount (.node la ra) := by simp [vtreeNodeCount]; omega
              have hadd := vtreeNodeAtId_add hkwa hlt
              rw [hka2] at hadd; exact vtreeSubtreeAtOffset_subtree hadd.symm
            have hSne : (Union.union ua1.vars ua2.vars).Nonempty := by
              cases ua1.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
            have hScov : Union.union ua1.vars ua2.vars <= (Vtree.node la ra).vars :=
              Finset.union_subset hua1.vars_subset hua2.vars_subset
            have hsp1a := vtreeId_left_right_split hv hkwa hka1 hua1
            have hsp2a := vtreeId_left_right_split hv hkwa hka2 hua2
            have hLne : (Inter.inter (Union.union ua1.vars ua2.vars) la.vars).Nonempty := by
              by_cases hr10 : r1 = 0
              . have h1eq : ua1 = .node la ra := hsp1a.1.1 (by omega)
                cases la.vars_nonempty with | intro x hx =>
                exact Exists.intro x (Finset.mem_inter.2
                  (And.intro (Finset.mem_union_left _ (by rw [h1eq]; exact Finset.mem_union_left _ hx)) hx))
              . by_cases hr20 : r2 = 0
                . have h2eq : ua2 = .node la ra := hsp2a.1.1 (by omega)
                  cases la.vars_nonempty with | intro x hx =>
                  exact Exists.intro x (Finset.mem_inter.2
                    (And.intro (Finset.mem_union_right _ (by rw [h2eq]; exact Finset.mem_union_left _ hx)) hx))
                . by_cases hr1L : r1 <= vtreeNodeCount l
                  . have h1L : ua1.Subtree la := hsp1a.2.1.1 (And.intro (by omega) (by omega))
                    cases ua1.vars_nonempty with | intro x hx =>
                    exact Exists.intro x (Finset.mem_inter.2
                      (And.intro (Finset.mem_union_left _ hx) (h1L.vars_subset hx)))
                  . have hr2L : r2 <= vtreeNodeCount l := by omega
                    have h2L : ua2.Subtree la := hsp2a.2.1.1 (And.intro (by omega) (by omega))
                    cases ua2.vars_nonempty with | intro x hx =>
                    exact Exists.intro x (Finset.mem_inter.2
                      (And.intro (Finset.mem_union_right _ hx) (h2L.vars_subset hx)))
            have hRne : (Inter.inter (Union.union ua1.vars ua2.vars) ra.vars).Nonempty := by
              by_cases hr10 : r1 = 0
              . have h1eq : ua1 = .node la ra := hsp1a.1.1 (by omega)
                cases ra.vars_nonempty with | intro x hx =>
                exact Exists.intro x (Finset.mem_inter.2
                  (And.intro (Finset.mem_union_left _ (by rw [h1eq]; exact Finset.mem_union_right _ hx)) hx))
              . by_cases hr20 : r2 = 0
                . have h2eq : ua2 = .node la ra := hsp2a.1.1 (by omega)
                  cases ra.vars_nonempty with | intro x hx =>
                  exact Exists.intro x (Finset.mem_inter.2
                    (And.intro (Finset.mem_union_right _ (by rw [h2eq]; exact Finset.mem_union_right _ hx)) hx))
                . by_cases hr1R : vtreeNodeCount l < r1
                  . have h1R : ua1.Subtree ra := hsp1a.2.2.1.1
                      (And.intro (by omega) (by simp [vtreeNodeCount]; omega))
                    cases ua1.vars_nonempty with | intro x hx =>
                    exact Exists.intro x (Finset.mem_inter.2
                      (And.intro (Finset.mem_union_left _ hx) (h1R.vars_subset hx)))
                  . have hr2R : vtreeNodeCount l < r2 := by omega
                    have h2R : ua2.Subtree ra := hsp2a.2.2.1.1
                      (And.intro (by omega) (by simp [vtreeNodeCount]; omega))
                    cases ua2.vars_nonempty with | intro x hx =>
                    exact Exists.intro x (Finset.mem_inter.2
                      (And.intro (Finset.mem_union_right _ hx) (h2R.vars_subset hx)))
            exact (Vtree.eq_lowestCover_of_split hv (vtreeNodeAtId_subtree hkwa) hSne hScov hLne hRne).symm
          exact hBothRoot (hRootOf hkw hk1 hk2 rfl rfl)
            (hRootOf hkw' hk1' hk2' hcntL.symm hcntR.symm)

/-- Helper: `List.find?` congruence for pointwise-equal Boolean predicates. -/
private theorem vssdd_find_congr {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (hpq : forall a, Membership.mem l a -> p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, hpq a List.mem_cons_self]
    cases q a
    . exact ih (fun x hx => hpq x (List.mem_cons_of_mem a hx))
    . rfl

/-- `vtreeMinIsoId v k1 = vtreeMinIsoId v k2` iff `ID^{-1}(k1)` and `ID^{-1}(k2)` are isomorphic. -/
theorem vtreeMinIsoId_eq_iff {n : Nat} {v u1 u2 : Vtree n} {k1 k2 : Nat}
    (h1 : vtreeNodeAtId v k1 = some u1) (h2 : vtreeNodeAtId v k2 = some u2) :
    vtreeMinIsoId v k1 = vtreeMinIsoId v k2 <-> vtreeIsIso u1 u2 = true := by
  have hk1bd := (vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro u1 h1)
  have hk2bd := (vtreeNodeAtId_isSome_iff v k2).1 (Exists.intro u2 h2)
  have hk1ne : (k1 == 0) = false := by simp; omega
  have hk2ne : (k2 == 0) = false := by simp; omega
  let ids := (List.range (vtreeNodeCount v)).map (fun i => i + 1)
  let p1 : Nat -> Bool := fun id => match vtreeNodeAtId v id with | some w => vtreeIsIso u1 w | none => false
  let p2 : Nat -> Bool := fun id => match vtreeNodeAtId v id with | some w => vtreeIsIso u2 w | none => false
  have hk1Mem : Membership.mem ids k1 := by
    refine List.mem_map.2 (Exists.intro (k1 - 1) (And.intro ?_ (by omega)))
    exact List.mem_range.2 (by omega)
  have hk2Mem : Membership.mem ids k2 := by
    refine List.mem_map.2 (Exists.intro (k2 - 1) (And.intro ?_ (by omega)))
    exact List.mem_range.2 (by omega)
  have hp1k1 : p1 k1 = true := by dsimp only [p1]; rw [h1]; exact vtreeIsIso_refl u1
  have hp2k2 : p2 k2 = true := by dsimp only [p2]; rw [h2]; exact vtreeIsIso_refl u2
  have hfind1 : exists m1, ids.find? p1 = some m1 /\ p1 m1 = true := by
    cases hf : ids.find? p1 with
    | none =>
      have hfalse := (List.find?_eq_none.1 hf) k1 hk1Mem
      exact False.elim (hfalse hp1k1)
    | some m1 => exact Exists.intro m1 (And.intro rfl (List.find?_some hf))
  have hfind2 : exists m2, ids.find? p2 = some m2 /\ p2 m2 = true := by
    cases hf : ids.find? p2 with
    | none =>
      have hfalse := (List.find?_eq_none.1 hf) k2 hk2Mem
      exact False.elim (hfalse hp2k2)
    | some m2 => exact Exists.intro m2 (And.intro rfl (List.find?_some hf))
  cases hfind1 with | intro m1 hm1 =>
  cases hfind2 with | intro m2 hm2 =>
  have hv1 : vtreeMinIsoId v k1 = m1 := by
    unfold vtreeMinIsoId; simp only [hk1ne, Bool.false_eq_true, ite_false, h1]
    change (match ids.find? p1 with | some m => m | none => k1) = m1
    rw [hm1.1]
  have hv2 : vtreeMinIsoId v k2 = m2 := by
    unfold vtreeMinIsoId; simp only [hk2ne, Bool.false_eq_true, ite_false, h2]
    change (match ids.find? p2 with | some m => m | none => k2) = m2
    rw [hm2.1]
  rw [hv1, hv2]
  constructor
  . intro hmEq
    subst hmEq
    have h1p := hm1.2; have h2p := hm2.2
    dsimp only [p1] at h1p; dsimp only [p2] at h2p
    cases hnw : vtreeNodeAtId v m1 with
    | none => simp [hnw] at h1p
    | some w =>
      rw [hnw] at h1p h2p
      exact vtreeIsIso_trans h1p (vtreeIsIso_symm h2p)
  . intro hiso
    have hcongr : ids.find? p1 = ids.find? p2 := by
      apply vssdd_find_congr
      intro id _
      dsimp only [p1, p2]
      cases hnw : vtreeNodeAtId v id with
      | none => rfl
      | some w =>
        dsimp only
        cases hb : vtreeIsIso u1 w
        . cases hb2 : vtreeIsIso u2 w
          . rfl
          . exact absurd (vtreeIsIso_trans hiso hb2) (by rw [hb]; decide)
        . exact (vtreeIsIso_trans (vtreeIsIso_symm hiso) hb).symm
    rw [hm1.1, hm2.1] at hcongr
    exact Option.some.inj hcongr

/-- If `vtreeMinIsoId v k1 = vtreeMinIsoId v k2`, their subtrees have equal `vtreeNodeCount`. -/
theorem vtreeNodeCount_eq_of_minIsoId {n : Nat} {v u1 u2 : Vtree n} {k1 k2 : Nat}
    (h1 : vtreeNodeAtId v k1 = some u1) (h2 : vtreeNodeAtId v k2 = some u2)
    (heq : vtreeMinIsoId v k1 = vtreeMinIsoId v k2) :
    vtreeNodeCount u1 = vtreeNodeCount u2 :=
  vtreeIsIso_nodeCount ((vtreeMinIsoId_eq_iff h1 h2).1 heq)

/-- Normalized argument atom for Algorithm 4 (`const`, `lit`, or `decomp` node index). -/
inductive ApplyAtom where
  | const (b : Bool)
  | lit (pos : Bool)
  | decomp (idx : Nat)
  deriving DecidableEq, Repr

/-- Whether an `ApplyAtom` is a Boolean constant. -/
def ApplyAtom.isConst : ApplyAtom -> Bool
  | .const _ => true
  | _ => false

/-- Lines 1-4 of Algorithm 4: collapse constants and fold negation flags into base atoms. -/
def normApplyAtom (nodes : List VSSDDNode) (idx : Nat) (neg : Bool) (k : Nat) :
    Prod ApplyAtom (Prod Bool Nat) :=
  match nodes[idx]? with
  | some (.const b) => (.const (if neg then !b else b), (false, 0))
  | some (.lit pos) => (.lit (if neg then !pos else pos), (false, k))
  | some (.decomp _) => (.decomp idx, (neg, k))
  | none => (.const false, (false, 0))

/-- Negate a normalized `(ApplyAtom, neg)` pair, preserving the Line 1-2 invariant (`neg = false`
on `const`/`lit`). -/
def negApplyAtom (a : ApplyAtom) (f : Bool) : Prod ApplyAtom Bool :=
  match a with
  | .const b => (.const (!b), false)
  | .lit pos => (.lit (!pos), false)
  | .decomp idx => (.decomp idx, !f)

/-- Semantics of a normalized `(ApplyAtom, neg, k)` triple with respect to `v` and `nodes`. -/
def evalApplyAtom {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) (x : Fin n -> Bool)
    (a : ApplyAtom) (f : Bool) (k : Nat) : Bool :=
  match a with
  | .const b => b
  | .lit pos =>
    match vtreeNodeAtId v k with
    | some (.leaf var) => if pos then x var else !(x var)
    | _ => false
  | .decomp idx =>
    if f then !(evalVSSDDAt v nodes x idx k) else evalVSSDDAt v nodes x idx k

/-- Vtree respect predicate for a normalized `(ApplyAtom, f, k)` triple. -/
def ApplyAtomRespects {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (a : ApplyAtom) (f : Bool) (k : Nat) : Prop :=
  match a with
  | .const _ => f = false /\ k = 0
  | .lit _ => f = false /\ exists var : Fin n, vtreeNodeAtId v k = some (.leaf var)
  | .decomp idx =>
    (exists elems, nodes[idx]? = some (.decomp elems)) /\ VSSDDRespectsAt v nodes idx k

/-- `normApplyAtom` preserves vtree respect and semantics (with negation `neg`). -/
theorem normApplyAtom_spec {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {idx k : Nat} (neg : Bool) (hresp : VSSDDRespectsAt v nodes idx k) :
    let r := normApplyAtom nodes idx neg k
    ApplyAtomRespects v nodes r.1 r.2.1 r.2.2 /\
    (forall x : Fin n -> Bool,
      evalApplyAtom v nodes x r.1 r.2.1 r.2.2 =
        if neg then !(evalVSSDDAt v nodes x idx k) else evalVSSDDAt v nodes x idx k) := by
  rw [VSSDDRespectsAt] at hresp
  cases hnd : nodes[idx]? with
  | none => simp [hnd] at hresp
  | some nd =>
    simp only [hnd] at hresp
    cases nd with
    | const b =>
      refine And.intro (by simp [normApplyAtom, hnd, ApplyAtomRespects]) (fun x => ?_)
      simp only [normApplyAtom, hnd, evalApplyAtom, evalVSSDDAt_const _ _ _ hnd]
    | lit pos =>
      cases hresp with | intro var hvar =>
      refine And.intro (by simp [normApplyAtom, hnd, ApplyAtomRespects]; exact Exists.intro var hvar)
        (fun x => ?_)
      simp only [normApplyAtom, hnd, evalApplyAtom, evalVSSDDAt_lit _ _ _ hnd hvar, hvar]
      cases neg <;> cases pos <;> cases x var <;> rfl
    | decomp elems =>
      have hresp' : VSSDDRespectsAt v nodes idx k := by rw [VSSDDRespectsAt, hnd]; exact hresp
      refine And.intro
        (by
          simp only [normApplyAtom, hnd]
          exact And.intro (Exists.intro elems hnd) hresp')
        (fun x => by simp [normApplyAtom, hnd, evalApplyAtom])

/-- `negApplyAtom` preserves vtree respect and negates `evalApplyAtom`. -/
theorem negApplyAtom_spec {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k : Nat} (hresp : ApplyAtomRespects v nodes a f k) :
    let r := negApplyAtom a f
    ApplyAtomRespects v nodes r.1 r.2 k /\
    (forall x : Fin n -> Bool,
      evalApplyAtom v nodes x r.1 r.2 k = !(evalApplyAtom v nodes x a f k)) := by
  cases a with
  | const b =>
    exact And.intro (And.intro rfl hresp.2) (fun _ => rfl)
  | lit pos =>
    cases hresp.2 with | intro var hvar =>
    refine And.intro (And.intro rfl (Exists.intro var hvar)) (fun x => ?_)
    simp only [negApplyAtom, evalApplyAtom, hvar]
    cases pos <;> cases x var <;> rfl
  | decomp idx =>
    refine And.intro hresp (fun x => ?_)
    simp only [negApplyAtom, evalApplyAtom]
    cases f <;> cases evalVSSDDAt v nodes x idx k <;> rfl

/-- `evalApplyAtom` depends only on the variables of its vtree subtree `u = ID^{-1}(k)`. -/
theorem evalApplyAtom_dependsOnlyOn {n : Nat} {v u : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k : Nat}
    (hresp : ApplyAtomRespects v nodes a f k)
    (hk : vtreeNodeAtId v k = some u) :
    DependsOnlyOn (fun x => evalApplyAtom v nodes x a f k) u.vars := by
  cases a with
  | const b =>
    intro x y _; rfl
  | lit pos =>
    cases hresp.2 with | intro var hvar =>
    rw [hk] at hvar; simp only [Option.some.injEq] at hvar; subst hvar
    intro x y hxy
    simp only [evalApplyAtom, hk]
    rw [hxy var (by simp [Vtree.vars])]
  | decomp idx =>
    have hdep := VSSDDRespectsAt.dependsOnlyOn hresp.2 hk
    intro x y hxy
    simp only [evalApplyAtom, hdep x y hxy]

/-- Shift invariance for `ApplyAtom`: isomorphic subtrees with `IsIsoPerm u w pi` preserve
`ApplyAtomRespects` and commute with `evalApplyAtom`. -/
theorem applyAtom_shift_invariance {n : Nat} {v u w : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k l : Nat} {pi : Equiv.Perm (Fin n)}
    (hk : vtreeNodeAtId v k = some u) (hl : vtreeNodeAtId v l = some w)
    (hiso : vtreeIsIso u w = true) (hperm : IsIsoPerm u w pi)
    (hresp : ApplyAtomRespects v nodes a f k) :
    ApplyAtomRespects v nodes a f l /\
    (forall x : Fin n -> Bool,
      evalApplyAtom v nodes x a f k = evalApplyAtom v nodes (fun i => x (pi i)) a f l) := by
  cases a with
  | const b =>
    have hk0 : k = 0 := hresp.2
    subst hk0; simp [vtreeNodeAtId] at hk
  | lit pos =>
    cases hresp.2 with | intro xi hxi =>
    rw [hk] at hxi; simp only [Option.some.injEq] at hxi; subst hxi
    cases w with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf xj =>
      have hp := hperm 0 xi xj rfl rfl
      refine And.intro (And.intro hresp.1 (Exists.intro xj hl)) (fun x => ?_)
      simp only [evalApplyAtom, hk, hl, hp]
  | decomp idx =>
    have hsh := vssdd_shift_invariance hk hl hiso hperm hresp.2
    refine And.intro (And.intro hresp.1 hsh.1) (fun x => ?_)
    simp only [evalApplyAtom, hsh.2 x]

/-- Expanded element emitted by repaired Algorithm 5 (`trimmedExpand`):
`(pAtom, pf, kp, sAtom, sf, ks)`. -/
structure ExpandedElem where
  pAtom : ApplyAtom
  pf : Bool
  kp : Nat
  sAtom : ApplyAtom
  sf : Bool
  ks : Nat
  deriving DecidableEq

/-- **Repaired Algorithm 5 (`Expand`, fixing `f_alpha -> f`):** expands normalized `(a, f, k)`
at internal vtree node `ID^{-1}(kw) = .node l r` with `lSize = |l|`. -/
def trimmedExpand (nodes : List VSSDDNode) (a : ApplyAtom) (f : Bool)
    (k kw lSize : Nat) : List ExpandedElem :=
  if k == kw then
    match a with
    | .decomp idx =>
      match nodes[idx]? with
      | some (.decomp elems) =>
        elems.map (fun e =>
          let p := normApplyAtom nodes e.prime false (k + e.primeDelta)
          let s := normApplyAtom nodes e.sub f (k + e.subDelta)
          ExpandedElem.mk p.1 p.2.1 p.2.2 s.1 s.2.1 s.2.2)
      | _ => []
    | _ => []
  else if 0 < k && k < kw + 1 + lSize then
    let na := negApplyAtom a f
    [ ExpandedElem.mk a f k (.const true) false 0,
      ExpandedElem.mk na.1 na.2 k (.const false) false 0 ]
  else
    [ ExpandedElem.mk (.const true) false 0 a f k ]

/-- Base-case operator evaluation for Algorithm 4 Lines 8-11: combines two `const`/`lit` atoms
at compatible offsets into a `const`/`lit` result `(resultAtom, resultOffset)`. -/
def evalTrimmedBaseOp (op : Bool -> Bool -> Bool) (a1 a2 : ApplyAtom) (k1 k2 : Nat) :
    Prod ApplyAtom Nat :=
  let vF := op (match a1 with | .const b => b | .lit pos => !pos | .decomp _ => false)
               (match a2 with | .const b => b | .lit pos => !pos | .decomp _ => false)
  let vT := op (match a1 with | .const b => b | .lit pos => pos | .decomp _ => false)
               (match a2 with | .const b => b | .lit pos => pos | .decomp _ => false)
  if vF == vT then (.const vF, 0)
  else (.lit vT, max k1 k2)

/-- Pure unmemoized tree output of Algorithm 4 (for Lemma 17 structural invariance). -/
inductive TrimmedTree where
  | const (b : Bool)
  | lit (pos : Bool)
  | decomp (elems : List (Prod TrimmedTree (Prod Nat (Prod TrimmedTree Nat))))

mutual
/-- Pure satisfiability check on `TrimmedTree` (matches `vssddConsistentAt` on the DAG). -/
def trimmedTreeConsistent : TrimmedTree -> Bool
  | .const b => b
  | .lit _ => true
  | .decomp elems => trimmedTreeConsistentList elems

/-- Helper: disjunction of prime-and-sub consistency over a list of `TrimmedTree` elements. -/
def trimmedTreeConsistentList :
    List (Prod TrimmedTree (Prod Nat (Prod TrimmedTree Nat))) -> Bool
  | [] => false
  | e :: rest =>
    (trimmedTreeConsistent e.1 && trimmedTreeConsistent e.2.2.1) ||
      trimmedTreeConsistentList rest
end

/-- Whether `(a1, a2, k1, k2)` hits Algorithm 4's Line 8 base case. -/
def isTrimmedBase (a1 a2 : ApplyAtom) (k1 k2 : Nat) : Bool :=
  match a1, a2 with
  | .decomp _, _ => false
  | _, .decomp _ => false
  | _, _ => (k1 == 0) || (k2 == 0) || (k1 == k2)

/-- Pure recursive specification of Algorithm 4 returning `(TrimmedTree, outputOffset)`,
structurally bounded by `fuel` (strictly sufficient whenever `lcaSize <= fuel`). -/
def applyTrimmedSpec {n : Nat} (v : Vtree n) (G1 G2 : VSSDD) (op : Bool -> Bool -> Bool) :
    Nat -> ApplyAtom -> ApplyAtom -> Bool -> Bool -> Nat -> Nat -> Bool -> Prod TrimmedTree Nat
  | 0, _, _, _, _, _, _, _ => (.const false, 0)
  | fuel + 1, a1, a2, f1, f2, k1, k2, isOp =>
    let curOp := if isOp then op else Bool.and
    if isTrimmedBase a1 a2 k1 k2 then
      let r := evalTrimmedBaseOp curOp a1 a2 k1 k2
      match r.1 with
      | .const b => (.const b, 0)
      | .lit pos => (.lit pos, r.2)
      | .decomp _ => (.const false, 0)
    else
      let kw := vtreeLcaId v k1 k2
      match vtreeNodeAtId v kw with
      | some (.node l _) =>
        let lSize := vtreeNodeCount l
        let ex1 := trimmedExpand G1.nodes a1 f1 k1 kw lSize
        let ex2 := trimmedExpand G2.nodes a2 f2 k2 kw lSize
        let elems := ex1.flatMap (fun x1 =>
          ex2.filterMap (fun x2 =>
            let pr := applyTrimmedSpec v G1 G2 op fuel x1.pAtom x2.pAtom x1.pf x2.pf x1.kp x2.kp false
            if trimmedTreeConsistent pr.1 then
              let sr := applyTrimmedSpec v G1 G2 op fuel x1.sAtom x2.sAtom x1.sf x2.sf x1.ks x2.ks isOp
              let pd := if pr.2 == 0 then 0 else pr.2 - kw
              let sd := if sr.2 == 0 then 0 else sr.2 - kw
              some (pr.1, (pd, (sr.1, sd)))
            else none))
        (.decomp elems, kw)
      | _ => (.const false, 0)

/-- Helper: `lcaSize` of two offsets is `0` when `vtreeLcaId = 0`, else `|ID^{-1}(kw)|`. -/
def vtreeLcaSize {n : Nat} (v : Vtree n) (k1 k2 : Nat) : Nat :=
  match vtreeNodeAtId v (vtreeLcaId v k1 k2) with
  | some w => vtreeNodeCount w
  | none => 0

/-- Helper: `trimmedExpand` produces element lists of identical length and matching relative
offsets across isomorphic vtree nodes `w ~ w'`. -/
private theorem trimmedExpand_iso_rel {n : Nat} {v l r l' r' : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k kw k' kw' : Nat}
    (hkw : vtreeNodeAtId v kw = some (.node l r))
    (hkw' : vtreeNodeAtId v kw' = some (.node l' r'))
    (hisoL : vtreeIsIso l l' = true) (hisoR : vtreeIsIso r r' = true)
    (hr : ApplyAtomRespects v nodes a f k) (hr' : ApplyAtomRespects v nodes a f k')
    (hsub : a.isConst = true \/ (kw <= k /\ k < kw + vtreeNodeCount (.node l r)))
    (hsub' : a.isConst = true \/ (kw' <= k' /\ k' < kw' + vtreeNodeCount (.node l' r')))
    (hrel : a.isConst = true \/ k - kw = k' - kw') :
    let ex1 := trimmedExpand nodes a f k kw (vtreeNodeCount l)
    let ex2 := trimmedExpand nodes a f k' kw' (vtreeNodeCount l')
    ex1.length = ex2.length /\
    forall (i : Nat) (hi1 : i < ex1.length) (hi2 : i < ex2.length),
      let x1 := ex1[i]'hi1
      let x2 := ex2[i]'hi2
      x1.pAtom = x2.pAtom /\ x1.pf = x2.pf /\ x1.sAtom = x2.sAtom /\ x1.sf = x2.sf /\
      ApplyAtomRespects v nodes x1.pAtom x1.pf x1.kp /\
      ApplyAtomRespects v nodes x2.pAtom x2.pf x2.kp /\
      ApplyAtomRespects v nodes x1.sAtom x1.sf x1.ks /\
      ApplyAtomRespects v nodes x2.sAtom x2.sf x2.ks /\
      ((x1.kp = 0 /\ x2.kp = 0) \/
        (kw < x1.kp /\ x1.kp < kw + 1 + vtreeNodeCount l /\
         kw' < x2.kp /\ x2.kp < kw' + 1 + vtreeNodeCount l' /\
         x1.kp - kw = x2.kp - kw')) /\
      ((x1.ks = 0 /\ x2.ks = 0) \/
        (kw + 1 + vtreeNodeCount l <= x1.ks /\ x1.ks < kw + vtreeNodeCount (.node l r) /\
         kw' + 1 + vtreeNodeCount l' <= x2.ks /\ x2.ks < kw' + vtreeNodeCount (.node l' r') /\
         x1.ks - kw = x2.ks - kw')) := by
  dsimp only
  have hcntL : vtreeNodeCount l = vtreeNodeCount l' := vtreeIsIso_nodeCount hisoL
  have hcntR : vtreeNodeCount r = vtreeNodeCount r' := vtreeIsIso_nodeCount hisoR
  have hkwPos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hkw)).1
  have hkw'Pos : 1 <= kw' := ((vtreeNodeAtId_isSome_iff v kw').1 (Exists.intro _ hkw')).1
  cases a with
  | const b =>
    have hk0 : k = 0 := hr.2
    have hk'0 : k' = 0 := hr'.2
    subst hk0; subst hk'0
    have hne1 : (0 == kw) = false := by simp; omega
    have hne2 : (0 == kw') = false := by simp; omega
    have h0lt1 : (decide (0 < 0) && decide (0 < kw + 1 + vtreeNodeCount l)) = false := rfl
    have h0lt2 : (decide (0 < 0) && decide (0 < kw' + 1 + vtreeNodeCount l')) = false := rfl
    refine And.intro (by simp [trimmedExpand, hne1, hne2]) (fun i hi1 hi2 => ?_)
    have hi0 : i = 0 := by simp [trimmedExpand, hne1] at hi1; omega
    subst hi0
    simp only [trimmedExpand, hne1, hne2, h0lt1, h0lt2, Bool.false_eq_true, ite_false]
    simp [ApplyAtomRespects, hr.1]
  | lit pos =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) := by
      rcases hsub with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    have hSub2 : kw' <= k' /\ k' < kw' + vtreeNodeCount (.node l' r') := by
      rcases hsub' with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    have hRel : k - kw = k' - kw' := by
      rcases hrel with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    cases hr.2 with | intro v1 hv1 =>
    cases hr'.2 with | intro v2 hv2 =>
    have hne1 : Not (k = kw) := fun heq => by subst heq; rw [hkw] at hv1; cases hv1
    have hne2 : Not (k' = kw') := fun heq => by subst heq; rw [hkw'] at hv2; cases hv2
    have hbeq1 : (k == kw) = false := by simp [hne1]
    have hbeq2 : (k' == kw') = false := by simp [hne2]
    by_cases hLeft : k < kw + 1 + vtreeNodeCount l
    . have hLeft' : k' < kw' + 1 + vtreeNodeCount l' := by omega
      have hc1 : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
      have hc2 : (decide (0 < k') && decide (k' < kw' + 1 + vtreeNodeCount l')) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft'
      refine And.intro (by simp [trimmedExpand, hbeq1, hbeq2, hc1, hc2]) (fun i hi1 hi2 => ?_)
      simp only [trimmedExpand, hbeq1, hc1, Bool.false_eq_true, ite_false, ite_true] at hi1
      simp only [trimmedExpand, hbeq1, hbeq2, hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
      have hhi : i = 0 \/ i = 1 := by simp at hi1; omega
      rcases hhi with rfl | rfl
      . simp only [List.getElem_cons_zero]
        exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
          (And.intro hr (And.intro hr' (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
            (And.intro (Or.inr (And.intro (by omega) (And.intro hLeft (And.intro (by omega)
              (And.intro hLeft' hRel))))) (Or.inl (And.intro trivial trivial))))))))))
      . simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        have hn1 := (negApplyAtom_spec hr).1
        have hn2 := (negApplyAtom_spec hr').1
        exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
          (And.intro hn1 (And.intro hn2 (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
            (And.intro (Or.inr (And.intro (by omega) (And.intro hLeft (And.intro (by omega)
              (And.intro hLeft' hRel))))) (Or.inl (And.intro trivial trivial))))))))))
    . have hRight' : Not (k' < kw' + 1 + vtreeNodeCount l') := by omega
      have hc1 : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by
        simp [hLeft]
      have hc2 : (decide (0 < k') && decide (k' < kw' + 1 + vtreeNodeCount l')) = false := by
        simp [hRight']
      refine And.intro (by simp [trimmedExpand, hbeq1, hbeq2, hc1, hc2]) (fun i hi1 hi2 => ?_)
      have hi0 : i = 0 := by simp [trimmedExpand, hbeq1, hc1] at hi1; omega
      subst hi0
      simp only [trimmedExpand, hbeq1, hbeq2, hc1, hc2, Bool.false_eq_true, ite_false,
        List.getElem_cons_zero]
      exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
        (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
          (And.intro hr (And.intro hr'
            (And.intro (Or.inl (And.intro trivial trivial)) (Or.inr (And.intro (by omega)
              (And.intro hSub1.2 (And.intro (by omega) (And.intro hSub2.2 hRel)))))))))))))
  | decomp idx =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) := by
      rcases hsub with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    have hSub2 : kw' <= k' /\ k' < kw' + vtreeNodeCount (.node l' r') := by
      rcases hsub' with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    have hRel : k - kw = k' - kw' := by
      rcases hrel with h | h
      . simp [ApplyAtom.isConst] at h
      . exact h
    by_cases hEq : k = kw
    . have hEq' : k' = kw' := by omega
      subst hEq; subst hEq'
      cases hr.1 with | intro elems helems =>
      refine And.intro (by simp [trimmedExpand, helems]) (fun i hi1 hi2 => ?_)
      simp only [trimmedExpand, beq_self_eq_true, ite_true, helems] at hi1 hi2
      simp only [trimmedExpand, beq_self_eq_true, ite_true, helems]
      have hiEl : i < elems.length := by simpa using hi1
      simp only [List.getElem_map]
      have hresp1 := hr.2; rw [VSSDDRespectsAt, helems] at hresp1
      have hresp2 := hr'.2; rw [VSSDDRespectsAt, helems] at hresp2
      cases hresp1 with | intro l1 hl1 => cases hl1 with | intro r1 hr1 =>
      cases hresp2 with | intro l2 hl2 => cases hl2 with | intro r2 hr2 =>
      have hl1Eq : Vtree.node l1 r1 = .node l r := by
        rw [hkw] at hr1; exact Option.some.inj hr1.1.symm
      have hl2Eq : Vtree.node l2 r2 = .node l' r' := by
        rw [hkw'] at hr2; exact Option.some.inj hr2.1.symm
      cases hl1Eq; cases hl2Eq
      let e := elems[i]'hiEl
      have heMem : Membership.mem elems e := List.getElem_mem hiEl
      cases hr1.2.1 e heMem with | intro _ h1a => cases h1a with | intro _ hps1 =>
      cases hr2.2.1 e heMem with | intro _ h2a => cases h2a with | intro _ hps2 =>
      have hpSpec1 : ApplyAtomRespects v nodes (normApplyAtom nodes e.prime false (k + e.primeDelta)).1
          (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.1
          (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 := by
        rcases hps1.1 with hbc | hnc
        . cases hbc with | intro b hb =>
          exact (normApplyAtom_spec false (by rw [VSSDDRespectsAt, hb]; trivial)).1
        . exact (normApplyAtom_spec false hnc.2.2).1
      have hpSpec2 : ApplyAtomRespects v nodes (normApplyAtom nodes e.prime false (k' + e.primeDelta)).1
          (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.1
          (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.2 := by
        rcases hps2.1 with hbc | hnc
        . cases hbc with | intro b hb =>
          exact (normApplyAtom_spec false (by rw [VSSDDRespectsAt, hb]; trivial)).1
        . exact (normApplyAtom_spec false hnc.2.2).1
      have hsSpec1 : ApplyAtomRespects v nodes (normApplyAtom nodes e.sub f (k + e.subDelta)).1
          (normApplyAtom nodes e.sub f (k + e.subDelta)).2.1
          (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 := by
        rcases hps1.2 with hbc | hnc
        . cases hbc with | intro b hb =>
          exact (normApplyAtom_spec f (by rw [VSSDDRespectsAt, hb]; trivial)).1
        . exact (normApplyAtom_spec f hnc.2.2).1
      have hsSpec2 : ApplyAtomRespects v nodes (normApplyAtom nodes e.sub f (k' + e.subDelta)).1
          (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.1
          (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.2 := by
        rcases hps2.2 with hbc | hnc
        . cases hbc with | intro b hb =>
          exact (normApplyAtom_spec f (by rw [VSSDDRespectsAt, hb]; trivial)).1
        . exact (normApplyAtom_spec f hnc.2.2).1
      have hpEqAtom : (normApplyAtom nodes e.prime false (k + e.primeDelta)).1 =
            (normApplyAtom nodes e.prime false (k' + e.primeDelta)).1 /\
          (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.1 =
            (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.1 := by
        cases hnd : nodes[e.prime]? with
        | none => simp [normApplyAtom, hnd]
        | some nd => cases nd <;> simp [normApplyAtom, hnd]
      have hsEqAtom : (normApplyAtom nodes e.sub f (k + e.subDelta)).1 =
            (normApplyAtom nodes e.sub f (k' + e.subDelta)).1 /\
          (normApplyAtom nodes e.sub f (k + e.subDelta)).2.1 =
            (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.1 := by
        cases hnd : nodes[e.sub]? with
        | none => simp [normApplyAtom, hnd]
        | some nd => cases nd <;> simp [normApplyAtom, hnd]
      have hpOff :
          ((normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 = 0 /\
           (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.2 = 0) \/
          (k < (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 /\
           (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 < k + 1 + vtreeNodeCount l /\
           k' < (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.2 /\
           (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.2 < k' + 1 + vtreeNodeCount l' /\
           (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 - k =
             (normApplyAtom nodes e.prime false (k' + e.primeDelta)).2.2 - k') := by
        rcases hps1.1 with hbc | hnc1
        . cases hbc with | intro b hb =>
          exact Or.inl (And.intro (by simp [normApplyAtom, hb]) (by simp [normApplyAtom, hb]))
        . rcases hps2.1 with hbc2 | hnc2
          . cases hbc2 with | intro b hb =>
            have h1 := hnc1.2.2; rw [VSSDDRespectsAt, hb] at h1
            exact Or.inl (And.intro (by simp [normApplyAtom, hb]) (by simp [normApplyAtom, hb]))
          . cases hnd : nodes[e.prime]? with
            | none => have h1 := hnc1.2.2; rw [VSSDDRespectsAt, hnd] at h1; exact False.elim h1
            | some nd =>
              cases nd with
              | const b => exact Or.inl (And.intro (by simp [normApplyAtom, hnd]) (by simp [normApplyAtom, hnd]))
              | lit _ =>
                simp only [normApplyAtom, hnd]
                exact Or.inr (And.intro (by omega) (And.intro (by omega)
                  (And.intro (by omega) (And.intro (by omega) (by omega)))))
              | decomp _ =>
                simp only [normApplyAtom, hnd]
                exact Or.inr (And.intro (by omega) (And.intro (by omega)
                  (And.intro (by omega) (And.intro (by omega) (by omega)))))
      have hsOff :
          ((normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 = 0 /\
           (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.2 = 0) \/
          (k + 1 + vtreeNodeCount l <= (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 /\
           (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 < k + vtreeNodeCount (.node l r) /\
           k' + 1 + vtreeNodeCount l' <= (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.2 /\
           (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.2 < k' + vtreeNodeCount (.node l' r') /\
           (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 - k =
             (normApplyAtom nodes e.sub f (k' + e.subDelta)).2.2 - k') := by
        have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
        have hcntLR' : vtreeNodeCount (.node l' r') = 1 + vtreeNodeCount l' + vtreeNodeCount r' := rfl
        rcases hps1.2 with hbc | hnc1
        . cases hbc with | intro b hb =>
          exact Or.inl (And.intro (by simp [normApplyAtom, hb]) (by simp [normApplyAtom, hb]))
        . rcases hps2.2 with hbc2 | hnc2
          . cases hbc2 with | intro b hb =>
            exact Or.inl (And.intro (by simp [normApplyAtom, hb]) (by simp [normApplyAtom, hb]))
          . cases hnd : nodes[e.sub]? with
            | none => have h1 := hnc1.2.2; rw [VSSDDRespectsAt, hnd] at h1; exact False.elim h1
            | some nd =>
              cases nd with
              | const b => exact Or.inl (And.intro (by simp [normApplyAtom, hnd]) (by simp [normApplyAtom, hnd]))
              | lit _ =>
                simp only [normApplyAtom, hnd]
                exact Or.inr (And.intro (by omega) (And.intro (by omega)
                  (And.intro (by omega) (And.intro (by omega) (by omega)))))
              | decomp _ =>
                simp only [normApplyAtom, hnd]
                exact Or.inr (And.intro (by omega) (And.intro (by omega)
                  (And.intro (by omega) (And.intro (by omega) (by omega)))))
      exact And.intro hpEqAtom.1 (And.intro hpEqAtom.2 (And.intro hsEqAtom.1 (And.intro hsEqAtom.2
        (And.intro hpSpec1 (And.intro hpSpec2 (And.intro hsSpec1 (And.intro hsSpec2
          (And.intro hpOff hsOff))))))))
    . have hEq' : Ne k' kw' := by omega
      have hbeq1 : (k == kw) = false := by simp [hEq]
      have hbeq2 : (k' == kw') = false := by simp [hEq']
      by_cases hLeft : k < kw + 1 + vtreeNodeCount l
      . have hLeft' : k' < kw' + 1 + vtreeNodeCount l' := by omega
        have hc1 : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
        have hc2 : (decide (0 < k') && decide (k' < kw' + 1 + vtreeNodeCount l')) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft'
        refine And.intro (by simp [trimmedExpand, hbeq1, hbeq2, hc1, hc2]) (fun i hi1 hi2 => ?_)
        simp only [trimmedExpand, hbeq1, hc1, Bool.false_eq_true, ite_false, ite_true] at hi1
        simp only [trimmedExpand, hbeq1, hbeq2, hc1, hc2, Bool.false_eq_true, ite_false, ite_true]
        have hhi : i = 0 \/ i = 1 := by simp at hi1; omega
        rcases hhi with rfl | rfl
        . simp only [List.getElem_cons_zero]
          exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
            (And.intro hr (And.intro hr' (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
              (And.intro (Or.inr (And.intro (by omega) (And.intro hLeft (And.intro (by omega)
                (And.intro hLeft' hRel))))) (Or.inl (And.intro trivial trivial))))))))))
        . simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          have hn1 := (negApplyAtom_spec hr).1
          have hn2 := (negApplyAtom_spec hr').1
          exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
            (And.intro hn1 (And.intro hn2 (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
              (And.intro (Or.inr (And.intro (by omega) (And.intro hLeft (And.intro (by omega)
                (And.intro hLeft' hRel))))) (Or.inl (And.intro trivial trivial))))))))))
      . have hRight' : Not (k' < kw' + 1 + vtreeNodeCount l') := by omega
        have hc1 : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by simp [hLeft]
        have hc2 : (decide (0 < k') && decide (k' < kw' + 1 + vtreeNodeCount l')) = false := by simp [hRight']
        refine And.intro (by simp [trimmedExpand, hbeq1, hbeq2, hc1, hc2]) (fun i hi1 hi2 => ?_)
        have hi0 : i = 0 := by simp [trimmedExpand, hbeq1, hc1] at hi1; omega
        subst hi0
        simp only [trimmedExpand, hbeq1, hbeq2, hc1, hc2, Bool.false_eq_true, ite_false,
          List.getElem_cons_zero]
        exact And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
          (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl)
            (And.intro hr (And.intro hr'
              (And.intro (Or.inl (And.intro trivial trivial)) (Or.inr (And.intro (by omega)
                (And.intro hSub1.2 (And.intro (by omega) (And.intro hSub2.2 hRel)))))))))))))

/-- Helper: `flatMap`/`filterMap` list identity from indexwise element agreement. -/
private theorem list_flatMap_filterMap_eq {alpha beta gamma : Type}
    (l1 l1' : List alpha) (l2 l2' : List beta)
    (f : alpha -> beta -> Option gamma) (f' : alpha -> beta -> Option gamma)
    (hlen1 : l1.length = l1'.length) (hlen2 : l2.length = l2'.length)
    (heq : forall (i : Nat) (hi1 : i < l1.length) (hi1' : i < l1'.length)
        (j : Nat) (hj2 : j < l2.length) (hj2' : j < l2'.length),
      f (l1[i]'hi1) (l2[j]'hj2) = f' (l1'[i]'hi1') (l2'[j]'hj2')) :
    l1.flatMap (fun a => l2.filterMap (fun b => f a b)) =
    l1'.flatMap (fun a => l2'.filterMap (fun b => f' a b)) := by
  have hfm : forall (a : alpha) (a' : alpha),
      (forall (j : Nat) (hj2 : j < l2.length) (hj2' : j < l2'.length),
        f a (l2[j]'hj2) = f' a' (l2'[j]'hj2')) ->
      l2.filterMap (fun b => f a b) = l2'.filterMap (fun b => f' a' b) := by
    intro a a'
    clear l1 l1' hlen1 heq
    induction l2 generalizing l2' with
    | nil =>
      intro _
      cases l2' with
      | nil => rfl
      | cons _ _ => simp at hlen2
    | cons b bs ih =>
      intro hb
      cases l2' with
      | nil => simp at hlen2
      | cons b' bs' =>
        simp only [List.length_cons] at hlen2
        have h0 := hb 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        simp only [List.filterMap_cons, h0]
        have hrest := ih bs' (by omega) (fun j hj hj' => by
          have := hb (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hj')
          simpa using this)
        cases f' a' b' <;> simp [hrest]
  induction l1 generalizing l1' with
  | nil =>
    cases l1' with
    | nil => rfl
    | cons _ _ => simp at hlen1
  | cons a as ih =>
    cases l1' with
    | nil => simp at hlen1
    | cons a' as' =>
      simp only [List.length_cons] at hlen1
      simp only [List.flatMap_cons]
      have hhead := hfm a a' (fun j hj hj' => by
        have := heq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) j hj hj'
        simpa using this)
      have htail := ih as' (by omega) (fun i hi1 hi1' j hj2 hj2' => by
        have := heq (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi1') j hj2 hj2'
        simpa using this)
      rw [hhead, htail]

/-- Helper: characterizing `(kw, w)` and relative bounds for `vtreeLcaId` when either offset may be `0`. -/
theorem vtreeLcaId_general {n : Nat} {v : Vtree n} {nodes1 nodes2 : List VSSDDNode}
    {a1 a2 : ApplyAtom} {f1 f2 : Bool} {k1 k2 : Nat}
    (hv : v.IsValid)
    (hr1 : ApplyAtomRespects v nodes1 a1 f1 k1) (hr2 : ApplyAtomRespects v nodes2 a2 f2 k2) :
    let kw := vtreeLcaId v k1 k2
    (a1.isConst = true /\ a2.isConst = true /\ kw = 0) \/
    (exists w : Vtree n,
      vtreeNodeAtId v kw = some w /\
      (a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount w)) /\
      (a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount w))) := by
  have hNonConstNode : forall {nodes : List VSSDDNode} {a : ApplyAtom} {f : Bool} {k : Nat},
      ApplyAtomRespects v nodes a f k -> a.isConst = false ->
      exists u : Vtree n, vtreeNodeAtId v k = some u /\ 1 <= k := by
    intro nodes a f k hr hnc
    cases a with
    | const _ => simp [ApplyAtom.isConst] at hnc
    | lit _ =>
      cases hr.2 with | intro var hvar =>
      exact Exists.intro (.leaf var) (And.intro hvar
        ((vtreeNodeAtId_isSome_iff v k).1 (Exists.intro _ hvar)).1)
    | decomp idx =>
      cases hr.1 with | intro elems helems =>
      have hrv := hr.2; rw [VSSDDRespectsAt, helems] at hrv
      cases hrv with | intro l hl => cases hl with | intro r hr' =>
      exact Exists.intro (.node l r) (And.intro hr'.1
        ((vtreeNodeAtId_isSome_iff v k).1 (Exists.intro _ hr'.1)).1)
  cases hc1 : a1.isConst
  . cases hNonConstNode hr1 hc1 with | intro u1 hu1 =>
    cases hc2 : a2.isConst
    . cases hNonConstNode hr2 hc2 with | intro u2 hu2 =>
      have hsp := vtreeLcaId_spec hv hu1.1 hu2.1
      dsimp only at hsp
      exact Or.inr (Exists.intro (v.lowestCover (Union.union u1.vars u2.vars))
        (And.intro hsp.1 (And.intro (Or.inr (And.intro hsp.2.2.2.1 (by omega)))
          (Or.inr (And.intro hsp.2.2.2.2.1 (by omega))))))
    . cases a2 with
      | lit _ | decomp _ => simp [ApplyAtom.isConst] at hc2
      | const _ =>
        have hk20 : k2 = 0 := hr2.2
        subst hk20
        have hk1ne : (k1 == 0) = false := by simp; omega
        have hkw : vtreeLcaId v k1 0 = k1 := by simp [vtreeLcaId, hk1ne]
        refine Or.inr (Exists.intro u1 (And.intro (by rw [hkw]; exact hu1.1)
          (And.intro (Or.inr (And.intro (by omega) (by have := vtreeNodeCount_pos u1; omega)))
            (Or.inl rfl))))
  . cases a1 with
    | lit _ | decomp _ => simp [ApplyAtom.isConst] at hc1
    | const _ =>
      have hk10 : k1 = 0 := hr1.2
      subst hk10
      cases hc2 : a2.isConst
      . cases hNonConstNode hr2 hc2 with | intro u2 hu2 =>
        have hkw : vtreeLcaId v 0 k2 = k2 := by simp [vtreeLcaId]
        refine Or.inr (Exists.intro u2 (And.intro (by rw [hkw]; exact hu2.1)
          (And.intro (Or.inl rfl)
            (Or.inr (And.intro (by omega) (by have := vtreeNodeCount_pos u2; omega))))))
      . cases a2 with
        | lit _ | decomp _ => simp [ApplyAtom.isConst] at hc2
        | const _ =>
          have hk20 : k2 = 0 := hr2.2
          subst hk20
          exact Or.inl (And.intro rfl (And.intro rfl rfl))

/-- **Lemma 17 (Structural Isomorphism Invariance of Trimmed `Apply`, Appendix B):**
under conditions `(I)` (`a1` constant or `k1 - ID(w) = k1' - ID(w')`), `(II)` (`a2` constant or
`k2 - ID(w) = k2' - ID(w')`), and `(III)` (`w ~ w'`, or both LCAs are `0`), `applyTrimmedSpec`
produces the exact same `TrimmedTree` and matching relative output offsets. -/
theorem lemma17_trimmed_apply_iso_invariance {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (hv : v.IsValid) (op : Bool -> Bool -> Bool) :
    forall (fuel : Nat) (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 k1' k2' : Nat) (isOp : Bool),
      ApplyAtomRespects v G1.nodes a1 f1 k1 ->
      ApplyAtomRespects v G2.nodes a2 f2 k2 ->
      ApplyAtomRespects v G1.nodes a1 f1 k1' ->
      ApplyAtomRespects v G2.nodes a2 f2 k2' ->
      (a1.isConst = true \/ k1 - vtreeLcaId v k1 k2 = k1' - vtreeLcaId v k1' k2') ->
      (a2.isConst = true \/ k2 - vtreeLcaId v k1 k2 = k2' - vtreeLcaId v k1' k2') ->
      ((vtreeLcaId v k1 k2 = 0 /\ vtreeLcaId v k1' k2' = 0) \/
        exists w w' : Vtree n,
          vtreeNodeAtId v (vtreeLcaId v k1 k2) = some w /\
          vtreeNodeAtId v (vtreeLcaId v k1' k2') = some w' /\
          vtreeIsIso w w' = true) ->
      let r1 := applyTrimmedSpec v G1 G2 op fuel a1 a2 f1 f2 k1 k2 isOp
      let r2 := applyTrimmedSpec v G1 G2 op fuel a1 a2 f1 f2 k1' k2' isOp
      r1.1 = r2.1 /\
      ((r1.2 = 0 /\ r2.2 = 0) \/
        (vtreeLcaId v k1 k2 <= r1.2 /\ vtreeLcaId v k1' k2' <= r2.2 /\
          r1.2 - vtreeLcaId v k1 k2 = r2.2 - vtreeLcaId v k1' k2')) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a1 a2 f1 f2 k1 k2 k1' k2' isOp _ _ _ _ _ _ _
    exact And.intro rfl (Or.inl (And.intro rfl rfl))
  | succ fuel ih =>
    intro a1 a2 f1 f2 k1 k2 k1' k2' isOp hr1 hr2 hr1' hr2' hI hII hIII
    dsimp only
    let kw := vtreeLcaId v k1 k2
    let kw' := vtreeLcaId v k1' k2'
    have hg1 := vtreeLcaId_general hv hr1 hr2
    have hg2 := vtreeLcaId_general hv hr1' hr2'
    dsimp only at hg1 hg2
    have hBaseEq : isTrimmedBase a1 a2 k1 k2 = isTrimmedBase a1 a2 k1' k2' := by
      cases a1 <;> cases a2 <;> simp only [isTrimmedBase]
      . have hk10 : k1 = 0 := hr1.2; have hk1'0 : k1' = 0 := hr1'.2; simp [hk10, hk1'0]
      . have hk10 : k1 = 0 := hr1.2; have hk1'0 : k1' = 0 := hr1'.2; simp [hk10, hk1'0]
      . have hk20 : k2 = 0 := hr2.2; have hk2'0 : k2' = 0 := hr2'.2; simp [hk20, hk2'0]
      . cases hr1.2 with | intro v1 hv1 =>
        cases hr2.2 with | intro v2 hv2 =>
        cases hr1'.2 with | intro v1' hv1' =>
        cases hr2'.2 with | intro v2' hv2' =>
        have hp1 := ((vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro _ hv1)).1
        have hp2 := ((vtreeNodeAtId_isSome_iff v k2).1 (Exists.intro _ hv2)).1
        have hp1' := ((vtreeNodeAtId_isSome_iff v k1').1 (Exists.intro _ hv1')).1
        have hp2' := ((vtreeNodeAtId_isSome_iff v k2').1 (Exists.intro _ hv2')).1
        have h1ne : (k1 == 0) = false := by simp; omega
        have h2ne : (k2 == 0) = false := by simp; omega
        have h1'ne : (k1' == 0) = false := by simp; omega
        have h2'ne : (k2' == 0) = false := by simp; omega
        have hrI : k1 - kw = k1' - kw' := by
          rcases hI with h | h
          . cases h
          . exact h
        have hrII : k2 - kw = k2' - kw' := by
          rcases hII with h | h
          . cases h
          . exact h
        have hle1 : kw <= k1 /\ kw <= k2 := by
          rcases hg1 with h | h
          . cases h.1
          . cases h with | intro w hw =>
            refine And.intro ?_ ?_
            . rcases hw.2.1 with h | h
              . cases h
              . exact h.1
            . rcases hw.2.2 with h | h
              . cases h
              . exact h.1
        have hle2 : kw' <= k1' /\ kw' <= k2' := by
          rcases hg2 with h | h
          . cases h.1
          . cases h with | intro w hw =>
            refine And.intro ?_ ?_
            . rcases hw.2.1 with h | h
              . cases h
              . exact h.1
            . rcases hw.2.2 with h | h
              . cases h
              . exact h.1
        simp only [h1ne, h2ne, h1'ne, h2'ne, Bool.false_or]
        by_cases heq12 : k1 = k2
        . have heq12' : k1' = k2' := by omega
          simp [heq12, heq12']
        . have hne12' : Ne k1' k2' := by omega
          simp [heq12, hne12']
    by_cases hb : isTrimmedBase a1 a2 k1 k2 = true
    . have hb' : isTrimmedBase a1 a2 k1' k2' = true := by rw [<- hBaseEq]; exact hb
      simp only [applyTrimmedSpec, hb, hb', ite_true]
      let curOp := if isOp then op else Bool.and
      have hBaseOff : (evalTrimmedBaseOp curOp a1 a2 k1 k2).1 = (evalTrimmedBaseOp curOp a1 a2 k1' k2').1 /\
          (((evalTrimmedBaseOp curOp a1 a2 k1 k2).2 = 0 /\ (evalTrimmedBaseOp curOp a1 a2 k1' k2').2 = 0) \/
           (kw <= (evalTrimmedBaseOp curOp a1 a2 k1 k2).2 /\
            kw' <= (evalTrimmedBaseOp curOp a1 a2 k1' k2').2 /\
            (evalTrimmedBaseOp curOp a1 a2 k1 k2).2 - kw =
              (evalTrimmedBaseOp curOp a1 a2 k1' k2').2 - kw')) := by
        have hmx1 : max k1 k2 = kw := by
          cases a1 with
          | decomp _ => simp [isTrimmedBase] at hb
          | const _ =>
            have hk10 : k1 = 0 := hr1.2; subst hk10
            have hkw0 : kw = k2 := by simp [kw, vtreeLcaId]
            rw [hkw0]; omega
          | lit _ =>
            cases a2 with
            | decomp _ => simp [isTrimmedBase] at hb
            | const _ =>
              have hk20 : k2 = 0 := hr2.2; subst hk20
              cases hr1.2 with | intro _ hv1 =>
              have hp1 := ((vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro _ hv1)).1
              have hk1ne : (k1 == 0) = false := by simp; omega
              have hkw0 : kw = k1 := by simp [kw, vtreeLcaId, hk1ne]
              rw [hkw0]; omega
            | lit _ =>
              cases hr1.2 with | intro v1 hv1 =>
              cases hr2.2 with | intro v2 hv2 =>
              have hp1 := ((vtreeNodeAtId_isSome_iff v k1).1 (Exists.intro _ hv1)).1
              have hp2 := ((vtreeNodeAtId_isSome_iff v k2).1 (Exists.intro _ hv2)).1
              have h12 : k1 = k2 := by
                simp only [isTrimmedBase, Bool.or_eq_true, beq_iff_eq] at hb; omega
              subst h12
              have hsp := vtreeLcaId_spec hv hv1 hv1
              dsimp only at hsp
              have hlc := lowestCover_in_subtree hv (vtreeNodeAtId_subtree hv1)
                (Union.union (Vtree.leaf v1).vars (Vtree.leaf v1).vars)
                (by simp [Vtree.vars]) (by simp [Vtree.vars])
              simp only [Vtree.lowestCover] at hlc
              have hkwNode : vtreeNodeAtId v kw = some (.leaf v1) := by
                have h1s := hsp.1; rw [hlc] at h1s; exact h1s
              have heqk : kw = k1 := vtreeNodeAtId_injective hv hkwNode hv1
              rw [heqk]; omega
        have hmx2 : max k1' k2' = kw' := by
          cases a1 with
          | decomp _ => simp [isTrimmedBase] at hb'
          | const _ =>
            have hk10 : k1' = 0 := hr1'.2; subst hk10
            have hkw0 : kw' = k2' := by simp [kw', vtreeLcaId]
            rw [hkw0]; omega
          | lit _ =>
            cases a2 with
            | decomp _ => simp [isTrimmedBase] at hb'
            | const _ =>
              have hk20 : k2' = 0 := hr2'.2; subst hk20
              cases hr1'.2 with | intro _ hv1 =>
              have hp1 := ((vtreeNodeAtId_isSome_iff v k1').1 (Exists.intro _ hv1)).1
              have hk1ne : (k1' == 0) = false := by simp; omega
              have hkw0 : kw' = k1' := by simp [kw', vtreeLcaId, hk1ne]
              rw [hkw0]; omega
            | lit _ =>
              cases hr1'.2 with | intro v1 hv1 =>
              cases hr2'.2 with | intro v2 hv2 =>
              have hp1 := ((vtreeNodeAtId_isSome_iff v k1').1 (Exists.intro _ hv1)).1
              have hp2 := ((vtreeNodeAtId_isSome_iff v k2').1 (Exists.intro _ hv2)).1
              have h12 : k1' = k2' := by
                simp only [isTrimmedBase, Bool.or_eq_true, beq_iff_eq] at hb'; omega
              subst h12
              have hsp := vtreeLcaId_spec hv hv1 hv1
              dsimp only at hsp
              have hlc := lowestCover_in_subtree hv (vtreeNodeAtId_subtree hv1)
                (Union.union (Vtree.leaf v1).vars (Vtree.leaf v1).vars)
                (by simp [Vtree.vars]) (by simp [Vtree.vars])
              simp only [Vtree.lowestCover] at hlc
              have hkwNode : vtreeNodeAtId v kw' = some (.leaf v1) := by
                have h1s := hsp.1; rw [hlc] at h1s; exact h1s
              have heqk : kw' = k1' := vtreeNodeAtId_injective hv hkwNode hv1
              rw [heqk]; omega
        have hcond : forall (b : Bool) (c1 c2 : ApplyAtom),
            (if b = true then (c1, 0) else (c2, max k1 k2)).1 =
              (if b = true then (c1, 0) else (c2, max k1' k2')).1 /\
            (((if b = true then (c1, 0) else (c2, max k1 k2)).2 = 0 /\
              (if b = true then (c1, 0) else (c2, max k1' k2')).2 = 0) \/
             (kw <= (if b = true then (c1, 0) else (c2, max k1 k2)).2 /\
              kw' <= (if b = true then (c1, 0) else (c2, max k1' k2')).2 /\
              (if b = true then (c1, 0) else (c2, max k1 k2)).2 - kw =
                (if b = true then (c1, 0) else (c2, max k1' k2')).2 - kw')) := by
          intro b c1 c2
          cases b
          . simp only [Bool.false_eq_true, ite_false]
            rw [hmx1, hmx2]
            exact And.intro trivial (Or.inr (And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _) (by omega))))
          . simp only [ite_true]
            exact And.intro trivial (Or.inl (And.intro trivial trivial))
        exact hcond _ _ _
      cases hrA : (evalTrimmedBaseOp curOp a1 a2 k1 k2).1 with
      | const b =>
        have hrA' : (evalTrimmedBaseOp curOp a1 a2 k1' k2').1 = .const b := by
          rw [<- hBaseOff.1]; exact hrA
        dsimp only [curOp] at hrA'
        rw [hrA']
        exact And.intro rfl (Or.inl (And.intro rfl rfl))
      | lit pos =>
        have hrA' : (evalTrimmedBaseOp curOp a1 a2 k1' k2').1 = .lit pos := by
          rw [<- hBaseOff.1]; exact hrA
        dsimp only [curOp] at hrA'
        rw [hrA']
        exact And.intro rfl hBaseOff.2
      | decomp idx =>
        have hrA' : (evalTrimmedBaseOp curOp a1 a2 k1' k2').1 = .decomp idx := by
          rw [<- hBaseOff.1]; exact hrA
        dsimp only [curOp] at hrA'
        rw [hrA']
        exact And.intro rfl (Or.inl (And.intro rfl rfl))
    . have hbF : isTrimmedBase a1 a2 k1 k2 = false := Bool.eq_false_iff.2 hb
      have hbF' : isTrimmedBase a1 a2 k1' k2' = false := by rw [<- hBaseEq]; exact hbF
      simp only [applyTrimmedSpec, hbF, hbF', Bool.false_eq_true, ite_false]
      rcases hIII with h00 | hww
      . have hk0 : vtreeNodeAtId v (vtreeLcaId v k1 k2) = none := by rw [h00.1]; rfl
        have hk0' : vtreeNodeAtId v (vtreeLcaId v k1' k2') = none := by rw [h00.2]; rfl
        rw [hk0, hk0']
        exact And.intro rfl (Or.inl (And.intro rfl rfl))
      . cases hww with | intro w h1 => cases h1 with | intro w' hww' =>
        cases w with
        | leaf x =>
          cases w' with
          | node _ _ => simp [vtreeIsIso] at hww'
          | leaf x' =>
            rw [hww'.1, hww'.2.1]
            exact And.intro rfl (Or.inl (And.intro rfl rfl))
        | node l r =>
          cases w' with
          | leaf _ => simp [vtreeIsIso] at hww'
          | node l' r' =>
            have hisoLR : vtreeIsIso l l' = true /\ vtreeIsIso r r' = true := by
              have h := hww'.2.2; simp only [vtreeIsIso, Bool.and_eq_true] at h; exact h
            have hSub1 : (a1.isConst = true \/ (kw <= k1 /\ k1 < kw + vtreeNodeCount (.node l r))) /\
                (a2.isConst = true \/ (kw <= k2 /\ k2 < kw + vtreeNodeCount (.node l r))) := by
              rcases hg1 with h | h
              . have := hww'.1; rw [h.2.2] at this; simp [vtreeNodeAtId] at this
              . cases h with | intro w0 hw0 =>
                have hwEq : w0 = .node l r := Option.some.inj (hw0.1.symm.trans hww'.1)
                subst hwEq; exact hw0.2
            have hSub2 : (a1.isConst = true \/ (kw' <= k1' /\ k1' < kw' + vtreeNodeCount (.node l' r'))) /\
                (a2.isConst = true \/ (kw' <= k2' /\ k2' < kw' + vtreeNodeCount (.node l' r'))) := by
              rcases hg2 with h | h
              . have := hww'.2.1; rw [h.2.2] at this; simp [vtreeNodeAtId] at this
              . cases h with | intro w0 hw0 =>
                have hwEq : w0 = .node l' r' := Option.some.inj (hw0.1.symm.trans hww'.2.1)
                subst hwEq; exact hw0.2
            have hex1 := trimmedExpand_iso_rel hww'.1 hww'.2.1 hisoLR.1 hisoLR.2
              hr1 hr1' hSub1.1 hSub2.1 hI
            have hex2 := trimmedExpand_iso_rel hww'.1 hww'.2.1 hisoLR.1 hisoLR.2
              hr2 hr2' hSub1.2 hSub2.2 hII
            dsimp only at hex1 hex2
            rw [hww'.1, hww'.2.1]
            dsimp only
            refine And.intro ?_ (Or.inr (And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _) (by omega))))
            congr 1
            apply list_flatMap_filterMap_eq _ _ _ _ _ _ hex1.1 hex2.1
            intro i hi1 hi1' j hj2 hj2'
            have hx1 := hex1.2 i hi1 hi1'
            have hx2 := hex2.2 j hj2 hj2'
            have hPairStep : forall (ca1 ca2 : ApplyAtom) (cf1 cf2 : Bool)
                (ck1 ck2 ck1' ck2' : Nat) (cisOp : Bool),
                ApplyAtomRespects v G1.nodes ca1 cf1 ck1 ->
                ApplyAtomRespects v G2.nodes ca2 cf2 ck2 ->
                ApplyAtomRespects v G1.nodes ca1 cf1 ck1' ->
                ApplyAtomRespects v G2.nodes ca2 cf2 ck2' ->
                ((ck1 = 0 /\ ck1' = 0) \/
                  (kw <= ck1 /\ ck1 < kw + vtreeNodeCount (.node l r) /\
                   kw' <= ck1' /\ ck1' < kw' + vtreeNodeCount (.node l' r') /\
                   ck1 - kw = ck1' - kw')) ->
                ((ck2 = 0 /\ ck2' = 0) \/
                  (kw <= ck2 /\ ck2 < kw + vtreeNodeCount (.node l r) /\
                   kw' <= ck2' /\ ck2' < kw' + vtreeNodeCount (.node l' r') /\
                   ck2 - kw = ck2' - kw')) ->
                let c1 := applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1 ck2 cisOp
                let c2 := applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1' ck2' cisOp
                c1.1 = c2.1 /\
                (if c1.2 == 0 then 0 else c1.2 - kw) = (if c2.2 == 0 then 0 else c2.2 - kw') := by
              intro ca1 ca2 cf1 cf2 ck1 ck2 ck1' ck2' cisOp hcr1 hcr2 hcr1' hcr2' hcOff1 hcOff2
              have hLcaRel :
                  ((vtreeLcaId v ck1 ck2 = 0 /\ vtreeLcaId v ck1' ck2' = 0) \/
                    exists wc wc' : Vtree n,
                      vtreeNodeAtId v (vtreeLcaId v ck1 ck2) = some wc /\
                      vtreeNodeAtId v (vtreeLcaId v ck1' ck2') = some wc' /\
                      vtreeIsIso wc wc' = true /\
                      kw <= vtreeLcaId v ck1 ck2 /\ kw' <= vtreeLcaId v ck1' ck2' /\
                      vtreeLcaId v ck1 ck2 - kw = vtreeLcaId v ck1' ck2' - kw') /\
                  (ca1.isConst = true \/ ck1 - vtreeLcaId v ck1 ck2 = ck1' - vtreeLcaId v ck1' ck2') /\
                  (ca2.isConst = true \/ ck2 - vtreeLcaId v ck1 ck2 = ck2' - vtreeLcaId v ck1' ck2') := by
                rcases hcOff1 with h01 | hp1
                . rcases hcOff2 with h02 | hp2
                  . rw [h01.1, h01.2, h02.1, h02.2]
                    exact And.intro (Or.inl (And.intro rfl rfl))
                      (And.intro (Or.inr rfl) (Or.inr rfl))
                  . rw [h01.1, h01.2]
                    have hl1 : vtreeLcaId v 0 ck2 = ck2 := by simp [vtreeLcaId]
                    have hl2 : vtreeLcaId v 0 ck2' = ck2' := by simp [vtreeLcaId]
                    rw [hl1, hl2]
                    have hr2lt : ck2 - kw < vtreeNodeCount (.node l r) := by omega
                    have hps := preorder_shift_invariance hww'.1 hww'.2.1 hww'.2.2 hr2lt
                    have hsum1 : kw + (ck2 - kw) = ck2 := by omega
                    have hsum2 : kw' + (ck2 - kw) = ck2' := by omega
                    rw [hsum1, hsum2] at hps
                    cases hps.1 with | intro wc h1 => cases h1 with | intro wc' h2 =>
                    exact And.intro (Or.inr (Exists.intro wc (Exists.intro wc'
                      (And.intro h2.1 (And.intro h2.2.1 (And.intro h2.2.2
                        (And.intro hp2.1 (And.intro hp2.2.2.1 hp2.2.2.2.2))))))))
                      (And.intro (Or.inr (by omega)) (Or.inr (by omega)))
                . rcases hcOff2 with h02 | hp2
                  . rw [h02.1, h02.2]
                    have hk1Pos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hww'.1)).1
                    have hk1'Pos : 1 <= kw' := ((vtreeNodeAtId_isSome_iff v kw').1 (Exists.intro _ hww'.2.1)).1
                    have hne1 : (ck1 == 0) = false := by simp; omega
                    have hne2 : (ck1' == 0) = false := by simp; omega
                    have hl1 : vtreeLcaId v ck1 0 = ck1 := by simp [vtreeLcaId, hne1]
                    have hl2 : vtreeLcaId v ck1' 0 = ck1' := by simp [vtreeLcaId, hne2]
                    rw [hl1, hl2]
                    have hr1lt : ck1 - kw < vtreeNodeCount (.node l r) := by omega
                    have hps := preorder_shift_invariance hww'.1 hww'.2.1 hww'.2.2 hr1lt
                    have hsum1 : kw + (ck1 - kw) = ck1 := by omega
                    have hsum2 : kw' + (ck1 - kw) = ck1' := by omega
                    rw [hsum1, hsum2] at hps
                    cases hps.1 with | intro wc h1 => cases h1 with | intro wc' h2 =>
                    exact And.intro (Or.inr (Exists.intro wc (Exists.intro wc'
                      (And.intro h2.1 (And.intro h2.2.1 (And.intro h2.2.2
                        (And.intro hp1.1 (And.intro hp1.2.2.1 hp1.2.2.2.2))))))))
                      (And.intro (Or.inr (by omega)) (Or.inr (by omega)))
                  . have heqiv := vtreeLcaId_iso_equivariance hv hww'.1 hww'.2.1 hww'.2.2
                      (r1 := ck1 - kw) (r2 := ck2 - kw) (by omega) (by omega)
                    dsimp only at heqiv
                    have hs1 : kw + (ck1 - kw) = ck1 := by omega
                    have hs2 : kw + (ck2 - kw) = ck2 := by omega
                    have hs1' : kw' + (ck1 - kw) = ck1' := by omega
                    have hs2' : kw' + (ck2 - kw) = ck2' := by omega
                    rw [hs1, hs2, hs1', hs2'] at heqiv
                    cases heqiv with | intro wc h1 => cases h1 with | intro wc' h2 =>
                    exact And.intro (Or.inr (Exists.intro wc (Exists.intro wc'
                      (And.intro h2.1 (And.intro h2.2.1 (And.intro h2.2.2.1
                        (And.intro h2.2.2.2.1 (And.intro h2.2.2.2.2.1 h2.2.2.2.2.2.1))))))))
                      (And.intro (Or.inr (by omega)) (Or.inr (by omega)))
              have hIIIc : (vtreeLcaId v ck1 ck2 = 0 /\ vtreeLcaId v ck1' ck2' = 0) \/
                  exists wc wc' : Vtree n,
                    vtreeNodeAtId v (vtreeLcaId v ck1 ck2) = some wc /\
                    vtreeNodeAtId v (vtreeLcaId v ck1' ck2') = some wc' /\
                    vtreeIsIso wc wc' = true := by
                rcases hLcaRel.1 with h | h
                . exact Or.inl h
                . cases h with | intro wc h1 => cases h1 with | intro wc' h2 =>
                  exact Or.inr (Exists.intro wc (Exists.intro wc'
                    (And.intro h2.1 (And.intro h2.2.1 h2.2.2.1))))
              have hres := ih ca1 ca2 cf1 cf2 ck1 ck2 ck1' ck2' cisOp hcr1 hcr2 hcr1' hcr2'
                hLcaRel.2.1 hLcaRel.2.2 hIIIc
              dsimp only at hres
              refine And.intro hres.1 ?_
              rcases hres.2 with h00 | hpos
              . rw [h00.1, h00.2]; rfl
              . rcases hLcaRel.1 with h0l | hwl
                . rw [h0l.1] at hpos
                  have hkwPos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hww'.1)).1
                  have hkw'Pos : 1 <= kw' := ((vtreeNodeAtId_isSome_iff v kw').1 (Exists.intro _ hww'.2.1)).1
                  rw [h0l.2] at hpos
                  have hsame : (applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1 ck2 cisOp).2 =
                      (applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1' ck2' cisOp).2 := by omega
                  by_cases hcz : (applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1 ck2 cisOp).2 = 0
                  . rw [hcz] at hsame; rw [hcz, <- hsame]; rfl
                  . -- In fact when kwc = 0, both atoms are const so base case returns 0; covered by hsame!
                    have hzero : (applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1 ck2 cisOp).2 = 0 := by
                      rcases hcOff1 with h10 | h1p
                      . rcases hcOff2 with h20 | h2p
                        . have ha1c : a1.isConst = false \/ a1.isConst = true := by cases a1.isConst <;> simp
                          cases ca1 with
                          | const b1 =>
                            cases ca2 with
                            | const b2 =>
                              cases h10.1; cases h20.1
                              cases fuel with
                              | zero => rfl
                              | succ f' => simp [applyTrimmedSpec, isTrimmedBase, evalTrimmedBaseOp]
                            | lit _ => cases hcr2.2 with | intro _ h => rw [h20.1] at h; simp [vtreeNodeAtId] at h
                            | decomp _ =>
                              cases hcr2.1 with | intro _ he =>
                              have hv2 := hcr2.2; rw [VSSDDRespectsAt, he] at hv2
                              cases hv2 with | intro _ h => cases h with | intro _ h =>
                              rw [h20.1] at h; simp [vtreeNodeAtId] at h
                          | lit _ => cases hcr1.2 with | intro _ h => rw [h10.1] at h; simp [vtreeNodeAtId] at h
                          | decomp _ =>
                            cases hcr1.1 with | intro _ he =>
                            have hv1 := hcr1.2; rw [VSSDDRespectsAt, he] at hv1
                            cases hv1 with | intro _ h => cases h with | intro _ h =>
                            rw [h10.1] at h; simp [vtreeNodeAtId] at h
                        . have hkwPos2 : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hww'.1)).1
                          have hlc2 : vtreeLcaId v ck1 ck2 = ck2 := by rw [h10.1]; simp [vtreeLcaId]
                          omega
                      . have hkwPos2 : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hww'.1)).1
                        rcases hcOff2 with h20 | h2p
                        . have hne : (ck1 == 0) = false := by simp; omega
                          have hlc1 : vtreeLcaId v ck1 ck2 = ck1 := by rw [h20.1]; simp [vtreeLcaId, hne]
                          omega
                        . have hlt1 : ck1 - kw < vtreeNodeCount (.node l r) := by omega
                          have hlt2 : ck2 - kw < vtreeNodeCount (.node l r) := by omega
                          cases (vtreeSubtreeAtOffset_isSome_iff (.node l r) (ck1 - kw)).2 hlt1 with | intro u1 hu1 =>
                          cases (vtreeSubtreeAtOffset_isSome_iff (.node l r) (ck2 - kw)).2 hlt2 with | intro u2 hu2 =>
                          have h1n : vtreeNodeAtId v ck1 = some u1 := by
                            have := vtreeNodeAtId_add hww'.1 hlt1
                            have hs : kw + (ck1 - kw) = ck1 := by omega
                            rw [hs] at this; rw [this]; exact hu1
                          have h2n : vtreeNodeAtId v ck2 = some u2 := by
                            have := vtreeNodeAtId_add hww'.1 hlt2
                            have hs : kw + (ck2 - kw) = ck2 := by omega
                            rw [hs] at this; rw [this]; exact hu2
                          have hsp := vtreeLcaId_spec hv h1n h2n
                          dsimp only at hsp; rw [h0l.1] at hsp; simp [vtreeNodeAtId] at hsp
                    exact absurd hzero hcz
                . cases hwl with | intro wc h1 => cases h1 with | intro wc' h2 =>
                  have hwcPos : 1 <= vtreeLcaId v ck1 ck2 :=
                    ((vtreeNodeAtId_isSome_iff v _).1 (Exists.intro _ h2.1)).1
                  have hwc'Pos : 1 <= vtreeLcaId v ck1' ck2' :=
                    ((vtreeNodeAtId_isSome_iff v _).1 (Exists.intro _ h2.2.1)).1
                  have hne1 : ((applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1 ck2 cisOp).2 == 0) = false := by
                    simp; omega
                  have hne2 : ((applyTrimmedSpec v G1 G2 op fuel ca1 ca2 cf1 cf2 ck1' ck2' cisOp).2 == 0) = false := by
                    simp; omega
                  simp only [hne1, hne2, Bool.false_eq_true, ite_false]
                  omega
            have hpOff1 : ((trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].kp = 0 /\
                (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].kp = 0) \/
                (kw <= (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].kp /\
                 (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].kp < kw + vtreeNodeCount (.node l r) /\
                 kw' <= (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].kp /\
                 (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].kp <
                   kw' + vtreeNodeCount (.node l' r') /\
                 (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].kp - kw =
                   (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].kp - kw') := by
              dsimp only [kw, kw']
              rcases hx1.2.2.2.2.2.2.2.2.1 with h | h
              . exact Or.inl h
              . exact Or.inr (And.intro (by omega) (And.intro (by simp [vtreeNodeCount]; omega)
                  (And.intro (by omega) (And.intro (by simp [vtreeNodeCount]; omega) h.2.2.2.2))))
            have hpOff2 : ((trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].kp = 0 /\
                (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].kp = 0) \/
                (kw <= (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].kp /\
                 (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].kp < kw + vtreeNodeCount (.node l r) /\
                 kw' <= (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].kp /\
                 (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].kp <
                   kw' + vtreeNodeCount (.node l' r') /\
                 (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].kp - kw =
                   (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].kp - kw') := by
              dsimp only [kw, kw']
              rcases hx2.2.2.2.2.2.2.2.2.1 with h | h
              . exact Or.inl h
              . exact Or.inr (And.intro (by omega) (And.intro (by simp [vtreeNodeCount]; omega)
                  (And.intro (by omega) (And.intro (by simp [vtreeNodeCount]; omega) h.2.2.2.2))))
            have hsOff1 : ((trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].ks = 0 /\
                (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].ks = 0) \/
                (kw <= (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].ks /\
                 (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].ks < kw + vtreeNodeCount (.node l r) /\
                 kw' <= (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].ks /\
                 (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].ks <
                   kw' + vtreeNodeCount (.node l' r') /\
                 (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].ks - kw =
                   (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].ks - kw') := by
              dsimp only [kw, kw']
              rcases hx1.2.2.2.2.2.2.2.2.2 with h | h
              . exact Or.inl h
              . exact Or.inr (And.intro (by omega) (And.intro h.2.1
                  (And.intro (by omega) (And.intro h.2.2.2.1 h.2.2.2.2))))
            have hsOff2 : ((trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].ks = 0 /\
                (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].ks = 0) \/
                (kw <= (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].ks /\
                 (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].ks < kw + vtreeNodeCount (.node l r) /\
                 kw' <= (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].ks /\
                 (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].ks <
                   kw' + vtreeNodeCount (.node l' r') /\
                 (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].ks - kw =
                   (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].ks - kw') := by
              dsimp only [kw, kw']
              rcases hx2.2.2.2.2.2.2.2.2.2 with h | h
              . exact Or.inl h
              . exact Or.inr (And.intro (by omega) (And.intro h.2.1
                  (And.intro (by omega) (And.intro h.2.2.2.1 h.2.2.2.2))))
            have hP := hPairStep _ _ _ _
              (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].kp
              (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].kp
              (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].kp
              (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].kp false
              hx1.2.2.2.2.1 hx2.2.2.2.2.1
              (by rw [hx1.1, hx1.2.1]; exact hx1.2.2.2.2.2.1)
              (by rw [hx2.1, hx2.2.1]; exact hx2.2.2.2.2.2.1) hpOff1 hpOff2
            have hS := hPairStep _ _ _ _
              (trimmedExpand G1.nodes a1 f1 k1 kw (vtreeNodeCount l))[i].ks
              (trimmedExpand G2.nodes a2 f2 k2 kw (vtreeNodeCount l))[j].ks
              (trimmedExpand G1.nodes a1 f1 k1' kw' (vtreeNodeCount l'))[i].ks
              (trimmedExpand G2.nodes a2 f2 k2' kw' (vtreeNodeCount l'))[j].ks isOp
              hx1.2.2.2.2.2.2.1 hx2.2.2.2.2.2.2.1
              (by rw [hx1.2.2.1, hx1.2.2.2.1]; exact hx1.2.2.2.2.2.2.2.1)
              (by rw [hx2.2.2.1, hx2.2.2.2.1]; exact hx2.2.2.2.2.2.2.2.1) hsOff1 hsOff2
            dsimp only [kw, kw'] at hP hS
            rw [<- hx1.1, <- hx1.2.1, <- hx1.2.2.1, <- hx1.2.2.2.1,
              <- hx2.1, <- hx2.2.1, <- hx2.2.2.1, <- hx2.2.2.2.1]
            rw [hP.1, hP.2, hS.1, hS.2]

/-- **Claim 18 (Ancestor-Offset Uniqueness, Appendix B):**
if `w1 <= w2 <= wp1` and `w1' <= w2' <= wp1'` in a valid vtree `v` with `wp1 ~ wp1'`, `w2 ~ w2'`,
and equal edge delta `k1 - kp1 = k1' - kp1'`, then `k2 - kp1 = k2' - kp1'` and
`k1 - k2 = k1' - k2'`. -/
theorem claim18_ancestor_offset_uniqueness {n : Nat} {v wp1 wp1' w2 w2' w1 w1' : Vtree n}
    {kp1 kp1' k2 k2' k1 k1' : Nat} (hv : v.IsValid)
    (hkp1 : vtreeNodeAtId v kp1 = some wp1) (hkp1' : vtreeNodeAtId v kp1' = some wp1')
    (hk2 : vtreeNodeAtId v k2 = some w2) (hk2' : vtreeNodeAtId v k2' = some w2')
    (hk1 : vtreeNodeAtId v k1 = some w1) (hk1' : vtreeNodeAtId v k1' = some w1')
    (h12 : w1.Subtree w2) (h2p : w2.Subtree wp1)
    (h12' : w1'.Subtree w2') (h2p' : w2'.Subtree wp1')
    (hisoP : vtreeIsIso wp1 wp1' = true) (hiso2 : vtreeIsIso w2 w2' = true)
    (hrel : k1 - kp1 = k1' - kp1') :
    kp1 <= k2 /\ k2 <= k1 /\ kp1' <= k2' /\ k2' <= k1' /\
    k2 - kp1 = k2' - kp1' /\ k1 - k2 = k1' - k2' := by
  have hSubOff : forall {a b : Vtree n} {ka kb : Nat},
      vtreeNodeAtId v ka = some a -> vtreeNodeAtId v kb = some b -> b.Subtree a ->
      ka <= kb /\ kb - ka < vtreeNodeCount a /\ vtreeSubtreeAtOffset a (kb - ka) = some b := by
    intro a b ka kb ha hb hba
    cases a with
    | leaf x =>
      simp only [Vtree.Subtree] at hba; subst hba
      have heq := vtreeNodeAtId_injective hv ha hb
      subst heq
      exact And.intro (Nat.le_refl _) (And.intro (by simp [vtreeNodeCount]) (by simp [vtreeSubtreeAtOffset]))
    | node l r =>
      have hsp := vtreeId_left_right_split hv ha hb hba
      exact And.intro hsp.2.2.2.1 (And.intro (by omega) hsp.2.2.2.2.2)
  have ho2p := hSubOff hkp1 hk2 h2p
  have ho12 := hSubOff hk2 hk1 h12
  have ho1p := hSubOff hkp1 hk1 (h12.trans h2p)
  have ho2p' := hSubOff hkp1' hk2' h2p'
  have ho12' := hSubOff hk2' hk1' h12'
  have ho1p' := hSubOff hkp1' hk1' (h12'.trans h2p')
  let r2 := k2 - kp1
  have hr2Lt : r2 < vtreeNodeCount wp1 := ho2p.2.1
  cases vtreeSubtreeAtOffset_iso hisoP ho2p.2.2 with | intro w2'' hw2'' =>
  have hcntEq : vtreeNodeCount w2'' = vtreeNodeCount w2' := by
    have h1 := vtreeIsIso_nodeCount hw2''.2
    have h2 := vtreeIsIso_nodeCount hiso2
    omega
  have hr2Lt' : r2 < vtreeNodeCount wp1' := by rw [<- vtreeIsIso_nodeCount hisoP]; exact hr2Lt
  have hk2'' : vtreeNodeAtId v (kp1' + r2) = some w2'' := by
    rw [vtreeNodeAtId_add hkp1' hr2Lt']; exact hw2''.1
  have hw2''SubV : w2''.Subtree v := vtreeNodeAtId_subtree hk2''
  have hw2'SubV : w2'.Subtree v := vtreeNodeAtId_subtree hk2'
  have h1in2'' : w1'.Subtree w2'' := by
    have hd12Lt : k1 - k2 < vtreeNodeCount w2'' := by
      have h1 := vtreeIsIso_nodeCount hw2''.2; have := ho12.2.1; omega
    have hadd := vtreeSubtreeAtOffset_add hw2''.1 hd12Lt
    have hsum : r2 + (k1 - k2) = k1' - kp1' := by omega
    rw [hsum, ho1p'.2.2] at hadd
    exact vtreeSubtreeAtOffset_subtree hadd.symm
  have hw2Eq : w2'' = w2' := by
    rcases valid_subtrees_eq_or_disjoint_of_nodeCount_eq hv hw2''SubV hw2'SubV hcntEq with heq | hdisj
    . exact heq
    . cases w1'.vars_nonempty with | intro x hx =>
      exact absurd (h12'.vars_subset hx) (Finset.disjoint_left.1 hdisj (h1in2''.vars_subset hx))
  subst hw2Eq
  have hk2'Eq : kp1' + r2 = k2' := vtreeNodeAtId_injective hv hk2'' hk2'
  exact And.intro ho2p.1 (And.intro ho12.1 (And.intro ho2p'.1 (And.intro ho12'.1
    (And.intro (by omega) (by omega)))))

/-- Root-case uniqueness: an ancestor `w2` of a fixed subtree `w1` with fixed `vtreeNodeCount`
is uniquely determined in a valid vtree `v`. -/
theorem ancestor_unique_of_nodeCount {n : Nat} {v w1 w2 w2' : Vtree n} {k2 k2' : Nat}
    (hv : v.IsValid)
    (hk2 : vtreeNodeAtId v k2 = some w2) (hk2' : vtreeNodeAtId v k2' = some w2')
    (h12 : w1.Subtree w2) (h12' : w1.Subtree w2')
    (hcnt : vtreeNodeCount w2 = vtreeNodeCount w2') :
    k2 = k2' /\ w2 = w2' := by
  have heq : w2 = w2' := by
    rcases valid_subtrees_eq_or_disjoint_of_nodeCount_eq hv
        (vtreeNodeAtId_subtree hk2) (vtreeNodeAtId_subtree hk2') hcnt with h | hdisj
    . exact h
    . cases w1.vars_nonempty with | intro x hx =>
      exact absurd (h12'.vars_subset hx) (Finset.disjoint_left.1 hdisj (h12.vars_subset hx))
  subst heq
  exact And.intro (vtreeNodeAtId_injective hv hk2 hk2') rfl


/-- Helper: `List.lookup` membership extraction. -/
theorem vssdd_mem_of_lookup_eq_some {alpha beta : Type} [BEq alpha] [LawfulBEq alpha]
    {l : List (Prod alpha beta)} {a : alpha} {b : beta} (h : l.lookup a = some b) :
    Membership.mem l (a, b) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    simp only [List.lookup] at h
    by_cases heq : (a == p.1) = true
    . simp only [heq, Option.some.injEq] at h
      have ha : a = p.1 := beq_iff_eq.1 heq
      cases p with | mk p1 p2 =>
      dsimp only at ha h; subst ha; subst h; exact List.mem_cons_self
    . simp only [Bool.eq_false_iff.2 heq] at h
      exact List.mem_cons_of_mem p (ih h)

/-- Helper: `List.lookup` returns `none` iff no pair with that key is in the list. -/
theorem vssdd_lookup_eq_none_iff {alpha beta : Type} [BEq alpha] [LawfulBEq alpha]
    {l : List (Prod alpha beta)} {a : alpha} :
    l.lookup a = none <-> Not (Membership.mem (l.map Prod.fst) a) := by
  induction l with
  | nil => simp [List.lookup]
  | cons p rest ih =>
    simp only [List.lookup, List.map_cons, List.mem_cons]
    by_cases heq : (a == p.1) = true
    . have ha : a = p.1 := beq_iff_eq.1 heq
      simp [ha]
    . have hne : Ne a p.1 := fun h => heq (beq_iff_eq.2 h)
      simp only [Bool.eq_false_iff.2 heq, hne, false_or]
      exact ih

/-- Helper: `List.any` congruence for `M2c`. -/
theorem q_any_congr {alpha : Type} {l : List alpha} {p q : alpha -> Bool}
    (h : forall a, Membership.mem l a -> p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]


/-- Expansion soundness for repaired Algorithm 5 (`trimmedExpand`) at internal node
`ID^{-1}(kw) = .node l r`. -/
theorem trimmedExpand_sound {n : Nat} {v l r : Vtree n} {nodes : List VSSDDNode}
    {a : ApplyAtom} {f : Bool} {k kw : Nat}
    (hkw : vtreeNodeAtId v kw = some (.node l r))
    (hr : ApplyAtomRespects v nodes a f k)
    (hsub : a.isConst = true \/ (kw <= k /\ k < kw + vtreeNodeCount (.node l r))) :
    let ex := trimmedExpand nodes a f k kw (vtreeNodeCount l)
    (forall e, Membership.mem ex e ->
      ApplyAtomRespects v nodes e.pAtom e.pf e.kp /\
      ApplyAtomRespects v nodes e.sAtom e.sf e.ks /\
      (e.kp = 0 \/ (kw < e.kp /\ e.kp < kw + 1 + vtreeNodeCount l)) /\
      (e.ks = 0 \/ (kw + 1 + vtreeNodeCount l <= e.ks /\ e.ks < kw + vtreeNodeCount (.node l r)))) /\
    (forall x : Fin n -> Bool, exists e, Membership.mem ex e /\
      evalApplyAtom v nodes x e.pAtom e.pf e.kp = true) /\
    (forall (i j : Fin ex.length), i.val < j.val -> forall x : Fin n -> Bool,
      Not (evalApplyAtom v nodes x ex[i].pAtom ex[i].pf ex[i].kp = true /\
           evalApplyAtom v nodes x ex[j].pAtom ex[j].pf ex[j].kp = true)) /\
    (forall x : Fin n -> Bool,
      ex.any (fun e => evalApplyAtom v nodes x e.pAtom e.pf e.kp &&
                       evalApplyAtom v nodes x e.sAtom e.sf e.ks) =
        evalApplyAtom v nodes x a f k) := by
  dsimp only
  suffices hmain : forall (ex : List ExpandedElem),
      trimmedExpand nodes a f k kw (vtreeNodeCount l) = ex ->
      (forall e, Membership.mem ex e ->
        ApplyAtomRespects v nodes e.pAtom e.pf e.kp /\
        ApplyAtomRespects v nodes e.sAtom e.sf e.ks /\
        (e.kp = 0 \/ (kw < e.kp /\ e.kp < kw + 1 + vtreeNodeCount l)) /\
        (e.ks = 0 \/ (kw + 1 + vtreeNodeCount l <= e.ks /\ e.ks < kw + vtreeNodeCount (.node l r)))) /\
      (forall x : Fin n -> Bool, exists e, Membership.mem ex e /\
        evalApplyAtom v nodes x e.pAtom e.pf e.kp = true) /\
      (forall (i j : Fin ex.length), i.val < j.val -> forall x : Fin n -> Bool,
        Not (evalApplyAtom v nodes x ex[i].pAtom ex[i].pf ex[i].kp = true /\
             evalApplyAtom v nodes x ex[j].pAtom ex[j].pf ex[j].kp = true)) /\
      (forall x : Fin n -> Bool,
        ex.any (fun e => evalApplyAtom v nodes x e.pAtom e.pf e.kp &&
                         evalApplyAtom v nodes x e.sAtom e.sf e.ks) =
          evalApplyAtom v nodes x a f k) from hmain _ rfl
  intro ex hexDef
  have hkwPos : 1 <= kw := ((vtreeNodeAtId_isSome_iff v kw).1 (Exists.intro _ hkw)).1
  have hcntLR : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
  cases a with
  | const b =>
    have hk0 : k = 0 := hr.2; subst hk0
    have hne : (0 == kw) = false := by simp; omega
    have h0lt : (decide (0 < 0) && decide (0 < kw + 1 + vtreeNodeCount l)) = false := rfl
    have hexEq : ex = [ExpandedElem.mk (.const true) false 0 (.const b) f 0] := by
      rw [<- hexDef]; simp only [trimmedExpand, hne, h0lt, Bool.false_eq_true, ite_false]
    subst hexEq
    refine And.intro (fun e he => ?_) (And.intro ?_ (And.intro ?_ ?_))
    . simp only [List.mem_singleton] at he; subst he
      exact And.intro (And.intro rfl rfl) (And.intro hr
        (And.intro (Or.inl rfl) (Or.inl rfl)))
    . intro x; exact Exists.intro _ (And.intro List.mem_cons_self rfl)
    . intro i j hij
      have hi := i.isLt; have hj := j.isLt
      simp only [List.length_cons, List.length_nil] at hi hj; omega
    . intro x; simp [evalApplyAtom]
  | lit pos =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) := by
      rcases hsub with h | h
      . cases h
      . exact h
    cases hr.2 with | intro var hvar =>
    have hne : Not (k = kw) := fun heq => by subst heq; rw [hkw] at hvar; cases hvar
    have hkwk : kw < k := by omega
    have hbeq : (k == kw) = false := by simp [hne]
    by_cases hLeft : k < kw + 1 + vtreeNodeCount l
    . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
      have hexEq : ex =
          [ExpandedElem.mk (.lit pos) f k (.const true) false 0,
           ExpandedElem.mk (negApplyAtom (.lit pos) f).1 (negApplyAtom (.lit pos) f).2 k
             (.const false) false 0] := by
        rw [<- hexDef]; simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false, ite_true]
      subst hexEq
      have hneg := negApplyAtom_spec hr
      refine And.intro (fun e he => ?_) (And.intro ?_ (And.intro ?_ ?_))
      . simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact And.intro hr (And.intro (And.intro rfl rfl)
            (And.intro (Or.inr (And.intro hkwk hLeft)) (Or.inl rfl)))
        . exact And.intro hneg.1 (And.intro (And.intro rfl rfl)
            (And.intro (Or.inr (And.intro hkwk hLeft)) (Or.inl rfl)))
      . intro x
        cases hvx : evalApplyAtom v nodes x (.lit pos) f k
        . exact Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
            (by rw [hneg.2 x, hvx]; rfl))
        . exact Exists.intro _ (And.intro List.mem_cons_self hvx)
      . intro i j hij x hboth
        have hi := i.isLt; have hj := j.isLt
        simp only [List.length_cons, List.length_nil] at hi hj
        have hi0 : i.val = 0 := by omega
        have hj1 : j.val = 1 := by omega
        have h1 : evalApplyAtom v nodes x (.lit pos) f k = true := by
          have := hboth.1; simp [hi0] at this; exact this
        have h2 : evalApplyAtom v nodes x (negApplyAtom (.lit pos) f).1 (negApplyAtom (.lit pos) f).2 k = true := by
          have := hboth.2; simp [hj1] at this; exact this
        rw [hneg.2 x, h1] at h2; cases h2
      . intro x; simp [evalApplyAtom]
    . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by simp [hLeft]
      have hgeR : kw + 1 + vtreeNodeCount l <= k := by omega
      have hexEq : ex = [ExpandedElem.mk (.const true) false 0 (.lit pos) f k] := by
        rw [<- hexDef]; simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false]
      subst hexEq
      refine And.intro (fun e he => ?_) (And.intro ?_ (And.intro ?_ ?_))
      . simp only [List.mem_singleton] at he; subst he
        exact And.intro (And.intro rfl rfl) (And.intro hr
          (And.intro (Or.inl rfl) (Or.inr (And.intro hgeR hSub1.2))))
      . intro x; exact Exists.intro _ (And.intro List.mem_cons_self rfl)
      . intro i j hij
        have hi := i.isLt; have hj := j.isLt
        simp only [List.length_cons, List.length_nil] at hi hj; omega
      . intro x; simp [evalApplyAtom]
  | decomp idx =>
    have hSub1 : kw <= k /\ k < kw + vtreeNodeCount (.node l r) := by
      rcases hsub with h | h
      . cases h
      . exact h
    by_cases hEq : k = kw
    . subst hEq
      cases hr.1 with | intro elems helems =>
      have hrv := hr.2; rw [VSSDDRespectsAt, helems] at hrv
      cases hrv with | intro l1 hl1 => cases hl1 with | intro r1 hr1 =>
      have hlrEq : Vtree.node l1 r1 = .node l r := Option.some.inj (hr1.1.symm.trans hkw)
      cases hlrEq
      have hexEq : ex = elems.map (fun e =>
          let p := normApplyAtom nodes e.prime false (k + e.primeDelta)
          let s := normApplyAtom nodes e.sub f (k + e.subDelta)
          ExpandedElem.mk p.1 p.2.1 p.2.2 s.1 s.2.1 s.2.2) := by
        rw [<- hexDef]; simp only [trimmedExpand, beq_self_eq_true, ite_true, helems]
      subst hexEq
      have hElNorm : forall e, Membership.mem elems e ->
          let p := normApplyAtom nodes e.prime false (k + e.primeDelta)
          let s := normApplyAtom nodes e.sub f (k + e.subDelta)
          ApplyAtomRespects v nodes p.1 p.2.1 p.2.2 /\
          ApplyAtomRespects v nodes s.1 s.2.1 s.2.2 /\
          (p.2.2 = 0 \/ (k < p.2.2 /\ p.2.2 < k + 1 + vtreeNodeCount l)) /\
          (s.2.2 = 0 \/ (k + 1 + vtreeNodeCount l <= s.2.2 /\ s.2.2 < k + vtreeNodeCount (.node l r))) /\
          (forall x, evalApplyAtom v nodes x p.1 p.2.1 p.2.2 =
            evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) /\
          (forall x, evalApplyAtom v nodes x s.1 s.2.1 s.2.2 =
            if f then !(evalVSSDDAt v nodes x e.sub (k + e.subDelta))
            else evalVSSDDAt v nodes x e.sub (k + e.subDelta)) := by
        intro e he
        cases hr1.2.1 e he with | intro _ h1 => cases h1 with | intro _ hps =>
        have hpR : VSSDDRespectsAt v nodes e.prime (k + e.primeDelta) := by
          rcases hps.1 with hbc | hnc
          . cases hbc with | intro b hb => rw [VSSDDRespectsAt, hb]; trivial
          . exact hnc.2.2
        have hsR : VSSDDRespectsAt v nodes e.sub (k + e.subDelta) := by
          rcases hps.2 with hbc | hnc
          . cases hbc with | intro b hb => rw [VSSDDRespectsAt, hb]; trivial
          . exact hnc.2.2
        have hpS := normApplyAtom_spec false hpR
        have hsS := normApplyAtom_spec f hsR
        have hpO : (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 = 0 \/
            (k < (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 /\
             (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2 < k + 1 + vtreeNodeCount l) := by
          rcases hps.1 with hbc | hnc
          . cases hbc with | intro b hb => exact Or.inl (by simp [normApplyAtom, hb])
          . cases hnd : nodes[e.prime]? with
            | none => rw [VSSDDRespectsAt, hnd] at hpR; exact False.elim hpR
            | some nd =>
              cases nd with
              | const _ => exact Or.inl (by simp [normApplyAtom, hnd])
              | lit _ | decomp _ => simp only [normApplyAtom, hnd]; exact Or.inr (And.intro (by omega) (by omega))
        have hsO : (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 = 0 \/
            (k + 1 + vtreeNodeCount l <= (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 /\
             (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2 < k + vtreeNodeCount (.node l r)) := by
          rcases hps.2 with hbc | hnc
          . cases hbc with | intro b hb => exact Or.inl (by simp [normApplyAtom, hb])
          . cases hnd : nodes[e.sub]? with
            | none => rw [VSSDDRespectsAt, hnd] at hsR; exact False.elim hsR
            | some nd =>
              cases nd with
              | const _ => exact Or.inl (by simp [normApplyAtom, hnd])
              | lit _ | decomp _ => simp only [normApplyAtom, hnd]; exact Or.inr (And.intro (by omega) (by omega))
        exact And.intro hpS.1 (And.intro hsS.1 (And.intro hpO (And.intro hsO
          (And.intro (fun x => by simpa using hpS.2 x) hsS.2))))
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
      . intro ex hex
        cases List.mem_map.1 hex with | intro e he =>
        rw [<- he.2]
        have h := hElNorm e he.1; dsimp only at h
        exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
      . intro x
        cases hr1.2.2.2.2 x with | intro e he =>
        have h := hElNorm e he.1; dsimp only at h
        exact Exists.intro _ (And.intro (List.mem_map_of_mem he.1) (by rw [h.2.2.2.2.1 x]; exact he.2))
      . intro i j hij x hboth
        have hi : i.val < elems.length := by have := i.isLt; simp only [List.length_map] at this; exact this
        have hj : j.val < elems.length := by have := j.isLt; simp only [List.length_map] at this; exact this
        have h1 := hElNorm elems[i.val] (List.getElem_mem hi); dsimp only at h1
        have h2 := hElNorm elems[j.val] (List.getElem_mem hj); dsimp only at h2
        have hp1 := hboth.1; have hp2 := hboth.2
        simp only [Fin.getElem_fin, List.getElem_map] at hp1 hp2
        rw [h1.2.2.2.2.1 x] at hp1; rw [h2.2.2.2.2.1 x] at hp2
        exact hr1.2.2.2.1 (Fin.mk i.val hi) (Fin.mk j.val hj) hij x (And.intro hp1 hp2)
      . intro x
        rw [List.any_map]
        have hcong : elems.any (Function.comp (fun e =>
            evalApplyAtom v nodes x e.pAtom e.pf e.kp && evalApplyAtom v nodes x e.sAtom e.sf e.ks)
            (fun e => ExpandedElem.mk (normApplyAtom nodes e.prime false (k + e.primeDelta)).1
              (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.1
              (normApplyAtom nodes e.prime false (k + e.primeDelta)).2.2
              (normApplyAtom nodes e.sub f (k + e.subDelta)).1
              (normApplyAtom nodes e.sub f (k + e.subDelta)).2.1
              (normApplyAtom nodes e.sub f (k + e.subDelta)).2.2)) =
            elems.any (fun e =>
              evalVSSDDAt v nodes x e.prime (k + e.primeDelta) &&
              (if f then !(evalVSSDDAt v nodes x e.sub (k + e.subDelta))
               else evalVSSDDAt v nodes x e.sub (k + e.subDelta))) := by
          apply q_any_congr
          intro e he
          have h := hElNorm e he; dsimp only at h
          simp only [Function.comp_apply, h.2.2.2.2.1 x, h.2.2.2.2.2 x]
        rw [hcong]
        simp only [evalApplyAtom]
        rw [evalVSSDDAt_decomp helems (fun e he => by
          cases hr1.2.1 e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs)]
        cases f
        . simp only [Bool.false_eq_true, ite_false]
        . simp only [ite_true]
          exact vssdd_partition_any_neg hr1.2.2 x
    . have hkwk : kw < k := by omega
      have hbeq : (k == kw) = false := by simp [hEq]
      by_cases hLeft : k < kw + 1 + vtreeNodeCount l
      . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact And.intro (by omega) hLeft
        have hexEq : ex =
            [ExpandedElem.mk (.decomp idx) f k (.const true) false 0,
             ExpandedElem.mk (negApplyAtom (.decomp idx) f).1 (negApplyAtom (.decomp idx) f).2 k
               (.const false) false 0] := by
          rw [<- hexDef]; simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false, ite_true]
        subst hexEq
        have hneg := negApplyAtom_spec hr
        refine And.intro (fun e he => ?_) (And.intro ?_ (And.intro ?_ ?_))
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          . exact And.intro hr (And.intro (And.intro rfl rfl)
              (And.intro (Or.inr (And.intro hkwk hLeft)) (Or.inl rfl)))
          . exact And.intro hneg.1 (And.intro (And.intro rfl rfl)
              (And.intro (Or.inr (And.intro hkwk hLeft)) (Or.inl rfl)))
        . intro x
          cases hvx : evalApplyAtom v nodes x (.decomp idx) f k
          . exact Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self)
              (by rw [hneg.2 x, hvx]; rfl))
          . exact Exists.intro _ (And.intro List.mem_cons_self hvx)
        . intro i j hij x hboth
          have hi := i.isLt; have hj := j.isLt
          simp only [List.length_cons, List.length_nil] at hi hj
          have hi0 : i.val = 0 := by omega
          have hj1 : j.val = 1 := by omega
          have h1 : evalApplyAtom v nodes x (.decomp idx) f k = true := by
            have := hboth.1; simp [hi0] at this; exact this
          have h2 : evalApplyAtom v nodes x (negApplyAtom (.decomp idx) f).1
              (negApplyAtom (.decomp idx) f).2 k = true := by
            have := hboth.2; simp [hj1] at this; exact this
          rw [hneg.2 x, h1] at h2; cases h2
        . intro x; simp [evalApplyAtom]
      . have hc : (decide (0 < k) && decide (k < kw + 1 + vtreeNodeCount l)) = false := by simp [hLeft]
        have hgeR : kw + 1 + vtreeNodeCount l <= k := by omega
        have hexEq : ex = [ExpandedElem.mk (.const true) false 0 (.decomp idx) f k] := by
          rw [<- hexDef]; simp only [trimmedExpand, hbeq, hc, Bool.false_eq_true, ite_false]
        subst hexEq
        refine And.intro (fun e he => ?_) (And.intro ?_ (And.intro ?_ ?_))
        . simp only [List.mem_singleton] at he; subst he
          exact And.intro (And.intro rfl rfl) (And.intro hr
            (And.intro (Or.inl rfl) (Or.inr (And.intro hgeR hSub1.2))))
        . intro x; exact Exists.intro _ (And.intro List.mem_cons_self rfl)
        . intro i j hij
          have hi := i.isLt; have hj := j.isLt
          simp only [List.length_cons, List.length_nil] at hi hj; omega
        . intro x; simp [evalApplyAtom]

/-- Helper: `lcaSize` strictly decreases on every prime or sub pair emitted by `trimmedExpand`. -/
theorem lcaSize_lt_of_in_child {n : Nat} {v l r : Vtree n} {kw c1 c2 : Nat}
    (hv : v.IsValid) (hkw : vtreeNodeAtId v kw = some (.node l r))
    (hLR : ((c1 = 0 \/ (kw < c1 /\ c1 < kw + 1 + vtreeNodeCount l)) /\
            (c2 = 0 \/ (kw < c2 /\ c2 < kw + 1 + vtreeNodeCount l))) \/
           ((c1 = 0 \/ (kw + 1 + vtreeNodeCount l <= c1 /\ c1 < kw + vtreeNodeCount (.node l r))) /\
            (c2 = 0 \/ (kw + 1 + vtreeNodeCount l <= c2 /\ c2 < kw + vtreeNodeCount (.node l r))))) :
    vtreeLcaSize v c1 c2 < vtreeNodeCount (.node l r) /\
    ((vtreeLcaId v c1 c2 = 0) \/
     (exists wc : Vtree n,
       vtreeNodeAtId v (vtreeLcaId v c1 c2) = some wc /\
       kw < vtreeLcaId v c1 c2 /\
       vtreeLcaId v c1 c2 < kw + vtreeNodeCount (.node l r) /\
       ((kw < vtreeLcaId v c1 c2 /\ vtreeLcaId v c1 c2 < kw + 1 + vtreeNodeCount l) \/
        (kw + 1 + vtreeNodeCount l <= vtreeLcaId v c1 c2 /\
         vtreeLcaId v c1 c2 < kw + vtreeNodeCount (.node l r))))) := by
  have hcnt : vtreeNodeCount (.node l r) = 1 + vtreeNodeCount l + vtreeNodeCount r := rfl
  have hChildSub : forall (c : Nat) (sub : Vtree n) (lo hi : Nat),
      ((lo = kw + 1 /\ hi = kw + 1 + vtreeNodeCount l /\ sub = l) \/
       (lo = kw + 1 + vtreeNodeCount l /\ hi = kw + vtreeNodeCount (.node l r) /\ sub = r)) ->
      lo <= c -> c < hi ->
      exists u : Vtree n, vtreeNodeAtId v c = some u /\ u.Subtree sub := by
    intro c sub lo hi hcase hlo hhi
    rcases hcase with hcaseL | hcaseR
    . cases hcaseL with | intro hloEq hrest => cases hrest with | intro hhiEq hsubEq =>
      rw [hloEq] at hlo; rw [hhiEq] at hhi; rw [hsubEq]
      have hd1 : 1 <= c - kw := by omega
      have hd2 : c - kw <= vtreeNodeCount l := by omega
      have hld := vtreeNodeAtId_left_desc hkw hd1 hd2
      have hsum : kw + (c - kw) = c := by omega
      rw [hsum] at hld
      cases (vtreeNodeAtId_isSome_iff l (c - kw)).2 (And.intro hd1 hd2) with | intro u hu =>
      rw [hu] at hld
      exact Exists.intro u (And.intro hld (vtreeNodeAtId_subtree hu))
    . cases hcaseR with | intro hloEq hrest => cases hrest with | intro hhiEq hsubEq =>
      rw [hloEq] at hlo; rw [hhiEq] at hhi; rw [hsubEq]
      have he1 : vtreeNodeCount l < c - kw := by omega
      have he2 : c - kw <= vtreeNodeCount l + vtreeNodeCount r := by omega
      have hrd := vtreeNodeAtId_right_desc hkw he1 he2
      have hsum : kw + (c - kw) = c := by omega
      rw [hsum] at hrd
      cases (vtreeNodeAtId_isSome_iff r (c - kw - vtreeNodeCount l)).2 (And.intro (by omega) (by omega)) with
      | intro u hu =>
        rw [hu] at hrd
        exact Exists.intro u (And.intro hrd (vtreeNodeAtId_subtree hu))
  have hSolve : forall (sub : Vtree n) (lo hi : Nat),
      ((lo = kw + 1 /\ hi = kw + 1 + vtreeNodeCount l /\ sub = l) \/
       (lo = kw + 1 + vtreeNodeCount l /\ hi = kw + vtreeNodeCount (.node l r) /\ sub = r)) ->
      (c1 = 0 \/ (lo <= c1 /\ c1 < hi)) -> (c2 = 0 \/ (lo <= c2 /\ c2 < hi)) ->
      vtreeLcaSize v c1 c2 < vtreeNodeCount (.node l r) /\
      (vtreeLcaId v c1 c2 = 0 \/
        exists wc : Vtree n,
          vtreeNodeAtId v (vtreeLcaId v c1 c2) = some wc /\
          kw < vtreeLcaId v c1 c2 /\
          vtreeLcaId v c1 c2 < kw + vtreeNodeCount (.node l r) /\
          (lo <= vtreeLcaId v c1 c2 /\ vtreeLcaId v c1 c2 < hi)) := by
    intro sub lo hi hcase hc1 hc2
    have hsubCnt : vtreeNodeCount sub < vtreeNodeCount (.node l r) := by
      rcases hcase with hL | hR
      . rw [hL.2.2]; omega
      . rw [hR.2.2]; omega
    have hloGt : kw < lo := by
      rcases hcase with hL | hR
      . rw [hL.1]; omega
      . rw [hR.1]; omega
    have hhiLe : hi <= kw + vtreeNodeCount (.node l r) := by
      rcases hcase with hL | hR
      . rw [hL.2.1]; omega
      . rw [hR.2.1]
    rcases hc1 with h10 | h1b
    . rcases hc2 with h20 | h2b
      . rw [h10, h20]
        have hl0 : vtreeLcaId v 0 0 = 0 := rfl
        have hs0 : vtreeLcaSize v 0 0 = 0 := by simp [vtreeLcaSize, hl0, vtreeNodeAtId]
        exact And.intro (by omega) (Or.inl hl0)
      . rw [h10]
        have hl : vtreeLcaId v 0 c2 = c2 := by simp [vtreeLcaId]
        cases hChildSub c2 sub lo hi hcase h2b.1 h2b.2 with | intro u2 hu2 =>
        have hsz : vtreeLcaSize v 0 c2 = vtreeNodeCount u2 := by simp [vtreeLcaSize, hl, hu2.1]
        have hle := subtree_nodeCount_le hu2.2
        exact And.intro (by omega) (Or.inr (Exists.intro u2
          (And.intro (by rw [hl]; exact hu2.1) (And.intro (by omega) (And.intro (by omega)
            (And.intro (by omega) (by omega)))))))
    . rcases hc2 with h20 | h2b
      . rw [h20]
        have hne : (c1 == 0) = false := by simp; omega
        have hl : vtreeLcaId v c1 0 = c1 := by simp [vtreeLcaId, hne]
        cases hChildSub c1 sub lo hi hcase h1b.1 h1b.2 with | intro u1 hu1 =>
        have hsz : vtreeLcaSize v c1 0 = vtreeNodeCount u1 := by simp [vtreeLcaSize, hl, hu1.1]
        have hle := subtree_nodeCount_le hu1.2
        exact And.intro (by omega) (Or.inr (Exists.intro u1
          (And.intro (by rw [hl]; exact hu1.1) (And.intro (by omega) (And.intro (by omega)
            (And.intro (by omega) (by omega)))))))
      . cases hChildSub c1 sub lo hi hcase h1b.1 h1b.2 with | intro u1 hu1 =>
        cases hChildSub c2 sub lo hi hcase h2b.1 h2b.2 with | intro u2 hu2 =>
        have hsp := vtreeLcaId_spec hv hu1.1 hu2.1; dsimp only at hsp
        let wc := v.lowestCover (Union.union u1.vars u2.vars)
        have hSne : (Union.union u1.vars u2.vars).Nonempty := by
          cases u1.vars_nonempty with | intro x hx => exact Exists.intro x (Finset.mem_union_left _ hx)
        have hsubSubV : sub.Subtree v := by
          rcases hcase with hL | hR
          . rw [hL.2.2]
            exact Vtree.Subtree.trans (w := .node l r) (Or.inr (Or.inl (Vtree.Subtree.refl l)))
              (vtreeNodeAtId_subtree hkw)
          . rw [hR.2.2]
            exact Vtree.Subtree.trans (w := .node l r) (Or.inr (Or.inr (Vtree.Subtree.refl r)))
              (vtreeNodeAtId_subtree hkw)
        have hSw : Union.union u1.vars u2.vars <= sub.vars :=
          Finset.union_subset hu1.2.vars_subset hu2.2.vars_subset
        have hwcSub : wc.Subtree sub := by
          have hlSub := lowestCover_in_subtree hv hsubSubV _ hSne hSw
          have hspS := sub.lowestCover_spec (hsubSubV.isValid hv) _ hSne hSw
          dsimp only at hspS; dsimp only [wc]; rw [hlSub]; exact hspS.1
        have hle := subtree_nodeCount_le hwcSub
        have hsz : vtreeLcaSize v c1 c2 = vtreeNodeCount wc := by simp [vtreeLcaSize, hsp.1, wc]
        have hspLR := vtreeId_left_right_split hv hkw hsp.1
          (by rcases hcase with hL | hR
              . rw [hL.2.2] at hwcSub; exact Or.inr (Or.inl hwcSub)
              . rw [hR.2.2] at hwcSub; exact Or.inr (Or.inr hwcSub))
        have hbd : lo <= vtreeLcaId v c1 c2 /\ vtreeLcaId v c1 c2 < hi := by
          rcases hcase with hL | hR
          . rw [hL.1, hL.2.1]; rw [hL.2.2] at hwcSub; have h := hspLR.2.1.2 hwcSub; omega
          . rw [hR.1, hR.2.1]; rw [hR.2.2] at hwcSub; have h := hspLR.2.2.1.2 hwcSub; omega
        exact And.intro (by omega) (Or.inr (Exists.intro wc
          (And.intro hsp.1 (And.intro (by omega) (And.intro (by omega) hbd)))))
  rcases hLR with hL | hR
  . have h := hSolve l (kw + 1) (kw + 1 + vtreeNodeCount l)
      (Or.inl (And.intro rfl (And.intro rfl rfl)))
      (by rcases hL.1 with h | h; exact Or.inl h; exact Or.inr (And.intro (by omega) h.2))
      (by rcases hL.2 with h | h; exact Or.inl h; exact Or.inr (And.intro (by omega) h.2))
    refine And.intro h.1 ?_
    rcases h.2 with h0 | hw
    . exact Or.inl h0
    . cases hw with | intro wc hwc =>
      exact Or.inr (Exists.intro wc (And.intro hwc.1 (And.intro hwc.2.1 (And.intro hwc.2.2.1
        (Or.inl (And.intro (by omega) hwc.2.2.2.2))))))
  . have h := hSolve r (kw + 1 + vtreeNodeCount l) (kw + vtreeNodeCount (.node l r))
      (Or.inr (And.intro rfl (And.intro rfl rfl))) hR.1 hR.2
    refine And.intro h.1 ?_
    rcases h.2 with h0 | hw
    . exact Or.inl h0
    . cases hw with | intro wc hwc =>
      exact Or.inr (Exists.intro wc (And.intro hwc.1 (And.intro hwc.2.1 (And.intro hwc.2.2.1
        (Or.inr hwc.2.2.2)))))


/-- Helper: `List.any` equals the sub of the unique element whose prime evaluates to `true`. -/
theorem expanded_any_eq_of_prime {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {ex : List ExpandedElem} {x : Fin n -> Bool}
    (hdisj : forall (i j : Fin ex.length), i.val < j.val ->
      Not (evalApplyAtom v nodes x ex[i].pAtom ex[i].pf ex[i].kp = true /\
           evalApplyAtom v nodes x ex[j].pAtom ex[j].pf ex[j].kp = true))
    {e : ExpandedElem} (he : Membership.mem ex e)
    (hp : evalApplyAtom v nodes x e.pAtom e.pf e.kp = true) :
    ex.any (fun a => evalApplyAtom v nodes x a.pAtom a.pf a.kp &&
                     evalApplyAtom v nodes x a.sAtom a.sf a.ks) =
      evalApplyAtom v nodes x e.sAtom e.sf e.ks := by
  cases List.mem_iff_getElem.1 he with | intro idx hidx =>
  cases hidx with | intro hlt heq =>
  cases hs : evalApplyAtom v nodes x e.sAtom e.sf e.ks
  . cases hany : ex.any (fun a => evalApplyAtom v nodes x a.pAtom a.pf a.kp &&
        evalApplyAtom v nodes x a.sAtom a.sf a.ks)
    . rfl
    . cases List.any_eq_true.1 hany with | intro e' he' =>
      cases List.mem_iff_getElem.1 he'.1 with | intro j hj =>
      cases hj with | intro hjlt hjeq =>
      have hpe' : evalApplyAtom v nodes x e'.pAtom e'.pf e'.kp = true :=
        ((Bool.and_eq_true _ _).mp he'.2).1
      have hse' : evalApplyAtom v nodes x e'.sAtom e'.sf e'.ks = true :=
        ((Bool.and_eq_true _ _).mp he'.2).2
      have hij : idx = j := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        . exact hdisj (Fin.mk idx hlt) (Fin.mk j hjlt) h1
            (And.intro (by simpa [heq] using hp) (by simpa [hjeq] using hpe'))
        . exact hdisj (Fin.mk j hjlt) (Fin.mk idx hlt) h2
            (And.intro (by simpa [hjeq] using hpe') (by simpa [heq] using hp))
      subst hij
      have hee' : e = e' := heq.symm.trans hjeq
      subst hee'; rw [hs] at hse'; cases hse'
  . apply List.any_eq_true.2
    exact Exists.intro e (And.intro he (by rw [hp, hs]; rfl))


end TrimmedApplyCore

end PNP.NakamuraDN20VSSDDTrimCore
