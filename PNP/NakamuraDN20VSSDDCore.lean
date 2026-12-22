/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import PNP.XCD12SDDCanonicityAndApplyCore

/-!
# Variable Shift Sentential Decision Diagrams (VS-SDD): Preorder Shifts, Canonicity & Dominance

This module formalizes the core structural and semantic theory of **Variable Shift Sentential
Decision Diagrams (VS-SDDs)** from Kengo Nakamura, Shuhei Denzumi, and Masaaki Nishino,
*"Variable Shift SDD: A More Succinct Sentential Decision Diagram"* (*SEA 2020*, LIPIcs Vol. 160,
pp. 22:1-22:13; full version `arXiv:2004.02502v1`, Sections 4-6), anchored directly on
`PNP.XCD12SDDCanonicityAndApplyCore`:

1. **Preorder Vtree Indexing, Tree Isomorphism, Shift Invariance & Substitution-Equivalence:**
   - 1-based preorder node indexing `vtreeNodeAtId` (`ID^{-1}`, reserving `0` for constants) and
     inverse lookup `vtreeIdOfSubtree` (`ID`), forming an exact bijection on subtrees of any
     valid `XCD12.Vtree`.
   - Structural tree isomorphism `vtreeIsIso` (`u ~ w`), preorder shift invariance across all
     corresponding descendants (`preorder_shift_invariance`), constructive variable-swapping
     involution `isoPerm` for valid subtrees, and Definition 4 substitution-equivalence
     (`SubstEquiv`).
2. **Concrete VS-SDD DAGs, Offset Semantics & the Identical Vtree Rule:**
   - Variable-free node representation `VSSDDNode` (`const`, `lit`, `decomp` with relative edge
     deltas `VSSDDElem`) and concrete DAG `VSSDD` with `decompSize` matching `|alpha|`.
   - Offset-parameterized semantics `evalVSSDDAt` / `evalVSSDD`, vtree respect `VSSDDRespectsAt` /
     `IsVSSDDRespecting`, fundamental semantic shift invariance (`vssdd_shift_invariance`),
     reachability `ReachableAt`, the Identical Vtree Rule (`IdenticalVtreeRule`), and Definition 7
     classes (`IsCompressedVSSDD`, `IsTrimmedVSSDD`, `IsLightlyTrimmedVSSDD`, `IsNormalizedVSSDD`).
3. **Essential Vtree Dependence, Canonicity & Substitution-Equivalence Sharing (Lemmas 9-10,
   Theorem 11, Theorem 6):**
   - **Lemma 9** (`lemma9_unique_essential_vtree`): unique deepest essential vtree node via
     `Vtree.lowestCover`.
   - **Lemma 10** (`lemma10_trimmed_compressed_vssdd_offset`): exact constant detection and root
     offset determination for compressed, trimmed VS-SDDs.
   - **Theorem 11** (`theorem11_compressed_trimmed_vssdd_canonicity` and
     `theorem11_compressed_lightlyTrimmed_normalized_vssdd_canonicity`): canonicity of both
     canonical VS-SDD classes, explicitly tracking the `+ k` child-offset addition (`d_i + k`)
     required to identify child deltas.
   - **Theorem 6** (`theorem6_substEquiv_vssdd_sharing`): proved strictly after Theorem 11 (free
     of circularity), showing that substitution-equivalent functions on isomorphic subtrees
     `u ~ w` share canonically isomorphic VS-SDD structures with shifted offset `l = k + delta`.
4. **Universal SDD Dominance (Proposition 12):**
   - Constructive translation `sddToVSSDD` converting any vtree-respecting `XCD12.SDD` into an
     equivalent `VSSDD` satisfying `IdenticalVtreeRule` with identical `decompSize` and `size`,
     preserving compression, trimming, and normalization (`proposition12_sdd_to_vssdd`).
-/

set_option autoImplicit false

namespace PNP.NakamuraDN20VSSDDCore

open PNP.XCD12SDDCanonicityAndApplyCore

/-! ## Section 1: Preorder Vtree Indexing, Tree Isomorphism & Substitution-Equivalence -/

section VtreePreorder

/-- Total number of nodes (internal nodes plus leaves) in a `Vtree`. -/
def vtreeNodeCount {n : Nat} : Vtree n -> Nat
  | .leaf _ => 1
  | .node l r => 1 + vtreeNodeCount l + vtreeNodeCount r

/-- Total number of leaves in a `Vtree`. -/
def vtreeLeafCount {n : Nat} : Vtree n -> Nat
  | .leaf _ => 1
  | .node l r => vtreeLeafCount l + vtreeLeafCount r

/-- Every `Vtree` has at least one node. -/
theorem vtreeNodeCount_pos {n : Nat} (v : Vtree n) : 0 < vtreeNodeCount v := by
  cases v with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ => simp [vtreeNodeCount]

/-- Every `Vtree` has at least one leaf. -/
theorem vtreeLeafCount_pos {n : Nat} (v : Vtree n) : 0 < vtreeLeafCount v := by
  induction v with
  | leaf _ => exact Nat.zero_lt_one
  | node _ _ ihl _ => simp [vtreeLeafCount]; omega

/-- A full binary `Vtree` satisfies `nodeCount = 2 * leafCount - 1`. -/
theorem vtreeNodeCount_eq_two_mul_leafCount_sub_one {n : Nat} (v : Vtree n) :
    vtreeNodeCount v = 2 * vtreeLeafCount v - 1 := by
  induction v with
  | leaf _ => rfl
  | node l r ihl ihr =>
    have hl := vtreeLeafCount_pos l
    have hr := vtreeLeafCount_pos r
    simp only [vtreeNodeCount, vtreeLeafCount]; omega

/-- For any valid `Vtree`, the cardinality of `v.vars` equals `vtreeLeafCount v`. -/
theorem vtree_card_vars_eq_leafCount {n : Nat} {v : Vtree n} (hv : v.IsValid) :
    v.vars.card = vtreeLeafCount v := by
  induction v with
  | leaf _ => simp [Vtree.vars, vtreeLeafCount]
  | node l r ihl ihr =>
    simp only [Vtree.vars, vtreeLeafCount]
    rw [Finset.card_union_of_disjoint hv.2.2, ihl hv.1, ihr hv.2.1]

/-- 0-based preorder subtree lookup within a `Vtree`. -/
def vtreeSubtreeAtOffset {n : Nat} : Vtree n -> Nat -> Option (Vtree n)
  | .leaf x, 0 => some (.leaf x)
  | .leaf _, _ + 1 => none
  | .node l r, 0 => some (.node l r)
  | .node l r, k + 1 =>
    if k < vtreeNodeCount l then vtreeSubtreeAtOffset l k
    else vtreeSubtreeAtOffset r (k - vtreeNodeCount l)

/-- 1-based preorder node lookup `ID^{-1}(id)` in a `Vtree`, reserving `0` for constants. -/
def vtreeNodeAtId {n : Nat} (v : Vtree n) : Nat -> Option (Vtree n)
  | 0 => none
  | k + 1 => vtreeSubtreeAtOffset v k

/-- 1-based preorder ID `ID(u)` of a subtree `u` inside `v` (`0` if `u` is not a subtree of `v`). -/
def vtreeIdOfSubtree {n : Nat} : Vtree n -> Vtree n -> Nat
  | .leaf x, u => if u = .leaf x then 1 else 0
  | .node l r, u =>
    if u = .node l r then 1
    else
      let li := vtreeIdOfSubtree l u
      if 0 < li then 1 + li
      else
        let ri := vtreeIdOfSubtree r u
        if 0 < ri then 1 + vtreeNodeCount l + ri
        else 0

/-- At offset `0`, `vtreeSubtreeAtOffset` returns the root `v`. -/
theorem vtreeSubtreeAtOffset_zero {n : Nat} (v : Vtree n) :
    vtreeSubtreeAtOffset v 0 = some v := by
  cases v <;> rfl

/-- At ID `1`, `vtreeNodeAtId` returns the root `v`. -/
theorem vtreeNodeAtId_one {n : Nat} (v : Vtree n) : vtreeNodeAtId v 1 = some v :=
  vtreeSubtreeAtOffset_zero v

/-- If `vtreeSubtreeAtOffset v k = some u`, then `k + vtreeNodeCount u <= vtreeNodeCount v`. -/
theorem vtreeSubtreeAtOffset_bound {n : Nat} {v u : Vtree n} {k : Nat}
    (h : vtreeSubtreeAtOffset v k = some u) : k + vtreeNodeCount u <= vtreeNodeCount v := by
  induction v generalizing k u with
  | leaf _ =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; simp [vtreeNodeCount]
    | succ _ => simp [vtreeSubtreeAtOffset] at h
  | node l r ihl ihr =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; simp
    | succ k' =>
      simp only [vtreeSubtreeAtOffset] at h
      by_cases hlt : k' < vtreeNodeCount l
      . simp only [hlt, ite_true] at h; have h1 := ihl h; simp only [vtreeNodeCount]; omega
      . simp only [hlt, ite_false] at h; have h1 := ihr h; simp only [vtreeNodeCount]; omega

/-- `vtreeSubtreeAtOffset v k` returns `some u` iff `k < vtreeNodeCount v`. -/
theorem vtreeSubtreeAtOffset_isSome_iff {n : Nat} (v : Vtree n) (k : Nat) :
    (exists u, vtreeSubtreeAtOffset v k = some u) <-> k < vtreeNodeCount v := by
  constructor
  . intro hex
    cases hex with | intro u hu =>
      have hb := vtreeSubtreeAtOffset_bound hu; have hp := vtreeNodeCount_pos u; omega
  . intro hlt
    induction v generalizing k with
    | leaf x =>
      simp only [vtreeNodeCount] at hlt; have hk : k = 0 := by omega
      subst hk; exact Exists.intro (.leaf x) rfl
    | node l r ihl ihr =>
      cases k with
      | zero => exact Exists.intro (.node l r) rfl
      | succ k' =>
        simp only [vtreeSubtreeAtOffset]
        by_cases hl : k' < vtreeNodeCount l
        . simp only [hl, ite_true]; exact ihl k' hl
        . simp only [hl, ite_false]; simp only [vtreeNodeCount] at hlt
          exact ihr (k' - vtreeNodeCount l) (by omega)

/-- Every subtree returned by `vtreeSubtreeAtOffset` satisfies `Vtree.Subtree`. -/
theorem vtreeSubtreeAtOffset_subtree {n : Nat} {v u : Vtree n} {k : Nat}
    (h : vtreeSubtreeAtOffset v k = some u) : u.Subtree v := by
  induction v generalizing k u with
  | leaf _ =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; exact Vtree.Subtree.refl _
    | succ _ => simp [vtreeSubtreeAtOffset] at h
  | node l r ihl ihr =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; exact Vtree.Subtree.refl _
    | succ k' =>
      simp only [vtreeSubtreeAtOffset] at h
      by_cases hl : k' < vtreeNodeCount l
      . simp only [hl, ite_true] at h; exact Or.inr (Or.inl (ihl h))
      . simp only [hl, ite_false] at h; exact Or.inr (Or.inr (ihr h))

/-- Every node returned by `vtreeNodeAtId` satisfies `Vtree.Subtree`. -/
theorem vtreeNodeAtId_subtree {n : Nat} {v u : Vtree n} {id : Nat}
    (h : vtreeNodeAtId v id = some u) : u.Subtree v := by
  cases id with
  | zero => simp [vtreeNodeAtId] at h
  | succ _ => exact vtreeSubtreeAtOffset_subtree h

/-- `vtreeNodeAtId v id` is `some` iff `1 <= id` and `id <= vtreeNodeCount v`. -/
theorem vtreeNodeAtId_isSome_iff {n : Nat} (v : Vtree n) (id : Nat) :
    (exists u, vtreeNodeAtId v id = some u) <-> 1 <= id /\ id <= vtreeNodeCount v := by
  cases id with
  | zero => simp [vtreeNodeAtId]
  | succ k => simp only [vtreeNodeAtId]; rw [vtreeSubtreeAtOffset_isSome_iff]; omega

/-- Preorder offset composition: descendants of `u = vtreeSubtreeAtOffset v k` lie at `k + r`. -/
theorem vtreeSubtreeAtOffset_add {n : Nat} {v u : Vtree n} {k r : Nat}
    (h : vtreeSubtreeAtOffset v k = some u) (hr : r < vtreeNodeCount u) :
    vtreeSubtreeAtOffset v (k + r) = vtreeSubtreeAtOffset u r := by
  induction v generalizing k u r with
  | leaf _ =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; simp
    | succ _ => simp [vtreeSubtreeAtOffset] at h
  | node l rt ihl ihr =>
    cases k with
    | zero => simp only [vtreeSubtreeAtOffset, Option.some.injEq] at h; subst h; simp
    | succ k' =>
      simp only [vtreeSubtreeAtOffset] at h
      by_cases hl : k' < vtreeNodeCount l
      . simp only [hl, ite_true] at h
        have hbd := vtreeSubtreeAtOffset_bound h
        have hlt : k' + r < vtreeNodeCount l := by omega
        have hadd : (k' + 1) + r = (k' + r) + 1 := by omega
        rw [hadd]; simp only [vtreeSubtreeAtOffset, hlt, ite_true]; exact ihl h hr
      . simp only [hl, ite_false] at h
        have hnotlt : Not (k' + r < vtreeNodeCount l) := by omega
        have hadd : (k' + 1) + r = (k' + r) + 1 := by omega
        have hsub : (k' + r) - vtreeNodeCount l = (k' - vtreeNodeCount l) + r := by omega
        rw [hadd]; simp only [vtreeSubtreeAtOffset, hnotlt, ite_false, hsub]; exact ihr h hr

/-- 1-based preorder ID composition: descendants of `u = ID^{-1}(k)` at offset `r` lie at `k + r`. -/
theorem vtreeNodeAtId_add {n : Nat} {v u : Vtree n} {k r : Nat}
    (h : vtreeNodeAtId v k = some u) (hr : r < vtreeNodeCount u) :
    vtreeNodeAtId v (k + r) = vtreeSubtreeAtOffset u r := by
  cases k with
  | zero => simp [vtreeNodeAtId] at h
  | succ k' =>
    have hadd : (k' + 1) + r = (k' + r) + 1 := by omega
    rw [hadd]; exact vtreeSubtreeAtOffset_add h hr

/-- Left descendant lookup from an internal node `ID^{-1}(k) = .node l r` at delta `1 <= d <= |l|`. -/
theorem vtreeNodeAtId_left_desc {n : Nat} {v l r : Vtree n} {k d : Nat}
    (h : vtreeNodeAtId v k = some (.node l r))
    (hd1 : 1 <= d) (hd2 : d <= vtreeNodeCount l) :
    vtreeNodeAtId v (k + d) = vtreeNodeAtId l d := by
  have hlt : d < vtreeNodeCount (.node l r) := by simp [vtreeNodeCount]; omega
  rw [vtreeNodeAtId_add h hlt]
  cases d with
  | zero => omega
  | succ d' =>
    have hdlt : d' < vtreeNodeCount l := by omega
    simp [vtreeSubtreeAtOffset, vtreeNodeAtId, hdlt]

/-- Right descendant lookup from `ID^{-1}(k) = .node l r` at delta `|l| < e <= |l| + |r|`. -/
theorem vtreeNodeAtId_right_desc {n : Nat} {v l r : Vtree n} {k e : Nat}
    (h : vtreeNodeAtId v k = some (.node l r))
    (he1 : vtreeNodeCount l < e) (he2 : e <= vtreeNodeCount l + vtreeNodeCount r) :
    vtreeNodeAtId v (k + e) = vtreeNodeAtId r (e - vtreeNodeCount l) := by
  have hlt : e < vtreeNodeCount (.node l r) := by simp [vtreeNodeCount]; omega
  rw [vtreeNodeAtId_add h hlt]
  cases e with
  | zero => omega
  | succ e' =>
    have hnotlt : Not (e' < vtreeNodeCount l) := by omega
    have hsub : e' + 1 - vtreeNodeCount l = (e' - vtreeNodeCount l) + 1 := by omega
    rw [hsub]; simp [vtreeSubtreeAtOffset, vtreeNodeAtId, hnotlt]

/-- Any subtree `u` of `v` satisfies `vtreeNodeCount u <= vtreeNodeCount v`. -/
theorem subtree_nodeCount_le {n : Nat} {u v : Vtree n} (h : u.Subtree v) :
    vtreeNodeCount u <= vtreeNodeCount v := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; exact Nat.le_refl _
  | node l r ihl ihr =>
    rcases h with rfl | hl | hr
    . exact Nat.le_refl _
    . have := ihl hl; simp [vtreeNodeCount]; omega
    . have := ihr hr; simp [vtreeNodeCount]; omega

/-- A subtree of `v` with the same `vtreeNodeCount` as `v` must equal `v`. -/
theorem eq_of_subtree_of_nodeCount_eq {n : Nat} {u v : Vtree n}
    (h : u.Subtree v) (hcnt : vtreeNodeCount u = vtreeNodeCount v) : u = v := by
  cases v with
  | leaf _ => simp [Vtree.Subtree] at h; exact h
  | node l r =>
    rcases h with rfl | hl | hr
    . rfl
    . have := subtree_nodeCount_le hl; simp [vtreeNodeCount] at hcnt; omega
    . have := subtree_nodeCount_le hr; simp [vtreeNodeCount] at hcnt; omega

/-- In a valid `Vtree`, a subtree cannot occur in both left and right children. -/
theorem valid_not_subtree_both {n : Nat} {l r u : Vtree n}
    (hdisj : Disjoint l.vars r.vars) (hl : u.Subtree l) (hr : u.Subtree r) : False := by
  cases u.vars_nonempty with
  | intro x hx => exact Finset.disjoint_left.1 hdisj (hl.vars_subset hx) (hr.vars_subset hx)

/-- Valid-vtree trichotomy: any two subtrees of a valid vtree are comparable or variable-disjoint. -/
theorem valid_subtrees_trichotomy {n : Nat} {v u w : Vtree n} (hv : v.IsValid)
    (hu : u.Subtree v) (hw : w.Subtree v) :
    u.Subtree w \/ w.Subtree u \/ Disjoint u.vars w.vars := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at hu hw; subst hu; subst hw; exact Or.inl (Vtree.Subtree.refl _)
  | node l r ihl ihr =>
    rcases hu with rfl | hul | hur
    . exact Or.inr (Or.inl hw)
    . rcases hw with rfl | hwl | hwr
      . exact Or.inl (Or.inr (Or.inl hul))
      . exact ihl hv.1 hul hwl
      . exact Or.inr (Or.inr (hv.2.2.mono hul.vars_subset hwr.vars_subset))
    . rcases hw with rfl | hwl | hwr
      . exact Or.inl (Or.inr (Or.inr hur))
      . exact Or.inr (Or.inr (hv.2.2.symm.mono hur.vars_subset hwl.vars_subset))
      . exact ihr hv.2.1 hur hwr

/-- Equal-sized subtrees of a valid vtree are either identical or variable-disjoint. -/
theorem valid_subtrees_eq_or_disjoint_of_nodeCount_eq {n : Nat} {v u w : Vtree n}
    (hv : v.IsValid) (hu : u.Subtree v) (hw : w.Subtree v)
    (hcnt : vtreeNodeCount u = vtreeNodeCount w) : u = w \/ Disjoint u.vars w.vars := by
  rcases valid_subtrees_trichotomy hv hu hw with huw | hwu | hdisj
  . exact Or.inl (eq_of_subtree_of_nodeCount_eq huw hcnt)
  . exact Or.inl (eq_of_subtree_of_nodeCount_eq hwu hcnt.symm).symm
  . exact Or.inr hdisj

/-- `vtreeIdOfSubtree v u` is positive iff `u.Subtree v`. -/
theorem vtreeIdOfSubtree_pos_iff {n : Nat} (v u : Vtree n) :
    0 < vtreeIdOfSubtree v u <-> u.Subtree v := by
  induction v with
  | leaf x =>
    simp only [vtreeIdOfSubtree, Vtree.Subtree]
    by_cases heq : u = .leaf x <;> simp [heq]
  | node l r ihl ihr =>
    simp only [vtreeIdOfSubtree, Vtree.Subtree]
    by_cases heq : u = .node l r
    . simp [heq]
    . simp only [heq, ite_false, false_or]
      by_cases hl : 0 < vtreeIdOfSubtree l u
      . simp only [hl, ite_true]; exact Iff.intro (fun _ => Or.inl (ihl.1 hl)) (fun _ => by omega)
      . simp only [hl, ite_false]
        by_cases hr : 0 < vtreeIdOfSubtree r u
        . simp only [hr, ite_true]; exact Iff.intro (fun _ => Or.inr (ihr.1 hr)) (fun _ => by omega)
        . simp only [hr, ite_false]
          exact Iff.intro (fun h => by omega) (fun h => by
            rcases h with hul | hur
            . exact absurd (ihl.2 hul) hl
            . exact absurd (ihr.2 hur) hr)

/-- Right inverse: `vtreeNodeAtId v (vtreeIdOfSubtree v u) = some u` for every `u.Subtree v`. -/
theorem vtreeNodeAtId_idOfSubtree {n : Nat} {v u : Vtree n} (h : u.Subtree v) :
    vtreeNodeAtId v (vtreeIdOfSubtree v u) = some u := by
  induction v with
  | leaf _ => simp [Vtree.Subtree] at h; subst h; simp [vtreeIdOfSubtree, vtreeNodeAtId, vtreeSubtreeAtOffset]
  | node l r ihl ihr =>
    simp only [vtreeIdOfSubtree]
    by_cases heq : u = .node l r
    . subst heq; simp [vtreeNodeAtId_one]
    . simp only [heq, ite_false]
      by_cases hl : 0 < vtreeIdOfSubtree l u
      . simp only [hl, ite_true]
        have hrec := ihl ((vtreeIdOfSubtree_pos_iff l u).1 hl)
        have hbd := (vtreeNodeAtId_isSome_iff l (vtreeIdOfSubtree l u)).1 (Exists.intro u hrec)
        rw [vtreeNodeAtId_left_desc (vtreeNodeAtId_one (.node l r)) hbd.1 hbd.2, hrec]
      . simp only [hl, ite_false]
        have hur : u.Subtree r := by
          rcases h with htop | hul | hur
          . exact absurd htop heq
          . exact absurd ((vtreeIdOfSubtree_pos_iff l u).2 hul) hl
          . exact hur
        have hr : 0 < vtreeIdOfSubtree r u := (vtreeIdOfSubtree_pos_iff r u).2 hur
        simp only [hr, ite_true]
        have hrec := ihr hur
        have hbd := (vtreeNodeAtId_isSome_iff r (vtreeIdOfSubtree r u)).1 (Exists.intro u hrec)
        have hsum : 1 + vtreeNodeCount l + vtreeIdOfSubtree r u =
            1 + (vtreeNodeCount l + vtreeIdOfSubtree r u) := by omega
        rw [hsum, vtreeNodeAtId_right_desc (vtreeNodeAtId_one (.node l r)) (by omega) (by omega)]
        have hsub : vtreeNodeCount l + vtreeIdOfSubtree r u - vtreeNodeCount l =
            vtreeIdOfSubtree r u := by omega
        rw [hsub, hrec]

/-- Left inverse on valid vtrees: `vtreeNodeAtId v id = some u` implies `vtreeIdOfSubtree v u = id`. -/
theorem vtreeIdOfSubtree_nodeAtId {n : Nat} {v u : Vtree n} {id : Nat}
    (hv : v.IsValid) (h : vtreeNodeAtId v id = some u) : vtreeIdOfSubtree v u = id := by
  induction v generalizing id u with
  | leaf _ =>
    cases id with
    | zero => simp [vtreeNodeAtId] at h
    | succ k =>
      cases k with
      | zero =>
        simp only [vtreeNodeAtId, vtreeSubtreeAtOffset, Option.some.injEq] at h
        subst h; simp [vtreeIdOfSubtree]
      | succ _ => simp [vtreeNodeAtId, vtreeSubtreeAtOffset] at h
  | node l r ihl ihr =>
    cases id with
    | zero => simp [vtreeNodeAtId] at h
    | succ k =>
      cases k with
      | zero =>
        simp only [vtreeNodeAtId, vtreeSubtreeAtOffset, Option.some.injEq] at h
        subst h; simp [vtreeIdOfSubtree]
      | succ k' =>
        simp only [vtreeNodeAtId, vtreeSubtreeAtOffset] at h
        by_cases hlt : k' < vtreeNodeCount l
        . simp only [hlt, ite_true] at h
          have hul := vtreeSubtreeAtOffset_subtree h
          have hne : Ne u (.node l r) := fun heq => by
            have := subtree_nodeCount_le hul; rw [heq] at this; simp [vtreeNodeCount] at this; omega
          have hrec := ihl hv.1 (show vtreeNodeAtId l (k' + 1) = some u from h)
          simp only [vtreeIdOfSubtree, hne, ite_false, hrec, Nat.succ_pos, ite_true]; omega
        . simp only [hlt, ite_false] at h
          have hur := vtreeSubtreeAtOffset_subtree h
          have hne : Ne u (.node l r) := fun heq => by
            have hle := subtree_nodeCount_le hur; rw [heq] at hle; simp only [vtreeNodeCount] at hle; omega
          have hl0 : Not (0 < vtreeIdOfSubtree l u) := fun hp =>
            valid_not_subtree_both hv.2.2 ((vtreeIdOfSubtree_pos_iff l u).1 hp) hur
          have hrec := ihr hv.2.1 (show vtreeNodeAtId r ((k' - vtreeNodeCount l) + 1) = some u from h)
          simp only [vtreeIdOfSubtree, hne, ite_false, hl0, hrec, Nat.succ_pos, ite_true]; omega

/-- Injectivity of `vtreeNodeAtId` on valid vtrees. -/
theorem vtreeNodeAtId_injective {n : Nat} {v u : Vtree n} {k1 k2 : Nat} (hv : v.IsValid)
    (h1 : vtreeNodeAtId v k1 = some u) (h2 : vtreeNodeAtId v k2 = some u) : k1 = k2 :=
  (vtreeIdOfSubtree_nodeAtId hv h1).symm.trans (vtreeIdOfSubtree_nodeAtId hv h2)

/-- For a valid vtree `v` with `ID^{-1}(k) = .node l r` and `u.Subtree l`, `ID(u) = k + ID_l(u)`. -/
theorem vtreeIdOfSubtree_left_bounds {n : Nat} {v l r u : Vtree n} {k : Nat}
    (hv : v.IsValid) (hk : vtreeNodeAtId v k = some (.node l r)) (hu : u.Subtree l) :
    1 <= vtreeIdOfSubtree l u /\ vtreeIdOfSubtree l u <= vtreeNodeCount l /\
    vtreeIdOfSubtree v u = k + vtreeIdOfSubtree l u := by
  have hrec := vtreeNodeAtId_idOfSubtree hu
  have hbd := (vtreeNodeAtId_isSome_iff l (vtreeIdOfSubtree l u)).1 (Exists.intro u hrec)
  have hleft := vtreeNodeAtId_left_desc hk hbd.1 hbd.2
  rw [hrec] at hleft
  exact And.intro hbd.1 (And.intro hbd.2 (vtreeIdOfSubtree_nodeAtId hv hleft))

/-- For a valid vtree `v` with `ID^{-1}(k) = .node l r` and `u.Subtree r`,
`ID(u) = k + |l| + ID_r(u)`. -/
theorem vtreeIdOfSubtree_right_bounds {n : Nat} {v l r u : Vtree n} {k : Nat}
    (hv : v.IsValid) (hk : vtreeNodeAtId v k = some (.node l r)) (hu : u.Subtree r) :
    vtreeNodeCount l < vtreeNodeCount l + vtreeIdOfSubtree r u /\
    vtreeNodeCount l + vtreeIdOfSubtree r u <= vtreeNodeCount l + vtreeNodeCount r /\
    vtreeIdOfSubtree v u = k + (vtreeNodeCount l + vtreeIdOfSubtree r u) := by
  have hrec := vtreeNodeAtId_idOfSubtree hu
  have hbd := (vtreeNodeAtId_isSome_iff r (vtreeIdOfSubtree r u)).1 (Exists.intro u hrec)
  have he1 : vtreeNodeCount l < vtreeNodeCount l + vtreeIdOfSubtree r u := by omega
  have he2 : vtreeNodeCount l + vtreeIdOfSubtree r u <= vtreeNodeCount l + vtreeNodeCount r := by omega
  have hright := vtreeNodeAtId_right_desc hk he1 he2
  have hsub : vtreeNodeCount l + vtreeIdOfSubtree r u - vtreeNodeCount l =
      vtreeIdOfSubtree r u := by omega
  rw [hsub, hrec] at hright
  exact And.intro (by omega) (And.intro (by omega) (vtreeIdOfSubtree_nodeAtId hv hright))

/-- Structural binary-tree isomorphism `u ~ w` between vtree subtrees (ignoring leaf labels). -/
def vtreeIsIso {n : Nat} : Vtree n -> Vtree n -> Bool
  | .leaf _, .leaf _ => true
  | .node l1 r1, .node l2 r2 => vtreeIsIso l1 l2 && vtreeIsIso r1 r2
  | _, _ => false

/-- Reflexivity of `vtreeIsIso`. -/
theorem vtreeIsIso_refl {n : Nat} (u : Vtree n) : vtreeIsIso u u = true := by
  induction u with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [vtreeIsIso, ihl, ihr]

/-- Symmetry of `vtreeIsIso`. -/
theorem vtreeIsIso_symm {n : Nat} {u w : Vtree n} (h : vtreeIsIso u w = true) :
    vtreeIsIso w u = true := by
  induction u generalizing w with
  | leaf _ => cases w; rfl; simp [vtreeIsIso] at h
  | node _ _ ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at h
    | node _ _ =>
      simp only [vtreeIsIso, Bool.and_eq_true] at h
      simp only [vtreeIsIso, Bool.and_eq_true]
      exact And.intro (ihl h.1) (ihr h.2)

/-- Transitivity of `vtreeIsIso`. -/
theorem vtreeIsIso_trans {n : Nat} {u w z : Vtree n}
    (h1 : vtreeIsIso u w = true) (h2 : vtreeIsIso w z = true) : vtreeIsIso u z = true := by
  induction u generalizing w z with
  | leaf _ =>
    cases w with
    | node _ _ => simp [vtreeIsIso] at h1
    | leaf _ =>
      cases z with
      | leaf _ => rfl
      | node _ _ => simp [vtreeIsIso] at h2
  | node _ _ ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at h1
    | node _ _ =>
      cases z with
      | leaf _ => simp [vtreeIsIso] at h2
      | node _ _ =>
        simp only [vtreeIsIso, Bool.and_eq_true] at h1 h2
        simp only [vtreeIsIso, Bool.and_eq_true]
        exact And.intro (ihl h1.1 h2.1) (ihr h1.2 h2.2)

/-- Isomorphic vtrees have equal `vtreeNodeCount`. -/
theorem vtreeIsIso_nodeCount {n : Nat} {u w : Vtree n} (h : vtreeIsIso u w = true) :
    vtreeNodeCount u = vtreeNodeCount w := by
  induction u generalizing w with
  | leaf _ => cases w <;> simp [vtreeIsIso] at h; rfl
  | node _ _ ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at h
    | node _ _ => simp only [vtreeIsIso, Bool.and_eq_true] at h; simp [vtreeNodeCount, ihl h.1, ihr h.2]

/-- Isomorphic vtrees have equal `vtreeLeafCount`. -/
theorem vtreeIsIso_leafCount {n : Nat} {u w : Vtree n} (h : vtreeIsIso u w = true) :
    vtreeLeafCount u = vtreeLeafCount w := by
  induction u generalizing w with
  | leaf _ => cases w <;> simp [vtreeIsIso] at h; rfl
  | node _ _ ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at h
    | node _ _ => simp only [vtreeIsIso, Bool.and_eq_true] at h; simp [vtreeLeafCount, ihl h.1, ihr h.2]

/-- Corresponding descendants at relative offset `r` in isomorphic vtrees are isomorphic. -/
theorem vtreeSubtreeAtOffset_iso {n : Nat} {u w u' : Vtree n} {r : Nat}
    (hiso : vtreeIsIso u w = true) (hu : vtreeSubtreeAtOffset u r = some u') :
    exists w', vtreeSubtreeAtOffset w r = some w' /\ vtreeIsIso u' w' = true := by
  induction u generalizing w u' r with
  | leaf _ =>
    cases w with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf b =>
      cases r with
      | zero =>
        simp only [vtreeSubtreeAtOffset, Option.some.injEq] at hu
        subst hu; exact Exists.intro (.leaf b) (And.intro rfl rfl)
      | succ _ => simp [vtreeSubtreeAtOffset] at hu
  | node l1 _ ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at hiso
    | node l2 r2 =>
      simp only [vtreeIsIso, Bool.and_eq_true] at hiso
      cases r with
      | zero =>
        simp only [vtreeSubtreeAtOffset, Option.some.injEq] at hu; subst hu
        exact Exists.intro (.node l2 r2) (And.intro rfl (by simp [vtreeIsIso, hiso.1, hiso.2]))
      | succ r' =>
        have hcntL := vtreeIsIso_nodeCount hiso.1
        simp only [vtreeSubtreeAtOffset] at hu
        simp only [vtreeSubtreeAtOffset]
        by_cases hlt : r' < vtreeNodeCount l1
        . have hlt2 : r' < vtreeNodeCount l2 := by omega
          simp only [hlt, ite_true] at hu; simp only [hlt2, ite_true]; exact ihl hiso.1 hu
        . simp only [hlt, ite_false] at hu; rw [<- hcntL]; simp only [hlt, ite_false]; exact ihr hiso.2 hu

/-- **Preorder Shift Invariance (Section 5.2):** for isomorphic subtrees `u = ID^{-1}(k)` and
`w = ID^{-1}(l)` of `v`, every relative offset `r < |u|` yields isomorphic descendants at `k + r`
and `l + r`, so the preorder ID shift `(l + r : Int) - (k + r : Int) = (l : Int) - (k : Int)` is
invariant across all corresponding descendant pairs. -/
theorem preorder_shift_invariance {n : Nat} {v u w : Vtree n} {k l r : Nat}
    (hk : vtreeNodeAtId v k = some u) (hl : vtreeNodeAtId v l = some w)
    (hiso : vtreeIsIso u w = true) (hr : r < vtreeNodeCount u) :
    (exists u' w',
      vtreeNodeAtId v (k + r) = some u' /\
      vtreeNodeAtId v (l + r) = some w' /\
      vtreeIsIso u' w' = true) /\
    ((l + r : Int) - (k + r : Int) = (l : Int) - (k : Int)) := by
  cases (vtreeSubtreeAtOffset_isSome_iff u r).2 hr with
  | intro u' hu' =>
    cases vtreeSubtreeAtOffset_iso hiso hu' with
    | intro w' hw' =>
      have hrw : r < vtreeNodeCount w := by rw [<- vtreeIsIso_nodeCount hiso]; exact hr
      refine And.intro (Exists.intro u' (Exists.intro w' ?_)) (by omega)
      rw [vtreeNodeAtId_add hk hr, vtreeNodeAtId_add hl hrw]
      exact And.intro hu' hw'

/-- Leaf correspondence lookup between isomorphic vtrees: maps each leaf variable of `u` to the
corresponding leaf variable of `w`. -/
def vtreeIsoLookup {n : Nat} : Vtree n -> Vtree n -> Fin n -> Option (Fin n)
  | .leaf a, .leaf b, x => if x = a then some b else none
  | .node l1 r1, .node l2 r2, x =>
    match vtreeIsoLookup l1 l2 x with
    | some y => some y
    | none => vtreeIsoLookup r1 r2 x
  | _, _, _ => none

/-- If `vtreeIsoLookup u w x = some y`, then `x` lies in `u.vars` and `y` lies in `w.vars`. -/
theorem vtreeIsoLookup_mem {n : Nat} {u w : Vtree n} {x y : Fin n}
    (h : vtreeIsoLookup u w x = some y) :
    Membership.mem u.vars x /\ Membership.mem w.vars y := by
  induction u generalizing w with
  | leaf a =>
    cases w with
    | node _ _ => simp [vtreeIsoLookup] at h
    | leaf b =>
      simp only [vtreeIsoLookup] at h
      by_cases hxa : x = a
      . simp only [hxa, ite_true, Option.some.injEq] at h; subst hxa; subst h
        exact And.intro (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
      . simp [hxa] at h
  | node l1 r1 ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsoLookup] at h
    | node l2 r2 =>
      simp only [vtreeIsoLookup] at h
      cases hl : vtreeIsoLookup l1 l2 x with
      | some y' =>
        rw [hl] at h; simp only [Option.some.injEq] at h; subst h
        have hm := ihl hl
        exact And.intro (Finset.mem_union_left _ hm.1) (Finset.mem_union_left _ hm.2)
      | none =>
        rw [hl] at h; have hm := ihr h
        exact And.intro (Finset.mem_union_right _ hm.1) (Finset.mem_union_right _ hm.2)

/-- Symmetry of `vtreeIsoLookup` on valid isomorphic vtrees. -/
theorem vtreeIsoLookup_symm {n : Nat} {u w : Vtree n}
    (hu : u.IsValid) (hw : w.IsValid) (hiso : vtreeIsIso u w = true) {x y : Fin n}
    (h : vtreeIsoLookup u w x = some y) : vtreeIsoLookup w u y = some x := by
  induction u generalizing w with
  | leaf a =>
    cases w with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf b =>
      simp only [vtreeIsoLookup] at h
      simp only [vtreeIsoLookup]
      by_cases hxa : x = a
      . simp only [hxa, ite_true, Option.some.injEq] at h; subst hxa; subst h; simp
      . simp [hxa] at h
  | node l1 r1 ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at hiso
    | node l2 r2 =>
      simp only [vtreeIsIso, Bool.and_eq_true] at hiso
      simp only [vtreeIsoLookup] at h
      simp only [vtreeIsoLookup]
      cases hl : vtreeIsoLookup l1 l2 x with
      | some y' =>
        rw [hl] at h; simp only [Option.some.injEq] at h; subst h
        simp [ihl hu.1 hw.1 hiso.1 hl]
      | none =>
        rw [hl] at h
        have hm := vtreeIsoLookup_mem h
        have hnotL2 := Finset.disjoint_right.1 hw.2.2 hm.2
        have hl2none : vtreeIsoLookup l2 l1 y = none := by
          cases hc : vtreeIsoLookup l2 l1 y with
          | none => rfl
          | some _ => exact absurd (vtreeIsoLookup_mem hc).1 hnotL2
        rw [hl2none]; exact ihr hu.2.1 hw.2.1 hiso.2 h

/-- `vtreeIsoLookup` agrees with every corresponding leaf offset `r` in valid isomorphic vtrees. -/
theorem vtreeIsoLookup_of_subtreeAtOffset {n : Nat} {u w : Vtree n} {r : Nat} {xi xj : Fin n}
    (hu : u.IsValid) (hiso : vtreeIsIso u w = true)
    (h1 : vtreeSubtreeAtOffset u r = some (.leaf xi))
    (h2 : vtreeSubtreeAtOffset w r = some (.leaf xj)) : vtreeIsoLookup u w xi = some xj := by
  induction u generalizing w r with
  | leaf a =>
    cases w with
    | node _ _ => simp [vtreeIsIso] at hiso
    | leaf b =>
      cases r with
      | zero =>
        simp only [vtreeSubtreeAtOffset, Option.some.injEq, Vtree.leaf.injEq] at h1 h2
        subst h1; subst h2; simp [vtreeIsoLookup]
      | succ _ => simp [vtreeSubtreeAtOffset] at h1
  | node l1 r1 ihl ihr =>
    cases w with
    | leaf _ => simp [vtreeIsIso] at hiso
    | node l2 r2 =>
      simp only [vtreeIsIso, Bool.and_eq_true] at hiso
      cases r with
      | zero => simp [vtreeSubtreeAtOffset] at h1
      | succ r' =>
        have hcntL := vtreeIsIso_nodeCount hiso.1
        simp only [vtreeSubtreeAtOffset] at h1 h2
        simp only [vtreeIsoLookup]
        by_cases hlt : r' < vtreeNodeCount l1
        . have hlt2 : r' < vtreeNodeCount l2 := by omega
          simp only [hlt, ite_true] at h1; simp only [hlt2, ite_true] at h2
          simp [ihl hu.1 hiso.1 h1 h2]
        . simp only [hlt, ite_false] at h1
          rw [<- hcntL] at h2; simp only [hlt, ite_false] at h2
          have hmemR := (vtreeSubtreeAtOffset_subtree h1).vars_subset (Finset.mem_singleton_self xi)
          have hnotL := Finset.disjoint_right.1 hu.2.2 hmemR
          have hlnone : vtreeIsoLookup l1 l2 xi = none := by
            cases hc : vtreeIsoLookup l1 l2 xi with
            | none => rfl
            | some _ => exact absurd (vtreeIsoLookup_mem hc).1 hnotL
          rw [hlnone]; exact ihr hu.2.1 hiso.2 h1 h2

/-- A variable permutation `pi` realizes the isomorphism between `u` and `w` (Section 5.2:
`pi_{u, w}(j) = i` for every pair of corresponding leaves `X_i` in `u` and `X_j` in `w`). -/
def IsIsoPerm {n : Nat} (u w : Vtree n) (pi : Equiv.Perm (Fin n)) : Prop :=
  forall (r : Nat) (xi xj : Fin n),
    vtreeSubtreeAtOffset u r = some (.leaf xi) ->
    vtreeSubtreeAtOffset w r = some (.leaf xj) ->
    pi xj = xi

/-- Reflexivity of `IsIsoPerm` under the identity permutation. -/
theorem isIsoPerm_refl {n : Nat} (u : Vtree n) : IsIsoPerm u u (Equiv.refl (Fin n)) := by
  intro r xi xj h1 h2; rw [h1] at h2; simp only [Option.some.injEq, Vtree.leaf.injEq] at h2; exact h2.symm

/-- Symmetry of `IsIsoPerm` under `pi.symm`. -/
theorem isIsoPerm_symm {n : Nat} {u w : Vtree n} {pi : Equiv.Perm (Fin n)}
    (h : IsIsoPerm u w pi) : IsIsoPerm w u pi.symm := by
  intro r xj xi h1 h2; have hp := h r xi xj h2 h1; rw [<- hp, Equiv.symm_apply_apply]

/-- Restriction of `IsIsoPerm` to corresponding descendants at relative offset `r`. -/
theorem isIsoPerm_desc {n : Nat} {u w u' w' : Vtree n} {pi : Equiv.Perm (Fin n)} {r : Nat}
    (hperm : IsIsoPerm u w pi)
    (hu' : vtreeSubtreeAtOffset u r = some u') (hw' : vtreeSubtreeAtOffset w r = some w') :
    IsIsoPerm u' w' pi := by
  intro d xi xj h1 h2
  have hd1 := (vtreeSubtreeAtOffset_isSome_iff u' d).1 (Exists.intro (.leaf xi) h1)
  have hd2 := (vtreeSubtreeAtOffset_isSome_iff w' d).1 (Exists.intro (.leaf xj) h2)
  exact hperm (r + d) xi xj (by rw [vtreeSubtreeAtOffset_add hu' hd1]; exact h1)
    (by rw [vtreeSubtreeAtOffset_add hw' hd2]; exact h2)

/-- Constructive involution swapping corresponding leaves of two variable-disjoint isomorphic
valid subtrees `u` and `w` (or the identity if `u = w`). -/
def isoSwapFun {n : Nat} (u w : Vtree n) (x : Fin n) : Fin n :=
  if u = w then x
  else
    match vtreeIsoLookup w u x with
    | some y => y
    | none =>
      match vtreeIsoLookup u w x with
      | some y => y
      | none => x

/-- `isoSwapFun u w` is an involution for any two isomorphic subtrees `u, w` of valid `v`. -/
theorem isoSwapFun_involutive {n : Nat} {v u w : Vtree n} (hv : v.IsValid)
    (huSub : u.Subtree v) (hwSub : w.Subtree v) (hiso : vtreeIsIso u w = true) (x : Fin n) :
    isoSwapFun u w (isoSwapFun u w x) = x := by
  unfold isoSwapFun
  by_cases heq : u = w
  . simp [heq]
  . simp only [heq, ite_false]
    have hdisj : Disjoint u.vars w.vars := by
      rcases valid_subtrees_eq_or_disjoint_of_nodeCount_eq hv huSub hwSub
        (vtreeIsIso_nodeCount hiso) with hsame | hd
      . exact absurd hsame heq
      . exact hd
    cases hw1 : vtreeIsoLookup w u x with
    | some y =>
      have hyNotW := Finset.disjoint_left.1 hdisj (vtreeIsoLookup_mem hw1).2
      have hwnone : vtreeIsoLookup w u y = none := by
        cases hc : vtreeIsoLookup w u y with
        | none => rfl
        | some _ => exact absurd (vtreeIsoLookup_mem hc).1 hyNotW
      have hu2 := vtreeIsoLookup_symm (hwSub.isValid hv) (huSub.isValid hv) (vtreeIsIso_symm hiso) hw1
      simp [hwnone, hu2]
    | none =>
      cases hu1 : vtreeIsoLookup u w x with
      | some y =>
        have hw2 := vtreeIsoLookup_symm (huSub.isValid hv) (hwSub.isValid hv) hiso hu1
        simp [hw2]
      | none => simp [hw1, hu1]

/-- Constructive permutation `isoPerm` realizing `IsIsoPerm u w` for isomorphic valid subtrees. -/
def isoPerm {n : Nat} {v u w : Vtree n} (hv : v.IsValid)
    (huSub : u.Subtree v) (hwSub : w.Subtree v) (hiso : vtreeIsIso u w = true) :
    Equiv.Perm (Fin n) :=
  Equiv.mk (isoSwapFun u w) (isoSwapFun u w)
    (isoSwapFun_involutive hv huSub hwSub hiso)
    (isoSwapFun_involutive hv huSub hwSub hiso)

/-- `isoPerm` satisfies `IsIsoPerm u w`. -/
theorem isoPerm_spec {n : Nat} {v u w : Vtree n} (hv : v.IsValid)
    (huSub : u.Subtree v) (hwSub : w.Subtree v) (hiso : vtreeIsIso u w = true) :
    IsIsoPerm u w (isoPerm hv huSub hwSub hiso) := by
  intro r xi xj h1 h2
  change isoSwapFun u w xj = xi; unfold isoSwapFun
  by_cases heq : u = w
  . subst heq; simp only [ite_true]; rw [h1] at h2
    simp only [Option.some.injEq, Vtree.leaf.injEq] at h2; exact h2.symm
  . simp only [heq, ite_false]
    simp [vtreeIsoLookup_of_subtreeAtOffset (hwSub.isValid hv) (vtreeIsIso_symm hiso) h2 h1]

/-- **Definition 4 (Substitution-Equivalence):** `f` and `g` are substitution-equivalent under
permutation `pi` iff `f(x) = g(x o pi)` for every assignment `x : Fin n -> Bool`. -/
def SubstEquiv {n : Nat} (pi : Equiv.Perm (Fin n)) (f g : (Fin n -> Bool) -> Bool) : Prop :=
  forall x : Fin n -> Bool, f x = g (fun i => x (pi i))

end VtreePreorder

/-! ## Section 2: Concrete VS-SDD DAGs, Offset Semantics & Identical Vtree Rule -/

section VSSDDModel

/-- A single `(prime, sub)` element of a VS-SDD decomposition node storing relative preorder
offsets `primeDelta` and `subDelta` (Definition 5). -/
structure VSSDDElem where
  -- Vertex index of the prime VS-SDD in the DAG node table.
  prime : Nat
  -- Relative preorder offset `d_i` added to the parent offset for the prime (`0` for constants).
  primeDelta : Nat
  -- Vertex index of the sub VS-SDD in the DAG node table.
  sub : Nat
  -- Relative preorder offset `e_i` added to the parent offset for the sub (`0` for constants).
  subDelta : Nat
  deriving DecidableEq, Repr

/-- A single vertex in a Variable Shift SDD DAG: variable-free constant, variable-free literal
(`v` or `not v`, whose variable is determined by `ID^{-1}(k)`), or decomposition node. -/
inductive VSSDDNode where
  | const (b : Bool)
  | lit (pos : Bool)
  | decomp (elems : List VSSDDElem)
  deriving DecidableEq, Repr

/-- Number of `(prime, sub)` elements in a single `VSSDDNode` (`0` for constants and literals). -/
def VSSDDNode.decompSize : VSSDDNode -> Nat
  | .const _ => 0
  | .lit _ => 0
  | .decomp elems => elems.length

/-- Boolean test checking whether a `VSSDDNode` is a constant (`const _`). -/
def VSSDDNode.isConst : VSSDDNode -> Bool
  | .const _ => true
  | .lit _ => false
  | .decomp _ => false

/-- A concrete topologically ordered Variable Shift SDD DAG paired with its root vertex index and
root preorder offset `(root, offset)` (Definition 5). -/
structure VSSDD where
  -- Topologically ordered table of VS-SDD vertices.
  nodes : List VSSDDNode
  -- Index of the root vertex in `nodes`.
  root : Nat
  -- Preorder vtree ID offset `k` of the root (`0` for constants).
  offset : Nat
  deriving DecidableEq, Repr

/-- Number of vertices in a `VSSDD`. -/
def VSSDD.nodeCount (G : VSSDD) : Nat := G.nodes.length

/-- Decomposition size `|alpha|` of a `VSSDD` (sum of element counts across all decomposition nodes,
matching Definition 5 verbatim). -/
def VSSDD.decompSize (G : VSSDD) : Nat := (G.nodes.map VSSDDNode.decompSize).sum

/-- Total node-plus-element size `nodeCount + decompSize` of a `VSSDD`. -/
def VSSDD.size (G : VSSDD) : Nat := G.nodeCount + G.decompSize

/-- Predicate stating that vertex `idx` in `nodes` is not a constant node. -/
def IsNonConstNode (nodes : List VSSDDNode) (idx : Nat) : Prop :=
  forall b : Bool, Ne nodes[idx]? (some (.const b))

/-- Evaluates vertex `idx` of a VS-SDD node table at preorder offset `k` on assignment `x`
respecting vtree `v` (Definition 5 semantics `<alpha, k>`). -/
def evalVSSDDAt {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (x : Fin n -> Bool) (idx : Nat) (k : Nat) : Bool :=
  match nodes[idx]? with
  | none => false
  | some (.const b) => b
  | some (.lit pos) =>
    match vtreeNodeAtId v k with
    | some (.leaf var) => if pos then x var else !x var
    | _ => false
  | some (.decomp elems) =>
    elems.any fun e =>
      (if _hp : e.prime < idx then evalVSSDDAt v nodes x e.prime (k + e.primeDelta) else false) &&
      (if _hs : e.sub < idx then evalVSSDDAt v nodes x e.sub (k + e.subDelta) else false)
termination_by idx

/-- Root evaluation of a concrete `VSSDD` respecting vtree `v`. -/
def evalVSSDD {n : Nat} (v : Vtree n) (G : VSSDD) (x : Fin n -> Bool) : Bool :=
  evalVSSDDAt v G.nodes x G.root G.offset

/-- Unfolding `evalVSSDDAt` at a constant vertex. -/
theorem evalVSSDDAt_const {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) (x : Fin n -> Bool)
    {idx k : Nat} {b : Bool} (h : nodes[idx]? = some (.const b)) :
    evalVSSDDAt v nodes x idx k = b := by rw [evalVSSDDAt, h]

/-- Unfolding `evalVSSDDAt` at a literal vertex with leaf vtree node `ID^{-1}(k) = .leaf var`. -/
theorem evalVSSDDAt_lit {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) (x : Fin n -> Bool)
    {idx k : Nat} {pos : Bool} {var : Fin n}
    (h : nodes[idx]? = some (.lit pos)) (hk : vtreeNodeAtId v k = some (.leaf var)) :
    evalVSSDDAt v nodes x idx k = (if pos then x var else !x var) := by rw [evalVSSDDAt, h, hk]

/-- Unfolding `evalVSSDDAt` at a topologically well-formed decomposition vertex. -/
theorem evalVSSDDAt_decomp {n : Nat} {v : Vtree n} {nodes : List VSSDDNode} {x : Fin n -> Bool}
    {idx k : Nat} {elems : List VSSDDElem} (h : nodes[idx]? = some (.decomp elems))
    (hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx) :
    evalVSSDDAt v nodes x idx k =
      elems.any (fun e =>
        evalVSSDDAt v nodes x e.prime (k + e.primeDelta) &&
        evalVSSDDAt v nodes x e.sub (k + e.subDelta)) := by
  rw [evalVSSDDAt, h]; apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
  constructor
  . intro hex; cases hex with | intro e he =>
      have hbd := hlt e he.1; have hval := he.2; simp only [hbd.1, hbd.2, dite_true] at hval
      exact Exists.intro e (And.intro he.1 hval)
  . intro hex; cases hex with | intro e he =>
      have hbd := hlt e he.1
      exact Exists.intro e (And.intro he.1 (by simp [hbd.1, hbd.2, he.2]))

/-- `evalVSSDDAt` is invariant under appending new vertices after index `idx`. -/
theorem evalVSSDDAt_append_prefix {n : Nat} (v : Vtree n) (l1 l2 : List VSSDDNode)
    (x : Fin n -> Bool) (idx k : Nat) (hi : idx < l1.length) :
    evalVSSDDAt v (l1 ++ l2) x idx k = evalVSSDDAt v l1 x idx k := by
  induction idx using Nat.strong_induction_on generalizing k with
  | h idx ih =>
    rw [evalVSSDDAt, evalVSSDDAt, List.getElem?_append_left hi]
    cases l1[idx]? with
    | none => rfl
    | some nd =>
      cases nd with
      | const _ | lit _ => rfl
      | decomp elems =>
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true]
        constructor
        . intro hex; cases hex with | intro e he =>
            refine Exists.intro e (And.intro he.1 ?_); have hval := he.2
            by_cases hp : e.prime < idx
            . by_cases hs : e.sub < idx
              . simp only [hp, hs, dite_true] at hval
                simp only [hp, hs, dite_true]
                rw [<- ih e.prime hp (k + e.primeDelta) (Nat.lt_trans hp hi),
                  <- ih e.sub hs (k + e.subDelta) (Nat.lt_trans hs hi)]; exact hval
              . simp [hp, hs] at hval
            . simp [hp] at hval
        . intro hex; cases hex with | intro e he =>
            refine Exists.intro e (And.intro he.1 ?_); have hval := he.2
            by_cases hp : e.prime < idx
            . by_cases hs : e.sub < idx
              . simp only [hp, hs, dite_true] at hval
                simp only [hp, hs, dite_true]
                rw [ih e.prime hp (k + e.primeDelta) (Nat.lt_trans hp hi),
                  ih e.sub hs (k + e.subDelta) (Nat.lt_trans hs hi)]; exact hval
              . simp [hp, hs] at hval
            . simp [hp] at hval

/-- Topological well-formedness of a `VSSDD`: root is in bounds and every decomposition element
references strictly smaller vertex indices. -/
def VSSDD.WellFormed (G : VSSDD) : Prop :=
  G.root < G.nodes.length /\
  forall (idx : Nat) (elems : List VSSDDElem),
    G.nodes[idx]? = some (.decomp elems) ->
      forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx

/-- `(X, Y)`-partition axioms for a list of `VSSDDElem`s evaluated at vtree offset `k`:
consistent primes, mutually exclusive primes, and exhaustive primes. -/
def IsVSSDDPartition {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (k : Nat) (elems : List VSSDDElem) : Prop :=
  (forall e, Membership.mem elems e ->
    exists x : Fin n -> Bool, evalVSSDDAt v nodes x e.prime (k + e.primeDelta) = true) /\
  (forall a b : Fin elems.length, a.val < b.val ->
    forall x : Fin n -> Bool,
      Not (evalVSSDDAt v nodes x elems[a].prime (k + elems[a].primeDelta) = true /\
           evalVSSDDAt v nodes x elems[b].prime (k + elems[b].primeDelta) = true)) /\
  (forall x : Fin n -> Bool,
    exists e, Membership.mem elems e /\ evalVSSDDAt v nodes x e.prime (k + e.primeDelta) = true)

/-- Recursive vtree-respect predicate `VSSDDRespectsAt v nodes idx k` (Definition 5). -/
def VSSDDRespectsAt {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (idx : Nat) (k : Nat) : Prop :=
  match nodes[idx]? with
  | none => False
  | some (.const _) => True
  | some (.lit _) => exists var : Fin n, vtreeNodeAtId v k = some (.leaf var)
  | some (.decomp elems) =>
    exists l r : Vtree n,
      vtreeNodeAtId v k = some (.node l r) /\
      (forall e, Membership.mem elems e ->
        exists (_hp : e.prime < idx) (_hs : e.sub < idx),
          ((exists b, nodes[e.prime]? = some (.const b)) \/
            (1 <= e.primeDelta /\ e.primeDelta <= vtreeNodeCount l /\
              VSSDDRespectsAt v nodes e.prime (k + e.primeDelta))) /\
          ((exists b, nodes[e.sub]? = some (.const b)) \/
            (vtreeNodeCount l < e.subDelta /\ e.subDelta <= vtreeNodeCount l + vtreeNodeCount r /\
              VSSDDRespectsAt v nodes e.sub (k + e.subDelta)))) /\
      IsVSSDDPartition v nodes k elems
termination_by idx

/-- A concrete `VSSDD` respects a valid vtree `v`. -/
def IsVSSDDRespecting {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  v.IsValid /\ G.WellFormed /\ VSSDDRespectsAt v G.nodes G.root G.offset

/-- `VSSDDRespectsAt` is preserved under appending vertices after index `idx`. -/
theorem VSSDDRespectsAt.append_prefix {n : Nat} {v : Vtree n} {l1 l2 : List VSSDDNode}
    {idx k : Nat} (hi : idx < l1.length) (h : VSSDDRespectsAt v l1 idx k) :
    VSSDDRespectsAt v (l1 ++ l2) idx k := by
  induction idx using Nat.strong_induction_on generalizing k with
  | h idx ih =>
    rw [VSSDDRespectsAt] at h; rw [VSSDDRespectsAt, List.getElem?_append_left hi]
    cases hnd : l1[idx]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      cases nd with
      | const _ | lit _ => exact h
      | decomp elems =>
        cases h with | intro l hl => cases hl with | intro r hr =>
        have hkid := hr.1; have helems := hr.2.1; have hpart := hr.2.2
        refine Exists.intro l (Exists.intro r (And.intro hkid (And.intro ?_ ?_)))
        . intro e he
          cases helems e he with | intro hp h1 => cases h1 with | intro hs hps =>
          refine Exists.intro hp (Exists.intro hs (And.intro ?_ ?_))
          . rcases hps.1 with hbc | hnc
            . cases hbc with | intro b hb =>
              exact Or.inl (Exists.intro b (by rw [List.getElem?_append_left (Nat.lt_trans hp hi)]; exact hb))
            . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1 (ih e.prime hp (Nat.lt_trans hp hi) hnc.2.2)))
          . rcases hps.2 with hbc | hnc
            . cases hbc with | intro b hb =>
              exact Or.inl (Exists.intro b (by rw [List.getElem?_append_left (Nat.lt_trans hs hi)]; exact hb))
            . exact Or.inr (And.intro hnc.1 (And.intro hnc.2.1 (ih e.sub hs (Nat.lt_trans hs hi) hnc.2.2)))
        . refine And.intro ?_ (And.intro ?_ ?_)
          . intro e he
            cases hpart.1 e he with | intro x hx =>
            cases helems e he with | intro hp _ =>
            exact Exists.intro x (by
              rw [evalVSSDDAt_append_prefix v l1 l2 x e.prime (k + e.primeDelta) (Nat.lt_trans hp hi)]; exact hx)
          . intro a b hab x
            cases helems elems[a] (List.getElem_mem a.isLt) with | intro hpa _ =>
            cases helems elems[b] (List.getElem_mem b.isLt) with | intro hpb _ =>
            rw [evalVSSDDAt_append_prefix v l1 l2 x elems[a].prime (k + elems[a].primeDelta) (Nat.lt_trans hpa hi),
              evalVSSDDAt_append_prefix v l1 l2 x elems[b].prime (k + elems[b].primeDelta) (Nat.lt_trans hpb hi)]
            exact hpart.2.1 a b hab x
          . intro x
            cases hpart.2.2 x with | intro e he =>
            cases helems e he.1 with | intro hp _ =>
            exact Exists.intro e (And.intro he.1 (by
              rw [evalVSSDDAt_append_prefix v l1 l2 x e.prime (k + e.primeDelta) (Nat.lt_trans hp hi)]; exact he.2))

/-- Every vertex satisfying `VSSDDRespectsAt v nodes idx k` at `ID^{-1}(k) = some u` semantically
depends only on `u.vars`. -/
theorem VSSDDRespectsAt.dependsOnlyOn {n : Nat} {v u : Vtree n} {nodes : List VSSDDNode}
    {idx k : Nat} (h : VSSDDRespectsAt v nodes idx k) (hu : vtreeNodeAtId v k = some u) :
    DependsOnlyOn (fun x => evalVSSDDAt v nodes x idx k) u.vars := by
  induction idx using Nat.strong_induction_on generalizing u k with
  | h idx ih =>
    rw [VSSDDRespectsAt] at h
    cases hnd : nodes[idx]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      cases nd with
      | const _ => intro x y _; dsimp only; rw [evalVSSDDAt_const _ _ _ hnd, evalVSSDDAt_const _ _ _ hnd]
      | lit _ =>
        cases h with | intro var hvar =>
        rw [hu] at hvar; simp only [Option.some.injEq] at hvar; subst hvar
        intro x y hagree; dsimp only
        rw [evalVSSDDAt_lit _ _ _ hnd hu, evalVSSDDAt_lit _ _ _ hnd hu, hagree var (Finset.mem_singleton_self var)]
      | decomp elems =>
        cases h with | intro l hl => cases hl with | intro r hr =>
        have hkid := hr.1; have helems := hr.2.1
        rw [hu] at hkid; simp only [Option.some.injEq] at hkid; subst hkid
        have hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := fun e he => by
          cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
        intro x y hagree; dsimp only
        rw [evalVSSDDAt_decomp hnd hlt, evalVSSDDAt_decomp hnd hlt]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
        have hstep : forall e, Membership.mem elems e ->
            evalVSSDDAt v nodes x e.prime (k + e.primeDelta) =
              evalVSSDDAt v nodes y e.prime (k + e.primeDelta) /\
            evalVSSDDAt v nodes x e.sub (k + e.subDelta) =
              evalVSSDDAt v nodes y e.sub (k + e.subDelta) := fun e he => by
          cases helems e he with | intro hp h1 => cases h1 with | intro hs hps =>
          constructor
          . rcases hps.1 with hbc | hnc
            . cases hbc with | intro b hb => rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            . have hld := vtreeNodeAtId_left_desc hu hnc.1 hnc.2.1
              cases (vtreeNodeAtId_isSome_iff l e.primeDelta).2 (And.intro hnc.1 hnc.2.1) with
              | intro up hup =>
                rw [hup] at hld
                have hsubL : up.vars <= (Vtree.node l r).vars :=
                  Finset.Subset.trans (vtreeNodeAtId_subtree hup).vars_subset Finset.subset_union_left
                exact ih e.prime hp hnc.2.2 hld x y (fun w hw => hagree w (hsubL hw))
          . rcases hps.2 with hbc | hnc
            . cases hbc with | intro b hb => rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
            . have hrd := vtreeNodeAtId_right_desc hu hnc.1 hnc.2.1
              have hrbd : 1 <= e.subDelta - vtreeNodeCount l /\
                  e.subDelta - vtreeNodeCount l <= vtreeNodeCount r := by omega
              cases (vtreeNodeAtId_isSome_iff r (e.subDelta - vtreeNodeCount l)).2 hrbd with
              | intro us hus =>
                rw [hus] at hrd
                have hsubR : us.vars <= (Vtree.node l r).vars :=
                  Finset.Subset.trans (vtreeNodeAtId_subtree hus).vars_subset Finset.subset_union_right
                exact ih e.sub hs hnc.2.2 hrd x y (fun w hw => hagree w (hsubR hw))
        constructor
        . intro hex; cases hex with | intro e he =>
            have hst := hstep e he.1
            exact Exists.intro e (And.intro he.1 (And.intro (hst.1.symm.trans he.2.1) (hst.2.symm.trans he.2.2)))
        . intro hex; cases hex with | intro e he =>
            have hst := hstep e he.1
            exact Exists.intro e (And.intro he.1 (And.intro (hst.1.trans he.2.1) (hst.2.trans he.2.2)))

/-- **Fundamental Semantic Shift Invariance of VS-SDDs:** if `ID^{-1}(k) = u` and `ID^{-1}(l) = w`
are isomorphic subtrees of `v` with isomorphism permutation `pi`, then any vertex `idx` respecting
`v` at offset `k` also respects `v` at offset `l` and computes `eval(x, idx, k) = eval(x o pi, idx, l)`. -/
theorem vssdd_shift_invariance {n : Nat} {v u w : Vtree n} {nodes : List VSSDDNode}
    {idx k l : Nat} {pi : Equiv.Perm (Fin n)}
    (hk : vtreeNodeAtId v k = some u) (hl : vtreeNodeAtId v l = some w)
    (hiso : vtreeIsIso u w = true) (hperm : IsIsoPerm u w pi)
    (hresp : VSSDDRespectsAt v nodes idx k) :
    VSSDDRespectsAt v nodes idx l /\
    forall x : Fin n -> Bool,
      evalVSSDDAt v nodes x idx k = evalVSSDDAt v nodes (fun i => x (pi i)) idx l := by
  induction idx using Nat.strong_induction_on generalizing u w k l with
  | h idx ih =>
    rw [VSSDDRespectsAt] at hresp
    cases hnd : nodes[idx]? with
    | none => simp [hnd] at hresp
    | some nd =>
      simp only [hnd] at hresp
      cases nd with
      | const _ =>
        exact And.intro (by rw [VSSDDRespectsAt, hnd]; trivial) (fun _ => by
          rw [evalVSSDDAt_const _ _ _ hnd, evalVSSDDAt_const _ _ _ hnd])
      | lit _ =>
        cases hresp with | intro xi hxi =>
        rw [hk] at hxi; simp only [Option.some.injEq] at hxi; subst hxi
        cases w with
        | node _ _ => simp [vtreeIsIso] at hiso
        | leaf xj =>
          have hp := hperm 0 xi xj rfl rfl
          refine And.intro (by rw [VSSDDRespectsAt, hnd]; exact Exists.intro xj hl) (fun _ => ?_)
          rw [evalVSSDDAt_lit _ _ _ hnd hk, evalVSSDDAt_lit _ _ _ hnd hl, hp]
      | decomp elems =>
        cases hresp with | intro ul hul => cases hul with | intro ur hur =>
        have hku := hur.1; have helems := hur.2.1; have hpart := hur.2.2
        rw [hk] at hku; simp only [Option.some.injEq] at hku; subst hku
        cases w with
        | leaf _ => simp [vtreeIsIso] at hiso
        | node wl wr =>
          have hisoBoth := hiso
          simp only [vtreeIsIso, Bool.and_eq_true] at hiso
          have hcntL := vtreeIsIso_nodeCount hiso.1
          have hcntR := vtreeIsIso_nodeCount hiso.2
          have hstepChild : forall (c d : Nat), c < idx -> d < vtreeNodeCount (.node ul ur) ->
              VSSDDRespectsAt v nodes c (k + d) ->
              VSSDDRespectsAt v nodes c (l + d) /\
              forall x : Fin n -> Bool,
                evalVSSDDAt v nodes x c (k + d) = evalVSSDDAt v nodes (fun i => x (pi i)) c (l + d) :=
            fun c d hltC hd hrc => by
              have hltW : d < vtreeNodeCount (.node wl wr) := by
                simp only [vtreeNodeCount] at hd; simp only [vtreeNodeCount]; omega
              cases (vtreeSubtreeAtOffset_isSome_iff (.node ul ur) d).2 hd with
              | intro u' hu' =>
                cases vtreeSubtreeAtOffset_iso hisoBoth hu' with
                | intro w' hw' =>
                  have hkp : vtreeNodeAtId v (k + d) = some u' := by rw [vtreeNodeAtId_add hk hd]; exact hu'
                  have hlp : vtreeNodeAtId v (l + d) = some w' := by rw [vtreeNodeAtId_add hl hltW]; exact hw'.1
                  exact ih c hltC hkp hlp hw'.2 (isIsoPerm_desc hperm hu' hw'.1) hrc
          have hchild : forall e, Membership.mem elems e ->
              (exists (_hp : e.prime < idx) (_hs : e.sub < idx),
                ((exists b, nodes[e.prime]? = some (.const b)) \/
                  (1 <= e.primeDelta /\ e.primeDelta <= vtreeNodeCount wl /\
                    VSSDDRespectsAt v nodes e.prime (l + e.primeDelta))) /\
                ((exists b, nodes[e.sub]? = some (.const b)) \/
                  (vtreeNodeCount wl < e.subDelta /\
                    e.subDelta <= vtreeNodeCount wl + vtreeNodeCount wr /\
                    VSSDDRespectsAt v nodes e.sub (l + e.subDelta)))) /\
              (forall x : Fin n -> Bool,
                evalVSSDDAt v nodes x e.prime (k + e.primeDelta) =
                  evalVSSDDAt v nodes (fun i => x (pi i)) e.prime (l + e.primeDelta) /\
                evalVSSDDAt v nodes x e.sub (k + e.subDelta) =
                  evalVSSDDAt v nodes (fun i => x (pi i)) e.sub (l + e.subDelta)) := fun e he => by
            cases helems e he with | intro hp h1 => cases h1 with | intro hs hps =>
            have hP : ((exists b, nodes[e.prime]? = some (.const b)) \/
                (1 <= e.primeDelta /\ e.primeDelta <= vtreeNodeCount wl /\
                  VSSDDRespectsAt v nodes e.prime (l + e.primeDelta))) /\
                forall x, evalVSSDDAt v nodes x e.prime (k + e.primeDelta) =
                  evalVSSDDAt v nodes (fun i => x (pi i)) e.prime (l + e.primeDelta) := by
              rcases hps.1 with hbc | hnc
              . cases hbc with | intro b hb =>
                exact And.intro (Or.inl (Exists.intro b hb)) (fun _ => by
                  rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb])
              . have hst := hstepChild e.prime e.primeDelta hp
                  (by simp [vtreeNodeCount]; omega) hnc.2.2
                exact And.intro (Or.inr (And.intro hnc.1 (And.intro (by omega) hst.1))) hst.2
            have hS : ((exists b, nodes[e.sub]? = some (.const b)) \/
                (vtreeNodeCount wl < e.subDelta /\ e.subDelta <= vtreeNodeCount wl + vtreeNodeCount wr /\
                  VSSDDRespectsAt v nodes e.sub (l + e.subDelta))) /\
                forall x, evalVSSDDAt v nodes x e.sub (k + e.subDelta) =
                  evalVSSDDAt v nodes (fun i => x (pi i)) e.sub (l + e.subDelta) := by
              rcases hps.2 with hbc | hnc
              . cases hbc with | intro b hb =>
                exact And.intro (Or.inl (Exists.intro b hb)) (fun _ => by
                  rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb])
              . have hst := hstepChild e.sub e.subDelta hs
                  (by simp [vtreeNodeCount]; omega) hnc.2.2
                exact And.intro (Or.inr (And.intro (by omega) (And.intro (by omega) hst.1))) hst.2
            exact And.intro (Exists.intro hp (Exists.intro hs (And.intro hP.1 hS.1)))
              (fun x => And.intro (hP.2 x) (hS.2 x))
          have hpartL : IsVSSDDPartition v nodes l elems := by
            refine And.intro ?_ (And.intro ?_ ?_)
            . intro e he; cases hpart.1 e he with | intro x hx =>
              exact Exists.intro (fun i => x (pi i)) (by rw [<- ((hchild e he).2 x).1]; exact hx)
            . intro a b hab y hboth
              let x : Fin n -> Bool := fun i => y (pi.symm i)
              have hxEq : (fun i => x (pi i)) = y := by funext i; simp [x]
              have ha := ((hchild elems[a] (List.getElem_mem a.isLt)).2 x).1
              have hb := ((hchild elems[b] (List.getElem_mem b.isLt)).2 x).1
              rw [hxEq] at ha hb
              exact hpart.2.1 a b hab x (And.intro (ha.trans hboth.1) (hb.trans hboth.2))
            . intro y
              let x : Fin n -> Bool := fun i => y (pi.symm i)
              have hxEq : (fun i => x (pi i)) = y := by funext i; simp [x]
              cases hpart.2.2 x with | intro e he =>
              have hev := ((hchild e he.1).2 x).1; rw [hxEq] at hev
              exact Exists.intro e (And.intro he.1 (hev.symm.trans he.2))
          have hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := fun e he => by
            cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
          refine And.intro ?_ (fun x => ?_)
          . rw [VSSDDRespectsAt, hnd]
            exact Exists.intro wl (Exists.intro wr (And.intro hl (And.intro (fun e he => (hchild e he).1) hpartL)))
          . rw [evalVSSDDAt_decomp hnd hlt, evalVSSDDAt_decomp hnd hlt]
            apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
            constructor
            . intro hex; cases hex with | intro e he =>
                have hc := (hchild e he.1).2 x
                exact Exists.intro e (And.intro he.1 (And.intro (hc.1.symm.trans he.2.1) (hc.2.symm.trans he.2.2)))
            . intro hex; cases hex with | intro e he =>
                have hc := (hchild e he.1).2 x
                exact Exists.intro e (And.intro he.1 (And.intro (hc.1.trans he.2.1) (hc.2.trans he.2.2)))

/-- Reachability of `(idx, k)` from the root `(G.root, G.offset)` along non-constant edges. -/
inductive ReachableAt (G : VSSDD) : Nat -> Nat -> Prop where
  | root : ReachableAt G G.root G.offset
  | prime {idx k : Nat} {elems : List VSSDDElem} {e : VSSDDElem} :
      ReachableAt G idx k -> G.nodes[idx]? = some (.decomp elems) ->
      Membership.mem elems e -> IsNonConstNode G.nodes e.prime ->
      ReachableAt G e.prime (k + e.primeDelta)
  | sub {idx k : Nat} {elems : List VSSDDElem} {e : VSSDDElem} :
      ReachableAt G idx k -> G.nodes[idx]? = some (.decomp elems) ->
      Membership.mem elems e -> IsNonConstNode G.nodes e.sub ->
      ReachableAt G e.sub (k + e.subDelta)

/-- Every reachable `(idx, k)` in a vtree-respecting `VSSDD` satisfies `VSSDDRespectsAt`. -/
theorem ReachableAt.respectsAt {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) {idx k : Nat} (hr : ReachableAt G idx k) :
    VSSDDRespectsAt v G.nodes idx k := by
  induction hr with
  | root => exact hresp.2.2
  | prime _ hnd he hnc ih =>
    rw [VSSDDRespectsAt, hnd] at ih
    cases ih with | intro _ h1 => cases h1 with | intro _ h2 =>
    cases h2.2.1 _ he with | intro _ h3 => cases h3 with | intro _ hps =>
    rcases hps.1 with hbc | hres
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . exact hres.2.2
  | sub _ hnd he hnc ih =>
    rw [VSSDDRespectsAt, hnd] at ih
    cases ih with | intro _ h1 => cases h1 with | intro _ h2 =>
    cases h2.2.1 _ he with | intro _ h3 => cases h3 with | intro _ hps =>
    rcases hps.2 with hbc | hres
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . exact hres.2.2

/-- **Identical Vtree Rule (Section 5.2):** whenever a non-constant vertex `idx` is reached at two
offsets `k1` and `k2`, their vtree subtrees `ID^{-1}(k1)` and `ID^{-1}(k2)` are isomorphic. -/
def IdenticalVtreeRule {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  forall (idx k1 k2 : Nat),
    ReachableAt G idx k1 -> ReachableAt G idx k2 -> IsNonConstNode G.nodes idx ->
    exists u1 u2 : Vtree n,
      vtreeNodeAtId v k1 = some u1 /\ vtreeNodeAtId v k2 = some u2 /\ vtreeIsIso u1 u2 = true

/-- **Compression (Definition 7):** at every reachable decomposition `(idx, k)`, all subs are
pairwise semantically distinct. -/
def IsCompressedVSSDD {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  forall (idx k : Nat) (elems : List VSSDDElem),
    ReachableAt G idx k -> G.nodes[idx]? = some (.decomp elems) ->
    forall a b : Fin elems.length, a.val < b.val ->
      exists x : Fin n -> Bool,
        Ne (evalVSSDDAt v G.nodes x elems[a].sub (k + elems[a].subDelta))
           (evalVSSDDAt v G.nodes x elems[b].sub (k + elems[b].subDelta))

/-- **Trimming (Definition 7):** at every reachable decomposition `(idx, k)`, there are at least
two elements and at least one sub is semantically non-constant. -/
def IsTrimmedVSSDD {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  forall (idx k : Nat) (elems : List VSSDDElem),
    ReachableAt G idx k -> G.nodes[idx]? = some (.decomp elems) ->
    2 <= elems.length /\
    exists e, Membership.mem elems e /\
      exists x y : Fin n -> Bool,
        Ne (evalVSSDDAt v G.nodes x e.sub (k + e.subDelta))
           (evalVSSDDAt v G.nodes y e.sub (k + e.subDelta))

/-- **Light Trimming (Definition 7):** no reachable decomposition has form `{(T, T)}` or `{(T, bot)}`. -/
def IsLightlyTrimmedVSSDD {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  forall (idx k : Nat) (elems : List VSSDDElem),
    ReachableAt G idx k -> G.nodes[idx]? = some (.decomp elems) ->
    2 <= elems.length \/
    (elems.length = 1 /\
      exists e, Membership.mem elems e /\
        exists x y : Fin n -> Bool,
          Ne (evalVSSDDAt v G.nodes x e.sub (k + e.subDelta))
             (evalVSSDDAt v G.nodes y e.sub (k + e.subDelta)))

/-- Recursive normalization predicate `IsNormalizedVSSDDAt v nodes idx k` (Definition 7). -/
def IsNormalizedVSSDDAt {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (idx : Nat) (k : Nat) : Prop :=
  match nodes[idx]? with
  | none => False
  | some (.const _) => True
  | some (.lit _) => exists var : Fin n, vtreeNodeAtId v k = some (.leaf var)
  | some (.decomp elems) =>
    exists l r : Vtree n,
      vtreeNodeAtId v k = some (.node l r) /\
      (forall e, Membership.mem elems e ->
        exists (_hp : e.prime < idx) (_hs : e.sub < idx),
          ((exists b, nodes[e.prime]? = some (.const b)) \/
            (e.primeDelta = 1 /\ IsNormalizedVSSDDAt v nodes e.prime (k + 1))) /\
          ((exists b, nodes[e.sub]? = some (.const b)) \/
            (e.subDelta = 1 + vtreeNodeCount l /\
              IsNormalizedVSSDDAt v nodes e.sub (k + (1 + vtreeNodeCount l))))) /\
      IsVSSDDPartition v nodes k elems
termination_by idx

/-- A concrete `VSSDD` is normalized for valid vtree `v`. -/
def IsNormalizedVSSDD {n : Nat} (v : Vtree n) (G : VSSDD) : Prop :=
  v.IsValid /\ G.WellFormed /\ IsNormalizedVSSDDAt v G.nodes G.root G.offset

/-- Every normalized VS-SDD vertex respects its vtree at the same offset. -/
theorem IsNormalizedVSSDDAt.respectsAt {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {idx k : Nat} (h : IsNormalizedVSSDDAt v nodes idx k) : VSSDDRespectsAt v nodes idx k := by
  induction idx using Nat.strong_induction_on generalizing k with
  | h idx ih =>
    rw [IsNormalizedVSSDDAt] at h; rw [VSSDDRespectsAt]
    cases hnd : nodes[idx]? with
    | none => simp [hnd] at h
    | some nd =>
      simp only [hnd] at h
      cases nd with
      | const _ | lit _ => exact h
      | decomp elems =>
        cases h with | intro l hl => cases hl with | intro r hr =>
        refine Exists.intro l (Exists.intro r (And.intro hr.1 (And.intro ?_ hr.2.2)))
        intro e he
        cases hr.2.1 e he with | intro hp h1 => cases h1 with | intro hs hps =>
        refine Exists.intro hp (Exists.intro hs (And.intro ?_ ?_))
        . rcases hps.1 with hbc | hnp
          . exact Or.inl hbc
          . have hposL := vtreeNodeCount_pos l
            exact Or.inr (And.intro (by omega) (And.intro (by omega) (by rw [hnp.1]; exact ih e.prime hp hnp.2)))
        . rcases hps.2 with hbc | hns
          . exact Or.inl hbc
          . have hposR := vtreeNodeCount_pos r
            exact Or.inr (And.intro (by omega) (And.intro (by omega) (by rw [hns.1]; exact ih e.sub hs hns.2)))

/-- Every normalized `VSSDD` satisfies `IsVSSDDRespecting`. -/
theorem IsNormalizedVSSDD.isVSSDDRespecting {n : Nat} {v : Vtree n} {G : VSSDD}
    (h : IsNormalizedVSSDD v G) : IsVSSDDRespecting v G :=
  And.intro h.1 (And.intro h.2.1 h.2.2.respectsAt)

end VSSDDModel

/-! ## Section 3: Lemma 9, Lemma 10, Theorem 11 (`[NDN20-E4]`), and Theorem 6 -/

section CanonicityAndSharing

/-- **Definition 8 (Essential Vtree Dependence):** non-trivial Boolean function `f` essentially
depends on vtree node `w` of `v` iff `w.Subtree v`, `essVars f <= w.vars`, and `w` is deepest. -/
def EssentiallyDependsOnVtree {n : Nat} (v : Vtree n)
    (f : (Fin n -> Bool) -> Bool) (w : Vtree n) : Prop :=
  (essVars f).Nonempty /\ w.Subtree v /\ essVars f <= w.vars /\
  forall u : Vtree n, u.Subtree v -> essVars f <= u.vars -> w.Subtree u

/-- **Lemma 9 (Unique Essential Vtree Node):** every non-trivial Boolean function `f` over a valid
vtree `v` essentially depends on a unique vtree node, namely `v.lowestCover (essVars f)`. -/
theorem lemma9_unique_essential_vtree {n : Nat} {v : Vtree n} (hv : v.IsValid)
    {f : (Fin n -> Bool) -> Bool} (hne : (essVars f).Nonempty) (hsub : essVars f <= v.vars) :
    EssentiallyDependsOnVtree v f (v.lowestCover (essVars f)) /\
    forall w : Vtree n, EssentiallyDependsOnVtree v f w -> w = v.lowestCover (essVars f) := by
  have hspec := v.lowestCover_spec hv (essVars f) hne hsub
  refine And.intro (And.intro hne (And.intro hspec.1 (And.intro hspec.2.1 fun u hu hcov =>
    (hspec.2.2.2 u hu).1 hcov))) (fun w hw => ?_)
  have h1 := (hspec.2.2.2 w hw.2.1).1 hw.2.2.1
  have h2 := hw.2.2.2 _ hspec.1 hspec.2.1
  exact eq_of_subtree_of_nodeCount_eq h2 (Nat.le_antisymm (subtree_nodeCount_le h2) (subtree_nodeCount_le h1))

/-- Fundamental VS-SDD partition cofactor lemma: whenever prime `e` holds at `a`, the `X`-cofactor
at `a` equals the corresponding sub identically. -/
theorem vssdd_partition_cofactor_eq_sub {n : Nat} {v : Vtree n} {nodes : List VSSDDNode}
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) {idx k : Nat} {elems : List VSSDDElem}
    (hnd : nodes[idx]? = some (.decomp elems))
    (hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx)
    (hdepP : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) X)
    (hdepS : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) Y)
    (hpart : IsVSSDDPartition v nodes k elems)
    {e : VSSDDElem} (he : Membership.mem elems e) {a : Fin n -> Bool}
    (hpa : evalVSSDDAt v nodes a e.prime (k + e.primeDelta) = true) :
    cofactorOn X (fun x => evalVSSDDAt v nodes x idx k) a =
      fun y => evalVSSDDAt v nodes y e.sub (k + e.subDelta) := by
  funext y
  change evalVSSDDAt v nodes (spliceAssign X a y) idx k = evalVSSDDAt v nodes y e.sub (k + e.subDelta)
  rw [evalVSSDDAt_decomp hnd hlt]; apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  . intro hex; cases hex with | intro e' he' =>
      have hp' := he'.2.1; have hs' := he'.2.2
      rw [dependsOnlyOn_splice_left (hdepP e' he'.1) a y] at hp'
      rw [dependsOnlyOn_splice_right hdisj (hdepS e' he'.1) a y] at hs'
      cases List.getElem_of_mem he with | intro i1 hi1 =>
      cases hi1 with | intro hi1lt hi1eq =>
      cases List.getElem_of_mem he'.1 with | intro i2 hi2 =>
      cases hi2 with | intro hi2lt hi2eq =>
      subst hi1eq; subst hi2eq
      have heqIdx : i1 = i2 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
        . exact hpart.2.1 (Fin.mk i1 hi1lt) (Fin.mk i2 hi2lt) hlt' a (And.intro hpa hp')
        . exact hpart.2.1 (Fin.mk i2 hi2lt) (Fin.mk i1 hi1lt) hgt' a (And.intro hp' hpa)
      subst heqIdx; exact hs'
  . intro hsy
    exact Exists.intro e (And.intro he (And.intro
      (by rw [dependsOnlyOn_splice_left (hdepP e he) a y]; exact hpa)
      (by rw [dependsOnlyOn_splice_right hdisj (hdepS e he) a y]; exact hsy)))

/-- In a compressed VS-SDD partition, prime `e` holds at `a` iff the `X`-cofactor equals `e.sub`. -/
theorem vssdd_compressed_partition_prime_iff_cofactor {n : Nat} {v : Vtree n}
    {nodes : List VSSDDNode} {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {idx k : Nat} {elems : List VSSDDElem} (hnd : nodes[idx]? = some (.decomp elems))
    (hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx)
    (hdepP : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) X)
    (hdepS : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) Y)
    (hpart : IsVSSDDPartition v nodes k elems)
    (hcomp : forall a b : Fin elems.length, a.val < b.val ->
      exists x, Ne (evalVSSDDAt v nodes x elems[a].sub (k + elems[a].subDelta))
                   (evalVSSDDAt v nodes x elems[b].sub (k + elems[b].subDelta)))
    {e : VSSDDElem} (he : Membership.mem elems e) (a : Fin n -> Bool) :
    evalVSSDDAt v nodes a e.prime (k + e.primeDelta) = true <->
      cofactorOn X (fun x => evalVSSDDAt v nodes x idx k) a =
        fun y => evalVSSDDAt v nodes y e.sub (k + e.subDelta) := by
  refine Iff.intro (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart he) (fun hcof => ?_)
  cases hpart.2.2 a with | intro e' he' =>
  have hsubEq : (fun y => evalVSSDDAt v nodes y e.sub (k + e.subDelta)) =
      (fun y => evalVSSDDAt v nodes y e'.sub (k + e'.subDelta)) :=
    hcof.symm.trans (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart he'.1 he'.2)
  cases List.getElem_of_mem he with | intro i1 hi1 => cases hi1 with | intro hi1lt hi1eq =>
  cases List.getElem_of_mem he'.1 with | intro i2 hi2 => cases hi2 with | intro hi2lt hi2eq =>
  subst hi1eq; subst hi2eq
  have heqIdx : i1 = i2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    . cases hcomp (Fin.mk i1 hi1lt) (Fin.mk i2 hi2lt) hlt' with | intro y hy => exact hy (congrFun hsubEq y)
    . cases hcomp (Fin.mk i2 hi2lt) (Fin.mk i1 hi1lt) hgt' with | intro y hy => exact hy (congrFun hsubEq.symm y)
  subst heqIdx; exact he'.2

/-- Exact size formula for compressed VS-SDD partitions. -/
theorem vssdd_compressed_partition_size_eq_cofactors {n : Nat} {v : Vtree n}
    {nodes : List VSSDDNode} {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {idx k : Nat} {elems : List VSSDDElem} (hnd : nodes[idx]? = some (.decomp elems))
    (hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx)
    (hdepP : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) X)
    (hdepS : forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) Y)
    (hpart : IsVSSDDPartition v nodes k elems)
    (hcomp : forall a b : Fin elems.length, a.val < b.val ->
      exists x, Ne (evalVSSDDAt v nodes x elems[a].sub (k + elems[a].subDelta))
                   (evalVSSDDAt v nodes x elems[b].sub (k + elems[b].subDelta))) :
    elems.length = (Finset.univ.image (cofactorOn X (fun x => evalVSSDDAt v nodes x idx k))).card := by
  let subFn : Fin elems.length -> ((Fin n -> Bool) -> Bool) :=
    fun j y => evalVSSDDAt v nodes y elems[j].sub (k + elems[j].subDelta)
  have hinj : Function.Injective subFn := fun a b heq => Fin.ext (by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    . cases hcomp a b hlt' with | intro y hy => exact hy (congrFun heq y)
    . cases hcomp b a hgt' with | intro y hy => exact hy (congrFun heq.symm y))
  have himg : Finset.univ.image subFn =
      Finset.univ.image (cofactorOn X (fun x => evalVSSDDAt v nodes x idx k)) := by
    ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    . intro hex; cases hex with | intro j hj =>
        subst hj; cases hpart.1 elems[j] (List.getElem_mem j.isLt) with | intro a ha =>
        exact Exists.intro a
          (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem j.isLt) ha)
    . intro hex; cases hex with | intro a ha =>
        subst ha; cases hpart.2.2 a with | intro e he =>
        cases List.getElem_of_mem he.1 with | intro j hj => cases hj with | intro hjlt hjeq =>
        subst hjeq
        exact Exists.intro (Fin.mk j hjlt)
          ((vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdepP hdepS hpart (List.getElem_mem hjlt) he.2).symm)
  rw [<- himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Uniqueness of compressed VS-SDD partitions up to element permutation. -/
theorem vssdd_compressed_partition_unique {n : Nat} {v : Vtree n}
    {nodes1 nodes2 : List VSSDDNode} {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {i1 i2 k : Nat} {elems1 elems2 : List VSSDDElem}
    (hnd1 : nodes1[i1]? = some (.decomp elems1)) (hnd2 : nodes2[i2]? = some (.decomp elems2))
    (hlt1 : forall e, Membership.mem elems1 e -> e.prime < i1 /\ e.sub < i1)
    (hlt2 : forall e, Membership.mem elems2 e -> e.prime < i2 /\ e.sub < i2)
    (hdepP1 : forall e, Membership.mem elems1 e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes1 x e.prime (k + e.primeDelta)) X)
    (hdepS1 : forall e, Membership.mem elems1 e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes1 x e.sub (k + e.subDelta)) Y)
    (hdepP2 : forall e, Membership.mem elems2 e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes2 x e.prime (k + e.primeDelta)) X)
    (hdepS2 : forall e, Membership.mem elems2 e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes2 x e.sub (k + e.subDelta)) Y)
    (hpart1 : IsVSSDDPartition v nodes1 k elems1) (hpart2 : IsVSSDDPartition v nodes2 k elems2)
    (hcomp1 : forall a b : Fin elems1.length, a.val < b.val ->
      exists x, Ne (evalVSSDDAt v nodes1 x elems1[a].sub (k + elems1[a].subDelta))
                   (evalVSSDDAt v nodes1 x elems1[b].sub (k + elems1[b].subDelta)))
    (hcomp2 : forall a b : Fin elems2.length, a.val < b.val ->
      exists x, Ne (evalVSSDDAt v nodes2 x elems2[a].sub (k + elems2[a].subDelta))
                   (evalVSSDDAt v nodes2 x elems2[b].sub (k + elems2[b].subDelta)))
    (heval : forall x, evalVSSDDAt v nodes1 x i1 k = evalVSSDDAt v nodes2 x i2 k) :
    exists (hlen : elems1.length = elems2.length) (sigma : Equiv.Perm (Fin elems1.length)),
      forall j : Fin elems1.length,
        let e1 := elems1[j]
        let e2 := elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
        (forall x, evalVSSDDAt v nodes1 x e1.prime (k + e1.primeDelta) =
          evalVSSDDAt v nodes2 x e2.prime (k + e2.primeDelta)) /\
        (forall x, evalVSSDDAt v nodes1 x e1.sub (k + e1.subDelta) =
          evalVSSDDAt v nodes2 x e2.sub (k + e2.subDelta)) := by
  have hfEq : (fun x => evalVSSDDAt v nodes1 x i1 k) = (fun x => evalVSSDDAt v nodes2 x i2 k) := funext heval
  have hlen : elems1.length = elems2.length := by
    rw [vssdd_compressed_partition_size_eq_cofactors hdisj hnd1 hlt1 hdepP1 hdepS1 hpart1 hcomp1,
      vssdd_compressed_partition_size_eq_cofactors hdisj hnd2 hlt2 hdepP2 hdepS2 hpart2 hcomp2, hfEq]
  have hmatch : forall j : Fin elems1.length, exists m : Fin elems1.length,
      (fun y => evalVSSDDAt v nodes1 y elems1[j].sub (k + elems1[j].subDelta)) =
        (fun y => evalVSSDDAt v nodes2 y (elems2[m.val]'(Nat.lt_of_lt_of_eq m.isLt hlen)).sub
          (k + (elems2[m.val]'(Nat.lt_of_lt_of_eq m.isLt hlen)).subDelta)) := fun j => by
    cases hpart1.1 elems1[j] (List.getElem_mem j.isLt) with | intro a ha =>
    have hc1 := vssdd_partition_cofactor_eq_sub hdisj hnd1 hlt1 hdepP1 hdepS1 hpart1 (List.getElem_mem j.isLt) ha
    cases hpart2.2.2 a with | intro e2 he2 =>
    cases List.getElem_of_mem he2.1 with | intro m hm => cases hm with | intro hmlt hmeq =>
    subst hmeq
    have hc2 := vssdd_partition_cofactor_eq_sub hdisj hnd2 hlt2 hdepP2 hdepS2 hpart2 (List.getElem_mem hmlt) he2.2
    exact Exists.intro (Fin.mk m (Nat.lt_of_lt_of_eq hmlt hlen.symm)) (by
      change (fun y => evalVSSDDAt v nodes1 y elems1[j.val].sub (k + elems1[j.val].subDelta)) =
        fun y => evalVSSDDAt v nodes2 y elems2[m].sub (k + elems2[m].subDelta)
      rw [<- hc1, hfEq, hc2])
  choose f hf using hmatch
  have hinj : Function.Injective f := fun j1 j2 heq => Fin.ext (by
    by_contra hne
    have hsubEq : (fun y => evalVSSDDAt v nodes1 y elems1[j1].sub (k + elems1[j1].subDelta)) =
        (fun y => evalVSSDDAt v nodes1 y elems1[j2].sub (k + elems1[j2].subDelta)) := by rw [hf j1, hf j2, heq]
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    . cases hcomp1 j1 j2 hlt' with | intro y hy => exact hy (congrFun hsubEq y)
    . cases hcomp1 j2 j1 hgt' with | intro y hy => exact hy (congrFun hsubEq.symm y))
  let sigma : Equiv.Perm (Fin elems1.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  refine Exists.intro hlen (Exists.intro sigma (fun j => ?_))
  have hsubJ : (fun y => evalVSSDDAt v nodes1 y elems1[j.val].sub (k + elems1[j.val].subDelta)) =
      (fun y => evalVSSDDAt v nodes2 y (elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)).sub
        (k + (elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)).subDelta)) := hf j
  refine And.intro (fun a => Bool.eq_iff_iff.2 ?_) (fun y => congrFun hsubJ y)
  change evalVSSDDAt v nodes1 a elems1[j.val].prime (k + elems1[j.val].primeDelta) = true <->
    evalVSSDDAt v nodes2 a (elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)).prime
      (k + (elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)).primeDelta) = true
  rw [vssdd_compressed_partition_prime_iff_cofactor hdisj hnd1 hlt1 hdepP1 hdepS1 hpart1 hcomp1
      (List.getElem_mem j.isLt) a,
    vssdd_compressed_partition_prime_iff_cofactor hdisj hnd2 hlt2 hdepP2 hdepS2 hpart2 hcomp2
      (List.getElem_mem (Nat.lt_of_lt_of_eq (sigma j).isLt hlen)) a, hfEq, hsubJ]

/-- Extracting `DependsOnlyOn l.vars` and `DependsOnlyOn r.vars` for children of a decomposition. -/
theorem vssdd_decomp_children_dependsOnlyOn {n : Nat} {v l r : Vtree n} {nodes : List VSSDDNode}
    {idx k : Nat} {elems : List VSSDDElem}
    (hnd : nodes[idx]? = some (.decomp elems))
    (hk : vtreeNodeAtId v k = some (.node l r)) (hresp : VSSDDRespectsAt v nodes idx k) :
    (forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.prime (k + e.primeDelta)) l.vars) /\
    (forall e, Membership.mem elems e ->
      DependsOnlyOn (fun x => evalVSSDDAt v nodes x e.sub (k + e.subDelta)) r.vars) := by
  rw [VSSDDRespectsAt, hnd] at hresp
  cases hresp with | intro l' hl' => cases hl' with | intro r' hr' =>
  have hkid := hr'.1; rw [hk] at hkid; simp only [Option.some.injEq, Vtree.node.injEq] at hkid
  cases hkid.1; cases hkid.2
  constructor
  . intro e he x y hagree
    dsimp only
    cases hr'.2.1 e he with | intro _ h1 => cases h1 with | intro _ hps =>
    rcases hps.1 with hbc | hnc
    . cases hbc with | intro b hb => rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
    . have hld := vtreeNodeAtId_left_desc hk hnc.1 hnc.2.1
      cases (vtreeNodeAtId_isSome_iff l e.primeDelta).2 (And.intro hnc.1 hnc.2.1) with | intro up hup =>
      rw [hup] at hld
      exact hnc.2.2.dependsOnlyOn hld x y (fun w hw => hagree w ((vtreeNodeAtId_subtree hup).vars_subset hw))
  . intro e he x y hagree
    dsimp only
    cases hr'.2.1 e he with | intro _ h1 => cases h1 with | intro _ hps =>
    rcases hps.2 with hbc | hnc
    . cases hbc with | intro b hb => rw [evalVSSDDAt_const _ _ _ hb, evalVSSDDAt_const _ _ _ hb]
    . have hrd := vtreeNodeAtId_right_desc hk hnc.1 hnc.2.1
      cases (vtreeNodeAtId_isSome_iff r (e.subDelta - vtreeNodeCount l)).2 (by omega) with | intro us hus =>
      rw [hus] at hrd
      exact hnc.2.2.dependsOnlyOn hrd x y (fun w hw => hagree w ((vtreeNodeAtId_subtree hus).vars_subset hw))

/-- Key structural lemma for trimmed compressed VS-SDD decomposition vertices: essential variables
occur in both `l.vars` and `r.vars`, forcing `ID^{-1}(k) = v.lowestCover (essVars f)`. -/
theorem vssdd_trimmed_compressed_decomp_spec {n : Nat} {v : Vtree n} (hv : v.IsValid)
    {G : VSSDD} (hcomp : IsCompressedVSSDD v G) (htrim : IsTrimmedVSSDD v G)
    {idx k : Nat} {elems : List VSSDDElem}
    (hreach : ReachableAt G idx k) (hnd : G.nodes[idx]? = some (.decomp elems))
    (hresp : VSSDDRespectsAt v G.nodes idx k) :
    let f := fun x => evalVSSDDAt v G.nodes x idx k
    (essVars f).Nonempty /\ 2 <= (essVars f).card /\
    vtreeNodeAtId v k = some (v.lowestCover (essVars f)) := by
  have hresp' := hresp; rw [VSSDDRespectsAt, hnd] at hresp'
  cases hresp' with | intro l hl => cases hl with | intro r hr =>
  have hkid := hr.1; have helems := hr.2.1; have hpart := hr.2.2
  have hsub := vtreeNodeAtId_subtree hkid
  have hdisj := (hsub.isValid hv).2.2
  have hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := fun e he => by
    cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
  have hdeps := vssdd_decomp_children_dependsOnlyOn hnd hkid hresp
  have hessSub := essVars_subset_of_dependsOnlyOn (hresp.dependsOnlyOn hkid)
  have htr := htrim idx k elems hreach hnd
  have hR_ne : (Inter.inter (essVars (fun x => evalVSSDDAt v G.nodes x idx k)) r.vars).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hessSubL : essVars (fun x => evalVSSDDAt v G.nodes x idx k) <= l.vars := fun w hw => by
      rcases Finset.mem_union.1 (hessSub hw) with hwL | hwR
      . exact hwL
      . exfalso
        have hmem : Membership.mem (Inter.inter (essVars (fun x => evalVSSDDAt v G.nodes x idx k)) r.vars) w :=
          Finset.mem_inter.2 (And.intro hw hwR)
        simp [hempty] at hmem
    cases htr.2 with | intro eNC heNC =>
    cases heNC.2 with | intro y1 hy1 => cases hy1 with | intro y2 hyNC =>
    cases hpart.1 eNC heNC.1 with | intro a ha =>
    have hcof := vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart heNC.1 ha
    have heq := dependsOnlyOn_essVars (fun x => evalVSSDDAt v G.nodes x idx k)
      (spliceAssign l.vars a y1) (spliceAssign l.vars a y2) (fun w hw => by simp [spliceAssign, hessSubL hw])
    exact hyNC ((congrFun hcof y1).symm.trans (heq.trans (congrFun hcof y2)))
  have hL_ne : (Inter.inter (essVars (fun x => evalVSSDDAt v G.nodes x idx k)) l.vars).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hessSubR : essVars (fun x => evalVSSDDAt v G.nodes x idx k) <= r.vars := fun w hw => by
      rcases Finset.mem_union.1 (hessSub hw) with hwL | hwR
      . exfalso
        have hmem : Membership.mem (Inter.inter (essVars (fun x => evalVSSDDAt v G.nodes x idx k)) l.vars) w :=
          Finset.mem_inter.2 (And.intro hw hwL)
        simp [hempty] at hmem
      . exact hwR
    have h0Lt : 0 < elems.length := by have := htr.1; omega
    have h1Lt : 1 < elems.length := by have := htr.1; omega
    cases hpart.1 elems[0] (List.getElem_mem h0Lt) with | intro a0 ha0 =>
    cases hpart.1 elems[1] (List.getElem_mem h1Lt) with | intro a1 ha1 =>
    cases hcomp idx k elems hreach hnd (Fin.mk 0 h0Lt) (Fin.mk 1 h1Lt) Nat.zero_lt_one with | intro y hy =>
    have hc0 := congrFun
      (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart (List.getElem_mem h0Lt) ha0) y
    have hc1 := congrFun
      (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart (List.getElem_mem h1Lt) ha1) y
    have heq := dependsOnlyOn_essVars (fun x => evalVSSDDAt v G.nodes x idx k)
      (spliceAssign l.vars a0 y) (spliceAssign l.vars a1 y)
      (fun w hw => by simp [spliceAssign, Finset.disjoint_right.1 hdisj (hessSubR hw)])
    exact hy (hc0.symm.trans (heq.trans hc1))
  cases hL_ne with | intro wL hwL =>
  cases hR_ne with | intro wR hwR =>
  have hL := Finset.mem_inter.1 hwL; have hR := Finset.mem_inter.1 hwR
  have hneLR : Ne wL wR := fun heq => Finset.disjoint_left.1 hdisj hL.2 (by rw [heq]; exact hR.2)
  have hcard2 : 2 <= (essVars (fun x => evalVSSDDAt v G.nodes x idx k)).card := by
    have hpair : ({wL, wR} : Finset (Fin n)) <= essVars (fun x => evalVSSDDAt v G.nodes x idx k) :=
      fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        . exact hL.1
        . exact hR.1
    simpa [Finset.card_pair hneLR] using Finset.card_le_card hpair
  have hlow := Vtree.eq_lowestCover_of_split hv hsub (Exists.intro wL hL.1) hessSub
    (Exists.intro wL hwL) (Exists.intro wR hwR)
  exact And.intro (Exists.intro wL hL.1) (And.intro hcard2 (by rw [<- hlow]; exact hkid))

/-- Helper: a compressed, lightly trimmed decomposition vertex is never semantically constant. -/
theorem vssdd_lightlyTrimmed_compressed_decomp_nonconst {n : Nat} {v : Vtree n} (hv : v.IsValid)
    {G : VSSDD} (hcomp : IsCompressedVSSDD v G) (hlight : IsLightlyTrimmedVSSDD v G)
    {idx k : Nat} {elems : List VSSDDElem}
    (hreach : ReachableAt G idx k) (hnd : G.nodes[idx]? = some (.decomp elems))
    (hresp : VSSDDRespectsAt v G.nodes idx k) :
    Not (exists b : Bool, forall x : Fin n -> Bool, evalVSSDDAt v G.nodes x idx k = b) := by
  intro hconst; cases hconst with | intro b hb =>
  have hresp' := hresp; rw [VSSDDRespectsAt, hnd] at hresp'
  cases hresp' with | intro l hl => cases hl with | intro r hr =>
  have hkid := hr.1; have helems := hr.2.1; have hpart := hr.2.2
  have hdisj := ((vtreeNodeAtId_subtree hkid).isValid hv).2.2
  have hlt : forall e, Membership.mem elems e -> e.prime < idx /\ e.sub < idx := fun e he => by
    cases helems e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
  have hdeps := vssdd_decomp_children_dependsOnlyOn hnd hkid hresp
  rcases hlight idx k elems hreach hnd with hlen2 | hlen1
  . have h0Lt : 0 < elems.length := by omega
    have h1Lt : 1 < elems.length := by omega
    cases hpart.1 elems[0] (List.getElem_mem h0Lt) with | intro a0 ha0 =>
    cases hpart.1 elems[1] (List.getElem_mem h1Lt) with | intro a1 ha1 =>
    cases hcomp idx k elems hreach hnd (Fin.mk 0 h0Lt) (Fin.mk 1 h1Lt) Nat.zero_lt_one with | intro y hy =>
    have hc0 := congrFun
      (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart (List.getElem_mem h0Lt) ha0) y
    have hc1 := congrFun
      (vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart (List.getElem_mem h1Lt) ha1) y
    exact hy (hc0.symm.trans ((hb _).trans ((hb _).symm.trans hc1)))
  . cases hlen1.2 with | intro e0 he0 =>
    cases he0.2 with | intro y1 hy1 => cases hy1 with | intro y2 hyne =>
    cases hpart.1 e0 he0.1 with | intro a0 ha0 =>
    have hc0 := vssdd_partition_cofactor_eq_sub hdisj hnd hlt hdeps.1 hdeps.2 hpart he0.1 ha0
    exact hyne ((congrFun hc0 y1).symm.trans ((hb _).trans ((hb _).symm.trans (congrFun hc0 y2))))

/-- Helper: in any compressed, lightly trimmed VS-SDD, a reachable vertex is semantically constant
iff it is a `.const b` node. -/
private theorem vssdd_reachable_const_iff {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) (hcomp : IsCompressedVSSDD v G)
    (hlight : IsLightlyTrimmedVSSDD v G) {idx k : Nat} (hr : ReachableAt G idx k) (b : Bool) :
    (forall x : Fin n -> Bool, evalVSSDDAt v G.nodes x idx k = b) <->
      G.nodes[idx]? = some (.const b) := by
  refine Iff.intro (fun hb => ?_) (fun hnd x => evalVSSDDAt_const _ _ _ hnd)
  have hrv := hr.respectsAt hresp; have hrv' := hrv; rw [VSSDDRespectsAt] at hrv'
  cases hnd : G.nodes[idx]? with
  | none => simp [hnd] at hrv'
  | some nd =>
    simp only [hnd] at hrv'
    cases nd with
    | const b' =>
      have h0 := hb (fun _ => false); rw [evalVSSDDAt_const _ _ _ hnd] at h0; subst h0; rfl
    | lit pos =>
      cases hrv' with | intro var hvar =>
      have hsing := (essVars_singleton_iff_lit _ var).2 (Exists.intro pos fun _ => evalVSSDDAt_lit _ _ _ hnd hvar)
      have hemp := (essVars_empty_iff_const _).2 (Exists.intro b hb)
      rw [hsing] at hemp; exact absurd hemp (Finset.singleton_ne_empty var)
    | decomp elems =>
      exact absurd (Exists.intro b hb)
        (vssdd_lightlyTrimmed_compressed_decomp_nonconst hresp.1 hcomp hlight hr hnd hrv)

/-- Every trimmed VS-SDD is lightly trimmed. -/
theorem IsTrimmedVSSDD.isLightlyTrimmed {n : Nat} {v : Vtree n} {G : VSSDD}
    (ht : IsTrimmedVSSDD v G) : IsLightlyTrimmedVSSDD v G :=
  fun idx k elems hr hnd => Or.inl (ht idx k elems hr hnd).1

/-- **Lemma 10 (Offset Determination for Compressed, Trimmed VS-SDDs):** for a compressed, trimmed
VS-SDD `G` respecting valid `v`: constant `false`/`true` roots are `.const false`/`.const true`,
and every non-trivial function has `ID^{-1}(G.offset) = v.lowestCover (essVars f)`. -/
theorem lemma10_trimmed_compressed_vssdd_offset {n : Nat} {v : Vtree n} {G : VSSDD}
    (hresp : IsVSSDDRespecting v G) (hcomp : IsCompressedVSSDD v G) (htrim : IsTrimmedVSSDD v G) :
    ((forall x, evalVSSDD v G x = false) -> G.nodes[G.root]? = some (.const false)) /\
    ((forall x, evalVSSDD v G x = true) -> G.nodes[G.root]? = some (.const true)) /\
    ((essVars (evalVSSDD v G)).Nonempty ->
      vtreeNodeAtId v G.offset = some (v.lowestCover (essVars (evalVSSDD v G)))) := by
  refine And.intro
    ((vssdd_reachable_const_iff hresp hcomp htrim.isLightlyTrimmed ReachableAt.root false).1)
    (And.intro ((vssdd_reachable_const_iff hresp hcomp htrim.isLightlyTrimmed ReachableAt.root true).1)
      (fun hne => ?_))
  have hr' := hresp.2.2; rw [VSSDDRespectsAt] at hr'
  cases hnd : G.nodes[G.root]? with
  | none => simp [hnd] at hr'
  | some nd =>
    simp only [hnd] at hr'
    cases nd with
    | const b =>
      have hemp : essVars (evalVSSDD v G) = {} :=
        (essVars_empty_iff_const (evalVSSDD v G)).2 (Exists.intro b fun _ => evalVSSDDAt_const _ _ _ hnd)
      cases hne with | intro w hw => simp [hemp] at hw
    | lit pos =>
      cases hr' with | intro var hvar =>
      have hsing : essVars (evalVSSDD v G) = {var} :=
        (essVars_singleton_iff_lit _ var).2 (Exists.intro pos fun _ => evalVSSDDAt_lit _ _ _ hnd hvar)
      have hleafSub := vtreeNodeAtId_subtree hvar
      have hspec := v.lowestCover_spec hresp.1 {var} (Finset.singleton_nonempty var)
        (by simpa [Vtree.vars] using hleafSub.vars_subset)
      have h1 := (hspec.2.2.2 (.leaf var) hleafSub).1 (by simp [Vtree.vars])
      simp [Vtree.Subtree] at h1
      rw [hsing, h1]; exact hvar
    | decomp elems =>
      exact (vssdd_trimmed_compressed_decomp_spec hresp.1 hcomp htrim ReachableAt.root hnd hresp.2.2).2.2

/-- Canonical recursive structural isomorphism between VS-SDD vertices `i1` in `G1` and `i2` in
`G2`, matching node kinds, element permutation, and relative offsets on non-constant children. -/
def VSSDDCanonicalEquiv (G1 G2 : VSSDD) (i1 i2 : Nat) : Prop :=
  match G1.nodes[i1]?, G2.nodes[i2]? with
  | some (.const b1), some (.const b2) => b1 = b2
  | some (.lit p1), some (.lit p2) => p1 = p2
  | some (.decomp elems1), some (.decomp elems2) =>
    exists (hlen : elems1.length = elems2.length) (sigma : Equiv.Perm (Fin elems1.length)),
      forall j : Fin elems1.length,
        let e1 := elems1[j]
        let e2 := elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
        exists (_hp : e1.prime < i1) (_hs : e1.sub < i1),
          (IsNonConstNode G1.nodes e1.prime -> e1.primeDelta = e2.primeDelta) /\
          (IsNonConstNode G1.nodes e1.sub -> e1.subDelta = e2.subDelta) /\
          VSSDDCanonicalEquiv G1 G2 e1.prime e2.prime /\
          VSSDDCanonicalEquiv G1 G2 e1.sub e2.sub
  | _, _ => False
termination_by i1

/-- Helper: if `VSSDDCanonicalEquiv G1 G2 c1 c2` and `G1.nodes[c1]? = some (.const b)`, then
`G2.nodes[c2]? = some (.const b)`. -/
private theorem vssddCanonicalEquiv_const_left {G1 G2 : VSSDD} {c1 c2 : Nat} {b : Bool}
    (heq : VSSDDCanonicalEquiv G1 G2 c1 c2) (hc1 : G1.nodes[c1]? = some (.const b)) :
    G2.nodes[c2]? = some (.const b) := by
  rw [VSSDDCanonicalEquiv, hc1] at heq
  cases hc2 : G2.nodes[c2]? with
  | none => simp [hc2] at heq
  | some nd =>
    simp only [hc2] at heq; cases nd <;> try exact False.elim heq
    subst heq; rfl

/-- Soundness of `VSSDDCanonicalEquiv`: canonically isomorphic vertices evaluate identically at the
same preorder offset `k`. -/
theorem vssddCanonicalEquiv_eval {n : Nat} {v : Vtree n} {G1 G2 : VSSDD} (hwf2 : G2.WellFormed)
    {i1 i2 k : Nat} (heq : VSSDDCanonicalEquiv G1 G2 i1 i2) :
    forall x : Fin n -> Bool, evalVSSDDAt v G1.nodes x i1 k = evalVSSDDAt v G2.nodes x i2 k := by
  induction i1 using Nat.strong_induction_on generalizing i2 k with
  | h i1 ih =>
    rw [VSSDDCanonicalEquiv] at heq
    cases h1 : G1.nodes[i1]? with
    | none => simp [h1] at heq
    | some nd1 =>
      cases h2 : G2.nodes[i2]? with
      | none => simp [h1, h2] at heq
      | some nd2 =>
        simp only [h1, h2] at heq
        cases nd1 <;> cases nd2 <;> try exact False.elim heq
        . subst heq; intro _; rw [evalVSSDDAt_const _ _ _ h1, evalVSSDDAt_const _ _ _ h2]
        . subst heq; intro _; rw [evalVSSDDAt, evalVSSDDAt, h1, h2]
        . rename_i elems1 elems2
          cases heq with | intro hlen hsig => cases hsig with | intro sigma hrec =>
          have hlt1 : forall e, Membership.mem elems1 e -> e.prime < i1 /\ e.sub < i1 := fun e he => by
            cases List.getElem_of_mem he with | intro j hj => cases hj with | intro hjlt hjeq =>
            subst hjeq
            cases hrec (Fin.mk j hjlt) with | intro hp h' => cases h' with | intro hs _ => exact And.intro hp hs
          have hlt2 := hwf2.2 i2 elems2 h2
          have hstepC : forall (c1 c2 d1 d2 : Nat), c1 < i1 ->
              (IsNonConstNode G1.nodes c1 -> d1 = d2) -> VSSDDCanonicalEquiv G1 G2 c1 c2 ->
              forall x, evalVSSDDAt v G1.nodes x c1 (k + d1) = evalVSSDDAt v G2.nodes x c2 (k + d2) :=
            fun c1 c2 d1 d2 hltC hd hcan x => by
              by_cases hconst : exists b, G1.nodes[c1]? = some (.const b)
              . cases hconst with | intro b hc1 =>
                rw [evalVSSDDAt_const _ _ _ hc1, evalVSSDDAt_const _ _ _ (vssddCanonicalEquiv_const_left hcan hc1)]
              . have hnc : IsNonConstNode G1.nodes c1 := fun b hc1 => hconst (Exists.intro b hc1)
                rw [hd hnc]; exact ih c1 hltC hcan x
          intro x
          rw [evalVSSDDAt_decomp h1 hlt1, evalVSSDDAt_decomp h2 hlt2]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
          constructor
          . intro hex; cases hex with | intro e1 he1 =>
            cases List.getElem_of_mem he1.1 with | intro j hj => cases hj with | intro hjlt hjeq =>
            subst hjeq
            cases hrec (Fin.mk j hjlt) with | intro hp h' => cases h' with | intro hs hrest =>
            let e2 := elems2[(sigma (Fin.mk j hjlt)).val]'(Nat.lt_of_lt_of_eq (sigma (Fin.mk j hjlt)).isLt hlen)
            have hP := hstepC _ e2.prime _ e2.primeDelta hp hrest.1 hrest.2.2.1 x
            have hS := hstepC _ e2.sub _ e2.subDelta hs hrest.2.1 hrest.2.2.2 x
            exact Exists.intro e2 (And.intro (List.getElem_mem _)
              (And.intro (hP.symm.trans he1.2.1) (hS.symm.trans he1.2.2)))
          . intro hex; cases hex with | intro e2 he2 =>
            cases List.getElem_of_mem he2.1 with | intro m hm => cases hm with | intro hmlt hmeq =>
            subst hmeq
            let j := sigma.symm (Fin.mk m (Nat.lt_of_lt_of_eq hmlt hlen.symm))
            cases hrec j with | intro hp h' => cases h' with | intro hs hrest =>
            have he2Eq : elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen) = elems2[m]'hmlt := by
              congr 1; simp [j]
            have hP := hstepC _ _ _ _ hp hrest.1 hrest.2.2.1 x
            have hS := hstepC _ _ _ _ hs hrest.2.1 hrest.2.2.2 x
            rw [he2Eq] at hP hS
            exact Exists.intro elems1[j] (And.intro (List.getElem_mem j.isLt)
              (And.intro (hP.trans he2.2.1) (hS.trans he2.2.2)))

/-- Helper factoring constant/non-constant child matching in Theorem 11 Part A. -/
private theorem vssdd_trimmed_child_match {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hc1 : IsCompressedVSSDD v G1) (hc2 : IsCompressedVSSDD v G2)
    (ht1 : IsTrimmedVSSDD v G1) (ht2 : IsTrimmedVSSDD v G2)
    {c1 c2 d1 d2 k1 : Nat}
    (hreach1 : IsNonConstNode G1.nodes c1 -> ReachableAt G1 c1 (k1 + d1))
    (hreach2 : IsNonConstNode G2.nodes c2 -> ReachableAt G2 c2 (k1 + d2))
    (hih : ReachableAt G1 c1 (k1 + d1) -> ReachableAt G2 c2 (k1 + d2) ->
      VSSDDCanonicalEquiv G1 G2 c1 c2 /\
      ((essVars (fun x => evalVSSDDAt v G1.nodes x c1 (k1 + d1))).Nonempty -> k1 + d1 = k1 + d2))
    (hev : forall x, evalVSSDDAt v G1.nodes x c1 (k1 + d1) = evalVSSDDAt v G2.nodes x c2 (k1 + d2)) :
    (IsNonConstNode G1.nodes c1 -> d1 = d2) /\ VSSDDCanonicalEquiv G1 G2 c1 c2 := by
  by_cases hconst1 : exists b1, G1.nodes[c1]? = some (.const b1)
  . cases hconst1 with | intro b1 hc1' =>
    have hnotNC : Not (IsNonConstNode G1.nodes c1) := fun h => h b1 hc1'
    have hconst2 : forall x, evalVSSDDAt v G2.nodes x c2 (k1 + d2) = b1 :=
      fun x => (hev x).symm.trans (evalVSSDDAt_const _ _ _ hc1')
    have hc2' : G2.nodes[c2]? = some (.const b1) := by
      by_cases hconst2' : exists b2, G2.nodes[c2]? = some (.const b2)
      . cases hconst2' with | intro b2 h2c =>
        have h0 := hconst2 (fun _ => false); rw [evalVSSDDAt_const _ _ _ h2c] at h0; subst h0; exact h2c
      . have hnc2 : IsNonConstNode G2.nodes c2 := fun b heq => hconst2' (Exists.intro b heq)
        exact (vssdd_reachable_const_iff h2 hc2 ht2.isLightlyTrimmed (hreach2 hnc2) b1).1 hconst2
    exact And.intro (fun h => absurd h hnotNC) (by rw [VSSDDCanonicalEquiv, hc1', hc2'])
  . have hnc1 : IsNonConstNode G1.nodes c1 := fun b heq => hconst1 (Exists.intro b heq)
    have hr1 := hreach1 hnc1
    have hne1 : (essVars (fun x => evalVSSDDAt v G1.nodes x c1 (k1 + d1))).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      cases (essVars_empty_iff_const _).1 hemp with | intro b hb =>
      exact hnc1 b ((vssdd_reachable_const_iff h1 hc1 ht1.isLightlyTrimmed hr1 b).1 hb)
    have hnc2 : IsNonConstNode G2.nodes c2 := fun b2 hb2 => by
      have hemp := (essVars_empty_iff_const (fun x => evalVSSDDAt v G1.nodes x c1 (k1 + d1))).2
        (Exists.intro b2 fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hb2))
      cases hne1 with | intro w hw => simp [hemp] at hw
    have hrec := hih hr1 (hreach2 hnc2)
    have hsum := hrec.2 hne1
    exact And.intro (fun _ => by omega) hrec.1

/-- **Theorem 11, Part A (Canonicity of Compressed, Trimmed VS-SDDs, with `[NDN20-E4]` `+ k`
Child-Offset Fix):** two compressed, trimmed VS-SDDs `G1, G2` respecting valid `v` compute the
same Boolean function iff their root structures are canonically isomorphic and (whenever the
function is non-constant) their root offsets agree. -/
theorem theorem11_compressed_trimmed_vssdd_canonicity {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hc1 : IsCompressedVSSDD v G1) (hc2 : IsCompressedVSSDD v G2)
    (ht1 : IsTrimmedVSSDD v G1) (ht2 : IsTrimmedVSSDD v G2) :
    (forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) <->
      (VSSDDCanonicalEquiv G1 G2 G1.root G2.root /\
        ((essVars (evalVSSDD v G1)).Nonempty -> G1.offset = G2.offset)) := by
  constructor
  . intro heval
    have hrec : forall (i1 : Nat) (k1 i2 k2 : Nat),
        ReachableAt G1 i1 k1 -> ReachableAt G2 i2 k2 ->
        (forall x, evalVSSDDAt v G1.nodes x i1 k1 = evalVSSDDAt v G2.nodes x i2 k2) ->
        VSSDDCanonicalEquiv G1 G2 i1 i2 /\
        ((essVars (fun x => evalVSSDDAt v G1.nodes x i1 k1)).Nonempty -> k1 = k2) := by
      intro i1; induction i1 using Nat.strong_induction_on with
      | h i1 ih =>
        intro k1 i2 k2 hr1 hr2 hev
        have hfEq : (fun x => evalVSSDDAt v G1.nodes x i1 k1) = (fun x => evalVSSDDAt v G2.nodes x i2 k2) := funext hev
        have hresp1 := hr1.respectsAt h1; have hresp2 := hr2.respectsAt h2
        have hresp1' := hresp1; have hresp2' := hresp2
        rw [VSSDDRespectsAt] at hresp1' hresp2'
        cases hnd1 : G1.nodes[i1]? with
        | none => simp [hnd1] at hresp1'
        | some nd1 =>
          cases hnd2 : G2.nodes[i2]? with
          | none => simp [hnd2] at hresp2'
          | some nd2 =>
            simp only [hnd1] at hresp1'; simp only [hnd2] at hresp2'
            cases nd1 with
            | const b1 =>
              have hconst2 : forall x, evalVSSDDAt v G2.nodes x i2 k2 = b1 :=
                fun x => (hev x).symm.trans (evalVSSDDAt_const _ _ _ hnd1)
              have hnd2' := (vssdd_reachable_const_iff h2 hc2 ht2.isLightlyTrimmed hr2 b1).1 hconst2
              have hemp := (essVars_empty_iff_const (fun x => evalVSSDDAt v G1.nodes x i1 k1)).2
                (Exists.intro b1 fun _ => evalVSSDDAt_const _ _ _ hnd1)
              exact And.intro (by rw [VSSDDCanonicalEquiv, hnd1, hnd2'])
                (fun hne => by cases hne with | intro w hw => simp [hemp] at hw)
            | lit p1 =>
              cases hresp1' with | intro var1 hvar1 =>
              have hsing1 := (essVars_singleton_iff_lit (fun x => evalVSSDDAt v G1.nodes x i1 k1) var1).2
                (Exists.intro p1 fun _ => evalVSSDDAt_lit _ _ _ hnd1 hvar1)
              cases nd2 with
              | const b2 =>
                have hemp := (essVars_empty_iff_const (fun x => evalVSSDDAt v G1.nodes x i1 k1)).2
                  (Exists.intro b2 fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hnd2))
                rw [hsing1] at hemp; exact absurd hemp (Finset.singleton_ne_empty var1)
              | lit p2 =>
                cases hresp2' with | intro var2 hvar2 =>
                have hsing2 := (essVars_singleton_iff_lit (fun x => evalVSSDDAt v G2.nodes x i2 k2) var2).2
                  (Exists.intro p2 fun _ => evalVSSDDAt_lit _ _ _ hnd2 hvar2)
                have hsingEq : ({var1} : Finset (Fin n)) = {var2} := by rw [<- hsing1, hfEq, hsing2]
                have hvEq := Finset.singleton_injective hsingEq; subst hvEq
                have hpEq : p1 = p2 := by
                  have h0 := hev (fun _ => true)
                  rw [evalVSSDDAt_lit _ _ _ hnd1 hvar1, evalVSSDDAt_lit _ _ _ hnd2 hvar2] at h0
                  cases p1 <;> cases p2 <;> simp at h0 <;> rfl
                exact And.intro (by rw [VSSDDCanonicalEquiv, hnd1, hnd2]; exact hpEq)
                  (fun _ => vtreeNodeAtId_injective h1.1 hvar1 hvar2)
              | decomp _ =>
                have hcard := (vssdd_trimmed_compressed_decomp_spec h2.1 hc2 ht2 hr2 hnd2 hresp2).2.1
                rw [<- hfEq, hsing1, Finset.card_singleton] at hcard; omega
            | decomp elems1 =>
              have hsp1 := vssdd_trimmed_compressed_decomp_spec h1.1 hc1 ht1 hr1 hnd1 hresp1
              cases nd2 with
              | const b2 =>
                have hemp := (essVars_empty_iff_const (fun x => evalVSSDDAt v G1.nodes x i1 k1)).2
                  (Exists.intro b2 fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hnd2))
                have hcard := hsp1.2.1; rw [hemp, Finset.card_empty] at hcard; omega
              | lit p2 =>
                cases hresp2' with | intro var2 hvar2 =>
                have hsing2 := (essVars_singleton_iff_lit (fun x => evalVSSDDAt v G2.nodes x i2 k2) var2).2
                  (Exists.intro p2 fun _ => evalVSSDDAt_lit _ _ _ hnd2 hvar2)
                have hcard := hsp1.2.1; rw [hfEq, hsing2, Finset.card_singleton] at hcard; omega
              | decomp elems2 =>
                have hsp2 := vssdd_trimmed_compressed_decomp_spec h2.1 hc2 ht2 hr2 hnd2 hresp2
                have hkEq := vtreeNodeAtId_injective h1.1 hsp1.2.2 (by rw [hfEq]; exact hsp2.2.2)
                subst hkEq
                cases hresp1' with | intro l hl => cases hl with | intro r hr1d =>
                cases hresp2' with | intro l' hl' => cases hl' with | intro r' hr2d =>
                have hkid1 := hr1d.1; have hkid2 := hr2d.1
                rw [hkid1] at hkid2; simp only [Option.some.injEq, Vtree.node.injEq] at hkid2
                cases hkid2.1; cases hkid2.2
                have hdisj := ((vtreeNodeAtId_subtree hkid1).isValid h1.1).2.2
                have hdeps1 := vssdd_decomp_children_dependsOnlyOn hnd1 hkid1 hresp1
                have hdeps2 := vssdd_decomp_children_dependsOnlyOn hnd2 hkid1 hresp2
                have hlt1 : forall e, Membership.mem elems1 e -> e.prime < i1 /\ e.sub < i1 := fun e he => by
                  cases hr1d.2.1 e he with | intro hp h' => cases h' with | intro hs _ => exact And.intro hp hs
                have hlt2 : forall e, Membership.mem elems2 e -> e.prime < i2 /\ e.sub < i2 := fun e he => by
                  cases hr2d.2.1 e he with | intro hp h' => cases h' with | intro hs _ => exact And.intro hp hs
                have huniq := vssdd_compressed_partition_unique hdisj hnd1 hnd2 hlt1 hlt2
                  hdeps1.1 hdeps1.2 hdeps2.1 hdeps2.2 hr1d.2.2 hr2d.2.2
                  (hc1 i1 k1 elems1 hr1 hnd1) (hc2 i2 k1 elems2 hr2 hnd2) hev
                cases huniq with | intro hlen hsig => cases hsig with | intro sigma hmatch =>
                refine And.intro ?_ (fun _ => rfl)
                rw [VSSDDCanonicalEquiv, hnd1, hnd2]
                refine Exists.intro hlen (Exists.intro sigma (fun j => ?_))
                let e1 := elems1[j]
                let e2 := elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
                have hbd1 := hlt1 e1 (List.getElem_mem j.isLt)
                have he2mem := List.getElem_mem (Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
                have hP := vssdd_trimmed_child_match h1 h2 hc1 hc2 ht1 ht2
                  (fun hnc => ReachableAt.prime hr1 hnd1 (List.getElem_mem j.isLt) hnc)
                  (fun hnc => ReachableAt.prime hr2 hnd2 he2mem hnc)
                  (fun r1 r2 =>
                    ih e1.prime hbd1.1 (k1 + e1.primeDelta) e2.prime (k1 + e2.primeDelta) r1 r2 (hmatch j).1)
                  (hmatch j).1
                have hS := vssdd_trimmed_child_match h1 h2 hc1 hc2 ht1 ht2
                  (fun hnc => ReachableAt.sub hr1 hnd1 (List.getElem_mem j.isLt) hnc)
                  (fun hnc => ReachableAt.sub hr2 hnd2 he2mem hnc)
                  (fun r1 r2 =>
                    ih e1.sub hbd1.2 (k1 + e1.subDelta) e2.sub (k1 + e2.subDelta) r1 r2 (hmatch j).2)
                  (hmatch j).2
                exact Exists.intro hbd1.1
                  (Exists.intro hbd1.2 (And.intro hP.1 (And.intro hS.1 (And.intro hP.2 hS.2))))
    exact hrec G1.root G1.offset G2.root G2.offset ReachableAt.root ReachableAt.root heval
  . intro hcanOff x
    by_cases hne : (essVars (evalVSSDD v G1)).Nonempty
    . unfold evalVSSDD; rw [<- hcanOff.2 hne]; exact vssddCanonicalEquiv_eval h2.2.1 hcanOff.1 x
    . rw [Finset.not_nonempty_iff_eq_empty] at hne
      cases (essVars_empty_iff_const _).1 hne with | intro b hb =>
      have hnd1 := (vssdd_reachable_const_iff h1 hc1 ht1.isLightlyTrimmed ReachableAt.root b).1 hb
      have hnd2 := vssddCanonicalEquiv_const_left hcanOff.1 hnd1
      unfold evalVSSDD; rw [evalVSSDDAt_const _ _ _ hnd1, evalVSSDDAt_const _ _ _ hnd2]

/-- Helper factoring constant/non-constant child matching in Theorem 11 Part B. -/
private theorem vssdd_norm_child_match {n : Nat} {v : Vtree n} {G1 G2 : VSSDD}
    (h1 : IsNormalizedVSSDD v G1) (h2 : IsNormalizedVSSDD v G2)
    (hc1 : IsCompressedVSSDD v G1) (hc2 : IsCompressedVSSDD v G2)
    (hl1 : IsLightlyTrimmedVSSDD v G1) (hl2 : IsLightlyTrimmedVSSDD v G2)
    {c1 c2 d1 d2 dTarget k : Nat}
    (hpr1 : (exists b, G1.nodes[c1]? = some (.const b)) \/
      (d1 = dTarget /\ IsNormalizedVSSDDAt v G1.nodes c1 (k + dTarget)))
    (hpr2 : (exists b, G2.nodes[c2]? = some (.const b)) \/
      (d2 = dTarget /\ IsNormalizedVSSDDAt v G2.nodes c2 (k + dTarget)))
    (hreach1 : IsNonConstNode G1.nodes c1 -> ReachableAt G1 c1 (k + d1))
    (hreach2 : IsNonConstNode G2.nodes c2 -> ReachableAt G2 c2 (k + d2))
    (hih : ReachableAt G1 c1 (k + dTarget) -> ReachableAt G2 c2 (k + dTarget) ->
      IsNormalizedVSSDDAt v G1.nodes c1 (k + dTarget) -> IsNormalizedVSSDDAt v G2.nodes c2 (k + dTarget) ->
      (forall x, evalVSSDDAt v G1.nodes x c1 (k + dTarget) = evalVSSDDAt v G2.nodes x c2 (k + dTarget)) ->
      VSSDDCanonicalEquiv G1 G2 c1 c2)
    (hev : forall x, evalVSSDDAt v G1.nodes x c1 (k + d1) = evalVSSDDAt v G2.nodes x c2 (k + d2)) :
    (IsNonConstNode G1.nodes c1 -> d1 = d2) /\ VSSDDCanonicalEquiv G1 G2 c1 c2 := by
  by_cases hconst1 : exists b1, G1.nodes[c1]? = some (.const b1)
  . cases hconst1 with | intro b1 hc1' =>
    have hnotNC : Not (IsNonConstNode G1.nodes c1) := fun h => h b1 hc1'
    have hconst2 : forall x, evalVSSDDAt v G2.nodes x c2 (k + d2) = b1 :=
      fun x => (hev x).symm.trans (evalVSSDDAt_const _ _ _ hc1')
    have hc2' : G2.nodes[c2]? = some (.const b1) := by
      by_cases hconst2' : exists b2, G2.nodes[c2]? = some (.const b2)
      . cases hconst2' with | intro b2 h2c =>
        have h0 := hconst2 (fun _ => false); rw [evalVSSDDAt_const _ _ _ h2c] at h0; subst h0; exact h2c
      . have hnc2 : IsNonConstNode G2.nodes c2 := fun b heq => hconst2' (Exists.intro b heq)
        exact (vssdd_reachable_const_iff h2.isVSSDDRespecting hc2 hl2 (hreach2 hnc2) b1).1 hconst2
    exact And.intro (fun h => absurd h hnotNC) (by rw [VSSDDCanonicalEquiv, hc1', hc2'])
  . have hnc1 : IsNonConstNode G1.nodes c1 := fun b heq => hconst1 (Exists.intro b heq)
    rcases hpr1 with hbc1 | hn1
    . cases hbc1 with | intro b1 hb1 => exact absurd hb1 (hnc1 b1)
    . have hr1 := hreach1 hnc1
      have hnc2 : IsNonConstNode G2.nodes c2 := fun b2 hb2 => by
        have hconst1' : forall x, evalVSSDDAt v G1.nodes x c1 (k + d1) = b2 :=
          fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hb2)
        exact hnc1 b2 ((vssdd_reachable_const_iff h1.isVSSDDRespecting hc1 hl1 hr1 b2).1 hconst1')
      rcases hpr2 with hbc2 | hn2
      . cases hbc2 with | intro b2 hb2 => exact absurd hb2 (hnc2 b2)
      . have hr2 := hreach2 hnc2
        refine And.intro (fun _ => hn1.1.trans hn2.1.symm) ?_
        rw [hn1.1] at hr1; rw [hn2.1] at hr2
        exact hih hr1 hr2 hn1.2 hn2.2 (fun x => by have hx := hev x; rw [hn1.1, hn2.1] at hx; exact hx)

/-- **Theorem 11, Part B (Canonicity of Compressed, Lightly Trimmed, Normalized VS-SDDs):**
two compressed, lightly trimmed, normalized VS-SDDs `G1, G2` respecting valid `v` at the same root
offset `G1.offset = G2.offset` compute the same Boolean function iff their root structures are
canonically isomorphic. -/
theorem theorem11_compressed_lightlyTrimmed_normalized_vssdd_canonicity {n : Nat} {v : Vtree n}
    {G1 G2 : VSSDD} (h1 : IsNormalizedVSSDD v G1) (h2 : IsNormalizedVSSDD v G2)
    (hc1 : IsCompressedVSSDD v G1) (hc2 : IsCompressedVSSDD v G2)
    (hl1 : IsLightlyTrimmedVSSDD v G1) (hl2 : IsLightlyTrimmedVSSDD v G2)
    (hoff : G1.offset = G2.offset) :
    (forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) <->
      VSSDDCanonicalEquiv G1 G2 G1.root G2.root := by
  refine Iff.intro (fun heval => ?_) (fun hcan x => by
    unfold evalVSSDD; rw [<- hoff]; exact vssddCanonicalEquiv_eval h2.2.1 hcan x)
  have hrec : forall (i1 : Nat) (k i2 : Nat),
      ReachableAt G1 i1 k -> ReachableAt G2 i2 k ->
      IsNormalizedVSSDDAt v G1.nodes i1 k -> IsNormalizedVSSDDAt v G2.nodes i2 k ->
      (forall x, evalVSSDDAt v G1.nodes x i1 k = evalVSSDDAt v G2.nodes x i2 k) ->
      VSSDDCanonicalEquiv G1 G2 i1 i2 := by
    intro i1; induction i1 using Nat.strong_induction_on with
    | h i1 ih =>
      intro k i2 hr1 hr2 hn1 hn2 hev
      have hn1' := hn1; have hn2' := hn2; rw [IsNormalizedVSSDDAt] at hn1' hn2'
      cases hnd1 : G1.nodes[i1]? with
      | none => simp [hnd1] at hn1'
      | some nd1 =>
        cases hnd2 : G2.nodes[i2]? with
        | none => simp [hnd2] at hn2'
        | some nd2 =>
          simp only [hnd1] at hn1'; simp only [hnd2] at hn2'
          cases nd1 with
          | const b1 =>
            have hconst2 : forall x, evalVSSDDAt v G2.nodes x i2 k = b1 :=
              fun x => (hev x).symm.trans (evalVSSDDAt_const _ _ _ hnd1)
            have hnd2' := (vssdd_reachable_const_iff h2.isVSSDDRespecting hc2 hl2 hr2 b1).1 hconst2
            rw [VSSDDCanonicalEquiv, hnd1, hnd2']
          | lit p1 =>
            cases hn1' with | intro var1 hvar1 =>
            cases nd2 with
            | const b2 =>
              have hconst1 : forall x, evalVSSDDAt v G1.nodes x i1 k = b2 :=
                fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hnd2)
              have hc1' := (vssdd_reachable_const_iff h1.isVSSDDRespecting hc1 hl1 hr1 b2).1 hconst1
              rw [hnd1] at hc1'; cases hc1'
            | lit p2 =>
              cases hn2' with | intro var2 hvar2 =>
              rw [hvar1] at hvar2; simp only [Option.some.injEq, Vtree.leaf.injEq] at hvar2; subst hvar2
              have hp : p1 = p2 := by
                have h0 := hev (fun _ => true)
                rw [evalVSSDDAt_lit _ _ _ hnd1 hvar1, evalVSSDDAt_lit _ _ _ hnd2 hvar1] at h0
                cases p1 <;> cases p2 <;> simp at h0 <;> rfl
              rw [VSSDDCanonicalEquiv, hnd1, hnd2]; exact hp
            | decomp _ =>
              cases hn2' with | intro _ h' => cases h' with | intro _ h'' =>
              have hk2 := h''.1; rw [hvar1] at hk2; cases hk2
          | decomp elems1 =>
            cases hn1' with | intro l1 hl1' => cases hl1' with | intro r1 hr1d =>
            cases nd2 with
            | const b2 =>
              have hconst1 : forall x, evalVSSDDAt v G1.nodes x i1 k = b2 :=
                fun x => (hev x).trans (evalVSSDDAt_const _ _ _ hnd2)
              exact absurd (Exists.intro b2 hconst1)
                (vssdd_lightlyTrimmed_compressed_decomp_nonconst h1.1 hc1 hl1 hr1 hnd1 hn1.respectsAt)
            | lit _ =>
              cases hn2' with | intro _ hvar2 => have hk1 := hr1d.1; rw [hk1] at hvar2; cases hvar2
            | decomp elems2 =>
              cases hn2' with | intro l2 hl2' => cases hl2' with | intro r2 hr2d =>
              have hkid1 := hr1d.1; have hkid2 := hr2d.1
              rw [hkid1] at hkid2; simp only [Option.some.injEq, Vtree.node.injEq] at hkid2
              cases hkid2.1; cases hkid2.2
              have hdisj := ((vtreeNodeAtId_subtree hkid1).isValid h1.1).2.2
              have hdeps1 := vssdd_decomp_children_dependsOnlyOn hnd1 hkid1 hn1.respectsAt
              have hdeps2 := vssdd_decomp_children_dependsOnlyOn hnd2 hkid1 hn2.respectsAt
              have hlt1 : forall e, Membership.mem elems1 e -> e.prime < i1 /\ e.sub < i1 := fun e he => by
                cases hr1d.2.1 e he with | intro hp h' => cases h' with | intro hs _ => exact And.intro hp hs
              have hlt2 : forall e, Membership.mem elems2 e -> e.prime < i2 /\ e.sub < i2 := fun e he => by
                cases hr2d.2.1 e he with | intro hp h' => cases h' with | intro hs _ => exact And.intro hp hs
              have huniq := vssdd_compressed_partition_unique hdisj hnd1 hnd2 hlt1 hlt2
                hdeps1.1 hdeps1.2 hdeps2.1 hdeps2.2 hr1d.2.2 hr2d.2.2
                (hc1 i1 k elems1 hr1 hnd1) (hc2 i2 k elems2 hr2 hnd2) hev
              cases huniq with | intro hlen hsig => cases hsig with | intro sigma hmatch =>
              rw [VSSDDCanonicalEquiv, hnd1, hnd2]
              refine Exists.intro hlen (Exists.intro sigma (fun j => ?_))
              let e1 := elems1[j]
              let e2 := elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
              cases hr1d.2.1 e1 (List.getElem_mem j.isLt) with | intro hp1 h1' =>
              cases h1' with | intro hs1 hps1 =>
              cases hr2d.2.1 e2 (List.getElem_mem (Nat.lt_of_lt_of_eq (sigma j).isLt hlen)) with | intro _ h2' =>
              cases h2' with | intro _ hps2 =>
              have hP := vssdd_norm_child_match h1 h2 hc1 hc2 hl1 hl2 hps1.1 hps2.1
                (fun hnc => ReachableAt.prime hr1 hnd1 (List.getElem_mem j.isLt) hnc)
                (fun hnc => ReachableAt.prime hr2 hnd2 (List.getElem_mem (Nat.lt_of_lt_of_eq (sigma j).isLt hlen)) hnc)
                (fun r1 r2 n1 n2 ev => ih e1.prime hp1 (k + 1) e2.prime r1 r2 n1 n2 ev)
                (hmatch j).1
              have hS := vssdd_norm_child_match h1 h2 hc1 hc2 hl1 hl2 hps1.2 hps2.2
                (fun hnc => ReachableAt.sub hr1 hnd1 (List.getElem_mem j.isLt) hnc)
                (fun hnc => ReachableAt.sub hr2 hnd2 (List.getElem_mem (Nat.lt_of_lt_of_eq (sigma j).isLt hlen)) hnc)
                (fun r1 r2 n1 n2 ev => ih e1.sub hs1 (k + (1 + vtreeNodeCount l1)) e2.sub r1 r2 n1 n2 ev)
                (hmatch j).2
              exact Exists.intro hp1 (Exists.intro hs1 (And.intro hP.1 (And.intro hS.1 (And.intro hP.2 hS.2))))
  exact hrec G1.root G1.offset G2.root ReachableAt.root (by rw [hoff]; exact ReachableAt.root)
    h1.2.2 (by rw [hoff]; exact h2.2.2) (fun x => by
      have hx := heval x; unfold evalVSSDD at hx; rw [<- hoff] at hx; exact hx)

/-- Helper: shifting a VS-SDD's root offset along `u ~ w` preserves reachability with equal
relative preorder offset `r`. -/
private theorem reachableAt_shift_iso {n : Nat} {v u w : Vtree n} {G : VSSDD}
    {k0 l0 : Nat} {pi : Equiv.Perm (Fin n)}
    (hGoff : G.offset = k0) (hresp : IsVSSDDRespecting v G)
    (hk0 : vtreeNodeAtId v k0 = some u) (hl0 : vtreeNodeAtId v l0 = some w)
    (hiso : vtreeIsIso u w = true) (hperm : IsIsoPerm u w pi) :
    forall (idx kL : Nat),
      ReachableAt { G with offset := l0 } idx kL ->
      exists (r : Nat) (u' w' : Vtree n),
        r < vtreeNodeCount u /\ kL = l0 + r /\ ReachableAt G idx (k0 + r) /\
        vtreeNodeAtId v (k0 + r) = some u' /\ vtreeNodeAtId v (l0 + r) = some w' /\
        vtreeIsIso u' w' = true /\ IsIsoPerm u' w' pi := by
  intro idx kL hr
  induction hr with
  | root =>
    refine Exists.intro 0 (Exists.intro u (Exists.intro w
      (And.intro (vtreeNodeCount_pos u) (And.intro rfl (And.intro ?_ (And.intro hk0 (And.intro hl0
        (And.intro hiso hperm))))))))
    change ReachableAt G G.root (k0 + 0)
    rw [Nat.add_zero, <- hGoff]; exact ReachableAt.root
  | @prime idx' k' elems' e' _ hnd he hnc ih =>
    cases ih with | intro r hr1 => cases hr1 with | intro u' hu' => cases hu' with | intro w' hw' =>
    have hrlt := hw'.1; have hkL := hw'.2.1; have hrG := hw'.2.2.1
    have hku' := hw'.2.2.2.1
    have hrespU := hrG.respectsAt hresp; rw [VSSDDRespectsAt, hnd] at hrespU
    cases hrespU with | intro ul hul => cases hul with | intro ur hur =>
    have hku'' := hur.1; rw [hku'] at hku''; simp only [Option.some.injEq] at hku''; subst hku''
    cases hur.2.1 e' he with | intro _ h1 => cases h1 with | intro _ hps =>
    rcases hps.1 with hbc | hd
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . have hbdU := vtreeSubtreeAtOffset_bound (by
        have hadd := vtreeNodeAtId_add hk0 hrlt; rw [hku'] at hadd; exact hadd.symm)
      have hsumLt : r + e'.primeDelta < vtreeNodeCount u := by simp [vtreeNodeCount] at hbdU; omega
      cases (vtreeSubtreeAtOffset_isSome_iff u (r + e'.primeDelta)).2 hsumLt with | intro u'' hu'' =>
      cases vtreeSubtreeAtOffset_iso hiso hu'' with | intro w'' hw'' =>
      have hrw : r + e'.primeDelta < vtreeNodeCount w := by rw [<- vtreeIsIso_nodeCount hiso]; exact hsumLt
      refine Exists.intro (r + e'.primeDelta) (Exists.intro u'' (Exists.intro w''
        (And.intro hsumLt (And.intro (by omega) (And.intro ?_
          (And.intro (by rw [vtreeNodeAtId_add hk0 hsumLt]; exact hu'')
            (And.intro (by rw [vtreeNodeAtId_add hl0 hrw]; exact hw''.1)
              (And.intro hw''.2 (isIsoPerm_desc hperm hu'' hw''.1)))))))))
      have hassoc : k0 + (r + e'.primeDelta) = (k0 + r) + e'.primeDelta := by omega
      rw [hassoc]; exact ReachableAt.prime hrG hnd he hnc
  | @sub idx' k' elems' e' _ hnd he hnc ih =>
    cases ih with | intro r hr1 => cases hr1 with | intro u' hu' => cases hu' with | intro w' hw' =>
    have hrlt := hw'.1; have hkL := hw'.2.1; have hrG := hw'.2.2.1
    have hku' := hw'.2.2.2.1
    have hrespU := hrG.respectsAt hresp; rw [VSSDDRespectsAt, hnd] at hrespU
    cases hrespU with | intro ul hul => cases hul with | intro ur hur =>
    have hku'' := hur.1; rw [hku'] at hku''; simp only [Option.some.injEq] at hku''; subst hku''
    cases hur.2.1 e' he with | intro _ h1 => cases h1 with | intro _ hps =>
    rcases hps.2 with hbc | hd
    . cases hbc with | intro b hb => exact absurd hb (hnc b)
    . have hbdU := vtreeSubtreeAtOffset_bound (by
        have hadd := vtreeNodeAtId_add hk0 hrlt; rw [hku'] at hadd; exact hadd.symm)
      have hsumLt : r + e'.subDelta < vtreeNodeCount u := by simp [vtreeNodeCount] at hbdU; omega
      cases (vtreeSubtreeAtOffset_isSome_iff u (r + e'.subDelta)).2 hsumLt with | intro u'' hu'' =>
      cases vtreeSubtreeAtOffset_iso hiso hu'' with | intro w'' hw'' =>
      have hrw : r + e'.subDelta < vtreeNodeCount w := by rw [<- vtreeIsIso_nodeCount hiso]; exact hsumLt
      refine Exists.intro (r + e'.subDelta) (Exists.intro u'' (Exists.intro w''
        (And.intro hsumLt (And.intro (by omega) (And.intro ?_
          (And.intro (by rw [vtreeNodeAtId_add hk0 hsumLt]; exact hu'')
            (And.intro (by rw [vtreeNodeAtId_add hl0 hrw]; exact hw''.1)
              (And.intro hw''.2 (isIsoPerm_desc hperm hu'' hw''.1)))))))))
      have hassoc : k0 + (r + e'.subDelta) = (k0 + r) + e'.subDelta := by omega
      rw [hassoc]; exact ReachableAt.sub hrG hnd he hnc

/-- **Theorem 6 (Substitution-Equivalence Structure Sharing, proved cleanly after Theorem 11 per
`[NDN20-E4]`):** substitution-equivalent functions `f, g` essentially depending on isomorphic
subtrees `u = ID^{-1}(k)` and `w = ID^{-1}(l)` of valid `v` share canonically isomorphic
compressed, trimmed VS-SDD structures with offsets `G1.offset = k` and `G2.offset = l`. -/
theorem theorem6_substEquiv_vssdd_sharing {n : Nat} {v u w : Vtree n} {k l : Nat}
    {pi : Equiv.Perm (Fin n)} {f g : (Fin n -> Bool) -> Bool} {G1 G2 : VSSDD}
    (hv : v.IsValid)
    (hk : vtreeNodeAtId v k = some u) (hl : vtreeNodeAtId v l = some w)
    (hiso : vtreeIsIso u w = true) (hperm : IsIsoPerm u w pi)
    (hfDep : EssentiallyDependsOnVtree v f u) (hgDep : EssentiallyDependsOnVtree v g w)
    (hsubst : SubstEquiv pi f g)
    (h1 : IsVSSDDRespecting v G1) (h2 : IsVSSDDRespecting v G2)
    (hc1 : IsCompressedVSSDD v G1) (hc2 : IsCompressedVSSDD v G2)
    (ht1 : IsTrimmedVSSDD v G1) (ht2 : IsTrimmedVSSDD v G2)
    (heval1 : forall x, evalVSSDD v G1 x = f x) (heval2 : forall x, evalVSSDD v G2 x = g x) :
    VSSDDCanonicalEquiv G1 G2 G1.root G2.root /\
    G1.offset = k /\ G2.offset = l /\
    (G2.offset : Int) = (G1.offset : Int) + ((l : Int) - (k : Int)) := by
  have hfEq : evalVSSDD v G1 = f := funext heval1
  have hgEq : evalVSSDD v G2 = g := funext heval2
  have huLow := (lemma9_unique_essential_vtree hv hfDep.1 (hfDep.2.2.1.trans hfDep.2.1.vars_subset)).2 u hfDep
  have hwLow := (lemma9_unique_essential_vtree hv hgDep.1 (hgDep.2.2.1.trans hgDep.2.1.vars_subset)).2 w hgDep
  have hkG1 : G1.offset = k := by
    have h10 := (lemma10_trimmed_compressed_vssdd_offset h1 hc1 ht1).2.2 (by rw [hfEq]; exact hfDep.1)
    rw [hfEq, <- huLow] at h10; exact vtreeNodeAtId_injective hv h10 hk
  have hlG2 : G2.offset = l := by
    have h10 := (lemma10_trimmed_compressed_vssdd_offset h2 hc2 ht2).2.2 (by rw [hgEq]; exact hgDep.1)
    rw [hgEq, <- hwLow] at h10; exact vtreeNodeAtId_injective hv h10 hl
  let G1shift : VSSDD := { G1 with offset := l }
  have hshiftRoot := vssdd_shift_invariance hk hl hiso hperm (by rw [<- hkG1]; exact h1.2.2)
  have hrespS : IsVSSDDRespecting v G1shift := And.intro hv (And.intro h1.2.1 hshiftRoot.1)
  have hevalS : forall x, evalVSSDD v G1shift x = evalVSSDD v G2 x := fun x => by
    let y : Fin n -> Bool := fun i => x (pi.symm i)
    have hyEq : (fun i => y (pi i)) = x := by funext i; simp [y]
    have hs1 := hshiftRoot.2 y; rw [hyEq] at hs1
    change evalVSSDDAt v G1.nodes x G1.root l = evalVSSDD v G2 x
    rw [<- hs1, show evalVSSDDAt v G1.nodes y G1.root k = f y by rw [<- hkG1]; exact heval1 y,
      hsubst y, hyEq, heval2 x]
  have hreachMap := reachableAt_shift_iso hkG1 h1 hk hl hiso hperm
  have hsubShift : forall {idx r : Nat} {elems : List VSSDDElem} {u' w' : Vtree n},
      ReachableAt G1 idx (k + r) -> G1.nodes[idx]? = some (.decomp elems) ->
      vtreeNodeAtId v (k + r) = some u' -> vtreeNodeAtId v (l + r) = some w' ->
      vtreeIsIso u' w' = true -> IsIsoPerm u' w' pi ->
      forall e, Membership.mem elems e -> forall x,
        evalVSSDDAt v G1.nodes x e.sub ((k + r) + e.subDelta) =
        evalVSSDDAt v G1.nodes (fun i => x (pi i)) e.sub ((l + r) + e.subDelta) := by
    intro idx r elems u' w' hrG hnd hku' hlw' hiso' hperm' e he x
    have hrespG := hrG.respectsAt h1; rw [VSSDDRespectsAt, hnd] at hrespG
    cases hrespG with | intro ul hul => cases hul with | intro ur hur =>
    have hku'' := hur.1; rw [hku'] at hku''; simp only [Option.some.injEq] at hku''; subst hku''
    cases hur.2.1 e he with | intro _ h1' => cases h1' with | intro _ hps =>
    rcases hps.2 with hbc | hnc
    . cases hbc with | intro bv hbv => rw [evalVSSDDAt_const _ _ _ hbv, evalVSSDDAt_const _ _ _ hbv]
    . have hlt' : e.subDelta < vtreeNodeCount (.node ul ur) := by simp [vtreeNodeCount]; omega
      have hltW' : e.subDelta < vtreeNodeCount w' := by rw [<- vtreeIsIso_nodeCount hiso']; exact hlt'
      cases (vtreeSubtreeAtOffset_isSome_iff (.node ul ur) e.subDelta).2 hlt' with | intro u'' hu'' =>
      cases vtreeSubtreeAtOffset_iso hiso' hu'' with | intro w'' hw'' =>
      exact (vssdd_shift_invariance (by rw [vtreeNodeAtId_add hku' hlt']; exact hu'')
        (by rw [vtreeNodeAtId_add hlw' hltW']; exact hw''.1) hw''.2 (isIsoPerm_desc hperm' hu'' hw''.1) hnc.2.2).2 x
  have hcompS : IsCompressedVSSDD v G1shift := fun idx kL elems hr hnd a b hab => by
    cases hreachMap idx kL hr with | intro r hr1 => cases hr1 with | intro u' hu' => cases hu' with | intro w' hw' =>
    have hkL := hw'.2.1; subst hkL
    cases hc1 idx (k + r) elems hw'.2.2.1 hnd a b hab with | intro x hx =>
    refine Exists.intro (fun i => x (pi i)) ?_
    change Ne (evalVSSDDAt v G1.nodes (fun i => x (pi i)) elems[a].sub (l + r + elems[a].subDelta))
      (evalVSSDDAt v G1.nodes (fun i => x (pi i)) elems[b].sub (l + r + elems[b].subDelta))
    have ha := hsubShift hw'.2.2.1 hnd hw'.2.2.2.1 hw'.2.2.2.2.1 hw'.2.2.2.2.2.1 hw'.2.2.2.2.2.2
      elems[a] (List.getElem_mem a.isLt) x
    have hb := hsubShift hw'.2.2.1 hnd hw'.2.2.2.1 hw'.2.2.2.2.1 hw'.2.2.2.2.2.1 hw'.2.2.2.2.2.2
      elems[b] (List.getElem_mem b.isLt) x
    rw [<- ha, <- hb]; exact hx
  have htrimS : IsTrimmedVSSDD v G1shift := fun idx kL elems hr hnd => by
    cases hreachMap idx kL hr with | intro r hr1 => cases hr1 with | intro u' hu' => cases hu' with | intro w' hw' =>
    have hkL := hw'.2.1; subst hkL
    have htr := ht1 idx (k + r) elems hw'.2.2.1 hnd
    cases htr.2 with | intro e he => cases he.2 with | intro x1 hx1 => cases hx1 with | intro x2 hxne =>
    refine And.intro htr.1
      (Exists.intro e (And.intro he.1 (Exists.intro (fun i => x1 (pi i)) (Exists.intro (fun i => x2 (pi i)) ?_))))
    change Ne (evalVSSDDAt v G1.nodes (fun i => x1 (pi i)) e.sub (l + r + e.subDelta))
      (evalVSSDDAt v G1.nodes (fun i => x2 (pi i)) e.sub (l + r + e.subDelta))
    have h1s := hsubShift hw'.2.2.1 hnd hw'.2.2.2.1 hw'.2.2.2.2.1 hw'.2.2.2.2.2.1 hw'.2.2.2.2.2.2 e he.1 x1
    have h2s := hsubShift hw'.2.2.1 hnd hw'.2.2.2.1 hw'.2.2.2.2.1 hw'.2.2.2.2.2.1 hw'.2.2.2.2.2.2 e he.1 x2
    rw [<- h1s, <- h2s]; exact hxne
  have hcanShift := ((theorem11_compressed_trimmed_vssdd_canonicity hrespS h2 hcompS hc2 htrimS ht2).1 hevalS).1
  have hcanDrop : forall i1 i2, VSSDDCanonicalEquiv G1shift G2 i1 i2 -> VSSDDCanonicalEquiv G1 G2 i1 i2 := by
    intro i1; induction i1 using Nat.strong_induction_on with
    | h i1 ih =>
      intro i2 hce
      rw [VSSDDCanonicalEquiv] at hce; rw [VSSDDCanonicalEquiv]
      change (match G1.nodes[i1]?, G2.nodes[i2]? with
        | some (.const b1), some (.const b2) => b1 = b2
        | some (.lit p1), some (.lit p2) => p1 = p2
        | some (.decomp elems1), some (.decomp elems2) =>
          exists (hlen : elems1.length = elems2.length) (sigma : Equiv.Perm (Fin elems1.length)),
            forall j : Fin elems1.length,
              let e1 := elems1[j]
              let e2 := elems2[(sigma j).val]'(Nat.lt_of_lt_of_eq (sigma j).isLt hlen)
              exists (_hp : e1.prime < i1) (_hs : e1.sub < i1),
                (IsNonConstNode G1.nodes e1.prime -> e1.primeDelta = e2.primeDelta) /\
                (IsNonConstNode G1.nodes e1.sub -> e1.subDelta = e2.subDelta) /\
                VSSDDCanonicalEquiv G1shift G2 e1.prime e2.prime /\
                VSSDDCanonicalEquiv G1shift G2 e1.sub e2.sub
        | _, _ => False) at hce
      cases h1n : G1.nodes[i1]? with
      | none => simp [h1n] at hce
      | some nd1 =>
        cases h2n : G2.nodes[i2]? with
        | none => simp [h1n, h2n] at hce
        | some nd2 =>
          simp only [h1n, h2n] at hce
          cases nd1 <;> cases nd2 <;> try exact hce
          cases hce with | intro hlen hsig => cases hsig with | intro sigma hrec =>
          refine Exists.intro hlen (Exists.intro sigma (fun j => ?_))
          cases hrec j with | intro hp h' => cases h' with | intro hs hrest =>
          exact Exists.intro hp (Exists.intro hs
            (And.intro hrest.1 (And.intro hrest.2.1 (And.intro (ih _ hp _ hrest.2.2.1) (ih _ hs _ hrest.2.2.2)))))
  exact And.intro (hcanDrop G1.root G2.root hcanShift) (And.intro hkG1 (And.intro hlG2 (by omega)))

end CanonicityAndSharing

/-! ## Section 4: Proposition 12 - Universal SDD Dominance (`sddToVSSDD`) -/

section SDDDominance

/-- Preorder vtree ID assigned to vertex `idx` of a concrete `XCD12.SDD` (`0` for constants). -/
def sddNodeOffset {n : Nat} (v : Vtree n) (nodes : List (SDDNode n)) (idx : Nat) : Nat :=
  match nodes[idx]? with
  | some (.const _) => 0
  | some (.lit var _) => vtreeIdOfSubtree v (.leaf var)
  | some (.decomp u _) => vtreeIdOfSubtree v u
  | none => 0

/-- Translates a single `XCD12.SDDNode` into a `VSSDDNode` using relative preorder offsets. -/
def sddNodeToVSSDDNode {n : Nat} (v : Vtree n) (nodes : List (SDDNode n)) : SDDNode n -> VSSDDNode
  | .const b => .const b
  | .lit _ pos => .lit pos
  | .decomp u elems =>
    let ku := vtreeIdOfSubtree v u
    .decomp (elems.map fun e =>
      VSSDDElem.mk e.1 (sddNodeOffset v nodes e.1 - ku) e.2 (sddNodeOffset v nodes e.2 - ku))

/-- **Constructive SDD-to-VS-SDD Translation (Proposition 12):** converts any `XCD12.SDD`
respecting `v` into an equivalent `VSSDD` with identical `nodeCount`, `decompSize`, and `size`. -/
def sddToVSSDD {n : Nat} (v : Vtree n) (G : SDD n) : VSSDD :=
  VSSDD.mk (G.nodes.map (sddNodeToVSSDDNode v G.nodes)) G.root (sddNodeOffset v G.nodes G.root)

/-- `sddToVSSDD` preserves `nodeCount`, `decompSize`, and `size` identically. -/
theorem sddToVSSDD_size {n : Nat} (v : Vtree n) (G : SDD n) :
    (sddToVSSDD v G).nodeCount = G.nodeCount /\
    (sddToVSSDD v G).decompSize = G.decompSize /\
    (sddToVSSDD v G).size = G.size := by
  have hnc : (sddToVSSDD v G).nodeCount = G.nodeCount := by simp [sddToVSSDD, VSSDD.nodeCount, SDD.nodeCount]
  have hdc : (sddToVSSDD v G).decompSize = G.decompSize := by
    unfold sddToVSSDD VSSDD.decompSize SDD.decompSize; rw [List.map_map]; congr 1
    apply List.map_congr_left; intro nd _
    cases nd <;> simp [sddNodeToVSSDDNode, VSSDDNode.decompSize, SDDNode.decompSize]
  exact And.intro hnc (And.intro hdc (by unfold VSSDD.size SDD.size; omega))

/-- Helper: any variable in `u.vars` occurs as a `.leaf var` subtree of `u`. -/
private theorem leaf_subtree_of_mem_vars {n : Nat} {u : Vtree n} {var : Fin n}
    (h : Membership.mem u.vars var) : (Vtree.leaf var).Subtree u := by
  induction u with
  | leaf _ => have hEq := Finset.mem_singleton.1 h; subst hEq; exact Vtree.Subtree.refl _
  | node _ _ ihl ihr =>
    rcases Finset.mem_union.1 h with hl | hr
    . exact Or.inr (Or.inl (ihl hl))
    . exact Or.inr (Or.inr (ihr hr))

/-- Helper: every non-constant vertex satisfying `RespectsSubtree nodes u idx` maps to a subtree of `u`. -/
private theorem sdd_node_subtree_of_respects {n : Nat} {v u : Vtree n} {nodes : List (SDDNode n)}
    {idx : Nat} (hresp : RespectsSubtree nodes u idx) :
    (exists b, nodes[idx]? = some (.const b)) \/
    exists w : Vtree n, w.Subtree u /\ sddNodeOffset v nodes idx = vtreeIdOfSubtree v w := by
  rw [RespectsSubtree] at hresp
  cases hnd : nodes[idx]? with
  | none => simp [hnd] at hresp
  | some nd =>
    simp only [hnd] at hresp
    cases nd with
    | const b => exact Or.inl (Exists.intro b rfl)
    | lit var _ =>
      exact Or.inr (Exists.intro (.leaf var)
        (And.intro (leaf_subtree_of_mem_vars hresp) (by simp [sddNodeOffset, hnd])))
    | decomp w _ => exact Or.inr (Exists.intro w (And.intro hresp.1 (by simp [sddNodeOffset, hnd])))

/-- Helper: exact evaluation and respect correspondence at every vertex of `sddToVSSDD v G`. -/
private theorem sddToVSSDD_eval_and_respects {n : Nat} {v : Vtree n} (hv : v.IsValid)
    (G : SDD n) (u : Vtree n) (huSub : u.Subtree v) (idx : Nat)
    (hresp : RespectsSubtree G.nodes u idx) :
    VSSDDRespectsAt v (sddToVSSDD v G).nodes idx (sddNodeOffset v G.nodes idx) /\
    forall x : Fin n -> Bool,
      evalVSSDDAt v (sddToVSSDD v G).nodes x idx (sddNodeOffset v G.nodes idx) = evalSDDAt G.nodes x idx := by
  induction idx using Nat.strong_induction_on generalizing u with
  | h idx ih =>
    have hresp' := hresp; rw [RespectsSubtree] at hresp'
    cases hnd : G.nodes[idx]? with
    | none => simp [hnd] at hresp'
    | some nd =>
      simp only [hnd] at hresp'
      have hmap : (sddToVSSDD v G).nodes[idx]? = some (sddNodeToVSSDDNode v G.nodes nd) := by simp [sddToVSSDD, hnd]
      cases nd with
      | const _ =>
        exact And.intro (by rw [VSSDDRespectsAt, hmap]; trivial)
          (fun _ => by rw [evalVSSDDAt_const _ _ _ hmap, evalSDDAt_const _ _ hnd])
      | lit var _ =>
        have hkid : vtreeNodeAtId v (sddNodeOffset v G.nodes idx) = some (.leaf var) := by
          simp only [sddNodeOffset, hnd]
          exact vtreeNodeAtId_idOfSubtree ((leaf_subtree_of_mem_vars hresp').trans huSub)
        exact And.intro (by rw [VSSDDRespectsAt, hmap]; exact Exists.intro var hkid)
          (fun _ => by rw [evalVSSDDAt_lit _ _ _ hmap hkid, evalSDDAt_lit _ _ hnd])
      | decomp w elems =>
        cases hresp'.2 with | intro l hl => cases hl with | intro r hr =>
        cases hr.1
        have hwV := hresp'.1.trans huSub
        have hku : sddNodeOffset v G.nodes idx = vtreeIdOfSubtree v (.node l r) := by simp [sddNodeOffset, hnd]
        have hkid : vtreeNodeAtId v (sddNodeOffset v G.nodes idx) = some (.node l r) := by
          rw [hku]; exact vtreeNodeAtId_idOfSubtree hwV
        have hchild : forall e, Membership.mem elems e ->
            let ku := vtreeIdOfSubtree v (.node l r)
            exists (_hp : e.1 < idx) (_hs : e.2 < idx),
              (((exists b, (sddToVSSDD v G).nodes[e.1]? = some (.const b)) \/
                (1 <= sddNodeOffset v G.nodes e.1 - ku /\ sddNodeOffset v G.nodes e.1 - ku <= vtreeNodeCount l /\
                  VSSDDRespectsAt v (sddToVSSDD v G).nodes e.1 (ku + (sddNodeOffset v G.nodes e.1 - ku)))) /\
               ((exists b, (sddToVSSDD v G).nodes[e.2]? = some (.const b)) \/
                (vtreeNodeCount l < sddNodeOffset v G.nodes e.2 - ku /\
                  sddNodeOffset v G.nodes e.2 - ku <= vtreeNodeCount l + vtreeNodeCount r /\
                  VSSDDRespectsAt v (sddToVSSDD v G).nodes e.2 (ku + (sddNodeOffset v G.nodes e.2 - ku))))) /\
              forall x : Fin n -> Bool,
                evalVSSDDAt v (sddToVSSDD v G).nodes x e.1 (ku + (sddNodeOffset v G.nodes e.1 - ku)) =
                  evalSDDAt G.nodes x e.1 /\
                evalVSSDDAt v (sddToVSSDD v G).nodes x e.2 (ku + (sddNodeOffset v G.nodes e.2 - ku)) =
                  evalSDDAt G.nodes x e.2 := by
          intro e he
          cases hr.2.1 e he with | intro hp h1 => cases h1 with | intro hs hps =>
          have hlSub : l.Subtree v :=
            Vtree.Subtree.trans (w := Vtree.node l r) (Or.inr (Or.inl (Vtree.Subtree.refl l))) hwV
          have hrSub : r.Subtree v :=
            Vtree.Subtree.trans (w := Vtree.node l r) (Or.inr (Or.inr (Vtree.Subtree.refl r))) hwV
          have hrecP := ih e.1 hp l hlSub hps.1
          have hrecS := ih e.2 hs r hrSub hps.2
          have hPinfo : ((exists b, (sddToVSSDD v G).nodes[e.1]? = some (.const b)) \/
              (1 <= sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r) /\
                sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r) <= vtreeNodeCount l /\
                VSSDDRespectsAt v (sddToVSSDD v G).nodes e.1
                  (vtreeIdOfSubtree v (.node l r) + (sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r))))) /\
              forall x, evalVSSDDAt v (sddToVSSDD v G).nodes x e.1
                (vtreeIdOfSubtree v (.node l r) + (sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r))) =
                evalSDDAt G.nodes x e.1 := by
            rcases sdd_node_subtree_of_respects (v := v) hps.1 with hbc | hw'
            . cases hbc with | intro b hb =>
              have hmp : (sddToVSSDD v G).nodes[e.1]? = some (.const b) := by simp [sddToVSSDD, hb, sddNodeToVSSDDNode]
              exact And.intro (Or.inl (Exists.intro b hmp))
                (fun _ => by rw [evalVSSDDAt_const _ _ _ hmp, evalSDDAt_const _ _ hb])
            . cases hw' with | intro wp hwp =>
              have hbd := vtreeIdOfSubtree_left_bounds hv (vtreeNodeAtId_idOfSubtree hwV) hwp.1
              have hdiff : sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r) = vtreeIdOfSubtree l wp := by
                rw [hwp.2, hbd.2.2]; omega
              have hsum : vtreeIdOfSubtree v (.node l r) +
                  (sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v (.node l r)) = sddNodeOffset v G.nodes e.1 := by
                rw [hdiff, hwp.2, hbd.2.2]
              rw [hsum]; exact And.intro (Or.inr (And.intro (by omega) (And.intro (by omega) hrecP.1))) hrecP.2
          have hSinfo : ((exists b, (sddToVSSDD v G).nodes[e.2]? = some (.const b)) \/
              (vtreeNodeCount l < sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r) /\
                sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r) <= vtreeNodeCount l + vtreeNodeCount r /\
                VSSDDRespectsAt v (sddToVSSDD v G).nodes e.2
                  (vtreeIdOfSubtree v (.node l r) + (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r))))) /\
              forall x, evalVSSDDAt v (sddToVSSDD v G).nodes x e.2
                (vtreeIdOfSubtree v (.node l r) + (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r))) =
                evalSDDAt G.nodes x e.2 := by
            rcases sdd_node_subtree_of_respects (v := v) hps.2 with hbc | hw'
            . cases hbc with | intro b hb =>
              have hms : (sddToVSSDD v G).nodes[e.2]? = some (.const b) := by simp [sddToVSSDD, hb, sddNodeToVSSDDNode]
              exact And.intro (Or.inl (Exists.intro b hms))
                (fun _ => by rw [evalVSSDDAt_const _ _ _ hms, evalSDDAt_const _ _ hb])
            . cases hw' with | intro ws hws =>
              have hbd := vtreeIdOfSubtree_right_bounds hv (vtreeNodeAtId_idOfSubtree hwV) hws.1
              have hdiff : sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r) =
                  vtreeNodeCount l + vtreeIdOfSubtree r ws := by rw [hws.2, hbd.2.2]; omega
              have hsum : vtreeIdOfSubtree v (.node l r) +
                  (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r)) = sddNodeOffset v G.nodes e.2 := by
                rw [hdiff, hws.2, hbd.2.2]
              rw [hsum]; exact And.intro (Or.inr (And.intro (by omega) (And.intro (by omega) hrecS.1))) hrecS.2
          exact Exists.intro hp (Exists.intro hs (And.intro (And.intro hPinfo.1 hSinfo.1)
            (fun x => And.intro (hPinfo.2 x) (hSinfo.2 x))))
        let ku := vtreeIdOfSubtree v (.node l r)
        let velems := elems.map fun e =>
          VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - ku) e.2 (sddNodeOffset v G.nodes e.2 - ku)
        have hmapD : (sddToVSSDD v G).nodes[idx]? = some (.decomp velems) := hmap
        have hpartV : IsVSSDDPartition v (sddToVSSDD v G).nodes (sddNodeOffset v G.nodes idx) velems := by
          rw [hku]; refine And.intro ?_ (And.intro ?_ ?_)
          . intro ve hve; cases List.mem_map.1 hve with | intro e he =>
            cases he.2; cases hr.2.2.1 e he.1 with | intro x hx =>
            cases hchild e he.1 with | intro _ h1 => cases h1 with | intro _ h2 =>
            exact Exists.intro x ((h2.2 x).1.trans hx)
          . intro a b hab x
            have haLt : a.val < elems.length := by simpa [velems] using a.isLt
            have hbLt : b.val < elems.length := by simpa [velems] using b.isLt
            cases hchild elems[a.val] (List.getElem_mem haLt) with | intro _ ha1 => cases ha1 with | intro _ ha2 =>
            cases hchild elems[b.val] (List.getElem_mem hbLt) with | intro _ hb1 => cases hb1 with | intro _ hb2 =>
            have haEq : velems[a] = VSSDDElem.mk elems[a.val].1
                (sddNodeOffset v G.nodes elems[a.val].1 - ku) elems[a.val].2
                (sddNodeOffset v G.nodes elems[a.val].2 - ku) := by simp [velems]
            have hbEq : velems[b] = VSSDDElem.mk elems[b.val].1
                (sddNodeOffset v G.nodes elems[b.val].1 - ku) elems[b.val].2
                (sddNodeOffset v G.nodes elems[b.val].2 - ku) := by simp [velems]
            rw [haEq, hbEq]; dsimp only
            rw [(ha2.2 x).1, (hb2.2 x).1]
            exact hr.2.2.2.1 (Fin.mk a.val haLt) (Fin.mk b.val hbLt) hab x
          . intro x; cases hr.2.2.2.2 x with | intro e he =>
            cases hchild e he.1 with | intro _ h1 => cases h1 with | intro _ h2 =>
            exact Exists.intro
              (VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - ku) e.2 (sddNodeOffset v G.nodes e.2 - ku))
              (And.intro (List.mem_map_of_mem he.1) ((h2.2 x).1.trans he.2))
        have hltV : forall ve, Membership.mem velems ve -> ve.prime < idx /\ ve.sub < idx := fun ve hve => by
          cases List.mem_map.1 hve with | intro e he =>
          cases he.2; cases hchild e he.1 with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
        have hltS : forall e, Membership.mem elems e -> e.1 < idx /\ e.2 < idx := fun e he => by
          cases hr.2.1 e he with | intro hp h1 => cases h1 with | intro hs _ => exact And.intro hp hs
        refine And.intro ?_ (fun x => ?_)
        . rw [VSSDDRespectsAt, hmapD]
          refine Exists.intro l (Exists.intro r (And.intro hkid (And.intro ?_ hpartV)))
          intro ve hve; cases List.mem_map.1 hve with | intro e he =>
          cases he.2; cases hchild e he.1 with | intro hp h1 => cases h1 with | intro hs h2 =>
          rw [hku]; exact Exists.intro hp (Exists.intro hs h2.1)
        . rw [evalVSSDDAt_decomp hmapD hltV, evalSDDAt_decomp hnd hltS, hku]
          apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.and_eq_true]
          constructor
          . intro hex; cases hex with | intro ve hve =>
            cases List.mem_map.1 hve.1 with | intro e he =>
            cases he.2; cases hchild e he.1 with | intro _ h1 => cases h1 with | intro _ h2 =>
            exact Exists.intro e
              (And.intro he.1 (And.intro ((h2.2 x).1.symm.trans hve.2.1) ((h2.2 x).2.symm.trans hve.2.2)))
          . intro hex; cases hex with | intro e he =>
            cases hchild e he.1 with | intro _ h1 => cases h1 with | intro _ h2 =>
            exact Exists.intro
              (VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - ku) e.2 (sddNodeOffset v G.nodes e.2 - ku))
              (And.intro (List.mem_map_of_mem he.1) (And.intro ((h2.2 x).1.trans he.2.1) ((h2.2 x).2.trans he.2.2)))

/-- Helper: every reachable `(idx, k)` in `sddToVSSDD v G` satisfies `k = sddNodeOffset v G.nodes idx`. -/
private theorem sddToVSSDD_reachable_offset {n : Nat} {v : Vtree n} {G : SDD n}
    (hresp : IsSDDRespecting v G) {idx k : Nat} (hr : ReachableAt (sddToVSSDD v G) idx k) :
    k = sddNodeOffset v G.nodes idx /\ exists u : Vtree n, u.Subtree v /\ RespectsSubtree G.nodes u idx := by
  induction hr with
  | root => exact And.intro rfl (Exists.intro v (And.intro (Vtree.Subtree.refl v) hresp.2.2))
  | @prime idx' k' elems' e' _ hnd he hnc ih =>
    cases ih.2 with | intro u hu =>
    cases hndG : G.nodes[idx']? with
    | none => simp [sddToVSSDD, hndG] at hnd
    | some ndG =>
      simp only [sddToVSSDD, List.getElem?_map, hndG, Option.map_some, Option.some.injEq] at hnd
      cases ndG with
      | const _ | lit _ _ => simp [sddNodeToVSSDDNode] at hnd
      | decomp w elems =>
        simp only [sddNodeToVSSDDNode, VSSDDNode.decomp.injEq] at hnd; subst hnd
        cases List.mem_map.1 he with | intro e heE =>
        cases heE.2
        have huResp := hu.2; rw [RespectsSubtree, hndG] at huResp
        cases huResp.2 with | intro l hl => cases hl with | intro r hr =>
        cases hr.1
        have hwV := huResp.1.trans hu.1
        have hlSub : l.Subtree v :=
          Vtree.Subtree.trans (w := Vtree.node l r) (Or.inr (Or.inl (Vtree.Subtree.refl l))) hwV
        cases hr.2.1 e heE.1 with | intro _ h1 => cases h1 with | intro _ hps =>
        rcases sdd_node_subtree_of_respects (v := v) hps.1 with hbc | hw'
        . cases hbc with | intro b hb =>
          exact absurd (by simp [sddToVSSDD, hb, sddNodeToVSSDDNode]) (hnc b)
        . cases hw' with | intro wp hwp =>
          have hbd := vtreeIdOfSubtree_left_bounds hresp.1 (vtreeNodeAtId_idOfSubtree hwV) hwp.1
          have hku : sddNodeOffset v G.nodes idx' = vtreeIdOfSubtree v (.node l r) := by simp [sddNodeOffset, hndG]
          exact And.intro (by rw [ih.1, hku, hwp.2, hbd.2.2]; dsimp only; omega)
            (Exists.intro l (And.intro hlSub hps.1))
  | @sub idx' k' elems' e' _ hnd he hnc ih =>
    cases ih.2 with | intro u hu =>
    cases hndG : G.nodes[idx']? with
    | none => simp [sddToVSSDD, hndG] at hnd
    | some ndG =>
      simp only [sddToVSSDD, List.getElem?_map, hndG, Option.map_some, Option.some.injEq] at hnd
      cases ndG with
      | const _ | lit _ _ => simp [sddNodeToVSSDDNode] at hnd
      | decomp w elems =>
        simp only [sddNodeToVSSDDNode, VSSDDNode.decomp.injEq] at hnd; subst hnd
        cases List.mem_map.1 he with | intro e heE =>
        cases heE.2
        have huResp := hu.2; rw [RespectsSubtree, hndG] at huResp
        cases huResp.2 with | intro l hl => cases hl with | intro r hr =>
        cases hr.1
        have hwV := huResp.1.trans hu.1
        have hrSub : r.Subtree v :=
          Vtree.Subtree.trans (w := Vtree.node l r) (Or.inr (Or.inr (Vtree.Subtree.refl r))) hwV
        cases hr.2.1 e heE.1 with | intro _ h1 => cases h1 with | intro _ hps =>
        rcases sdd_node_subtree_of_respects (v := v) hps.2 with hbc | hw'
        . cases hbc with | intro b hb =>
          exact absurd (by simp [sddToVSSDD, hb, sddNodeToVSSDDNode]) (hnc b)
        . cases hw' with | intro ws hws =>
          have hbd := vtreeIdOfSubtree_right_bounds hresp.1 (vtreeNodeAtId_idOfSubtree hwV) hws.1
          have hku : sddNodeOffset v G.nodes idx' = vtreeIdOfSubtree v (.node l r) := by simp [sddNodeOffset, hndG]
          exact And.intro (by rw [ih.1, hku, hws.2, hbd.2.2]; dsimp only; omega)
            (Exists.intro r (And.intro hrSub hps.2))

/-- **Proposition 12 (Universal SDD Dominance):** every vtree-respecting `XCD12.SDD` `G` compiles
constructively to an equivalent `VSSDD` `H = sddToVSSDD v G` satisfying `IdenticalVtreeRule`, with
`H.decompSize = G.decompSize` (hence `<= G.decompSize`) and `H.size = G.size`, preserving
compression and trimming. -/
theorem proposition12_sdd_to_vssdd {n : Nat} {v : Vtree n} {G : SDD n}
    (hresp : IsSDDRespecting v G) :
    let H := sddToVSSDD v G
    H.decompSize <= G.decompSize /\ H.decompSize = G.decompSize /\ H.size = G.size /\
    IsVSSDDRespecting v H /\ IdenticalVtreeRule v H /\
    (forall x : Fin n -> Bool, evalVSSDD v H x = evalSDD G x) /\
    (IsCompressedSDD G -> IsCompressedVSSDD v H) /\
    (IsTrimmedSDD G -> IsTrimmedVSSDD v H) := by
  have hsz := sddToVSSDD_size v G
  have hwf : (sddToVSSDD v G).WellFormed := by
    refine And.intro (by simpa [sddToVSSDD] using hresp.2.1.1) (fun idx velems hnd ve hve => ?_)
    cases hndG : G.nodes[idx]? with
    | none => simp [sddToVSSDD, hndG] at hnd
    | some ndG =>
      simp only [sddToVSSDD, List.getElem?_map, hndG, Option.map_some, Option.some.injEq] at hnd
      cases ndG with
      | const _ | lit _ _ => simp [sddNodeToVSSDDNode] at hnd
      | decomp w elems =>
        simp only [sddNodeToVSSDDNode, VSSDDNode.decomp.injEq] at hnd; subst hnd
        cases List.mem_map.1 hve with | intro e he => cases he.2; exact hresp.2.1.2 idx w elems hndG e he.1
  have hroot := sddToVSSDD_eval_and_respects hresp.1 G v (Vtree.Subtree.refl v) G.root hresp.2.2
  have hrespV : IsVSSDDRespecting v (sddToVSSDD v G) := And.intro hresp.1 (And.intro hwf hroot.1)
  have hivr : IdenticalVtreeRule v (sddToVSSDD v G) := fun idx k1 k2 hr1 hr2 hnc => by
    have ho1 := sddToVSSDD_reachable_offset hresp hr1
    have ho2 := sddToVSSDD_reachable_offset hresp hr2
    cases ho1.2 with | intro u1 hu1 =>
    rcases sdd_node_subtree_of_respects (v := v) hu1.2 with hbc | hw'
    . cases hbc with | intro b hb => exact absurd (by simp [sddToVSSDD, hb, sddNodeToVSSDDNode]) (hnc b)
    . cases hw' with | intro w hw =>
      have hkid : vtreeNodeAtId v (sddNodeOffset v G.nodes idx) = some w := by
        rw [hw.2]; exact vtreeNodeAtId_idOfSubtree (hw.1.trans hu1.1)
      exact Exists.intro w (Exists.intro w
        (And.intro (by rw [ho1.1]; exact hkid) (And.intro (by rw [ho2.1]; exact hkid) (vtreeIsIso_refl w))))
  have hsubEval : forall {idx k : Nat} {w l r : Vtree n} {elems : List (Prod Nat Nat)},
      k = sddNodeOffset v G.nodes idx -> G.nodes[idx]? = some (.decomp w elems) ->
      w = .node l r -> (Vtree.node l r).Subtree v ->
      (forall e, Membership.mem elems e -> exists (_hp : e.1 < idx) (_hs : e.2 < idx),
        RespectsSubtree G.nodes l e.1 /\ RespectsSubtree G.nodes r e.2) ->
      forall e, Membership.mem elems e -> forall x,
        evalVSSDDAt v (sddToVSSDD v G).nodes x e.2
          (k + (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r))) =
        evalSDDAt G.nodes x e.2 := by
    intro idx k w l r elems hkEq hndG hwEq hwV helems e he x
    subst hwEq
    have hku : k = vtreeIdOfSubtree v (.node l r) := by rw [hkEq]; simp [sddNodeOffset, hndG]
    have hrSub : r.Subtree v :=
      Vtree.Subtree.trans (w := Vtree.node l r) (Or.inr (Or.inr (Vtree.Subtree.refl r))) hwV
    cases helems e he with | intro _ h1 => cases h1 with | intro _ hps =>
    rcases sdd_node_subtree_of_respects (v := v) hps.2 with hbc | hw'
    . cases hbc with | intro bv hbv =>
      have hmV : (sddToVSSDD v G).nodes[e.2]? = some (.const bv) := by simp [sddToVSSDD, hbv, sddNodeToVSSDDNode]
      rw [evalVSSDDAt_const _ _ _ hmV, evalSDDAt_const _ _ hbv]
    . cases hw' with | intro ws hws =>
      have hbd := vtreeIdOfSubtree_right_bounds hresp.1 (vtreeNodeAtId_idOfSubtree hwV) hws.1
      have hsum : k + (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v (.node l r)) = sddNodeOffset v G.nodes e.2 := by
        rw [hku, hws.2, hbd.2.2]; omega
      rw [hsum]; exact (sddToVSSDD_eval_and_respects hresp.1 G r hrSub e.2 hps.2).2 x
  have hcompP : IsCompressedSDD G -> IsCompressedVSSDD v (sddToVSSDD v G) := fun hcomp idx k velems hr hnd a b hab => by
    have ho := sddToVSSDD_reachable_offset hresp hr
    cases ho.2 with | intro u hu =>
    cases hndG : G.nodes[idx]? with
    | none => simp [sddToVSSDD, hndG] at hnd
    | some ndG =>
      simp only [sddToVSSDD, List.getElem?_map, hndG, Option.map_some, Option.some.injEq] at hnd
      cases ndG with
      | const _ | lit _ _ => simp [sddNodeToVSSDDNode] at hnd
      | decomp w elems =>
        simp only [sddNodeToVSSDDNode, VSSDDNode.decomp.injEq] at hnd; subst hnd
        have haLt : a.val < elems.length := by simpa using a.isLt
        have hbLt : b.val < elems.length := by simpa using b.isLt
        cases hcomp idx w elems hndG (Fin.mk a.val haLt) (Fin.mk b.val hbLt) hab with | intro x hx =>
        have huR := hu.2; rw [RespectsSubtree, hndG] at huR
        cases huR.2 with | intro l hl => cases hl with | intro r hr' =>
        have hwV : (Vtree.node l r).Subtree v := by rw [<- hr'.1]; exact huR.1.trans hu.1
        refine Exists.intro x ?_
        have hgetA : (elems.map fun e => VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v w)
            e.2 (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v w))[a] =
            VSSDDElem.mk elems[a.val].1 (sddNodeOffset v G.nodes elems[a.val].1 - vtreeIdOfSubtree v w)
              elems[a.val].2 (sddNodeOffset v G.nodes elems[a.val].2 - vtreeIdOfSubtree v w) := by simp
        have hgetB : (elems.map fun e => VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - vtreeIdOfSubtree v w)
            e.2 (sddNodeOffset v G.nodes e.2 - vtreeIdOfSubtree v w))[b] =
            VSSDDElem.mk elems[b.val].1 (sddNodeOffset v G.nodes elems[b.val].1 - vtreeIdOfSubtree v w)
              elems[b.val].2 (sddNodeOffset v G.nodes elems[b.val].2 - vtreeIdOfSubtree v w) := by simp
        rw [hgetA, hgetB]; dsimp only
        have hsubA := hsubEval ho.1 hndG hr'.1 hwV hr'.2.1 elems[a.val] (List.getElem_mem haLt) x
        have hsubB := hsubEval ho.1 hndG hr'.1 hwV hr'.2.1 elems[b.val] (List.getElem_mem hbLt) x
        rw [<- hr'.1] at hsubA hsubB
        rw [hsubA, hsubB]
        exact hx
  have htrimP : IsTrimmedSDD G -> IsTrimmedVSSDD v (sddToVSSDD v G) := fun htrim idx k velems hr hnd => by
    have ho := sddToVSSDD_reachable_offset hresp hr
    cases ho.2 with | intro u hu =>
    cases hndG : G.nodes[idx]? with
    | none => simp [sddToVSSDD, hndG] at hnd
    | some ndG =>
      simp only [sddToVSSDD, List.getElem?_map, hndG, Option.map_some, Option.some.injEq] at hnd
      cases ndG with
      | const _ | lit _ _ => simp [sddNodeToVSSDDNode] at hnd
      | decomp w elems =>
        simp only [sddNodeToVSSDDNode, VSSDDNode.decomp.injEq] at hnd; subst hnd
        have htr := htrim idx w elems hndG
        cases htr.2 with | intro e he => cases he.2 with | intro x1 hx1 => cases hx1 with | intro x2 hxne =>
        have huR := hu.2; rw [RespectsSubtree, hndG] at huR
        cases huR.2 with | intro l hl => cases hl with | intro r hr' =>
        have hwV : (Vtree.node l r).Subtree v := by rw [<- hr'.1]; exact huR.1.trans hu.1
        let ku := vtreeIdOfSubtree v w
        let ve := VSSDDElem.mk e.1 (sddNodeOffset v G.nodes e.1 - ku) e.2 (sddNodeOffset v G.nodes e.2 - ku)
        refine And.intro (by simpa using htr.1)
          (Exists.intro ve (And.intro (List.mem_map_of_mem he.1) (Exists.intro x1 (Exists.intro x2 ?_))))
        dsimp only [ve, ku]; rw [hr'.1]
        rw [hsubEval ho.1 hndG hr'.1 hwV hr'.2.1 e he.1 x1,
          hsubEval ho.1 hndG hr'.1 hwV hr'.2.1 e he.1 x2]
        exact hxne
  exact And.intro (Nat.le_of_eq hsz.2.1) (And.intro hsz.2.1 (And.intro hsz.2.2
    (And.intro hrespV (And.intro hivr (And.intro hroot.2 (And.intro hcompP htrimP))))))

end SDDDominance

end PNP.NakamuraDN20VSSDDCore
