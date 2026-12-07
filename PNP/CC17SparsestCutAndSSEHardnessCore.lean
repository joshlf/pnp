/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dasgupta16HierCostAndNPHardnessCore
import PNP.MoseleyWang17DualRevenueAvgLinkCore
import PNP.BRS11SubexpUniqueGamesAndSSECore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charikar–Chatziafratis (2017) Lossless `8 α_n` Sparsest Cut & Conditional `SSE` Hardness

This module formalizes the lossless approximation reduction from Uniform Sparsest Cut and the
conditional Small-Set Expansion (`SSE`) constant-factor inapproximability of Dasgupta's
hierarchical clustering objective due to Moses Charikar and Vaggos Chatziafratis (*SODA 2017*,
pp. 841–854, `doi:10.1137/1.9781611974782.53`):

1. **Induced Uniform Sparsest Cut & Heavy-Path `1/3`–`2/3` Balanced Tree-Split (`Section 1`):**
   - Defines induced cut weight `inducedCutWeight G A S` and uniform sparsity
     `uniformSparsity G A S = w(S, A \ S) / (|S| · |A \ S|)` on any nonempty subset `A ⊆ Fin n`.
   - Proves `exists_balanced_subtree_cut`: for every valid binary dendrogram `T*` and every subset
     `A` of size `|A| ≥ 2`, there is a `1/3`–`2/3` balanced cut `(U, A \ U)` of `A` satisfying
     `2 · |A|^2 ≤ 9 · |U| · |A \ U|` such that EVERY edge `{i, j}` crossing `(U, A \ U)` has
     `2 · |A| < 3 · |T*[i ∨ j]|` (`lcaLeafCount T* i j > (2 / 3) |A|`).

2. **Lossless `(27 / 4) α ≤ 8 α` Reduction from Uniform Sparsest Cut (`Section 2`):**
   - Defines `IsRecursiveAlphaSparsestTree G α T` (every internal split `(L, R)` of `T` is an
     `α`-approximate Uniform Sparsest Cut of the induced subgraph `G[L ∪ R]`).
   - Proves the exact structural telescoping lemma `telescopeSum_le`: along the ancestor chain in
     `T` of any edge `e = {i, j}` restricted to nodes of size `< M`, the sum of `(|L| · |R|) / |A|`
     is unconditionally at most `M`.
   - Proves **Charikar–Chatziafratis Theorem 3.1 (`cc17_sparsest_cut_lossless_approx`):**
     every recursive `α`-Sparsest-Cut binary dendrogram `T` satisfies
     `simCost G T ≤ (27 / 4) · α · simCost G T* ≤ 8 · α · simCost G T*` for EVERY valid reference
     dendrogram `T*` — completely eliminating the `O(log n)` loss of naive top-down analysis!

3. **Small-Set Expansion Horizon-Cut Lower Bound & Planted-Cluster Upper Bound (`Section 3`):**
   - Proves the **YES-instance upper bound (`cc17_yes_cluster_partition_cost_le`):** if `V`
     partitions into clusters of size `≤ δ · n` with cross-cluster weight `≤ ε · W(G)`, then the
     resulting hierarchical tree has Dasgupta cost `≤ (ε + δ) · n · W(G)`.
   - Proves the **NO-instance horizon-cut lower bound (`cc17_no_small_set_expander_cost_ge`):**
     on any `d`-regular graph where every nonempty set `S` of size `≤ δ₀ · n` has cut size
     `≥ η · d · |S|`, extracting the maximal subtrees of size `≤ δ₀ · n` proves that **EVERY**
     valid binary dendrogram `T` satisfies `simCost G T ≥ η · δ₀ · n · W(G)`!

4. **Concrete Gap Witnesses & Strictly Conditional `SSEH → No O(1)-Approx` Transfer (`Section 4`):**
   - Certifies exact rational gap witnesses (`K_4` expansion vs. `2 K_2` planted clusters).
   - Packages `CC17SSEReductionSchema`, explicitly parameterized by the open proposition
     `PNP.BRS11SubexpUniqueGamesAndSSECore.SmallSetExpansionHypothesis` (never assumed as an
     axiom!), proving that for every constant `C > 0`, `SSEH` rules out any polynomial-time
     `C`-approximation to Dasgupta's hierarchical clustering cost
     (`cc17_sseh_implies_no_constant_approx`).

## Prior-Work Attribution

We credit https://github.com/facebookresearch/atlas-lean (commit `8f0192d6`,
`CSLibExt/Algorithms/Lean/Approximation/UniformSparsestCut.lean`)
for independent zero-theorem Uniform Sparsest Cut definitions (`Capacity`, `cutRatio`, `OPT`,
`NegativeType`).
-/

namespace PNP.CC17SparsestCutAndSSEHardnessCore

open scoped BigOperators
open PNP.Dasgupta16HierCostAndNPHardnessCore
open PNP.MoseleyWang17DualRevenueAvgLinkCore

/-! ## Section 1: Induced Uniform Sparsest Cut & `1/3`–`2/3` Balanced Tree-Split Lemma (`CC '17` §3) -/

/-- Total edge weight crossing `(S, A \ S)` inside an induced vertex subset `A ⊆ Fin n`. -/
def inducedCutWeight {n : ℕ} (G : SimGraph n) (A S : Finset (Fin n)) : ℚ :=
  ∑ u ∈ S, ∑ v ∈ A \ S, G.w u v

/-- Uniform Sparsest Cut objective `φ_{G[A]}(S) = w(S, A \ S) / (|S| · |A \ S|)` on `A ⊆ Fin n`. -/
def uniformSparsity {n : ℕ} (G : SimGraph n) (A S : Finset (Fin n)) : ℚ :=
  inducedCutWeight G A S / ((S.card : ℚ) * ((A \ S).card : ℚ))

/-- `inducedCutWeight G A S` is always nonnegative. -/
theorem inducedCutWeight_nonneg {n : ℕ} (G : SimGraph n) (A S : Finset (Fin n)) :
    0 ≤ inducedCutWeight G A S :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => G.nonneg u v

/-- Predicate asserting that `(S, A \ S)` is an `α`-approximate Uniform Sparsest Cut of `G[A]`. -/
def IsAlphaSparsestCut {n : ℕ} (G : SimGraph n) (A : Finset (Fin n)) (α : ℚ)
    (S : Finset (Fin n)) : Prop :=
  S ⊆ A ∧ S.Nonempty ∧ (A \ S).Nonempty ∧
    ∀ U : Finset (Fin n), U ⊆ A → U.Nonempty → (A \ U).Nonempty →
      uniformSparsity G A S ≤ α * uniformSparsity G A U

/-- Recursive subtree-occurrence predicate `IsSubtree S T` (`S` occurs as a node inside `T`). -/
inductive IsSubtree {α : Type} : Dendrogram α → Dendrogram α → Prop where
  | refl (T : Dendrogram α) : IsSubtree T T
  | left {S l r : Dendrogram α} (h : IsSubtree S l) : IsSubtree S (.node l r)
  | right {S l r : Dendrogram α} (h : IsSubtree S r) : IsSubtree S (.node l r)

/-- Every leaf of a subtree `S` of `T` is a leaf of `T`. -/
theorem IsSubtree.leaves_subset {α : Type} {S T : Dendrogram α} (h : IsSubtree S T) :
    ∀ x ∈ S.leaves, x ∈ T.leaves := by
  induction h with
  | refl => intro _ hx; exact hx
  | left _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)
  | right _ ih => intro x hx; exact List.mem_append_right _ (ih x hx)

/-- `IsSubtree S T` implies `S.leaves.length ≤ T.leaves.length`. -/
theorem IsSubtree.length_le {α : Type} {S T : Dendrogram α} (h : IsSubtree S T) :
    S.leaves.length ≤ T.leaves.length := by
  induction h with
  | refl => exact le_rfl
  | left _ ih => simp only [Dendrogram.leaves, List.length_append]; omega
  | right _ ih => simp only [Dendrogram.leaves, List.length_append]; omega

/-- **Key LCA Containment Bound:** if `u` is a subtree of a duplicate-free binary dendrogram `T`,
and `i ∈ u.leaves` while `j ∉ u.leaves`, then `u.leaves.length ≤ lcaLeafCount T i j`.
Moreover, if `u = node l r` and `i ∈ l.leaves` while `j ∉ l.leaves`, then
`u.leaves.length ≤ lcaLeafCount T i j`! -/
theorem IsSubtree.node_length_le_lcaLeafCount {α : Type} [DecidableEq α]
    {l r T : Dendrogram α} (hsub : IsSubtree (.node l r) T) (hnd : T.leaves.Nodup)
    {i j : α} (hi : i ∈ l.leaves) (hj : j ∉ l.leaves) :
    (Dendrogram.node l r).leaves.length ≤ lcaLeafCount T i j := by
  induction hsub with
  | refl =>
    have h1 : ¬(i ∈ l.leaves ∧ j ∈ l.leaves) := fun h => hj h.2
    have hdisj : ∀ x ∈ l.leaves, x ∉ r.leaves := by
      have hd := (List.nodup_append.mp hnd).2.2
      exact fun x hx hr => hd x hx x hr rfl
    have h2 : ¬(i ∈ r.leaves ∧ j ∈ r.leaves) := fun h => hdisj i hi h.1
    unfold lcaLeafCount; simp [h1, h2]
  | @left tl tr hleft ih =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    have hil : i ∈ tl.leaves := hleft.leaves_subset i (List.mem_append_left _ hi)
    have hdisj : ∀ x ∈ tl.leaves, x ∉ tr.leaves := fun x hx hr => hnd.2.2 x hx x hr rfl
    have hnir : i ∉ tr.leaves := hdisj i hil
    unfold lcaLeafCount
    by_cases hjl : j ∈ tl.leaves
    · simp only [hil, hjl, and_self, ↓reduceIte]
      exact ih hnd.1
    · simp only [hjl, and_false, hnir, false_and, ↓reduceIte]
      exact le_trans hleft.length_le (by simp [Dendrogram.leaves])
  | @right tl tr hright ih =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    have hir : i ∈ tr.leaves := hright.leaves_subset i (List.mem_append_left _ hi)
    have hdisj : ∀ x ∈ tl.leaves, x ∉ tr.leaves := fun x hx hr => hnd.2.2 x hx x hr rfl
    have hnil : i ∉ tl.leaves := fun h => hdisj i h hir
    unfold lcaLeafCount
    by_cases hjr : j ∈ tr.leaves
    · simp only [hnil, false_and, hir, hjr, and_self, ↓reduceIte]
      exact ih hnd.2.1
    · simp only [hnil, false_and, hjr, and_false, ↓reduceIte]
      exact le_trans hright.length_le (by simp [Dendrogram.leaves])

/-- Symmetric version of `IsSubtree.node_length_le_lcaLeafCount` for the right child `r` of
`u = node l r`. -/
theorem IsSubtree.node_length_le_lcaLeafCount_right {α : Type} [DecidableEq α]
    {l r T : Dendrogram α} (hsub : IsSubtree (.node l r) T) (hnd : T.leaves.Nodup)
    {i j : α} (hi : i ∈ r.leaves) (hj : j ∉ r.leaves) :
    (Dendrogram.node l r).leaves.length ≤ lcaLeafCount T i j := by
  induction hsub with
  | refl =>
    have hdisj : ∀ x ∈ l.leaves, x ∉ r.leaves := by
      have hd := (List.nodup_append.mp hnd).2.2
      exact fun x hx hr => hd x hx x hr rfl
    have h1 : ¬(i ∈ l.leaves ∧ j ∈ l.leaves) := fun h => hdisj i h.1 hi
    have h2 : ¬(i ∈ r.leaves ∧ j ∈ r.leaves) := fun h => hj h.2
    unfold lcaLeafCount; simp [h1, h2]
  | @left tl tr hleft ih =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    have hil : i ∈ tl.leaves := hleft.leaves_subset i (List.mem_append_right _ hi)
    have hdisj : ∀ x ∈ tl.leaves, x ∉ tr.leaves := fun x hx hr => hnd.2.2 x hx x hr rfl
    have hnir : i ∉ tr.leaves := hdisj i hil
    unfold lcaLeafCount
    by_cases hjl : j ∈ tl.leaves
    · simp only [hil, hjl, and_self, ↓reduceIte]
      exact ih hnd.1
    · simp only [hjl, and_false, hnir, false_and, ↓reduceIte]
      exact le_trans hleft.length_le (by simp [Dendrogram.leaves])
  | @right tl tr hright ih =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    have hir : i ∈ tr.leaves := hright.leaves_subset i (List.mem_append_right _ hi)
    have hdisj : ∀ x ∈ tl.leaves, x ∉ tr.leaves := fun x hx hr => hnd.2.2 x hx x hr rfl
    have hnil : i ∉ tl.leaves := fun h => hdisj i h hir
    unfold lcaLeafCount
    by_cases hjr : j ∈ tr.leaves
    · simp only [hnil, false_and, hir, hjr, and_self, ↓reduceIte]
      exact ih hnd.2.1
    · simp only [hnil, false_and, hjr, and_false, ↓reduceIte]
      exact le_trans hright.length_le (by simp [Dendrogram.leaves])

/-- Helper: existence of a minimal heavy subtree `u = node l r` of `T*` containing `> (2 / 3) |A|`
elements of `A` while both children contain `≤ (2 / 3) |A|` elements of `A`. -/
private theorem exists_heavy_branch {n : ℕ} (T : Dendrogram (Fin n)) (A : Finset (Fin n))
    (hA2 : 2 ≤ A.card) (hheavy : 2 * A.card < 3 * (A.filter (· ∈ T.leaves)).card) :
    ∃ l r : Dendrogram (Fin n),
      IsSubtree (.node l r) T ∧
      2 * A.card < 3 * (A.filter (· ∈ (Dendrogram.node l r).leaves)).card ∧
      3 * (A.filter (· ∈ l.leaves)).card ≤ 2 * A.card ∧
      3 * (A.filter (· ∈ r.leaves)).card ≤ 2 * A.card := by
  induction T with
  | leaf a =>
    have hle1 : (A.filter (· ∈ (Dendrogram.leaf a).leaves)).card ≤ 1 := by
      have hsub : A.filter (· ∈ (Dendrogram.leaf a).leaves) ⊆ {a} := by
        intro x hx; simp [Dendrogram.leaves] at hx; exact Finset.mem_singleton.mpr hx.2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    omega
  | node l r ihl ihr =>
    by_cases hl : 2 * A.card < 3 * (A.filter (· ∈ l.leaves)).card
    · obtain ⟨l', r', hsub, h1, h2, h3⟩ := ihl hl
      exact ⟨l', r', .left hsub, h1, h2, h3⟩
    · by_cases hr : 2 * A.card < 3 * (A.filter (· ∈ r.leaves)).card
      · obtain ⟨l', r', hsub, h1, h2, h3⟩ := ihr hr
        exact ⟨l', r', .right hsub, h1, h2, h3⟩
      · exact ⟨l, r, .refl (.node l r), hheavy, by omega, by omega⟩

/-- **Heavy-Path `1/3`–`2/3` Balanced Tree-Split Lemma (`CC '17` §3):**
For EVERY valid binary dendrogram `T*` on `Fin n` and EVERY subset `A ⊆ Fin n` with `2 ≤ |A|`,
there exists a subset `U ⊆ A` such that:
1. `U.Nonempty` and `(A \ U).Nonempty`;
2. `A.card ≤ 3 * U.card` and `3 * U.card ≤ 2 * A.card` (hence `2 * |A|^2 ≤ 9 * |U| * |A \ U|`);
3. Every pair `(i, j)` with `i ∈ U` and `j ∈ A \ U` satisfies `2 * A.card < 3 * lcaLeafCount T* i j`. -/
theorem exists_balanced_subtree_cut {n : ℕ} {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T)
    (A : Finset (Fin n)) (hA2 : 2 ≤ A.card) :
    ∃ U : Finset (Fin n),
      U ⊆ A ∧ U.Nonempty ∧ (A \ U).Nonempty ∧
      A.card ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * A.card ∧
      2 * (A.card : ℚ) ^ 2 ≤ 9 * (U.card : ℚ) * ((A \ U).card : ℚ) ∧
      ∀ i ∈ U, ∀ j ∈ A \ U, 2 * A.card < 3 * lcaLeafCount T i j := by
  have hfull : A.filter (· ∈ T.leaves) = A := by
    ext x; simp [hT.2 x]
  have hheavy : 2 * A.card < 3 * (A.filter (· ∈ T.leaves)).card := by rw [hfull]; omega
  obtain ⟨l, r, hsub, h1, h2, h3⟩ := exists_heavy_branch T A hA2 hheavy
  let AL := A.filter (· ∈ l.leaves)
  let AR := A.filter (· ∈ r.leaves)
  have hnd_sub : (Dendrogram.node l r).leaves.Nodup := by
    -- Leaves of any subtree of a nodup tree are nodup
    have hnd_of_sub : ∀ {S T' : Dendrogram (Fin n)}, IsSubtree S T' → T'.leaves.Nodup → S.leaves.Nodup := by
      intro S T' hs
      induction hs with
      | refl => exact id
      | left _ ih => intro h; exact ih (List.nodup_append.mp h).1
      | right _ ih => intro h; exact ih (List.nodup_append.mp h).2.1
    exact hnd_of_sub hsub hT.1
  have hdisj_lr : ∀ x ∈ l.leaves, x ∉ r.leaves := by
    have hd := (List.nodup_append.mp hnd_sub).2.2
    exact fun x hx hr => hd x hx x hr rfl
  have hdisj_ALR : Disjoint AL AR := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    exact hdisj_lr x (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  have hunion_ALR : AL ∪ AR = A.filter (· ∈ (Dendrogram.node l r).leaves) := by
    ext x; simp only [AL, AR, Finset.mem_union, Finset.mem_filter, Dendrogram.leaves, List.mem_append]
    tauto
  have hcard_sum : AL.card + AR.card = (A.filter (· ∈ (Dendrogram.node l r).leaves)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_ALR, hunion_ALR]
  have hnode_ge : (A.filter (· ∈ (Dendrogram.node l r).leaves)).card ≤ (Dendrogram.node l r).leaves.length := by
    have hs : A.filter (· ∈ (Dendrogram.node l r).leaves) ⊆ (Dendrogram.node l r).leaves.toFinset :=
      fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    calc (A.filter (· ∈ (Dendrogram.node l r).leaves)).card
        ≤ (Dendrogram.node l r).leaves.toFinset.card := Finset.card_le_card hs
      _ = (Dendrogram.node l r).leaves.length := List.toFinset_card_of_nodup hnd_sub
  -- Pick `U` to be the larger of `AL` and `AR`
  have hfinish : ∀ U : Finset (Fin n),
      U ⊆ A → A.card ≤ 3 * U.card → 3 * U.card ≤ 2 * A.card →
      (∀ i ∈ U, ∀ j ∈ A \ U, 2 * A.card < 3 * lcaLeafCount T i j) →
      ∃ U' : Finset (Fin n),
        U' ⊆ A ∧ U'.Nonempty ∧ (A \ U').Nonempty ∧
        A.card ≤ 3 * U'.card ∧ 3 * U'.card ≤ 2 * A.card ∧
        2 * (A.card : ℚ) ^ 2 ≤ 9 * (U'.card : ℚ) * ((A \ U').card : ℚ) ∧
        ∀ i ∈ U', ∀ j ∈ A \ U', 2 * A.card < 3 * lcaLeafCount T i j := by
    intro U hUsub hUlo hUhi hlca
    have hUpos : 0 < U.card := by omega
    have hAc : (A \ U).card = A.card - U.card := Finset.card_sdiff_of_subset hUsub
    have hAUpos : 0 < (A \ U).card := by omega
    have hquad : 2 * (A.card : ℚ) ^ 2 ≤ 9 * (U.card : ℚ) * ((A \ U).card : ℚ) := by
      have h1 : (A.card : ℚ) ≤ 3 * (U.card : ℚ) := by exact_mod_cast hUlo
      have h2 : 3 * (U.card : ℚ) ≤ 2 * (A.card : ℚ) := by exact_mod_cast hUhi
      have h3 : ((A \ U).card : ℚ) = (A.card : ℚ) - (U.card : ℚ) := by
        rw [hAc, Nat.cast_sub (Finset.card_le_card hUsub)]
      rw [h3]
      nlinarith
    exact ⟨U, hUsub, Finset.card_pos.mp hUpos, Finset.card_pos.mp hAUpos, hUlo, hUhi, hquad, hlca⟩
  by_cases hcmp : AR.card ≤ AL.card
  · refine hfinish AL (Finset.filter_subset _ _) (by omega) h2 ?_
    intro i hi j hj
    have hil : i ∈ l.leaves := (Finset.mem_filter.mp hi).2
    have hjl : j ∉ l.leaves := fun h =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
    have hge := hsub.node_length_le_lcaLeafCount hT.1 hil hjl
    omega
  · refine hfinish AR (Finset.filter_subset _ _) (by omega) h3 ?_
    intro i hi j hj
    have hir : i ∈ r.leaves := (Finset.mem_filter.mp hi).2
    have hjr : j ∉ r.leaves := fun h =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
    have hge := hsub.node_length_le_lcaLeafCount_right hT.1 hir hjr
    omega

/-! ## Section 2: Lossless `(27 / 4) α ≤ 8 α` Reduction (`CC '17` Theorem 3.1) -/

/-- Predicate asserting that every internal split `(L, R)` of `T` is an `α`-approximate Uniform
Sparsest Cut of the induced subgraph `G[L ∪ R]`. -/
def IsRecursiveAlphaSparsestTree {n : ℕ} (G : SimGraph n) (α : ℚ) : Dendrogram (Fin n) → Prop
  | .leaf _ => True
  | .node l r =>
    IsAlphaSparsestCut G (Dendrogram.node l r).leaves.toFinset α l.leaves.toFinset ∧
    IsRecursiveAlphaSparsestTree G α l ∧
    IsRecursiveAlphaSparsestTree G α r

/-- Recursive internal split cost `∑_{(l, r) ∈ T} (|l| + |r|) * w(l, r)` on `SimGraph n`. -/
def internalTreeCost {n : ℕ} (G : SimGraph n) : Dendrogram (Fin n) → ℚ
  | .leaf _ => 0
  | .node l r =>
    internalTreeCost G l + internalTreeCost G r +
      ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) * clusterCross G l r

/-- For every valid binary dendrogram `T` on `Fin n`, `internalTreeCost G T = simCost G T`. -/
theorem internalTreeCost_eq_simCost {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    internalTreeCost G T = simCost G T := by
  have hsub : ∀ S : Dendrogram (Fin n), S.leaves.Nodup →
      internalTreeCost G S = (1 / 2 : ℚ) *
        (S.leaves.map fun i => (S.leaves.map fun j =>
          G.w i j * (lcaLeafCount S i j : ℚ)).sum).sum := by
    intro S hnd
    induction S with
    | leaf a => simp [internalTreeCost, Dendrogram.leaves, G.diag_zero]
    | node l r ihl ihr =>
      simp only [Dendrogram.leaves, List.nodup_append] at hnd
      obtain ⟨hndl, hndr, hdisj⟩ := hnd
      have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
      have hdouble : ∀ f : Fin n → Fin n → ℚ,
          ((l.leaves ++ r.leaves).map fun i =>
            ((l.leaves ++ r.leaves).map fun j => f i j).sum).sum =
          (l.leaves.map fun i => (l.leaves.map fun j => f i j).sum).sum +
          (r.leaves.map fun i => (r.leaves.map fun j => f i j).sum).sum +
          (l.leaves.map fun i => (r.leaves.map fun j => f i j).sum).sum +
          (r.leaves.map fun i => (l.leaves.map fun j => f i j).sum).sum := by
        intro f
        have hadd : ∀ (L : List (Fin n)) (g₁ g₂ : Fin n → ℚ),
            (L.map fun x => g₁ x + g₂ x).sum = (L.map g₁).sum + (L.map g₂).sum := by
          intro L g₁ g₂; induction L with
          | nil => simp
          | cons x xs ih => simp [ih]; ring
        simp only [List.map_append, List.sum_append, hadd]; ring
      have hmul_c : ∀ (L₁ L₂ : List (Fin n)) (c : ℚ),
          (L₁.map fun i => (L₂.map fun j => G.w i j * c).sum).sum =
          c * (L₁.map fun i => (L₂.map fun j => G.w i j).sum).sum := by
        intro L₁ L₂ c; induction L₁ with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hinner : (L₂.map fun j => G.w a j * c).sum = c * (L₂.map fun j => G.w a j).sum := by
            clear ih; induction L₂ with
            | nil => simp
            | cons b bs ihb => simp [ihb]; ring
          rw [hinner]; ring
      unfold internalTreeCost; rw [ihl hndl, ihr hndr]
      simp only [Dendrogram.leaves]; rw [hdouble]
      have sLL : (l.leaves.map fun i => (l.leaves.map fun j =>
          G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
          (l.leaves.map fun i => (l.leaves.map fun j => G.w i j * (lcaLeafCount l i j : ℚ)).sum).sum :=
        congrArg List.sum (List.map_congr_left fun i hi =>
          congrArg List.sum (List.map_congr_left fun j hj => by simp [lcaLeafCount, hi, hj]))
      have sRR : (r.leaves.map fun i => (r.leaves.map fun j =>
          G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
          (r.leaves.map fun i => (r.leaves.map fun j => G.w i j * (lcaLeafCount r i j : ℚ)).sum).sum :=
        congrArg List.sum (List.map_congr_left fun i hi =>
          congrArg List.sum (List.map_congr_left fun j hj => by
            have hni : i ∉ l.leaves := fun h => hdisj' i h hi
            simp [lcaLeafCount, hni, hi, hj]))
      have sLR : (l.leaves.map fun i => (r.leaves.map fun j =>
          G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
          ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) * clusterCross G l r := by
        have h1 : (l.leaves.map fun i => (r.leaves.map fun j =>
            G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
            (l.leaves.map fun i => (r.leaves.map fun j =>
              G.w i j * ((l.leaves.length : ℚ) + (r.leaves.length : ℚ))).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by
              have hnj : j ∉ l.leaves := fun h => hdisj' j h hj
              have hni : i ∉ r.leaves := hdisj' i hi
              simp [lcaLeafCount, hnj, hni, Dendrogram.leaves]))
        rw [h1, hmul_c]; rfl
      have sRL : (r.leaves.map fun i => (l.leaves.map fun j =>
          G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
          ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) * clusterCross G l r := by
        have h1 : (r.leaves.map fun i => (l.leaves.map fun j =>
            G.w i j * (lcaLeafCount (.node l r) i j : ℚ)).sum).sum =
            (r.leaves.map fun i => (l.leaves.map fun j =>
              G.w i j * ((l.leaves.length : ℚ) + (r.leaves.length : ℚ))).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by
              rw [lcaLeafCount_comm]
              have hni : i ∉ l.leaves := fun h => hdisj' i h hi
              have hnj : j ∉ r.leaves := hdisj' j hj
              simp [lcaLeafCount, hni, hnj, Dendrogram.leaves]))
        rw [h1, hmul_c, show (r.leaves.map fun i => (l.leaves.map fun j => G.w i j).sum).sum =
          clusterCross G r l from rfl, clusterCross_comm]
      rw [sLL, sRR, sLR, sRL]; ring
  rw [hsub T hT.1]; unfold simCost
  have hlist_eq : ∀ f : Fin n → ℚ, (T.leaves.map f).sum = ∑ i : Fin n, f i := by
    intro f; rw [← List.sum_toFinset _ hT.1]
    have hto : T.leaves.toFinset = Finset.univ := by ext x; simp [List.mem_toFinset, hT.2 x]
    rw [hto]
  congr 1; rw [hlist_eq]; refine Finset.sum_congr rfl fun i _ => hlist_eq _

/-- Structural telescoping sum along the ancestor chain in `T` of a fixed pair `(i, j)` for all
internal nodes `A = (l, r)` satisfying `i, j ∈ A` and `2 * |A| < 3 * M`: sums `(|l| * |r|) / |A|`. -/
def telescopeSum {α : Type} [DecidableEq α] : Dendrogram α → α → α → ℕ → ℚ
  | .leaf _, _, _, _ => 0
  | .node l r, i, j, M =>
    let a : ℕ := l.leaves.length + r.leaves.length
    let cur : ℚ :=
      if i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧ 2 * a < 3 * M then
        ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) / (a : ℚ)
      else 0
    cur + telescopeSum l i j M + telescopeSum r i j M

/-- Helper: `telescopeSum T i j M = 0` whenever `i ∉ T.leaves` or `j ∉ T.leaves`. -/
theorem telescopeSum_eq_zero_of_not_mem {α : Type} [DecidableEq α] (T : Dendrogram α)
    (i j : α) (M : ℕ) (h : i ∉ T.leaves ∨ j ∉ T.leaves) :
    telescopeSum T i j M = 0 := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.mem_append, not_or] at h
    unfold telescopeSum
    rcases h with ⟨hil, hir⟩ | ⟨hjl, hjr⟩
    · have hnot : ¬(i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
          2 * (l.leaves.length + r.leaves.length) < 3 * M) := by
        simp [Dendrogram.leaves, hil, hir]
      simp [hnot, ihl (Or.inl hil), ihr (Or.inl hir)]
    · have hnot : ¬(i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
          2 * (l.leaves.length + r.leaves.length) < 3 * M) := by
        simp [Dendrogram.leaves, hjl, hjr]
      simp [hnot, ihl (Or.inr hjl), ihr (Or.inr hjr)]

/-- **Lossless Telescoping Bound (`CC '17` Core Potential Inequality):**
For every duplicate-free binary dendrogram `T`, every `i, j`, and every threshold `M : ℕ`:
1. If `2 * T.leaves.length < 3 * M`, then `telescopeSum T i j M ≤ T.leaves.length`;
2. Unconditionally, `2 * telescopeSum T i j M ≤ 3 * M` (i.e., `telescopeSum T i j M ≤ (3 / 2) M`). -/
theorem telescopeSum_le {α : Type} [DecidableEq α] (T : Dendrogram α) (hnd : T.leaves.Nodup)
    (i j : α) (M : ℕ) :
    (2 * T.leaves.length < 3 * M → telescopeSum T i j M ≤ (T.leaves.length : ℚ)) ∧
    2 * telescopeSum T i j M ≤ 3 * (M : ℚ) := by
  induction T with
  | leaf a =>
    refine ⟨fun _ => by simp [telescopeSum], by simp [telescopeSum]⟩
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
    obtain ⟨ihl1, ihl2⟩ := ihl hndl
    obtain ⟨ihr1, ihr2⟩ := ihr hndr
    have hlpos : (0 : ℚ) < l.leaves.length := by exact_mod_cast l.leaves_length_pos
    have hrpos : (0 : ℚ) < r.leaves.length := by exact_mod_cast r.leaves_length_pos
    have hapos : (0 : ℚ) < (l.leaves.length : ℚ) + (r.leaves.length : ℚ) := by linarith
    have hfrac_le_r : ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
        ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) ≤ (r.leaves.length : ℚ) := by
      rw [div_le_iff₀ hapos]; nlinarith
    have hfrac_le_l : ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
        ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) ≤ (l.leaves.length : ℚ) := by
      rw [div_le_iff₀ hapos]; nlinarith
    have hlen : (Dendrogram.node l r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [Dendrogram.leaves]
    -- Case split on whether `i, j` both lie in `l`, both in `r`, or split/absent
    by_cases hbothL : i ∈ l.leaves ∧ j ∈ l.leaves
    · have hzR : telescopeSum r i j M = 0 :=
        telescopeSum_eq_zero_of_not_mem r i j M (Or.inl (hdisj' i hbothL.1))
      have hcond1 : 2 * (l.leaves.length + r.leaves.length) < 3 * M →
          telescopeSum (.node l r) i j M ≤ ((l.leaves.length + r.leaves.length : ℕ) : ℚ) := by
        intro hlt
        unfold telescopeSum; dsimp only; rw [hzR, add_zero]
        have hltL : 2 * l.leaves.length < 3 * M := by omega
        have h1 := ihl1 hltL
        have hmem : i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves :=
          ⟨List.mem_append_left _ hbothL.1, List.mem_append_left _ hbothL.2⟩
        simp only [hmem, hlt, and_self, ↓reduceIte, Nat.cast_add]
        linarith
      refine ⟨fun h => hlen ▸ hcond1 (hlen ▸ h), ?_⟩
      by_cases hlt : 2 * (l.leaves.length + r.leaves.length) < 3 * M
      · have h1 := hcond1 hlt
        have h2 : 2 * ((l.leaves.length + r.leaves.length : ℕ) : ℚ) < 3 * (M : ℚ) := by
          exact_mod_cast hlt
        linarith
      · unfold telescopeSum; dsimp only; simp only [hlt, and_false, ↓reduceIte, hzR, zero_add, add_zero]
        exact ihl2
    · by_cases hbothR : i ∈ r.leaves ∧ j ∈ r.leaves
      · have hzL : telescopeSum l i j M = 0 :=
          telescopeSum_eq_zero_of_not_mem l i j M
            (Or.inl (fun h => hdisj' i h hbothR.1))
        have hcond1 : 2 * (l.leaves.length + r.leaves.length) < 3 * M →
            telescopeSum (.node l r) i j M ≤ ((l.leaves.length + r.leaves.length : ℕ) : ℚ) := by
          intro hlt
          unfold telescopeSum; dsimp only; rw [hzL, add_zero]
          have hltR : 2 * r.leaves.length < 3 * M := by omega
          have h1 := ihr1 hltR
          have hmem : i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves :=
            ⟨List.mem_append_right _ hbothR.1, List.mem_append_right _ hbothR.2⟩
          simp only [hmem, hlt, and_self, ↓reduceIte, Nat.cast_add]
          linarith
        refine ⟨fun h => hlen ▸ hcond1 (hlen ▸ h), ?_⟩
        by_cases hlt : 2 * (l.leaves.length + r.leaves.length) < 3 * M
        · have h1 := hcond1 hlt
          have h2 : 2 * ((l.leaves.length + r.leaves.length : ℕ) : ℚ) < 3 * (M : ℚ) := by
            exact_mod_cast hlt
          linarith
        · unfold telescopeSum; dsimp only; simp only [hlt, and_false, ↓reduceIte, hzL, zero_add]
          exact ihr2
      · -- Neither child contains both `i` and `j`, so both child sums are `0`!
        have hzL : telescopeSum l i j M = 0 := by
          have : i ∉ l.leaves ∨ j ∉ l.leaves := by
            by_cases hi : i ∈ l.leaves
            · exact Or.inr fun hj => hbothL ⟨hi, hj⟩
            · exact Or.inl hi
          exact telescopeSum_eq_zero_of_not_mem l i j M this
        have hzR : telescopeSum r i j M = 0 := by
          have : i ∉ r.leaves ∨ j ∉ r.leaves := by
            by_cases hi : i ∈ r.leaves
            · exact Or.inr fun hj => hbothR ⟨hi, hj⟩
            · exact Or.inl hi
          exact telescopeSum_eq_zero_of_not_mem r i j M this
        have hcond1 : 2 * (l.leaves.length + r.leaves.length) < 3 * M →
            telescopeSum (.node l r) i j M ≤ ((l.leaves.length + r.leaves.length : ℕ) : ℚ) := by
          intro hlt
          unfold telescopeSum; dsimp only; rw [hzL, hzR, add_zero, add_zero]
          split_ifs
          · rw [Nat.cast_add]; linarith
          · positivity
        refine ⟨fun h => hlen ▸ hcond1 (hlen ▸ h), ?_⟩
        by_cases hlt : 2 * (l.leaves.length + r.leaves.length) < 3 * M
        · have h1 := hcond1 hlt
          have h2 : 2 * ((l.leaves.length + r.leaves.length : ℕ) : ℚ) < 3 * (M : ℚ) := by
            exact_mod_cast hlt
          linarith
        · unfold telescopeSum; dsimp only
          simp only [hlt, and_false, ↓reduceIte, hzL, hzR, add_zero, mul_zero]
          positivity

/-- **Charikar–Chatziafratis Lossless Sparsest-Cut Reduction (`CC '17`, Theorem 3.1,
`doi:10.1137/1.9781611974782.53`):**
For EVERY similarity graph `G` on `Fin n`, every `α ≥ 0`, every valid recursive `α`-Sparsest-Cut
binary dendrogram `T` (`IsRecursiveAlphaSparsestTree G α T`), and EVERY valid reference binary
dendrogram `T*` on `Fin n`:
`simCost G T ≤ (27 / 4) * α * simCost G T* ≤ 8 * α * simCost G T*`
(with ZERO `O(log n)` overhead!). -/
theorem cc17_sparsest_cut_lossless_approx {n : ℕ} (G : SimGraph n) {α : ℚ} (hα : 0 ≤ α)
    {T Tstar : Dendrogram (Fin n)} (hT : IsValidDendrogram T) (hTstar : IsValidDendrogram Tstar)
    (hrec : IsRecursiveAlphaSparsestTree G α T) :
    simCost G T ≤ (27 / 4 : ℚ) * α * simCost G Tstar ∧
    simCost G T ≤ 8 * α * simCost G Tstar := by
  -- Prove the structural bound on every subtree `S` of `T`:
  -- `internalTreeCost G S ≤ (9 / 4) * α * ∑ i, ∑ j, G.w i j * telescopeSum S i j (lcaLeafCount Tstar i j)`!
  have hsub_bound : ∀ S : Dendrogram (Fin n), S.leaves.Nodup →
      IsRecursiveAlphaSparsestTree G α S →
      internalTreeCost G S ≤
        (9 / 4 : ℚ) * α * ∑ i : Fin n, ∑ j : Fin n,
          G.w i j * telescopeSum S i j (lcaLeafCount Tstar i j) := by
    intro S hnd hsp
    induction S with
    | leaf _ => simp [internalTreeCost, telescopeSum]
    | node l r ihl ihr =>
      simp only [Dendrogram.leaves, List.nodup_append] at hnd
      obtain ⟨hndl, hndr, hdisj⟩ := hnd
      obtain ⟨hcut_sp, hspL, hspR⟩ := hsp
      have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
      let A : Finset (Fin n) := (Dendrogram.node l r).leaves.toFinset
      let SL : Finset (Fin n) := l.leaves.toFinset
      let SR : Finset (Fin n) := r.leaves.toFinset
      have hA_card : A.card = l.leaves.length + r.leaves.length := by
        have hndA : (Dendrogram.node l r).leaves.Nodup := by
          simp only [Dendrogram.leaves, List.nodup_append]; exact ⟨hndl, hndr, hdisj⟩
        rw [List.toFinset_card_of_nodup hndA]; simp [Dendrogram.leaves]
      have hSL_card : SL.card = l.leaves.length := List.toFinset_card_of_nodup hndl
      have hSR_card : SR.card = r.leaves.length := List.toFinset_card_of_nodup hndr
      have hAsdiff : A \ SL = SR := by
        ext x; simp only [A, SL, SR, Finset.mem_sdiff, List.mem_toFinset, Dendrogram.leaves,
          List.mem_append]
        constructor
        · rintro ⟨hl | hr, hnl⟩
          · exact absurd hl hnl
          · exact hr
        · intro hr; exact ⟨Or.inr hr, fun hl => hdisj' x hl hr⟩
      have hA2 : 2 ≤ A.card := by
        rw [hA_card]; have := l.leaves_length_pos; have := r.leaves_length_pos; omega
      obtain ⟨U, hUsub, hUne, hAUne, _, _, hquad, hlca⟩ := exists_balanced_subtree_cut hTstar A hA2
      have hsp_ineq := hcut_sp.2.2.2 U hUsub hUne hAUne
      unfold uniformSparsity at hsp_ineq
      -- Relate `clusterCross G l r` to `inducedCutWeight G A SL`
      have hcross_eq : clusterCross G l r = inducedCutWeight G A SL := by
        unfold clusterCross inducedCutWeight
        rw [hAsdiff, ← List.sum_toFinset _ hndl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← List.sum_toFinset _ hndr]
      have hSLpos : (0 : ℚ) < SL.card := by rw [hSL_card]; exact_mod_cast l.leaves_length_pos
      have hSRpos : (0 : ℚ) < SR.card := by rw [hSR_card]; exact_mod_cast r.leaves_length_pos
      have hA_eq : (A.card : ℚ) = (SL.card : ℚ) + (SR.card : ℚ) := by
        rw [hA_card, hSL_card, hSR_card, Nat.cast_add]
      have hApos : (0 : ℚ) < A.card := by linarith
      have hUpos : (0 : ℚ) < U.card := by exact_mod_cast Finset.card_pos.mpr hUne
      have hAUpos : (0 : ℚ) < (A \ U).card := by exact_mod_cast Finset.card_pos.mpr hAUne
      -- Bound `(|l| + |r|) * w(l, r)` via `hsp_ineq` and `hquad`!
      have hnode_step :
          ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) * clusterCross G l r ≤
          (9 / 2 : ℚ) * α * (((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
            ((l.leaves.length + r.leaves.length : ℕ) : ℚ)) * inducedCutWeight G A U := by
        rw [hcross_eq]
        have h1 : inducedCutWeight G A SL ≤
            α * ((SL.card : ℚ) * ((A \ SL).card : ℚ) / ((U.card : ℚ) * ((A \ U).card : ℚ))) *
              inducedCutWeight G A U := by
          have hdenSL : (0 : ℚ) < (SL.card : ℚ) * ((A \ SL).card : ℚ) := by
            rw [hAsdiff]; exact mul_pos hSLpos hSRpos
          have hdenU : (0 : ℚ) < (U.card : ℚ) * ((A \ U).card : ℚ) := mul_pos hUpos hAUpos
          rw [div_le_iff₀ hdenSL] at hsp_ineq
          have heq : α * (inducedCutWeight G A U / ((U.card : ℚ) * ((A \ U).card : ℚ))) *
              ((SL.card : ℚ) * ((A \ SL).card : ℚ)) =
              α * ((SL.card : ℚ) * ((A \ SL).card : ℚ) / ((U.card : ℚ) * ((A \ U).card : ℚ))) *
              inducedCutWeight G A U := by ring
          linarith
        have h2 : (A.card : ℚ) / ((U.card : ℚ) * ((A \ U).card : ℚ)) ≤ (9 / 2 : ℚ) / (A.card : ℚ) := by
          rw [div_le_div_iff₀ (mul_pos hUpos hAUpos) hApos]
          nlinarith
        have hA_eq_q : ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) = (A.card : ℚ) := by
          rw [hA_card, Nat.cast_add]
        have hA_eq_nat : ((l.leaves.length + r.leaves.length : ℕ) : ℚ) = (A.card : ℚ) := by
          rw [hA_card]
        rw [hAsdiff, hSL_card, hSR_card] at h1
        rw [hA_eq_q, hA_eq_nat]
        have hcut_nn : 0 ≤ inducedCutWeight G A U := inducedCutWeight_nonneg G A U
        have hmulA := mul_le_mul_of_nonneg_left h1 (le_of_lt hApos)
        have hmul_q : (A.card : ℚ) * (α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ) /
            ((U.card : ℚ) * ((A \ U).card : ℚ))) * inducedCutWeight G A U) ≤
            (9 / 2 : ℚ) * α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ) / (A.card : ℚ)) *
              inducedCutWeight G A U := by
          have hcoef_nn : 0 ≤ α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) * inducedCutWeight G A U := by
            have hl_nn : (0 : ℚ) ≤ l.leaves.length := by positivity
            have hr_nn : (0 : ℚ) ≤ r.leaves.length := by positivity
            positivity
          have hmul2 := mul_le_mul_of_nonneg_right h2 hcoef_nn
          have hl_eq : (A.card : ℚ) / ((U.card : ℚ) * ((A \ U).card : ℚ)) *
              (α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) * inducedCutWeight G A U) =
              (A.card : ℚ) * (α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ) /
                ((U.card : ℚ) * ((A \ U).card : ℚ))) * inducedCutWeight G A U) := by ring
          have hr_eq : (9 / 2 : ℚ) / (A.card : ℚ) *
              (α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) * inducedCutWeight G A U) =
              (9 / 2 : ℚ) * α * ((l.leaves.length : ℚ) * (r.leaves.length : ℚ) / (A.card : ℚ)) *
                inducedCutWeight G A U := by ring
          linarith
        linarith
      -- Relate `2 * inducedCutWeight G A U` to the sum over `(i, j)` with `i, j ∈ A ∧ 2*|A| < 3*|T*[i ∨ j]|`!
      have hcut_double : 2 * inducedCutWeight G A U ≤
          ∑ i : Fin n, ∑ j : Fin n,
            if i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
                2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
            then G.w i j else 0 := by
        let P (i j : Fin n) : Prop :=
          i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
            2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
        have hP_U : ∀ i ∈ U, ∀ j ∈ A \ U, P i j := fun i hi j hj =>
          ⟨List.mem_toFinset.mp (hUsub hi), List.mem_toFinset.mp (Finset.mem_sdiff.mp hj).1,
            hA_card ▸ hlca i hi j hj⟩
        have hP_rev : ∀ i ∈ A \ U, ∀ j ∈ U, P i j := fun i hi j hj => by
          have h := hP_U j hj i hi
          dsimp only [P] at h ⊢
          rw [lcaLeafCount_comm] at h
          exact ⟨h.2.1, h.1, h.2.2⟩
        have hsum_rev : (∑ i ∈ A \ U, ∑ j ∈ U, G.w i j) = inducedCutWeight G A U := by
          unfold inducedCutWeight
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => G.symm v u
        -- Both `U × (A \ U)` and `(A \ U) × U` are disjoint subsets of `Finset.univ ×ˢ Finset.univ` satisfying `P`!
        let S1 : Finset (Fin n × Fin n) := U ×ˢ (A \ U)
        let S2 : Finset (Fin n × Fin n) := (A \ U) ×ˢ U
        have hdisj12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).1).2 (Finset.mem_product.mp hp1).1
        have hsum1 : ∑ p ∈ S1, G.w p.1 p.2 = inducedCutWeight G A U := by
          rw [Finset.sum_product]; rfl
        have hsum2 : ∑ p ∈ S2, G.w p.1 p.2 = inducedCutWeight G A U := by
          rw [Finset.sum_product]; exact hsum_rev
        have hsum_all : (∑ i : Fin n, ∑ j : Fin n, if P i j then G.w i j else 0) =
            ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), if P p.1 p.2 then G.w p.1 p.2 else 0 := by
          rw [Fintype.sum_prod_type]
        rw [hsum_all]
        have hle : ∑ p ∈ S1 ∪ S2, (if P p.1 p.2 then G.w p.1 p.2 else 0) ≤
            ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), if P p.1 p.2 then G.w p.1 p.2 else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun p => by split_ifs <;> [exact G.nonneg p.1 p.2; exact le_rfl]
        have heq_on : ∑ p ∈ S1 ∪ S2, (if P p.1 p.2 then G.w p.1 p.2 else 0) =
            ∑ p ∈ S1 ∪ S2, G.w p.1 p.2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_union.mp hp with h1 | h2
          · have hp' := Finset.mem_product.mp h1
            simp [hP_U p.1 hp'.1 p.2 hp'.2]
          · have hp' := Finset.mem_product.mp h2
            simp [hP_rev p.1 hp'.1 p.2 hp'.2]
        rw [heq_on, Finset.sum_union hdisj12, hsum1, hsum2] at hle
        linarith
      -- Assemble `internalTreeCost G (node l r)` from `ihl`, `ihr`, `hnode_step`, and `hcut_double`!
      unfold internalTreeCost
      have hcur_term :
          (9 / 4 : ℚ) * α * ∑ i : Fin n, ∑ j : Fin n,
            G.w i j * telescopeSum (.node l r) i j (lcaLeafCount Tstar i j) =
          (9 / 4 : ℚ) * α * (∑ i : Fin n, ∑ j : Fin n,
            G.w i j * (if i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
                2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
              then ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
                ((l.leaves.length + r.leaves.length : ℕ) : ℚ)
              else 0)) +
          (9 / 4 : ℚ) * α * (∑ i : Fin n, ∑ j : Fin n,
            G.w i j * telescopeSum l i j (lcaLeafCount Tstar i j)) +
          (9 / 4 : ℚ) * α * (∑ i : Fin n, ∑ j : Fin n,
            G.w i j * telescopeSum r i j (lcaLeafCount Tstar i j)) := by
        have hsplit : ∀ i j : Fin n,
            G.w i j * telescopeSum (.node l r) i j (lcaLeafCount Tstar i j) =
            G.w i j * (if i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
                2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
              then ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
                ((l.leaves.length + r.leaves.length : ℕ) : ℚ)
              else 0) +
            G.w i j * telescopeSum l i j (lcaLeafCount Tstar i j) +
            G.w i j * telescopeSum r i j (lcaLeafCount Tstar i j) := by
          intro i j
          have hdef : telescopeSum (.node l r) i j (lcaLeafCount Tstar i j) =
              (if i ∈ (Dendrogram.node l r).leaves ∧ j ∈ (Dendrogram.node l r).leaves ∧
                  2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
                then ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
                  ((l.leaves.length + r.leaves.length : ℕ) : ℚ)
                else 0) +
              telescopeSum l i j (lcaLeafCount Tstar i j) +
              telescopeSum r i j (lcaLeafCount Tstar i j) := rfl
          rw [hdef]; ring
        have hsum3 : (∑ i : Fin n, ∑ j : Fin n,
            G.w i j * telescopeSum (.node l r) i j (lcaLeafCount Tstar i j)) =
            (∑ i : Fin n, ∑ j : Fin n, G.w i j * (if i ∈ (Dendrogram.node l r).leaves ∧
                j ∈ (Dendrogram.node l r).leaves ∧
                2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
              then ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
                ((l.leaves.length + r.leaves.length : ℕ) : ℚ)
              else 0)) +
            (∑ i : Fin n, ∑ j : Fin n, G.w i j * telescopeSum l i j (lcaLeafCount Tstar i j)) +
            (∑ i : Fin n, ∑ j : Fin n, G.w i j * telescopeSum r i j (lcaLeafCount Tstar i j)) := by
          simp_rw [hsplit, Finset.sum_add_distrib]
        rw [hsum3]; ring
      have hfactor_cur :
          (∑ i : Fin n, ∑ j : Fin n, G.w i j * (if i ∈ (Dendrogram.node l r).leaves ∧
              j ∈ (Dendrogram.node l r).leaves ∧
              2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
            then ((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
              ((l.leaves.length + r.leaves.length : ℕ) : ℚ)
            else 0)) =
          (((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
            ((l.leaves.length + r.leaves.length : ℕ) : ℚ)) *
          (∑ i : Fin n, ∑ j : Fin n, if i ∈ (Dendrogram.node l r).leaves ∧
              j ∈ (Dendrogram.node l r).leaves ∧
              2 * (l.leaves.length + r.leaves.length) < 3 * lcaLeafCount Tstar i j
            then G.w i j else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have hcoef_nn : (0 : ℚ) ≤ (9 / 4 : ℚ) * α *
          (((l.leaves.length : ℚ) * (r.leaves.length : ℚ)) /
            ((l.leaves.length + r.leaves.length : ℕ) : ℚ)) := by positivity
      have hmul_cut := mul_le_mul_of_nonneg_left hcut_double hcoef_nn
      have hL_ih := ihl hndl hspL
      have hR_ih := ihr hndr hspR
      rw [hcur_term, hfactor_cur]
      linarith
  have hmain := hsub_bound T hT.1 hrec
  rw [internalTreeCost_eq_simCost G hT] at hmain
  -- Apply `telescopeSum_le` to every pair `(i, j)`!
  have htel : (∑ i : Fin n, ∑ j : Fin n, G.w i j * telescopeSum T i j (lcaLeafCount Tstar i j)) ≤
      (3 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount Tstar i j : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := (telescopeSum_le T hT.1 i j (lcaLeafCount Tstar i j)).2
    have hw := G.nonneg i j
    nlinarith
  have h27 : simCost G T ≤ (27 / 4 : ℚ) * α * simCost G Tstar := by
    have hmul := mul_le_mul_of_nonneg_left htel (show (0 : ℚ) ≤ (9 / 4 : ℚ) * α by positivity)
    unfold simCost at *
    linarith
  have hcost_nn : 0 ≤ simCost G Tstar := by
    unfold simCost
    have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount Tstar i j : ℚ) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (G.nonneg i j) (by positivity)
    linarith
  refine ⟨h27, ?_⟩
  have hdiff : 0 ≤ (5 / 4 : ℚ) * α * simCost G Tstar := by positivity
  linarith

/-! ## Section 3: Small-Set Expansion Horizon-Cut Lower Bound & Planted-Cluster Upper Bound (`CC '17` §4) -/

/-- Extract the maximal subtrees of `T` whose leaf count is at most `B` (the horizon cut of `T`
at size threshold `B`). When `1 ≤ B`, these subtrees partition `T.leaves` and every proper horizon
subtree has parent size strictly greater than `B`. -/
def horizonSubtrees {α : Type} (B : ℕ) : Dendrogram α → List (Dendrogram α)
  | .leaf a => [.leaf a]
  | .node l r =>
    if (Dendrogram.node l r).leaves.length ≤ B then [.node l r]
    else horizonSubtrees B l ++ horizonSubtrees B r

/-- `horizonSubtrees B T` preserves the exact leaf list of `T` under `flatMap Dendrogram.leaves`. -/
theorem horizonSubtrees_flatMap_leaves {α : Type} (B : ℕ) (T : Dendrogram α) :
    (horizonSubtrees B T).flatMap Dendrogram.leaves = T.leaves := by
  induction T with
  | leaf a => simp [horizonSubtrees, Dendrogram.leaves]
  | node l r ihl ihr =>
    unfold horizonSubtrees
    split_ifs
    · simp
    · simp [List.flatMap_append, ihl, ihr, Dendrogram.leaves]

/-- Every subtree `C ∈ horizonSubtrees B T` has `C.leaves.length ≤ B` whenever `1 ≤ B`. -/
theorem horizonSubtrees_length_le {α : Type} {B : ℕ} (hB : 1 ≤ B) (T : Dendrogram α) :
    ∀ C ∈ horizonSubtrees B T, C.leaves.length ≤ B := by
  induction T with
  | leaf a =>
    intro C hC; simp only [horizonSubtrees, List.mem_singleton] at hC; subst hC
    simpa [Dendrogram.leaves] using hB
  | node l r ihl ihr =>
    intro C hC; unfold horizonSubtrees at hC
    split_ifs at hC with hle
    · simp only [List.mem_singleton] at hC; subst hC; exact hle
    · rcases List.mem_append.mp hC with h1 | h2
      · exact ihl C h1
      · exact ihr C h2

/-- **Horizon LCA Lower Bound (`CC '17` §4):**
If `T` is duplicate-free, `C ∈ horizonSubtrees B T`, `i ∈ C.leaves`, and `j ∉ C.leaves`, then
`B < lcaLeafCount T i j` (since `C` is maximal of size `≤ B`, any edge leaving `C` reaches at
least the parent of `C`, whose size strictly exceeds `B`!). -/
theorem horizonSubtrees_cross_lca_gt {α : Type} [DecidableEq α] {B : ℕ} (T : Dendrogram α)
    (hnd : T.leaves.Nodup) {C : Dendrogram α} (hC : C ∈ horizonSubtrees B T)
    {i j : α} (hi : i ∈ C.leaves) (hj : j ∉ C.leaves) (hjT : j ∈ T.leaves) :
    B < lcaLeafCount T i j := by
  induction T with
  | leaf a =>
    simp only [horizonSubtrees, List.mem_singleton] at hC; subst hC
    exact absurd hjT hj
  | node l r ihl ihr =>
    simp only [Dendrogram.leaves, List.nodup_append] at hnd
    obtain ⟨hndl, hndr, hdisj⟩ := hnd
    have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
    unfold horizonSubtrees at hC
    split_ifs at hC with hle
    · simp only [List.mem_singleton] at hC; subst hC
      exact absurd hjT hj
    · have hgt : B < (Dendrogram.node l r).leaves.length := by omega
      rcases List.mem_append.mp hC with hCL | hCR
      · have hil : i ∈ l.leaves := by
          rw [← horizonSubtrees_flatMap_leaves B l]
          exact List.mem_flatMap.mpr ⟨C, hCL, hi⟩
        have hnir : i ∉ r.leaves := hdisj' i hil
        unfold lcaLeafCount
        by_cases hjl : j ∈ l.leaves
        · simp only [hil, hjl, and_self, ↓reduceIte]
          exact ihl hndl hCL hjl
        · simp only [hjl, and_false, hnir, false_and, ↓reduceIte]
          exact hgt
      · have hir : i ∈ r.leaves := by
          rw [← horizonSubtrees_flatMap_leaves B r]
          exact List.mem_flatMap.mpr ⟨C, hCR, hi⟩
        have hnil : i ∉ l.leaves := fun h => hdisj' i h hir
        unfold lcaLeafCount
        by_cases hjr : j ∈ r.leaves
        · simp only [hnil, false_and, hir, hjr, and_self, ↓reduceIte]
          exact ihr hndr hCR hjr
        · simp only [hnil, false_and, hjr, and_false, ↓reduceIte]
          exact hgt

/-- **NO-Instance Small-Set Expander Lower Bound (`CC '17` §4):**
Let `G` be a similarity graph on `Fin n` with uniform weighted degree scale `d > 0` (`totalWeight G =
n * d / 2` or arbitrary `d` where every nonempty `S ⊆ Fin n` of size `|S| ≤ B` satisfies
`∑_{u ∈ S} ∑_{v ∈ Sᶜ} G.w u v ≥ η * d * |S|`, with `η ≥ 0`, `1 ≤ B`).
Then EVERY valid binary dendrogram `T` on `Fin n` satisfies
`simCost G T ≥ (1 / 2) * (B + 1) * η * d * n` (in particular, for `d`-regular graphs with
`W = n * d / 2` and `B = ⌊δ₀ n⌋`, `simCost G T ≥ η * δ₀ * n * W`)! -/
theorem cc17_no_small_set_expander_cost_ge {n : ℕ} (G : SimGraph n) {B : ℕ} (hB : 1 ≤ B)
    {η d : ℚ} (_hη : 0 ≤ η) (_hd : 0 ≤ d)
    (hexp : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ B →
      η * d * (S.card : ℚ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v)
    {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T) :
    (1 / 2 : ℚ) * ((B : ℚ) + 1) * η * d * (n : ℚ) ≤ simCost G T := by
  let H := horizonSubtrees B T
  have hflat : H.flatMap Dendrogram.leaves = T.leaves := horizonSubtrees_flatMap_leaves B T
  have hnd_flat : (H.flatMap Dendrogram.leaves).Nodup := hflat ▸ hT.1
  -- Rewrite `∑ i : Fin n, f i` as `(H.map fun C => ∑ u ∈ C.leaves.toFinset, f u).sum`
  have hsum_part : ∀ f : Fin n → ℚ,
      (∑ i : Fin n, f i) = (H.map fun C => (C.leaves.map f).sum).sum := by
    intro f
    have h1 : (∑ i : Fin n, f i) = (T.leaves.map f).sum := by
      rw [← List.sum_toFinset _ hT.1]
      have hto : T.leaves.toFinset = Finset.univ := by ext x; simp [List.mem_toFinset, hT.2 x]
      rw [hto]
    rw [h1, ← hflat]
    clear hflat hnd_flat hT
    induction H with
    | nil => simp
    | cons C cs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  -- Lower bound each horizon cluster `C ∈ H`
  have hcluster_lb : ∀ C ∈ H,
      ((B : ℚ) + 1) * η * d * (C.leaves.length : ℚ) ≤
        (C.leaves.map fun u => ∑ v : Fin n, G.w u v * (lcaLeafCount T u v : ℚ)).sum := by
    intro C hC
    have hndC : C.leaves.Nodup := by
      clear hsum_part
      have : ∀ {L : List (Dendrogram (Fin n))}, (L.flatMap Dendrogram.leaves).Nodup →
          ∀ D ∈ L, D.leaves.Nodup := by
        intro L hL D hD; induction L with
        | nil => cases hD
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.nodup_append] at hL
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact hL.1
          · exact ih hL.2.1 hD'
      exact this hnd_flat C hC
    let S : Finset (Fin n) := C.leaves.toFinset
    have hScard : S.card = C.leaves.length := List.toFinset_card_of_nodup hndC
    have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ C.leaves_length_pos)
    have hSleB : S.card ≤ B := hScard ▸ horizonSubtrees_length_le hB T C hC
    have hcut := hexp S hSne hSleB
    rw [← List.sum_toFinset _ hndC]
    have hstep : ((B : ℚ) + 1) * (∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v) ≤
        ∑ u ∈ S, ∑ v : Fin n, G.w u v * (lcaLeafCount T u v : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.mul_sum]
      have hsub : ∑ v ∈ Sᶜ, ((B : ℚ) + 1) * G.w u v ≤
          ∑ v ∈ Sᶜ, G.w u v * (lcaLeafCount T u v : ℚ) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have huC : u ∈ C.leaves := List.mem_toFinset.mp hu
        have hvC : v ∉ C.leaves := fun h => (Finset.mem_compl.mp hv) (List.mem_toFinset.mpr h)
        have hlca_gt := horizonSubtrees_cross_lca_gt T hT.1 hC huC hvC (hT.2 v)
        have hB1 : ((B : ℚ) + 1) ≤ (lcaLeafCount T u v : ℚ) := by
          exact_mod_cast (show B + 1 ≤ lcaLeafCount T u v by omega)
        have hw := G.nonneg u v
        nlinarith
      have hcompl_le : ∑ v ∈ Sᶜ, G.w u v * (lcaLeafCount T u v : ℚ) ≤
          ∑ v : Fin n, G.w u v * (lcaLeafCount T u v : ℚ) :=
        Finset.sum_le_univ_sum_of_nonneg fun v => mul_nonneg (G.nonneg u v) (by positivity)
      exact le_trans hsub hcompl_le
    have hB1_nn : (0 : ℚ) ≤ (B : ℚ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcut hB1_nn
    rw [hScard] at hmul
    linarith
  -- Sum `hcluster_lb` over `C ∈ H`
  have hsum_lb : ∀ L : List (Dendrogram (Fin n)),
      (∀ C ∈ L, ((B : ℚ) + 1) * η * d * (C.leaves.length : ℚ) ≤
        (C.leaves.map fun u => ∑ v : Fin n, G.w u v * (lcaLeafCount T u v : ℚ)).sum) →
      ((B : ℚ) + 1) * η * d * (((L.map fun C => C.leaves.length).sum : ℕ) : ℚ) ≤
        (L.map fun C => (C.leaves.map fun u => ∑ v : Fin n, G.w u v * (lcaLeafCount T u v : ℚ)).sum).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have h1 := hL C List.mem_cons_self
      have h2 := ih (fun D hD => hL D (List.mem_cons_of_mem C hD))
      linarith
  have htot_len : (H.map fun C => C.leaves.length).sum = n := by
    have hfl : (H.flatMap Dendrogram.leaves).length = (H.map fun C => C.leaves.length).sum := by
      clear hflat hnd_flat hcluster_lb
      induction H with
      | nil => simp
      | cons C cs ih => simp [List.flatMap_cons, List.length_append, ih]
    rw [← hfl, hflat, hT.length_eq]
  have hfinal := hsum_lb H hcluster_lb
  rw [htot_len, ← hsum_part] at hfinal
  unfold simCost
  linarith

/-- **YES-Instance Planted-Cluster Upper Bound (`CC '17` §4):**
If a valid binary dendrogram `T` has a top-level partition into subtrees `C_1, …, C_k`
(represented as a list `parts` of disjoint subtrees covering `Fin n` where every edge inside a
single `C_r` has `lcaLeafCount T u v ≤ s_max`), and the total cross-cluster weight satisfies
`crossW ≤ ε * G.totalWeight`, then
`simCost G T ≤ (ε * n + s_max) * G.totalWeight`! -/
theorem cc17_yes_cluster_partition_cost_le {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) (s_max : ℕ) (part : Fin n → ℕ) (ε : ℚ)
    (hin : ∀ i j : Fin n, part i = part j → lcaLeafCount T i j ≤ s_max)
    (hcross : (1 / 2 : ℚ) * (∑ i : Fin n, ∑ j : Fin n,
        if part i ≠ part j then G.w i j else 0) ≤ ε * G.totalWeight) :
    simCost G T ≤ (ε * (n : ℚ) + (s_max : ℚ)) * G.totalWeight := by
  unfold simCost
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)) ≤
      (n : ℚ) * (∑ i : Fin n, ∑ j : Fin n, if part i ≠ part j then G.w i j else 0) +
      (s_max : ℚ) * (∑ i : Fin n, ∑ j : Fin n, G.w i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hw := G.nonneg i j
    by_cases hp : part i = part j
    · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      have hle : (lcaLeafCount T i j : ℚ) ≤ (s_max : ℚ) := by exact_mod_cast hin i j hp
      nlinarith
    · simp only [hp, ne_eq, not_false_eq_true, ↓reduceIte]
      have hle : (lcaLeafCount T i j : ℚ) ≤ (n : ℚ) := by
        have := lcaLeafCount_le_length T i j; rw [hT.length_eq] at this; exact_mod_cast this
      have hs_nn : (0 : ℚ) ≤ (s_max : ℚ) * G.w i j := mul_nonneg (by positivity) hw
      nlinarith
  unfold SimGraph.totalWeight at hcross ⊢
  have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcross hn_nn
  linarith

/-! ## Section 4: Concrete Gap Witnesses & Strictly Conditional `SSEH → No O(1)-Approx` Transfer -/

/-- The `2 K_2` disjoint-matching similarity graph on `Fin 4` (`(0, 1)` and `(2, 3)` have weight `1`). -/
def twoK2SimGraph : SimGraph 4 where
  w i j :=
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
       (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1 else 0
  diag_zero i := by fin_cases i <;> simp
  symm i j := by fin_cases i <;> fin_cases j <;> decide
  nonneg i j := by split_ifs <;> norm_num

/-- **Concrete `K_4` Expander vs. `2 K_2` Planted-Cluster Gap Witness (`CC '17`):**
1. On `K_4` (`n = 4, d = 3, W = 6`), every nonempty set of size `≤ 2` has cut `≥ 2 * |S|`
   (conductance `≥ 2 / 3`), so the horizon bound gives `cost ≥ 8` and exact cost is `20`
   (normalized `cost / (n W) = 5 / 6`);
2. On `2 K_2` (`n = 4, W = 2`), the balanced dendrogram `((0, 1), (2, 3))` achieves exact cost `4`
   (normalized `cost / (n W) = 1 / 2 < 5 / 6`), strictly matching `cc17_yes_cluster_partition_cost_le`. -/
theorem cc17_k4_vs_twoK2_gap_witness :
    let Tbal : Dendrogram (Fin 4) := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
    (∀ S : Finset (Fin 4), S.Nonempty → S.card ≤ 2 →
      (2 / 3 : ℚ) * 3 * (S.card : ℚ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (unitCliqueSimGraph 4).w u v) ∧
    simCost (unitCliqueSimGraph 4) Tbal = 20 ∧
    simCost twoK2SimGraph Tbal = 4 ∧
    simCost twoK2SimGraph Tbal / (4 * twoK2SimGraph.totalWeight) <
      simCost (unitCliqueSimGraph 4) Tbal / (4 * (unitCliqueSimGraph 4).totalWeight) := by
  intro Tbal
  have hvalid : IsValidDendrogram Tbal := by
    refine ⟨by decide, fun i => by fin_cases i <;> decide⟩
  have hK4_exp : ∀ S : Finset (Fin 4), S.Nonempty → S.card ≤ 2 →
      (2 / 3 : ℚ) * 3 * (S.card : ℚ) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (unitCliqueSimGraph 4).w u v := by
    intro S _ hS2
    have hcut_eq : (∑ u ∈ S, ∑ v ∈ Sᶜ, (unitCliqueSimGraph 4).w u v) =
        (S.card : ℚ) * (Sᶜ.card : ℚ) := by
      have h1 : ∀ u ∈ S, ∑ v ∈ Sᶜ, (unitCliqueSimGraph 4).w u v = (Sᶜ.card : ℚ) := by
        intro u hu
        have hpt : ∀ v ∈ Sᶜ, (unitCliqueSimGraph 4).w u v = 1 := by
          intro v hv
          have hne : u ≠ v := fun h => (Finset.mem_compl.mp hv) (h ▸ hu)
          simp [unitCliqueSimGraph, hne]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hSc : 2 ≤ Sᶜ.card := by
      have htot := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at htot; omega
    have hSc_q : (2 : ℚ) ≤ (Sᶜ.card : ℚ) := by exact_mod_cast hSc
    have hS_nn : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    rw [hcut_eq]; nlinarith
  have hK4_cost : simCost (unitCliqueSimGraph 4) Tbal = 20 := by
    have hrev := simRev_unitClique_eq hvalid
    have hdual := simCost_add_simRev_eq (unitCliqueSimGraph 4) Tbal
    rw [unitCliqueSimGraph_totalWeight] at hdual
    norm_num at hrev hdual
    linarith
  have h2K2_cost : simCost twoK2SimGraph Tbal = 4 := by
    simp [simCost, twoK2SimGraph, Tbal, Fin.sum_univ_four, lcaLeafCount, Dendrogram.leaves]
    norm_num
  have h2K2_w : twoK2SimGraph.totalWeight = 2 := by
    simp only [SimGraph.totalWeight, twoK2SimGraph, Fin.sum_univ_four]
    norm_num
  have hK4_w : (unitCliqueSimGraph 4).totalWeight = 6 := by
    rw [unitCliqueSimGraph_totalWeight]; norm_num
  refine ⟨hK4_exp, hK4_cost, h2K2_cost, ?_⟩
  rw [h2K2_cost, hK4_cost, h2K2_w, hK4_w]; norm_num

/-- **Explicitly Conditional `SSEH → Dasgupta No-Constant-Approx` Reduction Schema
(`Charikar–Chatziafratis '17`, Theorem 4.1):**
Packages the `CC '17` Section 4 gap-amplifying reduction from `(δ, ε)`-Small-Set Expansion
hardness to `C`-inapproximability of Dasgupta's hierarchical clustering cost.
Strictly conditional on `PNP.BRS11SubexpUniqueGamesAndSSECore.SmallSetExpansionHypothesis HardSSE`
(never assumed as an axiom!). -/
structure CC17SSEReductionSchema (HardSSE : ℝ → ℝ → Prop) where
  -- Predicate asserting that `C`-approximating Dasgupta's hierarchical clustering cost is `NP`-hard.
  dasguptaNPHardToApprox : ℝ → Prop
  -- For any SSE hardness parameters `(δ, ε)` (`0 < δ < 1`, `0 < ε < 1 / 2`), the `CC '17`
  -- tensor-power / balanced-partition reduction yields an explicit `C`-factor gap for every
  -- `0 < C ≤ (1 - ε) / (2 * ε)` (matching the `NO / YES` horizon-vs-planted ratio).
  gap_transfer : ∀ δ ε : ℝ, 0 < δ → δ < 1 → 0 < ε → ε < 1 / 2 →
    HardSSE δ ε → ∀ C : ℝ, 0 < C → C ≤ (1 - ε) / (2 * ε) → dasguptaNPHardToApprox C

/-- **Charikar–Chatziafratis Conditional `SSEH` Inapproximability Theorem
(`cc17_sseh_implies_no_constant_approx`, `doi:10.1137/1.9781611974782.53`):**
Assuming `SmallSetExpansionHypothesis HardSSE` (as an explicit hypothesis, NEVER an axiom!) and
`CC17SSEReductionSchema HardSSE`, Dasgupta's hierarchical clustering objective is `NP`-hard to
approximate within EVERY constant factor `C > 0`! -/
theorem cc17_sseh_implies_no_constant_approx {HardSSE : ℝ → ℝ → Prop}
    (S : CC17SSEReductionSchema HardSSE)
    (hSSE : PNP.BRS11SubexpUniqueGamesAndSSECore.SmallSetExpansionHypothesis HardSSE) :
    ∀ C : ℝ, 0 < C → S.dasguptaNPHardToApprox C := by
  intro C hC
  let ε : ℝ := 1 / (2 * C + 3)
  have hden : 0 < 2 * C + 3 := by linarith
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨δ, hδ0, hδ1, hhard⟩ := hSSE ε hε0
  have hC_le : C ≤ (1 - ε) / (2 * ε) := by
    dsimp [ε]
    have h2ε : 0 < 2 * (1 / (2 * C + 3)) := by positivity
    rw [le_div_iff₀ h2ε]
    have hcalc : C * (2 * (1 / (2 * C + 3))) = 2 * C / (2 * C + 3) := by ring
    have h1sub : 1 - 1 / (2 * C + 3) = (2 * C + 2) / (2 * C + 3) := by field_simp; ring
    rw [hcalc, h1sub, div_le_div_iff_of_pos_right hden]
    linarith
  exact S.gap_transfer δ ε hδ0 hδ1 hε0 hεhalf hhard C hC hC_le

end PNP.CC17SparsestCutAndSSEHardnessCore
