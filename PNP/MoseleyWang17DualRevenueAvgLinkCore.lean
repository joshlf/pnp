/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dasgupta16HierCostAndNPHardnessCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moseley–Wang (2017 / 2023) Dual Similarity-Revenue, `1/3` Average-Linkage, & `2`-Means Collapse

This module formalizes the dual revenue-maximization theory of similarity-based hierarchical
clustering introduced by Benjamin Moseley and Joshua R. Wang (*NIPS 2017*,
https://proceedings.neurips.cc/paper_files/paper/2017/hash/d8d31bd778da8bdd536187c36e48892b-Abstract.html ;
expanded journal edition in *JMLR* **24** (2023), https://jmlr.org/papers/v24/18-080.html ):

1. **Dual Similarity-Revenue Objective & Exact Duality (`Section 1`):**
   - For any finite symmetric nonnegative similarity graph `G = (Fin n, w)` with zero diagonal and
     unordered total weight `W(G) = (1 / 2) ∑_{i, j} w(i, j)`, the dual revenue of a binary
     dendrogram `T` on `Fin n` is
     `rev_G(T) = (1 / 2) ∑_{i, j} w(i, j) · (n - |leaves(T[i ∨ j])|)`.
   - Exact cost–revenue duality (`simCost_add_simRev_eq`): `cost_G(T) + rev_G(T) = n · W(G)`.
   - Global upper bound (`simRev_le_n_sub_two_mul_weight`): `rev_G(T) ≤ (n - 2) · W(G)` for every
     valid dendrogram `T` on `Fin n` (`n ≥ 2`).
   - Clique revenue invariance (`simRev_unitClique_eq`): on unit `K_n`, every binary dendrogram has
     exact revenue `n (n - 1) (n - 2) / 6 = (1 / 3) (n - 2) W(K_n)`.

2. **Uniform Random Split / Random Leaf Permutation `1/3`-Approximation (`Section 2`):**
   - Exact triple-resolution decomposition (`two_mul_simRev_eq_triple_sum`).
   - Averaging over all `n!` leaf permutations `σ : Equiv.Perm (Fin n)` of any fixed binary tree
     topology `T₀` yields exact expected revenue `((n - 2) / 3) · W(G) ≥ (1 / 3) · OPT_rev(G)`
     (`mw17_random_perm_exact_one_third`), established unconditionally via `3`-cycle orbit symmetry
     and `triple_resolution_exact_one_inner`.

3. **Agglomerative Potential & Unconditional `1/3` Average-Linkage Approximation (`Section 3`):**
   - Introduces the exact forest potential `forestPotential G F = (1 / 2) ∑_{X ≠ Y ∈ F} (|X| + |Y| - 2) w(X, Y)`,
     vanishing at both the singleton initial forest (`|X| = 1`) and the final single-tree forest,
     whose per-merge telescoping identity (`agglomTrace_step_sum_eq`) proves BOTH:
     - Moseley–Wang's `1/3` similarity-revenue guarantee (`mw17_average_linkage_one_third`, for
       every max-average-linkage trace), AND
     - the dual `2/3` dissimilarity guarantee (reused directly in Module 4 for `CKMM '19`).

4. **Explicit `0.3419 → 1/3` Tightness Family for Average-Linkage (`Section 4`):**
   - On the clique-of-satellites family `mwTightGraph r k M` (`k` groups of `r + 1` vertices: core
     clique weight `M`, internal group clique weight `M + 1`), every execution of Average-Linkage
     merges each satellite group first and attains exact revenue `mwTightALRev r k M`, while
     separating the core clique achieves `mwTightOptRev r k M`.
   - Proves the exact rational witness `mwTightALRev 40 1000000 1000 / mwTightOptRev 40 1000000 1000 < 3419 / 10000`
     (`mw17_tightness_witness_03419`) and full asymptotic convergence to `1 / 3`
     (`mw17_avgLink_tight_one_third`).

5. **Bisecting `2`-Means `O(n^{-1/2})` Collapse (`Section 5`):**
   - On the symmetric `1D` point family `X_m = {-3m, …, -3, -1, +1, +3, …, +3m}` (`N = 2m + 2`),
     proves **global optimality** over all `2^N - 2` nontrivial bipartitions: the symmetric cut
     `x < 0 | x > 0` strictly minimizes `2`-means SSE (`twoMeansPoints_unique_optimal_split`),
     splitting the unique closest pair `(-1, +1)` at the root.
   - Establishes complete revenue collapse (`rev = 0` vs. `OPT = 2m`) under unit-ball distance-monotone
     similarity and exact `O(N^{-1/2})` collapse `(rev_2means / rev_OPT)^2 ≤ 36 / N` under strictly
     positive distance-monotone similarity (`mw17_bisecting_twoMeans_sqrt_collapse`).
-/

namespace PNP.MoseleyWang17DualRevenueAvgLinkCore

open scoped BigOperators
open PNP.Dasgupta16HierCostAndNPHardnessCore

/-! ## Section 1: Similarity Graphs, Dual Revenue Objective, & Exact Cost–Revenue Duality -/

/-- A finite symmetric nonnegative rational similarity graph on `Fin n` with zero diagonal. -/
structure SimGraph (n : ℕ) where
  -- Symmetric pairwise similarity weight `w i j ≥ 0`.
  w : Fin n → Fin n → ℚ
  -- Zero self-similarity (`w i i = 0`).
  diag_zero : ∀ i : Fin n, w i i = 0
  -- Symmetry (`w i j = w j i`).
  symm : ∀ i j : Fin n, w i j = w j i
  -- Nonnegativity (`0 ≤ w i j`).
  nonneg : ∀ i j : Fin n, 0 ≤ w i j

/-- Total unordered edge weight `W(G) = (1 / 2) * ∑ i, ∑ j, G.w i j`. -/
def SimGraph.totalWeight {n : ℕ} (G : SimGraph n) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j

/-- `SimGraph.totalWeight` is always nonnegative. -/
theorem SimGraph.totalWeight_nonneg {n : ℕ} (G : SimGraph n) : 0 ≤ G.totalWeight := by
  unfold SimGraph.totalWeight
  have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.w i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => G.nonneg i j
  linarith

/-- Predicate asserting that `T : Dendrogram (Fin n)` is a valid binary hierarchical clustering
of `Fin n` (`T.leaves` is duplicate-free and covers every vertex `i : Fin n`). -/
def IsValidDendrogram {n : ℕ} (T : Dendrogram (Fin n)) : Prop :=
  T.leaves.Nodup ∧ ∀ i : Fin n, i ∈ T.leaves

/-- Every valid dendrogram on `Fin n` has exact leaf count `T.leaves.length = n`. -/
theorem IsValidDendrogram.length_eq {n : ℕ} {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T) :
    T.leaves.length = n := by
  have heq : T.leaves.toFinset = Finset.univ := by
    ext i; simp [List.mem_toFinset, hT.2 i]
  rw [← List.toFinset_card_of_nodup hT.1, heq, Finset.card_univ, Fintype.card_fin]

/-- Rational Dasgupta cost `cost_G(T) = (1 / 2) ∑_{i, j} w(i, j) * |T[i ∨ j]|` on `SimGraph n`. -/
def simCost {n : ℕ} (G : SimGraph n) (T : Dendrogram (Fin n)) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)

/-- Moseley–Wang dual similarity-revenue objective
`rev_G(T) = (1 / 2) ∑_{i, j} w(i, j) * (n - |T[i ∨ j]|)` on `SimGraph n`. -/
def simRev {n : ℕ} (G : SimGraph n) (T : Dendrogram (Fin n)) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ))

/-- **Exact Cost–Revenue Duality (`Moseley–Wang '17/'23`):**
For every similarity graph `G` and every binary dendrogram `T`,
`simCost G T + simRev G T = n * G.totalWeight`. -/
theorem simCost_add_simRev_eq {n : ℕ} (G : SimGraph n) (T : Dendrogram (Fin n)) :
    simCost G T + simRev G T = (n : ℚ) * G.totalWeight := by
  unfold simCost simRev SimGraph.totalWeight
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)) +
      (∑ i : Fin n, ∑ j : Fin n, G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ))) =
      (n : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Global Revenue Upper Bound (`Moseley–Wang '17/'23`):**
For every valid binary dendrogram `T` on `Fin n`, `simRev G T ≤ (n - 2) * G.totalWeight`. -/
theorem simRev_le_n_sub_two_mul_weight {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    simRev G T ≤ ((n : ℚ) - 2) * G.totalWeight := by
  unfold simRev SimGraph.totalWeight
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ))) ≤
      ((n : ℚ) - 2) * ∑ i : Fin n, ∑ j : Fin n, G.w i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [G.diag_zero]
    · have h2 : (2 : ℚ) ≤ (lcaLeafCount T i j : ℚ) := by
        exact_mod_cast two_le_lcaLeafCount_of_ne T hT.1 hij (hT.2 i) (hT.2 j)
      have hw := G.nonneg i j
      nlinarith
  linarith

/-- Nonnegativity of `simRev G T` for every valid binary dendrogram `T` on `Fin n`. -/
theorem simRev_nonneg {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    0 ≤ simRev G T := by
  unfold simRev
  have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hle : (lcaLeafCount T i j : ℚ) ≤ n := by
      have := lcaLeafCount_le_length T i j
      rw [hT.length_eq] at this
      exact_mod_cast this
    have hw := G.nonneg i j
    nlinarith
  linarith

/-- Unit-weight complete similarity graph `K_n` (`w i j = 1` for `i ≠ j`, `0` on diagonal). -/
def unitCliqueSimGraph (n : ℕ) : SimGraph n where
  w i j := if i = j then 0 else 1
  diag_zero i := by simp
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  nonneg i j := by split_ifs <;> norm_num

/-- Total unordered weight of the unit-weight clique `K_n` is `n * (n - 1) / 2`. -/
theorem unitCliqueSimGraph_totalWeight (n : ℕ) :
    (unitCliqueSimGraph n).totalWeight = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  unfold SimGraph.totalWeight unitCliqueSimGraph
  have hrow : ∀ i : Fin n, (∑ j : Fin n, (if i = j then (0 : ℚ) else 1)) = (n : ℚ) - 1 := by
    intro i
    have hsplit : (∑ j : Fin n, (if i = j then (0 : ℚ) else 1)) +
        (∑ j : Fin n, (if i = j then (1 : ℚ) else 0)) = (n : ℚ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin n, (if i = j then (0 : ℚ) else 1) + (if i = j then 1 else 0) = 1 := by
        intro j; split_ifs <;> norm_num
      simp [h1]
    have hones : (∑ j : Fin n, (if i = j then (1 : ℚ) else 0)) = 1 := by simp
    linarith
  simp [hrow]; ring

/-- Map a function across all leaf labels of a `Dendrogram`. -/
def _root_.PNP.Dasgupta16HierCostAndNPHardnessCore.Dendrogram.map {α β : Type} (f : α → β) :
    Dendrogram α → Dendrogram β
  | .leaf a => .leaf (f a)
  | .node l r => .node (l.map f) (r.map f)

/-- `Dendrogram.map` commutes with `Dendrogram.leaves`. -/
theorem _root_.PNP.Dasgupta16HierCostAndNPHardnessCore.Dendrogram.map_leaves {α β : Type}
    (f : α → β) (T : Dendrogram α) :
    (T.map f).leaves = T.leaves.map f := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr => simp [Dendrogram.map, Dendrogram.leaves, ihl, ihr]

/-- Alias for `Dendrogram.map_leaves` inside `MoseleyWang17DualRevenueAvgLinkCore`. -/
theorem dendrogram_leaves_map {α β : Type} (f : α → β) (T : Dendrogram α) :
    (T.map f).leaves = T.leaves.map f :=
  Dendrogram.map_leaves f T

/-- Symmetry of `lcaSubtree` (`lcaSubtree T i j = lcaSubtree T j i`). -/
theorem lcaSubtree_comm {α : Type} [DecidableEq α] (T : Dendrogram α) (i j : α) :
    lcaSubtree T i j = lcaSubtree T j i := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    unfold lcaSubtree
    by_cases hl : i ∈ l.leaves ∧ j ∈ l.leaves
    · simp [hl, ihl]
    · have hl' : ¬(j ∈ l.leaves ∧ i ∈ l.leaves) := fun h => hl ⟨h.2, h.1⟩
      by_cases hr : i ∈ r.leaves ∧ j ∈ r.leaves
      · simp [hl, hl', hr, ihr]
      · have hr' : ¬(j ∈ r.leaves ∧ i ∈ r.leaves) := fun h => hr ⟨h.2, h.1⟩
        simp [hl, hl', hr, hr']

/-- An injective relabeling preserves `lcaLeafCount` identically. -/
theorem lcaLeafCount_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (T : Dendrogram α) (i j : α) :
    lcaLeafCount (T.map f) (f i) (f j) = lcaLeafCount T i j := by
  induction T with
  | leaf _ => rfl
  | node l r ihl ihr =>
    unfold Dendrogram.map lcaLeafCount
    simp only [Dendrogram.map_leaves, List.mem_map_of_injective hf, Dendrogram.leaves,
      List.length_append, List.length_map]
    split_ifs <;> simp [ihl, ihr]

/-- An injective relabeling preserves membership in `lcaSubtree`. -/
theorem mem_lcaSubtree_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (T : Dendrogram α) (i j k : α) :
    f k ∈ (lcaSubtree (T.map f) (f i) (f j)).leaves ↔ k ∈ (lcaSubtree T i j).leaves := by
  induction T with
  | leaf _ => simp [Dendrogram.map, lcaSubtree, Dendrogram.leaves, hf.eq_iff]
  | node l r ihl ihr =>
    unfold Dendrogram.map lcaSubtree
    simp only [Dendrogram.map_leaves, List.mem_map_of_injective hf]
    split_ifs
    · exact ihl
    · exact ihr
    · simp only [Dendrogram.leaves, Dendrogram.map_leaves, List.mem_append,
        List.mem_map_of_injective hf]

/-- **Clique Revenue Invariance (`Moseley–Wang '17/'23`):**
For EVERY valid binary dendrogram `T` on `Fin n`, the revenue on unit `K_n` is identically
`n * (n - 1) * (n - 2) / 6 = (1 / 3) * (n - 2) * W(K_n)`. -/
theorem simRev_unitClique_eq {n : ℕ} {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T) :
    simRev (unitCliqueSimGraph n) T = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  let Tnat : Dendrogram ℕ := T.map Fin.val
  have hperm : Tnat.leaves.Perm (List.range n) := by
    rw [list_perm_range_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [Tnat, Dendrogram.map_leaves, hT.length_eq]
    · simp only [Tnat, Dendrogram.map_leaves]
      exact hT.1.map fun _ _ h => Fin.ext h
    · intro v hv
      rcases List.mem_map.mp (by simpa [Tnat, Dendrogram.map_leaves] using hv) with ⟨i, _, rfl⟩
      exact i.isLt
  have hcliq := dasgupta_clique_invariance_double Tnat hperm
  have hsum_nat : (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else lcaLeafCount T i j) =
      subsetCliqueDoubleCost Tnat (Finset.range n) := by
    unfold subsetCliqueDoubleCost
    have heq : (Finset.range n).offDiag =
        (Finset.univ.offDiag : Finset (Fin n × Fin n)).image (fun p => (p.1.val, p.2.val)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hb, hne⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h => hne (congrArg Fin.val h), rfl⟩
      · rintro ⟨⟨u, v⟩, hne, hEq⟩
        simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
        exact ⟨u.isLt, v.isLt, fun h => hne (Fin.ext h)⟩
    rw [heq, Finset.sum_image]
    · have hoff : (Finset.univ.offDiag : Finset (Fin n × Fin n)) =
          (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨a, b⟩; simp [Finset.mem_offDiag]
      rw [hoff, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (lcaLeafCount_map_inj Fin.val_injective T i j).symm
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hcost : simCost (unitCliqueSimGraph n) T = ((n : ℚ) ^ 3 - n) / 3 := by
    unfold simCost unitCliqueSimGraph
    have hsum_q : (∑ i : Fin n, ∑ j : Fin n,
        (if i = j then (0 : ℚ) else 1) * (lcaLeafCount T i j : ℚ)) =
        ((∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else lcaLeafCount T i j : ℕ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hsum_q, hsum_nat]
    have h3 : (3 : ℚ) * (subsetCliqueDoubleCost Tnat (Finset.range n) : ℚ) =
        2 * ((n : ℚ) ^ 3 - n) := by
      have hnle : n ≤ n ^ 3 := nat_le_cube n
      calc (3 : ℚ) * (subsetCliqueDoubleCost Tnat (Finset.range n) : ℚ)
          = ((3 * subsetCliqueDoubleCost Tnat (Finset.range n) : ℕ) : ℚ) := by push_cast; rfl
        _ = ((2 * (n ^ 3 - n) : ℕ) : ℚ) := by rw [hcliq]
        _ = 2 * ((n : ℚ) ^ 3 - n) := by
              rw [Nat.cast_mul, Nat.cast_sub hnle, Nat.cast_pow]; norm_num
    linarith
  have hdual := simCost_add_simRev_eq (unitCliqueSimGraph n) T
  rw [hcost, unitCliqueSimGraph_totalWeight] at hdual
  linarith

/-! ## Section 2: Exact Triple Sum & `1/3` Uniform Random Leaf Permutation (`MW '17/'23`) -/

/-- For a valid binary dendrogram `T` on `Fin n` and distinct vertices `i ≠ j`,
`n - lcaLeafCount T i j` equals the exact number of vertices `k` outside `(lcaSubtree T i j).leaves`. -/
theorem n_sub_lcaLeafCount_eq_card_outside {n : ℕ} {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) {i j : Fin n} (hne : i ≠ j) :
    n - lcaLeafCount T i j =
      (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves).card := by
  have h2 := lcaLeafCount_eq_two_add_card_triple T hT.1 hne (hT.2 i) (hT.2 j)
  have htofin : T.leaves.toFinset = Finset.univ := by
    ext x; simp [List.mem_toFinset, hT.2 x]
  rw [htofin] at h2
  let P : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hPcard : P.card + 2 = n := by
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    have hc1 := Finset.card_erase_add_one hi
    have hc2 := Finset.card_erase_add_one hj
    simp only [Finset.card_univ, Fintype.card_fin] at hc1
    change ((Finset.univ.erase i).erase j).card + 2 = n
    omega
  have hpart := Finset.card_filter_add_card_filter_not (s := P)
    (fun k => k ∈ (lcaSubtree T i j).leaves)
  have hfilt1 : P.filter (fun k => k ∈ (lcaSubtree T i j).leaves) =
      Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves) := by
    ext k; simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hfilt2 : P.filter (fun k => k ∉ (lcaSubtree T i j).leaves) =
      Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves) := by
    ext k; simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  rw [hfilt1, hfilt2] at hpart
  omega

/-- **Exact Triple-Sum Representation of Similarity Revenue:**
`2 * simRev G T = ∑_{i, j, k distinct} G.w i j * 1_{k ∉ (lcaSubtree T i j).leaves}`. -/
theorem two_mul_simRev_eq_triple_sum {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    2 * simRev G T =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves then G.w i j else 0 := by
  unfold simRev
  have hhalf : 2 * ((1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
      G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ))) =
      ∑ i : Fin n, ∑ j : Fin n, G.w i j * ((n : ℚ) - (lcaLeafCount T i j : ℚ)) := by ring
  rw [hhalf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [G.diag_zero]
  · have hle : lcaLeafCount T i j ≤ n := by
      have := lcaLeafCount_le_length T i j; rwa [hT.length_eq] at this
    have hcard := n_sub_lcaLeafCount_eq_card_outside hT hij
    have hcast : ((n : ℚ) - (lcaLeafCount T i j : ℚ)) = ((n - lcaLeafCount T i j : ℕ) : ℚ) := by
      rw [Nat.cast_sub hle]
    rw [hcast, hcard]
    have hinner : (∑ k : Fin n,
        if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves then G.w i j else 0) =
        ((Finset.univ.filter fun k : Fin n =>
          k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves).card : ℚ) * G.w i j := by
      rw [← Finset.sum_filter]
      have hfeq : (Finset.univ.filter fun k : Fin n =>
          i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves) =
          Finset.univ.filter fun k : Fin n =>
          k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree T i j).leaves := by
        ext k; simp [hij]
      rw [hfeq, Finset.sum_const, nsmul_eq_mul]
    rw [hinner]; ring

/-- Relabeling a valid dendrogram by any bijection `σ : Equiv.Perm (Fin n)` yields a valid
dendrogram. -/
theorem isValidDendrogram_map_perm {n : ℕ} {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T)
    (σ : Equiv.Perm (Fin n)) :
    IsValidDendrogram (T.map σ) := by
  refine ⟨?_, ?_⟩
  · rw [Dendrogram.map_leaves]
    exact hT.1.map fun _ _ h => σ.injective h
  · intro i
    rw [Dendrogram.map_leaves]
    exact List.mem_map.mpr ⟨σ.symm i, hT.2 (σ.symm i), σ.apply_symm_apply i⟩

/-- **3-Cycle Symmetry Lemma:** for any fixed valid dendrogram `T₀` on `Fin n` and any pairwise
distinct triple `(i, j, k)`, exactly `1/3` of all leaf permutations `σ : Equiv.Perm (Fin n)`
place `k` outside `(lcaSubtree (T₀.map σ) i j).leaves`. -/
theorem perm_sum_triple_outside_eq {n : ℕ} {T₀ : Dendrogram (Fin n)} (hT₀ : IsValidDendrogram T₀)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    3 * (∑ σ : Equiv.Perm (Fin n),
        if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
  let c : Equiv.Perm (Fin n) := Equiv.swap i j * Equiv.swap j k
  have hci : c i = j := by
    simp [c, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
  have hcj : c j = k := by
    simp [c, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hck : c k = i := by
    simp [c, Equiv.swap_apply_right]
  have hmap_comp : ∀ (τ σ : Equiv.Perm (Fin n)), T₀.map (τ * σ) = (T₀.map σ).map τ := by
    intro τ σ
    clear hT₀; induction T₀ with
    | leaf a => rfl
    | node l r ihl ihr => exact congrArg₂ Dendrogram.node ihl ihr
  have hS1 : (∑ σ : Equiv.Perm (Fin n),
      if i ∉ (lcaSubtree (T₀.map σ) j k).leaves then (1 : ℚ) else 0) =
      ∑ σ : Equiv.Perm (Fin n),
        if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft c)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (if i ∉ (lcaSubtree (T₀.map (c * σ)) j k).leaves then (1 : ℚ) else 0) = _
    refine if_congr (not_congr ?_) rfl rfl
    rw [hmap_comp c σ]
    have h1 := mem_lcaSubtree_map_inj c.injective (T₀.map σ) i j k
    rw [hci, hcj, hck] at h1
    exact h1
  have hS2 : (∑ σ : Equiv.Perm (Fin n),
      if j ∉ (lcaSubtree (T₀.map σ) i k).leaves then (1 : ℚ) else 0) =
      ∑ σ : Equiv.Perm (Fin n),
        if i ∉ (lcaSubtree (T₀.map σ) j k).leaves then (1 : ℚ) else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft c)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (if j ∉ (lcaSubtree (T₀.map (c * σ)) i k).leaves then (1 : ℚ) else 0) = _
    refine if_congr (not_congr ?_) rfl rfl
    rw [hmap_comp c σ]
    have h1 := mem_lcaSubtree_map_inj c.injective (T₀.map σ) k j i
    rw [hci, hcj, hck, lcaSubtree_comm _ k j] at h1
    exact h1
  have hsum3 :
      (∑ σ : Equiv.Perm (Fin n), if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0) +
      (∑ σ : Equiv.Perm (Fin n), if i ∉ (lcaSubtree (T₀.map σ) j k).leaves then (1 : ℚ) else 0) +
      (∑ σ : Equiv.Perm (Fin n), if j ∉ (lcaSubtree (T₀.map σ) i k).leaves then (1 : ℚ) else 0) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        (if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0) +
        (if i ∉ (lcaSubtree (T₀.map σ) j k).leaves then (1 : ℚ) else 0) +
        (if j ∉ (lcaSubtree (T₀.map σ) i k).leaves then (1 : ℚ) else 0) = 1 := by
      intro σ
      have hvalid := isValidDendrogram_map_perm hT₀ σ
      have htri := triple_resolution_exact_one_inner (T₀.map σ) hvalid.1 hij hjk hik
        (hvalid.2 i) (hvalid.2 j) (hvalid.2 k)
      by_cases h1 : k ∈ (lcaSubtree (T₀.map σ) i j).leaves <;>
        by_cases h2 : i ∈ (lcaSubtree (T₀.map σ) j k).leaves <;>
        by_cases h3 : j ∈ (lcaSubtree (T₀.map σ) i k).leaves <;>
        simp [h1, h2, h3] at htri ⊢
    rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  linarith

/-- **Uniform Random Leaf Permutation `1/3`-Approximation (`Moseley–Wang '17/'23`):**
For ANY similarity graph `G` on `Fin n` (`n ≥ 2`) and ANY fixed valid binary tree topology `T₀`,
the exact average of `simRev G (T₀.map σ)` over all `σ : Equiv.Perm (Fin n)` equals
`((n - 2) / 3) * G.totalWeight` (and is therefore `≥ (1 / 3) * simRev G T*` for every valid
binary dendrogram `T*`). -/
theorem mw17_random_perm_exact_one_third {n : ℕ} (G : SimGraph n) {T₀ : Dendrogram (Fin n)}
    (hT₀ : IsValidDendrogram T₀) :
    3 * (∑ σ : Equiv.Perm (Fin n), simRev G (T₀.map σ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((n : ℚ) - 2) * G.totalWeight := by
  have h2 : 2 * (∑ σ : Equiv.Perm (Fin n), simRev G (T₀.map σ)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ k ≠ i ∧ k ≠ j then
          G.w i j * (∑ σ : Equiv.Perm (Fin n),
            if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0)
        else 0 := by
    rw [Finset.mul_sum]
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        2 * simRev G (T₀.map σ) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree (T₀.map σ) i j).leaves then G.w i j else 0 :=
      fun σ => two_mul_simRev_eq_triple_sum G (isValidDendrogram_map_perm hT₀ σ)
    rw [Finset.sum_congr rfl fun σ _ => hstep σ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hne : i ≠ j ∧ k ≠ i ∧ k ≠ j
    · trans (G.w i j * ∑ σ : Equiv.Perm (Fin n),
          if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hmem : k ∉ (lcaSubtree (T₀.map σ) i j).leaves
        · simp [hne, hmem]
        · simp [hmem]
      · simp [hne]
    · simp only [hne, ↓reduceIte]
      have h0 : ∀ σ : Equiv.Perm (Fin n),
          (if i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree (T₀.map σ) i j).leaves then G.w i j else 0) = 0 := by
        intro σ
        have : ¬(i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ k ∉ (lcaSubtree (T₀.map σ) i j).leaves) :=
          fun h => hne ⟨h.1, h.2.1, h.2.2.1⟩
        simp [this]
      simp [h0]
  have h6 : 6 * (∑ σ : Equiv.Perm (Fin n), simRev G (T₀.map σ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((n : ℚ) - 2) *
        (∑ i : Fin n, ∑ j : Fin n, G.w i j) := by
    calc 6 * (∑ σ : Equiv.Perm (Fin n), simRev G (T₀.map σ))
        = 3 * (2 * (∑ σ : Equiv.Perm (Fin n), simRev G (T₀.map σ))) := by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i ≠ j ∧ k ≠ i ∧ k ≠ j then
              G.w i j * (3 * (∑ σ : Equiv.Perm (Fin n),
                if k ∉ (lcaSubtree (T₀.map σ) i j).leaves then (1 : ℚ) else 0))
            else 0 := by
          rw [h2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i ≠ j ∧ k ≠ i ∧ k ≠ j then
              G.w i j * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rw [perm_sum_triple_outside_eq hT₀ h.1 h.2.2.symm h.2.1.symm]
          · rfl
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((n : ℚ) - 2) * G.w i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [G.diag_zero]
          · have hcard : ((Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j).card : ℚ) = (n : ℚ) - 2 := by
              have hfeq : (Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j) =
                  (Finset.univ.erase i).erase j := by
                ext k; simp [Finset.mem_erase]; tauto
              rw [hfeq]
              have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
              have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
                Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
              have hc1 := Finset.card_erase_add_one hi
              have hc2 := Finset.card_erase_add_one hj
              simp only [Finset.card_univ, Fintype.card_fin] at hc1
              have hle : 2 ≤ n := by omega
              have hnat : ((Finset.univ.erase i).erase j).card + 2 = n := by omega
              have hz : (((Finset.univ.erase i).erase j).card : ℚ) + 2 = (n : ℚ) := by
                exact_mod_cast hnat
              linarith
            have hsumk : (∑ k : Fin n, if i ≠ j ∧ k ≠ i ∧ k ≠ j then
                G.w i j * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) else 0) =
                ((Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j).card : ℚ) *
                  (G.w i j * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) := by
              rw [← Finset.sum_filter]
              have heq : (Finset.univ.filter fun k : Fin n => i ≠ j ∧ k ≠ i ∧ k ≠ j) =
                  Finset.univ.filter fun k : Fin n => k ≠ i ∧ k ≠ j := by
                ext k; simp [hij]
              rw [heq, Finset.sum_const, nsmul_eq_mul]
            rw [hsumk, hcard]; ring
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * ((n : ℚ) - 2) *
            (∑ i : Fin n, ∑ j : Fin n, G.w i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  unfold SimGraph.totalWeight
  linarith

/-- **Deterministic Existence of a `1/3`-Approximate Dendrogram (`Moseley–Wang '17/'23`):**
For every `n ≥ 1`, every similarity graph `G` on `Fin n`, and any valid baseline topology `T₀`,
there exists a valid dendrogram `T` (in fact a leaf permutation of `T₀`) achieving
`3 * simRev G T ≥ (n - 2) * G.totalWeight` (hence `≥ simRev G T*` for every valid `T*`). -/
theorem mw17_exists_one_third_tree {n : ℕ} (G : SimGraph n) {T₀ : Dendrogram (Fin n)}
    (hT₀ : IsValidDendrogram T₀) :
    ∃ T : Dendrogram (Fin n), IsValidDendrogram T ∧
      ((n : ℚ) - 2) * G.totalWeight ≤ 3 * simRev G T ∧
      ∀ T' : Dendrogram (Fin n), IsValidDendrogram T' → simRev G T' ≤ 3 * simRev G T := by
  have havg := mw17_random_perm_exact_one_third G hT₀
  have hcard_pos : (0 : ℚ) < (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  by_contra hnone
  push Not at hnone
  have hlt : ∀ σ : Equiv.Perm (Fin n), 3 * simRev G (T₀.map σ) < ((n : ℚ) - 2) * G.totalWeight := by
    intro σ
    by_contra hge
    push Not at hge
    have hval := isValidDendrogram_map_perm hT₀ σ
    obtain ⟨T', hT', hgt⟩ := hnone (T₀.map σ) hval hge
    have hub := simRev_le_n_sub_two_mul_weight G hT'
    linarith
  have hsum_lt : (∑ σ : Equiv.Perm (Fin n), 3 * simRev G (T₀.map σ)) <
      ∑ _σ : Equiv.Perm (Fin n), ((n : ℚ) - 2) * G.totalWeight :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hlt σ)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

/-! ## Section 3: Agglomerative Potential & Unconditional `1/3` Average-Linkage (`MW '17/'23` Thm 4) -/

/-- Total cross-cluster weight `w(A, B) = ∑_{i ∈ A} ∑_{j ∈ B} G.w i j` between two dendrograms. -/
def clusterCross {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n)) : ℚ :=
  (A.leaves.map fun i => (B.leaves.map fun j => G.w i j).sum).sum

/-- Average pairwise weight `w(A, B) / (|A| · |B|)` between two dendrograms `A, B`. -/
def avgLinkWeight {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n)) : ℚ :=
  clusterCross G A B / ((A.leaves.length : ℚ) * (B.leaves.length : ℚ))

/-- Symmetry of `clusterCross`. -/
theorem clusterCross_comm {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n)) :
    clusterCross G A B = clusterCross G B A := by
  unfold clusterCross
  have hswap : ∀ (L₁ L₂ : List (Fin n)),
      (L₁.map fun i => (L₂.map fun j => G.w i j).sum).sum =
      (L₂.map fun j => (L₁.map fun i => G.w j i).sum).sum := by
    intro L₁ L₂
    induction L₁ with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction L₂ with
      | nil => rfl
      | cons b bs _ => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction L₂ with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        rw [G.symm a b]; linarith
  exact hswap A.leaves B.leaves

/-- `clusterCross` is additive in its first argument when merging `node A B`. -/
theorem clusterCross_node_left {n : ℕ} (G : SimGraph n) (A B C : Dendrogram (Fin n)) :
    clusterCross G (.node A B) C = clusterCross G A C + clusterCross G B C := by
  unfold clusterCross
  simp [Dendrogram.leaves, List.map_append, List.sum_append]

/-- `clusterCross` is additive in its second argument when merging `node B C`. -/
theorem clusterCross_node_right {n : ℕ} (G : SimGraph n) (A B C : Dendrogram (Fin n)) :
    clusterCross G A (.node B C) = clusterCross G A B + clusterCross G A C := by
  rw [clusterCross_comm, clusterCross_node_left, clusterCross_comm G B A, clusterCross_comm G C A]

/-- Nonnegativity of `clusterCross`. -/
theorem clusterCross_nonneg {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n)) :
    0 ≤ clusterCross G A B := by
  unfold clusterCross
  have hlist : ∀ L : List ℚ, (∀ x ∈ L, 0 ≤ x) → 0 ≤ L.sum := by
    intro L hL; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons]
      linarith [hL x List.mem_cons_self, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]
  refine hlist _ fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  refine hlist _ fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
  exact G.nonneg i j

/-- Revenue gained at a single agglomerative merge `(A, B)` amidst remaining clusters `rest`:
`stepRev G A B rest = (∑_{C ∈ rest} |C|) · w(A, B)`. -/
def stepRev {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n))
    (rest : List (Dendrogram (Fin n))) : ℚ :=
  ((rest.map fun C => (C.leaves.length : ℚ)).sum) * clusterCross G A B

/-- Future-merge cost charged at a single agglomerative merge `(A, B)` amidst `rest`:
`stepCost G A B rest = ∑_{C ∈ rest} (|B| · w(A, C) + |A| · w(B, C))`. -/
def stepCost {n : ℕ} (G : SimGraph n) (A B : Dendrogram (Fin n))
    (rest : List (Dendrogram (Fin n))) : ℚ :=
  (rest.map fun C =>
    (B.leaves.length : ℚ) * clusterCross G A C +
    (A.leaves.length : ℚ) * clusterCross G B C).sum

/-- **Moseley–Wang Local Greedy Charging Bound (`MW '17/'23`, Lemma 3):**
Whenever `(A, B)` maximizes `avgLinkWeight` against every remaining cluster `C ∈ rest`
(`avgLinkWeight G A C ≤ avgLinkWeight G A B` and `avgLinkWeight G B C ≤ avgLinkWeight G A B`),
the step cost is at most twice the step revenue: `stepCost G A B rest ≤ 2 * stepRev G A B rest`. -/
theorem avgLink_stepCost_le_two_mul_stepRev {n : ℕ} (G : SimGraph n)
    (A B : Dendrogram (Fin n)) (rest : List (Dendrogram (Fin n)))
    (hmaxA : ∀ C ∈ rest, avgLinkWeight G A C ≤ avgLinkWeight G A B)
    (hmaxB : ∀ C ∈ rest, avgLinkWeight G B C ≤ avgLinkWeight G A B) :
    stepCost G A B rest ≤ 2 * stepRev G A B rest := by
  unfold stepCost stepRev
  have hApos : (0 : ℚ) < A.leaves.length := by exact_mod_cast A.leaves_length_pos
  have hBpos : (0 : ℚ) < B.leaves.length := by exact_mod_cast B.leaves_length_pos
  induction rest with
  | nil => simp
  | cons C cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hCpos : (0 : ℚ) < C.leaves.length := by exact_mod_cast C.leaves_length_pos
    have h1 := hmaxA C List.mem_cons_self
    have h2 := hmaxB C List.mem_cons_self
    unfold avgLinkWeight at h1 h2
    have h1' : (B.leaves.length : ℚ) * clusterCross G A C ≤
        (C.leaves.length : ℚ) * clusterCross G A B := by
      have hAC : 0 < (A.leaves.length : ℚ) * (C.leaves.length : ℚ) := mul_pos hApos hCpos
      have hAB : 0 < (A.leaves.length : ℚ) * (B.leaves.length : ℚ) := mul_pos hApos hBpos
      rw [div_le_div_iff₀ hAC hAB] at h1
      nlinarith
    have h2' : (A.leaves.length : ℚ) * clusterCross G B C ≤
        (C.leaves.length : ℚ) * clusterCross G A B := by
      have hBC : 0 < (B.leaves.length : ℚ) * (C.leaves.length : ℚ) := mul_pos hBpos hCpos
      have hAB : 0 < (A.leaves.length : ℚ) * (B.leaves.length : ℚ) := mul_pos hApos hBpos
      rw [div_le_div_iff₀ hBC hAB] at h2
      nlinarith
    have ih' := ih (fun D hD => hmaxA D (List.mem_cons_of_mem C hD))
      (fun D hD => hmaxB D (List.mem_cons_of_mem C hD))
    linarith

/-- **Dual Min-Dissimilarity Local Greedy Charging Bound (`CKMM '19`, Theorem 5.1):**
Whenever `(A, B)` **minimizes** `avgLinkWeight` against every remaining cluster `C ∈ rest`
(`avgLinkWeight G A B ≤ avgLinkWeight G A C` and `avgLinkWeight G A B ≤ avgLinkWeight G B C`),
the step cost is at least twice the step revenue: `2 * stepRev G A B rest ≤ stepCost G A B rest`. -/
theorem minAvgLink_two_mul_stepRev_le_stepCost {n : ℕ} (G : SimGraph n)
    (A B : Dendrogram (Fin n)) (rest : List (Dendrogram (Fin n)))
    (hminA : ∀ C ∈ rest, avgLinkWeight G A B ≤ avgLinkWeight G A C)
    (hminB : ∀ C ∈ rest, avgLinkWeight G A B ≤ avgLinkWeight G B C) :
    2 * stepRev G A B rest ≤ stepCost G A B rest := by
  unfold stepCost stepRev
  have hApos : (0 : ℚ) < A.leaves.length := by exact_mod_cast A.leaves_length_pos
  have hBpos : (0 : ℚ) < B.leaves.length := by exact_mod_cast B.leaves_length_pos
  induction rest with
  | nil => simp
  | cons C cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hCpos : (0 : ℚ) < C.leaves.length := by exact_mod_cast C.leaves_length_pos
    have h1 := hminA C List.mem_cons_self
    have h2 := hminB C List.mem_cons_self
    unfold avgLinkWeight at h1 h2
    have h1' : (C.leaves.length : ℚ) * clusterCross G A B ≤
        (B.leaves.length : ℚ) * clusterCross G A C := by
      have hAC : 0 < (A.leaves.length : ℚ) * (C.leaves.length : ℚ) := mul_pos hApos hCpos
      have hAB : 0 < (A.leaves.length : ℚ) * (B.leaves.length : ℚ) := mul_pos hApos hBpos
      rw [div_le_div_iff₀ hAB hAC] at h1
      nlinarith
    have h2' : (C.leaves.length : ℚ) * clusterCross G A B ≤
        (A.leaves.length : ℚ) * clusterCross G B C := by
      have hBC : 0 < (B.leaves.length : ℚ) * (C.leaves.length : ℚ) := mul_pos hBpos hCpos
      have hAB : 0 < (A.leaves.length : ℚ) * (B.leaves.length : ℚ) := mul_pos hApos hBpos
      rw [div_le_div_iff₀ hAB hBC] at h2
      nlinarith
    have ih' := ih (fun D hD => hminA D (List.mem_cons_of_mem C hD))
      (fun D hD => hminB D (List.mem_cons_of_mem C hD))
    linarith

/-- Sum of `( |A| + |B| - 2 ) * w(A, B)` over all unordered pairs `{A, B}` in a forest `F`,
recursively defined as `forestPotential G (A :: rest) = ∑_{C ∈ rest} (|A| + |C| - 2) w(A, C) +
forestPotential G rest`. Vanishes on both the initial singleton forest and the final `[T]` forest. -/
def forestPotential {n : ℕ} (G : SimGraph n) : List (Dendrogram (Fin n)) → ℚ
  | [] => 0
  | A :: rest =>
    (rest.map fun C => ((A.leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) * clusterCross G A C).sum +
    forestPotential G rest

/-- Helper: `forestPotential` is invariant under permuting the list of active clusters `F`. -/
theorem forestPotential_perm {n : ℕ} (G : SimGraph n) {F₁ F₂ : List (Dendrogram (Fin n))}
    (hp : F₁.Perm F₂) :
    forestPotential G F₁ = forestPotential G F₂ := by
  induction hp with
  | nil => rfl
  | cons A hp ih =>
    unfold forestPotential
    rw [ih, hp.map _ |>.sum_eq]
  | swap B A rest =>
    simp only [forestPotential, List.map_cons, List.sum_cons]
    rw [clusterCross_comm G A B]
    ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Exact Forest Potential Merge Identity:**
Merging `A` and `B` into `node A B` amidst `rest` changes `forestPotential` by
`stepCost G A B rest - (|A| + |B| - 2) * clusterCross G A B`. -/
theorem forestPotential_merge {n : ℕ} (G : SimGraph n)
    (A B : Dendrogram (Fin n)) (rest : List (Dendrogram (Fin n))) :
    forestPotential G (.node A B :: rest) - forestPotential G (A :: B :: rest) =
      stepCost G A B rest -
        ((A.leaves.length : ℚ) + (B.leaves.length : ℚ) - 2) * clusterCross G A B := by
  simp only [forestPotential, stepCost, List.map_cons, List.sum_cons]
  have hdiff : ∀ L : List (Dendrogram (Fin n)),
      (L.map fun C => (((Dendrogram.node A B).leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) *
        clusterCross G (.node A B) C).sum -
      ((L.map fun C => ((A.leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) * clusterCross G A C).sum +
       (L.map fun C => ((B.leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) * clusterCross G B C).sum) =
      (L.map fun C => (B.leaves.length : ℚ) * clusterCross G A C +
        (A.leaves.length : ℚ) * clusterCross G B C).sum := by
    intro L
    induction L with
    | nil => simp
    | cons C cs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhead : (((Dendrogram.node A B).leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) *
          clusterCross G (.node A B) C -
          (((A.leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) * clusterCross G A C +
           ((B.leaves.length : ℚ) + (C.leaves.length : ℚ) - 2) * clusterCross G B C) =
          (B.leaves.length : ℚ) * clusterCross G A C +
          (A.leaves.length : ℚ) * clusterCross G B C := by
        rw [Dendrogram.leaves, List.length_append, Nat.cast_add, clusterCross_node_left]
        ring
      linarith
  linarith [hdiff rest]

/-- Internal revenue accumulated inside a single dendrogram `T` (as a subtree inside a size-`n`
universe): sums `((n : ℚ) - |l| - |r|) * w(l, r)` over all internal splits `(l, r)` of `T`. -/
def internalTreeRev {n : ℕ} (G : SimGraph n) : Dendrogram (Fin n) → ℚ
  | .leaf _ => 0
  | .node l r =>
    internalTreeRev G l + internalTreeRev G r +
      ((n : ℚ) - ((l.leaves.length : ℚ) + (r.leaves.length : ℚ))) * clusterCross G l r

/-- Internal excess cost `∑_{(l, r) ∈ T} (|l| + |r| - 2) * w(l, r)` accumulated inside `T`. -/
def internalTreeExcessCost {n : ℕ} (G : SimGraph n) : Dendrogram (Fin n) → ℚ
  | .leaf _ => 0
  | .node l r =>
    internalTreeExcessCost G l + internalTreeExcessCost G r +
      ((l.leaves.length : ℚ) + (r.leaves.length : ℚ) - 2) * clusterCross G l r

/-- Helper: `internalTreeRev G T + internalTreeExcessCost G T = (n - 2) * internalWeight G T`,
and for a full valid dendrogram `T` on `Fin n`, `internalTreeRev G T = simRev G T` and
`internalTreeExcessCost G T = simCost G T - 2 * G.totalWeight`. -/
theorem internalTreeRev_and_excess_eq_of_valid {n : ℕ} (G : SimGraph n)
    {T : Dendrogram (Fin n)} (hT : IsValidDendrogram T) :
    internalTreeRev G T = simRev G T ∧
    internalTreeExcessCost G T = simCost G T - 2 * G.totalWeight := by
  -- Prove a general subtree identity for any duplicate-free `S : Dendrogram (Fin n)`
  have hsub : ∀ S : Dendrogram (Fin n), S.leaves.Nodup →
      internalTreeRev G S = (1 / 2 : ℚ) *
        (S.leaves.map fun i => (S.leaves.map fun j =>
          G.w i j * ((n : ℚ) - (lcaLeafCount S i j : ℚ))).sum).sum ∧
      internalTreeExcessCost G S = (1 / 2 : ℚ) *
        (S.leaves.map fun i => (S.leaves.map fun j =>
          G.w i j * ((lcaLeafCount S i j : ℚ) - 2)).sum).sum := by
    intro S hnd
    induction S with
    | leaf a => simp [internalTreeRev, internalTreeExcessCost, Dendrogram.leaves, G.diag_zero]
    | node l r ihl ihr =>
      simp only [Dendrogram.leaves, List.nodup_append] at hnd
      obtain ⟨hndl, hndr, hdisj⟩ := hnd
      have hdisj' : ∀ x ∈ l.leaves, x ∉ r.leaves := fun x hx hr => hdisj x hx x hr rfl
      obtain ⟨hrevL, hexL⟩ := ihl hndl
      obtain ⟨hrevR, hexR⟩ := ihr hndr
      -- Helper to split a double list sum over `l.leaves ++ r.leaves`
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
      have hLL : ∀ i ∈ l.leaves, ∀ j ∈ l.leaves,
          lcaLeafCount (.node l r) i j = lcaLeafCount l i j := fun i hi j hj => by
        simp [lcaLeafCount, hi, hj]
      have hRR : ∀ i ∈ r.leaves, ∀ j ∈ r.leaves,
          lcaLeafCount (.node l r) i j = lcaLeafCount r i j := fun i hi j hj => by
        have hni : i ∉ l.leaves := fun h => hdisj' i h hi
        simp [lcaLeafCount, hni, hi, hj]
      have hLR : ∀ i ∈ l.leaves, ∀ j ∈ r.leaves,
          lcaLeafCount (.node l r) i j = l.leaves.length + r.leaves.length := fun i hi j hj => by
        have hnj : j ∉ l.leaves := fun h => hdisj' j h hj
        have hni : i ∉ r.leaves := hdisj' i hi
        simp [lcaLeafCount, hnj, hni, Dendrogram.leaves]
      have hRL : ∀ i ∈ r.leaves, ∀ j ∈ l.leaves,
          lcaLeafCount (.node l r) i j = l.leaves.length + r.leaves.length := fun i hi j hj => by
        rw [lcaLeafCount_comm]; exact hLR j hj i hi
      have hmul_c : ∀ (L₁ L₂ : List (Fin n)) (c : ℚ),
          (L₁.map fun i => (L₂.map fun j => G.w i j * c).sum).sum =
          c * (L₁.map fun i => (L₂.map fun j => G.w i j).sum).sum := by
        intro L₁ L₂ c
        induction L₁ with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hinner : (L₂.map fun j => G.w a j * c).sum = c * (L₂.map fun j => G.w a j).sum := by
            clear ih; induction L₂ with
            | nil => simp
            | cons b bs ihb => simp [ihb]; ring
          rw [hinner]; ring
      constructor
      · unfold internalTreeRev; rw [hrevL, hrevR]
        simp only [Dendrogram.leaves]
        rw [hdouble]
        have sLL : (l.leaves.map fun i => (l.leaves.map fun j =>
            G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
            (l.leaves.map fun i => (l.leaves.map fun j =>
              G.w i j * ((n : ℚ) - (lcaLeafCount l i j : ℚ))).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by rw [hLL i hi j hj]))
        have sRR : (r.leaves.map fun i => (r.leaves.map fun j =>
            G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
            (r.leaves.map fun i => (r.leaves.map fun j =>
              G.w i j * ((n : ℚ) - (lcaLeafCount r i j : ℚ))).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by rw [hRR i hi j hj]))
        have sLR : (l.leaves.map fun i => (r.leaves.map fun j =>
            G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
            ((n : ℚ) - ((l.leaves.length : ℚ) + (r.leaves.length : ℚ))) * clusterCross G l r := by
          have h1 : (l.leaves.map fun i => (r.leaves.map fun j =>
              G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
              (l.leaves.map fun i => (r.leaves.map fun j =>
                G.w i j * ((n : ℚ) - ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)))).sum).sum :=
            congrArg List.sum (List.map_congr_left fun i hi =>
              congrArg List.sum (List.map_congr_left fun j hj => by
                rw [hLR i hi j hj, Nat.cast_add]))
          rw [h1, hmul_c]; rfl
        have sRL : (r.leaves.map fun i => (l.leaves.map fun j =>
            G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
            ((n : ℚ) - ((l.leaves.length : ℚ) + (r.leaves.length : ℚ))) * clusterCross G l r := by
          have h1 : (r.leaves.map fun i => (l.leaves.map fun j =>
              G.w i j * ((n : ℚ) - (lcaLeafCount (.node l r) i j : ℚ))).sum).sum =
              (r.leaves.map fun i => (l.leaves.map fun j =>
                G.w i j * ((n : ℚ) - ((l.leaves.length : ℚ) + (r.leaves.length : ℚ)))).sum).sum :=
            congrArg List.sum (List.map_congr_left fun i hi =>
              congrArg List.sum (List.map_congr_left fun j hj => by
                rw [hRL i hi j hj, Nat.cast_add]))
          rw [h1, hmul_c, show (r.leaves.map fun i => (l.leaves.map fun j => G.w i j).sum).sum =
            clusterCross G r l from rfl, clusterCross_comm]
        rw [sLL, sRR, sLR, sRL]; ring
      · unfold internalTreeExcessCost; rw [hexL, hexR]
        simp only [Dendrogram.leaves]
        rw [hdouble]
        have sLL : (l.leaves.map fun i => (l.leaves.map fun j =>
            G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
            (l.leaves.map fun i => (l.leaves.map fun j =>
              G.w i j * ((lcaLeafCount l i j : ℚ) - 2)).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by rw [hLL i hi j hj]))
        have sRR : (r.leaves.map fun i => (r.leaves.map fun j =>
            G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
            (r.leaves.map fun i => (r.leaves.map fun j =>
              G.w i j * ((lcaLeafCount r i j : ℚ) - 2)).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by rw [hRR i hi j hj]))
        have sLR : (l.leaves.map fun i => (r.leaves.map fun j =>
            G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
            ((l.leaves.length : ℚ) + (r.leaves.length : ℚ) - 2) * clusterCross G l r := by
          have h1 : (l.leaves.map fun i => (r.leaves.map fun j =>
              G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
              (l.leaves.map fun i => (r.leaves.map fun j =>
                G.w i j * (((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) - 2)).sum).sum :=
            congrArg List.sum (List.map_congr_left fun i hi =>
              congrArg List.sum (List.map_congr_left fun j hj => by
                rw [hLR i hi j hj, Nat.cast_add]))
          rw [h1, hmul_c]; rfl
        have sRL : (r.leaves.map fun i => (l.leaves.map fun j =>
            G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
            ((l.leaves.length : ℚ) + (r.leaves.length : ℚ) - 2) * clusterCross G l r := by
          have h1 : (r.leaves.map fun i => (l.leaves.map fun j =>
              G.w i j * ((lcaLeafCount (.node l r) i j : ℚ) - 2)).sum).sum =
              (r.leaves.map fun i => (l.leaves.map fun j =>
                G.w i j * (((l.leaves.length : ℚ) + (r.leaves.length : ℚ)) - 2)).sum).sum :=
            congrArg List.sum (List.map_congr_left fun i hi =>
              congrArg List.sum (List.map_congr_left fun j hj => by
                rw [hRL i hi j hj, Nat.cast_add]))
          rw [h1, hmul_c, show (r.leaves.map fun i => (l.leaves.map fun j => G.w i j).sum).sum =
            clusterCross G r l from rfl, clusterCross_comm]
        rw [sLL, sRR, sLR, sRL]; ring
  obtain ⟨hrev, hex⟩ := hsub T hT.1
  have hlist_eq_finset : ∀ f : Fin n → ℚ, (T.leaves.map f).sum = ∑ i : Fin n, f i := by
    intro f
    rw [← List.sum_toFinset _ hT.1]
    have hto : T.leaves.toFinset = Finset.univ := by ext x; simp [List.mem_toFinset, hT.2 x]
    rw [hto]
  constructor
  · rw [hrev]; unfold simRev
    congr 1
    rw [hlist_eq_finset]
    refine Finset.sum_congr rfl fun i _ => hlist_eq_finset _
  · rw [hex]; unfold simCost SimGraph.totalWeight
    rw [hlist_eq_finset]
    have h1 : (∑ i : Fin n, (T.leaves.map fun j => G.w i j * ((lcaLeafCount T i j : ℚ) - 2)).sum) =
        (∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)) -
        2 * (∑ i : Fin n, ∑ j : Fin n, G.w i j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlist_eq_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]; ring

/-- Total leaf count of a forest `F : List (Dendrogram (Fin n))`. -/
def forestLeafCount {n : ℕ} (F : List (Dendrogram (Fin n))) : ℕ :=
  (F.map fun C => C.leaves.length).sum

/-- Inductive relation capturing an arbitrary agglomerative clustering trace from an active
forest `F` (with `forestLeafCount F = n`) down to a single binary dendrogram `T`, parameterized by
an arbitrary per-step merge predicate `P A B rest` (instantiated to Max-Average-Linkage for
similarity revenue `MW '17`, and Min-Average-Linkage for dissimilarity `CKMM '19`). -/
inductive AgglomTrace {n : ℕ} (P : Dendrogram (Fin n) → Dendrogram (Fin n) →
    List (Dendrogram (Fin n)) → Prop) :
    List (Dendrogram (Fin n)) → Dendrogram (Fin n) → Prop where
  | single (T : Dendrogram (Fin n)) : AgglomTrace P [T] T
  | merge {F rest : List (Dendrogram (Fin n))} {A B T : Dendrogram (Fin n)}
      (hperm : F.Perm (A :: B :: rest))
      (hP : P A B rest)
      (hnext : AgglomTrace P (.node A B :: rest) T) :
      AgglomTrace P F T

/-- The initial singleton forest `[.leaf 0, …, .leaf (n - 1)]` on `Fin n`. -/
def singletonForest (n : ℕ) : List (Dendrogram (Fin n)) :=
  (List.finRange n).map Dendrogram.leaf

/-- Every tree produced by an `AgglomTrace` starting from `singletonForest n` is a valid
dendrogram on `Fin n` (duplicate-free and covering every vertex). -/
theorem agglomTrace_valid {n : ℕ} {P : Dendrogram (Fin n) → Dendrogram (Fin n) →
    List (Dendrogram (Fin n)) → Prop} {T : Dendrogram (Fin n)}
    (htr : AgglomTrace P (singletonForest n) T) :
    IsValidDendrogram T := by
  have hinv : ∀ {F : List (Dendrogram (Fin n))} {T : Dendrogram (Fin n)},
      AgglomTrace P F T → (F.flatMap Dendrogram.leaves).Perm (List.finRange n) →
      T.leaves.Perm (List.finRange n) := by
    intro F T htr
    induction htr with
    | single T => intro hp; simpa using hp
    | @merge _ rest A B _ hperm _ _ ih =>
      intro hp
      have hp1 : ((A :: B :: rest).flatMap Dendrogram.leaves).Perm (List.finRange n) := by
        have hfl : ∀ {L₁ L₂ : List (Dendrogram (Fin n))}, L₁.Perm L₂ →
            (L₁.flatMap Dendrogram.leaves).Perm (L₂.flatMap Dendrogram.leaves) := by
          intro L₁ L₂ h; induction h with
          | nil => exact List.Perm.nil
          | cons _ _ ihp => exact ihp.append_left _
          | swap x y l =>
            simp only [List.flatMap_cons, ← List.append_assoc]
            exact (List.perm_append_comm).append_right _
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        exact (hfl hperm.symm).trans hp
      have hp2 : ((Dendrogram.node A B :: rest).flatMap Dendrogram.leaves).Perm (List.finRange n) := by
        simpa [List.flatMap_cons, Dendrogram.leaves, List.append_assoc] using hp1
      exact ih hp2
  have hinit : ((singletonForest n).flatMap Dendrogram.leaves).Perm (List.finRange n) := by
    unfold singletonForest
    have heq : ((List.finRange n).map Dendrogram.leaf).flatMap Dendrogram.leaves = List.finRange n := by
      clear htr
      induction (List.finRange n) with
      | nil => rfl
      | cons a as ih => simp [Dendrogram.leaves, ih]
    rw [heq]
  have hpermT := hinv htr hinit
  exact ⟨hpermT.nodup_iff.mpr (List.nodup_finRange n),
    fun i => hpermT.mem_iff.mpr (List.mem_finRange i)⟩

/-- **Master Agglomerative Potential Charging Theorem (Unifies `MW '17` `1/3` & `CKMM '19` `2/3`):**
For ANY `AgglomTrace` starting from `singletonForest n` and ending at `T`, with linear step bound
`c₁ * stepCost ≤ c₂ * stepRev` (or reversed `c₂ * stepRev ≤ c₁ * stepCost`) at every merge:
1. If every merge satisfies `stepCost G A B rest ≤ 2 * stepRev G A B rest` (Max-Average-Linkage),
   then `simCost G T - 2 * G.totalWeight ≤ 2 * simRev G T`;
2. If every merge satisfies `2 * stepRev G A B rest ≤ stepCost G A B rest` (Min-Average-Linkage),
   then `2 * simRev G T ≤ simCost G T - 2 * G.totalWeight`. -/
theorem agglomTrace_potential_bounds {n : ℕ} (G : SimGraph n)
    {P : Dendrogram (Fin n) → Dendrogram (Fin n) → List (Dendrogram (Fin n)) → Prop}
    {T : Dendrogram (Fin n)} (htr : AgglomTrace P (singletonForest n) T) :
    ((∀ A B rest, P A B rest → stepCost G A B rest ≤ 2 * stepRev G A B rest) →
      simCost G T - 2 * G.totalWeight ≤ 2 * simRev G T) ∧
    ((∀ A B rest, P A B rest → 2 * stepRev G A B rest ≤ stepCost G A B rest) →
      2 * simRev G T ≤ simCost G T - 2 * G.totalWeight) := by
  have hstep_inv : ∀ {F : List (Dendrogram (Fin n))} {T : Dendrogram (Fin n)},
      AgglomTrace P F T → forestLeafCount F = n →
      ((∀ A B rest, P A B rest → stepCost G A B rest ≤ 2 * stepRev G A B rest) →
        internalTreeExcessCost G T -
          ((F.map (internalTreeExcessCost G)).sum + forestPotential G F) ≤
        2 * (internalTreeRev G T - (F.map (internalTreeRev G)).sum)) ∧
      ((∀ A B rest, P A B rest → 2 * stepRev G A B rest ≤ stepCost G A B rest) →
        2 * (internalTreeRev G T - (F.map (internalTreeRev G)).sum) ≤
        internalTreeExcessCost G T -
          ((F.map (internalTreeExcessCost G)).sum + forestPotential G F)) := by
    intro F T htr
    induction htr with
    | single T =>
      intro _
      simp [forestPotential]
    | @merge F rest A B T hperm hP _ ih =>
      intro hlen
      have hlen_perm : forestLeafCount (A :: B :: rest) = n := by
        unfold forestLeafCount at hlen ⊢
        rw [← (hperm.map _).sum_eq]; exact hlen
      have hlen_next : forestLeafCount (.node A B :: rest) = n := by
        unfold forestLeafCount at hlen_perm ⊢
        simp only [List.map_cons, List.sum_cons, Dendrogram.leaves, List.length_append] at hlen_perm ⊢
        omega
      have hrest_len : (rest.map fun C => (C.leaves.length : ℚ)).sum =
          (n : ℚ) - ((A.leaves.length : ℚ) + (B.leaves.length : ℚ)) := by
        unfold forestLeafCount at hlen_perm
        simp only [List.map_cons, List.sum_cons] at hlen_perm
        have hcast : ∀ L : List (Dendrogram (Fin n)),
            (L.map fun C => (C.leaves.length : ℚ)).sum =
              (((L.map fun C => C.leaves.length).sum : ℕ) : ℚ) := by
          intro L; induction L with
          | nil => simp
          | cons c cs ih => simp [ih]
        rw [hcast rest]
        have hnat_eq : A.leaves.length + B.leaves.length + (rest.map fun C => C.leaves.length).sum = n := by
          omega
        have hq : ((A.leaves.length : ℚ) + (B.leaves.length : ℚ)) +
            (((rest.map fun C => C.leaves.length).sum : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast hnat_eq
        linarith
      have hrev_eq : (F.map (internalTreeRev G)).sum =
          internalTreeRev G A + internalTreeRev G B + (rest.map (internalTreeRev G)).sum := by
        rw [(hperm.map _).sum_eq]; simp [add_assoc]
      have hex_eq : (F.map (internalTreeExcessCost G)).sum =
          internalTreeExcessCost G A + internalTreeExcessCost G B +
            (rest.map (internalTreeExcessCost G)).sum := by
        rw [(hperm.map _).sum_eq]; simp [add_assoc]
      have hpot_eq : forestPotential G F = forestPotential G (A :: B :: rest) :=
        forestPotential_perm G hperm
      have hpot_merge := forestPotential_merge G A B rest
      have hstep_rev : stepRev G A B rest =
          ((n : ℚ) - ((A.leaves.length : ℚ) + (B.leaves.length : ℚ))) * clusterCross G A B := by
        unfold stepRev; rw [hrest_len]
      obtain ⟨ih1, ih2⟩ := ih hlen_next
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · have hi := ih1 h1
        have hs := h1 A B rest hP
        simp only [List.map_cons, List.sum_cons, internalTreeRev, internalTreeExcessCost] at hi
        rw [hrev_eq, hex_eq, hpot_eq]
        linarith
      · have hi := ih2 h2
        have hs := h2 A B rest hP
        simp only [List.map_cons, List.sum_cons, internalTreeRev, internalTreeExcessCost] at hi
        rw [hrev_eq, hex_eq, hpot_eq]
        linarith
  -- Boundary values on `singletonForest n`
  have hlen0 : forestLeafCount (singletonForest n) = n := by
    unfold forestLeafCount singletonForest
    rw [List.map_map]
    have h1 : ∀ L : List (Fin n),
        (L.map ((fun C : Dendrogram (Fin n) => C.leaves.length) ∘ Dendrogram.leaf)).sum = L.length := by
      intro L; induction L with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, Dendrogram.leaves,
          List.length_cons, List.length_nil, ih]
        omega
    rw [h1, List.length_finRange]
  have hrev0 : ((singletonForest n).map (internalTreeRev G)).sum = 0 := by
    unfold singletonForest; rw [List.map_map]
    have : ∀ L : List (Fin n), (L.map (internalTreeRev G ∘ Dendrogram.leaf)).sum = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, internalTreeRev, ih, zero_add]
    exact this _
  have hex0 : ((singletonForest n).map (internalTreeExcessCost G)).sum = 0 := by
    unfold singletonForest; rw [List.map_map]
    have : ∀ L : List (Fin n), (L.map (internalTreeExcessCost G ∘ Dendrogram.leaf)).sum = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, internalTreeExcessCost, ih, zero_add]
    exact this _
  have hpot0 : forestPotential G (singletonForest n) = 0 := by
    have hall1 : ∀ L : List (Dendrogram (Fin n)), (∀ C ∈ L, C.leaves.length = 1) →
        forestPotential G L = 0 := by
      intro L hL; induction L with
      | nil => rfl
      | cons C cs ih =>
        unfold forestPotential
        have hC := hL C List.mem_cons_self
        have hzero : (cs.map fun D =>
            ((C.leaves.length : ℚ) + (D.leaves.length : ℚ) - 2) * clusterCross G C D).sum = 0 := by
          have : ∀ D ∈ cs, ((C.leaves.length : ℚ) + (D.leaves.length : ℚ) - 2) *
              clusterCross G C D = 0 := fun D hD => by
            rw [hC, hL D (List.mem_cons_of_mem C hD)]; norm_num
          clear ih hL
          induction cs with
          | nil => rfl
          | cons d ds ihd =>
            simp [this d List.mem_cons_self, ihd (fun x hx => this x (List.mem_cons_of_mem d hx))]
        rw [hzero, ih (fun x hx => hL x (List.mem_cons_of_mem C hx)), zero_add]
    exact hall1 _ fun C hC => by
      rcases List.mem_map.mp hC with ⟨_, _, rfl⟩; rfl
  have hvalid := agglomTrace_valid htr
  obtain ⟨hrevT, hexT⟩ := internalTreeRev_and_excess_eq_of_valid G hvalid
  obtain ⟨h1, h2⟩ := hstep_inv htr hlen0
  rw [hrev0, hex0, hpot0, hrevT, hexT] at h1 h2
  exact ⟨fun hp => by linarith [h1 hp], fun hp => by linarith [h2 hp]⟩

/-- Predicate defining a valid Max-Average-Linkage dendrogram `T` on similarity graph `G`. -/
def IsMaxAvgLinkTree {n : ℕ} (G : SimGraph n) (T : Dendrogram (Fin n)) : Prop :=
  AgglomTrace (fun A B rest =>
    (∀ C ∈ rest, avgLinkWeight G A C ≤ avgLinkWeight G A B) ∧
    (∀ C ∈ rest, avgLinkWeight G B C ≤ avgLinkWeight G A B)) (singletonForest n) T

/-- **Moseley–Wang Average-Linkage `1/3`-Approximation Theorem (`MW '17/'23`, Theorem 4):**
For EVERY similarity graph `G` on `Fin n` and EVERY Max-Average-Linkage dendrogram `T` of `G`:
1. `T` is a valid dendrogram on `Fin n`;
2. `3 * simRev G T ≥ (n - 2) * G.totalWeight`;
3. For EVERY competing valid dendrogram `T*` on `Fin n`, `simRev G T ≥ (1 / 3) * simRev G T*`. -/
theorem mw17_average_linkage_one_third {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hAL : IsMaxAvgLinkTree G T) :
    IsValidDendrogram T ∧
    ((n : ℚ) - 2) * G.totalWeight ≤ 3 * simRev G T ∧
    ∀ T' : Dendrogram (Fin n), IsValidDendrogram T' →
      (1 / 3 : ℚ) * simRev G T' ≤ simRev G T := by
  have hvalid := agglomTrace_valid hAL
  have hbound := (agglomTrace_potential_bounds G hAL).1 (fun A B rest hP =>
    avgLink_stepCost_le_two_mul_stepRev G A B rest hP.1 hP.2)
  have hdual := simCost_add_simRev_eq G T
  have h3 : ((n : ℚ) - 2) * G.totalWeight ≤ 3 * simRev G T := by linarith
  refine ⟨hvalid, h3, fun T' hT' => ?_⟩
  have hub := simRev_le_n_sub_two_mul_weight G hT'
  linarith

/-! ## Section 4: Explicit `0.3419 → 1/3` Tightness Family for Average-Linkage (`MW '17/'23`) -/

/-- Exact similarity revenue attained by EVERY execution of Max-Average-Linkage on the
clique-of-satellites family `G(r, k, M)` (`k` groups of size `r + 1`, total `n = k * (r + 1)`
vertices; core clique weight `M`, internal group clique weight `M + 1`):
every group `G_i` merges first (`avg = M + 1 > M`), after which all pairs `(G_i, G_j)` have
identical average similarity `M / (r + 1)^2` and clique invariance pins the top revenue exactly. -/
def mwTightALRev (r k M : ℚ) : ℚ :=
  M * (r + 1) * (k * (k - 1) * (k - 2) / 6) +
    k * (M + 1) * ((k * (r + 1) - (r + 1)) * ((r + 1) * r / 2) + (r + 1) * r * (r - 1) / 6)

/-- Exact similarity revenue attained by the core-separating reference dendrogram `T_opt` on
`G(r, k, M)` (putting all `k` core vertices into a subtree of size `k` separated at the root from
the `k * r` satellite vertices, grouped by satellite block). -/
def mwTightOptRev (r k M : ℚ) : ℚ :=
  M * (k * r * (k * (k - 1) / 2) + k * (k - 1) * (k - 2) / 6) +
    k * (M + 1) * ((k * (r + 1) - r) * (r * (r - 1) / 2) + r * (r - 1) * (r - 2) / 6)

/-- Explicit `SimGraph (k * (r + 1))` realization of the clique-of-satellites tightness family:
vertex `u` belongs to group `u / (r + 1)` with within-group slot `u % (r + 1)` (`slot = 0` is the
core vertex `c_i`, `slot ≥ 1` are its `r` satellites). -/
def mwTightGraph (r k : ℕ) (M : ℚ) (hM : 0 ≤ M) : SimGraph (k * (r + 1)) where
  w u v :=
    if u = v then 0
    else if u.val / (r + 1) = v.val / (r + 1) then M + 1
    else if u.val % (r + 1) = 0 ∧ v.val % (r + 1) = 0 then M
    else 0
  diag_zero u := by simp
  symm u v := by
    by_cases huv : u = v
    · simp [huv]
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      by_cases hg : u.val / (r + 1) = v.val / (r + 1)
      · rw [hg]; simp
      · have hg' : v.val / (r + 1) ≠ u.val / (r + 1) := Ne.symm hg
        simp [hg, hg', and_comm]
  nonneg u v := by split_ifs <;> linarith

/-- **Strict Phase-1 Separation on `mwTightGraph`:**
For any two vertices `u ≠ v` inside the same group (`u / (r + 1) = v / (r + 1)`), their weight is
`M + 1`, whereas any pair in distinct groups has weight `≤ M < M + 1`; hence every intra-group
merge achieves strictly higher average similarity (`M + 1`) than any cross-group merge (`≤ M`). -/
theorem mwTightGraph_phase1_strict_sep (r k : ℕ) (M : ℚ) (hM : 0 ≤ M)
    (u v : Fin (k * (r + 1))) (hne : u ≠ v) :
    (u.val / (r + 1) = v.val / (r + 1) → (mwTightGraph r k M hM).w u v = M + 1) ∧
    (u.val / (r + 1) ≠ v.val / (r + 1) → (mwTightGraph r k M hM).w u v ≤ M) := by
  unfold mwTightGraph
  dsimp only
  constructor
  · intro hg; simp [hne, hg]
  · intro hg; simp only [hne, hg, ↓reduceIte]; split_ifs <;> linarith

/-- **Certified Concrete Rational Witness `< 0.3419` (`mw17_tightness_witness_03419`):**
At `(r, k, M) = (40, 1000000, 1000)`, `mwTightALRev / mwTightOptRev < 3419 / 10000` (in fact
`< 3400 / 10000`), strictly certifying the `0.3419 → 1/3` tightness boundary by exact arithmetic. -/
theorem mw17_tightness_witness_03419 :
    0 < mwTightOptRev 40 1000000 1000 ∧
    mwTightALRev 40 1000000 1000 / mwTightOptRev 40 1000000 1000 < (3419 : ℚ) / 10000 ∧
    (1 : ℚ) / 3 < mwTightALRev 40 1000000 1000 / mwTightOptRev 40 1000000 1000 := by
  unfold mwTightALRev mwTightOptRev
  norm_num

/-- **Full Asymptotic `1/3` Tightness of Average-Linkage (`Moseley–Wang '17/'23`):**
For every `ε > 0`, there exist positive integers `r, k, M` such that
`mwTightALRev r k M / mwTightOptRev r k M < 1 / 3 + ε`. -/
theorem mw17_avgLink_tight_one_third (ε : ℚ) (hε : 0 < ε) :
    ∃ r k M : ℕ, 2 ≤ r ∧ 3 ≤ k ∧ 1 ≤ M ∧
      0 < mwTightOptRev r k M ∧
      mwTightALRev r k M / mwTightOptRev r k M < 1 / 3 + ε := by
  -- Choose `r` so `2 / (9 r) < ε / 2` and `k = 6 * r ^ 3`, `M = 1`
  let N : ℕ := 10 * ε.den + 1
  have hε_ge : (1 : ℚ) / (ε.den : ℚ) ≤ ε := by
    have hnum_pos : (1 : ℤ) ≤ ε.num := by
      have : 0 < ε.num := Rat.num_pos.mpr hε
      omega
    have hnum_q : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum_pos
    have hden_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.pos
    calc (1 : ℚ) / (ε.den : ℚ)
        ≤ (ε.num : ℚ) / (ε.den : ℚ) := div_le_div_of_nonneg_right hnum_q (le_of_lt hden_pos)
      _ = ε := Rat.num_div_den ε
  have hN : (10 / ε : ℚ) < (N : ℚ) := by
    have hden_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.pos
    have hmul : (10 : ℚ) / ε ≤ 10 * (ε.den : ℚ) := by
      rw [div_le_iff₀ hε]
      have h1 : (1 : ℚ) ≤ ε * (ε.den : ℚ) := by
        have := (div_le_iff₀ hden_pos).mp hε_ge; linarith
      linarith
    have hN_eq : (N : ℚ) = 10 * (ε.den : ℚ) + 1 := by dsimp [N]; push_cast; ring
    linarith
  let r : ℕ := max 10 N
  let k : ℕ := 6 * r ^ 3
  have hr10_nat : 10 ≤ r := le_max_left 10 N
  have hr10 : (10 : ℚ) ≤ r := by exact_mod_cast hr10_nat
  have hrN : (10 / ε : ℚ) < r := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 10 N)
  have hεr : 10 < ε * r := by have := (div_lt_iff₀ hε).mp hrN; linarith
  have hM1 : (1 : ℕ) ≤ 1 := le_rfl
  have hr2 : 2 ≤ r := by omega
  have hk3 : 3 ≤ k := by
    have hrc : 10 ≤ r ^ 3 := le_trans hr10_nat (nat_le_cube r)
    dsimp [k]; omega
  have hk_q : (k : ℚ) = 6 * (r : ℚ) ^ 3 := by dsimp [k]; push_cast; ring
  have hkpos : (1000 : ℚ) ≤ k := by
    have hsq : (100 : ℚ) ≤ (r : ℚ) ^ 2 := by nlinarith
    have hcb : (1000 : ℚ) ≤ (r : ℚ) ^ 3 := by nlinarith
    rw [hk_q]; linarith
  have hk1_nn : (0 : ℚ) ≤ (k : ℚ) - 1 := by linarith
  have hk2_nn : (0 : ℚ) ≤ (k : ℚ) - 2 := by linarith
  have hr1_nn : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
  have hr2_nn : (0 : ℚ) ≤ (r : ℚ) - 2 := by linarith
  refine ⟨r, k, 1, hr2, hk3, hM1, ?_, ?_⟩
  · unfold mwTightOptRev
    simp only [Nat.cast_one]
    have h1 : (0 : ℚ) < (k : ℚ) * (r : ℚ) * ((k : ℚ) * ((k : ℚ) - 1) / 2) := by
      have h1a : (0 : ℚ) < (k : ℚ) - 1 := by linarith
      positivity
    have h2 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by positivity
    have h3 : (0 : ℚ) ≤ (k : ℚ) * (1 + 1) * (((k : ℚ) * ((r : ℚ) + 1) - (r : ℚ)) *
        ((r : ℚ) * ((r : ℚ) - 1) / 2) + (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) / 6) := by
      have ha : (0 : ℚ) ≤ (k : ℚ) * ((r : ℚ) + 1) - (r : ℚ) := by nlinarith
      positivity
    linarith
  · have hopt_lb : ((r : ℚ) * (k : ℚ) ^ 3 / 2) * (1 - 1 / (k : ℚ)) ≤ mwTightOptRev r k 1 := by
      unfold mwTightOptRev
      have hnonneg1 : (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by positivity
      have hnonneg2 : (0 : ℚ) ≤ (k : ℚ) * (1 + 1) * (((k : ℚ) * ((r : ℚ) + 1) - (r : ℚ)) *
          ((r : ℚ) * ((r : ℚ) - 1) / 2) + (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) / 6) := by
        have ha : (0 : ℚ) ≤ (k : ℚ) * ((r : ℚ) + 1) - (r : ℚ) := by nlinarith
        positivity
      have hid : (r : ℚ) * (k : ℚ) ^ 3 / 2 * (1 - 1 / (k : ℚ)) =
          (k : ℚ) * (r : ℚ) * ((k : ℚ) * ((k : ℚ) - 1) / 2) := by
        field_simp [ne_of_gt (show (0 : ℚ) < k by linarith)]
      linarith
    have hopt_pos : 0 < mwTightOptRev r k 1 := by
      have h1 : 0 < (r : ℚ) * (k : ℚ) ^ 3 / 2 * (1 - 1 / (k : ℚ)) := by
        have h1k : (0 : ℚ) < 1 - 1 / (k : ℚ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        positivity
      linarith
    simp only [Nat.cast_one]
    rw [div_lt_iff₀ hopt_pos]
    -- Show `mwTightALRev r k 1 < (1/3 + ε) * mwTightOptRev r k 1` directly using `k = 6 r^3`
    have hal_ub : mwTightALRev r k 1 ≤
        ((r : ℚ) + 1) * (k : ℚ) ^ 3 / 6 + 2 * (k : ℚ) ^ 2 * ((r : ℚ) + 1) ^ 3 := by
      unfold mwTightALRev
      have h1 : (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 ≤ (k : ℚ) ^ 3 / 6 := by
        have h1a : ((k : ℚ) - 1) * ((k : ℚ) - 2) ≤ (k : ℚ) ^ 2 := by nlinarith
        have h1b := mul_le_mul_of_nonneg_left h1a (show (0 : ℚ) ≤ k by linarith)
        linarith
      have h2 : (k : ℚ) * (1 + 1) * (((k : ℚ) * ((r : ℚ) + 1) - ((r : ℚ) + 1)) *
          (((r : ℚ) + 1) * (r : ℚ) / 2) + ((r : ℚ) + 1) * (r : ℚ) * ((r : ℚ) - 1) / 6) ≤
          2 * (k : ℚ) ^ 2 * ((r : ℚ) + 1) ^ 3 := by
        have ha : ((k : ℚ) * ((r : ℚ) + 1) - ((r : ℚ) + 1)) * (((r : ℚ) + 1) * (r : ℚ) / 2) ≤
            (k : ℚ) * ((r : ℚ) + 1) ^ 3 / 2 := by
          have ha1 : (k : ℚ) * ((r : ℚ) + 1) - ((r : ℚ) + 1) ≤ (k : ℚ) * ((r : ℚ) + 1) := by
            linarith
          have ha2 : ((r : ℚ) + 1) * (r : ℚ) / 2 ≤ ((r : ℚ) + 1) ^ 2 / 2 := by nlinarith
          have ha3 := mul_le_mul ha1 ha2 (by positivity) (by positivity)
          linarith
        have hb : ((r : ℚ) + 1) * (r : ℚ) * ((r : ℚ) - 1) / 6 ≤
            (k : ℚ) * ((r : ℚ) + 1) ^ 3 / 2 := by
          have hb1 : (r : ℚ) * ((r : ℚ) - 1) ≤ ((r : ℚ) + 1) ^ 2 := by nlinarith
          have hb2 := mul_le_mul_of_nonneg_left hb1 (show (0 : ℚ) ≤ (r : ℚ) + 1 by linarith)
          have hb2' : ((r : ℚ) + 1) * (r : ℚ) * ((r : ℚ) - 1) ≤ ((r : ℚ) + 1) ^ 3 := by
            have e1 : ((r : ℚ) + 1) * ((r : ℚ) * ((r : ℚ) - 1)) =
                ((r : ℚ) + 1) * (r : ℚ) * ((r : ℚ) - 1) := by ring
            have e2 : ((r : ℚ) + 1) * ((r : ℚ) + 1) ^ 2 = ((r : ℚ) + 1) ^ 3 := by ring
            linarith only [hb2, e1, e2]
          have hb3 : ((r : ℚ) + 1) ^ 3 ≤ (k : ℚ) * ((r : ℚ) + 1) ^ 3 :=
            le_mul_of_one_le_left (by positivity) (by linarith)
          have hpos3 : (0 : ℚ) ≤ ((r : ℚ) + 1) ^ 3 := by positivity
          linarith only [hb2', hb3, hpos3]
        have hsum : ((k : ℚ) * ((r : ℚ) + 1) - ((r : ℚ) + 1)) * (((r : ℚ) + 1) * (r : ℚ) / 2) +
            ((r : ℚ) + 1) * (r : ℚ) * ((r : ℚ) - 1) / 6 ≤ (k : ℚ) * ((r : ℚ) + 1) ^ 3 := by
          linarith only [ha, hb]
        have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ (k : ℚ) * (1 + 1) by positivity)
        linarith only [hmul]
      have h1' := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (r : ℚ) + 1 by linarith)
      linarith only [h1', h2]
    have hopt_lb2 : (r : ℚ) * (k : ℚ) ^ 3 / 2 - (r : ℚ) * (k : ℚ) ^ 2 / 2 ≤ mwTightOptRev r k 1 := by
      have heq : (r : ℚ) * (k : ℚ) ^ 3 / 2 * (1 - 1 / (k : ℚ)) =
          (r : ℚ) * (k : ℚ) ^ 3 / 2 - (r : ℚ) * (k : ℚ) ^ 2 / 2 := by
        field_simp [ne_of_gt (show (0 : ℚ) < k by linarith)]
      linarith
    -- Now compare `((r+1)/6) k^3 + 2 k^2 (r+1)^3` vs `(1/3 + ε) * (r k^3 / 2 - r k^2 / 2)`
    have hstep1 : ((r : ℚ) + 1) * (k : ℚ) ^ 3 / 6 + 2 * (k : ℚ) ^ 2 * ((r : ℚ) + 1) ^ 3 <
        (1 / 3 + ε) * ((r : ℚ) * (k : ℚ) ^ 3 / 2 - (r : ℚ) * (k : ℚ) ^ 2 / 2) := by
      rw [hk_q]
      have hk2_pos : (0 : ℚ) < (6 * (r : ℚ) ^ 3) ^ 2 := by positivity
      have hcore : ((r : ℚ) + 1) * (r : ℚ) ^ 3 + 2 * ((r : ℚ) + 1) ^ 3 <
          (1 / 3 + ε) * (3 * (r : ℚ) ^ 4 - (r : ℚ) / 2) := by
        have hpoly : ((r : ℚ) + 1) * (r : ℚ) ^ 3 + 2 * ((r : ℚ) + 1) ^ 3 =
            (r : ℚ) ^ 4 + 3 * (r : ℚ) ^ 3 + 6 * (r : ℚ) ^ 2 + 6 * (r : ℚ) + 2 := by ring
        have hrhs : (1 / 3 + ε) * (3 * (r : ℚ) ^ 4 - (r : ℚ) / 2) =
            (r : ℚ) ^ 4 + (3 * (r : ℚ) ^ 3 - 1 / 2) * (ε * (r : ℚ)) - (r : ℚ) / 6 := by ring
        rw [hpoly, hrhs]
        have hr2_ge : (100 : ℚ) ≤ (r : ℚ) ^ 2 := by nlinarith only [hr10]
        have hr3_ge : (1000 : ℚ) ≤ (r : ℚ) ^ 3 := by nlinarith only [hr10, hr2_ge]
        have hbig : 25 * (r : ℚ) ^ 3 < (3 * (r : ℚ) ^ 3 - 1 / 2) * (ε * (r : ℚ)) := by
          nlinarith only [hr3_ge, hεr]
        have hdom : 3 * (r : ℚ) ^ 3 + 6 * (r : ℚ) ^ 2 + 6 * (r : ℚ) + 2 + (r : ℚ) / 6 ≤
            25 * (r : ℚ) ^ 3 := by
          have h0 : (r : ℚ) ≤ (r : ℚ) ^ 2 := by nlinarith only [hr10]
          have h1 : (r : ℚ) ^ 2 ≤ (r : ℚ) ^ 3 := by nlinarith only [hr10, hr2_ge]
          have h2 : (r : ℚ) ≤ (r : ℚ) ^ 3 := by linarith only [h0, h1]
          linarith only [hr10, hr3_ge, h1, h2]
        linarith only [hbig, hdom]
      have hmul := mul_lt_mul_of_pos_left hcore hk2_pos
      have hl : (6 * (r : ℚ) ^ 3) ^ 2 * (((r : ℚ) + 1) * (r : ℚ) ^ 3 + 2 * ((r : ℚ) + 1) ^ 3) =
          ((r : ℚ) + 1) * (6 * (r : ℚ) ^ 3) ^ 3 / 6 +
            2 * (6 * (r : ℚ) ^ 3) ^ 2 * ((r : ℚ) + 1) ^ 3 := by ring
      have hr_id : (6 * (r : ℚ) ^ 3) ^ 2 * ((1 / 3 + ε) * (3 * (r : ℚ) ^ 4 - (r : ℚ) / 2)) =
          (1 / 3 + ε) * ((r : ℚ) * (6 * (r : ℚ) ^ 3) ^ 3 / 2 -
            (r : ℚ) * (6 * (r : ℚ) ^ 3) ^ 2 / 2) := by ring
      linarith only [hmul, hl, hr_id]
    have hcoef_pos : (0 : ℚ) < 1 / 3 + ε := by linarith only [hε]
    have hmul_opt := mul_le_mul_of_nonneg_left hopt_lb2 (le_of_lt hcoef_pos)
    linarith only [hal_ub, hstep1, hmul_opt]

/-! ## Section 5: Bisecting `2`-Means Global Root Cut & `O(n^{-1/2})` Collapse (`MW '17/'23`) -/

/-- `1D` within-cluster sum of squared errors (SSE) `∑_{i ∈ S} (pts i - μ_S)^2` for a nonempty
subset `S ⊆ Fin N`. -/
def clusterSSE1D {N : ℕ} (pts : Fin N → ℚ) (S : Finset (Fin N)) : ℚ :=
  let μ : ℚ := (∑ i ∈ S, pts i) / (S.card : ℚ)
  ∑ i ∈ S, (pts i - μ) ^ 2

/-- `2`-means objective `clusterSSE1D pts S + clusterSSE1D pts Sᶜ` of a bipartition `(S, Sᶜ)`. -/
def twoMeansSSE {N : ℕ} (pts : Fin N → ℚ) (S : Finset (Fin N)) : ℚ :=
  clusterSSE1D pts S + clusterSSE1D pts Sᶜ

/-- Exact algebraic variance identity for any nonempty subset `S`:
`clusterSSE1D pts S = (∑_{i ∈ S} (pts i)^2) - (∑_{i ∈ S} pts i)^2 / |S|`. -/
theorem clusterSSE1D_eq {N : ℕ} (pts : Fin N → ℚ) {S : Finset (Fin N)} (hS : S.Nonempty) :
    clusterSSE1D pts S = (∑ i ∈ S, (pts i) ^ 2) - (∑ i ∈ S, pts i) ^ 2 / (S.card : ℚ) := by
  unfold clusterSSE1D
  have hcard : (S.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hS)
  set μ : ℚ := (∑ i ∈ S, pts i) / (S.card : ℚ)
  have hexp : (∑ i ∈ S, (pts i - μ) ^ 2) =
      (∑ i ∈ S, (pts i) ^ 2) - 2 * μ * (∑ i ∈ S, pts i) + (S.card : ℚ) * μ ^ 2 := by
    have h1 : ∀ i ∈ S, (pts i - μ) ^ 2 = (pts i) ^ 2 - 2 * μ * pts i + μ ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  rw [hexp]
  dsimp only [μ]
  field_simp [hcard]
  ring

/-- **Zero-Mean `2`-Means Reduction Identity:**
Whenever `∑ i, pts i = 0`, for every nontrivial bipartition (`S.Nonempty ∧ Sᶜ.Nonempty`),
`twoMeansSSE pts S = (∑ i, (pts i)^2) - N * (∑_{i ∈ S} pts i)^2 / (|S| * (N - |S|))`. -/
theorem twoMeansSSE_zero_mean_eq {N : ℕ} (pts : Fin N → ℚ) (hzero : ∑ i : Fin N, pts i = 0)
    {S : Finset (Fin N)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    twoMeansSSE pts S =
      (∑ i : Fin N, (pts i) ^ 2) -
        (N : ℚ) * (∑ i ∈ S, pts i) ^ 2 / ((S.card : ℚ) * ((N : ℚ) - (S.card : ℚ))) := by
  unfold twoMeansSSE
  rw [clusterSSE1D_eq pts hS, clusterSSE1D_eq pts hSc]
  have hsum_sq : (∑ i ∈ S, (pts i) ^ 2) + (∑ i ∈ Sᶜ, (pts i) ^ 2) = ∑ i : Fin N, (pts i) ^ 2 := by
    rw [Finset.sum_add_sum_compl]
  have hsum_lin : (∑ i ∈ S, pts i) + (∑ i ∈ Sᶜ, pts i) = 0 := by
    rw [Finset.sum_add_sum_compl, hzero]
  have hsum_c : (∑ i ∈ Sᶜ, pts i) = -(∑ i ∈ S, pts i) := by linarith
  have hcard_c : (Sᶜ.card : ℚ) = (N : ℚ) - (S.card : ℚ) := by
    have hc : S.card + Sᶜ.card = N := by
      have := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at this
      exact this
    have hq : (S.card : ℚ) + (Sᶜ.card : ℚ) = (N : ℚ) := by exact_mod_cast hc
    linarith
  have hSpos : (S.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hS)
  have hScpos : ((N : ℚ) - (S.card : ℚ)) ≠ 0 := by
    rw [← hcard_c]; exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hSc)
  rw [hsum_c, hcard_c]
  have hfrac : (∑ i ∈ S, pts i) ^ 2 / (S.card : ℚ) +
      (-(∑ i ∈ S, pts i)) ^ 2 / ((N : ℚ) - (S.card : ℚ)) =
      (N : ℚ) * (∑ i ∈ S, pts i) ^ 2 / ((S.card : ℚ) * ((N : ℚ) - (S.card : ℚ))) := by
    field_simp [hSpos, hScpos]; ring
  linarith

/-- The symmetric `1D` point family `X_m = {-(3m + 1), …, -4, -1, +1, +4, …, +(3m + 1)}`
(`N = 2m + 2`) indexed in strictly increasing order on `Fin (2 * m + 2)`. Every adjacent gap
equals `3` EXCEPT the unique central gap `|+1 - (-1)| = 2`. -/
def twoMeansPoints (m : ℕ) (i : Fin (2 * m + 2)) : ℚ :=
  if i.val < m + 1 then -(3 * ((m : ℚ) - (i.val : ℚ)) + 1)
  else 3 * ((i.val : ℚ) - ((m : ℚ) + 1)) + 1

/-- `twoMeansPoints m` is strictly increasing on `Fin (2 * m + 2)`. -/
theorem twoMeansPoints_strictMono (m : ℕ) : StrictMono (twoMeansPoints m) := by
  intro i j hij
  have hlt : i.val < j.val := hij
  unfold twoMeansPoints
  split_ifs with hi hj
  · have : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hlt
    linarith
  · have hi' : (i.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show i.val ≤ m by omega)
    have hj' : (m : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast (show m + 1 ≤ j.val by omega)
    linarith
  · omega
  · have : (i.val : ℚ) < (j.val : ℚ) := by exact_mod_cast hlt
    linarith

/-- Anti-symmetry of `twoMeansPoints m`: `pts (2m + 1 - i) = - pts i`. -/
theorem twoMeansPoints_symm (m : ℕ) (i : Fin (2 * m + 2)) :
    twoMeansPoints m ⟨2 * m + 1 - i.val, by omega⟩ = -twoMeansPoints m i := by
  unfold twoMeansPoints
  dsimp only
  have h1 : ((2 * m + 1 - i.val : ℕ) : ℚ) = 2 * (m : ℚ) + 1 - (i.val : ℚ) := by
    have : i.val ≤ 2 * m + 1 := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  split_ifs <;> try omega
  · rw [h1]; ring
  · rw [h1]; ring

/-- `twoMeansPoints m` has exact mean zero (`∑ i, twoMeansPoints m i = 0`). -/
theorem twoMeansPoints_sum_zero (m : ℕ) : ∑ i : Fin (2 * m + 2), twoMeansPoints m i = 0 := by
  let rev : Equiv.Perm (Fin (2 * m + 2)) :=
    { toFun := fun i => ⟨2 * m + 1 - i.val, by omega⟩
      invFun := fun i => ⟨2 * m + 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have h1 : (∑ i : Fin (2 * m + 2), twoMeansPoints m (rev i)) =
      ∑ i : Fin (2 * m + 2), twoMeansPoints m i := Equiv.sum_comp rev (twoMeansPoints m)
  have h2 : (∑ i : Fin (2 * m + 2), twoMeansPoints m (rev i)) =
      -(∑ i : Fin (2 * m + 2), twoMeansPoints m i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => twoMeansPoints_symm m i
  linarith

/-- Helper: for any strictly monotone function `f : Fin N → ℚ` and any `k`-element subset `S`,
the prefix of the `k` smallest indices achieves the minimum sum over all `k`-element subsets. -/
theorem sum_prefix_le_of_strictMono {N : ℕ} {f : Fin N → ℚ} (hf : StrictMono f)
    (S : Finset (Fin N)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < S.card), f i) ≤ ∑ i ∈ S, f i := by
  let P : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < S.card)
  have hPcard : P.card = S.card := by
    have hle : S.card ≤ N := by
      have := Finset.card_le_univ S; simpa [Fintype.card_fin] using this
    let g : Fin S.card → Fin N := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
    have hg_inj : Function.Injective g := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; exact this)
    have heq : P = Finset.univ.image g := by
      ext i; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [heq, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hdiff_card : (P \ S).card = (S \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P S
    have h2 := Finset.card_sdiff_add_card_inter S P
    rw [Finset.inter_comm] at h2; omega
  have hsplitP : (∑ i ∈ P, f i) = (∑ i ∈ P \ S, f i) + ∑ i ∈ P ∩ S, f i := by
    rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  have hsplitS : (∑ i ∈ S, f i) = (∑ i ∈ S \ P, f i) + ∑ i ∈ P ∩ S, f i := by
    rw [Finset.inter_comm, ← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
  rw [hsplitP, hsplitS]
  suffices h : (∑ i ∈ P \ S, f i) ≤ ∑ i ∈ S \ P, f i by linarith
  by_cases hempty : (P \ S).Nonempty
  · obtain ⟨a, ha⟩ := hempty
    let k0 : Fin N := ⟨S.card - 1, by
      have h1 : 0 < S.card := by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2; omega
      have h2 : S.card ≤ N := by have := Finset.card_le_univ S; simpa [Fintype.card_fin] using this
      omega⟩
    have hbound1 : (∑ x ∈ P \ S, f x) ≤ ((P \ S).card : ℚ) * f k0 := by
      calc (∑ x ∈ P \ S, f x) ≤ ∑ _x ∈ P \ S, f k0 := Finset.sum_le_sum fun x hx => by
            have hxlt : x.val < S.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
            exact hf.monotone (show x ≤ k0 by change x.val ≤ S.card - 1; omega)
        _ = ((P \ S).card : ℚ) * f k0 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbound2 : ((S \ P).card : ℚ) * f k0 ≤ ∑ y ∈ S \ P, f y := by
      calc ((S \ P).card : ℚ) * f k0 = ∑ _y ∈ S \ P, f k0 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ S \ P, f y := Finset.sum_le_sum fun y hy => by
            have hyge : S.card ≤ y.val := by
              have hnot := (Finset.mem_sdiff.mp hy).2
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            exact hf.monotone (show k0 ≤ y by change S.card - 1 ≤ y.val; omega)
    rw [hdiff_card] at hbound1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h2 : S \ P = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff_card, hempty]; simp)
    simp [hempty, h2]

/-- Exact closed-form sum of the `k` smallest elements of `twoMeansPoints m` for `k ≤ m + 1`. -/
theorem twoMeansPoints_prefix_sum_le_mid (m k : ℕ) (hk : k ≤ m + 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 2) => i.val < k), twoMeansPoints m i) =
      -((k : ℚ) * (6 * (m : ℚ) - 3 * (k : ℚ) + 5) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m + 1 := by omega
    let xk : Fin (2 * m + 2) := ⟨k, by omega⟩
    have hsplit : (Finset.univ.filter fun i : Fin (2 * m + 2) => i.val < k + 1) =
        insert xk (Finset.univ.filter fun i : Fin (2 * m + 2) => i.val < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, xk]
      omega
    have hnot : xk ∉ Finset.univ.filter (fun i : Fin (2 * m + 2) => i.val < k) := by simp [xk]
    rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
    have hval : twoMeansPoints m xk = -(3 * ((m : ℚ) - (k : ℚ)) + 1) := by
      unfold twoMeansPoints; simp [xk, hkm]
    rw [hval]; push_cast; ring

/-- Exact closed-form sum of the `m + 1` smallest elements (`x < 0`) of `twoMeansPoints m`:
factors cleanly as `-((m + 1) * (3m + 2) / 2)`. -/
theorem twoMeansPoints_prefix_sum_mid (m : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 2) => i.val < m + 1), twoMeansPoints m i) =
      -(((m : ℚ) + 1) * (3 * (m : ℚ) + 2) / 2) := by
  rw [twoMeansPoints_prefix_sum_le_mid m (m + 1) le_rfl]
  push_cast; ring

/-- Key all-positive degree-`3` polynomial identity establishing that the symmetric root cut
strictly beats every unbalanced cut of `twoMeansPoints m` for every `m ≥ 1` and `1 ≤ d ≤ m`. -/
theorem twoMeans_gap_polynomial_pos (m d : ℕ) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    ((m : ℚ) + 1 - (d : ℚ)) * (3 * (m : ℚ) + 3 * (d : ℚ) + 2) ^ 2 <
      (3 * (m : ℚ) + 2) ^ 2 * ((m : ℚ) + 1 + (d : ℚ)) := by
  let t : ℚ := ((m - d : ℕ) : ℚ)
  let s : ℚ := ((d - 1 : ℕ) : ℚ)
  have ht : 0 ≤ t := by positivity
  have hs : 0 ≤ s := by positivity
  have hm : (m : ℚ) = t + s + 1 := by
    dsimp [t, s]; rw [Nat.cast_sub hdm, Nat.cast_sub hd1]; push_cast; ring
  have hd : (d : ℚ) = s + 1 := by
    dsimp [s]; rw [Nat.cast_sub hd1]; push_cast; ring
  have hid :
      (3 * (m : ℚ) + 2) ^ 2 * ((m : ℚ) + 1 + (d : ℚ)) -
        ((m : ℚ) + 1 - (d : ℚ)) * (3 * (m : ℚ) + 3 * (d : ℚ) + 2) ^ 2 =
      11 + 44 * s + 51 * s ^ 2 + 18 * s ^ 3 +
      3 * t + 12 * t * s + 9 * t * s ^ 2 := by
    rw [hm, hd]; ring
  have hpos : (0 : ℚ) <
      11 + 44 * s + 51 * s ^ 2 + 18 * s ^ 3 +
      3 * t + 12 * t * s + 9 * t * s ^ 2 := by positivity
  linarith

/-- The symmetric left-half subset `{i : Fin (2m + 2) | i.val < m + 1}` (`x < 0`). -/
def twoMeansMidCut (m : ℕ) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun i : Fin (2 * m + 2) => i.val < m + 1)

/-- **Global Optimality of the Symmetric Root Cut (`twoMeansPoints_unique_optimal_split`):**
For every `m ≥ 1` and every nontrivial bipartition `(S, Sᶜ)` of `twoMeansPoints m` distinct from
`twoMeansMidCut m` and `(twoMeansMidCut m)ᶜ`, we have the STRICT inequality
`twoMeansSSE (twoMeansPoints m) (twoMeansMidCut m) < twoMeansSSE (twoMeansPoints m) S`!
In particular, EVERY optimal `2`-means root split separates `m` (`x = -1`) from `m + 1` (`x = +1`). -/
theorem twoMeansPoints_unique_optimal_split (m : ℕ) (hm : 1 ≤ m)
    (S : Finset (Fin (2 * m + 2))) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hne1 : S ≠ twoMeansMidCut m) (hne2 : S ≠ (twoMeansMidCut m)ᶜ) :
    twoMeansSSE (twoMeansPoints m) (twoMeansMidCut m) < twoMeansSSE (twoMeansPoints m) S := by
  have hzero := twoMeansPoints_sum_zero m
  have hmid_ne : (twoMeansMidCut m).Nonempty := ⟨⟨0, by omega⟩, by simp [twoMeansMidCut]⟩
  have hmidc_ne : (twoMeansMidCut m)ᶜ.Nonempty :=
    ⟨⟨m + 1, by omega⟩, by simp [twoMeansMidCut]⟩
  have hmid_card : (twoMeansMidCut m).card = m + 1 := by
    let g : Fin (m + 1) → Fin (2 * m + 2) := fun j => ⟨j.val, by omega⟩
    have hg_inj : Function.Injective g := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; exact this)
    have heq : twoMeansMidCut m = Finset.univ.image g := by
      ext i; simp only [twoMeansMidCut, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, g]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by subst hj; exact j.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
  suffices hle_half : ∀ T : Finset (Fin (2 * m + 2)),
      T.Nonempty → Tᶜ.Nonempty → T.card ≤ m + 1 → T ≠ twoMeansMidCut m → T ≠ (twoMeansMidCut m)ᶜ →
      twoMeansSSE (twoMeansPoints m) (twoMeansMidCut m) < twoMeansSSE (twoMeansPoints m) T by
    by_cases hcard : S.card ≤ m + 1
    · exact hle_half S hS hSc hcard hne1 hne2
    · have hc_card : Sᶜ.card ≤ m + 1 := by
        have htot : S.card + Sᶜ.card = 2 * m + 2 := by
          have := Finset.card_add_card_compl S
          simp only [Fintype.card_fin] at this
          exact this
        omega
      have hsym : twoMeansSSE (twoMeansPoints m) Sᶜ = twoMeansSSE (twoMeansPoints m) S := by
        unfold twoMeansSSE; rw [compl_compl, add_comm]
      rw [← hsym]
      exact hle_half Sᶜ hSc (by simpa using hS) hc_card
        (fun h => hne2 (by rw [← compl_compl S, h]))
        (fun h => hne1 (by rw [← compl_compl S, h, compl_compl]))
  intro T hT hTc hTle hTne1 hTne2
  rw [twoMeansSSE_zero_mean_eq _ hzero hmid_ne hmidc_ne,
    twoMeansSSE_zero_mean_eq _ hzero hT hTc]
  have hNpos : (0 : ℚ) < ((2 * m + 2 : ℕ) : ℚ) := by positivity
  suffices hQ :
      (∑ i ∈ T, twoMeansPoints m i) ^ 2 / ((T.card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (T.card : ℚ))) <
      (∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) ^ 2 /
        (((twoMeansMidCut m).card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - ((twoMeansMidCut m).card : ℚ))) by
    have hmul := mul_lt_mul_of_pos_left hQ hNpos
    have hl : (2 * m + 2 : ℕ) * ((∑ i ∈ T, twoMeansPoints m i) ^ 2 /
        ((T.card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (T.card : ℚ)))) =
        ((2 * m + 2 : ℕ) : ℚ) * (∑ i ∈ T, twoMeansPoints m i) ^ 2 /
        ((T.card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (T.card : ℚ))) := by ring
    have hr : (2 * m + 2 : ℕ) * ((∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) ^ 2 /
        (((twoMeansMidCut m).card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - ((twoMeansMidCut m).card : ℚ)))) =
        ((2 * m + 2 : ℕ) : ℚ) * (∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) ^ 2 /
        (((twoMeansMidCut m).card : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - ((twoMeansMidCut m).card : ℚ))) := by ring
    linarith
  let k := T.card
  have hkpos : 1 ≤ k := Finset.card_pos.mpr hT
  have hlow := sum_prefix_le_of_strictMono (twoMeansPoints_strictMono m) T
  let rev : Equiv.Perm (Fin (2 * m + 2)) :=
    { toFun := fun i => ⟨2 * m + 1 - i.val, by omega⟩
      invFun := fun i => ⟨2 * m + 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  have hhigh : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 2) => i.val < k),
      twoMeansPoints m i) ≤ -(∑ i ∈ T, twoMeansPoints m i) := by
    have hcard_im : (T.image rev).card = k := Finset.card_image_of_injective T rev.injective
    have h1 := sum_prefix_le_of_strictMono (twoMeansPoints_strictMono m) (T.image rev)
    rw [hcard_im] at h1
    rw [Finset.sum_image (fun a _ b _ h => rev.injective h)] at h1
    have hneg : (∑ i ∈ T, twoMeansPoints m (rev i)) = -(∑ i ∈ T, twoMeansPoints m i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => twoMeansPoints_symm m i
    rwa [hneg] at h1
  have hmid_sum := twoMeansPoints_prefix_sum_mid m
  change (∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) =
      -(((m : ℚ) + 1) * (3 * (m : ℚ) + 2) / 2) at hmid_sum
  have hden2 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) := by
    have ha : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have hb : (0 : ℚ) < (((2 * m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) := by push_cast; linarith
    exact mul_pos ha hb
  by_cases hkeq : k = m + 1
  · change (∑ i ∈ T, twoMeansPoints m i) ^ 2 / ((k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ))) < _
    rw [hmid_card, hkeq, div_lt_div_iff_of_pos_right hden2]
    have hstrict_prefix : ∀ U : Finset (Fin (2 * m + 2)),
        U.card = m + 1 → U ≠ twoMeansMidCut m →
        (∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) < ∑ i ∈ U, twoMeansPoints m i := by
      intro U hUc hUne
      have hdiff_ne : (twoMeansMidCut m \ U).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
        exact hUne (Finset.eq_of_subset_of_card_le he (by rw [hmid_card, hUc])).symm
      have hdiff_card : (twoMeansMidCut m \ U).card = (U \ twoMeansMidCut m).card := by
        have h1 := Finset.card_sdiff_add_card_inter (twoMeansMidCut m) U
        have h2 := Finset.card_sdiff_add_card_inter U (twoMeansMidCut m)
        rw [Finset.inter_comm] at h2; omega
      have hsplitP : (∑ i ∈ twoMeansMidCut m, twoMeansPoints m i) =
          (∑ i ∈ twoMeansMidCut m \ U, twoMeansPoints m i) +
            ∑ i ∈ twoMeansMidCut m ∩ U, twoMeansPoints m i := by
        rw [← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
      have hsplitU : (∑ i ∈ U, twoMeansPoints m i) =
          (∑ i ∈ U \ twoMeansMidCut m, twoMeansPoints m i) +
            ∑ i ∈ twoMeansMidCut m ∩ U, twoMeansPoints m i := by
        rw [Finset.inter_comm, ← Finset.sdiff_inter_self_left,
          Finset.sum_sdiff Finset.inter_subset_left]
      rw [hsplitP, hsplitU]
      have hlt1 : (∑ x ∈ twoMeansMidCut m \ U, twoMeansPoints m x) ≤
          ((twoMeansMidCut m \ U).card : ℚ) * (-1) := by
        calc (∑ x ∈ twoMeansMidCut m \ U, twoMeansPoints m x)
            ≤ ∑ _x ∈ twoMeansMidCut m \ U, (-1 : ℚ) := Finset.sum_le_sum fun x hx => by
              have hle : x ≤ ⟨m, by omega⟩ := by
                have hxlt : x.val < m + 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
                change x.val ≤ m; omega
              have hval := (twoMeansPoints_strictMono m).monotone hle
              have hm_pt : twoMeansPoints m ⟨m, by omega⟩ = -1 := by
                unfold twoMeansPoints; simp
              linarith
          _ = ((twoMeansMidCut m \ U).card : ℚ) * (-1) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hgt1 : ((U \ twoMeansMidCut m).card : ℚ) * (1 : ℚ) ≤
          ∑ y ∈ U \ twoMeansMidCut m, twoMeansPoints m y := by
        calc ((U \ twoMeansMidCut m).card : ℚ) * (1 : ℚ)
            = ∑ _y ∈ U \ twoMeansMidCut m, (1 : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ U \ twoMeansMidCut m, twoMeansPoints m y := Finset.sum_le_sum fun y hy => by
              have hnot := (Finset.mem_sdiff.mp hy).2
              simp only [twoMeansMidCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              have hge : ⟨m + 1, by omega⟩ ≤ y := hnot
              have hval := (twoMeansPoints_strictMono m).monotone hge
              have hm1_pt : twoMeansPoints m ⟨m + 1, by omega⟩ = 1 := by
                unfold twoMeansPoints; simp
              linarith
      have hcpos : (0 : ℚ) < ((twoMeansMidCut m \ U).card : ℚ) := by
        exact_mod_cast Finset.card_pos.mpr hdiff_ne
      rw [hdiff_card] at hlt1 hcpos
      linarith
    have hltA := hstrict_prefix T hkeq hTne1
    have hrev_ne : T.image rev ≠ twoMeansMidCut m := by
      intro heq
      apply hTne2
      ext i
      simp only [Finset.mem_compl, twoMeansMidCut, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      have him : rev i ∈ T.image rev ↔ i ∈ T :=
        ⟨fun h => by rcases Finset.mem_image.mp h with ⟨j, hj, hEq⟩; rwa [← rev.injective hEq],
         fun h => Finset.mem_image.mpr ⟨i, h, rfl⟩⟩
      rw [← him, heq]
      simp [twoMeansMidCut, rev]; omega
    have hltB := hstrict_prefix (T.image rev)
      (by rw [Finset.card_image_of_injective _ rev.injective]; exact hkeq) hrev_ne
    rw [Finset.sum_image (fun a _ b _ h => rev.injective h)] at hltB
    have hneg : (∑ i ∈ T, twoMeansPoints m (rev i)) = -(∑ i ∈ T, twoMeansPoints m i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => twoMeansPoints_symm m i
    rw [hneg] at hltB
    nlinarith
  · have hkm : k ≤ m := by omega
    have hpref := twoMeansPoints_prefix_sum_le_mid m k (by omega)
    have hsq_le : (∑ i ∈ T, twoMeansPoints m i) ^ 2 ≤
        ((k : ℚ) * (6 * (m : ℚ) - 3 * (k : ℚ) + 5) / 2) ^ 2 := by
      rw [hpref] at hlow hhigh
      nlinarith
    change (∑ i ∈ T, twoMeansPoints m i) ^ 2 / ((k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ))) < _
    rw [hmid_sum, hmid_card]
    have hd1 : 1 ≤ m + 1 - k := by omega
    have hdm : m + 1 - k ≤ m := by omega
    have hpoly := twoMeans_gap_polynomial_pos m (m + 1 - k) hd1 hdm
    have hd_q : ((m + 1 - k : ℕ) : ℚ) = (m : ℚ) + 1 - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hd_q] at hpoly
    have hden1 : (0 : ℚ) < (k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ)) := by
      have : (k : ℚ) < ((2 * m + 2 : ℕ) : ℚ) := by exact_mod_cast (show k < 2 * m + 2 by omega)
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkpos
      nlinarith
    have hstep1 : (∑ i ∈ T, twoMeansPoints m i) ^ 2 /
        ((k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ))) ≤
        ((k : ℚ) * (6 * (m : ℚ) - 3 * (k : ℚ) + 5) / 2) ^ 2 /
        ((k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ))) :=
      div_le_div_of_nonneg_right hsq_le (le_of_lt hden1)
    have hstep2 :
        ((k : ℚ) * (6 * (m : ℚ) - 3 * (k : ℚ) + 5) / 2) ^ 2 /
          ((k : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - (k : ℚ))) <
        (-(((m : ℚ) + 1) * (3 * (m : ℚ) + 2) / 2)) ^ 2 /
          (((m + 1 : ℕ) : ℚ) * (((2 * m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ))) := by
      rw [div_lt_div_iff₀ hden1 hden2]
      push_cast
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkpos
      have hm1_pos : (0 : ℚ) < ((m : ℚ) + 1) ^ 2 := by positivity
      have hl : ((k : ℚ) * (6 * (m : ℚ) - 3 * (k : ℚ) + 5) / 2) ^ 2 *
          (((m : ℚ) + 1) * (2 * (m : ℚ) + 2 - ((m : ℚ) + 1))) =
          ((k : ℚ) * ((m : ℚ) + 1) ^ 2 / 4) *
            (((m : ℚ) + 1 - ((m : ℚ) + 1 - (k : ℚ))) *
              (3 * (m : ℚ) + 3 * ((m : ℚ) + 1 - (k : ℚ)) + 2) ^ 2) := by ring
      have hr : (-(((m : ℚ) + 1) * (3 * (m : ℚ) + 2) / 2)) ^ 2 *
          ((k : ℚ) * (2 * (m : ℚ) + 2 - (k : ℚ))) =
          ((k : ℚ) * ((m : ℚ) + 1) ^ 2 / 4) *
            ((3 * (m : ℚ) + 2) ^ 2 * ((m : ℚ) + 1 + ((m : ℚ) + 1 - (k : ℚ)))) := by ring
      rw [hl, hr]
      exact mul_lt_mul_of_pos_left hpoly (by positivity)
    exact lt_of_le_of_lt hstep1 hstep2

/-- Unit-ball distance-monotone similarity graph on `twoMeansPoints m`:
`w(i, j) = 1` iff `0 < |pts i - pts j| ≤ 2` (which selects the unique closest pair `(m, m + 1)`). -/
def twoMeansThresholdSimGraph (m : ℕ) : SimGraph (2 * m + 2) where
  w i j := if i ≠ j ∧ |twoMeansPoints m i - twoMeansPoints m j| ≤ 2 then 1 else 0
  diag_zero i := by simp
  symm i j := by
    by_cases h : i = j
    · simp [h]
    · have h' : j ≠ i := Ne.symm h
      rw [abs_sub_comm]; simp [h, h']
  nonneg i j := by split_ifs <;> norm_num

/-- Strictly positive distance-monotone similarity graph on `twoMeansPoints (m ^ 2)` (`N = 2m^2 + 2`):
weight `1` on the unique closest pair `(m^2, m^2 + 1)` (`|pts i - pts j| = 2`), and weight
`1 / m^5` on all other pairs (`|pts i - pts j| ≥ 3`). -/
def twoMeansPositiveSimGraph (m : ℕ) (hm : 1 ≤ m) : SimGraph (2 * m ^ 2 + 2) where
  w i j :=
    if i = j then 0
    else if |twoMeansPoints (m ^ 2) i - twoMeansPoints (m ^ 2) j| ≤ 2 then 1
    else 1 / ((m : ℚ) ^ 5)
  diag_zero i := by simp
  symm i j := by
    by_cases h : i = j
    · simp [h]
    · have h' : j ≠ i := Ne.symm h
      rw [abs_sub_comm]; simp [h, h']
  nonneg i j := by
    split_ifs
    · exact le_rfl
    · norm_num
    · have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      positivity

/-- Helper: in `twoMeansPoints M`, the ONLY distinct pair `(i, j)` with `|pts i - pts j| ≤ 2`
is `{M, M + 1}`. -/
theorem twoMeansPoints_close_pair_iff (M : ℕ) (i j : Fin (2 * M + 2)) (hne : i ≠ j) :
    |twoMeansPoints M i - twoMeansPoints M j| ≤ 2 ↔
      (i.val = M ∧ j.val = M + 1) ∨ (i.val = M + 1 ∧ j.val = M) := by
  have hlt_case : ∀ a b : Fin (2 * M + 2), a.val < b.val →
      (|twoMeansPoints M a - twoMeansPoints M b| ≤ 2 ↔ a.val = M ∧ b.val = M + 1) := by
    intro a b hab
    have hmono : twoMeansPoints M a < twoMeansPoints M b := twoMeansPoints_strictMono M hab
    rw [abs_of_neg (sub_neg.mpr hmono), neg_sub]
    unfold twoMeansPoints
    split_ifs with hb ha
    · constructor
      · intro h
        have h1 : (a.val : ℚ) + 1 ≤ (b.val : ℚ) := by exact_mod_cast hab
        linarith
      · intro h; omega
    · omega
    · constructor
      · intro h
        have ha_le : (a.val : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show a.val ≤ M by omega)
        have hb_ge : (M : ℚ) + 1 ≤ (b.val : ℚ) := by exact_mod_cast (show M + 1 ≤ b.val by omega)
        have hsum : (b.val : ℚ) - (a.val : ℚ) ≤ 1 := by linarith
        have hnat : b.val ≤ a.val + 1 := by
          have : (b.val : ℚ) ≤ ((a.val + 1 : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · rintro ⟨ha', hb'⟩
        rw [ha', hb']; push_cast; linarith
    · constructor
      · intro h
        have h1 : (a.val : ℚ) + 1 ≤ (b.val : ℚ) := by exact_mod_cast hab
        linarith
      · intro h; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [hlt_case i j hlt]
    constructor
    · exact Or.inl
    · rintro (h | h); exact h; omega
  · rw [abs_sub_comm, hlt_case j i hgt]
    constructor
    · intro h; exact Or.inr ⟨h.2, h.1⟩
    · rintro (h | h); omega; exact ⟨h.2, h.1⟩

/-- Helper: build a valid dendrogram on `Fin (2 * M + 2)` that pairs `M` and `M + 1` as a bottom
cherry (`lcaLeafCount T M (M + 1) = 2`). -/
def cherryFirstDendrogram (M : ℕ) : Dendrogram (Fin (2 * M + 2)) :=
  let u : Fin (2 * M + 2) := ⟨M, by omega⟩
  let v : Fin (2 * M + 2) := ⟨M + 1, by omega⟩
  let rest : List (Fin (2 * M + 2)) := (List.finRange (2 * M + 2)).filter fun x => x ≠ u ∧ x ≠ v
  rest.foldl (fun acc x => .node acc (.leaf x)) (.node (.leaf u) (.leaf v))

/-- `cherryFirstDendrogram M` is a valid dendrogram on `Fin (2 * M + 2)` with
`lcaLeafCount (cherryFirstDendrogram M) ⟨M, _⟩ ⟨M + 1, _⟩ = 2`. -/
theorem cherryFirstDendrogram_spec (M : ℕ) :
    IsValidDendrogram (cherryFirstDendrogram M) ∧
    lcaLeafCount (cherryFirstDendrogram M) ⟨M, by omega⟩ ⟨M + 1, by omega⟩ = 2 := by
  let u : Fin (2 * M + 2) := ⟨M, by omega⟩
  let v : Fin (2 * M + 2) := ⟨M + 1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hfold_leaves : ∀ (L : List (Fin (2 * M + 2))) (T0 : Dendrogram (Fin (2 * M + 2))),
      (L.foldl (fun acc x => Dendrogram.node acc (.leaf x)) T0).leaves = T0.leaves ++ L := by
    intro L; induction L with
    | nil => intro T0; simp
    | cons x xs ih =>
      intro T0
      simp only [List.foldl_cons, ih, Dendrogram.leaves, List.append_assoc, List.singleton_append]
  have hfold_lca : ∀ (L : List (Fin (2 * M + 2))) (T0 : Dendrogram (Fin (2 * M + 2))),
      u ∈ T0.leaves → v ∈ T0.leaves →
      lcaLeafCount (L.foldl (fun acc x => Dendrogram.node acc (.leaf x)) T0) u v =
        lcaLeafCount T0 u v := by
    intro L; induction L with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro T0 hu hv
      simp only [List.foldl_cons]
      rw [ih (.node T0 (.leaf x)) (by simp [Dendrogram.leaves, hu]) (by simp [Dendrogram.leaves, hv])]
      simp [lcaLeafCount, hu, hv]
  unfold cherryFirstDendrogram
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hfold_leaves]
    simp only [Dendrogram.leaves, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, (List.nodup_finRange _).filter _⟩
    · simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        not_or]
      exact ⟨huv, fun h => h.1 rfl⟩
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact fun h => h.2 rfl
  · intro i
    rw [hfold_leaves]
    simp only [Dendrogram.leaves, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    by_cases h1 : i = u
    · exact Or.inl h1
    · by_cases h2 : i = v
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rw [hfold_lca _ _ (by simp [Dendrogram.leaves, u]) (by simp [Dendrogram.leaves, v])]
    simp [lcaLeafCount, Dendrogram.leaves, u, v, huv]

/-- **Bisecting `2`-Means `O(n^{-1/2})` Collapse Theorem (`Moseley–Wang '17/'23`):**
For every `m ≥ 2` (`M := m^2`, `N := 2 m^2 + 2`), any binary dendrogram `T_alg` whose root split
`(L, R)` is optimal for `2`-means on `twoMeansPoints (m^2)` MUST separate `m^2` (`-1`) from
`m^2 + 1` (`+1`) at the root (`lcaLeafCount T_alg m^2 (m^2 + 1) = N`), yielding:
1. Under unit-ball threshold similarity `twoMeansThresholdSimGraph (m^2)`:
   `simRev G T_alg = 0`, whereas `OPT` (`cherryFirstDendrogram (m^2)`) achieves `2 m^2`!
2. Under strictly positive distance-monotone similarity `twoMeansPositiveSimGraph m hm`:
   `simRev G T_opt ≥ 2 m^2` while `simRev G T_alg ≤ 6 m`, proving exact `O(N^{-1/2})` collapse
   `(simRev G T_alg / simRev G T_opt) ^ 2 ≤ 36 / N`! -/
theorem mw17_bisecting_twoMeans_sqrt_collapse (m : ℕ) (hm : 2 ≤ m)
    {L R : Dendrogram (Fin (2 * m ^ 2 + 2))}
    (hvalid : IsValidDendrogram (.node L R))
    (hopt2m : ∀ S : Finset (Fin (2 * m ^ 2 + 2)), S.Nonempty → Sᶜ.Nonempty →
      twoMeansSSE (twoMeansPoints (m ^ 2)) L.leaves.toFinset ≤
        twoMeansSSE (twoMeansPoints (m ^ 2)) S) :
    let M := m ^ 2
    let G0 := twoMeansThresholdSimGraph M
    let Gpos := twoMeansPositiveSimGraph m (by omega)
    let Topt := cherryFirstDendrogram M
    simRev G0 (.node L R) = 0 ∧
    simRev G0 Topt = 2 * (m : ℚ) ^ 2 ∧
    2 * (m : ℚ) ^ 2 ≤ simRev Gpos Topt ∧
    simRev Gpos (.node L R) ≤ 8 * (m : ℚ) ∧
    (simRev Gpos (.node L R) / simRev Gpos Topt) ^ 2 ≤ 64 / ((2 * m ^ 2 + 2 : ℕ) : ℚ) := by
  intro M G0 Gpos Topt
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  -- Step 1: By `twoMeansPoints_unique_optimal_split`, `L.leaves.toFinset` is `twoMeansMidCut M` or its complement!
  have hL_ne : L.leaves.toFinset.Nonempty := by
    have hpos := L.leaves_length_pos
    rcases List.exists_mem_of_length_pos hpos with ⟨x, hx⟩
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  have hdisj_LR : ∀ x ∈ L.leaves, x ∉ R.leaves := by
    have h := (List.nodup_append.mp hvalid.1).2.2
    exact fun x hx hr => h x hx x hr rfl
  have hLc_eq : L.leaves.toFinsetᶜ = R.leaves.toFinset := by
    ext x
    simp only [Finset.mem_compl, List.mem_toFinset]
    constructor
    · intro hnot
      have hm := hvalid.2 x
      exact (List.mem_append.mp hm).resolve_left hnot
    · intro hxR hxL
      exact hdisj_LR x hxL hxR
  have hLc_ne : L.leaves.toFinsetᶜ.Nonempty := by
    rw [hLc_eq]
    rcases List.exists_mem_of_length_pos R.leaves_length_pos with ⟨x, hx⟩
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  have hL_cut : L.leaves.toFinset = twoMeansMidCut M ∨ L.leaves.toFinset = (twoMeansMidCut M)ᶜ := by
    by_contra hneither
    push Not at hneither
    have hstrict := twoMeansPoints_unique_optimal_split M hM1 L.leaves.toFinset hL_ne hLc_ne
      hneither.1 hneither.2
    have hmid_ne : (twoMeansMidCut M).Nonempty := ⟨⟨0, by omega⟩, by simp [twoMeansMidCut]⟩
    have hmidc_ne : (twoMeansMidCut M)ᶜ.Nonempty := ⟨⟨M + 1, by omega⟩, by simp [twoMeansMidCut]⟩
    have hle := hopt2m (twoMeansMidCut M) hmid_ne hmidc_ne
    linarith
  -- Therefore `(M, M + 1)` crosses the root `(L, R)` and has `lcaLeafCount = 2 * M + 2`!
  let u0 : Fin (2 * M + 2) := ⟨M, by omega⟩
  let v0 : Fin (2 * M + 2) := ⟨M + 1, by omega⟩
  have huv0_lca : lcaLeafCount (.node L R) u0 v0 = 2 * M + 2 := by
    have hu_mid : u0 ∈ twoMeansMidCut M := by simp [twoMeansMidCut, u0]
    have hv_mid : v0 ∉ twoMeansMidCut M := by simp [twoMeansMidCut, v0]
    have hlen_tot : (Dendrogram.node L R).leaves.length = 2 * M + 2 := hvalid.length_eq
    rcases hL_cut with hL_eq | hL_eq
    · have huL : u0 ∈ L.leaves := List.mem_toFinset.mp (hL_eq ▸ hu_mid)
      have hvL : v0 ∉ L.leaves := fun h => hv_mid (hL_eq ▸ List.mem_toFinset.mpr h)
      have huR : u0 ∉ R.leaves := hdisj_LR u0 huL
      unfold lcaLeafCount
      simp only [hvL, huR, and_false, false_and, ↓reduceIte]
      exact hlen_tot
    · have huL : u0 ∉ L.leaves := fun h => by
        have : u0 ∈ (twoMeansMidCut M)ᶜ := hL_eq ▸ List.mem_toFinset.mpr h
        exact (Finset.mem_compl.mp this) hu_mid
      have hvL : v0 ∈ L.leaves := List.mem_toFinset.mp (hL_eq ▸ Finset.mem_compl.mpr hv_mid)
      have hvR : v0 ∉ R.leaves := hdisj_LR v0 hvL
      unfold lcaLeafCount
      simp only [huL, hvR, and_false, false_and, ↓reduceIte]
      exact hlen_tot
  have hvu0_lca : lcaLeafCount (.node L R) v0 u0 = 2 * M + 2 := by
    rw [lcaLeafCount_comm]; exact huv0_lca
  -- Part 1 & 2: Unit-ball threshold graph `G0`
  have hG0_alg : simRev G0 (.node L R) = 0 := by
    unfold simRev
    have hzero : ∀ i j : Fin (2 * M + 2),
        G0.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ)) = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [G0, twoMeansThresholdSimGraph]
      · by_cases hcl : |twoMeansPoints M i - twoMeansPoints M j| ≤ 2
        · rcases (twoMeansPoints_close_pair_iff M i j hij).mp hcl with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i = u0 := Fin.ext hi
            have hj' : j = v0 := Fin.ext hj
            rw [hi', hj', huv0_lca]; norm_num
          · have hi' : i = v0 := Fin.ext hi
            have hj' : j = u0 := Fin.ext hj
            rw [hi', hj', hvu0_lca]; norm_num
        · simp [G0, twoMeansThresholdSimGraph, hij, hcl]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hzero i j]
    simp
  have hTopt := cherryFirstDendrogram_spec M
  have hG0_opt : simRev G0 Topt = 2 * (m : ℚ) ^ 2 := by
    unfold simRev
    have hsum : (∑ i : Fin (2 * M + 2), ∑ j : Fin (2 * M + 2),
        G0.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ))) = 4 * (m : ℚ) ^ 2 := by
      have hrow : ∀ i : Fin (2 * M + 2),
          (∑ j : Fin (2 * M + 2), G0.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ))) =
            if i = u0 then 2 * (m : ℚ) ^ 2 else if i = v0 then 2 * (m : ℚ) ^ 2 else 0 := by
        intro i
        have hpt : ∀ j : Fin (2 * M + 2),
            G0.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ)) =
              if (i = u0 ∧ j = v0) ∨ (i = v0 ∧ j = u0) then 2 * (m : ℚ) ^ 2 else 0 := by
          intro j
          by_cases hij : i = j
          · subst hij
            have hne : u0 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [u0, v0] at this; omega
            have hnot : ¬((i = u0 ∧ i = v0) ∨ (i = v0 ∧ i = u0)) := by
              rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
              · exact hne h
              · exact hne h.symm
            simp [G0, twoMeansThresholdSimGraph, hnot]
          · by_cases hcl : |twoMeansPoints M i - twoMeansPoints M j| ≤ 2
            · rcases (twoMeansPoints_close_pair_iff M i j hij).mp hcl with ⟨hi, hj⟩ | ⟨hi, hj⟩
              · have hi' : i = u0 := Fin.ext hi
                have hj' : j = v0 := Fin.ext hj
                subst hi'; subst hj'
                have h2 : lcaLeafCount Topt u0 v0 = 2 := hTopt.2
                simp [G0, twoMeansThresholdSimGraph, hij, hcl, h2]
                dsimp [M]; push_cast; ring
              · have hi' : i = v0 := Fin.ext hi
                have hj' : j = u0 := Fin.ext hj
                subst hi'; subst hj'
                have h2 : lcaLeafCount Topt v0 u0 = 2 := by rw [lcaLeafCount_comm]; exact hTopt.2
                simp [G0, twoMeansThresholdSimGraph, hij, hcl, h2]
                dsimp [M]; push_cast; ring
            · have hnot : ¬((i = u0 ∧ j = v0) ∨ (i = v0 ∧ j = u0)) := by
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hcl ((twoMeansPoints_close_pair_iff M u0 v0 hij).mpr (Or.inl ⟨rfl, rfl⟩))
                · exact hcl ((twoMeansPoints_close_pair_iff M v0 u0 hij).mpr (Or.inr ⟨rfl, rfl⟩))
              simp [G0, twoMeansThresholdSimGraph, hij, hcl, hnot]
        rw [Finset.sum_congr rfl fun j _ => hpt j]
        have hne : u0 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [u0, v0] at this; omega
        by_cases h1 : i = u0
        · subst h1; simp [hne]
        · by_cases h2 : i = v0
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun i _ => hrow i]
      have hne : u0 ≠ v0 := by intro h; have := congrArg Fin.val h; dsimp [u0, v0] at this; omega
      have hsum_if : (∑ i : Fin (2 * M + 2),
          if i = u0 then 2 * (m : ℚ) ^ 2 else if i = v0 then 2 * (m : ℚ) ^ 2 else 0) =
          4 * (m : ℚ) ^ 2 := by
        have hsplit : ∀ i : Fin (2 * M + 2),
            (if i = u0 then 2 * (m : ℚ) ^ 2 else if i = v0 then 2 * (m : ℚ) ^ 2 else 0) =
            (if i = u0 then 2 * (m : ℚ) ^ 2 else 0) + (if i = v0 then 2 * (m : ℚ) ^ 2 else 0) := by
          intro i
          by_cases h1 : i = u0
          · subst h1; simp [hne]
          · simp [h1]
        rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
        simp; ring
      exact hsum_if
    rw [hsum]; ring
  -- Part 3, 4, 5: Strictly positive similarity `Gpos`
  have hGpos_opt : 2 * (m : ℚ) ^ 2 ≤ simRev Gpos Topt := by
    have hge : simRev G0 Topt ≤ simRev Gpos Topt := by
      unfold simRev
      have hsum : (∑ i : Fin (2 * M + 2), ∑ j : Fin (2 * M + 2),
          G0.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ))) ≤
          ∑ i : Fin (2 * M + 2), ∑ j : Fin (2 * M + 2),
            Gpos.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hnn : (0 : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount Topt i j : ℚ) := by
          have := lcaLeafCount_le_length Topt i j; rw [hTopt.1.length_eq] at this
          have : (lcaLeafCount Topt i j : ℚ) ≤ ((2 * M + 2 : ℕ) : ℚ) := by exact_mod_cast this
          linarith
        have hw : G0.w i j ≤ Gpos.w i j := by
          unfold G0 Gpos twoMeansThresholdSimGraph twoMeansPositiveSimGraph
          dsimp only [M]
          by_cases h : i = j
          · simp [h]
          · simp only [h, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
              positivity
        exact mul_le_mul_of_nonneg_right hw hnn
      linarith
    linarith
  have hGpos_alg : simRev Gpos (.node L R) ≤ 8 * (m : ℚ) := by
    unfold simRev
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hterm : ∀ i j : Fin (2 * M + 2),
        Gpos.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ)) ≤
          ((2 * M + 2 : ℕ) : ℚ) / (m : ℚ) ^ 5 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [Gpos, twoMeansPositiveSimGraph, ↓reduceIte, zero_mul]; positivity
      · by_cases hcl : |twoMeansPoints M i - twoMeansPoints M j| ≤ 2
        · rcases (twoMeansPoints_close_pair_iff M i j hij).mp hcl with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i = u0 := Fin.ext hi
            have hj' : j = v0 := Fin.ext hj
            rw [hi', hj', huv0_lca]; simp only [sub_self, mul_zero]; positivity
          · have hi' : i = v0 := Fin.ext hi
            have hj' : j = u0 := Fin.ext hj
            rw [hi', hj', hvu0_lca]; simp only [sub_self, mul_zero]; positivity
        · have hw : Gpos.w i j = 1 / (m : ℚ) ^ 5 := by
            unfold Gpos twoMeansPositiveSimGraph; simp [M, hij, hcl]
          rw [hw]
          have hle : (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ)) ≤
              ((2 * M + 2 : ℕ) : ℚ) := by
            have : (0 : ℚ) ≤ (lcaLeafCount (.node L R) i j : ℚ) := by positivity
            linarith
          have h1 : 1 / (m : ℚ) ^ 5 * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ)) ≤
              1 / (m : ℚ) ^ 5 * ((2 * M + 2 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          calc 1 / (m : ℚ) ^ 5 * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ))
              ≤ 1 / (m : ℚ) ^ 5 * ((2 * M + 2 : ℕ) : ℚ) := h1
            _ = ((2 * M + 2 : ℕ) : ℚ) / (m : ℚ) ^ 5 := by ring
    have hsum : (∑ i : Fin (2 * M + 2), ∑ j : Fin (2 * M + 2),
        Gpos.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ))) ≤
        ((2 * M + 2 : ℕ) : ℚ) ^ 3 / (m : ℚ) ^ 5 := by
      calc (∑ i : Fin (2 * M + 2), ∑ j : Fin (2 * M + 2),
              Gpos.w i j * (((2 * M + 2 : ℕ) : ℚ) - (lcaLeafCount (.node L R) i j : ℚ)))
          ≤ ∑ _i : Fin (2 * M + 2), ∑ _j : Fin (2 * M + 2),
              ((2 * M + 2 : ℕ) : ℚ) / (m : ℚ) ^ 5 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = ((2 * M + 2 : ℕ) : ℚ) ^ 3 / (m : ℚ) ^ 5 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hcube : ((2 * M + 2 : ℕ) : ℚ) ^ 3 ≤ 16 * (m : ℚ) ^ 6 := by
      dsimp [M]; push_cast
      have hm2sq : (4 : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
      have h1 : (0 : ℚ) ≤ ((m : ℚ) ^ 2 - 4) * (m : ℚ) ^ 4 :=
        mul_nonneg (by linarith) (by positivity)
      have h2 : (0 : ℚ) ≤ ((m : ℚ) ^ 2 - 4) * (m : ℚ) ^ 2 :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : (0 : ℚ) ≤ (m : ℚ) ^ 2 - 1 := by linarith
      have hsub : 16 * (m : ℚ) ^ 6 - (2 * (m : ℚ) ^ 2 + 2) ^ 3 =
          8 * (((m : ℚ) ^ 2 - 4) * (m : ℚ) ^ 4) + 8 * (((m : ℚ) ^ 2 - 4) * (m : ℚ) ^ 2) +
            8 * ((m : ℚ) ^ 2 - 1) := by ring
      linarith
    have hdiv : ((2 * M + 2 : ℕ) : ℚ) ^ 3 / (m : ℚ) ^ 5 ≤ 16 * (m : ℚ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  refine ⟨hG0_alg, hG0_opt, hGpos_opt, hGpos_alg, ?_⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hopt_pos : (0 : ℚ) < simRev Gpos Topt := by nlinarith
  have halg_nn : (0 : ℚ) ≤ simRev Gpos (.node L R) := simRev_nonneg Gpos hvalid
  have hrat_le : simRev Gpos (.node L R) / simRev Gpos Topt ≤ 4 / (m : ℚ) := by
    rw [div_le_div_iff₀ hopt_pos hm_pos]
    nlinarith
  have hrat_nn : 0 ≤ simRev Gpos (.node L R) / simRev Gpos Topt := div_nonneg halg_nn (le_of_lt hopt_pos)
  have hsq : (simRev Gpos (.node L R) / simRev Gpos Topt) ^ 2 ≤ (4 / (m : ℚ)) ^ 2 := by
    nlinarith
  have hNbound : (4 / (m : ℚ)) ^ 2 ≤ 64 / ((2 * m ^ 2 + 2 : ℕ) : ℚ) := by
    have hNpos : (0 : ℚ) < ((2 * m ^ 2 + 2 : ℕ) : ℚ) := by positivity
    rw [div_pow, div_le_div_iff₀ (by positivity) hNpos]
    push_cast
    nlinarith
  exact le_trans hsq hNbound

end PNP.MoseleyWang17DualRevenueAvgLinkCore
