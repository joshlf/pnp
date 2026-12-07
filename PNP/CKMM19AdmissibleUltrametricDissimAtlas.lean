/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Dasgupta16HierCostAndNPHardnessCore
import PNP.MoseleyWang17DualRevenueAvgLinkCore
import PNP.CC17SparsestCutAndSSEHardnessCore
import PNP.BRS11SubexpUniqueGamesAndSSECore
import PNP.RandomCSPSoSAndGraphSSEAtlas
import PNP.KRV09CutMatchingExpanderDecompCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Admissible Hierarchical Clustering, `2/3` Dissimilarity Average-Linkage, SDP Improvement, & Atlas

This module completes the four-module hierarchical clustering formalization by proving:
1. **Cohen-Addad–Kanade–Mallmann-Trenn–Mathieu (`JACM '19`, `doi:10.1145/3321386`) Admissible
   Hierarchical Objectives:**
   - Ultrametric ground-truth optimality of Dasgupta's similarity cost, Moseley–Wang's similarity
     revenue, and the `CKMM '19` dissimilarity objective via the exact `1`-of-`3` triple resolution
     law (`ckmm19_ultrametric_ground_truth_optimality`);
   - Complete affine-linear uniqueness (`f(k) = (f 3 - f 2) * k + (3 * f 2 - 2 * f 3)` for all
     `k ≥ 2`) of admissible size-weighted objectives `∑ w(i, j) * f(|T[i ∨ j]|)`
     (`ckmm19_admissible_size_fn_affine_unique`);
   - Concrete `4`-point counterexample showing `f(s) = s^2` is non-admissible (`70 < 72` on `K_4`,
     and `7020 / 100 < 7208 / 100` on a strict `4`-point ultrametric whose unique ground-truth tree
     is balanced `((0, 1), (2, 3))`) (`ckmm19_quadratic_non_admissible_70_lt_72`).
2. **`CKMM '19` Unconditional `2/3` Dissimilarity Average-Linkage & `0.6800 → 2/3` Tightness:**
   - Every Min-Average-Linkage binary dendrogram on any nonnegative dissimilarity graph `D` achieves
     at least `(2 / 3) * OPT_dissim` (`ckmm19_min_avgLink_two_thirds_approx`), matched by uniform
     random binary permutations (`ckmm19_random_tree_two_thirds_approx`);
   - Explicit tight family `ckmmDissimTightGraph r k W` where a valid Min-Average-Linkage tree
     achieves `< 6800 / 10000 = 0.6800` at `(r, k, W) = (25, 1000, 10^8)` and approaches `2 / 3`
     for every `ε > 0` (`ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic`).
3. **Charikar–Chatziafratis–Niazadeh (`SODA '19`, `doi:10.1137/1.9781611975482.139`) SDP Strict
   Improvement Over Average-Linkage:**
   - General-graph theorem combining `mw17_exists_one_third_tree` with any `(β, c)`-bicriteria
     balanced-cut SDP witness (`β ≥ 1`, `0 < c ≤ 1 / 2`) via `exists_balanced_subtree_cut` to beat
     `1 / 3` strictly with ratio `β(1 + 2c) / (3β(1 + 2c) - 2c) > 1 / 3` (`60 / 179 > 1 / 3` at
     `β = 20, c = 1 / 4`, persisting cleanly for all `n ≥ 1000` with the `(1 - 2 / n)` factor)
     (`ccn19_sdp_strictly_beats_one_third_sim`);
   - General-graph dissimilarity hybrid strictly beating `2 / 3` on high-cut instances, plus strict
     separation of SDP-guided trees (`→ 1`) over Average-Linkage (`→ 1 / 3` similarity, `→ 2 / 3`
     dissimilarity) on both tightness families (`ccn19_dissim_sdp_hybrid_and_strict_separation`).
4. **Cross-Domain Bridges to Live Repository Infrastructure:**
   - Bridges `CC '17` conditional `SSEH` inapproximability with `BRS11SubexpUniqueGamesAndSSECore`
     (`SSEH → UGC`) and `RandomCSPSoSAndGraphSSEAtlas` (`LGT '14` higher-order Cheeger / SSE);
   - Bridges `CC '17` lossless `(27 / 4) α ≤ 8 α` Sparsest Cut reduction with
     `KRV09CutMatchingExpanderDecompCore` (`krv_cut_or_expander_dichotomy`,
     `exists_expander_decomposition`);
   - Bridges `Dasgupta '16` `3-SAT` `NP`-completeness (discharging
     `WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean` from
     https://github.com/facebookresearch/atlas-lean at commit `8f0192d6`) with
     `AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and a
     single isolated Peano-conditional `GrandBarrierSynthesis` capstone.

## External Formalization Credits (Zero Overlap)
- https://github.com/google-deepmind/formal-papers (commit `91adefe6`, `copheneticDist` and
  single-linkage dendrogram definitions only):
  `PaperLib/Statistics/Hierarchical/Basic.lean` and
  `PaperLib/Statistics/Clustering/SingleLinkage.lean`.
- https://github.com/facebookresearch/atlas-lean (commit `8f0192d6`, flat Kleinberg clustering
  axioms, zero-theorem `UniformSparsestCut` definitions, and the open
  `DasguptaHierarchicalClusteringWanted.lean` specification discharged by
  `PNP.Dasgupta16HierCostAndNPHardnessCore`):
  `CSLibExt/MachineLearning/Clustering/Kleinberg.lean`,
  `CSLibExt/Algorithms/Lean/Approximation/UniformSparsestCut.lean`, and
  `WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean`.
- Literature references for all four modules:
  Dasgupta (`STOC '16`, `doi:10.1145/2897518.2897527`),
  Moseley–Wang (`NeurIPS '17`,
  https://proceedings.neurips.cc/paper_files/paper/2017/hash/d8d31bd778da8bdd536187c36e48892b-Abstract.html ;
  `JMLR '23`, https://jmlr.org/papers/v24/18-080.html ),
  Charikar–Chatziafratis (`SODA '17`, `doi:10.1137/1.9781611974782.53`),
  Cohen-Addad–Kanade–Mallmann-Trenn–Mathieu (`JACM '19`, `doi:10.1145/3321386`), and
  Charikar–Chatziafratis–Niazadeh (`SODA '19`, `doi:10.1137/1.9781611975482.139`).
-/

namespace PNP.CKMM19AdmissibleUltrametricDissimAtlas

open PNP.Dasgupta16HierCostAndNPHardnessCore
open PNP.MoseleyWang17DualRevenueAvgLinkCore
open PNP.CC17SparsestCutAndSSEHardnessCore

/-! ## Section 1: `CKMM '19` Admissible Objectives, Ultrametric Optimality, & Affine Uniqueness -/

/-- A similarity graph `G : SimGraph n` is **ultrametric-generated by a ground-truth binary
dendrogram `Tstar`** (`CKMM '19` §3, `doi:10.1145/3321386`) if `Tstar` is valid and whenever
`Tstar` separates `k` from `{i, j}` before splitting `i` from `j`
(`k ∉ (lcaSubtree Tstar i j).leaves`), the inner pair `(i, j)` has similarity at least as large as
both cross pairs (`G.w i k ≤ G.w i j` and `G.w j k ≤ G.w i j`) and `G.w i k = G.w j k`. -/
def IsUltrametricSimFor {n : ℕ} (G : SimGraph n) (Tstar : Dendrogram (Fin n)) : Prop :=
  IsValidDendrogram Tstar ∧
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    k ∉ (lcaSubtree Tstar i j).leaves →
    G.w i k ≤ G.w i j ∧ G.w j k ≤ G.w i j ∧ G.w i k = G.w j k

/-- Dually, a nonnegative dissimilarity graph `D : SimGraph n` is **ultrametric-generated by
`Tstar`** if whenever `k ∉ (lcaSubtree Tstar i j).leaves`, the inner pair `(i, j)` has
dissimilarity at most both cross pairs (`D.w i j ≤ D.w i k` and `D.w i j ≤ D.w j k`) and
`D.w i k = D.w j k`. -/
def IsUltrametricDissimFor {n : ℕ} (D : SimGraph n) (Tstar : Dendrogram (Fin n)) : Prop :=
  IsValidDendrogram Tstar ∧
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    k ∉ (lcaSubtree Tstar i j).leaves →
    D.w i j ≤ D.w i k ∧ D.w i j ≤ D.w j k ∧ D.w i k = D.w j k

/-- Helper: exact `3`-way triple contribution to `6 * simCost G T - 12 * G.totalWeight`.
For every pairwise distinct triple `(i, j, k)` in a valid dendrogram `T`, the outer indicator sum
`w(i, j) * 1_{k ∈ T[i ∨ j]} + w(j, k) * 1_{i ∈ T[j ∨ k]} + w(i, k) * 1_{j ∈ T[i ∨ k]}` equals
`w(i, j) + w(j, k) + w(i, k) - w(inner_pair(T; i, j, k))`. -/
private theorem triple_outer_weight_identity {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let ind (a b c : Fin n) : ℚ := if c ∈ (lcaSubtree T a b).leaves then 1 else 0
    (k ∉ (lcaSubtree T i j).leaves ∧
      G.w i j * ind i j k + G.w j k * ind j k i + G.w i k * ind i k j = G.w j k + G.w i k) ∨
    (i ∉ (lcaSubtree T j k).leaves ∧
      G.w i j * ind i j k + G.w j k * ind j k i + G.w i k * ind i k j = G.w i j + G.w i k) ∨
    (j ∉ (lcaSubtree T i k).leaves ∧
      G.w i j * ind i j k + G.w j k * ind j k i + G.w i k * ind i k j = G.w i j + G.w j k) := by
  intro ind
  have hres := triple_resolution_exact_one_inner T hT.1 hij hjk hik (hT.2 i) (hT.2 j) (hT.2 k)
  by_cases h1 : k ∈ (lcaSubtree T i j).leaves <;>
    by_cases h2 : i ∈ (lcaSubtree T j k).leaves <;>
    by_cases h3 : j ∈ (lcaSubtree T i k).leaves <;>
    simp only [h1, h2, h3, ↓reduceIte] at hres
  · omega
  · right; right; exact ⟨h3, by simp [ind, h1, h2, h3]⟩
  · right; left; exact ⟨h2, by simp [ind, h1, h2, h3]⟩
  · omega
  · left; exact ⟨h1, by simp [ind, h1, h2, h3]⟩
  · omega
  · omega
  · omega

/-- Exact triple-sum identity for `6 * simCost G T`:
`6 * simCost G T = 12 * G.totalWeight + ∑_{i, j, k distinct} (w(i, j) * 1_{k ∈ T[i ∨ j]} +
w(j, k) * 1_{i ∈ T[j ∨ k]} + w(i, k) * 1_{j ∈ T[i ∨ k]})`. -/
theorem six_mul_simCost_eq_triple_sum {n : ℕ} (G : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    6 * simCost G T = 12 * G.totalWeight +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
          G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
          G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
        else 0 := by
  let S : ℚ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then
      G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0)
    else 0
  have hS_eq : S = 2 * simCost G T - 4 * G.totalWeight := by
    unfold simCost SimGraph.totalWeight S
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) else 0) =
        G.w i j * ((lcaLeafCount T i j : ℚ) - 2) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [G.diag_zero]
      · have hlca := lcaLeafCount_eq_two_add_card_triple T hT.1 hij (hT.2 i) (hT.2 j)
        have hto : T.leaves.toFinset = Finset.univ := by ext x; simp [List.mem_toFinset, hT.2 x]
        rw [hto] at hlca
        have hcard_q : ((Finset.univ.filter fun k : Fin n =>
            k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves).card : ℚ) =
            (lcaLeafCount T i j : ℚ) - 2 := by
          have : (lcaLeafCount T i j : ℚ) = 2 + ((Finset.univ.filter fun k : Fin n =>
              k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves).card : ℚ) := by exact_mod_cast hlca
          linarith
        have hsum_filt : (∑ k : Fin n, if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) else 0) =
            G.w i j * ((Finset.univ.filter fun k : Fin n =>
              k ≠ i ∧ k ≠ j ∧ k ∈ (lcaSubtree T i j).leaves).card : ℚ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp
            · have h1 : i ≠ j ∧ j ≠ k ∧ i ≠ k := ⟨hij, Ne.symm hkj, Ne.symm hki⟩
              have h2 : k ≠ i ∧ k ≠ j := ⟨hki, hkj⟩
              by_cases hmem : k ∈ (lcaSubtree T i j).leaves
              · simp [h1, h2, hmem]
              · simp [h1, h2, hmem]
        rw [hsum_filt, hcard_q]
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, G.w i j * ((lcaLeafCount T i j : ℚ) - 2)) =
        (∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)) -
        2 * (∑ i : Fin n, ∑ j : Fin n, G.w i j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, G.w i j * ((lcaLeafCount T i j : ℚ) - 2) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hinner i j
      _ = (∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount T i j : ℚ)) -
          2 * (∑ i : Fin n, ∑ j : Fin n, G.w i j) := hsum2
      _ = _ := by ring
  -- Reindex the 2nd and 3rd terms of the cyclic triple sum back to `S`
  have hterm2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0)
      else 0) = S := by
    unfold S
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i ≠ j ∧ j ≠ k ∧ i ≠ k then
              G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) else 0)
        = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n,
            if i ≠ j ∧ j ≠ k ∧ i ≠ k then
              G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
            if i ≠ j ∧ j ≠ k ∧ i ≠ k then
              G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n,
            if j ≠ k ∧ k ≠ i ∧ j ≠ i then
              G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => ?_
            have hiff : (i ≠ j ∧ j ≠ k ∧ i ≠ k) ↔ (j ≠ k ∧ k ≠ i ∧ j ≠ i) := by
              constructor
              · rintro ⟨a, b, c⟩; exact ⟨b, c.symm, a.symm⟩
              · rintro ⟨a, b, c⟩; exact ⟨c.symm, a, b.symm⟩
            simp only [hiff]
  have hterm3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
      else 0) = S := by
    unfold S
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : (i ≠ j ∧ j ≠ k ∧ i ≠ k) ↔ (i ≠ k ∧ k ≠ j ∧ i ≠ j) := by
      constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨c, b.symm, a⟩
    simp only [hiff]
  have hsum3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
        G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
        G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
      else 0) = S + S + S := by
    have hrhs : S + S + S =
        S +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0)
          else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
          else 0) := by
      rw [hterm2, hterm3]
    rw [hrhs]
    dsimp only [S]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsum3, hS_eq]; ring

/-- **Ultrametric Ground-Truth Optimality (`CKMM '19`, Theorem 3.1, `doi:10.1145/3321386`):**
1. If `G` is a similarity graph ultrametric-generated by `Tstar`, then `Tstar` simultaneously
   **minimizes** Dasgupta's cost `simCost G` and **maximizes** Moseley–Wang's revenue `simRev G`
   over ALL valid binary dendrograms `T`;
2. If `D` is a dissimilarity graph ultrametric-generated by `Tstar`, then `Tstar` simultaneously
   **maximizes** the `CKMM '19` dissimilarity objective `simCost D` and **minimizes** `simRev D`
   over ALL valid binary dendrograms `T`. -/
theorem ckmm19_ultrametric_ground_truth_optimality {n : ℕ}
    (G D : SimGraph n) {Tstar : Dendrogram (Fin n)} :
    (IsUltrametricSimFor G Tstar →
      ∀ T : Dendrogram (Fin n), IsValidDendrogram T →
        simCost G Tstar ≤ simCost G T ∧ simRev G T ≤ simRev G Tstar) ∧
    (IsUltrametricDissimFor D Tstar →
      ∀ T : Dendrogram (Fin n), IsValidDendrogram T →
        simCost D T ≤ simCost D Tstar ∧ simRev D Tstar ≤ simRev D T) := by
  constructor
  · intro hU T hT
    have h6s := six_mul_simCost_eq_triple_sum G hU.1
    have h6t := six_mul_simCost_eq_triple_sum G hT
    have hle : 6 * simCost G Tstar ≤ 6 * simCost G T := by
      rw [h6s, h6t]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
      by_cases hne : i ≠ j ∧ j ≠ k ∧ i ≠ k
      · obtain ⟨hij, hjk, hik⟩ := hne
        have hif_l : (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i j * (if k ∈ (lcaSubtree Tstar i j).leaves then (1 : ℚ) else 0) +
            G.w j k * (if i ∈ (lcaSubtree Tstar j k).leaves then (1 : ℚ) else 0) +
            G.w i k * (if j ∈ (lcaSubtree Tstar i k).leaves then (1 : ℚ) else 0)
            else 0) =
            G.w i j * (if k ∈ (lcaSubtree Tstar i j).leaves then (1 : ℚ) else 0) +
            G.w j k * (if i ∈ (lcaSubtree Tstar j k).leaves then (1 : ℚ) else 0) +
            G.w i k * (if j ∈ (lcaSubtree Tstar i k).leaves then (1 : ℚ) else 0) :=
          ite_eq_left_iff.mpr fun h => absurd ⟨hij, hjk, hik⟩ h
        have hif_r : (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
            G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
            G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
            else 0) =
            G.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
            G.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
            G.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0) :=
          ite_eq_left_iff.mpr fun h => absurd ⟨hij, hjk, hik⟩ h
        rw [hif_l, hif_r]
        have hs := triple_outer_weight_identity G hU.1 hij hjk hik
        have ht := triple_outer_weight_identity G hT hij hjk hik
        dsimp only at hs ht
        rcases hs with ⟨h1, eqs⟩ | ⟨h2, eqs⟩ | ⟨h3, eqs⟩
        · have hu := hU.2 i j k hij hjk hik h1
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
        · have hu := hU.2 j k i hjk (Ne.symm hik) (Ne.symm hij) h2
          rw [G.symm j i, G.symm k i] at hu
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
        · have hu := hU.2 i k j hik (Ne.symm hjk) hij h3
          rw [G.symm k j] at hu
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
      · simp only [hne, ↓reduceIte]; exact le_rfl
    have hdual_s := simCost_add_simRev_eq G Tstar
    have hdual_t := simCost_add_simRev_eq G T
    exact ⟨by linarith, by linarith⟩
  · intro hU T hT
    have h6s := six_mul_simCost_eq_triple_sum D hU.1
    have h6t := six_mul_simCost_eq_triple_sum D hT
    have hle : 6 * simCost D T ≤ 6 * simCost D Tstar := by
      rw [h6s, h6t]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_)
      by_cases hne : i ≠ j ∧ j ≠ k ∧ i ≠ k
      · obtain ⟨hij, hjk, hik⟩ := hne
        have hif_l : (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            D.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
            D.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
            D.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0)
            else 0) =
            D.w i j * (if k ∈ (lcaSubtree T i j).leaves then (1 : ℚ) else 0) +
            D.w j k * (if i ∈ (lcaSubtree T j k).leaves then (1 : ℚ) else 0) +
            D.w i k * (if j ∈ (lcaSubtree T i k).leaves then (1 : ℚ) else 0) :=
          ite_eq_left_iff.mpr fun h => absurd ⟨hij, hjk, hik⟩ h
        have hif_r : (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            D.w i j * (if k ∈ (lcaSubtree Tstar i j).leaves then (1 : ℚ) else 0) +
            D.w j k * (if i ∈ (lcaSubtree Tstar j k).leaves then (1 : ℚ) else 0) +
            D.w i k * (if j ∈ (lcaSubtree Tstar i k).leaves then (1 : ℚ) else 0)
            else 0) =
            D.w i j * (if k ∈ (lcaSubtree Tstar i j).leaves then (1 : ℚ) else 0) +
            D.w j k * (if i ∈ (lcaSubtree Tstar j k).leaves then (1 : ℚ) else 0) +
            D.w i k * (if j ∈ (lcaSubtree Tstar i k).leaves then (1 : ℚ) else 0) :=
          ite_eq_left_iff.mpr fun h => absurd ⟨hij, hjk, hik⟩ h
        rw [hif_l, hif_r]
        have hs := triple_outer_weight_identity D hU.1 hij hjk hik
        have ht := triple_outer_weight_identity D hT hij hjk hik
        dsimp only at hs ht
        rcases hs with ⟨h1, eqs⟩ | ⟨h2, eqs⟩ | ⟨h3, eqs⟩
        · have hu := hU.2 i j k hij hjk hik h1
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
        · have hu := hU.2 j k i hjk (Ne.symm hik) (Ne.symm hij) h2
          rw [D.symm j i, D.symm k i] at hu
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
        · have hu := hU.2 i k j hik (Ne.symm hjk) hij h3
          rw [D.symm k j] at hu
          rw [eqs]
          rcases ht with ⟨_, eqt⟩ | ⟨_, eqt⟩ | ⟨_, eqt⟩ <;> rw [eqt] <;> linarith
      · simp only [hne, ↓reduceIte]; exact le_rfl
    have hdual_s := simCost_add_simRev_eq D Tstar
    have hdual_t := simCost_add_simRev_eq D T
    exact ⟨by linarith, by linarith⟩

/-- Generalized size-weighted hierarchical clustering cost `genCost f G T =
(1 / 2) * ∑_{i, j} G.w i j * f (lcaLeafCount T i j)` (`CKMM '19` §4). -/
def genCost {n : ℕ} (f : ℕ → ℚ) (G : SimGraph n) (T : Dendrogram (Fin n)) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n, G.w i j * f (lcaLeafCount T i j)

/-- A size-weighting function `f : ℕ → ℚ` is **ultrametric-admissible** (`CKMM '19` Definition 4.1)
if for every `n`, every similarity graph `G : SimGraph n`, and every ultrametric ground-truth
dendrogram `Tstar`, `Tstar` minimizes `genCost f G` over all valid binary dendrograms. -/
def IsAdmissibleSizeFn (f : ℕ → ℚ) : Prop :=
  ∀ {n : ℕ} (G : SimGraph n) (Tstar : Dendrogram (Fin n)),
    IsUltrametricSimFor G Tstar →
    ∀ T : Dendrogram (Fin n), IsValidDendrogram T → genCost f G Tstar ≤ genCost f G T

/-- Every valid binary dendrogram `Tstar` on `Fin n` is an ultrametric ground-truth tree for the
constant unit clique `unitCliqueSimGraph n`. -/
theorem unitClique_isUltrametricSimFor {n : ℕ} {Tstar : Dendrogram (Fin n)}
    (hT : IsValidDendrogram Tstar) :
    IsUltrametricSimFor (unitCliqueSimGraph n) Tstar := by
  refine ⟨hT, fun i j k hij hjk hik _ => ?_⟩
  simp [unitCliqueSimGraph, hij, hjk, hik]

/-- Consequently, any admissible size function `f` assigns IDENTICAL `genCost f` to all valid
binary dendrograms on `unitCliqueSimGraph n`. -/
theorem admissible_clique_invariant {f : ℕ → ℚ} (hf : IsAdmissibleSizeFn f)
    {n : ℕ} {T₁ T₂ : Dendrogram (Fin n)} (h1 : IsValidDendrogram T₁) (h2 : IsValidDendrogram T₂) :
    genCost f (unitCliqueSimGraph n) T₁ = genCost f (unitCliqueSimGraph n) T₂ :=
  le_antisymm (hf (unitCliqueSimGraph n) T₁ (unitClique_isUltrametricSimFor h1) T₂ h2)
    (hf (unitCliqueSimGraph n) T₂ (unitClique_isUltrametricSimFor h2) T₁ h1)

/-- Strict `4`-point ultrametric similarity graph on `Fin 4` with `w(0, 1) = w(2, 3) = 101 / 100`
and all `4` cross pairs equal to `1` (unique ultrametric ground-truth tree: balanced `((0, 1), (2, 3))`). -/
def fourPtUltraSim : SimGraph 4 where
  w i j :=
    if i = j then 0
    else if (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ 2 ≤ j.val) then 101 / 100
    else 1
  diag_zero i := by simp
  symm i j := by
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte, and_comm, or_comm]
  nonneg i j := by split_ifs <;> norm_num

/-- **Concrete `f(s) = s^2` Non-Admissibility Witness (`CKMM '19` §4, `70 < 72`):**
1. On unit-weight `K_4`, the quadratic size-weight `f(s) = s^2` gives caterpillar cost `70`
   strictly less than balanced cost `72` (`70 < 72`);
2. On the strict `4`-point ultrametric `fourPtUltraSim` whose ground-truth tree is the balanced
   dendrogram `Tbal = ((0, 1), (2, 3))`, `f(s) = s^2` strictly prefers the WRONG caterpillar tree
   (`7020 / 100 < 7208 / 100`);
3. Therefore `¬ IsAdmissibleSizeFn (fun s => (s : ℚ) ^ 2)`. -/
theorem ckmm19_quadratic_non_admissible_70_lt_72 :
    let Tbal : Dendrogram (Fin 4) := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
    let Tcat : Dendrogram (Fin 4) := .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))
    IsUltrametricSimFor fourPtUltraSim Tbal ∧
    genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4) Tcat = 70 ∧
    genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4) Tbal = 72 ∧
    genCost (fun s => (s : ℚ) ^ 2) fourPtUltraSim Tcat = 7020 / 100 ∧
    genCost (fun s => (s : ℚ) ^ 2) fourPtUltraSim Tbal = 7208 / 100 ∧
    ¬ IsAdmissibleSizeFn (fun s => (s : ℚ) ^ 2) := by
  intro Tbal Tcat
  have hval_bal : IsValidDendrogram Tbal := ⟨by decide, fun i => by fin_cases i <;> decide⟩
  have hval_cat : IsValidDendrogram Tcat := ⟨by decide, fun i => by fin_cases i <;> decide⟩
  have hultra : IsUltrametricSimFor fourPtUltraSim Tbal := by
    refine ⟨hval_bal, fun i j k hij hjk hik hnot => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Tbal, lcaSubtree, Dendrogram.leaves, fourPtUltraSim] at hij hjk hik hnot ⊢ <;>
      try norm_num
  have hK4_cat : genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4) Tcat = 70 := by
    simp [genCost, unitCliqueSimGraph, Tcat, Fin.sum_univ_four, lcaLeafCount, Dendrogram.leaves]
    norm_num
  have hK4_bal : genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4) Tbal = 72 := by
    simp [genCost, unitCliqueSimGraph, Tbal, Fin.sum_univ_four, lcaLeafCount, Dendrogram.leaves]
    norm_num
  have hU_cat : genCost (fun s => (s : ℚ) ^ 2) fourPtUltraSim Tcat = 7020 / 100 := by
    simp [genCost, fourPtUltraSim, Tcat, Fin.sum_univ_four, lcaLeafCount, Dendrogram.leaves]
    norm_num
  have hU_bal : genCost (fun s => (s : ℚ) ^ 2) fourPtUltraSim Tbal = 7208 / 100 := by
    simp [genCost, fourPtUltraSim, Tbal, Fin.sum_univ_four, lcaLeafCount, Dendrogram.leaves]
    norm_num
  refine ⟨hultra, hK4_cat, hK4_bal, hU_cat, hU_bal, ?_⟩
  intro hadm
  have hle := hadm fourPtUltraSim Tbal hultra Tcat hval_cat
  linarith

/-- Right-leaning caterpillar dendrogram on `Fin (m + 1)` with leaves `[0, 1, …, m]`. -/
def caterpillarFin : (m : ℕ) → Dendrogram (Fin (m + 1))
  | 0 => .leaf 0
  | m + 1 => .node (.leaf 0) ((caterpillarFin m).map Fin.succ)

/-- Leaves of `caterpillarFin m` are exactly `List.finRange (m + 1)`. -/
private theorem caterpillarFin_leaves (m : ℕ) :
    (caterpillarFin m).leaves = List.finRange (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [caterpillarFin, Dendrogram.leaves, dendrogram_leaves_map, ih, List.finRange_succ,
      List.singleton_append]

/-- `caterpillarFin m` is always a valid dendrogram on `Fin (m + 1)`. -/
private theorem caterpillarFin_valid (m : ℕ) : IsValidDendrogram (caterpillarFin m) := by
  rw [IsValidDendrogram, caterpillarFin_leaves]
  exact ⟨List.nodup_finRange (m + 1), fun i => List.mem_finRange i⟩

/-- Exact `genCost f` of `caterpillarFin m` on the unit clique `K_{m+1}`:
`∑_{s = 2}^{m + 1} (s - 1) * f s` (written recursively via `catCliqueGenCost`). -/
private def catCliqueGenCost (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => catCliqueGenCost f m + ((m + 1 : ℕ) : ℚ) * f (m + 2)

/-- Exact evaluation of `genCost f (unitCliqueSimGraph (m + 1)) (caterpillarFin m)`. -/
private theorem genCost_unitClique_caterpillar (f : ℕ → ℚ) (m : ℕ) :
    genCost f (unitCliqueSimGraph (m + 1)) (caterpillarFin m) = catCliqueGenCost f m := by
  induction m with
  | zero =>
    unfold genCost unitCliqueSimGraph catCliqueGenCost
    simp
  | succ m ih =>
    unfold genCost unitCliqueSimGraph
    rw [Fin.sum_univ_succ]
    -- Split `i = 0` vs `i = Fin.succ i'`
    have h0_row : (∑ j : Fin (m + 2),
        (if (0 : Fin (m + 2)) = j then (0 : ℚ) else 1) *
          f (lcaLeafCount (caterpillarFin (m + 1)) 0 j)) =
        ((m + 1 : ℕ) : ℚ) * f (m + 2) := by
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, zero_mul, zero_add]
      have hpt : ∀ j : Fin (m + 1),
          (if (0 : Fin (m + 2)) = j.succ then (0 : ℚ) else 1) *
            f (lcaLeafCount (caterpillarFin (m + 1)) 0 j.succ) = f (m + 2) := by
        intro j
        have hne : (0 : Fin (m + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        have hlca : lcaLeafCount (caterpillarFin (m + 1)) 0 j.succ = m + 2 := by
          have hnotL : j.succ ∉ (Dendrogram.leaf (0 : Fin (m + 2))).leaves := by
            simp [Dendrogram.leaves, hne.symm]
          have hnotR : (0 : Fin (m + 2)) ∉ ((caterpillarFin m).map Fin.succ).leaves := by
            rw [dendrogram_leaves_map, List.mem_map]
            rintro ⟨a, _, ha⟩
            exact Fin.succ_ne_zero a ha
          rw [caterpillarFin, lcaLeafCount]
          simp only [hnotL, hnotR, and_false, false_and, ↓reduceIte]
          have hlen := (caterpillarFin_valid (m + 1)).length_eq
          exact hlen
        simp [hne, hlca]
      rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsucc_rows : (∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
        (if i.succ = j then (0 : ℚ) else 1) *
          f (lcaLeafCount (caterpillarFin (m + 1)) i.succ j)) =
        ((m + 1 : ℕ) : ℚ) * f (m + 2) + 2 * catCliqueGenCost f m := by
      have hsplit : ∀ i : Fin (m + 1),
          (∑ j : Fin (m + 2), (if i.succ = j then (0 : ℚ) else 1) *
            f (lcaLeafCount (caterpillarFin (m + 1)) i.succ j)) =
          f (m + 2) + ∑ j : Fin (m + 1), (if i = j then (0 : ℚ) else 1) *
            f (lcaLeafCount (caterpillarFin m) i j) := by
        intro i
        rw [Fin.sum_univ_succ]
        have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have hlca0 : lcaLeafCount (caterpillarFin (m + 1)) i.succ 0 = m + 2 := by
          rw [lcaLeafCount_comm]
          have hnotL : i.succ ∉ (Dendrogram.leaf (0 : Fin (m + 2))).leaves := by
            simp [Dendrogram.leaves, hne0]
          have hnotR : (0 : Fin (m + 2)) ∉ ((caterpillarFin m).map Fin.succ).leaves := by
            rw [dendrogram_leaves_map, List.mem_map]
            rintro ⟨a, _, ha⟩
            exact Fin.succ_ne_zero a ha
          rw [caterpillarFin, lcaLeafCount]
          simp only [hnotL, hnotR, and_false, false_and, ↓reduceIte]
          exact (caterpillarFin_valid (m + 1)).length_eq
        have hhead : (if i.succ = 0 then (0 : ℚ) else 1) *
            f (lcaLeafCount (caterpillarFin (m + 1)) i.succ 0) = f (m + 2) := by
          simp [hne0, hlca0]
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (i.succ = j.succ) ↔ (i = j) := Fin.succ_inj
        have hlca_in : lcaLeafCount (caterpillarFin (m + 1)) i.succ j.succ =
            lcaLeafCount (caterpillarFin m) i j := by
          have hnotL : i.succ ∉ (Dendrogram.leaf (0 : Fin (m + 2))).leaves := by
            simp [Dendrogram.leaves, hne0]
          have hmemR1 : i.succ ∈ ((caterpillarFin m).map Fin.succ).leaves := by
            rw [dendrogram_leaves_map]
            exact List.mem_map.mpr ⟨i, (caterpillarFin_valid m).2 i, rfl⟩
          have hmemR2 : j.succ ∈ ((caterpillarFin m).map Fin.succ).leaves := by
            rw [dendrogram_leaves_map]
            exact List.mem_map.mpr ⟨j, (caterpillarFin_valid m).2 j, rfl⟩
          rw [caterpillarFin, lcaLeafCount]
          simp only [hnotL, false_and, hmemR1, hmemR2, and_self, ↓reduceIte]
          exact lcaLeafCount_map_inj (Fin.succ_injective _) (caterpillarFin m) i j
        simp only [hiff, hlca_in]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold genCost unitCliqueSimGraph at ih
      linarith
    rw [h0_row, hsucc_rows, catCliqueGenCost]
    ring

/-- The paired-caterpillar dendrogram on `Fin (m + 3)`: pairs `{0, 1}` into a size-`2` subtree
and places a `(m + 1)`-leaf caterpillar on `{2, …, m + 2}` as its sibling at the root. -/
def pairCatFin (m : ℕ) : Dendrogram (Fin (m + 3)) :=
  .node (.node (.leaf 0) (.leaf 1))
    ((caterpillarFin m).map fun i => ⟨i.val + 2, by omega⟩)

/-- `pairCatFin m` is a valid dendrogram on `Fin (m + 3)`. -/
private theorem pairCatFin_valid (m : ℕ) : IsValidDendrogram (pairCatFin m) := by
  have hv0 : (0 : Fin (m + 3)).val = 0 := Fin.val_zero _
  have hv1 : (1 : Fin (m + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 3 by omega)
  have hshift_inj : Function.Injective (fun i : Fin (m + 1) => (⟨i.val + 2, by omega⟩ : Fin (m + 3))) := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hleaves : (pairCatFin m).leaves =
      [0, 1] ++ (List.finRange (m + 1)).map (fun i => ⟨i.val + 2, by omega⟩) := by
    simp [pairCatFin, Dendrogram.leaves, dendrogram_leaves_map, caterpillarFin_leaves]
  refine ⟨?_, ?_⟩
  · rw [hleaves, List.nodup_append]
    refine ⟨by simp, (List.nodup_finRange (m + 1)).map hshift_inj, ?_⟩
    intro a ha b hb hab; subst hab
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h
    · have := congrArg Fin.val h; rw [hv0] at this; dsimp at this; omega
    · have := congrArg Fin.val h; rw [hv1] at this; dsimp at this; omega
  · intro x
    rw [hleaves, List.mem_append]
    by_cases hx0 : x.val = 0
    · left; exact List.mem_cons.mpr (Or.inl (Fin.ext (by rw [hv0]; exact hx0)))
    · by_cases hx1 : x.val = 1
      · left; exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext (by rw [hv1]; exact hx1))))
      · right
        exact List.mem_map.mpr ⟨⟨x.val - 2, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩

/-- Exact evaluation of `genCost f (unitCliqueSimGraph (m + 3)) (pairCatFin m)`:
equals `f 2 + catCliqueGenCost f m + 2 * (m + 1) * f (m + 3)`. -/
private theorem genCost_unitClique_pairCat (f : ℕ → ℚ) (m : ℕ) :
    genCost f (unitCliqueSimGraph (m + 3)) (pairCatFin m) =
      f 2 + catCliqueGenCost f m + 2 * ((m + 1 : ℕ) : ℚ) * f (m + 3) := by
  have hv0 : (0 : Fin (m + 3)).val = 0 := Fin.val_zero _
  have hv1 : (1 : Fin (m + 3)).val = 1 := Nat.mod_eq_of_lt (show 1 < m + 3 by omega)
  let emb : Fin (m + 1) → Fin (m + 3) := fun i => ⟨i.val + 2, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  let L : Dendrogram (Fin (m + 3)) := .node (.leaf 0) (.leaf 1)
  let R : Dendrogram (Fin (m + 3)) := (caterpillarFin m).map emb
  have hL_leaves : L.leaves = [0, 1] := rfl
  have hR_mem : ∀ x : Fin (m + 3), x ∈ R.leaves ↔ 2 ≤ x.val := by
    intro x
    rw [dendrogram_leaves_map, List.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩; dsimp [emb]; omega
    · intro hx; exact ⟨⟨x.val - 2, by omega⟩, (caterpillarFin_valid m).2 _, Fin.ext (by dsimp [emb]; omega)⟩
  have hlen_tot : (pairCatFin m).leaves.length = m + 3 := (pairCatFin_valid m).length_eq
  have hlca_01 : lcaLeafCount (pairCatFin m) 0 1 = 2 := by
    change lcaLeafCount (.node L R) 0 1 = 2
    simp [lcaLeafCount, L, Dendrogram.leaves]
  have hlca_cross : ∀ (a : Fin (m + 3)) (b : Fin (m + 3)), a.val < 2 → 2 ≤ b.val →
      lcaLeafCount (pairCatFin m) a b = m + 3 := by
    intro a b ha hb
    change lcaLeafCount (.node L R) a b = m + 3
    have hnotL : b ∉ L.leaves := by
      simp only [hL_leaves, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · have := congrArg Fin.val h; rw [hv0] at this; omega
      · have := congrArg Fin.val h; rw [hv1] at this; omega
    have hnotR : a ∉ R.leaves := fun h => by have := (hR_mem a).mp h; omega
    rw [lcaLeafCount]
    simp only [hnotL, hnotR, and_false, false_and, ↓reduceIte]
    exact hlen_tot
  have hlca_RR : ∀ i j : Fin (m + 1),
      lcaLeafCount (pairCatFin m) (emb i) (emb j) = lcaLeafCount (caterpillarFin m) i j := by
    intro i j
    change lcaLeafCount (.node L R) (emb i) (emb j) = lcaLeafCount (caterpillarFin m) i j
    have hnotL : emb i ∉ L.leaves := by
      simp only [hL_leaves, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · have := congrArg Fin.val h; rw [hv0] at this; dsimp [emb] at this; omega
      · have := congrArg Fin.val h; rw [hv1] at this; dsimp [emb] at this; omega
    have hm1 : emb i ∈ R.leaves := (hR_mem (emb i)).mpr (by dsimp [emb]; omega)
    have hm2 : emb j ∈ R.leaves := (hR_mem (emb j)).mpr (by dsimp [emb]; omega)
    rw [lcaLeafCount]
    simp only [hnotL, false_and, hm1, hm2, and_self, ↓reduceIte]
    exact lcaLeafCount_map_inj hemb_inj (caterpillarFin m) i j
  -- Decompose the double sum over `Fin (m + 3)` by peeling `0` and `1`
  unfold genCost unitCliqueSimGraph
  have hsum_peel : ∀ g : Fin (m + 3) → ℚ,
      (∑ x : Fin (m + 3), g x) = g 0 + g 1 + ∑ i : Fin (m + 1), g (emb i) := by
    intro g
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
    have h1 : (0 : Fin (m + 2)).succ = (1 : Fin (m + 3)) := Fin.ext (by simp)
    rw [h1]
    congr 1
  rw [hsum_peel]
  have hrow0 : (∑ j : Fin (m + 3), (if (0 : Fin (m + 3)) = j then (0 : ℚ) else 1) *
      f (lcaLeafCount (pairCatFin m) 0 j)) = f 2 + ((m + 1 : ℕ) : ℚ) * f (m + 3) := by
    rw [hsum_peel]
    simp only [↓reduceIte, zero_mul, zero_add]
    have hne01 : (0 : Fin (m + 3)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; rw [hv0, hv1] at this; omega
    have htail : (∑ i : Fin (m + 1), (if (0 : Fin (m + 3)) = emb i then (0 : ℚ) else 1) *
        f (lcaLeafCount (pairCatFin m) 0 (emb i))) = ((m + 1 : ℕ) : ℚ) * f (m + 3) := by
      have hpt : ∀ i : Fin (m + 1), (if (0 : Fin (m + 3)) = emb i then (0 : ℚ) else 1) *
          f (lcaLeafCount (pairCatFin m) 0 (emb i)) = f (m + 3) := by
        intro i
        have hne : (0 : Fin (m + 3)) ≠ emb i := by
          intro h; have := congrArg Fin.val h; rw [hv0] at this; dsimp [emb] at this; omega
        rw [hlca_cross _ _ (by rw [hv0]; omega) (by dsimp [emb]; omega)]
        simp [hne]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [htail, hlca_01]; simp [hne01]
  have hrow1 : (∑ j : Fin (m + 3), (if (1 : Fin (m + 3)) = j then (0 : ℚ) else 1) *
      f (lcaLeafCount (pairCatFin m) 1 j)) = f 2 + ((m + 1 : ℕ) : ℚ) * f (m + 3) := by
    rw [hsum_peel]
    have hne10 : (1 : Fin (m + 3)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; rw [hv0, hv1] at this; omega
    have hlca10 : lcaLeafCount (pairCatFin m) 1 0 = 2 := by
      rw [lcaLeafCount_comm]; exact hlca_01
    have htail : (∑ i : Fin (m + 1), (if (1 : Fin (m + 3)) = emb i then (0 : ℚ) else 1) *
        f (lcaLeafCount (pairCatFin m) 1 (emb i))) = ((m + 1 : ℕ) : ℚ) * f (m + 3) := by
      have hpt : ∀ i : Fin (m + 1), (if (1 : Fin (m + 3)) = emb i then (0 : ℚ) else 1) *
          f (lcaLeafCount (pairCatFin m) 1 (emb i)) = f (m + 3) := by
        intro i
        have hne : (1 : Fin (m + 3)) ≠ emb i := by
          intro h; have := congrArg Fin.val h; rw [hv1] at this; dsimp [emb] at this; omega
        rw [hlca_cross _ _ (by rw [hv1]; omega) (by dsimp [emb]; omega)]
        simp [hne]
      rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [htail, hlca10]; simp [hne10]
  have hrowsR : (∑ i : Fin (m + 1), ∑ j : Fin (m + 3),
      (if emb i = j then (0 : ℚ) else 1) * f (lcaLeafCount (pairCatFin m) (emb i) j)) =
      2 * ((m + 1 : ℕ) : ℚ) * f (m + 3) + 2 * catCliqueGenCost f m := by
    have hpt : ∀ i : Fin (m + 1),
        (∑ j : Fin (m + 3), (if emb i = j then (0 : ℚ) else 1) *
          f (lcaLeafCount (pairCatFin m) (emb i) j)) =
        2 * f (m + 3) + ∑ j : Fin (m + 1), (if i = j then (0 : ℚ) else 1) *
          f (lcaLeafCount (caterpillarFin m) i j) := by
      intro i
      rw [hsum_peel]
      have hne0 : emb i ≠ 0 := by
        intro h; have := congrArg Fin.val h; rw [hv0] at this; dsimp [emb] at this; omega
      have hne1 : emb i ≠ 1 := by
        intro h; have := congrArg Fin.val h; rw [hv1] at this; dsimp [emb] at this; omega
      have hc0 : lcaLeafCount (pairCatFin m) (emb i) 0 = m + 3 := by
        rw [lcaLeafCount_comm]; exact hlca_cross _ _ (by rw [hv0]; omega) (by dsimp [emb]; omega)
      have hc1 : lcaLeafCount (pairCatFin m) (emb i) 1 = m + 3 := by
        rw [lcaLeafCount_comm]; exact hlca_cross _ _ (by rw [hv1]; omega) (by dsimp [emb]; omega)
      have htail : (∑ j : Fin (m + 1), (if emb i = emb j then (0 : ℚ) else 1) *
          f (lcaLeafCount (pairCatFin m) (emb i) (emb j))) =
          ∑ j : Fin (m + 1), (if i = j then (0 : ℚ) else 1) *
            f (lcaLeafCount (caterpillarFin m) i j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (emb i = emb j) ↔ (i = j) := hemb_inj.eq_iff
        rw [hlca_RR i j]; simp only [hiff]
      rw [htail, hc0, hc1]; simp only [hne0, hne1, ↓reduceIte, one_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcat := genCost_unitClique_caterpillar f m
    unfold genCost unitCliqueSimGraph at hcat
    linarith
  rw [hrow0, hrow1, hrowsR]
  ring

/-- **Affine-Linear Uniqueness of Admissible Size Functions (`CKMM '19`, Theorem 4.2,
`doi:10.1145/3321386`):**
Every ultrametric-admissible size function `f : ℕ → ℚ` (`IsAdmissibleSizeFn f`) MUST be
affine-linear on all cluster sizes `k ≥ 2`:
1. `f 2 + f 4 = 2 * f 3` (already forced on `K_4`);
2. For every `k ≥ 3`, `((k : ℚ) - 2) * f (k + 1) + f 2 = ((k : ℚ) - 1) * f k`;
3. For every `k ≥ 2`, `f k = (f 3 - f 2) * (k : ℚ) + (3 * f 2 - 2 * f 3)`. -/
theorem ckmm19_admissible_size_fn_affine_unique {f : ℕ → ℚ} (hf : IsAdmissibleSizeFn f) :
    f 2 + f 4 = 2 * f 3 ∧
    (∀ k : ℕ, 3 ≤ k → ((k : ℚ) - 2) * f (k + 1) + f 2 = ((k : ℚ) - 1) * f k) ∧
    (∀ k : ℕ, 2 ≤ k → f k = (f 3 - f 2) * (k : ℚ) + (3 * f 2 - 2 * f 3)) := by
  have hrec : ∀ k : ℕ, 3 ≤ k → ((k : ℚ) - 2) * f (k + 1) + f 2 = ((k : ℚ) - 1) * f k := by
    intro k hk3
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hinv := admissible_clique_invariant hf (caterpillarFin_valid (m + 2)) (pairCatFin_valid m)
    rw [genCost_unitClique_caterpillar, genCost_unitClique_pairCat] at hinv
    simp only [catCliqueGenCost] at hinv
    push_cast at hinv ⊢
    linarith
  have h4 : f 2 + f 4 = 2 * f 3 := by
    have h := hrec 3 (by omega)
    norm_num at h
    linarith
  have haff : ∀ k : ℕ, 2 ≤ k → f k = (f 3 - f 2) * (k : ℚ) + (3 * f 2 - 2 * f 3) := by
    intro k hk2
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
    induction t with
    | zero => norm_num; ring
    | succ t ih =>
      cases t with
      | zero => norm_num; ring
      | succ s =>
        have hstep := hrec (s + 3) (by omega)
        have hprev : f (s + 3) = (f 3 - f 2) * ((s + 3 : ℕ) : ℚ) + (3 * f 2 - 2 * f 3) := ih (by omega)
        have hnz : (((s + 3 : ℕ) : ℚ) - 2) ≠ 0 := by push_cast; linarith
        have hmul : (((s + 3 : ℕ) : ℚ) - 2) * f (s + 4) =
            (((s + 3 : ℕ) : ℚ) - 2) * ((f 3 - f 2) * ((s + 4 : ℕ) : ℚ) + (3 * f 2 - 2 * f 3)) := by
          have h1 : (((s + 3 : ℕ) : ℚ) - 2) * f (s + 4) = (((s + 3 : ℕ) : ℚ) - 1) * f (s + 3) - f 2 := by
            linarith
          rw [h1, hprev]
          push_cast
          ring
        exact mul_left_cancel₀ hnz hmul
  exact ⟨h4, hrec, haff⟩

/-! ## Section 2: `CKMM '19` Unconditional `2/3` Dissimilarity Average-Linkage & `0.6800 → 2/3` Tightness -/

/-- Local Min-Average-Linkage merge predicate for dissimilarity graphs `D : SimGraph n`:
`(A, B)` minimizes `avgLinkWeight D` against every remaining cluster `C ∈ rest`. -/
def IsMinAvgLinkStep {n : ℕ} (D : SimGraph n) (A B : Dendrogram (Fin n))
    (rest : List (Dendrogram (Fin n))) : Prop :=
  (∀ C ∈ rest, avgLinkWeight D A B ≤ avgLinkWeight D A C) ∧
  (∀ C ∈ rest, avgLinkWeight D A B ≤ avgLinkWeight D B C)

/-- A binary dendrogram `T` is a **Min-Average-Linkage tree** on dissimilarity graph `D` if it is
the output of an `AgglomTrace (IsMinAvgLinkStep D)` from `singletonForest n`. -/
def IsMinAvgLinkTree {n : ℕ} (D : SimGraph n) (T : Dendrogram (Fin n)) : Prop :=
  AgglomTrace (IsMinAvgLinkStep D) (singletonForest n) T

/-- Every valid binary dendrogram `T` on a dissimilarity graph `D : SimGraph n` has dissimilarity
objective `simCost D T ≤ (n : ℚ) * D.totalWeight`. -/
theorem simCost_le_n_mul_totalWeight {n : ℕ} (D : SimGraph n) {T : Dendrogram (Fin n)}
    (hT : IsValidDendrogram T) :
    simCost D T ≤ (n : ℚ) * D.totalWeight := by
  have hdual := simCost_add_simRev_eq D T
  have hrev_nn : 0 ≤ simRev D T := simRev_nonneg D hT
  linarith

/-- **Unconditional `2/3`-Approximation of Min-Average-Linkage for Dissimilarity (`CKMM '19`,
Theorem 5.1, `doi:10.1145/3321386`):**
For EVERY dissimilarity graph `D : SimGraph n` and EVERY Min-Average-Linkage dendrogram `T`:
1. `IsValidDendrogram T`;
2. `2 * ((n : ℚ) + 1) * D.totalWeight ≤ 3 * simCost D T`;
3. For EVERY valid competing binary dendrogram `T'`, `2 * simCost D T' ≤ 3 * simCost D T`! -/
theorem ckmm19_min_avgLink_two_thirds_approx {n : ℕ} (D : SimGraph n) {T : Dendrogram (Fin n)}
    (hAL : IsMinAvgLinkTree D T) :
    IsValidDendrogram T ∧
    2 * ((n : ℚ) + 1) * D.totalWeight ≤ 3 * simCost D T ∧
    ∀ T' : Dendrogram (Fin n), IsValidDendrogram T' → 2 * simCost D T' ≤ 3 * simCost D T := by
  have hvalid : IsValidDendrogram T := agglomTrace_valid hAL
  have hpot := (agglomTrace_potential_bounds D hAL).2
    (fun A B rest hstep => minAvgLink_two_mul_stepRev_le_stepCost D A B rest hstep.1 hstep.2)
  have hdual := simCost_add_simRev_eq D T
  have hbound : 2 * ((n : ℚ) + 1) * D.totalWeight ≤ 3 * simCost D T := by linarith
  have hw_nn : 0 ≤ D.totalWeight := SimGraph.totalWeight_nonneg D
  refine ⟨hvalid, hbound, fun T' hT' => ?_⟩
  have hub := simCost_le_n_mul_totalWeight D hT'
  linarith

/-- **Unconditional `2/3`-Approximation via Uniform Random Binary Tree (`CKMM '19`):**
For EVERY dissimilarity graph `D : SimGraph n` and any valid template `T₀`, there exists a valid
binary dendrogram `T` achieving `2 * ((n : ℚ) + 1) * D.totalWeight ≤ 3 * simCost D T` and hence
`2 * simCost D T' ≤ 3 * simCost D T` for all valid `T'`. -/
theorem ckmm19_random_tree_two_thirds_approx {n : ℕ} (D : SimGraph n) {T₀ : Dendrogram (Fin n)}
    (hT₀ : IsValidDendrogram T₀) :
    ∃ T : Dendrogram (Fin n), IsValidDendrogram T ∧
      2 * ((n : ℚ) + 1) * D.totalWeight ≤ 3 * simCost D T ∧
      ∀ T' : Dendrogram (Fin n), IsValidDendrogram T' → 2 * simCost D T' ≤ 3 * simCost D T := by
  have havg := mw17_random_perm_exact_one_third D hT₀
  have hsum_cost : (∑ σ : Equiv.Perm (Fin n), 3 * simCost D (T₀.map σ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) * (2 * ((n : ℚ) + 1) * D.totalWeight) := by
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        3 * simCost D (T₀.map σ) = 3 * (n : ℚ) * D.totalWeight - 3 * simRev D (T₀.map σ) := by
      intro σ; have hd := simCost_add_simRev_eq D (T₀.map σ); linarith
    rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    linarith
  have hw_nn : 0 ≤ D.totalWeight := SimGraph.totalWeight_nonneg D
  by_contra hnone
  push Not at hnone
  have hlt : ∀ σ : Equiv.Perm (Fin n),
      3 * simCost D (T₀.map σ) < 2 * ((n : ℚ) + 1) * D.totalWeight := by
    intro σ
    by_contra hge
    push Not at hge
    have hval := isValidDendrogram_map_perm hT₀ σ
    obtain ⟨T', hT', hgt⟩ := hnone (T₀.map σ) hval hge
    have hub := simCost_le_n_mul_totalWeight D hT'
    linarith
  have hsum_lt : (∑ σ : Equiv.Perm (Fin n), 3 * simCost D (T₀.map σ)) <
      ∑ _σ : Equiv.Perm (Fin n), 2 * ((n : ℚ) + 1) * D.totalWeight :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hlt σ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

/-- **`CKMM '19` Dissimilarity Average-Linkage Tightness Family (`ckmmDissimTightGraph r k W`):**
`k` groups of size `r + 1` on `N = k * (r + 1)` vertices (`slot 0` = core, `slots 1..r` =
satellites):
- Intra-group dissimilarity is `0` (so Min-Average-Linkage merges every group first at average `0`);
- Inter-group core-to-core dissimilarity is `W`;
- All other inter-group dissimilarities are `1`.
Because every pair of distinct groups has identical cross dissimilarity `W + r^2 + 2r`, every
subsequent inter-group merge has identical average dissimilarity `(W + r^2 + 2r) / (r + 1)^2`! -/
def ckmmDissimTightGraph (r k W : ℕ) : SimGraph (k * (r + 1)) where
  w i j :=
    if i.val / (r + 1) = j.val / (r + 1) then 0
    else if i.val % (r + 1) = 0 ∧ j.val % (r + 1) = 0 then (W : ℚ)
    else 1
  diag_zero i := by simp
  symm i j := by
    by_cases h1 : i.val / (r + 1) = j.val / (r + 1)
    · rw [h1]; simp
    · have h1' : j.val / (r + 1) ≠ i.val / (r + 1) := Ne.symm h1
      simp only [h1, h1', ↓reduceIte, and_comm]
  nonneg i j := by split_ifs <;> positivity

/-- Helper: right-leaning comb of a nonempty list of `Fin N` vertices. -/
private def combFinList {N : ℕ} : (L : List (Fin N)) → L ≠ [] → Dendrogram (Fin N)
  | [x], _ => .leaf x
  | x :: y :: rest, _ => .node (.leaf x) (combFinList (y :: rest) (List.cons_ne_nil y rest))
  | [], h => absurd rfl h

private theorem combFinList_leaves {N : ℕ} (L : List (Fin N)) (h : L ≠ []) :
    (combFinList L h).leaves = L := by
  match L with
  | [x] => rfl
  | x :: y :: rest =>
    simp only [combFinList, Dendrogram.leaves, combFinList_leaves (y :: rest) (List.cons_ne_nil _ _)]
    rfl
  | [] => exact absurd rfl h

/-- Helper: right-leaning comb of a nonempty list of subtrees. -/
private def combTrees {N : ℕ} : (L : List (Dendrogram (Fin N))) → L ≠ [] → Dendrogram (Fin N)
  | [t], _ => t
  | t :: u :: rest, _ => .node t (combTrees (u :: rest) (List.cons_ne_nil u rest))
  | [], h => absurd rfl h

private theorem combTrees_leaves {N : ℕ} (L : List (Dendrogram (Fin N))) (h : L ≠ []) :
    (combTrees L h).leaves = L.flatMap Dendrogram.leaves := by
  match L with
  | [t] => simp [combTrees]
  | t :: u :: rest =>
    simp only [combTrees, Dendrogram.leaves,
      combTrees_leaves (u :: rest) (List.cons_ne_nil _ _), List.flatMap_cons]

/-- Helper: `lcaLeafCount` of two elements in distinct trees of a right-leaning `combTrees` list. -/
private theorem combTrees_lca_cross {N : ℕ} (L : List (Dendrogram (Fin N))) (h : L ≠ [])
    (hnd : (L.flatMap Dendrogram.leaves).Nodup)
    (a b : ℕ) (hab : a < b) (hb : b < L.length)
    (u v : Fin N) (hu : u ∈ (L[a]'(lt_trans hab hb)).leaves) (hv : v ∈ (L[b]'hb).leaves) :
    lcaLeafCount (combTrees L h) u v = ((L.drop a).flatMap Dendrogram.leaves).length := by
  induction L generalizing a b with
  | nil => exact absurd rfl h
  | cons t ts ih =>
    cases ts with
    | nil => simp at hb; omega
    | cons t' rest =>
      rw [List.flatMap_cons, List.nodup_append] at hnd
      have hdisj : ∀ x ∈ t.leaves, x ∉ (t' :: rest).flatMap Dendrogram.leaves :=
        fun x hx hr => hnd.2.2 x hx x hr rfl
      cases a with
      | zero =>
        let tail := t' :: rest
        let full := t :: tail
        have hv_tail : v ∈ (combTrees tail (List.cons_ne_nil _ _)).leaves := by
          rw [combTrees_leaves]
          exact List.mem_flatMap.mpr ⟨tail[b - 1]'(by simp [tail] at hb ⊢; omega),
            List.getElem_mem _, by
              have hidx : full[b]'hb = tail[b - 1]'(by simp [tail] at hb ⊢; omega) := by
                cases b with
                | zero => omega
                | succ b' => rfl
              rw [← hidx]; exact hv⟩
        have hnotL : v ∉ t.leaves := fun h => hdisj v h (by rw [← combTrees_leaves]; exact hv_tail)
        have hnotR : u ∉ (combTrees tail (List.cons_ne_nil _ _)).leaves := by
          rw [combTrees_leaves]; exact hdisj u hu
        change lcaLeafCount (.node t (combTrees tail (List.cons_ne_nil _ _))) u v = _
        rw [lcaLeafCount]
        simp only [hnotL, hnotR, and_false, false_and, ↓reduceIte]
        rw [Dendrogram.leaves, combTrees_leaves]
        simp [tail, List.flatMap_cons]
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          let tail := t' :: rest
          have hu_tail : u ∈ (combTrees tail (List.cons_ne_nil _ _)).leaves := by
            rw [combTrees_leaves]
            exact List.mem_flatMap.mpr ⟨tail[a']'(by simp [tail] at hb ⊢; omega),
              List.getElem_mem _, hu⟩
          have hv_tail : v ∈ (combTrees tail (List.cons_ne_nil _ _)).leaves := by
            rw [combTrees_leaves]
            exact List.mem_flatMap.mpr ⟨tail[b']'(by simp [tail] at hb ⊢; omega),
              List.getElem_mem _, hv⟩
          have hnotL : u ∉ t.leaves := fun h => hdisj u h (by rw [← combTrees_leaves]; exact hu_tail)
          change lcaLeafCount (.node t (combTrees tail (List.cons_ne_nil _ _))) u v = _
          rw [lcaLeafCount]
          simp only [hnotL, false_and, hu_tail, hv_tail, and_self, ↓reduceIte]
          exact ih (List.cons_ne_nil _ _) hnd.2.1 a' b' (by omega) (by simpa using hb) hu hv

/-- Helper: `AgglomTrace` is closed under permuting the starting forest. -/
private theorem agglomTrace_perm {N : ℕ}
    {P : Dendrogram (Fin N) → Dendrogram (Fin N) → List (Dendrogram (Fin N)) → Prop}
    {F₁ F₂ : List (Dendrogram (Fin N))} {T : Dendrogram (Fin N)}
    (hp : F₁.Perm F₂) (htr : AgglomTrace P F₂ T) : AgglomTrace P F₁ T := by
  cases htr with
  | single =>
    rw [List.perm_singleton.mp hp]
    exact AgglomTrace.single T
  | merge hp' hP hn =>
    exact AgglomTrace.merge (hp.trans hp') hP hn

/-- Helper: building a chain of zero-weight merges from a nonempty list of singletons into
`combFinList L h` appends directly onto any continuation `AgglomTrace (IsMinAvgLinkStep D)`. -/
private theorem agglomTrace_merge_zero_group {N : ℕ} (D : SimGraph N)
    (L : List (Fin N)) (hL : L ≠ [])
    (hzero : ∀ u ∈ L, ∀ v ∈ L, D.w u v = 0)
    (rest : List (Dendrogram (Fin N))) (T : Dendrogram (Fin N))
    (hnext : AgglomTrace (IsMinAvgLinkStep D) (combFinList L hL :: rest) T) :
    AgglomTrace (IsMinAvgLinkStep D) (L.map Dendrogram.leaf ++ rest) T := by
  match L with
  | [x] => simpa [combFinList] using hnext
  | x :: y :: xs =>
    have htail_ne : y :: xs ≠ [] := List.cons_ne_nil y xs
    have hzero_tail : ∀ u ∈ y :: xs, ∀ v ∈ y :: xs, D.w u v = 0 :=
      fun u hu v hv => hzero u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)
    have hcross_zero : clusterCross D (.leaf x) (combFinList (y :: xs) htail_ne) = 0 := by
      unfold clusterCross
      rw [combFinList_leaves]
      change ((y :: xs).map fun j => D.w x j).sum + 0 = 0
      rw [add_zero]
      have hmap0 : ((y :: xs).map fun j => D.w x j) = (y :: xs).map fun _ => (0 : ℚ) :=
        List.map_congr_left fun j hj => hzero x List.mem_cons_self j (List.mem_cons_of_mem x hj)
      rw [hmap0]
      exact List.sum_eq_zero fun _ hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
    have havg_zero : avgLinkWeight D (.leaf x) (combFinList (y :: xs) htail_ne) = 0 := by
      unfold avgLinkWeight; rw [hcross_zero, zero_div]
    have havg_nn : ∀ A B : Dendrogram (Fin N), 0 ≤ avgLinkWeight D A B := by
      intro A B; unfold avgLinkWeight
      exact div_nonneg (clusterCross_nonneg D A B) (by positivity)
    have hstep : IsMinAvgLinkStep D (.leaf x) (combFinList (y :: xs) htail_ne) rest :=
      ⟨fun C _ => by rw [havg_zero]; exact havg_nn _ _,
       fun C _ => by rw [havg_zero]; exact havg_nn _ _⟩
    have hmerged : AgglomTrace (IsMinAvgLinkStep D)
        (.leaf x :: combFinList (y :: xs) htail_ne :: rest) T :=
      AgglomTrace.merge (List.Perm.refl _) hstep hnext
    have hperm_step : (combFinList (y :: xs) htail_ne :: .leaf x :: rest).Perm
        (.leaf x :: combFinList (y :: xs) htail_ne :: rest) := List.Perm.swap _ _ _
    have hrec := agglomTrace_merge_zero_group D (y :: xs) htail_ne hzero_tail (.leaf x :: rest) T
      (agglomTrace_perm hperm_step hmerged)
    -- Permute `leaf x` from after `(y :: xs).map leaf` to the front
    have hperm_front : ((x :: y :: xs).map Dendrogram.leaf ++ rest).Perm
        ((y :: xs).map Dendrogram.leaf ++ .leaf x :: rest) := by
      simp only [List.map_cons, List.cons_append]
      exact (@List.perm_middle _ (.leaf x) (.leaf y :: xs.map Dendrogram.leaf) rest).symm
    exact agglomTrace_perm hperm_front hrec

/-- Helper: left-leaning comb of a seed cluster `A` and remaining clusters `rest`. -/
private def leftCombTrees {N : ℕ} : Dendrogram (Fin N) → List (Dendrogram (Fin N)) → Dendrogram (Fin N)
  | A, [] => A
  | A, B :: rest => leftCombTrees (.node A B) rest

private theorem leftCombTrees_leaves {N : ℕ} (A : Dendrogram (Fin N))
    (rest : List (Dendrogram (Fin N))) :
    (leftCombTrees A rest).leaves = A.leaves ++ rest.flatMap Dendrogram.leaves := by
  induction rest generalizing A with
  | nil => simp [leftCombTrees]
  | cons B bs ih =>
    simp only [leftCombTrees, ih, Dendrogram.leaves, List.flatMap_cons, List.append_assoc]

/-- Helper: whenever `A :: rest` has constant pairwise average weight `c` (`∀ C ∈ rest,
avgLinkWeight D A C = c` and `rest.Pairwise (fun X Y => avgLinkWeight D X Y = c)`), merging
left-to-right into `leftCombTrees A rest` is a valid `AgglomTrace (IsMinAvgLinkStep D)`. -/
private theorem agglomTrace_leftComb_const_avg {N : ℕ} (D : SimGraph N) (c : ℚ)
    (A : Dendrogram (Fin N)) (rest : List (Dendrogram (Fin N)))
    (hA : ∀ C ∈ rest, avgLinkWeight D A C = c)
    (hpw : rest.Pairwise (fun X Y => avgLinkWeight D X Y = c)) :
    AgglomTrace (IsMinAvgLinkStep D) (A :: rest) (leftCombTrees A rest) := by
  induction rest generalizing A with
  | nil => exact AgglomTrace.single A
  | cons B tail ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hB, hpw_tail⟩ := hpw
    have hAB : avgLinkWeight D A B = c := hA B List.mem_cons_self
    have hstep : IsMinAvgLinkStep D A B tail := by
      refine ⟨fun C hC => ?_, fun C hC => ?_⟩
      · rw [hAB, hA C (List.mem_cons_of_mem B hC)]
      · rw [hAB, hB C hC]
    have hnext_A : ∀ C ∈ tail, avgLinkWeight D (.node A B) C = c := by
      intro C hC
      have hAC := hA C (List.mem_cons_of_mem B hC)
      have hBC := hB C hC
      have hApos : (0 : ℚ) < A.leaves.length := by exact_mod_cast A.leaves_length_pos
      have hBpos : (0 : ℚ) < B.leaves.length := by exact_mod_cast B.leaves_length_pos
      have hCpos : (0 : ℚ) < C.leaves.length := by exact_mod_cast C.leaves_length_pos
      unfold avgLinkWeight at hAC hBC ⊢
      have hcrossAC : clusterCross D A C = c * ((A.leaves.length : ℚ) * (C.leaves.length : ℚ)) := by
        rw [div_eq_iff (ne_of_gt (mul_pos hApos hCpos))] at hAC; exact hAC
      have hcrossBC : clusterCross D B C = c * ((B.leaves.length : ℚ) * (C.leaves.length : ℚ)) := by
        rw [div_eq_iff (ne_of_gt (mul_pos hBpos hCpos))] at hBC; exact hBC
      rw [clusterCross_node_left, hcrossAC, hcrossBC, Dendrogram.leaves, List.length_append,
        Nat.cast_add]
      have hden : ((A.leaves.length : ℚ) + (B.leaves.length : ℚ)) * (C.leaves.length : ℚ) ≠ 0 :=
        ne_of_gt (mul_pos (add_pos hApos hBpos) hCpos)
      rw [div_eq_iff hden]; ring
    exact AgglomTrace.merge (List.Perm.refl _) hstep (ih (.node A B) hnext_A hpw_tail)

/-- Helper: exact `lcaLeafCount` in `leftCombTrees A rest` for `u` in `A` or earlier cluster
`rest[a]` and `v` in a later cluster `rest[b]`: equals `|A| + ∑_{j ≤ b} |rest[j]|`. -/
private theorem leftCombTrees_lca_earlier_later {N : ℕ}
    (A : Dendrogram (Fin N)) (rest : List (Dendrogram (Fin N)))
    (hnd : (A.leaves ++ rest.flatMap Dendrogram.leaves).Nodup)
    (b : ℕ) (hb : b < rest.length) (u v : Fin N)
    (hu : u ∈ A.leaves ∨ ∃ (a : ℕ) (ha : a < b), u ∈ (rest[a]'(lt_trans ha hb)).leaves)
    (hv : v ∈ (rest[b]'hb).leaves) :
    lcaLeafCount (leftCombTrees A rest) u v =
      A.leaves.length + ((rest.take (b + 1)).flatMap Dendrogram.leaves).length := by
  induction rest generalizing A b with
  | nil => simp at hb
  | cons B tail ih =>
    have hnd_AB : (A.leaves ++ B.leaves).Nodup := by
      rw [List.flatMap_cons, ← List.append_assoc, List.nodup_append] at hnd
      exact hnd.1
    have hnd_next : ((Dendrogram.node A B).leaves ++ tail.flatMap Dendrogram.leaves).Nodup := by
      simpa [Dendrogram.leaves, List.flatMap_cons, List.append_assoc] using hnd
    cases b with
    | zero =>
      -- `u ∈ A.leaves`, `v ∈ B.leaves`, so `lca(node A B, u, v) = |A| + |B|`, and `node A B` sits
      -- inside `leftCombTrees (node A B) tail`, so `lca` is computed inside `node A B`!
      have huA : u ∈ A.leaves := by
        rcases hu with h | ⟨a, ha, _⟩
        · exact h
        · omega
      have hvB : v ∈ B.leaves := hv
      have hdisj_AB : ∀ x ∈ A.leaves, x ∉ B.leaves :=
        fun x hx hr => (List.nodup_append.mp hnd_AB).2.2 x hx x hr rfl
      have hlca_AB : lcaLeafCount (.node A B) u v = A.leaves.length + B.leaves.length := by
        have hnotL : v ∉ A.leaves := fun h => hdisj_AB v h hvB
        have hnotR : u ∉ B.leaves := hdisj_AB u huA
        simp [lcaLeafCount, hnotL, hnotR, Dendrogram.leaves]
      -- In `leftCombTrees X tail`, any pair both in `X` has `lca = lca X`!
      have hlca_in_seed : ∀ (X : Dendrogram (Fin N)) (ts : List (Dendrogram (Fin N))),
          u ∈ X.leaves → v ∈ X.leaves →
          lcaLeafCount (leftCombTrees X ts) u v = lcaLeafCount X u v := by
        intro X ts
        induction ts generalizing X with
        | nil => intro _ _; rfl
        | cons C cs ihs =>
          intro huX hvX
          simp only [leftCombTrees]
          rw [ihs (.node X C) (List.mem_append_left _ huX) (List.mem_append_left _ hvX)]
          simp [lcaLeafCount, huX, hvX]
      simp only [leftCombTrees]
      rw [hlca_in_seed (.node A B) tail (List.mem_append_left _ huA) (List.mem_append_right _ hvB),
        hlca_AB]
      simp [List.take, List.flatMap_cons]
    | succ b' =>
      have hu_next : u ∈ (Dendrogram.node A B).leaves ∨
          ∃ (a : ℕ) (ha : a < b'), u ∈ (tail[a]'(lt_trans ha (by simpa using hb))).leaves := by
        rcases hu with hA | ⟨a, ha, hmem⟩
        · exact Or.inl (List.mem_append_left _ hA)
        · cases a with
          | zero => exact Or.inl (List.mem_append_right _ hmem)
          | succ a' => exact Or.inr ⟨a', by omega, hmem⟩
      simp only [leftCombTrees]
      rw [ih (.node A B) hnd_next b' (by simpa using hb) hu_next hv]
      simp [Dendrogram.leaves, List.take, List.flatMap_cons, Nat.add_assoc]

/-- Helper: clean `Fin` list for group `g < k` of `ckmmDissimTightGraph r k W`: vertices
`g * (r + 1) + s` for `s ∈ Fin (r + 1)`. -/
private def ckmmGroupList (r k : ℕ) (g : Fin k) : List (Fin (k * (r + 1))) :=
  (List.finRange (r + 1)).map fun s =>
    ⟨g.val * (r + 1) + s.val, by
      have h1 : (g.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) g.isLt
      have h2 := s.isLt
      nlinarith⟩

private theorem ckmmGroupList_ne_nil (r k : ℕ) (g : Fin k) : ckmmGroupList r k g ≠ [] := by
  intro h; have := congrArg List.length h; simp [ckmmGroupList] at this

/-- Helper: the `g`-th intra-group comb tree for `ckmmDissimTightGraph r k W`. -/
private def ckmmGroupTree (r k : ℕ) (g : Fin k) : Dendrogram (Fin (k * (r + 1))) :=
  combFinList (ckmmGroupList r k g) (ckmmGroupList_ne_nil r k g)

/-- Helper: sum identity `3 * ∑_{b=1}^{k-1} b * (b + 1) = k^3 - k` in `ℚ`. -/
private theorem sum_range_mul_succ_eq_cube_sub (k : ℕ) :
    3 * (∑ b ∈ Finset.range k, ((b : ℚ) * ((b : ℚ) + 1))) = (k : ℚ) ^ 3 - (k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- Helper: sum identity `2 * ∑_{a=0}^{k-1} (k - 1 - a) = k * (k - 1)` and core-peeling cost sum. -/
private theorem sum_core_peeling_eq (r k : ℕ) :
    6 * (∑ a ∈ Finset.range k,
      ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ))) =
    (k : ℚ) * ((k : ℚ) - 1) * (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1)) := by
  have hterm : ∀ a ∈ Finset.range k,
      ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ)) =
      ((k : ℚ) * (r : ℚ)) * ((k - 1 - a : ℕ) : ℚ) +
        ((k - 1 - a : ℕ) : ℚ) * (((k - 1 - a : ℕ) : ℚ) + 1) := by
    intro a ha
    have hak : a < k := Finset.mem_range.mp ha
    have hka : k - a = (k - 1 - a) + 1 := by omega
    rw [hka, Nat.cast_add, Nat.cast_one]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Reindex `b = k - 1 - a` via `Finset.sum_range_reflect`
  have hrev1 : (∑ a ∈ Finset.range k, ((k - 1 - a : ℕ) : ℚ)) =
      ∑ b ∈ Finset.range k, (b : ℚ) :=
    Finset.sum_range_reflect (fun b : ℕ => (b : ℚ)) k
  have hrev2 : (∑ a ∈ Finset.range k, ((k - 1 - a : ℕ) : ℚ) * (((k - 1 - a : ℕ) : ℚ) + 1)) =
      ∑ b ∈ Finset.range k, (b : ℚ) * ((b : ℚ) + 1) :=
    Finset.sum_range_reflect (fun b : ℕ => (b : ℚ) * ((b : ℚ) + 1)) k
  have hsum1 : 2 * (∑ b ∈ Finset.range k, (b : ℚ)) = (k : ℚ) * ((k : ℚ) - 1) := by
    have hall : ∀ m : ℕ, 2 * (∑ b ∈ Finset.range m, (b : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ]; push_cast; linarith
    exact hall k
  have hsum2 := sum_range_mul_succ_eq_cube_sub k
  rw [hrev1, hrev2]
  have h1' : (∑ b ∈ Finset.range k, (b : ℚ)) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by linarith
  have h2' : (∑ b ∈ Finset.range k, (b : ℚ) * ((b : ℚ) + 1)) = ((k : ℚ) ^ 3 - (k : ℚ)) / 3 := by
    linarith
  rw [h1', h2']; ring

/-- **Explicit Min-Average-Linkage vs. Core-Peeling Evaluation on `ckmmDissimTightGraph r k W`:**
For every `r ≥ 1`, `k ≥ 2`, `W ≥ 1`, on `D = ckmmDissimTightGraph r k W`:
1. There exists a valid Min-Average-Linkage tree `T_AL` (`IsMinAvgLinkTree D T_AL`) with EXACT
   dissimilarity cost `3 * simCost D T_AL = (r + 1) * (k^3 - k) * (W + r^2 + 2 * r)`;
2. There exists a valid core-peeling tree `T_star` (`IsValidDendrogram T_star`) with
   `6 * simCost D T_star ≥ W * k * (k - 1) * (3 * k * r + 2 * (k + 1))`! -/
theorem ckmmDissimTightGraph_al_vs_star (r k W : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) (_hW : 1 ≤ W) :
    let D := ckmmDissimTightGraph r k W
    ∃ T_AL T_star : Dendrogram (Fin (k * (r + 1))),
      IsMinAvgLinkTree D T_AL ∧
      IsValidDendrogram T_star ∧
      3 * simCost D T_AL =
        ((r : ℚ) + 1) * ((k : ℚ) ^ 3 - (k : ℚ)) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) ∧
      (W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) * (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1)) ≤
        6 * simCost D T_star := by
  intro D
  have hk0 : 0 < k := by omega
  let groups : List (Dendrogram (Fin (k * (r + 1)))) :=
    (List.finRange k).map (ckmmGroupTree r k)
  have hgroups_ne : groups ≠ [] := by
    intro h; have := congrArg List.length h; simp [groups] at this; omega
  let G0 : Dendrogram (Fin (k * (r + 1))) := ckmmGroupTree r k ⟨0, hk0⟩
  let Gtail : List (Dendrogram (Fin (k * (r + 1)))) :=
    ((List.finRange k).tail).map (ckmmGroupTree r k)
  have hgroups_eq : groups = G0 :: Gtail := by
    have hfr : List.finRange k = ⟨0, hk0⟩ :: (List.finRange k).tail := by
      cases k with
      | zero => omega
      | succ k' => simp [List.finRange_succ]
    unfold groups G0 Gtail
    conv_lhs => rw [hfr]
    rfl
  let T_AL : Dendrogram (Fin (k * (r + 1))) := leftCombTrees G0 Gtail
  -- Helper: group membership & properties
  have hgrp_leaves : ∀ g : Fin k, (ckmmGroupTree r k g).leaves = ckmmGroupList r k g :=
    fun g => combFinList_leaves _ _
  have hgrp_len : ∀ g : Fin k, (ckmmGroupTree r k g).leaves.length = r + 1 := by
    intro g; rw [hgrp_leaves]; simp [ckmmGroupList]
  have hgrp_div : ∀ (g : Fin k) (x : Fin (k * (r + 1))),
      x ∈ (ckmmGroupTree r k g).leaves ↔ x.val / (r + 1) = g.val := by
    intro g x
    rw [hgrp_leaves]; unfold ckmmGroupList; simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      dsimp
      have hs := s.isLt
      have hdiv : (g.val * (r + 1) + s.val) / (r + 1) = g.val + s.val / (r + 1) := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos r)]
      rw [hdiv, Nat.div_eq_of_lt hs, add_zero]
    · intro hdiv
      refine ⟨⟨x.val % (r + 1), Nat.mod_lt x.val (Nat.succ_pos r)⟩, Fin.ext ?_⟩
      dsimp
      have := Nat.div_add_mod x.val (r + 1)
      rw [hdiv] at this
      linarith
  have hgrp_nd : ∀ g : Fin k, (ckmmGroupTree r k g).leaves.Nodup := by
    intro g; rw [hgrp_leaves]; unfold ckmmGroupList
    exact (List.nodup_finRange (r + 1)).map fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hflat_perm : (groups.flatMap Dendrogram.leaves).Perm (List.finRange (k * (r + 1))) := by
    have hnd_flat : (groups.flatMap Dendrogram.leaves).Nodup := by
      unfold groups
      rw [List.flatMap_map]
      refine List.nodup_flatMap.mpr ⟨fun g _ => hgrp_nd g, ?_⟩
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange k)
      intro g₁ g₂ _ _ hne x hx1 hx2
      have h1 := (hgrp_div g₁ x).mp hx1
      have h2 := (hgrp_div g₂ x).mp hx2
      exact hne (Fin.ext (h1.symm.trans h2))
    have hmem_flat : ∀ x : Fin (k * (r + 1)), x ∈ groups.flatMap Dendrogram.leaves := by
      intro x
      have hxdiv : x.val / (r + 1) < k := by
        have hx := x.isLt
        exact Nat.div_lt_of_lt_mul (by nlinarith)
      refine List.mem_flatMap.mpr ⟨ckmmGroupTree r k ⟨x.val / (r + 1), hxdiv⟩,
        List.mem_map.mpr ⟨⟨x.val / (r + 1), hxdiv⟩, List.mem_finRange _, rfl⟩,
        (hgrp_div _ x).mpr rfl⟩
    exact (List.perm_ext_iff_of_nodup hnd_flat (List.nodup_finRange _)).mpr
      (fun x => ⟨fun _ => List.mem_finRange x, fun _ => hmem_flat x⟩)
  -- Cross weight between ANY two distinct groups `g₁ ≠ g₂` is `W + r^2 + 2*r`!
  have hcross_grp : ∀ g₁ g₂ : Fin k, g₁ ≠ g₂ →
      clusterCross D (ckmmGroupTree r k g₁) (ckmmGroupTree r k g₂) =
        (W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ) := by
    intro g₁ g₂ hne
    unfold clusterCross
    rw [hgrp_leaves, hgrp_leaves]
    unfold ckmmGroupList
    rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange (r + 1))]
    have hto : (List.finRange (r + 1)).toFinset = Finset.univ := by
      ext s; simp
    rw [hto]
    have hinner : ∀ s₁ : Fin (r + 1),
        ((List.finRange (r + 1)).map fun s₂ =>
            D.w ⟨g₁.val * (r + 1) + s₁.val, by
                have h1 : (g₁.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) g₁.isLt
                have := s₁.isLt; nlinarith⟩
              ⟨g₂.val * (r + 1) + s₂.val, by
                have h1 : (g₂.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) g₂.isLt
                have := s₂.isLt; nlinarith⟩).sum =
        if s₁.val = 0 then (W : ℚ) + (r : ℚ) else (r : ℚ) + 1 := by
      intro s₁
      rw [← List.sum_toFinset _ (List.nodup_finRange (r + 1)), hto]
      have hpt : ∀ s₂ : Fin (r + 1),
          D.w ⟨g₁.val * (r + 1) + s₁.val, by
                have h1 : (g₁.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) g₁.isLt
                have := s₁.isLt; nlinarith⟩
              ⟨g₂.val * (r + 1) + s₂.val, by
                have h1 : (g₂.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) g₂.isLt
                have := s₂.isLt; nlinarith⟩ =
          if s₁.val = 0 ∧ s₂.val = 0 then (W : ℚ) else 1 := by
        intro s₂
        have hd1 : (g₁.val * (r + 1) + s₁.val) / (r + 1) = g₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt s₁.isLt, add_zero]
        have hd2 : (g₂.val * (r + 1) + s₂.val) / (r + 1) = g₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt s₂.isLt, add_zero]
        have hm1 : (g₁.val * (r + 1) + s₁.val) % (r + 1) = s₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s₁.isLt]
        have hm2 : (g₂.val * (r + 1) + s₂.val) % (r + 1) = s₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s₂.isLt]
        have hgne : g₁.val ≠ g₂.val := fun h => hne (Fin.ext h)
        unfold D ckmmDissimTightGraph
        dsimp only
        rw [hd1, hd2, hm1, hm2]
        simp only [hgne, ↓reduceIte]
      have hsum_s2 : (∑ s₂ : Fin (r + 1), if s₁.val = 0 ∧ s₂.val = 0 then (W : ℚ) else 1) =
          if s₁.val = 0 then (W : ℚ) + (r : ℚ) else (r : ℚ) + 1 := by
        rw [Fin.sum_univ_succ]
        have htail : (∑ s₂ : Fin r, if s₁.val = 0 ∧ s₂.succ.val = 0 then (W : ℚ) else 1) = (r : ℚ) := by
          have h1 : ∀ s₂ : Fin r, (if s₁.val = 0 ∧ s₂.succ.val = 0 then (W : ℚ) else 1) = 1 := by
            intro s₂; simp
          rw [Finset.sum_congr rfl fun s₂ _ => h1 s₂, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [htail]
        by_cases h0 : s₁.val = 0
        · simp [h0]
        · simp [h0]; ring
      rw [Finset.sum_congr rfl fun s₂ _ => hpt s₂, hsum_s2]
    have hsum_s1 : (∑ s₁ : Fin (r + 1), if s₁.val = 0 then (W : ℚ) + (r : ℚ) else (r : ℚ) + 1) =
        (W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte]
      have htail : (∑ s₁ : Fin r, if s₁.succ.val = 0 then (W : ℚ) + (r : ℚ) else (r : ℚ) + 1) =
          (r : ℚ) * ((r : ℚ) + 1) := by
        have h1 : ∀ s₁ : Fin r, (if s₁.succ.val = 0 then (W : ℚ) + (r : ℚ) else (r : ℚ) + 1) =
            (r : ℚ) + 1 := by intro s₁; simp
        rw [Finset.sum_congr rfl fun s₁ _ => h1 s₁, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [htail]; ring
    refine (Finset.sum_congr rfl fun s₁ _ => ?_).trans hsum_s1
    simp only [List.map_map, Function.comp_def]
    exact hinner s₁
  -- Average link weight between ANY two distinct groups is constant `c = (W + r^2 + 2r) / (r + 1)^2`
  let c : ℚ := ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) / (((r : ℚ) + 1) * ((r : ℚ) + 1))
  have havg_grp : ∀ g₁ g₂ : Fin k, g₁ ≠ g₂ →
      avgLinkWeight D (ckmmGroupTree r k g₁) (ckmmGroupTree r k g₂) = c := by
    intro g₁ g₂ hne
    unfold avgLinkWeight
    rw [hcross_grp g₁ g₂ hne, hgrp_len g₁, hgrp_len g₂, Nat.cast_add, Nat.cast_one]
  -- Phase 2 trace: `AgglomTrace (IsMinAvgLinkStep D) groups T_AL`
  have htrace_p2 : AgglomTrace (IsMinAvgLinkStep D) groups T_AL := by
    rw [hgroups_eq]
    have hA : ∀ C ∈ Gtail, avgLinkWeight D G0 C = c := by
      intro C hC
      rcases List.mem_map.mp hC with ⟨g, hg, rfl⟩
      have hne : (⟨0, hk0⟩ : Fin k) ≠ g := by
        have hnd := List.nodup_finRange k
        have hfr : List.finRange k = ⟨0, hk0⟩ :: (List.finRange k).tail := by
          cases k with | zero => omega | succ k' => simp [List.finRange_succ]
        rw [hfr, List.nodup_cons] at hnd
        exact fun h => hnd.1 (h ▸ hg)
      exact havg_grp _ _ hne
    have hpw : Gtail.Pairwise (fun X Y => avgLinkWeight D X Y = c) := by
      unfold Gtail
      rw [List.pairwise_map]
      have hnd_tail : (List.finRange k).tail.Nodup := by
        have hnd := List.nodup_finRange k
        have hfr : List.finRange k = ⟨0, hk0⟩ :: (List.finRange k).tail := by
          cases k with | zero => omega | succ k' => simp [List.finRange_succ]
        rw [hfr, List.nodup_cons] at hnd
        exact hnd.2
      exact List.Pairwise.imp (fun {a b} h => havg_grp a b h) hnd_tail
    exact agglomTrace_leftComb_const_avg D c G0 Gtail hA hpw
  -- Phase 1 trace: lift `groups` back to `singletonForest (k * (r + 1))` by merging each zero-weight group
  have htrace_all : IsMinAvgLinkTree D T_AL := by
    have hphase1 : ∀ (gs : List (Fin k)) (acc : List (Dendrogram (Fin (k * (r + 1))))),
        AgglomTrace (IsMinAvgLinkStep D) (gs.map (ckmmGroupTree r k) ++ acc) T_AL →
        AgglomTrace (IsMinAvgLinkStep D)
          ((gs.flatMap (ckmmGroupList r k)).map Dendrogram.leaf ++ acc) T_AL := by
      intro gs
      induction gs with
      | nil => intro acc h; exact h
      | cons g rest ih =>
        intro acc h
        simp only [List.map_cons, List.cons_append, List.flatMap_cons, List.map_append,
          List.append_assoc] at h ⊢
        have hzero_g : ∀ u ∈ ckmmGroupList r k g, ∀ v ∈ ckmmGroupList r k g, D.w u v = 0 := by
          intro u hu v hv
          have hu' : u.val / (r + 1) = g.val := (hgrp_div g u).mp (by rw [hgrp_leaves]; exact hu)
          have hv' : v.val / (r + 1) = g.val := (hgrp_div g v).mp (by rw [hgrp_leaves]; exact hv)
          unfold D ckmmDissimTightGraph; dsimp only; rw [hu', hv']; simp
        have hstep1 := agglomTrace_merge_zero_group D (ckmmGroupList r k g) (ckmmGroupList_ne_nil r k g)
          hzero_g (rest.map (ckmmGroupTree r k) ++ acc) T_AL h
        -- Swap `ckmmGroupList g` after `rest` to apply `ih`
        have hperm1 : ((ckmmGroupList r k g).map Dendrogram.leaf ++
            ((rest.flatMap (ckmmGroupList r k)).map Dendrogram.leaf ++ acc)).Perm
            ((rest.flatMap (ckmmGroupList r k)).map Dendrogram.leaf ++
              ((ckmmGroupList r k g).map Dendrogram.leaf ++ acc)) := by
          rw [← List.append_assoc]
          exact List.perm_append_comm.append_right acc |>.trans (by simp [List.append_assoc])
        have hperm2 : (rest.map (ckmmGroupTree r k) ++
            ((ckmmGroupList r k g).map Dendrogram.leaf ++ acc)).Perm
            ((ckmmGroupList r k g).map Dendrogram.leaf ++
              (rest.map (ckmmGroupTree r k) ++ acc)) := by
          rw [← List.append_assoc]
          exact (List.perm_append_comm.append_right acc).trans (by simp [List.append_assoc])
        have hstep1' := agglomTrace_perm hperm2 hstep1
        have hrec := ih ((ckmmGroupList r k g).map Dendrogram.leaf ++ acc) hstep1'
        exact agglomTrace_perm hperm1 hrec
    have h0 := hphase1 (List.finRange k) [] (by simpa [groups] using htrace_p2)
    simp only [List.append_nil] at h0
    have hperm_sf : (singletonForest (k * (r + 1))).Perm
        (((List.finRange k).flatMap (ckmmGroupList r k)).map Dendrogram.leaf) := by
      unfold singletonForest
      have heq_fl : (List.finRange k).flatMap (ckmmGroupList r k) =
          groups.flatMap Dendrogram.leaves := by
        unfold groups; rw [List.flatMap_map]
        exact List.flatMap_congr fun g _ => (hgrp_leaves g).symm
      rw [heq_fl]
      exact hflat_perm.symm.map Dendrogram.leaf
    exact agglomTrace_perm hperm_sf h0
  -- Compute EXACT `3 * simCost D T_AL`
  have hAL_cost : 3 * simCost D T_AL =
      ((r : ℚ) + 1) * ((k : ℚ) ^ 3 - (k : ℚ)) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) := by
    have hnd_groups : (G0.leaves ++ Gtail.flatMap Dendrogram.leaves).Nodup := by
      have : G0.leaves ++ Gtail.flatMap Dendrogram.leaves = groups.flatMap Dendrogram.leaves := by
        rw [hgroups_eq, List.flatMap_cons]
      rw [this]
      exact hflat_perm.nodup_iff.mpr (List.nodup_finRange _)
    -- For `i ∈ group a` and `j ∈ group b` with `a < b`, `lcaLeafCount T_AL i j = (b + 1) * (r + 1)`
    have hlca_ab : ∀ (a b : Fin k), a.val < b.val →
        ∀ i j : Fin (k * (r + 1)), i.val / (r + 1) = a.val → j.val / (r + 1) = b.val →
        lcaLeafCount T_AL i j = (b.val + 1) * (r + 1) := by
      intro a b hab i j hi hj
      have hb_pos : 0 < b.val := by omega
      have hb_lt : b.val - 1 < Gtail.length := by
        simp [Gtail]; omega
      have hGtail_get : ∀ t (ht : t < Gtail.length),
          Gtail[t]'ht = ckmmGroupTree r k ⟨t + 1, by simp [Gtail] at ht; omega⟩ := by
        intro t ht
        let fr := List.finRange k
        let frt := fr.tail
        have ht_frt : t < frt.length := by simpa [Gtail, frt, fr] using ht
        have ht1_fr : t + 1 < fr.length := by simp [fr]; simp [Gtail] at ht; omega
        have htail_get : frt[t]'ht_frt = ⟨t + 1, by simp [Gtail] at ht; omega⟩ := by
          have h1 : fr[t + 1]'ht1_fr = ⟨t + 1, by simp [Gtail] at ht; omega⟩ :=
            List.getElem_finRange _
          rw [← h1]
          cases k with
          | zero => omega
          | succ k' => simp [frt, fr, List.finRange_succ]
        simp only [Gtail, List.getElem_map]
        exact congrArg (ckmmGroupTree r k) htail_get
      have hv : j ∈ (Gtail[b.val - 1]'hb_lt).leaves := by
        rw [hGtail_get, hgrp_div]
        simpa [Nat.sub_add_cancel hb_pos] using hj
      have hu : i ∈ G0.leaves ∨ ∃ (t : ℕ) (ht : t < b.val - 1),
          i ∈ (Gtail[t]'(lt_trans ht hb_lt)).leaves := by
        by_cases ha0 : a.val = 0
        · left; rw [hgrp_div]; exact hi.trans ha0
        · right; refine ⟨a.val - 1, by omega, ?_⟩
          rw [hGtail_get, hgrp_div]
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ a.val)] using hi
      have hlca := leftCombTrees_lca_earlier_later G0 Gtail hnd_groups (b.val - 1) hb_lt i j hu hv
      have htake_len : ((Gtail.take b.val).flatMap Dendrogram.leaves).length = b.val * (r + 1) := by
        have hflat_c : ∀ L : List (Dendrogram (Fin (k * (r + 1)))),
            (∀ C ∈ L, C.leaves.length = r + 1) →
            (L.flatMap Dendrogram.leaves).length = L.length * (r + 1) := by
          intro L hL; induction L with
          | nil => simp
          | cons X Xs ihL =>
            rw [List.flatMap_cons, List.length_append, hL X List.mem_cons_self,
              ihL (fun Y hY => hL Y (List.mem_cons_of_mem X hY)), List.length_cons]
            ring
        rw [hflat_c (Gtail.take b.val) (fun C hC => by
          have hmem := List.mem_of_mem_take hC
          rcases List.mem_map.mp hmem with ⟨g, _, rfl⟩
          exact hgrp_len g)]
        rw [List.length_take, Nat.min_eq_left (by simp [Gtail]; omega)]
      rw [hlca, Nat.sub_add_cancel hb_pos, htake_len, hgrp_len ⟨0, hk0⟩]
      ring
    -- Group the double sum of `simCost D T_AL` by `(a, b) : Fin k × Fin k`
    have hgroup_sum : ∀ f : Fin (k * (r + 1)) → ℚ,
        (∑ x : Fin (k * (r + 1)), f x) =
          ∑ a : Fin k, ((ckmmGroupList r k a).map f).sum := by
      intro f
      have h1 : (∑ x : Fin (k * (r + 1)), f x) =
          ((groups.flatMap Dendrogram.leaves).map f).sum := by
        have hto : (List.finRange (k * (r + 1))).toFinset = Finset.univ := by
          ext x; simp
        rw [← hto, List.sum_toFinset _ (List.nodup_finRange _), (hflat_perm.map f).sum_eq]
      rw [h1]
      have h2 : ((groups.flatMap Dendrogram.leaves).map f).sum =
          (groups.map fun C => (C.leaves.map f).sum).sum := by
        clear hflat_perm hnd_groups htrace_all htrace_p2
        induction groups with
        | nil => simp
        | cons C cs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [h2]
      unfold groups
      rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange k)]
      have hto_k : (List.finRange k).toFinset = Finset.univ := by ext a; simp
      rw [hto_k]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hgrp_leaves]
    unfold simCost
    rw [hgroup_sum]
    have hinner_ab : ∀ a : Fin k,
        ((ckmmGroupList r k a).map fun i =>
          ∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum =
        ∑ b : Fin k, if a = b then 0 else
          (((max a.val b.val + 1) * (r + 1) : ℕ) : ℚ) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) := by
      intro a
      have hswap_ab : ((ckmmGroupList r k a).map fun i =>
          ∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum =
          ∑ b : Fin k, ((ckmmGroupList r k a).map fun i =>
            ((ckmmGroupList r k b).map fun j => D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum).sum := by
        have h1 : ∀ i, (∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_AL i j : ℚ)) =
            ∑ b : Fin k, ((ckmmGroupList r k b).map fun j =>
              D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum := fun i => hgroup_sum _
        simp_rw [h1]
        rw [← List.sum_toFinset _ (by rw [← hgrp_leaves]; exact hgrp_nd a), Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [List.sum_toFinset _ (by rw [← hgrp_leaves]; exact hgrp_nd a)]
      rw [hswap_ab]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have hzero : ∀ i ∈ ckmmGroupList r k a,
            ((ckmmGroupList r k a).map fun j => D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum = 0 := by
          intro i hi
          have hi' := (hgrp_div a i).mp (by rw [hgrp_leaves]; exact hi)
          have hm : ((ckmmGroupList r k a).map fun j => D.w i j * (lcaLeafCount T_AL i j : ℚ)) =
              (ckmmGroupList r k a).map fun _ => (0 : ℚ) :=
            List.map_congr_left fun j hj => by
              have hj' := (hgrp_div a j).mp (by rw [hgrp_leaves]; exact hj)
              unfold D ckmmDissimTightGraph; dsimp only; rw [hi', hj']; simp
          rw [hm]; clear hm
          exact List.sum_eq_zero fun _ hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
        have hm2 := List.map_congr_left hzero
        rw [hm2]; clear hm2
        exact List.sum_eq_zero fun _ hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl
      · simp only [hab, ↓reduceIte]
        have hlca_const : ∀ i ∈ ckmmGroupList r k a, ∀ j ∈ ckmmGroupList r k b,
            lcaLeafCount T_AL i j = (max a.val b.val + 1) * (r + 1) := by
          intro i hi j hj
          have hi' := (hgrp_div a i).mp (by rw [hgrp_leaves]; exact hi)
          have hj' := (hgrp_div b j).mp (by rw [hgrp_leaves]; exact hj)
          have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · rw [Nat.max_eq_right (le_of_lt hlt)]; exact hlca_ab a b hlt i j hi' hj'
          · rw [Nat.max_eq_left (le_of_lt hgt), lcaLeafCount_comm]
            exact hlca_ab b a hgt j i hj' hi'
        have hpull : ∀ (L₁ L₂ : List (Fin (k * (r + 1)))) (m : ℚ),
            (L₁.map fun i => (L₂.map fun j => D.w i j * m).sum).sum =
            m * (L₁.map fun i => (L₂.map fun j => D.w i j).sum).sum := by
          intro L₁ L₂ m; induction L₁ with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            have h2 : (L₂.map fun j => D.w x j * m).sum = m * (L₂.map fun j => D.w x j).sum := by
              clear ih; induction L₂ with
              | nil => simp
              | cons y ys ihy => simp [ihy]; ring
            rw [h2]; ring
        have hcongr :
            ((ckmmGroupList r k a).map fun i =>
              ((ckmmGroupList r k b).map fun j => D.w i j * (lcaLeafCount T_AL i j : ℚ)).sum).sum =
            ((ckmmGroupList r k a).map fun i =>
              ((ckmmGroupList r k b).map fun j =>
                D.w i j * (((max a.val b.val + 1) * (r + 1) : ℕ) : ℚ)).sum).sum :=
          congrArg List.sum (List.map_congr_left fun i hi =>
            congrArg List.sum (List.map_congr_left fun j hj => by
              rw [hlca_const i hi j hj]))
        rw [hcongr, hpull]
        have hcr := hcross_grp a b hab
        unfold clusterCross at hcr
        rw [hgrp_leaves, hgrp_leaves] at hcr
        rw [hcr]
    rw [Finset.sum_congr rfl fun a _ => hinner_ab a]
    -- Factor out `(r + 1) * (W + r^2 + 2r)` and compute `∑_{a ≠ b} (max a b + 1) = 2 * (k^3 - k) / 3`
    have hmax_sum : (∑ a : Fin k, ∑ b : Fin k,
        if a = b then (0 : ℚ) else (((max a.val b.val + 1) * (r + 1) : ℕ) : ℚ) *
          ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ))) =
        ((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) *
          (∑ a : Fin k, ∑ b : Fin k, if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> [ring; (push_cast; ring)]
    rw [hmax_sum]
    have hsum_max_eq : 3 * (∑ a : Fin k, ∑ b : Fin k,
        if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1)) = 2 * ((k : ℚ) ^ 3 - (k : ℚ)) := by
      have hsplit : (∑ a : Fin k, ∑ b : Fin k,
          if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1)) =
          2 * ∑ b : Fin k, (b.val : ℚ) * ((b.val : ℚ) + 1) := by
        have hlt_gt : (∑ a : Fin k, ∑ b : Fin k,
            if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1)) =
            (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then ((b.val : ℚ) + 1) else 0) +
            (∑ a : Fin k, ∑ b : Fin k, if b.val < a.val then ((a.val : ℚ) + 1) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp
          · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hnot : ¬(b.val < a.val) := by omega
              simp [hab, hlt, hnot]; exact le_of_lt hlt
            · have hnot : ¬(a.val < b.val) := by omega
              simp [hab, hgt, hnot]; exact le_of_lt hgt
        have hsym : (∑ a : Fin k, ∑ b : Fin k, if b.val < a.val then ((a.val : ℚ) + 1) else 0) =
            ∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then ((b.val : ℚ) + 1) else 0 := by
          rw [Finset.sum_comm]
        have h1 : (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then ((b.val : ℚ) + 1) else 0) =
            ∑ b : Fin k, (b.val : ℚ) * ((b.val : ℚ) + 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter fun a : Fin k => a.val < b.val).card = b.val := by
            have heq : (Finset.univ.filter fun a : Fin k => a.val < b.val).image Fin.val =
                Finset.range b.val := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx; exact ⟨⟨x, lt_trans hx b.isLt⟩, hx, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
          exact_mod_cast hcard
        rw [hlt_gt, hsym, h1]; ring
      rw [hsplit]
      have hfin : (∑ b : Fin k, (b.val : ℚ) * ((b.val : ℚ) + 1)) =
          ∑ b ∈ Finset.range k, (b : ℚ) * ((b : ℚ) + 1) := by
        rw [← Finset.sum_range fun b => (b : ℚ) * ((b : ℚ) + 1)]
      rw [hfin]
      linarith [sum_range_mul_succ_eq_cube_sub k]
    have hmul : 3 * ((1 / 2 : ℚ) * (((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) *
        (∑ a : Fin k, ∑ b : Fin k, if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1)))) =
        (1 / 2 : ℚ) * (((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)) *
          (3 * ∑ a : Fin k, ∑ b : Fin k, if a = b then (0 : ℚ) else ((max a.val b.val : ℚ) + 1))) := by
      ring
    rw [hmul, hsum_max_eq]; ring
  -- Build `T_star`: peel off the `k` cores `a * (r + 1)` one by one above all `k * r` satellites!
  let cores : List (Fin (k * (r + 1))) :=
    (List.finRange k).map fun a =>
      ⟨a.val * (r + 1), by
        have h1 : (a.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) a.isLt
        nlinarith⟩
  let sats : List (Fin (k * (r + 1))) :=
    (List.finRange (k * (r + 1))).filter (fun x => x.val % (r + 1) ≠ 0)
  have hsats_ne : sats ≠ [] := by
    have hmem : (⟨1, by nlinarith⟩ : Fin (k * (r + 1))) ∈ sats := by
      unfold sats
      refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
      dsimp only
      have h1 : 1 % (r + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    intro h; rw [h] at hmem; cases hmem
  let satTree : Dendrogram (Fin (k * (r + 1))) := combFinList sats hsats_ne
  let starList : List (Dendrogram (Fin (k * (r + 1)))) :=
    cores.map Dendrogram.leaf ++ [satTree]
  have hstar_ne : starList ≠ [] := by simp [starList]
  let T_star : Dendrogram (Fin (k * (r + 1))) := combTrees starList hstar_ne
  have hstar_leaves : T_star.leaves = cores ++ sats := by
    rw [combTrees_leaves]
    unfold starList
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_singleton, combFinList_leaves]
    have hmap_id : ∀ L : List (Fin (k * (r + 1))),
        L.flatMap (fun x => (Dendrogram.leaf x).leaves) = L := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => rw [List.flatMap_cons, ih]; rfl
    rw [hmap_id cores]
  have hcores_mem : ∀ x : Fin (k * (r + 1)), x ∈ cores ↔ x.val % (r + 1) = 0 := by
    intro x; unfold cores; simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨a, rfl⟩; dsimp; exact Nat.mul_mod_left a.val (r + 1)
    · intro hmod
      have hd : x.val / (r + 1) < k := by
        have hx := x.isLt
        exact Nat.div_lt_of_lt_mul (by nlinarith)
      refine ⟨⟨x.val / (r + 1), hd⟩, Fin.ext ?_⟩
      dsimp
      have hdm := Nat.div_add_mod x.val (r + 1)
      rw [hmod, add_zero, Nat.mul_comm] at hdm
      exact hdm
  have hsats_mem : ∀ x : Fin (k * (r + 1)), x ∈ sats ↔ x.val % (r + 1) ≠ 0 := by
    intro x; unfold sats; simp [List.mem_filter]
  have hstar_valid : IsValidDendrogram T_star := by
    refine ⟨?_, ?_⟩
    · rw [hstar_leaves, List.nodup_append]
      refine ⟨(List.nodup_finRange k).map fun a b h =>
          Fin.ext (by have := congrArg Fin.val h; dsimp at this; nlinarith),
        (List.nodup_finRange _).filter _, fun a ha b hb hab => by
          subst hab
          exact (hsats_mem a).mp hb ((hcores_mem a).mp ha)⟩
    · intro x
      rw [hstar_leaves, List.mem_append, hcores_mem, hsats_mem]
      exact em _
  have hsats_len : sats.length = k * r := by
    have htot := hstar_valid.length_eq
    rw [hstar_leaves, List.length_append] at htot
    have hclen : cores.length = k := by simp [cores]
    rw [hclen] at htot
    have : k * (r + 1) = k + k * r := by ring
    omega
  -- Lower bound `simCost D T_star` by summing ONLY over core-to-core pairs `(c_a, c_b)` (`a ≠ b`)
  have hstar_lb : (W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) * (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1)) ≤
      6 * simCost D T_star := by
    let coreEmb : Fin k → Fin (k * (r + 1)) := fun a =>
      ⟨a.val * (r + 1), by
        have h1 : (a.val + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) a.isLt
        nlinarith⟩
    have hcoreEmb_inj : Function.Injective coreEmb := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [coreEmb] at this; nlinarith)
    have hlca_cores : ∀ a b : Fin k, a.val < b.val →
        lcaLeafCount T_star (coreEmb a) (coreEmb b) = k * r + (k - a.val) := by
      intro a b hab
      have hnd_s : (starList.flatMap Dendrogram.leaves).Nodup := by
        rw [← combTrees_leaves starList hstar_ne]; exact hstar_valid.1
      have hlen_s : starList.length = k + 1 := by simp [starList, cores]
      have hb_lt : b.val < starList.length := by rw [hlen_s]; omega
      have ha_lt : a.val < starList.length := lt_trans hab hb_lt
      have hget_c : ∀ t : Fin k, starList[t.val]'(by rw [hlen_s]; omega) = .leaf (coreEmb t) := by
        intro t
        have hlt_c : t.val < (cores.map Dendrogram.leaf).length := by simp [cores]
        unfold starList
        rw [List.getElem_append_left hlt_c, List.getElem_map]
        simp [cores, coreEmb]
      have hu : coreEmb a ∈ (starList[a.val]'ha_lt).leaves := by
        rw [hget_c a]; simp [Dendrogram.leaves]
      have hv : coreEmb b ∈ (starList[b.val]'hb_lt).leaves := by
        rw [hget_c b]; simp [Dendrogram.leaves]
      have hlca := combTrees_lca_cross starList hstar_ne hnd_s a.val b.val hab hb_lt
        (coreEmb a) (coreEmb b) hu hv
      have hdrop_len : ((starList.drop a.val).flatMap Dendrogram.leaves).length =
          k * r + (k - a.val) := by
        have hdrop_eq : starList.drop a.val =
            (cores.drop a.val).map Dendrogram.leaf ++ [satTree] := by
          unfold starList
          rw [List.drop_append_of_le_length (by simp [cores]), List.map_drop]
        rw [hdrop_eq, List.flatMap_append, List.length_append, List.flatMap_singleton,
          combFinList_leaves, hsats_len]
        have hflat_leaf : ∀ L : List (Fin (k * (r + 1))),
            ((L.map Dendrogram.leaf).flatMap Dendrogram.leaves).length = L.length := by
          intro L; induction L with | nil => simp | cons x xs ih => simp [Dendrogram.leaves, ih]
        rw [hflat_leaf, List.length_drop, show cores.length = k by simp [cores]]
        omega
      rw [hlca, hdrop_len]
    -- Restrict the double sum of `simCost D T_star` to the image of `coreEmb`
    let Cset : Finset (Fin (k * (r + 1))) := Finset.univ.image coreEmb
    have hsum_ge' : (∑ a : Fin k, ∑ b : Fin k, D.w (coreEmb a) (coreEmb b) *
        (lcaLeafCount T_star (coreEmb a) (coreEmb b) : ℚ)) ≤
        ∑ i : Fin (k * (r + 1)), ∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_star i j : ℚ) := by
      have h1 : (∑ a : Fin k, ∑ b : Fin k, D.w (coreEmb a) (coreEmb b) *
          (lcaLeafCount T_star (coreEmb a) (coreEmb b) : ℚ)) =
          ∑ i ∈ Cset, ∑ j ∈ Cset, D.w i j * (lcaLeafCount T_star i j : ℚ) := by
        rw [Finset.sum_image (fun x _ y _ h => hcoreEmb_inj h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun x _ y _ h => hcoreEmb_inj h)]
      rw [h1]
      calc (∑ i ∈ Cset, ∑ j ∈ Cset, D.w i j * (lcaLeafCount T_star i j : ℚ))
          ≤ ∑ i ∈ Cset, ∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_star i j : ℚ) :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Cset)
                fun j _ _ => mul_nonneg (D.nonneg i j) (by positivity)
        _ ≤ ∑ i : Fin (k * (r + 1)), ∑ j : Fin (k * (r + 1)), D.w i j * (lcaLeafCount T_star i j : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Cset)
              fun i _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (D.nonneg i j) (by positivity)
    -- Evaluate the core-to-core sum exactly
    have hcore_eval : (∑ a : Fin k, ∑ b : Fin k, D.w (coreEmb a) (coreEmb b) *
        (lcaLeafCount T_star (coreEmb a) (coreEmb b) : ℚ)) =
        2 * (W : ℚ) * (∑ a ∈ Finset.range k,
          ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ))) := by
      have hsplit : (∑ a : Fin k, ∑ b : Fin k, D.w (coreEmb a) (coreEmb b) *
          (lcaLeafCount T_star (coreEmb a) (coreEmb b) : ℚ)) =
          (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then
            (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a.val : ℕ) : ℚ)) else 0) +
          (∑ a : Fin k, ∑ b : Fin k, if b.val < a.val then
            (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - b.val : ℕ) : ℚ)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hd_a : (coreEmb a).val / (r + 1) = a.val := by
          dsimp [coreEmb]; exact Nat.mul_div_cancel a.val (Nat.succ_pos r)
        have hd_b : (coreEmb b).val / (r + 1) = b.val := by
          dsimp [coreEmb]; exact Nat.mul_div_cancel b.val (Nat.succ_pos r)
        have hm_a : (coreEmb a).val % (r + 1) = 0 := by
          dsimp [coreEmb]; exact Nat.mul_mod_left a.val (r + 1)
        have hm_b : (coreEmb b).val % (r + 1) = 0 := by
          dsimp [coreEmb]; exact Nat.mul_mod_left b.val (r + 1)
        by_cases hab : a = b
        · subst hab; simp [D.diag_zero]
        · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          have hw_ab : D.w (coreEmb a) (coreEmb b) = (W : ℚ) := by
            unfold D ckmmDissimTightGraph; dsimp only
            rw [hd_a, hd_b, hm_a, hm_b]; simp [hne]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot : ¬(b.val < a.val) := by omega
            rw [hw_ab, hlca_cores a b hlt]
            simp only [hlt, hnot, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_mul]
          · have hnot : ¬(a.val < b.val) := by omega
            rw [hw_ab, lcaLeafCount_comm, hlca_cores b a hgt]
            simp only [hgt, hnot, ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_mul]
      have hsym : (∑ a : Fin k, ∑ b : Fin k, if b.val < a.val then
          (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - b.val : ℕ) : ℚ)) else 0) =
          ∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then
            (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a.val : ℕ) : ℚ)) else 0 := by
        rw [Finset.sum_comm]
      have h1 : (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then
          (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a.val : ℕ) : ℚ)) else 0) =
          (W : ℚ) * ∑ a ∈ Finset.range k,
            ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ)) := by
        rw [Finset.mul_sum]
        have hfin : (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val then
            (W : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a.val : ℕ) : ℚ)) else 0) =
            ∑ a : Fin k, (W : ℚ) * (((k - 1 - a.val : ℕ) : ℚ) *
              (((k : ℚ) * (r : ℚ)) + ((k - a.val : ℕ) : ℚ))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter fun b : Fin k => a.val < b.val).card = k - 1 - a.val := by
            have heq : (Finset.univ.filter fun b : Fin k => a.val < b.val).image Fin.val =
                Finset.Ico (a.val + 1) k := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ico]
              constructor
              · rintro ⟨b, hb, rfl⟩; exact ⟨hb, b.isLt⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]
            omega
          rw [hcard]; ring
        rw [hfin]
        rw [← Finset.sum_range fun a => (W : ℚ) * (((k - 1 - a : ℕ) : ℚ) *
          (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ)))]
      rw [hsplit, hsym, h1]; ring
    unfold simCost
    have h6 := sum_core_peeling_eq r k
    have hmulW : 6 * ((W : ℚ) * ∑ a ∈ Finset.range k,
        ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ))) =
        (W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) * (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1)) := by
      calc 6 * ((W : ℚ) * ∑ a ∈ Finset.range k,
              ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ)))
          = (W : ℚ) * (6 * ∑ a ∈ Finset.range k,
              ((k - 1 - a : ℕ) : ℚ) * (((k : ℚ) * (r : ℚ)) + ((k - a : ℕ) : ℚ))) := by ring
        _ = (W : ℚ) * ((k : ℚ) * ((k : ℚ) - 1) * (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1))) := by
              rw [h6]
        _ = _ := by ring
    linarith
  exact ⟨T_AL, T_star, htrace_all, hstar_valid, hAL_cost, hstar_lb⟩

/-- **`CKMM '19` `0.6800 → 2 / 3` Tightness of Min-Average-Linkage (`doi:10.1145/3321386`):**
1. At `(r, k, W) = (25, 1000, 10^8)`, a valid Min-Average-Linkage tree on `ckmmDissimTightGraph`
   achieves strictly less than `6800 / 10000 = 0.6800` of the valid core-peeling tree `T_star`;
2. For EVERY `ε > 0`, there exists `(r, k, W)` and a valid Min-Average-Linkage tree `T_AL`
   achieving strictly less than `(2 / 3 + ε) * simCost D T_star` (showing the `2 / 3` bound is
   asymptotically tight!). -/
theorem ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic :
    (∃ T_AL T_star : Dendrogram (Fin (1000 * (25 + 1))),
      IsMinAvgLinkTree (ckmmDissimTightGraph 25 1000 (10 ^ 8)) T_AL ∧
      IsValidDendrogram T_star ∧
      0 < simCost (ckmmDissimTightGraph 25 1000 (10 ^ 8)) T_star ∧
      simCost (ckmmDissimTightGraph 25 1000 (10 ^ 8)) T_AL <
        (6800 / 10000 : ℚ) * simCost (ckmmDissimTightGraph 25 1000 (10 ^ 8)) T_star) ∧
    (∀ ε : ℚ, 0 < ε →
      ∃ (r k W : ℕ) (T_AL T_star : Dendrogram (Fin (k * (r + 1)))),
        IsMinAvgLinkTree (ckmmDissimTightGraph r k W) T_AL ∧
        IsValidDendrogram T_star ∧
        0 < simCost (ckmmDissimTightGraph r k W) T_star ∧
        simCost (ckmmDissimTightGraph r k W) T_AL <
          (2 / 3 + ε) * simCost (ckmmDissimTightGraph r k W) T_star) := by
  constructor
  · obtain ⟨T_AL, T_star, hAL, hst, hcostAL, hcostSt⟩ :=
      ckmmDissimTightGraph_al_vs_star 25 1000 (10 ^ 8) (by omega) (by omega) (by norm_num)
    refine ⟨T_AL, T_star, hAL, hst, ?_, ?_⟩
    · norm_num at hcostSt ⊢; linarith
    · norm_num at hcostAL hcostSt ⊢; linarith
  · intro ε hε
    let r : ℕ := max 2 (4 * ε.den)
    let k : ℕ := r
    let W : ℕ := 10 * r ^ 3
    have hr2 : 2 ≤ r := le_max_left 2 _
    have hε_num_pos : (1 : ℚ) ≤ (ε.num : ℚ) := by
      have hpos : 0 < ε.num := Rat.num_pos.mpr hε
      exact_mod_cast (show (1 : ℤ) ≤ ε.num by omega)
    have hε_den_pos : (0 : ℚ) < (ε.den : ℚ) := by exact_mod_cast ε.den_pos
    have hεr : 4 ≤ ε * (r : ℚ) := by
      have hr_ge : (4 * ε.den : ℚ) ≤ (r : ℚ) := by exact_mod_cast le_max_right 2 (4 * ε.den)
      have h1 : ε * (4 * (ε.den : ℚ)) = 4 * (ε.num : ℚ) := by
        calc ε * (4 * (ε.den : ℚ))
            = ((ε.num : ℚ) / (ε.den : ℚ)) * (4 * (ε.den : ℚ)) := by rw [Rat.num_div_den]
          _ = 4 * (ε.num : ℚ) := by field_simp [ne_of_gt hε_den_pos]
      nlinarith
    have hW1 : 1 ≤ W := by
      dsimp [W]
      have hr3 : 1 ≤ r ^ 3 := le_trans (by omega) (nat_le_cube r)
      omega
    obtain ⟨T_AL, T_star, hAL, hst, hcostAL, hcostSt⟩ :=
      ckmmDissimTightGraph_al_vs_star r k W (by omega) hr2 hW1
    have hr_q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr2
    have hkk1_pos : (0 : ℚ) < (r : ℚ) * ((r : ℚ) - 1) := mul_pos (by linarith) (by linarith)
    have hW_pos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW1
    have hst_pos : 0 < simCost (ckmmDissimTightGraph r k W) T_star := by
      have hpos_rhs : (0 : ℚ) < (W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) *
          (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1)) := by
        dsimp [k]
        have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
        positivity
      linarith
    -- Verify `6 * simCost D T_AL < (2 / 3 + ε) * (6 * simCost D T_star)`
    have hcore_ineq : 6 * (((r : ℚ) + 1) * ((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ))) <
        (2 + 3 * ε) * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2) := by
      have hW_eq : (W : ℚ) = 10 * (r : ℚ) ^ 3 := by dsimp [W]; push_cast; ring
      have h1 : 6 * ((r : ℚ) + 1) ^ 2 * ((r : ℚ) ^ 2 + 2 * (r : ℚ)) ≤ 72 * (r : ℚ) ^ 4 := by
        have ha : (r : ℚ) + 1 ≤ 2 * (r : ℚ) := by linarith
        have hb : (r : ℚ) ^ 2 + 2 * (r : ℚ) ≤ 3 * (r : ℚ) ^ 2 := by nlinarith
        have hsq : ((r : ℚ) + 1) ^ 2 ≤ 4 * (r : ℚ) ^ 2 := by nlinarith
        nlinarith
      have h2 : (W : ℚ) * (8 * (r : ℚ) + 2) ≤ 90 * (r : ℚ) ^ 4 := by
        rw [hW_eq]; nlinarith
      have h3 : 360 * (r : ℚ) ^ 4 ≤ 3 * ε * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2) := by
        rw [hW_eq]
        have h3a : 3 * (r : ℚ) ^ 2 ≤ 3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2 := by nlinarith
        have h3b : 360 * (r : ℚ) ^ 4 ≤ 90 * (ε * (r : ℚ)) * (r : ℚ) ^ 4 := by nlinarith
        have h3c : 90 * (ε * (r : ℚ)) * (r : ℚ) ^ 4 = 3 * ε * (10 * (r : ℚ) ^ 3) * (3 * (r : ℚ) ^ 2) := by
          ring
        have h3d : 3 * ε * (10 * (r : ℚ) ^ 3) * (3 * (r : ℚ) ^ 2) ≤
            3 * ε * (10 * (r : ℚ) ^ 3) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2) :=
          mul_le_mul_of_nonneg_left h3a (by positivity)
        linarith
      have hdiff : (2 + 3 * ε) * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2) -
          6 * (((r : ℚ) + 1) * ((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ))) =
          3 * ε * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2) -
            (W : ℚ) * (8 * (r : ℚ) + 2) -
            6 * ((r : ℚ) + 1) ^ 2 * ((r : ℚ) ^ 2 + 2 * (r : ℚ)) := by ring
      nlinarith
    have hmul_k : 6 * (3 * simCost (ckmmDissimTightGraph r k W) T_AL) <
        (2 + 3 * ε) * (6 * simCost (ckmmDissimTightGraph r k W) T_star) := by
      have hAL_fac : 6 * (3 * simCost (ckmmDissimTightGraph r k W) T_AL) =
          (r : ℚ) * ((r : ℚ) - 1) *
            (6 * (((r : ℚ) + 1) * ((r : ℚ) + 1) * ((W : ℚ) + (r : ℚ) ^ 2 + 2 * (r : ℚ)))) := by
        rw [hcostAL]; dsimp [k]; ring
      have hSt_fac : (r : ℚ) * ((r : ℚ) - 1) *
          ((2 + 3 * ε) * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2)) ≤
          (2 + 3 * ε) * (6 * simCost (ckmmDissimTightGraph r k W) T_star) := by
        have h1 : (2 + 3 * ε) * ((W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) *
            (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1))) ≤
            (2 + 3 * ε) * (6 * simCost (ckmmDissimTightGraph r k W) T_star) :=
          mul_le_mul_of_nonneg_left hcostSt (by linarith)
        have h2 : (r : ℚ) * ((r : ℚ) - 1) *
            ((2 + 3 * ε) * (W : ℚ) * (3 * (r : ℚ) ^ 2 + 2 * (r : ℚ) + 2)) =
            (2 + 3 * ε) * ((W : ℚ) * (k : ℚ) * ((k : ℚ) - 1) *
              (3 * (k : ℚ) * (r : ℚ) + 2 * ((k : ℚ) + 1))) := by
          dsimp [k]; ring
        linarith
      have hlt := mul_lt_mul_of_pos_left hcore_ineq hkk1_pos
      linarith
    exact ⟨r, k, W, T_AL, T_star, hAL, hst, hst_pos, by linarith⟩

/-! ## Section 3: `CCN '19` SDP Strict Improvement Over `1/3` & `2/3` Average-Linkage -/

/-- Cut weight of a vertex subset `S : Finset (Fin n)` in `G : SimGraph n`:
`cutWeight G S = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v`. -/
def cutWeight {n : ℕ} (G : SimGraph n) (S : Finset (Fin n)) : ℚ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v

/-- **Balanced-Cut Upper Bound on `OPT` Similarity Revenue (`CCN '19`, Lemma 2.1):**
If every `(1 / 3, 2 / 3)`-balanced cut `U` of `G : SimGraph n` (`n ≥ 2`) has weight at least
`γ * G.totalWeight`, then EVERY valid binary dendrogram `Tstar` satisfies
`simRev G Tstar ≤ (1 - 2 * γ / 3) * (n : ℚ) * G.totalWeight`. -/
theorem ccn19_opt_rev_upper_bound_of_balanced_cut {n : ℕ} (hn : 2 ≤ n) (G : SimGraph n)
    (γ : ℚ)
    (hbal : ∀ U : Finset (Fin n), n ≤ 3 * U.card → 3 * U.card ≤ 2 * n →
      γ * G.totalWeight ≤ cutWeight G U)
    {Tstar : Dendrogram (Fin n)} (hTstar : IsValidDendrogram Tstar) :
    simRev G Tstar ≤ (1 - 2 * γ / 3) * (n : ℚ) * G.totalWeight := by
  have hA2 : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simp [hn]
  obtain ⟨U, _, _, _, hlo, hhi, _, hlca⟩ :=
    exists_balanced_subtree_cut hTstar Finset.univ hA2
  simp only [Finset.card_univ, Fintype.card_fin] at hlo hhi
  have hcut_ge : γ * G.totalWeight ≤ cutWeight G U := hbal U hlo hhi
  -- Every edge `(u, v) ∈ U × Uᶜ` has `3 * lcaLeafCount Tstar u v > 2 * n`, hence
  -- `3 * (n - lca) ≤ n`, while every non-cut edge has `n - lca ≤ n`!
  have hcost_ge : (2 / 3 : ℚ) * (n : ℚ) * cutWeight G U ≤ simCost G Tstar := by
    have hU_compl : Finset.univ \ U = Uᶜ := by ext x; simp
    let S1 : Finset (Fin n × Fin n) := U ×ˢ Uᶜ
    let S2 : Finset (Fin n × Fin n) := Uᶜ ×ˢ U
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_compl.mp (Finset.mem_product.mp hp2).1) (Finset.mem_product.mp hp1).1
    have hsum1 : (2 / 3 : ℚ) * (n : ℚ) * cutWeight G U ≤
        ∑ p ∈ S1, G.w p.1 p.2 * (lcaLeafCount Tstar p.1 p.2 : ℚ) := by
      unfold cutWeight
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hl := hlca u hu v (by rw [hU_compl]; exact hv)
      simp only [Finset.card_univ, Fintype.card_fin] at hl
      have hl_q : (2 / 3 : ℚ) * (n : ℚ) ≤ (lcaLeafCount Tstar u v : ℚ) := by
        have hq : 2 * (n : ℚ) < 3 * (lcaLeafCount Tstar u v : ℚ) := by exact_mod_cast hl
        linarith
      have hw := G.nonneg u v
      nlinarith
    have hsum2 : (2 / 3 : ℚ) * (n : ℚ) * cutWeight G U ≤
        ∑ p ∈ S2, G.w p.1 p.2 * (lcaLeafCount Tstar p.1 p.2 : ℚ) := by
      have hrev : (∑ p ∈ S2, G.w p.1 p.2 * (lcaLeafCount Tstar p.1 p.2 : ℚ)) =
          ∑ p ∈ S1, G.w p.1 p.2 * (lcaLeafCount Tstar p.1 p.2 : ℚ) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [G.symm v u, lcaLeafCount_comm]
      rw [hrev]; exact hsum1
    have htot : (∑ p ∈ S1 ∪ S2, G.w p.1 p.2 * (lcaLeafCount Tstar p.1 p.2 : ℚ)) ≤
        ∑ i : Fin n, ∑ j : Fin n, G.w i j * (lcaLeafCount Tstar i j : ℚ) := by
      rw [← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => mul_nonneg (G.nonneg p.1 p.2) (by positivity)
    rw [Finset.sum_union hdisj] at htot
    unfold simCost
    linarith
  have hdual := simCost_add_simRev_eq G Tstar
  have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcut_ge (show (0 : ℚ) ≤ (2 / 3 : ℚ) * (n : ℚ) by positivity)
  linarith

/-- Helper: given any proper nonempty bipartition `(S, Sᶜ)` of `Fin n`, placing a `1 / 3`-revenue
tree on `S` and a `1 / 3`-revenue tree on `Sᶜ` under a shared root produces a valid binary
dendrogram `T_cut` whose similarity revenue is at least
`((n + 2 * min |S| |Sᶜ| - 2) / 3) * (G.totalWeight - cutWeight G S)`. -/
theorem ccn19_root_cut_tree_revenue_ge {n : ℕ} (G : SimGraph n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) (c : ℚ)
    (hcS : c * (n : ℚ) ≤ (S.card : ℚ)) (hcSc : c * (n : ℚ) ≤ (Sᶜ.card : ℚ)) :
    ∃ T_cut : Dendrogram (Fin n), IsValidDendrogram T_cut ∧
      (((1 + 2 * c) * (n : ℚ) - 2) / 3) * (G.totalWeight - cutWeight G S) ≤ simRev G T_cut := by
  -- Construct bijections `eS : Fin S.card ≃ {x // x ∈ S}` and `eSc : Fin Sᶜ.card ≃ {x // x ∈ Sᶜ}`
  have hcardS : Fintype.card {x : Fin n // x ∈ S} = S.card := Fintype.card_coe S
  have hcardSc : Fintype.card {x : Fin n // x ∈ Sᶜ} = Sᶜ.card := Fintype.card_coe Sᶜ
  let eS : Fin S.card ≃ {x : Fin n // x ∈ S} := (Fintype.equivFinOfCardEq hcardS).symm
  let eSc : Fin Sᶜ.card ≃ {x : Fin n // x ∈ Sᶜ} := (Fintype.equivFinOfCardEq hcardSc).symm
  let fS : Fin S.card → Fin n := fun i => (eS i).1
  let fSc : Fin Sᶜ.card → Fin n := fun i => (eSc i).1
  have hfS_inj : Function.Injective fS := fun a b h => eS.injective (Subtype.ext h)
  have hfSc_inj : Function.Injective fSc := fun a b h => eSc.injective (Subtype.ext h)
  -- Induced similarity graphs on `S` and `Sᶜ`
  let GS : SimGraph S.card := {
    w := fun i j => G.w (fS i) (fS j)
    diag_zero := fun i => G.diag_zero (fS i)
    symm := fun i j => G.symm (fS i) (fS j)
    nonneg := fun i j => G.nonneg (fS i) (fS j)
  }
  let GSc : SimGraph Sᶜ.card := {
    w := fun i j => G.w (fSc i) (fSc j)
    diag_zero := fun i => G.diag_zero (fSc i)
    symm := fun i j => G.symm (fSc i) (fSc j)
    nonneg := fun i j => G.nonneg (fSc i) (fSc j)
  }
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hScpos : 0 < Sᶜ.card := Finset.card_pos.mpr hScne
  obtain ⟨mS, hmS⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨mSc, hmSc⟩ : ∃ m, Sᶜ.card = m + 1 := ⟨Sᶜ.card - 1, by omega⟩
  have hT0S : ∃ T₀ : Dendrogram (Fin S.card), IsValidDendrogram T₀ := by
    rw [hmS]; exact ⟨caterpillarFin mS, caterpillarFin_valid mS⟩
  have hT0Sc : ∃ T₀ : Dendrogram (Fin Sᶜ.card), IsValidDendrogram T₀ := by
    rw [hmSc]; exact ⟨caterpillarFin mSc, caterpillarFin_valid mSc⟩
  obtain ⟨T0S, hval0S⟩ := hT0S
  obtain ⟨T0Sc, hval0Sc⟩ := hT0Sc
  obtain ⟨TS, hvalTS, hrevTS, _⟩ := mw17_exists_one_third_tree GS hval0S
  obtain ⟨TSc, hvalTSc, hrevTSc, _⟩ := mw17_exists_one_third_tree GSc hval0Sc
  let T_cut : Dendrogram (Fin n) := .node (TS.map fS) (TSc.map fSc)
  -- Validate `T_cut`
  have hL_mem : ∀ x : Fin n, x ∈ (TS.map fS).leaves ↔ x ∈ S := by
    intro x; rw [dendrogram_leaves_map, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩; exact (eS i).2
    · intro hx; exact ⟨eS.symm ⟨x, hx⟩, hvalTS.2 _, by simp [fS]⟩
  have hR_mem : ∀ x : Fin n, x ∈ (TSc.map fSc).leaves ↔ x ∈ Sᶜ := by
    intro x; rw [dendrogram_leaves_map, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩; exact (eSc i).2
    · intro hx; exact ⟨eSc.symm ⟨x, hx⟩, hvalTSc.2 _, by simp [fSc]⟩
  have hvalid_cut : IsValidDendrogram T_cut := by
    refine ⟨?_, ?_⟩
    · simp only [T_cut, Dendrogram.leaves, List.nodup_append, dendrogram_leaves_map]
      refine ⟨hvalTS.1.map hfS_inj, hvalTSc.1.map hfSc_inj, fun a ha b hb hab => by
        subst hab
        have h1 : a ∈ S := (hL_mem a).mp (by rw [dendrogram_leaves_map]; exact ha)
        have h2 : a ∈ Sᶜ := (hR_mem a).mp (by rw [dendrogram_leaves_map]; exact hb)
        exact (Finset.mem_compl.mp h2) h1⟩
    · intro x
      simp only [T_cut, Dendrogram.leaves, List.mem_append, hL_mem, hR_mem, Finset.mem_compl]
      exact em _
  -- Decompose `G.totalWeight = GS.totalWeight + GSc.totalWeight + cutWeight G S`
  have hsum_imgS : ∀ h : Fin n → ℚ, (∑ i : Fin S.card, h (fS i)) = ∑ u ∈ S, h u := by
    intro h
    calc (∑ i : Fin S.card, h (fS i))
        = ∑ x : {u : Fin n // u ∈ S}, h x.1 :=
            Fintype.sum_equiv eS _ _ (fun i => rfl)
      _ = ∑ u ∈ S, h u := Finset.sum_coe_sort S h
  have hsum_imgSc : ∀ h : Fin n → ℚ, (∑ i : Fin Sᶜ.card, h (fSc i)) = ∑ u ∈ Sᶜ, h u := by
    intro h
    calc (∑ i : Fin Sᶜ.card, h (fSc i))
        = ∑ x : {u : Fin n // u ∈ Sᶜ}, h x.1 :=
            Fintype.sum_equiv eSc _ _ (fun i => rfl)
      _ = ∑ u ∈ Sᶜ, h u := Finset.sum_coe_sort Sᶜ h
  have htot_split : G.totalWeight = GS.totalWeight + GSc.totalWeight + cutWeight G S := by
    unfold SimGraph.totalWeight cutWeight GS GSc
    have hsplit_u : ∀ g : Fin n → ℚ, (∑ u : Fin n, g u) = (∑ u ∈ S, g u) + ∑ u ∈ Sᶜ, g u :=
      fun g => (Finset.sum_add_sum_compl S g).symm
    have hrev_cut : (∑ u ∈ Sᶜ, ∑ v ∈ S, G.w u v) = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => G.symm v u
    have hGS : (∑ i : Fin S.card, ∑ j : Fin S.card, G.w (fS i) (fS j)) =
        ∑ u ∈ S, ∑ v ∈ S, G.w u v := by
      rw [hsum_imgS (fun u => ∑ j : Fin S.card, G.w u (fS j))]
      exact Finset.sum_congr rfl fun u _ => hsum_imgS (G.w u)
    have hGSc : (∑ i : Fin Sᶜ.card, ∑ j : Fin Sᶜ.card, G.w (fSc i) (fSc j)) =
        ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, G.w u v := by
      rw [hsum_imgSc (fun u => ∑ j : Fin Sᶜ.card, G.w u (fSc j))]
      exact Finset.sum_congr rfl fun u _ => hsum_imgSc (G.w u)
    rw [hGS, hGSc, hsplit_u]
    simp_rw [hsplit_u (G.w _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrev_cut]
    ring
  -- Compute `simRev G T_cut` on `S × S` and `Sᶜ × Sᶜ` (dropping nonnegative cross terms)
  have hlca_S : ∀ i j : Fin S.card, lcaLeafCount T_cut (fS i) (fS j) = lcaLeafCount TS i j := by
    intro i j
    have hi : fS i ∈ (TS.map fS).leaves := (hL_mem (fS i)).mpr (eS i).2
    have hj : fS j ∈ (TS.map fS).leaves := (hL_mem (fS j)).mpr (eS j).2
    simp only [T_cut, lcaLeafCount, hi, hj, and_self, ↓reduceIte]
    exact lcaLeafCount_map_inj hfS_inj TS i j
  have hlca_Sc : ∀ i j : Fin Sᶜ.card, lcaLeafCount T_cut (fSc i) (fSc j) = lcaLeafCount TSc i j := by
    intro i j
    have hi : fSc i ∈ (TSc.map fSc).leaves := (hR_mem (fSc i)).mpr (eSc i).2
    have hj : fSc j ∈ (TSc.map fSc).leaves := (hR_mem (fSc j)).mpr (eSc j).2
    have hni : fSc i ∉ (TS.map fS).leaves := fun h =>
      (Finset.mem_compl.mp (eSc i).2) ((hL_mem _).mp h)
    simp only [T_cut, lcaLeafCount, hni, false_and, hi, hj, and_self, ↓reduceIte]
    exact lcaLeafCount_map_inj hfSc_inj TSc i j
  have hrev_decomp : (Sᶜ.card : ℚ) * GS.totalWeight + simRev GS TS +
      ((S.card : ℚ) * GSc.totalWeight + simRev GSc TSc) ≤ simRev G T_cut := by
    have hcard_sum : (S.card : ℚ) + (Sᶜ.card : ℚ) = (n : ℚ) := by
      have h := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at h
      exact_mod_cast h
    have hrevS_eq : (1 / 2 : ℚ) * ∑ u ∈ S, ∑ v ∈ S,
        G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ)) =
        (Sᶜ.card : ℚ) * GS.totalWeight + simRev GS TS := by
      rw [← hsum_imgS]
      have h1 : (∑ i : Fin S.card, ∑ v ∈ S,
          G.w (fS i) v * ((n : ℚ) - (lcaLeafCount T_cut (fS i) v : ℚ))) =
          ∑ i : Fin S.card, ∑ j : Fin S.card,
            (GS.w i j * (Sᶜ.card : ℚ) + GS.w i j * ((S.card : ℚ) - (lcaLeafCount TS i j : ℚ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hsum_imgS]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlca_S i j, ← hcard_sum]; dsimp [GS]; ring
      rw [h1]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      unfold SimGraph.totalWeight simRev; ring
    have hrevSc_eq : (1 / 2 : ℚ) * ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ,
        G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ)) =
        (S.card : ℚ) * GSc.totalWeight + simRev GSc TSc := by
      rw [← hsum_imgSc]
      have h1 : (∑ i : Fin Sᶜ.card, ∑ v ∈ Sᶜ,
          G.w (fSc i) v * ((n : ℚ) - (lcaLeafCount T_cut (fSc i) v : ℚ))) =
          ∑ i : Fin Sᶜ.card, ∑ j : Fin Sᶜ.card,
            (GSc.w i j * (S.card : ℚ) + GSc.w i j * ((Sᶜ.card : ℚ) - (lcaLeafCount TSc i j : ℚ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hsum_imgSc]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlca_Sc i j, ← hcard_sum]; dsimp [GSc]; ring
      rw [h1]
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      unfold SimGraph.totalWeight simRev; ring
    have hterm_nn : ∀ u v : Fin n, 0 ≤ G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ)) := by
      intro u v
      have hle : (lcaLeafCount T_cut u v : ℚ) ≤ (n : ℚ) := by
        have h := lcaLeafCount_le_length T_cut u v; rw [hvalid_cut.length_eq] at h; exact_mod_cast h
      exact mul_nonneg (G.nonneg u v) (by linarith)
    rw [← hrevS_eq, ← hrevSc_eq]
    unfold simRev
    have hsplit_u : ∀ g : Fin n → ℚ, (∑ u : Fin n, g u) = (∑ u ∈ S, g u) + ∑ u ∈ Sᶜ, g u :=
      fun g => (Finset.sum_add_sum_compl S g).symm
    have hS_le : (∑ u ∈ S, ∑ v ∈ S, G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ))) ≤
        ∑ u ∈ S, ∑ v : Fin n, G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ)) :=
      Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => hterm_nn u v
    have hSc_le : (∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ))) ≤
        ∑ u ∈ Sᶜ, ∑ v : Fin n, G.w u v * ((n : ℚ) - (lcaLeafCount T_cut u v : ℚ)) :=
      Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun v _ _ => hterm_nn u v
    rw [hsplit_u]
    linarith
  have hcard_sum : (S.card : ℚ) + (Sᶜ.card : ℚ) = (n : ℚ) := by
    have h := Finset.card_add_card_compl S
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hGS_nn : 0 ≤ GS.totalWeight := SimGraph.totalWeight_nonneg GS
  have hGSc_nn : 0 ≤ GSc.totalWeight := SimGraph.totalWeight_nonneg GSc
  have hlbS : ((1 + 2 * c) * (n : ℚ) - 2) * GS.totalWeight ≤
      3 * ((Sᶜ.card : ℚ) * GS.totalWeight + simRev GS TS) := by
    have hcoef : (1 + 2 * c) * (n : ℚ) - 2 ≤ 3 * (Sᶜ.card : ℚ) + ((S.card : ℚ) - 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hGS_nn
    linarith
  have hlbSc : ((1 + 2 * c) * (n : ℚ) - 2) * GSc.totalWeight ≤
      3 * ((S.card : ℚ) * GSc.totalWeight + simRev GSc TSc) := by
    have hcoef : (1 + 2 * c) * (n : ℚ) - 2 ≤ 3 * (S.card : ℚ) + ((Sᶜ.card : ℚ) - 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hGSc_nn
    linarith
  refine ⟨T_cut, hvalid_cut, ?_⟩
  have hsum_w : GS.totalWeight + GSc.totalWeight = G.totalWeight - cutWeight G S := by linarith
  have hcomb : ((1 + 2 * c) * (n : ℚ) - 2) * (G.totalWeight - cutWeight G S) ≤
      3 * simRev G T_cut := by
    rw [← hsum_w]; linarith
  linarith

/-- **Charikar–Chatziafratis–Niazadeh (`SODA '19`, `doi:10.1137/1.9781611975482.139`) General-Graph
SDP Strict Improvement Over `1 / 3` Average-Linkage (`ccn19_sdp_strictly_beats_one_third_sim`):**
For EVERY `n ≥ 3`, EVERY similarity graph `G : SimGraph n`, and EVERY `(β, c)`-bicriteria
balanced-cut SDP oracle (`1 ≤ β`, `0 < c ≤ 1 / 2`) — meaning that whenever `G` admits a
`(1 / 3, 2 / 3)`-balanced cut of weight `< γ * G.totalWeight`, the SDP outputs a `c`-balanced cut
`S` of weight `≤ β * γ * G.totalWeight`:
1. The strict SDP ratio `ρ(β, c) := β * (1 + 2 * c) / (3 * β * (1 + 2 * c) - 2 * c)` strictly
   exceeds `1 / 3` (`1 / 3 < ρ(β, c)`);
2. There exists a valid binary dendrogram `T` (the better of the `1 / 3` random-split tree and the
   SDP root-cut tree) achieving
   `((n : ℚ) - 2) / (n : ℚ) * ρ(β, c) * simRev G Tstar ≤ simRev G T` for EVERY competing valid
   dendrogram `Tstar`!
3. Concrete certified ratios: at `(β, c) = (20, 1 / 4)`, `ρ(20, 1 / 4) = 60 / 179 > 1 / 3` (so for
   all `n ≥ 1000`, `((n - 2) / n) * (60 / 179) ≥ 59880 / 179000 > 1 / 3`); at `(β, c) = (25, 1 / 4)`,
   `ρ(25, 1 / 4) = 75 / 224 > 1 / 3`. -/
theorem ccn19_sdp_strictly_beats_one_third_sim {n : ℕ} (hn : 3 ≤ n) (G : SimGraph n)
    {β c : ℚ} (hβ : 1 ≤ β) (hc0 : 0 < c) (hc_half : c ≤ 1 / 2)
    (hsdp : ∀ γ : ℚ, 0 < γ →
      (∃ U : Finset (Fin n), n ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * n ∧
        cutWeight G U < γ * G.totalWeight) →
      ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        c * (n : ℚ) ≤ (S.card : ℚ) ∧ c * (n : ℚ) ≤ (Sᶜ.card : ℚ) ∧
        cutWeight G S ≤ β * γ * G.totalWeight) :
    let ρ : ℚ := β * (1 + 2 * c) / (3 * β * (1 + 2 * c) - 2 * c)
    (1 / 3 : ℚ) < ρ ∧
    (∃ T : Dendrogram (Fin n), IsValidDendrogram T ∧
      ∀ Tstar : Dendrogram (Fin n), IsValidDendrogram Tstar →
        (((n : ℚ) - 2) / (n : ℚ)) * ρ * simRev G Tstar ≤ simRev G T) := by
  intro ρ
  have h12c_pos : 0 < 1 + 2 * c := by linarith
  have hden_pos : 0 < 3 * β * (1 + 2 * c) - 2 * c := by nlinarith
  have hρ_gt : (1 / 3 : ℚ) < ρ := by
    dsimp [ρ]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 3) hden_pos]
    linarith
  refine ⟨hρ_gt, ?_⟩
  let γ : ℚ := c / (β * (1 + 2 * c))
  have hγ_pos : 0 < γ := div_pos hc0 (mul_pos (by linarith) h12c_pos)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_nn : (0 : ℚ) ≤ (n : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  by_cases hsmall : ∃ U : Finset (Fin n), n ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * n ∧
      cutWeight G U < γ * G.totalWeight
  · -- Branch 2: small balanced cut → SDP outputs `c`-balanced cut `S` with `cut(S) ≤ β γ W`
    obtain ⟨S, hSne, hScne, hcS, hcSc, hcutS⟩ := hsdp γ hγ_pos hsmall
    obtain ⟨T_cut, hval_cut, hrev_cut⟩ := ccn19_root_cut_tree_revenue_ge G S hSne hScne c hcS hcSc
    refine ⟨T_cut, hval_cut, fun Tstar hTstar => ?_⟩
    have hW_nn : 0 ≤ G.totalWeight := SimGraph.totalWeight_nonneg G
    have hβγ : β * γ = c / (1 + 2 * c) := by
      dsimp [γ]; field_simp [ne_of_gt (show (0 : ℚ) < β by linarith), ne_of_gt h12c_pos]
    have hrem : (1 - c / (1 + 2 * c)) * G.totalWeight ≤ G.totalWeight - cutWeight G S := by
      rw [hβγ] at hcutS; linarith
    have hcoef_pos : 0 ≤ ((1 + 2 * c) * (n : ℚ) - 2) / 3 := by
      have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      nlinarith
    have hstep1 : (((1 + 2 * c) * (n : ℚ) - 2) / 3) * ((1 - c / (1 + 2 * c)) * G.totalWeight) ≤
        simRev G T_cut :=
      le_trans (mul_le_mul_of_nonneg_left hrem hcoef_pos) hrev_cut
    have hsimp : (((1 + 2 * c) * (n : ℚ) - 2) / 3) * (1 - c / (1 + 2 * c)) =
        ((1 + c) * (n : ℚ) - 2 * ((1 + c) / (1 + 2 * c))) / 3 := by
      field_simp [ne_of_gt h12c_pos]; ring
    have hsub_le : (1 + c) / (1 + 2 * c) ≤ 1 + c := by
      rw [div_le_iff₀ h12c_pos]; nlinarith
    have hstep2 : ((1 + c) / 3) * ((n : ℚ) - 2) * G.totalWeight ≤ simRev G T_cut := by
      have hcoef2 : ((1 + c) / 3) * ((n : ℚ) - 2) ≤
          (((1 + 2 * c) * (n : ℚ) - 2) / 3) * (1 - c / (1 + 2 * c)) := by
        rw [hsimp]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef2 hW_nn
      linarith
    -- Also `ρ ≤ (1 + c) / 3` and `simRev G Tstar ≤ n * G.totalWeight`
    have hρ_le : ρ ≤ (1 + c) / 3 := by
      dsimp [ρ]
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 3)]
      have hdiff : (1 + c) * (3 * β * (1 + 2 * c) - 2 * c) - β * (1 + 2 * c) * 3 =
          c * (3 * β * (1 + 2 * c) - 2 * (1 + c)) := by ring
      have hpos : 0 < 3 * β * (1 + 2 * c) - 2 * (1 + c) := by nlinarith
      nlinarith
    have hopt_ub : simRev G Tstar ≤ (n : ℚ) * G.totalWeight := by
      have hd := simCost_add_simRev_eq G Tstar
      have hc_nn : 0 ≤ simCost G Tstar := by
        unfold simCost
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => mul_nonneg (G.nonneg i j) (by positivity))
      linarith
    have hρ_nn : 0 ≤ ρ := by linarith
    have hchain : (((n : ℚ) - 2) / (n : ℚ)) * ρ * simRev G Tstar ≤
        ((1 + c) / 3) * ((n : ℚ) - 2) * G.totalWeight := by
      have h1 : (((n : ℚ) - 2) / (n : ℚ)) * ρ * simRev G Tstar ≤
          (((n : ℚ) - 2) / (n : ℚ)) * ρ * ((n : ℚ) * G.totalWeight) :=
        mul_le_mul_of_nonneg_left hopt_ub (mul_nonneg (div_nonneg hn2_nn (le_of_lt hn_pos)) hρ_nn)
      have h2 : (((n : ℚ) - 2) / (n : ℚ)) * ρ * ((n : ℚ) * G.totalWeight) =
          ρ * ((n : ℚ) - 2) * G.totalWeight := by
        field_simp [ne_of_gt hn_pos]
      have h3 : ρ * ((n : ℚ) - 2) * G.totalWeight ≤ ((1 + c) / 3) * ((n : ℚ) - 2) * G.totalWeight :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le hn2_nn) hW_nn
      linarith
    linarith
  · -- Branch 1: large balanced cut → `T_rand` beats `1 / 3` against `OPT ≤ (1 - 2γ/3) n W`!
    push Not at hsmall
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨T_rand, hval_rand, hrev_rand, _⟩ :=
      mw17_exists_one_third_tree G (caterpillarFin_valid m)
    refine ⟨T_rand, hval_rand, fun Tstar hTstar => ?_⟩
    have hopt := ccn19_opt_rev_upper_bound_of_balanced_cut (by omega) G γ hsmall hTstar
    have h12γ : 1 - 2 * γ / 3 = (3 * β * (1 + 2 * c) - 2 * c) / (3 * β * (1 + 2 * c)) := by
      dsimp [γ]; field_simp [ne_of_gt (show (0 : ℚ) < β by linarith), ne_of_gt h12c_pos]
    have hρ_mul : ρ * (1 - 2 * γ / 3) = 1 / 3 := by
      rw [h12γ]; dsimp [ρ]
      field_simp [ne_of_gt hden_pos, ne_of_gt (show (0 : ℚ) < β by linarith), ne_of_gt h12c_pos]
      exact div_self (by linarith)
    have hρ_nn : 0 ≤ ρ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hopt (mul_nonneg (div_nonneg hn2_nn (le_of_lt hn_pos)) hρ_nn)
    have hrhs : (((m + 1 : ℕ) : ℚ) - 2) / ((m + 1 : ℕ) : ℚ) * ρ *
        ((1 - 2 * γ / 3) * ((m + 1 : ℕ) : ℚ) * G.totalWeight) =
        (((m + 1 : ℕ) : ℚ) - 2) * G.totalWeight / 3 := by
      have heq : (((m + 1 : ℕ) : ℚ) - 2) / ((m + 1 : ℕ) : ℚ) * ρ *
          ((1 - 2 * γ / 3) * ((m + 1 : ℕ) : ℚ) * G.totalWeight) =
          (((m + 1 : ℕ) : ℚ) - 2) * (ρ * (1 - 2 * γ / 3)) * G.totalWeight := by
        field_simp [ne_of_gt hn_pos]
      rw [heq, hρ_mul]; ring
    linarith

/-- **Concrete `CCN '19` Strict Beat Over `1 / 3`, Dissimilarity High-Cut Hybrid (`> 2 / 3`), &
Dual Separation Over Average-Linkage (`ccn19_dissim_sdp_hybrid_and_strict_separation`):**
1. Concrete rational SDP benchmarks from `ccn19_sdp_strictly_beats_one_third_sim`:
   at `(β, c) = (20, 1 / 4)`, `ρ = 60 / 179 > 1 / 3` and `(998 / 1000) * (60 / 179) > 1 / 3`;
   at `(β, c) = (25, 1 / 4)`, `ρ = 75 / 224 > 1 / 3`;
2. General-graph dissimilarity cut-hybrid: if a dissimilarity graph `D : SimGraph n` admits a
   nonempty proper cut `(S, Sᶜ)` with `cutWeight D S ≥ (2 / 3 + δ) * D.totalWeight` (`δ > 0`),
   then the root-cut dendrogram `T_cut` achieves `simCost D T_cut ≥ (2 / 3 + δ) * simCost D T'` for
   EVERY valid competing dendrogram `T'`, strictly beating `2 / 3`!
3. Strict separation on BOTH tightness families:
   - On `mwTightGraph 40 1000000 1000`, Max-Average-Linkage is trapped `< 3419 / 10000` (approaching
     `1 / 3`), whereas `T_opt` achieves `> 99 / 100` of `(n - 2) * W`;
   - On `ckmmDissimTightGraph 25 1000 (10 ^ 8)`, Min-Average-Linkage is trapped `< 6800 / 10000`
     (approaching `2 / 3`), whereas core-peeling `T_star` achieves strictly higher dissimilarity cost. -/
theorem ccn19_dissim_sdp_hybrid_and_strict_separation :
    ((1 / 3 : ℚ) < (20 : ℚ) * (1 + 2 * (1 / 4)) / (3 * 20 * (1 + 2 * (1 / 4)) - 2 * (1 / 4)) ∧
     (1 / 3 : ℚ) < (998 / 1000 : ℚ) *
       ((20 : ℚ) * (1 + 2 * (1 / 4)) / (3 * 20 * (1 + 2 * (1 / 4)) - 2 * (1 / 4))) ∧
     (1 / 3 : ℚ) < (25 : ℚ) * (1 + 2 * (1 / 4)) / (3 * 25 * (1 + 2 * (1 / 4)) - 2 * (1 / 4))) ∧
    (∀ {n : ℕ} (D : SimGraph n) (S : Finset (Fin n)), S.Nonempty → Sᶜ.Nonempty →
      ∀ δ : ℚ, 0 < δ → (2 / 3 + δ) * D.totalWeight ≤ cutWeight D S →
      ∃ T_cut : Dendrogram (Fin n), IsValidDendrogram T_cut ∧
        ∀ T' : Dendrogram (Fin n), IsValidDendrogram T' →
          (2 / 3 + δ) * simCost D T' ≤ simCost D T_cut) ∧
    (type_of% mw17_tightness_witness_03419) ∧
    (type_of% mw17_avgLink_tight_one_third) ∧
    (type_of% ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic) := by
  refine ⟨by norm_num, ?_, mw17_tightness_witness_03419, mw17_avgLink_tight_one_third,
    ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic⟩
  intro n D S hSne hScne δ hδ hcut
  have hS_list : S.toList ≠ [] := by
    intro h; obtain ⟨x, hx⟩ := hSne
    have := Finset.mem_toList.mpr hx; rw [h] at this; cases this
  have hSc_list : Sᶜ.toList ≠ [] := by
    intro h; obtain ⟨x, hx⟩ := hScne
    have := Finset.mem_toList.mpr hx; rw [h] at this; cases this
  let T_cut : Dendrogram (Fin n) :=
    .node (combFinList S.toList hS_list) (combFinList Sᶜ.toList hSc_list)
  have hL_mem : ∀ x : Fin n, x ∈ (combFinList S.toList hS_list).leaves ↔ x ∈ S := by
    intro x; rw [combFinList_leaves, Finset.mem_toList]
  have hR_mem : ∀ x : Fin n, x ∈ (combFinList Sᶜ.toList hSc_list).leaves ↔ x ∈ Sᶜ := by
    intro x; rw [combFinList_leaves, Finset.mem_toList]
  have hval : IsValidDendrogram T_cut := by
    refine ⟨?_, ?_⟩
    · simp only [T_cut, Dendrogram.leaves, List.nodup_append, combFinList_leaves]
      refine ⟨Finset.nodup_toList S, Finset.nodup_toList Sᶜ, fun a ha b hb hab => by
        subst hab
        exact (Finset.mem_compl.mp (Finset.mem_toList.mp hb)) (Finset.mem_toList.mp ha)⟩
    · intro x
      simp only [T_cut, Dendrogram.leaves, List.mem_append, hL_mem, hR_mem, Finset.mem_compl]
      exact em _
  have hcost_ge : (n : ℚ) * cutWeight D S ≤ simCost D T_cut := by
    have hlca_cross : ∀ u ∈ S, ∀ v ∈ Sᶜ, lcaLeafCount T_cut u v = n := by
      intro u hu v hv
      have hnvL : v ∉ (combFinList S.toList hS_list).leaves := fun h =>
        (Finset.mem_compl.mp hv) ((hL_mem v).mp h)
      have hnuR : u ∉ (combFinList Sᶜ.toList hSc_list).leaves := fun h =>
        (Finset.mem_compl.mp ((hR_mem u).mp h)) hu
      unfold T_cut lcaLeafCount
      simp only [hnvL, hnuR, and_false, false_and, ↓reduceIte]
      exact hval.length_eq
    let P1 : Finset (Fin n × Fin n) := S ×ˢ Sᶜ
    let P2 : Finset (Fin n × Fin n) := Sᶜ ×ˢ S
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_compl.mp (Finset.mem_product.mp hp2).1) (Finset.mem_product.mp hp1).1
    have hs1 : (∑ p ∈ P1, D.w p.1 p.2 * (lcaLeafCount T_cut p.1 p.2 : ℚ)) = (n : ℚ) * cutWeight D S := by
      unfold cutWeight; rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by rw [hlca_cross u hu v hv]; ring
    have hs2 : (∑ p ∈ P2, D.w p.1 p.2 * (lcaLeafCount T_cut p.1 p.2 : ℚ)) = (n : ℚ) * cutWeight D S := by
      have hrev : (∑ p ∈ P2, D.w p.1 p.2 * (lcaLeafCount T_cut p.1 p.2 : ℚ)) =
          ∑ p ∈ P1, D.w p.1 p.2 * (lcaLeafCount T_cut p.1 p.2 : ℚ) := by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          rw [D.symm v u, lcaLeafCount_comm]
      rw [hrev, hs1]
    have htot : (∑ p ∈ P1 ∪ P2, D.w p.1 p.2 * (lcaLeafCount T_cut p.1 p.2 : ℚ)) ≤
        ∑ i : Fin n, ∑ j : Fin n, D.w i j * (lcaLeafCount T_cut i j : ℚ) := by
      rw [← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => mul_nonneg (D.nonneg p.1 p.2) (by positivity)
    rw [Finset.sum_union hdisj, hs1, hs2] at htot
    unfold simCost; linarith
  refine ⟨T_cut, hval, fun T' hT' => ?_⟩
  have hub := simCost_le_n_mul_totalWeight D hT'
  have hmul := mul_le_mul_of_nonneg_left hcut (show (0 : ℚ) ≤ (n : ℚ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hub (show (0 : ℚ) ≤ 2 / 3 + δ by linarith)
  linarith

/-! ## Section 4: Cross-Domain Bridges to Live Repository Infrastructure & Peano-Free Atlas -/

/-- **Bridge 1 — `CC '17` Conditional `SSEH` Inapproximability, `BRS '11` / `RS '10` `SSEH → UGC`,
and `LGT '14` Higher-Order Cheeger / Small-Set Expansion (`bridge1_cc17_brs11_lgt14_sse_spectral`):**
Unifies the spectral small-set expansion layer across three modules:
1. `CC '17` (`cc17_sseh_implies_no_constant_approx`, `doi:10.1137/1.9781611974782.53`): strictly
   conditional on `SmallSetExpansionHypothesis HardSSE`, Dasgupta's hierarchical clustering cost is
   `NP`-hard to approximate within EVERY constant factor `C > 0`;
2. `RS '10` (`BRS11SubexpUniqueGamesAndSSECore.rs10_sseh_implies_ugc_transfer`): simultaneously,
   under `RS10ReductionCert`, the SAME `SmallSetExpansionHypothesis HardSSE` implies
   `UniqueGamesHypothesis HardUG`;
3. `LGT '14` (`RandomCSPSoSAndGraphSSEAtlas.bridge1_lgt14_higher_order_cheeger_and_sse`):
   unconditional higher-order Cheeger / spectral small-set expansion bounds linking `k`-way
   conductance and eigenvalues directly to `smallSetExpansion`. -/
theorem bridge1_cc17_brs11_lgt14_sse_spectral :
    (∀ {HardSSE : ℝ → ℝ → Prop} {HardUG : ℕ → ℝ → ℝ → Prop}
      (S : CC17SSEReductionSchema HardSSE),
      PNP.BRS11SubexpUniqueGamesAndSSECore.RS10ReductionCert HardSSE HardUG →
      PNP.BRS11SubexpUniqueGamesAndSSECore.SmallSetExpansionHypothesis HardSSE →
      (∀ C : ℝ, 0 < C → S.dasguptaNPHardToApprox C) ∧
      PNP.BRS11SubexpUniqueGamesAndSSECore.UniqueGamesHypothesis HardUG) ∧
    (type_of% PNP.RandomCSPSoSAndGraphSSEAtlas.bridge1_lgt14_higher_order_cheeger_and_sse) ∧
    (type_of% cc17_k4_vs_twoK2_gap_witness) := by
  refine ⟨?_, PNP.RandomCSPSoSAndGraphSSEAtlas.bridge1_lgt14_higher_order_cheeger_and_sse,
    cc17_k4_vs_twoK2_gap_witness⟩
  intro HardSSE HardUG S R hSSE
  exact ⟨cc17_sseh_implies_no_constant_approx S hSSE,
    PNP.BRS11SubexpUniqueGamesAndSSECore.rs10_sseh_implies_ugc_transfer R hSSE⟩

/-- **Bridge 2 — `CC '17` Lossless `(27 / 4) α ≤ 8 α` Sparsest Cut Reduction & `KRV '09`
Cut-Matching / Expander Decomposition (`bridge2_cc17_krv09_sparsest_cut_and_expander_decomp`):**
Connects `Charikar–Chatziafratis '17`'s lossless recursive `α`-approximate Uniform Sparsest Cut
reduction (`cc17_sparsest_cut_lossless_approx`, eliminating `Dasgupta '16`'s `O(log n)` overhead)
directly with `KRV '09`'s cut-matching dichotomy (`krv_cut_or_expander_dichotomy`) and expander
decomposition (`exists_expander_decomposition`). -/
theorem bridge2_cc17_krv09_sparsest_cut_and_expander_decomp :
    (type_of% @cc17_sparsest_cut_lossless_approx) ∧
    (type_of% @cc17_no_small_set_expander_cost_ge) ∧
    (type_of% @PNP.KRV09CutMatchingExpanderDecompCore.krv_cut_or_expander_dichotomy) ∧
    (type_of% @PNP.KRV09CutMatchingExpanderDecompCore.exists_expander_decomposition) :=
  ⟨@cc17_sparsest_cut_lossless_approx,
   @cc17_no_small_set_expander_cost_ge,
   @PNP.KRV09CutMatchingExpanderDecompCore.krv_cut_or_expander_dichotomy,
   @PNP.KRV09CutMatchingExpanderDecompCore.exists_expander_decomposition⟩

/-- **Bridge 3 — `Dasgupta '16` `3-SAT` `NP`-Completeness Discharge & Classical Complexity Barriers
(`bridge3_classical_complexity_barriers_and_dasgupta_np`):**
Pairs the complete end-to-end `3-SAT` discharge of `atlas-lean`
`WantedExt/Complexity/NPComplete/DasguptaHierarchicalClusteringWanted.lean`
(`dasgupta16_3sat_np_complete_discharge`) with the three classical complexity barriers
(`AlgebrizationBarrier`, `NaturalProofsBarrier`, and `PichVTC0AndVNC1Unprovability`). -/
theorem bridge3_classical_complexity_barriers_and_dasgupta_np :
    (∀ {n : ℕ} (φ : PNP.GJS76PlanarAndDegreeGraphCore.GJS3SAT n),
      WellFormed (reduce3SATToDasgupta φ) ∧
      (PNP.GJS76PlanarAndDegreeGraphCore.IsSat3SAT φ ↔
        DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ))) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun φ =>
     let h := dasgupta16_3sat_np_complete_discharge φ
     ⟨h.1, h.2.1⟩,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Master Peano-Free Four-Module Synthesis (`hierarchical_clustering_objective_atlas`):**
Unifies all pillars of the four-module hierarchical clustering objective formalization with ZERO
Peano-arithmetic consistency hypotheses:
1. `Dasgupta '16` (`doi:10.1145/2897518.2897527`): binary refinement monotonicity (`K_4` binary
   `20` vs. `4`-star `24`), `(n^3 - n) / 3` clique invariance, and full `3-SAT` `NP`-completeness
   discharge of `atlas-lean` `DasguptaHierarchicalClusteringWanted.lean`;
2. `Moseley–Wang '17/'23` (NeurIPS '17 / JMLR '23): dual similarity-revenue `rev(T) = n W - cost(T)`,
   unconditional `1 / 3` approximation for uniform random split and Max-Average-Linkage, explicit
   `0.3419 → 1 / 3` tightness family, and bisecting `2`-means `O(n^{-1/2})` collapse;
3. `Charikar–Chatziafratis '17` (`doi:10.1137/1.9781611974782.53`): lossless `(27 / 4) α ≤ 8 α`
   Uniform Sparsest Cut reduction, expander horizon lower bound, `K_4` vs. `2 K_2` gap witness, and
   strictly conditional `SSEH` no-constant-approx transfer;
4. `Cohen-Addad–Kanade–Mallmann-Trenn–Mathieu '19` (`doi:10.1145/3321386`): ultrametric ground-truth
   optimality, affine-linear uniqueness of admissible size functions, `f(s) = s^2` `70 < 72`
   counterexample, and `2 / 3` Min-Average-Linkage dissimilarity with `0.6800 → 2 / 3` tightness;
5. `Charikar–Chatziafratis–Niazadeh '19` (`doi:10.1137/1.9781611975482.139`): general-graph SDP
   strict improvement over `1 / 3` similarity Average-Linkage (`60 / 179 > 1 / 3`) and `2 / 3`
   dissimilarity hybrid + dual separation;
6. Live cross-domain bridges to `BRS11`, `RandomCSPSoSAndGraphSSEAtlas`, `KRV09`, and classical
   complexity barriers. -/
theorem hierarchical_clustering_objective_atlas :
    (type_of% k4_binary_twenty_vs_star_twentyfour) ∧
    (type_of% @dasgupta_clique_invariance) ∧
    (type_of% @dasgupta16_3sat_np_complete_discharge) ∧
    (type_of% @mw17_average_linkage_one_third) ∧
    (type_of% mw17_tightness_witness_03419) ∧
    (type_of% mw17_avgLink_tight_one_third) ∧
    (type_of% @mw17_bisecting_twoMeans_sqrt_collapse) ∧
    (type_of% @cc17_sparsest_cut_lossless_approx) ∧
    (type_of% ckmm19_quadratic_non_admissible_70_lt_72) ∧
    (type_of% @ckmm19_admissible_size_fn_affine_unique) ∧
    (type_of% @ckmm19_min_avgLink_two_thirds_approx) ∧
    (type_of% ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic) ∧
    (type_of% @ccn19_sdp_strictly_beats_one_third_sim) ∧
    (type_of% ccn19_dissim_sdp_hybrid_and_strict_separation) ∧
    (type_of% bridge1_cc17_brs11_lgt14_sse_spectral) ∧
    (type_of% bridge2_cc17_krv09_sparsest_cut_and_expander_decomp) ∧
    (type_of% bridge3_classical_complexity_barriers_and_dasgupta_np) :=
  ⟨k4_binary_twenty_vs_star_twentyfour,
   @dasgupta_clique_invariance,
   @dasgupta16_3sat_np_complete_discharge,
   @mw17_average_linkage_one_third,
   mw17_tightness_witness_03419,
   mw17_avgLink_tight_one_third,
   @mw17_bisecting_twoMeans_sqrt_collapse,
   @cc17_sparsest_cut_lossless_approx,
   ckmm19_quadratic_non_admissible_70_lt_72,
   @ckmm19_admissible_size_fn_affine_unique,
   @ckmm19_min_avgLink_two_thirds_approx,
   ckmm19_avgLink_two_thirds_tight_06800_and_asymptotic,
   @ccn19_sdp_strictly_beats_one_third_sim,
   ccn19_dissim_sdp_hybrid_and_strict_separation,
   bridge1_cc17_brs11_lgt14_sse_spectral,
   bridge2_cc17_krv09_sparsest_cut_and_expander_decomp,
   bridge3_classical_complexity_barriers_and_dasgupta_np⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`hierarchical_clustering_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the complete hierarchical clustering objective synthesis with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem hierarchical_clustering_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (cost (4, k4Edges, 20) k4BalancedDendrogram = 20 ∧
      k4StarTree.cost k4Edges = 24 ∧
      genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4)
        (.node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))) = 70 ∧
      genCost (fun s => (s : ℚ) ^ 2) (unitCliqueSimGraph 4)
        (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) = 72) ∧
    (∀ {n : ℕ} (φ : PNP.GJS76PlanarAndDegreeGraphCore.GJS3SAT n),
      WellFormed (reduce3SATToDasgupta φ) ∧
      (PNP.GJS76PlanarAndDegreeGraphCore.IsSat3SAT φ ↔
        DasguptaHierarchicalClusteringFeasible (reduce3SATToDasgupta φ))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨k4_binary_twenty_vs_star_twentyfour.1, k4_binary_twenty_vs_star_twentyfour.2.2.1,
    ckmm19_quadratic_non_admissible_70_lt_72.2.1,
    ckmm19_quadratic_non_admissible_70_lt_72.2.2.1⟩,
   fun φ =>
     let h := dasgupta16_3sat_np_complete_discharge φ
     ⟨h.1, h.2.1⟩⟩

end PNP.CKMM19AdmissibleUltrametricDissimAtlas
