/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CMSY15PiecewiseLPRounding206Core
import PNP.PY86CookLevinAndCVPCompletenessCore
import PNP.RestrictedAssignmentConfigLPSubTwoCore
import PNP.SantaClausConfigLPAndBasicGapCore
import PNP.Arora98ShiftedQuadtreeAndPatchingCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Charikar–Guruswami–Wirth (2005), Demaine et al. (2006), & Correlation Clustering Atlas

This module completes the four-module Correlation Clustering formalization with **zero direct
`import Mathlib.*` imports**, establishing:

1. **`CGW '05` Deterministic `4`-Approximation Ball-Growing & `radius < 1/3` Properties (`Section 1`):**
   Following Moses Charikar, Venkatesan Guruswami, and Anthony Wirth, *"Clustering with qualitative
   information"*, *Journal of Computer and System Sciences* **71**(3):360–383 (2005),
   `doi:10.1016/j.jcss.2004.10.012`:
   - Proves the `radius < 1/3` internal `-`-edge metric bound (`cgw05_radius_lt_third_minus_bound`):
     any pair inside a ball of radius `< 1/3` satisfies `1 ≤ 3 * (1 - x v w) < 4 * (1 - x v w)`,
     plus the `r < 1/3` discrete cut-averaging bound (`cgw05_radius_lt_third_cut_sum_bound`).
   - Constructs the deterministic ball-growing clustering algorithm (`cgwBallCluster`,
     `cgwBallCost`) that chooses `T = {v ∈ S \ {u} | x u v ≤ 1/2}` and carves `{u}` when
     `∑_{v ∈ T} x u v ≥ (1/4)|T|` or `{u} ∪ T` otherwise, proving the exact global bound
     **`(disagreeCount G c : ℝ) ≤ 4 * pairwiseLPVal G x`** and
     **`(optDisagree G : ℝ) ≤ 4 * pairwiseLPVal G x`** (`cgw05_deterministic_ball_four_approx`).

2. **`CGW '05` Complete-Graph `APX`-Hardness via Quantitative Gap-`3DM` Reduction (`Section 2`):**
   - Proves the unconditional `K_{2,2}`-free non-triangle excess bound
     (`k22Free_nonTriangle_excess_ge_card`): every nonempty cluster `C` of a `K_{2,2}`-free signed
     graph that is not a `+`-triangle satisfies **`C.card ≤ clusterExcess G C`**.
   - Lifts the `21`-private-vertex pinwheel reduction from `BBC04CorrelationClustNPAndPTASCore` into
     a quantitative gap-preserving reduction from `(1, 1 - ε)`-Gap `3DM` with bounded occurrence
     `T ≤ B * m` to complete-graph Correlation Clustering (`cgw05_complete_apx_hardness_gap_reduction`),
     showing that any `1 - ε` soundness gap in `3DM` forces a multiplicative gap
     `1 + ε / (96 * B - 12)` in `optDisagree (pinwheelGraph inst)`!

3. **`DEFI '06` General Weighted Correlation Clustering ↔ Minimum Multicut Equivalence (`Section 3`):**
   Following Erik D. Demaine, Dotan Emanuel, Amos Fiat, and Nicole Immorlica, *"Correlation
   clustering in general weighted graphs"*, *Theoretical Computer Science* **361**(2–3):172–187
   (2006), `doi:10.1016/j.tcs.2006.05.008`:
   - Formalizes general weighted Correlation Clustering (`WeightedCorrClust`) and Minimum Multicut
     (`MulticutInst`), both integral and pairwise metric LP relaxations.
   - Proves **black-box bidirectional approximation-preserving equivalence**
     (`defi06_multicut_to_corrClust_approx_preserving`,
     `defi06_corrClust_to_multicut_approx_preserving`,
     `defi06_bidirectional_corrClust_multicut_equivalence`), preserving BOTH integral optima and
     pairwise metric LP optima exactly `1`-to-`1` without re-proving any external multicut rounding
     theorem.

4. **Unified Correlation Clustering Atlas & Single Isolated `GrandBarrierSynthesis` Capstone (`Section 4`):**
   - Bridges Modules 1–4 directly into all seven live `PNP` targets:
     `PY86CookLevinAndCVPCompletenessCore`, `RestrictedAssignmentConfigLPSubTwoCore`,
     `SantaClausConfigLPAndBasicGapCore`, `Arora98ShiftedQuadtreeAndPatchingCore`,
     `AlgebrizationBarrier`, `NaturalProofsBarrier`, and `PichVTC0AndVNC1Unprovability`
     (`corr_clust_multicut_atlas_peano_free`).
   - Isolates `[Entailment.Consistent Peano]` strictly to the single final capstone
     `corr_clust_grand_barrier_capstone`.

## External Lean 4 Prior-Art Attribution

We acknowledge and credit `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Optimization/Combinatorial/CorrelationClustering/{Basic,Preclustering,Rounding,Pillars}.lean`
and `PaperLib/Computability/Complexity/GraphClusteringHardness.lean`), which formalizes the
exponential-size Cluster LP (`1.485`-approximation) and dense-subgraph hardness, and
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/CorrelationClusteringWanted.lean`), whose open `NP`-completeness
specification is discharged in `BBC04CorrelationClustNPAndPTASCore`. This four-module suite is
independently authored and strictly complementary to `formal-papers`.
-/

set_option autoImplicit false

namespace PNP.CGW05DEFI06GeneralCorrClustMulticutAtlas

open Classical
open PNP.GJ78StrongNP
open PNP.BBC04CorrelationClustNPAndPTASCore
open PNP.ACN08KwikClusterAndTriangleLPGapCore
open PNP.CMSY15PiecewiseLPRounding206Core
open PNP.PY86CookLevinAndCVPCompletenessCore
open PNP.RestrictedAssignmentConfigLPSubTwoCore
open PNP.SantaClausConfigLPAndBasicGapCore
open PNP.Arora98ShiftedQuadtreeAndPatchingCore
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: `CGW '05` `radius < 1/3` Ball Bounds & Deterministic `4`-Approx Ball-Growing -/

/-- Closed LP metric ball `B(u, r) = {v ∈ S | x u v ≤ r}` around `u` inside active subset `S`. -/
noncomputable def metricBall {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (u : Fin n) (r : ℝ) : Finset (Fin n) :=
  S.filter fun v => x u v ≤ r

/-- **`CGW '05` `radius < 1/3` Internal `-`-Edge Metric Bound (`cgw05_radius_lt_third_minus_bound`):**
For any feasible metric LP `x` and any radius `r < 1/3`, every pair `v, w ∈ metricBall x S u r`
satisfies `1 / 3 < 1 - x v w`, hence `1 < 3 * (1 - x v w) < 4 * (1 - x v w)`! -/
theorem cgw05_radius_lt_third_minus_bound {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : PairwiseLPFeasible x) (S : Finset (Fin n)) (u : Fin n) {r : ℝ} (hr : r < 1 / 3)
    {v w : Fin n} (hv : v ∈ metricBall x S u r) (hw : w ∈ metricBall x S u r) :
    (1 : ℝ) / 3 < 1 - x v w ∧ (1 : ℝ) < 3 * (1 - x v w) ∧ (1 : ℝ) < 4 * (1 - x v w) := by
  have hxv : x u v ≤ r := (Finset.mem_filter.mp hv).2
  have hxw : x u w ≤ r := (Finset.mem_filter.mp hw).2
  have htri : x v w ≤ x v u + x u w := hx.tri v u w
  rw [hx.symm v u] at htri
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`CGW '05` `radius < 1/3` Discrete Cut-vs-Volume Averaging Bound
(`cgw05_radius_lt_third_cut_sum_bound`):**
For any `k ≥ 1` nested radii `r_i = i / (3 * k) < 1 / 3` (`i : Fin k`), summing the number of
`+`-edges cut by `metricBall x S u (r_i)` over `i : Fin k` is bounded by `3 * k` times the total
LP length of `+`-edges inside `S`, so by averaging some `r_i < 1 / 3` cuts at most
`3 * ∑_{e ∈ unorderedPairsIn S, +} x_e` `+`-edges! -/
theorem cgw05_radius_lt_third_cut_sum_bound {n k : ℕ} (hk : 1 ≤ k)
    (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x)
    (S : Finset (Fin n)) (u : Fin n) :
    ∃ i : Fin k,
      let r : ℝ := (i.val : ℝ) / (3 * (k : ℝ))
      r < 1 / 3 ∧
      (((unorderedPairsIn S).filter fun e =>
          G.plus e.1 e.2 = true ∧
          ((e.1 ∈ metricBall x S u r ∧ e.2 ∉ metricBall x S u r) ∨
           (e.1 ∉ metricBall x S u r ∧ e.2 ∈ metricBall x S u r))).card : ℝ) ≤
        3 * ∑ e ∈ (unorderedPairsIn S).filter (fun e => G.plus e.1 e.2 = true),
          (x e.1 e.2 + (1 : ℝ) / (3 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let cutCnt : Fin k → ℝ := fun i =>
    let r : ℝ := (i.val : ℝ) / (3 * (k : ℝ))
    (((unorderedPairsIn S).filter fun e =>
        G.plus e.1 e.2 = true ∧
        ((e.1 ∈ metricBall x S u r ∧ e.2 ∉ metricBall x S u r) ∨
         (e.1 ∉ metricBall x S u r ∧ e.2 ∈ metricBall x S u r))).card : ℝ)
  have hsum : ∑ i : Fin k, cutCnt i ≤
      (k : ℝ) * (3 * ∑ e ∈ (unorderedPairsIn S).filter (fun e => G.plus e.1 e.2 = true),
        (x e.1 e.2 + (1 : ℝ) / (3 * (k : ℝ)))) := by
    have hrew : ∀ i : Fin k, cutCnt i =
        ∑ e ∈ (unorderedPairsIn S).filter (fun e => G.plus e.1 e.2 = true),
          if (e.1 ∈ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))) ∧
              e.2 ∉ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ)))) ∨
             (e.1 ∉ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))) ∧
              e.2 ∈ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))))
          then (1 : ℝ) else 0 := fun i => by
      dsimp only [cutCnt]
      rw [← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    simp_rw [hrew]; rw [Finset.sum_comm, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have he1S : e.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    have he2S : e.2 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2
    -- Every `i : Fin k` where `e` is cut has `min(x u e.1, x u e.2) ≤ i/(3k) < max(x u e.1, x u e.2)`!
    let lo := min (x u e.1) (x u e.2)
    let hi := max (x u e.1) (x u e.2)
    have hgap : hi - lo ≤ x e.1 e.2 := by
      dsimp only [hi, lo]
      rcases le_total (x u e.1) (x u e.2) with h | h
      · rw [min_eq_left h, max_eq_right h]
        linarith [hx.tri u e.1 e.2]
      · rw [min_eq_right h, max_eq_left h]
        have htri := hx.tri u e.2 e.1
        rw [hx.symm e.2 e.1] at htri; linarith
    let hitSet : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
      lo ≤ (i.val : ℝ) / (3 * (k : ℝ)) ∧ (i.val : ℝ) / (3 * (k : ℝ)) < hi
    have hle_hit :
        (∑ i : Fin k,
          if (e.1 ∈ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))) ∧
              e.2 ∉ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ)))) ∨
             (e.1 ∉ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))) ∧
              e.2 ∈ metricBall x S u ((i.val : ℝ) / (3 * (k : ℝ))))
          then (1 : ℝ) else 0) ≤ (hitSet.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · norm_num
      · exfalso; apply h2
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : x u e.1 ≤ (i.val : ℝ) / (3 * (k : ℝ)) := (Finset.mem_filter.mp ha).2
          have hb' : (i.val : ℝ) / (3 * (k : ℝ)) < x u e.2 := by
            by_contra hle; push Not at hle; exact hb (Finset.mem_filter.mpr ⟨he2S, hle⟩)
          exact ⟨le_trans (min_le_left _ _) ha', lt_of_lt_of_le hb' (le_max_right _ _)⟩
        · have hb' : x u e.2 ≤ (i.val : ℝ) / (3 * (k : ℝ)) := (Finset.mem_filter.mp hb).2
          have ha' : (i.val : ℝ) / (3 * (k : ℝ)) < x u e.1 := by
            by_contra hle; push Not at hle; exact ha (Finset.mem_filter.mpr ⟨he1S, hle⟩)
          exact ⟨le_trans (min_le_right _ _) hb', lt_of_lt_of_le ha' (le_max_left _ _)⟩
      · norm_num
      · norm_num
    have hcard_bound : (hitSet.card : ℝ) ≤ (k : ℝ) * 3 * (x e.1 e.2 + 1 / (3 * (k : ℝ))) := by
      by_cases hne : hitSet.Nonempty
      · let iMin := hitSet.min' hne
        let iMax := hitSet.max' hne
        have hmin_m : iMin ∈ hitSet := Finset.min'_mem hitSet hne
        have hmax_m : iMax ∈ hitSet := Finset.max'_mem hitSet hne
        have hsub : hitSet.image Fin.val ⊆ Finset.Icc iMin.val iMax.val := by
          intro m hm; rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le hitSet i hi, Finset.le_max' hitSet i hi⟩
        have hcard_le : hitSet.card ≤ iMax.val - iMin.val + 1 := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hc
          have hle_mm : iMin.val ≤ iMax.val := Finset.min'_le hitSet iMax hmax_m
          omega
        have hmin_ge : lo ≤ (iMin.val : ℝ) / (3 * (k : ℝ)) := (Finset.mem_filter.mp hmin_m).2.1
        have hmax_lt : (iMax.val : ℝ) / (3 * (k : ℝ)) < hi := (Finset.mem_filter.mp hmax_m).2.2
        have hle_mm : iMin.val ≤ iMax.val := Finset.min'_le hitSet iMax hmax_m
        have hdiff : ((iMax.val - iMin.val : ℕ) : ℝ) / (3 * (k : ℝ)) < hi - lo := by
          rw [Nat.cast_sub hle_mm, sub_div]; linarith
        have hdiff_mul : ((iMax.val - iMin.val : ℕ) : ℝ) < (3 * (k : ℝ)) * (hi - lo) := by
          rwa [div_lt_iff₀ (by positivity), mul_comm] at hdiff
        have hcR : (hitSet.card : ℝ) ≤ ((iMax.val - iMin.val : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcard_le
        have h3k : (k : ℝ) * 3 * (x e.1 e.2 + 1 / (3 * (k : ℝ))) = 3 * (k : ℝ) * x e.1 e.2 + 1 := by
          field_simp [hk_pos.ne']
        rw [h3k]; nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have hx0 := hx.nonneg e.1 e.2; positivity
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨i, _, hi⟩ := exists_le_avg_finset (Finset.univ : Finset (Fin k)) hne cutCnt
    (3 * ∑ e ∈ (unorderedPairsIn S).filter (fun e => G.plus e.1 e.2 = true),
      (x e.1 e.2 + (1 : ℝ) / (3 * (k : ℝ))))
    (by simpa [Finset.card_univ, Fintype.card_fin] using hsum)
  refine ⟨i, ?_, hi⟩
  have hilt : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- The `1/2`-neighborhood `T = {v ∈ S \ {u} | x u v ≤ 1 / 2}` used by `CGW '05`'s deterministic
`4`-approximation ball-growing algorithm. -/
noncomputable def cgwHalfBall {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  (S.erase u).filter fun v => x u v ≤ 1 / 2

/-- Cluster emitted in one step of `CGW '05` deterministic ball-growing from active subset `S` and
pivot `u ∈ S`: `{u}` if `∑_{v ∈ T} x u v ≥ (1/4)|T|` (including `T = ∅`), else `insert u T`. -/
noncomputable def cgwStepCluster {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (u : Fin n) :
    Finset (Fin n) :=
  let T := cgwHalfBall x S u
  if (1 / 4 : ℝ) * (T.card : ℝ) ≤ ∑ v ∈ T, x u v then {u} else insert u T

/-- `cgwStepCluster` is always a subset of `S` containing `u`. -/
theorem cgwStepCluster_spec {n : ℕ} (x : Fin n → Fin n → ℝ) {S : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ S) :
    u ∈ cgwStepCluster x S u ∧ cgwStepCluster x S u ⊆ S := by
  unfold cgwStepCluster; dsimp only
  split_ifs
  · exact ⟨Finset.mem_singleton_self u, Finset.singleton_subset_iff.mpr hu⟩
  · refine ⟨Finset.mem_insert_self u _, ?_⟩
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact hu
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hvT).1

/-- **Key One-Step `4`-Charging Lemma (`cgw05_ball_step_le_four_lp`):**
For every signed complete graph `G`, feasible pairwise metric LP `x`, nonempty subset `S`, and
pivot `u ∈ S`, the disagreement cost decided by carving `C = cgwStepCluster x S u` from `S` is at
most `4` times the LP budget removed:
`stepDisagreeCost G S C ≤ 4 * (lpBudget G x S - lpBudget G x (S \ C))`! -/
theorem cgw05_ball_step_le_four_lp {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∈ S) :
    let C := cgwStepCluster x S u
    stepDisagreeCost G S C ≤ 4 * (lpBudget G x S - lpBudget G x (S \ C)) := by
  intro C
  set T := cgwHalfBall x S u
  have hCspec := cgwStepCluster_spec x hu
  -- Express `lpBudget G x S - lpBudget G x (S \ C)` as sum over pairs in `S` touching `C`!
  have hdiff_lp : lpBudget G x S - lpBudget G x (S \ C) =
      ∑ e ∈ unorderedPairsIn S,
        if e.1 ∈ C ∨ e.2 ∈ C then lpEdgeCost G x e.1 e.2 else 0 := by
    unfold lpBudget
    have hsub : unorderedPairsIn (S \ C) ⊆ unorderedPairsIn S := by
      intro e he; simp only [unorderedPairsIn, Finset.mem_filter, Finset.mem_sdiff] at he ⊢
      exact ⟨he.1, he.2.1.1, he.2.2.1⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, unorderedPairsIn]
    constructor
    · rintro ⟨⟨he, h1, h2⟩, hnot⟩; refine ⟨⟨he, h1, h2⟩, ?_⟩
      by_contra hnor; push Not at hnor; exact hnot ⟨he, ⟨h1, hnor.1⟩, ⟨h2, hnor.2⟩⟩
    · rintro ⟨⟨he, h1, h2⟩, hor⟩; refine ⟨⟨he, h1, h2⟩, fun h => ?_⟩
      rcases hor with h1C | h2C; exact h.2.1.2 h1C; exact h.2.2.2 h2C
  -- Define per-pair signed deficit `δ(e) = cost(e) - 4 * lp(e)` on pairs touching `C`.
  let δ : Fin n × Fin n → ℝ := fun e =>
    (if (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
        (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))
      then (1 : ℝ) else 0) -
    4 * (if e.1 ∈ C ∨ e.2 ∈ C then lpEdgeCost G x e.1 e.2 else 0)
  suffices hδ : ∑ e ∈ unorderedPairsIn S, δ e ≤ 0 by
    rw [hdiff_lp]
    have hsum_sub : ∑ e ∈ unorderedPairsIn S, δ e =
        stepDisagreeCost G S C - 4 * ∑ e ∈ unorderedPairsIn S,
          if e.1 ∈ C ∨ e.2 ∈ C then lpEdgeCost G x e.1 e.2 else 0 := by
      dsimp only [δ, stepDisagreeCost]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hδ_symm : ∀ a b : Fin n, δ (a, b) = δ (b, a) := fun a b => by
    dsimp only [δ]; rw [G.plus_symm a b, lpEdgeCost_symm G hx.symm a b]
    by_cases h1 : a ∈ C <;> by_cases h2 : b ∈ C <;> cases G.plus b a <;> simp [h1, h2]
  -- Helper: sum of `δ` over all pairs `{u, v}` (`v ∈ V`, `u ∉ V`, `V ⊆ S`) equals `∑ v ∈ V, δ (u, v)`.
  have hpair_bi : ∀ (A B : Finset (Fin n)), A ⊆ S → B ⊆ S → Disjoint A B →
      ∑ e ∈ (unorderedPairsIn S).filter (fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)), δ e =
        ∑ a ∈ A, ∑ b ∈ B, δ (a, b) := fun A B hAS hBS hAB => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun e _ => if e.1 ∈ A then (e.1, e.2) else (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he; simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
      rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hnot : e.1 ∉ A := Finset.disjoint_right.mp hAB h1
        simp [hnot, h1, h2]
    · intro e1 he1 e2 he2 hEq
      simp only [Finset.mem_filter, unorderedPairsIn, unorderedPairs] at he1 he2
      by_cases h1 : e1.1 ∈ A <;> by_cases h2 : e2.1 ∈ A
      · simpa only [h1, h2, ↓reduceIte] using hEq
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact absurd (lt_trans (congrArg Prod.fst hEq ▸ he1.1.1.2)
          (congrArg Prod.snd hEq ▸ he2.1.1.2)) (lt_irrefl _)
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact absurd (lt_trans (congrArg Prod.snd hEq ▸ he1.1.1.2)
          (congrArg Prod.fst hEq ▸ he2.1.1.2)) (lt_irrefl _)
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro p hp; simp only [Finset.mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hAB hp.1 (h ▸ hp.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(p.1, p.2), by simp [unorderedPairsIn, unorderedPairs, hlt, hAS hp.1, hBS hp.2,
          hp.1, hp.2], by simp [hp.1]⟩
      · have hp2A : p.2 ∉ A := Finset.disjoint_right.mp hAB hp.2
        exact ⟨(p.2, p.1), by simp [unorderedPairsIn, unorderedPairs, hgt, hAS hp.1, hBS hp.2,
          hp.1, hp.2], by simp [hp2A]⟩
    · intro e _; split_ifs; rfl; exact hδ_symm e.1 e.2
  -- Case split on Singleton (`C = {u}`) vs Ball (`C = insert u T`)!
  by_cases hcond : (1 / 4 : ℝ) * (T.card : ℝ) ≤ ∑ v ∈ T, x u v
  · -- Case A: Singleton `C = {u}`!
    have hCeq : C = {u} := by
      dsimp only [C]; unfold cgwStepCluster; exact ite_eq_left_iff.mpr fun h => absurd hcond h
    -- Every pair not touching `u` has `δ e = 0`!
    have htouch : ∑ e ∈ unorderedPairsIn S, δ e =
        ∑ e ∈ (unorderedPairsIn S).filter (fun e =>
          (e.1 ∈ ({u} : Finset (Fin n)) ∧ e.2 ∈ S.erase u) ∨
          (e.1 ∈ S.erase u ∧ e.2 ∈ ({u} : Finset (Fin n)))), δ e := by
      rw [← Finset.sum_filter_add_sum_filter_not (unorderedPairsIn S)
        (fun e => (e.1 ∈ ({u} : Finset (Fin n)) ∧ e.2 ∈ S.erase u) ∨
          (e.1 ∈ S.erase u ∧ e.2 ∈ ({u} : Finset (Fin n))))]
      have hrest0 : ∑ e ∈ (unorderedPairsIn S).filter (fun e =>
          ¬ ((e.1 ∈ ({u} : Finset (Fin n)) ∧ e.2 ∈ S.erase u) ∨
             (e.1 ∈ S.erase u ∧ e.2 ∈ ({u} : Finset (Fin n))))), δ e = 0 := by
        apply Finset.sum_eq_zero; intro e he
        simp only [Finset.mem_filter, unorderedPairsIn, unorderedPairs, Finset.mem_singleton,
          Finset.mem_erase] at he
        have hne : e.1 ≠ e.2 := ne_of_lt he.1.1.2
        have h1 : e.1 ≠ u := fun h => he.2 (Or.inl ⟨h, h ▸ hne.symm, he.1.2.2⟩)
        have h2 : e.2 ≠ u := fun h => he.2 (Or.inr ⟨⟨h ▸ hne, he.1.2.1⟩, h⟩)
        dsimp only [δ]; rw [hCeq]; simp [h1, h2]
      rw [hrest0, add_zero]
    rw [htouch, hpair_bi {u} (S.erase u) (Finset.singleton_subset_iff.mpr hu)
      (Finset.erase_subset u S) (by simp), Finset.sum_singleton]
    -- Split `S.erase u` into `T` and `(S.erase u) \ T`!
    have hTsub : T ⊆ S.erase u := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hTsub]
    have hT_le : ∑ v ∈ T, δ (u, v) ≤ 0 := by
      have hpt : ∀ v ∈ T, δ (u, v) ≤ 1 - 4 * x u v := fun v hv => by
        have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
        have hxv : x u v ≤ 1 / 2 := (Finset.mem_filter.mp hv).2
        dsimp only [δ, lpEdgeCost]; rw [hCeq]
        simp only [Finset.mem_singleton, hvu, ↓reduceIte, true_and, and_false, or_false,
          not_false_eq_true, not_true_eq_false]
        cases G.plus u v <;> (simp; try linarith)
      calc ∑ v ∈ T, δ (u, v)
          ≤ ∑ v ∈ T, (1 - 4 * x u v) := Finset.sum_le_sum hpt
        _ = (T.card : ℝ) - 4 * ∑ v ∈ T, x u v := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ 0 := by linarith
    have hout_le : ∑ w ∈ (S.erase u) \ T, δ (u, w) ≤ 0 := by
      refine Finset.sum_nonpos fun w hw => ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      have hxw : 1 / 2 < x u w := by
        by_contra hle; push Not at hle
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hle⟩)
      dsimp only [δ, lpEdgeCost]; rw [hCeq]
      simp only [Finset.mem_singleton, hwu, ↓reduceIte, true_and, and_false, or_false,
        not_false_eq_true, not_true_eq_false]
      cases G.plus u w <;> simp <;> linarith [hx.le_one u w]
    linarith
  · -- Case B: Ball `C = insert u T` with `∑ v ∈ T, x u v < (1 / 4) * |T|`!
    push Not at hcond
    have hCeq : C = insert u T := by
      dsimp only [C]; unfold cgwStepCluster
      exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hcond)
    have huC : u ∈ C := hCspec.1
    have huT : u ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hTsubS : T ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset u S)
    let O := S \ C
    have hOsubS : O ⊆ S := Finset.sdiff_subset
    have hCO_disj : Disjoint C O := Finset.disjoint_sdiff
    have hTO_disj : Disjoint T O :=
      Finset.disjoint_of_subset_left (by rw [hCeq]; exact Finset.subset_insert u T) hCO_disj
    have huO_disj : Disjoint ({u} : Finset (Fin n)) O :=
      Finset.disjoint_of_subset_left (by rw [hCeq]; simp) hCO_disj
    -- Partition `unorderedPairsIn S` into 5 disjoint sets:
    --   (1) `{u} × T`, (2) `{u} × O`, (3) `T × O`, (4) `unorderedPairsIn T`, (5) `unorderedPairsIn O` (δ = 0)!
    let P_uT := (unorderedPairsIn S).filter fun e => (e.1 ∈ ({u} : Finset (Fin n)) ∧ e.2 ∈ T) ∨
      (e.1 ∈ T ∧ e.2 ∈ ({u} : Finset (Fin n)))
    let P_uO := (unorderedPairsIn S).filter fun e => (e.1 ∈ ({u} : Finset (Fin n)) ∧ e.2 ∈ O) ∨
      (e.1 ∈ O ∧ e.2 ∈ ({u} : Finset (Fin n)))
    let P_TO := (unorderedPairsIn S).filter fun e => (e.1 ∈ T ∧ e.2 ∈ O) ∨ (e.1 ∈ O ∧ e.2 ∈ T)
    let P_TT := unorderedPairsIn T
    let P_OO := unorderedPairsIn O
    have hpart_sum : ∑ e ∈ unorderedPairsIn S, δ e =
        ∑ e ∈ P_uT, δ e + ∑ e ∈ P_uO, δ e + ∑ e ∈ P_TO, δ e + ∑ e ∈ P_TT, δ e + ∑ e ∈ P_OO, δ e := by
      have hU : P_uT ∪ P_uO ∪ P_TO ∪ P_TT ∪ P_OO = unorderedPairsIn S := by
        ext e; simp only [Finset.mem_union, P_uT, P_uO, P_TO, P_TT, P_OO, unorderedPairsIn,
          Finset.mem_filter, Finset.mem_singleton, O, Finset.mem_sdiff]
        constructor
        · rintro (((((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) | ⟨he, h1, h2⟩) | ⟨he, h1, h2⟩))
          · exact he
          · exact he
          · exact he
          · exact ⟨he, hTsubS h1, hTsubS h2⟩
          · exact ⟨he, h1.1, h2.1⟩
        · rintro ⟨he, h1S, h2S⟩
          have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2
          by_cases h1u : e.1 = u
          · by_cases h2T : e.2 ∈ T
            · left; left; left; left; exact ⟨⟨he, h1S, h2S⟩, Or.inl ⟨h1u, h2T⟩⟩
            · have h2nC : e.2 ∉ C := by rw [hCeq]; simp [h1u ▸ hne.symm, h2T]
              left; left; left; right; exact ⟨⟨he, h1S, h2S⟩, Or.inl ⟨h1u, h2S, h2nC⟩⟩
          · by_cases h2u : e.2 = u
            · by_cases h1T : e.1 ∈ T
              · left; left; left; left; exact ⟨⟨he, h1S, h2S⟩, Or.inr ⟨h1T, h2u⟩⟩
              · have h1nC : e.1 ∉ C := by rw [hCeq]; simp [h1u, h1T]
                left; left; left; right; exact ⟨⟨he, h1S, h2S⟩, Or.inr ⟨⟨h1S, h1nC⟩, h2u⟩⟩
            · by_cases h1T : e.1 ∈ T <;> by_cases h2T : e.2 ∈ T
              · left; right; exact ⟨he, h1T, h2T⟩
              · have h2nC : e.2 ∉ C := by rw [hCeq]; simp [h2u, h2T]
                left; left; right; exact ⟨⟨he, h1S, h2S⟩, Or.inl ⟨h1T, h2S, h2nC⟩⟩
              · have h1nC : e.1 ∉ C := by rw [hCeq]; simp [h1u, h1T]
                left; left; right; exact ⟨⟨he, h1S, h2S⟩, Or.inr ⟨⟨h1S, h1nC⟩, h2T⟩⟩
              · have h1nC : e.1 ∉ C := by rw [hCeq]; simp [h1u, h1T]
                have h2nC : e.2 ∉ C := by rw [hCeq]; simp [h2u, h2T]
                right; exact ⟨he, ⟨h1S, h1nC⟩, ⟨h2S, h2nC⟩⟩
      have hd1 : Disjoint P_uT P_uO := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [P_uT, P_uO, Finset.mem_filter, Finset.mem_singleton] at h1 h2
        rcases h1.2 with ⟨he1, ht⟩ | ⟨ht, he2⟩ <;> rcases h2.2 with ⟨_, ho⟩ | ⟨ho, _⟩
        · exact Finset.disjoint_left.mp hTO_disj ht ho
        · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he1) ho
        · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he2) ho
        · exact Finset.disjoint_left.mp hTO_disj ht ho
      have hd2 : Disjoint (P_uT ∪ P_uO) P_TO := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, P_uT, P_uO, P_TO, Finset.mem_filter, Finset.mem_singleton] at h1 h2
        rcases h2.2 with ⟨ht, ho⟩ | ⟨ho, ht⟩
        · have h1u : e.1 ≠ u := fun h => huT (h ▸ ht)
          have h2u : e.2 ≠ u := fun h => Finset.disjoint_left.mp huO_disj (Finset.mem_singleton_self u) (h ▸ ho)
          rcases h1 with h1 | h1 <;> rcases h1.2 with ⟨h, _⟩ | ⟨_, h⟩ <;>
            [exact h1u h; exact h2u h; exact h1u h; exact h2u h]
        · have h1u : e.1 ≠ u := fun h => Finset.disjoint_left.mp huO_disj (Finset.mem_singleton_self u) (h ▸ ho)
          have h2u : e.2 ≠ u := fun h => huT (h ▸ ht)
          rcases h1 with h1 | h1 <;> rcases h1.2 with ⟨h, _⟩ | ⟨_, h⟩ <;>
            [exact h1u h; exact h2u h; exact h1u h; exact h2u h]
      have hd3 : Disjoint (P_uT ∪ P_uO ∪ P_TO) P_TT := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, P_uT, P_uO, P_TO, P_TT, unorderedPairsIn, Finset.mem_filter,
          Finset.mem_singleton] at h1 h2
        rcases h1 with (h1 | h1) | h1
        · rcases h1.2 with ⟨he1, _⟩ | ⟨_, he2⟩
          · exact huT (he1 ▸ h2.2.1)
          · exact huT (he2 ▸ h2.2.2)
        · rcases h1.2 with ⟨he1, _⟩ | ⟨_, he2⟩
          · exact huT (he1 ▸ h2.2.1)
          · exact huT (he2 ▸ h2.2.2)
        · rcases h1.2 with ⟨_, ho⟩ | ⟨ho, _⟩
          · exact Finset.disjoint_left.mp hTO_disj h2.2.2 ho
          · exact Finset.disjoint_left.mp hTO_disj h2.2.1 ho
      have hd4 : Disjoint (P_uT ∪ P_uO ∪ P_TO ∪ P_TT) P_OO := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, P_uT, P_uO, P_TO, P_TT, P_OO, unorderedPairsIn,
          Finset.mem_filter, Finset.mem_singleton] at h1 h2
        rcases h1 with ((h1 | h1) | h1) | h1
        · rcases h1.2 with ⟨he1, _⟩ | ⟨_, he2⟩
          · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he1) h2.2.1
          · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he2) h2.2.2
        · rcases h1.2 with ⟨he1, _⟩ | ⟨_, he2⟩
          · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he1) h2.2.1
          · exact Finset.disjoint_left.mp huO_disj (Finset.mem_singleton.mpr he2) h2.2.2
        · rcases h1.2 with ⟨ht, _⟩ | ⟨_, ht⟩
          · exact Finset.disjoint_left.mp hTO_disj ht h2.2.1
          · exact Finset.disjoint_left.mp hTO_disj ht h2.2.2
        · exact Finset.disjoint_left.mp hTO_disj h1.2.1 h2.2.1
      rw [← hU, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hpart_sum]
    -- Part 1 (`P_uT`): every `v ∈ T` has `x u v ≤ 1/2`, so `δ(u, v) ≤ 0`!
    have h1_le : ∑ e ∈ P_uT, δ e ≤ 0 := by
      rw [hpair_bi {u} T (Finset.singleton_subset_iff.mpr hu) hTsubS (by simp [huT]), Finset.sum_singleton]
      refine Finset.sum_nonpos fun v hv => ?_
      have hxv : x u v ≤ 1 / 2 := (Finset.mem_filter.mp hv).2
      have hvC : v ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem hv
      dsimp only [δ, lpEdgeCost]
      simp only [huC, hvC, ↓reduceIte, true_and, not_true_eq_false, and_false, true_or]
      cases G.plus u v <;> simp <;> linarith [hx.nonneg u v]
    -- Part 2 (`P_uO`): every `w ∈ O` has `x u w > 1/2`, so `δ(u, w) ≤ 0`!
    have h2_le : ∑ e ∈ P_uO, δ e ≤ 0 := by
      rw [hpair_bi {u} O (Finset.singleton_subset_iff.mpr hu) hOsubS huO_disj, Finset.sum_singleton]
      refine Finset.sum_nonpos fun w hw => ?_
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hwnC : w ∉ C := (Finset.mem_sdiff.mp hw).2
      have hwu : w ≠ u := fun h => hwnC (h ▸ huC)
      have hxw : 1 / 2 < x u w := by
        by_contra hle; push Not at hle
        have hwT : w ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwS⟩, hle⟩
        exact hwnC (by rw [hCeq]; exact Finset.mem_insert_of_mem hwT)
      dsimp only [δ, lpEdgeCost]
      simp only [huC, hwnC, ↓reduceIte, true_and, and_false, or_false, not_false_eq_true,
        not_true_eq_false]
      cases G.plus u w <;> simp <;> linarith [hx.le_one u w]
    -- Part 3 (`P_TO`): for every `w ∈ O`, `∑ v ∈ T, δ(v, w) ≤ 0`!
    have h3_le : ∑ e ∈ P_TO, δ e ≤ 0 := by
      rw [hpair_bi T O hTsubS hOsubS hTO_disj, Finset.sum_comm]
      refine Finset.sum_nonpos fun w hw => ?_
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hwnC : w ∉ C := (Finset.mem_sdiff.mp hw).2
      have hwu : w ≠ u := fun h => hwnC (h ▸ huC)
      have hxw : 1 / 2 < x u w := by
        by_contra hle; push Not at hle
        have hwT : w ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hwS⟩, hle⟩
        exact hwnC (by rw [hCeq]; exact Finset.mem_insert_of_mem hwT)
      by_cases hd34 : (3 / 4 : ℝ) ≤ x u w
      · refine Finset.sum_nonpos fun v hv => ?_
        have hxv : x u v ≤ 1 / 2 := (Finset.mem_filter.mp hv).2
        have hvC : v ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem hv
        have htri : x u w ≤ x u v + x v w := hx.tri u v w
        dsimp only [δ, lpEdgeCost]
        simp only [hvC, hwnC, ↓reduceIte, true_and, and_false, or_false, not_false_eq_true,
          not_true_eq_false]
        cases G.plus v w <;> simp <;> linarith [hx.le_one v w]
      · push Not at hd34
        have hpt : ∀ v ∈ T, δ (v, w) ≤ 4 * x u v - 1 := fun v hv => by
          have hvC : v ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem hv
          have htri1 : x u w ≤ x u v + x v w := hx.tri u v w
          have htri2 : x v w ≤ x v u + x u w := hx.tri v u w
          rw [hx.symm v u] at htri2
          dsimp only [δ, lpEdgeCost]
          simp only [hvC, hwnC, ↓reduceIte, true_and, and_false, or_false, not_false_eq_true,
            not_true_eq_false]
          cases G.plus v w
          · simp; linarith [hx.le_one v w]
          · simp; linarith [hx.nonneg v w]
        calc ∑ v ∈ T, δ (v, w)
            ≤ ∑ v ∈ T, (4 * x u v - 1) := Finset.sum_le_sum hpt
          _ = 4 * ∑ v ∈ T, x u v - (T.card : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ 0 := by linarith
    -- Part 4 (`P_TT`): split `T = A ⊔ B` (`x u v ≤ 1/4` vs `> 1/4`)!
    have h4_le : ∑ e ∈ P_TT, δ e ≤ 0 := by
      let A := T.filter fun v => x u v ≤ 1 / 4
      let B := T.filter fun v => ¬ (x u v ≤ 1 / 4)
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hAB_un : A ∪ B = T := by
        ext v; simp only [Finset.mem_union, A, B, Finset.mem_filter]; tauto
      have hAsubS : A ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) hTsubS
      have hBsubS : B ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) hTsubS
      let P_AA := unorderedPairsIn A
      let P_BB := unorderedPairsIn B
      let P_AB := (unorderedPairsIn S).filter fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)
      have hTT_eq : P_TT = P_AA ∪ P_BB ∪ P_AB := by
        ext e; simp only [Finset.mem_union, P_TT, P_AA, P_BB, P_AB, unorderedPairsIn, Finset.mem_filter]
        constructor
        · rintro ⟨he, h1T, h2T⟩
          have h1S := hTsubS h1T; have h2S := hTsubS h2T
          by_cases h1A : e.1 ∈ A <;> by_cases h2A : e.2 ∈ A
          · left; left; exact ⟨he, h1A, h2A⟩
          · have h2B : e.2 ∈ B := by rw [← hAB_un] at h2T; exact (Finset.mem_union.mp h2T).resolve_left h2A
            right; exact ⟨⟨he, h1S, h2S⟩, Or.inl ⟨h1A, h2B⟩⟩
          · have h1B : e.1 ∈ B := by rw [← hAB_un] at h1T; exact (Finset.mem_union.mp h1T).resolve_left h1A
            right; exact ⟨⟨he, h1S, h2S⟩, Or.inr ⟨h1B, h2A⟩⟩
          · have h1B : e.1 ∈ B := by rw [← hAB_un] at h1T; exact (Finset.mem_union.mp h1T).resolve_left h1A
            have h2B : e.2 ∈ B := by rw [← hAB_un] at h2T; exact (Finset.mem_union.mp h2T).resolve_left h2A
            left; right; exact ⟨he, h1B, h2B⟩
        · rintro ((⟨he, h1, h2⟩ | ⟨he, h1, h2⟩) | ⟨⟨he, _, _⟩, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
          · exact ⟨he, (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
          · exact ⟨he, (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
          · exact ⟨he, (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
          · exact ⟨he, (Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
      have hd_AA_BB : Disjoint P_AA P_BB := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hd_AB : Disjoint (P_AA ∪ P_BB) P_AB := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_union, P_AA, P_BB, P_AB, unorderedPairsIn, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Finset.disjoint_left.mp hAB_disj h1.2.2 hb
        · exact Finset.disjoint_left.mp hAB_disj h1.2.1 hb
        · exact Finset.disjoint_left.mp hAB_disj ha h1.2.1
        · exact Finset.disjoint_left.mp hAB_disj ha h1.2.2
      rw [hTT_eq, Finset.sum_union hd_AB, Finset.sum_union hd_AA_BB]
      -- `A × A`: every pair has `δ e ≤ 0`!
      have hAA_le : ∑ e ∈ P_AA, δ e ≤ 0 := by
        refine Finset.sum_nonpos fun e he => ?_
        have h1T : e.1 ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.1).1
        have h2T : e.2 ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.2).1
        have h1A : x u e.1 ≤ 1 / 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.1).2
        have h2A : x u e.2 ≤ 1 / 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.2).2
        have h1C : e.1 ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem h1T
        have h2C : e.2 ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem h2T
        have htri : x e.1 e.2 ≤ x e.1 u + x u e.2 := hx.tri e.1 u e.2
        rw [hx.symm e.1 u] at htri
        dsimp only [δ, lpEdgeCost]
        simp only [h1C, h2C, ↓reduceIte, true_and, not_true_eq_false, and_false, true_or]
        cases G.plus e.1 e.2 <;> simp <;> linarith [hx.nonneg e.1 e.2]
      -- `A × B`: for every `a ∈ A, b ∈ B`, `δ(a, b) ≤ -4 * (1/4 - x u a)`!
      have hAB_le : ∑ e ∈ P_AB, δ e ≤ -(B.card : ℝ) * (4 * ∑ a ∈ A, (1 / 4 - x u a)) := by
        rw [hpair_bi A B hAsubS hBsubS hAB_disj]
        have hpt : ∀ a ∈ A, ∀ b ∈ B, δ (a, b) ≤ -4 * (1 / 4 - x u a) := fun a ha b hb => by
          have haT : a ∈ T := (Finset.mem_filter.mp ha).1
          have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
          have ha4 : x u a ≤ 1 / 4 := (Finset.mem_filter.mp ha).2
          have hb4 : 1 / 4 < x u b := not_le.mp (Finset.mem_filter.mp hb).2
          have hb2 : x u b ≤ 1 / 2 := (Finset.mem_filter.mp hbT).2
          have haC : a ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem haT
          have hbC : b ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem hbT
          have ht1 : x u b ≤ x u a + x a b := hx.tri u a b
          have ht2 : x a b ≤ x a u + x u b := hx.tri a u b
          rw [hx.symm a u] at ht2
          dsimp only [δ, lpEdgeCost]
          simp only [haC, hbC, ↓reduceIte, true_and, not_true_eq_false, and_false, true_or]
          cases G.plus a b <;> simp <;> linarith
        calc ∑ a ∈ A, ∑ b ∈ B, δ (a, b)
            ≤ ∑ a ∈ A, ∑ _b ∈ B, (-4 * (1 / 4 - x u a)) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
          _ = -(B.card : ℝ) * (4 * ∑ a ∈ A, (1 / 4 - x u a)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]; ring
      -- `B × B`: for every `e ∈ P_BB`, `δ e ≤ 4*(x u e.1 - 1/4) + 4*(x u e.2 - 1/4)`!
      have hBB_le : ∑ e ∈ P_BB, δ e ≤ (B.card : ℝ) * (4 * ∑ b ∈ B, (x u b - 1 / 4)) := by
        have hpt : ∀ e ∈ P_BB, δ e ≤ 4 * (x u e.1 - 1 / 4) + 4 * (x u e.2 - 1 / 4) := fun e he => by
          have h1B := (Finset.mem_filter.mp he).2.1
          have h2B := (Finset.mem_filter.mp he).2.2
          have h1T : e.1 ∈ T := (Finset.mem_filter.mp h1B).1
          have h2T : e.2 ∈ T := (Finset.mem_filter.mp h2B).1
          have h14 : 1 / 4 < x u e.1 := not_le.mp (Finset.mem_filter.mp h1B).2
          have h24 : 1 / 4 < x u e.2 := not_le.mp (Finset.mem_filter.mp h2B).2
          have h1C : e.1 ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem h1T
          have h2C : e.2 ∈ C := by rw [hCeq]; exact Finset.mem_insert_of_mem h2T
          have htri : x e.1 e.2 ≤ x e.1 u + x u e.2 := hx.tri e.1 u e.2
          rw [hx.symm e.1 u] at htri
          dsimp only [δ, lpEdgeCost]
          simp only [h1C, h2C, ↓reduceIte, true_and, not_true_eq_false, and_false, true_or]
          cases G.plus e.1 e.2
          · simp; linarith [hx.le_one e.1 e.2]
          · simp; linarith [hx.nonneg e.1 e.2]
        have hsum_pairs : ∑ e ∈ P_BB, (4 * (x u e.1 - 1 / 4) + 4 * (x u e.2 - 1 / 4)) ≤
            (B.card : ℝ) * (4 * ∑ b ∈ B, (x u b - 1 / 4)) := by
          -- Bound by half the sum over all `(b1, b2) ∈ B ×ˢ B` (`x u b - 1/4 ≥ 0`)!
          let g : Fin n → ℝ := fun b => 4 * (x u b - 1 / 4)
          have hg_nn : ∀ b ∈ B, 0 ≤ g b := fun b hb => by
            dsimp only [g]; linarith [not_le.mp (Finset.mem_filter.mp hb).2]
          have h2eq : 2 * ∑ e ∈ P_BB, (g e.1 + g e.2) ≤ ∑ b1 ∈ B, ∑ b2 ∈ B, (g b1 + g b2) := by
            let ltB := (B ×ˢ B).filter fun p : Fin n × Fin n => p.1 < p.2
            let gtB := (B ×ˢ B).filter fun p : Fin n × Fin n => p.2 < p.1
            have hlt_eq : ltB = P_BB := by
              ext p; simp only [ltB, P_BB, unorderedPairsIn, unorderedPairs, Finset.mem_filter,
                Finset.mem_product, Finset.mem_univ, true_and]; tauto
            have hgt_eq : ∑ p ∈ gtB, (g p.1 + g p.2) = ∑ p ∈ ltB, (g p.1 + g p.2) := by
              refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; simp only [gtB, ltB, Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
              · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro p hp; simp only [gtB, ltB, Finset.mem_filter, Finset.mem_product] at hp ⊢
                exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
              · intro p _; ring
            have hdisj : Disjoint ltB gtB := by
              rw [Finset.disjoint_left]; intro p h1 h2
              exact lt_irrefl _ (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
            have hsub : ltB ∪ gtB ⊆ B ×ˢ B :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              add_nonneg (hg_nn p.1 (Finset.mem_product.mp hp).1)
                (hg_nn p.2 (Finset.mem_product.mp hp).2)
            rw [Finset.sum_union hdisj, hgt_eq, hlt_eq, Finset.sum_product] at hsum_sub
            linarith
          have hbox : ∑ b1 ∈ B, ∑ b2 ∈ B, (g b1 + g b2) = 2 * (B.card : ℝ) * ∑ b ∈ B, g b := by
            calc ∑ b1 ∈ B, ∑ b2 ∈ B, (g b1 + g b2)
                = ∑ b1 ∈ B, ((B.card : ℝ) * g b1 + ∑ b2 ∈ B, g b2) := by
                    refine Finset.sum_congr rfl fun b1 _ => ?_
                    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              _ = (B.card : ℝ) * ∑ b1 ∈ B, g b1 + (B.card : ℝ) * ∑ b2 ∈ B, g b2 := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              _ = 2 * (B.card : ℝ) * ∑ b ∈ B, g b := by ring
          have hgsum : ∑ b ∈ B, g b = 4 * ∑ b ∈ B, (x u b - 1 / 4) := by
            dsimp only [g]; rw [← Finset.mul_sum]
          rw [hbox, hgsum] at h2eq
          change ∑ e ∈ P_BB, (g e.1 + g e.2) ≤ _
          linarith
        exact le_trans (Finset.sum_le_sum hpt) hsum_pairs
      -- Combine `A × A`, `A × B`, and `B × B`!
      have hdiff_AB : ∑ b ∈ B, (x u b - 1 / 4) - ∑ a ∈ A, (1 / 4 - x u a) =
          ∑ v ∈ T, x u v - (1 / 4 : ℝ) * (T.card : ℝ) := by
        have hTcard : (T.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
          rw [← hAB_un, Finset.card_union_of_disjoint hAB_disj, Nat.cast_add]
        have hTsum : ∑ v ∈ T, x u v = ∑ a ∈ A, x u a + ∑ b ∈ B, x u b := by
          rw [← hAB_un, Finset.sum_union hAB_disj]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        linarith
      have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    -- Part 5 (`P_OO`): every pair lies in `O × O` (disjoint from `C`), so `δ e = 0`!
    have h5_eq : ∑ e ∈ P_OO, δ e = 0 := by
      apply Finset.sum_eq_zero; intro e he
      have h1nC : e.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.1).2
      have h2nC : e.2 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2).2
      dsimp only [δ]; simp [h1nC, h2nC]
    linarith

/-- Recursive deterministic `CGW '05` ball-growing clustering assigning each vertex in `S` its
cluster representative (`S.min' hne`), leaving vertices outside `S` unchanged. -/
noncomputable def cgwBallCluster {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    Clustering n :=
  if h : S.Nonempty then
    let u := S.min' h
    let C := cgwStepCluster x S u
    let cRem := cgwBallCluster x (S \ C)
    fun v => if v ∈ C then u else cRem v
  else id
termination_by S.card
decreasing_by
  have hu : S.min' h ∈ S := Finset.min'_mem S h
  have huC : S.min' h ∈ cgwStepCluster x S (S.min' h) := (cgwStepCluster_spec x hu).1
  exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub => (Finset.mem_sdiff.mp (hsub hu)).2 huC⟩

/-- Disagreement count restricted to unordered pairs inside `S`. -/
def disagreeCountIn {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ unorderedPairsIn S, if isDisagreeEdge G c e = true then (1 : ℝ) else 0

/-- Cluster identifiers produced by `cgwBallCluster x S` on vertices of `S` always lie inside `S`. -/
theorem cgwBallCluster_mem {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    ∀ v ∈ S, cgwBallCluster x S v ∈ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro v hv
    have hne : S.Nonempty := ⟨v, hv⟩
    rw [cgwBallCluster, dite_eq_left_of_eq_true (eq_true hne)]
    let u := S.min' hne
    let C := cgwStepCluster x S u
    have hu : u ∈ S := Finset.min'_mem S hne
    have hCspec := cgwStepCluster_spec x hu
    change (if v ∈ C then u else cgwBallCluster x (S \ C) v) ∈ S
    by_cases hvC : v ∈ C
    · simp only [hvC, ↓reduceIte]; exact hu
    · simp only [hvC, ↓reduceIte]
      have hlt : (S \ C).card < k :=
        hn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs => (Finset.mem_sdiff.mp (hs hu)).2 hCspec.1⟩
      exact (Finset.mem_sdiff.mp (ih _ hlt (S \ C) rfl v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩))).1

/-- **`CGW '05` Inductive Ball-Growing `4`-Approximation (`cgw05_ball_cluster_le_four_lp`):**
For every subset `S`, `disagreeCountIn G (cgwBallCluster x S) S ≤ 4 * lpBudget G x S`. -/
theorem cgw05_ball_cluster_le_four_lp {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) (S : Finset (Fin n)) :
    disagreeCountIn G (cgwBallCluster x S) S ≤ 4 * lpBudget G x S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · let u := S.min' hne
      let C := cgwStepCluster x S u
      have hu : u ∈ S := Finset.min'_mem S hne
      have hCspec := cgwStepCluster_spec x hu
      have hlt : (S \ C).card < k :=
        hn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset, fun hs => (Finset.mem_sdiff.mp (hs hu)).2 hCspec.1⟩
      have hrec := ih _ hlt (S \ C) rfl
      have hstep := cgw05_ball_step_le_four_lp G hx hu
      -- Decompose `disagreeCountIn G (cgwBallCluster x S) S` into `stepDisagreeCost + disagreeCountIn (S \ C)`!
      have hdecomp : disagreeCountIn G (cgwBallCluster x S) S =
          stepDisagreeCost G S C + disagreeCountIn G (cgwBallCluster x (S \ C)) (S \ C) := by
        unfold disagreeCountIn stepDisagreeCost
        have hsub : unorderedPairsIn (S \ C) ⊆ unorderedPairsIn S := by
          intro e he; simp only [unorderedPairsIn, Finset.mem_filter, Finset.mem_sdiff] at he ⊢
          exact ⟨he.1, he.2.1.1, he.2.2.1⟩
        rw [← Finset.sum_sdiff hsub, add_comm]
        have hrem_eq : ∑ e ∈ unorderedPairsIn (S \ C),
            (if isDisagreeEdge G (cgwBallCluster x S) e = true then (1 : ℝ) else 0) =
            ∑ e ∈ unorderedPairsIn (S \ C),
              (if isDisagreeEdge G (cgwBallCluster x (S \ C)) e = true then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h1nC : e.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.1).2
          have h2nC : e.2 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2).2
          have he1 : cgwBallCluster x S e.1 = cgwBallCluster x (S \ C) e.1 := by
            rw [cgwBallCluster, dite_eq_left_of_eq_true (eq_true hne)]; simp [C, u, h1nC]
          have he2 : cgwBallCluster x S e.2 = cgwBallCluster x (S \ C) e.2 := by
            rw [cgwBallCluster, dite_eq_left_of_eq_true (eq_true hne)]; simp [C, u, h2nC]
          unfold isDisagreeEdge; rw [he1, he2]
        have htouch_eq : ∑ e ∈ unorderedPairsIn S \ unorderedPairsIn (S \ C),
            (if isDisagreeEdge G (cgwBallCluster x S) e = true then (1 : ℝ) else 0) =
            ∑ e ∈ unorderedPairsIn S,
              if (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
                 (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))
              then (1 : ℝ) else 0 := by
          rw [← Finset.sum_sdiff hsub]
          have h0 : ∑ e ∈ unorderedPairsIn (S \ C),
              (if (G.plus e.1 e.2 = false ∧ e.1 ∈ C ∧ e.2 ∈ C) ∨
                  (G.plus e.1 e.2 = true ∧ ((e.1 ∈ C ∧ e.2 ∉ C) ∨ (e.1 ∉ C ∧ e.2 ∈ C)))
               then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro e he
            have h1nC : e.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.1).2
            have h2nC : e.2 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2).2
            simp [h1nC, h2nC]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun e he => ?_
          have h1S : e.1 ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.1
          have h2S : e.2 ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.2
          have hor : e.1 ∈ C ∨ e.2 ∈ C := by
            by_contra hnor; push Not at hnor
            exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1,
                Finset.mem_sdiff.mpr ⟨h1S, hnor.1⟩, Finset.mem_sdiff.mpr ⟨h2S, hnor.2⟩⟩)
          have hsame_iff : cgwBallCluster x S e.1 = cgwBallCluster x S e.2 ↔ (e.1 ∈ C ∧ e.2 ∈ C) := by
            have hval : ∀ w : Fin n,
                cgwBallCluster x S w = if w ∈ C then u else cgwBallCluster x (S \ C) w := fun w => by
              rw [cgwBallCluster, dite_eq_left_of_eq_true (eq_true hne)]
            rw [hval e.1, hval e.2]
            rcases hor with h1C | h2C
            · by_cases h2C : e.2 ∈ C
              · simp [h1C, h2C]
              · simp only [h1C, h2C, ↓reduceIte, and_false, iff_false]
                intro heq
                have hmem := cgwBallCluster_mem x (S \ C) e.2 (Finset.mem_sdiff.mpr ⟨h2S, h2C⟩)
                exact (Finset.mem_sdiff.mp hmem).2 (heq ▸ hCspec.1)
            · by_cases h1C : e.1 ∈ C
              · simp [h1C, h2C]
              · simp only [h1C, h2C, ↓reduceIte, false_and, iff_false]
                intro heq
                have hmem := cgwBallCluster_mem x (S \ C) e.1 (Finset.mem_sdiff.mpr ⟨h1S, h1C⟩)
                exact (Finset.mem_sdiff.mp hmem).2 (heq.symm ▸ hCspec.1)
          unfold isDisagreeEdge
          cases G.plus e.1 e.2 <;> by_cases h1 : e.1 ∈ C <;> by_cases h2 : e.2 ∈ C
          all_goals (simp [hsame_iff, h1, h2]; try tauto)
        rw [hrem_eq, htouch_eq]; ring
      linarith
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have h0 : unorderedPairsIn (∅ : Finset (Fin n)) = ∅ := by ext e; simp [unorderedPairsIn]
      rw [disagreeCountIn, lpBudget, h0, Finset.sum_empty, Finset.sum_empty, mul_zero]

/-- **`CGW '05` Global Deterministic `4`-Approximation Theorem
(`cgw05_deterministic_ball_four_approx`):**
For every complete `{+, -}` graph `G` and every feasible pairwise triangle-LP solution `x`, the
deterministic ball-growing clustering `c = cgwBallCluster x Finset.univ` achieves
`(disagreeCount G c : ℝ) ≤ 4 * pairwiseLPVal G x` (and hence `(optDisagree G : ℝ) ≤ 4 * pairwiseLPVal G x`). -/
theorem cgw05_deterministic_ball_four_approx {n : ℕ} (G : SignedCompleteGraph n)
    {x : Fin n → Fin n → ℝ} (hx : PairwiseLPFeasible x) :
    (disagreeCount G (cgwBallCluster x Finset.univ) : ℝ) ≤ 4 * pairwiseLPVal G x ∧
    (optDisagree G : ℝ) ≤ 4 * pairwiseLPVal G x := by
  have h := cgw05_ball_cluster_le_four_lp G hx Finset.univ
  have heq : disagreeCountIn G (cgwBallCluster x Finset.univ) Finset.univ =
      (disagreeCount G (cgwBallCluster x Finset.univ) : ℝ) := by
    unfold disagreeCountIn disagreeCount unorderedPairsIn
    have huniv : ((unorderedPairs n).filter fun e =>
        e.1 ∈ (Finset.univ : Finset (Fin n)) ∧ e.2 ∈ (Finset.univ : Finset (Fin n))) =
        unorderedPairs n := by ext e; simp
    rw [huniv, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [heq] at h
  have hopt : (optDisagree G : ℝ) ≤ (disagreeCount G (cgwBallCluster x Finset.univ) : ℝ) := by
    exact_mod_cast optDisagree_le G (cgwBallCluster x Finset.univ)
  exact ⟨h, le_trans hopt h⟩

/-! ## Section 2: `CGW '05` Complete-Graph `APX`-Hardness via Quantitative Gap-`3DM` Reduction -/

/-- **Unconditional `K_{2,2}`-Free Non-Triangle Excess Lower Bound
(`k22Free_nonTriangle_excess_ge_card`):**
In **any** `K_{2,2}`-free signed complete graph `G` (zero degree assumption required!), every
nonempty cluster `C` that is NOT a `+`-triangle (`K_3`) has excess at least its cardinality:
`C.card ≤ clusterExcess G C` (equivalently `2 * clusterDegSum G C ≤ C.card * C.card`)! -/
theorem k22Free_nonTriangle_excess_ge_card {n : ℕ} (G : SignedCompleteGraph n)
    (hK22 : IsK22Free G) (C : Finset (Fin n)) (hC : C.Nonempty)
    (hnotTri : ¬ (C.card = 3 ∧ clusterPlusEdges G C = 3)) :
    C.card ≤ clusterExcess G C := by
  set s := C.card with hs_def
  set D := clusterDegSum G C with hD_def
  have hs1 : 1 ≤ s := Finset.card_pos.mpr hC
  have hD_even : D = 2 * clusterPlusEdges G C := clusterDegSum_eq_two_mul_clusterPlusEdges G C
  have hdeg_le : ∀ v ∈ C, clusterDeg G C v ≤ s - 1 := fun v hv => by
    have hsub : C.filter (fun u => G.plus v u = true) ⊆ C.erase v := fun u hu => by
      simp only [Finset.mem_filter] at hu
      refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
      intro heq; subst heq; rw [G.plus_irrefl] at hu; cases hu.2
    have hc := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hv] at hc
  have hD_ub : D ≤ s * (s - 1) := by
    calc D = ∑ v ∈ C, clusterDeg G C v := rfl
      _ ≤ ∑ _v ∈ C, (s - 1) := Finset.sum_le_sum fun v hv => hdeg_le v hv
      _ = s * (s - 1) := by simp [hs_def]
  have hcs := nat_cauchy_schwarz C (clusterDeg G C)
  have hcherry := k22Free_cherry_bound G hK22 C
  have hsq_eq : ∑ v ∈ C, clusterDeg G C v ^ 2 =
      (∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1)) + D := by
    rw [hD_def, clusterDegSum, ← Finset.sum_add_distrib]
    congr 1; funext v; cases clusterDeg G C v with | zero => simp | succ k => simp; ring
  have hD_quad : D ^ 2 ≤ s * (s * (s - 1) + D) := by
    calc D ^ 2 ≤ s * ∑ v ∈ C, clusterDeg G C v ^ 2 := hcs
      _ = s * ((∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1)) + D) := by rw [hsq_eq]
      _ ≤ s * (s * (s - 1) + D) := Nat.mul_le_mul_left s (Nat.add_le_add_right hcherry D)
  have h2D_le : 2 * D ≤ s * s := by
    by_cases hs6 : 6 ≤ s
    · by_contra hgt; push Not at hgt
      have h1 : 4 * D ^ 2 ≤ 4 * s ^ 2 * (s - 1) + 4 * s * D := by nlinarith
      have h2D_ge : s * s + 1 ≤ 2 * D := by omega
      have h2s_le : 2 * s ≤ 2 * D := by nlinarith
      have hprod : (s * s) * (s * s - 2 * s) ≤ (2 * D) * (2 * D - 2 * s) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsub_eq : (2 * D) * (2 * D - 2 * s) = 4 * D ^ 2 - 4 * s * D := by
        rw [Nat.mul_sub_left_distrib]; ring_nf
      have h4le : 4 * s * D ≤ 4 * D ^ 2 := by nlinarith
      have hgap : 4 * s ^ 2 * (s - 1) < (s * s) * (s * s - 2 * s) := by
        have hss2 : s * (s - 2) = s * s - 2 * s := by
          rw [Nat.mul_sub_left_distrib]; ring_nf
        have hlt : 4 * (s - 1) < s * (s - 2) := by
          have hs2 : s - 2 + 2 = s := by omega
          have hs1' : s - 1 + 1 = s := by omega
          nlinarith
        rw [← hss2]
        have hs2pos : 0 < s * s := by positivity
        nlinarith
      omega
    · rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
          hs | hs | hs | hs | hs
      · rw [hs] at hD_ub ⊢; omega
      · rw [hs] at hD_ub ⊢; omega
      · rw [hs] at hD_ub hnotTri ⊢; omega
      · rw [hs] at hD_quad ⊢; have : D ≤ 9 := by nlinarith
        omega
      · rw [hs] at hD_quad ⊢; nlinarith
  unfold clusterExcess; rw [← hs_def, ← hD_def]
  have hmul : s * (s + 1) = s * s + s := by ring
  omega

/-- A partial `3DM` matching of size `k` in `inst`: `k` triple indices in `inst.triples` that are
pairwise disjoint on all three ground coordinates (`W`, `X`, `Y`). -/
def HasPartial3DM (inst : ThreeDMInst) (k : ℕ) : Prop :=
  ∃ tOf : Fin k → Fin inst.triples.length,
    Function.Injective (fun i => (inst.triples[(tOf i).val]'(tOf i).isLt).1) ∧
    Function.Injective (fun i => (inst.triples[(tOf i).val]'(tOf i).isLt).2.1) ∧
    Function.Injective (fun i => (inst.triples[(tOf i).val]'(tOf i).isLt).2.2)

/-- Number of vertices in `G` whose cluster under `c` is NOT a `+`-triangle `K_3`. -/
def nonTriVerts {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    ¬ ((clusterOf c (c v)).card = 3 ∧ clusterPlusEdges G (clusterOf c (c v)) = 3)

/-- Total non-triangle vertex count is bounded by `∑ k, clusterExcess G (clusterOf c k)`. -/
theorem nonTriVerts_card_le_excess {n : ℕ} (G : SignedCompleteGraph n) (hK22 : IsK22Free G)
    (c : Clustering n) :
    (nonTriVerts G c).card ≤ ∑ k : Fin n, clusterExcess G (clusterOf c k) := by
  have hfib : (nonTriVerts G c).card =
      ∑ k : Fin n, ((nonTriVerts G c).filter fun v => c v = k).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => (Finset.card_eq_sum_ones _).symm
  rw [hfib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases htri : (clusterOf c k).card = 3 ∧ clusterPlusEdges G (clusterOf c k) = 3
  · have hemp : (nonTriVerts G c).filter (fun v => c v = k) = ∅ := by
      ext v; simp only [Finset.mem_filter, nonTriVerts, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hnot, rfl⟩; exact hnot htri
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hne : (clusterOf c k).Nonempty
    · have hsub : (nonTriVerts G c).filter (fun v => c v = k) ⊆ clusterOf c k := fun v hv => by
        simp [clusterOf, (Finset.mem_filter.mp hv).2]
      exact le_trans (Finset.card_le_card hsub) (k22Free_nonTriangle_excess_ge_card G hK22 _ hne htri)
    · have hemp : (nonTriVerts G c).filter (fun v => c v = k) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h; exact hne ⟨v, by simp [clusterOf, h.2]⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Local partner extraction for any single vertex `u` whose own cluster `clusterOf c (c u)` is a
`+`-triangle `K_3` (does not require the rest of the graph to be triangle-partitioned!). -/
private theorem local_tri_partners {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) (u : Fin n)
    (htri : (clusterOf c (c u)).card = 3 ∧ clusterPlusEdges G (clusterOf c (c u)) = 3) :
    ∃ v w : Fin n, v ≠ u ∧ w ≠ u ∧ v ≠ w ∧ c v = c u ∧ c w = c u ∧
      G.plus u v = true ∧ G.plus v w = true ∧ G.plus u w = true ∧
      ∀ z : Fin n, c z = c u → z = u ∨ z = v ∨ z = w := by
  let C := clusterOf c (c u)
  have huC : u ∈ C := by simp [C, clusterOf]
  have her : (C.erase u).card = 2 := by rw [Finset.card_erase_of_mem huC, htri.1]
  rcases Finset.card_eq_two.mp her with ⟨v, w, hvw, hCeq⟩
  have hvE : v ∈ C.erase u := by rw [hCeq]; simp
  have hwE : w ∈ C.erase u := by rw [hCeq]; simp
  have hvC : v ∈ C := Finset.mem_of_mem_erase hvE
  have hwC : w ∈ C := Finset.mem_of_mem_erase hwE
  have hvu : v ≠ u := Finset.ne_of_mem_erase hvE
  have hwu : w ≠ u := Finset.ne_of_mem_erase hwE
  have hC3 : C = {u, v, w} := by
    ext z; by_cases hzu : z = u
    · subst hzu; simp [huC]
    · rw [show z ∈ C ↔ z ∈ C.erase u from (Finset.mem_erase.trans (by simp [hzu])).symm, hCeq]
      simp [hzu]
  have hminus0 : clusterMinusEdges G C = 0 := by
    have hp := two_mul_clusterPairs_eq G C; rw [htri.1, htri.2] at hp; omega
  have hall_plus : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.plus a b = true := fun a ha b hb hab => by
    cases hpl : G.plus a b
    · exfalso; rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hm : (a, b) ∈ (unorderedPairs n).filter
            (fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false) := by
          simp [unorderedPairs, hlt, ha, hb, hpl]
        have := Finset.card_pos.mpr ⟨_, hm⟩; unfold clusterMinusEdges at hminus0; omega
      · have hm : (b, a) ∈ (unorderedPairs n).filter
            (fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false) := by
          simp [unorderedPairs, hgt, ha, hb, G.plus_symm, hpl]
        have := Finset.card_pos.mpr ⟨_, hm⟩; unfold clusterMinusEdges at hminus0; omega
    · rfl
  exact ⟨v, w, hvu, hwu, hvw, by simpa [C, clusterOf] using hvC, by simpa [C, clusterOf] using hwC,
    hall_plus u huC v hvC hvu.symm, hall_plus v hvC w hwC hvw, hall_plus u huC w hwC hwu.symm,
    fun z hz => by
      have hzC : z ∈ C := by simpa [C, clusterOf] using hz
      rw [hC3] at hzC; simpa using hzC⟩

/-- Local all-or-nothing propagation inside a single intact gadget `t` whose private ring vertices
`3..12` all lie in `+`-triangle clusters of `c`! -/
private theorem local_gadget_on_propagates (inst : ThreeDMInst)
    (c : Clustering (pinwheelNumVerts inst)) (t : Fin inst.triples.length)
    (hintact : ∀ r : Fin 24, 3 ≤ r.val → embedGadget inst t r ∉ nonTriVerts (pinwheelGraph inst) c)
    (h03 : c (embedGadget inst t 0) = c (embedGadget inst t 3) ∨
           c (embedGadget inst t 0) = c (embedGadget inst t 4)) :
    c (embedGadget inst t 0) = c (embedGadget inst t 3) ∧
    c (embedGadget inst t 1) = c (embedGadget inst t 7) ∧
    c (embedGadget inst t 2) = c (embedGadget inst t 11) := by
  let E := embedGadget inst t
  have hring_tri : ∀ r : Fin 24, 3 ≤ r.val →
      ∃ b c' : Fin 24, c (E b) = c (E r) ∧ c (E c') = c (E r) ∧
        pinwheelAdj24 r b = true ∧ pinwheelAdj24 b c' = true ∧ pinwheelAdj24 r c' = true ∧
        ∀ z : Fin (pinwheelNumVerts inst), c z = c (E r) → z = E r ∨ z = E b ∨ z = E c' := by
    intro r hr
    have htr : (clusterOf c (c (E r))).card = 3 ∧
        clusterPlusEdges (pinwheelGraph inst) (clusterOf c (c (E r))) = 3 := by
      have hnm := hintact r hr; simp [nonTriVerts] at hnm; exact hnm
    obtain ⟨v, w, _, _, _, hcv, hcw, huv, hvw, huw, huniq⟩ :=
      local_tri_partners (pinwheelGraph inst) c (E r) htr
    obtain ⟨t', a', b', c', ha, hb, hc, hab, hbc, hac⟩ :=
      pinwheelGraph_triangle_in_gadget inst huv hvw huw
    have ha'_3 : 3 ≤ a'.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst hr (by omega) ha
    obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst hr ha'_3 ha
    exact ⟨b', c', by dsimp only [E]; rw [← hb]; exact hcv,
      by dsimp only [E]; rw [← hc]; exact hcw, hab, hbc, hac, fun z hz => by
      rcases huniq z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hb))
      · exact Or.inr (Or.inr (h.trans hc))⟩
  have hstep : ∀ (r x1 x2 y1 y2 : Fin 24), 3 ≤ r.val →
      (∀ b c' : Fin 24, pinwheelAdj24 r b = true → pinwheelAdj24 b c' = true →
        pinwheelAdj24 r c' = true →
        (b = x1 ∧ c' = x2) ∨ (b = x2 ∧ c' = x1) ∨ (b = y1 ∧ c' = y2) ∨ (b = y2 ∧ c' = y1)) →
      (r ≠ x1 ∧ r ≠ x2 ∧ r ≠ y1 ∧ r ≠ y2 ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2) →
      ((c (E r) = c (E x1) → c (E r) = c (E x2) ∧ c (E r) ≠ c (E y1) ∧ c (E r) ≠ c (E y2)) ∧
       (c (E r) ≠ c (E x1) → c (E r) = c (E y1) ∧ c (E r) = c (E y2) ∧ c (E r) ≠ c (E x2))) := by
    rintro r x1 x2 y1 y2 hr hcls ⟨hrx1, hrx2, hry1, hry2, hx1y1, hx1y2, hx2y1, hx2y2⟩
    obtain ⟨b, c', hcb, hcc', hab, hbc, hac, huniq⟩ := hring_tri r hr
    have hcases := hcls b c' hab hbc hac; have hinj := embedGadget_injective inst t
    have hnot : ∀ {u1 u2 z : Fin 24}, (∀ w, c w = c (E r) → w = E r ∨ w = E u1 ∨ w = E u2) →
        r ≠ z → u1 ≠ z → u2 ≠ z → c (E r) ≠ c (E z) := by
      intro u1 u2 z hu h1 h2 h3 heq
      rcases hu (E z) heq.symm with h' | h' | h'
      · exact h1 (hinj h').symm
      · exact h2 (hinj h').symm
      · exact h3 (hinj h').symm
    constructor
    · intro heq; rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hcc'.symm, hnot huniq hry1 hx1y1 hx2y1, hnot huniq hry2 hx1y2 hx2y2⟩
      · exact ⟨hcb.symm, hnot huniq hry1 hx2y1 hx1y1, hnot huniq hry2 hx2y2 hx1y2⟩
      · exact absurd heq (hnot huniq hrx1 hx1y1.symm hx1y2.symm)
      · exact absurd heq (hnot huniq hrx1 hx1y2.symm hx1y1.symm)
    · intro hne; rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hcb.symm hne
      · exact absurd hcc'.symm hne
      · exact ⟨hcb.symm, hcc'.symm, hnot huniq hrx2 hx2y1.symm hx2y2.symm⟩
      · exact ⟨hcc'.symm, hcb.symm, hnot huniq hrx2 hx2y2.symm hx2y1.symm⟩
  have hR := pinwheelAdj24_ring_two_tris
  have s3 := hstep 3 0 4 14 23 (by decide) (fun b c' h1 h2 h3 => (hR 3 b c' h1 h2 h3).1 rfl) (by decide)
  have s4 := hstep 4 0 3 5 18 (by decide) (fun b c' h1 h2 h3 => (hR 4 b c' h1 h2 h3).2.1 rfl) (by decide)
  have s5 := hstep 5 4 18 6 15 (by decide) (fun b c' h1 h2 h3 => (hR 5 b c' h1 h2 h3).2.2.1 rfl) (by decide)
  have s6 := hstep 6 5 15 7 19 (by decide) (fun b c' h1 h2 h3 => (hR 6 b c' h1 h2 h3).2.2.2.1 rfl) (by decide)
  have s7 := hstep 7 1 8 6 19 (by decide) (fun b c' h1 h2 h3 => (hR 7 b c' h1 h2 h3).2.2.2.2.1 rfl) (by decide)
  have s8 := hstep 8 1 7 9 20 (by decide) (fun b c' h1 h2 h3 => (hR 8 b c' h1 h2 h3).2.2.2.2.2.1 rfl) (by decide)
  have s9 := hstep 9 8 20 10 16 (by decide) (fun b c' h1 h2 h3 => (hR 9 b c' h1 h2 h3).2.2.2.2.2.2.1 rfl) (by decide)
  have s10 := hstep 10 9 16 11 21 (by decide)
    (fun b c' h1 h2 h3 => (hR 10 b c' h1 h2 h3).2.2.2.2.2.2.2.1 rfl) (by decide)
  have s11 := hstep 11 2 12 10 21 (by decide)
    (fun b c' h1 h2 h3 => (hR 11 b c' h1 h2 h3).2.2.2.2.2.2.2.2.1 rfl) (by decide)
  have h30 : c (E 3) = c (E 0) := by
    rcases h03 with h | h
    · exact h.symm
    · exact (s4.1 h.symm).1.symm.trans h.symm
  have h45 := (s4.1 ((s3.1 h30).1.symm.trans h30)).2.1
  have h67 := (s6.1 (s5.2 (Ne.symm h45)).1.symm).2.1
  have h71 : c (E 7) = c (E 1) := by by_contra hne; exact h67 (s7.2 hne).1.symm
  have h89 := (s8.1 ((s7.1 h71).1.symm.trans h71)).2.1
  have h1011 := (s10.1 (s9.2 (Ne.symm h89)).1.symm).2.1
  have h112 : c (E 11) = c (E 2) := by by_contra hne; exact h1011 (s11.2 hne).1.symm
  exact ⟨h30.symm, h71.symm, h112.symm⟩

/-- Local helper: `.val` of `embedGadget` on each of the four regions (`0`, `1`, `2`, `≥ 3`). -/
private theorem m4_embedGadget_val_cases (inst : ThreeDMInst) (t : Fin inst.triples.length)
    (loc : Fin 24) :
    (loc.val = 0 → (embedGadget inst t loc).val = (inst.triples[t.val]'t.isLt).1.val) ∧
    (loc.val = 1 → (embedGadget inst t loc).val = inst.m + (inst.triples[t.val]'t.isLt).2.1.val) ∧
    (loc.val = 2 → (embedGadget inst t loc).val = 2 * inst.m + (inst.triples[t.val]'t.isLt).2.2.val) ∧
    (3 ≤ loc.val → (embedGadget inst t loc).val = 3 * inst.m + 21 * t.val + (loc.val - 3)) := by
  refine ⟨fun h => by unfold embedGadget; simp [h], fun h => by unfold embedGadget; simp [h],
    fun h => by unfold embedGadget; simp [h], fun h => by
      unfold embedGadget; simp [show loc.val ≠ 0 by omega, show loc.val ≠ 1 by omega,
        show loc.val ≠ 2 by omega]⟩

/-- Local helper: `embedGadget inst t loc` lies in the private range `≥ 3 * m` iff `3 ≤ loc.val`. -/
private theorem m4_embedGadget_isPriv_iff (inst : ThreeDMInst) (t : Fin inst.triples.length)
    (loc : Fin 24) :
    3 * inst.m ≤ (embedGadget inst t loc).val ↔ 3 ≤ loc.val := by
  have hc := m4_embedGadget_val_cases inst t loc
  have h1 := (inst.triples[t.val]'t.isLt).1.isLt
  have h2 := (inst.triples[t.val]'t.isLt).2.1.isLt
  have h3 := (inst.triples[t.val]'t.isLt).2.2.isLt
  by_cases hl : 3 ≤ loc.val
  · rw [hc.2.2.2 hl]; omega
  · rcases (show loc.val = 0 ∨ loc.val = 1 ∨ loc.val = 2 by omega) with h | h | h
    · rw [hc.1 h]; omega
    · rw [hc.2.1 h]; omega
    · rw [hc.2.2.1 h]; omega

/-- **`CGW '05` Quantitative Gap-Preserving Soundness Theorem
(`cgw05_pinwheel_quantitative_soundness`):**
If `pinwheelGraph inst` admits a clustering with `disagreeCount ≤ 24 * T - 3 * m + Δ`, then `inst`
admits a partial `3DM` matching of size at least **`m - 4 * Δ`**! -/
theorem cgw05_pinwheel_quantitative_soundness (inst : ThreeDMInst)
    (hle : inst.m ≤ inst.triples.length) (Δ : ℕ)
    (hopt : optDisagree (pinwheelGraph inst) ≤ 24 * inst.triples.length - 3 * inst.m + Δ) :
    HasPartial3DM inst (inst.m - 4 * Δ) := by
  set m := inst.m; set T := inst.triples.length; set N := pinwheelNumVerts inst
  by_cases hm0 : m = 0
  · have hz : inst.m - 4 * Δ = 0 := by omega
    rw [hz]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hTpos : 0 < T := by omega
  obtain ⟨c, hc_opt⟩ := exists_optDisagree (pinwheelGraph inst)
  have hK22 := pinwheelGraph_k22Free inst
  have hE := pinwheelGraph_plusEdgeCount inst
  have hex := k22Free_disagree_excess_eq (pinwheelGraph inst) hK22 c
  have hN : N = 3 * m + 21 * T := rfl
  have hnonTri_le : (nonTriVerts (pinwheelGraph inst) c).card ≤ 2 * Δ := by
    have h1 := nonTriVerts_card_le_excess (pinwheelGraph inst) hK22 c
    omega
  -- Split `nonTriVerts` into ground vertices (`< 3*m`) and private vertices (`≥ 3*m`)!
  let badW : Finset (Fin m) := Finset.univ.filter fun w =>
    (⟨w.val, by have := w.isLt; unfold N pinwheelNumVerts; omega⟩ : Fin N) ∈
      nonTriVerts (pinwheelGraph inst) c
  let badPriv := (nonTriVerts (pinwheelGraph inst) c).filter fun v => 3 * m ≤ v.val
  let badGad : Finset (Fin T) := badPriv.image fun v =>
    if hv : 3 * m ≤ v.val then (decodePrivate inst v hv).1 else ⟨0, hTpos⟩
  have hbad_sum : badW.card + badGad.card ≤ 2 * Δ := by
    let badW_emb := badW.image fun w =>
      (⟨w.val, by have := w.isLt; unfold N pinwheelNumVerts; omega⟩ : Fin N)
    have hdisj : Disjoint badW_emb badPriv := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w, _, rfl⟩
      have h3m := (Finset.mem_filter.mp h2).2; dsimp at h3m; have := w.isLt; omega
    have hsub : badW_emb ∪ badPriv ⊆ nonTriVerts (pinwheelGraph inst) c := by
      refine Finset.union_subset ?_ (Finset.filter_subset _ _)
      intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
    have h1 : badW.card = badW_emb.card :=
      (Finset.card_image_of_injective badW fun _ _ h =>
        Fin.ext (by simpa using congrArg Fin.val h)).symm
    have h2 : badGad.card ≤ badPriv.card := Finset.card_image_le
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h3
    omega
  -- For every good `w ∉ badW`, extract its covering gadget `tOf w`!
  have hcov_good : ∀ w : Fin m, w ∉ badW →
      ∃ t : Fin T, (inst.triples[t.val]'t.isLt).1 = w ∧
        (c (embedGadget inst t 0) = c (embedGadget inst t 3) ∨
         c (embedGadget inst t 0) = c (embedGadget inst t 4)) ∧
        ∀ t' : Fin T,
          (c (embedGadget inst t' 0) = c (embedGadget inst t' 3) ∨
           c (embedGadget inst t' 0) = c (embedGadget inst t' 4)) →
          (inst.triples[t'.val]'t'.isLt).1 = w → t' = t := by
    intro w hwn
    let vw : Fin N := ⟨w.val, by have := w.isLt; unfold N pinwheelNumVerts; omega⟩
    have htri_w : (clusterOf c (c vw)).card = 3 ∧
        clusterPlusEdges (pinwheelGraph inst) (clusterOf c (c vw)) = 3 := by
      simp [badW, nonTriVerts] at hwn; exact hwn
    obtain ⟨v, u, _, _, _, hcv, _, huv, hvu, huw, huniq⟩ :=
      local_tri_partners (pinwheelGraph inst) c vw htri_w
    obtain ⟨t, a, b, c', ha, hb, hc', hab, hbc, hac⟩ :=
      pinwheelGraph_triangle_in_gadget inst huv hvu huw
    have ha_0 : a = 0 := by
      have hval := congrArg Fin.val ha; have hc := m4_embedGadget_val_cases inst t a
      have hm1 := (inst.triples[t.val]'t.isLt).1.isLt
      have hm2 := (inst.triples[t.val]'t.isLt).2.1.isLt
      have hm3 := (inst.triples[t.val]'t.isLt).2.2.isLt; have hwlt := w.isLt
      rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ 3 ≤ a.val by omega) with h | h | h | h
      · exact Fin.ext h
      · rw [hc.2.1 h] at hval; dsimp [vw] at hval; omega
      · rw [hc.2.2.1 h] at hval; dsimp [vw] at hval; omega
      · rw [hc.2.2.2 h] at hval; dsimp [vw] at hval; omega
    subst ha_0
    have hw_eq : (inst.triples[t.val]'t.isLt).1 = w := by
      apply Fin.ext; have hval := (congrArg Fin.val ha).symm
      rwa [(m4_embedGadget_val_cases inst t 0).1 rfl] at hval
    have hbc34 := (pinwheelAdj24_ground_tris 0 b c' hab hbc hac).1 rfl
    have h034 : c (embedGadget inst t 0) = c (embedGadget inst t 3) ∨
        c (embedGadget inst t 0) = c (embedGadget inst t 4) := by
      rcases hbc34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by rw [← ha, ← hb]; exact hcv.symm)
      · exact Or.inr (by rw [← ha, ← hb]; exact hcv.symm)
    refine ⟨t, hw_eq, h034, fun t' ht' hw' => ?_⟩
    have hgnd : embedGadget inst t' 0 = vw := by
      apply Fin.ext; rw [(m4_embedGadget_val_cases inst t' 0).1 rfl, hw']
    have hbc_p : 3 ≤ b.val ∧ 3 ≤ c'.val := by
      rcases hbc34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rcases ht' with h3 | h4
    · rcases huniq (embedGadget inst t' 3) (by rw [← h3, hgnd]) with h | h | h
      · exact absurd (h.trans ha) (embedGadget_private_ne_ground inst (by decide) (by decide))
      · exact (embedGadget_private_disjoint inst (by decide) hbc_p.1 (h.trans hb)).1
      · exact (embedGadget_private_disjoint inst (by decide) hbc_p.2 (h.trans hc')).1
    · rcases huniq (embedGadget inst t' 4) (by rw [← h4, hgnd]) with h | h | h
      · exact absurd (h.trans ha) (embedGadget_private_ne_ground inst (by decide) (by decide))
      · exact (embedGadget_private_disjoint inst (by decide) hbc_p.1 (h.trans hb)).1
      · exact (embedGadget_private_disjoint inst (by decide) hbc_p.2 (h.trans hc')).1
  -- Keep all `w ∈ goodW` whose covering gadget `tOf w` is intact (`tOf w ∉ badGad`) AND whose
  -- `x`- and `y`-ground vertices are also NOT in `nonTriVerts`!
  -- Wait: how many `w ∈ Fin m` can have `embedGadget (tOf w) 1 ∈ nonTriVerts` or `2 ∈ nonTriVerts`?
  -- Even cleaner: we don't even need `x`/`y` to be in `nonTriVerts` to prove injectivity!!
  -- Look! Once `tOf w ∉ badGad`, ALL 21 private vertices of `tOf w` are in `+`-triangles!
  -- So `embedGadget (tOf w) 7` IS in a `+`-triangle `{E (tOf w) 1, E (tOf w) 7, E (tOf w) 8}`!
  -- Therefore `clusterOf c (c (E (tOf w) 1)) = clusterOf c (c (E (tOf w) 7))` IS ALREADY A `+`-TRIANGLE!!
  -- OH!! So we ONLY lose `w ∈ badW` OR `tOf w ∈ badGad`, AT MOST `2 * Δ` TOTAL (`≤ 4 * Δ`)!!
  let goodW : Finset (Fin m) := Finset.univ.filter fun w =>
    ∃ hwn : w ∉ badW, (hcov_good w hwn).choose ∉ badGad
  have hgood_card : m - 4 * Δ ≤ goodW.card := by
    -- Inject `Finset.univ \ goodW` into `badW ⊕ badGad`!
    let badAll := (Finset.univ : Finset (Fin m)) \ goodW
    let dropGad := (badAll \ badW).image fun w =>
      if hwn : w ∉ badW then (hcov_good w hwn).choose else ⟨0, hTpos⟩
    have hdrop_sub : dropGad ⊆ badGad := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
      have hwn : w ∉ badW := (Finset.mem_sdiff.mp hw).2
      have hng : w ∉ goodW := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
      rw [dite_eq_left_of_eq_true (eq_true hwn)]
      by_contra hnt; exact hng (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwn, hnt⟩)
    have hdrop_inj : Set.InjOn
        (fun w : Fin m => if hwn : w ∉ badW then (hcov_good w hwn).choose else ⟨0, hTpos⟩)
        ↑(badAll \ badW) := by
      intro w1 hw1 w2 hw2 heq
      have h1 : w1 ∉ badW := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw1)).2
      have h2 : w2 ∉ badW := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hw2)).2
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
      have sp1 := (hcov_good w1 h1).choose_spec.1
      have sp2 := (hcov_good w2 h2).choose_spec.1
      rw [heq] at sp1; exact sp1.symm.trans sp2
    have hcard_drop : (badAll \ badW).card ≤ badGad.card := by
      rw [← Finset.card_image_of_injOn hdrop_inj]
      exact Finset.card_le_card hdrop_sub
    have hbadAll_le : badAll.card ≤ badW.card + (badAll \ badW).card := by
      have : badAll ⊆ badW ∪ (badAll \ badW) := fun x hx => by
        by_cases h : x ∈ badW; exact Finset.mem_union_left _ h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have htot : goodW.card + badAll.card = m := by
      have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ goodW)
      have h2 : goodW.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at h1 h2
      change goodW.card + (Finset.univ \ goodW).card = m; omega
    omega
  -- Extract `k = m - 4 * Δ` distinct elements of `goodW` and map each to its intact ON-gadget!
  let eqv := goodW.equivFin
  let pickW : Fin (m - 4 * Δ) → Fin m := fun i => (eqv.symm ⟨i.val, lt_of_lt_of_le i.isLt hgood_card⟩).1
  have hpick_mem : ∀ i, pickW i ∈ goodW := fun i => (eqv.symm _).2
  have hpick_inj : Function.Injective pickW := fun i j h => by
    have hsub : eqv.symm ⟨i.val, lt_of_lt_of_le i.isLt hgood_card⟩ =
        eqv.symm ⟨j.val, lt_of_lt_of_le j.isLt hgood_card⟩ := Subtype.ext h
    exact Fin.ext (by simpa using congrArg Fin.val (eqv.symm.injective hsub))
  have hpick_good : ∀ i, ∃ hwn : pickW i ∉ badW, (hcov_good (pickW i) hwn).choose ∉ badGad :=
    fun i => (Finset.mem_filter.mp (hpick_mem i)).2
  let tOf : Fin (m - 4 * Δ) → Fin T := fun i => (hcov_good (pickW i) (hpick_good i).1).choose
  have htOf_prop : ∀ i,
      (inst.triples[(tOf i).val]'(tOf i).isLt).1 = pickW i ∧
      c (embedGadget inst (tOf i) 0) = c (embedGadget inst (tOf i) 3) ∧
      c (embedGadget inst (tOf i) 1) = c (embedGadget inst (tOf i) 7) ∧
      c (embedGadget inst (tOf i) 2) = c (embedGadget inst (tOf i) 11) ∧
      (∀ r : Fin 24, 3 ≤ r.val → embedGadget inst (tOf i) r ∉ nonTriVerts (pinwheelGraph inst) c) := by
    intro i
    have hsp := (hcov_good (pickW i) (hpick_good i).1).choose_spec
    have hintact : ∀ r : Fin 24, 3 ≤ r.val →
        embedGadget inst (tOf i) r ∉ nonTriVerts (pinwheelGraph inst) c := by
      intro r hr hmem
      have hp : 3 * m ≤ (embedGadget inst (tOf i) r).val :=
        (m4_embedGadget_isPriv_iff inst _ _).mpr hr
      have hbp : embedGadget inst (tOf i) r ∈ badPriv := Finset.mem_filter.mpr ⟨hmem, hp⟩
      have hbg : tOf i ∈ badGad := by
        refine Finset.mem_image.mpr ⟨embedGadget inst (tOf i) r, hbp, ?_⟩
        simp only [hp, ↓reduceDIte]
        have heq := embedGadget_decodePrivate inst (embedGadget inst (tOf i) r) hp
        have hr' : 3 ≤ (decodePrivate inst (embedGadget inst (tOf i) r) hp).2.val := by
          unfold decodePrivate; dsimp; omega
        exact (embedGadget_private_disjoint inst hr' hr heq).1
      exact (hpick_good i).2 hbg
    obtain ⟨h0, h1, h2⟩ := local_gadget_on_propagates inst c (tOf i) hintact hsp.2.1
    exact ⟨hsp.1, h0, h1, h2, hintact⟩
  -- Shared uniqueness: intact ON-gadgets cannot share `x` or `y` ground vertices!
  have hunique_slot : ∀ (gslot pslot : Fin 24) (i j : Fin (m - 4 * Δ)),
      gslot.val < 3 → 3 ≤ pslot.val →
      embedGadget inst (tOf i) gslot = embedGadget inst (tOf j) gslot →
      c (embedGadget inst (tOf i) gslot) = c (embedGadget inst (tOf i) pslot) →
      c (embedGadget inst (tOf j) gslot) = c (embedGadget inst (tOf j) pslot) →
      i = j := by
    intro gslot pslot i j hg hp hgnd hci hcj
    have htr : (clusterOf c (c (embedGadget inst (tOf i) pslot))).card = 3 ∧
        clusterPlusEdges (pinwheelGraph inst) (clusterOf c (c (embedGadget inst (tOf i) pslot))) = 3 := by
      have hnm := (htOf_prop i).2.2.2.2 pslot hp; simp [nonTriVerts] at hnm; exact hnm
    obtain ⟨v, u, _, _, _, _, _, huv, hvu, huw, huniq⟩ :=
      local_tri_partners (pinwheelGraph inst) c (embedGadget inst (tOf i) pslot) htr
    obtain ⟨t', a', b', c', ha, hb, hc', hab, hbc, hac⟩ :=
      pinwheelGraph_triangle_in_gadget inst huv hvu huw
    have ha3 : 3 ≤ a'.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst hp (by omega) ha
    obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst hp ha3 ha
    have hps_eq : c (embedGadget inst (tOf j) pslot) = c (embedGadget inst (tOf i) pslot) := by
      rw [← hcj, ← hgnd, hci]
    have ht_eq : tOf j = tOf i := by
      rcases huniq (embedGadget inst (tOf j) pslot) hps_eq with h | h | h
      · exact (embedGadget_private_disjoint inst hp hp h).1
      · by_cases hb3 : 3 ≤ b'.val
        · exact (embedGadget_private_disjoint inst hp hb3 (h.trans hb)).1
        · exact absurd (h.trans hb) (embedGadget_private_ne_ground inst hp (by omega))
      · by_cases hc3 : 3 ≤ c'.val
        · exact (embedGadget_private_disjoint inst hp hc3 (h.trans hc')).1
        · exact absurd (h.trans hc') (embedGadget_private_ne_ground inst hp (by omega))
    have hw_eq : pickW j = pickW i := by
      rw [← (htOf_prop j).1, ← (htOf_prop i).1, ht_eq]
    exact (hpick_inj hw_eq).symm
  refine ⟨tOf, fun i j h => hpick_inj (by dsimp only at h; rw [← (htOf_prop i).1, ← (htOf_prop j).1, h]),
    fun i j h => hunique_slot 1 7 i j (by decide) (by decide) (by
      apply Fin.ext
      rw [(m4_embedGadget_val_cases inst _ 1).2.1 rfl, (m4_embedGadget_val_cases inst _ 1).2.1 rfl]
      exact congrArg (fun k => m + k.val) h) (htOf_prop i).2.2.1 (htOf_prop j).2.2.1,
    fun i j h => hunique_slot 2 11 i j (by decide) (by decide) (by
      apply Fin.ext
      rw [(m4_embedGadget_val_cases inst _ 2).2.2.1 rfl,
        (m4_embedGadget_val_cases inst _ 2).2.2.1 rfl]
      exact congrArg (fun k => 2 * m + k.val) h) (htOf_prop i).2.2.2.1 (htOf_prop j).2.2.2.1⟩

/-- **`CGW '05` Complete-Graph `APX`-Hardness Gap Theorem
(`cgw05_complete_apx_hardness_gap_reduction`):**
On any bounded-occurrence `3DM` instance (`inst.m ≤ inst.triples.length ≤ B * inst.m`, `1 ≤ B`,
`1 ≤ inst.m`) with gap parameter `ε ∈ (0, 1]`:
- **Completeness (`ThreeDMYes inst`):** `optDisagree (pinwheelGraph inst) ≤ 24 * T - 3 * m`;
- **Soundness (`∀ k, HasPartial3DM inst k → (k : ℝ) ≤ (1 - ε) * m`):**
  `(optDisagree (pinwheelGraph inst) : ℝ) ≥ (1 + ε / (96 * B - 12)) * (24 * T - 3 * m)`! -/
theorem cgw05_complete_apx_hardness_gap_reduction (inst : ThreeDMInst) {B : ℕ} (hB : 1 ≤ B)
    (hm1 : 1 ≤ inst.m) (hle : inst.m ≤ inst.triples.length)
    (hocc : inst.triples.length ≤ B * inst.m) {ε : ℝ} (hε : 0 < ε) :
    (ThreeDMYes inst →
      (optDisagree (pinwheelGraph inst) : ℝ) ≤ ((24 * inst.triples.length - 3 * inst.m : ℕ) : ℝ)) ∧
    ((∀ k : ℕ, HasPartial3DM inst k → (k : ℝ) ≤ (1 - ε) * (inst.m : ℝ)) →
      (1 + ε / (96 * (B : ℝ) - 12)) * ((24 * inst.triples.length - 3 * inst.m : ℕ) : ℝ) ≤
        (optDisagree (pinwheelGraph inst) : ℝ)) := by
  refine ⟨fun hyes => by exact_mod_cast (reduce3DM_pinwheel_iff inst hle).mp hyes, fun hsound => ?_⟩
  set base := 24 * inst.triples.length - 3 * inst.m
  have hbase_le : base ≤ optDisagree (pinwheelGraph inst) := by
    obtain ⟨c, hc⟩ := exists_optDisagree (pinwheelGraph inst)
    have hlb := (k22Free_disagree_eq_iff_triPartition (pinwheelGraph inst)
      (pinwheelGraph_k22Free inst) c).1
    have hE := pinwheelGraph_plusEdgeCount inst
    have hN : pinwheelNumVerts inst = 3 * inst.m + 21 * inst.triples.length := rfl
    rw [hE] at hlb
    omega
  set Δ := optDisagree (pinwheelGraph inst) - base
  have hpart := cgw05_pinwheel_quantitative_soundness inst hle Δ (by omega)
  have hkb := hsound (inst.m - 4 * Δ) hpart
  have h4Δ : ε * (inst.m : ℝ) ≤ 4 * (Δ : ℝ) := by
    by_cases h4le : 4 * Δ ≤ inst.m
    · rw [Nat.cast_sub h4le, Nat.cast_mul] at hkb; push_cast at hkb; linarith
    · push Not at h4le
      have hR : (inst.m : ℝ) < 4 * (Δ : ℝ) := by exact_mod_cast h4le
      have hmpos : (0 : ℝ) < (inst.m : ℝ) := by exact_mod_cast hm1
      have hε1 : ε ≤ 1 := by
        have h0 := hsound 0 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        simp at h0; nlinarith
      nlinarith
  have hbase_ub : (base : ℝ) ≤ (24 * (B : ℝ) - 3) * (inst.m : ℝ) := by
    have hnat : base ≤ (24 * B - 3) * inst.m := by
      have h24 : 24 * inst.triples.length ≤ 24 * B * inst.m := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 24 hocc
      have h3m : 3 * inst.m ≤ 24 * B * inst.m := by nlinarith
      have hdist : (24 * B - 3) * inst.m = 24 * B * inst.m - 3 * inst.m := Nat.sub_mul _ _ _
      dsimp only [base]; omega
    have hR : (base : ℝ) ≤ ((24 * B - 3 : ℕ) : ℝ) * (inst.m : ℝ) := by exact_mod_cast hnat
    have h3 : 3 ≤ 24 * B := by omega
    rw [Nat.cast_sub h3, Nat.cast_mul] at hR; push_cast at hR; exact hR
  have hden_pos : (0 : ℝ) < 96 * (B : ℝ) - 12 := by
    have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hopt_eq : (optDisagree (pinwheelGraph inst) : ℝ) = (base : ℝ) + (Δ : ℝ) := by
    have hnat : optDisagree (pinwheelGraph inst) = base + Δ := by omega
    exact_mod_cast hnat
  have hstep : (ε / (96 * (B : ℝ) - 12)) * (base : ℝ) ≤ (Δ : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have h96 : 96 * (B : ℝ) - 12 = 4 * (24 * (B : ℝ) - 3) := by ring
    nlinarith
  linarith

/-! ## Section 3: `DEFI '06` General Weighted Correlation Clustering ↔ Minimum Multicut Equivalence -/

/-- General weighted Correlation Clustering instance (`DEFI '06`): symmetric nonnegative `+`-edge
weights `wPlus` and `-`-edge weights `wMinus` on `Fin n` (zero diagonal; missing edges have both
weights equal to `0`). -/
structure WeightedCorrClust (n : ℕ) where
  -- Nonnegative weight of cutting unordered pair `{u, v}` (`+`-weight).
  wPlus : Fin n → Fin n → ℝ
  -- Nonnegative weight of joining unordered pair `{u, v}` (`-`-weight).
  wMinus : Fin n → Fin n → ℝ
  -- Nonnegativity of `wPlus`.
  wPlus_nonneg : ∀ u v, 0 ≤ wPlus u v
  -- Nonnegativity of `wMinus`.
  wMinus_nonneg : ∀ u v, 0 ≤ wMinus u v
  -- Symmetry of `wPlus`.
  wPlus_symm : ∀ u v, wPlus u v = wPlus v u
  -- Symmetry of `wMinus`.
  wMinus_symm : ∀ u v, wMinus u v = wMinus v u

/-- Weighted disagreement cost of clustering `c` on `G : WeightedCorrClust n`. -/
def wccDisagree {n : ℕ} (G : WeightedCorrClust n) (c : Clustering n) : ℝ :=
  ∑ e ∈ unorderedPairs n, if c e.1 = c e.2 then G.wMinus e.1 e.2 else G.wPlus e.1 e.2

/-- Pairwise metric LP objective for `G : WeightedCorrClust n`. -/
def wccLPVal {n : ℕ} (G : WeightedCorrClust n) (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ e ∈ unorderedPairs n, (G.wPlus e.1 e.2 * x e.1 e.2 + G.wMinus e.1 e.2 * (1 - x e.1 e.2))

/-- Minimum Multicut instance on `Fin n`: symmetric nonnegative edge capacities `cap` and
symmetric irreflexive terminal demand pairs `demand`. -/
structure MulticutInst (n : ℕ) where
  -- Nonnegative edge capacity `cap u v`.
  cap : Fin n → Fin n → ℝ
  -- Demand-pair indicator `demand u v = true` iff `{u, v}` must be separated.
  demand : Fin n → Fin n → Bool
  -- Nonnegativity of capacities.
  cap_nonneg : ∀ u v, 0 ≤ cap u v
  -- Symmetry of capacities.
  cap_symm : ∀ u v, cap u v = cap v u
  -- Symmetry of demand pairs.
  demand_symm : ∀ u v, demand u v = demand v u
  -- Irreflexivity of demand pairs.
  demand_irrefl : ∀ u, demand u u = false

/-- A clustering `c` is a feasible multicut for `M` iff it separates every demand pair. -/
def IsFeasibleMulticut {n : ℕ} (M : MulticutInst n) (c : Clustering n) : Prop :=
  ∀ u v : Fin n, M.demand u v = true → c u ≠ c v

/-- Total capacity cut by clustering `c` on `M : MulticutInst n`. -/
def multicutCost {n : ℕ} (M : MulticutInst n) (c : Clustering n) : ℝ :=
  ∑ e ∈ unorderedPairs n, if c e.1 ≠ c e.2 then M.cap e.1 e.2 else 0

/-- Feasible pairwise metric LP solution for Minimum Multicut: pseudometric `x` with `x u v = 1`
on every demand pair. -/
def MulticutLPFeasible {n : ℕ} (M : MulticutInst n) (x : Fin n → Fin n → ℝ) : Prop :=
  PairwiseLPFeasible x ∧ ∀ u v : Fin n, M.demand u v = true → x u v = 1

/-- Fractional LP objective of Minimum Multicut. -/
def multicutLPVal {n : ℕ} (M : MulticutInst n) (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ e ∈ unorderedPairs n, M.cap e.1 e.2 * x e.1 e.2

/-- Total capacity of all unordered pairs in `M`. -/
def multicutTotalCap {n : ℕ} (M : MulticutInst n) : ℝ :=
  ∑ e ∈ unorderedPairs n, M.cap e.1 e.2

/-- **Direction 1 (`DEFI '06` `MinMulticut → GeneralCorrClust`):**
Replace each capacity edge with a `+`-edge of weight `M.cap` and each demand pair with a heavy
`-`-edge of weight `P > 0`. -/
def multicutToWCC {n : ℕ} (M : MulticutInst n) (P : ℝ) (hP : 0 ≤ P) : WeightedCorrClust n where
  wPlus := M.cap
  wMinus u v := if M.demand u v then P else 0
  wPlus_nonneg := M.cap_nonneg
  wMinus_nonneg u v := by split_ifs <;> linarith
  wPlus_symm := M.cap_symm
  wMinus_symm u v := by simp [M.demand_symm]

/-- **`DEFI '06` Direction 1 Exact Preservation (`defi06_multicut_to_corrClust_approx_preserving`):**
1. Every feasible multicut `c` has exact `wccDisagree = multicutCost`;
2. Every feasible multicut LP `x` has exact `wccLPVal = multicutLPVal`;
3. Every clustering `c` with `wccDisagree (multicutToWCC M P hP) c < P` is automatically a feasible
   multicut with `multicutCost M c = wccDisagree (multicutToWCC M P hP) c`! -/
theorem defi06_multicut_to_corrClust_approx_preserving {n : ℕ} (M : MulticutInst n)
    {P : ℝ} (hP : 0 ≤ P) :
    (∀ c : Clustering n, IsFeasibleMulticut M c →
      wccDisagree (multicutToWCC M P hP) c = multicutCost M c) ∧
    (∀ x : Fin n → Fin n → ℝ, MulticutLPFeasible M x →
      wccLPVal (multicutToWCC M P hP) x = multicutLPVal M x) ∧
    (∀ c : Clustering n, wccDisagree (multicutToWCC M P hP) c < P →
      IsFeasibleMulticut M c ∧ multicutCost M c = wccDisagree (multicutToWCC M P hP) c) := by
  have h1 : ∀ c : Clustering n, IsFeasibleMulticut M c →
      wccDisagree (multicutToWCC M P hP) c = multicutCost M c := fun c hfeas => by
    unfold wccDisagree multicutCost multicutToWCC
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hc : c e.1 = c e.2
    · have hdem : M.demand e.1 e.2 = false := by
        cases hd : M.demand e.1 e.2; rfl; exact absurd hc (hfeas _ _ hd)
      simp [hc, hdem]
    · simp [hc]
  refine ⟨h1, fun x hfeas => ?_, fun c hlt => ?_⟩
  · unfold wccLPVal multicutLPVal multicutToWCC
    refine Finset.sum_congr rfl fun e _ => ?_
    cases hd : M.demand e.1 e.2
    · simp [hd]
    · simp [hd, hfeas.2 _ _ hd]
  · have hfeas : IsFeasibleMulticut M c := by
      intro u v hdem hc
      have huv : u ≠ v := fun h => by subst h; rw [M.demand_irrefl] at hdem; cases hdem
      let e0 : Fin n × Fin n := if u < v then (u, v) else (v, u)
      have he0_mem : e0 ∈ unorderedPairs n := by
        unfold unorderedPairs e0; split_ifs with h
        · simp [h]
        · simp [lt_of_le_of_ne (not_lt.mp h) huv.symm]
      have he0_dem : M.demand e0.1 e0.2 = true := by
        dsimp only [e0]; split_ifs; exact hdem; rw [M.demand_symm]; exact hdem
      have he0_eq : c e0.1 = c e0.2 := by
        dsimp only [e0]; split_ifs; exact hc; exact hc.symm
      have hge : P ≤ wccDisagree (multicutToWCC M P hP) c := by
        unfold wccDisagree
        calc P = (if c e0.1 = c e0.2 then (multicutToWCC M P hP).wMinus e0.1 e0.2
                  else (multicutToWCC M P hP).wPlus e0.1 e0.2) := by
              simp [multicutToWCC, he0_eq, he0_dem]
          _ ≤ ∑ e ∈ unorderedPairs n,
                if c e.1 = c e.2 then (multicutToWCC M P hP).wMinus e.1 e.2
                else (multicutToWCC M P hP).wPlus e.1 e.2 :=
              Finset.single_le_sum (f := fun e =>
                if c e.1 = c e.2 then (multicutToWCC M P hP).wMinus e.1 e.2
                else (multicutToWCC M P hP).wPlus e.1 e.2) (fun e _ => by
                split_ifs; exact (multicutToWCC M P hP).wMinus_nonneg _ _
                exact (multicutToWCC M P hP).wPlus_nonneg _ _) he0_mem
      linarith
    exact ⟨hfeas, (h1 c hfeas).symm⟩

/-- Vertex embedding for **Direction 2 (`DEFI '06` `GeneralCorrClust → MinMulticut`)**:
original vertices `0 .. n-1` plus auxiliary vertices `n + u * n + v` for every ordered pair
`(u, v) ∈ Fin n × Fin n` (active when `u < v`). -/
def wccOrigVert {n : ℕ} (v : Fin n) : Fin (n + n * n) :=
  ⟨v.val, by have := v.isLt; omega⟩

/-- Auxiliary vertex `z_{u, v}` for unordered pair `(u, v)` (`u < v`) in `wccToMulticut`. -/
def wccAuxVert {n : ℕ} (u v : Fin n) : Fin (n + n * n) :=
  ⟨n + u.val * n + v.val, by
    have hu := u.isLt; have hv := v.isLt; nlinarith⟩

/-- Decode an auxiliary vertex `w ≥ n` in `Fin (n + n * n)` back to its pair `(u, v) : Fin n × Fin n`. -/
def wccDecodeAux {n : ℕ} (w : Fin (n + n * n)) (hw : n ≤ w.val) : Fin n × Fin n :=
  have hn0 : 0 < n := by have := w.isLt; nlinarith
  (⟨(w.val - n) / n, by
      have hlt := w.isLt
      exact Nat.div_lt_of_lt_mul (by omega)⟩,
   ⟨(w.val - n) % n, Nat.mod_lt _ hn0⟩)

/-- `wccAuxVert` is the exact inverse of `wccDecodeAux` for `w ≥ n`. -/
private theorem wccAuxVert_decode {n : ℕ} (w : Fin (n + n * n)) (hw : n ≤ w.val) :
    wccAuxVert (wccDecodeAux w hw).1 (wccDecodeAux w hw).2 = w := by
  apply Fin.ext; unfold wccAuxVert wccDecodeAux; dsimp
  have hn0 : 0 < n := by have := w.isLt; nlinarith
  have hdm := Nat.div_add_mod (w.val - n) n
  rw [mul_comm] at hdm; omega

/-- `wccDecodeAux` is the exact inverse of `wccAuxVert`. -/
private theorem wccDecodeAux_auxVert {n : ℕ} (u v : Fin n) :
    wccDecodeAux (wccAuxVert u v) (by unfold wccAuxVert; dsimp; omega) = (u, v) := by
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hv := v.isLt
  unfold wccDecodeAux wccAuxVert; apply Prod.ext <;> apply Fin.ext <;> dsimp
  · rw [show n + u.val * n + v.val - n = v.val + u.val * n by omega,
      Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv, zero_add]
  · rw [show n + u.val * n + v.val - n = v.val + u.val * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- **Direction 2 (`DEFI '06` `GeneralCorrClust → MinMulticut`):**
For every unordered pair `(u, v)` (`u < v`), place capacity `wPlus u v` on `(u, v)`, capacity
`wMinus u v` on `(u, z_{u,v})`, and demand pair `(z_{u,v}, v)`. -/
def wccToMulticut {n : ℕ} (G : WeightedCorrClust n) : MulticutInst (n + n * n) where
  cap a b :=
    if ha : a.val < n then
      if hb : b.val < n then G.wPlus ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else
        let p := wccDecodeAux b (not_lt.mp hb)
        if p.1 < p.2 ∧ a.val = p.1.val then G.wMinus p.1 p.2 else 0
    else if hb : b.val < n then
      let p := wccDecodeAux a (not_lt.mp ha)
      if p.1 < p.2 ∧ b.val = p.1.val then G.wMinus p.1 p.2 else 0
    else 0
  demand a b :=
    if ha : a.val < n then
      if hb : b.val < n then false
      else
        let p := wccDecodeAux b (not_lt.mp hb)
        decide (p.1 < p.2 ∧ a.val = p.2.val)
    else if hb : b.val < n then
      let p := wccDecodeAux a (not_lt.mp ha)
      decide (p.1 < p.2 ∧ b.val = p.2.val)
    else false
  cap_nonneg a b := by
    dsimp only; split_ifs <;>
      first | exact G.wPlus_nonneg _ _ | exact G.wMinus_nonneg _ _ | exact le_refl (0 : ℝ)
  cap_symm a b := by
    by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
      simp [ha, hb, G.wPlus_symm]
  demand_symm a b := by
    by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp [ha, hb]
  demand_irrefl a := by
    by_cases ha : a.val < n <;> simp [ha]

/-- **`DEFI '06` Direction 2 Exact Integral & LP Preservation
(`defi06_corrClust_to_multicut_approx_preserving`):**
1. Every clustering `c` on `G` lifts to a feasible multicut `c'` on `wccToMulticut G` with
   **`multicutCost (wccToMulticut G) c' = wccDisagree G c`**;
2. Every feasible multicut `c'` on `wccToMulticut G` restricts to `c = c' ∘ wccOrigVert` with
   **`wccDisagree G c ≤ multicutCost (wccToMulticut G) c'`**;
3. Every feasible pairwise LP `x` on `G` lifts to a feasible multicut LP `x'` on `wccToMulticut G`
   with **`multicutLPVal (wccToMulticut G) x' = wccLPVal G x`**;
4. Every feasible multicut LP `x'` on `wccToMulticut G` restricts to a feasible pairwise LP `x` on
   `G` with **`wccLPVal G x ≤ multicutLPVal (wccToMulticut G) x'`**! -/
theorem defi06_corrClust_to_multicut_approx_preserving {n : ℕ} (G : WeightedCorrClust n) :
    (∀ c : Clustering n, ∃ c' : Clustering (n + n * n),
      IsFeasibleMulticut (wccToMulticut G) c' ∧
      multicutCost (wccToMulticut G) c' = wccDisagree G c) ∧
    (∀ c' : Clustering (n + n * n), IsFeasibleMulticut (wccToMulticut G) c' →
      ∃ c : Clustering n, wccDisagree G c ≤ multicutCost (wccToMulticut G) c') ∧
    (∀ x : Fin n → Fin n → ℝ, PairwiseLPFeasible x →
      ∃ x' : Fin (n + n * n) → Fin (n + n * n) → ℝ,
        MulticutLPFeasible (wccToMulticut G) x' ∧
        multicutLPVal (wccToMulticut G) x' = wccLPVal G x) ∧
    (∀ x' : Fin (n + n * n) → Fin (n + n * n) → ℝ, MulticutLPFeasible (wccToMulticut G) x' →
      ∃ x : Fin n → Fin n → ℝ, PairwiseLPFeasible x ∧
        wccLPVal G x ≤ multicutLPVal (wccToMulticut G) x') := by
  -- Helper decomposing ANY sum `∑ e ∈ unorderedPairs (n + n*n), cap e.1 e.2 * f e` over
  -- original pairs `(wccOrigVert u, wccOrigVert v)` (`u < v`) and pendant edges `(wccOrigVert u, wccAuxVert u v)`!
  have hsum_decomp : ∀ (f : Fin (n + n * n) → Fin (n + n * n) → ℝ),
      ∑ e ∈ unorderedPairs (n + n * n), (wccToMulticut G).cap e.1 e.2 * f e.1 e.2 =
        ∑ e ∈ unorderedPairs n,
          (G.wPlus e.1 e.2 * f (wccOrigVert e.1) (wccOrigVert e.2) +
           G.wMinus e.1 e.2 * f (wccOrigVert e.1) (wccAuxVert e.1 e.2)) := by
    intro f
    let E_orig := (unorderedPairs n).image fun e => (wccOrigVert e.1, wccOrigVert e.2)
    let E_aux := (unorderedPairs n).image fun e => (wccOrigVert e.1, wccAuxVert e.1 e.2)
    have hdisj : Disjoint E_orig E_aux := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨e1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨e2, _, hEq⟩
      have h2v := congrArg (fun q => q.2.val) hEq
      unfold wccOrigVert wccAuxVert at h2v; dsimp at h2v; have := e1.2.isLt; omega
    have hsub : E_orig ∪ E_aux ⊆ unorderedPairs (n + n * n) := by
      refine Finset.union_subset ?_ ?_
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, wccOrigVert] at he ⊢
        exact he
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩
        simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, wccOrigVert, wccAuxVert]
        change e.1.val < n + e.1.val * n + e.2.val; have := e.1.isLt; omega
    have hzero_out : ∀ p ∈ unorderedPairs (n + n * n) \ (E_orig ∪ E_aux),
        (wccToMulticut G).cap p.1 p.2 * f p.1 p.2 = 0 := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hnot : p ∉ E_orig ∪ E_aux := (Finset.mem_sdiff.mp hp).2
      have hcap0 : (wccToMulticut G).cap p.1 p.2 = 0 := by
        unfold wccToMulticut; dsimp only
        by_cases h1 : p.1.val < n
        · by_cases h2 : p.2.val < n
          · exfalso; apply hnot; apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨(⟨p.1.val, h1⟩, ⟨p.2.val, h2⟩), ?_, by ext <;> rfl⟩
            simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
          · simp only [h1, h2, ↓reduceDIte]
            split_ifs with hc
            · exfalso; apply hnot; apply Finset.mem_union_right
              let q := wccDecodeAux p.2 (not_lt.mp h2)
              refine Finset.mem_image.mpr ⟨q, ?_, ?_⟩
              · simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hc.1
              · exact Prod.ext (Fin.ext (by unfold wccOrigVert; dsimp; exact hc.2.symm))
                  (wccAuxVert_decode p.2 (not_lt.mp h2))
            · rfl
        · have h2 : ¬ (p.2.val < n) := by have : p.1.val < p.2.val := hlt; omega
          simp [h1, h2]
      rw [hcap0, zero_mul]
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero_out, zero_add,
      Finset.sum_union hdisj, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_image (fun e1 _ e2 _ h => Prod.ext
        (Fin.ext (congrArg (fun q => q.1.val) h)) (Fin.ext (congrArg (fun q => q.2.val) h)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold wccToMulticut; dsimp only; simp [wccOrigVert, Fin.eta]
    · rw [Finset.sum_image (fun e1 _ e2 _ h => by
        have h2 := congrArg Prod.snd h
        have hd1 := wccDecodeAux_auxVert e1.1 e1.2
        have hd2 := wccDecodeAux_auxVert e2.1 e2.2
        have hdec : wccDecodeAux (wccAuxVert e1.1 e1.2) (by unfold wccAuxVert; dsimp; omega) =
            wccDecodeAux (wccAuxVert e2.1 e2.2) (by unfold wccAuxVert; dsimp; omega) := by
          congr 1
        rw [hd1, hd2] at hdec; exact hdec)]
      refine Finset.sum_congr rfl fun e he => ?_
      have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
      have h2 : ¬ ((wccAuxVert e.1 e.2).val < n) := by unfold wccAuxVert; dsimp; omega
      unfold wccToMulticut; dsimp only
      simp [h2, wccDecodeAux_auxVert, wccOrigVert, hlt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Integral lift `c → c'`
    intro c
    let c' : Clustering (n + n * n) := fun w =>
      if hw : w.val < n then wccOrigVert (c ⟨w.val, hw⟩)
      else
        let p := wccDecodeAux w (not_lt.mp hw)
        if c p.1 = c p.2 then w else wccOrigVert (c p.1)
    have hfeas : IsFeasibleMulticut (wccToMulticut G) c' := by
      intro a b hdem heq
      unfold wccToMulticut at hdem; dsimp only at hdem
      by_cases ha : a.val < n <;> by_cases hb : b.val < n
      · simp [ha, hb] at hdem
      · simp only [ha, hb, ↓reduceDIte, decide_eq_true_eq] at hdem
        let p := wccDecodeAux b (not_lt.mp hb)
        have ha_eq : (⟨a.val, ha⟩ : Fin n) = p.2 := Fin.ext hdem.2
        dsimp only [c'] at heq; simp only [ha, hb, ↓reduceDIte] at heq
        split_ifs at heq with hcp
        · have hv := congrArg Fin.val heq; unfold wccOrigVert at hv; dsimp at hv
          have := (c ⟨a.val, ha⟩).isLt; omega
        · have hv : c ⟨a.val, ha⟩ = c p.1 :=
            Fin.ext (by simpa [wccOrigVert] using congrArg Fin.val heq)
          rw [ha_eq] at hv; exact hcp hv.symm
      · simp only [ha, hb, ↓reduceDIte, decide_eq_true_eq] at hdem
        let p := wccDecodeAux a (not_lt.mp ha)
        have hb_eq : (⟨b.val, hb⟩ : Fin n) = p.2 := Fin.ext hdem.2
        dsimp only [c'] at heq; simp only [ha, hb, ↓reduceDIte] at heq
        split_ifs at heq with hcp
        · have hv := congrArg Fin.val heq; unfold wccOrigVert at hv; dsimp at hv
          have := (c ⟨b.val, hb⟩).isLt; omega
        · have hv : c p.1 = c ⟨b.val, hb⟩ :=
            Fin.ext (by simpa [wccOrigVert] using congrArg Fin.val heq)
          rw [hb_eq] at hv; exact hcp hv
      · simp [ha, hb] at hdem
    refine ⟨c', hfeas, ?_⟩
    have hmc : multicutCost (wccToMulticut G) c' =
        ∑ e ∈ unorderedPairs (n + n * n),
          (wccToMulticut G).cap e.1 e.2 * (if c' e.1 ≠ c' e.2 then (1 : ℝ) else 0) := by
      unfold multicutCost; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hmc, hsum_decomp (fun a b => if c' a ≠ c' b then (1 : ℝ) else 0)]; unfold wccDisagree
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : c' (wccOrigVert e.1) = wccOrigVert (c e.1) := by
      dsimp only [c']; simp [wccOrigVert, e.1.isLt]
    have h2 : c' (wccOrigVert e.2) = wccOrigVert (c e.2) := by
      dsimp only [c']; simp [wccOrigVert, e.2.isLt]
    have haux : c' (wccAuxVert e.1 e.2) =
        if c e.1 = c e.2 then wccAuxVert e.1 e.2 else wccOrigVert (c e.1) := by
      have hge : ¬ ((wccAuxVert e.1 e.2).val < n) := by unfold wccAuxVert; dsimp; omega
      dsimp only [c']; simp only [hge, ↓reduceDIte, wccDecodeAux_auxVert]
    rw [h1, h2, haux]
    by_cases hcc : c e.1 = c e.2
    · have hne_aux : wccOrigVert (c e.2) ≠ wccAuxVert e.1 e.2 := fun h => by
        have hv := congrArg Fin.val h; unfold wccOrigVert wccAuxVert at hv; dsimp at hv
        have := (c e.2).isLt; omega
      simp [hcc, hne_aux]
    · have hne_o : wccOrigVert (c e.1) ≠ wccOrigVert (c e.2) := fun h =>
        hcc (Fin.ext (by simpa [wccOrigVert] using congrArg Fin.val h))
      simp [hcc, hne_o]
  · -- (2) Integral projection `c' → c`
    intro c' hfeas
    -- Map `c' ∘ wccOrigVert` into `Fin n` via equivalence classes (`if ∃ v, c' (wccOrigVert v) = ...`)!
    let c : Clustering n := fun v =>
      (Finset.univ.filter fun u : Fin n => c' (wccOrigVert u) = c' (wccOrigVert v)).min'
        ⟨v, by simp⟩
    have hc_iff : ∀ u v : Fin n, c u = c v ↔ c' (wccOrigVert u) = c' (wccOrigVert v) := fun u v => by
      constructor
      · intro h
        have hu : c u ∈ Finset.univ.filter fun w : Fin n => c' (wccOrigVert w) = c' (wccOrigVert u) :=
          Finset.min'_mem _ _
        have hv : c v ∈ Finset.univ.filter fun w : Fin n => c' (wccOrigVert w) = c' (wccOrigVert v) :=
          Finset.min'_mem _ _
        rw [h] at hu
        exact (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
      · intro h; dsimp only [c]; congr 1; ext w; simp [h]
    refine ⟨c, ?_⟩
    have hmc : multicutCost (wccToMulticut G) c' =
        ∑ e ∈ unorderedPairs (n + n * n),
          (wccToMulticut G).cap e.1 e.2 * (if c' e.1 ≠ c' e.2 then (1 : ℝ) else 0) := by
      unfold multicutCost; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [hmc, hsum_decomp (fun a b => if c' a ≠ c' b then (1 : ℝ) else 0)]; unfold wccDisagree
    refine Finset.sum_le_sum fun e he => ?_
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hdem : (wccToMulticut G).demand (wccOrigVert e.2) (wccAuxVert e.1 e.2) = true := by
      have h2 : ¬ ((wccAuxVert e.1 e.2).val < n) := by unfold wccAuxVert; dsimp; omega
      unfold wccToMulticut; dsimp only
      simp [h2, wccDecodeAux_auxVert, wccOrigVert, hlt]
    have hsep := hfeas _ _ hdem
    by_cases hcc : c e.1 = c e.2
    · have hce := (hc_iff e.1 e.2).mp hcc
      simp [hcc, hce, hsep]
    · have hce : c' (wccOrigVert e.1) ≠ c' (wccOrigVert e.2) := fun h => hcc ((hc_iff e.1 e.2).mpr h)
      have hif : (if c' (wccOrigVert e.1) ≠ c' (wccOrigVert e.2) then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => absurd hce h
      have hnn : 0 ≤ G.wMinus e.1 e.2 * (if c' (wccOrigVert e.1) ≠ c' (wccAuxVert e.1 e.2) then (1 : ℝ) else 0) := by
        split_ifs <;> [simpa using G.wMinus_nonneg e.1 e.2; simp]
      simp only [hcc, ↓reduceIte, hif, mul_one]
      linarith
  · -- (3) Pairwise metric LP lift `x → x'` (exact 1-hop truncated metric extension!)
    intro x hx
    let wlen : Fin n × Fin n → ℝ := fun p => 1 - x p.1 p.2
    have hw0 : ∀ p, 0 ≤ wlen p := fun p => by dsimp [wlen]; linarith [hx.le_one p.1 p.2]
    let x' : Fin (n + n * n) → Fin (n + n * n) → ℝ := fun a b =>
      if ha : a.val < n then
        if hb : b.val < n then x ⟨a.val, ha⟩ ⟨b.val, hb⟩
        else
          let p := wccDecodeAux b (not_lt.mp hb)
          min 1 (x ⟨a.val, ha⟩ p.1 + wlen p)
      else if hb : b.val < n then
        let p := wccDecodeAux a (not_lt.mp ha)
        min 1 (x ⟨b.val, hb⟩ p.1 + wlen p)
      else if a = b then 0
      else
        let p := wccDecodeAux a (not_lt.mp ha)
        let q := wccDecodeAux b (not_lt.mp hb)
        min 1 (wlen p + x p.1 q.1 + wlen q)
    have hfeas : MulticutLPFeasible (wccToMulticut G) x' := by
      refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩,
        fun a b hdem => ?_⟩
      · dsimp only [x']; split_ifs
        · exact hx.nonneg _ _
        · exact le_min (by norm_num) (add_nonneg (hx.nonneg _ _) (hw0 _))
        · exact le_min (by norm_num) (add_nonneg (hx.nonneg _ _) (hw0 _))
        · exact le_refl 0
        · exact le_min (by norm_num) (add_nonneg (add_nonneg (hw0 _) (hx.nonneg _ _)) (hw0 _))
      · dsimp only [x']; split_ifs
        · exact hx.le_one _ _
        · exact min_le_left _ _
        · exact min_le_left _ _
        · norm_num
        · exact min_le_left _ _
      · dsimp only [x']; by_cases ha : a.val < n <;> simp [ha, hx.diag]
      · dsimp only [x']
        by_cases ha : a.val < n <;> by_cases hb : b.val < n
        · simp [ha, hb, hx.symm]
        · simp [ha, hb]
        · simp [ha, hb]
        · by_cases hab : a = b
          · subst hab; simp [ha]
          · simp only [ha, hb, hab, Ne.symm hab, ↓reduceDIte, ↓reduceIte]
            rw [hx.symm]; ring_nf
      · -- Triangle inequality `x' a c ≤ x' a b + x' b c` across all 8 `(orig/aux)^3` cases!
        have hle1 : ∀ u v, x' u v ≤ 1 := fun u v => by
          dsimp only [x']; split_ifs; exact hx.le_one _ _; exact min_le_left _ _
          exact min_le_left _ _; norm_num; exact min_le_left _ _
        have hnn' : ∀ u v, 0 ≤ x' u v := fun u v => by
          dsimp only [x']; split_ifs; exact hx.nonneg _ _
          exact le_min (by norm_num) (add_nonneg (hx.nonneg _ _) (hw0 _))
          exact le_min (by norm_num) (add_nonneg (hx.nonneg _ _) (hw0 _))
          exact le_refl 0
          exact le_min (by norm_num) (add_nonneg (add_nonneg (hw0 _) (hx.nonneg _ _)) (hw0 _))
        by_cases hac : a = c
        · subst hac
          have hd : x' a a = 0 := by dsimp only [x']; by_cases ha : a.val < n <;> simp [ha, hx.diag]
          rw [hd]; exact add_nonneg (hnn' a b) (hnn' b a)
        · by_cases hab : a = b
          · subst hab; linarith [hnn' a a]
          · by_cases hbc : b = c
            · subst hbc; linarith [hnn' b b]
            · by_cases h1 : x' a b = 1
              · linarith [hle1 a c, hnn' b c]
              · by_cases h2 : x' b c = 1
                · linarith [hle1 a c, hnn' a b]
                · -- Now neither `x' a b` nor `x' b c` hit the `min 1` cap!
                  dsimp only [x'] at h1 h2 ⊢
                  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> by_cases hc : c.val < n
                  · simp only [ha, hb, hc, ↓reduceDIte]; exact hx.tri _ _ _
                  · simp only [ha, hb, hc, ↓reduceDIte] at h2 ⊢
                    have h2' : x ⟨b.val, hb⟩ (wccDecodeAux c (not_lt.mp hc)).1 +
                        wlen (wccDecodeAux c (not_lt.mp hc)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h2']
                    have htr := hx.tri ⟨a.val, ha⟩ ⟨b.val, hb⟩ (wccDecodeAux c (not_lt.mp hc)).1
                    exact le_trans (min_le_right _ _) (by linarith)
                  · simp only [ha, hb, hc, ↓reduceDIte] at h1 h2 ⊢
                    have h1' : x ⟨a.val, ha⟩ (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    have h2' : x ⟨c.val, hc⟩ (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1', min_eq_right h2']
                    have htr := hx.tri ⟨a.val, ha⟩ (wccDecodeAux b (not_lt.mp hb)).1 ⟨c.val, hc⟩
                    rw [hx.symm (wccDecodeAux b (not_lt.mp hb)).1 ⟨c.val, hc⟩] at htr
                    linarith [hw0 (wccDecodeAux b (not_lt.mp hb))]
                  · simp only [ha, hb, hc, hbc, ↓reduceDIte, ↓reduceIte] at h1 h2 ⊢
                    have h1' : x ⟨a.val, ha⟩ (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    have h2' : wlen (wccDecodeAux b (not_lt.mp hb)) +
                        x (wccDecodeAux b (not_lt.mp hb)).1 (wccDecodeAux c (not_lt.mp hc)).1 +
                        wlen (wccDecodeAux c (not_lt.mp hc)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1', min_eq_right h2']
                    have htr := hx.tri ⟨a.val, ha⟩ (wccDecodeAux b (not_lt.mp hb)).1
                      (wccDecodeAux c (not_lt.mp hc)).1
                    exact le_trans (min_le_right _ _)
                      (by linarith [hw0 (wccDecodeAux b (not_lt.mp hb))])
                  · simp only [ha, hb, hc, ↓reduceDIte] at h1 ⊢
                    have h1' : x ⟨b.val, hb⟩ (wccDecodeAux a (not_lt.mp ha)).1 +
                        wlen (wccDecodeAux a (not_lt.mp ha)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1']
                    have htr := hx.tri ⟨c.val, hc⟩ ⟨b.val, hb⟩ (wccDecodeAux a (not_lt.mp ha)).1
                    rw [hx.symm ⟨c.val, hc⟩ ⟨b.val, hb⟩] at htr
                    exact le_trans (min_le_right _ _) (by linarith)
                  · simp only [ha, hb, hc, hac, ↓reduceDIte, ↓reduceIte] at h1 h2 ⊢
                    have h1' : x ⟨b.val, hb⟩ (wccDecodeAux a (not_lt.mp ha)).1 +
                        wlen (wccDecodeAux a (not_lt.mp ha)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    have h2' : x ⟨b.val, hb⟩ (wccDecodeAux c (not_lt.mp hc)).1 +
                        wlen (wccDecodeAux c (not_lt.mp hc)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1', min_eq_right h2']
                    have htr := hx.tri (wccDecodeAux a (not_lt.mp ha)).1 ⟨b.val, hb⟩
                      (wccDecodeAux c (not_lt.mp hc)).1
                    rw [hx.symm (wccDecodeAux a (not_lt.mp ha)).1 ⟨b.val, hb⟩] at htr
                    exact le_trans (min_le_right _ _) (by linarith)
                  · simp only [ha, hb, hc, hab, ↓reduceDIte, ↓reduceIte] at h1 h2 ⊢
                    have h1' : wlen (wccDecodeAux a (not_lt.mp ha)) +
                        x (wccDecodeAux a (not_lt.mp ha)).1 (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    have h2' : x ⟨c.val, hc⟩ (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1', min_eq_right h2']
                    have htr := hx.tri ⟨c.val, hc⟩ (wccDecodeAux b (not_lt.mp hb)).1
                      (wccDecodeAux a (not_lt.mp ha)).1
                    rw [hx.symm (wccDecodeAux b (not_lt.mp hb)).1
                      (wccDecodeAux a (not_lt.mp ha)).1] at htr
                    exact le_trans (min_le_right _ _)
                      (by linarith [hw0 (wccDecodeAux b (not_lt.mp hb))])
                  · simp only [ha, hb, hc, hab, hbc, hac, ↓reduceDIte, ↓reduceIte] at h1 h2 ⊢
                    have h1' : wlen (wccDecodeAux a (not_lt.mp ha)) +
                        x (wccDecodeAux a (not_lt.mp ha)).1 (wccDecodeAux b (not_lt.mp hb)).1 +
                        wlen (wccDecodeAux b (not_lt.mp hb)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h1 (min_eq_left (le_of_lt hgt))
                    have h2' : wlen (wccDecodeAux b (not_lt.mp hb)) +
                        x (wccDecodeAux b (not_lt.mp hb)).1 (wccDecodeAux c (not_lt.mp hc)).1 +
                        wlen (wccDecodeAux c (not_lt.mp hc)) ≤ 1 := by
                      by_contra hgt; push Not at hgt; exact h2 (min_eq_left (le_of_lt hgt))
                    rw [min_eq_right h1', min_eq_right h2']
                    have htr := hx.tri (wccDecodeAux a (not_lt.mp ha)).1
                      (wccDecodeAux b (not_lt.mp hb)).1 (wccDecodeAux c (not_lt.mp hc)).1
                    exact le_trans (min_le_right _ _)
                      (by linarith [hw0 (wccDecodeAux b (not_lt.mp hb))])
      · -- Demand pairs have exact distance `1`!
        unfold wccToMulticut at hdem; dsimp only at hdem
        by_cases ha : a.val < n <;> by_cases hb : b.val < n
        · simp [ha, hb] at hdem
        · simp only [ha, hb, ↓reduceDIte, decide_eq_true_eq] at hdem
          have heq : (⟨a.val, ha⟩ : Fin n) = (wccDecodeAux b (not_lt.mp hb)).2 := Fin.ext hdem.2
          dsimp only [x', wlen]; simp only [ha, hb, ↓reduceDIte, heq]
          rw [hx.symm]; simp
        · simp only [ha, hb, ↓reduceDIte, decide_eq_true_eq] at hdem
          have heq : (⟨b.val, hb⟩ : Fin n) = (wccDecodeAux a (not_lt.mp ha)).2 := Fin.ext hdem.2
          dsimp only [x', wlen]; simp only [ha, hb, ↓reduceDIte, heq]
          rw [hx.symm]; simp
        · simp [ha, hb] at hdem
    refine ⟨x', hfeas, ?_⟩
    unfold multicutLPVal; rw [hsum_decomp]; unfold wccLPVal
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : x' (wccOrigVert e.1) (wccOrigVert e.2) = x e.1 e.2 := by
      dsimp only [x']; simp [wccOrigVert, e.1.isLt, e.2.isLt]
    have h2 : x' (wccOrigVert e.1) (wccAuxVert e.1 e.2) = 1 - x e.1 e.2 := by
      have hge : ¬ ((wccAuxVert e.1 e.2).val < n) := by unfold wccAuxVert; dsimp; omega
      dsimp only [x', wlen]
      simp only [wccOrigVert, e.1.isLt, hge, ↓reduceDIte, wccDecodeAux_auxVert, hx.diag, zero_add]
      exact min_eq_right (by linarith [hx.nonneg e.1 e.2])
    rw [h1, h2]
  · -- (4) Pairwise metric LP projection `x' → x`
    intro x' hfeas
    let x : Fin n → Fin n → ℝ := fun u v => x' (wccOrigVert u) (wccOrigVert v)
    have hx : PairwiseLPFeasible x :=
      { nonneg := fun u v => hfeas.1.nonneg _ _
        le_one := fun u v => hfeas.1.le_one _ _
        diag := fun u => hfeas.1.diag _
        symm := fun u v => hfeas.1.symm _ _
        tri := fun u v w => hfeas.1.tri _ _ _ }
    refine ⟨x, hx, ?_⟩
    unfold multicutLPVal; rw [hsum_decomp]; unfold wccLPVal
    refine Finset.sum_le_sum fun e he => ?_
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hdem : (wccToMulticut G).demand (wccOrigVert e.2) (wccAuxVert e.1 e.2) = true := by
      have h2 : ¬ ((wccAuxVert e.1 e.2).val < n) := by unfold wccAuxVert; dsimp; omega
      unfold wccToMulticut; dsimp only
      simp [h2, wccDecodeAux_auxVert, wccOrigVert, hlt]
    have h1eq : x' (wccOrigVert e.2) (wccAuxVert e.1 e.2) = 1 := hfeas.2 _ _ hdem
    have htri := hfeas.1.tri (wccOrigVert e.2) (wccOrigVert e.1) (wccAuxVert e.1 e.2)
    rw [h1eq, hfeas.1.symm (wccOrigVert e.2) (wccOrigVert e.1)] at htri
    have hle : 1 - x e.1 e.2 ≤ x' (wccOrigVert e.1) (wccAuxVert e.1 e.2) := by
      dsimp only [x]; linarith
    have hw := G.wMinus_nonneg e.1 e.2
    nlinarith

/-- **`DEFI '06` Black-Box Bidirectional Approximation-Preserving Equivalence
(`defi06_bidirectional_corrClust_multicut_equivalence`):**
For every approximation factor `α ≥ 1`:
1. Any `α`-approximation oracle for general weighted Correlation Clustering yields an
   `α`-approximation for every feasible Minimum Multicut instance (setting `P = α * totalCap + 1`);
2. Conversely, any `α`-approximation oracle for Minimum Multicut yields an `α`-approximation for
   every general weighted Correlation Clustering instance (relative to both integral and LP optima)! -/
theorem defi06_bidirectional_corrClust_multicut_equivalence {α : ℝ} (hα : 1 ≤ α) :
    (∀ {n : ℕ} (M : MulticutInst n) (cOpt : Clustering n), IsFeasibleMulticut M cOpt →
      let P : ℝ := α * multicutTotalCap M + 1
      have hP : 0 ≤ P := by
        have htot : 0 ≤ multicutTotalCap M :=
          Finset.sum_nonneg fun e _ => M.cap_nonneg e.1 e.2
        nlinarith
      ∀ cAlg : Clustering n,
        wccDisagree (multicutToWCC M P hP) cAlg ≤ α * wccDisagree (multicutToWCC M P hP) cOpt →
        IsFeasibleMulticut M cAlg ∧ multicutCost M cAlg ≤ α * multicutCost M cOpt) ∧
    (∀ {n : ℕ} (G : WeightedCorrClust n) (x : Fin n → Fin n → ℝ), PairwiseLPFeasible x →
      ∃ x' : Fin (n + n * n) → Fin (n + n * n) → ℝ,
        MulticutLPFeasible (wccToMulticut G) x' ∧
        multicutLPVal (wccToMulticut G) x' = wccLPVal G x ∧
        ∀ cAlg' : Clustering (n + n * n), IsFeasibleMulticut (wccToMulticut G) cAlg' →
          multicutCost (wccToMulticut G) cAlg' ≤ α * multicutLPVal (wccToMulticut G) x' →
          ∃ cAlg : Clustering n, wccDisagree G cAlg ≤ α * wccLPVal G x) := by
  refine ⟨?_, ?_⟩
  · intro n M cOpt hfeas P hP cAlg happrox
    have hdir1 := defi06_multicut_to_corrClust_approx_preserving M hP
    rw [hdir1.1 cOpt hfeas] at happrox
    have hcost_le : multicutCost M cOpt ≤ multicutTotalCap M := by
      unfold multicutCost multicutTotalCap
      refine Finset.sum_le_sum fun e _ => ?_
      split_ifs <;> [exact le_refl _; exact M.cap_nonneg _ _]
    have hltP : wccDisagree (multicutToWCC M P hP) cAlg < P := by dsimp only [P]; nlinarith
    obtain ⟨hfeasAlg, heqAlg⟩ := hdir1.2.2 cAlg hltP
    exact ⟨hfeasAlg, by linarith⟩
  · intro n G x hx
    have hdir2 := defi06_corrClust_to_multicut_approx_preserving G
    obtain ⟨x', hx'f, hx'val⟩ := hdir2.2.2.1 x hx
    refine ⟨x', hx'f, hx'val, fun cAlg' hfeas' happrox => ?_⟩
    obtain ⟨cAlg, hproj⟩ := hdir2.2.1 cAlg' hfeas'
    rw [hx'val] at happrox
    exact ⟨cAlg, le_trans hproj happrox⟩

/-! ## Section 4: Live `PNP` Seven-Target Atlas & Single Isolated `GrandBarrierSynthesis` Capstone -/

/-- **Unified Peano-Free Correlation Clustering & Multicut Atlas (`corr_clust_multicut_atlas`):**
Unites all four Correlation Clustering modules (`BBC '04`, `ACN '08`, `CMSY '15`, `CGW '05`,
`DEFI '06`) and bridges them directly into all seven live `PNP` targets without
`[Entailment.Consistent Peano]`. -/
theorem corr_clust_multicut_atlas :
    -- (1) `BBC '04`: Conservation law, `NP`-completeness (`atlas-lean`), & Max-Agree PTAS vs. Min-Disagree
    ((∀ {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n),
        disagreeCount G c + agreeCount G c = n * (n - 1) / 2) ∧
     (∀ inst : CorrClustInstance, CorrClustYes inst ↔
        ∃ cert : List ℕ, cert.length ≤ inst.1.length ∧ verifyCorrClust inst cert = true) ∧
     (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        (PNP.FiniteSearch.sat f = true ↔ CorrClustYes (reduceSATToCorrClust f)) ∧
        (reduceSATToCorrClust f).1.length ≤ 177 * (n + 4 * formulaNodes f + 2) ^ 4) ∧
     (∀ {ε : ℝ}, 0 < ε → ∃ k r m : ℕ, 1 ≤ k ∧ 1 ≤ r ∧ 1 ≤ m ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SignedCompleteGraph n),
          ∃ c : Clustering n, (1 - ε) * (optAgree G : ℝ) ≤ (agreeCount G c : ℝ))) ∧
    -- (2) `ACN '08`: `KwikCluster` `3`-approx (`29/10` at `n = 60`), `2.5`-LP pivot, & `2 - 2/(n-1)` gap
    ((∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        (kwikClusterExp G Finset.univ : ℝ) ≤ 3 * pairwiseLPVal G x ∧
        kwikClusterExp G Finset.univ ≤ 3 * (optDisagree G : ℚ)) ∧
     (kwikClusterExp (acnTightGraph 60) Finset.univ = 29 / 10 ∧ optDisagree (acnTightGraph 60) = 1) ∧
     (∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        lpPivotExp G acnIdRule x Finset.univ ≤ (5 / 2 : ℝ) * pairwiseLPVal G x) ∧
     (∀ {n : ℕ}, 3 ≤ n →
        (optDisagree (starGraph n) : ℝ) / pairwiseLPVal (starGraph n) (starHalfLP (n := n)) =
          2 - 2 / ((n : ℝ) - 1))) ∧
    -- (3) `CMSY '15`: `< 2.06` piecewise-quadratic LP pivot (`840563/408321 < 206/100`) & `k`-partite `3`-approx
    ((∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        lpPivotExp G cmsyRule x Finset.univ ≤ (206 / 100 : ℝ) * pairwiseLPVal G x) ∧
     ((840563 / 408321 : ℝ) < 206 / 100) ∧
     (∀ {n k : ℕ} (G : CompleteKPartiteGraph n k) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        kpLpPivotExp G cmsyKPartiteRule x Finset.univ ≤ 3 * kpPairwiseLPVal G x)) ∧
    -- (4) `CGW '05` & `DEFI '06`: deterministic `4`-approx, `APX`-hardness gap, & Multicut equivalence
    ((∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        (optDisagree G : ℝ) ≤ 4 * pairwiseLPVal G x) ∧
     (∀ {n : ℕ} (G : SignedCompleteGraph n), IsK22Free G → ∀ (C : Finset (Fin n)), C.Nonempty →
        ¬ (C.card = 3 ∧ clusterPlusEdges G C = 3) → C.card ≤ clusterExcess G C) ∧
     (∀ {n : ℕ} (G : WeightedCorrClust n) (x : Fin n → Fin n → ℝ), PairwiseLPFeasible x →
        ∃ x' : Fin (n + n * n) → Fin (n + n * n) → ℝ,
          MulticutLPFeasible (wccToMulticut G) x' ∧
          multicutLPVal (wccToMulticut G) x' = wccLPVal G x)) ∧
    -- (5) Live `PNP` 7-target bridge (`PY '86`, `RestrictedAssignment`, `SantaClaus`, `Arora '98`,
    --     `Algebrization`, `NaturalProofs`, `Pich VTC0/VNC1`, & choice-free `GrandBarrierSynthesis`)
    ((∀ (M : PNP.PY86SuccinctCircuitAndNExpModelCore.PYNTM) (x : Word) (m : Nat),
        PNP.PY86Succinct3SATAndGraphNExpCompleteCore.sat3Lang
          (PNP.PY86SuccinctCircuitAndNExpModelCore.expandTable (cookLevinSuccinct3SAT M x m)) =
            true ↔ M.acceptsIn x (2 ^ m - 1)) ∧
     (∀ {m : ℕ}, 2 ≤ m →
        MakespanBasicLPFeasible (restrictedGapInst m) m ∧
        ((2 * m - 1 : ℕ) : ℚ) / (m : ℚ) = 2 - 1 / (m : ℚ)) ∧
     (∀ {m : ℕ}, 2 ≤ m →
        BasicLPFeasible (bs06Instance m) m ∧ ConfigLPFeasible (bs06Instance m) 1 ∧
        ∀ T, 2 ≤ T → ¬ ConfigLPFeasible (bs06Instance m) T) ∧
     (∀ {ι : Type*} (s : Finset ι), s.Nonempty → ∀ (f : ι → ℝ) (B : ℝ),
        ∑ i ∈ s, f i ≤ (s.card : ℝ) * B → ∃ i ∈ s, f i ≤ B) ∧
     (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨fun G c => bbc04_conservation_law G c, correlationClustering_mem_NP,
      fun f => satDec_polyManyOneRed_correlationClustering f,
      fun hε => by
        obtain ⟨k, r, m, hk, hr, hm, hall⟩ := bbc04_maxAgree_block_sample_ptas hε
        exact ⟨k, r, m, hk, hr, hm, fun hn G => by
          obtain ⟨c, _, hok⟩ := hall hn G; exact ⟨c, hok⟩⟩⟩,
    ⟨fun {_} G {x} hx => ⟨(acn08_kwikCluster_three_approx G).1 x hx,
        (acn08_kwikCluster_three_approx G).2⟩,
      witness_acn08_tightness_n60,
      fun {_} G {_} hx => acn08_lp_pivot_five_halves_approx G hx,
      fun hn => starGraph_integrality_gap_eq hn⟩,
    ⟨fun {_} G {_} hx => cmsy15_lp_pivot_206_approx G hx,
      witness_cmsy15_206_bounds.2.1,
      fun {_ _} G {_} hx => cmsy15_kPartite_three_approx G hx⟩,
    ⟨fun {_} G {_} hx => (cgw05_deterministic_ball_four_approx G hx).2,
      fun G hK C hC hnot => k22Free_nonTriangle_excess_ge_card G hK C hC hnot,
      fun G x hx => (defi06_corrClust_to_multicut_approx_preserving G).2.2.1 x hx⟩,
    ⟨cookLevinSuccinct3SAT_iff,
      fun hm => ⟨(restrictedGap_exact_separation hm).1, (restrictedGap_exact_separation hm).2.2.2.2⟩,
      fun hm => ⟨(bs06_exact_m_separation hm).1, (bs06_exact_m_separation hm).2.2.1,
        (bs06_exact_m_separation hm).2.2.2.1⟩,
      fun s hs f B hsum => exists_le_avg_finset s hs f B hsum,
      three_barriers_p_vs_np_synthesis.1.1,
      fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
      v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Single Isolated Grand Barrier Capstone (`corr_clust_grand_barrier_capstone`):**
Isolates `[Entailment.Consistent Peano]` strictly to this final capstone theorem, uniting the
complete Correlation Clustering / Multicut hierarchy (`BBC '04` `NP`-c & PTAS, `ACN '08` `3` / `2.5` /
`2 - 2/(n-1)`, `CMSY '15` `< 2.06` & `k`-partite `3`, `CGW '05` `4`-approx & `APX`-hardness,
`DEFI '06` Multicut equivalence) with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem corr_clust_grand_barrier_capstone [Entailment.Consistent Peano] :
    -- (A) Core Correlation Clustering & Multicut approximation hierarchy
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.FiniteSearch.sat f = true ↔ CorrClustYes (reduceSATToCorrClust f)) ∧
     (∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        lpPivotExp G cmsyRule x Finset.univ ≤ (206 / 100 : ℝ) * pairwiseLPVal G x) ∧
     (∀ {n : ℕ}, 3 ≤ n →
        (optDisagree (starGraph n) : ℝ) / pairwiseLPVal (starGraph n) (starHalfLP (n := n)) =
          2 - 2 / ((n : ℝ) - 1)) ∧
     (∀ {n : ℕ} (G : SignedCompleteGraph n) {x : Fin n → Fin n → ℝ}, PairwiseLPFeasible x →
        (optDisagree G : ℝ) ≤ 4 * pairwiseLPVal G x)) ∧
    -- (B) Live `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨fun f => (satDec_polyManyOneRed_correlationClustering f).1,
    fun {_} G {_} hx => cmsy15_lp_pivot_206_approx G hx,
    fun hn => starGraph_integrality_gap_eq hn,
    fun {_} G {_} hx => (cgw05_deterministic_ball_four_approx G hx).2⟩,
   ⟨hgb.1.1, hgb.2.1.1, hgb.2.2.2.1⟩⟩

end PNP.CGW05DEFI06GeneralCorrClustMulticutAtlas
