/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GJW16GadgetAndBenesRoutabilityCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.RothvossMatchingPolytopeEFLBCore

/-!
# Göös–Jain–Watson (2016/2018) Homogeneity Lemma, Information Lower Bounds, & `1-vs-3` / `3-vs-7` Core

This module proves the information-theoretic and nonnegative-factorization core of Mika Göös,
Rahul Jain, and Thomas Watson, *Extension Complexity of Independent Set Polytopes*, *FOCS 2016*
(`https://doi.org/10.1109/FOCS.2016.67`) and *SIAM J. Comput.* 47(1):241–269 (2018)
(`https://doi.org/10.1137/16M109884X`, `arXiv:1604.07062`,
`https://doi.org/10.48550/arXiv.1604.07062`):

1. **Finite Total Variation, Pinsker–Jensen Bridge, & `[BJKS04]` Direct Sum (`Section 1`):**
   - Total variation distance `tvDist` on `FinDist`, exact `1 - ∑ min`, convexity, `4α` TV
     normalization (`sum_abs_sub_eq_four_alpha_tvDist`), and the Pinsker–Jensen bound
     (`avg_tvDist_sq_le_half_jensen`) derived directly from
     `QuantumPinskerSDPEntropyCore.classical_pinsker_ineq`.
   - Pointwise block direct sum (`direct_sum_disjoint_blocks`) over arbitrary pairwise-disjoint
     subsets `S : Fin t → Finset (Fin m)` derived directly from
     `LRT22EntropyAndInfoTheoryCore.{condEntropy_pi_le_sum, entropy_le_log2_fintype_card}`.
   - Elementary algebraic inequalities for `Claim 9` (`claim9_pointwise_algebra`), the Fano
     `7 · 2 - 6 = 8` budget (`fano_pointwise_budget`), and exact uniform ordered-pair permutation
     averaging (`avg_perm_pair_eq`).

2. **Multi-Gadget Windows, `Claim 12` Parallel Walk, & Explicit-Constant Homogeneity Lemma
   (`Section 2`):**
   - Multi-gadget windows `MultiWindow m z` (`96^m` windows) and exact product-fiber identity
     (`product_fiber_sum`) lifting `GJW16GadgetAndBenesRoutabilityCore.{gadgetWalk_endpoints_count,
     gadgetWalk_step_count, window_membership_counts}` to `m` parallel coordinates.
   - Explicit-constant **Homogeneity Lemma** (`homogeneity_expectation_lb`,
     `homogeneity_block_expectation`, and Markov corollary `homogeneity_high_prob_corollary`) with
     explicit constant `384 * √(2 * I)`.

3. **Eulerian Smoothing, `1-vs-3` Lemma, & Repaired All-`k ≥ 3` `3-vs-7` Lemma (`Section 3`):**
   - Exact Eulerian cycle-space smoothing (`smoothNonnegFactor`) of any rank-`r` nonnegative
     factorization of `tseitinGadgetSlack`, preserving rank `r` and enforcing exact invariance
     under Eulerian multi-window flips (`rectWeight_flipMultiWin_eulerian`).
   - Exact `2 × 2` stretched-grid product identity (`rectWeight_grid_prod_eq`) and `1`-violation
     disjointness (`rectWeight_disjoint_of_one_viol`) directly atop
     `GJW16GadgetAndBenesRoutabilityCore.{directed_isStretchedAndNand, directed_flips_bijective,
     directedDiag_cut_and_paste}`.
   - Explicit non-asymptotic **`1-vs-3` Lemma** (`one_vs_three_expectation_lb`: expectation bound
     `3072 * √(2 * log2 r / (k - 1))`) and repaired all-`k ≥ 3` **`3-vs-7` Lemma**
     (`three_vs_seven_expectation_lb`: floor `m' = (k - 1) / 2 ≥ 1`, expectation bound
     `9216 * √(2 * log2 r / m')`, eliminating the even-`k - 1` restriction of `Sec. 6.7`).
-/

set_option autoImplicit false

namespace PNP.GJW16HomogeneityAndTseitinInfoLBCore

open scoped BigOperators
open PNP.Urquhart87ExpanderTseitinCore
open PNP.GJW16GadgetAndBenesRoutabilityCore
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.QuantumPinskerSDPEntropyCore (ProbDist AbsCont klDiv l1Dist klDiv_nonneg
  classical_pinsker_ineq)
open PNP.RothvossMatchingPolytopeEFLBCore

/-! ## Section 1: Finite Total Variation, Pinsker–Jensen Bridge, & Direct Sum -/

/-- Total variation distance `Δ(p, q) = (1 / 2) * ∑_a |p(a) - q(a)|` on finite distributions. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p.prob a - q.prob a|

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : FinDist α) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance from a distribution to itself is `0`. -/
@[simp] theorem tvDist_self {α : Type*} [Fintype α] (p : FinDist α) : tvDist p p = 0 := by
  simp [tvDist]

/-- Total variation distance is symmetric. -/
theorem tvDist_symm {α : Type*} [Fintype α] (p q : FinDist α) : tvDist p q = tvDist q p := by
  unfold tvDist; congr 1; exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- Triangle inequality for total variation distance. -/
theorem tvDist_triangle {α : Type*} [Fintype α] (p q r : FinDist α) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _) (by norm_num)

/-- Positive-part formula: `tvDist p q = ∑_a max (p a - q a) 0`. -/
theorem tvDist_eq_sum_pos_part {α : Type*} [Fintype α] (p q : FinDist α) :
    tvDist p q = ∑ a : α, max (p.prob a - q.prob a) 0 := by
  have hpt : ∀ x : ℝ, 2 * max x 0 = |x| + x := fun x => by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]; ring
    · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  have hsum : 2 * ∑ a : α, max (p.prob a - q.prob a) 0 =
      ∑ a : α, |p.prob a - q.prob a| + ∑ a : α, (p.prob a - q.prob a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => hpt _
  have hzero : ∑ a : α, (p.prob a - q.prob a) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  rw [hzero, add_zero] at hsum; unfold tvDist; linarith

/-- Overlap identity: `tvDist p q = 1 - ∑_a min (p a) (q a)`. -/
theorem tvDist_eq_one_sub_sum_min {α : Type*} [Fintype α] (p q : FinDist α) :
    tvDist p q = 1 - ∑ a : α, min (p.prob a) (q.prob a) := by
  rw [tvDist_eq_sum_pos_part]
  have hpt : ∀ x y : ℝ, min x y + max (x - y) 0 = x := fun x y => by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hyx, max_eq_left (by linarith)]; ring
  have hsum : (∑ a : α, min (p.prob a) (q.prob a)) + (∑ a : α, max (p.prob a - q.prob a) 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, (min (p.prob a) (q.prob a) + max (p.prob a - q.prob a) 0)
        = ∑ a : α, p.prob a := Finset.sum_congr rfl fun _ _ => hpt _ _
      _ = 1 := p.sum_one
  linarith

/-- Total variation distance is at most `1`. -/
theorem tvDist_le_one {α : Type*} [Fintype α] (p q : FinDist α) : tvDist p q ≤ 1 := by
  rw [tvDist_eq_one_sub_sum_min]
  have hnn : 0 ≤ ∑ a : α, min (p.prob a) (q.prob a) :=
    Finset.sum_nonneg fun a _ => le_min (p.nonneg a) (q.nonneg a)
  linarith

/-- **GJW16 `4α` TV Normalization (`Sec. 6.7`):** for nonnegative weight vectors `f, g` summing to
`2 * c` (`c > 0`), `∑_a |f a - g a| = 4 * c * tvDist (f / (2c)) (g / (2c))`. -/
theorem sum_abs_sub_eq_four_alpha_tvDist {α : Type*} [Fintype α]
    {c : ℝ} (hc : 0 < c) (f g : α → ℝ) (p q : FinDist α)
    (hp : ∀ a, p.prob a = f a / (2 * c)) (hq : ∀ a, q.prob a = g a / (2 * c)) :
    ∑ a : α, |f a - g a| = 4 * c * tvDist p q := by
  unfold tvDist
  have h2c : 0 < 2 * c := by linarith
  have hterm : ∀ a : α, |p.prob a - q.prob a| = |f a - g a| / (2 * c) := fun a => by
    rw [hp a, hq a, ← sub_div, abs_div, abs_of_pos h2c]
  simp_rw [hterm, ← Finset.sum_div]
  field_simp [ne_of_gt hc]; ring

/-- Uniform average of a family of finite distributions `K : ι → FinDist α`. -/
noncomputable def avgDist {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (K : ι → FinDist α) : FinDist α where
  prob a := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (K i).prob a
  nonneg a := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => (K i).nonneg a)
  sum_one := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [fun i => (K i).sum_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))

/-- Convexity of total variation distance in its first argument under uniform averaging. -/
theorem tvDist_avgDist_left_le {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α]
    (K : ι → FinDist α) (q : FinDist α) :
    tvDist (avgDist K) q ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, tvDist (K i) q := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold tvDist avgDist; dsimp only
  have hstep : ∑ a : α, |(Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (K i).prob a) - q.prob a| ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ a : α, |(K i).prob a - q.prob a| := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hrew : (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (K i).prob a) - q.prob a =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((K i).prob a - q.prob a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
      congr 1; rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr (le_of_lt hpos))
  calc (1 / 2 : ℝ) * ∑ a : α, |(Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, (K i).prob a) - q.prob a|
      ≤ (1 / 2 : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ a : α, |(K i).prob a - q.prob a|) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((1 / 2 : ℝ) * ∑ a : α, |(K i).prob a - q.prob a|) := by
        rw [← Finset.mul_sum]; ring

/-- Convert a `FinDist (Fin r)` to a `QuantumPinskerSDPEntropyCore.ProbDist r`. -/
def toProbDist {r : ℕ} (p : FinDist (Fin r)) : ProbDist r where
  val := p.prob
  nonneg := p.nonneg
  sum_one := p.sum_one

/-- Every component `K i` is absolutely continuous with respect to `avgDist K`. -/
theorem absCont_avgDist {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℕ}
    (K : ι → FinDist (Fin r)) (i : ι) :
    AbsCont (toProbDist (K i)) (toProbDist (avgDist K)) := by
  intro t ht
  dsimp only [toProbDist, avgDist] at ht ⊢
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum0 : ∑ j : ι, (K j).prob t = 0 := (mul_eq_zero.mp ht).resolve_left (ne_of_gt hpos)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (K j).nonneg t)).mp hsum0 i (Finset.mem_univ i)

/-- **Exact Jensen–KL Identity:** `(ln 2)` times the entropy Jensen gap of `avgDist K` equals the
average natural-log KL divergence from `K i` to `avgDist K`. -/
theorem jensen_entropy_eq_avg_klDiv {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℕ}
    (K : ι → FinDist (Fin r)) :
    Real.log 2 * (entropyOf (avgDist K) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i)) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, klDiv (toProbDist (K i)) (toProbDist (avgDist K)) := by
  have hterm : ∀ x : ℝ, 0 ≤ x → Real.log 2 * negMulLog2 x = -(x * Real.log x) := fun x hx => by
    unfold negMulLog2 log2
    split_ifs with h0
    · have hx0 : x = 0 := le_antisymm h0 hx; simp [hx0]
    · field_simp [log_two_ne_zero]
  have hE : ∀ p : FinDist (Fin r),
      Real.log 2 * entropyOf p = ∑ t : Fin r, -(p.prob t * Real.log (p.prob t)) := fun p => by
    unfold entropyOf; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => hterm (p.prob t) (p.nonneg t)
  have hLHS :
      Real.log 2 * (entropyOf (avgDist K) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i)) =
      ∑ t : Fin r, (-((avgDist K).prob t * Real.log ((avgDist K).prob t)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, -((K i).prob t * Real.log ((K i).prob t))) := by
    rw [mul_sub, hE (avgDist K), mul_left_comm, Finset.mul_sum]
    have h2 : (∑ i : ι, Real.log 2 * entropyOf (K i)) =
        ∑ t : Fin r, ∑ i : ι, -((K i).prob t * Real.log ((K i).prob t)) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => hE (K i)
    rw [h2, Finset.mul_sum, Finset.sum_sub_distrib]
  have hperT : ∀ t : Fin r,
      -((avgDist K).prob t * Real.log ((avgDist K).prob t)) -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, -((K i).prob t * Real.log ((K i).prob t)) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (K i).prob t * Real.log ((K i).prob t / (avgDist K).prob t) := by
    intro t
    rcases eq_or_lt_of_le ((avgDist K).nonneg t) with hm0 | hmpos
    · have hzero : ∀ i : ι, (K i).prob t = 0 := fun i => absCont_avgDist K i t hm0.symm
      simp [hm0.symm, hzero]
    · have hlog_split : ∀ i : ι,
          (K i).prob t * Real.log ((K i).prob t / (avgDist K).prob t) =
          (K i).prob t * Real.log ((K i).prob t) -
            (K i).prob t * Real.log ((avgDist K).prob t) := fun i => by
        rcases eq_or_lt_of_le ((K i).nonneg t) with hp0 | hppos
        · simp [hp0.symm]
        · rw [Real.log_div (ne_of_gt hppos) (ne_of_gt hmpos), mul_sub]
      simp_rw [hlog_split, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
      have havg_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (K i).prob t = (avgDist K).prob t := rfl
      rw [mul_sub, ← mul_assoc, havg_eq]; ring
  rw [hLHS, Finset.sum_congr rfl fun t _ => hperT t]
  unfold klDiv toProbDist; dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Jensen entropy gap of a uniform mixture is nonnegative. -/
theorem jensen_entropy_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℕ}
    (K : ι → FinDist (Fin r)) :
    0 ≤ entropyOf (avgDist K) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i) := by
  have hkl : 0 ≤ (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, klDiv (toProbDist (K i)) (toProbDist (avgDist K)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => klDiv_nonneg (absCont_avgDist K i))
  rw [← jensen_entropy_eq_avg_klDiv] at hkl
  exact nonneg_of_mul_nonneg_right hkl log_two_pos

/-- **Pinsker–Jensen Average TV Bound (`avg_tvDist_sq_le_half_jensen`):**
`E_i[tvDist (K i) (avgDist K)^2] ≤ (1 / 2) * (H(avgDist K) - E_i[H(K i)])`. -/
theorem avg_tvDist_sq_le_half_jensen {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℕ}
    (K : ι → FinDist (Fin r)) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (tvDist (K i) (avgDist K)) ^ 2 ≤
      (1 / 2 : ℝ) * (entropyOf (avgDist K) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i)) := by
  have hper : ∀ i : ι, 2 * (tvDist (K i) (avgDist K)) ^ 2 ≤
      klDiv (toProbDist (K i)) (toProbDist (avgDist K)) := fun i => by
    have hpin := classical_pinsker_ineq (absCont_avgDist K i)
    have hl1 : l1Dist (toProbDist (K i)) (toProbDist (avgDist K)) =
        2 * tvDist (K i) (avgDist K) := by unfold l1Dist tvDist toProbDist; dsimp only; ring
    rw [hl1] at hpin; nlinarith
  have hsum : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (2 * (tvDist (K i) (avgDist K)) ^ 2) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, klDiv (toProbDist (K i)) (toProbDist (avgDist K)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← jensen_entropy_eq_avg_klDiv, ← Finset.mul_sum] at hsum
  have hgap_nn := jensen_entropy_nonneg K
  have hlog_le : Real.log 2 * (entropyOf (avgDist K) -
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i)) ≤
      entropyOf (avgDist K) - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, entropyOf (K i) := by
    nlinarith [log_two_lt_one]
  linarith

/-- Uniform-average Cauchy–Schwarz inequality: `(E_i[f i])^2 ≤ E_i[(f i)^2]`. -/
theorem avg_sq_le_avg_of_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        2 * (Fintype.card ι : ℝ) * (∑ i : ι, (f i) ^ 2) - 2 * (∑ i : ι, f i) ^ 2 := by
      have hterm : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - 2 * (f i * f j) :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  rw [mul_pow]
  have h1 : (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i : ι, f i) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have h2 : (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i) ^ 2 := by
    field_simp [ne_of_gt hpos]
  linarith

/-- Concavity of `Real.sqrt` under uniform finite averaging: `E_i[√(f i)] ≤ √(E_i[f i])`. -/
theorem avg_sqrt_le_sqrt_avg {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.sqrt (f i) ≤
      Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) := by
  have hsq : ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.sqrt (f i)) ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i := by
    calc ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.sqrt (f i)) ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (Real.sqrt (f i)) ^ 2 :=
          avg_sq_le_avg_of_sq (fun i => Real.sqrt (f i))
      _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i := by
          congr 1; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hf i)
  exact Real.le_sqrt_of_sq_le hsq

/-- **Exact Uniform Ordered-Pair Permutation Averaging (`avg_perm_pair_eq`):**
for any `n ≥ 2`, any distinct indices `a ≠ b : Fin n`, and any real function `f : Fin n → Fin n → ℝ`,
averaging `f (σ a) (σ b)` over all `σ ∈ Equiv.Perm (Fin n)` equals the uniform average of `f i j`
over all `n * (n - 1)` ordered distinct pairs `i ≠ j`. -/
theorem avg_perm_pair_eq {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b)
    (f : Fin n → Fin n → ℝ) :
    ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), f (σ a) (σ b) =
      ((n * (n - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j := by
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.2 ≠ p.1
  have hpairs_card : pairs.card = n * (n - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h2 : ∀ i : Fin n, (∑ j : Fin n, if j ≠ i then 1 else 0) = n - 1 := fun i => by
      rw [← Finset.card_filter]
      have : (Finset.univ.filter fun j : Fin n => j ≠ i) = Finset.univ.erase i := by ext j; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [h2]; simp
  have hcnt : ∀ p ∈ pairs,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = p.1 ∧ σ b = p.2).card *
        (n * (n - 1)) = Fintype.card (Equiv.Perm (Fin n)) := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hp).2
    have heq_cnt : ∀ q ∈ pairs,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = q.1 ∧ σ b = q.2).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = i ∧ σ b = j).card := by
      intro ⟨i', j'⟩ hq
      have hij' : i' ≠ j' := Ne.symm (Finset.mem_filter.mp hq).2
      let τ1 : Equiv.Perm (Fin n) := Equiv.swap i i'
      let τ : Equiv.Perm (Fin n) := Equiv.swap (τ1 j) j' * τ1
      have hτi : τ i = i' := by
        simp only [τ, τ1, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hne1 : i' ≠ Equiv.swap i i' j := fun heq =>
          hij ((Equiv.swap i i').injective (by simpa [Equiv.swap_apply_left] using heq))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hij']
      have hτj : τ j = j' := by simp [τ, τ1]
      refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact ⟨by simp [Equiv.Perm.mul_apply, hσ.1, ← hτi],
          by simp [Equiv.Perm.mul_apply, hσ.2, ← hτj]⟩
      · intro _ _ _ _ h; exact mul_left_cancel h
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨τ * σ, by simp [Equiv.Perm.mul_apply, hσ.1, hσ.2, hτi, hτj], by simp⟩
    have hsum_all := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := pairs) (f := fun σ => (σ a, σ b)) (fun σ _ =>
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun (heq : σ b = σ a) => hab (σ.injective heq.symm)⟩))
    rw [Finset.card_univ] at hsum_all
    have hrew : (∑ q ∈ pairs, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (σ a, σ b) = q).card) =
      ∑ q ∈ pairs, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        σ a = i ∧ σ b = j).card := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← heq_cnt q hq]; congr 1; ext σ; simp [Prod.ext_iff]
    rw [hrew, Finset.sum_const, smul_eq_mul, hpairs_card, mul_comm] at hsum_all
    exact hsum_all.symm
  have hfib : (∑ σ : Equiv.Perm (Fin n), f (σ a) (σ b)) =
      ∑ p ∈ pairs,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = p.1 ∧ σ b = p.2).card : ℝ) *
          f p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := pairs)
      (g := fun σ : Equiv.Perm (Fin n) => (σ a, σ b))
      (fun σ _ => by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun heq => hab (σ.injective heq.symm))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ a, σ b) = p) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = p.1 ∧ σ b = p.2) := by
      ext σ; simp [Prod.ext_iff]
    rw [hfilt]
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ a = p.1 ∧ σ b = p.2),
        f (σ a) (σ b) = f p.1 p.2 := fun σ hσ => by
      rcases (Finset.mem_filter.mp hσ).2 with ⟨h1, h2⟩; rw [h1, h2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum]
  have hcardS : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hpair_pos : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hsimp :
      ∑ p ∈ pairs, ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ a = p.1 ∧ σ b = p.2).card : ℝ) *
          f p.1 p.2) =
      ((n * (n - 1) : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, f p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mul_assoc]
    have hcntR : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          σ a = p.1 ∧ σ b = p.2).card : ℝ) * ((n * (n - 1) : ℕ) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hcnt p hp
    congr 1; field_simp [ne_of_gt hcardS, ne_of_gt hpair_pos]; linarith
  rw [hsimp]; congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]; congr 1; ext j; simp

/-- Mask a Boolean vector `a : Fin m → Bool` to coordinates in `S : Finset (Fin m)`. -/
def maskBits {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) : Fin m → Bool :=
  fun e => if e ∈ S then a e else false

/-- Joint distribution on `(Fin m → Bool) × Fin r` with uniform `a` and conditional channel `K a`. -/
noncomputable def boolChannelJoint {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r)) :
    FinDist ((Fin m → Bool) × Fin r) where
  prob p := ((2 : ℝ) ^ m)⁻¹ * (K p.1).prob p.2
  nonneg p := mul_nonneg (inv_nonneg.mpr (by positivity)) ((K p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin m → Bool, ∑ t : Fin r, ((2 : ℝ) ^ m)⁻¹ * (K a).prob t = ((2 : ℝ) ^ m)⁻¹ :=
      fun a => by rw [← Finset.mul_sum, (K a).sum_one, mul_one]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

/-- Uniform average of `K : (Fin m → Bool) → FinDist (Fin r)` over coordinates outside `S`, holding
coordinates in `S` fixed to `a`. -/
noncomputable def avgOutside {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Finset (Fin m)) (a : Fin m → Bool) : FinDist (Fin r) :=
  avgDist (fun b : Fin m → Bool => K (fun e => if e ∈ S then a e else b e))

/-- Block mutual information `I(R ; A|_S)` of channel `K` on uniform `A : Fin m → Bool`. -/
noncomputable def blockMI {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Finset (Fin m)) : ℝ :=
  entropyOf (avgDist K) - ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, entropyOf (avgOutside K S a)

private theorem card_maskBits_fiber {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) :
    (Finset.univ.filter fun b : Fin m → Bool => maskBits S b = maskBits S a).card =
      2 ^ (m - S.card) := by
  let fiber := Finset.univ.filter fun b : Fin m → Bool => maskBits S b = maskBits S a
  have hcard : fiber.card = (Finset.univ : Finset (({e : Fin m // e ∉ S}) → Bool)).card := by
    refine Finset.card_bij (fun b _ e => b e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : maskBits S b₁ = maskBits S a := (Finset.mem_filter.mp hb₁).2
      have h2 : maskBits S b₂ = maskBits S a := (Finset.mem_filter.mp hb₂).2
      funext e
      by_cases he : e ∈ S
      · have h12 := congrFun (h1.trans h2.symm) e
        simpa [maskBits, he] using h12
      · exact congrFun heq ⟨e, he⟩
    · intro g _
      let b : Fin m → Bool := fun e => if he : e ∈ S then a e else g ⟨e, he⟩
      refine ⟨b, ?_, funext fun ⟨e, he⟩ => by simp [b, he]⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      funext e; by_cases he : e ∈ S <;> simp [maskBits, b, he]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin]

private theorem card_maskBits_support {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ S → c e = false).card = 2 ^ S.card := by
  have hcard : (Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ S → c e = false).card =
      (Finset.univ : Finset (({e : Fin m // e ∈ S}) → Bool)).card := by
    refine Finset.card_bij (fun c _ e => c e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      funext e; by_cases he : e ∈ S
      · exact congrFun heq ⟨e, he⟩
      · rw [h1 e he, h2 e he]
    · intro g _
      let c : Fin m → Bool := fun e => if he : e ∈ S then g ⟨e, he⟩ else false
      refine ⟨c, ?_, funext fun ⟨e, he⟩ => by simp [c, he]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he; simp [c, he]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem maskBitsSupp_nonempty {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ S → c e = false).Nonempty :=
  ⟨fun _ => false, by simp⟩

private theorem map_maskBits_eq_uniform {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Finset (Fin m)) :
    (boolChannelJoint K).map (fun p => maskBits S p.1) =
      FinDist.uniform (Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ S → c e = false)
        (maskBitsSupp_nonempty S) := by
  ext c
  simp only [FinDist.map, FinDist.uniform, boolChannelJoint]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin m → Bool,
      (∑ t : Fin r, if maskBits S a = c then ((2 : ℝ) ^ m)⁻¹ * (K a).prob t else 0) =
      if maskBits S a = c then ((2 : ℝ) ^ m)⁻¹ else 0 := fun a => by
    by_cases h : maskBits S a = c
    · simp only [h, ↓reduceIte, ← Finset.mul_sum, (K a).sum_one, mul_one]
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [card_maskBits_support S]
  split_ifs with hmem
  · have hc : ∀ e, e ∉ S → c e = false := (Finset.mem_filter.mp hmem).2
    have hmc : maskBits S c = c := by
      funext e; by_cases he : e ∈ S <;> simp [maskBits, he, hc]
    have hfilt : (Finset.univ.filter fun a : Fin m → Bool => maskBits S a = c).card =
        2 ^ (m - S.card) := by simpa [hmc] using card_maskBits_fiber S c
    rw [hfilt]
    have hle : S.card ≤ m := by simpa using S.card_le_univ
    have hpow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (m - S.card) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    push_cast
    field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, show (2 : ℝ) ^ S.card ≠ 0 by positivity]
    linarith
  · have hc : ¬ (∀ e, e ∉ S → c e = false) := fun h =>
      hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
    have hempty : (Finset.univ.filter fun a : Fin m → Bool => maskBits S a = c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ heq; apply hc; intro e he
      have := congrFun heq e; simpa [maskBits, he] using this.symm
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

private theorem avgOutside_eq_fiber_avg {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Finset (Fin m)) (a : Fin m → Bool) (t : Fin r) :
    (avgOutside K S a).prob t =
      ((2 : ℝ) ^ (m - S.card))⁻¹ *
        ∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool => maskBits S b = maskBits S a),
          (K b).prob t := by
  unfold avgOutside avgDist; dsimp only
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let fiber := Finset.univ.filter (fun b : Fin m → Bool => maskBits S b = maskBits S a)
  let proj : (Fin m → Bool) → (Fin m → Bool) := fun b e => if e ∈ S then a e else b e
  have hgroup : (∑ b : Fin m → Bool, (K (proj b)).prob t) =
      (2 : ℝ) ^ S.card * ∑ c ∈ fiber, (K c).prob t := by
    have h1 : ∀ c ∈ fiber, (Finset.univ.filter fun b : Fin m → Bool => proj b = c).card =
        2 ^ S.card := by
      intro c hc
      have hcm : maskBits S c = maskBits S a := (Finset.mem_filter.mp hc).2
      have hcard : (Finset.univ.filter fun b : Fin m → Bool => proj b = c).card =
          (Finset.univ : Finset (({e : Fin m // e ∈ S}) → Bool)).card := by
        refine Finset.card_bij (fun b _ e => b e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1' := (Finset.mem_filter.mp hb₁).2
          have h2' := (Finset.mem_filter.mp hb₂).2
          funext e; by_cases he : e ∈ S
          · exact congrFun heq ⟨e, he⟩
          · have e1 := congrFun h1' e; have e2 := congrFun h2' e
            simp [proj, he] at e1 e2; rw [e1, e2]
        · intro g _
          let b : Fin m → Bool := fun e => if he : e ∈ S then g ⟨e, he⟩ else c e
          refine ⟨b, ?_, funext fun ⟨e, he⟩ => by simp [b, he]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext e; by_cases he : e ∈ S
          · have := congrFun hcm e; simp [maskBits, he] at this; simp [proj, he, this]
          · simp [proj, b, he]
      rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := fiber) (g := proj)
      (fun b _ => by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        funext e; by_cases he : e ∈ S <;> simp [maskBits, proj, he])]
    have hconst : ∀ c ∈ fiber,
        (∑ b ∈ Finset.univ.filter (fun b : Fin m → Bool => proj b = c), (K (proj b)).prob t) =
        (2 : ℝ) ^ S.card * (K c).prob t := fun c hc => by
      have hc' : ∀ b ∈ Finset.univ.filter (fun b : Fin m → Bool => proj b = c),
          (K (proj b)).prob t = (K c).prob t := fun b hb => by rw [(Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hc', Finset.sum_const, nsmul_eq_mul, h1 c hc]; push_cast; rfl
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  rw [hgroup]
  have hle : S.card ≤ m := by simpa using S.card_le_univ
  have hpow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (m - S.card) = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  push_cast; rw [← mul_assoc]; congr 1
  field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, show (2 : ℝ) ^ (m - S.card) ≠ 0 by positivity]
  linarith

/-- Exact equivalence between `blockMI K S` and `LRT22.mutualInfo (boolChannelJoint K) Prod.snd (maskBits S)`. -/
theorem blockMI_eq_mutualInfo {m r : ℕ} (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Finset (Fin m)) :
    blockMI K S = mutualInfo (boolChannelJoint K) Prod.snd (fun p => maskBits S p.1) := by
  unfold blockMI mutualInfo
  have hmarg : (boolChannelJoint K).map Prod.snd = avgDist K := by
    ext t; simp only [FinDist.map, boolChannelJoint, avgDist]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin m → Bool,
        (∑ t' : Fin r, if t' = t then ((2 : ℝ) ^ m)⁻¹ * (K a).prob t' else 0) =
        ((2 : ℝ) ^ m)⁻¹ * (K a).prob t := fun a => by simp
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hE1 : entropy (boolChannelJoint K) Prod.snd = entropyOf (avgDist K) := by
    unfold entropy; rw [hmarg]
  rw [hE1]; congr 1
  rw [condEntropy_eq_sum_condOn]
  let supp := Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ S → c e = false
  have hmap := map_maskBits_eq_uniform K S
  have hle : S.card ≤ m := by simpa using S.card_le_univ
  have hsupp_card : supp.card = 2 ^ S.card := card_maskBits_support S
  have hcond_eq : ∀ (c : Fin m → Bool) (hc : c ∈ supp)
      (hpos : 0 < ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c),
      ((boolChannelJoint K).condOn (fun p => maskBits S p.1) c hpos).map Prod.snd =
        avgOutside K S c := by
    intro c hc hpos
    have hmc : maskBits S c = c := by
      have hc' := (Finset.mem_filter.mp hc).2
      funext e; by_cases he : e ∈ S <;> simp [maskBits, he, hc']
    ext t
    rw [FinDist.map_condOn_prob, avgOutside_eq_fiber_avg, hmap]
    have hprob_u : (FinDist.uniform supp (maskBitsSupp_nonempty S)).prob c = ((2 : ℝ) ^ S.card)⁻¹ := by
      simp [FinDist.uniform, hc, hsupp_card]
    change (FinDist.map (boolChannelJoint K) (fun p => (p.2, maskBits S p.1))).prob (t, c) /
        (FinDist.uniform supp (maskBitsSupp_nonempty S)).prob c = _
    rw [hprob_u]
    simp only [FinDist.map, boolChannelJoint, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ b : Fin m → Bool,
        (∑ t' : Fin r, if t' = t ∧ maskBits S b = c then ((2 : ℝ) ^ m)⁻¹ * (K b).prob t' else 0) =
        if maskBits S b = c then ((2 : ℝ) ^ m)⁻¹ * (K b).prob t else 0 := fun b => by
      by_cases hb : maskBits S b = c <;> simp [hb]
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [show (Finset.univ.filter fun b : Fin m → Bool => maskBits S b = c) =
      (Finset.univ.filter fun b : Fin m → Bool => maskBits S b = maskBits S c) by simp [hmc]]
    have hpow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (m - S.card) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, show (2 : ℝ) ^ (m - S.card) ≠ 0 by positivity]
    rw [mul_assoc, hpow, mul_comm]
  have hRHS :
      (∑ c : Fin m → Bool,
        if hc : 0 < ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c then
          ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c *
            entropy ((boolChannelJoint K).condOn (fun p => maskBits S p.1) c hc) Prod.snd
        else 0) =
      ((2 : ℝ) ^ S.card)⁻¹ * ∑ c ∈ supp, entropyOf (avgOutside K S c) := by
    rw [Finset.mul_sum]
    have hfilt : (∑ c ∈ supp, ((2 : ℝ) ^ S.card)⁻¹ * entropyOf (avgOutside K S c)) =
        ∑ c : Fin m → Bool, if c ∈ supp then ((2 : ℝ) ^ S.card)⁻¹ * entropyOf (avgOutside K S c)
          else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfilt]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ supp
    · have hprob : ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c =
          ((2 : ℝ) ^ S.card)⁻¹ := by
        rw [hmap]; change (FinDist.uniform supp (maskBitsSupp_nonempty S)).prob c = _
        simp [FinDist.uniform, hc, hsupp_card]
      have hpos : 0 < ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c := by
        rw [hprob]; positivity
      simp only [hpos, hc, ↓reduceDIte, ↓reduceIte]
      refine congrArg₂ (· * ·) hprob ?_
      unfold entropy; rw [hcond_eq c hc hpos]
    · have hprob : ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c = 0 := by
        rw [hmap]; change (FinDist.uniform supp (maskBitsSupp_nonempty S)).prob c = 0
        simp [FinDist.uniform, hc]
      have hnot : ¬ (0 < ((boolChannelJoint K).map (fun p => maskBits S p.1)).prob c) := by
        rw [hprob]; exact lt_irrefl 0
      simp only [hnot, hc, ↓reduceDIte, ↓reduceIte]
  rw [hRHS]
  have hgroup : (∑ a : Fin m → Bool, entropyOf (avgOutside K S a)) =
      (2 : ℝ) ^ (m - S.card) * ∑ c ∈ supp, entropyOf (avgOutside K S c) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := supp) (g := maskBits S)
      (fun a _ => by simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]; intro e he; simp [maskBits, he])]
    have hconst : ∀ c ∈ supp,
        (∑ a ∈ Finset.univ.filter (fun b : Fin m → Bool => maskBits S b = c),
          entropyOf (avgOutside K S a)) =
        (2 : ℝ) ^ (m - S.card) * entropyOf (avgOutside K S c) := fun c hc => by
      have hmc : maskBits S c = c := by
        have hc' := (Finset.mem_filter.mp hc).2
        funext e; by_cases he : e ∈ S <;> simp [maskBits, he, hc']
      have hcongr : ∀ a ∈ Finset.univ.filter (fun b : Fin m → Bool => maskBits S b = c),
          entropyOf (avgOutside K S a) = entropyOf (avgOutside K S c) := fun a ha => by
        have hma : maskBits S a = c := (Finset.mem_filter.mp ha).2
        congr 1; ext t; rw [avgOutside_eq_fiber_avg, avgOutside_eq_fiber_avg, hma, hmc]
      have hfc : (Finset.univ.filter fun b : Fin m → Bool => maskBits S b = c).card =
          2 ^ (m - S.card) := by simpa [hmc] using card_maskBits_fiber S c
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hfc]; push_cast; rfl
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  rw [hgroup, ← mul_assoc]; congr 1
  have hpow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (m - S.card) = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity, show (2 : ℝ) ^ S.card ≠ 0 by positivity]
  linarith

/-- **Pointwise `[BJKS04]` Block Direct Sum (`direct_sum_disjoint_blocks`):**
for any channel `K : (Fin m → Bool) → FinDist (Fin r)` (`1 ≤ r`) and any pairwise-disjoint family
`S : Fin t → Finset (Fin m)`, `∑ h : Fin t, blockMI K (S h) ≤ log2 (r : ℝ)`. -/
theorem direct_sum_disjoint_blocks {m r t : ℕ} (hr : 1 ≤ r)
    (K : (Fin m → Bool) → FinDist (Fin r))
    (S : Fin t → Finset (Fin m))
    (hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (S i) (S j)) :
    ∑ h : Fin t, blockMI K (S h) ≤ log2 (r : ℝ) := by
  let μ := boolChannelJoint K
  let X : ((Fin m → Bool) × Fin r) → Fin t → (Fin m → Bool) := fun p h => maskBits (S h) p.1
  let U : Finset (Fin m) := Finset.univ.biUnion S
  have hU_card : U.card = ∑ h : Fin t, (S h).card :=
    Finset.card_biUnion fun i _ j _ hne => hdisj i j hne
  have hEX_h : ∀ h : Fin t, entropy μ (fun p => X p h) = ((S h).card : ℝ) := fun h => by
    unfold entropy
    change entropyOf (μ.map fun p => maskBits (S h) p.1) = _
    rw [map_maskBits_eq_uniform K (S h), entropyOf_uniform _ _, card_maskBits_support (S h)]
    push_cast; rw [log2_pow, log2_two, mul_one]
  have hEU : entropy μ (fun p => maskBits U p.1) = (U.card : ℝ) := by
    unfold entropy
    rw [map_maskBits_eq_uniform K U, entropyOf_uniform _ _, card_maskBits_support U]
    push_cast; rw [log2_pow, log2_two, mul_one]
  have hEX_eq_EU : entropy μ X = entropy μ (fun p => maskBits U p.1) := by
    let pack : (Fin m → Bool) → (Fin t → Fin m → Bool) := fun c h => maskBits (S h) c
    have hcomp : X = fun p => pack (maskBits U p.1) := by
      funext p h e; simp only [X, pack, maskBits]
      by_cases he : e ∈ S h
      · have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ h, he⟩
        simp [he, heU]
      · simp [he]
    let suppU := Finset.univ.filter fun c : Fin m → Bool => ∀ e, e ∉ U → c e = false
    have hinj : ∀ c₁ ∈ suppU, ∀ c₂ ∈ suppU, pack c₁ = pack c₂ → c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (Finset.mem_filter.mp hc₁).2; have h2 := (Finset.mem_filter.mp hc₂).2
      funext e; by_cases heU : e ∈ U
      · obtain ⟨h, _, heh⟩ := Finset.mem_biUnion.mp heU
        have := congrFun (congrFun heq h) e; simpa [pack, maskBits, heh] using this
      · rw [h1 e heU, h2 e heU]
    have himg_ne : (suppU.image pack).Nonempty :=
      ⟨pack (fun _ => false), Finset.mem_image.mpr ⟨fun _ => false, by simp [suppU], rfl⟩⟩
    have hmapX : μ.map X = FinDist.uniform (suppU.image pack) himg_ne := by
      have hmapU : μ.map (fun p => maskBits U p.1) =
          FinDist.uniform suppU (maskBitsSupp_nonempty U) := map_maskBits_eq_uniform K U
      ext v; simp only [FinDist.map, FinDist.uniform]; rw [hcomp]
      have hpush : ∀ a : (Fin m → Bool) × Fin r,
          (if pack (maskBits U a.1) = v then μ.prob a else 0) =
          ∑ c : Fin m → Bool, if pack c = v ∧ maskBits U a.1 = c then μ.prob a else 0 := fun a => by
        have h1 : (∑ c : Fin m → Bool, if pack c = v ∧ maskBits U a.1 = c then μ.prob a else 0) =
            ∑ c : Fin m → Bool, if c = maskBits U a.1 then
              (if pack c = v then μ.prob a else 0) else 0 :=
          Finset.sum_congr rfl fun c _ => by
            by_cases hc : c = maskBits U a.1
            · subst hc; simp
            · simp [hc, Ne.symm hc]
        rw [h1]; simp
      simp_rw [hpush]; rw [Finset.sum_comm]
      have hinner : ∀ c : Fin m → Bool,
          (∑ a : (Fin m → Bool) × Fin r,
            if pack c = v ∧ maskBits U a.1 = c then μ.prob a else 0) =
          if pack c = v then (μ.map (fun p => maskBits U p.1)).prob c else 0 := fun c => by
        by_cases hcv : pack c = v <;> simp [hcv, FinDist.map]
      simp_rw [hinner, hmapU]; simp only [FinDist.uniform]
      have hcard_img : (suppU.image pack).card = suppU.card :=
        Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h => hinj c₁ hc₁ c₂ hc₂ h
      rw [hcard_img]
      by_cases hv : v ∈ suppU.image pack
      · simp only [hv, ↓reduceIte]
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hv
        have huniq : ∀ c : Fin m → Bool,
            (if pack c = pack c0 then (if c ∈ suppU then (suppU.card : ℝ)⁻¹ else 0) else 0) =
            if c = c0 then (suppU.card : ℝ)⁻¹ else 0 := fun c => by
          by_cases hc : c = c0
          · subst hc; simp [hc0]
          · by_cases hmem : c ∈ suppU
            · have hne : pack c ≠ pack c0 := fun heq => hc (hinj c hmem c0 hc0 heq)
              simp [hc, hne]
            · simp [hc, hmem]
        simp_rw [huniq]; simp
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hmem : c ∈ suppU
        · have hne : pack c ≠ v := fun heq => hv (Finset.mem_image.mpr ⟨c, hmem, heq⟩)
          simp [hne]
        · simp [hmem]
    unfold entropy
    rw [hmapX, map_maskBits_eq_uniform K U, entropyOf_uniform _ _, entropyOf_uniform _ _]
    have hcard_img : (suppU.image pack).card = suppU.card :=
      Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ h => hinj c₁ hc₁ c₂ hc₂ h
    rw [hcard_img]
  have hsum_ent : ∑ h : Fin t, entropy μ (fun p => X p h) = entropy μ X := by
    rw [hEX_eq_EU, hEU, hU_card]; simp_rw [hEX_h]; push_cast; rfl
  have hsub := condEntropy_pi_le_sum t μ X Prod.snd
  have hmi_sum : ∑ h : Fin t, blockMI K (S h) =
      (∑ h : Fin t, entropy μ (fun p => X p h)) -
        (∑ h : Fin t, condEntropy μ (fun p => X p h) Prod.snd) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [blockMI_eq_mutualInfo, mutualInfo_symm]; rfl
  rw [hmi_sum, hsum_ent]
  have h1 : entropy μ X - ∑ h : Fin t, condEntropy μ (fun p => X p h) Prod.snd ≤
      mutualInfo μ X Prod.snd := by unfold mutualInfo; linarith
  have h2 : mutualInfo μ X Prod.snd = mutualInfo μ Prod.snd X := mutualInfo_symm μ X Prod.snd
  have h3 : mutualInfo μ Prod.snd X ≤ entropy μ Prod.snd := by
    unfold mutualInfo; linarith [condEntropy_nonneg μ Prod.snd X]
  have h4 : entropy μ Prod.snd ≤ log2 (r : ℝ) := by
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    simpa [Fintype.card_fin] using entropy_le_log2_fintype_card μ Prod.snd
  linarith

/-- **GJW16 Claim 9 Pointwise Algebraic Inequality (`claim9_pointwise_algebra`):**
for all nonnegative reals `a, b, c, d, p` satisfying `a * d = b * c`,
`max (p - d) 0 ≤ |p - a| + |a - b| + |a - c|`. -/
theorem claim9_pointwise_algebra {a b c d p : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d) (_hp : 0 ≤ p)
    (hgrid : a * d = b * c) :
    max (p - d) 0 ≤ |p - a| + |a - b| + |a - c| := by
  have hnn : 0 ≤ |p - a| + |a - b| + |a - c| := by positivity
  refine max_le ?_ hnn
  have hp_le : p ≤ a + |p - a| := by linarith [le_abs_self (p - a)]
  by_cases hab : a ≤ |a - b|
  · linarith [abs_nonneg (a - c)]
  · by_cases hac : a ≤ |a - c|
    · linarith [abs_nonneg (a - b)]
    · have ha_pos : 0 < a := lt_of_le_of_lt (abs_nonneg (a - b)) (not_le.mp hab)
      have hb_ge : a - |a - b| ≤ b := by linarith [le_abs_self (a - b)]
      have hc_ge : a - |a - c| ≤ c := by linarith [le_abs_self (a - c)]
      have h1 : 0 ≤ a - |a - b| := by linarith
      have h2 : 0 ≤ a - |a - c| := by linarith
      have hprod : (a - |a - b|) * (a - |a - c|) ≤ a * d := by
        rw [hgrid]; exact mul_le_mul hb_ge hc_ge h2 (le_trans h1 hb_ge)
      have hmul : a * (a - |a - b| - |a - c|) ≤ a * d := by
        nlinarith [abs_nonneg (a - b), abs_nonneg (a - c)]
      have hd_ge : a - |a - b| - |a - c| ≤ d := le_of_mul_le_mul_left hmul ha_pos
      linarith

/-- **Pointwise Fano `7`-Line Inclusion-Exclusion Budget (`fano_pointwise_budget`):**
for any `7` nonnegative numbers `a : Fin 7 → ℝ` and any `b ≥ 0`,
`∑ e, a e - b ≤ ∑ e, max (a e - b) 0 + ∑ e, ∑ e' ∈ Finset.univ.filter (e < ·), min (a e) (a e')`. -/
theorem fano_pointwise_budget (a : Fin 7 → ℝ) (ha : ∀ e, 0 ≤ a e) {b : ℝ} (_hb : 0 ≤ b) :
    (∑ e : Fin 7, a e) - b ≤
      (∑ e : Fin 7, max (a e - b) 0) +
        ∑ e : Fin 7, ∑ e' ∈ Finset.univ.filter (fun x : Fin 7 => e < x), min (a e) (a e') := by
  obtain ⟨eStar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7)) a
    Finset.univ_nonempty
  have hsplit : ∑ e : Fin 7, a e = a eStar + ∑ e ∈ Finset.univ.erase eStar, a e :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ eStar)).symm
  have h1 : a eStar - b ≤ ∑ e : Fin 7, max (a e - b) 0 :=
    le_trans (le_max_left (a eStar - b) 0)
      (Finset.single_le_sum (f := fun e : Fin 7 => max (a e - b) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ eStar))
  have h2 : ∑ e ∈ Finset.univ.erase eStar, a e ≤
      ∑ e : Fin 7, ∑ e' ∈ Finset.univ.filter (fun x : Fin 7 => e < x), min (a e) (a e') := by
    let pairs := Finset.univ.filter fun p : Fin 7 × Fin 7 => p.1 < p.2
    have hpair_sum :
        (∑ e : Fin 7, ∑ e' ∈ Finset.univ.filter (fun x : Fin 7 => e < x), min (a e) (a e')) =
        ∑ p ∈ pairs, min (a p.1) (a p.2) := by
      simp only [pairs, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hpair_sum]
    let emb : Fin 7 → Fin 7 × Fin 7 := fun e => if e < eStar then (e, eStar) else (eStar, e)
    have hemb_inj : Set.InjOn emb ((Finset.univ.erase eStar : Finset (Fin 7)) : Set (Fin 7)) := by
      intro e₁ he₁ e₂ he₂ heq
      have hne1 : e₁ ≠ eStar := (Finset.mem_erase.mp he₁).1
      have hne2 : e₂ ≠ eStar := (Finset.mem_erase.mp he₂).1
      dsimp only [emb] at heq
      split_ifs at heq with h1' h2' h2'
      · exact congrArg Prod.fst heq
      · exact absurd (congrArg Prod.fst heq) hne1
      · exact absurd (congrArg Prod.fst heq).symm hne2
      · exact congrArg Prod.snd heq
    have hemb_mem : ∀ e ∈ Finset.univ.erase eStar, emb e ∈ pairs := by
      intro e he
      have hne : e ≠ eStar := (Finset.mem_erase.mp he).1
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hle_img : ∑ e ∈ Finset.univ.erase eStar, a e =
        ∑ p ∈ (Finset.univ.erase eStar).image emb, min (a p.1) (a p.2) := by
      rw [Finset.sum_image hemb_inj]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hle := hmax e (Finset.mem_univ e)
      dsimp only [emb]; split_ifs
      · exact (min_eq_left hle).symm
      · exact (min_eq_right hle).symm
    rw [hle_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hemb_mem)
      (fun p _ _ => le_min (ha p.1) (ha p.2))
  linarith

/-! ## Section 2: Multi-Gadget Windows, `Claim 12` Walk, & Explicit-Constant Homogeneity Lemma -/

/-- Multi-gadget window of `z : Fin m → Bool`: assigns each coordinate `i : Fin m` a valid window
in `windowsOf (z i)`. -/
abbrev MultiWindow (m : ℕ) (z : Fin m → Bool) : Type :=
  (i : Fin m) → {w : GadgetWindow // w ∈ windowsOf (z i)}

/-- Every `windowsOf b` has cardinality `96 > 0`, so `MultiWindow m z` is nonempty. -/
instance multiWindow_nonempty (m : ℕ) (z : Fin m → Bool) : Nonempty (MultiWindow m z) := by
  have hne : ∀ b : Bool, Nonempty {w : GadgetWindow // w ∈ windowsOf b} := fun b => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [windowsOf_card b]; decide)
    exact ⟨⟨w, hw⟩⟩
  exact ⟨fun i => Classical.choice (hne (z i))⟩

/-- Exact cardinality `|MultiWindow m z| = 96 ^ m`. -/
theorem card_multiWindow (m : ℕ) (z : Fin m → Bool) :
    Fintype.card (MultiWindow m z) = 96 ^ m := by
  rw [Fintype.card_pi]
  calc ∏ i : Fin m, Fintype.card {w : GadgetWindow // w ∈ windowsOf (z i)}
      = ∏ _i : Fin m, 96 := Finset.prod_congr rfl fun i _ => by rw [Fintype.card_coe, windowsOf_card]
    _ = 96 ^ m := by simp

/-- Evaluating a multi-window `w : MultiWindow m z` at a Boolean selector `a : Fin m → Bool`. -/
def multiWinEval {m : ℕ} {z : Fin m → Bool} (w : MultiWindow m z) (a : Fin m → Bool) :
    Fin m → Fin 8 × Fin 8 :=
  fun i => (w i).1.elem (a i)

/-- Preimage space `g⁻¹(z) = {u : Fin m → Fin 8 × Fin 8 | ∀ i, g(u i) = z i}`. -/
abbrev GadgetPreimage (m : ℕ) (z : Fin m → Bool) : Type :=
  (i : Fin m) → {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i}

/-- `GadgetPreimage m z` is nonempty (`32 ^ m` elements). -/
instance gadgetPreimage_nonempty (m : ℕ) (z : Fin m → Bool) : Nonempty (GadgetPreimage m z) := by
  have hne : ∀ b : Bool, Nonempty {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = b} := fun b => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [gjwGadget_balanced.1 b]; decide)
    exact ⟨⟨u, (Finset.mem_filter.mp hu).2⟩⟩
  exact ⟨fun i => Classical.choice (hne (z i))⟩

/-- Exact cardinality `|GadgetPreimage m z| = 32 ^ m`. -/
theorem card_gadgetPreimage (m : ℕ) (z : Fin m → Bool) :
    Fintype.card (GadgetPreimage m z) = 32 ^ m := by
  rw [Fintype.card_pi]
  calc ∏ i : Fin m, Fintype.card {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i}
      = ∏ _i : Fin m, 32 := Finset.prod_congr rfl fun i _ => by
          rw [Fintype.card_subtype]; exact gjwGadget_balanced.1 (z i)
    _ = 32 ^ m := by simp

/-- Coercion from `GadgetPreimage m z` to `Fin m → Fin 8 × Fin 8`. -/
def preimageVal {m : ℕ} {z : Fin m → Bool} (u : GadgetPreimage m z) : Fin m → Fin 8 × Fin 8 :=
  fun i => (u i).1

/-- **Product-Fiber Summation Identity (`product_fiber_sum`):**
summing `F (fun i => φ i (ω i))` over all `ω : (i : Fin m) → Ω i` equals summing `F x` weighted
by the product of coordinate fiber cardinalities. -/
theorem product_fiber_sum {m : ℕ} {Ω α : Fin m → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (φ : (i : Fin m) → Ω i → α i) (F : ((i : Fin m) → α i) → ℝ) :
    (∑ ω : (i : Fin m) → Ω i, F (fun i => φ i (ω i))) =
      ∑ x : (i : Fin m) → α i,
        F x * ∏ i : Fin m, ((Finset.univ.filter fun o : Ω i => φ i o = x i).card : ℝ) := by
  have hprod : ∀ x : (i : Fin m) → α i,
      (∏ i : Fin m, ((Finset.univ.filter fun o : Ω i => φ i o = x i).card : ℝ)) =
      ∑ ω : (i : Fin m) → Ω i, if (fun i => φ i (ω i)) = x then (1 : ℝ) else 0 := by
    intro x
    have hcard : ∀ i : Fin m,
        ((Finset.univ.filter fun o : Ω i => φ i o = x i).card : ℝ) =
        ∑ o : Ω i, if φ i o = x i then (1 : ℝ) else 0 := fun i => by simp
    simp_rw [hcard]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : (fun i => φ i (ω i)) = x
    · simp only [h, ↓reduceIte]
      exact Finset.prod_eq_one fun i _ => by simp [congrFun h i]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin m, φ i (ω i) ≠ x i := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
  simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hite : ∀ x : (i : Fin m) → α i,
      F x * (if (fun i => φ i (ω i)) = x then (1 : ℝ) else 0) =
      if x = (fun i => φ i (ω i)) then F x else 0 := fun x => by
    by_cases h : x = (fun i => φ i (ω i))
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hite]; simp

/-- Single-coordinate window-pair count: sampling `(w, c₁, c₂) ∈ windowsOf b × Bool × Bool` yields
exact counts `6` on self-loops in `g⁻¹(b)`, `1` on non-self-loop edges of `G^b`, and `0` otherwise
— matching `gadgetWalk_step_count` up to exact factor `192` (`73728 / 384 = 192`). -/
theorem single_coord_window_pair_count (b : Bool) (u v : Fin 8 × Fin 8) :
    (Finset.univ.filter fun p : {w : GadgetWindow // w ∈ windowsOf b} × Bool × Bool =>
      p.1.1.elem p.2.1 = u ∧ p.1.1.elem p.2.2 = v).card =
      if u = v ∧ gjwGadget u.1 u.2 = b then 6
      else if isGadgetEdge b u v then 1 else 0 := by
  have hperW : ∀ w : {w : GadgetWindow // w ∈ windowsOf b},
      (Finset.univ.filter fun cc : Bool × Bool => w.1.elem cc.1 = u ∧ w.1.elem cc.2 = v).card =
      if w.1.contains u = true ∧ w.1.contains v = true then 1 else 0 := fun w => by
    by_cases h : w.1.contains u = true ∧ w.1.contains v = true
    · simp only [h, and_self, ↓reduceIte]
      obtain ⟨c1, hc1⟩ := (w.1.contains_iff_exists_bit u).mp h.1
      obtain ⟨c2, hc2⟩ := (w.1.contains_iff_exists_bit v).mp h.2
      have hsing : (Finset.univ.filter fun cc : Bool × Bool =>
          w.1.elem cc.1 = u ∧ w.1.elem cc.2 = v) = {(c1, c2)} := by
        ext ⟨a, d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨ha, hd⟩ => ⟨w.1.elem_injective (ha.trans hc1.symm),
          w.1.elem_injective (hd.trans hc2.symm)⟩, fun ⟨ha, hd⟩ => ⟨ha ▸ hc1, hd ▸ hc2⟩⟩
      rw [hsing, Finset.card_singleton]
    · simp only [h, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨c1, c2⟩ _ ⟨h1, h2⟩
      exact h ⟨(w.1.contains_iff_exists_bit u).mpr ⟨c1, h1⟩,
        (w.1.contains_iff_exists_bit v).mpr ⟨c2, h2⟩⟩
  have hsum :
      (Finset.univ.filter fun p : {w : GadgetWindow // w ∈ windowsOf b} × Bool × Bool =>
        p.1.1.elem p.2.1 = u ∧ p.1.1.elem p.2.2 = v).card =
      ((windowsOf b).filter fun w => w.contains u = true ∧ w.contains v = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrew : ∀ w : {w : GadgetWindow // w ∈ windowsOf b},
        (∑ cc : Bool × Bool, if w.1.elem cc.1 = u ∧ w.1.elem cc.2 = v then 1 else 0) =
        if w.1.contains u = true ∧ w.1.contains v = true then 1 else 0 := fun w => by
      rw [← Finset.card_filter]; exact hperW w
    simp_rw [hrew]; rw [Finset.card_filter]
    exact Finset.sum_coe_sort (windowsOf b)
      (fun w => if w.contains u = true ∧ w.contains v = true then (1 : ℕ) else 0)
  rw [hsum]
  by_cases huv : u = v ∧ gjwGadget u.1 u.2 = b
  · rcases huv with ⟨rfl, hu⟩; simp only [and_self, hu, ↓reduceIte]
    exact window_membership_counts.1 b u hu
  · simp only [huv, ↓reduceIte]
    by_cases hedge : isGadgetEdge b u v = true
    · simp only [hedge, ↓reduceIte]
      simp only [isGadgetEdge, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true] at hedge
      exact window_membership_counts.2.1 b u v hedge.1.1.2 hedge.1.2 hedge.1.1.1 hedge.2
    · have hef : isGadgetEdge b u v = false := Bool.eq_false_iff.mpr hedge
      simp only [hef, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw ⟨hcu, hcv⟩
      obtain ⟨b1, hb1⟩ := (w.contains_iff_exists_bit u).mp hcu
      obtain ⟨b2, hb2⟩ := (w.contains_iff_exists_bit v).mp hcv
      have hu : gjwGadget u.1 u.2 = b := by
        rw [← hb1]; exact GadgetWindow.gadget_eq_of_isWindowOf ((mem_windowsOf b w).mp hw) b1
      have hv : gjwGadget v.1 v.2 = b := by
        rw [← hb2]; exact GadgetWindow.gadget_eq_of_isWindowOf ((mem_windowsOf b w).mp hw) b2
      by_cases heq : u = v
      · exact huv ⟨heq, hu⟩
      · have hrc : u.1 = v.1 ∨ u.2 = v.2 := by
          rw [GadgetWindow.contains_iff_mem_prod] at hcu hcv
          cases hs : w.shape
          · simp only [GadgetWindow.aliceSet, hs, Finset.mem_singleton] at hcu hcv
            exact Or.inl (hcu.1.trans hcv.1.symm)
          · simp only [GadgetWindow.bobSet, hs, Finset.mem_singleton] at hcu hcv
            exact Or.inr (hcu.2.trans hcv.2.symm)
        apply hedge
        simp only [isGadgetEdge, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true]
        exact ⟨⟨⟨heq, hu⟩, hv⟩, hrc⟩

/-- Single-coordinate uniform marginal: `(w, c) ∈ windowsOf b × Bool` hits every `u ∈ g⁻¹(b)`
exactly `6` times (`6 / 192 = 1 / 32`). -/
theorem single_coord_window_single_count (b : Bool) (u : Fin 8 × Fin 8) :
    (Finset.univ.filter fun p : {w : GadgetWindow // w ∈ windowsOf b} × Bool =>
      p.1.1.elem p.2 = u).card = if gjwGadget u.1 u.2 = b then 6 else 0 := by
  have hperW : ∀ w : {w : GadgetWindow // w ∈ windowsOf b},
      (Finset.univ.filter fun c : Bool => w.1.elem c = u).card =
      if w.1.contains u = true then 1 else 0 := fun w => by
    by_cases h : w.1.contains u = true
    · simp only [h, ↓reduceIte]
      obtain ⟨c0, hc0⟩ := (w.1.contains_iff_exists_bit u).mp h
      have hsing : (Finset.univ.filter fun c : Bool => w.1.elem c = u) = {c0} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hc => w.1.elem_injective (hc.trans hc0.symm), fun hc => hc ▸ hc0⟩
      rw [hsing, Finset.card_singleton]
    · simp [h]
      exact ⟨fun hc => h ((w.1.contains_iff_exists_bit u).mpr ⟨false, hc⟩),
        fun hc => h ((w.1.contains_iff_exists_bit u).mpr ⟨true, hc⟩)⟩
  have hsum : (Finset.univ.filter fun p : {w : GadgetWindow // w ∈ windowsOf b} × Bool =>
      p.1.1.elem p.2 = u).card = ((windowsOf b).filter fun w => w.contains u = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrew : ∀ w : {w : GadgetWindow // w ∈ windowsOf b},
        (∑ c : Bool, if w.1.elem c = u then 1 else 0) =
        if w.1.contains u = true then 1 else 0 := fun w => by
      rw [← Finset.card_filter]; exact hperW w
    simp_rw [hrew]; rw [Finset.card_filter]
    exact Finset.sum_coe_sort (windowsOf b) (fun w => if w.contains u = true then (1 : ℕ) else 0)
  rw [hsum]
  by_cases hu : gjwGadget u.1 u.2 = b
  · simp only [hu, ↓reduceIte]; exact window_membership_counts.1 b u hu
  · simp only [hu, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hcu
    obtain ⟨bit, hbit⟩ := (w.contains_iff_exists_bit u).mp hcu
    exact hu (hbit ▸ GadgetWindow.gadget_eq_of_isWindowOf ((mem_windowsOf b w).mp hw) bit)

/-- Uniform `(w, a) ∈ MultiWindow m z × (Fin m → Bool)` has exact uniform marginal on `g⁻¹(z)`. -/
theorem avg_multiWinEval_eq_avg_preimage {m : ℕ} {z : Fin m → Bool}
    (F : (Fin m → Fin 8 × Fin 8) → ℝ) :
    ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, F (multiWinEval w a) =
      ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, F (preimageVal u) := by
  let Ω (i : Fin m) := {w : GadgetWindow // w ∈ windowsOf (z i)} × Bool
  let φ : (i : Fin m) → Ω i → Fin 8 × Fin 8 := fun _ p => p.1.1.elem p.2
  have hprod_eq : (∑ w : MultiWindow m z, ∑ a : Fin m → Bool, F (multiWinEval w a)) =
      ∑ ω : (i : Fin m) → Ω i, F (fun i => φ i (ω i)) := by
    let e : (MultiWindow m z × (Fin m → Bool)) ≃ ((i : Fin m) → Ω i) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun ω => (fun i => (ω i).1, fun i => (ω i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hprod : (∑ w : MultiWindow m z, ∑ a : Fin m → Bool, F (multiWinEval w a)) =
        ∑ p : MultiWindow m z × (Fin m → Bool), F (multiWinEval p.1 p.2) :=
      (Fintype.sum_prod_type (fun p : MultiWindow m z × (Fin m → Bool) => F (multiWinEval p.1 p.2))).symm
    rw [hprod]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hLHS :
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, F (multiWinEval w a) =
      ((192 : ℝ) ^ m)⁻¹ * ∑ ω : (i : Fin m) → Ω i, F (fun i => φ i (ω i)) := by
    rw [← hprod_eq, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← mul_pow]; norm_num
  rw [hLHS, product_fiber_sum φ F]
  have hRHS : ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, F (preimageVal u) =
      ((32 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Fin 8 × Fin 8,
        F x * ∏ i : Fin m, (if gjwGadget (x i).1 (x i).2 = z i then (1 : ℝ) else 0) := by
    congr 1
    change (∑ u : (i : Fin m) → {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i}, F (fun i => (u i).1)) = _
    rw [product_fiber_sum (Ω := fun i => {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i})
      (fun _ u => u.1) F]
    refine Finset.sum_congr rfl fun x _ => congrArg (F x * ·) (Finset.prod_congr rfl fun i _ => ?_)
    by_cases h : gjwGadget (x i).1 (x i).2 = z i
    · simp only [h, ↓reduceIte]
      have hsing : (Finset.univ.filter fun o : {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} =>
          o.1 = x i) = {⟨x i, h⟩} := by ext o; simp [Subtype.ext_iff]
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · simp only [h, ↓reduceIte]
      have hempty : (Finset.univ.filter fun o : {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} =>
          o.1 = x i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro o _ ho; exact h (ho ▸ o.2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  rw [hRHS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcnt : ∀ i : Fin m, ((Finset.univ.filter fun o : Ω i => φ i o = x i).card : ℝ) =
      (6 : ℝ) * (if gjwGadget (x i).1 (x i).2 = z i then 1 else 0) := fun i => by
    dsimp only [Ω, φ]; rw [single_coord_window_single_count (z i) (x i)]; split_ifs <;> norm_num
  simp_rw [hcnt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h192 : (192 : ℝ) ^ m = (6 : ℝ) ^ m * (32 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [h192, mul_inv]; field_simp [show (6 : ℝ) ^ m ≠ 0 by positivity]

/-- Independent uniform `(u, v) ∈ g⁻¹(z) × g⁻¹(z)` has exact same law as endpoints of the parallel
`Claim 12` walk. -/
theorem avg_preimage_pair_eq_avg_walk_endpoints {m : ℕ} {z : Fin m → Bool}
    (F : (Fin m → Fin 8 × Fin 8) → (Fin m → Fin 8 × Fin 8) → ℝ) :
    ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z,
        ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z, F (preimageVal u) (preimageVal v) =
      ((73728 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
        F (fun i => gadgetWalk (z i) (ω i) walkStartIdx)
          (fun i => gadgetWalk (z i) (ω i) walkEndIdx) := by
  let Fp : (Fin m → (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) → ℝ :=
    fun p => F (fun i => (p i).1) (fun i => (p i).2)
  have hLHS :
      ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z,
          ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z, F (preimageVal u) (preimageVal v) =
      ((1024 : ℝ) ^ m)⁻¹ *
        ∑ uv : (i : Fin m) →
            {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
              {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i},
          Fp (fun i => ((uv i).1.1, (uv i).2.1)) := by
    let e : (GadgetPreimage m z × GadgetPreimage m z) ≃
        ((i : Fin m) → {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
          {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i}) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hprod :
        (∑ u : GadgetPreimage m z, ∑ v : GadgetPreimage m z, F (preimageVal u) (preimageVal v)) =
        ∑ p : GadgetPreimage m z × GadgetPreimage m z, F (preimageVal p.1) (preimageVal p.2) :=
      (Fintype.sum_prod_type
        (fun p : GadgetPreimage m z × GadgetPreimage m z => F (preimageVal p.1) (preimageVal p.2))).symm
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← mul_pow, hprod]
    have hnorm : (32 : ℝ) * 32 = 1024 := by norm_num
    rw [hnorm]; congr 1; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  let endFn (i : Fin m) (o : Fin 192 × Fin 192 × Bool) : (Fin 8 × Fin 8) × (Fin 8 × Fin 8) :=
    (gadgetWalk (z i) o walkStartIdx, gadgetWalk (z i) o walkEndIdx)
  have hRHS_eq :
      (∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
        F (fun i => gadgetWalk (z i) (ω i) walkStartIdx)
          (fun i => gadgetWalk (z i) (ω i) walkEndIdx)) =
      ∑ ω : Fin m → Fin 192 × Fin 192 × Bool, Fp (fun i => endFn i (ω i)) := rfl
  rw [hLHS, hRHS_eq,
    product_fiber_sum
      (Ω := fun i => {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
        {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i})
      (fun _ p => (p.1.1, p.2.1)) Fp,
    product_fiber_sum (Ω := fun _ => Fin 192 × Fin 192 × Bool) endFn Fp]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ i : Fin m,
      ((Finset.univ.filter fun o : {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
          {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i} => (o.1.1, o.2.1) = x i).card : ℝ) =
      if gjwGadget (x i).1.1 (x i).1.2 = z i ∧ gjwGadget (x i).2.1 (x i).2.2 = z i then 1 else 0 := by
    intro i
    by_cases h : gjwGadget (x i).1.1 (x i).1.2 = z i ∧ gjwGadget (x i).2.1 (x i).2.2 = z i
    · simp only [h, and_self, ↓reduceIte]
      have hsing : (Finset.univ.filter fun o :
          {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
            {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i} => (o.1.1, o.2.1) = x i) =
          {(⟨(x i).1, h.1⟩, ⟨(x i).2, h.2⟩)} := by
        ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩; simp [Prod.ext_iff]
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · simp only [h, ↓reduceIte]
      have hempty : (Finset.univ.filter fun o :
          {u : Fin 8 × Fin 8 // gjwGadget u.1 u.2 = z i} ×
            {v : Fin 8 × Fin 8 // gjwGadget v.1 v.2 = z i} => (o.1.1, o.2.1) = x i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ _ heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h ⟨hu, hv⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  have h2 : ∀ i : Fin m,
      ((Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool => endFn i o = x i).card : ℝ) =
      (72 : ℝ) * (if gjwGadget (x i).1.1 (x i).1.2 = z i ∧ gjwGadget (x i).2.1 (x i).2.2 = z i
        then 1 else 0) := fun i => by
    have hfilt : (Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool => endFn i o = x i) =
      (Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool =>
        gadgetWalk (z i) o walkStartIdx = (x i).1 ∧ gadgetWalk (z i) o walkEndIdx = (x i).2) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, endFn, Prod.ext_iff]
    rw [hfilt, gadgetWalk_endpoints_count (z i) (x i).1 (x i).2]; split_ifs <;> norm_num
  simp_rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h73728 : (73728 : ℝ) ^ m = (72 : ℝ) ^ m * (1024 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [h73728, mul_inv]; field_simp [show (72 : ℝ) ^ m ≠ 0 by positivity]

/-- Exact step-marginal equivalence (`GJW16 Claim 12(ii)` lifted to `m` parallel coordinates):
for every step `s : Fin 384`, `(walk_s ω, walk_{s+1} ω)` has the exact same law as sampling
independent uniform `(a, b)` inside a uniform multi-window `w : MultiWindow m z`. -/
theorem avg_walk_step_eq_avg_window_pair {m : ℕ} {z : Fin m → Bool} (s : Fin 384)
    (F : (Fin m → Fin 8 × Fin 8) → (Fin m → Fin 8 × Fin 8) → ℝ) :
    ((73728 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
        F (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩)
          (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩) =
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, F (multiWinEval w a) (multiWinEval w b) := by
  let Fp : (Fin m → (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) → ℝ :=
    fun p => F (fun i => (p i).1) (fun i => (p i).2)
  let ΩW (i : Fin m) := {w : GadgetWindow // w ∈ windowsOf (z i)} × Bool × Bool
  have hRHS :
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, F (multiWinEval w a) (multiWinEval w b) =
      ((384 : ℝ) ^ m)⁻¹ * ∑ τ : (i : Fin m) → ΩW i,
          Fp (fun i => ((τ i).1.1.elem (τ i).2.1, (τ i).1.1.elem (τ i).2.2)) := by
    let e : (MultiWindow m z × (Fin m → Bool) × (Fin m → Bool)) ≃ ((i : Fin m) → ΩW i) :=
      { toFun := fun t i => (t.1 i, t.2.1 i, t.2.2 i)
        invFun := fun τ => (fun i => (τ i).1, fun i => (τ i).2.1, fun i => (τ i).2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hpull :
        ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
              ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool, F (multiWinEval w a) (multiWinEval w b) =
        ((96 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ *
          ∑ w : MultiWindow m z, ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
            F (multiWinEval w a) (multiWinEval w b))) := by simp_rw [← Finset.mul_sum]
    rw [hpull]
    have h384 : ((96 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹) = ((384 : ℝ) ^ m)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow]; norm_num
    rw [← mul_assoc, ← mul_assoc, show ((96 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ =
      ((384 : ℝ) ^ m)⁻¹ by rw [mul_assoc]; exact h384]
    congr 1
    have hsum :
        (∑ w : MultiWindow m z, ∑ a : Fin m → Bool, ∑ b : Fin m → Bool,
          F (multiWinEval w a) (multiWinEval w b)) =
        ∑ t : MultiWindow m z × (Fin m → Bool) × (Fin m → Bool),
          F (multiWinEval t.1 t.2.1) (multiWinEval t.1 t.2.2) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    rw [hsum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  let stepFn (i : Fin m) (o : Fin 192 × Fin 192 × Bool) : (Fin 8 × Fin 8) × (Fin 8 × Fin 8) :=
    (gadgetWalk (z i) o ⟨s.val, by omega⟩, gadgetWalk (z i) o ⟨s.val + 1, by omega⟩)
  have hLHS_eq :
      (∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
        F (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩)
          (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩)) =
      ∑ ω : Fin m → Fin 192 × Fin 192 × Bool, Fp (fun i => stepFn i (ω i)) := rfl
  rw [hLHS_eq, hRHS,
    product_fiber_sum (Ω := fun _ => Fin 192 × Fin 192 × Bool) stepFn Fp,
    product_fiber_sum (Ω := ΩW)
      (fun _ p => (p.1.1.elem p.2.1, p.1.1.elem p.2.2)) Fp]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcnt : ∀ i : Fin m,
      ((Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool => stepFn i o = x i).card : ℝ) =
      (192 : ℝ) *
        ((Finset.univ.filter fun p : ΩW i =>
          (p.1.1.elem p.2.1, p.1.1.elem p.2.2) = x i).card : ℝ) := fun i => by
    have hf1 : (Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool => stepFn i o = x i) =
      (Finset.univ.filter fun o : Fin 192 × Fin 192 × Bool =>
        gadgetWalk (z i) o ⟨s.val, by omega⟩ = (x i).1 ∧
          gadgetWalk (z i) o ⟨s.val + 1, by omega⟩ = (x i).2) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepFn, Prod.ext_iff]
    have hf2 : (Finset.univ.filter fun p : ΩW i =>
        (p.1.1.elem p.2.1, p.1.1.elem p.2.2) = x i) =
      (Finset.univ.filter fun p : ΩW i =>
        p.1.1.elem p.2.1 = (x i).1 ∧ p.1.1.elem p.2.2 = (x i).2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    rw [hf1, hf2, gadgetWalk_step_count (z i) s (x i).1 (x i).2,
      single_coord_window_pair_count (z i) (x i).1 (x i).2]
    split_ifs <;> norm_num
  rw [Finset.prod_congr rfl fun i _ => hcnt i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h73728 : (73728 : ℝ) ^ m = (192 : ℝ) ^ m * (384 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [h73728, mul_inv]
  set P : ℝ := ∏ i : Fin m,
    ((Finset.univ.filter fun p : ΩW i => (p.1.1.elem p.2.1, p.1.1.elem p.2.2) = x i).card : ℝ)
  calc ((192 : ℝ) ^ m)⁻¹ * ((384 : ℝ) ^ m)⁻¹ * (Fp x * ((192 : ℝ) ^ m * P))
      = (((192 : ℝ) ^ m)⁻¹ * (192 : ℝ) ^ m) * (((384 : ℝ) ^ m)⁻¹ * (Fp x * P)) := by ring
    _ = ((384 : ℝ) ^ m)⁻¹ * (Fp x * P) := by rw [inv_mul_cancel₀ (by positivity), one_mul]

/-- Window-averaged distribution `winDist C w = avg_{a : Fin m → Bool} C (multiWinEval w a)`. -/
noncomputable def winDist {m r : ℕ} {z : Fin m → Bool}
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) (w : MultiWindow m z) : FinDist (Fin r) :=
  avgDist (fun a : Fin m → Bool => C (multiWinEval w a))

/-- Global `g⁻¹(z)`-averaged distribution `preimageDist z C = avg_{u ∈ g⁻¹(z)} C u`. -/
noncomputable def preimageDist {m r : ℕ} (z : Fin m → Bool)
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) : FinDist (Fin r) :=
  avgDist (fun u : GadgetPreimage m z => C (preimageVal u))

/-- Total conditional mutual information `I(R ; XY | W)` for channel `C` over `MultiWindow m z`. -/
noncomputable def windowCondMI {m r : ℕ} (z : Fin m → Bool)
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) : ℝ :=
  ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
    (entropyOf (winDist C w) - ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, entropyOf (C (multiWinEval w a)))

/-- `windowCondMI z C` is nonnegative. -/
theorem windowCondMI_nonneg {m r : ℕ} (z : Fin m → Bool)
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) :
    0 ≤ windowCondMI z C := by
  unfold windowCondMI
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun w _ => ?_)
  have h := jensen_entropy_nonneg (fun a : Fin m → Bool => C (multiWinEval w a))
  simpa [winDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- **Explicit-Constant GJW16 Homogeneity Lemma (`homogeneity_expectation_lb`, `Sec. 6.8`):**
for any `z : Fin m → Bool` and any channel `C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)`,
both the input-level and window-level average TV distances to `preimageDist z C` are at most
`384 * √(2 * I(R ; XY | W))`. -/
theorem homogeneity_expectation_lb {m r : ℕ} (z : Fin m → Bool)
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) :
    ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, tvDist (C (preimageVal u)) (preimageDist z C) ≤
      384 * Real.sqrt (2 * windowCondMI z C) ∧
    ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, tvDist (winDist C w) (preimageDist z C) ≤
      384 * Real.sqrt (2 * windowCondMI z C) := by
  have hstep_tv :
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
            tvDist (C (multiWinEval w a)) (C (multiWinEval w b)) ≤
      Real.sqrt (2 * windowCondMI z C) := by
    have htri : ∀ w : MultiWindow m z,
        ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
            tvDist (C (multiWinEval w a)) (C (multiWinEval w b)) ≤
        2 * (((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, tvDist (C (multiWinEval w a)) (winDist C w)) := by
      intro w
      have h1 : ∀ a b : Fin m → Bool,
          tvDist (C (multiWinEval w a)) (C (multiWinEval w b)) ≤
          tvDist (C (multiWinEval w a)) (winDist C w) +
            tvDist (C (multiWinEval w b)) (winDist C w) := fun a b => by
        rw [tvDist_symm (C (multiWinEval w b)) (winDist C w)]; exact tvDist_triangle _ _ _
      have h2 :
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
              tvDist (C (multiWinEval w a)) (C (multiWinEval w b)) ≤
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
              (tvDist (C (multiWinEval w a)) (winDist C w) +
                tvDist (C (multiWinEval w b)) (winDist C w)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => h1 a b)
            (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹))
          (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)
      have hc2 : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
      have hpos2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hsum_eq :
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
              (tvDist (C (multiWinEval w a)) (winDist C w) +
                tvDist (C (multiWinEval w b)) (winDist C w)) =
          2 * (((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            tvDist (C (multiWinEval w a)) (winDist C w)) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc2,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hpos2, one_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc2, mul_add]
        field_simp [hpos2]; ring
      linarith
    have havg_tri :
        ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
            ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → Bool,
              tvDist (C (multiWinEval w a)) (C (multiWinEval w b)) ≤
        2 * (((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, tvDist (C (multiWinEval w a)) (winDist C w)) := by
      calc _ ≤ ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
                2 * (((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
                  tvDist (C (multiWinEval w a)) (winDist C w)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => htri w) (by positivity)
        _ = 2 * (((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
                ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
                  tvDist (C (multiWinEval w a)) (winDist C w)) := by
              rw [← Finset.mul_sum]; ring
    have hcs_wa :
        (((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, tvDist (C (multiWinEval w a)) (winDist C w)) ^ 2 ≤
        (1 / 2 : ℝ) * windowCondMI z C := by
      have hcard_prod : (Fintype.card (MultiWindow m z × (Fin m → Bool)) : ℝ) =
          (96 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [Fintype.card_prod, card_multiWindow, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; rfl
      have hcs := avg_sq_le_avg_of_sq (ι := MultiWindow m z × (Fin m → Bool))
        (fun p => tvDist (C (multiWinEval p.1 p.2)) (winDist C p.1))
      rw [hcard_prod, mul_inv, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
      have hL : ((96 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
            ∑ w : MultiWindow m z, ∑ a : Fin m → Bool,
              tvDist (C (multiWinEval w a)) (winDist C w) =
          ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, tvDist (C (multiWinEval w a)) (winDist C w) := by
        simp_rw [← Finset.mul_sum]; ring
      have hR : ((96 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ *
            ∑ w : MultiWindow m z, ∑ a : Fin m → Bool,
              (tvDist (C (multiWinEval w a)) (winDist C w)) ^ 2 =
          ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
              (tvDist (C (multiWinEval w a)) (winDist C w)) ^ 2 := by
        simp_rw [← Finset.mul_sum]; ring
      rw [hL, hR] at hcs
      have hpin :
          ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
              (tvDist (C (multiWinEval w a)) (winDist C w)) ^ 2 ≤
          (1 / 2 : ℝ) * windowCondMI z C := by
        unfold windowCondMI
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have h := avg_tvDist_sq_le_half_jensen (fun a : Fin m → Bool => C (multiWinEval w a))
        simpa [winDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
      linarith
    have hsqrt := Real.le_sqrt_of_sq_le hcs_wa
    have h2sqrt : 2 * Real.sqrt ((1 / 2 : ℝ) * windowCondMI z C) =
        Real.sqrt (2 * windowCondMI z C) := by
      calc 2 * Real.sqrt ((1 / 2 : ℝ) * windowCondMI z C)
          = Real.sqrt (2 ^ 2) * Real.sqrt ((1 / 2 : ℝ) * windowCondMI z C) := by
              rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt (2 ^ 2 * ((1 / 2 : ℝ) * windowCondMI z C)) :=
              (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _).symm
        _ = Real.sqrt (2 * windowCondMI z C) := by congr 1; ring
    linarith
  have hpair_tv :
      ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z,
        ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z,
          tvDist (C (preimageVal u)) (C (preimageVal v)) ≤
      384 * Real.sqrt (2 * windowCondMI z C) := by
    rw [avg_preimage_pair_eq_avg_walk_endpoints (fun x y => tvDist (C x) (C y))]
    have hwalk_tri : ∀ ω : Fin m → Fin 192 × Fin 192 × Bool,
        tvDist (C (fun i => gadgetWalk (z i) (ω i) walkStartIdx))
          (C (fun i => gadgetWalk (z i) (ω i) walkEndIdx)) ≤
        ∑ s : Fin 384,
          tvDist (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩))
            (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩)) := by
      intro ω
      have hind : ∀ (n : ℕ) (hn : n ≤ 384),
          tvDist (C (fun i => gadgetWalk (z i) (ω i) ⟨0, by omega⟩))
            (C (fun i => gadgetWalk (z i) (ω i) ⟨n, by omega⟩)) ≤
          ∑ s ∈ Finset.univ.filter (fun s : Fin 384 => s.val < n),
            tvDist (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩))
              (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩)) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 := tvDist_triangle
              (C (fun i => gadgetWalk (z i) (ω i) ⟨0, by omega⟩))
              (C (fun i => gadgetWalk (z i) (ω i) ⟨n, by omega⟩))
              (C (fun i => gadgetWalk (z i) (ω i) ⟨n + 1, by omega⟩))
            have hfilt : (Finset.univ.filter fun s : Fin 384 => s.val < n + 1) =
                insert ⟨n, by omega⟩ (Finset.univ.filter fun s : Fin 384 => s.val < n) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp)]; linarith
      have hfull := hind 384 le_rfl
      have hall : (Finset.univ.filter fun s : Fin 384 => s.val < 384) = Finset.univ := by
        ext s; simp
      rw [hall] at hfull; exact hfull
    calc ((73728 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
            tvDist (C (fun i => gadgetWalk (z i) (ω i) walkStartIdx))
              (C (fun i => gadgetWalk (z i) (ω i) walkEndIdx))
        ≤ ((73728 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
            ∑ s : Fin 384,
              tvDist (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩))
                (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hwalk_tri ω) (by positivity)
      _ = ∑ s : Fin 384, ((73728 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Fin 192 × Fin 192 × Bool,
            tvDist (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val, by omega⟩))
              (C (fun i => gadgetWalk (z i) (ω i) ⟨s.val + 1, by omega⟩)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _s : Fin 384, Real.sqrt (2 * windowCondMI z C) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [avg_walk_step_eq_avg_window_pair s (fun x y => tvDist (C x) (C y))]; exact hstep_tv
      _ = 384 * Real.sqrt (2 * windowCondMI z C) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hinput :
      ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, tvDist (C (preimageVal u)) (preimageDist z C) ≤
      384 * Real.sqrt (2 * windowCondMI z C) := by
    have hconv : ∀ u : GadgetPreimage m z,
        tvDist (C (preimageVal u)) (preimageDist z C) ≤
        ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z,
          tvDist (C (preimageVal u)) (C (preimageVal v)) := fun u => by
      rw [tvDist_symm]
      have h := tvDist_avgDist_left_le (fun v : GadgetPreimage m z => C (preimageVal v))
        (C (preimageVal u))
      rw [card_gadgetPreimage] at h; push_cast at h
      calc tvDist (preimageDist z C) (C (preimageVal u))
          ≤ ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z,
              tvDist (C (preimageVal v)) (C (preimageVal u)) := h
        _ = ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z,
              tvDist (C (preimageVal u)) (C (preimageVal v)) := by
            congr 1; exact Finset.sum_congr rfl fun _ _ => tvDist_symm _ _
    calc ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, tvDist (C (preimageVal u)) (preimageDist z C)
        ≤ ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z,
            ((32 : ℝ) ^ m)⁻¹ * ∑ v : GadgetPreimage m z,
              tvDist (C (preimageVal u)) (C (preimageVal v)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hconv u) (by positivity)
      _ ≤ 384 * Real.sqrt (2 * windowCondMI z C) := hpair_tv
  have hwin :
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, tvDist (winDist C w) (preimageDist z C) ≤
      384 * Real.sqrt (2 * windowCondMI z C) := by
    have hconv : ∀ w : MultiWindow m z,
        tvDist (winDist C w) (preimageDist z C) ≤
        ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
          tvDist (C (multiWinEval w a)) (preimageDist z C) := fun w => by
      have h := tvDist_avgDist_left_le (fun a : Fin m → Bool => C (multiWinEval w a))
        (preimageDist z C)
      simpa [winDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
    calc ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, tvDist (winDist C w) (preimageDist z C)
        ≤ ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool,
              tvDist (C (multiWinEval w a)) (preimageDist z C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hconv w) (by positivity)
      _ = ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z,
            tvDist (C (preimageVal u)) (preimageDist z C) :=
          avg_multiWinEval_eq_avg_preimage (fun u => tvDist (C u) (preimageDist z C))
      _ ≤ 384 * Real.sqrt (2 * windowCondMI z C) := hinput
  exact ⟨hinput, hwin⟩

/-- High-probability Markov corollary of the Homogeneity Lemma (`GJW16 Sec. 6.5`): for any `η > 0`,
the fraction of windows with `tvDist (winDist C w) (preimageDist z C) > η` is at most
`(384 * √(2 * windowCondMI z C)) / η`. -/
theorem homogeneity_high_prob_corollary {m r : ℕ} (z : Fin m → Bool)
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) {η : ℝ} (hη : 0 < η) :
    ((Finset.univ.filter fun w : MultiWindow m z =>
        η < tvDist (winDist C w) (preimageDist z C)).card : ℝ) / ((96 : ℝ) ^ m) ≤
      (384 * Real.sqrt (2 * windowCondMI z C)) / η := by
  let bad := Finset.univ.filter fun w : MultiWindow m z =>
    η < tvDist (winDist C w) (preimageDist z C)
  have h1 : (bad.card : ℝ) * η ≤ ∑ w : MultiWindow m z, tvDist (winDist C w) (preimageDist z C) := by
    calc (bad.card : ℝ) * η = ∑ _w ∈ bad, η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ bad, tvDist (winDist C w) (preimageDist z C) :=
          Finset.sum_le_sum fun w hw => le_of_lt (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : MultiWindow m z, tvDist (winDist C w) (preimageDist z C) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => tvDist_nonneg _ _
  have h2 := (homogeneity_expectation_lb z C).2
  have h96 : (0 : ℝ) < (96 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h96 hη]
  have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt h96)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h96), one_mul] at h3
  linarith

/-- Splice two multi-windows of the same `z`: coordinates in `S` from `w₁`, outside `S` from `w₂`. -/
def spliceMultiWin {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m))
    (w₁ w₂ : MultiWindow m z) : MultiWindow m z :=
  fun i => if i ∈ S then w₁ i else w₂ i

/-- Partial average `R | (z_S, w_{-S})` obtained by averaging `winDist C` uniformly over `S`. -/
noncomputable def partialAvgDist {m r : ℕ} {z : Fin m → Bool}
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r))
    (S : Finset (Fin m)) (w : MultiWindow m z) : FinDist (Fin r) :=
  avgDist (fun w' : MultiWindow m z => winDist C (spliceMultiWin S w' w))

/-- `partialAvgDist C S w` depends only on the coordinates of `w` outside `S`. -/
theorem partialAvgDist_congr_outside {m r : ℕ} {z : Fin m → Bool}
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r))
    (S : Finset (Fin m)) {w₁ w₂ : MultiWindow m z}
    (hout : ∀ i, i ∉ S → w₁ i = w₂ i) :
    partialAvgDist C S w₁ = partialAvgDist C S w₂ := by
  unfold partialAvgDist
  congr 1; funext w'; congr 1; funext i
  simp only [spliceMultiWin]; split_ifs with h
  · rfl
  · exact hout i h

/-- **Block Homogeneity Lemma (`homogeneity_block_expectation`):**
`E_w[tvDist (winDist C w) (partialAvgDist C S w)] ≤ 384 * √(2 * E_w[blockMI (C ∘ eval w) S])`. -/
theorem homogeneity_block_expectation {m r : ℕ} {z : Fin m → Bool}
    (C : (Fin m → Fin 8 × Fin 8) → FinDist (Fin r)) (S : Finset (Fin m)) :
    ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        tvDist (winDist C w) (partialAvgDist C S w) ≤
      384 * Real.sqrt (2 * (((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        blockMI (fun a => C (multiWinEval w a)) S)) := by
  let CS (w₀ : MultiWindow m z) (u : Fin m → Fin 8 × Fin 8) : FinDist (Fin r) :=
    avgDist (fun b : Fin m → Bool => C (fun i => if i ∈ S then u i else (w₀ i).1.elem (b i)))
  have hwinCS : ∀ w₀ w : MultiWindow m z,
      winDist (CS w₀) w = winDist C (spliceMultiWin S w w₀) := by
    intro w₀ w; ext t
    simp only [winDist, CS, avgDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    let e : ((Fin m → Bool) × (Fin m → Bool)) ≃ ((Fin m → Bool) × (Fin m → Bool)) :=
      { toFun := fun p => (fun i => if i ∈ S then p.2 i else p.1 i,
          fun i => if i ∈ S then p.1 i else p.2 i)
        invFun := fun p => (fun i => if i ∈ S then p.2 i else p.1 i,
          fun i => if i ∈ S then p.1 i else p.2 i)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [h])
          (funext fun i => by by_cases h : i ∈ S <;> simp [h])
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [h])
          (funext fun i => by by_cases h : i ∈ S <;> simp [h]) }
    have hsum :
        (∑ a : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ *
          ∑ b : Fin m → Bool,
            (C (fun i => if i ∈ S then multiWinEval w a i else (w₀ i).1.elem (b i))).prob t) =
        ∑ a : Fin m → Bool, (C (multiWinEval (spliceMultiWin S w w₀) a)).prob t := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 :
          (∑ b : Fin m → Bool, ∑ a : Fin m → Bool,
            (C (fun i => if i ∈ S then multiWinEval w a i else (w₀ i).1.elem (b i))).prob t) =
          ∑ p : (Fin m → Bool) × (Fin m → Bool),
            (C (multiWinEval (spliceMultiWin S w w₀) (e p).1)).prob t := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        congr 2; funext i; by_cases h : i ∈ S <;> simp [e, multiWinEval, spliceMultiWin, h]
      rw [h1, Fintype.sum_equiv e
        (fun p => (C (multiWinEval (spliceMultiWin S w w₀) (e p).1)).prob t)
        (fun q => (C (multiWinEval (spliceMultiWin S w w₀) q.1)).prob t) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hsum]
  have hpreCS : ∀ w₀ : MultiWindow m z, preimageDist z (CS w₀) = partialAvgDist C S w₀ := by
    intro w₀; ext t
    have h1 := avg_multiWinEval_eq_avg_preimage (z := z) (fun u => (CS w₀ u).prob t)
    have hL : ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          ((2 : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Bool, (CS w₀ (multiWinEval w a)).prob t =
        (partialAvgDist C S w₀).prob t := by
      simp only [partialAvgDist, avgDist, card_multiWindow]; push_cast; congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      have := congrArg (fun d : FinDist (Fin r) => d.prob t) (hwinCS w₀ w)
      simpa [winDist, avgDist, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
    have hR : ((32 : ℝ) ^ m)⁻¹ * ∑ u : GadgetPreimage m z, (CS w₀ (preimageVal u)).prob t =
        (preimageDist z (CS w₀)).prob t := by
      unfold preimageDist avgDist; dsimp only; rw [card_gadgetPreimage]; push_cast; rfl
    linarith
  have hmiCS : ∀ w₀ : MultiWindow m z,
      windowCondMI z (CS w₀) =
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        blockMI (fun a => C (multiWinEval (spliceMultiWin S w w₀) a)) S := fun w₀ => by
    unfold windowCondMI blockMI; congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hwinCS w₀ w]
    have hterm : ∀ a : Fin m → Bool,
        CS w₀ (multiWinEval w a) =
        avgOutside (fun b => C (multiWinEval (spliceMultiWin S w w₀) b)) S a := fun a => by
      unfold CS avgOutside; congr 1; funext b; congr 1; funext i
      by_cases h : i ∈ S <;> simp [multiWinEval, spliceMultiWin, h]
    simp_rw [hterm]; rfl
  have hsplice_avg : ∀ f : MultiWindow m z → ℝ,
      ((96 : ℝ) ^ m)⁻¹ * ∑ w₀ : MultiWindow m z,
        ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, f (spliceMultiWin S w w₀) =
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, f w := fun f => by
    let e : (MultiWindow m z × MultiWindow m z) ≃ (MultiWindow m z × MultiWindow m z) :=
      { toFun := fun p => (spliceMultiWin S p.2 p.1, spliceMultiWin S p.1 p.2)
        invFun := fun p => (spliceMultiWin S p.2 p.1, spliceMultiWin S p.1 p.2)
        left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [spliceMultiWin, h])
          (funext fun i => by by_cases h : i ∈ S <;> simp [spliceMultiWin, h])
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [spliceMultiWin, h])
          (funext fun i => by by_cases h : i ∈ S <;> simp [spliceMultiWin, h]) }
    have hprod :
        (∑ w₀ : MultiWindow m z, ∑ w : MultiWindow m z, f (spliceMultiWin S w w₀)) =
        ∑ p : MultiWindow m z × MultiWindow m z, f (spliceMultiWin S p.2 p.1) :=
      (Fintype.sum_prod_type
        (fun p : MultiWindow m z × MultiWindow m z => f (spliceMultiWin S p.2 p.1))).symm
    rw [← Finset.mul_sum, hprod]
    rw [Fintype.sum_equiv e (fun p : MultiWindow m z × MultiWindow m z => f (spliceMultiWin S p.2 p.1))
      (fun q : MultiWindow m z × MultiWindow m z => f q.1) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, card_multiWindow, nsmul_eq_mul]
    push_cast; rw [← Finset.mul_sum]
    field_simp [show (96 : ℝ) ^ m ≠ 0 by positivity]
  have hperW0 : ∀ w₀ : MultiWindow m z,
      ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
        tvDist (winDist C (spliceMultiWin S w w₀)) (partialAvgDist C S (spliceMultiWin S w w₀)) ≤
      384 * Real.sqrt (2 * windowCondMI z (CS w₀)) := fun w₀ => by
    have h := (homogeneity_expectation_lb z (CS w₀)).2
    have hcongr : ∀ w : MultiWindow m z,
        tvDist (winDist (CS w₀) w) (preimageDist z (CS w₀)) =
        tvDist (winDist C (spliceMultiWin S w w₀)) (partialAvgDist C S (spliceMultiWin S w w₀)) :=
      fun w => by
        rw [hwinCS w₀ w, hpreCS w₀]; congr 1
        exact (partialAvgDist_congr_outside C S (fun i hi => by simp [spliceMultiWin, hi])).symm
    simpa only [hcongr] using h
  calc ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z, tvDist (winDist C w) (partialAvgDist C S w)
      = ((96 : ℝ) ^ m)⁻¹ * ∑ w₀ : MultiWindow m z,
          ((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
            tvDist (winDist C (spliceMultiWin S w w₀))
              (partialAvgDist C S (spliceMultiWin S w w₀)) :=
        (hsplice_avg (fun w => tvDist (winDist C w) (partialAvgDist C S w))).symm
    _ ≤ ((96 : ℝ) ^ m)⁻¹ * ∑ w₀ : MultiWindow m z, 384 * Real.sqrt (2 * windowCondMI z (CS w₀)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₀ _ => hperW0 w₀) (by positivity)
    _ = 384 * (((96 : ℝ) ^ m)⁻¹ * ∑ w₀ : MultiWindow m z, Real.sqrt (2 * windowCondMI z (CS w₀))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 384 * Real.sqrt (((96 : ℝ) ^ m)⁻¹ * ∑ w₀ : MultiWindow m z, (2 * windowCondMI z (CS w₀))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h := avg_sqrt_le_sqrt_avg (ι := MultiWindow m z)
          (f := fun w₀ => 2 * windowCondMI z (CS w₀))
          (fun w₀ => by linarith [windowCondMI_nonneg z (CS w₀)])
        rw [card_multiWindow] at h; push_cast at h; exact h
    _ = 384 * Real.sqrt (2 * (((96 : ℝ) ^ m)⁻¹ * ∑ w : MultiWindow m z,
          blockMI (fun a => C (multiWinEval w a)) S)) := by
        congr 2; rw [← Finset.mul_sum, mul_left_comm]; congr 1
        simp_rw [hmiCS]; exact hsplice_avg (fun w => blockMI (fun a => C (multiWinEval w a)) S)

/-! ## Section 3: Eulerian Smoothing, `1-vs-3` Lemma, & All-`k ≥ 3` `3-vs-7` Lemma -/

/-- Convert a Boolean `b` to `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Convert `ZMod 2` to `Bool`. -/
def zmod2ToBool (x : ZMod 2) : Bool := x.val == 1

/-- Round-trip `zmod2ToBool (boolToZMod2 b) = b`. -/
@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- Round-trip `boolToZMod2 (zmod2ToBool x) = x`. -/
@[simp] theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  revert x; decide

/-- Negating a `Bool` adds `1` in `ZMod 2`. -/
theorem boolToZMod2_not (b : Bool) : boolToZMod2 (!b) = boolToZMod2 b + 1 := by
  cases b <;> decide

/-- Coordinatewise `gjwGadget` evaluation `g^m(x, y) ∈ EdgeAssign m`. -/
def evalGadgetVec {m : ℕ} (x y : Fin m → Fin 8) : EdgeAssign m :=
  fun e => boolToZMod2 (gjwGadget (x e) (y e))

/-- Convert `EdgeAssign m` to `Fin m → Bool`. -/
def assignToBool {m : ℕ} (z : EdgeAssign m) : Fin m → Bool := fun e => zmod2ToBool (z e)

/-- Convert `Fin m → Bool` to `EdgeAssign m`. -/
def boolToAssign {m : ℕ} (z : Fin m → Bool) : EdgeAssign m := fun e => boolToZMod2 (z e)

/-- Round-trip `boolToAssign (assignToBool z) = z`. -/
@[simp] theorem boolToAssign_assignToBool {m : ℕ} (z : EdgeAssign m) :
    boolToAssign (assignToBool z) = z := funext fun e => boolToZMod2_zmod2ToBool (z e)

/-- Round-trip `assignToBool (boolToAssign z) = z`. -/
@[simp] theorem assignToBool_boolToAssign {m : ℕ} (z : Fin m → Bool) :
    assignToBool (boolToAssign z) = z := funext fun e => zmod2ToBool_boolToZMod2 (z e)

/-- Canonical `Equiv` indexing `Fin m → Fin 8` by `Fin (8 ^ m)`. -/
noncomputable def vec8Equiv (m : ℕ) : (Fin m → Fin 8) ≃ Fin (8 ^ m) :=
  (Fintype.equivFin (Fin m → Fin 8)).trans
    (Equiv.cast (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))

/-- **Tseitin-Composed Slack Matrix (`tseitinGadgetSlack`):**
entry `(x, y)` equals `(|viol(g^n(x, y))| - 1 : ℝ)` — identically `0` on `1`-violation inputs,
`2` on `3`-violation inputs, and `6` on `7`-violation inputs. -/
noncomputable def tseitinGadgetSlack (G : UrqGraph) (σ : VertexCharge G.numV)
    (ix iy : Fin (8 ^ G.numE)) : ℝ :=
  (((violSet G σ (evalGadgetVec ((vec8Equiv G.numE).symm ix)
    ((vec8Equiv G.numE).symm iy))).card - 1 : ℕ) : ℝ)

/-- Coordinatewise Alice flip of `x : Fin m → Fin 8` on the support of `q : EdgeAssign m`. -/
def flipAlice {m : ℕ} (q : EdgeAssign m) (x : Fin m → Fin 8) : Fin m → Fin 8 :=
  fun e => if q e = 1 then aliceFlip (x e) else x e

/-- `flipAlice` adds `q` to `evalGadgetVec x y`. -/
theorem evalGadgetVec_flipAlice {m : ℕ} (q : EdgeAssign m) (x y : Fin m → Fin 8) :
    evalGadgetVec (flipAlice q x) y = evalGadgetVec x y + q := by
  funext e; simp only [evalGadgetVec, flipAlice, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (q e) with h | h
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [h, h01]
  · simp [h, gjwGadget_aliceFlip, boolToZMod2_not]

/-- `flipAlice` is an additive group action of `EdgeAssign m`. -/
theorem flipAlice_add {m : ℕ} (q₁ q₂ : EdgeAssign m) (x : Fin m → Fin 8) :
    flipAlice q₁ (flipAlice q₂ x) = flipAlice (q₁ + q₂) x := by
  funext e; simp only [flipAlice, Pi.add_apply]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (q₁ e) with h1 | h1 <;>
  rcases zmod2_eq_zero_or_one (q₂ e) with h2 | h2 <;>
  simp [h1, h2, h01, h11, aliceFlip_invol]

/-- **Eulerian Cycle-Space Smoothing (`smoothNonnegFactor`, `GJW16 Sec. 6.2`):**
averages Alice's factor `F.u` over `cycleSpace G`, preserving exact rank `r`. -/
noncomputable def smoothNonnegFactor {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r) :
    NonnegMatFactor (tseitinGadgetSlack G σ) r where
  u ix t := ((cycleSpace G).card : ℝ)⁻¹ *
    ∑ q ∈ cycleSpace G, F.u (vec8Equiv G.numE (flipAlice q ((vec8Equiv G.numE).symm ix))) t
  v := F.v
  u_nonneg ix t := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => F.u_nonneg _ t)
  v_nonneg := F.v_nonneg
  factor ix iy := by
    have hpos : (0 : ℝ) < (cycleSpace G).card :=
      Nat.cast_pos.mpr (cycleSpace_nonempty G).card_pos
    have hsum :
        (∑ t : Fin r, (((cycleSpace G).card : ℝ)⁻¹ *
          ∑ q ∈ cycleSpace G,
            F.u (vec8Equiv G.numE (flipAlice q ((vec8Equiv G.numE).symm ix))) t) * F.v iy t) =
        ((cycleSpace G).card : ℝ)⁻¹ * ∑ q ∈ cycleSpace G,
          ∑ t : Fin r,
            F.u (vec8Equiv G.numE (flipAlice q ((vec8Equiv G.numE).symm ix))) t * F.v iy t := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hsum]
    have hperQ : ∀ q ∈ cycleSpace G,
        (∑ t : Fin r,
          F.u (vec8Equiv G.numE (flipAlice q ((vec8Equiv G.numE).symm ix))) t * F.v iy t) =
        tseitinGadgetSlack G σ ix iy := fun q hq => by
      rw [← F.factor]; unfold tseitinGadgetSlack
      rw [Equiv.symm_apply_apply, evalGadgetVec_flipAlice,
        violSet_add_eulerian G σ _ q (Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hperQ, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

/-- The smoothed Alice factor is invariant under every Eulerian flip `q ∈ cycleSpace G`. -/
theorem smoothNonnegFactor_eulerian_inv {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    (q₀ : EdgeAssign G.numE) (hq₀ : IsEulerian G q₀)
    (x : Fin G.numE → Fin 8) (t : Fin r) :
    (smoothNonnegFactor F).u (vec8Equiv G.numE (flipAlice q₀ x)) t =
      (smoothNonnegFactor F).u (vec8Equiv G.numE x) t := by
  simp only [smoothNonnegFactor, Equiv.symm_apply_apply]; congr 1
  refine Finset.sum_bij (fun q _ => q + q₀) ?_ ?_ ?_ ?_
  · intro q hq; simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact isEulerian_add hq hq₀
  · intro _ _ _ _ h; have h' := congrArg (· + q₀) h; simpa [add_assoc, edgeAssign_add_self] using h'
  · intro q hq; simp only [cycleSpace, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q + q₀, by simp [cycleSpace, isEulerian_add hq hq₀], by simp [add_assoc, edgeAssign_add_self]⟩
  · intro q _; rw [flipAlice_add]

/-- Alice-side average of `F` over the rectangle of multi-window `w`. -/
noncomputable def rowAvg {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (t : Fin r) : ℝ :=
  ((2 : ℝ) ^ G.numE)⁻¹ * ∑ a : Fin G.numE → Bool,
    F.u (vec8Equiv G.numE (fun e => (multiWinEval w a e).1)) t

/-- Bob-side average of `F` over the rectangle of multi-window `w`. -/
noncomputable def colAvg {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (t : Fin r) : ℝ :=
  ((2 : ℝ) ^ G.numE)⁻¹ * ∑ b : Fin G.numE → Bool,
    F.v (vec8Equiv G.numE (fun e => (multiWinEval w b e).2)) t

/-- Rank-1 rectangle weight `q_t(w) = rowAvg F w t * colAvg F w t`. -/
noncomputable def rectWeight {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (t : Fin r) : ℝ :=
  rowAvg F w t * colAvg F w t

/-- `rectWeight F w t` is nonnegative. -/
theorem rectWeight_nonneg {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (t : Fin r) :
    0 ≤ rectWeight F w t :=
  mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => F.u_nonneg _ _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => F.v_nonneg _ _))

/-- Exact rectangle average identity: `rectWeight F w t` equals the average of `u(x, t) * v(y, t)`
over all `2^|E|` inputs in `w`. -/
theorem rectWeight_eq_avg_prod {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (t : Fin r) :
    rectWeight F w t =
      ((2 : ℝ) ^ G.numE)⁻¹ * ∑ a : Fin G.numE → Bool,
        F.u (vec8Equiv G.numE (fun e => (multiWinEval w a e).1)) t *
          F.v (vec8Equiv G.numE (fun e => (multiWinEval w a e).2)) t := by
  unfold rectWeight rowAvg colAvg
  let isH (e : Fin G.numE) : Bool := match (w e).1.shape with | .horiz => true | .vert => false
  let ePair : ((Fin G.numE → Bool) × (Fin G.numE → Bool)) ≃
      ((Fin G.numE → Bool) × (Fin G.numE → Bool)) :=
    { toFun := fun p => (fun e => if isH e then p.2 e else p.1 e,
        fun e => if isH e then p.1 e else p.2 e)
      invFun := fun p => (fun e => if isH e then p.2 e else p.1 e,
        fun e => if isH e then p.1 e else p.2 e)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun e => by cases h : isH e <;> simp [h])
        (funext fun e => by cases h : isH e <;> simp [h])
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun e => by cases h : isH e <;> simp [h])
        (funext fun e => by cases h : isH e <;> simp [h]) }
  have hcoord : ∀ a b : Fin G.numE → Bool,
      (fun e => (multiWinEval w a e).1) = (fun e => (multiWinEval w (ePair (a, b)).1 e).1) ∧
      (fun e => (multiWinEval w b e).2) = (fun e => (multiWinEval w (ePair (a, b)).1 e).2) := by
    intro a b
    constructor <;> funext e <;> simp only [multiWinEval, ePair, isH]
    · cases hs : (w e).1.shape <;> simp [GadgetWindow.elem, hs]
    · cases hs : (w e).1.shape <;> simp [GadgetWindow.elem, hs]
  have hsum :
      (∑ a : Fin G.numE → Bool, F.u (vec8Equiv G.numE (fun e => (multiWinEval w a e).1)) t) *
        (∑ b : Fin G.numE → Bool, F.v (vec8Equiv G.numE (fun e => (multiWinEval w b e).2)) t) =
      (2 : ℝ) ^ G.numE * ∑ a : Fin G.numE → Bool,
        F.u (vec8Equiv G.numE (fun e => (multiWinEval w a e).1)) t *
          F.v (vec8Equiv G.numE (fun e => (multiWinEval w a e).2)) t := by
    have hprod :
        (∑ i : Fin G.numE → Bool, ∑ j : Fin G.numE → Bool,
          F.u (vec8Equiv G.numE (fun e => (multiWinEval w i e).1)) t *
            F.v (vec8Equiv G.numE (fun e => (multiWinEval w j e).2)) t) =
        ∑ p : (Fin G.numE → Bool) × (Fin G.numE → Bool),
          F.u (vec8Equiv G.numE (fun e => (multiWinEval w p.1 e).1)) t *
            F.v (vec8Equiv G.numE (fun e => (multiWinEval w p.2 e).2)) t :=
      (Fintype.sum_prod_type
        (fun p : (Fin G.numE → Bool) × (Fin G.numE → Bool) =>
          F.u (vec8Equiv G.numE (fun e => (multiWinEval w p.1 e).1)) t *
            F.v (vec8Equiv G.numE (fun e => (multiWinEval w p.2 e).2)) t)).symm
    rw [Finset.sum_mul_sum, hprod]
    have h1 :
        (∑ p : (Fin G.numE → Bool) × (Fin G.numE → Bool),
          F.u (vec8Equiv G.numE (fun e => (multiWinEval w p.1 e).1)) t *
            F.v (vec8Equiv G.numE (fun e => (multiWinEval w p.2 e).2)) t) =
        ∑ p : (Fin G.numE → Bool) × (Fin G.numE → Bool),
          F.u (vec8Equiv G.numE (fun e => (multiWinEval w (ePair p).1 e).1)) t *
            F.v (vec8Equiv G.numE (fun e => (multiWinEval w (ePair p).1 e).2)) t :=
      Finset.sum_congr rfl fun ⟨a, b⟩ _ => by rw [(hcoord a b).1, (hcoord a b).2]
    rw [h1, Fintype.sum_equiv ePair
      (fun p => F.u (vec8Equiv G.numE (fun e => (multiWinEval w (ePair p).1 e).1)) t *
        F.v (vec8Equiv G.numE (fun e => (multiWinEval w (ePair p).1 e).2)) t)
      (fun q => F.u (vec8Equiv G.numE (fun e => (multiWinEval w q.1 e).1)) t *
        F.v (vec8Equiv G.numE (fun e => (multiWinEval w q.1 e).2)) t) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [← Finset.mul_sum]
  calc (((2 : ℝ) ^ G.numE)⁻¹ * ∑ a, F.u (vec8Equiv G.numE fun e => (multiWinEval w a e).1) t) *
        (((2 : ℝ) ^ G.numE)⁻¹ * ∑ b, F.v (vec8Equiv G.numE fun e => (multiWinEval w b e).2) t)
      = ((2 : ℝ) ^ G.numE)⁻¹ * (((2 : ℝ) ^ G.numE)⁻¹ *
          ((∑ a, F.u (vec8Equiv G.numE fun e => (multiWinEval w a e).1) t) *
            (∑ b, F.v (vec8Equiv G.numE fun e => (multiWinEval w b e).2) t))) := by ring
    _ = ((2 : ℝ) ^ G.numE)⁻¹ * ∑ a,
          F.u (vec8Equiv G.numE fun e => (multiWinEval w a e).1) t *
            F.v (vec8Equiv G.numE fun e => (multiWinEval w a e).2) t := by
        rw [hsum]; field_simp [show (2 : ℝ) ^ G.numE ≠ 0 by positivity]

/-- Exact sum of `rectWeight F w t` over `t : Fin r` equals `(|viol(z)| - 1 : ℝ)`. -/
theorem sum_rectWeight_eq_viol_sub_one {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) :
    ∑ t : Fin r, rectWeight F w t = (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) := by
  simp_rw [rectWeight_eq_avg_prod]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hperA : ∀ a : Fin G.numE → Bool,
      (∑ t : Fin r,
        F.u (vec8Equiv G.numE (fun e => (multiWinEval w a e).1)) t *
          F.v (vec8Equiv G.numE (fun e => (multiWinEval w a e).2)) t) =
      (((violSet G σ (boolToAssign z)).card - 1 : ℕ) : ℝ) := fun a => by
    rw [← F.factor]; unfold tseitinGadgetSlack
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hev : evalGadgetVec (fun e => (multiWinEval w a e).1)
        (fun e => (multiWinEval w a e).2) = boolToAssign z := by
      funext e; simp only [evalGadgetVec, boolToAssign, multiWinEval]
      rw [GadgetWindow.gadget_eq_of_isWindowOf ((mem_windowsOf _ _).mp (w e).2) (a e)]
    rw [hev]
  rw [Finset.sum_congr rfl fun a _ => hperA a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Flipping Boolean vector `z : Fin m → Bool` on edge subset `S : Finset (Fin m)`. -/
def flipBoolSet {m : ℕ} (S : Finset (Fin m)) (z : Fin m → Bool) : Fin m → Bool :=
  fun e => if e ∈ S then !z e else z e

/-- `boolToAssign (flipBoolSet S z) = boolToAssign z + edgeIndicator S`. -/
theorem boolToAssign_flipBoolSet {m : ℕ} (S : Finset (Fin m)) (z : Fin m → Bool) :
    boolToAssign (flipBoolSet S z) = boolToAssign z + edgeIndicator S := by
  funext e; simp only [boolToAssign, flipBoolSet, edgeIndicator, Pi.add_apply]
  by_cases h : e ∈ S <;> simp [h, boolToZMod2_not]

/-- `flipBoolSet S₁ (flipBoolSet S₂ z) = flipBoolSet (symmDiff S₁ S₂) z`. -/
theorem flipBoolSet_symmDiff {m : ℕ} (S₁ S₂ : Finset (Fin m)) (z : Fin m → Bool) :
    flipBoolSet S₁ (flipBoolSet S₂ z) = flipBoolSet (symmDiff S₁ S₂) z := by
  funext e; simp only [flipBoolSet, Finset.mem_symmDiff]
  by_cases h1 : e ∈ S₁ <;> by_cases h2 : e ∈ S₂ <;> simp [h1, h2]

/-- Alice-side multi-window flip `w^S` using `GadgetWindow.aliceFlipW`. -/
def flipMultiWin {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m)) (w : MultiWindow m z) :
    MultiWindow m (flipBoolSet S z) :=
  fun e =>
    if h : e ∈ S then
      ⟨(w e).1.aliceFlipW, by
        simp only [flipBoolSet, h, ↓reduceIte]
        exact (mem_windowsOf _ _).mpr (GadgetWindow.aliceFlipW_isWindowOf _ _
          ((mem_windowsOf _ _).mp (w e).2))⟩
    else
      ⟨(w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (w e).2⟩

/-- Stretched-diagonal multi-window flip `w^{↖ S}` using `directedDiag`. -/
def diagMultiWin {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m)) (w : MultiWindow m z) :
    MultiWindow m (flipBoolSet S z) :=
  fun e =>
    if h : e ∈ S then
      ⟨directedDiag (w e).1, by
        simp only [flipBoolSet, h, ↓reduceIte]
        exact (directed_flips_bijective (z e)).2.1.mapsTo (w e).2⟩
    else
      ⟨(w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (w e).2⟩

/-- Stretched `A`-partner multi-window flip `w^{↑ S}` using `directedUp`. -/
def upMultiWin {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m)) (w : MultiWindow m z) :
    MultiWindow m (flipBoolSet S z) :=
  fun e =>
    if h : e ∈ S then
      ⟨directedUp (w e).1, by
        simp only [flipBoolSet, h, ↓reduceIte]
        exact (directed_flips_bijective (z e)).2.2.1.mapsTo (w e).2⟩
    else
      ⟨(w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (w e).2⟩

/-- Stretched `B`-partner multi-window flip `w^{← S}` using `directedLeft`. -/
def leftMultiWin {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m)) (w : MultiWindow m z) :
    MultiWindow m (flipBoolSet S z) :=
  fun e =>
    if h : e ∈ S then
      ⟨directedLeft (w e).1, by
        simp only [flipBoolSet, h, ↓reduceIte]
        exact (directed_flips_bijective (z e)).1.mapsTo (w e).2⟩
    else
      ⟨(w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (w e).2⟩

/-- **GJW16 Fact 6 (Multi-Window Bijections):** `flipMultiWin`, `diagMultiWin`, `upMultiWin`, and
`leftMultiWin` are bijections `MultiWindow m z ≃ MultiWindow m (flipBoolSet S z)`. -/
theorem multiWin_flips_bijective {m : ℕ} {z : Fin m → Bool} (S : Finset (Fin m)) :
    Function.Bijective (flipMultiWin (z := z) S) ∧
    Function.Bijective (diagMultiWin (z := z) S) ∧
    Function.Bijective (upMultiWin (z := z) S) ∧
    Function.Bijective (leftMultiWin (z := z) S) := by
  have mkMultiBij (f : GadgetWindow → GadgetWindow)
      (hf : ∀ b : Bool, Set.BijOn f (windowsOf b : Set GadgetWindow) (windowsOf (!b) : Set GadgetWindow)) :
      Function.Bijective (fun (w : MultiWindow m z) (e : Fin m) =>
        if h : e ∈ S then
          (⟨f (w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (hf (z e)).mapsTo (w e).2⟩ :
            {u : GadgetWindow // u ∈ windowsOf (flipBoolSet S z e)})
        else ⟨(w e).1, by simp only [flipBoolSet, h, ↓reduceIte]; exact (w e).2⟩) := by
    refine ⟨fun w₁ w₂ heq => funext fun e => Subtype.ext ?_, fun w => ?_⟩
    · have h' := congrArg Subtype.val (congrFun heq e)
      by_cases h : e ∈ S
      · simp only [h, ↓reduceDIte] at h'
        exact (hf (z e)).injOn (w₁ e).2 (w₂ e).2 h'
      · simp only [h, ↓reduceDIte] at h'; exact h'
    · have hex : ∀ e : Fin m, ∃ u : {u : GadgetWindow // u ∈ windowsOf (z e)},
          (if e ∈ S then f u.1 else u.1) = (w e).1 := fun e => by
        by_cases h : e ∈ S
        · have hw' : (w e).1 ∈ (windowsOf (!(z e)) : Set GadgetWindow) := by
            simpa [flipBoolSet, h] using (w e).2
          obtain ⟨u, hu, hfu⟩ := (hf (z e)).surjOn hw'
          exact ⟨⟨u, hu⟩, by simp [h, hfu]⟩
        · have hw' : (w e).1 ∈ windowsOf (z e) := by simpa [flipBoolSet, h] using (w e).2
          exact ⟨⟨(w e).1, hw'⟩, by simp [h]⟩
      choose u hu using hex
      refine ⟨u, funext fun e => Subtype.ext ?_⟩
      by_cases h : e ∈ S
      · simp only [h, ↓reduceDIte]; simpa [h] using hu e
      · simp only [h, ↓reduceDIte]; simpa [h] using hu e
  exact ⟨mkMultiBij GadgetWindow.aliceFlipW (fun b => (directed_flips_bijective b).2.2.2),
         mkMultiBij directedDiag (fun b => (directed_flips_bijective b).2.1),
         mkMultiBij directedUp (fun b => (directed_flips_bijective b).2.2.1),
         mkMultiBij directedLeft (fun b => (directed_flips_bijective b).1)⟩

/-- If two multi-windows have equal coordinatewise `aliceSet`s, their `rowAvg`s are equal. -/
theorem rowAvg_eq_of_aliceSet_eq {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z₁ z₂ : Fin G.numE → Bool} (w₁ : MultiWindow G.numE z₁) (w₂ : MultiWindow G.numE z₂)
    (hA : ∀ e, (w₁ e).1.aliceSet = (w₂ e).1.aliceSet) (t : Fin r) :
    rowAvg F w₁ t = rowAvg F w₂ t := by
  have hbij : ∀ e : Fin G.numE, ∃ σe : Equiv.Perm Bool,
      ∀ c : Bool, ((w₁ e).1.elem c).1 = ((w₂ e).1.elem (σe c)).1 := fun e => by
    have hAe := hA e
    cases hs1 : (w₁ e).1.shape <;> cases hs2 : (w₂ e).1.shape
    · simp only [GadgetWindow.aliceSet, hs1, hs2, Finset.singleton_inj] at hAe
      exact ⟨Equiv.refl Bool, fun c => by simp [GadgetWindow.elem, hs1, hs2, hAe]⟩
    · exfalso; have hc := congrArg Finset.card hAe
      simp [GadgetWindow.aliceSet, hs1, hs2, Finset.card_pair (ne_of_lt (w₂ e).1.hlt)] at hc
    · exfalso; have hc := congrArg Finset.card hAe
      simp [GadgetWindow.aliceSet, hs1, hs2, Finset.card_pair (ne_of_lt (w₁ e).1.hlt)] at hc
    · simp only [GadgetWindow.aliceSet, hs1, hs2] at hAe
      have hp1 : (w₁ e).1.p ∈ ({(w₂ e).1.p, (w₂ e).1.q} : Finset (Fin 8)) :=
        hAe ▸ Finset.mem_insert_self _ _
      have hq1 : (w₁ e).1.q ∈ ({(w₂ e).1.p, (w₂ e).1.q} : Finset (Fin 8)) :=
        hAe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
      rcases hp1 with hp | hp <;> rcases hq1 with hq | hq
      · exact absurd (hp.trans hq.symm) (ne_of_lt (w₁ e).1.hlt)
      · exact ⟨Equiv.refl Bool, fun c => by cases c <;> simp [GadgetWindow.elem, hs1, hs2, hp, hq]⟩
      · exact ⟨Equiv.swap false true, fun c => by
          cases c <;> simp [GadgetWindow.elem, hs1, hs2, hp, hq]⟩
      · exact absurd (hp.trans hq.symm) (ne_of_lt (w₁ e).1.hlt)
  choose σe hσe using hbij
  let eAll : (Fin G.numE → Bool) ≃ (Fin G.numE → Bool) :=
    { toFun := fun a e => σe e (a e)
      invFun := fun a e => (σe e).symm (a e)
      left_inv := fun a => funext fun e => (σe e).symm_apply_apply (a e)
      right_inv := fun a => funext fun e => (σe e).apply_symm_apply (a e) }
  unfold rowAvg; congr 1
  refine Fintype.sum_equiv eAll _ _ fun a => ?_
  congr 2; funext e; exact hσe e (a e)

/-- If two multi-windows have equal coordinatewise `bobSet`s, their `colAvg`s are equal. -/
theorem colAvg_eq_of_bobSet_eq {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z₁ z₂ : Fin G.numE → Bool} (w₁ : MultiWindow G.numE z₁) (w₂ : MultiWindow G.numE z₂)
    (hB : ∀ e, (w₁ e).1.bobSet = (w₂ e).1.bobSet) (t : Fin r) :
    colAvg F w₁ t = colAvg F w₂ t := by
  have hbij : ∀ e : Fin G.numE, ∃ σe : Equiv.Perm Bool,
      ∀ c : Bool, ((w₁ e).1.elem c).2 = ((w₂ e).1.elem (σe c)).2 := fun e => by
    have hBe := hB e
    cases hs1 : (w₁ e).1.shape <;> cases hs2 : (w₂ e).1.shape
    · simp only [GadgetWindow.bobSet, hs1, hs2] at hBe
      have hp1 : (w₁ e).1.p ∈ ({(w₂ e).1.p, (w₂ e).1.q} : Finset (Fin 8)) :=
        hBe ▸ Finset.mem_insert_self _ _
      have hq1 : (w₁ e).1.q ∈ ({(w₂ e).1.p, (w₂ e).1.q} : Finset (Fin 8)) :=
        hBe ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
      rcases hp1 with hp | hp <;> rcases hq1 with hq | hq
      · exact absurd (hp.trans hq.symm) (ne_of_lt (w₁ e).1.hlt)
      · exact ⟨Equiv.refl Bool, fun c => by cases c <;> simp [GadgetWindow.elem, hs1, hs2, hp, hq]⟩
      · exact ⟨Equiv.swap false true, fun c => by
          cases c <;> simp [GadgetWindow.elem, hs1, hs2, hp, hq]⟩
      · exact absurd (hp.trans hq.symm) (ne_of_lt (w₁ e).1.hlt)
    · exfalso; have hc := congrArg Finset.card hBe
      simp [GadgetWindow.bobSet, hs1, hs2, Finset.card_pair (ne_of_lt (w₁ e).1.hlt)] at hc
    · exfalso; have hc := congrArg Finset.card hBe
      simp [GadgetWindow.bobSet, hs1, hs2, Finset.card_pair (ne_of_lt (w₂ e).1.hlt)] at hc
    · simp only [GadgetWindow.bobSet, hs1, hs2, Finset.singleton_inj] at hBe
      exact ⟨Equiv.refl Bool, fun c => by simp [GadgetWindow.elem, hs1, hs2, hBe]⟩
  choose σe hσe using hbij
  let eAll : (Fin G.numE → Bool) ≃ (Fin G.numE → Bool) :=
    { toFun := fun b e => σe e (b e)
      invFun := fun b e => (σe e).symm (b e)
      left_inv := fun b => funext fun e => (σe e).symm_apply_apply (b e)
      right_inv := fun b => funext fun e => (σe e).apply_symm_apply (b e) }
  unfold colAvg; congr 1
  refine Fintype.sum_equiv eAll _ _ fun b => ?_
  congr 2; funext e; exact hσe e (b e)

/-- Congruence of `rectWeight` for multi-windows with identical underlying `GadgetWindow`s. -/
theorem rectWeight_cast {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z₁ z₂ : Fin G.numE → Bool} (w₁ : MultiWindow G.numE z₁) (w₂ : MultiWindow G.numE z₂)
    (heq : ∀ e, (w₁ e).1 = (w₂ e).1) (t : Fin r) :
    rectWeight F w₁ t = rectWeight F w₂ t := by
  unfold rectWeight
  rw [rowAvg_eq_of_aliceSet_eq F w₁ w₂ (fun e => by rw [heq e]),
      colAvg_eq_of_bobSet_eq F w₁ w₂ (fun e => by rw [heq e])]

/-- **Exact Eulerian Invariance of `rectWeight` (`GJW16 Sec. 6.2 & Claim 5`):**
for `F̄ = smoothNonnegFactor F`, flipping a multi-window along ANY Eulerian edge set `E` preserves
`rectWeight F̄` identically. -/
theorem rectWeight_flipMultiWin_eulerian {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z)
    (E : Finset (Fin G.numE)) (hE : IsEulerian G (edgeIndicator E)) (t : Fin r) :
    rectWeight (smoothNonnegFactor F) (flipMultiWin E w) t =
      rectWeight (smoothNonnegFactor F) w t := by
  unfold rectWeight
  have hcol : colAvg (smoothNonnegFactor F) (flipMultiWin E w) t =
      colAvg (smoothNonnegFactor F) w t := by
    refine colAvg_eq_of_bobSet_eq _ _ _ (fun e => ?_) t
    dsimp only [flipMultiWin]; split_ifs with he
    · exact ((w e).1.aliceFlipW_sets).2
    · rfl
  have hrow : rowAvg (smoothNonnegFactor F) (flipMultiWin E w) t =
      rowAvg (smoothNonnegFactor F) w t := by
    have hbij : ∀ e : Fin G.numE, ∃ σe : Equiv.Perm Bool,
        ∀ c : Bool, ((flipMultiWin E w e).1.elem c).1 =
          if e ∈ E then aliceFlip ((w e).1.elem (σe c)).1 else ((w e).1.elem (σe c)).1 := fun e => by
      by_cases he : e ∈ E
      · simp only [flipMultiWin, he, ↓reduceDIte, ↓reduceIte]
        cases hs : (w e).1.shape
        · exact ⟨Equiv.refl Bool, fun c => by simp [GadgetWindow.aliceFlipW, GadgetWindow.elem, hs]⟩
        · dsimp only [GadgetWindow.aliceFlipW]; simp only [hs]; split_ifs
          · exact ⟨Equiv.refl Bool, fun c => by cases c <;> simp [GadgetWindow.elem, hs]⟩
          · exact ⟨Equiv.swap false true, fun c => by cases c <;> simp [GadgetWindow.elem, hs]⟩
      · simp only [flipMultiWin, he, ↓reduceDIte, ↓reduceIte]
        exact ⟨Equiv.refl Bool, fun _ => rfl⟩
    choose σe hσe using hbij
    let eAll : (Fin G.numE → Bool) ≃ (Fin G.numE → Bool) :=
      { toFun := fun a e => σe e (a e)
        invFun := fun a e => (σe e).symm (a e)
        left_inv := fun a => funext fun e => (σe e).symm_apply_apply (a e)
        right_inv := fun a => funext fun e => (σe e).apply_symm_apply (a e) }
    unfold rowAvg; congr 1
    refine Fintype.sum_equiv eAll _ _ fun a => ?_
    have hx : (fun e => (multiWinEval (flipMultiWin E w) a e).1) =
        flipAlice (edgeIndicator E) (fun e => (multiWinEval w (eAll a) e).1) := by
      funext e; simp only [multiWinEval, flipAlice, edgeIndicator, eAll]; rw [hσe e (a e)]
      by_cases he : e ∈ E
      · simp [he]
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp [he, h01]
    rw [hx]; exact smoothNonnegFactor_eulerian_inv F (edgeIndicator E) hE _ t
  rw [hrow, hcol]

/-- **Exact `2 × 2` Stretched-Grid Product Identity (`GJW16 Claim 9`):**
`rectWeight F (diagMultiWin B w) t * rectWeight F w t =
rectWeight F (upMultiWin B w) t * rectWeight F (leftMultiWin B w) t`. -/
theorem rectWeight_grid_prod_eq {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (w : MultiWindow G.numE z) (B : Finset (Fin G.numE)) (t : Fin r) :
    rectWeight F (diagMultiWin B w) t * rectWeight F w t =
      rectWeight F (upMultiWin B w) t * rectWeight F (leftMultiWin B w) t := by
  have hst : ∀ e, IsStretchedAndNand (z e) (directedDiag (w e).1) (directedUp (w e).1)
      (directedLeft (w e).1) (w e).1 := fun e =>
    directed_isStretchedAndNand (z e) (w e).1 ((mem_windowsOf _ _).mp (w e).2)
  have hA1 : rowAvg F (diagMultiWin B w) t = rowAvg F (upMultiWin B w) t := by
    refine rowAvg_eq_of_aliceSet_eq _ _ _ (fun e => ?_) t
    dsimp only [diagMultiWin, upMultiWin]; split_ifs
    · exact (hst e).2.2.2.2.2.2.2.1
    · rfl
  have hA2 : rowAvg F (leftMultiWin B w) t = rowAvg F w t := by
    refine rowAvg_eq_of_aliceSet_eq _ _ _ (fun e => ?_) t
    dsimp only [leftMultiWin]; split_ifs
    · exact (hst e).2.2.2.2.2.2.2.2.1
    · rfl
  have hB1 : colAvg F (diagMultiWin B w) t = colAvg F (leftMultiWin B w) t := by
    refine colAvg_eq_of_bobSet_eq _ _ _ (fun e => ?_) t
    dsimp only [diagMultiWin, leftMultiWin]; split_ifs
    · exact (hst e).2.2.2.2.2.2.2.2.2.1
    · rfl
  have hB2 : colAvg F (upMultiWin B w) t = colAvg F w t := by
    refine colAvg_eq_of_bobSet_eq _ _ _ (fun e => ?_) t
    dsimp only [upMultiWin]; split_ifs
    · exact (hst e).2.2.2.2.2.2.2.2.2.2.1
    · rfl
  unfold rectWeight; rw [hA1, hA2, hB1, hB2]; ring

/-- **Exact `1`-Violation Disjointness (`GJW16 Sec. 6.6`):**
if `z` has `1` violation and `B₁, B₂` are disjoint edge sets, then for every multi-window `w` of
`flipBoolSet (B₁ ∪ B₂) z` and every `t`,
`min (rectWeight F (diagMultiWin B₁ w) t) (rectWeight F (diagMultiWin B₂ w) t) = 0`. -/
theorem rectWeight_disjoint_of_one_viol {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (hz1 : (violSet G σ (boolToAssign z)).card = 1)
    {B₁ B₂ : Finset (Fin G.numE)} (hdisj : Disjoint B₁ B₂)
    (w : MultiWindow G.numE (flipBoolSet (B₁ ∪ B₂) z)) (t : Fin r) :
    min (rectWeight F (diagMultiWin B₁ w) t) (rectWeight F (diagMultiWin B₂ w) t) = 0 := by
  have hzero : rowAvg F (diagMultiWin B₁ w) t * colAvg F (diagMultiWin B₂ w) t = 0 := by
    unfold rowAvg colAvg
    have hprod :
        (((2 : ℝ) ^ G.numE)⁻¹ * ∑ a, F.u (vec8Equiv G.numE fun e =>
            (multiWinEval (diagMultiWin B₁ w) a e).1) t) *
        (((2 : ℝ) ^ G.numE)⁻¹ * ∑ b, F.v (vec8Equiv G.numE fun e =>
            (multiWinEval (diagMultiWin B₂ w) b e).2) t) =
        ((2 : ℝ) ^ G.numE)⁻¹ * (((2 : ℝ) ^ G.numE)⁻¹ *
          ∑ a : Fin G.numE → Bool, ∑ b : Fin G.numE → Bool,
            F.u (vec8Equiv G.numE fun e => (multiWinEval (diagMultiWin B₁ w) a e).1) t *
              F.v (vec8Equiv G.numE fun e => (multiWinEval (diagMultiWin B₂ w) b e).2) t) := by
      rw [← Finset.sum_mul_sum]; ring
    rw [hprod]
    have hterm0 : ∀ a b : Fin G.numE → Bool,
        F.u (vec8Equiv G.numE fun e => (multiWinEval (diagMultiWin B₁ w) a e).1) t *
          F.v (vec8Equiv G.numE fun e => (multiWinEval (diagMultiWin B₂ w) b e).2) t = 0 := by
      intro a b
      let x : Fin G.numE → Fin 8 := fun e => (multiWinEval (diagMultiWin B₁ w) a e).1
      let y : Fin G.numE → Fin 8 := fun e => (multiWinEval (diagMultiWin B₂ w) b e).2
      have hxy : evalGadgetVec x y = boolToAssign z := by
        funext e
        simp only [evalGadgetVec, boolToAssign, x, y, multiWinEval, diagMultiWin]
        have hwe := (mem_windowsOf _ _).mp (w e).2
        by_cases h1 : e ∈ B₁
        · have h2 : e ∉ B₂ := Finset.disjoint_left.mp hdisj h1
          have h12 : e ∈ B₁ ∪ B₂ := Finset.mem_union_left B₂ h1
          simp only [h1, h2, ↓reduceDIte]
          have hcp := directedDiag_cut_and_paste hwe
            ((directedDiag (w e).1).contains_iff_exists_bit _ |>.mpr ⟨a e, rfl⟩)
            ((w e).1.contains_iff_exists_bit _ |>.mpr ⟨b e, rfl⟩)
          have hgz : gjwGadget ((directedDiag (w e).1).elem (a e)).1 ((w e).1.elem (b e)).2 = z e := by
            unfold GadgetWindow.elem; rw [hcp.1]; simp [flipBoolSet, h12]
          rw [hgz]
        · by_cases h2 : e ∈ B₂
          · have h12 : e ∈ B₁ ∪ B₂ := Finset.mem_union_right B₁ h2
            simp only [h1, h2, ↓reduceDIte]
            have hcp := directedDiag_cut_and_paste hwe
              ((directedDiag (w e).1).contains_iff_exists_bit _ |>.mpr ⟨b e, rfl⟩)
              ((w e).1.contains_iff_exists_bit _ |>.mpr ⟨a e, rfl⟩)
            have hgz : gjwGadget ((w e).1.elem (a e)).1 ((directedDiag (w e).1).elem (b e)).2 = z e := by
              unfold GadgetWindow.elem; rw [hcp.2]; simp [flipBoolSet, h12]
            rw [hgz]
          · have h12 : e ∉ B₁ ∪ B₂ := by simp [h1, h2]
            simp only [h1, h2, ↓reduceDIte]
            have hAx : ((w e).1.elem (a e)).1 ∈ (w e).1.aliceSet :=
              (((w e).1.contains_iff_mem_prod _).mp
                (((w e).1.contains_iff_exists_bit _).mpr ⟨a e, rfl⟩)).1
            have hBy : ((w e).1.elem (b e)).2 ∈ (w e).1.bobSet :=
              (((w e).1.contains_iff_mem_prod _).mp
                (((w e).1.contains_iff_exists_bit _).mpr ⟨b e, rfl⟩)).2
            obtain ⟨bit, hbit⟩ := ((w e).1.contains_iff_exists_bit
                (((w e).1.elem (a e)).1, ((w e).1.elem (b e)).2)).mp
              (((w e).1.contains_iff_mem_prod _).mpr ⟨hAx, hBy⟩)
            have hgz : gjwGadget ((w e).1.elem (a e)).1 ((w e).1.elem (b e)).2 = z e := by
              rw [← congrArg Prod.fst hbit, ← congrArg Prod.snd hbit]
              simpa [flipBoolSet, h12] using GadgetWindow.gadget_eq_of_isWindowOf hwe bit
            rw [hgz]
      have hM0 : tseitinGadgetSlack G σ (vec8Equiv G.numE x) (vec8Equiv G.numE y) = 0 := by
        unfold tseitinGadgetSlack; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hxy, hz1]; simp
      have hsum0 : ∑ t' : Fin r, F.u (vec8Equiv G.numE x) t' * F.v (vec8Equiv G.numE y) t' = 0 := by
        rw [← F.factor, hM0]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun t' _ =>
        mul_nonneg (F.u_nonneg _ t') (F.v_nonneg _ t')).mp hsum0 t (Finset.mem_univ t)
    simp [hterm0]
  have hprod0 : rectWeight F (diagMultiWin B₁ w) t * rectWeight F (diagMultiWin B₂ w) t = 0 := by
    unfold rectWeight
    calc (rowAvg F (diagMultiWin B₁ w) t * colAvg F (diagMultiWin B₁ w) t) *
            (rowAvg F (diagMultiWin B₂ w) t * colAvg F (diagMultiWin B₂ w) t)
        = (rowAvg F (diagMultiWin B₁ w) t * colAvg F (diagMultiWin B₂ w) t) *
            (colAvg F (diagMultiWin B₁ w) t * rowAvg F (diagMultiWin B₂ w) t) := by ring
      _ = 0 := by rw [hzero, zero_mul]
  rcases mul_eq_zero.mp hprod0 with h1 | h2
  · rw [h1, min_eq_left (rectWeight_nonneg F _ t)]
  · rw [h2, min_eq_right (rectWeight_nonneg F _ t)]

/-- Channel `threeViolChannel F z` on `3`-violation inputs `z` (`t ↦ (u x t * v y t) / 2`). -/
noncomputable def threeViolChannel {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (hr : 1 ≤ r) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    (z : Fin G.numE → Bool) (hz3 : (violSet G σ (boolToAssign z)).card = 3)
    (u : Fin G.numE → Fin 8 × Fin 8) : FinDist (Fin r) :=
  if h : evalGadgetVec (fun e => (u e).1) (fun e => (u e).2) = boolToAssign z then
    { prob := fun t => (F.u (vec8Equiv G.numE fun e => (u e).1) t *
        F.v (vec8Equiv G.numE fun e => (u e).2) t) / 2
      nonneg := fun t => div_nonneg (mul_nonneg (F.u_nonneg _ t) (F.v_nonneg _ t)) (by norm_num)
      sum_one := by
        rw [← Finset.sum_div, ← F.factor]; unfold tseitinGadgetSlack
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, h, hz3]; norm_num }
  else FinDist.uniform Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- On every window `w : MultiWindow G.numE z` of a `3`-violation `z`, `winDist (threeViolChannel ...)`
equals `(1 / 2) * rectWeight F w`. -/
theorem winDist_threeViolChannel_prob {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (hr : 1 ≤ r) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (hz3 : (violSet G σ (boolToAssign z)).card = 3)
    (w : MultiWindow G.numE z) (t : Fin r) :
    (winDist (threeViolChannel hr F z hz3) w).prob t = rectWeight F w t / 2 := by
  rw [rectWeight_eq_avg_prod]; unfold winDist avgDist; dsimp only
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast
  have hterm : ∀ a : Fin G.numE → Bool,
      (threeViolChannel hr F z hz3 (multiWinEval w a)).prob t =
      (F.u (vec8Equiv G.numE fun e => (multiWinEval w a e).1) t *
        F.v (vec8Equiv G.numE fun e => (multiWinEval w a e).2) t) / 2 := fun a => by
    have hev : evalGadgetVec (fun e => (multiWinEval w a e).1)
        (fun e => (multiWinEval w a e).2) = boolToAssign z := by
      funext e; simp only [evalGadgetVec, boolToAssign, multiWinEval]
      rw [GadgetWindow.gadget_eq_of_isWindowOf ((mem_windowsOf _ _).mp (w e).2) (a e)]
    simp only [threeViolChannel, hev, ↓reduceDIte]
  simp_rw [hterm, ← Finset.sum_div]; ring

/-- Overlap functional `overlap F w₁ w₂ = ∑_t min (rectWeight F w₁ t) (rectWeight F w₂ t)`. -/
noncomputable def overlap {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z₁ z₂ : Fin G.numE → Bool} (w₁ : MultiWindow G.numE z₁) (w₂ : MultiWindow G.numE z₂) : ℝ :=
  ∑ t : Fin r, min (rectWeight F w₁ t) (rectWeight F w₂ t)

/-- Overflow functional `overflow F w₁ w₂ = ∑_t max (rectWeight F w₁ t - rectWeight F w₂ t) 0`. -/
noncomputable def overflow {G : UrqGraph} {σ : VertexCharge G.numV} {r : ℕ}
    (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z₁ z₂ : Fin G.numE → Bool} (w₁ : MultiWindow G.numE z₁) (w₂ : MultiWindow G.numE z₂) : ℝ :=
  ∑ t : Fin r, max (rectWeight F w₁ t - rectWeight F w₂ t) 0

/-- **Non-Asymptotic `1-vs-3` Lemma (`one_vs_three_expectation_lb`, `GJW16 Sec. 6.6`):**
for any `k ≥ 2`, `1`-violation `z`, and `k` pairwise-disjoint edge sets `B` each yielding a
`3`-violation `z^{B_i}`, the average overlap over distinct `i ≠ j` and all `w : MultiWindow z` is
at most `3072 * √(2 * log2 r / (k - 1))`. -/
theorem one_vs_three_expectation_lb {G : UrqGraph} {σ : VertexCharge G.numV} {r k : ℕ}
    (hr : 1 ≤ r) (hk : 2 ≤ k) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (hz1 : (violSet G σ (boolToAssign z)).card = 1)
    (B : Fin k → Finset (Fin G.numE))
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j))
    (h3 : ∀ i : Fin k, (violSet G σ (boolToAssign (flipBoolSet (B i) z))).card = 3) :
    ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
            overlap F (flipMultiWin (B i) w) (flipMultiWin (B j) w) ≤
      3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  let C (i : Fin k) := threeViolChannel hr F (flipBoolSet (B i) z) (h3 i)
  have hpair : ∀ (i j : Fin k), j ≠ i →
      ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
        overlap F (flipMultiWin (B i) w) (flipMultiWin (B j) w) ≤
      4 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B i) z),
            tvDist (winDist (C i) w') (partialAvgDist (C i) (B j) w')) +
      4 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B j) z),
            tvDist (winDist (C j) w') (partialAvgDist (C j) (B i) w')) := by
    intro i j hji
    have hdij : Disjoint (B i) (B j) := hdisj i j (Ne.symm hji)
    let z12 := flipBoolSet (B i ∪ B j) z
    have hflip_i : flipBoolSet (B j) z12 = flipBoolSet (B i) z := by
      rw [flipBoolSet_symmDiff]; congr 1; ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
      by_cases hi : e ∈ B i <;> by_cases hj : e ∈ B j
      · exact absurd hj (Finset.disjoint_left.mp hdij hi)
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    have hflip_j : flipBoolSet (B i) z12 = flipBoolSet (B j) z := by
      rw [flipBoolSet_symmDiff]; congr 1; ext e; simp only [Finset.mem_symmDiff, Finset.mem_union]
      by_cases hi : e ∈ B i <;> by_cases hj : e ∈ B j
      · exact absurd hj (Finset.disjoint_left.mp hdij hi)
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    let castI : MultiWindow G.numE (flipBoolSet (B j) z12) →
        MultiWindow G.numE (flipBoolSet (B i) z) :=
      fun w e => ⟨(w e).1, by rw [← hflip_i]; exact (w e).2⟩
    let castJ : MultiWindow G.numE (flipBoolSet (B i) z12) →
        MultiWindow G.numE (flipBoolSet (B j) z) :=
      fun w e => ⟨(w e).1, by rw [← hflip_j]; exact (w e).2⟩
    have hrew_sum :
        (∑ w : MultiWindow G.numE z, overlap F (flipMultiWin (B i) w) (flipMultiWin (B j) w)) =
        ∑ w₀ : MultiWindow G.numE z12,
          overlap F (castI (flipMultiWin (B j) w₀)) (castJ (flipMultiWin (B i) w₀)) := by
      refine Fintype.sum_bijective _ (multiWin_flips_bijective (z := z) (B i ∪ B j)).1 _ _ fun w => ?_
      have h1 : flipMultiWin (B i) w = castI (flipMultiWin (B j) (flipMultiWin (B i ∪ B j) w)) := by
        funext e; apply Subtype.ext
        by_cases hi : e ∈ B i
        · have hj : e ∉ B j := Finset.disjoint_left.mp hdij hi
          simp [castI, flipMultiWin, hi, hj, Finset.mem_union_left _ hi]
        · by_cases hj : e ∈ B j
          · simp [castI, flipMultiWin, hi, hj, Finset.mem_union_right _ hj]
          · simp [castI, flipMultiWin, hi, hj]
      have h2 : flipMultiWin (B j) w = castJ (flipMultiWin (B i) (flipMultiWin (B i ∪ B j) w)) := by
        funext e; apply Subtype.ext
        by_cases hj : e ∈ B j
        · have hi : e ∉ B i := Finset.disjoint_right.mp hdij hj
          simp [castJ, flipMultiWin, hi, hj, Finset.mem_union_right _ hj]
        · by_cases hi : e ∈ B i
          · simp [castJ, flipMultiWin, hi, hj, Finset.mem_union_left _ hi]
          · simp [castJ, flipMultiWin, hi, hj]
      rw [h1, h2]
    rw [hrew_sum]
    have hpt : ∀ w₀ : MultiWindow G.numE z12,
        overlap F (castI (flipMultiWin (B j) w₀)) (castJ (flipMultiWin (B i) w₀)) ≤
        2 * (tvDist (winDist (C i) (castI (flipMultiWin (B j) w₀)))
              (partialAvgDist (C i) (B j) (castI (flipMultiWin (B j) w₀))) +
             tvDist (winDist (C i) (castI (diagMultiWin (B j) w₀)))
              (partialAvgDist (C i) (B j) (castI (diagMultiWin (B j) w₀))) +
             tvDist (winDist (C j) (castJ (flipMultiWin (B i) w₀)))
              (partialAvgDist (C j) (B i) (castJ (flipMultiWin (B i) w₀))) +
             tvDist (winDist (C j) (castJ (diagMultiWin (B i) w₀)))
              (partialAvgDist (C j) (B i) (castJ (diagMultiWin (B i) w₀)))) := by
      intro w₀
      let wfI := castI (flipMultiWin (B j) w₀)
      let wdI := castI (diagMultiWin (B j) w₀)
      let wfJ := castJ (flipMultiWin (B i) w₀)
      let wdJ := castJ (diagMultiWin (B i) w₀)
      have hpartI : partialAvgDist (C i) (B j) wfI = partialAvgDist (C i) (B j) wdI :=
        partialAvgDist_congr_outside (C i) (B j) fun e he => by
          apply Subtype.ext; simp [wfI, wdI, castI, flipMultiWin, diagMultiWin, he]
      have hpartJ : partialAvgDist (C j) (B i) wfJ = partialAvgDist (C j) (B i) wdJ :=
        partialAvgDist_congr_outside (C j) (B i) fun e he => by
          apply Subtype.ext; simp [wfJ, wdJ, castJ, flipMultiWin, diagMultiWin, he]
      have hdisj_tv : tvDist (winDist (C i) wdI) (winDist (C j) wdJ) = 1 := by
        rw [tvDist_eq_one_sub_sum_min]
        have hmin0 : ∀ t : Fin r,
            min ((winDist (C i) wdI).prob t) ((winDist (C j) wdJ).prob t) = 0 := fun t => by
          rw [winDist_threeViolChannel_prob, winDist_threeViolChannel_prob,
            rectWeight_cast F wdI (diagMultiWin (B j) w₀) (fun _ => rfl),
            rectWeight_cast F wdJ (diagMultiWin (B i) w₀) (fun _ => rfl)]
          have hzero := rectWeight_disjoint_of_one_viol F hz1 hdij w₀ t
          rw [min_comm] at hzero
          have hdiv : min (rectWeight F (diagMultiWin (B j) w₀) t / 2)
              (rectWeight F (diagMultiWin (B i) w₀) t / 2) =
              min (rectWeight F (diagMultiWin (B j) w₀) t)
                (rectWeight F (diagMultiWin (B i) w₀) t) / 2 := by
            rcases le_total (rectWeight F (diagMultiWin (B j) w₀) t)
              (rectWeight F (diagMultiWin (B i) w₀) t) with hle | hle
            · rw [min_eq_left hle, min_eq_left (by linarith)]
            · rw [min_eq_right hle, min_eq_right (by linarith)]
          rw [hdiv, hzero, zero_div]
        simp [hmin0]
      have hov_eq : overlap F wfI wfJ = 2 * (1 - tvDist (winDist (C i) wfI) (winDist (C j) wfJ)) := by
        rw [tvDist_eq_one_sub_sum_min, sub_sub_cancel]; unfold overlap; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [winDist_threeViolChannel_prob, winDist_threeViolChannel_prob]
        rcases le_total (rectWeight F wfI t) (rectWeight F wfJ t) with hle | hle
        · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
        · rw [min_eq_right hle, min_eq_right (by linarith)]; ring
      have htri1 : tvDist (winDist (C i) wdI) (winDist (C i) wfI) ≤
          tvDist (winDist (C i) wfI) (partialAvgDist (C i) (B j) wfI) +
          tvDist (winDist (C i) wdI) (partialAvgDist (C i) (B j) wdI) := by
        rw [← hpartI, tvDist_symm (winDist (C i) wfI) (partialAvgDist (C i) (B j) wfI), add_comm]
        exact tvDist_triangle (winDist (C i) wdI) (partialAvgDist (C i) (B j) wfI) (winDist (C i) wfI)
      have htri2 : tvDist (winDist (C j) wfJ) (winDist (C j) wdJ) ≤
          tvDist (winDist (C j) wfJ) (partialAvgDist (C j) (B i) wfJ) +
          tvDist (winDist (C j) wdJ) (partialAvgDist (C j) (B i) wdJ) := by
        rw [← hpartJ, tvDist_symm (winDist (C j) wdJ) (partialAvgDist (C j) (B i) wfJ)]
        exact tvDist_triangle (winDist (C j) wfJ) (partialAvgDist (C j) (B i) wfJ) (winDist (C j) wdJ)
      have htri_all : tvDist (winDist (C i) wdI) (winDist (C j) wdJ) ≤
          tvDist (winDist (C i) wdI) (winDist (C i) wfI) +
          tvDist (winDist (C i) wfI) (winDist (C j) wfJ) +
          tvDist (winDist (C j) wfJ) (winDist (C j) wdJ) := by
        linarith [tvDist_triangle (winDist (C i) wdI) (winDist (C i) wfI) (winDist (C j) wfJ),
          tvDist_triangle (winDist (C i) wdI) (winDist (C j) wfJ) (winDist (C j) wdJ)]
      rw [hov_eq]; linarith
    have hcastI_bij : Function.Bijective castI :=
      ⟨fun _ _ h => funext fun e => Subtype.ext (by
          have he := congrArg Subtype.val (congrFun h e); exact he),
        fun w => ⟨fun e => ⟨(w e).1, by rw [hflip_i]; exact (w e).2⟩, rfl⟩⟩
    have hcastJ_bij : Function.Bijective castJ :=
      ⟨fun _ _ h => funext fun e => Subtype.ext (by
          have he := congrArg Subtype.val (congrFun h e); exact he),
        fun w => ⟨fun e => ⟨(w e).1, by rw [hflip_j]; exact (w e).2⟩, rfl⟩⟩
    have h1 := Fintype.sum_bijective (castI ∘ flipMultiWin (B j))
      (hcastI_bij.comp (multiWin_flips_bijective (B j)).1)
      (fun w₀ => tvDist (winDist (C i) (castI (flipMultiWin (B j) w₀)))
        (partialAvgDist (C i) (B j) (castI (flipMultiWin (B j) w₀))))
      (fun w' => tvDist (winDist (C i) w') (partialAvgDist (C i) (B j) w')) (fun _ => rfl)
    have h2 := Fintype.sum_bijective (castI ∘ diagMultiWin (B j))
      (hcastI_bij.comp (multiWin_flips_bijective (B j)).2.1)
      (fun w₀ => tvDist (winDist (C i) (castI (diagMultiWin (B j) w₀)))
        (partialAvgDist (C i) (B j) (castI (diagMultiWin (B j) w₀))))
      (fun w' => tvDist (winDist (C i) w') (partialAvgDist (C i) (B j) w')) (fun _ => rfl)
    have h3' := Fintype.sum_bijective (castJ ∘ flipMultiWin (B i))
      (hcastJ_bij.comp (multiWin_flips_bijective (B i)).1)
      (fun w₀ => tvDist (winDist (C j) (castJ (flipMultiWin (B i) w₀)))
        (partialAvgDist (C j) (B i) (castJ (flipMultiWin (B i) w₀))))
      (fun w' => tvDist (winDist (C j) w') (partialAvgDist (C j) (B i) w')) (fun _ => rfl)
    have h4 := Fintype.sum_bijective (castJ ∘ diagMultiWin (B i))
      (hcastJ_bij.comp (multiWin_flips_bijective (B i)).2.1)
      (fun w₀ => tvDist (winDist (C j) (castJ (diagMultiWin (B i) w₀)))
        (partialAvgDist (C j) (B i) (castJ (diagMultiWin (B i) w₀))))
      (fun w' => tvDist (winDist (C j) w') (partialAvgDist (C j) (B i) w')) (fun _ => rfl)
    calc ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w₀ : MultiWindow G.numE z12,
            overlap F (castI (flipMultiWin (B j) w₀)) (castJ (flipMultiWin (B i) w₀))
        ≤ ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w₀ : MultiWindow G.numE z12,
            2 * (tvDist (winDist (C i) (castI (flipMultiWin (B j) w₀)))
                  (partialAvgDist (C i) (B j) (castI (flipMultiWin (B j) w₀))) +
                 tvDist (winDist (C i) (castI (diagMultiWin (B j) w₀)))
                  (partialAvgDist (C i) (B j) (castI (diagMultiWin (B j) w₀))) +
                 tvDist (winDist (C j) (castJ (flipMultiWin (B i) w₀)))
                  (partialAvgDist (C j) (B i) (castJ (flipMultiWin (B i) w₀))) +
                 tvDist (winDist (C j) (castJ (diagMultiWin (B i) w₀)))
                  (partialAvgDist (C j) (B i) (castJ (diagMultiWin (B i) w₀)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₀ _ => hpt w₀) (by positivity)
      _ = 4 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B i) z),
              tvDist (winDist (C i) w') (partialAvgDist (C i) (B j) w')) +
          4 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B j) z),
              tvDist (winDist (C j) w') (partialAvgDist (C j) (B i) w')) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, h1, h2, h3', h4]; ring
  let T (i j : Fin k) : ℝ :=
    ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B i) z),
      tvDist (winDist (C i) w') (partialAvgDist (C i) (B j) w')
  let I (i j : Fin k) : ℝ :=
    ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B i) z),
      blockMI (fun a => C i (multiWinEval w' a)) (B j)
  have hI_nn : ∀ i j : Fin k, 0 ≤ I i j := fun i j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w' _ => by
      rw [blockMI_eq_mutualInfo]; exact mutualInfo_nonneg _ _ _)
  have hsum_I : ∀ i : Fin k, ∑ j ∈ Finset.univ.erase i, I i j ≤ log2 (r : ℝ) := fun i => by
    unfold I; rw [← Finset.mul_sum, Finset.sum_comm]
    have hperW : ∀ w' : MultiWindow G.numE (flipBoolSet (B i) z),
        ∑ j ∈ Finset.univ.erase i, blockMI (fun a => C i (multiWinEval w' a)) (B j) ≤
          log2 (r : ℝ) := fun w' => by
      let eEr : Fin (k - 1) ≃ {j : Fin k // j ∈ Finset.univ.erase i} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin])).symm
      have hrew : (∑ j ∈ Finset.univ.erase i, blockMI (fun a => C i (multiWinEval w' a)) (B j)) =
          ∑ h : Fin (k - 1), blockMI (fun a => C i (multiWinEval w' a)) (B (eEr h).1) := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
        exact (Fintype.sum_equiv eEr _ _ fun _ => rfl).symm
      rw [hrew]
      exact direct_sum_disjoint_blocks hr _ (fun h => B (eEr h).1) fun h₁ h₂ hne =>
        hdisj _ _ fun heq => hne (eEr.injective (Subtype.ext heq))
    calc ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w' : MultiWindow G.numE (flipBoolSet (B i) z),
            ∑ j ∈ Finset.univ.erase i, blockMI (fun a => C i (multiWinEval w' a)) (B j)
        ≤ ((96 : ℝ) ^ G.numE)⁻¹ * ∑ _w' : MultiWindow G.numE (flipBoolSet (B i) z), log2 (r : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w' _ => hperW w') (by positivity)
      _ = log2 (r : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_multiWindow, nsmul_eq_mul]
          push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  let pairs := Finset.univ.filter fun p : Fin k × Fin k => p.2 ≠ p.1
  have hpairs_card : pairs.card = k * (k - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h2 : ∀ i : Fin k, (∑ j : Fin k, if j ≠ i then 1 else 0) = k - 1 := fun i => by
      rw [← Finset.card_filter]
      have : (Finset.univ.filter fun j : Fin k => j ≠ i) = Finset.univ.erase i := by ext j; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [h2]; simp
  have hsymm : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T j i) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T i j := by
    have hL : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T j i) =
        ∑ i : Fin k, ∑ j : Fin k, if j ≠ i then T j i else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
    have hR : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T i j) =
        ∑ i : Fin k, ∑ j : Fin k, if j ≠ i then T i j else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hpairs_sum : ∀ f : Fin k → Fin k → ℝ,
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ p : {p : Fin k × Fin k // p ∈ pairs}, f p.1.1 p.1.2 := fun f => by
    rw [Finset.sum_coe_sort pairs (fun p => f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hpairs_pos : 0 < pairs.card := by rw [hpairs_card]; exact Nat.mul_pos (by omega) (by omega)
  have : Nonempty {p : Fin k × Fin k // p ∈ pairs} :=
    ⟨⟨Classical.choose (Finset.card_pos.mp hpairs_pos),
      Classical.choose_spec (Finset.card_pos.mp hpairs_pos)⟩⟩
  have hcard_coe : Fintype.card {p : Fin k × Fin k // p ∈ pairs} = k * (k - 1) := by
    rw [Fintype.card_coe, hpairs_card]
  have havg_I :
      ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ p : {p : Fin k × Fin k // p ∈ pairs}, (2 * I p.1.1 p.1.2) ≤
      2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    rw [← Finset.mul_sum, ← hpairs_sum]
    have htot : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, I i j ≤ (k : ℝ) * log2 (r : ℝ) :=
      le_trans (Finset.sum_le_sum fun i _ => hsum_I i) (by simp)
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm1pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left (show 2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, I i j ≤
        2 * ((k : ℝ) * log2 (r : ℝ)) by linarith)
      (by positivity : (0 : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ)⁻¹)
    have hsimp : ((k * (k - 1) : ℕ) : ℝ)⁻¹ * (2 * ((k : ℝ) * log2 (r : ℝ))) =
        2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hkpos, ne_of_gt hkm1pos]
    linarith
  have hsum_T : ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T i j ≤
      384 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
    calc ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T i j
        = ((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ p : {p : Fin k × Fin k // p ∈ pairs}, T p.1.1 p.1.2 := by
          rw [hpairs_sum]
      _ ≤ ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
            ∑ p : {p : Fin k × Fin k // p ∈ pairs}, 384 * Real.sqrt (2 * I p.1.1 p.1.2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ => homogeneity_block_expectation (C p.1.1) (B p.1.2))
            (by positivity)
      _ = 384 * (((k * (k - 1) : ℕ) : ℝ)⁻¹ *
            ∑ p : {p : Fin k × Fin k // p ∈ pairs}, Real.sqrt (2 * I p.1.1 p.1.2)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 384 * Real.sqrt (((k * (k - 1) : ℕ) : ℝ)⁻¹ *
            ∑ p : {p : Fin k × Fin k // p ∈ pairs}, (2 * I p.1.1 p.1.2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have h := avg_sqrt_le_sqrt_avg (ι := {p : Fin k × Fin k // p ∈ pairs})
            (f := fun p => 2 * I p.1.1 p.1.2) (fun p => by linarith [hI_nn p.1.1 p.1.2])
          simpa [hcard_coe] using h
      _ ≤ 384 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt havg_I) (by norm_num)
  calc ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
              overlap F (flipMultiWin (B i) w) (flipMultiWin (B j) w)
      ≤ ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (4 * T i j + 4 * T j i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_erase.mp hj).1) (by positivity)
    _ = 8 * (((k * (k - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, T i j) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsymm]; ring
    _ ≤ 3072 * Real.sqrt (2 * log2 (r : ℝ) / ((k - 1 : ℕ) : ℝ)) := by linarith

/-- **Repaired All-`k ≥ 3` Non-Asymptotic `3-vs-7` Lemma (`three_vs_seven_expectation_lb`,
`GJW16 Sec. 6.7`):**
for EVERY `k ≥ 3` (using floor `m' = (k - 1) / 2 ≥ 1` so `k - 1` need not be even), any
`3`-violation `z`, and `k - 1` pairwise-disjoint edge sets `B`, the average overflow of `w` onto
`flipMultiWin (B i ∪ B j) w` over distinct `i ≠ j` and all `w : MultiWindow z` is at most
`9216 * √(2 * log2 r / ((k - 1) / 2))`. -/
theorem three_vs_seven_expectation_lb {G : UrqGraph} {σ : VertexCharge G.numV} {r k : ℕ}
    (hr : 1 ≤ r) (hk : 3 ≤ k) (F : NonnegMatFactor (tseitinGadgetSlack G σ) r)
    {z : Fin G.numE → Bool} (hz3 : (violSet G σ (boolToAssign z)).card = 3)
    (B : Fin (k - 1) → Finset (Fin G.numE))
    (hdisj : ∀ i j : Fin (k - 1), i ≠ j → Disjoint (B i) (B j)) :
    (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
          ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
            overflow F w (flipMultiWin (B i ∪ B j) w) ≤
      9216 * Real.sqrt (2 * log2 (r : ℝ) / (((k - 1) / 2 : ℕ) : ℝ)) := by
  let C := threeViolChannel hr F z hz3
  have hsingle : ∀ S : Finset (Fin G.numE),
      ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z, overflow F w (flipMultiWin S w) ≤
      24 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
        tvDist (winDist C w) (partialAvgDist C S w)) := by
    intro S
    have hflip_invol : flipBoolSet S (flipBoolSet S z) = z := by
      rw [flipBoolSet_symmDiff, symmDiff_self]; funext e; simp [flipBoolSet]
    let castBack : MultiWindow G.numE (flipBoolSet S (flipBoolSet S z)) → MultiWindow G.numE z :=
      fun w e => ⟨(w e).1, congrFun hflip_invol e ▸ (w e).2⟩
    have hcast_bij : Function.Bijective castBack :=
      ⟨fun _ _ h => funext fun e => Subtype.ext (by
          have he := congrArg Subtype.val (congrFun h e); exact he),
        fun w => ⟨fun e => ⟨(w e).1, by rw [hflip_invol]; exact (w e).2⟩, rfl⟩⟩
    have hpt : ∀ w : MultiWindow G.numE z,
        overflow F w (flipMultiWin S w) ≤
        4 * tvDist (winDist C w) (partialAvgDist C S w) +
        12 * tvDist (winDist C (castBack (diagMultiWin S (flipMultiWin S w))))
          (partialAvgDist C S (castBack (diagMultiWin S (flipMultiWin S w)))) +
        4 * tvDist (winDist C (castBack (upMultiWin S (flipMultiWin S w))))
          (partialAvgDist C S (castBack (upMultiWin S (flipMultiWin S w)))) +
        4 * tvDist (winDist C (castBack (leftMultiWin S (flipMultiWin S w))))
          (partialAvgDist C S (castBack (leftMultiWin S (flipMultiWin S w)))) := by
      intro w
      let w' := flipMultiWin S w
      let w00 := castBack (diagMultiWin S w')
      let w01 := castBack (upMultiWin S w')
      let w10 := castBack (leftMultiWin S w')
      let P : FinDist (Fin r) := partialAvgDist C S w
      have hP00 : partialAvgDist C S w00 = P := partialAvgDist_congr_outside C S fun e he => by
        apply Subtype.ext; simp [w00, w', castBack, diagMultiWin, flipMultiWin, he]
      have hP01 : partialAvgDist C S w01 = P := partialAvgDist_congr_outside C S fun e he => by
        apply Subtype.ext; simp [w01, w', castBack, upMultiWin, flipMultiWin, he]
      have hP10 : partialAvgDist C S w10 = P := partialAvgDist_congr_outside C S fun e he => by
        apply Subtype.ext; simp [w10, w', castBack, leftMultiWin, flipMultiWin, he]
      have hgrid : ∀ t : Fin r,
          rectWeight F w00 t * rectWeight F w' t = rectWeight F w01 t * rectWeight F w10 t := fun t => by
        rw [rectWeight_cast F w00 (diagMultiWin S w') (fun _ => rfl),
            rectWeight_cast F w01 (upMultiWin S w') (fun _ => rfl),
            rectWeight_cast F w10 (leftMultiWin S w') (fun _ => rfl)]
        exact rectWeight_grid_prod_eq F w' S t
      have hterm : ∀ t : Fin r,
          max (rectWeight F w t - rectWeight F w' t) 0 ≤
          |rectWeight F w t - 2 * P.prob t| +
          3 * |2 * P.prob t - rectWeight F w00 t| +
          |2 * P.prob t - rectWeight F w01 t| +
          |2 * P.prob t - rectWeight F w10 t| := fun t => by
        have hclaim9 := claim9_pointwise_algebra (rectWeight_nonneg F w00 t)
          (rectWeight_nonneg F w01 t) (rectWeight_nonneg F w10 t) (rectWeight_nonneg F w' t)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (P.nonneg t)) (hgrid t)
        have htri_max : max (rectWeight F w t - rectWeight F w' t) 0 ≤
            max (2 * P.prob t - rectWeight F w' t) 0 + |rectWeight F w t - 2 * P.prob t| := by
          refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
          linarith [le_abs_self (rectWeight F w t - 2 * P.prob t),
            le_max_left (2 * P.prob t - rectWeight F w' t) 0]
        have hab1 : |rectWeight F w00 t - rectWeight F w01 t| ≤
            |2 * P.prob t - rectWeight F w00 t| + |2 * P.prob t - rectWeight F w01 t| := by
          rw [abs_sub_comm (2 * P.prob t) (rectWeight F w00 t)]; exact abs_sub_le _ _ _
        have hab2 : |rectWeight F w00 t - rectWeight F w10 t| ≤
            |2 * P.prob t - rectWeight F w00 t| + |2 * P.prob t - rectWeight F w10 t| := by
          rw [abs_sub_comm (2 * P.prob t) (rectWeight F w00 t)]; exact abs_sub_le _ _ _
        linarith
      have h4tv : ∀ u : MultiWindow G.numE z,
          ∑ t : Fin r, |rectWeight F u t - 2 * P.prob t| = 4 * tvDist (winDist C u) P := fun u => by
        simpa using sum_abs_sub_eq_four_alpha_tvDist (c := (1 : ℝ)) (by norm_num)
          (fun t => rectWeight F u t) (fun t => 2 * P.prob t) (winDist C u) P
          (fun t => by rw [winDist_threeViolChannel_prob]; ring) (fun _ => by ring)
      have h4tv' : ∀ u : MultiWindow G.numE z,
          ∑ t : Fin r, |2 * P.prob t - rectWeight F u t| = 4 * tvDist (winDist C u) P := fun u => by
        have hsym : ∀ t, |2 * P.prob t - rectWeight F u t| = |rectWeight F u t - 2 * P.prob t| :=
          fun _ => abs_sub_comm _ _
        simp_rw [hsym]; exact h4tv u
      unfold overflow
      calc ∑ t : Fin r, max (rectWeight F w t - rectWeight F w' t) 0
          ≤ ∑ t : Fin r, (|rectWeight F w t - 2 * P.prob t| +
              3 * |2 * P.prob t - rectWeight F w00 t| +
              |2 * P.prob t - rectWeight F w01 t| +
              |2 * P.prob t - rectWeight F w10 t|) := Finset.sum_le_sum fun t _ => hterm t
        _ = (∑ t, |rectWeight F w t - 2 * P.prob t|) +
            3 * (∑ t, |2 * P.prob t - rectWeight F w00 t|) +
            (∑ t, |2 * P.prob t - rectWeight F w01 t|) +
            (∑ t, |2 * P.prob t - rectWeight F w10 t|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 4 * tvDist (winDist C w) P + 12 * tvDist (winDist C w00) P +
            4 * tvDist (winDist C w01) P + 4 * tvDist (winDist C w10) P := by
            rw [h4tv w, h4tv' w00, h4tv' w01, h4tv' w10]; ring
        _ = 4 * tvDist (winDist C w) P +
            12 * tvDist (winDist C w00) (partialAvgDist C S w00) +
            4 * tvDist (winDist C w01) (partialAvgDist C S w01) +
            4 * tvDist (winDist C w10) (partialAvgDist C S w10) := by
            rw [hP00, hP01, hP10]
    have h00 := Fintype.sum_bijective (castBack ∘ diagMultiWin S ∘ flipMultiWin S)
      (hcast_bij.comp ((multiWin_flips_bijective S).2.1.comp (multiWin_flips_bijective S).1))
      (fun w => tvDist (winDist C (castBack (diagMultiWin S (flipMultiWin S w))))
        (partialAvgDist C S (castBack (diagMultiWin S (flipMultiWin S w)))))
      (fun w => tvDist (winDist C w) (partialAvgDist C S w)) (fun _ => rfl)
    have h01 := Fintype.sum_bijective (castBack ∘ upMultiWin S ∘ flipMultiWin S)
      (hcast_bij.comp ((multiWin_flips_bijective S).2.2.1.comp (multiWin_flips_bijective S).1))
      (fun w => tvDist (winDist C (castBack (upMultiWin S (flipMultiWin S w))))
        (partialAvgDist C S (castBack (upMultiWin S (flipMultiWin S w)))))
      (fun w => tvDist (winDist C w) (partialAvgDist C S w)) (fun _ => rfl)
    have h10 := Fintype.sum_bijective (castBack ∘ leftMultiWin S ∘ flipMultiWin S)
      (hcast_bij.comp ((multiWin_flips_bijective S).2.2.2.comp (multiWin_flips_bijective S).1))
      (fun w => tvDist (winDist C (castBack (leftMultiWin S (flipMultiWin S w))))
        (partialAvgDist C S (castBack (leftMultiWin S (flipMultiWin S w)))))
      (fun w => tvDist (winDist C w) (partialAvgDist C S w)) (fun _ => rfl)
    calc ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z, overflow F w (flipMultiWin S w)
        ≤ ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
            (4 * tvDist (winDist C w) (partialAvgDist C S w) +
             12 * tvDist (winDist C (castBack (diagMultiWin S (flipMultiWin S w))))
               (partialAvgDist C S (castBack (diagMultiWin S (flipMultiWin S w)))) +
             4 * tvDist (winDist C (castBack (upMultiWin S (flipMultiWin S w))))
               (partialAvgDist C S (castBack (upMultiWin S (flipMultiWin S w)))) +
             4 * tvDist (winDist C (castBack (leftMultiWin S (flipMultiWin S w))))
               (partialAvgDist C S (castBack (leftMultiWin S (flipMultiWin S w))))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt w) (by positivity)
      _ = 24 * (((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
            tvDist (winDist C w) (partialAvgDist C S w)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, h00, h01, h10]; ring
  let m' : ℕ := (k - 1) / 2
  have hm'_pos : 1 ≤ m' := by omega
  let I (i j : Fin (k - 1)) : ℝ :=
    ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
      blockMI (fun a => C (multiWinEval w a)) (B i ∪ B j)
  have hI_nn : ∀ i j, 0 ≤ I i j := fun i j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => by
      rw [blockMI_eq_mutualInfo]; exact mutualInfo_nonneg _ _ _)
  have hperm_sum : ∀ σ : Equiv.Perm (Fin (k - 1)),
      ∑ h : Fin m', I (σ ⟨2 * h.val, by omega⟩) (σ ⟨2 * h.val + 1, by omega⟩) ≤ log2 (r : ℝ) := by
    intro σ; unfold I; rw [← Finset.mul_sum, Finset.sum_comm]
    have hperW : ∀ w : MultiWindow G.numE z,
        ∑ h : Fin m', blockMI (fun a => C (multiWinEval w a))
          (B (σ ⟨2 * h.val, by omega⟩) ∪ B (σ ⟨2 * h.val + 1, by omega⟩)) ≤ log2 (r : ℝ) := fun w => by
      refine direct_sum_disjoint_blocks hr _
        (fun h => B (σ ⟨2 * h.val, by omega⟩) ∪ B (σ ⟨2 * h.val + 1, by omega⟩)) ?_
      intro h₁ h₂ hne
      have hne_val : h₁.val ≠ h₂.val := fun h => hne (Fin.ext h)
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hdisj _ _ (fun heq => by have := congrArg Fin.val (σ.injective heq); dsimp at this; omega),
              hdisj _ _ (fun heq => by have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)⟩,
             ⟨hdisj _ _ (fun heq => by have := congrArg Fin.val (σ.injective heq); dsimp at this; omega),
              hdisj _ _ (fun heq => by have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)⟩⟩
    calc ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
            ∑ h : Fin m', blockMI (fun a => C (multiWinEval w a))
              (B (σ ⟨2 * h.val, by omega⟩) ∪ B (σ ⟨2 * h.val + 1, by omega⟩))
        ≤ ((96 : ℝ) ^ G.numE)⁻¹ * ∑ _w : MultiWindow G.numE z, log2 (r : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hperW w) (by positivity)
      _ = log2 (r : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_multiWindow, nsmul_eq_mul]
          push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have havg_I :
      (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, I i j ≤
      log2 (r : ℝ) / (m' : ℝ) := by
    have hsum_m :
        (m' : ℝ) * ((((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, I i j) ≤ log2 (r : ℝ) := by
      have hL :
          (m' : ℝ) * ((((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, I i j) =
          ((Fintype.card (Equiv.Perm (Fin (k - 1))) : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin (k - 1)),
              ∑ h : Fin m', I (σ ⟨2 * h.val, by omega⟩) (σ ⟨2 * h.val + 1, by omega⟩) := by
        symm; rw [Finset.sum_comm, Finset.mul_sum]
        have hperH : ∀ h : Fin m',
            ((Fintype.card (Equiv.Perm (Fin (k - 1))) : ℝ))⁻¹ *
              ∑ σ : Equiv.Perm (Fin (k - 1)),
                I (σ ⟨2 * h.val, by omega⟩) (σ ⟨2 * h.val + 1, by omega⟩) =
            (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, I i j := fun h => by
          have hab : (⟨2 * h.val, by omega⟩ : Fin (k - 1)) ≠ ⟨2 * h.val + 1, by omega⟩ :=
            fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
          have heq := avg_perm_pair_eq (n := k - 1) (by omega) hab I
          simpa [show k - 1 - 1 = k - 2 by omega] using heq
        simp_rw [hperH]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hL]
      calc ((Fintype.card (Equiv.Perm (Fin (k - 1))) : ℝ))⁻¹ *
              ∑ σ : Equiv.Perm (Fin (k - 1)),
                ∑ h : Fin m', I (σ ⟨2 * h.val, by omega⟩) (σ ⟨2 * h.val + 1, by omega⟩)
          ≤ ((Fintype.card (Equiv.Perm (Fin (k - 1))) : ℝ))⁻¹ *
              ∑ _σ : Equiv.Perm (Fin (k - 1)), log2 (r : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hperm_sum σ) (by positivity)
        _ = log2 (r : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)), one_mul]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm'_pos)).mpr (by linarith)
  let pairs := Finset.univ.filter fun p : Fin (k - 1) × Fin (k - 1) => p.2 ≠ p.1
  have hpairs_card : pairs.card = (k - 1) * (k - 2) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h2 : ∀ i : Fin (k - 1), (∑ j : Fin (k - 1), if j ≠ i then 1 else 0) = k - 2 := fun i => by
      rw [← Finset.card_filter]
      have : (Finset.univ.filter fun j : Fin (k - 1) => j ≠ i) = Finset.univ.erase i := by ext j; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    simp_rw [h2]; simp
  have hpairs_pos : 0 < pairs.card := by rw [hpairs_card]; exact Nat.mul_pos (by omega) (by omega)
  have : Nonempty {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs} :=
    ⟨⟨Classical.choose (Finset.card_pos.mp hpairs_pos),
      Classical.choose_spec (Finset.card_pos.mp hpairs_pos)⟩⟩
  have hcard_coe : Fintype.card {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs} = (k - 1) * (k - 2) := by
    rw [Fintype.card_coe, hpairs_card]
  have hpairs_sum : ∀ f : Fin (k - 1) → Fin (k - 1) → ℝ,
      (∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ p : {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs}, f p.1.1 p.1.2 := fun f => by
    rw [Finset.sum_coe_sort pairs (fun p => f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  calc (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
            ((96 : ℝ) ^ G.numE)⁻¹ * ∑ w : MultiWindow G.numE z,
              overflow F w (flipMultiWin (B i ∪ B j) w)
      ≤ (((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (k - 1), ∑ j ∈ Finset.univ.erase i,
            (24 * (384 * Real.sqrt (2 * I i j))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            have hhom := homogeneity_block_expectation (z := z) C (B i ∪ B j)
            change _ ≤ 384 * Real.sqrt (2 * I i j) at hhom
            linarith [hsingle (B i ∪ B j), hhom])
          (by positivity)
    _ = 9216 * ((((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
          ∑ p : {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs}, Real.sqrt (2 * I p.1.1 p.1.2)) := by
        rw [hpairs_sum]
        have h9216 : ∀ p : {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs},
            24 * (384 * Real.sqrt (2 * I p.1.1 p.1.2)) = 9216 * Real.sqrt (2 * I p.1.1 p.1.2) :=
          fun _ => by ring
        simp_rw [h9216, ← Finset.mul_sum]; ring
    _ ≤ 9216 * Real.sqrt ((((k - 1) * (k - 2) : ℕ) : ℝ)⁻¹ *
          ∑ p : {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs}, (2 * I p.1.1 p.1.2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h := avg_sqrt_le_sqrt_avg (ι := {p : Fin (k - 1) × Fin (k - 1) // p ∈ pairs})
          (f := fun p => 2 * I p.1.1 p.1.2) (fun p => by linarith [hI_nn p.1.1 p.1.2])
        simpa [hcard_coe] using h
    _ ≤ 9216 * Real.sqrt (2 * log2 (r : ℝ) / (m' : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
        rw [← Finset.mul_sum, ← hpairs_sum]
        have : 2 * (log2 (r : ℝ) / (m' : ℝ)) = 2 * log2 (r : ℝ) / (m' : ℝ) := by ring
        linarith

end PNP.GJW16HomogeneityAndTseitinInfoLBCore
