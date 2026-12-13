/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PNP.BoundedSlackRankAndProtocolCore
import PNP.LovettDiscrepancyAndRankCore
import PNP.Borell1DHeatFlowAndStabilityCore
import PNP.Bobkov97DiscreteCubeIsoperimetryCore
import PNP.MOO10NoiseStabilityInvarianceTheorem
import PNP.DeterministicQueryLiftingCore

/-!
# Bounded Integral Slack Matrices: Gaussian Rounding, Sheppard's Formula, and Protocol Upper Bound

This module proves the Gaussian rounding and sub-exponential communication complexity upper bound
of Dong and Rothvoss for matrices with bounded nonnegative integer entries in `[0, Δ]` and real
rank `r`.

Main results:
1. **Markov Column Pruning & Rescaling (`markov_prune_cols_and_pad`)**: Starting directly from
   `rowspace_orthonormal_factorization` (zero ellipsoid black boxes), prune at most half the
   columns (`|B'| ≥ |B| / 2`, `‖v_b‖^2 ≤ 2 r`), rescale by `t^2 = √(2 r) / Δ`, and pad into
   `EuclideanSpace ℝ (Fin (r + 2))` so all vectors have equal squared norm `sSq = Δ √(2 r)` while
   preserving `⟪x_a, y_b⟫ = M a b`.
2. **Sheppard's Formula via `Borell1D` (`sheppard_bivariate_gaussian`)**: Push forward
   `stdGaussian (EuclideanSpace ℝ (Fin N))` to `Borell1D.correlatedGaussian ρ` using
   characteristic functions (`Measure.ext_of_charFunDual`) and evaluate the orthant probability
   via `Borell1D.gaussianQuadrant_half_eq` to obtain
   `sheppardKernel ρ = (1 / 2) * (1 - Real.arccos ρ / Real.pi)`.
3. **Claims 14–15, Lemma 13, and Lemma 8**: Prove uniform step-ratio lower bounds and endpoint-ratio
   upper bounds for all `r ≥ 1, Δ ≥ 1` (plus the tighter `r ≥ 6` step constant `3 / (2 π)`),
   construct the explicit integer round count `k : Nat`, run the first-moment argument over
   `Fin k → EuclideanSpace ℝ (Fin (r + 2))`, and refine via `lemma7_mono_of_almost_mono` into a
   strictly monochromatic subrectangle (`dr23_monochromatic_subrectangle`).
4. **Protocol Upper Bound (`dr23_bounded_integral_cc_upper_bound`)**: Combine Lemma 8 with the
   repaired shifted-halving protocol (`defect1_shifted_halving_protocol`) and the tight halving
   protocol (`nisan_wigderson_bounded_protocol`) to prove `O_Δ(√r * log r)` deterministic
   communication complexity.
-/

namespace PNP.BoundedSlackGaussianRoundingCore

open MeasureTheory ProbabilityTheory Real
open PNP.BoundedSlackRankAndProtocolCore
open PNP.DeterministicQueryLiftingCore
open PNP.LovettDiscrepancyAndRankCore
open PNP.MOO10NoiseStabilityInvarianceTheorem

/-! ## Section 1: Analytic Bounds and Vector Normalization -/

/-- Upper bound `exp (x / 2) ≤ 1 + x` on `[0, 1]`, proven from the derivative
`1 - (1 / 2) * exp (t / 2) ≥ 0` since `exp (1 / 2) < 2`. -/
theorem exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  let f : ℝ → ℝ := fun t => 1 + t - Real.exp (t / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 - (1 / 2) * Real.exp (t / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) ((1 / 2) * Real.exp (t / 2)) t := by
      convert (((hasDerivAt_id' t).div_const 2).exp) using 1
      ring
    exact h1.sub h2
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ 1 - (1 / 2) * Real.exp (t / 2) := by
    intro t ht
    have ht_le : t / 2 ≤ 1 / 2 := by linarith [ht.2, hx1]
    have hle : Real.exp (t / 2) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ht_le
    linarith [hexp_half_lt]
  have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact (continuous_const.add continuous_id).sub
        (Real.continuous_exp.comp (continuous_id.div_const 2)) |>.continuousOn
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hf_deriv t).deriv]
      exact hf_nonneg t (interior_subset ht)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx0⟩
  have hx_mem : x ∈ Set.Icc 0 x := ⟨hx0, le_rfl⟩
  have hle0 := hf_mono h0_mem hx_mem hx0
  dsimp only [f] at hle0
  norm_num at hle0
  linarith

/-- Logarithmic bound `Real.log n ≤ Nat.clog 2 n` for `1 ≤ n`. -/
theorem log_nat_le_clog2 (n : Nat) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pow : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 n) :=
    Real.log_le_log hn_pos hpow
  rw [Real.log_pow] at hlog_pow
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Integer square-root bound `Real.sqrt (2 * n) ≤ Nat.sqrt (2 * n) + 1`. -/
theorem sqrt_two_mul_le_natSqrt_succ (n : Nat) :
    Real.sqrt ((2 * n : Nat) : ℝ) ≤ (Nat.sqrt (2 * n) + 1 : ℝ) := by
  have hlt : 2 * n < (Nat.sqrt (2 * n) + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (2 * n)
  have hltR : ((2 * n : Nat) : ℝ) < ((Nat.sqrt (2 * n) + 1 : ℝ)) ^ 2 := by
    exact_mod_cast hlt
  have hnn : (0 : ℝ) < (Nat.sqrt (2 * n) + 1 : ℝ) := by positivity
  exact (Real.sqrt_lt' hnn).mpr hltR |>.le

private theorem sum_cast_sq {a b : Nat} (h : a = b) (w : EuclideanSpace ℝ (Fin a)) :
    ∑ i : Fin b, (w ⟨i.1, h ▸ i.isLt⟩) ^ 2 = ‖w‖ ^ 2 := by
  subst h
  rw [EuclideanSpace.real_norm_sq_eq]

private theorem sum_cast_inner {a b : Nat} (h : a = b) (u v : EuclideanSpace ℝ (Fin a)) :
    ∑ i : Fin b, u ⟨i.1, h ▸ i.isLt⟩ * v ⟨i.1, h ▸ i.isLt⟩ = inner ℝ u v := by
  subst h
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def padAFn {r' r : Nat} (h : r' = r) (t sSq : ℝ)
    (w : EuclideanSpace ℝ (Fin r')) : EuclideanSpace ℝ (Fin (r + 2)) :=
  WithLp.toLp 2 (fun i : Fin (r + 2) =>
    if hi : i.1 < r then t * w ⟨i.1, h ▸ hi⟩
    else if i.1 = r then Real.sqrt (sSq - t ^ 2 * ‖w‖ ^ 2) else 0)

private noncomputable def padBFn {r' r : Nat} (h : r' = r) (t sSq : ℝ)
    (w : EuclideanSpace ℝ (Fin r')) : EuclideanSpace ℝ (Fin (r + 2)) :=
  WithLp.toLp 2 (fun i : Fin (r + 2) =>
    if hi : i.1 < r then t⁻¹ * w ⟨i.1, h ▸ hi⟩
    else if i.1 = r + 1 then Real.sqrt (sSq - t⁻¹ ^ 2 * ‖w‖ ^ 2) else 0)

private theorem padAFn_norm_sq {r' r : Nat} (h : r' = r) (t sSq : ℝ)
    (w : EuclideanSpace ℝ (Fin r')) (hw : t ^ 2 * ‖w‖ ^ 2 ≤ sSq) :
    ‖padAFn h t sSq w‖ ^ 2 = sSq := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hfirst : ∑ i : Fin r, (padAFn h t sSq w i.castSucc.castSucc) ^ 2 =
      t ^ 2 * ‖w‖ ^ 2 := by
    calc ∑ i : Fin r, (padAFn h t sSq w i.castSucc.castSucc) ^ 2
        = ∑ i : Fin r, (t * w ⟨i.1, h ▸ i.isLt⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [padAFn]
          simp only [Fin.val_castSucc, eq_true i.isLt, dite_true]
      _ = t ^ 2 * ∑ i : Fin r, (w ⟨i.1, h ▸ i.isLt⟩) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = t ^ 2 * ‖w‖ ^ 2 := by rw [sum_cast_sq h]
  have hmid : (padAFn h t sSq w (Fin.last r).castSucc) ^ 2 = sSq - t ^ 2 * ‖w‖ ^ 2 := by
    have hlt : ¬ (Fin.last r).castSucc.1 < r := by simp
    have heq : (Fin.last r).castSucc.1 = r := by simp
    have : padAFn h t sSq w (Fin.last r).castSucc = Real.sqrt (sSq - t ^ 2 * ‖w‖ ^ 2) := by
      dsimp only [padAFn]; simp only [eq_false hlt, eq_true heq, dite_false, ite_true]
    rw [this, Real.sq_sqrt (sub_nonneg.mpr hw)]
  have hlast : (padAFn h t sSq w (Fin.last (r + 1))) ^ 2 = 0 := by
    have hlt : ¬ (Fin.last (r + 1)).1 < r := by simp
    have hne : (Fin.last (r + 1)).1 ≠ r := by simp
    have : padAFn h t sSq w (Fin.last (r + 1)) = 0 := by
      dsimp only [padAFn]; simp only [eq_false hlt, eq_false hne, dite_false, ite_false]
    rw [this]; norm_num
  rw [hfirst, hmid, hlast]
  ring

private theorem padBFn_norm_sq {r' r : Nat} (h : r' = r) (t sSq : ℝ)
    (w : EuclideanSpace ℝ (Fin r')) (hw : t⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ sSq) :
    ‖padBFn h t sSq w‖ ^ 2 = sSq := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hfirst : ∑ i : Fin r, (padBFn h t sSq w i.castSucc.castSucc) ^ 2 =
      t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    calc ∑ i : Fin r, (padBFn h t sSq w i.castSucc.castSucc) ^ 2
        = ∑ i : Fin r, (t⁻¹ * w ⟨i.1, h ▸ i.isLt⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [padBFn]
          simp only [Fin.val_castSucc, eq_true i.isLt, dite_true]
      _ = t⁻¹ ^ 2 * ∑ i : Fin r, (w ⟨i.1, h ▸ i.isLt⟩) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = t⁻¹ ^ 2 * ‖w‖ ^ 2 := by rw [sum_cast_sq h]
  have hmid : (padBFn h t sSq w (Fin.last r).castSucc) ^ 2 = 0 := by
    have hlt : ¬ (Fin.last r).castSucc.1 < r := by simp
    have hne : (Fin.last r).castSucc.1 ≠ r + 1 := by simp
    have : padBFn h t sSq w (Fin.last r).castSucc = 0 := by
      dsimp only [padBFn]; simp only [eq_false hlt, eq_false hne, dite_false, ite_false]
    rw [this]; norm_num
  have hlast : (padBFn h t sSq w (Fin.last (r + 1))) ^ 2 = sSq - t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    have hlt : ¬ (Fin.last (r + 1)).1 < r := by simp
    have heq : (Fin.last (r + 1)).1 = r + 1 := by simp
    have : padBFn h t sSq w (Fin.last (r + 1)) = Real.sqrt (sSq - t⁻¹ ^ 2 * ‖w‖ ^ 2) := by
      dsimp only [padBFn]; simp only [eq_false hlt, eq_true heq, dite_false, ite_true]
    rw [this, Real.sq_sqrt (sub_nonneg.mpr hw)]
  rw [hfirst, hmid, hlast]
  ring

private theorem padFn_inner {r' r : Nat} (h : r' = r) (t sSq : ℝ) (ht : t ≠ 0)
    (u v : EuclideanSpace ℝ (Fin r')) :
    inner ℝ (padAFn h t sSq u) (padBFn h t sSq v) = inner ℝ u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial]
  have hfirst : ∑ i : Fin r,
      padBFn h t sSq v i.castSucc.castSucc * padAFn h t sSq u i.castSucc.castSucc =
      ∑ i : Fin r, u ⟨i.1, h ▸ i.isLt⟩ * v ⟨i.1, h ▸ i.isLt⟩ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [padAFn, padBFn]
    simp only [Fin.val_castSucc, eq_true i.isLt, dite_true]
    calc (t⁻¹ * v ⟨i.1, h ▸ i.isLt⟩) * (t * u ⟨i.1, h ▸ i.isLt⟩)
        = (t⁻¹ * t) * (u ⟨i.1, h ▸ i.isLt⟩ * v ⟨i.1, h ▸ i.isLt⟩) := by ring
      _ = u ⟨i.1, h ▸ i.isLt⟩ * v ⟨i.1, h ▸ i.isLt⟩ := by
          rw [inv_mul_cancel₀ ht, one_mul]
  have hmid : padBFn h t sSq v (Fin.last r).castSucc *
      padAFn h t sSq u (Fin.last r).castSucc = 0 := by
    have hlt : ¬ (Fin.last r).castSucc.1 < r := by simp
    have hne : (Fin.last r).castSucc.1 ≠ r + 1 := by simp
    have hzero : padBFn h t sSq v (Fin.last r).castSucc = 0 := by
      dsimp only [padBFn]; simp only [eq_false hlt, eq_false hne, dite_false, ite_false]
    rw [hzero, zero_mul]
  have hlast : padBFn h t sSq v (Fin.last (r + 1)) * padAFn h t sSq u (Fin.last (r + 1)) = 0 := by
    have hlt : ¬ (Fin.last (r + 1)).1 < r := by simp
    have hne : (Fin.last (r + 1)).1 ≠ r := by simp
    have hzero : padAFn h t sSq u (Fin.last (r + 1)) = 0 := by
      dsimp only [padAFn]; simp only [eq_false hlt, eq_false hne, dite_false, ite_false]
    rw [hzero, mul_zero]
  rw [hfirst, hmid, hlast, add_zero, add_zero, sum_cast_inner h]

/-! ## Section 2: Markov Column Pruning, Rescaling, and Padding -/

/-- **Lemmas 10–11 (`markov_prune_cols_and_pad`):**
Given `M` with entries in `{0, ..., Δ}` on nonempty `A × B` and submatrix rank `r ≥ 1`,
`rowspace_orthonormal_factorization` produces vectors `u₀ a, v₀ b ∈ ℝ^r`. Markov pruning keeps
`B' = {b ∈ B | ‖v₀ b‖^2 ≤ 2 r}` (`|B| ≤ 2 |B'|`, `B'.Nonempty`); rescaling by
`t^2 = √(2 r) / Δ` balances both row and column squared norms below `sSq = Δ √(2 r)`; and
two private coordinates in `Fin (r + 2)` pad every vector to exact squared norm `sSq` while
preserving `⟪x_a, y_b⟫ = M a b`. -/
theorem markov_prune_cols_and_pad {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Nat) (Δ r : Nat) (A : Finset X) (B : Finset Y)
    (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hrk : subNatMatRank M A B = r)
    (hbd : IsBoundedIntegralOn M Δ A B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    ∃ (B' : Finset Y) (xVec : X → EuclideanSpace ℝ (Fin (r + 2)))
      (yVec : Y → EuclideanSpace ℝ (Fin (r + 2))),
      B' ⊆ B ∧ B'.Nonempty ∧ B.card ≤ 2 * B'.card ∧
      (∀ a ∈ A, ‖xVec a‖ ^ 2 = sSq) ∧
      (∀ b ∈ B', ‖yVec b‖ ^ 2 = sSq) ∧
      (∀ a ∈ A, ∀ b ∈ B', inner ℝ (xVec a) (yVec b) = (M a b : ℝ)) := by
  classical
  have : Nonempty ↥A := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  have : Nonempty ↥B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  let Sfun : ↥A → ↥B → ℝ := fun x y => (M x.1 y.1 : ℝ)
  have hSmat_eq : Matrix.of Sfun = (natToRealMat M).submatrix Subtype.val Subtype.val := by
    ext x y; rfl
  let r' : Nat := (Matrix.of Sfun).rank
  have hr'_eq : r' = r := by
    change (Matrix.of Sfun).rank = r
    rw [hSmat_eq]
    exact hrk
  obtain ⟨u₀, v₀, huv, hu_norm, hv_sum_raw⟩ := rowspace_orthonormal_factorization Sfun
  have hv_sum : ∑ y : ↥B, ‖v₀ y‖ ^ 2 = (Fintype.card ↥B : ℝ) * (r : ℝ) := by
    rw [hv_sum_raw, show ((Matrix.of Sfun).rank : ℝ) = (r : ℝ) from congrArg Nat.cast hr'_eq]
  let B' : Finset Y := B.filter (fun y => if hy : y ∈ B then ‖v₀ ⟨y, hy⟩‖ ^ 2 ≤ 2 * (r : ℝ)
    else False)
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hB_bad : 2 * (B \ B').card < B.card := by
    by_cases hbad_empty : B \ B' = ∅
    · rw [hbad_empty, Finset.card_empty, Nat.mul_zero]
      exact hBne.card_pos
    · have hbad_ne : (B \ B').Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
      let fcol : Y → ℝ := fun y => if hy : y ∈ B then ‖v₀ ⟨y, hy⟩‖ ^ 2 else 0
      have hterm : ∀ y ∈ B \ B', 2 * (r : ℝ) < fcol y := by
        intro y hy
        have hyB := (Finset.mem_sdiff.mp hy).1
        have hyNot := (Finset.mem_sdiff.mp hy).2
        simp only [B', Finset.mem_filter, hyB, true_and, ↓reduceDIte, not_le] at hyNot
        simpa [fcol, hyB] using hyNot
      have hsum_bad_gt : ((B \ B').card : ℝ) * (2 * (r : ℝ)) < ∑ y ∈ B \ B', fcol y := by
        have hlt := Finset.sum_lt_sum_of_nonempty hbad_ne hterm
        simpa [Finset.sum_const, nsmul_eq_mul] using hlt
      have hsum_bad_le : ∑ y ∈ B \ B', fcol y ≤ ∑ y ∈ B, fcol y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by
          dsimp only [fcol]
          split_ifs <;> positivity
      have hsum_B_eq : ∑ y ∈ B, fcol y = ∑ y : ↥B, ‖v₀ y‖ ^ 2 := by
        rw [← Finset.sum_attach B]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [fcol]
        simp only [eq_true y.2, dite_true]
      have hlt_real : ((B \ B').card : ℝ) * (2 * (r : ℝ)) < (B.card : ℝ) * (r : ℝ) := by
        calc ((B \ B').card : ℝ) * (2 * (r : ℝ))
            < ∑ y ∈ B \ B', fcol y := hsum_bad_gt
          _ ≤ ∑ y ∈ B, fcol y := hsum_bad_le
          _ = ∑ y : ↥B, ‖v₀ y‖ ^ 2 := hsum_B_eq
          _ = (Fintype.card ↥B : ℝ) * (r : ℝ) := hv_sum
          _ = (B.card : ℝ) * (r : ℝ) := by simp
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hlt2 : ((B \ B').card : ℝ) * 2 < (B.card : ℝ) := by nlinarith
      have hlt2_N : (B \ B').card * 2 < B.card := by exact_mod_cast hlt2
      omega
  have hB'_card : B.card ≤ 2 * B'.card := by
    have hsplit := Finset.card_sdiff_add_card_inter B B'
    rw [Finset.inter_eq_right.mpr hB'_sub] at hsplit
    omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by
    have := hBne.card_pos
    omega)
  let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsrt_pos : 0 < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have ht2_pos : 0 < Real.sqrt (2 * (r : ℝ)) / (Δ : ℝ) := div_pos hsrt_pos hΔ_pos
  let t : ℝ := Real.sqrt (Real.sqrt (2 * (r : ℝ)) / (Δ : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr ht2_pos
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht_sq : t ^ 2 = Real.sqrt (2 * (r : ℝ)) / (Δ : ℝ) := Real.sq_sqrt ht2_pos.le
  have ht_inv_sq : t⁻¹ ^ 2 = (Δ : ℝ) / Real.sqrt (2 * (r : ℝ)) := by
    rw [inv_pow, ht_sq, inv_div]
  let xVec : X → EuclideanSpace ℝ (Fin (r + 2)) := fun x =>
    if hx : x ∈ A then padAFn hr'_eq t sSq (u₀ ⟨x, hx⟩) else 0
  let yVec : Y → EuclideanSpace ℝ (Fin (r + 2)) := fun y =>
    if hy : y ∈ B' then padBFn hr'_eq t sSq (v₀ ⟨y, hB'_sub hy⟩) else 0
  refine ⟨B', xVec, yVec, hB'_sub, hB'_ne, hB'_card, ?_, ?_, ?_⟩
  · intro a ha
    have hu_le : ‖u₀ ⟨a, ha⟩‖ ^ 2 ≤ (Δ : ℝ) ^ 2 := by
      rw [hu_norm ⟨a, ha⟩]
      have hcard_pos : (0 : ℝ) < (Fintype.card ↥B : ℝ) := by
        simp only [Fintype.card_coe, Nat.cast_pos]
        exact hBne.card_pos
      have hsum_le : ∑ y : ↥B, Sfun ⟨a, ha⟩ y ^ 2 ≤ (Fintype.card ↥B : ℝ) * (Δ : ℝ) ^ 2 := by
        calc ∑ y : ↥B, Sfun ⟨a, ha⟩ y ^ 2
            ≤ ∑ _y : ↥B, (Δ : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hmy : M a y.1 ≤ Δ := hbd a ha y.1 y.2
              have h0 : (0 : ℝ) ≤ (M a y.1 : ℝ) := Nat.cast_nonneg _
              have hle : (M a y.1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hmy
              exact sq_le_sq' (by linarith) hle
          _ = (Fintype.card ↥B : ℝ) * (Δ : ℝ) ^ 2 := by simp
      calc (Fintype.card ↥B : ℝ)⁻¹ * ∑ y : ↥B, Sfun ⟨a, ha⟩ y ^ 2
          ≤ (Fintype.card ↥B : ℝ)⁻¹ * ((Fintype.card ↥B : ℝ) * (Δ : ℝ) ^ 2) := by
            gcongr
        _ = (Δ : ℝ) ^ 2 := by field_simp [hcard_pos.ne']
    have htu : t ^ 2 * ‖u₀ ⟨a, ha⟩‖ ^ 2 ≤ sSq := by
      calc t ^ 2 * ‖u₀ ⟨a, ha⟩‖ ^ 2
          ≤ t ^ 2 * (Δ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hu_le (sq_nonneg t)
        _ = (Real.sqrt (2 * (r : ℝ)) / (Δ : ℝ)) * (Δ : ℝ) ^ 2 := by rw [ht_sq]
        _ = (Δ : ℝ) * Real.sqrt (2 * (r : ℝ)) := by field_simp [hΔ_pos.ne']
    have hx_eq : xVec a = padAFn hr'_eq t sSq (u₀ ⟨a, ha⟩) := by
      dsimp only [xVec]; split_ifs; rfl
    rw [hx_eq]
    exact padAFn_norm_sq hr'_eq t sSq (u₀ ⟨a, ha⟩) htu
  · intro b hb
    have hv_le : ‖v₀ ⟨b, hB'_sub hb⟩‖ ^ 2 ≤ 2 * (r : ℝ) := by
      have hfb := (Finset.mem_filter.mp hb).2
      split_ifs at hfb
      exact hfb
    have htv : t⁻¹ ^ 2 * ‖v₀ ⟨b, hB'_sub hb⟩‖ ^ 2 ≤ sSq := by
      calc t⁻¹ ^ 2 * ‖v₀ ⟨b, hB'_sub hb⟩‖ ^ 2
          ≤ t⁻¹ ^ 2 * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hv_le (sq_nonneg t⁻¹)
        _ = ((Δ : ℝ) / Real.sqrt (2 * (r : ℝ))) * (2 * (r : ℝ)) := by rw [ht_inv_sq]
        _ = (Δ : ℝ) * (Real.sqrt (2 * (r : ℝ)) ^ 2 / Real.sqrt (2 * (r : ℝ))) := by
            rw [Real.sq_sqrt (by positivity)]; ring
        _ = (Δ : ℝ) * Real.sqrt (2 * (r : ℝ)) := by
            rw [sq, mul_div_cancel_right₀ _ hsrt_pos.ne']
    have hy_eq : yVec b = padBFn hr'_eq t sSq (v₀ ⟨b, hB'_sub hb⟩) := by
      dsimp only [yVec]; split_ifs; rfl
    rw [hy_eq]
    exact padBFn_norm_sq hr'_eq t sSq (v₀ ⟨b, hB'_sub hb⟩) htv
  · intro a ha b hb
    have hx_eq : xVec a = padAFn hr'_eq t sSq (u₀ ⟨a, ha⟩) := by
      dsimp only [xVec]; split_ifs; rfl
    have hy_eq : yVec b = padBFn hr'_eq t sSq (v₀ ⟨b, hB'_sub hb⟩) := by
      dsimp only [yVec]; split_ifs; rfl
    rw [hx_eq, hy_eq, padFn_inner hr'_eq t sSq ht_ne]
    exact huv ⟨a, ha⟩ ⟨b, hB'_sub hb⟩

/-! ## Section 3: Sheppard's Formula via `Borell1D` -/

/-- Sheppard orthant probability kernel `(1 / 2) * (1 - Real.arccos ρ / Real.pi)`. -/
noncomputable def sheppardKernel (ρ : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.arccos ρ / Real.pi)

/-- Equality connecting `sheppardKernel ρ` to `Borell1D`'s balanced quadrant stability formula
`borellBalancedStab01 ρ = 1 / 4 + (1 / (2 * Real.pi)) * Real.arcsin ρ`. -/
theorem sheppardKernel_eq_borellBalancedStab01 (ρ : ℝ) :
    sheppardKernel ρ = borellBalancedStab01 ρ := by
  rw [sheppardKernel, borellBalancedStab01, Real.arccos]
  field_simp [Real.pi_ne_zero]
  ring

private theorem bivariate_charFunDual_stdGaussian {N : Nat}
    (u v : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let T : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × ℝ := (innerSL ℝ u).prod (innerSL ℝ v)
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map T =
      Borell1D.correlatedGaussian (inner ℝ u v) := by
  intro T
  let ρ := inner ℝ u v
  have hρ_le : |ρ| ≤ 1 := by
    calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  have hρ2_nn : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ_le]
  have : IsProbabilityMeasure
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let a : ℝ := L (1, 0)
  let b : ℝ := L (0, 1)
  have hL_apply : ∀ p : ℝ × ℝ, L p = p.1 * a + p.2 * b := by
    intro p
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  have hLT : L.comp T = innerSL ℝ (a • u + b • v) := by
    ext g
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ]
    rw [hL_apply]
    dsimp only [T]
    simp only [ContinuousLinearMap.prod_apply, innerSL_apply_apply ℝ, inner_add_left,
      real_inner_smul_left]
    ring
  have hnorm_lin : ‖a • u + b • v‖ ^ 2 = a ^ 2 + 2 * ρ * a * b + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    simp only [one_pow, mul_one, ρ]
    rw [real_inner_comm v u]
    ring
  have hLHS : charFunDual ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map T) L =
      Complex.exp (- Complex.ofReal (a ^ 2 + 2 * ρ * a * b + b ^ 2) / 2) := by
    rw [charFunDual_map T L, hLT, charFunDual_stdGaussian, innerSL_apply_norm]
    norm_cast
    rw [hnorm_lin]
  let fstL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Smap : ℝ × ℝ →L[ℝ] ℝ × ℝ := fstL.prod (ρ • fstL + Real.sqrt (1 - ρ ^ 2) • sndL)
  have hSmap_eq : (fun p : ℝ × ℝ => (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) = ⇑Smap := by
    ext p <;> simp [Smap, fstL, sndL, smul_eq_mul]
  have hcorr_eq : Borell1D.correlatedGaussian ρ =
      (Borell1D.stdGaussian.prod Borell1D.stdGaussian).map Smap := by
    rw [Borell1D.correlatedGaussian, hSmap_eq]
  have hRHS_map : charFunDual (Borell1D.correlatedGaussian ρ) L =
      charFunDual (Borell1D.stdGaussian.prod Borell1D.stdGaussian) (L.comp Smap) := by
    rw [hcorr_eq, charFunDual_map Smap L]
  have hchar_real : ∀ (c : ℝ) (M : StrongDual ℝ ℝ), M 1 = c →
      charFunDual (gaussianReal 0 (1 : NNReal)) M =
        Complex.exp (- Complex.ofReal (c ^ 2) / 2) := by
    intro c M hM
    have hM_eq : ∀ x : ℝ, M x = x * c := by
      intro x
      have hx : x = x • (1 : ℝ) := by simp
      conv_lhs => rw [hx, M.map_smul, smul_eq_mul, hM]
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) c
    rw [charFunDual_apply]
    have hint : ∫ x, Complex.exp (Complex.ofReal (M x) * Complex.I) ∂gaussianReal 0 (1 : NNReal) =
        charFun (gaussianReal 0 (1 : NNReal)) c := by
      rw [charFun_apply_real]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [hM_eq y, Complex.ofReal_mul]
      congr 1
      ring
    rw [hint, hcf]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, Complex.ofReal_pow]
    ring
  rw [hLHS, hRHS_map, charFunDual_prod]
  let L1 : StrongDual ℝ ℝ := (L.comp Smap).comp (.inl ℝ ℝ ℝ)
  let L2 : StrongDual ℝ ℝ := (L.comp Smap).comp (.inr ℝ ℝ ℝ)
  have hL1 : L1 1 = a + ρ * b := by
    simp [L1, Smap, fstL, sndL, hL_apply]
  have hL2 : L2 1 = Real.sqrt (1 - ρ ^ 2) * b := by
    simp [L2, Smap, fstL, sndL, hL_apply]
  rw [Borell1D.stdGaussian, hchar_real (a + ρ * b) L1 hL1,
    hchar_real (Real.sqrt (1 - ρ ^ 2) * b) L2 hL2, ← Complex.exp_add]
  congr 1
  have hsum_sq : (a + ρ * b) ^ 2 + (Real.sqrt (1 - ρ ^ 2) * b) ^ 2 =
      a ^ 2 + 2 * ρ * a * b + b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hρ2_nn]
    ring
  rw [← hsum_sq]
  simp only [Complex.ofReal_add, Complex.ofReal_pow]
  ring

/-- Helper projecting `stdGaussian (EuclideanSpace ℝ (Fin N))` onto a single unit vector `u`:
the pushforward `(stdGaussian _).map (innerSL ℝ u)` equals `gaussianReal 0 1`. -/
private theorem stdGaussian_map_unit_inner {N : Nat} (u : EuclideanSpace ℝ (Fin N))
    (hu : ‖u‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map (innerSL ℝ u) =
      gaussianReal 0 (1 : NNReal) := by
  have : IsProbabilityMeasure
      ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map (innerSL ℝ u)) :=
    (Measure.isProbabilityMeasure_map_iff (innerSL ℝ u).continuous.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun M => ?_)
  let c : ℝ := M 1
  have hM_comp : M.comp (innerSL ℝ u) = innerSL ℝ (c • u) := by
    ext g
    have hM_lin : ∀ t : ℝ, M t = t * c := by
      intro t
      have ht : t = t • (1 : ℝ) := by simp
      conv_lhs => rw [ht, M.map_smul, smul_eq_mul]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ]
    rw [hM_lin, real_inner_smul_left, mul_comm]
  rw [charFunDual_map (innerSL ℝ u) M, hM_comp, charFunDual_stdGaussian, innerSL_apply_norm,
    norm_smul, hu, mul_one, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, charFunDual_apply]
  have hint : ∫ x, Complex.exp (Complex.ofReal (M x) * Complex.I) ∂gaussianReal 0 (1 : NNReal) =
      charFun (gaussianReal 0 (1 : NNReal)) c := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hM_lin : M y = y * c := by
      have hy : y = y • (1 : ℝ) := by simp
      conv_lhs => rw [hy, M.map_smul, smul_eq_mul]
    dsimp only
    rw [hM_lin, Complex.ofReal_mul]
    congr 1
    ring
  rw [hint, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub, Complex.ofReal_pow]
  ring

/-- **Sheppard's Formula (`sheppard_bivariate_gaussian`, DR23 Lemma 12):**
For unit vectors `u, v : EuclideanSpace ℝ (Fin N)`, the standard Gaussian measure of the joint
halfspace intersection `{g | ⟪u, g⟫ ≤ 0 ∧ ⟪v, g⟫ ≤ 0}` equals
`(1 / 2) * (1 - Real.arccos (⟪u, v⟫) / Real.pi)`. -/
theorem sheppard_bivariate_gaussian {N : Nat}
    (u v : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
      {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} = sheppardKernel (inner ℝ u v) := by
  let ρ := inner ℝ u v
  have hρ_le : |ρ| ≤ 1 := by
    calc |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  rcases eq_or_lt_of_le hρ_le with habs_eq | hρ_lt
  · rcases eq_or_eq_neg_of_abs_eq habs_eq with h1 | hm1
    · have hv_eq : v = u := by
        have hvu : inner ℝ v u = 1 := by
          rw [real_inner_comm]
          exact h1
        have huv1 : inner ℝ u v = 1 := h1
        have hsq : ‖u - v‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, huv1, hvu]
          norm_num
        have h0 : ‖u - v‖ = 0 := sq_eq_zero_iff.mp hsq
        exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
      have hset : {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} =
          (innerSL ℝ u) ⁻¹' Set.Iic (0 : ℝ) := by
        ext g
        simp [hv_eq]
      rw [hset]
      have hmap_real : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
          ((innerSL ℝ u) ⁻¹' Set.Iic (0 : ℝ)) =
          ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map (innerSL ℝ u)).real
            (Set.Iic (0 : ℝ)) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (innerSL ℝ u).continuous.measurable measurableSet_Iic]
      rw [hmap_real, stdGaussian_map_unit_inner u hu]
      have hcdf0 : (gaussianReal 0 (1 : NNReal)).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
        have h1 := (ProbabilityTheory.cdf_eq_real (gaussianReal 0 (1 : NNReal)) 0).symm
        change (gaussianReal 0 (1 : NNReal)).real (Set.Iic (0 : ℝ)) =
          ProbabilityTheory.cdf (gaussianReal 0 (1 : NNReal)) 0 at h1
        rw [h1]
        simpa [Bobkov97.stdGaussianCDF] using Bobkov97.stdGaussianCDF_zero
      rw [hcdf0, show inner ℝ u v = 1 from h1, sheppardKernel, Real.arccos_one]
      norm_num
    · have hv_eq : v = -u := by
        have hvu : inner ℝ v u = -1 := by
          rw [real_inner_comm]
          exact hm1
        have huv1 : inner ℝ u v = -1 := hm1
        have hsq : ‖u + v‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, huv1, hvu]
          norm_num
        have h0 : ‖u + v‖ = 0 := sq_eq_zero_iff.mp hsq
        exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp h0)
      have hset : {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} =
          (innerSL ℝ u) ⁻¹' ({0} : Set ℝ) := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
          innerSL_apply_apply ℝ, hv_eq, inner_neg_left]
        constructor
        · rintro ⟨h1, h2⟩; linarith
        · intro h0; rw [h0]; norm_num
      rw [hset]
      have hmap_real : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
          ((innerSL ℝ u) ⁻¹' ({0} : Set ℝ)) =
          ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map (innerSL ℝ u)).real
            ({0} : Set ℝ) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply (innerSL ℝ u).continuous.measurable (measurableSet_singleton 0)]
      rw [hmap_real, stdGaussian_map_unit_inner u hu]
      have : NullSingletonClass (gaussianReal 0 (1 : NNReal)) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
      have hsing : (gaussianReal 0 (1 : NNReal)).real ({0} : Set ℝ) = 0 := by
        simp [Measure.real_def]
      rw [hsing, show inner ℝ u v = -1 from hm1, sheppardKernel, Real.arccos_neg_one]
      field_simp [Real.pi_ne_zero]
      ring
  · let T : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × ℝ := (innerSL ℝ u).prod (innerSL ℝ v)
    have hpre : {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} =
        T ⁻¹' (Set.Iic 0 ×ˢ Set.Iic 0) := by
      ext g
      simp [T, innerSL_apply_apply ℝ]
    have hmeas_prod : MeasurableSet (Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)) :=
      measurableSet_Iic.prod measurableSet_Iic
    rw [hpre]
    have hmap_real : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
        (T ⁻¹' (Set.Iic 0 ×ˢ Set.Iic 0)) =
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).map T).real
          (Set.Iic 0 ×ˢ Set.Iic 0) := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply T.continuous.measurable hmeas_prod]
    rw [hmap_real, bivariate_charFunDual_stdGaussian u v hu hv,
      ← Borell1D.corrOrthant_eq_correlatedGaussian hρ_lt 0 0,
      ← Bobkov97.stdGaussianQuantile_half,
      ← Borell1D.gaussianQuadrant_eq_corrOrthant (by norm_num) (by norm_num) (by norm_num)
        (by norm_num),
      Borell1D.gaussianQuadrant_half_eq hρ_lt,
      ← sheppardKernel_eq_borellBalancedStab01]

/-- Normalized corollary of `sheppard_bivariate_gaussian` for vectors `x, y` with common squared
norm `‖x‖^2 = sSq` and `‖y‖^2 = sSq` (`0 < sSq`). -/
theorem sheppard_scaled_vectors {N : Nat}
    (x y : EuclideanSpace ℝ (Fin N)) {sSq : ℝ} (hs : 0 < sSq)
    (hx : ‖x‖ ^ 2 = sSq) (hy : ‖y‖ ^ 2 = sSq) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin N))).real
      {g | inner ℝ x g ≤ 0 ∧ inner ℝ y g ≤ 0} = sheppardKernel (inner ℝ x y / sSq) := by
  let s := Real.sqrt sSq
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = sSq := Real.sq_sqrt hs.le
  let u := s⁻¹ • x
  let v := s⁻¹ • y
  have hu : ‖u‖ = 1 := by
    have hnx : ‖x‖ = s := by
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ = Real.sqrt sSq := by rw [hx]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), hnx, inv_mul_cancel₀ hs_ne]
  have hv : ‖v‖ = 1 := by
    have hny : ‖y‖ = s := by
      calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
        _ = Real.sqrt sSq := by rw [hy]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), hny, inv_mul_cancel₀ hs_ne]
  have hset : {g | inner ℝ x g ≤ 0 ∧ inner ℝ y g ≤ 0} =
      {g | inner ℝ u g ≤ 0 ∧ inner ℝ v g ≤ 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, u, v, real_inner_smul_left]
    have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonpos_of_nonneg_of_nonpos hinv_pos.le h1,
        mul_nonpos_of_nonneg_of_nonpos hinv_pos.le h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mul_nonpos_iff.mp h1).elim (·.2) (fun h => absurd h.1 hinv_pos.not_ge),
        (mul_nonpos_iff.mp h2).elim (·.2) (fun h => absurd h.1 hinv_pos.not_ge)⟩
  have hinner : inner ℝ u v = inner ℝ x y / sSq := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right]
    calc s⁻¹ * (s⁻¹ * inner ℝ x y) = inner ℝ x y / (s ^ 2) := by ring
      _ = inner ℝ x y / sSq := by rw [hs_sq]
  rw [hset, sheppard_bivariate_gaussian u v hu hv, hinner]

/-! ## Section 4: Claims 14–15, Lemma 13, and Lemma 8 -/

/-- `sheppardKernel` is monotone on `ℝ` (`arccos` is antitone). -/
theorem sheppardKernel_mono {x y : ℝ} (hxy : x ≤ y) :
    sheppardKernel x ≤ sheppardKernel y := by
  dsimp only [sheppardKernel]
  have harc : Real.arccos y ≤ Real.arccos x := Real.arccos_le_arccos hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  gcongr

/-- Value bounds `1 / 4 ≤ sheppardKernel ξ ≤ 3 / 8` for `0 ≤ ξ ≤ 1 / √2` (covering all `r ≥ 1`),
together with `sheppardKernel ξ ≤ 1 / 3` for `0 ≤ ξ ≤ 1 / 2` (covering `r ≥ 6`). -/
theorem sheppardKernel_entry_bounds {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1 / Real.sqrt 2) :
    1 / 4 ≤ sheppardKernel ξ ∧ sheppardKernel ξ ≤ 3 / 8 := by
  have hlow : sheppardKernel 0 = 1 / 4 := by
    rw [sheppardKernel, Real.arccos_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hhigh : sheppardKernel (1 / Real.sqrt 2) = 3 / 8 := by
    have hcos : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    rw [sheppardKernel, ← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨hlow ▸ sheppardKernel_mono h0, hhigh ▸ sheppardKernel_mono h1⟩

/-- Tighter upper bound `sheppardKernel ξ ≤ 1 / 3` for `0 ≤ ξ ≤ 1 / 2` (`r ≥ 6`). -/
theorem sheppardKernel_le_third {ξ : ℝ} (_h0 : 0 ≤ ξ) (h1 : ξ ≤ 1 / 2) :
    sheppardKernel ξ ≤ 1 / 3 := by
  have hcos3 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have hhigh : sheppardKernel (1 / 2) = 1 / 3 := by
    have harccos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [hcos3, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [sheppardKernel, harccos]
    field_simp [Real.pi_ne_zero]
    ring
  exact hhigh ▸ sheppardKernel_mono h1

private theorem sheppardKernel_div_sSq_bounds (Δ r q : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r)
    (hq : q ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    1 / 4 ≤ sheppardKernel ((q : ℝ) / sSq) ∧ sheppardKernel ((q : ℝ) / sSq) ≤ 3 / 8 := by
  intro sSq
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsrt_ge : Real.sqrt 2 ≤ Real.sqrt (2 * (r : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have h0 : 0 ≤ (q : ℝ) / sSq := by positivity
  have h1 : (q : ℝ) / sSq ≤ 1 / Real.sqrt 2 := by
    have hqR : (q : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hq
    calc (q : ℝ) / sSq ≤ (Δ : ℝ) / sSq := by gcongr
      _ = 1 / Real.sqrt (2 * (r : ℝ)) := by dsimp only [sSq]; field_simp [hΔ_pos.ne']
      _ ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsrt_ge
  exact sheppardKernel_entry_bounds h0 h1

/-- Derivative bound for `sheppardKernel` via the Mean Value Theorem on `[a, b] ⊆ [0, 1 / √2]`:
`(b - a) / (2 π) ≤ sheppardKernel b - sheppardKernel a ≤ (b - a) / π`. -/
private theorem sheppardKernel_mvt_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / Real.sqrt 2) :
    (b - a) / (2 * Real.pi) ≤ sheppardKernel b - sheppardKernel a ∧
      sheppardKernel b - sheppardKernel a ≤ (b - a) / Real.pi := by
  rcases eq_or_lt_of_le hab with h_eq | hlt
  · subst h_eq; simp
  have hb_lt1 : b < 1 := by
    have hsrt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h12 : 1 / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsrt1
    linarith
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt sheppardKernel (1 / (2 * Real.pi * Real.sqrt (1 - x ^ 2))) x := by
    intro x hx
    have hx_nn : 0 ≤ x := le_trans ha hx.1
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hb_lt1
    have h1 : x ≠ -1 := by linarith
    have h2 : x ≠ 1 := by linarith
    have hd : HasDerivAt (fun t => (1 / 2 : ℝ) * (1 - Real.arccos t / Real.pi))
        ((1 / 2 : ℝ) * (0 - (-(1 / Real.sqrt (1 - x ^ 2))) / Real.pi)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_arccos h1 h2).div_const Real.pi)).const_mul
        (1 / 2)
    have heq_val : (1 / 2 : ℝ) * (0 - (-(1 / Real.sqrt (1 - x ^ 2))) / Real.pi) =
        1 / (2 * Real.pi * Real.sqrt (1 - x ^ 2)) := by
      ring
    rw [heq_val] at hd
    exact hd
  obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope sheppardKernel
    (fun x => 1 / (2 * Real.pi * Real.sqrt (1 - x ^ 2))) hlt
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_nn : 0 ≤ c := le_trans ha hc_mem.1.le
  have hc_le : c ≤ 1 / Real.sqrt 2 := le_trans hc_mem.2.le hb
  have hc_sq : c ^ 2 ≤ 1 / 2 := by
    have hsq2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc c ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by nlinarith
      _ = 1 / 2 := hsq2
  have hsqrt_le1 : Real.sqrt (1 - c ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hsqrt_ge_half : 1 / 2 ≤ Real.sqrt (1 - c ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - c ^ 2) := by linarith
  have hdiff : sheppardKernel b - sheppardKernel a =
      (1 / (2 * Real.pi * Real.sqrt (1 - c ^ 2))) * (b - a) := by
    rw [hc_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow_d : 1 / (2 * Real.pi) ≤ 1 / (2 * Real.pi * Real.sqrt (1 - c ^ 2)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have hhigh_d : 1 / (2 * Real.pi * Real.sqrt (1 - c ^ 2)) ≤ 1 / Real.pi := by
    refine one_div_le_one_div_of_le hpi ?_
    nlinarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [hdiff]
  constructor
  · calc (b - a) / (2 * Real.pi) = (1 / (2 * Real.pi)) * (b - a) := by ring
      _ ≤ (1 / (2 * Real.pi * Real.sqrt (1 - c ^ 2))) * (b - a) :=
          mul_le_mul_of_nonneg_right hlow_d hba
  · calc (1 / (2 * Real.pi * Real.sqrt (1 - c ^ 2))) * (b - a)
        ≤ (1 / Real.pi) * (b - a) := mul_le_mul_of_nonneg_right hhigh_d hba
      _ = (b - a) / Real.pi := by ring

/-- **Claim 14 (`claim14_step_ratio_lb`):**
Under `sSq = Δ √(2 r)`, for all `r ≥ 1, Δ ≥ 1` and `1 ≤ j ≤ Δ`, the ratio satisfies
`c(j) / c(j - 1) ≥ 1 + 4 / (3 π sSq)`. -/
theorem claim14_step_ratio_lb (Δ r j : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjΔ : j ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    1 + 4 / (3 * Real.pi * sSq) ≤
      sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((j - 1 : Nat) : ℝ) / sSq) := by
  intro sSq
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsrt_ge : Real.sqrt 2 ≤ Real.sqrt (2 * (r : ℝ)) := by
    apply Real.sqrt_le_sqrt
    linarith
  have hsSq_pos : 0 < sSq := by positivity
  let a : ℝ := ((j - 1 : Nat) : ℝ) / sSq
  let b : ℝ := (j : ℝ) / sSq
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    gcongr
    exact_mod_cast Nat.sub_le j 1
  have hb_le : b ≤ 1 / Real.sqrt 2 := by
    dsimp only [b, sSq]
    have hj_le : (j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hjΔ
    calc (j : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ)))
        ≤ (Δ : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) := by gcongr
      _ = 1 / Real.sqrt (2 * (r : ℝ)) := by field_simp [hΔ_pos.ne']
      _ ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsrt_ge
  have ha_le : a ≤ 1 / Real.sqrt 2 := le_trans hab hb_le
  have hmvt := (sheppardKernel_mvt_bounds ha0 hab hb_le).1
  have hsub_eq : b - a = 1 / sSq := by
    dsimp only [a, b]
    have hcast : ((j - 1 : Nat) : ℝ) = (j : ℝ) - 1 := by
      have : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      have h1 : ((j - 1 : Nat) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    ring
  rw [hsub_eq] at hmvt
  have hca_bounds := sheppardKernel_entry_bounds ha0 ha_le
  have hca_pos : 0 < sheppardKernel a := by linarith
  have hstep1 : 4 / (3 * Real.pi * sSq) ≤ (sheppardKernel b - sheppardKernel a) / sheppardKernel a := by
    have h1 : 1 / (2 * Real.pi * sSq) ≤ sheppardKernel b - sheppardKernel a := by
      calc 1 / (2 * Real.pi * sSq) = (1 / sSq) / (2 * Real.pi) := by ring
        _ ≤ sheppardKernel b - sheppardKernel a := hmvt
    have h2 : (1 / (2 * Real.pi * sSq)) / (3 / 8 : ℝ) = 4 / (3 * Real.pi * sSq) := by ring
    have h1nn : 0 ≤ 1 / (2 * Real.pi * sSq) := div_nonneg zero_le_one (by positivity)
    rw [← h2]
    exact div_le_div₀ (le_trans h1nn h1) h1 hca_pos hca_bounds.2
  have hdiv : sheppardKernel b / sheppardKernel a =
      1 + (sheppardKernel b - sheppardKernel a) / sheppardKernel a := by
    field_simp [hca_pos.ne']
    ring
  linarith

/-- Stronger Claim 14 constant `3 / (2 π)` for `r ≥ 6`, where `c(j - 1) ≤ 1 / 3`. -/
theorem claim14_step_ratio_lb_r6 (Δ r j : Nat) (hΔ : 1 ≤ Δ) (hr6 : 6 ≤ r)
    (hj1 : 1 ≤ j) (hjΔ : j ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    1 + 3 / (2 * Real.pi * sSq) ≤
      sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((j - 1 : Nat) : ℝ) / sSq) := by
  intro sSq
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr_ge6 : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
  have hsrt_ge : 2 ≤ Real.sqrt (2 * (r : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hsSq_pos : 0 < sSq := by positivity
  let a : ℝ := ((j - 1 : Nat) : ℝ) / sSq
  let b : ℝ := (j : ℝ) / sSq
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; gcongr; exact_mod_cast Nat.sub_le j 1
  have hb_le : b ≤ 1 / 2 := by
    dsimp only [b, sSq]
    have hj_le : (j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hjΔ
    calc (j : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ)))
        ≤ (Δ : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) := by gcongr
      _ = 1 / Real.sqrt (2 * (r : ℝ)) := by field_simp [hΔ_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsrt_ge
  have hb_sqrt2 : b ≤ 1 / Real.sqrt 2 := by
    have h12 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
        (by rw [Real.sqrt_le_iff]; norm_num)
    exact hb_le.trans h12
  have ha_le : a ≤ 1 / 2 := le_trans hab hb_le
  have hmvt := (sheppardKernel_mvt_bounds ha0 hab hb_sqrt2).1
  have hsub_eq : b - a = 1 / sSq := by
    dsimp only [a, b]
    have hcast : ((j - 1 : Nat) : ℝ) = (j : ℝ) - 1 := by
      have : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      have h1 : ((j - 1 : Nat) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast]
    ring
  rw [hsub_eq] at hmvt
  have hca_low : 1 / 4 ≤ sheppardKernel a :=
    (sheppardKernel_entry_bounds ha0 (le_trans hab hb_sqrt2)).1
  have hca_high : sheppardKernel a ≤ 1 / 3 := sheppardKernel_le_third ha0 ha_le
  have hca_pos : 0 < sheppardKernel a := by linarith
  have hstep1 : 3 / (2 * Real.pi * sSq) ≤ (sheppardKernel b - sheppardKernel a) / sheppardKernel a := by
    have h1 : 1 / (2 * Real.pi * sSq) ≤ sheppardKernel b - sheppardKernel a := by
      calc 1 / (2 * Real.pi * sSq) = (1 / sSq) / (2 * Real.pi) := by ring
        _ ≤ sheppardKernel b - sheppardKernel a := hmvt
    have h2 : (1 / (2 * Real.pi * sSq)) / (1 / 3 : ℝ) = 3 / (2 * Real.pi * sSq) := by ring
    have h1nn : 0 ≤ 1 / (2 * Real.pi * sSq) := div_nonneg zero_le_one (by positivity)
    rw [← h2]
    exact div_le_div₀ (le_trans h1nn h1) h1 hca_pos hca_high
  have hdiv : sheppardKernel b / sheppardKernel a =
      1 + (sheppardKernel b - sheppardKernel a) / sheppardKernel a := by
    field_simp [hca_pos.ne']
    ring
  linarith

/-- **Claim 14 Total-Ratio Upper Bound (`claim14_total_ratio_ub`):**
For all `r ≥ 1, Δ ≥ 1` and `0 ≤ j ≤ Δ`, `c(j) / c(0) ≤ 1 + 4 / (π √(2 r))`, avoiding any
`r = 1` division-by-zero edge case. -/
theorem claim14_total_ratio_ub (Δ r j : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hjΔ : j ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    sheppardKernel ((j : ℝ) / sSq) / sheppardKernel 0 ≤
      1 + 4 / (Real.pi * Real.sqrt (2 * (r : ℝ))) := by
  intro sSq
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsrt_ge : Real.sqrt 2 ≤ Real.sqrt (2 * (r : ℝ)) := by
    apply Real.sqrt_le_sqrt; linarith
  have hsSq_pos : 0 < sSq := by positivity
  let b : ℝ := (j : ℝ) / sSq
  have hb0 : 0 ≤ b := by positivity
  have hb_le_Δ : b ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by
    dsimp only [b, sSq]
    have hj_le : (j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hjΔ
    calc (j : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ)))
        ≤ (Δ : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) := by gcongr
      _ = 1 / Real.sqrt (2 * (r : ℝ)) := by field_simp [hΔ_pos.ne']
  have hb_sqrt2 : b ≤ 1 / Real.sqrt 2 :=
    hb_le_Δ.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsrt_ge)
  have hmvt := (sheppardKernel_mvt_bounds le_rfl hb0 hb_sqrt2).2
  have hc0 : sheppardKernel 0 = 1 / 4 := by
    rw [sheppardKernel, Real.arccos_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hc0_pos : (0 : ℝ) < sheppardKernel 0 := by rw [hc0]; norm_num
  have hsub_le : sheppardKernel b - sheppardKernel 0 ≤
      (1 / Real.sqrt (2 * (r : ℝ))) / Real.pi := by
    calc sheppardKernel b - sheppardKernel 0 ≤ (b - 0) / Real.pi := hmvt
      _ = b / Real.pi := by rw [sub_zero]
      _ ≤ (1 / Real.sqrt (2 * (r : ℝ))) / Real.pi :=
          div_le_div_of_nonneg_right hb_le_Δ Real.pi_pos.le
  rw [show sheppardKernel b / sheppardKernel 0 =
      1 + (sheppardKernel b - sheppardKernel 0) / sheppardKernel 0 by
    field_simp [hc0_pos.ne']; ring]
  rw [hc0]
  have hfrac : ((1 / Real.sqrt (2 * (r : ℝ))) / Real.pi) / (1 / 4 : ℝ) =
      4 / (Real.pi * Real.sqrt (2 * (r : ℝ))) := by ring
  linarith [div_le_div_of_nonneg_right hsub_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]

/-- Weight threshold `m_val r Δ j = (64 r Δ)^((8 Δ)^j)` for DR23 Claim 15 / Lemma 8. -/
noncomputable def dr23WeightM (r Δ j : Nat) : ℝ :=
  ((64 * r * Δ : Nat) : ℝ) ^ ((8 * Δ) ^ j)

private theorem dr23WeightM_pos (r Δ j : Nat) (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) :
    0 < dr23WeightM r Δ j := by
  dsimp only [dr23WeightM]
  have hbase : (0 : ℝ) < ((64 * r * Δ : Nat) : ℝ) := by
    exact_mod_cast show 0 < 64 * r * Δ by positivity
  exact pow_pos hbase _

private theorem sum_inv_dr23WeightM_lt_one (r Δ : Nat) (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) :
    ∑ j ∈ Finset.range (Δ + 1), (1 : ℝ) / dr23WeightM r Δ j < 1 := by
  have hterm : ∀ j : Nat, (1 : ℝ) / dr23WeightM r Δ j ≤ 1 / (64 * (Δ : ℝ)) := by
    intro j
    have hpow : 1 ≤ (8 * Δ) ^ j := Nat.one_le_pow j (8 * Δ) (by positivity)
    have hbase64 : (64 * Δ : ℝ) ≤ ((64 * r * Δ : Nat) : ℝ) := by
      have h1 : 64 * Δ ≤ 64 * r * Δ := by nlinarith
      exact_mod_cast h1
    have hm_ge : (64 * (Δ : ℝ)) ≤ dr23WeightM r Δ j := by
      dsimp only [dr23WeightM]
      have h1 : (64 * (Δ : ℝ)) ≤ ((64 * r * Δ : Nat) : ℝ) ^ 1 := by simpa using hbase64
      have h2 : ((64 * r * Δ : Nat) : ℝ) ^ 1 ≤ ((64 * r * Δ : Nat) : ℝ) ^ ((8 * Δ) ^ j) :=
        pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ 64 * r * Δ by nlinarith) hpow
      exact h1.trans h2
    exact one_div_le_one_div_of_le (by positivity) hm_ge
  have hsum : ∑ j ∈ Finset.range (Δ + 1), (1 : ℝ) / dr23WeightM r Δ j ≤
      ((Δ + 1 : Nat) : ℝ) * (1 / (64 * (Δ : ℝ))) := by
    calc ∑ j ∈ Finset.range (Δ + 1), (1 : ℝ) / dr23WeightM r Δ j
        ≤ ∑ _j ∈ Finset.range (Δ + 1), 1 / (64 * (Δ : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((Δ + 1 : Nat) : ℝ) * (1 / (64 * (Δ : ℝ))) := by simp
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hlt : ((Δ + 1 : Nat) : ℝ) * (1 / (64 * (Δ : ℝ))) < 1 := by
    push_cast
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact lt_of_le_of_lt hsum hlt

private theorem claim15_i0_bound (Δ r j : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r)
    (hj_gt : 0 < j) (hj_le : j ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    (dr23WeightM r Δ 0 / dr23WeightM r Δ j) *
      (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((0 : Nat) / sSq)) ^ 1 ≤
      1 / (32 * (r : ℝ) * (Δ : ℝ)) := by
  intro sSq
  let baseR : ℝ := ((64 * r * Δ : Nat) : ℝ)
  have h64N : (64 : Nat) ≤ 64 * r * Δ := by nlinarith
  have hbase64 : (64 : ℝ) ≤ baseR := by dsimp only [baseR]; exact_mod_cast h64N
  have hbase_pos : 0 < baseR := by linarith
  have h8pow : 8 * Δ ≤ (8 * Δ) ^ j := by
    calc 8 * Δ = (8 * Δ) ^ 1 := (pow_one _).symm
      _ ≤ (8 * Δ) ^ j := Nat.pow_le_pow_right (by positivity) hj_gt
  have h80 : (8 * Δ) ^ 0 = 1 := by simp
  have hm_ratio : dr23WeightM r Δ 0 / dr23WeightM r Δ j ≤ 1 / (baseR ^ 7) := by
    dsimp only [dr23WeightM]
    rw [h80, pow_one]
    have hpow_split : baseR ^ (8 * Δ) = baseR * baseR ^ (8 * Δ - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpow_ge : baseR ^ (8 * Δ) ≤ baseR ^ ((8 * Δ) ^ j) :=
      pow_le_pow_right₀ (by linarith) h8pow
    have h7_le : 7 ≤ 8 * Δ - 1 := by omega
    have hpow7 : baseR ^ 7 ≤ baseR ^ (8 * Δ - 1) :=
      pow_le_pow_right₀ (by linarith) h7_le
    have hnum_ge : baseR * baseR ^ 7 ≤ baseR ^ ((8 * Δ) ^ j) := by
      calc baseR * baseR ^ 7 ≤ baseR * baseR ^ (8 * Δ - 1) := by gcongr
        _ = baseR ^ (8 * Δ) := hpow_split.symm
        _ ≤ baseR ^ ((8 * Δ) ^ j) := hpow_ge
    rw [div_le_div_iff₀ (pow_pos hbase_pos _) (pow_pos hbase_pos 7)]
    linarith
  have hcj_bounds := sheppardKernel_div_sSq_bounds Δ r j hΔ hr hj_le
  have hc0_bounds := sheppardKernel_div_sSq_bounds Δ r 0 hΔ hr (Nat.zero_le Δ)
  dsimp only at hcj_bounds hc0_bounds
  have hc_ratio : sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((0 : Nat) : ℝ) / sSq) ≤ 2 := by
    have h0eq : ((0 : Nat) : ℝ) / sSq = 0 := by simp
    have hc0 : sheppardKernel 0 = 1 / 4 := by
      rw [sheppardKernel, Real.arccos_zero]
      field_simp [Real.pi_ne_zero]
      ring
    rw [h0eq, hc0, div_le_iff₀ (by norm_num)]
    have hcj_le : sheppardKernel ((j : ℝ) / sSq) ≤ 3 / 8 := hcj_bounds.2
    linarith
  have hcr_nn : 0 ≤ sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((0 : Nat) : ℝ) / sSq) := by
    have hs0 : ((0 : Nat) : ℝ) / ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) = 0 := by simp
    dsimp only [sSq]
    rw [hs0] at hc0_bounds ⊢
    exact div_nonneg (by linarith [hcj_bounds.1]) (by linarith [hc0_bounds.1])
  have h32_le : 32 * (r : ℝ) * (Δ : ℝ) ≤ baseR := by
    dsimp only [baseR]; push_cast; nlinarith
  calc (dr23WeightM r Δ 0 / dr23WeightM r Δ j) *
        (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((0 : Nat) : ℝ) / sSq)) ^ 1
      = (dr23WeightM r Δ 0 / dr23WeightM r Δ j) *
          (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel (((0 : Nat) : ℝ) / sSq)) := by rw [pow_one]
    _ ≤ (1 / baseR ^ 7) * 2 := mul_le_mul hm_ratio hc_ratio hcr_nn (by positivity)
    _ = 2 / (baseR * baseR ^ 6) := by ring
    _ ≤ 1 / baseR := by
        rw [div_le_div_iff₀ (by positivity) hbase_pos]
        have hpow6 : (2 : ℝ) ≤ baseR ^ 6 := by
          have : (64 : ℝ) ^ 6 ≤ baseR ^ 6 := pow_le_pow_left₀ (by norm_num) hbase64 6
          linarith
        nlinarith
    _ ≤ 1 / (32 * (r : ℝ) * (Δ : ℝ)) := one_div_le_one_div_of_le (by positivity) h32_le

private theorem claim15_pos_i_high (Δ r i k j : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hj_gt : i < j) (hj_le : j ≤ Δ)
    (hk_lt : (k : ℝ) < ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log ((64 * r * Δ : Nat) : ℝ) *
      (3 * Real.pi * ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) / 2) + 1) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    (dr23WeightM r Δ i / dr23WeightM r Δ j) *
      (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
      1 / (32 * (r : ℝ) * (Δ : ℝ)) := by
  intro sSq
  let baseR : ℝ := ((64 * r * Δ : Nat) : ℝ)
  let L_i : ℝ := ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (3 * Real.pi * sSq / 2)
  let U_i : ℝ := ((((8 * Δ - 1) * (8 * Δ) ^ i - 1 : Nat) : ℝ)) * Real.log baseR *
    (Real.pi * Real.sqrt (2 * (r : ℝ)) / 4)
  have h64N : (64 : Nat) ≤ 64 * r * Δ := by nlinarith
  have hbase64 : (64 : ℝ) ≤ baseR := by dsimp only [baseR]; exact_mod_cast h64N
  have hbase_pos : 0 < baseR := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsrt_pos : 0 < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hi_le : i ≤ Δ := le_of_lt (lt_of_lt_of_le hj_gt hj_le)
  have hΔ2 : 2 ≤ Δ := by omega
  have hlog64 : 4 < Real.log baseR := by
    have hexp4 : Real.exp 4 < 64 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith [Real.exp_pos 1]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h4]
      nlinarith [sq_nonneg (Real.exp 1)]
    exact (Real.lt_log_iff_exp_lt hbase_pos).mpr (lt_of_lt_of_le hexp4 hbase64)
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have h8i_ge16 : (16 : ℝ) ≤ ((8 * Δ) ^ i : ℝ) := by
    have h16N : 16 ≤ (8 * Δ) ^ i := by
      calc 16 = (8 * 2) ^ 1 := by norm_num
        _ ≤ (8 * Δ) ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ (8 * Δ) ^ i := Nat.pow_le_pow_right (by omega) hi1
    exact_mod_cast h16N
  have hU_sub_L : 1 < U_i - L_i := by
    have hcastU : ((((8 * Δ - 1) * (8 * Δ) ^ i - 1 : Nat) : ℝ)) =
        (8 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) - 1 := by
      have hpos_mul : 1 ≤ (8 * Δ - 1) * (8 * Δ) ^ i := by
        have : 1 ≤ 8 * Δ - 1 := by omega
        have : 1 ≤ (8 * Δ) ^ i := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have h1 : 1 ≤ 8 * Δ := by omega
      zify [hpos_mul, h1]
    have hgap_coeff :
        (((8 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) - 1) / 4) -
          (3 * (Δ : ℝ) * (((8 * Δ) ^ i : ℝ) + 1) / 2) ≥ 1 := by
      have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
      have hcalc :
          (((8 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) - 1) / 4) -
            (3 * (Δ : ℝ) * (((8 * Δ) ^ i : ℝ) + 1) / 2) =
          ((2 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) - 6 * (Δ : ℝ) - 1) / 4 := by
        ring
      rw [hcalc]
      have h1 : 3 * ((8 * Δ) ^ i : ℝ) ≤ (2 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) := by
        nlinarith
      have h2 : 8 * (Δ : ℝ) ≤ 4 * ((8 * Δ) ^ i : ℝ) := by
        have : 2 * Δ ≤ (8 * Δ) ^ i := by
          calc 2 * Δ ≤ 8 * Δ := by omega
            _ = (8 * Δ) ^ 1 := (pow_one _).symm
            _ ≤ (8 * Δ) ^ i := Nat.pow_le_pow_right (by omega) hi1
        have : (2 * Δ : ℝ) ≤ ((8 * Δ) ^ i : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hUL_eq : U_i - L_i =
        Real.log baseR * (Real.pi * Real.sqrt (2 * (r : ℝ))) *
          ((((8 * (Δ : ℝ) - 1) * ((8 * Δ) ^ i : ℝ) - 1) / 4) -
            (3 * (Δ : ℝ) * (((8 * Δ) ^ i : ℝ) + 1) / 2)) := by
      dsimp only [U_i, L_i, sSq]
      rw [hcastU]
      push_cast
      ring
    rw [hUL_eq]
    have hsrt1 : 1 < Real.sqrt (2 * (r : ℝ)) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hpis : 3 < Real.pi * Real.sqrt (2 * (r : ℝ)) := by nlinarith
    have hfac : 1 < Real.log baseR * (Real.pi * Real.sqrt (2 * (r : ℝ))) := by nlinarith
    nlinarith
  have hk_le_U : (k : ℝ) ≤ U_i := by
    have hk_lt' : (k : ℝ) < L_i + 1 := hk_lt
    linarith
  have hk_ratio_exp :
      (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
        baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) := by
    have hcj_le : sheppardKernel ((j : ℝ) / sSq) ≤ sheppardKernel ((Δ : ℝ) / sSq) := by
      refine sheppardKernel_mono (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast hj_le
    have hci_ge : sheppardKernel 0 ≤ sheppardKernel ((i : ℝ) / sSq) :=
      sheppardKernel_mono (by positivity)
    have htot := claim14_total_ratio_ub Δ r Δ hΔ hr le_rfl
    have hc0_pos : 0 < sheppardKernel 0 := by
      have h0q := (sheppardKernel_div_sSq_bounds Δ r 0 hΔ hr (Nat.zero_le Δ)).1
      simp only [Nat.cast_zero, zero_div] at h0q
      linarith
    have hcj_pos : 0 < sheppardKernel ((j : ℝ) / sSq) :=
      by linarith [(sheppardKernel_div_sSq_bounds Δ r j hΔ hr hj_le).1]
    have hci_pos : 0 < sheppardKernel ((i : ℝ) / sSq) :=
      by linarith [(sheppardKernel_div_sSq_bounds Δ r i hΔ hr hi_le).1]
    have hcΔ_nn : 0 ≤ sheppardKernel ((Δ : ℝ) / sSq) :=
      by linarith [(sheppardKernel_div_sSq_bounds Δ r Δ hΔ hr le_rfl).1]
    have hratio_le :
        sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq) ≤
          1 + 4 / (Real.pi * Real.sqrt (2 * (r : ℝ))) := by
      calc sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)
          ≤ sheppardKernel ((Δ : ℝ) / sSq) / sheppardKernel 0 :=
            div_le_div₀ hcΔ_nn hcj_le hc0_pos hci_ge
        _ ≤ 1 + 4 / (Real.pi * Real.sqrt (2 * (r : ℝ))) := htot
    have hexp1 : 1 + 4 / (Real.pi * Real.sqrt (2 * (r : ℝ))) ≤
        Real.exp (4 / (Real.pi * Real.sqrt (2 * (r : ℝ)))) := by
      simpa [add_comm] using Real.add_one_le_exp (4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))
    have hkpow :
        (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
          Real.exp ((k : ℝ) * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))) := by
      calc (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k
          ≤ (Real.exp (4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))) ^ k :=
            pow_le_pow_left₀ (div_nonneg hcj_pos.le hci_pos.le) (hratio_le.trans hexp1) k
        _ = Real.exp ((k : ℝ) * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))) := by
            rw [← Real.exp_nat_mul]
    have hkarg : (k : ℝ) * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ)))) ≤
        (((8 * Δ - 1) * (8 * Δ) ^ i - 1 : Nat) : ℝ) * Real.log baseR := by
      have hmul := mul_le_mul_of_nonneg_right hk_le_U
        (by positivity : 0 ≤ 4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))
      have heqU : U_i * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ)))) =
          ((((8 * Δ - 1) * (8 * Δ) ^ i - 1 : Nat) : ℝ)) * Real.log baseR := by
        dsimp only [U_i]
        field_simp [Real.pi_ne_zero, hsrt_pos.ne']
      linarith
    have hexp_le : Real.exp ((k : ℝ) * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ))))) ≤
        baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) := by
      calc Real.exp ((k : ℝ) * (4 / (Real.pi * Real.sqrt (2 * (r : ℝ)))))
          ≤ Real.exp ((((8 * Δ - 1) * (8 * Δ) ^ i - 1 : Nat) : ℝ) * Real.log baseR) :=
            Real.exp_le_exp.mpr hkarg
        _ = (Real.exp (Real.log baseR)) ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) := by
            rw [Real.exp_nat_mul]
        _ = baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) := by
            rw [Real.exp_log hbase_pos]
    exact hkpow.trans hexp_le
  have hj_pow : (8 * Δ) * (8 * Δ) ^ i ≤ (8 * Δ) ^ j := by
    calc (8 * Δ) * (8 * Δ) ^ i = (8 * Δ) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (8 * Δ) ^ j := Nat.pow_le_pow_right (by positivity) hj_gt
  have hexp_eq :
      (8 * Δ) ^ i + ((8 * Δ - 1) * (8 * Δ) ^ i - 1) + 1 = (8 * Δ) * (8 * Δ) ^ i := by
    have hpos1 : 1 ≤ (8 * Δ - 1) * (8 * Δ) ^ i := by
      have : 1 ≤ 8 * Δ - 1 := by omega
      have : 1 ≤ (8 * Δ) ^ i := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h1 : 1 ≤ 8 * Δ := by omega
    zify [hpos1, h1]
    ring
  have hpow_le :
      baseR ^ ((8 * Δ) ^ i) * baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) * baseR ≤
        baseR ^ ((8 * Δ) ^ j) := by
    rw [← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (hexp_eq.le.trans hj_pow)
  have hm_div : (dr23WeightM r Δ i / dr23WeightM r Δ j) *
        baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) ≤ 1 / baseR := by
    dsimp only [dr23WeightM]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hbase_pos _) hbase_pos]
    simpa [one_mul, baseR] using hpow_le
  have h32_le : 32 * (r : ℝ) * (Δ : ℝ) ≤ baseR := by
    dsimp only [baseR]; push_cast; nlinarith
  calc (dr23WeightM r Δ i / dr23WeightM r Δ j) *
        (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k
      ≤ (dr23WeightM r Δ i / dr23WeightM r Δ j) *
          baseR ^ ((8 * Δ - 1) * (8 * Δ) ^ i - 1) :=
        mul_le_mul_of_nonneg_left hk_ratio_exp
          (div_nonneg (dr23WeightM_pos r Δ i hr hΔ).le (dr23WeightM_pos r Δ j hr hΔ).le)
    _ ≤ 1 / baseR := hm_div
    _ ≤ 1 / (32 * (r : ℝ) * (Δ : ℝ)) := one_div_le_one_div_of_le (by positivity) h32_le

private theorem claim15_pos_i_low (Δ r i k j : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hi : i ≤ Δ) (hj_lt : j < i)
    (hk_ge : ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log ((64 * r * Δ : Nat) : ℝ) *
      (3 * Real.pi * ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) / 2) ≤ (k : ℝ)) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    dr23WeightM r Δ i *
      (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
      1 / (32 * (r : ℝ) * (Δ : ℝ)) := by
  intro sSq
  let baseR : ℝ := ((64 * r * Δ : Nat) : ℝ)
  let L_i : ℝ := ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (3 * Real.pi * sSq / 2)
  have h64N : (64 : Nat) ≤ 64 * r * Δ := by nlinarith
  have hbase64 : (64 : ℝ) ≤ baseR := by dsimp only [baseR]; exact_mod_cast h64N
  have hbase_pos : 0 < baseR := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsrt_pos : 0 < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsSq_pos : 0 < sSq := by positivity
  let δ : ℝ := 4 / (3 * Real.pi * sSq)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hsrt1 : 1 ≤ Real.sqrt (2 * (r : ℝ)) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hsSq1 : 1 ≤ sSq := by dsimp only [sSq]; nlinarith
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    nlinarith
  have hci_ratio : 1 + δ ≤
      sheppardKernel ((i : ℝ) / sSq) / sheppardKernel (((i - 1 : Nat) : ℝ) / sSq) :=
    claim14_step_ratio_lb Δ r i hΔ hr hi1 hi
  have hcj_le : sheppardKernel ((j : ℝ) / sSq) ≤ sheppardKernel (((i - 1 : Nat) : ℝ) / sSq) := by
    refine sheppardKernel_mono (div_le_div_of_nonneg_right ?_ hsSq_pos.le)
    exact_mod_cast show j ≤ i - 1 by omega
  have hci_pos : 0 < sheppardKernel ((i : ℝ) / sSq) :=
    by linarith [(sheppardKernel_div_sSq_bounds Δ r i hΔ hr hi).1]
  have hcim1_pos : 0 < sheppardKernel (((i - 1 : Nat) : ℝ) / sSq) :=
    by linarith [(sheppardKernel_div_sSq_bounds Δ r (i - 1) hΔ hr (by omega)).1]
  have hcj_nn : 0 ≤ sheppardKernel ((j : ℝ) / sSq) :=
    by linarith [(sheppardKernel_div_sSq_bounds Δ r j hΔ hr (by omega)).1]
  have hexp_half : Real.exp (δ / 2) ≤ 1 + δ := exp_half_le_one_add hδ_pos.le hδ_le1
  have hinv_ratio :
      sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq) ≤
        Real.exp (-(δ / 2)) := by
    have h1 : sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq) ≤
        sheppardKernel (((i - 1 : Nat) : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq) :=
      div_le_div_of_nonneg_right hcj_le hci_pos.le
    have h2 : sheppardKernel (((i - 1 : Nat) : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq) ≤
        (1 + δ)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hci_pos (by linarith)]
      have h2a := (le_div_iff₀ hcim1_pos).mp hci_ratio
      linarith
    have h3 : (1 + δ)⁻¹ ≤ Real.exp (-(δ / 2)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hexp_half
    exact h1.trans (h2.trans h3)
  have hk_pow :
      (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
        Real.exp (-((k : ℝ) * (δ / 2))) := by
    calc (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k
        ≤ (Real.exp (-(δ / 2))) ^ k :=
          pow_le_pow_left₀ (div_nonneg hcj_nn hci_pos.le) hinv_ratio k
      _ = Real.exp (-((k : ℝ) * (δ / 2))) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hk_arg : ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR ≤ (k : ℝ) * (δ / 2) := by
    have hL_eq : L_i = ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (2 / δ) := by
      dsimp only [L_i, δ]
      field_simp [Real.pi_ne_zero, hsSq_pos.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_right hk_ge (by positivity : 0 ≤ δ / 2)
    change L_i * (δ / 2) ≤ (k : ℝ) * (δ / 2) at hmul
    rw [hL_eq] at hmul
    have hsimp : ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (2 / δ) * (δ / 2) =
        ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR := by
      field_simp [hδ_pos.ne']
    linarith
  have hexp_neg_le : Real.exp (-((k : ℝ) * (δ / 2))) ≤
      (baseR ^ ((8 * Δ) ^ i + 1))⁻¹ := by
    have h1 : Real.exp (-((k : ℝ) * (δ / 2))) ≤
        Real.exp (-(((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR)) :=
      Real.exp_le_exp.mpr (by linarith)
    conv_rhs at h1 => rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hbase_pos]
    exact h1
  have h32_le : 32 * (r : ℝ) * (Δ : ℝ) ≤ baseR := by
    dsimp only [baseR]; push_cast; nlinarith
  calc dr23WeightM r Δ i *
        (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k
      ≤ dr23WeightM r Δ i * (baseR ^ ((8 * Δ) ^ i + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left (hk_pow.trans hexp_neg_le)
          (dr23WeightM_pos r Δ i hr hΔ).le
    _ = 1 / baseR := by
        dsimp only [dr23WeightM]
        rw [pow_succ]
        change baseR ^ ((8 * Δ) ^ i) * (baseR ^ ((8 * Δ) ^ i) * baseR)⁻¹ = 1 / baseR
        field_simp [hbase_pos.ne', (pow_pos hbase_pos _).ne']
    _ ≤ 1 / (32 * (r : ℝ) * (Δ : ℝ)) := one_div_le_one_div_of_le (by positivity) h32_le

/-- **Claim 15 (`claim15_exists_int_k`):**
For every `r ≥ 1, Δ ≥ 1` and threshold index `i ≤ Δ`, there exists an explicit integer
`k : Nat` (`1 ≤ k` and `k ≤ ((8 Δ)^Δ + 1) * Nat.clog 2 (64 r Δ + 1) * 10 Δ * (Nat.sqrt (2 r) + 1) + 2`)
witnessing both the lower-index and upper-index suppression bounds `(32 r Δ)⁻¹`. -/
theorem claim15_exists_int_k (Δ r i : Nat) (hΔ : 1 ≤ Δ) (hr : 1 ≤ r) (hi : i ≤ Δ) :
    let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
    ∃ k : Nat, 1 ≤ k ∧
      k ≤ ((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ * (Nat.sqrt (2 * r) + 1) + 2 ∧
      (∀ j : Nat, i < j → j ≤ Δ →
        (dr23WeightM r Δ i / dr23WeightM r Δ j) *
          (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
          1 / (32 * (r : ℝ) * (Δ : ℝ))) ∧
      (∀ j : Nat, j < i →
        dr23WeightM r Δ i *
          (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k ≤
          1 / (32 * (r : ℝ) * (Δ : ℝ))) := by
  intro sSq
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨1, le_rfl, by omega,
      fun j hj_gt hj_le => claim15_i0_bound Δ r j hΔ hr hj_gt hj_le,
      fun j hj => by omega⟩
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    let baseR : ℝ := ((64 * r * Δ : Nat) : ℝ)
    have h64N : (64 : Nat) ≤ 64 * r * Δ := by nlinarith
    have hbase64 : (64 : ℝ) ≤ baseR := by dsimp only [baseR]; exact_mod_cast h64N
    have hbase_pos : 0 < baseR := by linarith
    have hlog_ge : Real.log 64 ≤ Real.log baseR := Real.log_le_log (by norm_num) hbase64
    have hlog_pos : 0 < Real.log baseR := by
      have : 0 < Real.log 64 := Real.log_pos (by norm_num)
      linarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsSq_pos : 0 < sSq := by positivity
    let L_i : ℝ := ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (3 * Real.pi * sSq / 2)
    have hL_pos : 0 < L_i := by positivity
    let k : Nat := Nat.ceil L_i
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hL_pos
    have hk_ge_L : L_i ≤ (k : ℝ) := Nat.le_ceil L_i
    have hk_lt_L1 : (k : ℝ) < L_i + 1 := Nat.ceil_lt_add_one hL_pos.le
    have hclog_bound : Real.log baseR ≤ (Nat.clog 2 (64 * r * Δ + 1) : ℝ) := by
      have h1 := log_nat_le_clog2 (64 * r * Δ) (by nlinarith)
      have h2 : Nat.clog 2 (64 * r * Δ) ≤ Nat.clog 2 (64 * r * Δ + 1) :=
        Nat.clog_mono_right 2 (Nat.le_succ _)
      have h2R : (Nat.clog 2 (64 * r * Δ) : ℝ) ≤ (Nat.clog 2 (64 * r * Δ + 1) : ℝ) := by
        exact_mod_cast h2
      exact h1.trans h2R
    have hk_ub : k ≤ ((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ *
        (Nat.sqrt (2 * r) + 1) + 2 := by
      have hi_pow : (8 * Δ) ^ i ≤ (8 * Δ) ^ Δ := Nat.pow_le_pow_right (by positivity) hi
      have h8iR : (((8 * Δ) ^ i + 1 : Nat) : ℝ) ≤ (((8 * Δ) ^ Δ + 1 : Nat) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hi_pow 1
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hsqrt_le : Real.sqrt (2 * (r : ℝ)) ≤ (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ)) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using sqrt_two_mul_le_natSqrt_succ r
      have h3pi : 3 * Real.pi * sSq / 2 ≤
          10 * (Δ : ℝ) * (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ)) := by
        dsimp only [sSq]
        have hpi6 : 3 * Real.pi / 2 ≤ 10 := by linarith
        calc 3 * Real.pi * ((Δ : ℝ) * Real.sqrt (2 * (r : ℝ))) / 2
            = (3 * Real.pi / 2) * (Δ : ℝ) * Real.sqrt (2 * (r : ℝ)) := by ring
          _ ≤ 10 * (Δ : ℝ) * (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ)) := by gcongr
      have hL_leR : L_i ≤
          ((((8 * Δ) ^ Δ + 1 : Nat) : ℝ) * (Nat.clog 2 (64 * r * Δ + 1) : ℝ) *
            10 * (Δ : ℝ) * (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ))) := by
        dsimp only [L_i]
        calc ((((8 * Δ) ^ i + 1 : Nat) : ℝ)) * Real.log baseR * (3 * Real.pi * sSq / 2)
            ≤ ((((8 * Δ) ^ Δ + 1 : Nat) : ℝ)) * (Nat.clog 2 (64 * r * Δ + 1) : ℝ) *
                (10 * (Δ : ℝ) * (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ))) := by gcongr
          _ = (((8 * Δ) ^ Δ + 1 : Nat) : ℝ) * (Nat.clog 2 (64 * r * Δ + 1) : ℝ) *
                10 * (Δ : ℝ) * (((Nat.sqrt (2 * r) + 1 : Nat) : ℝ)) := by ring
      have hlt_R : (k : ℝ) <
          ((((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ *
            (Nat.sqrt (2 * r) + 1) + 2 : Nat) : ℝ) := by
        push_cast at hL_leR ⊢
        linarith
      have hlt_N : k < ((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ *
          (Nat.sqrt (2 * r) + 1) + 2 := by exact_mod_cast hlt_R
      omega
    exact ⟨k, hk1, hk_ub,
      fun j hj_gt hj_le => claim15_pos_i_high Δ r i k j hΔ hr hi1 hj_gt hj_le hk_lt_L1,
      fun j hj_lt => claim15_pos_i_low Δ r i k j hΔ hr hi1 hi hj_lt hk_ge_L⟩

/-- Concrete polynomial-in-`√r * log r` shrinkage exponent `dr23Phi Δ r` for DR23 Lemma 8.
Manifestly monotone in `r`. -/
def dr23Phi (Δ r : Nat) : Nat :=
  (8 * Δ) ^ Δ * Nat.clog 2 (64 * r * Δ + 1) +
    2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ * (Nat.sqrt (2 * r) + 1) + 2) + 5

/-- Monotonicity of `dr23Phi Δ` in the rank parameter `r`. -/
theorem dr23Phi_mono (Δ : Nat) : ∀ a b : Nat, a ≤ b → dr23Phi Δ a ≤ dr23Phi Δ b := by
  intro a b hab
  dsimp only [dr23Phi]
  have hclog : Nat.clog 2 (64 * a * Δ + 1) ≤ Nat.clog 2 (64 * b * Δ + 1) :=
    Nat.clog_mono_right 2 (by nlinarith)
  have hsqrt : Nat.sqrt (2 * a) ≤ Nat.sqrt (2 * b) := Nat.sqrt_le_sqrt (by omega)
  gcongr

/-- **DR23 Sub-Exponential Monochromatic Subrectangle (`dr23_monochromatic_subrectangle`,
Lemmas 13 + 8 + 7):**
Any nonempty `A × B` submatrix of `M` with entries in `[0, Δ]` (`1 ≤ Δ`) and rank
`1 ≤ subNatMatRank M A B` contains a strictly monochromatic rectangle `A' × B'` with
`|A| * |B| ≤ |A'| * |B'| * 2 ^ dr23Phi Δ (subNatMatRank M A B)`. -/
theorem dr23_monochromatic_subrectangle {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Nat) (Δ : Nat) (hΔ : 1 ≤ Δ)
    (A : Finset X) (B : Finset Y) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hbd : IsBoundedIntegralOn M Δ A B) (hr : 1 ≤ subNatMatRank M A B) :
    ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
      A.card * B.card ≤ A'.card * B'.card * 2 ^ dr23Phi Δ (subNatMatRank M A B) := by
  classical
  let r := subNatMatRank M A B
  let sSq : ℝ := (Δ : ℝ) * Real.sqrt (2 * (r : ℝ))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsSq_pos : 0 < sSq := by positivity
  obtain ⟨B₀, xVec, yVec, hB₀_sub, hB₀_ne, hB_twice, hx_norm, hy_norm, hxy_inner⟩ :=
    markov_prune_cols_and_pad M Δ r A B hΔ hr rfl hbd hAne hBne
  let P : Finset (X × Y) := A ×ˢ B₀
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    have hpos : 0 < P.card := by
      dsimp only [P]
      rw [Finset.card_product]
      exact Nat.mul_pos hAne.card_pos hB₀_ne.card_pos
    exact_mod_cast hpos
  let Pval : Nat → Finset (X × Y) := fun j => P.filter (fun p => M p.1 p.2 = j)
  have hP_sum_card : ∑ j ∈ Finset.range (Δ + 1), ((Pval j).card : ℝ) = (P.card : ℝ) := by
    have hdisj : (Finset.range (Δ + 1) : Set Nat).PairwiseDisjoint Pval := by
      intro j₁ _ j₂ _ hne
      change Disjoint (Pval j₁) (Pval j₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact hne (h1.symm.trans h2)
    have hbi : Finset.biUnion (Finset.range (Δ + 1)) Pval = P := by
      ext p
      simp only [Pval, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨j, _, hp, _⟩; exact hp
      · intro hp
        have hpA := (Finset.mem_product.mp hp).1
        have hpB := hB₀_sub (Finset.mem_product.mp hp).2
        exact ⟨M p.1 p.2, Nat.lt_succ_of_le (hbd p.1 hpA p.2 hpB), hp, rfl⟩
    rw [← hbi, Finset.card_biUnion hdisj]
    push_cast
    rfl
  let goodIdx : Finset Nat :=
    (Finset.range (Δ + 1)).filter (fun j => (P.card : ℝ) / dr23WeightM r Δ j ≤ ((Pval j).card : ℝ))
  have hgood_ne : goodIdx.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hlt_each : ∀ j ∈ Finset.range (Δ + 1),
        ((Pval j).card : ℝ) < (P.card : ℝ) / dr23WeightM r Δ j := by
      intro j hj
      by_contra hle
      push Not at hle
      have hmem : j ∈ goodIdx := Finset.mem_filter.mpr ⟨hj, hle⟩
      rw [h_empty] at hmem
      simp at hmem
    have hsum_lt : ∑ j ∈ Finset.range (Δ + 1), ((Pval j).card : ℝ) <
        ∑ j ∈ Finset.range (Δ + 1), (P.card : ℝ) / dr23WeightM r Δ j :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos Δ)⟩ hlt_each
    have hsum_w : ∑ j ∈ Finset.range (Δ + 1), (P.card : ℝ) / dr23WeightM r Δ j =
        (P.card : ℝ) * ∑ j ∈ Finset.range (Δ + 1), (1 : ℝ) / dr23WeightM r Δ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hw_lt : (P.card : ℝ) * ∑ j ∈ Finset.range (Δ + 1), (1 : ℝ) / dr23WeightM r Δ j <
        (P.card : ℝ) * 1 :=
      mul_lt_mul_of_pos_left (sum_inv_dr23WeightM_lt_one r Δ hr hΔ) hP_pos
    linarith [hP_sum_card, hsum_lt, hsum_w, hw_lt]
  let i : Nat := goodIdx.max' hgood_ne
  have hi_mem : i ∈ goodIdx := Finset.max'_mem goodIdx hgood_ne
  have hi_range : i ∈ Finset.range (Δ + 1) := (Finset.mem_filter.mp hi_mem).1
  have hi_le : i ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range)
  have hi_card_lb : (P.card : ℝ) / dr23WeightM r Δ i ≤ ((Pval i).card : ℝ) :=
    (Finset.mem_filter.mp hi_mem).2
  have hj_card_ub : ∀ j : Nat, i < j → j ≤ Δ →
      ((Pval j).card : ℝ) < (P.card : ℝ) / dr23WeightM r Δ j := by
    intro j hj_gt hj_le
    by_contra hle
    push Not at hle
    have hmem : j ∈ goodIdx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hle⟩
    have hle_i := Finset.le_max' goodIdx j hmem
    omega
  obtain ⟨k, hk1, hk_ub, hk_high, hk_low⟩ := claim15_exists_int_k Δ r i hΔ hr hi_le
  let E := EuclideanSpace ℝ (Fin (r + 2))
  let Ω := Fin k → E
  let μE : Measure E := ProbabilityTheory.stdGaussian E
  let μΩ : Measure Ω := Measure.pi (fun _ : Fin k => μE)
  let rectA : Ω → Finset X := fun ω =>
    A.filter (fun a => ∀ t : Fin k, inner ℝ (xVec a) (ω t) ≤ 0)
  let rectB : Ω → Finset Y := fun ω =>
    B₀.filter (fun b => ∀ t : Fin k, inner ℝ (yVec b) (ω t) ≤ 0)
  let E_ab : X → Y → Set Ω := fun a b =>
    Set.pi Set.univ (fun _ : Fin k => {g : E | inner ℝ (xVec a) g ≤ 0 ∧ inner ℝ (yVec b) g ≤ 0})
  have hE_meas : ∀ a b, MeasurableSet (E_ab a b) := by
    intro a b
    refine MeasurableSet.univ_pi fun _ => ?_
    exact (measurableSet_le (innerSL ℝ (xVec a)).continuous.measurable measurable_const).inter
      (measurableSet_le (innerSL ℝ (yVec b)).continuous.measurable measurable_const)
  have hE_prob : ∀ a ∈ A, ∀ b ∈ B₀,
      μΩ.real (E_ab a b) = (sheppardKernel ((M a b : ℝ) / sSq)) ^ k := by
    intro a ha b hb
    let S_ab : Set E := {g : E | inner ℝ (xVec a) g ≤ 0 ∧ inner ℝ (yVec b) g ≤ 0}
    rw [Measure.real_def, show E_ab a b = Set.pi Set.univ (fun _ : Fin k => S_ab) from rfl,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← Measure.real_def]
    have h1 := sheppard_scaled_vectors (xVec a) (yVec b) hsSq_pos (hx_norm a ha) (hy_norm b hb)
    rw [hxy_inner a ha b hb] at h1
    rw [h1]
  let g_size : Ω → ℝ := fun ω =>
    ∑ p ∈ P, (E_ab p.1 p.2).indicator (fun _ => (1 : ℝ)) ω
  let g_bad : Ω → ℝ := fun ω =>
    ∑ p ∈ P.filter (fun p => M p.1 p.2 ≠ i), (E_ab p.1 p.2).indicator (fun _ => (1 : ℝ)) ω
  have hmem_Eab : ∀ (ω : Ω) (a : X) (b : Y),
      ω ∈ E_ab a b ↔ (∀ t : Fin k, inner ℝ (xVec a) (ω t) ≤ 0) ∧
        (∀ t : Fin k, inner ℝ (yVec b) (ω t) ≤ 0) := by
    intro ω a b
    constructor
    · intro h
      have h' : ∀ t : Fin k, inner ℝ (xVec a) (ω t) ≤ 0 ∧ inner ℝ (yVec b) (ω t) ≤ 0 :=
        fun t => h t (Set.mem_univ t)
      exact ⟨fun t => (h' t).1, fun t => (h' t).2⟩
    · rintro ⟨ha, hb⟩ t _
      exact ⟨ha t, hb t⟩
  have hg_size_eq : ∀ ω : Ω, g_size ω = ((rectA ω).card * (rectB ω).card : ℝ) := by
    intro ω
    dsimp only [g_size]
    have hcard : ((rectA ω).card : ℝ) * ((rectB ω).card : ℝ) = ((rectA ω ×ˢ rectB ω).card : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul]
    have hrect_sub : rectA ω ×ˢ rectB ω =
        P.filter (fun p => ω ∈ E_ab p.1 p.2) := by
      ext ⟨a, b⟩
      dsimp only [P, rectA, rectB]
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_product]
      dsimp only
      rw [hmem_Eab ω a b]
      tauto
    rw [hcard, hrect_sub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ω ∈ E_ab p.1 p.2
    · rw [Set.indicator_of_mem h]; simp only [eq_true h, ite_true, Nat.cast_one]
    · rw [Set.indicator_of_notMem h]; simp only [eq_false h, ite_false, Nat.cast_zero]
  have hg_bad_eq : ∀ ω : Ω, g_bad ω =
      (((rectA ω ×ˢ rectB ω).filter (fun p => M p.1 p.2 ≠ i)).card : ℝ) := by
    intro ω
    dsimp only [g_bad]
    have hrect_bad : (rectA ω ×ˢ rectB ω).filter (fun p => M p.1 p.2 ≠ i) =
        (P.filter (fun p => M p.1 p.2 ≠ i)).filter (fun p => ω ∈ E_ab p.1 p.2) := by
      ext ⟨a, b⟩
      dsimp only [P, rectA, rectB]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      dsimp only
      rw [hmem_Eab ω a b]
      tauto
    rw [hrect_bad, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : ω ∈ E_ab p.1 p.2
    · rw [Set.indicator_of_mem h]; simp only [eq_true h, ite_true, Nat.cast_one]
    · rw [Set.indicator_of_notMem h]; simp only [eq_false h, ite_false, Nat.cast_zero]
  have hint_ind : ∀ a b, Integrable ((E_ab a b).indicator (fun _ : Ω => (1 : ℝ))) μΩ :=
    fun a b => (integrable_const (1 : ℝ)).indicator (hE_meas a b)
  have hint_size : Integrable g_size μΩ :=
    integrable_finsetSum P fun p _ => hint_ind p.1 p.2
  have hint_bad : Integrable g_bad μΩ :=
    integrable_finsetSum (P.filter _) fun p _ => hint_ind p.1 p.2
  have hint_S : Integrable (fun ω => g_size ω - 16 * (r : ℝ) * g_bad ω) μΩ :=
    hint_size.sub (hint_bad.const_mul _)
  have hE_size_eq : ∫ ω, g_size ω ∂μΩ =
      ∑ j ∈ Finset.range (Δ + 1), ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k := by
    dsimp only [g_size]
    rw [integral_finsetSum P fun p _ => hint_ind p.1 p.2]
    have hsumP : ∑ p ∈ P, ∫ ω, (E_ab p.1 p.2).indicator (fun _ => (1 : ℝ)) ω ∂μΩ =
        ∑ p ∈ P, (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [integral_indicator (hE_meas p.1 p.2), MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one]
      exact hE_prob p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
    rw [hsumP]
    have hP_part : ∑ j ∈ Finset.range (Δ + 1),
        ∑ p ∈ Pval j, (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k =
        ∑ p ∈ P, (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k := by
      have hdisj : (Finset.range (Δ + 1) : Set Nat).PairwiseDisjoint Pval := by
        intro j₁ _ j₂ _ hne
        change Disjoint (Pval j₁) (Pval j₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      have hbi : Finset.biUnion (Finset.range (Δ + 1)) Pval = P := by
        ext p
        simp only [Pval, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hp, _⟩; exact hp
        · intro hp
          exact ⟨M p.1 p.2, Nat.lt_succ_of_le
            (hbd p.1 (Finset.mem_product.mp hp).1 p.2 (hB₀_sub (Finset.mem_product.mp hp).2)),
            hp, rfl⟩
      rw [← hbi]
      exact (Finset.sum_biUnion hdisj).symm
    rw [← hP_part]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ p ∈ Pval j, (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k =
        ∑ _p ∈ Pval j, (sheppardKernel ((j : ℝ) / sSq)) ^ k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hE_bad_eq : ∫ ω, g_bad ω ∂μΩ =
      ∑ j ∈ (Finset.range (Δ + 1)).erase i,
        ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k := by
    dsimp only [g_bad]
    rw [integral_finsetSum _ fun p _ => hint_ind p.1 p.2]
    have hsumB : ∑ p ∈ P.filter (fun p => M p.1 p.2 ≠ i),
        ∫ ω, (E_ab p.1 p.2).indicator (fun _ => (1 : ℝ)) ω ∂μΩ =
        ∑ p ∈ P.filter (fun p => M p.1 p.2 ≠ i),
          (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).1
      rw [integral_indicator (hE_meas p.1 p.2), MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one]
      exact hE_prob p.1 (Finset.mem_product.mp hpP).1 p.2 (Finset.mem_product.mp hpP).2
    rw [hsumB]
    have hdisj : ((Finset.range (Δ + 1)).erase i : Set Nat).PairwiseDisjoint Pval := by
      intro j₁ _ j₂ _ hne
      change Disjoint (Pval j₁) (Pval j₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    have hbi : Finset.biUnion ((Finset.range (Δ + 1)).erase i) Pval =
        P.filter (fun p => M p.1 p.2 ≠ i) := by
      ext p
      simp only [Pval, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨j, ⟨hne, _⟩, hp, hj⟩; exact ⟨hp, hj.symm ▸ hne⟩
      · rintro ⟨hp, hne⟩
        exact ⟨M p.1 p.2, ⟨hne, Nat.lt_succ_of_le
          (hbd p.1 (Finset.mem_product.mp hp).1 p.2 (hB₀_sub (Finset.mem_product.mp hp).2))⟩,
          hp, rfl⟩
    rw [← hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : ∑ p ∈ Pval j, (sheppardKernel ((M p.1 p.2 : ℝ) / sSq)) ^ k =
        ∑ _p ∈ Pval j, (sheppardKernel ((j : ℝ) / sSq)) ^ k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  let E_good : ℝ := ((Pval i).card : ℝ) * (sheppardKernel ((i : ℝ) / sSq)) ^ k
  have hci_pos : 0 < sheppardKernel ((i : ℝ) / sSq) :=
    by linarith [(sheppardKernel_div_sSq_bounds Δ r i hΔ hr hi_le).1]
  have hE_good_pos : 0 < E_good := by
    have hi_card_pos : 0 < ((Pval i).card : ℝ) :=
      lt_of_lt_of_le (div_pos hP_pos (dr23WeightM_pos r Δ i hr hΔ)) hi_card_lb
    exact mul_pos hi_card_pos (pow_pos hci_pos k)
  have hbad_term_le : ∀ j ∈ (Finset.range (Δ + 1)).erase i,
      ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k ≤
        E_good / (32 * (r : ℝ) * (Δ : ℝ)) := by
    intro j hj
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hj_le : j ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    have hci_pow_pos : 0 < (sheppardKernel ((i : ℝ) / sSq)) ^ k := pow_pos hci_pos k
    have hci_pow_ne : (sheppardKernel ((i : ℝ) / sSq)) ^ k ≠ 0 := (pow_pos hci_pos k).ne'
    have hmj_ne : dr23WeightM r Δ j ≠ 0 := (dr23WeightM_pos r Δ j hr hΔ).ne'
    rcases Nat.lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
    · have hratio := hk_low j hj_lt
      have hcard_le : ((Pval j).card : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ P)
      have hP_le : (P.card : ℝ) ≤ ((Pval i).card : ℝ) * dr23WeightM r Δ i :=
        (div_le_iff₀ (dr23WeightM_pos r Δ i hr hΔ)).mp hi_card_lb
      have hcard_comb : ((Pval j).card : ℝ) ≤ ((Pval i).card : ℝ) * dr23WeightM r Δ i :=
        hcard_le.trans hP_le
      have hpow_j_nn : 0 ≤ (sheppardKernel ((j : ℝ) / sSq)) ^ k :=
        pow_nonneg (by linarith [(sheppardKernel_div_sSq_bounds Δ r j hΔ hr hj_le).1]) k
      calc ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k
          ≤ (((Pval i).card : ℝ) * dr23WeightM r Δ i) *
              (sheppardKernel ((j : ℝ) / sSq)) ^ k :=
            mul_le_mul_of_nonneg_right hcard_comb hpow_j_nn
        _ = ((Pval i).card : ℝ) * (sheppardKernel ((i : ℝ) / sSq)) ^ k *
              (dr23WeightM r Δ i *
                (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k) := by
            let ci := (sheppardKernel ((i : ℝ) / sSq)) ^ k
            let cj := (sheppardKernel ((j : ℝ) / sSq)) ^ k
            let pi := ((Pval i).card : ℝ)
            let mi := dr23WeightM r Δ i
            rw [div_pow]
            change pi * mi * cj = pi * ci * (mi * (cj / ci))
            have hci_ne : ci ≠ 0 := hci_pow_ne
            field_simp [hci_ne]
        _ ≤ E_good * (1 / (32 * (r : ℝ) * (Δ : ℝ))) :=
            mul_le_mul_of_nonneg_left hratio hE_good_pos.le
        _ = E_good / (32 * (r : ℝ) * (Δ : ℝ)) := by ring
    · have hratio := hk_high j hj_gt hj_le
      have hcard_j : ((Pval j).card : ℝ) ≤ (P.card : ℝ) / dr23WeightM r Δ j :=
        (hj_card_ub j hj_gt hj_le).le
      have hP_le : (P.card : ℝ) ≤ ((Pval i).card : ℝ) * dr23WeightM r Δ i :=
        (div_le_iff₀ (dr23WeightM_pos r Δ i hr hΔ)).mp hi_card_lb
      have hcard_comb : ((Pval j).card : ℝ) ≤
          (((Pval i).card : ℝ) * dr23WeightM r Δ i) / dr23WeightM r Δ j :=
        hcard_j.trans (div_le_div_of_nonneg_right hP_le (dr23WeightM_pos r Δ j hr hΔ).le)
      have hpow_j_nn : 0 ≤ (sheppardKernel ((j : ℝ) / sSq)) ^ k :=
        pow_nonneg (by linarith [(sheppardKernel_div_sSq_bounds Δ r j hΔ hr hj_le).1]) k
      calc ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k
          ≤ ((((Pval i).card : ℝ) * dr23WeightM r Δ i) / dr23WeightM r Δ j) *
              (sheppardKernel ((j : ℝ) / sSq)) ^ k :=
            mul_le_mul_of_nonneg_right hcard_comb hpow_j_nn
        _ = E_good * ((dr23WeightM r Δ i / dr23WeightM r Δ j) *
              (sheppardKernel ((j : ℝ) / sSq) / sheppardKernel ((i : ℝ) / sSq)) ^ k) := by
            let ci := (sheppardKernel ((i : ℝ) / sSq)) ^ k
            let cj := (sheppardKernel ((j : ℝ) / sSq)) ^ k
            let pi := ((Pval i).card : ℝ)
            let mi := dr23WeightM r Δ i
            let mj := dr23WeightM r Δ j
            dsimp only [E_good]
            rw [div_pow]
            change pi * mi / mj * cj = pi * ci * ((mi / mj) * (cj / ci))
            have hci_ne : ci ≠ 0 := hci_pow_ne
            have hmj_ne' : mj ≠ 0 := hmj_ne
            field_simp [hci_ne, hmj_ne']
        _ ≤ E_good * (1 / (32 * (r : ℝ) * (Δ : ℝ))) :=
            mul_le_mul_of_nonneg_left hratio hE_good_pos.le
        _ = E_good / (32 * (r : ℝ) * (Δ : ℝ)) := by ring
  have hE_bad_le : ∫ ω, g_bad ω ∂μΩ ≤ E_good / (32 * (r : ℝ)) := by
    rw [hE_bad_eq]
    have hcard_erase : (((Finset.range (Δ + 1)).erase i).card : ℝ) ≤ (Δ : ℝ) := by
      have hsub : (Finset.range (Δ + 1)).erase i ⊆ Finset.range (Δ + 1) := Finset.erase_subset _ _
      have hcard : ((Finset.range (Δ + 1)).erase i).card = Δ := by
        rw [Finset.card_erase_of_mem hi_range, Finset.card_range]
        omega
      rw [hcard]
    calc ∑ j ∈ (Finset.range (Δ + 1)).erase i,
          ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k
        ≤ ∑ _j ∈ (Finset.range (Δ + 1)).erase i, E_good / (32 * (r : ℝ) * (Δ : ℝ)) :=
          Finset.sum_le_sum hbad_term_le
      _ = (((Finset.range (Δ + 1)).erase i).card : ℝ) * (E_good / (32 * (r : ℝ) * (Δ : ℝ))) := by
          simp
      _ ≤ (Δ : ℝ) * (E_good / (32 * (r : ℝ) * (Δ : ℝ))) := by gcongr
      _ = E_good / (32 * (r : ℝ)) := by field_simp [hΔ_pos.ne']
  have hE_size_ge : E_good ≤ ∫ ω, g_size ω ∂μΩ := by
    rw [hE_size_eq, ← Finset.add_sum_erase _ _ hi_range]
    have hnn : 0 ≤ ∑ j ∈ (Finset.range (Δ + 1)).erase i,
        ((Pval j).card : ℝ) * (sheppardKernel ((j : ℝ) / sSq)) ^ k := by
      refine Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) ?_
      have hj_le : j ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      exact pow_nonneg (by linarith [(sheppardKernel_div_sSq_bounds Δ r j hΔ hr hj_le).1]) k
    linarith
  have hE_S_ge : E_good / 2 ≤ ∫ ω, (g_size ω - 16 * (r : ℝ) * g_bad ω) ∂μΩ := by
    rw [integral_sub hint_size (hint_bad.const_mul _), integral_const_mul]
    have hmul16 : 16 * (r : ℝ) * ∫ ω, g_bad ω ∂μΩ ≤ E_good / 2 := by
      calc 16 * (r : ℝ) * ∫ ω, g_bad ω ∂μΩ
          ≤ 16 * (r : ℝ) * (E_good / (32 * (r : ℝ))) := by gcongr
        _ = (16 * (r : ℝ) / (32 * (r : ℝ))) * E_good := by ring
        _ = (1 / 2 : ℝ) * E_good := by field_simp [hr_pos.ne']; ring
        _ = E_good / 2 := by ring
    linarith
  obtain ⟨ω, hω⟩ := exists_integral_le hint_S
  have hω_lb : E_good / 2 ≤ g_size ω - 16 * (r : ℝ) * g_bad ω := hE_S_ge.trans hω
  have hg_bad_nn : 0 ≤ g_bad ω := by
    rw [hg_bad_eq]
    positivity
  have hω_size_pos : 0 < g_size ω := by nlinarith
  have hAω_ne : (rectA ω).Nonempty := by
    rw [hg_size_eq] at hω_size_pos
    exact Finset.card_pos.mp (by
      have hpos : 0 < (rectA ω).card * (rectB ω).card := by exact_mod_cast hω_size_pos
      rcases Nat.eq_zero_or_pos (rectA ω).card with h0 | hposA
      · rw [h0, zero_mul] at hpos; exact absurd hpos (by decide)
      · exact hposA)
  have hBω_ne : (rectB ω).Nonempty := by
    rw [hg_size_eq] at hω_size_pos
    exact Finset.card_pos.mp (by
      have hpos : 0 < (rectA ω).card * (rectB ω).card := by exact_mod_cast hω_size_pos
      rcases Nat.eq_zero_or_pos (rectB ω).card with h0 | hposB
      · rw [h0, mul_zero] at hpos; exact absurd hpos (by decide)
      · exact hposB)
  have halmost :
      (((rectA ω ×ˢ rectB ω).filter (fun p => M p.1 p.2 ≠ i)).card * (16 * r)) ≤
        (rectA ω).card * (rectB ω).card := by
    have hR : 16 * (r : ℝ) * g_bad ω ≤ g_size ω := by linarith
    rw [hg_size_eq, hg_bad_eq] at hR
    exact_mod_cast show (((rectA ω ×ˢ rectB ω).filter (fun p => M p.1 p.2 ≠ i)).card : ℝ) *
      ((16 * r : Nat) : ℝ) ≤ ((rectA ω).card * (rectB ω).card : ℝ) by
      push_cast; linarith
  have hr_sub : subNatMatRank M (rectA ω) (rectB ω) ≤ r :=
    subNatMatRank_mono M (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans hB₀_sub)
  obtain ⟨A', B', hA'_sub, hB'_sub, hA'_ne, hB'_ne, hrect_shrink, hmono⟩ :=
    lemma7_mono_of_almost_mono M (rectA ω) (rectB ω) r i hr hr_sub hAω_ne hBω_ne halmost
  have hci_ge_quarter : (1 / 4 : ℝ) ≤ sheppardKernel ((i : ℝ) / sSq) :=
    (sheppardKernel_div_sSq_bounds Δ r i hΔ hr hi_le).1
  have hm_le_pow2 : dr23WeightM r Δ i ≤ (2 : ℝ) ^ ((8 * Δ) ^ Δ * Nat.clog 2 (64 * r * Δ + 1)) := by
    dsimp only [dr23WeightM]
    have hbase_le : ((64 * r * Δ : Nat) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (64 * r * Δ + 1) := by
      have h1 : 64 * r * Δ ≤ 2 ^ Nat.clog 2 (64 * r * Δ + 1) :=
        (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
      exact_mod_cast h1
    calc ((64 * r * Δ : Nat) : ℝ) ^ ((8 * Δ) ^ i)
        ≤ ((2 : ℝ) ^ Nat.clog 2 (64 * r * Δ + 1)) ^ ((8 * Δ) ^ i) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = (2 : ℝ) ^ (Nat.clog 2 (64 * r * Δ + 1) * (8 * Δ) ^ i) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ ((8 * Δ) ^ Δ * Nat.clog 2 (64 * r * Δ + 1)) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hi_le)
  have h4k_le : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * (((8 * Δ) ^ Δ + 1) *
      Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ * (Nat.sqrt (2 * r) + 1) + 2)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hk_ub)
  have hP_le_rect : (P.card : ℝ) ≤ 2 * dr23WeightM r Δ i * (4 : ℝ) ^ k * g_size ω := by
    let denom : ℝ := 2 * dr23WeightM r Δ i * (4 : ℝ) ^ k
    have hdenom_pos : 0 < denom := mul_pos (mul_pos (by norm_num) (dr23WeightM_pos r Δ i hr hΔ))
      (pow_pos (by norm_num) k)
    have hg_lb : (P.card : ℝ) / denom ≤ g_size ω := by
      have h1 : (P.card : ℝ) / dr23WeightM r Δ i * (1 / 4 : ℝ) ^ k ≤ E_good := by
        dsimp only [E_good]
        exact mul_le_mul hi_card_lb (pow_le_pow_left₀ (by norm_num) hci_ge_quarter k)
          (by positivity) (Nat.cast_nonneg _)
      have h2 : (P.card : ℝ) / denom ≤ E_good / 2 := by
        calc (P.card : ℝ) / denom
            = ((P.card : ℝ) / dr23WeightM r Δ i * (1 / 4 : ℝ) ^ k) / 2 := by
              dsimp only [denom]; rw [one_div_pow]; ring
          _ ≤ E_good / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
      have hE2_le : E_good / 2 ≤ g_size ω := by
        have h16_nn : 0 ≤ 16 * (r : ℝ) * g_bad ω := by positivity
        linarith [hω_lb, h16_nn]
      exact h2.trans hE2_le
    calc (P.card : ℝ) = ((P.card : ℝ) / denom) * denom := (div_mul_cancel₀ _ hdenom_pos.ne').symm
      _ ≤ g_size ω * denom := mul_le_mul_of_nonneg_right hg_lb hdenom_pos.le
      _ = 2 * dr23WeightM r Δ i * (4 : ℝ) ^ k * g_size ω := by dsimp only [denom]; ring
  have hAB_real : ((A.card * B.card : Nat) : ℝ) ≤
      ((A'.card * B'.card * 2 ^ dr23Phi Δ r : Nat) : ℝ) := by
    have h1 : ((A.card * B.card : Nat) : ℝ) ≤ 2 * (P.card : ℝ) := by
      have hN : A.card * B.card ≤ 2 * P.card := by
        dsimp only [P]
        rw [Finset.card_product]
        calc A.card * B.card ≤ A.card * (2 * B₀.card) := Nat.mul_le_mul_left _ hB_twice
          _ = 2 * (A.card * B₀.card) := by ring
      exact_mod_cast hN
    have h2 : g_size ω ≤ 8 * ((A'.card * B'.card : Nat) : ℝ) := by
      rw [hg_size_eq]
      exact_mod_cast hrect_shrink
    have h2pow32 : (32 : ℝ) * dr23WeightM r Δ i * (4 : ℝ) ^ k ≤ ((2 ^ dr23Phi Δ r : Nat) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
      calc (2 : ℝ) ^ 5 * dr23WeightM r Δ i * (4 : ℝ) ^ k
          ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ ((8 * Δ) ^ Δ * Nat.clog 2 (64 * r * Δ + 1)) *
              (2 : ℝ) ^ (2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ *
                (Nat.sqrt (2 * r) + 1) + 2)) := by
            gcongr
        _ = (2 : ℝ) ^ ((8 * Δ) ^ Δ * Nat.clog 2 (64 * r * Δ + 1) +
              2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * r * Δ + 1) * 10 * Δ *
                (Nat.sqrt (2 * r) + 1) + 2) + 5) := by
            rw [pow_add, pow_add]
            ring
        _ = (2 : ℝ) ^ dr23Phi Δ r := rfl
    have hwm_nn : 0 ≤ dr23WeightM r Δ i := (dr23WeightM_pos r Δ i hr hΔ).le
    calc ((A.card * B.card : Nat) : ℝ)
        ≤ 2 * (P.card : ℝ) := h1
      _ ≤ 2 * (2 * dr23WeightM r Δ i * (4 : ℝ) ^ k * g_size ω) := by gcongr
      _ ≤ 2 * (2 * dr23WeightM r Δ i * (4 : ℝ) ^ k * (8 * ((A'.card * B'.card : Nat) : ℝ))) := by
          gcongr
      _ = ((A'.card * B'.card : Nat) : ℝ) * (32 * dr23WeightM r Δ i * (4 : ℝ) ^ k) := by ring
      _ ≤ ((A'.card * B'.card : Nat) : ℝ) * ((2 ^ dr23Phi Δ r : Nat) : ℝ) :=
          mul_le_mul_of_nonneg_left h2pow32 (Nat.cast_nonneg _)
      _ = ((A'.card * B'.card * 2 ^ dr23Phi Δ r : Nat) : ℝ) := (Nat.cast_mul _ _).symm
  refine ⟨A', B', i, hA'_sub.trans (Finset.filter_subset _ _),
    hB'_sub.trans ((Finset.filter_subset _ _).trans hB₀_sub), hA'_ne, hB'_ne, hmono, ?_⟩
  exact_mod_cast hAB_real

/-! ## Section 5: Closed-Form Potential Bound for `dr23Phi` and `shiftedHalvingCCBound` -/

/-- Explicit `Δ`-dependent coefficient `dr23PhiCoeff Δ` showing
`dr23Phi Δ s ≤ dr23PhiCoeff Δ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2)`. -/
def dr23PhiCoeff (Δ : Nat) : Nat :=
  (8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) +
    40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) + 9

/-- Linear-in-`√s * log(s + 2)` bound on `dr23Phi Δ s` matching
`boundedHalvingCCBound_le_of_phi_bound`. -/
theorem dr23Phi_le_coeff_mul_sqrt_clog (Δ s : Nat) :
    dr23Phi Δ s ≤ dr23PhiCoeff Δ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by
  have hclog_s_pos : 1 ≤ Nat.clog 2 (s + 2) := by
    by_contra h0
    have hle : Nat.clog 2 (s + 2) ≤ 0 := by omega
    have hpow := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle
    omega
  have hsqrt_pos : 1 ≤ Nat.sqrt s + 1 := by omega
  have hclog_prod : Nat.clog 2 (64 * s * Δ + 1) ≤
      (Nat.clog 2 (64 * Δ + 1) + 1) * Nat.clog 2 (s + 2) := by
    have hmul_le : 64 * s * Δ + 1 ≤ (64 * Δ + 1) * (s + 2) := by nlinarith
    have hc1 : Nat.clog 2 (64 * s * Δ + 1) ≤ Nat.clog 2 ((64 * Δ + 1) * (s + 2)) :=
      Nat.clog_mono_right 2 hmul_le
    have hc2 : Nat.clog 2 ((64 * Δ + 1) * (s + 2)) ≤
        Nat.clog 2 (64 * Δ + 1) + Nat.clog 2 (s + 2) := by
      refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    have hle3 : Nat.clog 2 (64 * Δ + 1) ≤ Nat.clog 2 (64 * Δ + 1) * Nat.clog 2 (s + 2) :=
      Nat.le_mul_of_pos_right _ hclog_s_pos
    calc Nat.clog 2 (64 * s * Δ + 1)
        ≤ Nat.clog 2 (64 * Δ + 1) + Nat.clog 2 (s + 2) := hc1.trans hc2
      _ ≤ Nat.clog 2 (64 * Δ + 1) * Nat.clog 2 (s + 2) + 1 * Nat.clog 2 (s + 2) := by omega
      _ = (Nat.clog 2 (64 * Δ + 1) + 1) * Nat.clog 2 (s + 2) := by ring
  have hsqrt_2s : Nat.sqrt (2 * s) + 1 ≤ 2 * (Nat.sqrt s + 1) := by
    have hlt : 2 * s < (2 * (Nat.sqrt s + 1)) ^ 2 := by
      have hs := Nat.lt_succ_sqrt s
      nlinarith
    have hsq_lt : Nat.sqrt (2 * s) < 2 * (Nat.sqrt s + 1) :=
      Nat.sqrt_lt'.mpr (by simpa [sq] using hlt)
    omega
  have hterm1 : (8 * Δ) ^ Δ * Nat.clog 2 (64 * s * Δ + 1) ≤
      (8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by
    calc (8 * Δ) ^ Δ * Nat.clog 2 (64 * s * Δ + 1)
        ≤ (8 * Δ) ^ Δ * ((Nat.clog 2 (64 * Δ + 1) + 1) * Nat.clog 2 (s + 2)) :=
          Nat.mul_le_mul_left _ hclog_prod
      _ = (8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) * 1 * Nat.clog 2 (s + 2) := by ring
      _ ≤ (8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) * (Nat.sqrt s + 1) *
            Nat.clog 2 (s + 2) := by gcongr
  have hterm2 : 2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
        (Nat.sqrt (2 * s) + 1) + 2) + 5 ≤
      (40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) + 9) *
        (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by
    have hm : 2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
          (Nat.sqrt (2 * s) + 1)) ≤
        40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) *
          (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by
      calc 2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
            (Nat.sqrt (2 * s) + 1))
          ≤ 2 * (((8 * Δ) ^ Δ + 1) * ((Nat.clog 2 (64 * Δ + 1) + 1) * Nat.clog 2 (s + 2)) *
              10 * Δ * (2 * (Nat.sqrt s + 1))) := by gcongr
        _ = 40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) *
              (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by ring
    have hc9 : 9 ≤ 9 * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by nlinarith
    calc 2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
            (Nat.sqrt (2 * s) + 1) + 2) + 5
        = 2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
            (Nat.sqrt (2 * s) + 1)) + 9 := by ring
      _ ≤ 40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) *
            (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) + 9 * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) :=
          Nat.add_le_add hm hc9
      _ = (40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) + 9) *
            (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by ring
  dsimp only [dr23Phi, dr23PhiCoeff]
  calc (8 * Δ) ^ Δ * Nat.clog 2 (64 * s * Δ + 1) +
        (2 * (((8 * Δ) ^ Δ + 1) * Nat.clog 2 (64 * s * Δ + 1) * 10 * Δ *
          (Nat.sqrt (2 * s) + 1) + 2) + 5)
      ≤ (8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) +
          (40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) + 9) *
            (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := Nat.add_le_add hterm1 hterm2
    _ = ((8 * Δ) ^ Δ * (Nat.clog 2 (64 * Δ + 1) + 1) +
          40 * Δ * ((8 * Δ) ^ Δ + 1) * (Nat.clog 2 (64 * Δ + 1) + 1) + 9) *
          (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) := by ring

private theorem five_sqrt_shifted_le (r : Nat) (hr : 64 ≤ r) :
    5 * Nat.sqrt ((r + 3) / 2) ≤ 4 * Nat.sqrt r + 4 := by
  have hsq1 : Nat.sqrt ((r + 3) / 2) ^ 2 ≤ (r + 3) / 2 := by
    rw [sq]; exact Nat.sqrt_le _
  have hup : 25 * ((r + 3) / 2) < 16 * r := by omega
  have h16 : r < (Nat.sqrt r + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt r
  have hbound : (5 * Nat.sqrt ((r + 3) / 2)) ^ 2 < (4 * Nat.sqrt r + 4) ^ 2 := by
    calc (5 * Nat.sqrt ((r + 3) / 2)) ^ 2 = 25 * Nat.sqrt ((r + 3) / 2) ^ 2 := by ring
      _ ≤ 25 * ((r + 3) / 2) := Nat.mul_le_mul_left 25 hsq1
      _ < 16 * r := hup
      _ < 16 * (Nat.sqrt r + 1) ^ 2 := by nlinarith
      _ = (4 * Nat.sqrt r + 4) ^ 2 := by ring
  nlinarith

private theorem shiftedHalvingCCBound_sub_two_inv (φ : Nat → Nat) (C₁ Δ : Nat)
    (hφ : ∀ s, φ s ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2)) :
    ∀ r : Nat, shiftedHalvingCCBound φ Δ r ≤
      40 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.sqrt r * Nat.clog 2 (r + 2) +
      160 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 (r - 2) +
      6 * Nat.clog 2 (Δ + 1) := by
  let b := Nat.clog 2 (Δ + 1)
  let C₂ := Nat.clog 2 (b + 1) + 2
  let M := C₁ + C₂ + 1
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      by_cases hr5 : r ≤ 5
      · rcases r with _ | r'
        · simp [shiftedHalvingCCBound]
        · rw [shiftedHalvingCCBound]
          simp only [eq_true hr5, eq_false (Nat.add_one_ne_zero r'), ite_true, ite_false]
          have heq : (r' + 1 + 1) * b ≤ 6 * b := Nat.mul_le_mul_right b (by omega)
          dsimp only [M, b] at heq ⊢
          omega
      · have hs6 : 6 ≤ r := by omega
        let s' := (r + 3) / 2
        have hs'_lt : s' < r := (lemma5_shifted_halving_arith r hs6).1
        have hih := ih s' hs'_lt
        have hclog_s' : Nat.clog 2 (s' + 2) ≤ Nat.clog 2 (r + 2) :=
          Nat.clog_mono_right 2 (by dsimp [s']; omega)
        have hclog_sub2_step : Nat.clog 2 (r - 2) = Nat.clog 2 (s' - 2) + 1 := by
          rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < r - 2)]
          congr 2
          dsimp [s']
          omega
        have hstep_cost :
            2 * (φ r + Nat.clog 2 (2 * r * b + 2)) ≤
              2 * C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) + 2 * (C₁ + C₂) * Nat.clog 2 (r + 2) := by
          have h1 := hφ r
          have h2 := clog2_two_mul_add_two_le r b
          have h3 : 2 ≤ Nat.clog 2 (r + 2) := by
            by_contra hlt
            have hle1 : Nat.clog 2 (r + 2) ≤ 1 := by omega
            have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle1
            omega
          have h4 : Nat.clog 2 (r + 2) + C₂ ≤ C₂ * Nat.clog 2 (r + 2) := by
            have h2c : 2 ≤ C₂ := by dsimp [C₂]; omega
            nlinarith
          have h5 : φ r + Nat.clog 2 (2 * r * b + 2) ≤
              C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) + (C₁ + C₂) * Nat.clog 2 (r + 2) := by
            calc φ r + Nat.clog 2 (2 * r * b + 2)
                ≤ C₁ * (Nat.sqrt r + 1) * Nat.clog 2 (r + 2) + (Nat.clog 2 (r + 2) + C₂) :=
                  Nat.add_le_add h1 h2
              _ ≤ C₁ * (Nat.sqrt r + 1) * Nat.clog 2 (r + 2) + C₂ * Nat.clog 2 (r + 2) :=
                  Nat.add_le_add_left h4 _
              _ = C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) + (C₁ + C₂) * Nat.clog 2 (r + 2) := by
                  ring
          nlinarith
        have hrec_eq : shiftedHalvingCCBound φ Δ r =
            shiftedHalvingCCBound φ Δ s' + 2 * (φ r + Nat.clog 2 (2 * r * b + 2)) := by
          dsimp [s', b]
          rw [shiftedHalvingCCBound]
          simp [hr5]
        rw [hrec_eq]
        have hM_def : M = C₁ + Nat.clog 2 (b + 1) + 3 := by dsimp [M, C₂]; omega
        change shiftedHalvingCCBound φ Δ s' + 2 * (φ r + Nat.clog 2 (2 * r * b + 2)) ≤
          40 * M * Nat.sqrt r * Nat.clog 2 (r + 2) + 160 * M * Nat.clog 2 (r - 2) + 6 * b
        change shiftedHalvingCCBound φ Δ s' ≤
          40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) + 160 * M * Nat.clog 2 (s' - 2) + 6 * b at hih
        by_cases hr64 : 64 ≤ r
        · have hsqrt_ge8 : 8 ≤ Nat.sqrt r := by rw [Nat.le_sqrt]; omega
          have h10 : 10 * Nat.sqrt s' ≤ 9 * Nat.sqrt r := by
            have h5 := five_sqrt_shifted_le r hr64
            dsimp [s'] at h5 ⊢
            omega
          have hmain_term :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) ≤
                36 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
            calc 40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2)
                = 4 * M * (10 * Nat.sqrt s') * Nat.clog 2 (s' + 2) := by ring
              _ ≤ 4 * M * (9 * Nat.sqrt r) * Nat.clog 2 (r + 2) := by gcongr
              _ = 36 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by ring
          have hadd_term :
              2 * (C₁ + C₂) * Nat.clog 2 (r + 2) ≤ M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
            have hcc : 2 * (C₁ + C₂) ≤ 8 * M := by dsimp [M]; omega
            calc 2 * (C₁ + C₂) * Nat.clog 2 (r + 2)
                ≤ (8 * M) * Nat.clog 2 (r + 2) := Nat.mul_le_mul_right _ hcc
              _ = M * 8 * Nat.clog 2 (r + 2) := by ring
              _ ≤ M * Nat.sqrt r * Nat.clog 2 (r + 2) := by gcongr
          have h2c1 : 2 * C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) ≤
              2 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
            have hc1m : C₁ ≤ M := by dsimp [M]; omega
            gcongr
          have h160_le : 160 * M * Nat.clog 2 (s' - 2) ≤ 160 * M * Nat.clog 2 (r - 2) := by
            have : Nat.clog 2 (s' - 2) ≤ Nat.clog 2 (r - 2) := by
              rw [hclog_sub2_step]; omega
            gcongr
          have hsum_main :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) +
                2 * (φ r + Nat.clog 2 (2 * r * b + 2)) ≤
                40 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
            calc 40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) +
                  2 * (φ r + Nat.clog 2 (2 * r * b + 2))
                ≤ 36 * M * Nat.sqrt r * Nat.clog 2 (r + 2) +
                    (2 * C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) +
                      2 * (C₁ + C₂) * Nat.clog 2 (r + 2)) :=
                  Nat.add_le_add hmain_term hstep_cost
              _ ≤ 36 * M * Nat.sqrt r * Nat.clog 2 (r + 2) +
                    (2 * M * Nat.sqrt r * Nat.clog 2 (r + 2) +
                      M * Nat.sqrt r * Nat.clog 2 (r + 2)) :=
                  Nat.add_le_add_left (Nat.add_le_add h2c1 hadd_term) _
              _ = 39 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by ring
              _ ≤ 40 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
                  have : 39 ≤ 40 := by decide
                  gcongr
          omega
        · have hs_lt64 : r ≤ 63 := by omega
          have hsqrt_s : Nat.sqrt r ≤ 7 := by
            by_contra hgt
            have h8 : 8 ≤ Nat.sqrt r := by omega
            rw [Nat.le_sqrt] at h8
            omega
          have hclog_s65 : Nat.clog 2 (r + 2) ≤ 7 :=
            (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
          have hstep_small : 2 * (φ r + Nat.clog 2 (2 * r * b + 2)) ≤ 112 * M := by
            have hc1m : C₁ ≤ M := by dsimp [M]; omega
            have hc2m : C₁ + C₂ ≤ M := by dsimp [M]; omega
            calc 2 * (φ r + Nat.clog 2 (2 * r * b + 2))
                ≤ 2 * C₁ * Nat.sqrt r * Nat.clog 2 (r + 2) +
                    2 * (C₁ + C₂) * Nat.clog 2 (r + 2) := hstep_cost
              _ ≤ 2 * M * 7 * 7 + 2 * M * 7 := by gcongr
              _ = 112 * M := by ring
          have hmain_mono :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) ≤
                40 * M * Nat.sqrt r * Nat.clog 2 (r + 2) := by
            have hsq : Nat.sqrt s' ≤ Nat.sqrt r := Nat.sqrt_le_sqrt hs'_lt.le
            gcongr
          have h112_le : 160 * M * Nat.clog 2 (s' - 2) + 112 * M ≤
              160 * M * Nat.clog 2 (r - 2) := by
            calc 160 * M * Nat.clog 2 (s' - 2) + 112 * M
                ≤ 160 * M * Nat.clog 2 (s' - 2) + 160 * M := by gcongr; omega
              _ = 160 * M * (Nat.clog 2 (s' - 2) + 1) := by ring
              _ = 160 * M * Nat.clog 2 (r - 2) := by rw [← hclog_sub2_step]
          omega

/-- Closed-form potential bound for `shiftedHalvingCCBound` (matching Defect 1's repaired
`r ≤ 5` base case + `r ≥ 6` step `(r + 3) / 2`). -/
theorem shiftedHalvingCCBound_le_of_phi_bound (φ : Nat → Nat) (C₁ Δ : Nat)
    (hφ : ∀ s, φ s ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2)) :
    ∀ r : Nat, shiftedHalvingCCBound φ Δ r ≤
      40 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.sqrt r * Nat.clog 2 (r + 2) +
      160 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 r +
      6 * Nat.clog 2 (Δ + 1) := by
  intro r
  have h1 := shiftedHalvingCCBound_sub_two_inv φ C₁ Δ hφ r
  have h2 : Nat.clog 2 (r - 2) ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (Nat.sub_le r 2)
  calc shiftedHalvingCCBound φ Δ r
      ≤ 40 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.sqrt r * Nat.clog 2 (r + 2) +
          160 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 (r - 2) +
          6 * Nat.clog 2 (Δ + 1) := h1
    _ ≤ 40 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.sqrt r * Nat.clog 2 (r + 2) +
          160 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 r +
          6 * Nat.clog 2 (Δ + 1) := by gcongr

/-- **DR23 Main Communication Complexity Theorem (`dr23_bounded_integral_cc_upper_bound`):**
Every `[0, Δ]`-valued matrix `M : X → Y → Nat` of real rank `r = natMatRank M` has a deterministic
communication protocol of cost at most `shiftedHalvingCCBound (dr23Phi Δ) Δ r ≤ O_Δ(√r log r)`.
Also gives the tight `(r+1)/2`-halving counterpart via `nisan_wigderson_bounded_protocol`. -/
theorem dr23_bounded_integral_cc_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Nat) (Δ : Nat) (hbd : ∀ x y, M x y ≤ Δ) :
    HasCCCost M
      (40 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
        Nat.sqrt (natMatRank M) * Nat.clog 2 (natMatRank M + 2) +
      160 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
        Nat.clog 2 (natMatRank M) +
      6 * Nat.clog 2 (Δ + 1)) := by
  classical
  by_cases hΔ : Δ = 0
  · refine ⟨.leaf 0, by simp [DetCommProtocol.ccCost], fun x y => ?_⟩
    simp only [DetCommProtocol.eval]
    have := hbd x y
    omega
  · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ
    have hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
        2 ≤ subNatMatRank M A B →
        ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
          A.card * B.card ≤ A'.card * B'.card * 2 ^ dr23Phi Δ (subNatMatRank M A B) := by
      intro A B hAne hBne hr2
      exact dr23_monochromatic_subrectangle M Δ hΔ1 A B hAne hBne
        (fun x _ y _ => hbd x y) (by omega)
    obtain ⟨proto, hcost, heval⟩ := defect1_shifted_halving_protocol M Δ hbd (dr23Phi Δ)
      (dr23Phi_mono Δ) hRect
    have hpot := shiftedHalvingCCBound_le_of_phi_bound (dr23Phi Δ) (dr23PhiCoeff Δ) Δ
      (dr23Phi_le_coeff_mul_sqrt_clog Δ) (natMatRank M)
    exact ⟨proto, hcost.trans hpot, heval⟩

/-- Tight `(r + 1) / 2` companion communication bound using `nisan_wigderson_bounded_protocol`
with explicit `2 * Nat.clog 2 (Δ + 1)` additive base term. -/
theorem dr23_bounded_integral_cc_tight_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Nat) (Δ : Nat) (hbd : ∀ x y, M x y ≤ Δ) :
    HasCCCost M
      (40 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
        Nat.sqrt (natMatRank M) * Nat.clog 2 (natMatRank M + 2) +
      84 * (dr23PhiCoeff Δ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) *
        Nat.clog 2 (natMatRank M) +
      2 * Nat.clog 2 (Δ + 1)) := by
  classical
  by_cases hΔ : Δ = 0
  · refine ⟨.leaf 0, by simp [DetCommProtocol.ccCost], fun x y => ?_⟩
    simp only [DetCommProtocol.eval]
    have := hbd x y
    omega
  · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ
    have hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
        2 ≤ subNatMatRank M A B →
        ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
          A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
          A.card * B.card ≤ A'.card * B'.card * 2 ^ dr23Phi Δ (subNatMatRank M A B) := by
      intro A B hAne hBne hr2
      exact dr23_monochromatic_subrectangle M Δ hΔ1 A B hAne hBne
        (fun x _ y _ => hbd x y) (by omega)
    obtain ⟨proto, hcost, heval⟩ := nisan_wigderson_bounded_protocol M Δ hbd (dr23Phi Δ)
      (dr23Phi_mono Δ) hRect
    have hpot := boundedHalvingCCBound_le_of_phi_bound (dr23Phi Δ) (dr23PhiCoeff Δ) Δ
      (dr23Phi_le_coeff_mul_sqrt_clog Δ) (natMatRank M)
    exact ⟨proto, hcost.trans hpot, heval⟩

end PNP.BoundedSlackGaussianRoundingCore
