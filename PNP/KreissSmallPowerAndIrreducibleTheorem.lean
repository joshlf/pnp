/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kreiss Matrix Theorem (Dimension & Time-Finite Branches), Matrix Irreducibility, and Bauer–Fike

This module establishes complete, standalone Mathlib proofs for three central pillars of matrix
stability and eigenvalue perturbation theory:

1. **Spijker's Arc-Length Lemma (`spijker_rational_arc_length_le`, `Spijker '91`,
   `doi:10.1007/BF01933268`) and Annular Circle-Integral Invariance
   (`circleIntegral_eq_of_differentiableOn_annulus`)**:
   - Cauchy–Crofton directional averaging, conjugated reciprocal polynomials on `|z| = r`,
     critical-point total variation, and sharpness witness `p(z) = z ^ n`, `q(z) = 1`.

2. **Full Two-Branch Discrete Kreiss Matrix Theorem (`Kreiss '62`, `doi:10.1007/BF01957330`;
   `LeVeque–Trefethen '84`, `doi:10.1007/BF01934916`; `Trefethen–Embree '05`,
   `doi:10.1515/9780691213101`)**:
   - Forward resolvent bound (`resolvent_le_of_power_bounded`, `matrix_resolvent_le_of_power_bounded`),
     discrete Kreiss constant `kreissConstant` (`1 ≤ kreissConstant A`), Spijker dimension-linear
     bound `‖A ^ n‖ ≤ e · |ι| · K(A)` (`kreiss_upper_spijker_power_bound`), direct Cauchy
     time-finite bound `‖A ^ n‖ ≤ e · C · (n + 1)` on `|z| = 1 + 1 / (n + 1)`
     (`kreiss_upper_cauchy_time_bound`), and the combined two-branch min theorem
     `matrix_pow_le_of_resolvent_bound`:
     `‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)`.
   - Concrete `LeVeque–Trefethen '84` `Fin 2` non-normal Jordan transient-growth witness
     (`leveque_trefethen_fin_two_transient_witness`).

3. **Matrix Support Irreducibility, Permutation Block-Triangular Characterization, Varga (2000),
   and Bauer–Fike (1960)**:
   - `IsSupportIrreducible`, cut characterization (`isSupportIrreducible_iff_cut`),
     `isSupportIrreducible_iff_no_zero_lower_block`, and full permutation-matrix block upper
     triangular equivalence `isSupportIrreducible_iff_no_permuted_zero_lower_block` over
     `[RCLike 𝕜]`.
   - `Varga '00` (`doi:10.1007/978-3-642-05156-2`) irreducibly diagonally dominant nonsingularity
     (`varga_irreducible_diagonally_dominant_isUnit`).
   - `Bauer–Fike '60` (`doi:10.1007/BF01386217`) normal operator resolvent/perturbation/Hausdorff
     theorems (`bauer_fike_norm_ringInverse_le`, `bauer_fike_infDist_le`, `bauer_fike_diagonalizable`,
     `bauer_fike_hausdorffDist_isSelfAdjoint`).
-/

namespace PNP.KreissSmallPowerAndIrreducibleTheorem

universe u_idx

open Filter Matrix MeasureTheory Metric Polynomial Relation Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ## Section 1: Spijker's Arc-Length Lemma and Annular Circle-Integral Invariance -/

section SpijkerArcLength

private lemma integral_abs_cos_two_pi :
    ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos φ| = 4 := by
  have hcont : Continuous fun φ : ℝ ↦ |Real.cos φ| := Real.continuous_cos.abs
  have h1 : ∫ φ in (0 : ℝ)..Real.pi / 2, |Real.cos φ| = 1 := by
    have hcongr :
        ∫ φ in (0 : ℝ)..Real.pi / 2, |Real.cos φ| = ∫ φ in (0 : ℝ)..Real.pi / 2, Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have h2 : ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, |Real.cos φ| = 2 := by
    have hcongr :
        ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, |Real.cos φ| =
          ∫ φ in (Real.pi / 2)..3 * Real.pi / 2, -Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hneg : Real.cos φ ≤ 0 := by
        have hshift : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi]
          ring
        rw [hshift]
        exact neg_nonpos.mpr
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
      exact abs_of_nonpos hneg
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hsin3, Real.sin_pi_div_two]
    norm_num
  have h3 : ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, |Real.cos φ| = 1 := by
    have hcongr :
        ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, |Real.cos φ| =
          ∫ φ in (3 * Real.pi / 2)..2 * Real.pi, Real.cos φ := by
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hpos : 0 ≤ Real.cos φ := by
        have hshift : Real.cos φ = Real.cos (φ - 2 * Real.pi) := by
          rw [Real.cos_sub_two_pi]
        rw [hshift]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩
      exact abs_of_nonneg hpos
    rw [hcongr, integral_cos]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hsin3]
    norm_num
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (3 * Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma integral_abs_re_exp_neg_mul_I (w : ℂ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, |(Complex.exp (-(φ : ℂ) * Complex.I) * w).re| = 4 * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  · set α : ℝ := Complex.arg w
    have hpolar : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hre (φ : ℝ) :
        |(Complex.exp (-(φ : ℂ) * Complex.I) * w).re| = ‖w‖ * |Real.cos (φ - α)| := by
      conv_lhs => rw [hpolar]
      have hmul :
          Complex.exp (-(φ : ℂ) * Complex.I) * ((‖w‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
            (‖w‖ : ℂ) * Complex.exp (((α - φ : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, abs_mul, abs_of_nonneg (norm_nonneg w),
        show α - φ = -(φ - α) by ring, Real.cos_neg]
    simp_rw [hre]
    rw [intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun φ : ℝ ↦ |Real.cos φ|) (2 * Real.pi) := fun φ ↦ by
      simp [Real.cos_add_two_pi]
    have hshift :
        ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos (φ - α)| =
          ∫ φ in (0 : ℝ)..2 * Real.pi, |Real.cos φ| := by
      rw [intervalIntegral.integral_comp_sub_right (fun x ↦ |Real.cos x|) α]
      simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-α) 0
    rw [hshift, integral_abs_cos_two_pi]
    ring

private noncomputable def conjRecipPoly (p : ℂ[X]) (r : ℝ) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (star (p.coeff j) * (r : ℂ) ^ (2 * j)) * Polynomial.X ^ (n - j)

private lemma natDegree_conjRecipPoly_le (p : ℂ[X]) (r : ℝ) (n : ℕ) :
    (conjRecipPoly p r n).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n j)

private lemma eval_conjRecipPoly_circleMap {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (r θ : ℝ) :
    (conjRecipPoly p r n).eval (circleMap 0 r θ) =
      (circleMap 0 r θ) ^ n * star (p.eval (circleMap 0 r θ)) := by
  set z : ℂ := circleMap 0 r θ
  have hz_mul_star : z * star z = (r : ℂ) ^ 2 := by
    have h1 : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [z, circleMap]
    have h2 : star z = (r : ℂ) * Complex.exp ((θ : ℂ) * -Complex.I) := by
      rw [h1, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
    rw [h2, h1]
    calc
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          ((r : ℂ) * Complex.exp ((θ : ℂ) * -Complex.I))
          = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp ((θ : ℂ) * -Complex.I)) := by ring
      _ = (r : ℂ) ^ 2 * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
      _ = (r : ℂ) ^ 2 := by simp
  change (conjRecipPoly p r n).eval z = z ^ n * star (p.eval z)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), star_sum, Finset.mul_sum]
  rw [conjRecipPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, star_mul', star_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : z ^ n * (star z) ^ j = (r : ℂ) ^ (2 * j) * z ^ (n - j) := by
    calc
      z ^ n * (star z) ^ j = z ^ (n - j + j) * (star z) ^ j := by rw [Nat.sub_add_cancel hjn]
      _ = z ^ (n - j) * (z * star z) ^ j := by rw [pow_add, mul_pow]; ring
      _ = z ^ (n - j) * ((r : ℂ) ^ 2) ^ j := by rw [hz_mul_star]
      _ = (r : ℂ) ^ (2 * j) * z ^ (n - j) := by rw [← pow_mul]; ring
  calc
    star (p.coeff j) * (r : ℂ) ^ (2 * j) * z ^ (n - j)
        = star (p.coeff j) * ((r : ℂ) ^ (2 * j) * z ^ (n - j)) := by ring
    _ = star (p.coeff j) * (z ^ n * (star z) ^ j) := by rw [hpow]
    _ = z ^ n * (star (p.coeff j) * (star z) ^ j) := by ring

private lemma injOn_circleMap_Ioo {r : ℝ} (hr : 0 < r) :
    Set.InjOn (circleMap 0 r) (Set.Ioo 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [circleMap, zero_add] at heq
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ hrC heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₂.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.2, h₂.1]
  rw [hk0] at hk_real
  simpa using hk_real

private lemma intervalIntegral_abs_deriv_eq_abs_sub_of_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hdiff : ∀ θ ∈ Set.Icc a b, HasDerivAt g (deriv g θ) θ)
    (hcont : ContinuousOn (deriv g) (Set.Icc a b))
    (hne : ∀ θ ∈ Set.Ioo a b, deriv g θ ≠ 0) :
    ∫ θ in a..b, |deriv g θ| = |g b - g a| := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hftc : ∫ θ in a..b, deriv g θ = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ hdiff θ (by rwa [Set.uIcc_of_le hab] at hθ))
        (hcont.intervalIntegrable_of_Icc hab)
    have hmid_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hne _ hmid_mem) with hneg | hpos
    · have hall_neg : ∀ θ ∈ Set.Icc a b, deriv g θ ≤ 0 := by
        intro θ hθ
        by_contra hgt
        push Not at hgt
        rcases le_or_gt θ ((a + b) / 2) with hle | hgt'
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g ((a + b) / 2)) (deriv g θ) := ⟨hneg, hgt⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo' hle
              (hcont.mono fun x hx ↦ ⟨le_trans hθ.1 hx.1, le_trans hx.2 hmid_mem.2.le⟩) hmem0
          exact hne c ⟨lt_of_le_of_lt hθ.1 hc_mem.1, lt_trans hc_mem.2 hmid_mem.2⟩ hc0
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g ((a + b) / 2)) (deriv g θ) := ⟨hneg, hgt⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo hgt'.le
              (hcont.mono fun x hx ↦ ⟨le_trans hmid_mem.1.le hx.1, le_trans hx.2 hθ.2⟩) hmem0
          exact hne c ⟨lt_trans hmid_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hθ.2⟩ hc0
      have habs : ∫ θ in a..b, |deriv g θ| = ∫ θ in a..b, -deriv g θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hab] at hθ
        exact abs_of_nonpos (hall_neg θ hθ)
      rw [habs, intervalIntegral.integral_neg, hftc]
      have hnonpos : g b - g a ≤ 0 := by
        have hpos_neg : 0 ≤ ∫ θ in a..b, -deriv g θ :=
          intervalIntegral.integral_nonneg hab (fun θ hθ ↦ neg_nonneg.mpr (hall_neg θ hθ))
        rw [intervalIntegral.integral_neg, hftc] at hpos_neg
        linarith
      rw [abs_of_nonpos hnonpos]
    · have hall_pos : ∀ θ ∈ Set.Icc a b, 0 ≤ deriv g θ := by
        intro θ hθ
        by_contra hlt'
        push Not at hlt'
        rcases le_or_gt θ ((a + b) / 2) with hle | hgt'
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g θ) (deriv g ((a + b) / 2)) := ⟨hlt', hpos⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo hle
              (hcont.mono fun x hx ↦ ⟨le_trans hθ.1 hx.1, le_trans hx.2 hmid_mem.2.le⟩) hmem0
          exact hne c ⟨lt_of_le_of_lt hθ.1 hc_mem.1, lt_trans hc_mem.2 hmid_mem.2⟩ hc0
        · have hmem0 : (0 : ℝ) ∈ Set.Ioo (deriv g θ) (deriv g ((a + b) / 2)) := ⟨hlt', hpos⟩
          obtain ⟨c, hc_mem, hc0⟩ :=
            intermediate_value_Ioo' hgt'.le
              (hcont.mono fun x hx ↦ ⟨le_trans hmid_mem.1.le hx.1, le_trans hx.2 hθ.2⟩) hmem0
          exact hne c ⟨lt_trans hmid_mem.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hθ.2⟩ hc0
      have habs : ∫ θ in a..b, |deriv g θ| = ∫ θ in a..b, deriv g θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le hab] at hθ
        exact abs_of_nonneg (hall_pos θ hθ)
      rw [habs, hftc]
      have hnonneg : 0 ≤ g b - g a := by
        rw [← hftc]
        exact intervalIntegral.integral_nonneg hab (fun θ hθ ↦ hall_pos θ hθ)
      rw [abs_of_nonneg hnonneg]

private lemma intervalIntegral_sum_chain {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
      ∫ θ in (t 0)..(t (Fin.last m)), f θ =
        ∑ j : Fin m, ∫ θ in (t j.castSucc)..(t j.succ), f θ
  | 0, t => by simp
  | m + 1, t => by
    rw [Fin.sum_univ_castSucc]
    have ih := intervalIntegral_sum_chain hf m (fun k ↦ t k.castSucc)
    simp only [Fin.castSucc_zero, ← Fin.succ_castSucc] at ih
    rw [← ih, Fin.succ_last]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) _ _) (hf.intervalIntegrable (μ := volume) _ _)).symm

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ j ∈ s, IntegrableOn (f j) S volume) :
    IntegrableOn (fun c ↦ ∑ j ∈ s, f j c) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun c ↦ ∑ j ∈ insert a s, f j c) = fun c ↦ f a c + ∑ j ∈ s, f j c := by
      ext c
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ j ∈ s, IntegrableOn (f j) S volume) :
    ∫ c in S, (∑ j ∈ s, f j c) = ∑ j ∈ s, ∫ c in S, f j c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun c ↦ ∑ j ∈ insert a s, f j c) = fun c ↦ f a c + ∑ j ∈ s, f j c := by
      ext c
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrableOn_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert ha]

private lemma integral_abs_deriv_le_of_finite_zeros {g : ℝ → ℝ} {M : ℝ} {N : ℕ}
    (hM : 0 ≤ M)
    (hg_diff : ∀ θ : ℝ, HasDerivAt g (deriv g θ) θ)
    (hg'_cont : Continuous (deriv g))
    (hg_bound : ∀ θ : ℝ, |g θ| ≤ M)
    (hzeros_fin : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0}.Finite)
    (hlevel : ∀ c : ℝ, ∀ S : Finset ℝ,
      (∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c) → S.card ≤ N) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| ≤ (N : ℝ) * (2 * M) := by
  let Z : Finset ℝ := hzeros_fin.toFinset ∪ {0, 2 * Real.pi}
  have h0Z : (0 : ℝ) ∈ Z := Finset.mem_union_right _ (by simp)
  have h2piZ : (2 * Real.pi : ℝ) ∈ Z := Finset.mem_union_right _ (by simp)
  have hZ_sub : ∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact (hzeros_fin.mem_toFinset.mp hx1).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨by positivity, le_rfl⟩
  let L : List ℝ := Z.sort (· ≤ ·)
  have hL_len_ge : 2 ≤ L.length := by
    have hne : (0 : ℝ) ≠ 2 * Real.pi := by positivity
    have hcard : 2 ≤ Z.card := by
      have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ Z := Finset.subset_union_right
      exact le_trans (by simp [hne]) (Finset.card_le_card hsub)
    simpa [L] using hcard
  obtain ⟨m, hm_len⟩ : ∃ m : ℕ, L.length = m + 1 := ⟨L.length - 1, by omega⟩
  let t : Fin (m + 1) → ℝ := fun k ↦ L[k.1]'(by omega)
  have ht_strict : StrictMono t := by
    intro i j hij
    have hle : L.Pairwise (· ≤ ·) := Z.pairwise_sort (· ≤ ·)
    have hnd : L.Nodup := Z.sort_nodup (· ≤ ·)
    have hsorted : L.Pairwise (· < ·) :=
      (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne
    exact List.pairwise_iff_getElem.mp hsorted i.1 j.1 (by omega) (by omega) hij
  have ht_mem (k : Fin (m + 1)) : t k ∈ Z := by
    have hmem : L[k.1]'(by omega) ∈ L := List.getElem_mem _
    exact (Finset.mem_sort (· ≤ ·)).mp hmem
  have ht0 : t 0 = 0 := by
    refine le_antisymm ?_ (hZ_sub _ (ht_mem 0)).1
    have h0L : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0Z
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem h0L
    have hi_le : 0 ≤ i := Nat.zero_le i
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · exact le_of_eq hLi
    · exact (ht_strict (show (0 : Fin (m + 1)) < ⟨i, by omega⟩ from hlt)).le.trans (le_of_eq hLi)
  have htm : t (Fin.last m) = 2 * Real.pi := by
    refine le_antisymm (hZ_sub _ (ht_mem (Fin.last m))).2 ?_
    have h2L : (2 * Real.pi : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h2piZ
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem h2L
    have hi_le : i ≤ m := by omega
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · exact le_of_eq hLi.symm
    · exact (le_of_eq hLi.symm).trans
        (ht_strict (show (⟨i, by omega⟩ : Fin (m + 1)) < Fin.last m from hlt)).le
  have hno_zero (j : Fin m) : ∀ θ ∈ Set.Ioo (t j.castSucc) (t j.succ), deriv g θ ≠ 0 := by
    intro θ hθ hzero
    have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨le_trans (hZ_sub _ (ht_mem j.castSucc)).1 hθ.1.le,
        le_trans hθ.2.le (hZ_sub _ (ht_mem j.succ)).2⟩
    have hθZ : θ ∈ Z := Finset.mem_union_left _ (hzeros_fin.mem_toFinset.mpr ⟨hθ_Icc, hzero⟩)
    have hθL : θ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hθZ
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hθL
    let kf : Fin (m + 1) := ⟨k, by omega⟩
    have h1 : t j.castSucc < t kf := by simpa [t, kf, hLk] using hθ.1
    have h2 : t kf < t j.succ := by simpa [t, kf, hLk] using hθ.2
    have hk1 : j.1 < k := ht_strict.lt_iff_lt.mp h1
    have hk2 : k < j.1 + 1 := ht_strict.lt_iff_lt.mp h2
    omega
  have hchain :
      ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| =
        ∑ j : Fin m, |g (t j.succ) - g (t j.castSucc)| := by
    rw [← ht0, ← htm, intervalIntegral_sum_chain hg'_cont.abs m t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact intervalIntegral_abs_deriv_eq_abs_sub_of_ne_zero
      (ht_strict (Fin.castSucc_lt_succ (i := j))).le
      (fun θ _ ↦ hg_diff θ) hg'_cont.continuousOn (hno_zero j)
  rw [hchain]
  let a : Fin m → ℝ := fun j ↦ min (g (t j.castSucc)) (g (t j.succ))
  let b : Fin m → ℝ := fun j ↦ max (g (t j.castSucc)) (g (t j.succ))
  have hsub_Icc (j : Fin m) : Set.Ioo (a j) (b j) ⊆ Set.Icc (-M) M := by
    intro c hc
    have h1 := abs_le.mp (hg_bound (t j.castSucc))
    have h2 := abs_le.mp (hg_bound (t j.succ))
    exact ⟨le_trans (le_min h1.1 h2.1) hc.1.le, le_trans hc.2.le (max_le h1.2 h2.2)⟩
  have hind_eq (j : Fin m) :
      |g (t j.succ) - g (t j.castSucc)| =
        ∫ c in Set.Icc (-M) M, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (hsub_Icc j), MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max)),
      max_sub_min_eq_abs, abs_sub_comm]
  have hint_ind (j : Fin m) :
      IntegrableOn ((Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (-M) M) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioo
  have hsum_int :
      ∑ j : Fin m, |g (t j.succ) - g (t j.castSucc)| =
        ∫ c in Set.Icc (-M) M,
          ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c := by
    simp_rw [hind_eq]
    exact (setIntegral_finset_sum_aux Finset.univ fun j _ ↦ hint_ind j).symm
  rw [hsum_int]
  have hpt_le (c : ℝ) :
      ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c ≤ (N : ℝ) := by
    classical
    let J : Finset (Fin m) := Finset.univ.filter fun j ↦ c ∈ Set.Ioo (a j) (b j)
    have hcard_eq :
        ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c = (J.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : c ∈ Set.Ioo (a j) (b j) <;> simp [hj]
    rw [hcard_eq]
    have hex (j : Fin m) (hj : j ∈ J) :
        ∃ θ ∈ Set.Ioo (t j.castSucc) (t j.succ), g θ = c := by
      have hc_mem : c ∈ Set.Ioo (a j) (b j) := (Finset.mem_filter.mp hj).2
      have hcont_g : ContinuousOn g (Set.Icc (t j.castSucc) (t j.succ)) :=
        fun θ _ ↦ (hg_diff θ).continuousAt.continuousWithinAt
      have hle_t : t j.castSucc ≤ t j.succ := (ht_strict (Fin.castSucc_lt_succ (i := j))).le
      rcases le_total (g (t j.castSucc)) (g (t j.succ)) with hgle | hgge
      · have hc' : c ∈ Set.Ioo (g (t j.castSucc)) (g (t j.succ)) := by
          simpa [a, b, min_eq_left hgle, max_eq_right hgle] using hc_mem
        exact intermediate_value_Ioo hle_t hcont_g hc'
      · have hc' : c ∈ Set.Ioo (g (t j.succ)) (g (t j.castSucc)) := by
          simpa [a, b, min_eq_right hgge, max_eq_left hgge] using hc_mem
        exact intermediate_value_Ioo' hle_t hcont_g hc'
    let pick : Fin m → ℝ := fun j ↦ if hj : j ∈ J then (hex j hj).choose else 0
    have hpick_mem (j : Fin m) (hj : j ∈ J) :
        pick j ∈ Set.Ioo (t j.castSucc) (t j.succ) ∧ g (pick j) = c := by
      simp only [pick, hj, ↓reduceDIte]
      exact (hex j hj).choose_spec
    have hpick_inj : Set.InjOn pick J := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hp1 := (hpick_mem j₁ hj₁).1
      have hp2 := (hpick_mem j₂ hj₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t j₁.succ ≤ t j₂.castSucc :=
          ht_strict.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
        linarith [hp1.2, hp2.1]
      · have hle : t j₂.succ ≤ t j₁.castSucc :=
          ht_strict.monotone (show j₂.succ ≤ j₁.castSucc from hgt)
        linarith [hp2.2, hp1.1]
    let S : Finset ℝ := J.image pick
    have hS_card : S.card = J.card := Finset.card_image_of_injOn hpick_inj
    have hS_prop : ∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c := by
      intro θ hθ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
      obtain ⟨hIoo, hgc⟩ := hpick_mem j hj
      refine ⟨⟨lt_of_le_of_lt (hZ_sub _ (ht_mem j.castSucc)).1 hIoo.1,
        lt_of_lt_of_le hIoo.2 (hZ_sub _ (ht_mem j.succ)).2⟩, hgc⟩
    exact_mod_cast (hS_card ▸ hlevel c S hS_prop)
  calc
    ∫ c in Set.Icc (-M) M,
        ∑ j : Fin m, (Set.Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)) c
        ≤ ∫ _c in Set.Icc (-M) M, (N : ℝ) :=
      MeasureTheory.setIntegral_mono_on
        (integrableOn_finset_sum_aux Finset.univ fun j _ ↦ hint_ind j)
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc (fun c _ ↦ hpt_le c)
    _ = (N : ℝ) * (2 * M) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring

/-- **Spijker's Lemma (1991, `doi:10.1007/BF01933268`):** for any complex polynomials
`p, q : ℂ[X]` of degree at most `n` such that `q` has no zeros on the circle `|z| = r` (`0 < r`)
and `‖p(z) / q(z)‖ ≤ M` on `|z| = r`, the arc length of `θ ↦ p(r e^{i θ}) / q(r e^{i θ})` over
`[0, 2π]` is at most `2 * π * n * M`. -/
theorem spijker_rational_arc_length_le {p q : ℂ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hq_ne : ∀ θ : ℝ, q.eval (circleMap 0 r θ) ≠ 0)
    (hbound : ∀ θ : ℝ, ‖p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)‖ ≤ M) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ ≤
      2 * Real.pi * (n : ℝ) * M := by
  let γ : ℝ → ℂ := fun θ ↦ p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)
  let W : ℂ[X] := Polynomial.X * (Polynomial.derivative p * q - p * Polynomial.derivative q)
  have hW_deg : W.natDegree ≤ 2 * n := by
    by_cases h0 : Polynomial.derivative p * q - p * Polynomial.derivative q = 0
    · simp [W, h0]
    · have hsub_deg : (Polynomial.derivative p * q - p * Polynomial.derivative q).natDegree ≤
          2 * n - 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 := Polynomial.natDegree_derivative_le p
          omega
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 := Polynomial.natDegree_derivative_le q
          omega
      have hpos_n : 1 ≤ 2 * n := by
        by_contra hn0
        have hn : n = 0 := by omega
        subst hn
        have hp0 : Polynomial.derivative p = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp), Polynomial.derivative_C]
        have hq0 : Polynomial.derivative q = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq), Polynomial.derivative_C]
        exact h0 (by simp [hp0, hq0])
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_X]
      omega
  have hγ_deriv (θ : ℝ) :
      HasDerivAt γ
        (Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2) θ := by
    have hcm : HasDerivAt (circleMap 0 r) (circleMap 0 r θ * Complex.I) θ :=
      hasDerivAt_circleMap 0 r θ
    have hp_d : HasDerivAt (fun t ↦ p.eval (circleMap 0 r t))
        ((Polynomial.derivative p).eval (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) θ := by
      have h1 := (p.hasDerivAt (circleMap 0 r θ)).scomp θ hcm
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hq_d : HasDerivAt (fun t ↦ q.eval (circleMap 0 r t))
        ((Polynomial.derivative q).eval (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)) θ := by
      have h1 := (q.hasDerivAt (circleMap 0 r θ)).scomp θ hcm
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hdiv := hp_d.div hq_d (hq_ne θ)
    convert hdiv using 1
    simp only [W, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub]
    ring
  have hγ'_eq (θ : ℝ) :
      deriv γ θ = Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2 :=
    (hγ_deriv θ).deriv
  have hγ'_cont : Continuous (deriv γ) := by
    have heq : deriv γ = fun θ ↦
        Complex.I * W.eval (circleMap 0 r θ) / (q.eval (circleMap 0 r θ)) ^ 2 :=
      funext hγ'_eq
    have hW_cont : Continuous fun z : ℂ ↦ W.eval z :=
      continuous_iff_continuousAt.mpr fun z ↦ (W.hasDerivAt z).continuousAt
    have hq_cont : Continuous fun z : ℂ ↦ q.eval z :=
      continuous_iff_continuousAt.mpr fun z ↦ (q.hasDerivAt z).continuousAt
    rw [heq]
    exact (continuous_const.mul (hW_cont.comp (continuous_circleMap 0 r))).div
      ((hq_cont.comp (continuous_circleMap 0 r)).pow 2)
      (fun θ ↦ pow_ne_zero 2 (hq_ne θ))
  have hslice (φ : ℝ) :
      ∫ θ in (0 : ℝ)..2 * Real.pi, |(Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re| ≤
        4 * (n : ℝ) * M := by
    let g : ℝ → ℝ := fun θ ↦ (Complex.exp (-(φ : ℂ) * Complex.I) * γ θ).re
    have hg_hasDeriv (θ : ℝ) :
        HasDerivAt g ((Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re) θ := by
      have h1 : HasDerivAt (fun t ↦ Complex.exp (-(φ : ℂ) * Complex.I) * γ t)
          (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ) θ :=
        (hγ_deriv θ).const_mul _ |> fun h ↦ by rwa [← hγ'_eq θ] at h
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h1
    have hg'_eq (θ : ℝ) : deriv g θ = (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re :=
      (hg_hasDeriv θ).deriv
    have hg'_cont : Continuous (deriv g) := by
      rw [show deriv g = fun θ ↦ (Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re from
        funext hg'_eq]
      exact Complex.continuous_re.comp (continuous_const.mul hγ'_cont)
    have hg_bound (θ : ℝ) : |g θ| ≤ M := by
      calc
        |g θ| ≤ ‖Complex.exp (-(φ : ℂ) * Complex.I) * γ θ‖ := Complex.abs_re_le_norm _
        _ = ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ * ‖γ θ‖ := norm_mul _ _
        _ = 1 * ‖γ θ‖ := by
          rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        _ ≤ M := by simpa only [one_mul] using hbound θ
    by_cases hconst : ∀ θ : ℝ, deriv g θ = 0
    · simp_rw [← hg'_eq, hconst, abs_zero, intervalIntegral.integral_zero]
      positivity
    · push Not at hconst
      obtain ⟨θ_nz, hθ_nz⟩ := hconst
      let αc : ℂ := Complex.exp (-(φ : ℂ) * Complex.I) * Complex.I
      let H : ℂ[X] :=
        Polynomial.C αc * W * conjRecipPoly (q ^ 2) r (2 * n) +
          Polynomial.C (star αc) * conjRecipPoly W r (2 * n) * (q ^ 2)
      have hq2_deg : (q ^ 2).natDegree ≤ 2 * n :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      have hH_eval (θ : ℝ) :
          H.eval (circleMap 0 r θ) =
            2 * (circleMap 0 r θ) ^ (2 * n) * ((‖q.eval (circleMap 0 r θ)‖ ^ 4 : ℝ) : ℂ) *
              ((deriv g θ : ℝ) : ℂ) := by
        set z : ℂ := circleMap 0 r θ
        have hqz : q.eval z ≠ 0 := hq_ne θ
        have hqnorm2 : q.eval z * star (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hqnorm4 : (q.eval z) ^ 2 * star ((q.eval z) ^ 2) = ((‖q.eval z‖ ^ 4 : ℝ) : ℂ) := by
          rw [star_pow, show (q.eval z) ^ 2 * (star (q.eval z)) ^ 2 =
            (q.eval z * star (q.eval z)) ^ 2 by ring, hqnorm2, ← Complex.ofReal_pow]
          congr 1; ring
        have hre_two :
            ((2 : ℂ) * ((deriv g θ : ℝ) : ℂ)) =
              αc * W.eval z / (q.eval z) ^ 2 + star (αc * W.eval z / (q.eval z) ^ 2) := by
          have h := Complex.add_conj (αc * W.eval z / (q.eval z) ^ 2)
          have hdg : deriv g θ = (αc * W.eval z / (q.eval z) ^ 2).re := by
            rw [hg'_eq θ, hγ'_eq θ]
            congr 1
            simp only [αc, z]
            ring
          rw [hdg, Complex.star_def]
          simpa [mul_comm] using h.symm
        have hq2_ev : (conjRecipPoly (q ^ 2) r (2 * n)).eval z =
            z ^ (2 * n) * star ((q ^ 2).eval z) :=
          eval_conjRecipPoly_circleMap hq2_deg r θ
        have hW_ev : (conjRecipPoly W r (2 * n)).eval z =
            z ^ (2 * n) * star (W.eval z) :=
          eval_conjRecipPoly_circleMap hW_deg r θ
        have hH_simp :
            H.eval z =
              z ^ (2 * n) * (αc * W.eval z * star ((q.eval z) ^ 2) +
                star αc * star (W.eval z) * (q.eval z) ^ 2) := by
          simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            hq2_ev, hW_ev, Polynomial.eval_pow]
          ring
        rw [hH_simp]
        have hmul_rhs :
            2 * z ^ (2 * n) * ((‖q.eval z‖ ^ 4 : ℝ) : ℂ) * ((deriv g θ : ℝ) : ℂ) =
              z ^ (2 * n) * ((q.eval z) ^ 2 * star ((q.eval z) ^ 2)) *
                (2 * ((deriv g θ : ℝ) : ℂ)) := by
          rw [hqnorm4]; ring
        have hst : star (αc * W.eval z / (q.eval z) ^ 2) =
            star αc * star (W.eval z) / star ((q.eval z) ^ 2) := by
          rw [star_div₀, star_mul']
        rw [hmul_rhs, hre_two, hst]
        have hq2_ne : (q.eval z) ^ 2 ≠ 0 := pow_ne_zero 2 hqz
        have hqs2_ne : star ((q.eval z) ^ 2) ≠ 0 := star_ne_zero.mpr hq2_ne
        field_simp [hq2_ne, hqs2_ne]
      have hH_ne : H ≠ 0 := by
        intro hH0
        have hev := hH_eval θ_nz
        rw [hH0, Polynomial.eval_zero] at hev
        have hz_ne : circleMap 0 r θ_nz ≠ 0 := by
          simp [circleMap, hr.ne', Complex.exp_ne_zero]
        have hq_norm_ne : ((‖q.eval (circleMap 0 r θ_nz)‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (norm_ne_zero_iff.mpr (hq_ne θ_nz)))
        have hprod_ne :
            (2 : ℂ) * (circleMap 0 r θ_nz) ^ (2 * n) *
              ((‖q.eval (circleMap 0 r θ_nz)‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hz_ne)) hq_norm_ne
        have hd0 : ((deriv g θ_nz : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
        exact hθ_nz (Complex.ofReal_eq_zero.mp hd0)
      have hzeros_fin : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0}.Finite := by
        have hsub :
            {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | deriv g θ = 0} ⊆
              ({0, 2 * Real.pi} : Set ℝ) ∪
                (Set.Ioo (0 : ℝ) (2 * Real.pi) ∩ (circleMap 0 r) ⁻¹' {z : ℂ | H.eval z = 0}) := by
          intro θ ⟨hIcc, hd0⟩
          rcases eq_or_lt_of_le hIcc.1 with rfl | hgt0
          · exact Or.inl (Or.inl rfl)
          · rcases eq_or_lt_of_le hIcc.2 with rfl | hlt2pi
            · exact Or.inl (Or.inr rfl)
            · refine Or.inr ⟨⟨hgt0, hlt2pi⟩, ?_⟩
              simp [hH_eval θ, hd0]
        refine Set.Finite.subset ?_ hsub
        refine (Set.finite_singleton _ |>.union (Set.finite_singleton _)).union ?_
        have hroots_fin : {z : ℂ | H.eval z = 0}.Finite := by
          have : {z : ℂ | H.eval z = 0} = (H.roots.toFinset : Set ℂ) := by
            ext z
            simp [Polynomial.mem_roots hH_ne, Polynomial.IsRoot]
          rw [this]
          exact Finset.finite_toSet _
        exact Set.Finite.of_finite_image
          (hroots_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right))
          ((injOn_circleMap_Ioo hr).mono Set.inter_subset_left)
      have hlevel (c : ℝ) (S : Finset ℝ)
          (hS : ∀ θ ∈ S, θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ g θ = c) :
          S.card ≤ 2 * n := by
        let Rc : ℂ[X] :=
          Polynomial.C (Complex.exp (-(φ : ℂ) * Complex.I)) * p * conjRecipPoly q r n +
            Polynomial.C (Complex.exp ((φ : ℂ) * Complex.I)) * conjRecipPoly p r n * q -
            Polynomial.C ((2 * c : ℝ) : ℂ) * q * conjRecipPoly q r n
        have hRc_deg : Rc.natDegree ≤ 2 * n := by
          have hdeg_p' := natDegree_conjRecipPoly_le p r n
          have hdeg_q' := natDegree_conjRecipPoly_le q r n
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · have h1 := (Polynomial.natDegree_C_mul_le
                (Complex.exp (-(φ : ℂ) * Complex.I)) p).trans hp
              exact Polynomial.natDegree_mul_le.trans (by omega)
            · have h1 := (Polynomial.natDegree_C_mul_le (Complex.exp ((φ : ℂ) * Complex.I))
                (conjRecipPoly p r n)).trans hdeg_p'
              exact Polynomial.natDegree_mul_le.trans (by omega)
          · have h1 := (Polynomial.natDegree_C_mul_le ((2 * c : ℝ) : ℂ) q).trans hq
            exact Polynomial.natDegree_mul_le.trans (by omega)
        have hRc_eval (θ : ℝ) :
            Rc.eval (circleMap 0 r θ) =
              2 * (circleMap 0 r θ) ^ n * ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) *
                ((g θ - c : ℝ) : ℂ) := by
          set z : ℂ := circleMap 0 r θ
          have hqz : q.eval z ≠ 0 := hq_ne θ
          have hqnorm2 : q.eval z * star (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hstar_exp : star (Complex.exp (-(φ : ℂ) * Complex.I)) =
              Complex.exp ((φ : ℂ) * Complex.I) := by
            rw [Complex.star_def, ← Complex.exp_conj]
            simp
          have hre2 :
              (2 : ℂ) * ((g θ : ℝ) : ℂ) =
                Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z) +
                  Complex.exp ((φ : ℂ) * Complex.I) * (star (p.eval z) / star (q.eval z)) := by
            have h := Complex.add_conj (Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z))
            have h1 : (2 : ℂ) * ((g θ : ℝ) : ℂ) =
                Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z) +
                  star (Complex.exp (-(φ : ℂ) * Complex.I) * (p.eval z / q.eval z)) := by
              rw [Complex.star_def]
              simpa [g, γ, z, mul_comm] using h.symm
            rw [h1, star_mul', star_div₀, hstar_exp]
          have hp_ev : (conjRecipPoly p r n).eval z = z ^ n * star (p.eval z) :=
            eval_conjRecipPoly_circleMap hp r θ
          have hq_ev : (conjRecipPoly q r n).eval z = z ^ n * star (q.eval z) :=
            eval_conjRecipPoly_circleMap hq r θ
          have hRc_simp :
              Rc.eval z =
                z ^ n * (Complex.exp (-(φ : ℂ) * Complex.I) * p.eval z * star (q.eval z) +
                  Complex.exp ((φ : ℂ) * Complex.I) * star (p.eval z) * q.eval z -
                  ((2 * c : ℝ) : ℂ) * q.eval z * star (q.eval z)) := by
            simp only [Rc, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, hp_ev, hq_ev]
            ring
          rw [hRc_simp]
          have hrhs :
              2 * z ^ n * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) * ((g θ - c : ℝ) : ℂ) =
                z ^ n * (q.eval z * star (q.eval z)) *
                  ((2 : ℂ) * ((g θ : ℝ) : ℂ) - ((2 * c : ℝ) : ℂ)) := by
            rw [hqnorm2]
            push_cast
            ring
          rw [hrhs, hre2]
          have hqs_ne : star (q.eval z) ≠ 0 := star_ne_zero.mpr hqz
          field_simp [hqz, hqs_ne]
        have hRc_ne : Rc ≠ 0 := by
          intro hRc0
          have hgc_all : ∀ θ : ℝ, g θ = c := by
            intro θ
            have hev := hRc_eval θ
            rw [hRc0, Polynomial.eval_zero] at hev
            have hz_ne : circleMap 0 r θ ≠ 0 := by
              simp [circleMap, hr.ne', Complex.exp_ne_zero]
            have hq_norm_ne : ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq_ne θ)))
            have hprod_ne :
                (2 : ℂ) * (circleMap 0 r θ) ^ n *
                  ((‖q.eval (circleMap 0 r θ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hz_ne)) hq_norm_ne
            have hsub0 : ((g θ - c : ℝ) : ℂ) = 0 :=
              (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
            exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub0)
          have hd0 : deriv g θ_nz = 0 := by
            have : g = fun _ ↦ c := funext hgc_all
            rw [this, deriv_const]
          exact hθ_nz hd0
        have himg_sub : S.image (circleMap 0 r) ⊆ Rc.roots.toFinset := by
          intro z hz
          obtain ⟨θ, hθS, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hRc_ne, Polynomial.IsRoot, hRc_eval θ,
            (hS θ hθS).2]
          simp
        have hcard_img : (S.image (circleMap 0 r)).card = S.card :=
          Finset.card_image_of_injOn (injOn_circleMap_Ioo hr |>.mono fun θ hθ ↦ (hS θ hθ).1)
        calc
          S.card = (S.image (circleMap 0 r)).card := hcard_img.symm
          _ ≤ Rc.roots.toFinset.card := Finset.card_le_card himg_sub
          _ ≤ Rc.roots.card := Multiset.toFinset_card_le _
          _ ≤ Rc.natDegree := Polynomial.card_roots' Rc
          _ ≤ 2 * n := hRc_deg
      have hvar := integral_abs_deriv_le_of_finite_zeros hM
        (fun θ ↦ (hg_hasDeriv θ).congr_deriv (hg'_eq θ).symm) hg'_cont hg_bound hzeros_fin hlevel
      simp_rw [← hg'_eq]
      calc
        ∫ θ in (0 : ℝ)..2 * Real.pi, |deriv g θ| ≤ ((2 * n : ℕ) : ℝ) * (2 * M) := hvar
        _ = 4 * (n : ℝ) * M := by push_cast; ring
  let F : ℝ → ℝ → ℝ := fun θ φ ↦ |(Complex.exp (-(φ : ℂ) * Complex.I) * deriv γ θ).re|
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        (Complex.exp (-(p.2 : ℂ) * Complex.I) * deriv γ p.1).re :=
      Complex.continuous_re.comp
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).neg.mul continuous_const)).mul
          (hγ'_cont.comp continuous_fst))
    exact h1.abs
  have hF_int :
      Integrable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi)))) := by
    have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi))) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_Icc :
        IntegrableOn (Function.uncurry F)
          ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi)))
          (volume.prod volume) :=
      hF_cont.continuousOn.integrableOn_compact hcomp
    have hsub :
        (Set.uIoc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.uIoc (0 : ℝ) (2 * Real.pi)) ⊆
          (Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      rw [Set.uIoc_of_le (by positivity)]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [Measure.prod_restrict]
    exact hint_Icc.mono_set hsub
  have hswap :
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ =
        ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ := by
    have h1 := MeasureTheory.intervalIntegral_integral_swap
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (μ := volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) hF_int
    have hpos2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le hpos2pi, Set.uIoc_of_le hpos2pi] at h1 ⊢
    exact h1
  have hLHS :
      4 * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv γ θ‖ =
        ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, F θ φ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    exact (integral_abs_re_exp_neg_mul_I (deriv γ θ)).symm
  have hRHS :
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ ≤
        ∫ _φ in (0 : ℝ)..2 * Real.pi, (4 * (n : ℝ) * M) := by
    have hcont_inner : Continuous fun φ : ℝ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F θ φ := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun φ θ ↦ F θ φ) ?_ 0 (2 * Real.pi)
      exact hF_cont.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.integral_mono_on (by positivity)
      (hcont_inner.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
      (fun φ _ ↦ hslice φ)
  have hconst_int :
      ∫ _φ in (0 : ℝ)..2 * Real.pi, (4 * (n : ℝ) * M) = 8 * Real.pi * (n : ℝ) * M := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  change ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv γ θ‖ ≤ 2 * Real.pi * (n : ℝ) * M
  linarith

/-- **Annular circle-integral invariance**: if `g : ℂ → E` is holomorphic on an open set `U`
containing `{z | r ≤ ‖z‖ ≤ R}` (`0 < r ≤ R`), its circle integrals over `|z| = r` and `|z| = R`
coincide. -/
theorem circleIntegral_eq_of_differentiableOn_annulus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {U : Set ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hU : IsOpen U)
    (hann : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ U)
    (hdiff : DifferentiableOn ℂ g U) :
    (∮ z in C((0 : ℂ), r), g z) = ∮ z in C((0 : ℂ), R), g z := by
  rcases eq_or_lt_of_le hrR with rfl | hrR_lt
  · rfl
  let F : ℝ → E := fun ρ ↦ ∮ z in C((0 : ℂ), ρ), g z
  have hF_deriv (ρ : ℝ) (hρ : ρ ∈ Set.Icc r R) : HasDerivAt F 0 ρ := by
    have hρ_pos : 0 < ρ := hr.trans_le hρ.1
    have hcomp_sphere : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hsphere_sub : Metric.sphere (0 : ℂ) ρ ⊆ U := fun z hz ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact hann z (hz ▸ hρ.1) (hz ▸ hρ.2)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0, ∀ w : ℂ, |‖w‖ - ρ| ≤ δ → w ∈ U := by
      have hclosed : IsClosed Uᶜ := hU.isClosed_compl
      by_cases hcompl : Uᶜ.Nonempty
      · obtain ⟨x, hxS, hxmin⟩ :=
          hcomp_sphere.exists_isMinOn (NormedSpace.sphere_nonempty.mpr hρ_pos.le)
            (Metric.continuous_infDist_pt Uᶜ).continuousOn
        obtain ⟨y, hyU, hxy⟩ := hclosed.exists_infDist_eq_dist hcompl x
        have hd_pos : 0 < dist x y := by
          rw [dist_pos]
          intro hEq
          exact hyU (hEq ▸ hsphere_sub hxS)
        refine ⟨min (dist x y / 2) (ρ / 2), lt_min (half_pos hd_pos) (half_pos hρ_pos),
          fun w hw ↦ ?_⟩
        by_contra hwU
        have hw_pos : 0 < ‖w‖ := by
          have := (abs_le.mp hw).1
          linarith [min_le_right (dist x y / 2) (ρ / 2)]
        let xw : ℂ := ((ρ / ‖w‖ : ℝ) : ℂ) * w
        have hxw_sphere : xw ∈ Metric.sphere (0 : ℂ) ρ := by
          rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos hρ_pos hw_pos), div_mul_cancel₀ _ hw_pos.ne']
        have hdist_xw : dist xw w = |‖w‖ - ρ| := by
          rw [dist_eq_norm]
          have : xw - w = (((ρ - ‖w‖) / ‖w‖ : ℝ) : ℂ) * w := by
            simp only [xw]
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hw_pos.ne']
          rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos hw_pos, div_mul_cancel₀ _ hw_pos.ne', abs_sub_comm]
        have hle1 : dist x y ≤ Metric.infDist xw Uᶜ := hxy ▸ hxmin hxw_sphere
        have hle2 : Metric.infDist xw Uᶜ ≤ dist xw w := Metric.infDist_le_dist_of_mem hwU
        have hmin_le : dist xw w ≤ dist x y / 2 :=
          hdist_xw ▸ hw.trans (min_le_left _ _)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hcompl
        refine ⟨ρ / 2, half_pos hρ_pos, fun w _ ↦ ?_⟩
        by_contra hwU
        exact Set.eq_empty_iff_forall_notMem.mp hcompl w hwU
    let δ' : ℝ := min (δ / 2) (ρ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hρ_pos)
    have hball_U : ∀ s ∈ Metric.ball ρ δ', ∀ θ : ℝ, circleMap 0 s θ ∈ U := by
      intro s hs θ
      have hs_pos : 0 < s := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith [min_le_right (δ / 2) (ρ / 2)]
      refine hδ_sub (circleMap 0 s θ) ?_
      rw [norm_circleMap_zero, abs_of_pos hs_pos]
      exact (Metric.mem_ball.mp hs).le.trans ((min_le_left _ _).trans (by linarith))
    let K : Set ℂ := {z : ℂ | ρ - δ' ≤ ‖z‖ ∧ ‖z‖ ≤ ρ + δ'}
    have hK_compact : IsCompact K := by
      have hsub : K ⊆ Metric.closedBall (0 : ℂ) (ρ + δ') := fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
      have hclosed : IsClosed K :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact (isCompact_closedBall (0 : ℂ) (ρ + δ')).of_isClosed_subset hclosed hsub
    have hK_sub : K ⊆ U := fun z hz ↦ hδ_sub z <| by
      rw [abs_le]
      have hle : δ' ≤ δ := (min_le_left _ _).trans (by linarith)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hg_cont_K : ContinuousOn g K := hdiff.continuousOn.mono hK_sub
    have hg'_cont_K : ContinuousOn (deriv g) K :=
      ((hdiff.analyticOnNhd hU).deriv.continuousOn).mono hK_sub
    obtain ⟨Cg, hCg⟩ := hK_compact.exists_bound_of_continuousOn hg_cont_K
    obtain ⟨Cg', hCg'⟩ := hK_compact.exists_bound_of_continuousOn hg'_cont_K
    let C : ℝ := |Cg| + (ρ + δ') * |Cg'|
    let H : ℝ → ℝ → E := fun s θ ↦
      ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ)
    let H' : ℝ → ℝ → E := fun s θ ↦
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ) +
        ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
          (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ))
    have hH_deriv (s : ℝ) (hs : s ∈ Metric.ball ρ δ') (θ : ℝ) :
        HasDerivAt (fun t : ℝ ↦ H t θ) (H' s θ) s := by
      have hcm_d : HasDerivAt (fun t : ℝ ↦ circleMap 0 t θ)
          (Complex.exp ((θ : ℂ) * Complex.I)) s := by
        have : (fun t : ℝ ↦ circleMap 0 t θ) =
            fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          ext t; simp [circleMap]
        rw [this]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (Complex.exp ((θ : ℂ) * Complex.I))
      have hg_d : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 t θ))
          (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ)) s := by
        have hda : HasDerivAt g (deriv g (circleMap 0 s θ)) (circleMap 0 s θ) :=
          (hdiff.differentiableAt (hU.mem_nhds (hball_U s hs θ))).hasDerivAt
        exact (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hcm_d
      have hcoeff_d :
          HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) s := by
        have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)
        simpa [mul_assoc] using this
      have hsm := hcoeff_d.smul hg_d
      convert hsm using 1
      simp only [H', add_comm]
    have hH'_bound (s : ℝ) (hs : s ∈ Metric.ball ρ δ') (θ : ℝ) : ‖H' s θ‖ ≤ C := by
      have hs_pos : 0 < s := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith [min_le_right (δ / 2) (ρ / 2)]
      have hmemK : circleMap 0 s θ ∈ K := by
        have hdist := abs_lt.mp (Metric.mem_ball.mp hs)
        have hnorm : ‖circleMap 0 s θ‖ = s := by
          rw [norm_circleMap_zero, abs_of_pos hs_pos]
        exact ⟨by linarith, by linarith⟩
      have hexp1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hs_le : s ≤ ρ + δ' := by
        have := abs_lt.mp (Metric.mem_ball.mp hs)
        linarith
      calc
        ‖H' s θ‖
            ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) • g (circleMap 0 s θ)‖ +
              ‖((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
                (Complex.exp ((θ : ℂ) * Complex.I) • deriv g (circleMap 0 s θ))‖ :=
          norm_add_le _ _
        _ = ‖g (circleMap 0 s θ)‖ + s * ‖deriv g (circleMap 0 s θ)‖ := by
          simp [norm_smul, hexp1, abs_of_pos hs_pos]
        _ ≤ |Cg| + (ρ + δ') * |Cg'| := by
          have h1 : ‖g (circleMap 0 s θ)‖ ≤ |Cg| := (hCg _ hmemK).trans (le_abs_self Cg)
          have h2 : ‖deriv g (circleMap 0 s θ)‖ ≤ |Cg'| :=
            (hCg' _ hmemK).trans (le_abs_self Cg')
          exact add_le_add h1 (mul_le_mul hs_le h2 (norm_nonneg _) (by positivity))
    have hF_eq : (fun s ↦ F s) =ᶠ[𝓝 ρ] fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, H s θ := by
      filter_upwards [Metric.ball_mem_nhds ρ hδ'_pos] with s _
      simp only [F, circleIntegral, H, deriv_circleMap, circleMap, zero_add]
    have hderiv_int :
        HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, H s θ)
          (∫ θ in (0 : ℝ)..2 * Real.pi, H' ρ θ) ρ := by
      have hpos2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have h_res :=
        hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H')
          (s := Metric.ball ρ δ') (x₀ := ρ) (bound := fun _ ↦ C)
          (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
          (Metric.ball_mem_nhds ρ hδ'_pos)
          (by
            filter_upwards [Metric.ball_mem_nhds ρ hδ'_pos] with s hs
            have hcont : Continuous fun θ : ℝ ↦ H s θ :=
              ((continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const).smul
                (hdiff.continuousOn.comp_continuous (continuous_circleMap 0 s) (hball_U s hs))
            exact hcont.aestronglyMeasurable)
          (by
            have hcont : Continuous fun θ : ℝ ↦ H ρ θ :=
              ((continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const).smul
                (hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                  (hball_U ρ (Metric.mem_ball_self hδ'_pos)))
            exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (by
            have hcont : Continuous fun θ : ℝ ↦ H' ρ θ := by
              have h1 : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
                hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
                  (hball_U ρ (Metric.mem_ball_self hδ'_pos))
              have h2 : Continuous fun θ : ℝ ↦ deriv g (circleMap 0 ρ θ) :=
                ((hdiff.analyticOnNhd hU).deriv.continuousOn).comp_continuous
                  (continuous_circleMap 0 ρ) (hball_U ρ (Metric.mem_ball_self hδ'_pos))
              have hexp : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
                Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
              exact ((hexp.mul continuous_const).smul h1).add
                (((continuous_const.mul hexp).mul continuous_const).smul (hexp.smul h2))
            exact hcont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun θ s hs ↦ hH'_bound s hs θ)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Filter.Eventually.of_forall fun θ s hs ↦ hH_deriv s hs θ)
      simpa only [intervalIntegral.integral_of_le hpos2pi] using h_res.2
    have hzero : ∫ θ in (0 : ℝ)..2 * Real.pi, H' ρ θ = 0 := by
      let ψ : ℝ → E := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I) • g (circleMap 0 ρ θ)
      have hψ_deriv (θ : ℝ) : HasDerivAt ψ (H' ρ θ) θ := by
        have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
          have h1 := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).scomp θ
            ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
          exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
        have hg_d : HasDerivAt (fun t : ℝ ↦ g (circleMap 0 ρ t))
            ((circleMap 0 ρ θ * Complex.I) • deriv g (circleMap 0 ρ θ)) θ := by
          have hda : HasDerivAt g (deriv g (circleMap 0 ρ θ)) (circleMap 0 ρ θ) :=
            (hdiff.differentiableAt (hU.mem_nhds
              (hball_U ρ (Metric.mem_ball_self hδ'_pos) θ))).hasDerivAt
          exact (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ (hasDerivAt_circleMap 0 ρ θ)
        have hsm := hexp_d.smul hg_d
        convert hsm using 1
        simp only [H', circleMap, zero_add, smul_smul]
        rw [add_comm]
        congr 2
        ring
      have hH'_cont : Continuous (H' ρ) := by
        have h1 : Continuous fun θ : ℝ ↦ g (circleMap 0 ρ θ) :=
          hdiff.continuousOn.comp_continuous (continuous_circleMap 0 ρ)
            (hball_U ρ (Metric.mem_ball_self hδ'_pos))
        have h2 : Continuous fun θ : ℝ ↦ deriv g (circleMap 0 ρ θ) :=
          ((hdiff.analyticOnNhd hU).deriv.continuousOn).comp_continuous
            (continuous_circleMap 0 ρ) (hball_U ρ (Metric.mem_ball_self hδ'_pos))
        have hexp : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        exact ((hexp.mul continuous_const).smul h1).add
          (((continuous_const.mul hexp).mul continuous_const).smul (hexp.smul h2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hψ_deriv θ)
        (hH'_cont.intervalIntegrable (μ := volume) _ _)]
      have h2pi : ψ (2 * Real.pi) = ψ 0 := by
        simp [ψ, circleMap, Complex.exp_two_pi_mul_I]
      rw [h2pi, sub_self]
    rw [hzero] at hderiv_int
    exact hderiv_int.congr_of_eventuallyEq hF_eq
  have hconst : F R = F r :=
    (convex_Icc r R).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hda := (hF_deriv x hx).hasFDerivAt
        have heq : fderivWithin ℝ F (Set.Icc r R) x = fderiv ℝ F x :=
          hda.differentiableAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hrR_lt x hx)
        simp [heq, hda.fderiv])
      (Set.right_mem_Icc.mpr hrR) (Set.left_mem_Icc.mpr hrR)
  exact hconst.symm

/-- Sharpness witness for Spijker's lemma: `p(z) = z ^ n`, `q(z) = 1` on `|z| = 1` attains exact
arc length `2 * π * n`. -/
theorem spijker_rational_arc_length_sharpness_witness (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ‖ = 2 * Real.pi * (n : ℝ) * 1 := by
  have hderiv (θ : ℝ) :
      deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ =
        (n : ℂ) * (circleMap 0 1 θ) ^ (n - 1) * (circleMap 0 1 θ * Complex.I) := by
    have hfun : (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) = fun t : ℝ ↦ (circleMap 0 1 t) ^ n := by
      ext t; simp
    rw [hfun]
    exact ((hasDerivAt_circleMap 0 1 θ).pow n).deriv
  have hnorm (θ : ℝ) :
      ‖deriv (fun t : ℝ ↦ (Polynomial.X ^ n : ℂ[X]).eval (circleMap 0 1 t) /
        (1 : ℂ[X]).eval (circleMap 0 1 t)) θ‖ = (n : ℝ) := by
    rw [hderiv θ, norm_mul, norm_mul, norm_mul, norm_pow, norm_circleMap_zero]
    simp
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

end SpijkerArcLength

/-! ## Section 2: Discrete Kreiss Matrix Theorem, Time-Finite Cauchy Branch, and Small-Power Witnesses -/

section DiscreteKreiss

private lemma l2_opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma toEuclideanCLM_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x = A.toEuclideanLin x := rfl

/-- The closed `ε`-pseudospectrum `spectrum ℂ A ∪ {z | 1 / ε ≤ ‖resolvent A z‖}` over a complex
normed algebra. -/
noncomputable def closedPseudospectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A : R) (ε : ℝ) : Set ℂ :=
  {z | z ∈ spectrum ℂ A ∨ 1 / ε ≤ ‖resolvent A z‖}

/-- **Forward Kreiss Resolvent Bound (`resolvent_le_of_power_bounded`):**
A uniform power bound `‖A ^ n‖ ≤ C` in any complex Banach algebra ensures `z ∈ resolventSet ℂ A`
and `‖resolvent A z‖ ≤ C / (‖z‖ - 1)` for all `1 < ‖z‖`. -/
theorem resolvent_le_of_power_bounded {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {A : R} {C : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1) := by
  have hp : 0 < ‖z‖ := lt_trans zero_lt_one hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hp
  let B : R := z⁻¹ • A
  have hq : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le) hq
  have hmajor (n : ℕ) : ‖B ^ n‖ ≤ C * ‖z‖⁻¹ ^ n := by
    change ‖(z⁻¹ • A) ^ n‖ ≤ _
    rw [smul_pow, norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (inv_nonneg.mpr hp.le) n)
  have hs : Summable (fun n : ℕ => B ^ n) := (hgeom.mul_left C).summable.of_norm_bounded hmajor
  let S : R := ∑' n : ℕ, B ^ n
  have hS : ‖S‖ ≤ C * (1 - ‖z‖⁻¹)⁻¹ := tsum_of_norm_bounded (hgeom.mul_left C) hmajor
  have hshift : algebraMap ℂ R z - A = z • (1 - B) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub]
    change z • (1 : R) - A = z • (1 : R) - z • (z⁻¹ • A)
    rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
  let U : Rˣ :=
    ⟨algebraMap ℂ R z - A, z⁻¹ • S,
      by rw [hshift, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz0,
              one_smul, hs.one_sub_mul_tsum_pow],
      by rw [hshift, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hz0,
              one_smul, hs.tsum_pow_mul_one_sub]⟩
  refine ⟨spectrum.mem_resolventSet_iff.mpr ⟨U, rfl⟩, ?_⟩
  have hR : resolvent A z = z⁻¹ • S := by
    change Ring.inverse (U : R) = (↑U⁻¹ : R)
    exact Ring.inverse_unit U
  rw [hR, norm_smul, norm_inv]
  calc
    ‖z‖⁻¹ * ‖S‖ ≤ ‖z‖⁻¹ * (C * (1 - ‖z‖⁻¹)⁻¹) :=
      mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hp.le)
    _ = C / (‖z‖ - 1) := by
      field_simp [hp.ne', (sub_pos.mpr hz).ne']

/-- Forward pseudospectral inclusion: every `z ∈ closedPseudospectrum A ε` satisfies
`‖z‖ ≤ 1 + C * ε` when `∀ n, ‖A ^ n‖ ≤ C`. -/
theorem norm_le_of_mem_closedPseudospectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {A : R} {C ε : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ closedPseudospectrum A ε) : ‖z‖ ≤ 1 + C * ε := by
  have hC₀ : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  by_cases h : 1 < ‖z‖
  · obtain ⟨hinv, hbound⟩ := resolvent_le_of_power_bounded hC h
    change z ∈ spectrum ℂ A ∨ 1 / ε ≤ ‖resolvent A z‖ at hz
    rcases hz with hz | hz
    · exact ((spectrum.mem_iff.mp hz) (spectrum.mem_resolventSet_iff.mp hinv)).elim
    · have h₁ := (le_div_iff₀ (sub_pos.mpr h)).mp (hz.trans hbound)
      have h₂ : (‖z‖ - 1) / ε ≤ C := by
        calc (‖z‖ - 1) / ε = (1 / ε) * (‖z‖ - 1) := by ring
          _ ≤ C := h₁
      linarith [(div_le_iff₀ hε).mp h₂]
  · linarith [mul_nonneg hC₀ hε.le]

/-- Forward Kreiss bound specialized to square complex matrices under the `ℓ²` operator norm. -/
theorem matrix_resolvent_le_of_power_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ} (hC : ∀ n : ℕ, ‖A ^ n‖ ≤ C)
    {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1) := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  exact resolvent_le_of_power_bounded hC hz

/-- The discrete-time Kreiss constant `sup_{|z| > 1} (|z| - 1) * ‖(z I - A)⁻¹‖₂`. -/
noncomputable def kreissConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})

/-- Nonnegativity of `kreissConstant`. -/
lemma kreissConstant_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ kreissConstant A :=
  Real.sSup_nonneg <| by
    rintro _ ⟨z, hz, rfl⟩
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hz)) (norm_nonneg _)

/-- Pointwise upper bound on `(‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖` by `kreissConstant A`. -/
lemma le_kreissConstant_of_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}))
    {z : ℂ} (hz : 1 < ‖z‖) :
    (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ kreissConstant A :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- On any nonempty index type, bounded discrete Kreiss quotient implies `1 ≤ kreissConstant A`. -/
theorem one_le_kreissConstant_of_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})) :
    1 ≤ kreissConstant A := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 1 - kreissConstant A
  have hδ : 0 < δ := sub_pos.mpr hlt
  set R : ℝ := max (‖A‖ + 2) ((1 + ‖A‖) / δ + 1)
  have hR1 : 1 < R := by
    have : 1 < ‖A‖ + 2 := by linarith [norm_nonneg A]
    exact this.trans_le (le_max_left _ _)
  have hR_gt_A : ‖A‖ < R := by
    have : ‖A‖ < ‖A‖ + 2 := by linarith
    exact this.trans_le (le_max_left _ _)
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  let z : ℂ := (R : ℂ)
  have hz_norm : ‖z‖ = R := by simp [z, abs_of_pos hR_pos]
  have hz_gt : 1 < ‖z‖ := by rwa [hz_norm]
  have hinv_norm : 1 / (R + ‖A‖) ≤ ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      have hne : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz_gt
        linarith
      have hfac : z • (1 : Matrix ι ι ℂ) - A =
          (z • (1 : Matrix ι ι ℂ)) * (1 - z⁻¹ • A) := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [hfac]
      have hz_unit : IsUnit (z • (1 : Matrix ι ι ℂ)) := by
        simpa [Algebra.algebraMap_eq_smul_one] using
          (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ (Matrix ι ι ℂ))
      have hlt1 : ‖z⁻¹ • A‖ < 1 := by
        rw [norm_smul, norm_inv, hz_norm, inv_mul_lt_iff₀ hR_pos, mul_one]
        exact hR_gt_A
      exact hz_unit.mul (isUnit_one_sub_of_norm_lt_one hlt1)
    have hmul : (z • (1 : Matrix ι ι ℂ) - A) * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have h1 : (1 : ℝ) ≤ ‖z • (1 : Matrix ι ι ℂ) - A‖ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc
        (1 : ℝ) = ‖(1 : Matrix ι ι ℂ)‖ := by
          rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
        _ = ‖(z • (1 : Matrix ι ι ℂ) - A) * (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by rw [hmul]
        _ ≤ ‖z • (1 : Matrix ι ι ℂ) - A‖ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
    have htri : ‖z • (1 : Matrix ι ι ℂ) - A‖ ≤ R + ‖A‖ := by
      calc
        ‖z • (1 : Matrix ι ι ℂ) - A‖ ≤ ‖z • (1 : Matrix ι ι ℂ)‖ + ‖A‖ := norm_sub_le _ _
        _ = ‖z‖ * ‖(1 : Matrix ι ι ℂ)‖ + ‖A‖ := by rw [norm_smul]
        _ ≤ R * 1 + ‖A‖ := by
          rw [hz_norm]
          gcongr
          exact l2_opNorm_one_le
        _ = R + ‖A‖ := by ring
    have hRA_pos : 0 < R + ‖A‖ := by linarith [norm_nonneg A]
    rw [div_le_iff₀ hRA_pos]
    nlinarith [norm_nonneg (z • (1 : Matrix ι ι ℂ) - A)⁻¹]
  have hleK := le_kreissConstant_of_bddAbove A hbdd hz_gt
  rw [hz_norm] at hleK
  have hRA_pos : 0 < R + ‖A‖ := by linarith [norm_nonneg A]
  have h1 : (R - 1) / (R + ‖A‖) ≤ kreissConstant A := by
    calc
      (R - 1) / (R + ‖A‖) = (R - 1) * (1 / (R + ‖A‖)) := by ring
      _ ≤ (R - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
        mul_le_mul_of_nonneg_left hinv_norm (by linarith)
      _ ≤ kreissConstant A := hleK
  have hR_big : (1 + ‖A‖) / δ < R := by
    have : (1 + ‖A‖) / δ < (1 + ‖A‖) / δ + 1 := by linarith
    exact this.trans_le (le_max_right _ _)
  have hmul_big : 1 + ‖A‖ < δ * R := by
    rwa [div_lt_iff₀ hδ, mul_comm] at hR_big
  have h2 : R - 1 ≤ kreissConstant A * (R + ‖A‖) := (div_le_iff₀ hRA_pos).mp h1
  have hK_nonneg : 0 ≤ kreissConstant A := kreissConstant_nonneg A
  nlinarith [norm_nonneg A]

private lemma natDegree_det_le_of_entry_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ[X]) (hB : ∀ i j, (B i j).natDegree ≤ 1) :
    B.det.natDegree ≤ Fintype.card m := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i : m, (B (σ i) i).natDegree ≤ ∑ _i : m, 1 := Finset.sum_le_sum fun i _ ↦ hB (σ i) i
    _ = Fintype.card m := by simp

private lemma mapMatrix_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    (Polynomial.evalRingHom z).mapMatrix A.charmatrix = z • (1 : Matrix ι ι ℂ) - A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma exists_rational_rep_resolvent_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (y x : EuclideanSpace ℂ ι) :
    ∃ p q : ℂ[X],
      p.natDegree ≤ Fintype.card ι ∧
      q.natDegree ≤ Fintype.card ι ∧
      (∀ z : ℂ, q.eval z = (z • (1 : Matrix ι ι ℂ) - A).det) ∧
      ∀ z : ℂ, z ∉ spectrum ℂ A →
        ⟪y, (z • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin x⟫_ℂ = p.eval z / q.eval z := by
  let q : ℂ[X] := A.charmatrix.det
  let adj : Matrix ι ι ℂ[X] := A.charmatrix.adjugate
  let p : ℂ[X] := ∑ i : ι, ∑ j : ι, Polynomial.C (star (y i) * x j) * adj i j
  have hM_deg (i j : ι) : (A.charmatrix i j).natDegree ≤ 1 := by
    rw [Matrix.charmatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, Polynomial.natDegree_neg,
        Polynomial.natDegree_C]
      exact Nat.zero_le 1
  have hq_deg : q.natDegree ≤ Fintype.card ι :=
    natDegree_det_le_of_entry_le_one A.charmatrix hM_deg
  have hadj_deg (i j : ι) : (adj i j).natDegree ≤ Fintype.card ι := by
    change (A.charmatrix.adjugate i j).natDegree ≤ Fintype.card ι
    rw [Matrix.adjugate_apply]
    refine natDegree_det_le_of_entry_le_one (A.charmatrix.updateRow j (Pi.single i 1)) fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj
      rw [Matrix.updateRow_self]
      by_cases hci : c = i
      · subst hci; simp
      · simp [Pi.single_eq_of_ne hci]
    · rw [Matrix.updateRow_ne hrj]
      exact hM_deg r c
  have hp_deg : p.natDegree ≤ Fintype.card ι := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hadj_deg i j)
  have hq_eval (z : ℂ) : q.eval z = (z • (1 : Matrix ι ι ℂ) - A).det := by
    rw [← mapMatrix_charmatrix A z, ← RingHom.map_det]
    rfl
  refine ⟨p, q, hp_deg, hq_deg, hq_eval, fun z hz ↦ ?_⟩
  have hadj_eval (i j : ι) :
      (adj i j).eval z = (z • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    have hmap_adj : (Polynomial.evalRingHom z).mapMatrix adj =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_charmatrix A z]
    exact congrFun (congrFun hmap_adj i) j
  have hinv_entry (i j : ι) :
      (z • (1 : Matrix ι ι ℂ) - A)⁻¹ i j =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate i j / (z • (1 : Matrix ι ι ℂ) - A).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hp_eval : p.eval z =
      ∑ i : ι, ∑ j : ι, star (y i) * x j * (z • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    change (Polynomial.evalRingHom z) p = _
    simp only [p, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hadj_eval]
  rw [hq_eval z, hp_eval, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, Pi.star_apply, hinv_entry]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma differentiableOn_resolvent_compl_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - A)⁻¹) (spectrum ℂ A)ᶜ := by
  intro z hz
  have hq_eval (w : ℂ) : A.charmatrix.det.eval w = (w • (1 : Matrix ι ι ℂ) - A).det := by
    rw [← mapMatrix_charmatrix A w, ← RingHom.map_det]
    rfl
  have hadj_eval (i j : ι) (w : ℂ) :
      (A.charmatrix.adjugate i j).eval w = (w • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    have hmap : (Polynomial.evalRingHom w).mapMatrix A.charmatrix.adjugate =
        (w • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_charmatrix A w]
    exact congrFun (congrFun hmap i) j
  have hq_ne : A.charmatrix.det.eval z ≠ 0 := by
    rw [hq_eval z]
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      simpa [Set.mem_compl_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have h_entry_diff (i j : ι) :
      DifferentiableAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) z := by
    have hrat : (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) =
        fun w : ℂ ↦ (A.charmatrix.adjugate i j).eval w / A.charmatrix.det.eval w := by
      ext w
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul,
        hq_eval w, hadj_eval i j w]
    rw [hrat]
    exact ((A.charmatrix.adjugate i j).hasDerivAt z).differentiableAt.div
      (A.charmatrix.det.hasDerivAt z).differentiableAt hq_ne
  have hdecomp :
      (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        fun w : ℂ ↦ ∑ i : ι, ∑ j : ι,
          ((w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) • Matrix.single i j (1 : ℂ) := by
    ext w a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) z := by
    rw [hdecomp]
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (h_entry_diff i j).smul_const (Matrix.single i j (1 : ℂ))
  exact hdiff_at.differentiableWithinAt

private lemma circleIntegral_pow_smul_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1) {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) = A ^ k := by
  let R : ℝ := max r (‖A‖ + 2)
  have hrR : r ≤ R := le_max_left _ _
  have hRA : ‖A‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR_pos : 0 < R := (zero_lt_one.trans hr).trans_le hrR
  have hdeform :
      (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        ∮ z in C((0 : ℂ), R), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
    refine circleIntegral_eq_of_differentiableOn_annulus (zero_lt_one.trans hr) hrR
      (spectrum.isClosed A).isOpen_compl ?_ ?_
    · intro z hz1 _ hmem
      have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
      linarith
    · exact (differentiableOn_id.pow k).smul (differentiableOn_resolvent_compl_spectrum A)
  rw [hdeform]
  let partialSum : ℕ → ℂ → Matrix ι ι ℂ :=
    fun N z ↦ ∑ m ∈ Finset.range N, (z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m
  have hterm_eq (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
      z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ =
        ∑' m : ℕ, (z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m := by
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hR_pos)
    have hpow_le (m : ℕ) : ‖(z⁻¹ • A) ^ m‖ ≤ (‖A‖ / R) ^ m := by
      calc
        ‖(z⁻¹ • A) ^ m‖ ≤ ‖z⁻¹ • A‖ ^ m := by
          induction m with
          | zero => simpa using l2_opNorm_one_le (ι := ι)
          | succ m ih =>
            rw [pow_succ, pow_succ]
            exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        _ = (‖A‖ / R) ^ m := by
          rw [norm_smul, norm_inv, hz_norm, div_eq_inv_mul]
    have hgeom : Summable (fun m : ℕ ↦ (‖A‖ / R) ^ m) :=
      summable_geometric_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le)
        ((div_lt_one hR_pos).mpr hRA)
    have hsum1 : Summable (fun m : ℕ ↦ (z⁻¹ • A) ^ m) :=
      Summable.of_norm_bounded hgeom hpow_le
    have hmul_S : (1 - z⁻¹ • A) * (∑' m : ℕ, (z⁻¹ • A) ^ m) = 1 := by
      have htend :
          Tendsto (fun N ↦ (1 - z⁻¹ • A) * ∑ m ∈ Finset.range N, (z⁻¹ • A) ^ m) atTop
            (𝓝 ((1 - z⁻¹ • A) * ∑' m : ℕ, (z⁻¹ • A) ^ m)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp
          hsum1.hasSum.tendsto_sum_nat
      have htele (N : ℕ) :
          (1 - z⁻¹ • A) * ∑ m ∈ Finset.range N, (z⁻¹ • A) ^ m = 1 - (z⁻¹ • A) ^ N := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul,
            ← pow_succ']
          abel
      have h0 : Tendsto (fun N ↦ (z⁻¹ • A) ^ N) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le)
            ((div_lt_one hR_pos).mpr hRA))
      exact tendsto_nhds_unique htend (by simpa [htele] using tendsto_const_nhds.sub h0)
    have hinv_eq : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ =
        z⁻¹ • ∑' m : ℕ, (z⁻¹ • A) ^ m := by
      refine Matrix.inv_eq_right_inv ?_
      have hfac : z • (1 : Matrix ι ι ℂ) - A = z • (1 - z⁻¹ • A) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
      rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
        hmul_S]
    rw [hinv_eq, smul_smul, ← tsum_const_smul'' (z ^ k * z⁻¹)]
    refine tsum_congr fun m ↦ ?_
    rw [smul_pow, smul_smul]
    congr 1
    rw [zpow_sub₀ hz_ne, zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast, zpow_one, inv_pow]
    ring
  have hunif :
      TendstoUniformlyOn partialSum (fun z ↦ z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) atTop
        (Metric.sphere (0 : ℂ) R) := by
    have hq_lt : ‖A‖ / R < 1 := (div_lt_one hR_pos).mpr hRA
    have hbound_m (m : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
        ‖(z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m‖ ≤ R ^ k / R * (‖A‖ / R) ^ m := by
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hApow : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
        induction m with
        | zero => simpa using l2_opNorm_one_le (ι := ι)
        | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))
      rw [norm_smul, norm_zpow, hz_norm, zpow_sub₀ hR_pos.ne', zpow_sub₀ hR_pos.ne',
        zpow_natCast, zpow_natCast, zpow_one]
      calc
        R ^ k / R ^ m / R * ‖A ^ m‖ ≤ R ^ k / R ^ m / R * ‖A‖ ^ m :=
          mul_le_mul_of_nonneg_left hApow (by positivity)
        _ = R ^ k / R * (‖A‖ / R) ^ m := by rw [div_pow]; ring
    have hsumm : Summable (fun m : ℕ ↦ R ^ k / R * (‖A‖ / R) ^ m) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le) hq_lt).mul_left _
    have htend := tendstoUniformlyOn_tsum_nat hsumm hbound_m
    refine htend.congr_right fun z hz ↦ (hterm_eq z hz).symm
  have hcont_N (N : ℕ) : ContinuousOn (partialSum N) (Metric.sphere (0 : ℂ) R) := by
    induction N with
    | zero => simpa [partialSum] using continuousOn_const
    | succ N ih =>
      have heq : partialSum (N + 1) =
          fun z ↦ partialSum N z + (z ^ ((k : ℤ) - (N : ℤ) - 1)) • A ^ N := by
        ext z
        simp only [partialSum, Finset.sum_range_succ]
      rw [heq]
      refine ih.add ((continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl ?_).smul continuousOn_const)
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact norm_pos_iff.mp (hz_norm ▸ hR_pos)
  have htend_int :=
    hunif.tendsto_circleIntegral_of_continuousOn hR_pos.le (Filter.Eventually.of_forall hcont_N)
  have hval_N (N : ℕ) (hN : k < N) :
      (∮ z in C((0 : ℂ), R), partialSum N z) = (2 * Real.pi * Complex.I : ℂ) • A ^ k := by
    have hint_m (m : ℕ) :
        CircleIntegrable (fun z : ℂ ↦ z ^ ((k : ℤ) - (m : ℤ) - 1) • A ^ m) 0 R := by
      refine ContinuousOn.circleIntegrable hR_pos.le ?_
      refine (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl ?_).smul continuousOn_const
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact norm_pos_iff.mp (hz_norm ▸ hR_pos)
    have hsum_ci :
        (∮ z in C((0 : ℂ), R), partialSum N z) =
          ∑ m ∈ Finset.range N, ∮ z in C((0 : ℂ), R),
            z ^ ((k : ℤ) - (m : ℤ) - 1) • A ^ m :=
      circleIntegral.integral_fun_sum (fun m _ ↦ hint_m m)
    rw [hsum_ci, Finset.sum_eq_single k]
    · have hexp : ((k : ℤ) - (k : ℤ) - 1) = -1 := by omega
      simp only [hexp, _root_.zpow_neg_one]
      rw [circleIntegral.integral_smul_const]
      simpa using congrArg (· • A ^ k) (circleIntegral.integral_sub_center_inv (0 : ℂ) hR_pos.ne')
    · intro m _ hmk
      rw [circleIntegral.integral_smul_const]
      have hne : ((k : ℤ) - (m : ℤ) - 1) ≠ -1 := by omega
      have h0 := circleIntegral.integral_sub_zpow_of_ne hne (0 : ℂ) (0 : ℂ) R
      simp only [sub_zero] at h0
      rw [h0, zero_smul]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr hN) hk_not
  have heq_int :
      (∮ z in C((0 : ℂ), R), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        (2 * Real.pi * Complex.I : ℂ) • A ^ k := by
    refine tendsto_nhds_unique htend_int ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    exact (hval_N N hN).symm
  rw [heq_int, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Kreiss Matrix Theorem (Spijker `e |ι| K(A)` dimension-linear upper bound):**
whenever `spectrum ℂ A ⊆ closedBall 0 1` and the Kreiss resolvent quotient is bounded above,
`‖A ^ k‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A` for every `k : ℕ`. -/
theorem kreiss_upper_spijker_power_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}))
    (k : ℕ) :
    ‖A ^ k‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by
  by_cases hempty : IsEmpty ι
  · rw [Subsingleton.elim (A ^ k) 0, norm_zero]
    simp [Fintype.card_eq_zero]
  · have hnonempty : Nonempty ι := not_isEmpty_iff.mp hempty
    have hK_ge1 : 1 ≤ kreissConstant A := one_le_kreissConstant_of_bddAbove A hbdd
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by
      simp [Real.one_le_exp zero_le_one]
    rcases eq_or_ne k 0 with rfl | hk_ne
    · rw [pow_zero]
      calc
        ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := l2_opNorm_one_le
        _ = 1 * 1 * 1 := by ring
        _ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by gcongr
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      let r : ℝ := 1 + 1 / (k : ℝ)
      have hr1 : 1 < r := by
        simp only [r]
        linarith [one_div_pos.mpr hk_pos]
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      by_cases hAkx : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x = 0
      · rw [hAkx, norm_zero]
        positivity
      · have hx_ne : x ≠ 0 := fun h0 ↦ hAkx (by simp [h0])
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        let u : EuclideanSpace ℂ ι := ((‖x‖ : ℂ)⁻¹) • x
        have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        let v : EuclideanSpace ℂ ι := (A ^ k).toEuclideanLin u
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply hAkx
          rw [toEuclideanCLM_apply_eq]
          have hxu : x = (‖x‖ : ℂ) • u := by
            simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
          conv_lhs => rw [hxu]
          rw [map_smul]
          change (‖x‖ : ℂ) • v = 0
          rw [hv0, smul_zero]
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let y : EuclideanSpace ℂ ι := ((‖v‖ : ℂ)⁻¹) • v
        have hy_norm : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        have hnorm_eq : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x‖ =
            ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖ * ‖x‖ := by
          have hinner : ⟪y, v⟫_ℂ = (‖v‖ : ℂ) := by
            have hvv : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) * (‖v‖ : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]
              simp [Complex.coe_algebraMap, sq]
            rw [show y = ((‖v‖ : ℂ)⁻¹) • v from rfl, inner_smul_left, hvv, map_inv₀,
              Complex.conj_ofReal, ← mul_assoc,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_mul]
          have hv_scale : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x‖ = ‖v‖ * ‖x‖ := by
            rw [toEuclideanCLM_apply_eq]
            have hxu : x = (‖x‖ : ℂ) • u := by
              simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
            conv_lhs => rw [hxu]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
            ring
          rw [hv_scale, show (A ^ k).toEuclideanLin u = v from rfl, hinner, Complex.norm_real,
            Real.norm_eq_abs, abs_norm]
        rw [hnorm_eq]
        refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
        let f : ℂ → ℂ := fun z ↦ ⟪y, (z • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u⟫_ℂ
        let L : Matrix ι ι ℂ →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun B ↦ ⟪y, B.toEuclideanLin u⟫_ℂ
              map_add' := fun B₁ B₂ ↦ by simp [map_add, inner_add_right]
              map_smul' := fun c B ↦ by simp [map_smul, inner_smul_right] }
        have hL_apply (B : Matrix ι ι ℂ) : L B = ⟪y, B.toEuclideanLin u⟫_ℂ := rfl
        have hf_eq (z : ℂ) : f z = L ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) := rfl
        have hcauchy :
            ⟪y, (A ^ k).toEuclideanLin u⟫_ℂ =
              (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C((0 : ℂ), r), z ^ k * f z := by
          have hM := congrArg L (circleIntegral_pow_smul_resolvent A hspec hr1 k)
          rw [map_smul] at hM
          have hint :
              CircleIntegrable (fun z : ℂ ↦ z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) 0 r := by
            refine ContinuousOn.circleIntegrable hr_pos.le ?_
            refine (continuousOn_id.pow k).smul ?_
            refine (differentiableOn_resolvent_compl_spectrum A).continuousOn.mono
              fun z hz hmem ↦ ?_
            have hle : ‖z‖ ≤ 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
            have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            linarith
          have hcomm :
              L (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
                ∮ z in C((0 : ℂ), r), L (z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) := by
            simp only [circleIntegral]
            rw [← L.intervalIntegral_comp_comm hint.out]
            congr 1
            ext θ
            simp
          rw [hcomm, hL_apply] at hM
          simpa only [smul_eq_mul, map_smul, hf_eq] using hM.symm
        have hf_diff : DifferentiableOn ℂ f (spectrum ℂ A)ᶜ := by
          have : f = fun z ↦ L ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) := funext hf_eq
          rw [this]
          exact L.differentiable.comp_differentiableOn (differentiableOn_resolvent_compl_spectrum A)
        have hopen_compl : IsOpen (spectrum ℂ A)ᶜ := (spectrum.isClosed A).isOpen_compl
        have hsphere_compl : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∈ (spectrum ℂ A)ᶜ := by
          intro z hz hmem
          have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
          have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          linarith
        have hibp :
            (∮ z in C((0 : ℂ), r), z ^ k * f z) =
              -((k + 1 : ℂ)⁻¹) * (∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z) := by
          have hzero :=
            circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr_pos.le
              (f := fun z : ℂ ↦ (z ^ (k + 1) / (k + 1 : ℂ)) * f z)
              (f' := fun z : ℂ ↦ z ^ k * f z + (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z)
              (fun z hz ↦ by
                have hda : HasDerivAt f (deriv f z) z :=
                  (hf_diff.differentiableAt (hopen_compl.mem_nhds (hsphere_compl z hz))).hasDerivAt
                have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1) / (k + 1 : ℂ)) (z ^ k) z := by
                  have h1 := (hasDerivAt_pow (k + 1) z).div_const ((k + 1 : ℂ))
                  have hne : ((k + 1 : ℂ)) ≠ 0 := Nat.cast_add_one_ne_zero k
                  convert h1 using 1
                  push_cast
                  field_simp [hne]
                exact (hpow.mul hda).hasDerivWithinAt)
          have hint1 : CircleIntegrable (fun z : ℂ ↦ z ^ k * f z) 0 r :=
            ((continuousOn_id.pow k).mul
              (hf_diff.continuousOn.mono hsphere_compl)).circleIntegrable hr_pos.le
          have hint2 :
              CircleIntegrable (fun z : ℂ ↦ (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z) 0 r :=
            (((continuousOn_id.pow (k + 1)).div_const _).mul
              (((hf_diff.analyticOnNhd hopen_compl).deriv.continuousOn).mono
                hsphere_compl)).circleIntegrable hr_pos.le
          rw [circleIntegral.integral_add hint1 hint2] at hzero
          have hpull :
              (∮ z in C((0 : ℂ), r), (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z) =
                ((k + 1 : ℂ)⁻¹) * (∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z) := by
            rw [← circleIntegral.integral_const_mul]
            refine circleIntegral.integral_congr hr_pos.le fun z _ ↦ ?_
            ring
          rw [hpull] at hzero
          linear_combination hzero
        obtain ⟨p, q, hp_deg, hq_deg, hq_eval, hrat⟩ :=
          exists_rational_rep_resolvent_inner A y u
        have hq_ne (θ : ℝ) : q.eval (circleMap 0 r θ) ≠ 0 := by
          rw [hq_eval]
          have hnot : circleMap 0 r θ ∉ spectrum ℂ A :=
            hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)
          have hunit : IsUnit (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A) := by
            simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
          exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
        have hf_bound (θ : ℝ) :
            ‖p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)‖ ≤
              kreissConstant A / (r - 1) := by
          have hnot : circleMap 0 r θ ∉ spectrum ℂ A :=
            hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)
          rw [← hrat _ hnot]
          have hnorm_cm : ‖circleMap 0 r θ‖ = r := by
            rw [norm_circleMap_zero, abs_of_pos hr_pos]
          have hres_le : ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
              kreissConstant A / (r - 1) := by
            have hK_le := le_kreissConstant_of_bddAbove A hbdd (hnorm_cm ▸ hr1)
            rw [hnorm_cm] at hK_le
            exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr hK_le
          calc
            ‖⟪y, (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u⟫_ℂ‖
                ≤ ‖y‖ * ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u‖ :=
              norm_inner_le_norm _ _
            _ ≤ 1 * (‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖u‖) := by
              rw [hy_norm, ← toEuclideanCLM_apply_eq]
              gcongr
              simpa [Matrix.l2_opNorm_toEuclideanCLM] using
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                  (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹).le_opNorm u
            _ = ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by rw [hu_norm]; ring
            _ ≤ kreissConstant A / (r - 1) := hres_le
        have hspijker :=
          spijker_rational_arc_length_le hp_deg hq_deg hr_pos
            (div_nonneg (kreissConstant_nonneg A) (sub_pos.mpr hr1).le) hq_ne hf_bound
        have hderiv_match (θ : ℝ) :
            ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (k + 1) * deriv f (circleMap 0 r θ))‖ =
              r ^ (k + 1) *
                ‖deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ := by
          have hchain_d :
              HasDerivAt (fun t : ℝ ↦ f (circleMap 0 r t))
                (deriv f (circleMap 0 r θ) * deriv (circleMap 0 r) θ) θ := by
            have hda : HasDerivAt f (deriv f (circleMap 0 r θ)) (circleMap 0 r θ) :=
              (hf_diff.differentiableAt (hopen_compl.mem_nhds
                (hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)))).hasDerivAt
            have hcm : HasDerivAt (circleMap 0 r) (deriv (circleMap 0 r) θ) θ :=
              (hasDerivAt_circleMap 0 r θ).congr_deriv (deriv_circleMap 0 r θ).symm
            exact (hda.scomp θ hcm).congr_deriv (by simp [smul_eq_mul, mul_comm])
          have hfeq_rat : (fun t : ℝ ↦ f (circleMap 0 r t)) =
              fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t) :=
            funext fun t ↦ hrat _ (hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le t))
          have hd_eq :
              deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ =
                deriv f (circleMap 0 r θ) * deriv (circleMap 0 r) θ := by
            rw [← hfeq_rat]
            exact hchain_d.deriv
          rw [hd_eq, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_circleMap_zero,
            abs_of_pos hr_pos]
          ring
        have hnorm_ibp :
            ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖ ≤
              (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                (Fintype.card ι : ℝ) * kreissConstant A := by
          rw [hcauchy, hibp, norm_mul, norm_mul, norm_inv, norm_neg, norm_inv]
          have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
            simp [abs_of_pos Real.pi_pos]
          have hk1_norm : ‖((k + 1 : ℂ))‖ = (k + 1 : ℝ) := by
            rw [show ((k + 1 : ℂ)) = (((k + 1 : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [hpi_norm, hk1_norm]
          have hint_le :
              ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖ ≤
                r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                  (kreissConstant A / (r - 1))) := by
            calc
              ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖
                  ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
                      ‖deriv (circleMap 0 r) θ •
                        ((circleMap 0 r θ) ^ (k + 1) * deriv f (circleMap 0 r θ))‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by positivity)
              _ = r ^ (k + 1) * ∫ θ in (0 : ℝ)..2 * Real.pi,
                    ‖deriv (fun t : ℝ ↦
                      p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ := by
                simp_rw [hderiv_match]
                rw [intervalIntegral.integral_const_mul]
              _ ≤ r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                    (kreissConstant A / (r - 1))) :=
                mul_le_mul_of_nonneg_left hspijker (pow_nonneg hr_pos.le _)
          calc
            (2 * Real.pi)⁻¹ * ((k + 1 : ℝ)⁻¹ * ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖)
                ≤ (2 * Real.pi)⁻¹ * ((k + 1 : ℝ)⁻¹ *
                    (r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                      (kreissConstant A / (r - 1))))) := by
              gcongr
            _ = (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                  (Fintype.card ι : ℝ) * kreissConstant A := by
              have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
              have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
              have hr1_ne : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
              field_simp [hpi_ne, hk1_ne, hr1_ne]
        have hfactor_le : r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1)) ≤ Real.exp 1 := by
          have hsimp : r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1)) = (1 + 1 / (k : ℝ)) ^ k := by
            have hr_eq : r = (k + 1 : ℝ) / (k : ℝ) := by
              simp only [r]
              field_simp [hk_pos.ne']
            have hr1_eq : r - 1 = 1 / (k : ℝ) := by simp [r]
            rw [pow_succ, hr1_eq]
            conv_lhs => rw [hr_eq]
            have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hk_pos.ne', hk1_ne]
          rw [hsimp]
          calc
            (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
            _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
        calc
          ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖
              ≤ (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                  (Fintype.card ι : ℝ) * kreissConstant A := hnorm_ibp
          _ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by gcongr

private lemma kreiss_upper_cauchy_time_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ}
    (hC : ∀ (z : ℂ), 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
    (n : ℕ) :
    ‖A ^ n‖ ≤ Real.exp 1 * C * ((n : ℝ) + 1) := by
  have hC0 : 0 ≤ C := by
    have hz2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have h2 := (hC 2 hz2).2
    have h2norm : ‖(2 : ℂ)‖ - 1 = 1 := by norm_num
    have h2' : ‖resolvent A (2 : ℂ)‖ ≤ C := by
      rwa [h2norm, div_one] at h2
    exact (norm_nonneg _).trans h2'
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim (A ^ n) 0, norm_zero]
    positivity
  · have hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact (spectrum.mem_iff.mp hz) (spectrum.mem_resolventSet_iff.mp (hC z hgt).1)
    have hres_inv : ∀ z : ℂ, 1 < ‖z‖ → ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ C / (‖z‖ - 1) := by
      intro z hz
      obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.mp (hC z hz).1
      have hU' : (U : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) - A := by
        rw [hU, Algebra.algebraMap_eq_smul_one]
      have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
        rw [resolvent, ← hU, Ring.inverse_unit, Matrix.inv_eq_left_inv]
        rw [← hU']
        exact U.inv_mul
      exact hres ▸ (hC z hz).2
    let r : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr1 : 1 < r := by
      dsimp [r]
      linarith [one_div_pos.mpr hn1_pos]
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hcauchy :
        A ^ n = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (∮ z in C((0 : ℂ), r), z ^ n • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) :=
      (circleIntegral_pow_smul_resolvent A hspec hr1 n).symm
    have hint_le :
        ‖∮ z in C((0 : ℂ), r), z ^ n • (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
          2 * Real.pi * (r ^ (n + 1) * (C / (r - 1))) := by
      have hnorm_pt : ∀ θ : ℝ,
          ‖deriv (circleMap 0 r) θ •
              ((circleMap 0 r θ) ^ n •
                ((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹)‖ ≤
            r ^ (n + 1) * (C / (r - 1)) := by
        intro θ
        have hcm : ‖circleMap 0 r θ‖ = r := by
          rw [norm_circleMap_zero, abs_of_pos hr_pos]
        have hres : ‖((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ C / (r - 1) := by
          simpa [hcm] using hres_inv (circleMap 0 r θ) (by rwa [hcm])
        rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, hcm, Complex.norm_I, mul_one,
          norm_pow, hcm]
        calc
          r * (r ^ n * ‖((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖)
              = r ^ (n + 1) * ‖((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
                  rw [pow_succ']; ring
          _ ≤ r ^ (n + 1) * (C / (r - 1)) :=
              mul_le_mul_of_nonneg_left hres (pow_nonneg hr_pos.le _)
      have hint_c :
          CircleIntegrable (fun z : ℂ ↦ z ^ n • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) 0 r := by
        refine ContinuousOn.circleIntegrable hr_pos.le ?_
        refine (continuousOn_id.pow n).smul ?_
        exact (differentiableOn_resolvent_compl_spectrum A).continuousOn.mono
          fun z hz hmem ↦ by
            have hle : ‖z‖ ≤ 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
            have hzr : ‖z‖ = r := by
              simpa [Metric.mem_sphere, dist_zero_right] using hz
            linarith
      calc
        ‖∮ z in C((0 : ℂ), r), z ^ n • (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
            ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
                ‖deriv (circleMap 0 r) θ •
                  ((circleMap 0 r θ) ^ n •
                    ((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹)‖ := by
              simpa [circleIntegral] using
                (intervalIntegral.norm_integral_le_integral_norm
                  (f := fun θ ↦ deriv (circleMap 0 r) θ •
                    ((circleMap 0 r θ) ^ n •
                      ((circleMap 0 r θ) • (1 : Matrix ι ι ℂ) - A)⁻¹))
                  Real.two_pi_pos.le)
        _ ≤ ∫ _θ in (0 : ℝ)..2 * Real.pi, r ^ (n + 1) * (C / (r - 1)) :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_c.out.norm
              intervalIntegrable_const (fun θ _ ↦ hnorm_pt θ)
        _ = 2 * Real.pi * (r ^ (n + 1) * (C / (r - 1))) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hnorm_An : ‖A ^ n‖ ≤ r ^ (n + 1) * (C / (r - 1)) := by
      rw [hcauchy, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        simp [abs_of_pos Real.pi_pos]
      rw [hpi_norm]
      calc
        (2 * Real.pi)⁻¹ * ‖∮ z in C((0 : ℂ), r), z ^ n • (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (r ^ (n + 1) * (C / (r - 1)))) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = r ^ (n + 1) * (C / (r - 1)) := by
            have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            field_simp [hpi_ne]
    have hr_sub : C / (r - 1) = C * ((n : ℝ) + 1) := by
      have hr1_eq : r - 1 = 1 / ((n : ℝ) + 1) := by simp [r]
      rw [hr1_eq, one_div, div_inv_eq_mul]
    have hr_exp : r ^ (n + 1) ≤ Real.exp 1 := by
      calc
        r ^ (n + 1) ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ (n + 1) :=
          pow_le_pow_left₀ hr_pos.le
            (by simpa [r, add_comm] using Real.add_one_le_exp (1 / ((n : ℝ) + 1))) (n + 1)
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by
          push_cast
          rw [mul_one_div_cancel hn1_pos.ne']
    rw [hr_sub] at hnorm_An
    calc
      ‖A ^ n‖ ≤ r ^ (n + 1) * (C * ((n : ℝ) + 1)) := hnorm_An
      _ ≤ Real.exp 1 * (C * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hr_exp (mul_nonneg hC0 hn1_pos.le)
      _ = Real.exp 1 * C * ((n : ℝ) + 1) := by ring

/-- **Discharged `WantedExt/Analysis/KreissMatrixTheoremWanted.lean#L34-L39` Two-Branch Converse
Kreiss Matrix Theorem (`matrix_pow_le_of_resolvent_bound`):**
If `∀ z, 1 < ‖z‖ → z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1)`, then for every
`n : ℕ`, `‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1)`.
Combines both Spijker's dimension-linear Cauchy-IBP arc-length bound (`e * C * N`) and the
time-finite Cauchy contour bound on `|z| = 1 + 1 / (n + 1)` (`e * C * (n + 1)`). -/
theorem matrix_pow_le_of_resolvent_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {C : ℝ}
    (hC : ∀ (z : ℂ), 1 < ‖z‖ →
      z ∈ resolventSet ℂ A ∧ ‖resolvent A z‖ ≤ C / (‖z‖ - 1))
    (n : ℕ) :
    ‖A ^ n‖ ≤ Real.exp 1 * C * min (Fintype.card ι : ℝ) ((n : ℝ) + 1) := by
  have hC0 : 0 ≤ C := by
    have hz2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have h2 := (hC 2 hz2).2
    have h2norm : ‖(2 : ℂ)‖ - 1 = 1 := by norm_num
    have h2' : ‖resolvent A (2 : ℂ)‖ ≤ C := by
      rwa [h2norm, div_one] at h2
    exact (norm_nonneg _).trans h2'
  have htime : ‖A ^ n‖ ≤ Real.exp 1 * C * ((n : ℝ) + 1) :=
    kreiss_upper_cauchy_time_bound hC n
  have hdim : ‖A ^ n‖ ≤ Real.exp 1 * C * (Fintype.card ι : ℝ) := by
    have hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact (spectrum.mem_iff.mp hz) (spectrum.mem_resolventSet_iff.mp (hC z hgt).1)
    have hpt : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ C := by
      intro z hz
      obtain ⟨U, hU⟩ := spectrum.mem_resolventSet_iff.mp (hC z hz).1
      have hU' : (U : Matrix ι ι ℂ) = z • (1 : Matrix ι ι ℂ) - A := by
        rw [hU, Algebra.algebraMap_eq_smul_one]
      have hres : resolvent A z = (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
        rw [resolvent, ← hU, Ring.inverse_unit, Matrix.inv_eq_left_inv]
        rw [← hU']
        exact U.inv_mul
      have hle : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ C / (‖z‖ - 1) := hres ▸ (hC z hz).2
      exact (le_div_iff₀' (sub_pos.mpr hz)).mp hle
    have hbdd : BddAbove
        ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) :=
      ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩
    have hK_le : kreissConstant A ≤ C :=
      Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz) hC0
    calc
      ‖A ^ n‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A :=
        kreiss_upper_spijker_power_bound A hspec hbdd n
      _ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * C := by gcongr
      _ = Real.exp 1 * C * (Fintype.card ι : ℝ) := by ring
  rw [mul_min_of_nonneg _ _ (mul_nonneg (Real.exp_nonneg 1) hC0)]
  exact le_min hdim htime

/-- **LeVeque–Trefethen (1984, `doi:10.1007/BF01934916`) Non-Normal Transient Growth Witness:**
On `Fin 2`, for every `r, a : ℂ`, `J = !![r, a; 0, r]` satisfies
`(J ^ n) 0 1 = (n : ℂ) * r ^ (n - 1) * a`; with `r = (1 - 1 / ((n : ℝ) + 1) : ℂ)` and `a = 1`
(`1 ≤ n`), `‖J ^ n‖` grows linearly in `n` (`n * (1 - 1 / (n + 1)) ^ (n - 1) ≤ ‖J ^ n‖`), showing
sharpness of both `n + 1` and `dim` scaling in `matrix_pow_le_of_resolvent_bound`. -/
theorem leveque_trefethen_fin_two_transient_witness (n : ℕ) (hn : 1 ≤ n) :
    let r : ℂ := ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![r, 1], ![0, r]]
    (∀ k : ℕ, 1 ≤ k →
      (J ^ k) = Matrix.of ![![r ^ k, (k : ℂ) * r ^ (k - 1)], ![0, r ^ k]]) ∧
      (n : ℝ) * (1 - 1 / ((n : ℝ) + 1)) ^ (n - 1) ≤ ‖J ^ n‖ := by
  intro r J
  have hpow : ∀ k : ℕ, 1 ≤ k →
      J ^ k = Matrix.of ![![r ^ k, (k : ℂ) * r ^ (k - 1)], ![0, r ^ k]] := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m'
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [J]
      · have ih' := ih (by omega)
        rw [pow_succ, ih', show m' + 1 - 1 = m' by omega, show m' + 1 + 1 - 1 = m' + 1 by omega]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          (simp [J, Fin.isValue]; all_goals (try rw [pow_succ]); all_goals ring)
  refine ⟨hpow, ?_⟩
  have hn_pos : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hact : ‖((J ^ n).toEuclideanLin e1).ofLp 0‖ ≤ ‖(J ^ n).toEuclideanLin e1‖ := by
    simpa [EuclideanSpace.norm_eq] using PiLp.norm_apply_le ((J ^ n).toEuclideanLin e1) 0
  have hcoord : ((J ^ n).toEuclideanLin e1).ofLp 0 = (n : ℂ) * r ^ (n - 1) := by
    rw [hpow n hn]
    simp [e1, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hclm : ‖(J ^ n).toEuclideanLin e1‖ ≤ ‖J ^ n‖ := by
    rw [Matrix.cstar_norm_def, ← toEuclideanCLM_apply_eq]
    simpa [he1] using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (J ^ n)).le_opNorm e1
  have hnorm_coord : ‖((J ^ n).toEuclideanLin e1).ofLp 0‖ =
      (n : ℝ) * (1 - 1 / ((n : ℝ) + 1)) ^ (n - 1) := by
    rw [hcoord, norm_mul, norm_pow, Complex.norm_natCast]
    congr 1
    dsimp [r]
    rw [Complex.norm_real, Real.norm_of_nonneg hn_pos]
  exact hnorm_coord ▸ hact.trans hclm

end DiscreteKreiss

/-! ## Section 3: Matrix Support Irreducibility, Permutation Equivalence, Varga (2000), and Bauer–Fike (1960) -/

section IrreducibleAndBauerFike

section SupportIrreducibility

variable {ι R : Type*} [Zero R]

/-- A matrix is support-irreducible if every index reaches every other along nonzero off-diagonal
entries from row to column (`ReflTransGen (fun k l ↦ k ≠ l ∧ A k l ≠ 0)`). -/
def IsSupportIrreducible (A : Matrix ι ι R) : Prop :=
  ∀ i j, ReflTransGen (fun k l ↦ k ≠ l ∧ A k l ≠ 0) i j

/-- Reachability along a subgraph of nonzero off-diagonal entries implies support irreducibility. -/
theorem IsSupportIrreducible.of_reachable {A : Matrix ι ι R} {r : ι → ι → Prop}
    (hreach : ∀ i j, ReflTransGen r i j)
    (hentry : ∀ ⦃i j⦄, r i j → i ≠ j ∧ A i j ≠ 0) : IsSupportIrreducible A := by
  intro i j
  induction hreach i j with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hentry h)

/-- Support irreducibility whenever every off-diagonal entry is nonzero. -/
theorem IsSupportIrreducible.of_forall_ne_zero {A : Matrix ι ι R}
    (hA : ∀ i j, i ≠ j → A i j ≠ 0) : IsSupportIrreducible A := by
  classical
  refine .of_reachable (r := fun i j ↦ i ≠ j) (fun i j ↦ ?_) fun i j h ↦ ⟨h, hA i j h⟩
  by_cases h : i = j
  · exact h ▸ .refl
  · exact .single h

/-- Support irreducibility passes to the transpose. -/
theorem IsSupportIrreducible.transpose {A : Matrix ι ι R} (hA : IsSupportIrreducible A) :
    IsSupportIrreducible A.transpose := by
  intro i j
  refine ReflTransGen.mono ?_ i j (reflTransGen_swap.2 (hA j i))
  intro k l hkl
  exact ⟨Ne.symm hkl.1, hkl.2⟩

/-- A matrix is support-irreducible iff its transpose is support-irreducible. -/
theorem isSupportIrreducible_transpose_iff {A : Matrix ι ι R} :
    IsSupportIrreducible A.transpose ↔ IsSupportIrreducible A :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Cut characterization: `IsSupportIrreducible A` holds iff every proper nonempty partition
`(s, sᶜ)` has a nonzero edge from `sᶜ` to `s`. -/
theorem isSupportIrreducible_iff_cut (A : Matrix ι ι R) : IsSupportIrreducible A ↔
    ∀ s : Set ι, s.Nonempty → sᶜ.Nonempty → ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0 := by
  classical
  constructor
  · intro h s ⟨j, hj⟩ ⟨i, hi⟩
    by_contra hcross
    have stay (k l : ι) (hk : k ∉ s) (hkl : k ≠ l ∧ A k l ≠ 0) : l ∉ s :=
      fun hl ↦ hcross ⟨k, hk, l, hl, hkl.2⟩
    have path_stays {k : ι} (p : ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k) : k ∉ s := by
      induction p with
      | refl => exact hi
      | tail _ hkl ih => exact stay _ _ ih hkl
    exact path_stays (h i j) hj
  · intro h i j
    by_contra hj
    let s : Set ι := {k | ¬ ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k}
    have hi : i ∉ s := fun hn ↦ hn .refl
    obtain ⟨k, hk, l, hl, hkl⟩ := h s ⟨j, hj⟩ ⟨i, hi⟩
    have hne : k ≠ l := fun e ↦ hk (e ▸ hl)
    have hpath : ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k := not_not.mp hk
    exact hl (hpath.tail ⟨hne, hkl⟩)

/-- **Bridged `atlas-lean` `Irreducible.lean#L125-L127` Block-Relabeling Equivalence:**
`IsSupportIrreducible A` holds iff no simultaneous row-column relabeling `top ⊕ bottom ≃ ι` with
`Nonempty top` and `Nonempty bottom` produces a zero lower-left off-diagonal block. -/
theorem isSupportIrreducible_iff_no_zero_lower_block {ι : Type u_idx} {R : Type*} [Zero R]
    (A : Matrix ι ι R) :
    IsSupportIrreducible A ↔ ¬ ∃ top bottom : Type u_idx,
      Nonempty top ∧ Nonempty bottom ∧ ∃ e : top ⊕ bottom ≃ ι,
        A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) = 0 := by
  classical
  rw [isSupportIrreducible_iff_cut]
  constructor
  · rintro h ⟨top, bottom, ⟨a⟩, ⟨b⟩, e, hz⟩
    let s : Set ι := Set.range (e ∘ Sum.inl)
    have not_mem (b' : bottom) : e (Sum.inr b') ∉ s := by
      rintro ⟨a', ha'⟩
      cases e.injective ha'
    obtain ⟨i, hi, j, ⟨a', rfl⟩, hij⟩ := h s ⟨_, a, rfl⟩ ⟨_, not_mem b⟩
    rcases e.surjective i with ⟨a₀ | b₀, rfl⟩
    · exact hi ⟨a₀, rfl⟩
    · exact hij (congr_fun (congr_fun hz b₀) a')
  · intro h s hs hsc
    by_contra hcross
    apply h
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hsc
    refine ⟨↥s, ↥(sᶜ), ⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩, Equiv.Set.sumCompl s, ?_⟩
    apply Matrix.ext
    intro i j
    change A i.val j.val = 0
    by_contra hij
    exact hcross ⟨i.val, i.property, j.val, j.property, hij⟩

/-- Every Mathlib-irreducible nonnegative matrix is support-irreducible. -/
theorem matrix_isIrreducible_isSupportIrreducible {R : Type*} [Ring R] [LinearOrder R]
    {A : Matrix ι ι R} (hA : A.IsIrreducible) : IsSupportIrreducible A := by
  intro i j
  let : Quiver ι := Matrix.toQuiver A
  obtain ⟨p, -⟩ := hA.connected i j
  induction p with
  | nil => exact .refl
  | @cons b c _ e ih =>
    by_cases hbc : b = c
    · exact hbc ▸ ih
    · exact ih.tail ⟨hbc, e.down.ne'⟩

end SupportIrreducibility

private lemma permMatrix_mul_mul_transpose_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) (A : Matrix n n R) (i j : n) :
    (σ.permMatrix R * A * (σ.permMatrix R).transpose) i j = A (σ i) (σ j) := by
  have hv : σ⁻¹.permMatrix R *ᵥ Pi.single j (1 : R) = Pi.single (σ j) (1 : R) := by
    rw [Matrix.permMatrix_mulVec]
    ext r
    simp only [Function.comp_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have h : ((σ.permMatrix R * A * (σ.permMatrix R).transpose) *ᵥ Pi.single j (1 : R)) i =
      A (σ i) (σ j) := by
    rw [Matrix.transpose_permMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_single_one, Matrix.permMatrix_mulVec]
    rfl
  simpa [Matrix.mulVec_single_one] using h

/-- **Discharged `WantedExt/Analysis/IrreducibleMatrixWanted.lean#L31-L37` Permutation
Irreducibility Equivalence (`isSupportIrreducible_iff_no_permuted_zero_lower_block`):**
Over any `[RCLike 𝕜]` (`ℝ` or `ℂ`) with `1 ≤ n`, `A : Matrix (Fin n) (Fin n) 𝕜` is
support-irreducible if and only if no permutation conjugation `P A Pᵀ` produces a zero lower-left
`(n - k) × k` block (`0 < k < n`). -/
theorem isSupportIrreducible_iff_no_permuted_zero_lower_block
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (_hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsSupportIrreducible A ↔
      ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, k ≤ i.val → j.val < k →
          (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0 := by
  rw [isSupportIrreducible_iff_cut]
  constructor
  · rintro hcut ⟨σ, k, hk0, hkn, hzero⟩
    let s : Set (Fin n) := {x : Fin n | (σ⁻¹ x).val < k}
    have hs : s.Nonempty := ⟨σ ⟨0, hk0.trans hkn⟩, by simp [s, hk0]⟩
    have hsc : sᶜ.Nonempty := ⟨σ ⟨k, hkn⟩, by simp [s]⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hcut s hs hsc
    have h1 : k ≤ (σ⁻¹ x).val := by simpa [s] using hx
    have h2 : (σ⁻¹ y).val < k := hy
    have hz := hzero (σ⁻¹ x) (σ⁻¹ y) h1 h2
    rw [permMatrix_mul_mul_transpose_apply] at hz
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hz
    exact hxy hz
  · intro hno s hs hsc
    by_contra hcross
    push Not at hcross
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∈ s
    let k : ℕ := S.card
    have hk0 : 0 < k := by
      rcases hs with ⟨a, ha⟩
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hkn : k < n := by
      rcases hsc with ⟨b, hb⟩
      have hssub : S ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun hEq ↦ by
          have := (Finset.mem_filter.mp (hEq ▸ Finset.mem_univ b)).2
          exact hb this⟩
      simpa [k] using (Finset.card_lt_card hssub)
    have hcard_top : Fintype.card {x : Fin n // x ∈ (S : Set (Fin n))} = k := by
      simp [k]
    have hcard_bot : Fintype.card {x : Fin n // x ∈ ((S : Set (Fin n))ᶜ)} = n - k := by
      have h := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ (S : Set (Fin n)))
      simp only [Fintype.card_fin, Set.mem_compl_iff] at h ⊢
      rw [h, hcard_top]
    let eTop : {x : Fin n // x ∈ (S : Set (Fin n))} ≃ Fin k :=
      (Fintype.equivFin _).trans (finCongr hcard_top)
    let eBot : {x : Fin n // x ∈ (S : Set (Fin n))ᶜ} ≃ Fin (n - k) :=
      (Fintype.equivFin _).trans (finCongr hcard_bot)
    let eSum : {x : Fin n // x ∈ (S : Set (Fin n))} ⊕
        {x : Fin n // x ∈ (S : Set (Fin n))ᶜ} ≃ Fin n :=
      Equiv.Set.sumCompl (S : Set (Fin n))
    have hk_add : k + (n - k) = n := Nat.add_sub_cancel' hkn.le
    let σ : Equiv.Perm (Fin n) :=
      (finCongr hk_add.symm).trans
        (finSumFinEquiv.symm.trans ((eTop.symm.sumCongr eBot.symm).trans eSum))
    apply hno
    refine ⟨σ, k, hk0, hkn, fun i j hi hj ↦ ?_⟩
    rw [permMatrix_mul_mul_transpose_apply]
    have hσi : σ i ∉ s := by
      have hfin : (finSumFinEquiv.symm (finCongr hk_add.symm i)) =
          Sum.inr ⟨i.1 - k, by omega⟩ := by
        apply finSumFinEquiv.injective
        ext
        simp [finSumFinEquiv_apply_right, Nat.add_sub_cancel' hi]
      have hmem : σ i = (eSum (Sum.inr (eBot.symm ⟨i.1 - k, by omega⟩))) := by
        dsimp [σ]
        rw [hfin]
        rfl
      have hnotS : σ i ∉ (S : Set (Fin n)) := by
        rw [hmem]
        exact (eBot.symm ⟨i.1 - k, by omega⟩).2
      intro hmem_s
      exact hnotS (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_s⟩))
    have hσj : σ j ∈ s := by
      have hfin : (finSumFinEquiv.symm (finCongr hk_add.symm j)) =
          Sum.inl ⟨j.1, hj⟩ := by
        apply finSumFinEquiv.injective
        ext
        simp [finSumFinEquiv_apply_left]
      have hmem : σ j = (eSum (Sum.inl (eTop.symm ⟨j.1, hj⟩))) := by
        dsimp [σ]
        rw [hfin]
        rfl
      have hinS : σ j ∈ (S : Set (Fin n)) := by
        rw [hmem]
        exact (eTop.symm ⟨j.1, hj⟩).2
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hinS)).2
    exact hcross (σ i) hσi (σ j) hσj

/-- **Varga (2000, `doi:10.1007/978-3-642-05156-2`) Taussky–Varga Theorem:**
Every square matrix `A : Matrix ι ι 𝕜` (`[Fintype ι] [DecidableEq ι] [RCLike 𝕜]`) that is
support-irreducible, weakly diagonally dominant (`∀ i, ∑ j ≠ i, ‖A i j‖ ≤ ‖A i i‖`), and strictly
diagonally dominant in at least one row `i₀` is nonsingular (`IsUnit A`). -/
theorem varga_irreducible_diagonally_dominant_isUnit {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hirr : IsSupportIrreducible A)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ ‖A i i‖)
    {i₀ : ι} (hstrict : ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ < ‖A i₀ i₀‖) :
    IsUnit A := by
  by_contra hnu
  have hdet : A.det = 0 := by
    by_contra hd0
    exact hnu ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd0))
  obtain ⟨x, hx0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnonempty : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    exact hx0 (Subsingleton.elim x 0)
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ ‖x i‖)
    Finset.univ_nonempty
  set M : ℝ := ‖x imax‖
  have hM_pos : 0 < M := by
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hx0
    ext j
    exact norm_eq_zero.mp (le_antisymm ((himax j (Finset.mem_univ j)).trans_eq hM0)
      (norm_nonneg _))
  let S : Set ι := {i : ι | ‖x i‖ = M}
  have hS_ne : S.Nonempty := ⟨imax, rfl⟩
  have hrow_eq (i : ι) (hi : i ∈ S) :
      (∀ j ∈ Finset.univ.erase i, A i j ≠ 0 → j ∈ S) ∧
        ‖A i i‖ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
    have hxi_norm : ‖x i‖ = M := hi
    have hi_ker := congrFun hker i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * x j) (Finset.mem_univ i)] at hi_ker
    have hAx : A i i * x i = - ∑ j ∈ Finset.univ.erase i, A i j * x j :=
      eq_neg_of_add_eq_zero_left hi_ker
    have hnorm_row : ‖A i i‖ * M ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ := by
      calc
        ‖A i i‖ * M = ‖A i i * x i‖ := by rw [norm_mul, hxi_norm]
        _ = ‖∑ j ∈ Finset.univ.erase i, A i j * x j‖ := by rw [hAx, norm_neg]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    have hsum_le : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ ≤
        (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * M := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (norm_nonneg _)
    have hdom_mul : (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * M ≤ ‖A i i‖ * M :=
      mul_le_mul_of_nonneg_right (hdom i) hM_pos.le
    have h_eq1 : ‖A i i‖ * M = (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * M :=
      le_antisymm (hnorm_row.trans hsum_le) hdom_mul
    have h_eq2 : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖x j‖ =
        ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * M := by
      have : (∑ j ∈ Finset.univ.erase i, ‖A i j‖) * M =
          ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * M := Finset.sum_mul _ _ _
      linarith [hnorm_row, hsum_le, hdom_mul]
    refine ⟨fun j hj hAij ↦ ?_, mul_right_cancel₀ hM_pos.ne' h_eq1⟩
    by_contra hnotS
    have hxj_lt : ‖x j‖ < M :=
      lt_of_le_of_ne (himax j (Finset.mem_univ j)) hnotS
    have hterm_lt : ‖A i j‖ * ‖x j‖ < ‖A i j‖ * M :=
      mul_lt_mul_of_pos_left hxj_lt (norm_pos_iff.mpr hAij)
    have hstrict_sum : ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖x k‖ <
        ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * M :=
      Finset.sum_lt_sum (fun k _ ↦
        mul_le_mul_of_nonneg_left (himax k (Finset.mem_univ k)) (norm_nonneg _)) ⟨j, hj, hterm_lt⟩
    linarith
  have hi₀_notS : i₀ ∉ S := fun h ↦
    hstrict.ne (hrow_eq i₀ h).2.symm
  have hSc_ne : Sᶜ.Nonempty := ⟨i₀, hi₀_notS⟩
  obtain ⟨i, hi_mem, j, hj_notS, hAij⟩ :=
    (isSupportIrreducible_iff_cut A).mp hirr Sᶜ hSc_ne (by simpa using hS_ne)
  have hiS : i ∈ S := not_not.mp hi_mem
  have hj_ne : j ≠ i := fun h ↦ hj_notS (h ▸ hiS)
  exact hj_notS ((hrow_eq i hiS).1 j (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩) hAij)

/-! ### Bauer–Fike Eigenvalue Perturbation Theorems (`Bauer–Fike '60`) -/

private lemma exists_mem_spectrum_of_mem_spectrum_ringInverse {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {z t : ℂ} (hz : z ∉ spectrum ℂ A)
    (ht : t ∈ spectrum ℂ (Ring.inverse (z • (1 : H →L[ℂ] H) - A))) :
    ∃ w ∈ spectrum ℂ A, (z - w)⁻¹ = t := by
  have hunitB : IsUnit (z • (1 : H →L[ℂ] H) - A) := by
    by_contra hnu
    apply hz
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact hnu
  have hRunit : IsUnit (Ring.inverse (z • (1 : H →L[ℂ] H) - A)) := by
    obtain ⟨u, hu⟩ := hunitB
    exact ⟨u⁻¹, by rw [← hu, Ring.inverse_unit]⟩
  have htne : t ≠ 0 := by
    intro ht0
    have hneg : IsUnit (algebraMap ℂ (H →L[ℂ] H) t
        - Ring.inverse (z • (1 : H →L[ℂ] H) - A)) := by
      rw [ht0, map_zero, zero_sub]
      exact hRunit.neg
    exact (spectrum.mem_iff.mp ht) hneg
  have e1 : t • ((z - t⁻¹) • (1 : H →L[ℂ] H) - A)
      = t • (z • (1 : H →L[ℂ] H) - A) - 1 := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_sub, mul_inv_cancel₀ htne,
      sub_smul, one_smul]
    abel
  have e2 : algebraMap ℂ (H →L[ℂ] H) t - Ring.inverse (z • (1 : H →L[ℂ] H) - A)
      = Ring.inverse (z • (1 : H →L[ℂ] H) - A) * (t • (z • (1 : H →L[ℂ] H) - A) - 1) := by
    rw [mul_sub, mul_one, mul_smul_comm, Ring.inverse_mul_cancel _ hunitB,
      Algebra.algebraMap_eq_smul_one]
  have hfac : algebraMap ℂ (H →L[ℂ] H) t - Ring.inverse (z • (1 : H →L[ℂ] H) - A)
      = Ring.inverse (z • (1 : H →L[ℂ] H) - A)
          * (t • ((z - t⁻¹) • (1 : H →L[ℂ] H) - A)) :=
    e2.trans (congrArg _ e1.symm)
  refine ⟨z - t⁻¹, ?_, by rw [sub_sub_self, inv_inv]⟩
  by_contra hnot
  have hunitC : IsUnit ((z - t⁻¹) • (1 : H →L[ℂ] H) - A) := by
    by_contra hnu
    apply hnot
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact hnu
  have hunitS : IsUnit (t • (1 : H →L[ℂ] H)) := by
    refine ⟨⟨t • (1 : H →L[ℂ] H), t⁻¹ • (1 : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul, mul_one, mul_inv_cancel₀ htne, one_smul]
    · rw [smul_mul_smul, mul_one, inv_mul_cancel₀ htne, one_smul]
  have hunitP : IsUnit (t • ((z - t⁻¹) • (1 : H →L[ℂ] H) - A)) := by
    have hsmul : t • ((z - t⁻¹) • (1 : H →L[ℂ] H) - A)
        = (t • (1 : H →L[ℂ] H)) * ((z - t⁻¹) • (1 : H →L[ℂ] H) - A) := by
      rw [smul_mul_assoc, one_mul]
    rw [hsmul]
    exact hunitS.mul hunitC
  have hunitL : IsUnit (algebraMap ℂ (H →L[ℂ] H) t
      - Ring.inverse (z • (1 : H →L[ℂ] H) - A)) := by
    rw [hfac]
    exact hRunit.mul hunitP
  exact (spectrum.mem_iff.mp ht) hunitL

private lemma isStarNormal_algebraMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℂ) : IsStarNormal (algebraMap ℂ (H →L[ℂ] H) z) := by
  refine ⟨?_⟩
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  show (starRingEnd ℂ) z • (1 : H →L[ℂ] H) * (z • (1 : H →L[ℂ] H))
    = (z • (1 : H →L[ℂ] H)) * ((starRingEnd ℂ) z • (1 : H →L[ℂ] H))
  rw [smul_mul_smul, smul_mul_smul, mul_comm]

private lemma isStarNormal_ringInverse_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} [IsStarNormal A] {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    IsStarNormal (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - A)) := by
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - A) := by
    by_contra hnu
    exact hz (spectrum.mem_iff.mpr hnu)
  have hcomm : Commute (algebraMap ℂ (H →L[ℂ] H) z) (star A) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Commute, SemiconjBy, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hB : IsStarNormal (algebraMap ℂ (H →L[ℂ] H) z - A) :=
    hcomm.isStarNormal_sub (ha := isStarNormal_algebraMap z)
  have hunit' : IsStarNormal (↑hunit.unit : H →L[ℂ] H) := by
    rw [hunit.unit_spec]
    exact hB
  rw [← hunit.unit_spec, Ring.inverse_unit]
  exact inferInstance

/-- **Normal-Operator Resolvent Norm Bound (`bauer_fike_norm_ringInverse_le`):**
if `A` is a normal bounded linear operator on a nontrivial complex Hilbert space and
`z ∉ spectrum ℂ A`, then `‖(z I - A)⁻¹‖ ≤ (infDist z (spectrum ℂ A))⁻¹`. -/
theorem bauer_fike_norm_ringInverse_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : H →L[ℂ] H} [IsStarNormal A] {z : ℂ} (hz : z ∉ spectrum ℂ A) :
    ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - A)‖ ≤
      (Metric.infDist z (spectrum ℂ A))⁻¹ := by
  set R := Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - A)
  set d := Metric.infDist z (spectrum ℂ A) with hd
  have hspec_nonempty : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hdpos : 0 < d :=
    ((spectrum.isClosed A).notMem_iff_infDist_pos hspec_nonempty).mp hz
  have : IsStarNormal R := isStarNormal_ringInverse_sub hz
  obtain ⟨t₀, ht₀, ht₀norm⟩ := spectrum.exists_nnnorm_eq_spectralRadius R
  have ht₀' : t₀ ∈ spectrum ℂ (Ring.inverse (z • (1 : H →L[ℂ] H) - A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact ht₀
  obtain ⟨w, hw, ht₀w⟩ := exists_mem_spectrum_of_mem_spectrum_ringInverse hz ht₀'
  have hnorm : ‖R‖₊ = ‖t₀‖₊ :=
    (ENNReal.coe_inj.mp (ht₀norm.trans (IsStarNormal.spectralRadius_eq_nnnorm R))).symm
  have hzw : z - w ≠ 0 := by
    intro h
    have hwz : w = z := (eq_of_sub_eq_zero h).symm
    exact hz (hwz ▸ hw)
  have hdw : d ≤ ‖z - w‖ := by
    have h := Metric.infDist_le_dist_of_mem (s := spectrum ℂ A) hw (x := z)
    rwa [dist_eq_norm] at h
  have hdnn : (Real.toNNReal d) ≤ ‖z - w‖₊ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal d hdpos.le, coe_nnnorm]
    exact hdw
  have hle : ‖R‖₊ ≤ Real.toNNReal (d⁻¹) := by
    rw [hnorm, ← ht₀w, nnnorm_inv, Real.toNNReal_inv]
    exact (inv_le_inv₀ (nnnorm_pos.mpr hzw) (Real.toNNReal_pos.mpr hdpos)).mpr hdnn
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal (d⁻¹) (inv_nonneg.mpr hdpos.le)] at hle
  exact hle

/-- **Normal-Operator Bauer–Fike Perturbation Theorem (`bauer_fike_infDist_le`):**
for normal `A` and any bounded perturbation `E`, `infDist μ (spectrum ℂ A) ≤ ‖E‖` whenever
`μ ∈ spectrum ℂ (A + E)`. -/
theorem bauer_fike_infDist_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A E : H →L[ℂ] H} [IsStarNormal A] {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    Metric.infDist μ (spectrum ℂ A) ≤ ‖E‖ := by
  by_contra hlt
  push Not at hlt
  set d := Metric.infDist μ (spectrum ℂ A) with hd
  have hμnot : μ ∉ spectrum ℂ A := by
    intro hmem
    rw [hd, Metric.infDist_zero_of_mem hmem] at hlt
    exact (not_lt_of_ge (norm_nonneg E)) hlt
  have hres := bauer_fike_norm_ringInverse_le (A := A) hμnot
  have hdpos : 0 < d :=
    ((spectrum.isClosed A).notMem_iff_infDist_pos (spectrum.nonempty A)).mp hμnot
  have hRE : ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E‖ < 1 := by
    calc ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E‖
        ≤ ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A)‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ d⁻¹ * ‖E‖ := mul_le_mul_of_nonneg_right hres (norm_nonneg E)
      _ < d⁻¹ * d := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hdpos)
      _ = 1 := inv_mul_cancel₀ hdpos.ne'
  have hunit1 : IsUnit (1 - Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E) :=
    isUnit_one_sub_of_norm_lt_one hRE
  have hunitB : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - A) := by
    by_contra hnu
    exact hμnot (spectrum.mem_iff.mpr hnu)
  have hfactor : algebraMap ℂ (H →L[ℂ] H) μ - (A + E)
      = (algebraMap ℂ (H →L[ℂ] H) μ - A)
          * (1 - Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E) := by
    calc algebraMap ℂ (H →L[ℂ] H) μ - (A + E)
        = (algebraMap ℂ (H →L[ℂ] H) μ - A) - E := by rw [sub_add_eq_sub_sub]
      _ = (algebraMap ℂ (H →L[ℂ] H) μ - A)
            - (algebraMap ℂ (H →L[ℂ] H) μ - A)
                * (Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E) := by
          rw [← mul_assoc, Ring.mul_inverse_cancel _ hunitB, one_mul]
      _ = (algebraMap ℂ (H →L[ℂ] H) μ - A)
            * (1 - Ring.inverse (algebraMap ℂ (H →L[ℂ] H) μ - A) * E) := by
          rw [mul_sub, mul_one]
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - (A + E)) := hfactor ▸ hunitB.mul hunit1
  exact (spectrum.mem_iff.mp hμ) hunit

/-- Self-adjoint spectral Hausdorff bound: for self-adjoint `A` and `A + E`,
`Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ (A + E)) ≤ ‖E‖`. -/
theorem bauer_fike_hausdorffDist_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hAE : IsSelfAdjoint (A + E)) :
    Metric.hausdorffDist (spectrum ℂ A) (spectrum ℂ (A + E)) ≤ ‖E‖ := by
  have : IsStarNormal A := hA.isStarNormal
  have : IsStarNormal (A + E) := hAE.isStarNormal
  apply Metric.hausdorffDist_le_of_infDist (norm_nonneg E)
  · intro x hx
    have hmem : x ∈ spectrum ℂ ((A + E) + (-E)) := by rwa [add_neg_cancel_right]
    simpa [norm_neg] using bauer_fike_infDist_le (A := A + E) (E := -E) hmem
  · intro μ hμ
    exact bauer_fike_infDist_le (A := A) (E := E) hμ

/-- **Bauer–Fike (1960, `doi:10.1007/BF01386217`) Diagonalizable Matrix Theorem
(`bauer_fike_diagonalizable`):**
for `A = V * Matrix.diagonal lam * V⁻¹` (`V : (Matrix n n ℂ)ˣ`) and any perturbation `E`, every
`μ ∈ spectrum ℂ (A + E)` satisfies `∃ i, ‖μ - lam i‖ ≤ ‖(V : Matrix n n ℂ)‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ * ‖E‖`. -/
theorem bauer_fike_diagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    (V : (Matrix n n ℂ)ˣ) (lam : n → ℂ) (E : Matrix n n ℂ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ) + E)) :
    ∃ i, ‖μ - lam i‖ ≤ ‖(V : Matrix n n ℂ)‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ * ‖E‖ := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ (Matrix n n ℂ)
  set K := ‖(V : Matrix n n ℂ)‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ * ‖E‖
  rcases isEmpty_or_nonempty n with hn | hn
  · exfalso
    exact (spectrum.mem_iff.mp hμ) (isUnit_of_subsingleton _)
  by_contra hcon
  push Not at hcon
  have hne : ∀ i, μ - lam i ≠ 0 := fun i h ↦ by
    have := hcon i
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  set w : n → ℂ := fun i ↦ (μ - lam i)⁻¹
  set D : Matrix n n ℂ := Matrix.diagonal fun i ↦ μ - lam i
  have hDw : D * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hne i)
  have hwD : Matrix.diagonal w * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hne i)
  have hshift : algebraMap ℂ (Matrix n n ℂ) μ -
      (V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ) =
      (V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ) := by
    have h1 : algebraMap ℂ (Matrix n n ℂ) μ =
        (V : Matrix n n ℂ) * Matrix.diagonal (fun _ ↦ μ) * (↑V⁻¹ : Matrix n n ℂ) := by
      rw [Matrix.algebraMap_eq_diagonal, Matrix.mul_assoc]
      rw [show (Matrix.diagonal fun _ : n ↦ μ) * (↑V⁻¹ : Matrix n n ℂ) =
          (↑V⁻¹ : Matrix n n ℂ) * Matrix.diagonal (fun _ : n ↦ μ) by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]]
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rfl
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  set U : (Matrix n n ℂ)ˣ :=
    { val := (V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ)
      inv := (V : Matrix n n ℂ) * Matrix.diagonal w * (↑V⁻¹ : Matrix n n ℂ)
      val_inv := by
        calc (V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ) *
              ((V : Matrix n n ℂ) * Matrix.diagonal w * (↑V⁻¹ : Matrix n n ℂ))
            = (V : Matrix n n ℂ) * D * ((↑V⁻¹ : Matrix n n ℂ) * (V : Matrix n n ℂ)) *
                Matrix.diagonal w * (↑V⁻¹ : Matrix n n ℂ) := by noncomm_ring
          _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc _ D, hDw,
                Matrix.mul_one, Units.mul_inv]
      inv_val := by
        calc (V : Matrix n n ℂ) * Matrix.diagonal w * (↑V⁻¹ : Matrix n n ℂ) *
              ((V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ))
            = (V : Matrix n n ℂ) * Matrix.diagonal w * ((↑V⁻¹ : Matrix n n ℂ) *
                (V : Matrix n n ℂ)) * D * (↑V⁻¹ : Matrix n n ℂ) := by noncomm_ring
          _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc _ (Matrix.diagonal w),
                hwD, Matrix.mul_one, Units.mul_inv] }
  have hunit : IsUnit (algebraMap ℂ (Matrix n n ℂ) μ -
      (V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ)) :=
    hshift ▸ U.isUnit
  have hexcl : 1 ≤ ‖Ring.inverse (algebraMap ℂ (Matrix n n ℂ) μ -
      ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ)))‖ * ‖E‖ := by
    have hone : 1 ≤ ‖Ring.inverse (algebraMap ℂ (Matrix n n ℂ) μ -
        ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ))) * E‖ := by
      by_contra hlt
      push Not at hlt
      apply hμ
      let R₀ := Ring.inverse (algebraMap ℂ (Matrix n n ℂ) μ -
        ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ)))
      have h1 : IsUnit (1 - R₀ * E) := isUnit_one_sub_of_norm_lt_one hlt
      have h2 : algebraMap ℂ (Matrix n n ℂ) μ -
          ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ) + E) =
          (U : Matrix n n ℂ) * (1 - R₀ * E) := by
        have hR : R₀ = (↑U⁻¹ : Matrix n n ℂ) := by
          dsimp [R₀]
          rw [hshift, show (V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ) =
            (U : Matrix n n ℂ) from rfl, Ring.inverse_unit]
        rw [mul_sub, mul_one, hR, ← mul_assoc, Units.mul_inv, one_mul,
          show (U : Matrix n n ℂ) = algebraMap ℂ (Matrix n n ℂ) μ -
            ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ)) from hshift.symm]
        abel
      change IsUnit (algebraMap ℂ (Matrix n n ℂ) μ -
        ((V : Matrix n n ℂ) * Matrix.diagonal lam * (↑V⁻¹ : Matrix n n ℂ) + E))
      rw [h2]
      exact U.isUnit.mul h1
    exact hone.trans (norm_mul_le _ _)
  rw [hshift, show (V : Matrix n n ℂ) * D * (↑V⁻¹ : Matrix n n ℂ) = (U : Matrix n n ℂ) from rfl,
    Ring.inverse_unit] at hexcl
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ ‖w i‖
  have hw : ‖w‖ ≤ ‖w i₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi₀
  have hUinv : ‖(↑U⁻¹ : Matrix n n ℂ)‖ ≤
      ‖(V : Matrix n n ℂ)‖ * ‖w i₀‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ := by
    change ‖(V : Matrix n n ℂ) * Matrix.diagonal w * (↑V⁻¹ : Matrix n n ℂ)‖ ≤ _
    calc _ ≤ ‖(V : Matrix n n ℂ) * Matrix.diagonal w‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ := norm_mul_le _ _
      _ ≤ ‖(V : Matrix n n ℂ)‖ * ‖Matrix.diagonal w‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ _ := by rw [Matrix.l2_opNorm_diagonal]; gcongr
  have hpos : 0 < ‖μ - lam i₀‖ := norm_pos_iff.2 (hne i₀)
  have hwi : ‖w i₀‖ = ‖μ - lam i₀‖⁻¹ := norm_inv _
  have hleK : 1 ≤ K * ‖μ - lam i₀‖⁻¹ := by
    calc (1 : ℝ) ≤ ‖(↑U⁻¹ : Matrix n n ℂ)‖ * ‖E‖ := hexcl
      _ ≤ ‖(V : Matrix n n ℂ)‖ * ‖w i₀‖ * ‖(↑V⁻¹ : Matrix n n ℂ)‖ * ‖E‖ := by gcongr
      _ = K * ‖μ - lam i₀‖⁻¹ := by rw [hwi]; ring
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at hleK
  exact absurd (hcon i₀) (not_lt.2 hleK)

end IrreducibleAndBauerFike

end PNP.KreissSmallPowerAndIrreducibleTheorem
