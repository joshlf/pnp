/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.LovettDiscrepancyAndRankCore

/-!
# Lovett (2016) Gaussian Half-Space Sampling & `2^{-O(√r)}` Monochromatic Rectangles

This module formalizes the core probabilistic half-space rounding theorem from Shachar Lovett,
*Communication is Bounded by Root of Rank* (*J. ACM* 63(1):1–9, 2016, `doi:10.1145/2724704`;
*STOC* 2014, pp. 842–846, `doi:10.1145/2591796.2591799`):

1. **Standard Gaussian Tail Bounds (`Section 1`):**
   - Establishes symmetry `P[Z ≤ -T] = P[Z ≥ T]`, the explicit lower bound
     `P[Z ≥ T] ≥ (√(2π))⁻¹ * exp(-(T + 1)^2 / 2)` for `T ≥ 0`, and the Gaussian shift-decay
     inequality `P[Z ≥ T + Δ] ≤ exp(-T * Δ) * P[Z ≥ T]` for `T, Δ ≥ 0`.
2. **Bivariate Half-Space Rounding on Orthonormal Bases (`Section 2`):**
   - For any two vectors `u, v` in `EuclideanSpace ℝ (Fin r)` under `stdGaussian`, proves:
     - When `⟪u, v⟫ = 0`: `P[⟪u, g⟫ ≤ -T ‖u‖ ∧ ⟪v, g⟫ ≥ T ‖v‖] ≥ P[Z ≥ T]^2`.
     - When `⟪u, v⟫ > 0`: `P[⟪u, g⟫ ≤ -T ‖u‖ ∧ ⟪v, g⟫ ≥ T ‖v‖] ≤ exp(-T * Δ) * P[Z ≥ T]^2`
       for every `0 ≤ Δ ≤ T * (⟪u, v⟫ / (‖u‖ * ‖v‖))`.
3. **One-Shot Bias Reduction & Unconditional `2^{-O(√r)}` Monochromatic Rectangle (`Section 3`):**
   - Combines `rowspace_orthonormal_factorization` (`LovettDiscrepancyAndRankCore`), Markov pruning
     on heavy rows/columns, and Gaussian half-space expectation (`lovett_bias_reduction_step`) to
     shrink `1`-density by a factor of `80` per round with measure loss `2^9 * exp(512 √(q r))`.
   - Telescopes across `O(log r)` rounds into `zero_error_cleanup_of_sparse` to obtain
     `lovett_large_monochromatic_subrectangle` and `lovett_large_monochromatic_rectangle` with
     concrete exponent `lovettRectConst * (Nat.sqrt r + 1)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LovettLargeMonochromaticRectCore

open MeasureTheory ProbabilityTheory
open PNP.LovettDiscrepancyAndRankCore

/-- Negative-tail Gaussian half-space `{ g | inner ℝ u g ≤ -T * ‖u‖ }`. -/
def halfSpaceLE {r : Nat} (u : EuclideanSpace ℝ (Fin r)) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  { g | inner ℝ u g ≤ -T * ‖u‖ }

/-- Positive-tail Gaussian half-space `{ g | T * ‖v‖ ≤ inner ℝ v g }`. -/
def halfSpaceGE {r : Nat} (v : EuclideanSpace ℝ (Fin r)) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  { g | T * ‖v‖ ≤ inner ℝ v g }

private theorem measurableSet_halfSpaceLE {r : Nat} (u : EuclideanSpace ℝ (Fin r)) (T : ℝ) :
    MeasurableSet (halfSpaceLE u T) := by
  change MeasurableSet ((fun g : EuclideanSpace ℝ (Fin r) => inner ℝ u g) ⁻¹' Set.Iic (-T * ‖u‖))
  exact measurableSet_Iic.preimage
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable

private theorem measurableSet_halfSpaceGE {r : Nat} (v : EuclideanSpace ℝ (Fin r)) (T : ℝ) :
    MeasurableSet (halfSpaceGE v T) := by
  change MeasurableSet ((fun g : EuclideanSpace ℝ (Fin r) => inner ℝ v g) ⁻¹' Set.Ici (T * ‖v‖))
  exact measurableSet_Ici.preimage
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable

/-- Symmetry of the standard normal tail: `P[Z ≤ -T] = P[Z ≥ T]`. -/
theorem gaussianReal_std_Iic_neg (T : ℝ) :
    (gaussianReal 0 1).real (Set.Iic (-T)) = (gaussianReal 0 1).real (Set.Ici T) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hset : (gaussianReal 0 1) (Set.Iic (-T)) = (gaussianReal 0 1) (Set.Ici T) := by
    calc (gaussianReal 0 1) (Set.Iic (-T))
        = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Set.Iic (-T)) := by rw [hmap]
      _ = (gaussianReal 0 1) ((fun x : ℝ => -x) ⁻¹' Set.Iic (-T)) :=
          Measure.map_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 1) (Set.Ici T) := by
          congr 1
          ext x
          simp
  simp [measureReal_def, hset]

/-- Lower bound on the standard normal tail `P[Z ≥ T] ≥ (√(2π))⁻¹ * exp(-(T + 1)^2 / 2)` for
`T ≥ 0`, proved by restricting the Gaussian density to `[T, T + 1]`. -/
theorem gaussianReal_std_Ici_lb (T : ℝ) (hT : 0 ≤ T) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((T + 1) ^ 2) / 2) ≤
      (gaussianReal 0 1).real (Set.Ici T) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Ici T),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun _ _ =>
      gaussianPDFReal_nonneg 0 1 _)]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((T + 1) ^ 2) / 2)
  have hc_int : IntegrableOn (fun _ : ℝ => c) (Set.Icc T (T + 1)) volume := by
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hpdf_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc T (T + 1)) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hpt : ∀ x ∈ Set.Icc T (T + 1), c ≤ gaussianPDFReal 0 1 x := by
    intro x ⟨hxT, hxT1⟩
    simp only [c, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hx_nn : 0 ≤ x := hT.trans hxT
    have hsq : x ^ 2 ≤ (T + 1) ^ 2 := by nlinarith
    have hexp : -((T + 1) ^ 2) / 2 ≤ -x ^ 2 / 2 := by linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  have h1 : c = ∫ _ in Set.Icc T (T + 1), c ∂volume := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have h2 : ∫ _ in Set.Icc T (T + 1), c ∂volume ≤
      ∫ x in Set.Icc T (T + 1), gaussianPDFReal 0 1 x ∂volume :=
    setIntegral_mono_on hc_int hpdf_int measurableSet_Icc hpt
  have h3 : ∫ x in Set.Icc T (T + 1), gaussianPDFReal 0 1 x ∂volume ≤
      ∫ x in Set.Ici T, gaussianPDFReal 0 1 x ∂volume :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ (gaussianPDFReal_nonneg 0 1))
      (Filter.Eventually.of_forall fun _ hx => Set.Icc_subset_Ici_self hx)
  exact h1.trans_le (h2.trans h3)

/-- Positivity and `[0, 1]` bounds for the standard normal tail at any `T ≥ 0`. -/
theorem gaussianReal_std_Ici_pos_and_le_one (T : ℝ) (hT : 0 ≤ T) :
    0 < (gaussianReal 0 1).real (Set.Ici T) ∧ (gaussianReal 0 1).real (Set.Ici T) ≤ 1 := by
  refine ⟨lt_of_lt_of_le (by positivity) (gaussianReal_std_Ici_lb T hT), ?_⟩
  rw [measureReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) prob_le_one

/-- Gaussian tail shift decay: `P[Z ≥ T + Δ] ≤ exp(-T * Δ) * P[Z ≥ T]` for all `T` and `Δ ≥ 0`. -/
theorem gaussianReal_std_shift_le (T Δ : ℝ) (hΔ : 0 ≤ Δ) :
    (gaussianReal 0 1).real (Set.Ici (T + Δ)) ≤
      Real.exp (-T * Δ) * (gaussianReal 0 1).real (Set.Ici T) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => x + Δ) = gaussianReal Δ 1 := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := 1) Δ
  have hshift_eq : (gaussianReal 0 1) (Set.Ici T) = (gaussianReal Δ 1) (Set.Ici (T + Δ)) := by
    calc (gaussianReal 0 1) (Set.Ici T)
        = (gaussianReal 0 1) ((fun x : ℝ => x + Δ) ⁻¹' Set.Ici (T + Δ)) := by
          congr 1; ext x; simp
      _ = ((gaussianReal 0 1).map (fun x : ℝ => x + Δ)) (Set.Ici (T + Δ)) :=
          (Measure.map_apply (measurable_id.add_const Δ) measurableSet_Ici).symm
      _ = (gaussianReal Δ 1) (Set.Ici (T + Δ)) := by rw [hmap]
  rw [measureReal_def, measureReal_def, hshift_eq,
    gaussianReal_apply_eq_integral 0 hv (Set.Ici (T + Δ)),
    gaussianReal_apply_eq_integral Δ hv (Set.Ici (T + Δ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun _ _ =>
      gaussianPDFReal_nonneg 0 1 _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun _ _ =>
      gaussianPDFReal_nonneg Δ 1 _)]
  have hmul_int : IntegrableOn (fun x => Real.exp (-T * Δ) * gaussianPDFReal Δ 1 x)
      (Set.Ici (T + Δ)) volume :=
    ((integrable_gaussianPDFReal Δ 1).const_mul (Real.exp (-T * Δ))).integrableOn
  have hpt : ∀ x ∈ Set.Ici (T + Δ),
      gaussianPDFReal 0 1 x ≤ Real.exp (-T * Δ) * gaussianPDFReal Δ 1 x := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    have hexp : -x ^ 2 / 2 ≤ -T * Δ + (-(x - Δ) ^ 2 / 2) := by
      have hdiff : (-T * Δ + -(x - Δ) ^ 2 / 2) - (-x ^ 2 / 2) =
          Δ * (x - (T + Δ)) + Δ ^ 2 / 2 := by ring
      have hnn : 0 ≤ Δ * (x - (T + Δ)) + Δ ^ 2 / 2 := by
        have h1 : 0 ≤ x - (T + Δ) := by linarith
        positivity
      linarith
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-T * Δ + -(x - Δ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = Real.exp (-T * Δ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - Δ) ^ 2 / 2)) := by
          rw [Real.exp_add]
          ring
  have hint_le := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hmul_int
    measurableSet_Ici hpt
  rw [integral_const_mul] at hint_le
  exact hint_le

private theorem ne_zero_dim_of_ne_zero {r : Nat} (u : EuclideanSpace ℝ (Fin r)) (hu : u ≠ 0) :
    0 < r := by
  by_contra hr0
  obtain rfl : r = 0 := by omega
  apply hu
  ext i
  exact Fin.elim0 i

private theorem two_le_dim_of_orthonormal_pair {r : Nat} {e₀ e₁ : EuclideanSpace ℝ (Fin r)}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (horth : inner ℝ e₀ e₁ = 0) : 2 ≤ r := by
  have hon : Orthonormal ℝ ![e₀, e₁] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp
    · simp [h0]
    · simp [horth]
    · rw [real_inner_comm]; exact horth
    · simp [h1]
  have hcard := hon.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  exact hcard

private theorem inner_basis_expansion {r : Nat} (b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)))
    (i : Fin r) (x : Fin r → ℝ) :
    inner ℝ (b i) (∑ j : Fin r, x j • b j) = x i := by
  rw [inner_sum]
  have hterm : ∀ j : Fin r, inner ℝ (b i) (x j • b j) = if j = i then x i else 0 := by
    intro j
    rw [real_inner_smul_right]
    have hij := orthonormal_iff_ite.mp b.orthonormal i j
    rw [hij]
    by_cases hij_eq : j = i
    · subst hij_eq; simp
    · have hji_ne : i ≠ j := fun h => hij_eq h.symm
      simp [hij_eq, hji_ne]
  simp_rw [hterm]
  simp

/-- Measure of a negative half-space `{ g | ⟪u, g⟫ ≤ -T ‖u‖ }` under `stdGaussian` for nonzero `u`. -/
theorem stdGaussian_halfSpaceLE_eq {r : Nat} {u : EuclideanSpace ℝ (Fin r)} (hu : u ≠ 0) (T : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T) =
      (gaussianReal 0 1).real (Set.Ici T) := by
  have hr_pos : 0 < r := ne_zero_dim_of_ne_zero u hu
  have : NeZero r := ⟨Nat.ne_of_gt hr_pos⟩
  let e₀ : EuclideanSpace ℝ (Fin r) := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let v₀ : Fin r → EuclideanSpace ℝ (Fin r) := fun i => if i = 0 then e₀ else 0
  have hv₀ : Orthonormal ℝ (({0} : Set (Fin r)).domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have heq : (⟨i, hi⟩ : ({0} : Set (Fin r))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    subst hi hj
    simp [v₀, he₀_norm]
  obtain ⟨b, hb⟩ := hv₀.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b 0 = e₀ := by simpa [v₀] using hb 0 rfl
  let φ : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) := fun x => ∑ i : Fin r, x i • b i
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul_const (b i)
  have hstd := stdGaussian_eq_map_pi_orthonormalBasis b
  have hu_eq : u = ‖u‖ • b 0 := by
    rw [hb0, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
  have hinner : ∀ x : Fin r → ℝ, inner ℝ u (φ x) = ‖u‖ * x 0 := by
    intro x
    nth_rw 1 [hu_eq]
    rw [real_inner_smul_left, inner_basis_expansion]
  have hpre : φ ⁻¹' halfSpaceLE u T =
      (({0} : Finset (Fin r)) : Set (Fin r)).pi (fun _ => Set.Iic (-T)) := by
    ext x
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    simp only [Set.mem_preimage, halfSpaceLE, Set.mem_ofPred_eq, hinner, Set.mem_pi,
      Finset.mem_coe, Finset.mem_singleton, Set.mem_Iic]
    constructor
    · intro hx i hi
      subst hi
      nlinarith
    · intro hx
      have h0 := hx 0 rfl
      nlinarith
  have hm : (stdGaussian (EuclideanSpace ℝ (Fin r))) (halfSpaceLE u T) =
      gaussianReal 0 1 (Set.Iic (-T)) := by
    rw [hstd, Measure.map_apply hφ_meas (measurableSet_halfSpaceLE u T), hpre,
      Measure.pi_pi_finset]
    simp
  rw [measureReal_def, hm, ← measureReal_def, gaussianReal_std_Iic_neg]

/-- Measure of a positive half-space `{ g | T ‖v‖ ≤ ⟪v, g⟫ }` under `stdGaussian` for nonzero `v`. -/
theorem stdGaussian_halfSpaceGE_eq {r : Nat} {v : EuclideanSpace ℝ (Fin r)} (hv : v ≠ 0) (T : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceGE v T) =
      (gaussianReal 0 1).real (Set.Ici T) := by
  have hset : halfSpaceGE v T = halfSpaceLE (-v) T := by
    ext g
    simp only [halfSpaceGE, halfSpaceLE, Set.mem_ofPred_eq, inner_neg_left, norm_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact stdGaussian_halfSpaceLE_eq (neg_ne_zero.mpr hv) T

/-- Lower bound on the intersection of two orthogonal half-spaces under `stdGaussian`:
if `⟪u, v⟫ = 0` and `T ≥ 0`, then `P[⟪u, g⟫ ≤ -T ‖u‖ ∧ ⟪v, g⟫ ≥ T ‖v‖] ≥ P[Z ≥ T]^2`. -/
theorem stdGaussian_inter_halfSpace_ortho_ge {r : Nat} (u v : EuclideanSpace ℝ (Fin r))
    (horth : inner ℝ u v = 0) {T : ℝ} (hT : 0 ≤ T) :
    (gaussianReal 0 1).real (Set.Ici T) ^ 2 ≤
      (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T) := by
  obtain ⟨hp0_pos, hp0_le⟩ := gaussianReal_std_Ici_pos_and_le_one T hT
  have hp0_sq_le_p0 : (gaussianReal 0 1).real (Set.Ici T) ^ 2 ≤
      (gaussianReal 0 1).real (Set.Ici T) := by nlinarith
  have hp0_sq_le_one : (gaussianReal 0 1).real (Set.Ici T) ^ 2 ≤ 1 := by nlinarith
  by_cases hu0 : u = 0
  · have hLE_univ : halfSpaceLE u T = Set.univ := by
      ext g; simp [halfSpaceLE, hu0]
    rw [hLE_univ, Set.univ_inter]
    by_cases hv0 : v = 0
    · have hGE_univ : halfSpaceGE v T = Set.univ := by
        ext g; simp [halfSpaceGE, hv0]
      rw [hGE_univ]
      simpa using hp0_sq_le_one
    · rw [stdGaussian_halfSpaceGE_eq hv0 T]
      exact hp0_sq_le_p0
  · by_cases hv0 : v = 0
    · have hGE_univ : halfSpaceGE v T = Set.univ := by
        ext g; simp [halfSpaceGE, hv0]
      rw [hGE_univ, Set.inter_univ, stdGaussian_halfSpaceLE_eq hu0 T]
      exact hp0_sq_le_p0
    · let e₀ : EuclideanSpace ℝ (Fin r) := ‖u‖⁻¹ • u
      let e₁ : EuclideanSpace ℝ (Fin r) := ‖v‖⁻¹ • v
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
      have he₁_norm : ‖e₁‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      have horth_e : inner ℝ e₀ e₁ = 0 := by
        simp [e₀, e₁, real_inner_smul_left, inner_smul_right, horth]
      have h2r : 2 ≤ r := two_le_dim_of_orthonormal_pair he₀_norm he₁_norm horth_e
      have : NeZero r := ⟨by omega⟩
      have h01 : (0 : Fin r) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : 1 < r)] at hv
      let w : Fin r → EuclideanSpace ℝ (Fin r) := fun i =>
        if i = 0 then e₀ else if i = 1 then e₁ else 0
      have hw : Orthonormal ℝ (({0, 1} : Set (Fin r)).domRestrict w) := by
        rw [orthonormal_iff_ite]
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · simp [w, he₀_norm]
        · have hneq : (⟨0, hi⟩ : ({0, 1} : Set (Fin r))) ≠ ⟨1, hj⟩ := by
            intro h; exact h01 (congrArg Subtype.val h)
          simp only [Set.domRestrict_apply, hneq, ↓reduceIte]
          simp only [w, h01.symm, ↓reduceIte]
          exact horth_e
        · have hneq : (⟨1, hi⟩ : ({0, 1} : Set (Fin r))) ≠ ⟨0, hj⟩ := by
            intro h; exact h01.symm (congrArg Subtype.val h)
          simp only [Set.domRestrict_apply, hneq, ↓reduceIte]
          simp only [w, h01.symm, ↓reduceIte]
          rw [real_inner_comm]
          exact horth_e
        · simp [w, h01.symm, he₁_norm]
      obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      have hb0 : b 0 = e₀ := by
        simpa [w] using hb 0 (Set.mem_insert _ _)
      have hb1 : b 1 = e₁ := by
        have h := hb 1 (Set.mem_insert_of_mem _ rfl)
        simpa [w, h01.symm] using h
      let φ : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) := fun x => ∑ i : Fin r, x i • b i
      have hφ_meas : Measurable φ :=
        Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul_const (b i)
      have hu_eq : u = ‖u‖ • b 0 := by
        rw [hb0, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0)]
      have hv_eq : v = ‖v‖ • b 1 := by
        rw [hb1, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv0)]
      have hinner_u : ∀ x : Fin r → ℝ, inner ℝ u (φ x) = ‖u‖ * x 0 := by
        intro x
        nth_rw 1 [hu_eq]
        rw [real_inner_smul_left, inner_basis_expansion]
      have hinner_v : ∀ x : Fin r → ℝ, inner ℝ v (φ x) = ‖v‖ * x 1 := by
        intro x
        nth_rw 1 [hv_eq]
        rw [real_inner_smul_left, inner_basis_expansion]
      let S : Fin r → Set ℝ := fun i => if i = 0 then Set.Iic (-T) else Set.Ici T
      have hpre : φ ⁻¹' (halfSpaceLE u T ∩ halfSpaceGE v T) =
          (({0, 1} : Finset (Fin r)) : Set (Fin r)).pi S := by
        ext x
        have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        simp only [Set.mem_preimage, Set.mem_inter_iff, halfSpaceLE, halfSpaceGE,
          Set.mem_ofPred_eq, hinner_u, hinner_v, Set.mem_pi, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx0, hx1⟩ i (rfl | rfl)
          · simp only [S, ↓reduceIte, Set.mem_Iic]
            nlinarith
          · simp only [S, h01.symm, ↓reduceIte, Set.mem_Ici]
            nlinarith
        · intro hx
          have hx0 : x 0 ≤ -T := by simpa [S] using hx 0 (Or.inl rfl)
          have hx1 : T ≤ x 1 := by simpa [S, h01.symm] using hx 1 (Or.inr rfl)
          exact ⟨by nlinarith, by nlinarith⟩
      have hm : (stdGaussian (EuclideanSpace ℝ (Fin r))) (halfSpaceLE u T ∩ halfSpaceGE v T) =
          gaussianReal 0 1 (Set.Iic (-T)) * gaussianReal 0 1 (Set.Ici T) := by
        rw [stdGaussian_eq_map_pi_orthonormalBasis b,
          Measure.map_apply hφ_meas ((measurableSet_halfSpaceLE u T).inter (measurableSet_halfSpaceGE v T)),
          hpre, Measure.pi_pi_finset, Finset.prod_pair h01]
        simp [S, h01.symm]
      have hm_real : (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T) =
          (gaussianReal 0 1).real (Set.Ici T) ^ 2 := by
        rw [measureReal_def, hm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          gaussianReal_std_Iic_neg, sq]
      rw [hm_real]

/-- Upper bound on the intersection of positively correlated Gaussian half-spaces:
if `0 < ⟪u, v⟫`, `0 < T`, and `0 ≤ Δ ≤ T * (⟪u, v⟫ / (‖u‖ * ‖v‖))`, then
`P[⟪u, g⟫ ≤ -T ‖u‖ ∧ ⟪v, g⟫ ≥ T ‖v‖] ≤ exp(-T * Δ) * P[Z ≥ T]^2`. -/
theorem stdGaussian_inter_halfSpace_pos_le {r : Nat} (u v : EuclideanSpace ℝ (Fin r))
    (huv : 0 < inner ℝ u v) {T Δ : ℝ} (hT : 0 < T) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ T * (inner ℝ u v / (‖u‖ * ‖v‖))) :
    (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T) ≤
      Real.exp (-T * Δ) * (gaussianReal 0 1).real (Set.Ici T) ^ 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let a : EuclideanSpace ℝ (Fin r) := ‖u‖⁻¹ • u
  let b₀ : EuclideanSpace ℝ (Fin r) := ‖v‖⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
  have hb_norm : ‖b₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  let ρ : ℝ := inner ℝ a b₀
  have hρ_eq : ρ = inner ℝ u v / (‖u‖ * ‖v‖) := by
    simp only [ρ, a, b₀, real_inner_smul_left, inner_smul_right]
    field_simp [hnu.ne', hnv.ne']
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hρ_le_one : ρ ≤ 1 := by
    have hcs := abs_real_inner_le_norm a b₀
    rw [ha_norm, hb_norm, mul_one] at hcs
    exact (abs_le.mp hcs).2
  let w : EuclideanSpace ℝ (Fin r) := b₀ - ρ • a
  have haw : inner ℝ a w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha_norm,
      one_pow, mul_one, ρ]
    ring
  have hw_sq : ‖w‖ ^ 2 = 1 - ρ ^ 2 := by
    rw [show w = b₀ - ρ • a from rfl, norm_sub_sq_real, hb_norm, inner_smul_right,
      show inner ℝ b₀ a = inner ℝ a b₀ from real_inner_comm _ _, norm_smul, ha_norm,
      Real.norm_of_nonneg hρ_pos.le]
    change 1 ^ 2 - 2 * (ρ * ρ) + (ρ * 1) ^ 2 = 1 - ρ ^ 2
    ring
  by_cases hw0 : w = 0
  · have hρ1 : ρ = 1 := by
      have hwz : ‖w‖ ^ 2 = 0 := by simp [hw0]
      rw [hw_sq] at hwz
      nlinarith
    have hb_eq_a : b₀ = a := by
      have hsub0 : b₀ - (1 : ℝ) • a = 0 := by simpa [w, hρ1] using hw0
      simpa using sub_eq_zero.mp hsub0
    have hemp : halfSpaceLE u T ∩ halfSpaceGE v T = ∅ := by
      ext g
      simp only [Set.mem_inter_iff, halfSpaceLE, halfSpaceGE, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hLE hGE
      have h1 : inner ℝ a g ≤ -T := by
        have h : ‖u‖ * inner ℝ a g ≤ -T * ‖u‖ := by
          simpa [a, real_inner_smul_left, mul_assoc, hnu.ne'] using
            (show inner ℝ (‖u‖ • a) g ≤ -T * ‖u‖ by
              rwa [smul_inv_smul₀ hnu.ne'])
        nlinarith
      have h2 : T ≤ inner ℝ a g := by
        have h : T * ‖v‖ ≤ ‖v‖ * inner ℝ b₀ g := by
          simpa [b₀, real_inner_smul_left, mul_assoc, hnv.ne'] using
            (show T * ‖v‖ ≤ inner ℝ (‖v‖ • b₀) g by
              rwa [smul_inv_smul₀ hnv.ne'])
        rw [hb_eq_a] at h
        nlinarith
      linarith
    rw [hemp, measureReal_empty]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw_le_one : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by rw [hw_sq]; nlinarith [sq_nonneg ρ]
      nlinarith
    let e₀ : EuclideanSpace ℝ (Fin r) := a
    let e₁ : EuclideanSpace ℝ (Fin r) := ‖w‖⁻¹ • w
    have he₀_norm : ‖e₀‖ = 1 := ha_norm
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
    have horth : inner ℝ e₀ e₁ = 0 := by
      simp [e₀, e₁, inner_smul_right, haw]
    have h2r : 2 ≤ r := two_le_dim_of_orthonormal_pair he₀_norm he₁_norm horth
    have : NeZero r := ⟨by omega⟩
    have h01 : (0 : Fin r) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < r)] at hv
    let basisVec : Fin r → EuclideanSpace ℝ (Fin r) := fun i =>
      if i = 0 then e₀ else if i = 1 then e₁ else 0
    have hbv : Orthonormal ℝ (({0, 1} : Set (Fin r)).domRestrict basisVec) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [basisVec, he₀_norm]
      · have hneq : (⟨0, hi⟩ : ({0, 1} : Set (Fin r))) ≠ ⟨1, hj⟩ := by
          intro h; exact h01 (congrArg Subtype.val h)
        simp only [Set.domRestrict_apply, hneq, ↓reduceIte]
        simp only [basisVec, h01.symm, ↓reduceIte]
        exact horth
      · have hneq : (⟨1, hi⟩ : ({0, 1} : Set (Fin r))) ≠ ⟨0, hj⟩ := by
          intro h; exact h01.symm (congrArg Subtype.val h)
        simp only [Set.domRestrict_apply, hneq, ↓reduceIte]
        simp only [basisVec, h01.symm, ↓reduceIte]
        rw [real_inner_comm]
        exact horth
      · simp [basisVec, h01.symm, he₁_norm]
    obtain ⟨b, hb⟩ := hbv.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hb0 : b 0 = e₀ := by simpa [basisVec] using hb 0 (Set.mem_insert _ _)
    have hb1 : b 1 = e₁ := by
      have h := hb 1 (Set.mem_insert_of_mem _ rfl)
      simpa [basisVec, h01.symm] using h
    let φ : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) := fun x => ∑ i : Fin r, x i • b i
    have hφ_meas : Measurable φ :=
      Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).smul_const (b i)
    have hu_eq : u = ‖u‖ • b 0 := by
      rw [hb0]; exact (smul_inv_smul₀ hnu.ne' u).symm
    have hb₀_eq : b₀ = ρ • b 0 + ‖w‖ • b 1 := by
      rw [hb0, hb1]
      have hw_back : ‖w‖ • e₁ = w := smul_inv_smul₀ hw_pos.ne' w
      rw [hw_back]
      simp [e₀, w]
    have hv_eq : v = ‖v‖ • (ρ • b 0 + ‖w‖ • b 1) := by
      rw [← hb₀_eq]
      exact (smul_inv_smul₀ hnv.ne' v).symm
    have hinner_u : ∀ x : Fin r → ℝ, inner ℝ u (φ x) = ‖u‖ * x 0 := by
      intro x
      nth_rw 1 [hu_eq]
      rw [real_inner_smul_left, inner_basis_expansion]
    have hinner_v : ∀ x : Fin r → ℝ, inner ℝ v (φ x) = ‖v‖ * (ρ * x 0 + ‖w‖ * x 1) := by
      intro x
      nth_rw 1 [hv_eq]
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_basis_expansion, inner_basis_expansion]
    let S : Fin r → Set ℝ := fun i => if i = 0 then Set.Iic (-T) else Set.Ici (T + Δ)
    have hpre_sub : φ ⁻¹' (halfSpaceLE u T ∩ halfSpaceGE v T) ⊆
        (({0, 1} : Finset (Fin r)) : Set (Fin r)).pi S := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_inter_iff, halfSpaceLE, halfSpaceGE, Set.mem_ofPred_eq,
        hinner_u, hinner_v] at hx
      rcases hx with ⟨hLE, hGE⟩
      have hx0 : x 0 ≤ -T := by nlinarith
      have hlin : T ≤ ρ * x 0 + ‖w‖ * x 1 := by nlinarith
      have hwx1 : T + Δ ≤ ‖w‖ * x 1 := by
        have h1 : ρ * x 0 ≤ -(ρ * T) := by nlinarith
        have h2 : Δ ≤ T * ρ := by rw [hρ_eq]; exact hΔ
        nlinarith
      have hx1_pos : 0 < x 1 := by nlinarith
      have hx1 : T + Δ ≤ x 1 := by nlinarith
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simpa [S] using hx0
      · simpa [S, h01.symm] using hx1
    have hpi_measure : (Measure.pi fun _ : Fin r => gaussianReal 0 1)
          ((({0, 1} : Finset (Fin r)) : Set (Fin r)).pi S) =
        gaussianReal 0 1 (Set.Iic (-T)) * gaussianReal 0 1 (Set.Ici (T + Δ)) := by
      rw [Measure.pi_pi_finset, Finset.prod_pair h01]
      simp [S, h01.symm]
    have hreal_mono : (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T) ≤
        ((Measure.pi fun _ : Fin r => gaussianReal 0 1).real
          ((({0, 1} : Finset (Fin r)) : Set (Fin r)).pi S)) := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis b, measureReal_def,
        Measure.map_apply hφ_meas ((measurableSet_halfSpaceLE u T).inter (measurableSet_halfSpaceGE v T)),
        ← measureReal_def]
      exact measureReal_mono hpre_sub
    have hpi_real : (Measure.pi fun _ : Fin r => gaussianReal 0 1).real
          ((({0, 1} : Finset (Fin r)) : Set (Fin r)).pi S) =
        (gaussianReal 0 1).real (Set.Ici T) * (gaussianReal 0 1).real (Set.Ici (T + Δ)) := by
      rw [measureReal_def, hpi_measure, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        gaussianReal_std_Iic_neg]
    calc (stdGaussian (EuclideanSpace ℝ (Fin r))).real (halfSpaceLE u T ∩ halfSpaceGE v T)
        ≤ (gaussianReal 0 1).real (Set.Ici T) * (gaussianReal 0 1).real (Set.Ici (T + Δ)) :=
          hreal_mono.trans_eq hpi_real
      _ ≤ (gaussianReal 0 1).real (Set.Ici T) * (Real.exp (-T * Δ) * (gaussianReal 0 1).real (Set.Ici T)) :=
          mul_le_mul_of_nonneg_left (gaussianReal_std_shift_le T Δ hΔ0)
            measureReal_nonneg
      _ = Real.exp (-T * Δ) * (gaussianReal 0 1).real (Set.Ici T) ^ 2 := by ring

/-- Concrete helper: if `1 < r`, `1 / (4 * r) < q`, and `q = ones / (|A| * |B|)` with
`T = 16 * (q * r)^(1/4)`, then `T > 8`, `T^2 = 256 * √(q * r)`, and `(T + 1)^2 / 2 ≤ 256 √(q * r) + 1`. -/
private theorem lovett_threshold_bounds {q r : ℝ} (hr : 1 ≤ r) (hqr : 1 / 4 < q * r) :
    let T := 16 * (q * r) ^ ((1 : ℝ) / 4)
    8 < T ∧ T ^ 2 = 256 * Real.sqrt (q * r) ∧ (T + 1) ^ 2 ≤ 512 * Real.sqrt (q * r) + 2 := by
  intro T
  have _ : 1 ≤ r := hr
  have hqr_pos : 0 < q * r := by linarith
  have hquarter : (1 / 2 : ℝ) ^ (4 : Nat) < q * r := by norm_num; linarith
  have hrpow_gt : (1 / 2 : ℝ) < (q * r) ^ ((1 : ℝ) / 4) := by
    have hpow4 : ((1 / 2 : ℝ) ^ (4 : Nat)) ^ ((1 : ℝ) / 4) < (q * r) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow (by positivity) hquarter (by positivity)
    have hhalf : ((1 / 2 : ℝ) ^ (4 : Nat)) ^ ((1 : ℝ) / 4) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hhalf] at hpow4
  have hT_gt : 8 < T := by dsimp only [T]; linarith
  have hT_sq : T ^ 2 = 256 * Real.sqrt (q * r) := by
    dsimp only [T]
    rw [mul_pow, ← Real.rpow_natCast ((q * r) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul hqr_pos.le, Real.sqrt_eq_rpow]
    norm_num
  have hT1_sq : (T + 1) ^ 2 ≤ 512 * Real.sqrt (q * r) + 2 := by
    have h2 : (T + 1) ^ 2 ≤ 2 * T ^ 2 + 2 := by nlinarith
    linarith [hT_sq]
  exact ⟨hT_gt, hT_sq, hT1_sq⟩

private theorem norm_le_four_sqrt {q x : ℝ} (hq : 0 ≤ q)
    (hsq : x ^ 2 ≤ 16 * q) : x ≤ 4 * Real.sqrt q := by
  have h4 : 0 ≤ 4 * Real.sqrt q := mul_nonneg (by norm_num) (Real.sqrt_nonneg q)
  have hsq' : x ^ 2 ≤ (4 * Real.sqrt q) ^ 2 := by
    calc x ^ 2 ≤ 16 * q := hsq
      _ = (4 * Real.sqrt q) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq]; norm_num
  nlinarith

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      have hs_int : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hi]
      exact hi_int.add hs_int

private theorem prod_filter_indicator_sum {X Y α : Type*} [DecidableEq X] [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (E : X → Set α) (F : Y → Set α) (g : α)
    [DecidablePred (fun x => g ∈ E x)] [DecidablePred (fun y => g ∈ F y)]
    [DecidablePred (fun p : X × Y => g ∈ E p.1 ∩ F p.2)] :
    ((s.filter (fun x => g ∈ E x)).card : ℝ) * ((t.filter (fun y => g ∈ F y)).card : ℝ) =
      ∑ p ∈ s ×ˢ t, (E p.1 ∩ F p.2).indicator (fun _ => (1 : ℝ)) g := by
  have hcard : (s.filter (fun x => g ∈ E x)).card * (t.filter (fun y => g ∈ F y)).card =
      ((s ×ˢ t).filter (fun p => g ∈ E p.1 ∩ F p.2)).card := by
    rw [← Finset.card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_filter, Set.mem_inter_iff]
    tauto
  rw [← Nat.cast_mul, hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Set.indicator_apply]
  split_ifs <;> simp

private theorem prod_filter_and_indicator_sum {X Y α : Type*} [DecidableEq X] [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (E : X → Set α) (F : Y → Set α)
    (R : X × Y → Prop) (g : α)
    [DecidablePred (fun x => g ∈ E x)] [DecidablePred (fun y => g ∈ F y)]
    [DecidablePred R] [DecidablePred (fun p : X × Y => g ∈ E p.1 ∩ F p.2)] :
    (((s.filter (fun x => g ∈ E x) ×ˢ t.filter (fun y => g ∈ F y)).filter R).card : ℝ) =
      ∑ p ∈ (s ×ˢ t).filter R, (E p.1 ∩ F p.2).indicator (fun _ => (1 : ℝ)) g := by
  have hcard :
      ((s.filter (fun x => g ∈ E x) ×ˢ t.filter (fun y => g ∈ F y)).filter R).card =
      (((s ×ˢ t).filter R).filter (fun p => g ∈ E p.1 ∩ F p.2)).card := by
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_product, Finset.mem_filter, Set.mem_inter_iff]
    tauto
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Set.indicator_apply]
  split_ifs <;> simp

/-- **Lovett One-Shot Bias Reduction Step:**
Given a nonempty `{0, 1}` submatrix `A × B` of rank `≤ r` (`r ≥ 1`) with `1`-fraction `q`
satisfying `1 / (4 * r) < q ≤ 1 / 2`, either:
1. Row/column pruning immediately finds an all-`false` monochromatic subrectangle of density `≥ 1/19`, or
2. Gaussian half-space sampling yields a nonempty subrectangle `A' × B' ⊆ A × B` whose `1`-density
   drops strictly by `80x` (`80 * ones' * |A||B| < ones * |A'||B'|`), stays `≤ 1/2`, and preserves
   density `|A||B| ≤ 2^9 * exp(512 √(q r)) * |A'||B'|`. -/
theorem lovett_bias_reduction_step {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (r : Nat) (hr_pos : 1 ≤ r)
    (hrk : subMatRank M A B ≤ r) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hle_half : 2 * ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card ≤ A.card * B.card)
    (hsparse_not : A.card * B.card <
      ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r)) :
    (∃ (A' : Finset X) (B' : Finset Y),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      A.card * B.card ≤ 19 * A'.card * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', M x y = false) ∨
    (∃ (A' : Finset X) (B' : Finset Y),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      2 * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card ≤ A'.card * B'.card ∧
      80 * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card * (A.card * B.card) <
        ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (A'.card * B'.card) ∧
      (A.card * B.card : ℝ) ≤ (2 ^ 9 : ℝ) *
        Real.exp (512 * Real.sqrt
          ((((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ)) * (r : ℝ))) *
        ((A'.card : ℝ) * (B'.card : ℝ))) := by
  classical
  let ones : Nat := ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card
  change 2 * ones ≤ A.card * B.card at hle_half
  change A.card * B.card < ones * (4 * r) at hsparse_not
  have hones_pos : 0 < ones := by
    by_contra hz
    have h0 : ones = 0 := by omega
    rw [h0, zero_mul] at hsparse_not
    have hab : 0 < A.card * B.card := Nat.mul_pos hAne.card_pos hBne.card_pos
    omega
  let : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  let M_sub : A → B → ℝ := fun x y => if M x.1 y.1 then 1 else 0
  obtain ⟨u, v, huv, hu_norm, hv_norm⟩ := rowspace_orthonormal_factorization M_sub
  let r_cur : Nat := (Matrix.of M_sub).rank
  have hr_cur_le : r_cur ≤ r := by
    have heq : Matrix.of M_sub =
        (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y) := rfl
    change (Matrix.of M_sub).rank ≤ r
    rw [heq]
    exact hrk
  let X₁ : Finset X := A.filter (fun x => (B.filter (fun y => M x y = true)).card * A.card ≤ 16 * ones)
  let Y₁ : Finset Y := B.filter (fun y =>
    if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 ≤ 16 * (r : ℝ) else False)
  have hX₁_sub : X₁ ⊆ A := Finset.filter_subset _ _
  have hY₁_sub : Y₁ ⊆ B := Finset.filter_subset _ _
  have hsum_rows : ∑ x ∈ A, (B.filter (fun y => M x y = true)).card = ones := by
    dsimp only [ones]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hX₁_card : 15 * A.card ≤ 16 * X₁.card := by
    have hrem : 16 * (A \ X₁).card ≤ A.card := by
      have hterm : ∀ x ∈ A \ X₁, 16 * ones ≤ (B.filter (fun y => M x y = true)).card * A.card := by
        intro x hx
        have hxA := (Finset.mem_sdiff.mp hx).1
        have hxNot := (Finset.mem_sdiff.mp hx).2
        simp only [X₁, Finset.mem_filter, hxA, true_and, not_le] at hxNot
        exact hxNot.le
      have hmul : 16 * (A \ X₁).card * ones ≤ A.card * ones := by
        calc 16 * (A \ X₁).card * ones
            = (A \ X₁).card * (16 * ones) := by ring
          _ = ∑ _x ∈ A \ X₁, 16 * ones := by simp [Finset.sum_const]
          _ ≤ ∑ x ∈ A \ X₁, (B.filter (fun y => M x y = true)).card * A.card :=
              Finset.sum_le_sum hterm
          _ ≤ ∑ x ∈ A, (B.filter (fun y => M x y = true)).card * A.card :=
              Finset.sum_le_sum_of_subset Finset.sdiff_subset
          _ = (∑ x ∈ A, (B.filter (fun y => M x y = true)).card) * A.card := by
              rw [← Finset.sum_mul]
          _ = ones * A.card := by rw [hsum_rows]
          _ = A.card * ones := by ring
      exact Nat.le_of_mul_le_mul_right hmul hones_pos
    have hsplit := Finset.card_sdiff_add_card_inter A X₁
    rw [Finset.inter_eq_right.mpr hX₁_sub] at hsplit
    omega
  have hX₁_ne : X₁.Nonempty := Finset.card_pos.mp (by have := hAne.card_pos; omega)
  have hY₁_card : 15 * B.card ≤ 16 * Y₁.card := by
    have hrem : 16 * (B \ Y₁).card ≤ B.card := by
      have hrem_real : ((B \ Y₁).card : ℝ) * (16 * (r : ℝ)) ≤ (B.card : ℝ) * (r : ℝ) := by
        have hterm : ∀ y ∈ B \ Y₁, 16 * (r : ℝ) ≤ if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0 := by
          intro y hy
          have hyB := (Finset.mem_sdiff.mp hy).1
          have hyNot := (Finset.mem_sdiff.mp hy).2
          simp only [Y₁, Finset.mem_filter, hyB, true_and, ↓reduceDIte, not_le] at hyNot
          simpa [hyB] using hyNot.le
        have hsum_sub : ∑ y ∈ B \ Y₁, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) ≤
            ∑ y ∈ B, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ => by
            split_ifs <;> positivity
        have heq_sum : ∑ y ∈ B, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) =
            ∑ y : B, ‖v y‖ ^ 2 := by
          rw [← Finset.sum_coe_sort B]
          refine Finset.sum_congr rfl fun y _ => by simp [y.2]
        have hr_le_real : (r_cur : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr_cur_le
        have hB_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        calc ((B \ Y₁).card : ℝ) * (16 * (r : ℝ))
            = ∑ _y ∈ B \ Y₁, 16 * (r : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ B \ Y₁, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) :=
              Finset.sum_le_sum hterm
          _ ≤ ∑ y : B, ‖v y‖ ^ 2 := hsum_sub.trans_eq heq_sum
          _ = (B.card : ℝ) * (r_cur : ℝ) := by
              have hr_eq : (Matrix.of M_sub).rank = r_cur := rfl
              simpa [Fintype.card_coe, hr_eq] using hv_norm
          _ ≤ (B.card : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_le_real hB_nn
      have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hmul : (16 * ((B \ Y₁).card : ℝ)) * (r : ℝ) ≤ (B.card : ℝ) * (r : ℝ) := by linarith
      have hdiv : 16 * ((B \ Y₁).card : ℝ) ≤ (B.card : ℝ) :=
        (mul_le_mul_iff_left₀ hr_pos_real).mp hmul
      exact_mod_cast hdiv
    have hsplit := Finset.card_sdiff_add_card_inter B Y₁
    rw [Finset.inter_eq_right.mpr hY₁_sub] at hsplit
    omega
  have hY₁_ne : Y₁.Nonempty := Finset.card_pos.mp (by have := hBne.card_pos; omega)
  let Y₂ : Finset Y := Y₁.filter (fun y => ∃ x ∈ X₁, M x y = true)
  have hY₂_sub : Y₂ ⊆ Y₁ := Finset.filter_subset _ _
  by_cases hzero_cols : Y₁.card ≤ 16 * (Y₁ \ Y₂).card
  · left
    let B' := Y₁ \ Y₂
    have hB'_sub : B' ⊆ B := Finset.sdiff_subset.trans hY₁_sub
    have hB'_pos : 0 < B'.card := by
      have hY1p := hY₁_ne.card_pos
      dsimp only [B']
      omega
    have hB'_ne : B'.Nonempty := Finset.card_pos.mp hB'_pos
    have hB'_zero : 16 * B'.card ≥ Y₁.card := hzero_cols
    refine ⟨X₁, B', hX₁_sub, hB'_sub, hX₁_ne, hB'_ne, ?_, ?_⟩
    · have h4096 : 225 * (A.card * B.card) ≤ 4096 * (X₁.card * B'.card) := by nlinarith
      nlinarith
    · intro x hx y hy
      have hyY₁ := (Finset.mem_sdiff.mp hy).1
      have hyNot := (Finset.mem_sdiff.mp hy).2
      simp only [Y₂, Finset.mem_filter, hyY₁, true_and, not_exists, not_and] at hyNot
      exact Bool.eq_false_iff.mpr (hyNot x hx)
  · right
    have hY₂_card : 15 * Y₁.card ≤ 16 * Y₂.card := by
      have hsplit := Finset.card_sdiff_add_card_inter Y₁ Y₂
      rw [Finset.inter_eq_right.mpr hY₂_sub] at hsplit
      omega
    have hY₂_ne : Y₂.Nonempty := Finset.card_pos.mp (by have := hY₁_ne.card_pos; omega)
    have hXY_dens : 4 * (A.card * B.card) ≤ 5 * (X₁.card * Y₂.card) := by
      nlinarith
    let ones' : Nat := ((X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true)).card
    have hones'_pos : 0 < ones' := by
      obtain ⟨y₀, hy₀⟩ := hY₂_ne
      obtain ⟨x₀, hx₀, hM₀⟩ := (Finset.mem_filter.mp hy₀).2
      exact Finset.card_pos.mpr ⟨(x₀, y₀), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx₀, hy₀⟩, hM₀⟩⟩
    have hones'_le : ones' ≤ ones := by
      refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
      exact Finset.product_subset_product hX₁_sub (hY₂_sub.trans hY₁_sub)
    let q : ℝ := (ones : ℝ) / ((A.card : ℝ) * (B.card : ℝ))
    let q' : ℝ := (ones' : ℝ) / ((X₁.card : ℝ) * (Y₂.card : ℝ))
    have hAB_pos_r : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
      exact_mod_cast Nat.mul_pos hAne.card_pos hBne.card_pos
    have hXY_pos_r : (0 : ℝ) < (X₁.card : ℝ) * (Y₂.card : ℝ) := by
      exact_mod_cast Nat.mul_pos hX₁_ne.card_pos hY₂_ne.card_pos
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hq_le_half : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [div_le_div_iff₀ hAB_pos_r (by positivity)]
      exact_mod_cast (by linarith : ones * 2 ≤ 1 * (A.card * B.card))
    have hqr_gt : 1 / 4 < q * (r : ℝ) := by
      dsimp only [q]
      have h1 : (A.card : ℝ) * (B.card : ℝ) < (ones : ℝ) * (4 * (r : ℝ)) := by
        exact_mod_cast hsparse_not
      rw [div_mul_eq_mul_div, lt_div_iff₀ hAB_pos_r]
      linarith
    have hq'_pos : 0 < q' := by dsimp only [q']; positivity
    have hq'_le : q' ≤ 5 / 8 := by
      have hdens_r : 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ 5 * ((X₁.card : ℝ) * (Y₂.card : ℝ)) := by
        exact_mod_cast hXY_dens
      have h1_r : (ones' : ℝ) ≤ ones := Nat.cast_le.mpr hones'_le
      have hle_half_r : 2 * (ones : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hle_half
      dsimp only [q']
      rw [div_le_div_iff₀ hXY_pos_r (by positivity)]
      nlinarith
    let T : ℝ := 16 * (q * (r : ℝ)) ^ ((1 : ℝ) / 4)
    obtain ⟨hT_gt, hT_sq, hT1_sq⟩ := lovett_threshold_bounds
      (by exact_mod_cast hr_pos) hqr_gt
    have hT_pos : 0 < T := by linarith
    let Δ : ℝ := 16 / T
    have hΔ_nn : 0 ≤ Δ := by positivity
    have hTΔ : T * Δ = 16 := by dsimp only [Δ]; field_simp [hT_pos.ne']
    let μ : Measure (EuclideanSpace ℝ (Fin r_cur)) := stdGaussian (EuclideanSpace ℝ (Fin r_cur))
    let p₀ : ℝ := (gaussianReal 0 1).real (Set.Ici T)
    have hp₀_pos : 0 < p₀ := (gaussianReal_std_Ici_pos_and_le_one T hT_pos.le).1
    have hp₀_lb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((T + 1) ^ 2) / 2) ≤ p₀ :=
      gaussianReal_std_Ici_lb T hT_pos.le
    let E_set : X → Set (EuclideanSpace ℝ (Fin r_cur)) := fun x =>
      if hx : x ∈ A then halfSpaceLE (u ⟨x, hx⟩) T else ∅
    let F_set : Y → Set (EuclideanSpace ℝ (Fin r_cur)) := fun y =>
      if hy : y ∈ B then halfSpaceGE (v ⟨y, hy⟩) T else ∅
    have hE_meas : ∀ x, MeasurableSet (E_set x) := fun x => by
      dsimp only [E_set]
      split_ifs
      · exact measurableSet_halfSpaceLE _ _
      · exact MeasurableSet.empty
    have hF_meas : ∀ y, MeasurableSet (F_set y) := fun y => by
      dsimp only [F_set]
      split_ifs
      · exact measurableSet_halfSpaceGE _ _
      · exact MeasurableSet.empty
    have hpair_meas : ∀ p : X × Y, MeasurableSet (E_set p.1 ∩ F_set p.2) :=
      fun p => (hE_meas p.1).inter (hF_meas p.2)
    have hfalse_lb : ∀ x ∈ X₁, ∀ y ∈ Y₂, M x y = false →
        p₀ ^ 2 ≤ μ.real (E_set x ∩ F_set y) := by
      intro x hx y hy hM
      have hxA : x ∈ A := hX₁_sub hx
      have hyB : y ∈ B := hY₁_sub (hY₂_sub hy)
      have horth : inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩) = 0 := by
        rw [huv]
        simp [M_sub, hM]
      simp only [E_set, F_set, hxA, hyB, ↓reduceDIte]
      exact stdGaussian_inter_halfSpace_ortho_ge (u ⟨x, hxA⟩) (v ⟨y, hyB⟩) horth hT_pos.le
    have htrue_ub : ∀ x ∈ X₁, ∀ y ∈ Y₂, M x y = true →
        μ.real (E_set x ∩ F_set y) ≤ Real.exp (-16) * p₀ ^ 2 := by
      intro x hx y hy hM
      have hxA : x ∈ A := hX₁_sub hx
      have hyY₁ : y ∈ Y₁ := hY₂_sub hy
      have hyB : y ∈ B := hY₁_sub hyY₁
      have hinner1 : inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩) = 1 := by
        rw [huv]
        simp [M_sub, hM]
      have hu_sq : ‖u ⟨x, hxA⟩‖ ^ 2 ≤ 16 * q := by
        let cnt_x : Nat := (B.filter (fun y' => M x y' = true)).card
        have hcnt : cnt_x * A.card ≤ 16 * ones := (Finset.mem_filter.mp hx).2
        have hsum_x : ∑ y' : B, (M_sub ⟨x, hxA⟩ y') ^ 2 = (cnt_x : ℝ) := by
          have h1 : ∀ y' : B, (M_sub ⟨x, hxA⟩ y') ^ 2 = if M x y'.1 = true then 1 else 0 := by
            intro y'
            dsimp only [M_sub]
            cases M x y'.1 <;> norm_num
          simp_rw [h1]
          dsimp only [cnt_x]
          rw [Finset.card_filter, ← Finset.sum_coe_sort B]
          push_cast
          rfl
        rw [hu_norm ⟨x, hxA⟩, hsum_x, Fintype.card_coe]
        have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
        have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
        have hcnt_r : (cnt_x : ℝ) * (A.card : ℝ) ≤ 16 * (ones : ℝ) := by exact_mod_cast hcnt
        calc (B.card : ℝ)⁻¹ * (cnt_x : ℝ)
            = ((cnt_x : ℝ) * (A.card : ℝ)) / ((A.card : ℝ) * (B.card : ℝ)) := by
              field_simp [hApos.ne', hBpos.ne']
          _ ≤ (16 * (ones : ℝ)) / ((A.card : ℝ) * (B.card : ℝ)) :=
              div_le_div_of_nonneg_right hcnt_r hAB_pos_r.le
          _ = 16 * q := by dsimp only [q]; ring
      have hv_sq : ‖v ⟨y, hyB⟩‖ ^ 2 ≤ 16 * (r : ℝ) := by
        have h := (Finset.mem_filter.mp hyY₁).2
        simp only [hyB, ↓reduceDIte] at h
        exact h
      have hu_norm_le : ‖u ⟨x, hxA⟩‖ ≤ 4 * Real.sqrt q :=
        norm_le_four_sqrt hq_pos.le hu_sq
      have hv_norm_le : ‖v ⟨y, hyB⟩‖ ≤ 4 * Real.sqrt (r : ℝ) :=
        norm_le_four_sqrt (Nat.cast_nonneg _) hv_sq
      have hprod_le : ‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖ ≤ 16 * Real.sqrt (q * (r : ℝ)) := by
        have h1 : ‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖ ≤ (4 * Real.sqrt q) * (4 * Real.sqrt (r : ℝ)) :=
          mul_le_mul hu_norm_le hv_norm_le (norm_nonneg _)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        calc ‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖
            ≤ 16 * (Real.sqrt q * Real.sqrt (r : ℝ)) := by linarith
          _ = 16 * Real.sqrt (q * (r : ℝ)) := by
              rw [← Real.sqrt_mul hq_pos.le]
      have hprod_pos : 0 < ‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖ := by
        have hcs := abs_real_inner_le_norm (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)
        rw [hinner1, abs_one] at hcs
        linarith
      have hΔ_le : Δ ≤ T * (inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩) / (‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖)) := by
        rw [hinner1]
        have h1 : 1 / (16 * Real.sqrt (q * (r : ℝ))) ≤ 1 / (‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖) :=
          one_div_le_one_div_of_le hprod_pos hprod_le
        have h2 : Δ = T * (1 / (16 * Real.sqrt (q * (r : ℝ)))) := by
          have hqr_pos_local : 0 < q * (r : ℝ) := mul_pos hq_pos (Nat.cast_pos.mpr hr_pos)
          have hsq : Real.sqrt (q * (r : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hqr_pos_local).ne'
          calc Δ = 16 / T := rfl
            _ = T ^ 2 / (16 * Real.sqrt (q * (r : ℝ)) * T) := by
                rw [hT_sq]; field_simp [hT_pos.ne', hsq]; norm_num
            _ = T * (1 / (16 * Real.sqrt (q * (r : ℝ)))) := by
                field_simp [hT_pos.ne', hsq]
        calc Δ = T * (1 / (16 * Real.sqrt (q * (r : ℝ)))) := h2
          _ ≤ T * (1 / (‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖)) :=
              mul_le_mul_of_nonneg_left h1 hT_pos.le
      have hbd := stdGaussian_inter_halfSpace_pos_le (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)
        (by rw [hinner1]; norm_num) hT_pos hΔ_nn hΔ_le
      have hneg16 : -T * Δ = -16 := by linarith [hTΔ]
      simp only [E_set, F_set, hxA, hyB, ↓reduceDIte]
      rwa [hneg16] at hbd
    let A_g : EuclideanSpace ℝ (Fin r_cur) → Finset X := fun g => X₁.filter (fun x => g ∈ E_set x)
    let B_g : EuclideanSpace ℝ (Fin r_cur) → Finset Y := fun g => Y₂.filter (fun y => g ∈ F_set y)
    let S_fn : EuclideanSpace ℝ (Fin r_cur) → ℝ := fun g => (A_g g).card * (B_g g).card
    let K_fn : EuclideanSpace ℝ (Fin r_cur) → ℝ := fun g =>
      (((A_g g ×ˢ B_g g).filter (fun p => M p.1 p.2 = true)).card : ℝ)
    let ind : X × Y → EuclideanSpace ℝ (Fin r_cur) → ℝ :=
      fun p => (E_set p.1 ∩ F_set p.2).indicator (fun _ => (1 : ℝ))
    have hind_int : ∀ p : X × Y, Integrable (ind p) μ := fun p =>
      (integrable_const (1 : ℝ)).integrableOn.integrable_indicator (hpair_meas p)
    have hind_integral : ∀ p : X × Y, ∫ g, ind p g ∂μ = μ.real (E_set p.1 ∩ F_set p.2) :=
      fun p => integral_indicator_one (hpair_meas p)
    have hS_eq : ∀ g, S_fn g = ∑ p ∈ X₁ ×ˢ Y₂, ind p g := fun g =>
      prod_filter_indicator_sum X₁ Y₂ E_set F_set g
    have hK_eq : ∀ g, K_fn g = ∑ p ∈ (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true), ind p g :=
      fun g => prod_filter_and_indicator_sum X₁ Y₂ E_set F_set (fun p => M p.1 p.2 = true) g
    have hS_int : Integrable S_fn μ := by
      have hfun : S_fn = fun g => ∑ p ∈ X₁ ×ˢ Y₂, ind p g := funext hS_eq
      rw [hfun]
      exact integrable_finset_sum_real _ ind fun p _ => hind_int p
    have hK_int : Integrable K_fn μ := by
      have hfun : K_fn = fun g => ∑ p ∈ (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true), ind p g :=
        funext hK_eq
      rw [hfun]
      exact integrable_finset_sum_real _ ind fun p _ => hind_int p
    have hS_integral : ∫ g, S_fn g ∂μ = ∑ p ∈ X₁ ×ˢ Y₂, μ.real (E_set p.1 ∩ F_set p.2) := by
      simp_rw [hS_eq]
      rw [integral_finsetSum _ fun p _ => hind_int p]
      refine Finset.sum_congr rfl fun p _ => hind_integral p
    have hK_integral : ∫ g, K_fn g ∂μ =
        ∑ p ∈ (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true), μ.real (E_set p.1 ∩ F_set p.2) := by
      simp_rw [hK_eq]
      rw [integral_finsetSum _ fun p _ => hind_int p]
      refine Finset.sum_congr rfl fun p _ => hind_integral p
    have hS_lb : (3 / 8 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 ≤ ∫ g, S_fn g ∂μ := by
      let falseSet := (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = false)
      have hsub_false : falseSet ⊆ X₁ ×ˢ Y₂ := Finset.filter_subset _ _
      have hfalse_card : falseSet.card = X₁.card * Y₂.card - ones' := by
        have hpart : ((X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true)).card +
            ((X₁ ×ˢ Y₂).filter (fun p => ¬ (M p.1 p.2 = true))).card = (X₁ ×ˢ Y₂).card :=
          Finset.card_filter_add_card_filter_not _
        have hfalse_eq : ((X₁ ×ˢ Y₂).filter (fun p => ¬ (M p.1 p.2 = true))) = falseSet := by
          ext p; simp [falseSet]
        rw [hfalse_eq, Finset.card_product] at hpart
        omega
      have hsum_split : ∑ p ∈ falseSet, μ.real (E_set p.1 ∩ F_set p.2) ≤ ∫ g, S_fn g ∂μ := by
        rw [hS_integral]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_false fun _ _ _ => measureReal_nonneg
      have hterm_lb : ∑ _p ∈ falseSet, p₀ ^ 2 ≤ ∑ p ∈ falseSet, μ.real (E_set p.1 ∩ F_set p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_prod := (Finset.mem_filter.mp hp).1
        have hp_M := (Finset.mem_filter.mp hp).2
        exact hfalse_lb p.1 (Finset.mem_product.mp hp_prod).1
          p.2 (Finset.mem_product.mp hp_prod).2 hp_M
      have hfalse_real : (3 / 8 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) ≤ (falseSet.card : ℝ) := by
        have hones'_le_xy : ones' ≤ X₁.card * Y₂.card := by
          have := Finset.card_le_card (Finset.filter_subset (fun p : X × Y => M p.1 p.2 = true) (X₁ ×ˢ Y₂))
          simpa [Finset.card_product] using this
        rw [hfalse_card, Nat.cast_sub hones'_le_xy, Nat.cast_mul]
        have hq'58 : (ones' : ℝ) ≤ (5 / 8 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) := by
          dsimp only [q'] at hq'_le
          exact (div_le_iff₀ hXY_pos_r).mp hq'_le
        linarith
      calc (3 / 8 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2
          ≤ (falseSet.card : ℝ) * p₀ ^ 2 := mul_le_mul_of_nonneg_right hfalse_real (sq_nonneg p₀)
        _ = ∑ _p ∈ falseSet, p₀ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ falseSet, μ.real (E_set p.1 ∩ F_set p.2) := hterm_lb
        _ ≤ ∫ g, S_fn g ∂μ := hsum_split
    have hK_ub : ∫ g, K_fn g ∂μ ≤ (ones' : ℝ) * (Real.exp (-16) * p₀ ^ 2) := by
      rw [hK_integral]
      calc ∑ p ∈ (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true), μ.real (E_set p.1 ∩ F_set p.2)
          ≤ ∑ _p ∈ (X₁ ×ˢ Y₂).filter (fun p => M p.1 p.2 = true), (Real.exp (-16) * p₀ ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_prod := (Finset.mem_filter.mp hp).1
            have hp_M := (Finset.mem_filter.mp hp).2
            exact htrue_ub p.1 (Finset.mem_product.mp hp_prod).1
              p.2 (Finset.mem_product.mp hp_prod).2 hp_M
        _ = (ones' : ℝ) * (Real.exp (-16) * p₀ ^ 2) := by
            simp [ones', Finset.sum_const, nsmul_eq_mul]
    have hexp16 : Real.exp (-16) ≤ 2 ^ (-16 : Int) := by
      have h2exp : (2 : ℝ) ^ (16 : Nat) < (Real.exp 1) ^ (16 : Nat) :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
      have hexp_16 : Real.exp 16 = (Real.exp 1) ^ (16 : Nat) := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpos : (2 : ℝ) ^ (16 : Nat) < Real.exp 16 := by linarith [h2exp, hexp_16]
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) hpos.le
      simpa using hinv
    have hK_ub2 : ∫ g, K_fn g ∂μ ≤
        q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * (1 / 65536 : ℝ) * p₀ ^ 2 := by
      have h1_eq : (ones' : ℝ) = q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) := by
        dsimp only [q']
        field_simp [hXY_pos_r.ne']
      have hnorm_e : (2 : ℝ) ^ (-16 : Int) = (1 / 65536 : ℝ) := by norm_num
      have hp0_sq_nn : 0 ≤ p₀ ^ 2 := sq_nonneg p₀
      have hones'_nn : (0 : ℝ) ≤ (ones' : ℝ) := Nat.cast_nonneg _
      have hstep : Real.exp (-16) * p₀ ^ 2 ≤ (1 / 65536 : ℝ) * p₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (hexp16.trans_eq hnorm_e) hp0_sq_nn
      calc ∫ g, K_fn g ∂μ
          ≤ (ones' : ℝ) * (Real.exp (-16) * p₀ ^ 2) := hK_ub
        _ ≤ (ones' : ℝ) * ((1 / 65536 : ℝ) * p₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hstep hones'_nn
        _ = q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * (1 / 65536 : ℝ) * p₀ ^ 2 := by
            rw [h1_eq]; ring
    let W_fn : EuclideanSpace ℝ (Fin r_cur) → ℝ := fun g => q' * S_fn g - 100 * K_fn g
    have hW_int : Integrable W_fn μ := (hS_int.const_mul q').sub (hK_int.const_mul 100)
    have hW_integral : (1 / 4 : ℝ) * q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 ≤
        ∫ g, W_fn g ∂μ := by
      have heq : ∫ g, W_fn g ∂μ = q' * (∫ g, S_fn g ∂μ) - 100 * (∫ g, K_fn g ∂μ) := by
        dsimp only [W_fn]
        rw [integral_sub (hS_int.const_mul q') (hK_int.const_mul 100),
          integral_const_mul, integral_const_mul]
      rw [heq]
      have h1 : q' * ((3 / 8 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2) ≤
          q' * (∫ g, S_fn g ∂μ) :=
        mul_le_mul_of_nonneg_left hS_lb hq'_pos.le
      have h2 : 100 * (∫ g, K_fn g ∂μ) ≤
          100 * (q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * (1 / 65536 : ℝ) * p₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hK_ub2 (by norm_num)
      nlinarith [mul_pos (mul_pos hq'_pos hXY_pos_r) (pow_pos hp₀_pos 2)]
    let rhs_half : ℝ := (1 / 5 : ℝ) * q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2
    have hrhs_lt : rhs_half <
        (1 / 4 : ℝ) * q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 := by
      have hpos : 0 < q' * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 :=
        mul_pos (mul_pos hq'_pos hXY_pos_r) (pow_pos hp₀_pos 2)
      dsimp only [rhs_half]
      linarith
    obtain ⟨g, hg⟩ : ∃ g, rhs_half ≤ W_fn g := by
      by_contra hnone
      push Not at hnone
      have hlt : ∫ g, W_fn g ∂μ ≤ ∫ _g, rhs_half ∂μ :=
        integral_mono hW_int (integrable_const rhs_half) fun g => (hnone g).le
      have hc : ∫ _g, rhs_half ∂μ = rhs_half := by
        rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      rw [hc] at hlt
      linarith [hW_integral]
    have hrhs_pos : 0 < rhs_half := by dsimp only [rhs_half]; positivity
    let A' := A_g g
    let B' := B_g g
    have hA'_sub : A' ⊆ A := (Finset.filter_subset _ _).trans hX₁_sub
    have hB'_sub : B' ⊆ B := (Finset.filter_subset _ _).trans (hY₂_sub.trans hY₁_sub)
    have hW_pos : 0 < W_fn g := lt_of_lt_of_le hrhs_pos hg
    have hS_ge : rhs_half ≤ q' * ((A'.card : ℝ) * (B'.card : ℝ)) := by
      have hK_nn : 0 ≤ 100 * K_fn g := by
        dsimp only [K_fn]
        positivity
      dsimp only [W_fn, S_fn] at hg
      linarith
    have hAB'_prod_pos : 0 < (A'.card : ℝ) * (B'.card : ℝ) := by
      nlinarith [hq'_pos]
    have hA'_ne : A'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul] at hAB'_prod_pos
      exact lt_irrefl 0 hAB'_prod_pos
    have hB'_ne : B'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero] at hAB'_prod_pos
      exact lt_irrefl 0 hAB'_prod_pos
    let ones_new : Nat := ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card
    have hstrict_drop : 80 * ones_new * (A.card * B.card) < ones * (A'.card * B'.card) := by
      have hK_lt : 100 * K_fn g < q' * S_fn g := by
        dsimp only [W_fn] at hW_pos
        linarith
      have hK_lt_nat_r : 100 * (ones_new : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) <
          (ones' : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) := by
        have h1 : 100 * (ones_new : ℝ) <
            ((ones' : ℝ) / ((X₁.card : ℝ) * (Y₂.card : ℝ))) * ((A'.card : ℝ) * (B'.card : ℝ)) :=
          hK_lt
        have h2 := mul_lt_mul_of_pos_right h1 hXY_pos_r
        have hcancel :
            ((ones' : ℝ) / ((X₁.card : ℝ) * (Y₂.card : ℝ))) * ((A'.card : ℝ) * (B'.card : ℝ)) *
              ((X₁.card : ℝ) * (Y₂.card : ℝ)) =
            (ones' : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) := by
          field_simp [hXY_pos_r.ne']
        linarith [h2, hcancel]
      have hK_lt_nat : 100 * ones_new * (X₁.card * Y₂.card) < ones' * (A'.card * B'.card) := by
        exact_mod_cast hK_lt_nat_r
      calc 80 * ones_new * (A.card * B.card)
          = 20 * (ones_new * (4 * (A.card * B.card))) := by ring
        _ ≤ 20 * (ones_new * (5 * (X₁.card * Y₂.card))) :=
            Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left ones_new hXY_dens)
        _ = 100 * ones_new * (X₁.card * Y₂.card) := by ring
        _ < ones' * (A'.card * B'.card) := hK_lt_nat
        _ ≤ ones * (A'.card * B'.card) := Nat.mul_le_mul_right _ hones'_le
    have hle_half_new : 2 * ones_new ≤ A'.card * B'.card := by
      have hmul : 80 * (2 * ones_new) * (A.card * B.card) < 2 * ones * (A'.card * B'.card) := by
        calc 80 * (2 * ones_new) * (A.card * B.card)
            = 2 * (80 * ones_new * (A.card * B.card)) := by ring
          _ < 2 * (ones * (A'.card * B'.card)) := Nat.mul_lt_mul_of_pos_left hstrict_drop (by decide)
          _ = 2 * ones * (A'.card * B'.card) := by ring
      have hmul2 : 80 * (2 * ones_new) * (A.card * B.card) <
          (A.card * B.card) * (A'.card * B'.card) :=
        hmul.trans_le (Nat.mul_le_mul_right _ hle_half)
      have hab_pos : 0 < A.card * B.card := Nat.mul_pos hAne.card_pos hBne.card_pos
      have h80 : 80 * (2 * ones_new) < A'.card * B'.card := by
        nlinarith
      omega
    have hp₀_sq_lb : (8 * Real.exp 2)⁻¹ * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹ ≤
        p₀ ^ 2 := by
      have hp_inv : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hpi2 : (8 : ℝ)⁻¹ ≤ (2 * Real.pi)⁻¹ := by
        have hlt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
        exact inv_anti₀ (by positivity) hlt.le
      have hexp_sq : (Real.exp (-((T + 1) ^ 2) / 2)) ^ 2 = Real.exp (-((T + 1) ^ 2)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have hexp_lb : Real.exp (-2) * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹ ≤
          Real.exp (-((T + 1) ^ 2)) := by
        have h1 : -(512 * Real.sqrt (q * (r : ℝ)) + 2) ≤ -((T + 1) ^ 2) := by linarith
        calc Real.exp (-2) * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹
            = Real.exp (-2) * Real.exp (-(512 * Real.sqrt (q * (r : ℝ)))) := by
              rw [← Real.exp_neg (512 * Real.sqrt (q * (r : ℝ)))]
          _ = Real.exp (-(512 * Real.sqrt (q * (r : ℝ)) + 2)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-((T + 1) ^ 2)) := Real.exp_le_exp.mpr h1
      calc (8 * Real.exp 2)⁻¹ * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹
          = 8⁻¹ * (Real.exp (-2) * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹) := by
            rw [mul_inv, Real.exp_neg]; ring
        _ ≤ (2 * Real.pi)⁻¹ * Real.exp (-((T + 1) ^ 2)) := by
            refine mul_le_mul hpi2 hexp_lb
              (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Real.exp_pos _).le)) (by positivity)
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * (Real.exp (-((T + 1) ^ 2) / 2)) ^ 2 := by
            rw [hp_inv, hexp_sq]
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((T + 1) ^ 2) / 2)) ^ 2 := by ring
        _ ≤ p₀ ^ 2 := pow_le_pow_left₀
            (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le) hp₀_lb 2
    have hdens_real : (A.card * B.card : ℝ) ≤ (2 ^ 9 : ℝ) *
        Real.exp (512 * Real.sqrt (q * (r : ℝ))) * ((A'.card : ℝ) * (B'.card : ℝ)) := by
      have h1 : (1 / 5 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 ≤
          (A'.card : ℝ) * (B'.card : ℝ) := by
        have hq'S : q' * ((1 / 5 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2) ≤
            q' * ((A'.card : ℝ) * (B'.card : ℝ)) := by
          dsimp only [rhs_half] at hS_ge
          linarith
        exact (mul_le_mul_iff_right₀ hq'_pos).mp hq'S
      have hXY_r : (4 / 5 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) ≤ (X₁.card : ℝ) * (Y₂.card : ℝ) := by
        have hnat : 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ 5 * ((X₁.card : ℝ) * (Y₂.card : ℝ)) := by
          exact_mod_cast hXY_dens
        linarith
      have h2 : (4 / 25 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) * p₀ ^ 2 ≤
          (A'.card : ℝ) * (B'.card : ℝ) := by
        have hpos_p : 0 ≤ (1 / 5 : ℝ) * p₀ ^ 2 := by positivity
        calc (4 / 25 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) * p₀ ^ 2
            = ((1 / 5 : ℝ) * p₀ ^ 2) * ((4 / 5 : ℝ) * ((A.card : ℝ) * (B.card : ℝ))) := by ring
          _ ≤ ((1 / 5 : ℝ) * p₀ ^ 2) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hXY_r hpos_p
          _ = (1 / 5 : ℝ) * ((X₁.card : ℝ) * (Y₂.card : ℝ)) * p₀ ^ 2 := by ring
          _ ≤ (A'.card : ℝ) * (B'.card : ℝ) := h1
      have h3 : (4 / 25 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) *
          ((8 * Real.exp 2)⁻¹ * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹) ≤
          (A'.card : ℝ) * (B'.card : ℝ) := by
        have hnn : 0 ≤ (4 / 25 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by positivity
        exact (mul_le_mul_of_nonneg_left hp₀_sq_lb hnn).trans h2
      have hexp2_lt : Real.exp 2 < 9 := by
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
      have h50_le : 50 * Real.exp 2 ≤ (2 ^ 9 : ℝ) := by norm_num at *; linarith
      have hexp_pos : 0 < Real.exp (512 * Real.sqrt (q * (r : ℝ))) := Real.exp_pos _
      have hexp2_pos : 0 < Real.exp 2 := Real.exp_pos 2
      have hexp_mul_nn : 0 ≤ (50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ))) :=
        mul_nonneg (mul_nonneg (by norm_num) hexp2_pos.le) hexp_pos.le
      have hAB'_nn : 0 ≤ (A'.card : ℝ) * (B'.card : ℝ) := hAB'_prod_pos.le
      have h4 : (A.card : ℝ) * (B.card : ℝ) ≤
          (50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ))) *
            ((A'.card : ℝ) * (B'.card : ℝ)) := by
        calc (A.card : ℝ) * (B.card : ℝ)
            = ((50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ)))) *
                ((4 / 25 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) *
                  ((8 * Real.exp 2)⁻¹ * (Real.exp (512 * Real.sqrt (q * (r : ℝ))))⁻¹)) := by
              field_simp [hexp2_pos.ne', hexp_pos.ne']
              ring
          _ ≤ ((50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ)))) *
                ((A'.card : ℝ) * (B'.card : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 hexp_mul_nn
          _ = (50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ))) *
                ((A'.card : ℝ) * (B'.card : ℝ)) := by ring
      have h29_ge : 50 * Real.exp 2 ≤ (2 ^ 9 : ℝ) := h50_le
      calc (A.card * B.card : ℝ)
          ≤ (50 * Real.exp 2) * Real.exp (512 * Real.sqrt (q * (r : ℝ))) *
              ((A'.card : ℝ) * (B'.card : ℝ)) := h4
        _ ≤ (2 ^ 9 : ℝ) * Real.exp (512 * Real.sqrt (q * (r : ℝ))) *
              ((A'.card : ℝ) * (B'.card : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h29_ge hexp_pos.le) hAB'_nn
    exact ⟨A', B', hA'_sub, hB'_sub, hA'_ne, hB'_ne, hle_half_new, hstrict_drop, hdens_real⟩

/-- Concrete universal constant `C_rect = 2500` in the exponent of Lovett's monochromatic
rectangle density lower bound `2^{-C_rect * (Nat.sqrt (matRank M) + 1)}`. -/
def lovettRectConst : Nat := 2500

private theorem sq_le_80_pow : ∀ t : Nat, t ^ 2 ≤ 80 ^ t
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have ih := sq_le_80_pow (k + 1)
      have hstep : (k + 2) ^ 2 ≤ 80 * (k + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        nlinarith
      calc (k + 2) ^ 2
          ≤ 80 * (k + 1) ^ 2 := hstep
        _ ≤ 80 * 80 ^ (k + 1) := Nat.mul_le_mul_left 80 ih
        _ = 80 ^ (k + 2) := (pow_succ' 80 (k + 1)).symm

private theorem real_exp_le_two_pow {x : ℝ} {n : Nat} (hx : x ≤ (n : ℝ)) :
    Real.exp x ≤ (2 : ℝ) ^ (2 * n) := by
  calc Real.exp x
      ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hx
    _ = (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul]
        simp
    _ ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
    _ ≤ ((2 : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]

private theorem lovett_cleanup_density_cast {A₀ B₀ A B A' B' : Nat} {r t : Nat}
    {q₀ q : ℝ} (hq₀_le : q₀ ≤ 1) (ht_bd : t = 0 ∨ (t - 1) ^ 2 < 2 * r)
    (hdens19 : A * B ≤ 19 * A' * B')
    (hpot : (A₀ : ℝ) * (B₀ : ℝ) ≤
      (2 ^ 9 : ℝ) ^ t * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (q * (r : ℝ)))) *
        ((A : ℝ) * (B : ℝ))) :
    (A₀ : ℝ) * (B₀ : ℝ) ≤ (2 : ℝ) ^ (1223 * (Nat.sqrt r + 1)) * ((A' : ℝ) * (B' : ℝ)) := by
  have ht_le : t ≤ 2 * (Nat.sqrt r + 1) := by
    rcases ht_bd with rfl | hlt
    · omega
    · have hr_lt_mul : r < (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
      have hk2 : (t - 1) * (t - 1) < (2 * (Nat.sqrt r + 1)) * (2 * (Nat.sqrt r + 1)) := by nlinarith
      have hk : t - 1 < 2 * (Nat.sqrt r + 1) := by nlinarith
      omega
  have hq₀r_le : Real.sqrt (q₀ * (r : ℝ)) ≤ (Nat.sqrt r : ℝ) + 1 := by
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hr_le_sq : (r : ℝ) ≤ ((Nat.sqrt r : ℝ) + 1) ^ 2 := by
      have hr_lt_nat : r ≤ (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := (Nat.lt_succ_sqrt r).le
      have hr_r : (r : ℝ) ≤ ((Nat.sqrt r : ℝ) + 1) * ((Nat.sqrt r : ℝ) + 1) := by
        exact_mod_cast hr_lt_nat
      simpa [sq] using hr_r
    have h1 : q₀ * (r : ℝ) ≤ ((Nat.sqrt r : ℝ) + 1) ^ 2 :=
      (mul_le_mul_of_nonneg_right hq₀_le hr_nn).trans (by simpa using hr_le_sq)
    calc Real.sqrt (q₀ * (r : ℝ))
        ≤ Real.sqrt (((Nat.sqrt r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (Nat.sqrt r : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (q * (r : ℝ)) := Real.sqrt_nonneg _
  have harg : 600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (q * (r : ℝ))) ≤
      ((600 * (Nat.sqrt r + 1) : Nat) : ℝ) := by
    push_cast
    linarith [hsqrt_nn]
  have hexp_le : Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (q * (r : ℝ)))) ≤
      (2 : ℝ) ^ (1200 * (Nat.sqrt r + 1)) := by
    refine (real_exp_le_two_pow harg).trans_eq ?_
    rw [show 2 * (600 * (Nat.sqrt r + 1)) = 1200 * (Nat.sqrt r + 1) by omega]
  have h29_le : (2 ^ 9 : ℝ) ^ t ≤ (2 : ℝ) ^ (18 * (Nat.sqrt r + 1)) := by
    calc (2 ^ 9 : ℝ) ^ t = (2 : ℝ) ^ (9 * t) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ (9 * (2 * (Nat.sqrt r + 1))) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 9 ht_le)
      _ = (2 : ℝ) ^ (18 * (Nat.sqrt r + 1)) := by ring_nf
  have hdens19_r : (A : ℝ) * (B : ℝ) ≤ 19 * ((A' : ℝ) * (B' : ℝ)) := by
    exact_mod_cast (by linarith : A * B ≤ 19 * (A' * B'))
  have h19_le : (19 : ℝ) ≤ (2 : ℝ) ^ (5 * (Nat.sqrt r + 1)) := by
    have h5 : 5 ≤ 5 * (Nat.sqrt r + 1) := by omega
    calc (19 : ℝ) ≤ (2 : ℝ) ^ (5 : Nat) := by norm_num
      _ ≤ (2 : ℝ) ^ (5 * (Nat.sqrt r + 1)) := pow_le_pow_right₀ (by norm_num) h5
  calc (A₀ : ℝ) * (B₀ : ℝ)
      ≤ (2 ^ 9 : ℝ) ^ t * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) -
          Real.sqrt (q * (r : ℝ)))) * ((A : ℝ) * (B : ℝ)) := hpot
    _ ≤ (2 : ℝ) ^ (18 * (Nat.sqrt r + 1)) * (2 : ℝ) ^ (1200 * (Nat.sqrt r + 1)) *
          ((2 : ℝ) ^ (5 * (Nat.sqrt r + 1)) * ((A' : ℝ) * (B' : ℝ))) := by
        have hA'B'_nn : 0 ≤ (A' : ℝ) * (B' : ℝ) := by positivity
        have hA_mul : (A : ℝ) * (B : ℝ) ≤
            (2 : ℝ) ^ (5 * (Nat.sqrt r + 1)) * ((A' : ℝ) * (B' : ℝ)) :=
          hdens19_r.trans (mul_le_mul_of_nonneg_right h19_le hA'B'_nn)
        gcongr
    _ = (2 : ℝ) ^ (1223 * (Nat.sqrt r + 1)) * ((A' : ℝ) * (B' : ℝ)) := by
        rw [← mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega

private theorem lovett_all_false_iterated_of_half {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A₀ : Finset X) (B₀ : Finset Y) (r : Nat) (hr_pos : 1 ≤ r)
    (hrk₀ : subMatRank M A₀ B₀ ≤ r) (hAne₀ : A₀.Nonempty) (hBne₀ : B₀.Nonempty)
    (hle_half₀ : 2 * ((A₀ ×ˢ B₀).filter (fun p => M p.1 p.2 = true)).card ≤ A₀.card * B₀.card) :
    ∃ (A' : Finset X) (B' : Finset Y),
      A' ⊆ A₀ ∧ B' ⊆ B₀ ∧ A'.Nonempty ∧ B'.Nonempty ∧
      A₀.card * B₀.card ≤ A'.card * B'.card * 2 ^ (1223 * (Nat.sqrt r + 1)) ∧
      ∀ x ∈ A', ∀ y ∈ B', M x y = false := by
  classical
  let qFun : Finset X → Finset Y → ℝ := fun A B =>
    (((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ))
  let q₀ : ℝ := qFun A₀ B₀
  have hq₀_le : q₀ ≤ 1 := by
    dsimp only [q₀, qFun]
    have hAB₀ : (0 : ℝ) < (A₀.card : ℝ) * (B₀.card : ℝ) := by
      exact_mod_cast Nat.mul_pos hAne₀.card_pos hBne₀.card_pos
    rw [div_le_one hAB₀]
    have hle1 : ((A₀ ×ˢ B₀).filter (fun p => M p.1 p.2 = true)).card ≤ A₀.card * B₀.card := by
      simpa [Finset.card_product] using Finset.card_filter_le (A₀ ×ˢ B₀) _
    exact_mod_cast hle1
  have hle_exp : ∀ (fuel t : Nat) (A : Finset X) (B : Finset Y),
      A ⊆ A₀ → B ⊆ B₀ → A.Nonempty → B.Nonempty →
      2 * ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card ≤ A.card * B.card →
      2 * 80 ^ t * ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card ≤ A.card * B.card →
      (t = 0 ∨ (t - 1) ^ 2 < 2 * r) →
      2 * r ≤ t + fuel →
      ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤
        (2 ^ 9 : ℝ) ^ t * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A B * (r : ℝ)))) *
          ((A.card : ℝ) * (B.card : ℝ)) →
      ∃ (A' : Finset X) (B' : Finset Y),
        A' ⊆ A₀ ∧ B' ⊆ B₀ ∧ A'.Nonempty ∧ B'.Nonempty ∧
        ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤
          (2 : ℝ) ^ (1223 * (Nat.sqrt r + 1)) * ((A'.card : ℝ) * (B'.card : ℝ)) ∧
        ∀ x ∈ A', ∀ y ∈ B', M x y = false := by
    intro fuel
    induction fuel with
    | zero =>
        intro t A B hAsub hBsub hAne hBne _ ht_inv ht_bd hfuel hpot
        by_cases hsparse : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) ≤ A.card * B.card
        · obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens4, hmono⟩ :=
            zero_error_cleanup_of_sparse M A B r hr_pos
              ((subMatRank_mono M hAsub hBsub).trans hrk₀) hAne hBne hsparse
          have hdens19 : A.card * B.card ≤ 19 * A'.card * B'.card := by linarith
          refine ⟨A', B', hA's.trans hAsub, hB's.trans hBsub, hA'n, hB'n, ?_, hmono⟩
          exact lovett_cleanup_density_cast hq₀_le ht_bd hdens19 hpot
        · exfalso
          have hlt : A.card * B.card < ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) := by
            omega
          have hones_pos : 0 < ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card := by
            by_contra h0
            have hz : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card = 0 := by omega
            rw [hz, zero_mul] at hlt
            omega
          have h80_lt : 80 ^ t < 2 * r := by
            have hmul := ht_inv.trans_lt hlt
            nlinarith
          have ht_le_pow : t ≤ 80 ^ t := by
            calc t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
              _ ≤ 80 ^ t := sq_le_80_pow t
          omega
    | succ f ih =>
        intro t A B hAsub hBsub hAne hBne hle_half ht_inv ht_bd hfuel hpot
        by_cases hsparse : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) ≤ A.card * B.card
        · obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens4, hmono⟩ :=
            zero_error_cleanup_of_sparse M A B r hr_pos
              ((subMatRank_mono M hAsub hBsub).trans hrk₀) hAne hBne hsparse
          have hdens19 : A.card * B.card ≤ 19 * A'.card * B'.card := by linarith
          refine ⟨A', B', hA's.trans hAsub, hB's.trans hBsub, hA'n, hB'n, ?_, hmono⟩
          exact lovett_cleanup_density_cast hq₀_le ht_bd hdens19 hpot
        · have hlt : A.card * B.card < ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) := by
            omega
          rcases lovett_bias_reduction_step M A B r hr_pos
              ((subMatRank_mono M hAsub hBsub).trans hrk₀) hAne hBne hle_half hlt with
            ⟨A', B', hA's, hB's, hA'n, hB'n, hdens19, hmono⟩ |
            ⟨A', B', hA's, hB's, hA'n, hB'n, hle_half', hdrop, hdens_r⟩
          · refine ⟨A', B', hA's.trans hAsub, hB's.trans hBsub, hA'n, hB'n, ?_, hmono⟩
            exact lovett_cleanup_density_cast hq₀_le ht_bd hdens19 hpot
          · have ht_inv' : 2 * 80 ^ (t + 1) * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card ≤
                A'.card * B'.card := by
              have hmul : 2 * 80 ^ (t + 1) * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card *
                  (A.card * B.card) <
                  (A.card * B.card) * (A'.card * B'.card) := by
                calc 2 * 80 ^ (t + 1) * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card *
                      (A.card * B.card)
                    = (2 * 80 ^ t) * (80 * ((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card *
                        (A.card * B.card)) := by rw [pow_succ]; ring
                  _ < (2 * 80 ^ t) * (((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card *
                        (A'.card * B'.card)) :=
                      Nat.mul_lt_mul_of_pos_left hdrop (by positivity)
                  _ = (2 * 80 ^ t * ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card) *
                        (A'.card * B'.card) := by ring
                  _ ≤ (A.card * B.card) * (A'.card * B'.card) :=
                      Nat.mul_le_mul_right _ ht_inv
              have hab_pos : 0 < A.card * B.card := Nat.mul_pos hAne.card_pos hBne.card_pos
              nlinarith
            have ht_bd' : t + 1 = 0 ∨ (t + 1 - 1) ^ 2 < 2 * r := by
              right
              simp only [Nat.add_sub_cancel]
              have hones_pos : 0 < ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card := by
                by_contra h0
                have hz : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card = 0 := by omega
                rw [hz, zero_mul] at hlt
                omega
              have h80_lt : 80 ^ t < 2 * r := by
                have hmul := ht_inv.trans_lt hlt
                nlinarith
              exact (sq_le_80_pow t).trans_lt h80_lt
            have hpot' : ((A₀.card : ℝ) * (B₀.card : ℝ)) ≤
                (2 ^ 9 : ℝ) ^ (t + 1) * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) -
                  Real.sqrt (qFun A' B' * (r : ℝ)))) * ((A'.card : ℝ) * (B'.card : ℝ)) := by
              have hq_shrink : qFun A' B' ≤ qFun A B / 80 := by
                dsimp only [qFun]
                have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
                  exact_mod_cast Nat.mul_pos hAne.card_pos hBne.card_pos
                have hAB'_pos : (0 : ℝ) < (A'.card : ℝ) * (B'.card : ℝ) := by
                  exact_mod_cast Nat.mul_pos hA'n.card_pos hB'n.card_pos
                have hdrop_r : 80 * (((A' ×ˢ B').filter (fun p => M p.1 p.2 = true)).card : ℝ) *
                    ((A.card : ℝ) * (B.card : ℝ)) ≤
                    (((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card : ℝ) *
                      ((A'.card : ℝ) * (B'.card : ℝ)) := by
                  exact_mod_cast hdrop.le
                rw [div_div, div_le_div_iff₀ hAB'_pos (by positivity)]
                linarith
              have hsqrt_shrink : Real.sqrt (qFun A' B' * (r : ℝ)) ≤
                  Real.sqrt (qFun A B * (r : ℝ)) / 8 := by
                have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg _
                have hq_nn : 0 ≤ qFun A B * (r : ℝ) := by dsimp only [qFun]; positivity
                have hmul : qFun A' B' * (r : ℝ) ≤ (qFun A B * (r : ℝ)) / 64 := by
                  calc qFun A' B' * (r : ℝ)
                      ≤ (qFun A B / 80) * (r : ℝ) := mul_le_mul_of_nonneg_right hq_shrink hr_nn
                    _ = (qFun A B * (r : ℝ)) / 80 := by ring
                    _ ≤ (qFun A B * (r : ℝ)) / 64 := by gcongr; norm_num
                calc Real.sqrt (qFun A' B' * (r : ℝ))
                    ≤ Real.sqrt ((qFun A B * (r : ℝ)) / 64) := Real.sqrt_le_sqrt hmul
                  _ = Real.sqrt (qFun A B * (r : ℝ)) / Real.sqrt 64 := Real.sqrt_div hq_nn 64
                  _ = Real.sqrt (qFun A B * (r : ℝ)) / 8 := by
                      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              have hexp_comb : 512 * Real.sqrt (qFun A B * (r : ℝ)) +
                    600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A B * (r : ℝ))) ≤
                  600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A' B' * (r : ℝ))) := by
                linarith [Real.sqrt_nonneg (qFun A B * (r : ℝ))]
              have hdens_r' : (A.card : ℝ) * (B.card : ℝ) ≤ (2 ^ 9 : ℝ) *
                  Real.exp (512 * Real.sqrt (qFun A B * (r : ℝ))) *
                    ((A'.card : ℝ) * (B'.card : ℝ)) := by
                dsimp only [qFun]
                exact hdens_r
              have hfac_nn : 0 ≤ (2 ^ 9 : ℝ) ^ t *
                  Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A B * (r : ℝ)))) :=
                mul_nonneg (pow_nonneg (by norm_num) t) (Real.exp_pos _).le
              have h29t_nn : 0 ≤ (2 ^ 9 : ℝ) ^ (t + 1) := pow_nonneg (by norm_num) (t + 1)
              have hAB'_nn : 0 ≤ (A'.card : ℝ) * (B'.card : ℝ) :=
                mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              calc (A₀.card : ℝ) * (B₀.card : ℝ)
                  ≤ (2 ^ 9 : ℝ) ^ t * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) -
                      Real.sqrt (qFun A B * (r : ℝ)))) * ((A.card : ℝ) * (B.card : ℝ)) := hpot
                _ ≤ (2 ^ 9 : ℝ) ^ t * Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) -
                      Real.sqrt (qFun A B * (r : ℝ)))) *
                    ((2 ^ 9 : ℝ) * Real.exp (512 * Real.sqrt (qFun A B * (r : ℝ))) *
                      ((A'.card : ℝ) * (B'.card : ℝ))) :=
                    mul_le_mul_of_nonneg_left hdens_r' hfac_nn
                _ = (2 ^ 9 : ℝ) ^ (t + 1) *
                    (Real.exp (512 * Real.sqrt (qFun A B * (r : ℝ)) +
                      600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A B * (r : ℝ))))) *
                    ((A'.card : ℝ) * (B'.card : ℝ)) := by
                    rw [pow_succ', Real.exp_add]
                    ring
                _ ≤ (2 ^ 9 : ℝ) ^ (t + 1) *
                    Real.exp (600 * (Real.sqrt (q₀ * (r : ℝ)) - Real.sqrt (qFun A' B' * (r : ℝ)))) *
                    ((A'.card : ℝ) * (B'.card : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_comb) h29t_nn)
                      hAB'_nn
            exact ih (t + 1) A' B' (hA's.trans hAsub) (hB's.trans hBsub) hA'n hB'n
              hle_half' ht_inv' ht_bd' (by omega) hpot'
  obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hreal, hmono⟩ :=
    hle_exp (2 * r) 0 A₀ B₀ Finset.Subset.rfl Finset.Subset.rfl hAne₀ hBne₀ hle_half₀
      (by simpa using hle_half₀) (Or.inl rfl) (by omega)
      (by simp [q₀])
  refine ⟨A', B', hA's, hB's, hA'n, hB'n, ?_, hmono⟩
  have hnat : A₀.card * B₀.card ≤ 2 ^ (1223 * (Nat.sqrt r + 1)) * (A'.card * B'.card) := by
    exact_mod_cast hreal
  exact hnat.trans_eq (Nat.mul_comm _ _)

/-- **Lovett (2016) Unconditional `2^{-O(√r)}` Monochromatic Subrectangle Theorem:**
Every nonempty submatrix `A × B` of a Boolean communication matrix `M : X → Y → Bool` with real rank
`r = subMatRank M A B` contains a monochromatic subrectangle `A' × B' ⊆ A × B` of density at least
`2^{-lovettRectConst * (Nat.sqrt r + 1)}`. -/
theorem lovett_large_monochromatic_subrectangle {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
      A.card * B.card ≤ A'.card * B'.card * 2 ^ (lovettRectConst * (Nat.sqrt (subMatRank M A B) + 1)) := by
  classical
  let r₀ : Nat := subMatRank M A B
  let r : Nat := r₀ + 1
  have hr_pos : 1 ≤ r := by omega
  have hsqrt_le : Nat.sqrt r + 1 ≤ 2 * (Nat.sqrt r₀ + 1) := by
    have hsq_le : Nat.sqrt r * Nat.sqrt r ≤ (Nat.sqrt r₀ + 1) * (Nat.sqrt r₀ + 1) :=
      (Nat.sqrt_le r).trans (Nat.succ_le_of_lt (Nat.lt_succ_sqrt r₀))
    have hsq : Nat.sqrt r ≤ Nat.sqrt r₀ + 1 := by nlinarith
    omega
  have hexp_le : 2 ^ (1223 * (Nat.sqrt r + 1)) ≤ 2 ^ (lovettRectConst * (Nat.sqrt r₀ + 1)) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    dsimp only [lovettRectConst]
    omega
  let ones := ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card
  by_cases hhalf : 2 * ones ≤ A.card * B.card
  · obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens, hmono⟩ :=
      lovett_all_false_iterated_of_half M A B r hr_pos (Nat.le_succ r₀) hAne hBne hhalf
    refine ⟨A', B', false, hA's, hB's, hA'n, hB'n, hmono, ?_⟩
    exact hdens.trans (Nat.mul_le_mul_left _ hexp_le)
  · let M_neg : X → Y → Bool := fun x y => !M x y
    have hrk_neg : subMatRank M_neg A B ≤ r := subMatRank_complement_le M A B
    have hcomp_ones : ((A ×ˢ B).filter (fun p => M_neg p.1 p.2 = true)).card + ones = A.card * B.card := by
      have hpart : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card +
          ((A ×ˢ B).filter (fun p => ¬ (M p.1 p.2 = true))).card = (A ×ˢ B).card :=
        Finset.card_filter_add_card_filter_not _
      have heq : (A ×ˢ B).filter (fun p => M_neg p.1 p.2 = true) =
          (A ×ˢ B).filter (fun p => ¬ (M p.1 p.2 = true)) := by
        ext p; simp [M_neg]
      rw [← heq, Finset.card_product] at hpart
      omega
    have hhalf_neg : 2 * ((A ×ˢ B).filter (fun p => M_neg p.1 p.2 = true)).card ≤ A.card * B.card := by
      omega
    obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens, hmono⟩ :=
      lovett_all_false_iterated_of_half M_neg A B r hr_pos hrk_neg hAne hBne hhalf_neg
    refine ⟨A', B', true, hA's, hB's, hA'n, hB'n, ?_, hdens.trans (Nat.mul_le_mul_left _ hexp_le)⟩
    intro x hx y hy
    have hf := hmono x hx y hy
    dsimp only [M_neg] at hf
    simpa using hf

/-- **Lovett (2016) Unconditional `2^{-O(√r)}` Monochromatic Rectangle Theorem (Full Matrix):**
Every Boolean communication matrix `M : X → Y → Bool` on finite nonempty domain sets `X, Y` of
real rank `r = matRank M` contains a monochromatic rectangle `A' × B'` of density at least
`2^{-lovettRectConst * (Nat.sqrt r + 1)}`. -/
theorem lovett_large_monochromatic_rectangle {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) :
    ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
      A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
      Fintype.card X * Fintype.card Y ≤
        A'.card * B'.card * 2 ^ (lovettRectConst * (Nat.sqrt (matRank M) + 1)) := by
  obtain ⟨A', B', v, _, _, hA'n, hB'n, hmono, hdens⟩ :=
    lovett_large_monochromatic_subrectangle M (Finset.univ : Finset X) (Finset.univ : Finset Y)
      Finset.univ_nonempty Finset.univ_nonempty
  rw [subMatRank_univ, Finset.card_univ, Finset.card_univ] at hdens
  exact ⟨A', B', v, hA'n, hB'n, hmono, hdens⟩

/-- Monotonicity of Lovett's density exponent function `φ(s) := lovettRectConst * (Nat.sqrt s + 1)`
for bridging directly into Nisan–Wigderson rank-halving. -/
theorem lovett_density_exponent_mono :
    ∀ a b : Nat, a ≤ b → lovettRectConst * (Nat.sqrt a + 1) ≤ lovettRectConst * (Nat.sqrt b + 1) := by
  intro a b hab
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt hab) 1)

end PNP.LovettLargeMonochromaticRectCore
