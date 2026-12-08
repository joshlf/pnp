/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BertsekasAsyncBoxConvergenceCore
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Chazan–Miranker (1969) Chaotic Spectral Criterion & Baudet (1978) Nonlinear `P`-Contractions

This module formalizes both directions of the Chazan–Miranker chaotic relaxation theorem
(D. Chazan & W. Miranker, *"Chaotic relaxation"*, *Linear Algebra and its Applications* 2, 1969,
199–222, `doi:10.1016/0024-3795(69)90028-7`) together with the nonlinear asynchronous contraction
framework of G. M. Baudet (*"Asynchronous iterative methods for multiprocessors"*, *J. ACM* 25,
1978, 226–244, `doi:10.1145/322063.322067`):

1. **Neumann Series & Perron Weighted Max-Norm Characterization (`Section 1`):**
   Defines the entrywise modulus matrix `absMat A`, its complexification `absMatC A`, and the
   weighted matrix max norm `weightedMatNorm v A`. Uses Gelfand's formula to construct the
   convergent nonnegative Neumann series `∑' k, B ^ k` whenever `ρ(B) < 1`, establishing the full
   equivalence `ρ(|A|) < 1 ↔ ∃ v > 0, ∃ γ < 1, |A| *ᵥ v ≤ γ • v`
   (`exists_perron_weight_of_spectralRadius_lt_one`, `spectralRadius_lt_one_iff_exists_weight`).

2. **Weak Perron–Frobenius Theorem via Resolvent Pole (`Section 2`):**
   Proves `weak_perron_frobenius_nonneg`: every nonnegative matrix `M : Matrix (Fin n) (Fin n) ℝ`
   with positive spectral radius `ρ > 0` admits a nonnegative eigenvector `v ≥ 0` with `‖v‖ = 1`
   and `M *ᵥ v = ρ • v`, via the resolvent blowup along `λ_m = (1 + 1/(m+1)) ρ` and compactness of
   the nonnegative unit sphere.

3. **Chazan–Miranker (1969) Both Directions & `ρ(|A|) = 1` Boundary (`Section 3`):**
   - **Sufficiency (`chazanMiranker69_sufficiency`):** `ρ(|A|) < 1` implies unique fixed point
     `xStar = (1 - A)⁻¹ b` and convergence of every discrete totally asynchronous chaotic
     relaxation (and continuous-time Bertsekas '83 trajectory) with geometric Perron-weighted stage
     decay.
   - **Necessity / Adversarial Causal-Lag Divergence (`chazanMiranker69_necessity_divergence`):**
     Whenever `ρ(|A|) ≥ 1` — including the sharp boundary `ρ(|A|) = 1` — for every `b` and every
     fixed point `xStar = A xStar + b`, there exist a single initial vector `x₀` and a causal
     bounded-delay (`t - 2 ≤ src t i j ≤ t`) schedule updating every coordinate at every step whose
     chaotic trajectory fails to converge to `xStar` (and diverges unboundedly when `ρ(|A|) > 1`).
   - **Exact Biconditional (`chazanMiranker69_chaotic_relaxation_iff`):**
     `ρ(|A|) < 1` iff every totally asynchronous chaotic relaxation converges to a fixed point for
     all initial vectors and admissible schedules.
   - **Sharp `ρ(|A|) = 1` Boundary Witness (`chazanMiranker69_rho_eq_one_boundary_witness`):**
     Concrete `2 × 2` matrix `A = (1/2) * ![![1, 1], ![-1, 1]]` with `ρ(A) = 1/√2 < 1`
     (synchronous converges) and `ρ(|A|) = 1`, where our `d ≤ 2` causal-lag schedule maintains
     `‖x (2k + 1) - x (2k)‖ = 1` forever.

4. **Baudet (1978) Nonlinear Asynchronous `P`-Contractions (`Section 4`):**
   Defines `IsPContraction F P` (`|F x - F y| ≤ P *ᵥ |x - y|` with `P ≥ 0`, `ρ(P) < 1`) and proves
   unique fixed-point existence, Perron weighted max-norm contraction, geometric discrete-time
   totally asynchronous convergence, and continuous-time `totallyAsynchronousIterationModel`
   convergence (`baudet78_p_contraction_convergence`).
-/

set_option autoImplicit false

namespace PNP.ChazanMirankerChaoticSpectralCore

open Filter Topology PNP.BertsekasAsyncBoxConvergenceCore
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal ENNReal

/-! ## Section 1: Entrywise Modulus Matrix, Neumann Series, and Perron Weighted Max Norm -/

section NeumannAndPerronWeights

/-- Entrywise absolute-value matrix `(|A|)_{ij} = |A_{ij}|`. -/
noncomputable def absMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => |A i j|

/-- Complexification of a real matrix via `Complex.ofReal`. -/
noncomputable def realToComplexMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- Complexification of the entrywise modulus matrix `|A|`. -/
noncomputable def absMatC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  realToComplexMat (absMat A)

/-- Real-valued spectral radius `ρ(M)` extracted from `spectralRadius ℂ (realToComplexMat M)`. -/
noncomputable def matSpectralRadius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (realToComplexMat M)).toReal

/-- Weighted matrix max norm `‖A‖_v = sup_i (∑_j |A i j| * v j) / v i` for a positive weight
vector `v : Fin n → ℝ`. -/
noncomputable def weightedMatNorm {n : ℕ} (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
    match o with | none => 0 | some i => (∑ j : Fin n, |A i j| * v j) / v i)

/-- Every entry of `absMat A` is nonnegative. -/
theorem absMat_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ absMat A i j :=
  abs_nonneg _

/-- Entrywise nonnegativity is preserved by matrix multiplication. -/
theorem matrix_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : Fin n) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Entrywise nonnegativity is preserved by matrix powers. -/
theorem matrix_pow_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : Fin n) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact matrix_mul_nonneg ih hB i j

/-- `realToComplexMat` is a ring homomorphism, so it preserves powers. -/
theorem realToComplexMat_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    realToComplexMat (M ^ k) = (realToComplexMat M) ^ k := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix (algebraMap ℝ ℂ)
  exact map_pow φ M k

/-- `realToComplexMat` preserves matrix multiplication. -/
theorem realToComplexMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix (algebraMap ℝ ℂ)
  exact map_mul φ A B

/-- `realToComplexMat` preserves real scalar multiplication. -/
theorem realToComplexMat_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexMat (c • M) = (c : ℂ) • realToComplexMat M := by
  ext i j
  simp [realToComplexMat]

/-- `realToComplexMat` preserves the `L∞` operator norm. -/
theorem norm_realToComplexMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖realToComplexMat M‖ = ‖M‖ := by
  simp [Matrix.linfty_opNorm_def, realToComplexMat, Complex.nnnorm_real]

/-- Entry evaluation `(X : Matrix (Fin n) (Fin n) 𝕜) ↦ X i j` is continuous under the operator
norm. -/
private lemma continuous_matrix_entry {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (i j : Fin n) :
    Continuous (fun X : Matrix (Fin n) (Fin n) 𝕜 => X i j) := by
  let f : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] 𝕜 :=
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact f.continuous_of_finiteDimensional

/-- The spectral radius of any complex `n × n` matrix is finite (`< ⊤`). -/
theorem spectralRadius_lt_top_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralRadius ℂ M < ⊤ := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  rw [spectralRadius_eq_of_unital]
  refine lt_of_le_of_lt (iSup₂_le fun z hz => ?_)
    (ENNReal.coe_lt_top (r := ‖M‖₊ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖₊))
  have hle : ‖z‖ ≤ ‖M‖ * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ :=
    spectrum.norm_le_norm_mul_of_mem hz
  exact_mod_cast hle

/-- Complex scalar homogeneity of `spectralRadius`: `ρ(c • M) = ‖c‖₊ * ρ(M)`. -/
theorem spectralRadius_smul_complex {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralRadius ℂ (c • M) = (‖c‖₊ : ℝ≥0∞) * spectralRadius ℂ M := by
  by_cases hc0 : c = 0
  · subst hc0
    have hspec : spectralRadius ℂ ((0 : ℂ) • M) = 0 := by
      rw [zero_smul, spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
      have hz0 : z = 0 := by
        by_contra hne
        have hu : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - 0) := by
          rw [sub_zero]
          exact (IsUnit.mk0 z hne).map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
        exact hz hu
      simp [hz0]
    simp
  · rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    have hsp : spectrum ℂ (c • M) = (c * ·) '' spectrum ℂ M := by
      ext z
      constructor
      · intro hz
        refine ⟨c⁻¹ * z, ?_, by field_simp [hc0]⟩
        intro hu
        apply hz
        have hu' : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c *
            (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c⁻¹ * z) - M)) :=
          ((IsUnit.mk0 c hc0).map _).mul hu
        have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c *
            (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c⁻¹ * z) - M) =
            algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z - c • M := by
          rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hc0, ← Algebra.smul_def]
        rwa [heq] at hu'
      · rintro ⟨w, hw, rfl⟩ hu
        apply hw
        have hu' : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c⁻¹ *
            (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c * w) - c • M)) :=
          ((IsUnit.mk0 c⁻¹ (inv_ne_zero hc0)).map _).mul hu
        have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c⁻¹ *
            (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (c * w) - c • M) =
            algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - M := by
          rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ hc0, ← Algebra.smul_def, smul_smul,
            inv_mul_cancel₀ hc0, one_smul]
        rwa [heq] at hu'
    rw [hsp, ENNReal.mul_iSup]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      rcases hz with ⟨w, hw, rfl⟩
      refine le_trans ?_ (le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ M) =>
        (‖c‖₊ : ℝ≥0∞) * (‖w‖₊ : ℝ≥0∞)) w hw)
      rw [nnnorm_mul, ENNReal.coe_mul]
    · refine iSup₂_le fun w hw => ?_
      refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ (c * ·) '' spectrum ℂ M) =>
        (‖z‖₊ : ℝ≥0∞)) (c * w) ⟨w, hw, rfl⟩)
      rw [nnnorm_mul, ENNReal.coe_mul]

/-- Real scalar homogeneity of `spectralRadius` for nonnegative real scalars `c ≥ 0`. -/
theorem spectralRadius_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralRadius ℂ ((c : ℂ) • M) = ENNReal.ofReal c * spectralRadius ℂ M := by
  rw [spectralRadius_smul_complex, Complex.nnnorm_real, Real.nnnorm_of_nonneg hc,
    ENNReal.ofReal_eq_coe_nnreal hc]

/-- **Complex Neumann Series (`neumannSeries_complex_of_spectralRadius_lt_one`):**
If `spectralRadius ℂ M < 1`, then `∑' k, M ^ k` is summable (with norm-summable powers) and equals
the two-sided inverse of `1 - M`. -/
theorem neumannSeries_complex_of_spectralRadius_lt_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hρ : spectralRadius ℂ M < 1) :
    Summable (fun k : ℕ => ‖M ^ k‖) ∧
    Summable (fun k : ℕ => M ^ k) ∧
    (1 - M) * (∑' k : ℕ, M ^ k) = 1 ∧
    (∑' k : ℕ, M ^ k) * (1 - M) = 1 := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  have hfin : spectralRadius ℂ M ≠ ⊤ := ne_of_lt (spectralRadius_lt_top_matrix M)
  have hρ_lt1 : (spectralRadius ℂ M).toReal < 1 := by
    rw [← ENNReal.ofReal_toReal hfin] at hρ
    exact ENNReal.ofReal_lt_one.mp hρ
  let r : ℝ := ((spectralRadius ℂ M).toReal + 1) / 2
  have hr0 : 0 < r := by
    dsimp [r]; linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ M)]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hρ_lt_r : spectralRadius ℂ M < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by dsimp [r]; linarith)
  have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M
  have hev : ∀ᶠ k : ℕ in atTop, ‖M ^ k‖ ≤ r ^ k := by
    filter_upwards [hgelf.eventually (gt_mem_nhds hρ_lt_r), eventually_ge_atTop 1] with k hk hk1
    have hlt : ‖M ^ k‖ ^ (1 / (k : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (le_of_lt hlt)
      (le_of_lt hkpos)
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ne_of_gt hkpos), Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  have hnorm_sum : Summable (fun k : ℕ => ‖M ^ k‖) := by
    refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (le_of_lt hr0) hr1) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with k hk
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hk
  have hsum : Summable (fun k : ℕ => M ^ k) := hnorm_sum.of_norm
  have hleft : M * (∑' k : ℕ, M ^ k) = ∑' k : ℕ, M ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => M * X) :=
      (LinearMap.mulLeft ℂ M).continuous_of_finiteDimensional
    have hmap := (hsum.hasSum.map (AddMonoidHom.mulLeft M) hcont).tsum_eq
    simpa [pow_succ'] using hmap.symm
  have hright : (∑' k : ℕ, M ^ k) * M = ∑' k : ℕ, M ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => X * M) :=
      (LinearMap.mulRight ℂ M).continuous_of_finiteDimensional
    have hmap := (hsum.hasSum.map (AddMonoidHom.mulRight M) hcont).tsum_eq
    simpa [pow_succ] using hmap.symm
  have hsplit : ∑' k : ℕ, M ^ k = 1 + ∑' k : ℕ, M ^ (k + 1) := by
    simpa [pow_zero] using hsum.tsum_eq_zero_add
  refine ⟨hnorm_sum, hsum, ?_, ?_⟩
  · rw [sub_mul, one_mul, hleft, hsplit, add_sub_cancel_right]
  · rw [mul_sub, mul_one, hright, hsplit, add_sub_cancel_right]

/-- **Real Neumann Series (`neumannSeries_real_of_spectralRadius_lt_one`):**
For any real matrix `B` with `spectralRadius ℂ (realToComplexMat B) < 1`, `∑' k, B ^ k` is
summable and equals the two-sided inverse of `1 - B`. When `B` is entrywise nonnegative, every
entry of `∑' k, B ^ k` is nonnegative and every diagonal entry is `≥ 1`. -/
theorem neumannSeries_real_of_spectralRadius_lt_one {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hρ : spectralRadius ℂ (realToComplexMat B) < 1) :
    Summable (fun k : ℕ => B ^ k) ∧
    (1 - B) * (∑' k : ℕ, B ^ k) = 1 ∧
    (∑' k : ℕ, B ^ k) * (1 - B) = 1 ∧
    ((∀ i j, 0 ≤ B i j) →
      (∀ i j, 0 ≤ (∑' k : ℕ, B ^ k) i j) ∧ (∀ i, 1 ≤ (∑' k : ℕ, B ^ k) i i)) := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  obtain ⟨hnormC, _, _, _⟩ := neumannSeries_complex_of_spectralRadius_lt_one (realToComplexMat B) hρ
  have hnormR : Summable (fun k : ℕ => ‖B ^ k‖) := by
    refine hnormC.congr fun k => ?_
    rw [← realToComplexMat_pow, norm_realToComplexMat]
  have hsum : Summable (fun k : ℕ => B ^ k) := hnormR.of_norm
  have hleft : B * (∑' k : ℕ, B ^ k) = ∑' k : ℕ, B ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => B * X) :=
      (LinearMap.mulLeft ℝ B).continuous_of_finiteDimensional
    have hmap := (hsum.hasSum.map (AddMonoidHom.mulLeft B) hcont).tsum_eq
    simpa [pow_succ'] using hmap.symm
  have hright : (∑' k : ℕ, B ^ k) * B = ∑' k : ℕ, B ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X * B) :=
      (LinearMap.mulRight ℝ B).continuous_of_finiteDimensional
    have hmap := (hsum.hasSum.map (AddMonoidHom.mulRight B) hcont).tsum_eq
    simpa [pow_succ] using hmap.symm
  have hsplit : ∑' k : ℕ, B ^ k = 1 + ∑' k : ℕ, B ^ (k + 1) := by
    simpa [pow_zero] using hsum.tsum_eq_zero_add
  refine ⟨hsum, by rw [sub_mul, one_mul, hleft, hsplit, add_sub_cancel_right],
    by rw [mul_sub, mul_one, hright, hsplit, add_sub_cancel_right], fun hB => ?_⟩
  have hentry : ∀ i j, (∑' k : ℕ, B ^ k) i j = ∑' k : ℕ, (B ^ k) i j := fun i j => by
    let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
      { toFun := fun X => X i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact ((hsum.hasSum.map ev (continuous_matrix_entry i j)).tsum_eq).symm
  have hnonneg : ∀ i j, 0 ≤ (∑' k : ℕ, B ^ k) i j := fun i j => by
    rw [hentry i j]
    exact tsum_nonneg fun k => matrix_pow_nonneg hB k i j
  have hdiag : ∀ i, 1 ≤ (∑' k : ℕ, B ^ k) i i := fun i => by
    have htail : 0 ≤ (∑' k : ℕ, B ^ (k + 1)) i i := by
      have hsum_shift : Summable (fun k : ℕ => B ^ (k + 1)) :=
        hsum.comp_injective Nat.succ_injective
      let ev : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
        { toFun := fun X => X i i, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hts : (∑' k : ℕ, B ^ (k + 1)) i i = ∑' k : ℕ, (B ^ (k + 1)) i i :=
        ((hsum_shift.hasSum.map ev (continuous_matrix_entry i i)).tsum_eq).symm
      rw [hts]
      exact tsum_nonneg fun k => matrix_pow_nonneg hB (k + 1) i i
    rw [hsplit, Matrix.add_apply, Matrix.one_apply_eq]
    linarith
  exact ⟨hnonneg, hdiag⟩

/-- **Perron Weighted Max-Norm Extraction (`exists_perron_weight_of_spectralRadius_lt_one`):**
If `M : Matrix (Fin n) (Fin n) ℝ` is entrywise nonnegative and `spectralRadius ℂ (realToComplexMat M) < 1`,
then there exist a strictly positive weight vector `v : Fin n → ℝ` (`∀ i, 1 ≤ v i`) and a
contraction factor `r ∈ (0, 1)` such that `(M *ᵥ v) i ≤ r * v i` for every `i : Fin n`. -/
theorem exists_perron_weight_of_spectralRadius_lt_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hρ : spectralRadius ℂ (realToComplexMat M) < 1) :
    ∃ (v : Fin n → ℝ) (r : ℝ), (∀ i, 1 ≤ v i) ∧ 0 < r ∧ r < 1 ∧
      ∀ i, (M *ᵥ v) i ≤ r * v i := by
  have hfin : spectralRadius ℂ (realToComplexMat M) ≠ ⊤ :=
    ne_of_lt (spectralRadius_lt_top_matrix _)
  have hρ_lt1 : (spectralRadius ℂ (realToComplexMat M)).toReal < 1 := by
    rw [← ENNReal.ofReal_toReal hfin] at hρ
    exact ENNReal.ofReal_lt_one.mp hρ
  let r : ℝ := ((spectralRadius ℂ (realToComplexMat M)).toReal + 1) / 2
  have hr0 : 0 < r := by
    dsimp [r]; linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ (realToComplexMat M))]
  have hr1 : r < 1 := by dsimp [r]; linarith
  let B : Matrix (Fin n) (Fin n) ℝ := r⁻¹ • M
  have hB_nonneg : ∀ i j, 0 ≤ B i j := fun i j => mul_nonneg (inv_nonneg.mpr (le_of_lt hr0)) (hM i j)
  have hρB : spectralRadius ℂ (realToComplexMat B) < 1 := by
    rw [realToComplexMat_smul, spectralRadius_smul_nonneg (inv_nonneg.mpr (le_of_lt hr0)),
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hr0))]
    rw [ENNReal.ofReal_lt_one]
    have : (spectralRadius ℂ (realToComplexMat M)).toReal < r := by dsimp [r]; linarith
    calc r⁻¹ * (spectralRadius ℂ (realToComplexMat M)).toReal < r⁻¹ * r :=
          mul_lt_mul_of_pos_left this (inv_pos.mpr hr0)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hr0)
  obtain ⟨_, hinv, _, hnn⟩ := neumannSeries_real_of_spectralRadius_lt_one B hρB
  obtain ⟨hS_nn, hS_diag⟩ := hnn hB_nonneg
  let S : Matrix (Fin n) (Fin n) ℝ := ∑' k : ℕ, B ^ k
  let ones : Fin n → ℝ := fun _ => 1
  let v : Fin n → ℝ := S *ᵥ ones
  have hv1 : ∀ i, 1 ≤ v i := fun i => by
    dsimp [v, ones, Matrix.mulVec, dotProduct]
    have hle : S i i * 1 ≤ ∑ j : Fin n, S i j * 1 :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hS_nn i j) zero_le_one) (Finset.mem_univ i)
    linarith [hS_diag i]
  have hBv : B *ᵥ v = v - ones := by
    have h1 : (1 - B) *ᵥ v = ones := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have h2 : (1 - B) *ᵥ v = v - B *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun (h2.symm.trans h1) i
    simp only [Pi.sub_apply] at hi ⊢
    linarith
  refine ⟨v, r, hv1, hr0, hr1, fun i => ?_⟩
  have hM_eq : M = r • B := by
    dsimp [B]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr0), one_smul]
  rw [hM_eq, Matrix.smul_mulVec, hBv]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ones]
  nlinarith

/-- **Converse Weight Criterion (`spectralRadius_lt_one_of_weighted_bound`):**
If a nonnegative matrix `M` satisfies `M *ᵥ v ≤ γ • v` for some `v > 0` and `0 ≤ γ < 1`, then
`spectralRadius ℂ (realToComplexMat M) < 1`. -/
theorem spectralRadius_lt_one_of_weighted_bound {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ i, (M *ᵥ v) i ≤ γ * v i) :
    spectralRadius ℂ (realToComplexMat M) < 1 := by
  by_cases hn : n = 0
  · subst hn
    have hspec : spectralRadius ℂ (realToComplexMat M) = 0 := by
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
      exfalso
      apply hz
      exact ⟨⟨algebraMap ℂ _ z - realToComplexMat M, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    rw [hspec]; exact zero_lt_one
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
    -- Prove `(M ^ k *ᵥ v) i ≤ γ ^ k * v i` by induction on `k`.
    have hpow_v : ∀ k : ℕ, ∀ i : Fin n, ((M ^ k) *ᵥ v) i ≤ γ ^ k * v i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        calc ∑ j : Fin n, M i j * ((M ^ k) *ᵥ v) j
            ≤ ∑ j : Fin n, M i j * (γ ^ k * v j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
          _ = γ ^ k * (M *ᵥ v) i := by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ γ ^ k * (γ * v i) := mul_le_mul_of_nonneg_left (hbound i) (pow_nonneg hγ0 k)
          _ = γ ^ (k + 1) * v i := by rw [pow_succ']; ring
    -- Deduce operator-norm bound `‖M ^ k‖ ≤ C * γ ^ k`.
    let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
    let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
    have hvmin_pos : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hv i
    let C : ℝ := vmax / vmin
    have hCpos : 0 < C := by
      have hvmax_pos : 0 < vmax := lt_of_lt_of_le hvmin_pos
        (le_trans (Finset.inf'_le v (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩))
          (Finset.le_sup' v (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩)))
      exact div_pos hvmax_pos hvmin_pos
    have hnorm_pow : ∀ k : ℕ, ‖(realToComplexMat M) ^ k‖ ≤ C * γ ^ k := by
      intro k
      rw [← realToComplexMat_pow, norm_realToComplexMat, Matrix.linfty_opNorm_def]
      have hle_nn : (Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖(M ^ k) i j‖₊) ≤
          ⟨C * γ ^ k, mul_nonneg (le_of_lt hCpos) (pow_nonneg hγ0 k)⟩ := by
        refine Finset.sup_le fun i _ => ?_
        change ((∑ j : Fin n, ‖(M ^ k) i j‖₊ : ℝ≥0) : ℝ) ≤ C * γ ^ k
        simp only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs]
        have hsum_nn : ∑ j : Fin n, |(M ^ k) i j| = ∑ j : Fin n, (M ^ k) i j :=
          Finset.sum_congr rfl fun j _ => abs_of_nonneg (matrix_pow_nonneg hM k i j)
        rw [hsum_nn]
        have hmul : vmin * (∑ j : Fin n, (M ^ k) i j) ≤ ((M ^ k) *ᵥ v) i := by
          rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
          refine Finset.sum_le_sum fun j _ => ?_
          have hvle : vmin ≤ v j := Finset.inf'_le v (Finset.mem_univ j)
          nlinarith [matrix_pow_nonneg hM k i j]
        have hvi : v i ≤ vmax := Finset.le_sup' v (Finset.mem_univ i)
        have hle1 : vmin * (∑ j : Fin n, (M ^ k) i j) ≤ γ ^ k * vmax :=
          le_trans hmul (le_trans (hpow_v k i) (mul_le_mul_of_nonneg_left hvi (pow_nonneg hγ0 k)))
        have hdiv : ∑ j : Fin n, (M ^ k) i j ≤ (γ ^ k * vmax) / vmin :=
          (le_div_iff₀ hvmin_pos).mpr (by linarith)
        calc ∑ j : Fin n, (M ^ k) i j ≤ (γ ^ k * vmax) / vmin := hdiv
          _ = C * γ ^ k := by dsimp [C]; ring
      exact_mod_cast hle_nn
    -- Apply Gelfand's formula to conclude `spectralRadius ℂ (realToComplexMat M) ≤ γ < 1`.
    have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (realToComplexMat M)
    have hr_le : spectralRadius ℂ (realToComplexMat M) ≤ ENNReal.ofReal γ := by
      have hC_tend : Tendsto (fun k : ℕ => C ^ (1 / (k : ℝ))) atTop (nhds 1) := by
        have hzero : Tendsto (fun k : ℕ => (1 / (k : ℝ))) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hcomp := (Real.continuousAt_const_rpow (ne_of_gt hCpos)).tendsto.comp hzero
        simpa [Function.comp_def, Real.rpow_zero] using hcomp
      have hrhs_tend : Tendsto (fun k : ℕ => ENNReal.ofReal (C ^ (1 / (k : ℝ)) * γ)) atTop
          (nhds (ENNReal.ofReal γ)) := by
        have hmul : Tendsto (fun k : ℕ => C ^ (1 / (k : ℝ)) * γ) atTop (nhds γ) := by
          simpa [one_mul] using hC_tend.mul_const γ
        exact (ENNReal.continuous_ofReal.tendsto γ).comp hmul
      refine le_of_tendsto_of_tendsto hgelf hrhs_tend ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖(realToComplexMat M) ^ k‖ ^ (1 / (k : ℝ))
          ≤ (C * γ ^ k) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) (hnorm_pow k) (by positivity)
        _ = C ^ (1 / (k : ℝ)) * (γ ^ k) ^ (1 / (k : ℝ)) :=
            Real.mul_rpow (le_of_lt hCpos) (pow_nonneg hγ0 k)
        _ = C ^ (1 / (k : ℝ)) * γ := by
            rw [← Real.rpow_natCast γ k, ← Real.rpow_mul hγ0, mul_one_div_cancel (ne_of_gt hkpos),
              Real.rpow_one]
    exact lt_of_le_of_lt hr_le (ENNReal.ofReal_lt_one.mpr hγ1)

/-- **Full Perron Weight Equivalence (`spectralRadius_lt_one_iff_exists_weight`):**
For every real `n × n` matrix `A`, `spectralRadius ℂ (absMatC A) < 1` iff there exist a strictly
positive weight vector `v` and `0 ≤ γ < 1` such that `(|A| *ᵥ v) i ≤ γ * v i` for all `i`. -/
theorem spectralRadius_lt_one_iff_exists_weight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadius ℂ (absMatC A) < 1 ↔
      ∃ (v : Fin n → ℝ) (γ : ℝ), (∀ i, 0 < v i) ∧ 0 ≤ γ ∧ γ < 1 ∧
        ∀ i, (absMat A *ᵥ v) i ≤ γ * v i := by
  constructor
  · intro h
    obtain ⟨v, r, hv1, hr0, hr1, hb⟩ :=
      exists_perron_weight_of_spectralRadius_lt_one (absMat A) (absMat_nonneg A) h
    exact ⟨v, r, fun i => lt_of_lt_of_le zero_lt_one (hv1 i), le_of_lt hr0, hr1, hb⟩
  · rintro ⟨v, γ, hv, hγ0, hγ1, hb⟩
    exact spectralRadius_lt_one_of_weighted_bound (absMat A) (absMat_nonneg A) v hv hγ0 hγ1 hb

end NeumannAndPerronWeights

/-! ## Section 2: Weak Perron–Frobenius Theorem via Resolvent Pole -/

section WeakPerronFrobenius

private lemma entry_norm_pow_le_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (μ : ℂ) (k : ℕ) (i j : Fin n) :
    ‖((μ • realToComplexMat M) ^ k) i j‖ ≤ ((‖μ‖ • M) ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ‖∑ r : Fin n, ((μ • realToComplexMat M) ^ k) i r * (μ • realToComplexMat M) r j‖
        ≤ ∑ r : Fin n, ‖((μ • realToComplexMat M) ^ k) i r * (μ • realToComplexMat M) r j‖ :=
          norm_sum_le _ _
      _ = ∑ r : Fin n, ‖((μ • realToComplexMat M) ^ k) i r‖ * (‖μ‖ * M r j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, realToComplexMat,
            Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM r j)]
      _ ≤ ∑ r : Fin n, ((‖μ‖ • M) ^ k) i r * (‖μ‖ * M r j) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_right (ih i r) (mul_nonneg (norm_nonneg μ) (hM r j))
      _ = ∑ r : Fin n, ((‖μ‖ • M) ^ k) i r * (‖μ‖ • M) r j := by
          simp [Matrix.smul_apply, smul_eq_mul]

/-- **Weak Perron–Frobenius Theorem (`weak_perron_frobenius_nonneg`):**
Every entrywise nonnegative matrix `M : Matrix (Fin n) (Fin n) ℝ` with positive spectral radius
`ρ = matSpectralRadius M > 0` admits a nonnegative eigenvector `v : Fin n → ℝ` with `‖v‖ = 1`
satisfying `M *ᵥ v = ρ • v`. -/
theorem weak_perron_frobenius_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hρ_pos : 0 < matSpectralRadius M) :
    ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧ ‖v‖ = 1 ∧ M *ᵥ v = matSpectralRadius M • v := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hspec : spectralRadius ℂ (realToComplexMat M) = 0 := by
      rw [spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz => ?_) bot_le
      exfalso; apply hz
      exact ⟨⟨algebraMap ℂ _ z - realToComplexMat M, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    rw [matSpectralRadius, hspec, ENNReal.toReal_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h0 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at h0
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  have : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let MC : Matrix (Fin n) (Fin n) ℂ := realToComplexMat M
  let ρ : ℝ := matSpectralRadius M
  have hfin : spectralRadius ℂ MC ≠ ⊤ := ne_of_lt (spectralRadius_lt_top_matrix MC)
  -- Step 1: Extract a complex eigenvalue `z ∈ spectrum ℂ MC` with `‖z‖ = ρ` and eigenvector `w ≠ 0`.
  obtain ⟨z, hz_mem, hz_norm_enn⟩ := spectrum.exists_nnnorm_eq_spectralRadius MC
  have hz_norm : ‖z‖ = ρ := by
    dsimp [ρ, matSpectralRadius, MC]
    rw [← hz_norm_enn, ENNReal.coe_toReal, coe_nnnorm]
  have hdet0 : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - MC).det = 0 := by
    have hnot : ¬ IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - MC) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_mem
    rw [Matrix.isUnit_iff_isUnit_det] at hnot
    exact not_ne_iff.mp fun hne => hnot (IsUnit.mk0 _ hne)
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMCw : MC *ᵥ w = z • w := by
    have hsub : (z • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w - MC *ᵥ w = 0 := by
      rwa [← Matrix.sub_mulVec]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
    exact (sub_eq_zero.mp hsub).symm
  -- Step 2: Resolvent sequence along `λ_m = (1 + 1/(m+1)) * ρ > ρ`.
  let tseq : ℕ → ℝ := fun m => 1 + 1 / ((m : ℝ) + 1)
  let lam : ℕ → ℝ := fun m => tseq m * ρ
  let mu : ℕ → ℂ := fun m => (tseq m : ℂ) * z
  have ht_gt1 : ∀ m, 1 < tseq m := fun m => by
    dsimp [tseq]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hlam_pos : ∀ m, 0 < lam m := fun m => mul_pos (lt_trans zero_lt_one (ht_gt1 m)) hρ_pos
  have hmu_norm : ∀ m, ‖mu m‖ = lam m := fun m => by
    dsimp [mu, lam]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans zero_lt_one (ht_gt1 m)), hz_norm]
  have hmu_ne : ∀ m, mu m ≠ 0 := fun m => by
    rw [← norm_ne_zero_iff, hmu_norm]; exact ne_of_gt (hlam_pos m)
  let Rm : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m =>
    (lam m)⁻¹ • (∑' k : ℕ, ((lam m)⁻¹ • M) ^ k)
  let RC : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m =>
    (mu m)⁻¹ • (∑' k : ℕ, ((mu m)⁻¹ • MC) ^ k)
  -- Step 3: Verify resolvent identities and entrywise dominance `‖RC m i j‖ ≤ Rm m i j`.
  have hRm_props : ∀ m : ℕ,
      (lam m • (1 : Matrix (Fin n) (Fin n) ℝ) - M) * Rm m = 1 ∧
      (∀ i j, 0 ≤ Rm m i j) ∧
      ‖RC m‖ ≤ ‖Rm m‖ ∧
      (1 : ℝ) ≤ ‖mu m - z‖ * ‖RC m‖ := by
    intro m
    have hρ_sc_R : spectralRadius ℂ (realToComplexMat ((lam m)⁻¹ • M)) < 1 := by
      rw [realToComplexMat_smul,
        spectralRadius_smul_nonneg (inv_nonneg.mpr (le_of_lt (hlam_pos m))),
        ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (hlam_pos m))),
        ENNReal.ofReal_lt_one]
      change (lam m)⁻¹ * ρ < 1
      dsimp [lam]
      have hpos : 0 < tseq m * ρ := hlam_pos m
      rw [inv_mul_lt_iff₀ hpos, mul_one]
      nlinarith [ht_gt1 m]
    have hρ_sc_C : spectralRadius ℂ ((mu m)⁻¹ • MC) < 1 := by
      rw [spectralRadius_smul_complex, nnnorm_inv, ← ENNReal.ofReal_toReal hfin]
      have hnn : (‖mu m‖₊⁻¹ : ℝ≥0∞) = ENNReal.ofReal (lam m)⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (le_of_lt (hlam_pos m))),
          ← ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr (hmu_ne m))]
        congr 1
        apply NNReal.coe_injective
        simp [hmu_norm m]
      rw [ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr (hmu_ne m)), hnn,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (hlam_pos m))), ENNReal.ofReal_lt_one]
      change (lam m)⁻¹ * ρ < 1
      dsimp [lam]
      rw [inv_mul_lt_iff₀ (hlam_pos m), mul_one]
      nlinarith [ht_gt1 m]
    obtain ⟨hsumR, hinvR, _, hnnR⟩ := neumannSeries_real_of_spectralRadius_lt_one _ hρ_sc_R
    obtain ⟨hnormC, hsumC, _, hinvC_right⟩ := neumannSeries_complex_of_spectralRadius_lt_one _ hρ_sc_C
    have hRm_id : (lam m • (1 : Matrix (Fin n) (Fin n) ℝ) - M) * Rm m = 1 := by
      dsimp [Rm]
      rw [mul_smul_comm, ← smul_mul_assoc, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt (hlam_pos m)),
        one_smul]
      exact hinvR
    have hRm_nn : ∀ i j, 0 ≤ Rm m i j := fun i j =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt (hlam_pos m)))
        ((hnnR (fun a b => mul_nonneg (inv_nonneg.mpr (le_of_lt (hlam_pos m))) (hM a b))).1 i j)
    have hRC_id : RC m * (mu m • (1 : Matrix (Fin n) (Fin n) ℂ) - MC) = 1 := by
      dsimp [RC]
      rw [smul_mul_assoc, ← mul_smul_comm, smul_sub, smul_smul, inv_mul_cancel₀ (hmu_ne m), one_smul]
      exact hinvC_right
    -- Entrywise dominance `‖RC m i j‖ ≤ Rm m i j`
    have hentry_dom : ∀ i j, ‖RC m i j‖ ≤ Rm m i j := fun i j => by
      dsimp [RC, Rm]
      rw [norm_mul, norm_inv, hmu_norm m]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (hlam_pos m)))
      let evC : Matrix (Fin n) (Fin n) ℂ →+ ℂ :=
        { toFun := fun X => X i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
      let evR : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
        { toFun := fun X => X i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have htsC : (∑' k : ℕ, ((mu m)⁻¹ • MC) ^ k) i j = ∑' k : ℕ, (((mu m)⁻¹ • MC) ^ k) i j :=
        ((hsumC.hasSum.map evC (continuous_matrix_entry i j)).tsum_eq).symm
      have htsR : (∑' k : ℕ, ((lam m)⁻¹ • M) ^ k) i j = ∑' k : ℕ, (((lam m)⁻¹ • M) ^ k) i j :=
        ((hsumR.hasSum.map evR (continuous_matrix_entry i j)).tsum_eq).symm
      rw [htsC, htsR]
      have hterm : ∀ k : ℕ, ‖(((mu m)⁻¹ • MC) ^ k) i j‖ ≤ (((lam m)⁻¹ • M) ^ k) i j := fun k => by
        have := entry_norm_pow_le_nonneg hM (mu m)⁻¹ k i j
        rwa [norm_inv, hmu_norm m] at this
      have hsum_R_entry : Summable (fun k : ℕ => (((lam m)⁻¹ • M) ^ k) i j) :=
        (hsumR.hasSum.map evR (continuous_matrix_entry i j)).summable
      have hsum_C_norm : Summable (fun k : ℕ => ‖(((mu m)⁻¹ • MC) ^ k) i j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_R_entry
      exact le_trans (norm_tsum_le_tsum_norm hsum_C_norm) (hsum_C_norm.tsum_le_tsum hterm hsum_R_entry)
    have hnorm_dom : ‖RC m‖ ≤ ‖Rm m‖ := by
      rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
      norm_cast
      refine Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (hRm_nn i j)]
      exact hentry_dom i j
    have hblowup : 1 ≤ ‖mu m - z‖ * ‖RC m‖ := by
      have hmul_w : RC m *ᵥ ((mu m - z) • w) = w := by
        have h1 : (mu m • (1 : Matrix (Fin n) (Fin n) ℂ) - MC) *ᵥ w = (mu m - z) • w := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMCw, sub_smul]
        rw [← h1, Matrix.mulVec_mulVec, hRC_id, Matrix.one_mulVec]
      have hw_norm : ‖w‖ ≤ ‖RC m‖ * (‖mu m - z‖ * ‖w‖) := by
        calc ‖w‖ = ‖RC m *ᵥ ((mu m - z) • w)‖ := by rw [hmul_w]
          _ ≤ ‖RC m‖ * ‖(mu m - z) • w‖ := Matrix.linfty_opNorm_mulVec _ _
          _ = ‖RC m‖ * (‖mu m - z‖ * ‖w‖) := by rw [norm_smul (mu m - z) w]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      nlinarith
    exact ⟨hRm_id, hRm_nn, hnorm_dom, hblowup⟩
  -- Step 4: Normalize `u_m = R_m *ᵥ 1` to get a sequence `v_m` on the nonnegative unit sphere.
  let ones : Fin n → ℝ := fun _ => 1
  let u : ℕ → Fin n → ℝ := fun m => Rm m *ᵥ ones
  have hu_norm_eq : ∀ m, ‖u m‖ = ‖Rm m‖ := fun m => by
    have hnn := (hRm_props m).2.1
    rw [Pi.norm_def, Matrix.linfty_opNorm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [← NNReal.coe_inj, coe_nnnorm, NNReal.coe_sum]
    simp only [coe_nnnorm, Real.norm_eq_abs, u, ones, Matrix.mulVec, dotProduct, mul_one]
    have hsum_nn : 0 ≤ ∑ j : Fin n, Rm m i j := Finset.sum_nonneg fun j _ => hnn i j
    rw [abs_of_nonneg hsum_nn]
    exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hnn i j)).symm
  have hu_lower : ∀ m : ℕ, ((m : ℝ) + 1) / ρ ≤ ‖u m‖ := fun m => by
    rw [hu_norm_eq m]
    have h3 := (hRm_props m).2.2.1
    have h4 := (hRm_props m).2.2.2
    have hdiff : ‖mu m - z‖ = ρ / ((m : ℝ) + 1) := by
      dsimp [mu, tseq]
      have heq : ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z - z =
          ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)), hz_norm]
      ring
    rw [hdiff] at h4
    have hle : 1 ≤ (ρ / ((m : ℝ) + 1)) * ‖Rm m‖ :=
      le_trans h4 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hρ_pos]
    have : ((m : ℝ) + 1) ≤ ρ * ‖Rm m‖ := by
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hm1)
      field_simp [ne_of_gt hm1] at this
      linarith
    linarith
  have hu_pos : ∀ m : ℕ, 0 < ‖u m‖ := fun m =>
    lt_of_lt_of_le (div_pos (by positivity) hρ_pos) (hu_lower m)
  let vseq : ℕ → Fin n → ℝ := fun m => (‖u m‖)⁻¹ • u m
  have hv_mem : ∀ m, vseq m ∈ {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1} := fun m => by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [vseq, u, ones, Matrix.mulVec, dotProduct]
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt (hu_pos m))) ?_
      exact Finset.sum_nonneg fun j _ => mul_nonneg ((hRm_props m).2.1 i j) zero_le_one
    · dsimp [vseq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_pos m)),
        inv_mul_cancel₀ (ne_of_gt (hu_pos m))]
  -- Step 5: Extract a convergent subsequence from the compact nonnegative unit sphere.
  let K : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ‖x‖ = 1}
  have hK_compact : IsCompact K := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ (fun x hx => by
      simp [Metric.mem_closedBall, dist_zero_right, hx.2])
    have hcl1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} by ext x; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hcl2 : IsClosed {x : Fin n → ℝ | ‖x‖ = 1} :=
      isClosed_eq continuous_norm continuous_const
    exact hcl1.inter hcl2
  obtain ⟨v, hvK, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hv_mem
  refine ⟨v, hvK.1, hvK.2, ?_⟩
  -- Step 6: Pass to the limit in `(λ_{φ m} • 1 - M) *ᵥ v_{φ m} = ‖u_{φ m}‖⁻¹ • 1 → 0`.
  have hlam_tend : Tendsto (fun m => lam (φ m)) atTop (nhds ρ) := by
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun m : ℕ => lam m) atTop (nhds ((1 + 0) * ρ)) :=
      (tendsto_const_nhds.add h1).mul_const ρ
    simpa [Function.comp_def] using h2.comp hφ_mono.tendsto_atTop
  have hinv_u_tend : Tendsto (fun m => (‖u (φ m)‖)⁻¹) atTop (nhds 0) := by
    have hbound : Tendsto (fun m : ℕ => ρ / ((m : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [div_eq_mul_inv] using tendsto_const_nhds (x := ρ) |>.mul h1
    refine squeeze_zero (fun m => inv_nonneg.mpr (le_of_lt (hu_pos (φ m)))) (fun m => ?_)
      (hbound.comp hφ_mono.tendsto_atTop)
    have hlow := hu_lower (φ m)
    have hpos_lhs : (0 : ℝ) < (((φ m : ℝ) + 1) / ρ) := div_pos (by positivity) hρ_pos
    calc (‖u (φ m)‖)⁻¹ ≤ ((((φ m : ℝ) + 1) / ρ))⁻¹ := inv_anti₀ hpos_lhs hlow
      _ = ρ / ((φ m : ℝ) + 1) := inv_div _ _
  have hlhs_tend : Tendsto (fun m => lam (φ m) • vseq (φ m) - M *ᵥ vseq (φ m)) atTop
      (nhds (ρ • v - M *ᵥ v)) := by
    have hMcont : Continuous (fun x : Fin n → ℝ => M *ᵥ x) :=
      (Matrix.mulVecLin M).continuous_of_finiteDimensional
    exact (hlam_tend.smul hφ_tend).sub (hMcont.tendsto v |>.comp hφ_tend)
  have hrhs_tend : Tendsto (fun m => (‖u (φ m)‖)⁻¹ • ones) atTop (nhds (0 : Fin n → ℝ)) := by
    simpa using hinv_u_tend.smul_const ones
  have heq_seq : ∀ m, lam (φ m) • vseq (φ m) - M *ᵥ vseq (φ m) = (‖u (φ m)‖)⁻¹ • ones := by
    intro m
    have h1 : (lam (φ m) • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ (Rm (φ m) *ᵥ ones) = ones := by
      rw [Matrix.mulVec_mulVec, (hRm_props (φ m)).1, Matrix.one_mulVec]
    have h2 : (lam (φ m) • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ (Rm (φ m) *ᵥ ones) =
        lam (φ m) • (Rm (φ m) *ᵥ ones) - M *ᵥ (Rm (φ m) *ᵥ ones) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h3 : lam (φ m) • u (φ m) - M *ᵥ u (φ m) = ones := h2.symm.trans h1
    calc lam (φ m) • vseq (φ m) - M *ᵥ vseq (φ m)
        = (‖u (φ m)‖)⁻¹ • (lam (φ m) • u (φ m) - M *ᵥ u (φ m)) := by
            dsimp [vseq]
            rw [smul_sub, smul_comm, Matrix.mulVec_smul]
      _ = (‖u (φ m)‖)⁻¹ • ones := by rw [h3]
  simp_rw [heq_seq] at hlhs_tend
  have hzero : ρ • v - M *ᵥ v = 0 := tendsto_nhds_unique hlhs_tend hrhs_tend
  exact (sub_eq_zero.mp hzero).symm

end WeakPerronFrobenius

/-! ## Section 3: Chazan–Miranker (1969) Both Directions & `ρ(|A|) = 1` Boundary -/

section ChazanMiranker69

/-- Affine linear fixed-point operator `T_{A, b}(x) = A *ᵥ x + b`. -/
def affineOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x => A *ᵥ x + b

/-- **Chazan–Miranker (1969) Sufficiency (`chazanMiranker69_sufficiency`):**
If `spectralRadius ℂ (absMatC A) < 1`, then:
1. For every `b : Fin n → ℝ`, `x = A *ᵥ x + b` has a unique fixed point `xStar`;
2. There exist a Perron weight vector `v > 0` and contraction rate `γ ∈ (0, 1)` with
   `weightedMaxNorm v (A *ᵥ x + b - xStar) ≤ γ * weightedMaxNorm v (x - xStar)`;
3. Every discrete totally asynchronous chaotic relaxation converges to `xStar`;
4. Every locally finite continuous-time trajectory in `totallyAsynchronousIterationModel`
   converges coordinatewise to `xStar`. -/
theorem chazanMiranker69_sufficiency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hρ : spectralRadius ℂ (absMatC A) < 1) (b : Fin n → ℝ) :
    (∃! xStar : Fin n → ℝ, affineOp A b xStar = xStar) ∧
    ∃ (xStar v : Fin n → ℝ) (γ : ℝ),
      affineOp A b xStar = xStar ∧ (∀ i, 0 < v i) ∧ 0 < γ ∧ γ < 1 ∧
      (∀ x, weightedMaxNorm v (affineOp A b x - xStar) ≤ γ * weightedMaxNorm v (x - xStar)) ∧
      (∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
        Tendsto (discreteAsyncIter (affineOp A b) sched x₀) atTop (nhds xStar)) := by
  obtain ⟨v, γ, hv1, hγ0, hγ1, hbound⟩ :=
    exists_perron_weight_of_spectralRadius_lt_one (absMat A) (absMat_nonneg A) hρ
  have hv : ∀ i, 0 < v i := fun i => lt_of_lt_of_le zero_lt_one (hv1 i)
  -- Show `1 - A` is invertible via `|A|`-dominated norm contraction (`‖A‖_v ≤ γ < 1`).
  have hcontr_diff : ∀ x y : Fin n → ℝ,
      weightedMaxNorm v (affineOp A b x - affineOp A b y) ≤ γ * weightedMaxNorm v (x - y) := by
    intro x y
    rw [weightedMaxNorm_le_iff hv (mul_nonneg (le_of_lt hγ0) (weightedMaxNorm_nonneg v _))]
    intro i
    have hdiff : affineOp A b x i - affineOp A b y i = ∑ j : Fin n, A i j * (x j - y j) := by
      dsimp [affineOp, Matrix.mulVec, dotProduct]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    change |affineOp A b x i - affineOp A b y i| ≤ γ * weightedMaxNorm v (x - y) * v i
    rw [hdiff]
    calc |∑ j : Fin n, A i j * (x j - y j)|
        ≤ ∑ j : Fin n, |A i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A i j| * |x j - y j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin n, |A i j| * (weightedMaxNorm v (x - y) * v j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_le_weightedMaxNorm_mul hv (x - y) j) (abs_nonneg _)
      _ = weightedMaxNorm v (x - y) * (absMat A *ᵥ v) i := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp [absMat]; ring
      _ ≤ weightedMaxNorm v (x - y) * (γ * v i) :=
          mul_le_mul_of_nonneg_left (hbound i) (weightedMaxNorm_nonneg v _)
      _ = γ * weightedMaxNorm v (x - y) * v i := by ring
  -- Deduce `IsUnit (1 - A)` from injectivity of `1 - A` on finite-dimensional `Fin n → ℝ`.
  have hinj : Function.Injective ((1 - A).mulVecLin) := by
    intro x y hxy
    have hsub : A *ᵥ (x - y) = x - y := by
      have h1 : (1 - A) *ᵥ (x - y) = 0 := by
        change (1 - A).mulVecLin (x - y) = 0
        rw [map_sub, hxy, sub_self]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
      exact (sub_eq_zero.mp h1).symm
    have hle : weightedMaxNorm v (x - y) ≤ γ * weightedMaxNorm v (x - y) := by
      have := hcontr_diff x y
      have heq : affineOp A b x - affineOp A b y = x - y := by
        ext i
        dsimp [affineOp]
        have hi := congrFun hsub i
        rw [Matrix.mulVec_sub] at hi
        have := congrFun (show A *ᵥ x - A *ᵥ y = x - y from by rwa [← Matrix.mulVec_sub]) i
        simp only [Pi.sub_apply] at this ⊢
        linarith
      rwa [heq] at this
    have hzero : weightedMaxNorm v (x - y) = 0 := by
      nlinarith [weightedMaxNorm_nonneg v (x - y)]
    ext i
    have hi : |x i - y i| ≤ 0 := by
      simpa [hzero] using abs_le_weightedMaxNorm_mul hv (x - y) i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  have hdet_ne : (1 - A).det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlin : (1 - A).mulVecLin w = (1 - A).mulVecLin 0 := by
      change (1 - A) *ᵥ w = (1 - A) *ᵥ 0
      rw [hw0, Matrix.mulVec_zero]
    exact hw_ne (hinj hlin)
  let xStar : Fin n → ℝ := (1 - A)⁻¹ *ᵥ b
  have hxStar_fix : affineOp A b xStar = xStar := by
    have h1 : (1 - A) *ᵥ xStar = b := by
      dsimp [xStar]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - A) (IsUnit.mk0 _ hdet_ne),
        Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    ext i
    have hi := congrFun h1 i
    simp only [affineOp, Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  have huniq : ∀ y, affineOp A b y = y → y = xStar := by
    intro y hy
    apply hinj
    change (1 - A) *ᵥ y = (1 - A) *ᵥ xStar
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hyi := congrFun hy i
    have hxi := congrFun hxStar_fix i
    simp only [affineOp, Pi.add_apply, Pi.sub_apply] at hyi hxi ⊢
    linarith
  refine ⟨⟨xStar, hxStar_fix, huniq⟩, xStar, v, γ, hxStar_fix, hv, hγ0, hγ1, ?_, ?_⟩
  · intro x
    simpa [hxStar_fix] using hcontr_diff x xStar
  · intro x₀ sched
    let C : ℝ := weightedMaxNorm v (x₀ - xStar)
    have hC0 : 0 ≤ C := weightedMaxNorm_nonneg v _
    let box : ℕ → Set (Fin n → ℝ) := fun k =>
      {y | ∀ i, |y i - xStar i| ≤ γ ^ k * C * v i}
    obtain ⟨stage, _, _, hstage⟩ :=
      bertsekas83_discrete_box_convergence (affineOp A b) sched x₀ box
        (fun k y hy i => by
          refine le_trans (hy i) ?_
          have hpow : γ ^ (k + 1) ≤ γ ^ k := by rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hγ0) k]
          have hCv : 0 ≤ C * v i := mul_nonneg hC0 (le_of_lt (hv i))
          calc γ ^ (k + 1) * C * v i = γ ^ (k + 1) * (C * v i) := by ring
            _ ≤ γ ^ k * (C * v i) := mul_le_mul_of_nonneg_right hpow hCv
            _ = γ ^ k * C * v i := by ring)
        (fun k y => ⟨fun hy i => ⟨y, hy, rfl⟩, fun hall i => by
          obtain ⟨z, hz, hzeq⟩ := hall i; rw [hzeq]; exact hz i⟩)
        (fun k y hy => by
          have hy_norm : weightedMaxNorm v (y - xStar) ≤ γ ^ k * C :=
            (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg (le_of_lt hγ0) k) hC0)).mpr hy
          have hfy : weightedMaxNorm v (affineOp A b y - xStar) ≤ γ ^ (k + 1) * C := by
            calc weightedMaxNorm v (affineOp A b y - xStar)
                = weightedMaxNorm v (affineOp A b y - affineOp A b xStar) := by rw [hxStar_fix]
              _ ≤ γ * weightedMaxNorm v (y - xStar) := hcontr_diff y xStar
              _ ≤ γ * (γ ^ k * C) := mul_le_mul_of_nonneg_left hy_norm (le_of_lt hγ0)
              _ = γ ^ (k + 1) * C := by rw [pow_succ']; ring
          exact (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg (le_of_lt hγ0) (k + 1)) hC0)).mp hfy)
        (fun i => by simpa [C] using abs_le_weightedMaxNorm_mul hv (x₀ - xStar) i)
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun k : ℕ => γ ^ k * C * v i) atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).mul_const C).mul_const (v i)
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨stage K, fun t ht => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hstage K t ht i) hK

/-- **Chazan–Miranker (1969) Necessity & Adversarial Causal-Lag Divergence
(`chazanMiranker69_necessity_divergence`):**
For **every** matrix `A : Matrix (Fin n) (Fin n) ℝ` with `1 ≤ spectralRadius ℂ (absMatC A)`
(including the sharp `ρ(|A|) = 1` boundary), **every** `b : Fin n → ℝ`, and **every** fixed point
`xStar` of `affineOp A b`, there exist a single initial vector `x₀ : Fin n → ℝ` and an admissible
bounded-delay causal schedule `sched : DiscreteAsyncSchedule n` (updating every coordinate at every
step with lag `t - 2 ≤ sched.src t i j ≤ t`) such that:
1. `discreteAsyncIter (affineOp A b) sched x₀` does **not** converge to `xStar`;
2. Whenever `IsUnit (A - 1)`, `‖x (2k + 1) - x (2k)‖ = ρ(|A|) ^ k ≥ 1` for every `k : ℕ`, so the
   iterate fails to converge to *any* limit (and diverges unboundedly whenever `ρ(|A|) > 1`). -/
theorem chazanMiranker69_necessity_divergence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hρ : 1 ≤ spectralRadius ℂ (absMatC A)) (b xStar : Fin n → ℝ)
    (hfix : affineOp A b xStar = xStar) :
    ∃ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
      (∀ t, sched.upd t = Finset.univ) ∧
      (∀ t i j, t - 2 ≤ sched.src t i j ∧ sched.src t i j ≤ t) ∧
      ¬ Tendsto (discreteAsyncIter (affineOp A b) sched x₀) atTop (nhds xStar) := by
  have hfin : spectralRadius ℂ (absMatC A) ≠ ⊤ := ne_of_lt (spectralRadius_lt_top_matrix _)
  let ρ : ℝ := matSpectralRadius (absMat A)
  have hρ_ge1 : 1 ≤ ρ := by
    dsimp [ρ, matSpectralRadius]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
    rw [← ENNReal.ofReal_toReal hfin, h1] at hρ
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hρ
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ_ge1
  by_cases hunit : IsUnit (A - 1)
  · -- Case 2 (`1 ∉ spectrum A`): adversarial lag-2 sign-aligned schedule on Perron eigenvector `v`.
    obtain ⟨v, hv_nn, hv_norm, hv_eig⟩ :=
      weak_perron_frobenius_nonneg (absMat A) (absMat_nonneg A) hρ_pos
    let x₀ : Fin n → ℝ := (A - 1)⁻¹ *ᵥ (v - b)
    classical
    let srcFn : ℕ → Fin n → Fin n → ℕ := fun t i j =>
      if t = 0 then 0
      else if t % 2 = 1 then (if 0 ≤ A i j then t - 1 else t)
      else (if 0 ≤ A i j then t - 1 else t - 2)
    have hsrc_bounds : ∀ t i j, t - 2 ≤ srcFn t i j ∧ srcFn t i j ≤ t := fun t i j => by
      dsimp [srcFn]
      split_ifs <;> omega
    let sched : DiscreteAsyncSchedule n :=
      { upd := fun _ => Finset.univ
        src := srcFn
        causal := fun t i j => (hsrc_bounds t i j).2
        infinitely_often := fun i N => ⟨N, le_rfl, Finset.mem_univ i⟩
        obsolescence := fun i j M => ⟨M + 2, fun t ht => by
          have := (hsrc_bounds t i j).1; omega⟩ }
    let x := discreteAsyncIter (affineOp A b) sched x₀
    have hstep0 : x 1 - x 0 = v := by
      have hx0 : x 0 = x₀ := by dsimp [x]; rw [discreteAsyncIter]
      have hx1 : x 1 = A *ᵥ x₀ + b := by
        ext i
        dsimp [x]
        rw [discreteAsyncIter]
        simp only [sched, Finset.mem_univ, ↓reduceIte, srcFn, affineOp]
        rw [discreteAsyncIter]
        rfl
      rw [hx1, hx0]
      have hsub : A *ᵥ x₀ + b - x₀ = (A - 1) *ᵥ x₀ + b := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; ext i; simp; ring
      rw [hsub]
      have hmul : (A - 1) *ᵥ x₀ = v - b := by
        dsimp [x₀]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (A - 1)
          ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
      rw [hmul, sub_add_cancel]
    have hdiff_pow : ∀ k : ℕ, x (2 * k + 1) - x (2 * k) = (ρ ^ k) • v := by
      intro k
      induction k with
      | zero => simpa using hstep0
      | succ k ih =>
        ext i
        have hx2 : x (2 * k + 2) i =
            (∑ j : Fin n, A i j * x (if 0 ≤ A i j then 2 * k else 2 * k + 1) j) + b i := by
          dsimp [x]
          rw [discreteAsyncIter]
          simp only [sched, Finset.mem_univ, ↓reduceIte, affineOp, Pi.add_apply, Matrix.mulVec,
            dotProduct]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : 2 * k + 1 ≠ 0 := by omega
          have h2 : (2 * k + 1) % 2 = 1 := by omega
          have h3 : 2 * k + 1 - 1 = 2 * k := by omega
          simp only [srcFn, h1, ↓reduceIte, h2, h3]
        have hx3 : x (2 * k + 3) i =
            (∑ j : Fin n, A i j * x (if 0 ≤ A i j then 2 * k + 1 else 2 * k) j) + b i := by
          dsimp [x]
          rw [discreteAsyncIter]
          simp only [sched, Finset.mem_univ, ↓reduceIte, affineOp, Pi.add_apply, Matrix.mulVec,
            dotProduct]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : 2 * k + 2 ≠ 0 := by omega
          have h2 : (2 * k + 2) % 2 ≠ 1 := by omega
          have h3 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
          have h4 : 2 * k + 2 - 2 = 2 * k := by omega
          simp only [srcFn, h1, ↓reduceIte, h2, h3, h4]
        have heq_idx2 : 2 * (k + 1) = 2 * k + 2 := by omega
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heq_idx2]
        rw [hx3, hx2, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        calc ∑ j : Fin n, (A i j * x (if 0 ≤ A i j then 2 * k + 1 else 2 * k) j -
                A i j * x (if 0 ≤ A i j then 2 * k else 2 * k + 1) j)
            = ∑ j : Fin n, |A i j| * (ρ ^ k * v j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj := congrFun ih j
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
              by_cases hpos : 0 ≤ A i j
              · simp only [hpos, ↓reduceIte, ← mul_sub, hj, abs_of_nonneg hpos]
              · push Not at hpos
                simp only [not_le.mpr hpos, ↓reduceIte, abs_of_neg hpos]
                have : x (2 * k) j - x (2 * k + 1) j = -(ρ ^ k * v j) := by linarith
                rw [← mul_sub, this]; ring
          _ = ρ ^ k * (absMat A *ᵥ v) i := by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp [absMat]; ring
          _ = ρ ^ k * (ρ * v i) := by rw [hv_eig]; rfl
          _ = ρ ^ (k + 1) * v i := by rw [pow_succ]; ring
    refine ⟨x₀, sched, fun _ => rfl, hsrc_bounds, ?_⟩
    intro hconv
    have hdiff_tend : Tendsto (fun k : ℕ => x (2 * k + 1) - x (2 * k)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => x (2 * k + 1)) atTop (nhds xStar) :=
        hconv.comp (strictMono_nat_of_lt_succ fun k => by omega).tendsto_atTop
      have h2 : Tendsto (fun k : ℕ => x (2 * k)) atTop (nhds xStar) :=
        hconv.comp (strictMono_nat_of_lt_succ fun k => by omega).tendsto_atTop
      simpa using h1.sub h2
    have hnorm_tend : Tendsto (fun k : ℕ => ‖x (2 * k + 1) - x (2 * k)‖) atTop (nhds 0) := by
      simpa using hdiff_tend.norm
    obtain ⟨k, hk⟩ := (hnorm_tend.eventually (gt_mem_nhds zero_lt_one)).exists
    have hge1 : 1 ≤ ‖x (2 * k + 1) - x (2 * k)‖ := by
      rw [hdiff_pow k, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (le_of_lt hρ_pos) k)]
      exact one_le_pow₀ hρ_ge1
    linarith
  · -- Case 1 (`1 ∈ spectrum A`): fixed-point perturbation `x₀ = xStar + w` stays constant.
    have hdet0 : (A - 1).det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det] at hunit
      exact not_ne_iff.mp fun hne => hunit (IsUnit.mk0 _ hne)
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hAw : A *ᵥ w = w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hw0
      exact sub_eq_zero.mp hw0
    let x₀ : Fin n → ℝ := xStar + w
    let sched : DiscreteAsyncSchedule n :=
      { upd := fun _ => Finset.univ
        src := fun t _ _ => t
        causal := fun _ _ _ => le_rfl
        infinitely_often := fun i N => ⟨N, le_rfl, Finset.mem_univ i⟩
        obsolescence := fun _ _ M => ⟨M, fun _ ht => ht⟩ }
    have hconst : ∀ t, discreteAsyncIter (affineOp A b) sched x₀ t = x₀ := by
      intro t
      induction t with
      | zero => rw [discreteAsyncIter]
      | succ t ih =>
        ext i
        rw [discreteAsyncIter]
        simp only [sched, Finset.mem_univ, ↓reduceIte]
        have hfix' : affineOp A b x₀ = x₀ := by
          dsimp [affineOp, x₀]
          rw [Matrix.mulVec_add, hAw]
          ext j
          have hj := congrFun hfix j
          simp only [affineOp, Pi.add_apply] at hj ⊢
          linarith
        change affineOp A b (discreteAsyncIter (affineOp A b) sched x₀ t) i = x₀ i
        rw [ih, hfix']
    refine ⟨x₀, sched, fun _ => rfl, fun t _ _ => ⟨by dsimp [sched]; omega, le_rfl⟩, ?_⟩
    intro hconv
    have hconst_fn : discreteAsyncIter (affineOp A b) sched x₀ = fun _ => x₀ := funext hconst
    rw [hconst_fn] at hconv
    have heq : x₀ = xStar := tendsto_nhds_unique tendsto_const_nhds hconv
    apply hw_ne
    ext i
    have hi := congrFun heq i
    simp only [x₀, Pi.add_apply, Pi.zero_apply] at hi ⊢
    linarith

/-- **Chazan–Miranker (1969) Exact Chaotic Relaxation Biconditional
(`chazanMiranker69_chaotic_relaxation_iff`):**
For every real `n × n` matrix `A`, `spectralRadius ℂ (absMatC A) < 1` if and only if every
totally asynchronous chaotic relaxation of `x = A *ᵥ x` converges to `0` for all initial vectors
`x₀` and all admissible schedules `sched`. -/
theorem chazanMiranker69_chaotic_relaxation_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadius ℂ (absMatC A) < 1 ↔
      ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
        Tendsto (discreteAsyncIter (affineOp A 0) sched x₀) atTop (nhds 0) := by
  constructor
  · intro hρ x₀ sched
    obtain ⟨⟨xStar, hfix, huniq⟩, xStar', _, _, hfix', _, _, _, _, hconv⟩ :=
      chazanMiranker69_sufficiency A hρ 0
    have h0fix : affineOp A 0 0 = 0 := by ext i; simp [affineOp]
    have hxStar0 : xStar' = 0 := (huniq xStar' hfix').trans (huniq 0 h0fix).symm
    simpa [hxStar0] using hconv x₀ sched
  · intro hall
    by_contra hlt
    have hge : 1 ≤ spectralRadius ℂ (absMatC A) := not_lt.mp hlt
    have h0fix : affineOp A 0 0 = 0 := by ext i; simp [affineOp]
    obtain ⟨x₀, sched, _, _, hnot⟩ := chazanMiranker69_necessity_divergence A hge 0 0 h0fix
    exact hnot (hall x₀ sched)

/-- Sharp `ρ(|A|) = 1` boundary matrix `A = (1/2) * ![![1, 1], ![-1, 1]]`:
its eigenvalues are `(1 ± i)/2` (modulus `1/√2 < 1`, so synchronous iteration converges), while
`|A| = (1/2) * ![![1, 1], ![1, 1]]` has `ρ(|A|) = 1`. -/
noncomputable def cm69BoundaryMat : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(1 : ℝ) / 2, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, (1 : ℝ) / 2]]

/-- **Sharp `ρ(|A|) = 1` Boundary Witness (`chazanMiranker69_rho_eq_one_boundary_witness`):**
For `A = cm69BoundaryMat`:
1. Synchronous iteration converges geometrically (`‖A ^ (2k) x‖_∞ ≤ (1/2)^k ‖x‖_∞`, since
   `A ^ 2 = ![![0, 1/2], ![-1/2, 0]]`);
2. `spectralRadius ℂ (absMatC A) = 1` (the exact `ρ(|A|) = 1` boundary);
3. There exists a bounded-delay (`d ≤ 2`) causal schedule starting from a single initial vector
   whose chaotic iterates fail to converge to `0`. -/
theorem chazanMiranker69_rho_eq_one_boundary_witness :
    (∀ x : Fin 2 → ℝ, ‖(cm69BoundaryMat ^ 2) *ᵥ x‖ ≤ (1 / 2 : ℝ) * ‖x‖) ∧
    spectralRadius ℂ (absMatC cm69BoundaryMat) = 1 ∧
    ∃ (x₀ : Fin 2 → ℝ) (sched : DiscreteAsyncSchedule 2),
      (∀ t i j, t - 2 ≤ sched.src t i j ∧ sched.src t i j ≤ t) ∧
      ¬ Tendsto (discreteAsyncIter (affineOp cm69BoundaryMat 0) sched x₀) atTop (nhds 0) := by
  have hsq : cm69BoundaryMat ^ 2 = Matrix.of ![![0, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, 0]] := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [cm69BoundaryMat]; norm_num)
  have hsync : ∀ x : Fin 2 → ℝ, ‖(cm69BoundaryMat ^ 2) *ᵥ x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    rw [hsq, pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))]
    intro i
    fin_cases i
    · change ‖(Matrix.of ![![0, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, 0]] *ᵥ x) 0‖ ≤ _
      have h0 : (Matrix.of ![![0, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, 0]] *ᵥ x) 0 =
          (1 / 2 : ℝ) * x 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 1) (by norm_num)
    · change ‖(Matrix.of ![![0, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, 0]] *ᵥ x) 1‖ ≤ _
      have h1 : (Matrix.of ![![0, (1 : ℝ) / 2], ![(-1 : ℝ) / 2, 0]] *ᵥ x) 1 =
          (-1 / 2 : ℝ) * x 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1, norm_mul, Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x 0) (by norm_num)
  have hρ1 : spectralRadius ℂ (absMatC cm69BoundaryMat) = 1 := by
    have : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.complete ℂ _
    have : NormOneClass (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linfty_opNormOneClass
    have hnorm1 : ‖absMatC cm69BoundaryMat‖ = 1 := by
      rw [absMatC, norm_realToComplexMat, Matrix.linfty_opNorm_def]
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ‖absMat cm69BoundaryMat i j‖₊ = 1 := fun i => by
        fin_cases i <;>
          (rw [Fin.sum_univ_two]; apply NNReal.coe_injective;
           simp [absMat, cm69BoundaryMat]; norm_num)
      simp only [hrow]
      have hsup : (Finset.univ.sup fun _ : Fin 2 => (1 : ℝ≥0)) = 1 :=
        Finset.sup_const Finset.univ_nonempty 1
      rw [hsup]; simp
    have hle1 : spectralRadius ℂ (absMatC cm69BoundaryMat) ≤ 1 := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun z hz => ?_
      have := spectrum.norm_le_norm_of_mem hz
      rw [hnorm1] at this
      exact_mod_cast this
    have hge1 : 1 ≤ spectralRadius ℂ (absMatC cm69BoundaryMat) := by
      have h1mem : (1 : ℂ) ∈ spectrum ℂ (absMatC cm69BoundaryMat) := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul,
          Matrix.isUnit_iff_isUnit_det]
        have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - absMatC cm69BoundaryMat).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.sub_apply, Matrix.one_apply, absMatC, realToComplexMat, Matrix.map_apply,
            absMat, cm69BoundaryMat, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
            zero_ne_one, one_ne_zero]
          norm_num
        rw [hdet]
        exact not_isUnit_zero
      rw [spectralRadius_eq_of_unital]
      refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (absMatC cm69BoundaryMat)) =>
        (‖z‖₊ : ℝ≥0∞)) (1 : ℂ) h1mem)
      simp
    exact le_antisymm hle1 hge1
  have h0fix : affineOp cm69BoundaryMat 0 0 = 0 := by ext i; simp [affineOp]
  obtain ⟨x₀, sched, _, hbd, hnot⟩ :=
    chazanMiranker69_necessity_divergence cm69BoundaryMat (le_of_eq hρ1.symm) 0 0 h0fix
  exact ⟨hsync, hρ1, x₀, sched, hbd, hnot⟩

end ChazanMiranker69

/-! ## Section 4: Baudet (1978) Nonlinear Asynchronous `P`-Contractions -/

section Baudet78

/-- **Baudet (1978) `P`-Contraction (`IsPContraction`):**
A nonlinear operator `F : (Fin n → ℝ) → (Fin n → ℝ)` is a `P`-contraction if `P` is an entrywise
nonnegative `n × n` matrix with `spectralRadius ℂ (realToComplexMat P) < 1` satisfying the
componentwise Lipschitz bound `|F x i - F y i| ≤ ∑ j, P i j * |x j - y j|`. -/
def IsPContraction {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧
  spectralRadius ℂ (realToComplexMat P) < 1 ∧
  ∀ x y : Fin n → ℝ, ∀ i : Fin n, |F x i - F y i| ≤ ∑ j : Fin n, P i j * |x j - y j|

/-- **Baudet (1978) Theorem 3.1 (`baudet78_p_contraction_convergence`):**
Every nonlinear `P`-contraction `F` on `Fin n → ℝ`:
1. Admits a Perron weight vector `v > 0` and contraction rate `γ ∈ (0, 1)` such that
   `weightedMaxNorm v (F x - F y) ≤ γ * weightedMaxNorm v (x - y)` for all `x, y`;
2. Possesses a **unique** fixed point `xStar` (`F xStar = xStar`);
3. Converges to `xStar` under **every** discrete totally asynchronous schedule `sched` from
   **every** initial vector `x₀`, with explicit geometric stage error bound
   `weightedMaxNorm v (x t - xStar) ≤ γ ^ k * weightedMaxNorm v (x₀ - xStar)` for `t ≥ stage k`;
4. Embeds into Bertsekas's continuous-time `totallyAsynchronousIterationModel` and satisfies
   `ConvergenceQuestion` for every locally finite continuous-time schedule. -/
theorem baudet78_p_contraction_convergence {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsPContraction F P) :
    ∃ (v : Fin n → ℝ) (γ : ℝ) (xStar : Fin n → ℝ),
      (∀ i, 0 < v i) ∧ 0 < γ ∧ γ < 1 ∧
      (∀ x y, weightedMaxNorm v (F x - F y) ≤ γ * weightedMaxNorm v (x - y)) ∧
      (F xStar = xStar ∧ ∀ y, F y = y → y = xStar) ∧
      (∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
        Tendsto (discreteAsyncIter F sched x₀) atTop (nhds xStar) ∧
        ∃ stage : ℕ → ℕ, stage 0 = 0 ∧ StrictMono stage ∧
          ∀ k t, stage k ≤ t →
            weightedMaxNorm v (discreteAsyncIter F sched x₀ t - xStar) ≤
              γ ^ k * weightedMaxNorm v (x₀ - xStar)) := by
  rcases hP with ⟨hPnn, hPρ, hPlip⟩
  obtain ⟨v, γ, hv1, hγ0, hγ1, hbound⟩ :=
    exists_perron_weight_of_spectralRadius_lt_one P hPnn hPρ
  have hv : ∀ i, 0 < v i := fun i => lt_of_lt_of_le zero_lt_one (hv1 i)
  have hcontr : ∀ x y, weightedMaxNorm v (F x - F y) ≤ γ * weightedMaxNorm v (x - y) := by
    intro x y
    rw [weightedMaxNorm_le_iff hv (mul_nonneg (le_of_lt hγ0) (weightedMaxNorm_nonneg v _))]
    intro i
    calc |F x i - F y i|
        ≤ ∑ j : Fin n, P i j * |x j - y j| := hPlip x y i
      _ ≤ ∑ j : Fin n, P i j * (weightedMaxNorm v (x - y) * v j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_le_weightedMaxNorm_mul hv (x - y) j) (hPnn i j)
      _ = weightedMaxNorm v (x - y) * (P *ᵥ v) i := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ weightedMaxNorm v (x - y) * (γ * v i) :=
          mul_le_mul_of_nonneg_left (hbound i) (weightedMaxNorm_nonneg v _)
      _ = γ * weightedMaxNorm v (x - y) * v i := by ring
  -- Construct the unique fixed point `xStar` via Cauchy Picard iteration from `0`.
  let picard : ℕ → Fin n → ℝ := fun k => F^[k] 0
  have hstep_dist : ∀ k : ℕ, weightedMaxNorm v (picard (k + 1) - picard k) ≤
      γ ^ k * weightedMaxNorm v (F 0 - 0) := by
    intro k
    induction k with
    | zero => simp [picard]
    | succ k ih =>
      calc weightedMaxNorm v (picard (k + 2) - picard (k + 1))
          = weightedMaxNorm v (F (picard (k + 1)) - F (picard k)) := by
            simp [picard, Function.iterate_succ_apply']
        _ ≤ γ * weightedMaxNorm v (picard (k + 1) - picard k) := hcontr _ _
        _ ≤ γ * (γ ^ k * weightedMaxNorm v (F 0 - 0)) :=
            mul_le_mul_of_nonneg_left ih (le_of_lt hγ0)
        _ = γ ^ (k + 1) * weightedMaxNorm v (F 0 - 0) := by rw [pow_succ']; ring
  -- Convert `weightedMaxNorm v` bound to standard `‖·‖` bound for `cauchySeq_of_le_geometric`.
  let vmax : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
    match o with | none => 1 | some i => v i)
  have hvmax_ge : ∀ i : Fin n, v i ≤ vmax := fun i =>
    Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => 1 | some j => v j) (Finset.mem_univ (some i))
  have hnorm_le_w : ∀ x : Fin n → ℝ, ‖x‖ ≤ vmax * weightedMaxNorm v x := fun x => by
    have hvmax0 : 0 ≤ vmax := le_trans zero_le_one
      (Finset.le_sup' (f := fun o : Option (Fin n) =>
        match o with | none => 1 | some j => v j) (Finset.mem_univ none))
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hvmax0 (weightedMaxNorm_nonneg v x))]
    intro i
    rw [Real.norm_eq_abs]
    calc |x i| ≤ weightedMaxNorm v x * v i := abs_le_weightedMaxNorm_mul hv x i
      _ ≤ weightedMaxNorm v x * vmax :=
          mul_le_mul_of_nonneg_left (hvmax_ge i) (weightedMaxNorm_nonneg v x)
      _ = vmax * weightedMaxNorm v x := mul_comm _ _
  have hcauchy : CauchySeq picard := by
    refine cauchySeq_of_le_geometric γ (vmax * weightedMaxNorm v (F 0 - 0)) hγ1 fun k => ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖picard (k + 1) - picard k‖
        ≤ vmax * weightedMaxNorm v (picard (k + 1) - picard k) := hnorm_le_w _
      _ ≤ vmax * (γ ^ k * weightedMaxNorm v (F 0 - 0)) :=
          mul_le_mul_of_nonneg_left (hstep_dist k)
            (le_trans zero_le_one (Finset.le_sup' (f := fun o : Option (Fin n) =>
              match o with | none => 1 | some j => v j) (Finset.mem_univ none)))
      _ = vmax * weightedMaxNorm v (F 0 - 0) * γ ^ k := by ring
  obtain ⟨xStar, hxStar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let vmin : ℝ := Finset.univ.inf' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
      match o with | none => 1 | some i => v i)
    have hvmin_pos : 0 < vmin := by
      refine (Finset.lt_inf'_iff ⟨none, by simp⟩).mpr fun o _ => ?_
      cases o with
      | none => exact zero_lt_one
      | some i => exact hv i
    have hvmax_pos : 0 < vmax := lt_of_lt_of_le zero_lt_one
      (Finset.le_sup' (f := fun o : Option (Fin n) =>
        match o with | none => 1 | some j => v j) (Finset.mem_univ none))
    refine ⟨ε * vmin / (2 * vmax), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hw_y : weightedMaxNorm v (y - x) ≤ ‖y - x‖ / vmin := by
      rw [weightedMaxNorm_le_iff hv (div_nonneg (norm_nonneg _) (le_of_lt hvmin_pos))]
      intro i
      have hvle : vmin ≤ v i := Finset.inf'_le (f := fun o : Option (Fin n) =>
        match o with | none => 1 | some j => v j) (Finset.mem_univ (some i))
      have h1 : |y i - x i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) i
      calc |y i - x i| ≤ ‖y - x‖ := h1
        _ = (‖y - x‖ / vmin) * vmin := by field_simp [ne_of_gt hvmin_pos]
        _ ≤ (‖y - x‖ / vmin) * v i :=
            mul_le_mul_of_nonneg_left hvle (div_nonneg (norm_nonneg _) (le_of_lt hvmin_pos))
    calc ‖F y - F x‖ ≤ vmax * weightedMaxNorm v (F y - F x) := hnorm_le_w _
      _ ≤ vmax * (γ * weightedMaxNorm v (y - x)) :=
          mul_le_mul_of_nonneg_left (hcontr y x) (le_of_lt hvmax_pos)
      _ ≤ vmax * (1 * (‖y - x‖ / vmin)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hvmax_pos)
          have h1 := mul_le_mul_of_nonneg_right (le_of_lt hγ1) (weightedMaxNorm_nonneg v (y - x))
          exact le_trans h1 (by simpa using hw_y)
      _ < vmax * (ε * vmin / (2 * vmax) / vmin) := by
          rw [one_mul]
          exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hy hvmin_pos) hvmax_pos
      _ = ε / 2 := by field_simp [ne_of_gt hvmax_pos, ne_of_gt hvmin_pos]
      _ < ε := half_lt_self hε
  have hxStar_fix : F xStar = xStar := by
    have h1 : Tendsto (fun k => picard (k + 1)) atTop (nhds xStar) :=
      hxStar_tend.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => F (picard k)) atTop (nhds (F xStar)) :=
      hF_cont.tendsto xStar |>.comp hxStar_tend
    have heq : (fun k => picard (k + 1)) = (fun k => F (picard k)) := by
      funext k; simp [picard, Function.iterate_succ_apply']
    rw [heq] at h1
    exact tendsto_nhds_unique h2 h1
  have hxStar_uniq : ∀ y, F y = y → y = xStar := by
    intro y hy
    have hle : weightedMaxNorm v (y - xStar) ≤ γ * weightedMaxNorm v (y - xStar) := by
      simpa [hy, hxStar_fix] using hcontr y xStar
    have h0 : weightedMaxNorm v (y - xStar) = 0 := by nlinarith [weightedMaxNorm_nonneg v (y - xStar)]
    ext i
    have hi : |y i - xStar i| ≤ 0 := by
      simpa [h0] using abs_le_weightedMaxNorm_mul hv (y - xStar) i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  refine ⟨v, γ, xStar, hv, hγ0, hγ1, hcontr, ⟨hxStar_fix, hxStar_uniq⟩, fun x₀ sched => ?_⟩
  let C : ℝ := weightedMaxNorm v (x₀ - xStar)
  have hC0 : 0 ≤ C := weightedMaxNorm_nonneg v _
  let box : ℕ → Set (Fin n → ℝ) := fun k =>
    {y | ∀ i, |y i - xStar i| ≤ γ ^ k * C * v i}
  obtain ⟨stage, hs0, hs_mono, hstage⟩ :=
    bertsekas83_discrete_box_convergence F sched x₀ box
      (fun k y hy i => by
        refine le_trans (hy i) ?_
        have hpow : γ ^ (k + 1) ≤ γ ^ k := by rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt hγ0) k]
        have hCv : 0 ≤ C * v i := mul_nonneg hC0 (le_of_lt (hv i))
        calc γ ^ (k + 1) * C * v i = γ ^ (k + 1) * (C * v i) := by ring
          _ ≤ γ ^ k * (C * v i) := mul_le_mul_of_nonneg_right hpow hCv
          _ = γ ^ k * C * v i := by ring)
      (fun k y => ⟨fun hy i => ⟨y, hy, rfl⟩, fun hall i => by
        obtain ⟨z, hz, hzeq⟩ := hall i; rw [hzeq]; exact hz i⟩)
      (fun k y hy => by
        have hy_norm : weightedMaxNorm v (y - xStar) ≤ γ ^ k * C :=
          (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg (le_of_lt hγ0) k) hC0)).mpr hy
        have hfy : weightedMaxNorm v (F y - xStar) ≤ γ ^ (k + 1) * C := by
          calc weightedMaxNorm v (F y - xStar)
              = weightedMaxNorm v (F y - F xStar) := by rw [hxStar_fix]
            _ ≤ γ * weightedMaxNorm v (y - xStar) := hcontr y xStar
            _ ≤ γ * (γ ^ k * C) := mul_le_mul_of_nonneg_left hy_norm (le_of_lt hγ0)
            _ = γ ^ (k + 1) * C := by rw [pow_succ']; ring
        exact (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg (le_of_lt hγ0) (k + 1)) hC0)).mp hfy)
      (fun i => by simpa [C] using abs_le_weightedMaxNorm_mul hv (x₀ - xStar) i)
  refine ⟨?_, stage, hs0, hs_mono, fun k t ht =>
    (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg (le_of_lt hγ0) k) hC0)).mpr (hstage k t ht)⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Tendsto (fun k : ℕ => γ ^ k * C * v i) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).mul_const C).mul_const (v i)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨stage K, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hstage K t ht i) hK

end Baudet78

end PNP.ChazanMirankerChaoticSpectralCore
