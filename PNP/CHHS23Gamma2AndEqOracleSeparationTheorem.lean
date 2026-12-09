/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CHHS23FourierFourthMomentCore

/-!
# `γ₂` Factorization Norm Separation vs. `R^{10}`, `UP^{eq}`, and `IIP_t` (`CHHS '23`)

This module combines the CRT private/public-coin randomized protocols of
`CHHS23PointLineCRTProtocolCore` with the finite-field Fourier 4th-moment spectral-norm
bounds of `CHHS23FourierFourthMomentCore` to establish the main separations of Tsun-Ming
Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (*Separation of the Factorization Norm
and Randomized Communication Complexity*, *38th CCC*, LIPIcs Vol. 264, pp. 1:1–1:16, 2023,
`https://doi.org/10.4230/LIPIcs.CCC.2023.1`):

1. **SVD-Free Schur-Product Lower Bound & `γ₂` Algebra (`Section 1`):**
   - Proves `|frobInner A B| ≤ √(|m| * |n|) * gamma2Norm A * matOpNorm B` directly from
     `matOpNorm_hadamardProd_le_gamma2Norm` evaluated on uniform unit vectors (no SVD or trace
     norm), plus entry bound `|B a b| ≤ matOpNorm B`.
   - Proves full `gamma2Norm` algebra: nonnegativity, submatrix monotonicity, `0`/`1` unit-rank
     matrices, scaling, triangle inequality via AM–GM column balancing, Hadamard multiplicativity,
     and `nnz`-sum bounds.
2. **Protocol-to-`γ₂` Upper Bounds & Refined `3^d` `UP^{eq}` Bound (`Section 2`):**
   - Deterministic `c`-bit trees satisfy `γ₂(M) ≤ 2^c`.
   - Equality-oracle `d`-query trees satisfy `γ₂(M) ≤ 3^d` (using `γ₂(E) ≤ 1` and
     `γ₂(J - E) ≤ 2`), giving `γ₂(M) ≤ 2^m * 3^d` for `UP^{eq}` and `γ₂(IIP_2 m) ≤ 27` (`Remark 11`).
   - `HasBPPCost f c` gives approximate factorization norm `γ̃₂^{1/3}(M) ≤ 2^c`.
3. **Exponential `γ₂` Lower Bounds for `PLZp` & `PL` (`Theorem 4` & `Lemma 15`):**
   - `Theorem 4(i)`: `(γ₂(PLZp q p))^8 > q / 1024` for all primes `p` and `1 ≤ q ≤ p`, alongside
     `R^{10}(PLZp) ≤ O(log log p)` for `q^2 ≤ p`.
   - `Lemma 15` & `Theorem 4(ii)`: exact `nnz(PLZp - PL) = (q*(q+1)/2)^2 ≤ q^4` (`q^2 ≤ p`),
     yielding `(γ₂(PL) + q^3 / p)^8 > q / 1024`, and whenever `8 * q^3 ≤ p`,
     `(γ₂(PL))^8 > q / 65536` (`γ₂(PL) > (1/4) q^{1/8}`) via `(3/8)^8 < 1/1024`, alongside
     `R^{10}(PL) ≤ O(log log p)` for all `1 ≤ q ≤ p`.
4. **Main Separations & Resolved Open Problems (`Theorem 3`, `Corollaries 6–10`):**
   - `Theorem 3`: explicit `2^n × 2^n` Boolean matrix family `theorem3Family n` (defined via
     padded `PLZp` at Bertrand prime `p ∈ (2^{k-1}, 2^k]`, `k = ⌊(2n - 1) / 3⌋`, `q = ⌊√p⌋`)
     satisfying `(γ₂(M_n))^32 > 2^n` (`‖M_n‖_{γ_2} ≥ 2^{n/32}`) for all `n ≥ 133` (with sharp
     boundary check at `n = 132`) while `M_n ∈ CoRPcc` (`R^{10}(M_n) = O(log n)`).
   - `Corollaries 6–8`: `γ̃₂(M_n) ≤ poly(n)`, `D^{eq}(M_n) ≥ n / 64`, `UP^{eq}(M_n) ≥ n / 64`,
     resolving Linial–Shraibman (STOC '07) Q1, Pitassi–Shirley–Shraibman (ITCS '23) Q2 & Q3, and
     recovering Chattopadhyay–Lovett–Vinyals (CCC '19) `D^{eq}` vs. `R^{10}`.
   - `Corollary 10`: resolves Sherif's (2021) conjecture for `IIP_t` (`t ≥ 3`, `m = 2^n`), proving
     exponential `γ₂(IIP_t) ≥ Ω(2^{n/24})` (and `> 2^{n/32}` for `n ≥ 208`) alongside
     `R^{10}(IIP_t) ≤ O(t log n)`.
-/

set_option autoImplicit false

namespace PNP.CHHS23Gamma2AndEqOracleSeparationTheorem

open scoped BigOperators Matrix
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNorm_nonneg vecNorm_sq
  vecNorm_smul vecNormSq_smul matOpNorm matOpNorm_nonneg matOpNorm_le_of_bilinear
  abs_dotProduct_mulVec_le_matOpNorm matOpNorm_submatrix_le hadamardProd frobInner)
open PNP.HadamardSchurGamma2ApproxDegCore (colMaxNorm colMaxNorm_nonneg
  vecNorm_col_le_colMaxNorm vecNormSq_col_le_colMaxNorm_sq colMaxNorm_le_of_forall
  gamma2Norm exists_gamma2_factor gamma2Norm_le_of_factor matOpNorm_hadamardProd_le_gamma2Norm)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasCoRPCost HasBPPCost
  hasCoRP_to_hasBPP CommFamily PolylogCost InCoRPcc InBPPcc)
open PNP.CHHS23PointLineCRTProtocolCore (PLIdx plCoord plCoord_le one_le_plCoord plCoord_injective
  plPred plPred_eq_true_iff plZpPred plZpPred_iff_or_add_p boolMat IIPDom iipPred
  plToIIP3Alice plToIIP3Bob iip3ToIIP pl_embed_iip3 iip3_embed_iip_ge3 HasPrivCoRPCost
  hasPrivCoRPCost_to_hasCoRPCost crtPrimeBits crtPrimeBits_le pl_hasPrivCoRPCost
  plZp_hasPrivCoRPCost padBoolFn padBoolFn_hasPrivCoRPCost iip_hasPrivCoRPCost DetEqProtocol
  HasDeqCost HasUPeqCost hasDeqCost_to_hasUPeqCost iip2_deq_le_three finBoolToNat
  finBoolToNat_lt finBoolToNat_injective)
open PNP.CHHS23FourierFourthMomentCore (G IsNegClosed piMatReal piMatReal_symm piMatReal_idem
  embedQ embedQ_injective MReal MReal_entry_embed MReal_eq_zero_of_not_fst
  MReal_eq_zero_of_not_snd MSReal MSReal_eq_zero_of_not_fst MSReal_eq_zero_of_not_snd
  frobSq_MSReal exists_negClosed_S_opNorm_lt)

/-! ## Section 1: SVD-Free Schur-Product Lower Bound & `γ₂`-Norm Algebra -/

/-- Every entry `B a b` has absolute value at most `matOpNorm B`. -/
theorem abs_entry_le_matOpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (B : Matrix m n ℝ) (a : m) (b : n) :
    |B a b| ≤ matOpNorm B := by
  let u : m → ℝ := fun i => if i = a then 1 else 0
  let v : n → ℝ := fun j => if j = b then 1 else 0
  have hu : vecNormSq u = 1 := by simp [vecNormSq, u]
  have hv : vecNormSq v = 1 := by simp [vecNormSq, v]
  have hdot : u ⬝ᵥ (B *ᵥ v) = B a b := by
    simp [dotProduct, Matrix.mulVec, u, v]
  simpa [hdot] using abs_dotProduct_mulVec_le_matOpNorm B hu hv

/-- **SVD-Free Schur-Product Lower Bound:**
for any finite nonempty real matrices `A, B : Matrix m n ℝ`,
`|frobInner A B| ≤ Real.sqrt |m| * Real.sqrt |n| * gamma2Norm A * matOpNorm B`. -/
theorem abs_frobInner_le_gamma2Norm_mul_matOpNorm {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (A B : Matrix m n ℝ) :
    |frobInner A B| ≤
      Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) *
        gamma2Norm A * matOpNorm B := by
  have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsm_pos : 0 < Real.sqrt (Fintype.card m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsn_pos : 0 < Real.sqrt (Fintype.card n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let u : m → ℝ := fun _ => (Real.sqrt (Fintype.card m : ℝ))⁻¹
  let v : n → ℝ := fun _ => (Real.sqrt (Fintype.card n : ℝ))⁻¹
  have hu : vecNormSq u = 1 := by
    dsimp only [vecNormSq, u]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne']
  have hv : vecNormSq v = 1 := by
    dsimp only [vecNormSq, v]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hdot : u ⬝ᵥ (hadamardProd A B *ᵥ v) =
      (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ))⁻¹ * frobInner A B := by
    simp only [dotProduct, Matrix.mulVec, hadamardProd, frobInner, u, v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 := abs_dotProduct_mulVec_le_matOpNorm (hadamardProd A B) hu hv
  rw [hdot, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hsm_pos hsn_pos))] at h1
  have h2 := h1.trans (matOpNorm_hadamardProd_le_gamma2Norm A B)
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_pos hsm_pos hsn_pos).le
  have hsimp : (Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ)) *
      ((Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ))⁻¹ * |frobInner A B|) =
      |frobInner A B| := by
    field_simp [hsm_pos.ne', hsn_pos.ne']
  rw [hsimp] at hmul
  linarith [hmul]

/-- `0 ≤ gamma2Norm A` for every finite real matrix. -/
theorem gamma2Norm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ gamma2Norm A := by
  obtain ⟨k, X, Y, hXY⟩ := exists_gamma2_factor A
  have hne : ({ t : ℝ | ∃ (k' : ℕ) (X' : Matrix (Fin k') m ℝ) (Y' : Matrix (Fin k') n ℝ),
      X'ᵀ * Y' = A ∧ t = colMaxNorm X' * colMaxNorm Y' }).Nonempty :=
    ⟨colMaxNorm X * colMaxNorm Y, k, X, Y, hXY, rfl⟩
  refine le_csInf hne ?_
  rintro t ⟨_, X', Y', _, rfl⟩
  exact mul_nonneg (colMaxNorm_nonneg X') (colMaxNorm_nonneg Y')

/-- `gamma2Norm` of a submatrix is at most `gamma2Norm` of the ambient matrix. -/
theorem gamma2Norm_submatrix_le {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (A : Matrix m' n' ℝ) (f : m → m') (g : n → n') :
    gamma2Norm (A.submatrix f g) ≤ gamma2Norm A := by
  obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor A
  have hne : ({ t : ℝ | ∃ (k : ℕ) (X : Matrix (Fin k) m' ℝ) (Y : Matrix (Fin k) n' ℝ),
      Xᵀ * Y = A ∧ t = colMaxNorm X * colMaxNorm Y }).Nonempty :=
    ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩
  refine le_csInf hne ?_
  rintro t ⟨k, X, Y, hXY, rfl⟩
  let X' : Matrix (Fin k) m ℝ := fun a i => X a (f i)
  let Y' : Matrix (Fin k) n ℝ := fun a j => Y a (g j)
  have hXY' : X'ᵀ * Y' = A.submatrix f g := by
    ext i j
    dsimp only [Matrix.submatrix_apply]
    rw [Matrix.mul_apply, ← hXY, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    dsimp only [X', Y']
  have hcX : colMaxNorm X' ≤ colMaxNorm X := colMaxNorm_le_of_forall (colMaxNorm_nonneg X) fun i =>
    vecNorm_col_le_colMaxNorm X (f i)
  have hcY : colMaxNorm Y' ≤ colMaxNorm Y := colMaxNorm_le_of_forall (colMaxNorm_nonneg Y) fun j =>
    vecNorm_col_le_colMaxNorm Y (g j)
  calc gamma2Norm (A.submatrix f g)
      ≤ colMaxNorm X' * colMaxNorm Y' := gamma2Norm_le_of_factor X' Y' hXY'
    _ ≤ colMaxNorm X * colMaxNorm Y :=
        mul_le_mul hcX hcY (colMaxNorm_nonneg Y') (colMaxNorm_nonneg X)

/-- `gamma2Norm 0 = 0`. -/
@[simp] theorem gamma2Norm_zero {m n : Type*} [Fintype m] [Fintype n] :
    gamma2Norm (0 : Matrix m n ℝ) = 0 := by
  refine le_antisymm ?_ (gamma2Norm_nonneg _)
  let X : Matrix (Fin 0) m ℝ := fun i => Fin.elim0 i
  let Y : Matrix (Fin 0) n ℝ := fun i => Fin.elim0 i
  have hXY : Xᵀ * Y = (0 : Matrix m n ℝ) := by ext i j; simp [Matrix.mul_apply]
  have hX0 : colMaxNorm X ≤ 0 := colMaxNorm_le_of_forall le_rfl fun i => by
    simp [vecNorm, vecNormSq]
  have hY0 : colMaxNorm Y ≤ 0 := colMaxNorm_le_of_forall le_rfl fun j => by
    simp [vecNorm, vecNormSq]
  have hle := gamma2Norm_le_of_factor X Y hXY
  have hm0 : colMaxNorm X * colMaxNorm Y ≤ 0 := by
    have : colMaxNorm X * colMaxNorm Y ≤ 0 * 0 :=
      mul_le_mul hX0 hY0 (colMaxNorm_nonneg Y) le_rfl
    simpa using this
  exact hle.trans hm0

/-- Rank-1 all-ones matrix `J : Matrix m n ℝ` has `gamma2Norm J ≤ 1`. -/
theorem gamma2Norm_allOnes_le {m n : Type*} [Fintype m] [Fintype n] :
    gamma2Norm (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix m n ℝ) ≤ 1 := by
  let X : Matrix (Fin 1) m ℝ := fun _ _ => 1
  let Y : Matrix (Fin 1) n ℝ := fun _ _ => 1
  have hXY : Xᵀ * Y = Matrix.of (fun _ _ => (1 : ℝ)) := by
    ext i j; rw [Matrix.mul_apply]; dsimp only [Matrix.transpose_apply]; simp [X, Y]
  have hcX : colMaxNorm X ≤ 1 := colMaxNorm_le_of_forall zero_le_one fun _ => by
    simp [vecNorm, vecNormSq, X]
  have hcY : colMaxNorm Y ≤ 1 := colMaxNorm_le_of_forall zero_le_one fun _ => by
    simp [vecNorm, vecNormSq, Y]
  calc gamma2Norm _ ≤ colMaxNorm X * colMaxNorm Y := gamma2Norm_le_of_factor X Y hXY
    _ ≤ 1 * 1 := mul_le_mul hcX hcY (colMaxNorm_nonneg Y) zero_le_one
    _ = 1 := one_mul 1

/-- Homogeneity: `gamma2Norm (c • A) ≤ |c| * gamma2Norm A`. -/
theorem gamma2Norm_smul_le {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    gamma2Norm (c • A) ≤ |c| * gamma2Norm A := by
  by_cases hc : c = 0
  · subst hc; simp
  have hcpos : 0 < |c| := abs_pos.mpr hc
  rw [mul_comm |c|, ← div_le_iff₀ hcpos]
  obtain ⟨k₀, X₀, Y₀, hXY₀⟩ := exists_gamma2_factor A
  refine le_csInf ⟨colMaxNorm X₀ * colMaxNorm Y₀, k₀, X₀, Y₀, hXY₀, rfl⟩ ?_
  rintro t ⟨k, X, Y, hXY, rfl⟩
  rw [div_le_iff₀ hcpos, mul_comm]
  have hXY' : (c • X)ᵀ * Y = c • A := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, hXY]
  have hcX : colMaxNorm (c • X) ≤ |c| * colMaxNorm X :=
    colMaxNorm_le_of_forall (mul_nonneg hcpos.le (colMaxNorm_nonneg X)) fun i => by
      have hvec : (fun a => (c • X) a i) = c • (fun a => X a i) := rfl
      rw [hvec, vecNorm_smul]
      exact mul_le_mul_of_nonneg_left (vecNorm_col_le_colMaxNorm X i) hcpos.le
  calc gamma2Norm (c • A) ≤ colMaxNorm (c • X) * colMaxNorm Y :=
        gamma2Norm_le_of_factor (c • X) Y hXY'
    _ ≤ (|c| * colMaxNorm X) * colMaxNorm Y :=
        mul_le_mul_of_nonneg_right hcX (colMaxNorm_nonneg Y)
    _ = |c| * (colMaxNorm X * colMaxNorm Y) := by ring

/-- Exact homogeneity: `gamma2Norm (c • A) = |c| * gamma2Norm A`. -/
theorem gamma2Norm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    gamma2Norm (c • A) = |c| * gamma2Norm A := by
  apply le_antisymm (gamma2Norm_smul_le c A)
  by_cases hc : c = 0
  · subst hc; simp
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hinv := gamma2Norm_smul_le c⁻¹ (c • A)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hcpos.le
  have hsimp : |c| * (|c|⁻¹ * gamma2Norm (c • A)) = gamma2Norm (c • A) := by
    field_simp [hcpos.ne']
  rw [hsimp] at hmul
  exact hmul

/-- Negation invariance: `gamma2Norm (-A) = gamma2Norm A`. -/
@[simp] theorem gamma2Norm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    gamma2Norm (-A) = gamma2Norm A := by
  simpa using gamma2Norm_smul (-1 : ℝ) A

/-- Triangle inequality for `gamma2Norm` via AM–GM column balancing:
`gamma2Norm (A + B) ≤ gamma2Norm A + gamma2Norm B`. -/
theorem gamma2Norm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    gamma2Norm (A + B) ≤ gamma2Norm A + gamma2Norm B := by
  have hstep : ∀ {k₁ k₂ : ℕ} (X₁ : Matrix (Fin k₁) m ℝ) (Y₁ : Matrix (Fin k₁) n ℝ)
      (X₂ : Matrix (Fin k₂) m ℝ) (Y₂ : Matrix (Fin k₂) n ℝ),
      X₁ᵀ * Y₁ = A → X₂ᵀ * Y₂ = B →
      gamma2Norm (A + B) ≤ colMaxNorm X₁ * colMaxNorm Y₁ + colMaxNorm X₂ * colMaxNorm Y₂ := by
    intro k₁ k₂ X₁ Y₁ X₂ Y₂ hXY₁ hXY₂
    -- Handle zero factorizations cleanly: if `colMaxNorm X₁ = 0` or `colMaxNorm Y₁ = 0`, `A = 0`.
    have hzero_factor : ∀ {k : ℕ} (X : Matrix (Fin k) m ℝ) (Y : Matrix (Fin k) n ℝ)
        (M : Matrix m n ℝ), Xᵀ * Y = M → (colMaxNorm X = 0 ∨ colMaxNorm Y = 0) → M = 0 := by
      intro k X Y M hXY h0
      ext i j
      rw [← hXY, Matrix.mul_apply, Matrix.zero_apply]
      rcases h0 with hX0 | hY0
      · have hv := vecNormSq_col_le_colMaxNorm_sq X i
        rw [hX0, zero_pow two_ne_zero] at hv
        have hsq0 : vecNormSq (fun a => X a i) = 0 :=
          le_antisymm hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hcol0 : ∀ a, X a i = 0 := fun a =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
            hsq0 a (Finset.mem_univ a))
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hcol0 a]
      · have hv := vecNormSq_col_le_colMaxNorm_sq Y j
        rw [hY0, zero_pow two_ne_zero] at hv
        have hsq0 : vecNormSq (fun a => Y a j) = 0 :=
          le_antisymm hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hcol0 : ∀ a, Y a j = 0 := fun a =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
            hsq0 a (Finset.mem_univ a))
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hcol0 a]
    by_cases hA0 : colMaxNorm X₁ = 0 ∨ colMaxNorm Y₁ = 0
    · have hA : A = 0 := hzero_factor X₁ Y₁ A hXY₁ hA0
      rw [hA, zero_add]
      have hc0 : colMaxNorm X₁ * colMaxNorm Y₁ = 0 := by
        rcases hA0 with h | h <;> simp [h]
      rw [hc0, zero_add]
      exact gamma2Norm_le_of_factor X₂ Y₂ hXY₂
    by_cases hB0 : colMaxNorm X₂ = 0 ∨ colMaxNorm Y₂ = 0
    · have hB : B = 0 := hzero_factor X₂ Y₂ B hXY₂ hB0
      rw [hB, add_zero]
      have hc0 : colMaxNorm X₂ * colMaxNorm Y₂ = 0 := by
        rcases hB0 with h | h <;> simp [h]
      rw [hc0, add_zero]
      exact gamma2Norm_le_of_factor X₁ Y₁ hXY₁
    push Not at hA0 hB0
    have hc1 : 0 < colMaxNorm X₁ := lt_of_le_of_ne (colMaxNorm_nonneg X₁) (Ne.symm hA0.1)
    have hd1 : 0 < colMaxNorm Y₁ := lt_of_le_of_ne (colMaxNorm_nonneg Y₁) (Ne.symm hA0.2)
    have hc2 : 0 < colMaxNorm X₂ := lt_of_le_of_ne (colMaxNorm_nonneg X₂) (Ne.symm hB0.1)
    have hd2 : 0 < colMaxNorm Y₂ := lt_of_le_of_ne (colMaxNorm_nonneg Y₂) (Ne.symm hB0.2)
    let α₁ : ℝ := Real.sqrt (colMaxNorm Y₁ / colMaxNorm X₁)
    let β₁ : ℝ := Real.sqrt (colMaxNorm X₁ / colMaxNorm Y₁)
    let α₂ : ℝ := Real.sqrt (colMaxNorm Y₂ / colMaxNorm X₂)
    let β₂ : ℝ := Real.sqrt (colMaxNorm X₂ / colMaxNorm Y₂)
    have hαβ₁ : α₁ * β₁ = 1 := by
      dsimp only [α₁, β₁]
      rw [← Real.sqrt_mul (div_nonneg hd1.le hc1.le)]
      have hdiv : colMaxNorm Y₁ / colMaxNorm X₁ * (colMaxNorm X₁ / colMaxNorm Y₁) = 1 := by
        field_simp [hc1.ne', hd1.ne']
      rw [hdiv, Real.sqrt_one]
    have hαβ₂ : α₂ * β₂ = 1 := by
      dsimp only [α₂, β₂]
      rw [← Real.sqrt_mul (div_nonneg hd2.le hc2.le)]
      have hdiv : colMaxNorm Y₂ / colMaxNorm X₂ * (colMaxNorm X₂ / colMaxNorm Y₂) = 1 := by
        field_simp [hc2.ne', hd2.ne']
      rw [hdiv, Real.sqrt_one]
    let X : Matrix (Fin (k₁ + k₂)) m ℝ := fun a i =>
      match finSumFinEquiv.symm a with
      | Sum.inl a₁ => α₁ * X₁ a₁ i
      | Sum.inr a₂ => α₂ * X₂ a₂ i
    let Y : Matrix (Fin (k₁ + k₂)) n ℝ := fun a j =>
      match finSumFinEquiv.symm a with
      | Sum.inl a₁ => β₁ * Y₁ a₁ j
      | Sum.inr a₂ => β₂ * Y₂ a₂ j
    have hXY : Xᵀ * Y = A + B := by
      ext i j
      rw [Matrix.mul_apply, Matrix.add_apply, ← hXY₁, ← hXY₂, Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [Matrix.transpose_apply]
      dsimp only [X, Y]
      calc (∑ a : Fin (k₁ + k₂),
              (match finSumFinEquiv.symm a with
              | Sum.inl a₁ => α₁ * X₁ a₁ i
              | Sum.inr a₂ => α₂ * X₂ a₂ i) *
              (match finSumFinEquiv.symm a with
              | Sum.inl a₁ => β₁ * Y₁ a₁ j
              | Sum.inr a₂ => β₂ * Y₂ a₂ j))
          = ∑ s : Fin k₁ ⊕ Fin k₂,
              (match s with | Sum.inl a₁ => α₁ * X₁ a₁ i | Sum.inr a₂ => α₂ * X₂ a₂ i) *
              (match s with | Sum.inl a₁ => β₁ * Y₁ a₁ j | Sum.inr a₂ => β₂ * Y₂ a₂ j) :=
            Equiv.sum_comp finSumFinEquiv.symm
              (fun s : Fin k₁ ⊕ Fin k₂ =>
                (match s with | Sum.inl a₁ => α₁ * X₁ a₁ i | Sum.inr a₂ => α₂ * X₂ a₂ i) *
                (match s with | Sum.inl a₁ => β₁ * Y₁ a₁ j | Sum.inr a₂ => β₂ * Y₂ a₂ j))
        _ = (∑ a₁ : Fin k₁, (α₁ * X₁ a₁ i) * (β₁ * Y₁ a₁ j)) +
            (∑ a₂ : Fin k₂, (α₂ * X₂ a₂ i) * (β₂ * Y₂ a₂ j)) :=
            Fintype.sum_sum_type _
        _ = (∑ a₁ : Fin k₁, X₁ a₁ i * Y₁ a₁ j) + (∑ a₂ : Fin k₂, X₂ a₂ i * Y₂ a₂ j) := by
            congr 1
            · refine Finset.sum_congr rfl fun a₁ _ => ?_
              calc (α₁ * X₁ a₁ i) * (β₁ * Y₁ a₁ j)
                  = (α₁ * β₁) * (X₁ a₁ i * Y₁ a₁ j) := by ring
                _ = X₁ a₁ i * Y₁ a₁ j := by rw [hαβ₁, one_mul]
            · refine Finset.sum_congr rfl fun a₂ _ => ?_
              calc (α₂ * X₂ a₂ i) * (β₂ * Y₂ a₂ j)
                  = (α₂ * β₂) * (X₂ a₂ i * Y₂ a₂ j) := by ring
                _ = X₂ a₂ i * Y₂ a₂ j := by rw [hαβ₂, one_mul]
    let T : ℝ := colMaxNorm X₁ * colMaxNorm Y₁ + colMaxNorm X₂ * colMaxNorm Y₂
    have hT_nn : 0 ≤ T := by positivity
    have hcolX : colMaxNorm X ≤ Real.sqrt T := by
      refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun i => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [vecNorm_sq]
      dsimp only [vecNormSq]
      dsimp only [X]
      calc (∑ a : Fin (k₁ + k₂),
              (match finSumFinEquiv.symm a with
              | Sum.inl a₁ => α₁ * X₁ a₁ i
              | Sum.inr a₂ => α₂ * X₂ a₂ i) ^ 2)
          = ∑ s : Fin k₁ ⊕ Fin k₂,
              (match s with | Sum.inl a₁ => α₁ * X₁ a₁ i | Sum.inr a₂ => α₂ * X₂ a₂ i) ^ 2 :=
            Equiv.sum_comp finSumFinEquiv.symm
              (fun s : Fin k₁ ⊕ Fin k₂ =>
                (match s with
                | Sum.inl a₁ => α₁ * X₁ a₁ i
                | Sum.inr a₂ => α₂ * X₂ a₂ i) ^ 2)
        _ = (∑ a₁ : Fin k₁, (α₁ * X₁ a₁ i) ^ 2) +
            (∑ a₂ : Fin k₂, (α₂ * X₂ a₂ i) ^ 2) := Fintype.sum_sum_type _
        _ ≤ colMaxNorm X₁ * colMaxNorm Y₁ + colMaxNorm X₂ * colMaxNorm Y₂ := by
            refine add_le_add ?_ ?_
            · calc (∑ a₁ : Fin k₁, (α₁ * X₁ a₁ i) ^ 2)
                  = α₁ ^ 2 * vecNormSq (fun a₁ => X₁ a₁ i) := by
                    simp [vecNormSq, mul_pow, Finset.mul_sum]
                _ ≤ α₁ ^ 2 * colMaxNorm X₁ ^ 2 :=
                    mul_le_mul_of_nonneg_left (vecNormSq_col_le_colMaxNorm_sq X₁ i) (sq_nonneg _)
                _ = colMaxNorm X₁ * colMaxNorm Y₁ := by
                    dsimp only [α₁]
                    rw [Real.sq_sqrt (div_nonneg hd1.le hc1.le)]
                    field_simp [hc1.ne']
            · calc (∑ a₂ : Fin k₂, (α₂ * X₂ a₂ i) ^ 2)
                  = α₂ ^ 2 * vecNormSq (fun a₂ => X₂ a₂ i) := by
                    simp [vecNormSq, mul_pow, Finset.mul_sum]
                _ ≤ α₂ ^ 2 * colMaxNorm X₂ ^ 2 :=
                    mul_le_mul_of_nonneg_left (vecNormSq_col_le_colMaxNorm_sq X₂ i) (sq_nonneg _)
                _ = colMaxNorm X₂ * colMaxNorm Y₂ := by
                    dsimp only [α₂]
                    rw [Real.sq_sqrt (div_nonneg hd2.le hc2.le)]
                    field_simp [hc2.ne']
    have hcolY : colMaxNorm Y ≤ Real.sqrt T := by
      refine colMaxNorm_le_of_forall (Real.sqrt_nonneg _) fun j => ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [vecNorm_sq]
      dsimp only [vecNormSq]
      dsimp only [Y]
      calc (∑ a : Fin (k₁ + k₂),
              (match finSumFinEquiv.symm a with
              | Sum.inl a₁ => β₁ * Y₁ a₁ j
              | Sum.inr a₂ => β₂ * Y₂ a₂ j) ^ 2)
          = ∑ s : Fin k₁ ⊕ Fin k₂,
              (match s with | Sum.inl a₁ => β₁ * Y₁ a₁ j | Sum.inr a₂ => β₂ * Y₂ a₂ j) ^ 2 :=
            Equiv.sum_comp finSumFinEquiv.symm
              (fun s : Fin k₁ ⊕ Fin k₂ =>
                (match s with
                | Sum.inl a₁ => β₁ * Y₁ a₁ j
                | Sum.inr a₂ => β₂ * Y₂ a₂ j) ^ 2)
        _ = (∑ a₁ : Fin k₁, (β₁ * Y₁ a₁ j) ^ 2) +
            (∑ a₂ : Fin k₂, (β₂ * Y₂ a₂ j) ^ 2) := Fintype.sum_sum_type _
        _ ≤ colMaxNorm X₁ * colMaxNorm Y₁ + colMaxNorm X₂ * colMaxNorm Y₂ := by
            refine add_le_add ?_ ?_
            · calc (∑ a₁ : Fin k₁, (β₁ * Y₁ a₁ j) ^ 2)
                  = β₁ ^ 2 * vecNormSq (fun a₁ => Y₁ a₁ j) := by
                    simp [vecNormSq, mul_pow, Finset.mul_sum]
                _ ≤ β₁ ^ 2 * colMaxNorm Y₁ ^ 2 :=
                    mul_le_mul_of_nonneg_left (vecNormSq_col_le_colMaxNorm_sq Y₁ j) (sq_nonneg _)
                _ = colMaxNorm X₁ * colMaxNorm Y₁ := by
                    dsimp only [β₁]
                    rw [Real.sq_sqrt (div_nonneg hc1.le hd1.le)]
                    field_simp [hd1.ne']
            · calc (∑ a₂ : Fin k₂, (β₂ * Y₂ a₂ j) ^ 2)
                  = β₂ ^ 2 * vecNormSq (fun a₂ => Y₂ a₂ j) := by
                    simp [vecNormSq, mul_pow, Finset.mul_sum]
                _ ≤ β₂ ^ 2 * colMaxNorm Y₂ ^ 2 :=
                    mul_le_mul_of_nonneg_left (vecNormSq_col_le_colMaxNorm_sq Y₂ j) (sq_nonneg _)
                _ = colMaxNorm X₂ * colMaxNorm Y₂ := by
                    dsimp only [β₂]
                    rw [Real.sq_sqrt (div_nonneg hc2.le hd2.le)]
                    field_simp [hd2.ne']
    calc gamma2Norm (A + B)
        ≤ colMaxNorm X * colMaxNorm Y := gamma2Norm_le_of_factor X Y hXY
      _ ≤ Real.sqrt T * Real.sqrt T :=
          mul_le_mul hcolX hcolY (colMaxNorm_nonneg Y) (Real.sqrt_nonneg _)
      _ = T := Real.mul_self_sqrt hT_nn
  obtain ⟨k₁, X₁, Y₁, hXY₁⟩ := exists_gamma2_factor A
  obtain ⟨k₂, X₂, Y₂, hXY₂⟩ := exists_gamma2_factor B
  have h1 : ∀ (k₂' : ℕ) (X₂' : Matrix (Fin k₂') m ℝ) (Y₂' : Matrix (Fin k₂') n ℝ),
      X₂'ᵀ * Y₂' = B →
      gamma2Norm (A + B) - colMaxNorm X₂' * colMaxNorm Y₂' ≤ gamma2Norm A := by
    intro k₂' X₂' Y₂' hXY₂'
    refine le_csInf ⟨colMaxNorm X₁ * colMaxNorm Y₁, k₁, X₁, Y₁, hXY₁, rfl⟩ ?_
    rintro t ⟨k₁', X₁', Y₁', hXY₁', rfl⟩
    linarith [hstep X₁' Y₁' X₂' Y₂' hXY₁' hXY₂']
  have h2 : gamma2Norm (A + B) - gamma2Norm A ≤ gamma2Norm B := by
    refine le_csInf ⟨colMaxNorm X₂ * colMaxNorm Y₂, k₂, X₂, Y₂, hXY₂, rfl⟩ ?_
    rintro t ⟨k₂', X₂', Y₂', hXY₂', rfl⟩
    linarith [h1 k₂' X₂' Y₂' hXY₂']
  linarith

/-- Triangle inequality for finite sums of matrices: `gamma2Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, gamma2Norm (F i)`. -/
theorem gamma2Norm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] (s : Finset ι)
    (F : ι → Matrix m n ℝ) :
    gamma2Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, gamma2Norm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (gamma2Norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Difference bound: `gamma2Norm A ≤ gamma2Norm B + gamma2Norm (A - B)`. -/
theorem gamma2Norm_le_add_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    gamma2Norm A ≤ gamma2Norm B + gamma2Norm (A - B) := by
  have heq : A = B + (A - B) := (add_sub_cancel B A).symm
  conv_lhs => rw [heq]
  exact gamma2Norm_add_le B (A - B)

/-- Hadamard / Schur submultiplicativity: `gamma2Norm (hadamardProd A B) ≤ gamma2Norm A * gamma2Norm B`. -/
theorem gamma2Norm_hadamardProd_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    gamma2Norm (hadamardProd A B) ≤ gamma2Norm A * gamma2Norm B := by
  have hstep : ∀ {k₁ k₂ : ℕ} (X₁ : Matrix (Fin k₁) m ℝ) (Y₁ : Matrix (Fin k₁) n ℝ)
      (X₂ : Matrix (Fin k₂) m ℝ) (Y₂ : Matrix (Fin k₂) n ℝ),
      X₁ᵀ * Y₁ = A → X₂ᵀ * Y₂ = B →
      gamma2Norm (hadamardProd A B) ≤
        (colMaxNorm X₁ * colMaxNorm Y₁) * (colMaxNorm X₂ * colMaxNorm Y₂) := by
    intro k₁ k₂ X₁ Y₁ X₂ Y₂ hXY₁ hXY₂
    let X : Matrix (Fin (k₁ * k₂)) m ℝ := fun p i =>
      X₁ (finProdFinEquiv.symm p).1 i * X₂ (finProdFinEquiv.symm p).2 i
    let Y : Matrix (Fin (k₁ * k₂)) n ℝ := fun p j =>
      Y₁ (finProdFinEquiv.symm p).1 j * Y₂ (finProdFinEquiv.symm p).2 j
    have hXY : Xᵀ * Y = hadamardProd A B := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp only [hadamardProd]
      rw [← hXY₁, ← hXY₂, Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [Matrix.transpose_apply]
      dsimp only [X, Y]
      calc (∑ p : Fin (k₁ * k₂),
              (X₁ (finProdFinEquiv.symm p).1 i * X₂ (finProdFinEquiv.symm p).2 i) *
              (Y₁ (finProdFinEquiv.symm p).1 j * Y₂ (finProdFinEquiv.symm p).2 j))
          = ∑ q : Fin k₁ × Fin k₂, (X₁ q.1 i * X₂ q.2 i) * (Y₁ q.1 j * Y₂ q.2 j) :=
            Equiv.sum_comp finProdFinEquiv.symm
              (fun q : Fin k₁ × Fin k₂ =>
                (X₁ q.1 i * X₂ q.2 i) * (Y₁ q.1 j * Y₂ q.2 j))
        _ = ∑ a : Fin k₁, ∑ b : Fin k₂, (X₁ a i * X₂ b i) * (Y₁ a j * Y₂ b j) :=
            Fintype.sum_prod_type _
        _ = (∑ a : Fin k₁, X₁ a i * Y₁ a j) * (∑ b : Fin k₂, X₂ b i * Y₂ b j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    have hcX : colMaxNorm X ≤ colMaxNorm X₁ * colMaxNorm X₂ := by
      refine colMaxNorm_le_of_forall
        (mul_nonneg (colMaxNorm_nonneg X₁) (colMaxNorm_nonneg X₂)) fun i => ?_
      dsimp only [vecNorm]
      rw [← Real.sqrt_sq (mul_nonneg (colMaxNorm_nonneg X₁) (colMaxNorm_nonneg X₂))]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq]
      dsimp only [X]
      calc (∑ p : Fin (k₁ * k₂),
              (X₁ (finProdFinEquiv.symm p).1 i * X₂ (finProdFinEquiv.symm p).2 i) ^ 2)
          = ∑ q : Fin k₁ × Fin k₂, (X₁ q.1 i * X₂ q.2 i) ^ 2 :=
            Equiv.sum_comp finProdFinEquiv.symm
              (fun q : Fin k₁ × Fin k₂ => (X₁ q.1 i * X₂ q.2 i) ^ 2)
        _ = ∑ a : Fin k₁, ∑ b : Fin k₂, (X₁ a i * X₂ b i) ^ 2 := Fintype.sum_prod_type _
        _ = vecNormSq (fun a => X₁ a i) * vecNormSq (fun b => X₂ b i) := by
            dsimp only [vecNormSq]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ ≤ colMaxNorm X₁ ^ 2 * colMaxNorm X₂ ^ 2 :=
            mul_le_mul (vecNormSq_col_le_colMaxNorm_sq X₁ i)
              (vecNormSq_col_le_colMaxNorm_sq X₂ i)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (colMaxNorm X₁ * colMaxNorm X₂) ^ 2 := by ring
    have hcY : colMaxNorm Y ≤ colMaxNorm Y₁ * colMaxNorm Y₂ := by
      refine colMaxNorm_le_of_forall
        (mul_nonneg (colMaxNorm_nonneg Y₁) (colMaxNorm_nonneg Y₂)) fun j => ?_
      dsimp only [vecNorm]
      rw [← Real.sqrt_sq (mul_nonneg (colMaxNorm_nonneg Y₁) (colMaxNorm_nonneg Y₂))]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [vecNormSq]
      dsimp only [Y]
      calc (∑ p : Fin (k₁ * k₂),
              (Y₁ (finProdFinEquiv.symm p).1 j * Y₂ (finProdFinEquiv.symm p).2 j) ^ 2)
          = ∑ q : Fin k₁ × Fin k₂, (Y₁ q.1 j * Y₂ q.2 j) ^ 2 :=
            Equiv.sum_comp finProdFinEquiv.symm
              (fun q : Fin k₁ × Fin k₂ => (Y₁ q.1 j * Y₂ q.2 j) ^ 2)
        _ = ∑ a : Fin k₁, ∑ b : Fin k₂, (Y₁ a j * Y₂ b j) ^ 2 := Fintype.sum_prod_type _
        _ = vecNormSq (fun a => Y₁ a j) * vecNormSq (fun b => Y₂ b j) := by
            dsimp only [vecNormSq]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ ≤ colMaxNorm Y₁ ^ 2 * colMaxNorm Y₂ ^ 2 :=
            mul_le_mul (vecNormSq_col_le_colMaxNorm_sq Y₁ j)
              (vecNormSq_col_le_colMaxNorm_sq Y₂ j)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (colMaxNorm Y₁ * colMaxNorm Y₂) ^ 2 := by ring
    calc gamma2Norm (hadamardProd A B)
        ≤ colMaxNorm X * colMaxNorm Y := gamma2Norm_le_of_factor X Y hXY
      _ ≤ (colMaxNorm X₁ * colMaxNorm X₂) * (colMaxNorm Y₁ * colMaxNorm Y₂) :=
          mul_le_mul hcX hcY (colMaxNorm_nonneg Y)
            (mul_nonneg (colMaxNorm_nonneg X₁) (colMaxNorm_nonneg X₂))
      _ = (colMaxNorm X₁ * colMaxNorm Y₁) * (colMaxNorm X₂ * colMaxNorm Y₂) := by ring
  obtain ⟨k₁, X₁, Y₁, hXY₁⟩ := exists_gamma2_factor A
  obtain ⟨k₂, X₂, Y₂, hXY₂⟩ := exists_gamma2_factor B
  by_cases hB0 : gamma2Norm B = 0
  · rw [hB0, mul_zero]
    by_contra hgt
    push Not at hgt
    have hc1_pos : 0 ≤ colMaxNorm X₁ * colMaxNorm Y₁ :=
      mul_nonneg (colMaxNorm_nonneg X₁) (colMaxNorm_nonneg Y₁)
    by_cases hc1z : colMaxNorm X₁ * colMaxNorm Y₁ = 0
    · have h0 := hstep X₁ Y₁ X₂ Y₂ hXY₁ hXY₂
      rw [hc1z, zero_mul] at h0
      linarith
    · have hc1_p : 0 < colMaxNorm X₁ * colMaxNorm Y₁ := lt_of_le_of_ne hc1_pos (Ne.symm hc1z)
      have hdiv : gamma2Norm (hadamardProd A B) / (colMaxNorm X₁ * colMaxNorm Y₁) ≤ gamma2Norm B := by
        refine le_csInf ⟨colMaxNorm X₂ * colMaxNorm Y₂, k₂, X₂, Y₂, hXY₂, rfl⟩ ?_
        rintro t ⟨k₂', X₂', Y₂', hXY₂', rfl⟩
        rw [div_le_iff₀ hc1_p]
        linarith [hstep X₁ Y₁ X₂' Y₂' hXY₁ hXY₂']
      rw [hB0, div_le_iff₀ hc1_p, zero_mul] at hdiv
      linarith
  · have hBpos : 0 < gamma2Norm B := lt_of_le_of_ne (gamma2Norm_nonneg B) (Ne.symm hB0)
    rw [← div_le_iff₀ hBpos]
    refine le_csInf ⟨colMaxNorm X₁ * colMaxNorm Y₁, k₁, X₁, Y₁, hXY₁, rfl⟩ ?_
    rintro t ⟨k₁', X₁', Y₁', hXY₁', rfl⟩
    rw [div_le_iff₀ hBpos]
    by_cases hc1z : colMaxNorm X₁' * colMaxNorm Y₁' = 0
    · have h0 := hstep X₁' Y₁' X₂ Y₂ hXY₁' hXY₂
      rw [hc1z, zero_mul] at h0
      exact h0.trans (mul_nonneg (by positivity) hBpos.le)
    · have hc1_p : 0 < colMaxNorm X₁' * colMaxNorm Y₁' :=
        lt_of_le_of_ne (mul_nonneg (colMaxNorm_nonneg _) (colMaxNorm_nonneg _)) (Ne.symm hc1z)
      rw [mul_comm, ← div_le_iff₀ hc1_p]
      refine le_csInf ⟨colMaxNorm X₂ * colMaxNorm Y₂, k₂, X₂, Y₂, hXY₂, rfl⟩ ?_
      rintro s ⟨k₂', X₂', Y₂', hXY₂', rfl⟩
      rw [div_le_iff₀ hc1_p]
      linarith [hstep X₁' Y₁' X₂' Y₂' hXY₁' hXY₂']

/-- Block-equality matrix `E i j := if r i = c j then 1 else 0` has `gamma2Norm E ≤ 1`. -/
theorem gamma2Norm_blocky_le_one {m n Z : Type*} [Fintype m] [Fintype n]
    (r : m → Z) (c : n → Z) :
    gamma2Norm (Matrix.of (fun i j => by classical exact if r i = c j then (1 : ℝ) else 0) :
      Matrix m n ℝ) ≤ 1 := by
  classical
  let img : Finset Z := Finset.univ.image r
  let k : ℕ := img.card
  let e : Fin k ≃ { z : Z // z ∈ img } := (img.equivFinOfCardEq rfl).symm
  let X : Matrix (Fin k) m ℝ := fun a i => if r i = (e a).1 then 1 else 0
  let Y : Matrix (Fin k) n ℝ := fun a j => if c j = (e a).1 then 1 else 0
  have hXY : Xᵀ * Y = Matrix.of (fun i j => if r i = c j then (1 : ℝ) else 0) := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [Matrix.transpose_apply]
    dsimp only [Matrix.of_apply, X, Y]
    by_cases hij : r i = c j
    · simp only [hij, ↓reduceIte]
      have himg : c j ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hij⟩
      let a₀ : Fin k := e.symm ⟨c j, himg⟩
      have ha₀ : (e a₀).1 = c j := by
        simp [a₀]
      calc (∑ a : Fin k, (if c j = (e a).1 then (1 : ℝ) else 0) *
            if c j = (e a).1 then 1 else 0)
          = (if c j = (e a₀).1 then (1 : ℝ) else 0) * if c j = (e a₀).1 then 1 else 0 := by
            refine Finset.sum_eq_single a₀ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro a _ hne
            have hne' : c j ≠ (e a).1 := by
              intro heq
              apply hne
              apply e.injective
              exact Subtype.ext (heq.symm.trans ha₀.symm)
            simp [hne']
        _ = 1 := by simp [ha₀]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : r i = (e a).1
      · have h2 : c j ≠ (e a).1 := fun h => hij (h1.trans h.symm)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hcX : colMaxNorm X ≤ 1 := by
    refine colMaxNorm_le_of_forall zero_le_one fun i => ?_
    dsimp only [vecNorm]
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [vecNormSq]
    dsimp only [X]
    have himg : r i ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    let a₀ : Fin k := e.symm ⟨r i, himg⟩
    have ha₀ : (e a₀).1 = r i := by simp [a₀]
    calc (∑ a : Fin k, (if r i = (e a).1 then (1 : ℝ) else 0) ^ 2)
        = (if r i = (e a₀).1 then (1 : ℝ) else 0) ^ 2 := by
          refine Finset.sum_eq_single a₀ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
          intro a _ hne
          have hne' : r i ≠ (e a).1 := by
            intro heq
            apply hne
            apply e.injective
            exact Subtype.ext (heq.symm.trans ha₀.symm)
          simp [hne']
      _ = 1 := by simp [ha₀]
      _ ≤ 1 := le_rfl
  have hcY : colMaxNorm Y ≤ 1 := by
    refine colMaxNorm_le_of_forall zero_le_one fun j => ?_
    dsimp only [vecNorm]
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [vecNormSq]
    dsimp only [Y]
    by_cases himg : c j ∈ img
    · let a₀ : Fin k := e.symm ⟨c j, himg⟩
      have ha₀ : (e a₀).1 = c j := by simp [a₀]
      calc (∑ a : Fin k, (if c j = (e a).1 then (1 : ℝ) else 0) ^ 2)
          = (if c j = (e a₀).1 then (1 : ℝ) else 0) ^ 2 := by
            refine Finset.sum_eq_single a₀ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro a _ hne
            have hne' : c j ≠ (e a).1 := by
              intro heq
              apply hne
              apply e.injective
              exact Subtype.ext (heq.symm.trans ha₀.symm)
            simp [hne']
        _ = 1 := by simp [ha₀]
        _ ≤ 1 := le_rfl
    · have h0 : (∑ a : Fin k, (if c j = (e a).1 then (1 : ℝ) else 0) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : c j ≠ (e a).1 := fun h => himg (h ▸ (e a).2)
        simp [hne]
      rw [h0]
      norm_num
  calc gamma2Norm _ ≤ colMaxNorm X * colMaxNorm Y := gamma2Norm_le_of_factor X Y hXY
    _ ≤ 1 * 1 := mul_le_mul hcX hcY (colMaxNorm_nonneg Y) zero_le_one
    _ = 1 := one_mul 1

/-- Any rank-1 indicator rectangle `if p i then 1 else 0` (independent of `j`) has `gamma2Norm ≤ 1`. -/
theorem gamma2Norm_rowPred_le_one {m n : Type*} [Fintype m] [Fintype n] (p : m → Bool) :
    gamma2Norm (Matrix.of (fun i _ => if p i = true then (1 : ℝ) else 0) :
      Matrix m n ℝ) ≤ 1 := by
  refine le_of_eq_of_le ?_ (gamma2Norm_blocky_le_one p (fun _ : n => true))
  congr 1; ext i j; simp only [Matrix.of_apply]; split_ifs <;> simp_all

/-- Any column indicator rectangle `if q j then 1 else 0` has `gamma2Norm ≤ 1`. -/
theorem gamma2Norm_colPred_le_one {m n : Type*} [Fintype m] [Fintype n] (q : n → Bool) :
    gamma2Norm (Matrix.of (fun _ j => if q j = true then (1 : ℝ) else 0) :
      Matrix m n ℝ) ≤ 1 := by
  refine le_of_eq_of_le ?_ (gamma2Norm_blocky_le_one (fun _ : m => true) q)
  congr 1; ext i j; simp only [Matrix.of_apply]; split_ifs <;> simp_all

/-! ## Section 2: Protocol-to-`γ₂` Upper Bounds (`2^c`, `3^d`, `UP^{eq}`, `γ̃₂`) -/

/-- Every deterministic communication tree of cost `c` has `gamma2Norm (boolMat π.eval) ≤ 2 ^ c`. -/
theorem gamma2Norm_detComm_le {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ (π : DetCommProtocol X Y Bool),
      gamma2Norm (boolMat (fun x y => π.eval x y)) ≤ (2 : ℝ) ^ π.ccCost
  | .leaf b => by
      cases b
      · have h0 : boolMat (fun (_ : X) (_ : Y) => false) = 0 := by ext; simp [boolMat]
        simp [DetCommProtocol.eval, DetCommProtocol.ccCost, h0]
      · have h1 : boolMat (fun (_ : X) (_ : Y) => true) = Matrix.of (fun _ _ => 1) := by
          ext; simp [boolMat]
        simpa [DetCommProtocol.eval, DetCommProtocol.ccCost, h1] using
          (gamma2Norm_allOnes_le (m := X) (n := Y))
  | .alice f l r => by
      let P : Matrix X Y ℝ := Matrix.of (fun x _ => if f x = true then 1 else 0)
      let NP : Matrix X Y ℝ := Matrix.of (fun x _ => if f x = false then 1 else 0)
      have hdecomp : boolMat (fun x y => (DetCommProtocol.alice f l r).eval x y) =
          hadamardProd NP (boolMat fun x y => l.eval x y) +
          hadamardProd P (boolMat fun x y => r.eval x y) := by
        ext x y
        dsimp only [DetCommProtocol.eval, boolMat, Matrix.add_apply, hadamardProd, P, NP,
          Matrix.of_apply]
        by_cases hfx : f x = true <;> simp [hfx]
      have ihL := gamma2Norm_detComm_le l
      have ihR := gamma2Norm_detComm_le r
      have hP : gamma2Norm P ≤ 1 := gamma2Norm_rowPred_le_one f
      have hNP : gamma2Norm NP ≤ 1 := by
        have h := gamma2Norm_rowPred_le_one (m := X) (n := Y) (fun x => !(f x))
        simpa [NP] using h
      have hcostL : (2 : ℝ) ^ l.ccCost ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hcostR : (2 : ℝ) ^ r.ccCost ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      rw [hdecomp]
      calc gamma2Norm (hadamardProd NP _ + hadamardProd P _)
          ≤ gamma2Norm (hadamardProd NP _) + gamma2Norm (hadamardProd P _) :=
            gamma2Norm_add_le _ _
        _ ≤ gamma2Norm NP * gamma2Norm (boolMat fun x y => l.eval x y) +
            gamma2Norm P * gamma2Norm (boolMat fun x y => r.eval x y) :=
            add_le_add (gamma2Norm_hadamardProd_le _ _) (gamma2Norm_hadamardProd_le _ _)
        _ ≤ 1 * (2 : ℝ) ^ l.ccCost + 1 * (2 : ℝ) ^ r.ccCost :=
            add_le_add
              (mul_le_mul hNP ihL (gamma2Norm_nonneg _) zero_le_one)
              (mul_le_mul hP ihR (gamma2Norm_nonneg _) zero_le_one)
        _ ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) + (2 : ℝ) ^ (max l.ccCost r.ccCost) := by linarith
        _ = (2 : ℝ) ^ ((DetCommProtocol.alice f l r).ccCost) := by
            dsimp only [DetCommProtocol.ccCost]; rw [pow_succ]; ring
  | .bob g l r => by
      let Q : Matrix X Y ℝ := Matrix.of (fun _ y => if g y = true then 1 else 0)
      let NQ : Matrix X Y ℝ := Matrix.of (fun _ y => if g y = false then 1 else 0)
      have hdecomp : boolMat (fun x y => (DetCommProtocol.bob g l r).eval x y) =
          hadamardProd NQ (boolMat fun x y => l.eval x y) +
          hadamardProd Q (boolMat fun x y => r.eval x y) := by
        ext x y
        dsimp only [DetCommProtocol.eval, boolMat, Matrix.add_apply, hadamardProd, Q, NQ,
          Matrix.of_apply]
        by_cases hgy : g y = true <;> simp [hgy]
      have ihL := gamma2Norm_detComm_le l
      have ihR := gamma2Norm_detComm_le r
      have hQ : gamma2Norm Q ≤ 1 := gamma2Norm_colPred_le_one g
      have hNQ : gamma2Norm NQ ≤ 1 := by
        have h := gamma2Norm_colPred_le_one (m := X) (fun y => !(g y))
        simpa [NQ] using h
      have hcostL : (2 : ℝ) ^ l.ccCost ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hcostR : (2 : ℝ) ^ r.ccCost ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      rw [hdecomp]
      calc gamma2Norm (hadamardProd NQ _ + hadamardProd Q _)
          ≤ gamma2Norm (hadamardProd NQ _) + gamma2Norm (hadamardProd Q _) :=
            gamma2Norm_add_le _ _
        _ ≤ gamma2Norm NQ * gamma2Norm (boolMat fun x y => l.eval x y) +
            gamma2Norm Q * gamma2Norm (boolMat fun x y => r.eval x y) :=
            add_le_add (gamma2Norm_hadamardProd_le _ _) (gamma2Norm_hadamardProd_le _ _)
        _ ≤ 1 * (2 : ℝ) ^ l.ccCost + 1 * (2 : ℝ) ^ r.ccCost :=
            add_le_add
              (mul_le_mul hNQ ihL (gamma2Norm_nonneg _) zero_le_one)
              (mul_le_mul hQ ihR (gamma2Norm_nonneg _) zero_le_one)
        _ ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) + (2 : ℝ) ^ (max l.ccCost r.ccCost) := by linarith
        _ = (2 : ℝ) ^ ((DetCommProtocol.bob g l r).ccCost) := by
            dsimp only [DetCommProtocol.ccCost]; rw [pow_succ]; ring

/-- Tight `3^d` bound for Equality-oracle protocol trees (`1 + 2 = 3` from `γ₂(E) ≤ 1` and
`γ₂(J - E) ≤ γ₂(J) + γ₂(E) ≤ 2`). -/
theorem gamma2Norm_detEq_le {X Y : Type} [Fintype X] [Fintype Y] :
    ∀ (π : DetEqProtocol X Y),
      gamma2Norm (boolMat (fun x y => π.eval x y)) ≤ (3 : ℝ) ^ π.depth
  | .leaf b => by
      cases b
      · have h0 : boolMat (fun (_ : X) (_ : Y) => false) = 0 := by ext; simp [boolMat]
        simp [DetEqProtocol.eval, DetEqProtocol.depth, h0]
      · have h1 : boolMat (fun (_ : X) (_ : Y) => true) = Matrix.of (fun _ _ => 1) := by
          ext; simp [boolMat]
        simpa [DetEqProtocol.eval, DetEqProtocol.depth, h1] using
          (gamma2Norm_allOnes_le (m := X) (n := Y))
  | .eqNode a b onNe onEq => by
      classical
      let E : Matrix X Y ℝ := Matrix.of (fun x y => if a x = b y then 1 else 0)
      let J : Matrix X Y ℝ := Matrix.of (fun _ _ => 1)
      let NE : Matrix X Y ℝ := J - E
      have hdecomp : boolMat (fun x y => (DetEqProtocol.eqNode a b onNe onEq).eval x y) =
          hadamardProd E (boolMat fun x y => onEq.eval x y) +
          hadamardProd NE (boolMat fun x y => onNe.eval x y) := by
        ext x y
        dsimp only [DetEqProtocol.eval, boolMat, Matrix.add_apply, Matrix.sub_apply,
          hadamardProd, E, J, NE, Matrix.of_apply]
        by_cases h : a x = b y
        · simp [h]
        · simp [h]
      have hE : gamma2Norm E ≤ 1 := gamma2Norm_blocky_le_one a b
      have hJ : gamma2Norm J ≤ 1 := gamma2Norm_allOnes_le
      have hNE : gamma2Norm NE ≤ 2 := by
        calc gamma2Norm (J + (-E)) ≤ gamma2Norm J + gamma2Norm (-E) := gamma2Norm_add_le J (-E)
          _ = gamma2Norm J + gamma2Norm E := by rw [gamma2Norm_neg]
          _ ≤ 1 + 1 := add_le_add hJ hE
          _ = 2 := by norm_num
      have ihNe := gamma2Norm_detEq_le onNe
      have ihEq := gamma2Norm_detEq_le onEq
      have hdNe : (3 : ℝ) ^ onNe.depth ≤ (3 : ℝ) ^ (max onNe.depth onEq.depth) :=
        pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have hdEq : (3 : ℝ) ^ onEq.depth ≤ (3 : ℝ) ^ (max onNe.depth onEq.depth) :=
        pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
      rw [hdecomp]
      calc gamma2Norm (hadamardProd E _ + hadamardProd NE _)
          ≤ gamma2Norm (hadamardProd E _) + gamma2Norm (hadamardProd NE _) :=
            gamma2Norm_add_le _ _
        _ ≤ gamma2Norm E * gamma2Norm (boolMat fun x y => onEq.eval x y) +
            gamma2Norm NE * gamma2Norm (boolMat fun x y => onNe.eval x y) :=
            add_le_add (gamma2Norm_hadamardProd_le _ _) (gamma2Norm_hadamardProd_le _ _)
        _ ≤ 1 * (3 : ℝ) ^ onEq.depth + 2 * (3 : ℝ) ^ onNe.depth :=
            add_le_add
              (mul_le_mul hE ihEq (gamma2Norm_nonneg _) zero_le_one)
              (mul_le_mul hNE ihNe (gamma2Norm_nonneg _) (by norm_num))
        _ ≤ 1 * (3 : ℝ) ^ (max onNe.depth onEq.depth) +
            2 * (3 : ℝ) ^ (max onNe.depth onEq.depth) := by linarith
        _ = (3 : ℝ) ^ ((DetEqProtocol.eqNode a b onNe onEq).depth) := by
            simp [DetEqProtocol.depth, pow_succ]; ring

/-- **Unambiguous Nondeterministic `UP^{eq}` Upper Bound:**
If `HasUPeqCost f m d`, then `gamma2Norm (boolMat f) ≤ (2 : ℝ) ^ m * (3 : ℝ) ^ d`. -/
theorem gamma2Norm_hasUPeqCost_le {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {m d : ℕ} (h : HasUPeqCost f m d) :
    gamma2Norm (boolMat f) ≤ (2 : ℝ) ^ m * (3 : ℝ) ^ d := by
  obtain ⟨prots, hdep, hunambig, hiff⟩ := h
  have hsum : boolMat f = ∑ i : Fin (2 ^ m), boolMat (fun x y => (prots i).eval x y) := by
    ext x y
    rw [Matrix.sum_apply]
    dsimp only [boolMat]
    by_cases hf : f x y = true
    · obtain ⟨i₀, hi₀⟩ := (hiff x y).mp hf
      simp only [hf, ↓reduceIte]
      symm
      calc (∑ i : Fin (2 ^ m), if (prots i).eval x y = true then (1 : ℝ) else 0)
          = if (prots i₀).eval x y = true then (1 : ℝ) else 0 := by
            refine Finset.sum_eq_single i₀ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro i _ hne
            have hf_i : (prots i).eval x y = false := hunambig x y i₀ i hne.symm hi₀
            simp [hf_i]
        _ = 1 := by simp [hi₀]
    · have hf0 : f x y = false := by cases h' : f x y <;> simp_all
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hni : (prots i).eval x y ≠ true := fun ht => hf ((hiff x y).mpr ⟨i, ht⟩)
      simp [hni]
  rw [hsum]
  calc gamma2Norm (∑ i : Fin (2 ^ m), boolMat fun x y => (prots i).eval x y)
      ≤ ∑ i : Fin (2 ^ m), gamma2Norm (boolMat fun x y => (prots i).eval x y) :=
        gamma2Norm_sum_le _ _
    _ ≤ ∑ _i : Fin (2 ^ m), (3 : ℝ) ^ d := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (gamma2Norm_detEq_le (prots i)).trans (pow_le_pow_right₀ (by norm_num) (hdep i))
    _ = (2 : ℝ) ^ m * (3 : ℝ) ^ d := by simp

/-- **Remark 11 (`γ₂(IIP_2 m) ≤ 27`):** Immediate consequence of `D^{eq}(IIP_2) ≤ 3`. -/
theorem iip2_gamma2Norm_le (m : ℕ) :
    gamma2Norm (boolMat (iipPred 2 m)) ≤ 27 := by
  have h1 := gamma2Norm_hasUPeqCost_le (hasDeqCost_to_hasUPeqCost (iip2_deq_le_three m))
  norm_num at h1
  exact h1

/-- **Proposition (`γ̃₂^{1/3}(M) ≤ 2^c` from `HasBPPCost`):**
Every public-coin randomized protocol of cost `c` (and two-sided error `≤ 1/3`) induces a real
approximating matrix `B` satisfying `|B x y - boolMat f x y| ≤ 1/3` and `gamma2Norm B ≤ 2^c`. -/
theorem hasBPPCost_approxGamma2Norm_le {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {c : ℕ} (hf : HasBPPCost f c) :
    ∃ B : Matrix X Y ℝ,
      (∀ x y, |B x y - boolMat f x y| ≤ (1 : ℝ) / 3) ∧ gamma2Norm B ≤ (2 : ℝ) ^ c := by
  classical
  obtain ⟨π, hcost, herr⟩ := hf
  have hR_pos : 0 < π.R := π.hR
  let B : Matrix X Y ℝ :=
    ((π.R : ℝ)⁻¹) • ∑ r : Fin π.R, boolMat (fun x y => (π.prot r).eval x y)
  refine ⟨B, ?_, ?_⟩
  · intro x y
    let bad : Fin π.R → Bool := fun r => (π.prot r).eval x y != f x y
    have hbad : 3 * countFin bad ≤ π.R := herr x y
    let S_bad : Finset (Fin π.R) := Finset.univ.filter fun r => bad r = true
    have hS_bad : 3 * (S_bad.card : ℝ) ≤ (π.R : ℝ) := by
      have : S_bad.card = countFin bad := rfl
      exact_mod_cast (this ▸ hbad)
    have hB_diff : B x y - boolMat f x y =
        (π.R : ℝ)⁻¹ * ∑ r ∈ S_bad,
          ((if (π.prot r).eval x y = true then (1 : ℝ) else 0) -
            if f x y = true then 1 else 0) := by
      dsimp only [B]
      rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have h1 : boolMat f x y = (π.R : ℝ)⁻¹ * ∑ _r : Fin π.R, boolMat f x y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hR0 : (π.R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
        field_simp [hR0]
      conv_lhs => rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnr => ?_
      have heq : (π.prot r).eval x y = f x y := by
        by_contra hne
        apply hnr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [bad, hne]
      simp [heq]
    rw [hB_diff, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hR_pos))]
    have hsum_le : |∑ r ∈ S_bad, ((if (π.prot r).eval x y = true then (1 : ℝ) else 0) -
        if f x y = true then 1 else 0)| ≤ (S_bad.card : ℝ) := by
      calc |∑ r ∈ S_bad, _| ≤ ∑ r ∈ S_bad,
            |(if (π.prot r).eval x y = true then (1 : ℝ) else 0) -
              if f x y = true then 1 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ S_bad, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            cases (π.prot r).eval x y <;> cases f x y <;> norm_num
        _ = (S_bad.card : ℝ) := by simp
    have hR_real : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr hR_pos
    calc (π.R : ℝ)⁻¹ * |∑ r ∈ S_bad, _| ≤ (π.R : ℝ)⁻¹ * (S_bad.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hR_real.le)
      _ ≤ 1 / 3 := by
          have h1 : (S_bad.card : ℝ) ≤ (π.R : ℝ) / 3 := by linarith
          calc (π.R : ℝ)⁻¹ * (S_bad.card : ℝ) ≤ (π.R : ℝ)⁻¹ * ((π.R : ℝ) / 3) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR_real.le)
            _ = 1 / 3 := by field_simp [hR_real.ne']
  · dsimp only [B]
    rw [gamma2Norm_smul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hR_pos))]
    have hsum : gamma2Norm (∑ r : Fin π.R, boolMat (fun x y => (π.prot r).eval x y)) ≤
        (π.R : ℝ) * (2 : ℝ) ^ c := by
      calc gamma2Norm (∑ r : Fin π.R, _)
          ≤ ∑ r : Fin π.R, gamma2Norm (boolMat fun x y => (π.prot r).eval x y) :=
            gamma2Norm_sum_le _ _
        _ ≤ ∑ _r : Fin π.R, (2 : ℝ) ^ c := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact (gamma2Norm_detComm_le (π.prot r)).trans
              (pow_le_pow_right₀ (by norm_num) (le_trans (π.cost_le r) hcost))
        _ = (π.R : ℝ) * (2 : ℝ) ^ c := by simp
    have hR_real : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr hR_pos
    calc (π.R : ℝ)⁻¹ * gamma2Norm (∑ r : Fin π.R, _)
        ≤ (π.R : ℝ)⁻¹ * ((π.R : ℝ) * (2 : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hR_real.le)
      _ = (2 : ℝ) ^ c := by field_simp [hR_real.ne']

/-! ## Section 3: `Lemma 15` & `Theorem 4` (`PLZp` and `PL` Exponential `γ₂` Lower Bounds) -/

/-- Row permutation map `(x, x') ↦ (embedQ x, -x')` embedding `PLIdx q p` into `G p`. -/
private def rowEmbed {q p : ℕ} (a : PLIdx q p) : G p :=
  (embedQ a.1, -((a.2.val : ℕ) : ZMod p))

/-- Column embedding `(y, y') ↦ (embedQ y, y')` embedding `PLIdx q p` into `G p`. -/
private def colEmbed {q p : ℕ} (b : PLIdx q p) : G p :=
  (embedQ b.1, ((b.2.val : ℕ) : ZMod p))

private theorem rowEmbed_injective {q p : ℕ} (hp : 0 < p) (hqp : q ≤ p) :
    Function.Injective (@rowEmbed q p) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro a b hab
  dsimp only [rowEmbed] at hab
  have h1 : a.1 = b.1 := embedQ_injective hqp (congrArg Prod.fst hab)
  have h2n : ((a.2.val : ℕ) : ZMod p) = ((b.2.val : ℕ) : ZMod p) :=
    neg_inj.mp (congrArg Prod.snd hab)
  have hv := congrArg ZMod.val h2n
  rw [ZMod.val_natCast_of_lt a.2.isLt, ZMod.val_natCast_of_lt b.2.isLt] at hv
  exact Prod.ext h1 (Fin.ext hv)

private theorem colEmbed_injective {q p : ℕ} (hp : 0 < p) (hqp : q ≤ p) :
    Function.Injective (@colEmbed q p) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro a b hab
  dsimp only [colEmbed] at hab
  have h1 : a.1 = b.1 := embedQ_injective hqp (congrArg Prod.fst hab)
  have hv := congrArg ZMod.val (congrArg Prod.snd hab)
  rw [ZMod.val_natCast_of_lt a.2.isLt, ZMod.val_natCast_of_lt b.2.isLt] at hv
  exact Prod.ext h1 (Fin.ext hv)

private theorem boolMat_plZp_eq_MReal {q p : ℕ} (hp : 0 < p) (hqp : q ≤ p) :
    boolMat (plZpPred q p) = (MReal q p).submatrix rowEmbed colEmbed := by
  have : NeZero p := ⟨hp.ne'⟩
  ext a b
  dsimp only [boolMat, Matrix.submatrix_apply, rowEmbed, colEmbed]
  rw [MReal_entry_embed hqp]
  have heq : (plZpPred q p a b = true) ↔
      (embedQ (p := p) a.1 * embedQ (p := p) b.1 =
        -((a.2.val : ℕ) : ZMod p) + ((b.2.val : ℕ) : ZMod p)) := by
    dsimp only [plZpPred, embedQ]
    rw [decide_eq_true_eq, eq_neg_add_iff_add_eq, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact ⟨fun h => by rw [add_comm] at h; exact h, fun h => by rw [add_comm]; exact h⟩
  by_cases h : plZpPred q p a b = true
  · have h' := heq.mp h
    simp [h, h']
  · have h' : ¬ embedQ (p := p) a.1 * embedQ (p := p) b.1 =
        -((a.2.val : ℕ) : ZMod p) + ((b.2.val : ℕ) : ZMod p) := fun e => h (heq.mpr e)
    simp [h, h']

/-- Bridge identity connecting `frobInner (boolMat (plZpPred q p))` with the projected
Frobenius mass `(q : ℝ) ^ 2 * (S.card : ℝ)` on `G p`. -/
private theorem frobInner_plZp_submatrix_MSReal {q p : ℕ} [NeZero p] (hqp : q ≤ p)
    {S : Finset (ZMod p)} (hS : IsNegClosed S) :
    frobInner (boolMat (plZpPred q p)) ((MSReal q p S).submatrix rowEmbed colEmbed) =
      (q : ℝ) ^ 2 * (S.card : ℝ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let B : Matrix (PLIdx q p) (PLIdx q p) ℝ :=
    (MSReal q p S).submatrix (rowEmbed (q := q) (p := p)) (colEmbed (q := q) (p := p))
  have h1 : frobInner (boolMat (plZpPred q p)) B = frobInner (MReal q p) (MSReal q p S) := by
    dsimp only [frobInner, B]
    rw [boolMat_plZp_eq_MReal hp hqp]
    simp only [Matrix.submatrix_apply]
    have hsum_row : (∑ a : G p, ∑ b : G p, MReal q p a b * MSReal q p S a b) =
        ∑ i : PLIdx q p, ∑ b : G p, MReal q p (rowEmbed i) b * MSReal q p S (rowEmbed i) b := by
      rw [Fintype.sum_prod_type]
      have himg : (∑ x : ZMod p, ∑ x' : ZMod p, ∑ b : G p,
            MReal q p (x, x') b * MSReal q p S (x, x') b) =
          ∑ x ∈ Finset.univ.image (@embedQ q p), ∑ x' : ZMod p, ∑ b : G p,
            MReal q p (x, x') b * MSReal q p S (x, x') b := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun b _ => ?_
        have hnot : ∀ i : Fin q, x ≠ embedQ i := fun i hi =>
          hnx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
        rw [MReal_eq_zero_of_not_fst hnot, zero_mul]
      rw [himg, Finset.sum_image (fun _ _ _ _ hxy => embedQ_injective hqp hxy)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      let negCast : Fin p ≃ ZMod p :=
        ⟨fun r => -((r.val : ℕ) : ZMod p),
         fun z => ⟨(-z).val, ZMod.val_lt (-z)⟩,
         fun r => Fin.ext (by simp [ZMod.val_natCast_of_lt r.isLt]),
         fun z => by simp⟩
      exact (Equiv.sum_comp negCast
        (fun x' : ZMod p => ∑ b : G p, MReal q p (embedQ i, x') b * MSReal q p S (embedQ i, x') b)).symm
    have hsum_col : ∀ i : PLIdx q p,
        (∑ b : G p, MReal q p (rowEmbed i) b * MSReal q p S (rowEmbed i) b) =
        ∑ j : PLIdx q p,
          MReal q p (rowEmbed i) (colEmbed j) * MSReal q p S (rowEmbed i) (colEmbed j) := by
      intro i
      rw [Fintype.sum_prod_type]
      have himg : (∑ y : ZMod p, ∑ y' : ZMod p,
            MReal q p (rowEmbed i) (y, y') * MSReal q p S (rowEmbed i) (y, y')) =
          ∑ y ∈ Finset.univ.image (@embedQ q p), ∑ y' : ZMod p,
            MReal q p (rowEmbed i) (y, y') * MSReal q p S (rowEmbed i) (y, y') := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hny => ?_
        refine Finset.sum_eq_zero fun y' _ => ?_
        have hnot : ∀ j : Fin q, y ≠ embedQ j := fun j hj =>
          hny (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
        rw [MReal_eq_zero_of_not_snd hnot, zero_mul]
      rw [himg, Finset.sum_image (fun _ _ _ _ hxy => embedQ_injective hqp hxy)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      let posCast : Fin p ≃ ZMod p :=
        ⟨fun r => ((r.val : ℕ) : ZMod p),
         fun z => ⟨z.val, ZMod.val_lt z⟩,
         fun r => Fin.ext (ZMod.val_natCast_of_lt r.isLt),
         fun z => ZMod.natCast_zmod_val z⟩
      exact (Equiv.sum_comp posCast
        (fun y' : ZMod p =>
          MReal q p (rowEmbed i) (embedQ j, y') * MSReal q p S (rowEmbed i) (embedQ j, y'))).symm
    rw [hsum_row]
    symm
    exact Finset.sum_congr rfl fun i _ => hsum_col i
  have h2 : frobInner (MReal q p) (MSReal q p S) =
      ∑ a : G p, ∑ b : G p, (MSReal q p S a b) ^ 2 := by
    have hS_mat : MSReal q p S = piMatReal p S * MReal q p * piMatReal p S := by
      dsimp only [MSReal]; rw [piMatReal_symm hp hS]
    have hPSP : piMatReal p S * MSReal q p S * piMatReal p S = MSReal q p S := by
      rw [hS_mat]
      calc piMatReal p S * (piMatReal p S * MReal q p * piMatReal p S) * piMatReal p S
          = (piMatReal p S * piMatReal p S) * MReal q p * (piMatReal p S * piMatReal p S) := by
            simp only [Matrix.mul_assoc]
        _ = piMatReal p S * MReal q p * piMatReal p S := by
            rw [piMatReal_idem hS]
    have hMS_exp : ∀ u v : G p, MSReal q p S u v =
        ∑ c : G p, ∑ d : G p, piMatReal p S u c * MReal q p c d * piMatReal p S d v := by
      intro u v
      rw [hS_mat, Matrix.mul_apply]
      calc ∑ d : G p, (piMatReal p S * MReal q p) u d * piMatReal p S d v
          = ∑ d : G p, ∑ c : G p, piMatReal p S u c * MReal q p c d * piMatReal p S d v := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
        _ = ∑ c : G p, ∑ d : G p, piMatReal p S u c * MReal q p c d * piMatReal p S d v :=
            Finset.sum_comm
    have hterm : ∀ u v : G p, (MSReal q p S u v) ^ 2 =
        ∑ c : G p, ∑ d : G p, MReal q p c d *
          (piMatReal p S c u * MSReal q p S u v * piMatReal p S v d) := by
      intro u v
      rw [sq, hMS_exp u v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hsym_uc : piMatReal p S u c = piMatReal p S c u := by
        have h := congrFun (congrFun (piMatReal_symm hp hS) c) u
        dsimp only [Matrix.transpose_apply] at h; exact h
      have hsym_dv : piMatReal p S d v = piMatReal p S v d := by
        have h := congrFun (congrFun (piMatReal_symm hp hS) v) d
        dsimp only [Matrix.transpose_apply] at h; exact h
      rw [hsym_uc, hsym_dv]; ring
    have hsum_eq : ∑ u : G p, ∑ v : G p, (MSReal q p S u v) ^ 2 =
        ∑ c : G p, ∑ d : G p, MReal q p c d *
          (∑ u : G p, ∑ v : G p, piMatReal p S c u * MSReal q p S u v * piMatReal p S v d) := by
      let fTerm : G p × G p → G p × G p → ℝ := fun uv cd =>
        MReal q p cd.1 cd.2 *
          (piMatReal p S cd.1 uv.1 * MSReal q p S uv.1 uv.2 * piMatReal p S uv.2 cd.2)
      calc ∑ u : G p, ∑ v : G p, (MSReal q p S u v) ^ 2
          = ∑ u : G p, ∑ v : G p, ∑ c : G p, ∑ d : G p, fTerm (u, v) (c, d) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
        _ = ∑ uv : G p × G p, ∑ cd : G p × G p, fTerm uv cd := by
            calc (∑ u : G p, ∑ v : G p, ∑ c : G p, ∑ d : G p, fTerm (u, v) (c, d))
                = ∑ u : G p, ∑ v : G p, ∑ cd : G p × G p, fTerm (u, v) cd := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
                  exact (@Fintype.sum_prod_type ℝ (G p) (G p) _ _ _ (fTerm (u, v))).symm
              _ = ∑ uv : G p × G p, ∑ cd : G p × G p, fTerm uv cd :=
                  (@Fintype.sum_prod_type ℝ (G p) (G p) _ _ _
                    (fun uv => ∑ cd : G p × G p, fTerm uv cd)).symm
        _ = ∑ cd : G p × G p, ∑ uv : G p × G p, fTerm uv cd := Finset.sum_comm
        _ = ∑ c : G p, ∑ d : G p, ∑ u : G p, ∑ v : G p, fTerm (u, v) (c, d) := by
            calc (∑ cd : G p × G p, ∑ uv : G p × G p, fTerm uv cd)
                = ∑ c : G p, ∑ d : G p, ∑ uv : G p × G p, fTerm uv (c, d) :=
                  @Fintype.sum_prod_type ℝ (G p) (G p) _ _ _
                    (fun cd => ∑ uv : G p × G p, fTerm uv cd)
              _ = ∑ c : G p, ∑ d : G p, ∑ u : G p, ∑ v : G p, fTerm (u, v) (c, d) := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                  exact @Fintype.sum_prod_type ℝ (G p) (G p) _ _ _ (fun uv => fTerm uv (c, d))
        _ = ∑ c : G p, ∑ d : G p, MReal q p c d *
              (∑ u : G p, ∑ v : G p, piMatReal p S c u * MSReal q p S u v * piMatReal p S v d) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_eq]
    dsimp only [frobInner]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have hPSP_cd : (piMatReal p S * MSReal q p S * piMatReal p S) c d = MSReal q p S c d :=
      congrFun (congrFun hPSP c) d
    rw [← hPSP_cd, Matrix.mul_apply]
    calc ∑ v : G p, (piMatReal p S * MSReal q p S) c v * piMatReal p S v d
        = ∑ v : G p, ∑ u : G p, piMatReal p S c u * MSReal q p S u v * piMatReal p S v d := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ u : G p, ∑ v : G p, piMatReal p S c u * MSReal q p S u v * piMatReal p S v d :=
          Finset.sum_comm




  rw [h1, h2, frobSq_MSReal hqp hS]

/-- **Theorem 4 (Part 1, `PLZp` Exponential `γ₂` Lower Bound):**
For every prime `p` and `1 ≤ q ≤ p`, `gamma2Norm (boolMat (plZpPred q p)) ^ 8 > q / 1024`. -/
theorem plZp_gamma2Norm_eighth_gt {q p : ℕ} (hp : p.Prime) (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    gamma2Norm (boolMat (plZpPred q p)) ^ 8 > (q : ℝ) / 1024 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  have : Nonempty (PLIdx q p) := ⟨(⟨0, hq1⟩, ⟨0, hp_pos⟩)⟩
  obtain ⟨S, hS, hS_card, hop8⟩ := exists_negClosed_S_opNorm_lt hp hq1 hqp
  let B : Matrix (PLIdx q p) (PLIdx q p) ℝ :=
    (MSReal q p S).submatrix (rowEmbed (q := q) (p := p)) (colEmbed (q := q) (p := p))
  have hfrob : frobInner (boolMat (plZpPred q p)) B = (q : ℝ) ^ 2 * (S.card : ℝ) :=
    frobInner_plZp_submatrix_MSReal hqp hS
  have hsub : matOpNorm B ≤ matOpNorm (MSReal q p S) :=
    matOpNorm_submatrix_le (MSReal q p S) rowEmbed colEmbed
      (rowEmbed_injective hp_pos hqp) (colEmbed_injective hp_pos hqp)
  have hschur := abs_frobInner_le_gamma2Norm_mul_matOpNorm (boolMat (plZpPred q p)) B
  have hcard : (Fintype.card (PLIdx q p) : ℝ) = (q : ℝ) * (p : ℝ) := by
    simp [PLIdx, Fintype.card_prod]
  have hqp_pos : (0 : ℝ) < (q : ℝ) * (p : ℝ) := by positivity
  rw [hfrob, abs_of_nonneg (by positivity), hcard, Real.mul_self_sqrt hqp_pos.le] at hschur
  have hS_real : (p : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hS_card
  have hmul_strict : (q : ℝ) ^ 2 * (p : ℝ) / 2 <
      (q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plZpPred q p)) * matOpNorm (MSReal q p S) := by
    have hlin : (q : ℝ) ^ 2 * (p : ℝ) / 2 < (q : ℝ) ^ 2 * (S.card : ℝ) := by
      have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      linarith [mul_lt_mul_of_pos_left hS_real hq2_pos]
    have hnorm_rhs : (q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plZpPred q p)) * matOpNorm B ≤
        (q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plZpPred q p)) * matOpNorm (MSReal q p S) := by
      refine mul_le_mul_of_nonneg_left hsub ?_
      exact mul_nonneg hqp_pos.le (gamma2Norm_nonneg _)
    linarith [hlin, hschur, hnorm_rhs]
  have hdiv_strict : (q : ℝ) / 2 < gamma2Norm (boolMat (plZpPred q p)) * matOpNorm (MSReal q p S) := by
    nlinarith [hqp_pos, hmul_strict]
  have hpow8 : ((q : ℝ) / 2) ^ 8 <
      (gamma2Norm (boolMat (plZpPred q p)) * matOpNorm (MSReal q p S)) ^ 8 :=
    pow_lt_pow_left₀ hdiv_strict (by positivity) (by decide)
  rw [mul_pow] at hpow8
  have hop_nn : 0 ≤ matOpNorm (MSReal q p S) ^ 8 := pow_nonneg (matOpNorm_nonneg _) 8
  have hgamma8_nn : 0 ≤ gamma2Norm (boolMat (plZpPred q p)) ^ 8 := pow_nonneg (gamma2Norm_nonneg _) 8
  have hlt2 : ((q : ℝ) / 2) ^ 8 < gamma2Norm (boolMat (plZpPred q p)) ^ 8 * (4 * (q : ℝ) ^ 7) :=
    lt_of_lt_of_le hpow8 (mul_le_mul_of_nonneg_left hop8.le hgamma8_nn)
  have hq7_pos : (0 : ℝ) < 4 * (q : ℝ) ^ 7 := by positivity
  have hdiv2 : ((q : ℝ) / 2) ^ 8 / (4 * (q : ℝ) ^ 7) = (q : ℝ) / 1024 := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hq_ne]
    ring
  rw [gt_iff_lt, ← hdiv2, div_lt_iff₀ hq7_pos]
  exact hlt2

/-- **Lemma 15 (Exact Wrap-Around Support & Count of `PLZp - PL`):**
When `q ^ 2 ≤ p`, the difference `boolMat (plZpPred q p) - boolMat (plPred q p)` is `0`/`1`-valued
and has exact support cardinality `(q * (q + 1) / 2) ^ 2 ≤ q ^ 4`. -/
theorem plZp_sub_pl_nnz_eq {q p : ℕ} (hq2 : q ^ 2 ≤ p) :
    (Finset.univ.filter fun ab : PLIdx q p × PLIdx q p =>
        boolMat (plZpPred q p) ab.1 ab.2 - boolMat (plPred q p) ab.1 ab.2 ≠ 0).card =
      (q * (q + 1) / 2) ^ 2 ∧
    (Finset.univ.filter fun ab : PLIdx q p × PLIdx q p =>
        boolMat (plZpPred q p) ab.1 ab.2 - boolMat (plPred q p) ab.1 ab.2 ≠ 0).card ≤
      q ^ 4 := by
  have hiff : ∀ (a b : PLIdx q p),
      (boolMat (plZpPred q p) a b - boolMat (plPred q p) a b ≠ 0) ↔
        (plCoord a.1 * plCoord b.1 + a.2.val = b.2.val + p) := by
    intro a b
    dsimp only [boolMat]
    have hzp := plZpPred_iff_or_add_p hq2 a b
    have hp := plPred_eq_true_iff q p a b
    by_cases h1 : plCoord a.1 * plCoord b.1 + a.2.val = b.2.val
    · have h2 : plCoord a.1 * plCoord b.1 + a.2.val ≠ b.2.val + p := by
        have := b.2.isLt
        omega
      have hz : plZpPred q p a b = true := hzp.mpr (Or.inl h1)
      have hp1 : plPred q p a b = true := hp.mpr h1
      simp [hz, hp1, h2]
    · by_cases h2 : plCoord a.1 * plCoord b.1 + a.2.val = b.2.val + p
      · have hz : plZpPred q p a b = true := hzp.mpr (Or.inr h2)
        have hp0 : plPred q p a b = false := by
          by_contra hc
          have hct : plPred q p a b = true := by cases h' : plPred q p a b <;> simp_all
          exact h1 (hp.mp hct)
        simp [hz, hp0, h2]
      · have hz : plZpPred q p a b = false := by
          by_contra hc
          have hct : plZpPred q p a b = true := by cases h' : plZpPred q p a b <;> simp_all
          rcases hzp.mp hct with ha | hb
          · exact h1 ha
          · exact h2 hb
        have hp0 : plPred q p a b = false := by
          by_contra hc
          have hct : plPred q p a b = true := by cases h' : plPred q p a b <;> simp_all
          exact h1 (hp.mp hct)
        simp [hz, hp0, h2]
  -- Count triples `(i, j, y')` with `y' < plCoord i * plCoord j` (`x' = y' + p - i*j` is unique!).
  let S_diff := Finset.univ.filter fun ab : PLIdx q p × PLIdx q p =>
    boolMat (plZpPred q p) ab.1 ab.2 - boolMat (plPred q p) ab.1 ab.2 ≠ 0
  let fiber := fun ij : Fin q × Fin q =>
    (Finset.range (plCoord ij.1 * plCoord ij.2)).attach.map
      ⟨fun y =>
        let x' : Fin p := ⟨y.1 + p - plCoord ij.1 * plCoord ij.2, by
          have hy := Finset.mem_range.mp y.2
          have hxy : plCoord ij.1 * plCoord ij.2 ≤ p := by
            have := plCoord_le ij.1
            have := plCoord_le ij.2
            nlinarith
          omega⟩
        let y' : Fin p := ⟨y.1, by
          have hy := Finset.mem_range.mp y.2
          have hxy : plCoord ij.1 * plCoord ij.2 ≤ p := by
            have := plCoord_le ij.1
            have := plCoord_le ij.2
            nlinarith
          omega⟩
        ((ij.1, x'), (ij.2, y')),
      fun y₁ y₂ heq => Subtype.ext (by
        have h' := congrArg (fun ab : PLIdx q p × PLIdx q p => ab.2.2.val) heq
        exact h')⟩
  have hS_eq : S_diff = (Finset.univ : Finset (Fin q × Fin q)).biUnion fiber := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, S_diff]
    constructor
    · intro heq
      rw [Finset.mem_biUnion]
      refine ⟨(ab.1.1, ab.2.1), Finset.mem_univ _, ?_⟩
      have hy_lt : ab.2.2.val < plCoord ab.1.1 * plCoord ab.2.1 := by
        have ha_lt := ab.1.2.isLt
        omega
      dsimp only [fiber]
      rw [Finset.mem_map]
      refine ⟨⟨ab.2.2.val, Finset.mem_range.mpr hy_lt⟩, Finset.mem_attach _ _, ?_⟩
      refine Prod.ext (Prod.ext rfl (Fin.ext ?_)) (Prod.ext rfl rfl)
      change ab.2.2.val + p - plCoord ab.1.1 * plCoord ab.2.1 = ab.1.2.val
      omega
    · intro hmem
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨ij, _, hfab⟩
      dsimp only [fiber] at hfab
      rw [Finset.mem_map] at hfab
      rcases hfab with ⟨y, _, rfl⟩
      have hy := Finset.mem_range.mp y.2
      have hxy : plCoord ij.1 * plCoord ij.2 ≤ p := by
        have := plCoord_le ij.1
        have := plCoord_le ij.2
        nlinarith
      change plCoord ij.1 * plCoord ij.2 + (y.1 + p - plCoord ij.1 * plCoord ij.2) = y.1 + p
      omega
  have hdisj : ∀ ij₁ ∈ (Finset.univ : Finset (Fin q × Fin q)),
      ∀ ij₂ ∈ (Finset.univ : Finset (Fin q × Fin q)),
      ij₁ ≠ ij₂ → Disjoint (fiber ij₁) (fiber ij₂) := by
    intro ij₁ _ ij₂ _ hne
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [Finset.mem_map, Finset.mem_attach, true_and, fiber] at h1 h2
    obtain ⟨y₁, rfl⟩ := h1
    obtain ⟨y₂, heq⟩ := h2
    exact hne (Prod.ext (congrArg (fun t => t.1.1) heq.symm)
      (congrArg (fun t => t.2.1) heq.symm))
  have hcard_eq : S_diff.card = (q * (q + 1) / 2) ^ 2 := by
    rw [hS_eq, Finset.card_biUnion hdisj]
    have hfib_card : ∀ ij : Fin q × Fin q, (fiber ij).card = plCoord ij.1 * plCoord ij.2 := by
      intro ij
      dsimp only [fiber]
      rw [Finset.card_map, Finset.card_attach, Finset.card_range]
    simp_rw [hfib_card, Fintype.sum_prod_type]
    have hsum_q : (∑ i : Fin q, plCoord i) = q * (q + 1) / 2 := by
      have h1 : (∑ i : Fin q, plCoord i) = ∑ i ∈ Finset.range q, (i + 1) := by
        dsimp only [plCoord]
        exact Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1) q
      have h2 : ∀ k : ℕ, 2 * (∑ i ∈ Finset.range k, (i + 1)) = k * (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            ring
      have hmul := h2 q
      rw [← h1] at hmul
      omega
    calc (∑ i : Fin q, ∑ j : Fin q, plCoord i * plCoord j)
        = (∑ i : Fin q, plCoord i) * (∑ j : Fin q, plCoord j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (q * (q + 1) / 2) ^ 2 := by rw [hsum_q, sq]
  refine ⟨hcard_eq, ?_⟩
  rw [hcard_eq]
  have htri : q * (q + 1) / 2 ≤ q ^ 2 := by
    have : q * (q + 1) ≤ 2 * q ^ 2 := by nlinarith
    omega
  calc (q * (q + 1) / 2) ^ 2 ≤ (q ^ 2) ^ 2 := Nat.pow_le_pow_left htri 2
    _ = q ^ 4 := by ring

/-- **Theorem 4 (Part 2a, Additive Perturbation Bound for `PL`):**
For every prime `p` and `1 ≤ q` with `q ^ 2 ≤ p`,
`(gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / p) ^ 8 > q / 1024`. -/
theorem pl_gamma2Norm_add_pert_gt {q p : ℕ} (hp : p.Prime) (hq1 : 1 ≤ q) (hq2 : q ^ 2 ≤ p) :
    (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) ^ 8 > (q : ℝ) / 1024 := by
  have hqp : q ≤ p := le_trans (by nlinarith : q ≤ q ^ 2) hq2
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : 0 < p := hp.pos
  have : Nonempty (PLIdx q p) := ⟨(⟨0, hq1⟩, ⟨0, hp_pos⟩)⟩
  obtain ⟨S, hS, hS_card, hop8⟩ := exists_negClosed_S_opNorm_lt hp hq1 hqp
  let B : Matrix (PLIdx q p) (PLIdx q p) ℝ :=
    (MSReal q p S).submatrix (rowEmbed (q := q) (p := p)) (colEmbed (q := q) (p := p))
  have hfrob_zp : frobInner (boolMat (plZpPred q p)) B = (q : ℝ) ^ 2 * (S.card : ℝ) :=
    frobInner_plZp_submatrix_MSReal hqp hS
  have hsub_op : matOpNorm B ≤ matOpNorm (MSReal q p S) :=
    matOpNorm_submatrix_le (MSReal q p S) rowEmbed colEmbed
      (rowEmbed_injective hp_pos hqp) (colEmbed_injective hp_pos hqp)
  let D : Matrix (PLIdx q p) (PLIdx q p) ℝ := boolMat (plZpPred q p) - boolMat (plPred q p)
  let S_diff := Finset.univ.filter fun ab : PLIdx q p × PLIdx q p => D ab.1 ab.2 ≠ 0
  have hnnz := (plZp_sub_pl_nnz_eq hq2).2
  have hD_frob : |frobInner D B| ≤ (q : ℝ) ^ 4 * matOpNorm (MSReal q p S) := by
    have hsum : frobInner D B = ∑ ab ∈ S_diff, D ab.1 ab.2 * B ab.1 ab.2 := by
      dsimp only [frobInner]
      rw [← Fintype.sum_prod_type (fun ab : PLIdx q p × PLIdx q p => D ab.1 ab.2 * B ab.1 ab.2)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ab _ hnab => ?_
      have h0 : D ab.1 ab.2 = 0 := by
        by_contra hnz
        exact hnab (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      simp [h0]
    rw [hsum]
    have hD_bd : ∀ a b : PLIdx q p, |D a b| ≤ 1 := fun a b => by
      dsimp only [D]
      rw [Matrix.sub_apply]
      dsimp only [boolMat]
      by_cases h1 : plZpPred q p a b = true <;> by_cases h2 : plPred q p a b = true <;>
        simp [h1, h2]
    calc |∑ ab ∈ S_diff, D ab.1 ab.2 * B ab.1 ab.2|
        ≤ ∑ ab ∈ S_diff, |D ab.1 ab.2 * B ab.1 ab.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ab ∈ S_diff, matOpNorm (MSReal q p S) := by
          refine Finset.sum_le_sum fun ab _ => ?_
          rw [abs_mul]
          calc |D ab.1 ab.2| * |B ab.1 ab.2|
              ≤ 1 * matOpNorm B :=
                mul_le_mul (hD_bd ab.1 ab.2) (abs_entry_le_matOpNorm B ab.1 ab.2)
                  (abs_nonneg _) zero_le_one
            _ ≤ matOpNorm (MSReal q p S) := by linarith
      _ = (S_diff.card : ℝ) * matOpNorm (MSReal q p S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) ^ 4 * matOpNorm (MSReal q p S) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnnz) (matOpNorm_nonneg _)
  have hfrob_split : frobInner (boolMat (plZpPred q p)) B =
      frobInner (boolMat (plPred q p)) B + frobInner D B := by
    dsimp only [frobInner, D]
    simp only [Matrix.sub_apply, sub_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hschur_pl := abs_frobInner_le_gamma2Norm_mul_matOpNorm (boolMat (plPred q p)) B
  have hcard : (Fintype.card (PLIdx q p) : ℝ) = (q : ℝ) * (p : ℝ) := by
    simp [PLIdx, Fintype.card_prod]
  have hqp_pos : (0 : ℝ) < (q : ℝ) * (p : ℝ) := by positivity
  rw [hcard, Real.mul_self_sqrt hqp_pos.le] at hschur_pl
  have hS_real : (p : ℝ) < 2 * (S.card : ℝ) := by exact_mod_cast hS_card
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hmul_strict : (q : ℝ) ^ 2 * (p : ℝ) / 2 <
      (q : ℝ) * (p : ℝ) * (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) *
        matOpNorm (MSReal q p S) := by
    have hlin : (q : ℝ) ^ 2 * (p : ℝ) / 2 < (q : ℝ) ^ 2 * (S.card : ℝ) := by
      linarith [mul_lt_mul_of_pos_left hS_real hq2_pos]
    have hsplit_le : (q : ℝ) ^ 2 * (S.card : ℝ) ≤
        ((q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 4) *
          matOpNorm (MSReal q p S) := by
      have h1 : (q : ℝ) ^ 2 * (S.card : ℝ) ≤ |frobInner (boolMat (plPred q p)) B| + |frobInner D B| := by
        rw [← hfrob_zp, hfrob_split]
        exact (le_abs_self _).trans (abs_add_le _ _)
      have h2 : |frobInner (boolMat (plPred q p)) B| ≤
          (q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plPred q p)) * matOpNorm (MSReal q p S) :=
        hschur_pl.trans (mul_le_mul_of_nonneg_left hsub_op
          (mul_nonneg hqp_pos.le (gamma2Norm_nonneg _)))
      linarith
    have hrew : ((q : ℝ) * (p : ℝ) * gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 4) *
        matOpNorm (MSReal q p S) =
        (q : ℝ) * (p : ℝ) * (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) *
          matOpNorm (MSReal q p S) := by
      field_simp [hp_real_pos.ne']
    linarith
  have hdiv_strict : (q : ℝ) / 2 <
      (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) * matOpNorm (MSReal q p S) := by
    nlinarith [hqp_pos, hmul_strict]
  have hpow8 : ((q : ℝ) / 2) ^ 8 <
      ((gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) * matOpNorm (MSReal q p S)) ^ 8 :=
    pow_lt_pow_left₀ hdiv_strict (by positivity) (by decide)
  rw [mul_pow] at hpow8
  have hpert_nn : 0 ≤ (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) ^ 8 := by
    have : 0 ≤ gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ) :=
      add_nonneg (gamma2Norm_nonneg _) (by positivity)
    exact pow_nonneg this 8
  have hlt2 : ((q : ℝ) / 2) ^ 8 <
      (gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ)) ^ 8 * (4 * (q : ℝ) ^ 7) :=
    lt_of_lt_of_le hpow8 (mul_le_mul_of_nonneg_left hop8.le hpert_nn)
  have hq7_pos : (0 : ℝ) < 4 * (q : ℝ) ^ 7 := by positivity
  have hdiv2 : ((q : ℝ) / 2) ^ 8 / (4 * (q : ℝ) ^ 7) = (q : ℝ) / 1024 := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hq_ne]
    ring
  rw [gt_iff_lt, ← hdiv2, div_lt_iff₀ hq7_pos]
  exact hlt2

/-- **Theorem 4 (Part 2b, Cube-Root Regime `8 * q ^ 3 ≤ p`):**
Whenever `p` is prime, `1 ≤ q`, and `8 * q ^ 3 ≤ p`,
`gamma2Norm (boolMat (plPred q p)) ^ 8 > q / 65536` (`γ₂(PL) > (1/4) q^{1/8}`), via the sharp
integer-power inequality `(3/8)^8 = 6561/16777216 < 16384/16777216 = 1/1024`. -/
theorem pl_gamma2Norm_cube_root_gt {q p : ℕ} (hp : p.Prime) (hq1 : 1 ≤ q) (hq3 : 8 * q ^ 3 ≤ p) :
    gamma2Norm (boolMat (plPred q p)) ^ 8 > (q : ℝ) / 65536 := by
  have hq2 : q ^ 2 ≤ p := le_trans (by nlinarith : q ^ 2 ≤ 8 * q ^ 3) hq3
  have hpert := pl_gamma2Norm_add_pert_gt hp hq1 hq2
  by_contra hle
  push Not at hle
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let R : ℝ := Real.sqrt (Real.sqrt (Real.sqrt ((q : ℝ) / 65536)))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR8 : R ^ 8 = (q : ℝ) / 65536 := by
    have h2 : R ^ 2 = Real.sqrt (Real.sqrt ((q : ℝ) / 65536)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h4 : R ^ 4 = Real.sqrt ((q : ℝ) / 65536) := by
      calc R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt ((q : ℝ) / 65536))) ^ 2 := by rw [h2]
        _ = Real.sqrt ((q : ℝ) / 65536) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc R ^ 8 = (R ^ 4) ^ 2 := by ring
      _ = (Real.sqrt ((q : ℝ) / 65536)) ^ 2 := by rw [h4]
      _ = (q : ℝ) / 65536 := Real.sq_sqrt (by positivity)
  have hγ_le_R : gamma2Norm (boolMat (plPred q p)) ≤ R := by
    have h8 : gamma2Norm (boolMat (plPred q p)) ^ 8 ≤ R ^ 8 := by rw [hR8]; exact hle
    by_contra hgt
    push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt hR_nn (by decide : 8 ≠ 0)
    linarith
  have hq3_le : (q : ℝ) ^ 3 / (p : ℝ) ≤ R / 2 := by
    have h18 : (q : ℝ) ^ 3 / (p : ℝ) ≤ 1 / 8 := by
      have hq3_real : 8 * (q : ℝ) ^ 3 ≤ (p : ℝ) := by exact_mod_cast hq3
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      linarith
    have h18_le_R2 : (1 / 8 : ℝ) ≤ R / 2 := by
      have h8 : ((1 / 8 : ℝ)) ^ 8 ≤ (R / 2) ^ 8 := by
        rw [div_pow, div_pow, hR8]
        linarith [hq_ge1]
      by_contra hgt
      push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (by positivity) (by decide : 8 ≠ 0)
      linarith
    linarith
  have hsum_le : gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ) ≤ 3 / 2 * R := by
    linarith
  have hsum_nn : 0 ≤ gamma2Norm (boolMat (plPred q p)) + (q : ℝ) ^ 3 / (p : ℝ) :=
    add_nonneg (gamma2Norm_nonneg _) (by positivity)
  have hpow8 := pow_le_pow_left₀ hsum_nn hsum_le 8
  rw [mul_pow, hR8] at hpow8
  have hbad : (3 / 2 : ℝ) ^ 8 * ((q : ℝ) / 65536) < (q : ℝ) / 1024 := by
    have hnum : (3 / 2 : ℝ) ^ 8 / 65536 = 6561 / 16777216 := by norm_num
    linarith [hq_ge1]
  linarith

/-! ## Section 4: `Theorem 3` (Sharp `n₀ = 133`), `Corollaries 6–8`, & `Corollary 10` (`IIP_t`) -/

/- Prime parameter for `Theorem 3` at input size `n`: Bertrand prime in `(2^{k-1}, 2^k]` for
`k = (2 * n - 1) / 3` when `n ≥ 133`, or `2` for `n < 133`. -/
private noncomputable def thm3Prime (n : ℕ) : ℕ :=
  if _hn : 133 ≤ n then
    let k := (2 * n - 1) / 3
    Nat.find (Nat.exists_prime_lt_and_le_two_mul (2 ^ (k - 1)) (Nat.two_pow_pos _).ne')
  else 2

private theorem thm3Prime_spec {n : ℕ} (hn : 133 ≤ n) :
    let p := thm3Prime n
    let k := (2 * n - 1) / 3
    p.Prime ∧ 2 ^ (k - 1) < p ∧ p ≤ 2 ^ k := by
  dsimp only [thm3Prime]
  rw [dite_eq_left_of_eq_true (eq_true hn)]
  set k := (2 * n - 1) / 3
  have hk_pos : 1 ≤ k := by omega
  have hs := Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (2 ^ (k - 1)) (Nat.two_pow_pos _).ne')
  refine ⟨hs.1, hs.2.1, ?_⟩
  calc Nat.find _ ≤ 2 * 2 ^ (k - 1) := hs.2.2
    _ = 2 ^ k := by
      conv_rhs => rw [show k = k - 1 + 1 by omega, pow_succ]
      ring

private theorem thm3Prime_two (n : ℕ) (hn : ¬ 133 ≤ n) : thm3Prime n = 2 := by
  dsimp only [thm3Prime]
  rw [dite_eq_right_of_eq_false (eq_false hn)]

/- Quotient parameter `q_n = Nat.sqrt (thm3Prime n)`. -/
private noncomputable def thm3Q (n : ℕ) : ℕ :=
  Nat.sqrt (thm3Prime n)

private theorem thm3_q_bounds {n : ℕ} (hn : 133 ≤ n) :
    1 ≤ thm3Q n ∧ thm3Q n ^ 2 ≤ thm3Prime n ∧
      thm3Q n * thm3Prime n ≤ 2 ^ n ∧
      2 ^ n * 1024 ^ 4 < thm3Q n ^ 4 := by
  obtain ⟨hp, hp_lo, hp_hi⟩ := thm3Prime_spec hn
  set k := (2 * n - 1) / 3
  set p := thm3Prime n
  set q := thm3Q n
  have hq2 : q ^ 2 ≤ p := by dsimp only [q, thm3Q]; simpa [sq] using Nat.sqrt_le p
  have hq_succ : p < (q + 1) ^ 2 := by dsimp only [q, thm3Q]; simpa [sq] using Nat.lt_succ_sqrt p
  have hk_ge : 88 ≤ k := by omega
  have hp_ge_287 : 2 ^ 87 < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp_lo
  have hq_ge_15 : 15 ≤ q := by
    by_contra hlt
    have h14 : q + 1 ≤ 15 := by omega
    have hsq : (q + 1) ^ 2 ≤ 225 := by nlinarith
    have h2 : 225 ≤ 2 ^ 87 := by decide
    omega
  have hq1 : 1 ≤ q := by omega
  have hqp_le : q * p ≤ 2 ^ n := by
    have hsq : (q * p) ^ 2 < (2 ^ n) ^ 2 := by
      have h3k : 3 * k ≤ 2 * n - 1 := by omega
      calc (q * p) ^ 2 = q ^ 2 * p ^ 2 := by ring
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hq2
        _ = p ^ 3 := by ring
        _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hp_hi 3
        _ = 2 ^ (3 * k) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) h3k
        _ < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = (2 ^ n) ^ 2 := by rw [← pow_mul]; ring_nf
    by_contra hgt
    have h2n : 2 ^ n ≤ q * p := by omega
    have h2n_sq : (2 ^ n) ^ 2 ≤ (q * p) ^ 2 := Nat.pow_le_pow_left h2n 2
    omega
  have hq4_gt : 2 ^ n * 1024 ^ 4 < q ^ 4 := by
    have h15q : 15 * (q + 1) ≤ 16 * q := by omega
    have h1 : 225 * 2 ^ (k - 1) < 256 * q ^ 2 := by
      calc 225 * 2 ^ (k - 1) < 225 * p := Nat.mul_lt_mul_of_pos_left hp_lo (by decide)
        _ < 225 * (q + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hq_succ (by decide)
        _ = (15 * (q + 1)) ^ 2 := by ring
        _ ≤ (16 * q) ^ 2 := Nat.pow_le_pow_left h15q 2
        _ = 256 * q ^ 2 := by ring
    have h2 : 50625 * 2 ^ (2 * (k - 1)) < 65536 * q ^ 4 := by
      have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      calc 50625 * 2 ^ (2 * (k - 1))
          = (225 * 2 ^ (k - 1)) ^ 2 := by rw [mul_pow, ← pow_mul]; ring_nf
        _ < (256 * q ^ 2) ^ 2 := hsq
        _ = 65536 * q ^ 4 := by ring
    have hexp : 56 + n ≤ 15 + 2 * (k - 1) := by
      by_cases h133 : n = 133
      · subst h133; decide
      · by_cases h134 : n = 134
        · subst h134; decide
        · omega
    have hpow2 : 2 ^ (56 + n) ≤ 2 ^ (15 + 2 * (k - 1)) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hbig : 65536 * (2 ^ n * 1024 ^ 4) < 65536 * q ^ 4 := by
      calc 65536 * (2 ^ n * 1024 ^ 4)
          = 2 ^ (56 + n) := by
            rw [show 1024 = 2 ^ 10 by decide, show 65536 = 2 ^ 16 by decide, ← pow_mul,
              ← pow_add, ← pow_add]
            congr 1; omega
        _ ≤ 2 ^ (15 + 2 * (k - 1)) := hpow2
        _ = 32768 * 2 ^ (2 * (k - 1)) := by
            rw [pow_add]
            congr 1
        _ < 50625 * 2 ^ (2 * (k - 1)) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        _ < 65536 * q ^ 4 := h2
    exact (Nat.mul_lt_mul_left (by decide : 0 < 65536)).mp hbig
  exact ⟨hq1, hq2, hqp_le, hq4_gt⟩

/-- Sharp negative-control check at `n = 132`: at the worst-case Bertrand prime lower edge
`p = 2 ^ 86 + 1 ∈ (2 ^ 86, 2 ^ 87]`, `q = Nat.sqrt p = 2 ^ 43` satisfies
`q ^ 4 ≤ 1024 ^ 4 * 2 ^ 132`. -/
theorem theorem3_sharp_threshold_132_negctrl :
    (Nat.sqrt (2 ^ 86 + 1)) ^ 4 ≤ 1024 ^ 4 * 2 ^ 132 := by
  have hsq : Nat.sqrt (2 ^ 86 + 1) ≤ 2 ^ 43 := by
    by_contra hgt
    have hge : 2 ^ 43 + 1 ≤ Nat.sqrt (2 ^ 86 + 1) := by omega
    have h2 : (2 ^ 43 + 1) ^ 2 ≤ Nat.sqrt (2 ^ 86 + 1) ^ 2 := Nat.pow_le_pow_left hge 2
    have hle : (Nat.sqrt (2 ^ 86 + 1)) ^ 2 ≤ 2 ^ 86 + 1 := by
      rw [sq]
      exact Nat.sqrt_le (2 ^ 86 + 1)
    have hlt : 2 ^ 86 + 1 < (2 ^ 43 + 1) ^ 2 := by
      have : (2 ^ 43) ^ 2 = 2 ^ 86 := by rw [← pow_mul]
      nlinarith [show 0 < 2 ^ 43 from Nat.two_pow_pos 43]
    omega
  calc (Nat.sqrt (2 ^ 86 + 1)) ^ 4 ≤ (2 ^ 43) ^ 4 := Nat.pow_le_pow_left hsq 4
    _ = 2 ^ 172 := by rw [← pow_mul]
    _ = 1024 ^ 4 * 2 ^ 132 := by
        rw [show 1024 = 2 ^ 10 by decide, ← pow_mul, ← pow_add]

/-- Canonical bijection `Fin (q * p) ≃ PLIdx q p`. -/
private def plIdxEquiv (q p : ℕ) : Fin (q * p) ≃ PLIdx q p :=
  finProdFinEquiv.symm

/-- Standard recursive bit-decoder from `ℕ` to `Fin n → Bool`, inverting `finBoolToNat` on `< 2^n`. -/
private def natToFinBool : ∀ {n : ℕ}, ℕ → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n + 1, k, i =>
      if hi : i.val < n then natToFinBool (k % 2 ^ n) ⟨i.val, hi⟩
      else decide (2 ^ n ≤ k)

private theorem finBoolToNat_natToFinBool :
    ∀ {n k : ℕ}, k < 2 ^ n → finBoolToNat (natToFinBool (n := n) k) = k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, k, hk => by
      dsimp only [finBoolToNat]
      have hhead : (fun i : Fin n => natToFinBool (n := n + 1) k i.castSucc) =
          natToFinBool (n := n) (k % 2 ^ n) := by
        funext i
        dsimp only [natToFinBool]
        simp [i.isLt]
      have htail : natToFinBool (n := n + 1) k (Fin.last n) = decide (2 ^ n ≤ k) := by
        dsimp only [natToFinBool]
        simp
      rw [hhead, htail, finBoolToNat_natToFinBool (Nat.mod_lt k (Nat.two_pow_pos n))]
      by_cases hk2 : 2 ^ n ≤ k
      · simp only [hk2, decide_true, ↓reduceIte]
        have hmod : k % 2 ^ n = k - 2 ^ n := by
          have hk_lt : k - 2 ^ n < 2 ^ n := by
            have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
            omega
          have hsub : k = 2 ^ n * 1 + (k - 2 ^ n) := by omega
          conv_lhs => rw [hsub, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt hk_lt
        omega
      · simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.mod_eq_of_lt (by omega)

/-- Explicit `2 ^ n × 2 ^ n` Boolean predicate family for **Theorem 3** (`n ≥ 133` embeds
`PLZp (thm3Q n) (thm3Prime n)` via `padBoolFn`, `n < 133` embeds `PLZp 1 2`). -/
noncomputable def theorem3Pred (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) → Bool :=
  if _hn : 133 ≤ n then
    padBoolFn (n := n) (plIdxEquiv (thm3Q n) (thm3Prime n))
      (plZpPred (thm3Q n) (thm3Prime n))
  else if _hn2 : 1 ≤ n then
    padBoolFn (n := n) (plIdxEquiv 1 2) (plZpPred 1 2)
  else fun _ _ => false

/-- Communication family wrapping `theorem3Pred`. -/
noncomputable def theorem3Family : CommFamily where
  X := fun n => Fin n → Bool
  Y := fun n => Fin n → Bool
  finX := fun _ => inferInstance
  finY := fun _ => inferInstance
  inputBits := id
  cardX_le := fun n => by simp
  cardY_le := fun n => by simp
  fn := theorem3Pred

/-- **Theorem 3 (`γ₂` Lower Bound `‖M_n‖_{γ_2} > 2^{n / 32}` for `n ≥ 133`):**
For every `n ≥ 133`, `gamma2Norm (boolMat (theorem3Pred n)) ^ 32 > (2 : ℝ) ^ n`. -/
theorem theorem3_gamma2Norm_pow32_gt {n : ℕ} (hn : 133 ≤ n) :
    gamma2Norm (boolMat (theorem3Pred n)) ^ 32 > (2 : ℝ) ^ n := by
  have ⟨hq1, hq2, hqp_le, hq4_gt⟩ := thm3_q_bounds hn
  have ⟨hp, _, _⟩ := thm3Prime_spec hn
  have hqp : thm3Q n ≤ thm3Prime n := le_trans (by nlinarith) hq2
  have hplzp_8 := plZp_gamma2Norm_eighth_gt hp hq1 hqp
  let f : PLIdx (thm3Q n) (thm3Prime n) → (Fin n → Bool) := fun a =>
    natToFinBool (n := n) ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm a).val
  have hsubmat : (boolMat (theorem3Pred n)).submatrix f f =
      boolMat (plZpPred (thm3Q n) (thm3Prime n)) := by
    ext a b
    dsimp only [Matrix.submatrix_apply, boolMat, theorem3Pred]
    rw [dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only [padBoolFn, f]
    have ha_lt : ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm a).val <
        thm3Q n * thm3Prime n :=
      ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm a).isLt
    have hb_lt : ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm b).val <
        thm3Q n * thm3Prime n :=
      ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm b).isLt
    have ha_2n : ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm a).val < 2 ^ n :=
      lt_of_lt_of_le ha_lt hqp_le
    have hb_2n : ((plIdxEquiv (thm3Q n) (thm3Prime n)).symm b).val < 2 ^ n :=
      lt_of_lt_of_le hb_lt hqp_le
    simp only [finBoolToNat_natToFinBool ha_2n, finBoolToNat_natToFinBool hb_2n,
      ha_lt, hb_lt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
  have hle : gamma2Norm (boolMat (plZpPred (thm3Q n) (thm3Prime n))) ≤
      gamma2Norm (boolMat (theorem3Pred n)) := by
    rw [← hsubmat]
    exact gamma2Norm_submatrix_le _ f f
  have h8_le : gamma2Norm (boolMat (plZpPred (thm3Q n) (thm3Prime n))) ^ 8 ≤
      gamma2Norm (boolMat (theorem3Pred n)) ^ 8 :=
    pow_le_pow_left₀ (gamma2Norm_nonneg _) hle 8
  have hgt8 : (thm3Q n : ℝ) / 1024 < gamma2Norm (boolMat (theorem3Pred n)) ^ 8 :=
    lt_of_lt_of_le hplzp_8 h8_le
  have hpow4 := pow_lt_pow_left₀ hgt8 (by positivity) (by decide : 4 ≠ 0)
  have hq4_real : (2 : ℝ) ^ n * 1024 ^ 4 < (thm3Q n : ℝ) ^ 4 := by exact_mod_cast hq4_gt
  have hdiv : (2 : ℝ) ^ n < ((thm3Q n : ℝ) / 1024) ^ 4 := by
    rw [div_pow]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1024 ^ 4)]
    exact hq4_real
  have h32 : (gamma2Norm (boolMat (theorem3Pred n)) ^ 8) ^ 4 =
      gamma2Norm (boolMat (theorem3Pred n)) ^ 32 := by ring
  linarith

/-- **Theorem 3 (`R^{10}` Upper Bound & `InCoRPcc`):**
`theorem3Family` admits a public-coin one-sided error randomized protocol of cost
`≤ 12 * (Nat.log 2 (n + 1) + 1) + 48 = O(log n)` (`InCoRPcc theorem3Family`). -/
theorem theorem3_hasCoRPCost (n : ℕ) :
    HasCoRPCost (theorem3Family.fn n) (12 * Nat.log 2 (n + 2) + 60) := by
  classical
  dsimp only [theorem3Family, theorem3Pred]
  by_cases hn : 133 ≤ n
  · rw [dite_eq_left_of_eq_true (eq_true hn)]
    have ⟨hq1, hq2, _⟩ := thm3_q_bounds hn
    have ⟨hp, _, hp_hi⟩ := thm3Prime_spec hn
    have hbase := plZp_hasPrivCoRPCost hq1 hq2
    have hpad := padBoolFn_hasPrivCoRPCost (n := n) (plIdxEquiv (thm3Q n) (thm3Prime n)) hbase
    have hpub := hasPrivCoRPCost_to_hasCoRPCost hpad
    set L := Nat.log 2 (2 * thm3Prime n) + 1
    have hL_pos : 1 ≤ L := by omega
    have hbits := crtPrimeBits_le hL_pos
    have hL_le : L ≤ 2 * n + 2 := by
      have hp_pow : 2 * thm3Prime n ≤ 2 ^ ((2 * n - 1) / 3 + 1) := by
        calc 2 * thm3Prime n ≤ 2 * 2 ^ ((2 * n - 1) / 3) := Nat.mul_le_mul_left 2 hp_hi
          _ = 2 ^ ((2 * n - 1) / 3 + 1) := by rw [pow_succ]; ring
      have hp_nz : 2 * thm3Prime n ≠ 0 := by have := hp.pos; omega
      have hlog : Nat.log 2 (2 * thm3Prime n) ≤ (2 * n - 1) / 3 + 1 :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          (le_trans (Nat.pow_log_le_self 2 hp_nz) hp_pow)
      omega
    have hlogL : Nat.log 2 L ≤ Nat.log 2 (2 * (n + 2)) := Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (2 * (n + 2)) ≤ Nat.log 2 (n + 2) + 1 := by
      have hpow : 2 ^ Nat.log 2 (2 * (n + 2)) < 2 ^ (Nat.log 2 (n + 2) + 2) := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
        calc 2 ^ Nat.log 2 (2 * (n + 2))
            ≤ 2 * (n + 2) := Nat.pow_log_le_self 2 (by omega)
          _ < 2 * 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
          _ = 2 ^ (Nat.log 2 (n + 2) + 2) := by rw [← pow_succ']
      exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)
    have hcost_le : (3 * crtPrimeBits L + 1) + 2 ≤ 12 * Nat.log 2 (n + 2) + 60 := by omega
    obtain ⟨π, hcost, htrue, hfalse⟩ := hpub
    exact ⟨π, le_trans hcost hcost_le, htrue, hfalse⟩
  · rw [dite_eq_right_of_eq_false (eq_false hn)]
    by_cases hn2 : 1 ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true hn2)]
      have hbase := plZp_hasPrivCoRPCost (q := 1) (p := 2) (by decide) (by decide)
      have hpad := padBoolFn_hasPrivCoRPCost (n := n) (plIdxEquiv 1 2) hbase
      have hpub := hasPrivCoRPCost_to_hasCoRPCost hpad
      have hL : crtPrimeBits (Nat.log 2 (2 * 2) + 1) ≤ 18 := by
        have h := crtPrimeBits_le (by decide : 1 ≤ Nat.log 2 (2 * 2) + 1)
        have : Nat.log 2 (Nat.log 2 (2 * 2) + 1) = 1 := by decide
        omega
      have hcost_le : (3 * crtPrimeBits (Nat.log 2 (2 * 2) + 1) + 1) + 2 ≤
          12 * Nat.log 2 (n + 2) + 60 := by omega
      obtain ⟨π, hcost, htrue, hfalse⟩ := hpub
      exact ⟨π, le_trans hcost hcost_le, htrue, hfalse⟩
    · rw [dite_eq_right_of_eq_false (eq_false hn2)]
      have hpriv : HasPrivCoRPCost (fun (_ _ : Fin n → Bool) => false) 0 := by
        refine ⟨⟨1, 1, by decide, by decide, .leaf false⟩, le_rfl, ?_, ?_⟩
        · intro _ _ h; cases h
        · intro _ _ _
          dsimp only [countFin]
          simp [PNP.CHHS23PointLineCRTProtocolCore.PrivCommTree.eval]
      obtain ⟨π, hcost, htrue, hfalse⟩ := hasPrivCoRPCost_to_hasCoRPCost hpriv
      exact ⟨π, by omega, htrue, hfalse⟩

/-- `theorem3Family ∈ InCoRPcc` (`R^{10}(theorem3Family) = O(log n)`). -/
theorem theorem3_in_corpcc : InCoRPcc theorem3Family := by
  refine ⟨fun n => 12 * Nat.log 2 (n + 2) + 60, ?_, theorem3_hasCoRPCost⟩
  refine ⟨60, 1, fun n => ?_⟩
  dsimp only [theorem3Family, id]
  rw [pow_one]
  omega

/-- **Corollary 6 (`γ̃₂^{1/3}(M_n) ≤ poly(n)` vs. Exact `γ₂(M_n) > 2^{n/32}`):**
For every `n : ℕ`, `theorem3Family.fn n` has `1/3`-approximate factorization norm at most
`2 ^ 60 * (n + 2) ^ 12` (`O(n^{12})`), exponentially separated from `‖M_n‖_{γ_2} > 2^{n/32}` for
all `n ≥ 133`, resolving Linial–Shraibman (STOC '07) Question 1. -/
theorem corollary6_approxGamma2_poly_vs_gamma2_exp (n : ℕ) :
    (∃ B : Matrix (Fin n → Bool) (Fin n → Bool) ℝ,
      (∀ x y, |B x y - boolMat (theorem3Family.fn n) x y| ≤ (1 : ℝ) / 3) ∧
      gamma2Norm B ≤ (2 : ℝ) ^ 60 * ((n : ℝ) + 2) ^ 12) ∧
    (133 ≤ n → gamma2Norm (boolMat (theorem3Family.fn n)) ^ 32 > (2 : ℝ) ^ n) := by
  refine ⟨?_, fun hn => theorem3_gamma2Norm_pow32_gt hn⟩
  obtain ⟨B, herr, hB⟩ := hasBPPCost_approxGamma2Norm_le (hasCoRP_to_hasBPP (theorem3_hasCoRPCost n))
  refine ⟨B, herr, hB.trans ?_⟩
  have hlog : (2 : ℕ) ^ (12 * Nat.log 2 (n + 2) + 60) ≤ 2 ^ 60 * (n + 2) ^ 12 := by
    calc 2 ^ (12 * Nat.log 2 (n + 2) + 60)
        = 2 ^ 60 * (2 ^ Nat.log 2 (n + 2)) ^ 12 := by rw [pow_add, mul_comm 12 _, pow_mul]; ring
      _ ≤ 2 ^ 60 * (n + 2) ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 12)
  exact_mod_cast hlog

/-- **Corollaries 7 & 8 (`D^{eq}(M_n) ≥ Ω(n)` and `UP^{eq}(M_n) ≥ Ω(n)`):**
For every `n ≥ 133`, any `UP^{eq}` protocol (`m` nondeterministic bits and depth `d`) solving
`theorem3Family.fn n` must satisfy `64 * (m + d) > n` (hence `D^{eq}(M_n) ≥ n / 64` and
`UP^{eq}(M_n) ≥ n / 64`), recovering CLV '19 and resolving PSS '23 Questions 2 & 3. -/
theorem corollaries7_8_upeq_linear_lb {n m d : ℕ} (hn : 133 ≤ n)
    (hup : HasUPeqCost (theorem3Family.fn n) m d) :
    n < 64 * (m + d) := by
  have hgamma := gamma2Norm_hasUPeqCost_le hup
  have h32 := theorem3_gamma2Norm_pow32_gt hn
  have h2m3d : (2 : ℝ) ^ m * (3 : ℝ) ^ d ≤ (4 : ℝ) ^ (m + d) := by
    have h24 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h34 : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
    calc (2 : ℝ) ^ m * (3 : ℝ) ^ d ≤ (4 : ℝ) ^ m * (4 : ℝ) ^ d :=
          mul_le_mul h24 h34 (by positivity) (by positivity)
      _ = (4 : ℝ) ^ (m + d) := (pow_add _ _ _).symm
  have hpow32 : gamma2Norm (boolMat (theorem3Family.fn n)) ^ 32 ≤ (2 : ℝ) ^ (64 * (m + d)) := by
    have hle4 : gamma2Norm (boolMat (theorem3Family.fn n)) ≤ (4 : ℝ) ^ (m + d) := hgamma.trans h2m3d
    have h32' := pow_le_pow_left₀ (gamma2Norm_nonneg _) hle4 32
    calc gamma2Norm (boolMat (theorem3Family.fn n)) ^ 32
        ≤ ((4 : ℝ) ^ (m + d)) ^ 32 := h32'
      _ = (2 : ℝ) ^ (64 * (m + d)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          congr 1; ring
  have h2n_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (64 * (m + d)) := lt_of_lt_of_le h32 hpow32
  have h2nat : 2 ^ n < 2 ^ (64 * (m + d)) := by exact_mod_cast h2n_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2nat

/-- Deterministic `D^{eq}(M_n)` corollary: `∀ n ≥ 133, HasDeqCost (theorem3Family.fn n) d → n < 64 * d`. -/
theorem corollary_clv19_deq_linear_lb {n d : ℕ} (hn : 133 ≤ n)
    (hdeq : HasDeqCost (theorem3Family.fn n) d) :
    n < 64 * d := by
  simpa using corollaries7_8_upeq_linear_lb hn (hasDeqCost_to_hasUPeqCost hdeq)

/-- **Corollary 10 (`IIP_t` for `t ≥ 3`, resolving Sherif '21):**
For every `t ≥ 3` and `n ≥ 4`, `IIP_t (2 ^ n)` has `R^{10}` communication cost
`≤ (t + 1) * (2 * Nat.log 2 (t * 4 ^ n + 1) + 20) + 1 = O(t log n)` while satisfying
`gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 24 > 2 ^ (n - 7) / 65536^3` (specifically
`gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 24 > 2 ^ n / 2 ^ 55`, and `^ 32 > 2 ^ n` for all
`n ≥ 208`), exponentially separating `γ₂(IIP_t)` from `R^{10}(IIP_t)` and contrasting with
`Remark 11` (`γ₂(IIP_2 m) ≤ 27`). -/
theorem corollary10_iip_ge3_separation {t n : ℕ} (ht : 3 ≤ t) (hn : 4 ≤ n) :
    gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 24 > (2 : ℝ) ^ n / (2 : ℝ) ^ 55 ∧
    HasCoRPCost (iipPred t (2 ^ n))
      ((t + 1) * crtPrimeBits (Nat.log 2 (t * (2 ^ n) ^ 2 + 1) + 1) + 1) := by
  have hm1 : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  refine ⟨?_, ?_⟩
  · -- Pick Bertrand prime `p ∈ (2^{n-1}, 2^n]` and `q = ⌊(p / 8)^{1/3}⌋`.
    obtain ⟨p, hp, hp_lo, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) (Nat.two_pow_pos _).ne'
    have hp_hi : p ≤ 2 ^ n := by
      calc p ≤ 2 * 2 ^ (n - 1) := hp_le
        _ = 2 ^ n := by
          conv_rhs => rw [show n = n - 1 + 1 by omega, pow_succ]
          ring
    have hex_cbrt : ∃ r : ℕ, p / 8 < (r + 1) ^ 3 :=
      ⟨p / 8, by
        have : 1 ≤ (p / 8 + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos (p / 8))
        calc p / 8 < p / 8 + 1 := Nat.lt_succ_self _
          _ ≤ (p / 8 + 1) * (p / 8 + 1) ^ 2 := Nat.le_mul_of_pos_right _ this
          _ = (p / 8 + 1) ^ 3 := by ring⟩
    classical
    let q : ℕ := Nat.find hex_cbrt
    have hq_succ : p / 8 < (q + 1) ^ 3 := Nat.find_spec hex_cbrt
    have hp_gt8 : 8 ≤ p := by
      have h8 : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0] at hq_succ
      omega
    have hq3_le : 8 * q ^ 3 ≤ p := by
      have hlt : q ^ 3 ≤ p / 8 := by
        have hspec := Nat.find_min hex_cbrt (m := q - 1) (by omega)
        push Not at hspec
        simpa [show q - 1 + 1 = q by omega] using hspec
      omega
    have hpl_sub : gamma2Norm (boolMat (plPred q p)) ≤
        gamma2Norm (boolMat (iipPred t (2 ^ n))) := by
      have hp_2n : p ≤ 2 ^ n := hp_hi
      have hq_2n : q ≤ 2 ^ n := by
        have hq_le : q ≤ 8 * q ^ 3 := by
          calc q ≤ q ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) q
            _ ≤ 8 * q ^ 3 := by omega
        omega
      let embA : PLIdx q p → IIPDom t (2 ^ n) := iip3ToIIP ht ∘ plToIIP3Alice hq_2n hp_2n
      let embB : PLIdx q p → IIPDom t (2 ^ n) := iip3ToIIP ht ∘ plToIIP3Bob hq_2n hp_2n
      have hsub : (boolMat (iipPred t (2 ^ n))).submatrix embA embB = boolMat (plPred q p) := by
        ext a b
        dsimp only [Matrix.submatrix_apply, boolMat, embA, embB, Function.comp_apply]
        rw [iip3_embed_iip_ge3 ht, pl_embed_iip3 hq_2n hp_2n]
      rw [← hsub]
      exact gamma2Norm_submatrix_le _ embA embB
    have hpl8 := pl_gamma2Norm_cube_root_gt hp hq1 hq3_le
    have h8_le : gamma2Norm (boolMat (plPred q p)) ^ 8 ≤
        gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 8 :=
      pow_le_pow_left₀ (gamma2Norm_nonneg _) hpl_sub 8
    have hgt8 : (q : ℝ) / 65536 < gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 8 :=
      lt_of_lt_of_le hpl8 h8_le
    have h24 := pow_lt_pow_left₀ hgt8 (by positivity) (by decide : 3 ≠ 0)
    have h2n_q3 : 2 ^ n < 128 * q ^ 3 := by
      have hp_2n : 2 ^ (n - 1) < p := hp_lo
      have hq_2q : q + 1 ≤ 2 * q := by omega
      calc 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
            ring
        _ < 2 * p := Nat.mul_lt_mul_of_pos_left hp_2n (by decide)
        _ ≤ 2 * (8 * (p / 8 + 1)) := by omega
        _ ≤ 16 * (q + 1) ^ 3 := by omega
        _ ≤ 16 * (2 * q) ^ 3 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hq_2q 3)
        _ = 128 * q ^ 3 := by ring
    have h2n_real : (2 : ℝ) ^ n / (2 : ℝ) ^ 55 < ((q : ℝ) / 65536) ^ 3 := by
      rw [div_pow]
      have h65536 : (65536 : ℝ) ^ 3 = (2 : ℝ) ^ 48 := by norm_num
      rw [h65536]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2n_r : (2 : ℝ) ^ n < 128 * (q : ℝ) ^ 3 := by exact_mod_cast h2n_q3
      calc (2 : ℝ) ^ n * (2 : ℝ) ^ 48 < (128 * (q : ℝ) ^ 3) * (2 : ℝ) ^ 48 :=
            mul_lt_mul_of_pos_right h2n_r (by positivity)
        _ = (q : ℝ) ^ 3 * (2 : ℝ) ^ 55 := by norm_num; ring
    have hpow24 : (gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 8) ^ 3 =
        gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 24 := by ring
    linarith
  · exact hasPrivCoRPCost_to_hasCoRPCost (iip_hasPrivCoRPCost t (2 ^ n) (by omega) hm1)

end PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
