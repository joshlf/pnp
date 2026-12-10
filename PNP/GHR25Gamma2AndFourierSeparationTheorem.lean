/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CommunicationComplexityClassesCore
import PNP.GHR25RankOneEqualityCore
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.XORCommFourierSparsityCore

/-!
# `γ₂(RankOne_n) = 2^{Ω(n)}`, `BPP₀^{cc} ⊈ P^{Eq}`, & Spectral-Norm/PDT Separations (`GHR '25`)

This module formalizes the analytic `γ₂`-norm separation, Equality-oracle impossibility, and
Fourier / parity decision tree corollaries from Sections 3 and 5.2 of Mika Göös, Nathaniel Harms,
and Artur Riazanov (*Equality Is Far Weaker Than Constant-Cost Communication*,
*APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`):

1. **SVD-Free Spectral Trace Lower Bound (`Lemma 8`, `Section 1`):**
   - Proves `‖M‖_F^6 ≤ N^2 · tr((Mᵀ M)^2) · γ₂(M)^2` (and square-root form
     `γ₂(M) ≥ ‖M‖_F^3 / (N · √tr((Mᵀ M)^2))`) using `Matrix.IsHermitian.spectral_theorem` on
     `Mᵀ * M`, two finite Cauchy–Schwarz steps on `λ_k`, trace cyclicity, and the Schur-product
     dual pairing `|frobInner M B| ≤ N · γ₂(M) · ‖B‖`.
2. **Exact `4th`-Moment Counting & `γ₂(RankOne_n) = 2^{Ω(n)}` (`Theorem 9`, `Section 2`):**
   - Expresses `tr((Mᵀ M)^2) = 2^{n^2} · T_count(n)` counting rank-`≤ 1` triples
     `(R₁, R₂, R₃)` whose `𝔽₂`-sum `R₁ ⊕ R₂ ⊕ R₃` also has rank `≤ 1`.
   - Bounds structured non-general-position triples by `6 · 3^n · 2^{4n}` and general-position
     triples (using distinct nonzero `3 × 3` submatrix rows/columns and `b · aᵀ` uniqueness) by
     `9 · 2^{4n}`, yielding `tr((Mᵀ M)^2) ≤ 15 · 2^{n^2} · 3^n · 2^{4n}`.
   - Derives `(9 / 320) · (4 / 3)^n ≤ γ₂(RankOne_n)^2` for all `n ≥ 3` and the strict threshold
     `1 < γ₂(RankOne_n)` for all `n ≥ 10`.
3. **Theorem 4 (`BPP₀^{cc} ⊈ P^{Eq}`) & Exact `D^{Eq}(RankOne_n) = Θ(n)` (`Section 3`):**
   - Combines `Theorem 9` with `γ₂(M) ≤ 3^{D^{Eq}(M)}` (`gamma2Norm_detEq_le`) to prove
     `n ≤ 8 · d + 12` (hence `n ≤ 12 · d + 18`) for every depth-`d` `D^{Eq}` protocol solving
     `rankOneComm n`, proving `rankOneFamily ∉ P^{Eq}` and `coRP₀^{cc} ⊆ BPP₀^{cc} ⊈ P^{Eq}`.
4. **Approximate vs. Exact Spectral Norm & Parity Decision Trees (`Corollaries 18–19`, `Section 4`):**
   - Establishes the exact XOR Fourier `L₁`-norm bridge (`γ₂(M_{g ∘ ⊕}) ≤ ‖ĝ‖₁` and
     `‖ĝ‖₁ ≤ γ₂(B)` for XOR-averaged approximations `B` via `hadamardMat` conjugation).
   - Instantiates the `ε`-parameterized `BPP`-to-`γ̃₂` approximation at `(55 / 64)^8 < 3 / 10 < 1 / 3`
     to separate `‖f̂‖₁,_{< 1/3} ≤ 2^64` from `‖f̂‖₁ ≥ √(9 / 320 · (4 / 3)^n)` (`Corollary 18`),
     and bounds affine-cell `L₁` mass (`≤ 1` per cell) to obtain exponential deterministic
     parity-decision-tree leaf lower bounds `(9 / 320) · (4 / 3)^n ≤ (T.leaves)^2` (`Corollary 19`).

## References

- Mika Göös, Nathaniel Harms, and Artur Riazanov (2025), *Equality Is Far Weaker Than
  Constant-Cost Communication*, *APPROX/RANDOM 2025*, LIPIcs Vol. 353, pp. 58:1–58:14,
  `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.58`.
- Arkadev Chattopadhyay, Shachar Lovett, and Marc Vinyals (2019), *Equality alone does not simulate
  randomness*, *34th CCC*, LIPIcs Vol. 137, pp. 14:1–14:11.
- Tsutomu Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023), *Separation of the
  Factorization Norm and Randomized Communication Complexity*, *38th CCC*, LIPIcs Vol. 264,
  pp. 1:1–1:16.
-/

set_option autoImplicit false

namespace PNP.GHR25Gamma2AndFourierSeparationTheorem

open scoped BigOperators Matrix
open PNP.FiniteSearch (Assignment)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost
  HasCoRPCost CommFamily PolylogCost InBPPcc InCoRPcc)
open PNP.CHHS23PointLineCRTProtocolCore (boolMat DetEqProtocol HasDeqCost)
open PNP.SpectralSensitivityAdv1EquivCore (vecNormSq vecNorm vecNormSq_eq_dotProduct
  vecNormSq_nonneg vecNorm_nonneg vecNorm_sq vecNormSq_smul dotProduct_sq_le_vecNormSq_mul
  vecNormSq_mulVec matOpNorm matOpNorm_nonneg matOpNorm_le_of_mulVec matOpNorm_diagonal_le
  vecNormSq_mulVec_of_ortho matOpNorm_conj_of_symm_invol isHermitian_col_eigenvector frobInner)
open PNP.HadamardSchurGamma2ApproxDegCore (hadamardSign hadamardMat hadamardMat_symm
  hadamardMat_mul_self colMaxNorm colMaxNorm_nonneg colMaxNorm_le_of_forall gamma2Norm
  gamma2Norm_le_of_factor)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem (abs_frobInner_le_gamma2Norm_mul_matOpNorm
  gamma2Norm_nonneg gamma2Norm_smul gamma2Norm_sum_le gamma2Norm_detEq_le)
open PNP.XORCommFourierSparsityCore (vecZero vecXor vecXor_comm vecXor_cancel_left
  sum_xor_shift f2Dot walshSignF walshCharF fourierCoeff fourier_inversion boolZeroOne
  xorLift xorMatrix ParityDT AffineCell AffineSubspacePartition
  pdt_to_affineSubspacePartition pdt_to_affineSubspacePartition_spec)
open PNP.GHR25RankOneEqualityCore (unflatMat flatMat rectMat IsRankOneBoolMat
  isRankOneBoolMat_iff_rows_eq rankOneBool rankOneBool_eq_true_iff rankOneComm
  rankOneCount one_le_rankOneCount three_mul_two_pow_le_four_mul_rankOneCount
  thirtyone_mul_two_pow_le_thirtytwo_mul_rankOneCount card_rankOneComm_ones
  frobNormSq_rankOneComm hasBPPCost_rankOne_eps hasDeqCost_rankOne_le_two_n
  InBPP0cc InCoRP0cc InPEqcc rankOneFamily rankOneFamily_in_coRP0cc rankOneFamily_in_BPP0cc)

/-! ## Section 1: SVD-Free Spectral Trace Lower Bound (`Lemma 8`) -/

private theorem frobInner_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M B : Matrix ι κ ℝ) :
    frobInner M B = Matrix.trace (Mᵀ * B) := by
  dsimp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_eq_trace_transpose_mul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (∑ i : ι, ∑ j : ι, M i j ^ 2) = Matrix.trace (Mᵀ * M) := by
  have h : (∑ i : ι, ∑ j : ι, M i j ^ 2) = frobInner M M := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, frobInner_eq_trace_transpose_mul]

private theorem isHermitian_transpose_mul_self {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) : (Mᵀ * M).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private theorem two_cauchy_schwarz_sqrt_cube {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (hnn : ∀ k, 0 ≤ lam k) :
    (∑ k : ι, lam k) ^ 3 ≤
      (∑ k : ι, Real.sqrt (lam k)) ^ 2 * (∑ k : ι, lam k ^ 2) := by
  let S1 : ℝ := ∑ k : ι, lam k
  let S12 : ℝ := ∑ k : ι, Real.sqrt (lam k)
  let S2 : ℝ := ∑ k : ι, lam k ^ 2
  let S32 : ℝ := ∑ k : ι, Real.sqrt (lam k) * lam k
  change S1 ^ 3 ≤ S12 ^ 2 * S2
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun k _ => hnn k
  have hS12_nn : 0 ≤ S12 := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hS1_0 : S1 = 0
  · rw [hS1_0]
    norm_num
    exact mul_nonneg (sq_nonneg _) hS2_nn
  have hS1_pos : 0 < S1 := lt_of_le_of_ne hS1_nn (Ne.symm hS1_0)
  have hcs2 : S32 ^ 2 ≤ S1 * S2 := by
    have hdot : (fun k : ι => Real.sqrt (lam k)) ⬝ᵥ lam = S32 := rfl
    have hn1 : vecNormSq (fun k : ι => Real.sqrt (lam k)) = S1 := by
      dsimp only [vecNormSq, S1]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Real.sq_sqrt (hnn k)
    have hn2 : vecNormSq lam = S2 := rfl
    rw [← hdot, ← hn1, ← hn2]
    exact dotProduct_sq_le_vecNormSq_mul _ _
  let u : ι → ℝ := fun k => Real.sqrt (Real.sqrt (lam k))
  let v : ι → ℝ := fun k => u k * Real.sqrt (lam k)
  have huv : u ⬝ᵥ v = S1 := by
    dsimp only [dotProduct, u, v, S1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq1 : Real.sqrt (Real.sqrt (lam k)) * Real.sqrt (Real.sqrt (lam k)) =
        Real.sqrt (lam k) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    calc Real.sqrt (Real.sqrt (lam k)) * (Real.sqrt (Real.sqrt (lam k)) * Real.sqrt (lam k))
        = (Real.sqrt (Real.sqrt (lam k)) * Real.sqrt (Real.sqrt (lam k))) *
            Real.sqrt (lam k) := by ring
      _ = Real.sqrt (lam k) * Real.sqrt (lam k) := by rw [hsq1]
      _ = lam k := Real.mul_self_sqrt (hnn k)
  have hnu : vecNormSq u = S12 := by
    dsimp only [vecNormSq, u, S12]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hnv : vecNormSq v = S32 := by
    dsimp only [vecNormSq, v, S32]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hnn k)]
  have hcs1 : S1 ^ 2 ≤ S12 * S32 := by
    rw [← huv, ← hnu, ← hnv]
    exact dotProduct_sq_le_vecNormSq_mul u v
  have hpow4 : S1 ^ 4 ≤ S12 ^ 2 * (S1 * S2) := by
    have hsq1 : (S1 ^ 2) ^ 2 ≤ (S12 * S32) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S1) hcs1 2
    calc S1 ^ 4 = (S1 ^ 2) ^ 2 := by ring
      _ ≤ S12 ^ 2 * S32 ^ 2 := by rw [mul_pow] at hsq1; exact hsq1
      _ ≤ S12 ^ 2 * (S1 * S2) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S12)
  have hmul : S1 * S1 ^ 3 ≤ S1 * (S12 ^ 2 * S2) := by
    calc S1 * S1 ^ 3 = S1 ^ 4 := by ring
      _ ≤ S12 ^ 2 * (S1 * S2) := hpow4
      _ = S1 * (S12 ^ 2 * S2) := by ring
  exact le_of_mul_le_mul_left hmul hS1_pos

/-- **Lemma 8 (Göös–Harms–Riazanov 2025 / Göös–Pitassi–Watson / ABKRT Spectral Trace Lower
Bound, Polynomial Form):**
For every real square matrix `M : Matrix ι ι ℝ` on a nonempty finite type `ι` (`N = |ι|`),
`‖M‖_F^6 ≤ N^2 · tr((Mᵀ M)^2) · γ₂(M)^2` without invoking SVD. -/
theorem lemma8_gamma2_sq_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    (∑ i : ι, ∑ j : ι, M i j ^ 2) ^ 3 ≤
      (Fintype.card ι : ℝ) ^ 2 * Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) * gamma2Norm M ^ 2 := by
  let A : Matrix ι ι ℝ := Mᵀ * M
  have hA : A.IsHermitian := isHermitian_transpose_mul_self M
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hA.eigenvalues
  have hUtU : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUUt : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hA.spectral_theorem
    have hUstar : star U = Uᵀ := rfl
    simpa [U, lam, hUstar] using hs
  have hlam_nn : ∀ k : ι, 0 ≤ lam k := by
    intro k
    obtain ⟨hv_norm, hv_eig⟩ := isHermitian_col_eigenvector hA k
    let v : ι → ℝ := fun i => U i k
    have hquad : v ⬝ᵥ (A *ᵥ v) = lam k := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, ← vecNormSq_eq_dotProduct, hv_norm, mul_one]
    have hmv : vecNormSq (M *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := vecNormSq_mulVec M v
    rw [← hquad, ← hmv]
    exact vecNormSq_nonneg _
  let sigma : ι → ℝ := fun k => if lam k = 0 then 0 else (Real.sqrt (lam k))⁻¹
  let B : Matrix ι ι ℝ := M * U * Matrix.diagonal sigma * Uᵀ
  have hB_norm : matOpNorm B ≤ 1 := by
    refine matOpNorm_le_of_mulVec zero_le_one fun z => ?_
    let u : ι → ℝ := Uᵀ *ᵥ z
    let d : ι → ℝ := Matrix.diagonal sigma *ᵥ u
    let y : ι → ℝ := U *ᵥ d
    have hBz : B *ᵥ z = M *ᵥ y := by
      dsimp only [B, y, d, u]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hy_sq : vecNormSq (B *ᵥ z) = ∑ k : ι, lam k * (sigma k * u k) ^ 2 := by
      rw [hBz, vecNormSq_mulVec]
      change y ⬝ᵥ (A *ᵥ y) = _
      have hAy : A *ᵥ y = U *ᵥ (Matrix.diagonal lam *ᵥ d) := by
        have hUU : Uᵀ *ᵥ (U *ᵥ d) = d := by
          rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
        have h1 : A *ᵥ y = (U * Matrix.diagonal lam) *ᵥ (Uᵀ *ᵥ (U *ᵥ d)) := by
          rw [hspec]
          dsimp only [y]
          rw [← Matrix.mulVec_mulVec]
        rw [h1, hUU, ← Matrix.mulVec_mulVec]
      rw [hAy]
      dsimp only [y]
      have hortho : (U *ᵥ d) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ d)) =
          d ⬝ᵥ (Matrix.diagonal lam *ᵥ d) := by
        calc (U *ᵥ d) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ d))
            = (d ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ d)) := by
                rw [← Matrix.mulVec_transpose]
                rfl
          _ = d ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ d))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
          _ = d ⬝ᵥ ((Uᵀ * U) *ᵥ (Matrix.diagonal lam *ᵥ d)) := by rw [Matrix.mulVec_mulVec]
          _ = d ⬝ᵥ (Matrix.diagonal lam *ᵥ d) := by rw [hUtU, Matrix.one_mulVec]
      rw [hortho]
      simp only [dotProduct, Matrix.mulVec_diagonal, d]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hle_u : vecNormSq (B *ᵥ z) ≤ vecNormSq u := by
      rw [hy_sq]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : lam k = 0
      · simp [hk, sigma, sq_nonneg]
      · have hkpos : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm hk)
        have hsq : Real.sqrt (lam k) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
        have hval : lam k * (sigma k * u k) ^ 2 = u k ^ 2 := by
          dsimp only [sigma]
          simp only [hk, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt (hlam_nn k)]
          field_simp [hk]
        rw [hval]
    have hu_norm : vecNormSq u = vecNormSq z := by
      have hUT : Uᵀᵀ * Uᵀ = 1 := by simpa using hUUt
      exact vecNormSq_mulVec_of_ortho hUT z
    rw [vecNorm, vecNorm, one_mul]
    exact Real.sqrt_le_sqrt (hle_u.trans hu_norm.le)
  have hfrob_B : frobInner M B = ∑ k : ι, Real.sqrt (lam k) := by
    rw [frobInner_eq_trace_transpose_mul]
    have hMB : Mᵀ * B = U * Matrix.diagonal (fun k => lam k * sigma k) * Uᵀ := by
      calc Mᵀ * B = (Mᵀ * M) * (U * (Matrix.diagonal sigma * Uᵀ)) := by
            simp only [B, Matrix.mul_assoc]
        _ = (U * Matrix.diagonal lam) * ((Uᵀ * U) * (Matrix.diagonal sigma * Uᵀ)) := by
            change A * _ = _
            rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal sigma) * Uᵀ := by
            rw [hUtU, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => lam k * sigma k) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
    rw [hMB, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : lam k = 0
    · simp [hk, sigma]
    · have hkpos : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm hk)
      dsimp only [sigma]
      simp only [hk, ↓reduceIte]
      have hsq : Real.sqrt (lam k) ^ 2 = lam k := Real.sq_sqrt (hlam_nn k)
      field_simp [Real.sqrt_pos.mpr hkpos |>.ne']
      exact hsq.symm
  have htr1 : (∑ i : ι, ∑ j : ι, M i j ^ 2) = ∑ k : ι, lam k := by
    rw [frobSq_eq_trace_transpose_mul M]
    change Matrix.trace A = _
    rw [hspec, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have htr2 : Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) = ∑ k : ι, lam k ^ 2 := by
    change Matrix.trace (A * A) = _
    have hAA : A * A = U * Matrix.diagonal (fun k => lam k ^ 2) * Uᵀ := by
      calc A * A = (U * Matrix.diagonal lam) * ((Uᵀ * U) * (Matrix.diagonal lam * Uᵀ)) := by
            rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ := by
            rw [hUtU, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => lam k ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext k; ring
    rw [hAA, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have hfrob_ineq : |∑ k : ι, Real.sqrt (lam k)| ≤
      (Fintype.card ι : ℝ) * gamma2Norm M := by
    have h1 := abs_frobInner_le_gamma2Norm_mul_matOpNorm M B
    rw [hfrob_B] at h1
    have hN : Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) =
        (Fintype.card ι : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hmid : Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) *
        gamma2Norm M * matOpNorm B ≤ (Fintype.card ι : ℝ) * gamma2Norm M * 1 := by
      rw [hN]
      exact mul_le_mul_of_nonneg_left hB_norm
        (mul_nonneg (Nat.cast_nonneg _) (gamma2Norm_nonneg M))
    linarith [h1.trans hmid]
  have hsq_ineq : (∑ k : ι, Real.sqrt (lam k)) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * gamma2Norm M ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hfrob_ineq 2
    rw [sq_abs, mul_pow] at hpow
    exact hpow
  have htr2_nn : 0 ≤ ∑ k : ι, lam k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hcs := two_cauchy_schwarz_sqrt_cube lam hlam_nn
  rw [htr1, htr2]
  calc (∑ k : ι, lam k) ^ 3
      ≤ (∑ k : ι, Real.sqrt (lam k)) ^ 2 * (∑ k : ι, lam k ^ 2) := hcs
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 * gamma2Norm M ^ 2) * (∑ k : ι, lam k ^ 2) :=
        mul_le_mul_of_nonneg_right hsq_ineq htr2_nn
    _ = (Fintype.card ι : ℝ) ^ 2 * (∑ k : ι, lam k ^ 2) * gamma2Norm M ^ 2 := by ring

/-- **Lemma 8 (Square-Root Form):** when `0 < tr((Mᵀ M)^2)`,
`(‖M‖_F)^3 / (N · √(tr((Mᵀ M)^2))) ≤ γ₂(M)`. -/
theorem lemma8_gamma2_lower {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (htr : 0 < Matrix.trace ((Mᵀ * M) * (Mᵀ * M))) :
    let frobSq : ℝ := ∑ i : ι, ∑ j : ι, M i j ^ 2
    let tr4 : ℝ := Matrix.trace ((Mᵀ * M) * (Mᵀ * M))
    (Real.sqrt frobSq) ^ 3 / ((Fintype.card ι : ℝ) * Real.sqrt tr4) ≤ gamma2Norm M := by
  intro frobSq tr4
  have hsq := lemma8_gamma2_sq_lower M
  have hden_pos : 0 < (Fintype.card ι : ℝ) * Real.sqrt tr4 :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.sqrt_pos.mpr htr)
  have hfrob_nn : 0 ≤ frobSq :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow2 : (Real.sqrt frobSq ^ 3 / ((Fintype.card ι : ℝ) * Real.sqrt tr4)) ^ 2 ≤
      gamma2Norm M ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : (Real.sqrt frobSq ^ 3) ^ 2 = frobSq ^ 3 := by
      calc (Real.sqrt frobSq ^ 3) ^ 2 = (Real.sqrt frobSq ^ 2) ^ 3 := by ring
        _ = frobSq ^ 3 := by rw [Real.sq_sqrt hfrob_nn]
    have h2 : ((Fintype.card ι : ℝ) * Real.sqrt tr4) ^ 2 =
        (Fintype.card ι : ℝ) ^ 2 * tr4 := by
      rw [mul_pow, Real.sq_sqrt htr.le]
    rw [h1, h2]
    linarith [hsq]
  have hL_nn : 0 ≤ Real.sqrt frobSq ^ 3 / ((Fintype.card ι : ℝ) * Real.sqrt tr4) := by
    positivity
  have hR_nn : 0 ≤ gamma2Norm M := gamma2Norm_nonneg M
  nlinarith

/-! ## Section 2: `4th`-Moment Counting & `γ₂(RankOne_n) = 2^{Ω(n)}` (`Theorem 9`) -/

private abbrev BoolMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) Bool

private def xorBoolMat {n : ℕ} (A B : BoolMat n) : BoolMat n :=
  fun i j => xor (A i j) (B i j)

private def rowSupp {n : ℕ} (R : BoolMat n) : Fin n → Bool :=
  fun i => decide (∃ c : Fin n, R i c = true)

private def colSupp {n : ℕ} (R : BoolMat n) : Fin n → Bool :=
  fun j => decide (∃ r : Fin n, R r j = true)

private theorem isRankOneBoolMat_eq_rectMat_supp {n : ℕ} {R : BoolMat n}
    (hR : IsRankOneBoolMat R) :
    R = rectMat (rowSupp R) (colSupp R) := by
  obtain ⟨a, b, hab⟩ := hR
  ext i j
  dsimp only [rectMat]
  rw [hab i j]
  cases ha : a i <;> cases hb : b j
  · simp [hab, ha, hb, rowSupp, colSupp]
  · simp [hab, ha, hb, rowSupp, colSupp]
  · simp [hab, ha, hb, rowSupp, colSupp]
  · have hr : rowSupp R i = true := decide_eq_true ⟨j, by rw [hab, ha, hb]; rfl⟩
    have hc : colSupp R j = true := decide_eq_true ⟨i, by rw [hab, ha, hb]; rfl⟩
    rw [hr, hc]

private theorem rowSupp_xor_eq_of_not_mem {n : ℕ} (R₁ R₂ R₃ : BoolMat n)
    {r₀ : Fin n} (h3 : rowSupp R₃ r₀ = false) :
    ∀ c, xorBoolMat R₁ (xorBoolMat R₂ R₃) r₀ c = xorBoolMat R₁ R₂ r₀ c := by
  intro c
  dsimp only [xorBoolMat, rowSupp] at h3 ⊢
  have hr0 : R₃ r₀ c = false := by
    by_contra hnt
    have ht : R₃ r₀ c = true := Bool.eq_true_of_not_eq_false hnt
    have htr : decide (∃ c, R₃ r₀ c = true) = true := decide_eq_true_eq.mpr ⟨c, ht⟩
    rw [h3] at htr
    cases htr
  simp [hr0]

private theorem colSupp_xor_eq_of_not_mem {n : ℕ} (R₁ R₂ R₃ : BoolMat n)
    {c₀ : Fin n} (h3 : colSupp R₃ c₀ = false) :
    ∀ r, xorBoolMat R₁ (xorBoolMat R₂ R₃) r c₀ = xorBoolMat R₁ R₂ r c₀ := by
  intro r
  dsimp only [xorBoolMat, colSupp] at h3 ⊢
  have hc0 : R₃ r c₀ = false := by
    by_contra hnt
    have ht : R₃ r c₀ = true := Bool.eq_true_of_not_eq_false hnt
    have htr : decide (∃ r, R₃ r c₀ = true) = true := decide_eq_true_eq.mpr ⟨r, ht⟩
    rw [h3] at htr
    cases htr
  simp [hc0]

private def subsetBool {n : ℕ} (A B : Fin n → Bool) : Prop :=
  ∀ i : Fin n, A i = true → B i = true

private def disjointBool {n : ℕ} (A B : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ¬ (A i = true ∧ B i = true)

private theorem card_subsetBool_pairs_le {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (hS : ∀ p ∈ S, subsetBool p.1 p.2) :
    S.card ≤ 3 ^ n := by
  let f : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Fin 3) := fun p i =>
    match p.1 i, p.2 i with
    | false, false => 0
    | false, true => 1
    | true, true => 2
    | true, false => 0
  have hinj : Set.InjOn f S := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hs₁ := hS (a₁, b₁) h₁
    have hs₂ := hS (a₂, b₂) h₂
    apply Prod.ext <;> funext i
    · have hi := congrFun heq i
      have hb₁ := hs₁ i
      have hb₂ := hs₂ i
      dsimp only [f] at hi
      cases ha1 : a₁ i <;> cases hc1 : b₁ i <;> cases ha2 : a₂ i <;> cases hc2 : b₂ i <;>
        simp_all
    · have hi := congrFun heq i
      have hb₁ := hs₁ i
      have hb₂ := hs₂ i
      dsimp only [f] at hi
      cases ha1 : a₁ i <;> cases hc1 : b₁ i <;> cases ha2 : a₂ i <;> cases hc2 : b₂ i <;>
        simp_all
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

private theorem card_disjointBool_pairs_le {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool)))
    (hS : ∀ p ∈ S, disjointBool p.1 p.2) :
    S.card ≤ 3 ^ n := by
  let f : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Fin 3) := fun p i =>
    match p.1 i, p.2 i with
    | false, false => 0
    | true, false => 1
    | false, true => 2
    | true, true => 0
  have hinj : Set.InjOn f S := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hd₁ := hS (a₁, b₁) h₁
    have hd₂ := hS (a₂, b₂) h₂
    apply Prod.ext <;> funext i
    · have hi := congrFun heq i
      have hb₁ := hd₁ i
      have hb₂ := hd₂ i
      dsimp only [f] at hi
      cases ha1 : a₁ i <;> cases hc1 : b₁ i <;> cases ha2 : a₂ i <;> cases hc2 : b₂ i <;>
        simp_all
    · have hi := congrFun heq i
      have hb₁ := hd₁ i
      have hb₂ := hd₂ i
      dsimp only [f] at hi
      cases ha1 : a₁ i <;> cases hc1 : b₁ i <;> cases ha2 : a₂ i <;> cases hc2 : b₂ i <;>
        simp_all
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

private theorem card_good_triples_with_pair_pred_le {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) (hS : S.card ≤ 3 ^ n)
    (T : Finset (BoolMat n × BoolMat n × BoolMat n))
    (hT : ∀ t ∈ T, IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      (rowSupp t.1, rowSupp t.2.1) ∈ S) :
    T.card ≤ 3 ^ n * 2 ^ (4 * n) := by
  let enc : (BoolMat n × BoolMat n × BoolMat n) →
      ((Fin n → Bool) × (Fin n → Bool)) ×
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    fun t => ((rowSupp t.1, rowSupp t.2.1),
      (colSupp t.1, colSupp t.2.1, rowSupp t.2.2, colSupp t.2.2))
  have hinj : Set.InjOn enc T := by
    intro ⟨R₁, R₂, R₃⟩ h₁ ⟨R₁', R₂', R₃'⟩ h₂ heq
    have hr1 := hT (R₁, R₂, R₃) h₁
    have hr2 := hT (R₁', R₂', R₃') h₂
    rcases Prod.mk.inj heq with ⟨hrows, hrest⟩
    rcases Prod.mk.inj hrows with ⟨hrA1, hrA2⟩
    rcases Prod.mk.inj hrest with ⟨hrB1, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hrB2, hrest3⟩
    rcases Prod.mk.inj hrest3 with ⟨hrA3, hrB3⟩
    dsimp only at hr1 hr2 hrA1 hrA2 hrB1 hrB2 hrA3 hrB3
    have e1 : R₁ = R₁' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.1, isRankOneBoolMat_eq_rectMat_supp hr2.1,
        hrA1, hrB1]
    have e2 : R₂ = R₂' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.2.1, isRankOneBoolMat_eq_rectMat_supp hr2.2.1,
        hrA2, hrB2]
    have e3 : R₃ = R₃' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.2.2.1, isRankOneBoolMat_eq_rectMat_supp hr2.2.2.1,
        hrA3, hrB3]
    rw [e1, e2, e3]
  have hmem : ∀ t ∈ T, enc t ∈ (S ×ˢ (Finset.univ : Finset
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))) := by
    intro ⟨R₁, R₂, R₃⟩ ht
    exact Finset.mem_product.mpr ⟨(hT _ ht).2.2.2, Finset.mem_univ _⟩
  have hle := Finset.card_le_card_of_injOn enc hmem hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hpow : 2 ^ n * (2 ^ n * (2 ^ n * 2 ^ n)) = 2 ^ (4 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; ring
  rw [hpow] at hle
  exact hle.trans (Nat.mul_le_mul_right _ hS)

private theorem card_good_triples_with_col_pred_le {n : ℕ}
    (S : Finset ((Fin n → Bool) × (Fin n → Bool))) (hS : S.card ≤ 3 ^ n)
    (T : Finset (BoolMat n × BoolMat n × BoolMat n))
    (hT : ∀ t ∈ T, IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      (colSupp t.1, colSupp t.2.1) ∈ S) :
    T.card ≤ 3 ^ n * 2 ^ (4 * n) := by
  let enc : (BoolMat n × BoolMat n × BoolMat n) →
      ((Fin n → Bool) × (Fin n → Bool)) ×
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    fun t => ((colSupp t.1, colSupp t.2.1),
      (rowSupp t.1, rowSupp t.2.1, rowSupp t.2.2, colSupp t.2.2))
  have hinj : Set.InjOn enc T := by
    intro ⟨R₁, R₂, R₃⟩ h₁ ⟨R₁', R₂', R₃'⟩ h₂ heq
    have hr1 := hT (R₁, R₂, R₃) h₁
    have hr2 := hT (R₁', R₂', R₃') h₂
    rcases Prod.mk.inj heq with ⟨hcols, hrest⟩
    rcases Prod.mk.inj hcols with ⟨hrB1, hrB2⟩
    rcases Prod.mk.inj hrest with ⟨hrA1, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hrA2, hrest3⟩
    rcases Prod.mk.inj hrest3 with ⟨hrA3, hrB3⟩
    dsimp only at hr1 hr2 hrB1 hrB2 hrA1 hrA2 hrA3 hrB3
    have e1 : R₁ = R₁' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.1, isRankOneBoolMat_eq_rectMat_supp hr2.1,
        hrA1, hrB1]
    have e2 : R₂ = R₂' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.2.1, isRankOneBoolMat_eq_rectMat_supp hr2.2.1,
        hrA2, hrB2]
    have e3 : R₃ = R₃' := by
      rw [isRankOneBoolMat_eq_rectMat_supp hr1.2.2.1, isRankOneBoolMat_eq_rectMat_supp hr2.2.2.1,
        hrA3, hrB3]
    rw [e1, e2, e3]
  have hmem : ∀ t ∈ T, enc t ∈ (S ×ˢ (Finset.univ : Finset
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)))) := by
    intro ⟨R₁, R₂, R₃⟩ ht
    exact Finset.mem_product.mpr ⟨(hT _ ht).2.2.2, Finset.mem_univ _⟩
  have hle := Finset.card_le_card_of_injOn enc hmem hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hpow : 2 ^ n * (2 ^ n * (2 ^ n * 2 ^ n)) = 2 ^ (4 * n) := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; ring
  rw [hpow] at hle
  exact hle.trans (Nat.mul_le_mul_right _ hS)

private def genPosBool {n : ℕ} (A₁ A₂ : Fin n → Bool) : Prop :=
  (∃ i, A₁ i = true ∧ A₂ i = false) ∧
  (∃ j, A₁ j = true ∧ A₂ j = true) ∧
  (∃ k, A₁ k = false ∧ A₂ k = true)

private theorem not_genPosBool_iff {n : ℕ} (A₁ A₂ : Fin n → Bool) :
    ¬ genPosBool A₁ A₂ ↔
      subsetBool A₁ A₂ ∨ subsetBool A₂ A₁ ∨ disjointBool A₁ A₂ := by
  dsimp only [genPosBool, subsetBool, disjointBool]
  constructor
  · intro h
    by_cases h1 : ∀ i, A₁ i = true → A₂ i = true
    · exact Or.inl h1
    · by_cases h2 : ∀ k, A₂ k = true → A₁ k = true
      · exact Or.inr (Or.inl h2)
      · right; right
        push Not at h1 h2
        rcases h1 with ⟨i, hi1, hi2⟩
        rcases h2 with ⟨k, hk2, hk1⟩
        intro j ⟨hj1, hj2⟩
        exact h ⟨⟨i, hi1, Bool.eq_false_iff.mpr hi2⟩, ⟨j, hj1, hj2⟩,
          ⟨k, Bool.eq_false_iff.mpr hk1, hk2⟩⟩
  · rintro (h1 | h2 | h3) ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩, ⟨k, hk1, hk2⟩⟩
    · have := h1 i hi1; rw [hi2] at this; cases this
    · have := h2 k hk2; rw [hk1] at this; cases this
    · exact h3 j ⟨hj1, hj2⟩

private theorem genPos_submatrix_three_rows_distinct {n : ℕ} {R₁ R₂ : BoolMat n}
    (hR1 : IsRankOneBoolMat R₁) (hR2 : IsRankOneBoolMat R₂)
    (hrow : genPosBool (rowSupp R₁) (rowSupp R₂))
    (hcol : genPosBool (colSupp R₁) (colSupp R₂)) :
    let i := hrow.1.choose
    let j := hrow.2.1.choose
    let k := hrow.2.2.choose
    let i' := hcol.1.choose
    let j' := hcol.2.1.choose
    let k' := hcol.2.2.choose
    -- Reversed `{i', j', k'}` order yields `J₃ ⊕ I₃`.
    (∀ (r c : Fin 3),
      let rs : Fin 3 → Fin n := ![i, j, k]
      let csRev : Fin 3 → Fin n := ![k', j', i']
      xorBoolMat R₁ R₂ (rs r) (csRev c) = decide (r ≠ c)) := by
  intro i j k i' j' k' r c rs csRev
  have e1 := isRankOneBoolMat_eq_rectMat_supp hR1
  have e2 := isRankOneBoolMat_eq_rectMat_supp hR2
  have hi : rowSupp R₁ i = true ∧ rowSupp R₂ i = false := hrow.1.choose_spec
  have hj : rowSupp R₁ j = true ∧ rowSupp R₂ j = true := hrow.2.1.choose_spec
  have hk : rowSupp R₁ k = false ∧ rowSupp R₂ k = true := hrow.2.2.choose_spec
  have hi' : colSupp R₁ i' = true ∧ colSupp R₂ i' = false := hcol.1.choose_spec
  have hj' : colSupp R₁ j' = true ∧ colSupp R₂ j' = true := hcol.2.1.choose_spec
  have hk' : colSupp R₁ k' = false ∧ colSupp R₂ k' = true := hcol.2.2.choose_spec
  have h1 : ∀ r c, R₁ r c = (rowSupp R₁ r && colSupp R₁ c) := fun r c => by
    conv_lhs => rw [e1]
    rfl
  have h2 : ∀ r c, R₂ r c = (rowSupp R₂ r && colSupp R₂ c) := fun r c => by
    conv_lhs => rw [e2]
    rfl
  dsimp only [xorBoolMat]
  rw [h1, h2]
  fin_cases r <;> fin_cases c <;>
    simp [rs, csRev, hi.1, hi.2, hj.1, hj.2, hk.1, hk.2, hi'.1, hi'.2, hj'.1, hj'.2,
      hk'.1, hk'.2]

private theorem genPos_r3_not_contain_all_three_rows {n : ℕ} {R₁ R₂ R₃ : BoolMat n}
    (hR1 : IsRankOneBoolMat R₁) (hR2 : IsRankOneBoolMat R₂) (hR3 : IsRankOneBoolMat R₃)
    (hsum : IsRankOneBoolMat (xorBoolMat R₁ (xorBoolMat R₂ R₃)))
    (hrow : genPosBool (rowSupp R₁) (rowSupp R₂))
    (hcol : genPosBool (colSupp R₁) (colSupp R₂)) :
    let i := hrow.1.choose
    let j := hrow.2.1.choose
    let k := hrow.2.2.choose
    ¬ (rowSupp R₃ i = true ∧ rowSupp R₃ j = true ∧ rowSupp R₃ k = true) := by
  intro i j k ⟨h3i, h3j, h3k⟩
  have hP := genPos_submatrix_three_rows_distinct hR1 hR2 hrow hcol
  set i' := hcol.1.choose
  set j' := hcol.2.1.choose
  set k' := hcol.2.2.choose
  set rs : Fin 3 → Fin n := ![i, j, k]
  set csRev : Fin 3 → Fin n := ![k', j', i']
  have e3 := isRankOneBoolMat_eq_rectMat_supp hR3
  have hR3_val : ∀ (r c : Fin 3), R₃ (rs r) (csRev c) = colSupp R₃ (csRev c) := by
    intro r c
    have hrs : rowSupp R₃ (rs r) = true := by
      fin_cases r <;> simp [rs, h3i, h3j, h3k]
    conv_lhs => rw [e3]
    simp [rectMat, hrs]
  let S : Fin 3 → Fin 3 → Bool := fun r c => xorBoolMat R₁ (xorBoolMat R₂ R₃) (rs r) (csRev c)
  have hS_eq : ∀ r c : Fin 3, S r c = xor (decide (r ≠ c)) (colSupp R₃ (csRev c)) := by
    intro r c
    dsimp only [S, xorBoolMat]
    rw [← Bool.xor_assoc]
    change xor (xorBoolMat R₁ R₂ (rs r) (csRev c)) (R₃ (rs r) (csRev c)) = _
    rw [hP r c, hR3_val r c]
  have hrows := (isRankOneBoolMat_iff_rows_eq _).mp hsum
  -- Out of 3 pairwise distinct `Bool`-valued vectors `S 0, S 1, S 2`, at most one is all-`false`.
  have hS_inj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → S r₁ ≠ S r₂ := by
    intro r₁ r₂ hne heq
    have hc := congrFun heq r₁
    have hs11 : S r₁ r₁ = xor false (colSupp R₃ (csRev r₁)) := by
      simpa using hS_eq r₁ r₁
    have hs21 : S r₂ r₁ = xor true (colSupp R₃ (csRev r₁)) := by
      simpa [hne.symm] using hS_eq r₂ r₁
    rw [hc, hs21] at hs11
    cases hcol : colSupp R₃ (csRev r₁) <;> simp [hcol] at hs11
  have hn01 : ∃ r₁ r₂ : Fin 3, r₁ ≠ r₂ ∧ (∃ c : Fin 3, S r₁ c = true) ∧
      (∃ c : Fin 3, S r₂ c = true) := by
    by_cases hz0 : ∀ c, S 0 c = false
    · refine ⟨1, 2, by decide, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
      · have h1 := hz0 0
        have hS10 : S 1 0 = xor true (colSupp R₃ (csRev 0)) := hS_eq 1 0
        have hS00 : S 0 0 = xor false (colSupp R₃ (csRev 0)) := hS_eq 0 0
        rw [h1] at hS00
        cases hcol0 : colSupp R₃ (csRev 0)
        · simp [hcol0] at hS10; exact hS10
        · simp [hcol0] at hS00
      · have h1 := hz0 0
        have hS20 : S 2 0 = xor true (colSupp R₃ (csRev 0)) := hS_eq 2 0
        have hS00 : S 0 0 = xor false (colSupp R₃ (csRev 0)) := hS_eq 0 0
        rw [h1] at hS00
        cases hcol0 : colSupp R₃ (csRev 0)
        · simp [hcol0] at hS20; exact hS20
        · simp [hcol0] at hS00
    · push Not at hz0
      obtain ⟨c0, hc0⟩ := hz0
      by_cases hz1 : ∀ c, S 1 c = false
      · refine ⟨0, 2, by decide, ⟨c0, Bool.eq_true_of_not_eq_false hc0⟩, ⟨1, ?_⟩⟩
        have h1 := hz1 1
        have hS21 : S 2 1 = xor true (colSupp R₃ (csRev 1)) := hS_eq 2 1
        have hS11 : S 1 1 = xor false (colSupp R₃ (csRev 1)) := hS_eq 1 1
        rw [h1] at hS11
        cases hcol1 : colSupp R₃ (csRev 1)
        · simp [hcol1] at hS21; exact hS21
        · simp [hcol1] at hS11
      · push Not at hz1
        obtain ⟨c1, hc1⟩ := hz1
        exact ⟨0, 1, by decide, ⟨c0, Bool.eq_true_of_not_eq_false hc0⟩,
          ⟨c1, Bool.eq_true_of_not_eq_false hc1⟩⟩
  rcases hn01 with ⟨r₁, r₂, hne12, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  have heq_row := hrows (rs r₁) (rs r₂) ⟨csRev c₁, hc₁⟩ ⟨csRev c₂, hc₂⟩
  exact hS_inj r₁ r₂ hne12 (funext fun c => heq_row (csRev c))

private theorem genPos_r3_not_contain_all_three_cols {n : ℕ} {R₁ R₂ R₃ : BoolMat n}
    (hR1 : IsRankOneBoolMat R₁) (hR2 : IsRankOneBoolMat R₂) (hR3 : IsRankOneBoolMat R₃)
    (hsum : IsRankOneBoolMat (xorBoolMat R₁ (xorBoolMat R₂ R₃)))
    (hrow : genPosBool (rowSupp R₁) (rowSupp R₂))
    (hcol : genPosBool (colSupp R₁) (colSupp R₂)) :
    let i' := hcol.1.choose
    let j' := hcol.2.1.choose
    let k' := hcol.2.2.choose
    ¬ (colSupp R₃ i' = true ∧ colSupp R₃ j' = true ∧ colSupp R₃ k' = true) := by
  intro i' j' k' ⟨h3i, h3j, h3k⟩
  have htr : ∀ (M : BoolMat n), IsRankOneBoolMat M → IsRankOneBoolMat Mᵀ := by
    rintro M ⟨a, b, hab⟩
    exact ⟨b, a, fun r c => by simp [Matrix.transpose_apply, hab c r, Bool.and_comm]⟩
  have hrowT : genPosBool (rowSupp R₁ᵀ) (rowSupp R₂ᵀ) := by
    have hr1 : rowSupp R₁ᵀ = colSupp R₁ := rfl
    have hr2 : rowSupp R₂ᵀ = colSupp R₂ := rfl
    simpa [hr1, hr2] using hcol
  have hcolT : genPosBool (colSupp R₁ᵀ) (colSupp R₂ᵀ) := by
    have hc1 : colSupp R₁ᵀ = rowSupp R₁ := rfl
    have hc2 : colSupp R₂ᵀ = rowSupp R₂ := rfl
    simpa [hc1, hc2] using hrow
  have hsumT : IsRankOneBoolMat (xorBoolMat R₁ᵀ (xorBoolMat R₂ᵀ R₃ᵀ)) := by
    have heq : xorBoolMat R₁ᵀ (xorBoolMat R₂ᵀ R₃ᵀ) = (xorBoolMat R₁ (xorBoolMat R₂ R₃))ᵀ := by
      ext r c; rfl
    rw [heq]; exact htr _ hsum
  have hno := genPos_r3_not_contain_all_three_rows (htr _ hR1) (htr _ hR2) (htr _ hR3)
    hsumT hrowT hcolT
  have eA : rowSupp R₃ᵀ = colSupp R₃ := rfl
  rw [eA] at hno
  exact hno ⟨h3i, h3j, h3k⟩

private theorem genPos_r3_in_nine_candidates {n : ℕ} {R₁ R₂ R₃ : BoolMat n}
    (hR1 : IsRankOneBoolMat R₁) (hR2 : IsRankOneBoolMat R₂) (hR3 : IsRankOneBoolMat R₃)
    (hsum : IsRankOneBoolMat (xorBoolMat R₁ (xorBoolMat R₂ R₃)))
    (hrow : genPosBool (rowSupp R₁) (rowSupp R₂))
    (hcol : genPosBool (colSupp R₁) (colSupp R₂)) :
    let bCand : Fin 3 → Fin n → Bool := fun u r =>
      if u = 0 then rowSupp R₁ r else if u = 1 then rowSupp R₂ r
      else xor (rowSupp R₁ r) (rowSupp R₂ r)
    let aCand : Fin 3 → Fin n → Bool := fun v c =>
      if v = 0 then colSupp R₁ c else if v = 1 then colSupp R₂ c
      else xor (colSupp R₁ c) (colSupp R₂ c)
    ∃ uv : Fin 3 × Fin 3,
      R₃ = xorBoolMat (xorBoolMat R₁ R₂) (rectMat (bCand uv.1) (aCand uv.2)) := by
  intro bCand aCand
  have hnot_r := genPos_r3_not_contain_all_three_rows hR1 hR2 hR3 hsum hrow hcol
  have hnot_c := genPos_r3_not_contain_all_three_cols hR1 hR2 hR3 hsum hrow hcol
  set i := hrow.1.choose
  set j := hrow.2.1.choose
  set k := hrow.2.2.choose
  set i' := hcol.1.choose
  set j' := hcol.2.1.choose
  set k' := hcol.2.2.choose
  have hi : rowSupp R₁ i = true ∧ rowSupp R₂ i = false := hrow.1.choose_spec
  have hj : rowSupp R₁ j = true ∧ rowSupp R₂ j = true := hrow.2.1.choose_spec
  have hk : rowSupp R₁ k = false ∧ rowSupp R₂ k = true := hrow.2.2.choose_spec
  have hi' : colSupp R₁ i' = true ∧ colSupp R₂ i' = false := hcol.1.choose_spec
  have hj' : colSupp R₁ j' = true ∧ colSupp R₂ j' = true := hcol.2.1.choose_spec
  have hk' : colSupp R₁ k' = false ∧ colSupp R₂ k' = true := hcol.2.2.choose_spec
  have e1 := isRankOneBoolMat_eq_rectMat_supp hR1
  have e2 := isRankOneBoolMat_eq_rectMat_supp hR2
  have h1 : ∀ r c, R₁ r c = (rowSupp R₁ r && colSupp R₁ c) := fun r c => by
    conv_lhs => rw [e1]
    rfl
  have h2 : ∀ r c, R₂ r c = (rowSupp R₂ r && colSupp R₂ c) := fun r c => by
    conv_lhs => rw [e2]
    rfl
  have hr_exists : ∃ r₀ : Fin n, rowSupp R₃ r₀ = false ∧
      ∃ v : Fin 3, (∀ c, xorBoolMat R₁ R₂ r₀ c = aCand v c) ∧ ∃ c1, aCand v c1 = true := by
    by_cases hri : rowSupp R₃ i = false
    · refine ⟨i, hri, 0, fun c => ?_, i', ?_⟩
      · dsimp only [xorBoolMat, aCand]; rw [h1, h2]
        simp [hi.1, hi.2]
      · simp [aCand, hi'.1]
    · by_cases hrj : rowSupp R₃ j = false
      · refine ⟨j, hrj, 2, fun c => ?_, i', ?_⟩
        · dsimp only [xorBoolMat, aCand]; rw [h1, h2]
          simp [hj.1, hj.2]
        · simp [aCand, hi'.1, hi'.2]
      · have hrk : rowSupp R₃ k = false := by
          by_contra hnt
          exact hnot_r ⟨Bool.eq_true_of_not_eq_false hri,
            Bool.eq_true_of_not_eq_false hrj, Bool.eq_true_of_not_eq_false hnt⟩
        refine ⟨k, hrk, 1, fun c => ?_, k', ?_⟩
        · dsimp only [xorBoolMat, aCand]; rw [h1, h2]
          simp [hk.1, hk.2]
        · simp [aCand, hk'.2]
  have hc_exists : ∃ c₀ : Fin n, colSupp R₃ c₀ = false ∧
      ∃ u : Fin 3, (∀ r, xorBoolMat R₁ R₂ r c₀ = bCand u r) ∧ ∃ r1, bCand u r1 = true := by
    by_cases hci : colSupp R₃ i' = false
    · refine ⟨i', hci, 0, fun r => ?_, i, ?_⟩
      · dsimp only [xorBoolMat, bCand]; rw [h1, h2]
        simp [hi'.1, hi'.2]
      · simp [bCand, hi.1]
    · by_cases hcj : colSupp R₃ j' = false
      · refine ⟨j', hcj, 2, fun r => ?_, i, ?_⟩
        · dsimp only [xorBoolMat, bCand]; rw [h1, h2]
          simp [hj'.1, hj'.2]
        · simp [bCand, hi.1, hi.2]
      · have hck : colSupp R₃ k' = false := by
          by_contra hnt
          exact hnot_c ⟨Bool.eq_true_of_not_eq_false hci,
            Bool.eq_true_of_not_eq_false hcj, Bool.eq_true_of_not_eq_false hnt⟩
        refine ⟨k', hck, 1, fun r => ?_, k, ?_⟩
        · dsimp only [xorBoolMat, bCand]; rw [h1, h2]
          simp [hk'.1, hk'.2]
        · simp [bCand, hk.2]
  obtain ⟨r₀, hr₀, v, hv_row, ⟨c1, hc1⟩⟩ := hr_exists
  obtain ⟨c₀, hc₀, u, hu_col, ⟨r1, hr1⟩⟩ := hc_exists
  obtain ⟨α, β, hαβ⟩ := hsum
  have hsum_r0 : ∀ c, (α r₀ && β c) = aCand v c := fun c => by
    have he := hαβ r₀ c
    rw [rowSupp_xor_eq_of_not_mem R₁ R₂ R₃ hr₀ c, hv_row c] at he
    exact he.symm
  have hsum_c0 : ∀ r, (α r && β c₀) = bCand u r := fun r => by
    have he := hαβ r c₀
    rw [colSupp_xor_eq_of_not_mem R₁ R₂ R₃ hc₀ r, hu_col r] at he
    exact he.symm
  have hα_r0 : α r₀ = true := by
    have he := hsum_r0 c1
    rw [hc1] at he
    exact ((Bool.and_eq_true (α r₀) (β c1)).mp he).1
  have hβ_c0 : β c₀ = true := by
    have he := hsum_c0 r1
    rw [hr1] at he
    exact ((Bool.and_eq_true (α r1) (β c₀)).mp he).2
  have hsum_eq : xorBoolMat R₁ (xorBoolMat R₂ R₃) = rectMat (bCand u) (aCand v) := by
    ext r c
    rw [hαβ r c]
    have hα_r : α r = bCand u r := by
      have he := hsum_c0 r
      rw [hβ_c0, Bool.and_true] at he
      exact he
    have hβ_c : β c = aCand v c := by
      have he := hsum_r0 c
      rw [hα_r0, Bool.true_and] at he
      exact he
    dsimp only [rectMat]
    rw [hα_r, hβ_c]
  refine ⟨(u, v), ?_⟩
  ext r c
  have hs := congrFun (congrFun hsum_eq r) c
  dsimp only [xorBoolMat] at hs ⊢
  rw [← hs]
  cases R₁ r c <;> cases R₂ r c <;> cases R₃ r c <;> decide

private theorem rankOne_fourth_moment_triples_le (n : ℕ) :
    (Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      IsRankOneBoolMat (xorBoolMat t.1 (xorBoolMat t.2.1 t.2.2))).card ≤
      15 * 3 ^ n * 2 ^ (4 * n) := by
  classical
  let AllT := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
    IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
    IsRankOneBoolMat (xorBoolMat t.1 (xorBoolMat t.2.1 t.2.2))
  let StructT := AllT.filter fun t =>
    ¬ genPosBool (rowSupp t.1) (rowSupp t.2.1) ∨
    ¬ genPosBool (colSupp t.1) (colSupp t.2.1)
  let GenT := AllT.filter fun t =>
    genPosBool (rowSupp t.1) (rowSupp t.2.1) ∧
    genPosBool (colSupp t.1) (colSupp t.2.1)
  have hpart : AllT.card ≤ StructT.card + GenT.card := by
    have hunion : AllT ⊆ StructT ∪ GenT := by
      intro t ht
      by_cases h : genPosBool (rowSupp t.1) (rowSupp t.2.1) ∧
          genPosBool (colSupp t.1) (colSupp t.2.1)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, ?_⟩)
        tauto
    exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  let S_sub := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => subsetBool p.1 p.2
  let S_sup := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => subsetBool p.2 p.1
  let S_disj := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => disjointBool p.1 p.2
  have hS_sup : S_sup.card ≤ 3 ^ n := by
    have hbij : S_sup.card = S_sub.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simpa [S_sup, S_sub] using h
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨a, b⟩ h; exact ⟨(b, a), by simpa [S_sup, S_sub] using h, rfl⟩
    rw [hbij]
    exact card_subsetBool_pairs_le S_sub fun _ h => (Finset.mem_filter.mp h).2
  have hstruct_le : StructT.card ≤ 6 * (3 ^ n * 2 ^ (4 * n)) := by
    let T1 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      subsetBool (rowSupp t.1) (rowSupp t.2.1)
    let T2 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      subsetBool (rowSupp t.2.1) (rowSupp t.1)
    let T3 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      disjointBool (rowSupp t.1) (rowSupp t.2.1)
    let T4 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      subsetBool (colSupp t.1) (colSupp t.2.1)
    let T5 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      subsetBool (colSupp t.2.1) (colSupp t.1)
    let T6 := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
      IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
      disjointBool (colSupp t.1) (colSupp t.2.1)
    have hsub : StructT ⊆ T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 ∪ T6 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htA, hng⟩
      have hspec := (Finset.mem_filter.mp htA).2
      rcases hng with hnr | hnc
      · rw [not_genPosBool_iff] at hnr
        rcases hnr with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩))))
      · rw [not_genPosBool_iff] at hnc
        rcases hnc with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1, hspec.2.1, hspec.2.2.1, h⟩)
    have hT1 : T1.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_pair_pred_le S_sub
        (card_subsetBool_pairs_le S_sub fun _ h => (Finset.mem_filter.mp h).2) T1
        fun t ht => by
          have hs := (Finset.mem_filter.mp ht).2
          exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    have hT2 : T2.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_pair_pred_le S_sup hS_sup T2 fun t ht => by
        have hs := (Finset.mem_filter.mp ht).2
        exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    have hT3 : T3.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_pair_pred_le S_disj
        (card_disjointBool_pairs_le S_disj fun _ h => (Finset.mem_filter.mp h).2) T3
        fun t ht => by
          have hs := (Finset.mem_filter.mp ht).2
          exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    have hT4 : T4.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_col_pred_le S_sub
        (card_subsetBool_pairs_le S_sub fun _ h => (Finset.mem_filter.mp h).2) T4
        fun t ht => by
          have hs := (Finset.mem_filter.mp ht).2
          exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    have hT5 : T5.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_col_pred_le S_sup hS_sup T5 fun t ht => by
        have hs := (Finset.mem_filter.mp ht).2
        exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    have hT6 : T6.card ≤ 3 ^ n * 2 ^ (4 * n) :=
      card_good_triples_with_col_pred_le S_disj
        (card_disjointBool_pairs_le S_disj fun _ h => (Finset.mem_filter.mp h).2) T6
        fun t ht => by
          have hs := (Finset.mem_filter.mp ht).2
          exact ⟨hs.1, hs.2.1, hs.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2⟩⟩
    calc StructT.card
        ≤ (T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 ∪ T6).card := Finset.card_le_card hsub
      _ ≤ T1.card + T2.card + T3.card + T4.card + T5.card + T6.card := by
          have u1 := Finset.card_union_le (T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5) T6
          have u2 := Finset.card_union_le (T1 ∪ T2 ∪ T3 ∪ T4) T5
          have u3 := Finset.card_union_le (T1 ∪ T2 ∪ T3) T4
          have u4 := Finset.card_union_le (T1 ∪ T2) T3
          have u5 := Finset.card_union_le T1 T2
          omega
      _ ≤ 6 * (3 ^ n * 2 ^ (4 * n)) := by omega
  let GenPairs := Finset.univ.filter fun p : BoolMat n × BoolMat n =>
    IsRankOneBoolMat p.1 ∧ IsRankOneBoolMat p.2 ∧
    genPosBool (rowSupp p.1) (rowSupp p.2) ∧ genPosBool (colSupp p.1) (colSupp p.2)
  have hGenPairs_le : GenPairs.card ≤ 2 ^ (4 * n) := by
    let encP : BoolMat n × BoolMat n →
        (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
      fun p => (rowSupp p.1, colSupp p.1, rowSupp p.2, colSupp p.2)
    have hinjP : Set.InjOn encP GenPairs := by
      intro ⟨A, B⟩ h1 ⟨A', B'⟩ h2 heq
      have ha1 := (Finset.mem_filter.mp h1).2
      have ha2 := (Finset.mem_filter.mp h2).2
      rcases Prod.mk.inj heq with ⟨r1, hrest⟩
      rcases Prod.mk.inj hrest with ⟨c1, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨r2, c2⟩
      dsimp only at ha1 ha2 r1 c1 r2 c2
      have eA : A = A' := by
        rw [isRankOneBoolMat_eq_rectMat_supp ha1.1, isRankOneBoolMat_eq_rectMat_supp ha2.1, r1, c1]
      have eB : B = B' := by
        rw [isRankOneBoolMat_eq_rectMat_supp ha1.2.1, isRankOneBoolMat_eq_rectMat_supp ha2.2.1, r2, c2]
      rw [eA, eB]
    have hle := Finset.card_le_card_of_injOn encP (fun _ _ => Finset.mem_univ _) hinjP
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    have hpow : 2 ^ n * (2 ^ n * (2 ^ n * 2 ^ n)) = 2 ^ (4 * n) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; ring
    rwa [hpow] at hle
  have hgen_le : GenT.card ≤ 9 * 2 ^ (4 * n) := by
    let fiberR3 : BoolMat n × BoolMat n → Finset (BoolMat n) := fun p =>
      Finset.univ.filter fun R₃ => IsRankOneBoolMat R₃ ∧
        IsRankOneBoolMat (xorBoolMat p.1 (xorBoolMat p.2 R₃))
    have hsub_gen : GenT ⊆ GenPairs.biUnion fun p =>
        (fiberR3 p).map
          ⟨fun R₃ => (p.1, p.2, R₃), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
      intro ⟨R₁, R₂, R₃⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨htA, hgp⟩
      have hs := (Finset.mem_filter.mp htA).2
      refine Finset.mem_biUnion.mpr ⟨(R₁, R₂), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, hs.2.1, hgp⟩
      · exact Finset.mem_map.mpr ⟨R₃, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs.2.2.1, hs.2.2.2⟩, rfl⟩
    have hfib_le : ∀ p ∈ GenPairs, (fiberR3 p).card ≤ 9 := by
      intro ⟨R₁, R₂⟩ hp
      have hp_spec := (Finset.mem_filter.mp hp).2
      let bCand : Fin 3 → Fin n → Bool := fun u r =>
        if u = 0 then rowSupp R₁ r else if u = 1 then rowSupp R₂ r
        else xor (rowSupp R₁ r) (rowSupp R₂ r)
      let aCand : Fin 3 → Fin n → Bool := fun v c =>
        if v = 0 then colSupp R₁ c else if v = 1 then colSupp R₂ c
        else xor (colSupp R₁ c) (colSupp R₂ c)
      let cand : Fin 3 × Fin 3 → BoolMat n := fun uv =>
        xorBoolMat (xorBoolMat R₁ R₂) (rectMat (bCand uv.1) (aCand uv.2))
      have hsub_c : fiberR3 (R₁, R₂) ⊆ (Finset.univ : Finset (Fin 3 × Fin 3)).image cand := by
        intro R₃ hR3
        have hs := (Finset.mem_filter.mp hR3).2
        obtain ⟨uv, huv⟩ := genPos_r3_in_nine_candidates hp_spec.1 hp_spec.2.1 hs.1 hs.2
          hp_spec.2.2.1 hp_spec.2.2.2
        exact Finset.mem_image.mpr ⟨uv, Finset.mem_univ _, huv.symm⟩
      calc (fiberR3 (R₁, R₂)).card
          ≤ ((Finset.univ : Finset (Fin 3 × Fin 3)).image cand).card := Finset.card_le_card hsub_c
        _ ≤ (Finset.univ : Finset (Fin 3 × Fin 3)).card := Finset.card_image_le
        _ = 9 := by decide
    calc GenT.card
        ≤ (GenPairs.biUnion fun p =>
            (fiberR3 p).map
              ⟨fun R₃ => (p.1, p.2, R₃), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩).card :=
          Finset.card_le_card hsub_gen
      _ ≤ ∑ p ∈ GenPairs, (fiberR3 p).card :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => by rw [Finset.card_map])
      _ ≤ ∑ _p ∈ GenPairs, 9 := Finset.sum_le_sum hfib_le
      _ = GenPairs.card * 9 := by simp
      _ ≤ 2 ^ (4 * n) * 9 := Nat.mul_le_mul_right 9 hGenPairs_le
      _ = 9 * 2 ^ (4 * n) := by ring
  have h1_le_3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  calc AllT.card ≤ StructT.card + GenT.card := hpart
    _ ≤ 6 * (3 ^ n * 2 ^ (4 * n)) + 9 * 2 ^ (4 * n) := Nat.add_le_add hstruct_le hgen_le
    _ ≤ 6 * (3 ^ n * 2 ^ (4 * n)) + 9 * (3 ^ n * 2 ^ (4 * n)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_left _ h1_le_3n)) _
    _ = 15 * 3 ^ n * 2 ^ (4 * n) := by ring

private theorem trace_mtm_sq_rankOne_le (n : ℕ) :
    let M : Matrix (Assignment (n * n)) (Assignment (n * n)) ℝ := boolMat (rankOneComm n)
    Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) ≤
      (2 ^ (n * n) : ℝ) * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n)) := by
  classical
  intro M
  have htr_expand : Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) =
      ∑ x : Assignment (n * n), ∑ y : Assignment (n * n),
        ∑ z : Assignment (n * n), ∑ w : Assignment (n * n),
          M x z * M x w * M y z * M y w := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ z : Assignment (n * n),
          ∑ w : Assignment (n * n),
            (∑ x : Assignment (n * n), M x z * M x w) *
              (∑ y : Assignment (n * n), M y w * M y z)
        = ∑ z, ∑ w, ∑ x, ∑ y, M x z * M x w * (M y w * M y z) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ x, ∑ y, ∑ z, ∑ w, M x z * M x w * M y z * M y w := by
          rw [Finset.sum_comm]
          calc ∑ w, ∑ z, ∑ x, ∑ y, M x z * M x w * (M y w * M y z)
              = ∑ w, ∑ x, ∑ z, ∑ y, M x z * M x w * (M y w * M y z) :=
                Finset.sum_congr rfl fun w _ => Finset.sum_comm
            _ = ∑ x, ∑ w, ∑ z, ∑ y, M x z * M x w * (M y w * M y z) := Finset.sum_comm
            _ = ∑ x, ∑ w, ∑ y, ∑ z, M x z * M x w * (M y w * M y z) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => Finset.sum_comm
            _ = ∑ x, ∑ y, ∑ w, ∑ z, M x z * M x w * (M y w * M y z) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ x, ∑ y, ∑ z, ∑ w, M x z * M x w * M y z * M y w := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
  let AllT := Finset.univ.filter fun t : BoolMat n × BoolMat n × BoolMat n =>
    IsRankOneBoolMat t.1 ∧ IsRankOneBoolMat t.2.1 ∧ IsRankOneBoolMat t.2.2 ∧
    IsRankOneBoolMat (xorBoolMat t.1 (xorBoolMat t.2.1 t.2.2))
  let goodQuads : Finset (Assignment (n * n) × Assignment (n * n) ×
      Assignment (n * n) × Assignment (n * n)) :=
    Finset.univ.filter fun q =>
      rankOneComm n q.1 q.2.2.1 = true ∧ rankOneComm n q.1 q.2.2.2 = true ∧
      rankOneComm n q.2.1 q.2.2.1 = true ∧ rankOneComm n q.2.1 q.2.2.2 = true
  have htr_nat : Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) = (goodQuads.card : ℝ) := by
    rw [htr_expand]
    have hprod_term : ∀ x y z w : Assignment (n * n),
        M x z * M x w * M y z * M y w =
          if rankOneComm n x z = true ∧ rankOneComm n x w = true ∧
            rankOneComm n y z = true ∧ rankOneComm n y w = true then (1 : ℝ) else 0 := by
      intro x y z w
      dsimp only [M, boolMat]
      cases rankOneComm n x z <;> cases rankOneComm n x w <;>
        cases rankOneComm n y z <;> cases rankOneComm n y w <;> simp
    simp_rw [hprod_term]
    have hzw : ∀ x y : Assignment (n * n),
        (∑ z : Assignment (n * n), ∑ w : Assignment (n * n),
          if rankOneComm n x z = true ∧ rankOneComm n x w = true ∧
            rankOneComm n y z = true ∧ rankOneComm n y w = true then (1 : ℝ) else 0) =
        ∑ zw : Assignment (n * n) × Assignment (n * n),
          if rankOneComm n x zw.1 = true ∧ rankOneComm n x zw.2 = true ∧
            rankOneComm n y zw.1 = true ∧ rankOneComm n y zw.2 = true then (1 : ℝ) else 0 :=
      fun x y => (Fintype.sum_prod_type' _).symm
    have hyzw : ∀ x : Assignment (n * n),
        (∑ y : Assignment (n * n), ∑ z : Assignment (n * n), ∑ w : Assignment (n * n),
          if rankOneComm n x z = true ∧ rankOneComm n x w = true ∧
            rankOneComm n y z = true ∧ rankOneComm n y w = true then (1 : ℝ) else 0) =
        ∑ yzw : Assignment (n * n) × Assignment (n * n) × Assignment (n * n),
          if rankOneComm n x yzw.2.1 = true ∧ rankOneComm n x yzw.2.2 = true ∧
            rankOneComm n yzw.1 yzw.2.1 = true ∧ rankOneComm n yzw.1 yzw.2.2 = true
          then (1 : ℝ) else 0 := by
      intro x
      simp_rw [hzw x]
      exact (Fintype.sum_prod_type' _).symm
    simp_rw [hyzw]
    rw [← Fintype.sum_prod_type']
    simp only [goodQuads, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have hcard_eq : goodQuads.card = (2 ^ (n * n)) * AllT.card := by
    have hbij : goodQuads.card =
        ((Finset.univ : Finset (Assignment (n * n))) ×ˢ AllT).card := by
      refine Finset.card_bij
        (fun q _ => (q.1, (unflatMat (vecXor q.1 q.2.2.1),
          unflatMat (vecXor q.1 q.2.2.2), unflatMat (vecXor q.2.1 q.2.2.1)))) ?_ ?_ ?_
      · rintro ⟨x, y, z, w⟩ hq
        have hs := (Finset.mem_filter.mp hq).2
        simp only [rankOneComm, xorLift, rankOneBool_eq_true_iff] at hs
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs.1, hs.2.1, hs.2.2.1, ?_⟩⟩
        have heq_mat : xorBoolMat (unflatMat (vecXor x z))
            (xorBoolMat (unflatMat (vecXor x w)) (unflatMat (vecXor y z))) =
            unflatMat (vecXor y w) := by
          ext i j
          dsimp only [xorBoolMat, unflatMat, vecXor]
          cases x _ <;> cases y _ <;> cases z _ <;> cases w _ <;> decide
        rw [heq_mat]
        exact hs.2.2.2
      · rintro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ heq
        rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hxz, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨hxw, hyz⟩
        have ez : z₁ = z₂ := by
          have := congrArg (fun M => vecXor x₁ (flatMat M)) hxz
          simpa [PNP.GHR25RankOneEqualityCore.flatMat_unflatMat] using this
        have ew : w₁ = w₂ := by
          have := congrArg (fun M => vecXor x₁ (flatMat M)) hxw
          simpa [PNP.GHR25RankOneEqualityCore.flatMat_unflatMat] using this
        have ey : y₁ = y₂ := by
          subst ez
          have hmv := congrArg (fun M => vecXor z₁ (flatMat M)) hyz
          rw [PNP.GHR25RankOneEqualityCore.flatMat_unflatMat,
            PNP.GHR25RankOneEqualityCore.flatMat_unflatMat,
            vecXor_comm y₁ z₁, vecXor_comm y₂ z₁, vecXor_cancel_left, vecXor_cancel_left] at hmv
          exact hmv
        rw [ey, ez, ew]
      · rintro ⟨x, ⟨R₁, R₂, R₃⟩⟩ hp
        rcases Finset.mem_product.mp hp with ⟨_, ht⟩
        have hs := (Finset.mem_filter.mp ht).2
        let z := vecXor x (flatMat R₁)
        let w := vecXor x (flatMat R₂)
        let y := vecXor z (flatMat R₃)
        have h1 : unflatMat (vecXor x z) = R₁ := by
          simp [z, PNP.GHR25RankOneEqualityCore.unflatMat_flatMat]
        have h2 : unflatMat (vecXor x w) = R₂ := by
          simp [w, PNP.GHR25RankOneEqualityCore.unflatMat_flatMat]
        have h3 : unflatMat (vecXor y z) = R₃ := by
          have hyz : vecXor y z = flatMat R₃ := by
            dsimp only [y]
            rw [vecXor_comm, vecXor_cancel_left]
          rw [hyz, PNP.GHR25RankOneEqualityCore.unflatMat_flatMat]
        have h4 : unflatMat (vecXor y w) = xorBoolMat R₁ (xorBoolMat R₂ R₃) := by
          ext i j
          dsimp only [xorBoolMat, unflatMat, vecXor, y, z, w, flatMat]
          rw [Equiv.symm_apply_apply]
          set xb := x (finProdFinEquiv (i, j))
          cases R₁ i j <;> cases R₂ i j <;> cases R₃ i j <;> cases xb <;> decide
        refine ⟨(x, y, z, w), ?_, ?_⟩
        · simp only [goodQuads, Finset.mem_filter, Finset.mem_univ, true_and, rankOneComm, xorLift,
            rankOneBool_eq_true_iff]
          rw [h1, h2, h3, h4]
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
        · simp only [h1, h2, h3]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hbound : goodQuads.card ≤ 2 ^ (n * n) * (15 * 3 ^ n * 2 ^ (4 * n)) := by
    rw [hcard_eq]
    exact Nat.mul_le_mul_left _ (rankOne_fourth_moment_triples_le n)
  rw [htr_nat]
  have hr : (goodQuads.card : ℝ) ≤ (2 ^ (n * n) * (15 * 3 ^ n * 2 ^ (4 * n)) : ℕ) := by
    exact_mod_cast hbound
  simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hr

private theorem thm9_rankOneCount_cubed_bound (n : ℕ) :
    (rankOneCount n : ℝ) ^ 3 ≤
      15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm (boolMat (rankOneComm n)) ^ 2 := by
  classical
  let M : Matrix (Assignment (n * n)) (Assignment (n * n)) ℝ := boolMat (rankOneComm n)
  have hL8 := lemma8_gamma2_sq_lower M
  have hfrob := frobNormSq_rankOneComm n
  have htr4 := trace_mtm_sq_rankOne_le n
  have hcard : (Fintype.card (Assignment (n * n)) : ℝ) = (2 : ℝ) ^ (n * n) := by
    rw [PNP.XORCommFourierSparsityCore.card_assignment, Nat.cast_pow, Nat.cast_ofNat]
  rw [hfrob, hcard] at hL8
  have hchain : ((2 ^ (n * n) : ℝ) * (rankOneCount n : ℝ)) ^ 3 ≤
      (2 ^ (n * n) : ℝ) ^ 3 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n)) * gamma2Norm M ^ 2 := by
    calc ((2 ^ (n * n) : ℝ) * (rankOneCount n : ℝ)) ^ 3
        ≤ (2 ^ (n * n) : ℝ) ^ 2 * Matrix.trace ((Mᵀ * M) * (Mᵀ * M)) * gamma2Norm M ^ 2 := hL8
      _ ≤ (2 ^ (n * n) : ℝ) ^ 2 *
            ((2 ^ (n * n) : ℝ) * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n))) * gamma2Norm M ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left htr4 (by positivity)
      _ = (2 ^ (n * n) : ℝ) ^ 3 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n)) * gamma2Norm M ^ 2 := by
          ring
  have h2nn_pos : (0 : ℝ) < (2 ^ (n * n) : ℝ) ^ 3 := by positivity
  have hcancel : (2 ^ (n * n) : ℝ) ^ 3 * (rankOneCount n : ℝ) ^ 3 ≤
      (2 ^ (n * n) : ℝ) ^ 3 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm M ^ 2) := by
    calc (2 ^ (n * n) : ℝ) ^ 3 * (rankOneCount n : ℝ) ^ 3
        = ((2 ^ (n * n) : ℝ) * (rankOneCount n : ℝ)) ^ 3 := by ring
      _ ≤ (2 ^ (n * n) : ℝ) ^ 3 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n)) * gamma2Norm M ^ 2 :=
          hchain
      _ = (2 ^ (n * n) : ℝ) ^ 3 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm M ^ 2) := by
          ring
  exact le_of_mul_le_mul_left hcancel h2nn_pos

/-- **Theorem 9 (`γ₂(RankOne_n)^2 ≥ (9 / 320) · (4 / 3)^n` for `n ≥ 3`):**
exact analytic `γ₂` lower bound combining Lemma 8 (`lemma8_gamma2_sq_lower`) with the exact
rank-`≤ 1` count `R_n = (2^n - 1)^2 + 1` (`[GHR25-E1]`) and 4th-moment trace bound. -/
theorem thm9_gamma2_rankOne_sq_ge {n : ℕ} (hn : 3 ≤ n) :
    (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤ gamma2Norm (boolMat (rankOneComm n)) ^ 2 := by
  have hRn3 := thm9_rankOneCount_cubed_bound n
  have h34_r : (3 : ℝ) * (2 : ℝ) ^ (2 * n) ≤ 4 * (rankOneCount n : ℝ) := by
    exact_mod_cast three_mul_two_pow_le_four_mul_rankOneCount hn
  have hpow3 : ((3 : ℝ) * (2 : ℝ) ^ (2 * n)) ^ 3 ≤ (4 * (rankOneCount n : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h34_r 3
  have h6n : ((2 : ℝ) ^ (2 * n)) ^ 3 = (2 : ℝ) ^ (6 * n) := by rw [← pow_mul]; congr 1; ring
  have h2_6n : (2 : ℝ) ^ (6 * n) = (4 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; ring
  have hmul : 27 * (2 : ℝ) ^ (6 * n) ≤
      960 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm (boolMat (rankOneComm n)) ^ 2 := by
    calc 27 * (2 : ℝ) ^ (6 * n) = ((3 : ℝ) * (2 : ℝ) ^ (2 * n)) ^ 3 := by
          rw [mul_pow, h6n]; norm_num
      _ ≤ (4 * (rankOneCount n : ℝ)) ^ 3 := hpow3
      _ = 64 * (rankOneCount n : ℝ) ^ 3 := by ring
      _ ≤ 64 * (15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) *
            gamma2Norm (boolMat (rankOneComm n)) ^ 2) := by linarith [hRn3]
      _ = 960 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm (boolMat (rankOneComm n)) ^ 2 := by
          ring
  have hfac : (3 * (2 : ℝ) ^ (4 * n)) * (9 * (4 : ℝ) ^ n) ≤
      (3 * (2 : ℝ) ^ (4 * n)) * (320 * (3 : ℝ) ^ n * gamma2Norm (boolMat (rankOneComm n)) ^ 2) := by
    calc (3 * (2 : ℝ) ^ (4 * n)) * (9 * (4 : ℝ) ^ n)
        = 27 * ((4 : ℝ) ^ n * (2 : ℝ) ^ (4 * n)) := by ring
      _ = 27 * (2 : ℝ) ^ (6 * n) := by rw [← h2_6n]
      _ ≤ 960 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * gamma2Norm (boolMat (rankOneComm n)) ^ 2 := hmul
      _ = (3 * (2 : ℝ) ^ (4 * n)) *
            (320 * (3 : ℝ) ^ n * gamma2Norm (boolMat (rankOneComm n)) ^ 2) := by ring
  have hcancel : 9 * (4 : ℝ) ^ n ≤ 320 * (3 : ℝ) ^ n * gamma2Norm (boolMat (rankOneComm n)) ^ 2 :=
    le_of_mul_le_mul_left hfac (by positivity)
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 9 (`[GHR25-E1, E3]` Threshold `n ≥ 10`):**
for all `n ≥ 10`, `R_n^3 > 15 · 3^n · 2^{4n}`, giving `1 < γ₂(RankOne_n)` strictly. -/
theorem thm9_gamma2_rankOne_gt_one {n : ℕ} (hn : 10 ≤ n) :
    1 < gamma2Norm (boolMat (rankOneComm n)) := by
  have hRn3 := thm9_rankOneCount_cubed_bound n
  have h31 : 31 * 2 ^ (2 * n) ≤ 32 * rankOneCount n :=
    thirtyone_mul_two_pow_le_thirtytwo_mul_rankOneCount (by omega)
  have hpow3 : (31 * 2 ^ (2 * n)) ^ 3 ≤ (32 * rankOneCount n) ^ 3 :=
    Nat.pow_le_pow_left h31 3
  have hineq : ∀ k : ℕ, 10 ≤ k → 32 ^ 3 * 15 * 3 ^ k < 31 ^ 3 * 4 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
        calc 32 ^ 3 * 15 * 3 ^ (k + 1)
            = 3 * (32 ^ 3 * 15 * 3 ^ k) := by rw [pow_succ]; ring
          _ < 3 * (31 ^ 3 * 4 ^ k) := by omega
          _ ≤ 4 * (31 ^ 3 * 4 ^ k) := by omega
          _ = 31 ^ 3 * 4 ^ (k + 1) := by rw [pow_succ]; ring
  have hlt_nat : 15 * 3 ^ n * 2 ^ (4 * n) < rankOneCount n ^ 3 := by
    have h1 := hineq n hn
    have h6n : 2 ^ (6 * n) = 4 ^ n * 2 ^ (4 * n) := by
      rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1; omega
    have h2 : 32 ^ 3 * (15 * 3 ^ n * 2 ^ (4 * n)) < 31 ^ 3 * 2 ^ (6 * n) := by
      calc 32 ^ 3 * (15 * 3 ^ n * 2 ^ (4 * n))
          = (32 ^ 3 * 15 * 3 ^ n) * 2 ^ (4 * n) := by ring
        _ < (31 ^ 3 * 4 ^ n) * 2 ^ (4 * n) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 31 ^ 3 * 2 ^ (6 * n) := by rw [h6n]; ring
    have h3 : 31 ^ 3 * 2 ^ (6 * n) ≤ 32 ^ 3 * rankOneCount n ^ 3 := by
      have h26 : (2 ^ (2 * n)) ^ 3 = 2 ^ (6 * n) := by rw [← pow_mul]; congr 1; omega
      calc 31 ^ 3 * 2 ^ (6 * n) = (31 * 2 ^ (2 * n)) ^ 3 := by rw [mul_pow, h26]
        _ ≤ (32 * rankOneCount n) ^ 3 := hpow3
        _ = 32 ^ 3 * rankOneCount n ^ 3 := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 h3)
  have hlt_real : 15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) < (rankOneCount n : ℝ) ^ 3 := by
    exact_mod_cast hlt_nat
  have hsq_gt1 : 1 < gamma2Norm (boolMat (rankOneComm n)) ^ 2 := by
    have hpos : 0 < 15 * (3 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) := by positivity
    nlinarith [hRn3, hlt_real]
  have hnn : 0 ≤ gamma2Norm (boolMat (rankOneComm n)) := gamma2Norm_nonneg _
  nlinarith

/-! ## Section 3: `Theorem 4` (`BPP₀^{cc} ⊈ P^{Eq}`) & Exact `D^{Eq}(RankOne_n) = Θ(n)` -/

/-- **Theorem 4 (`D^{Eq}(RankOne_n) = Ω(n)`):**
every deterministic Equality-oracle protocol of depth `d` computing `rankOneComm n` satisfies
`n ≤ 8 * d + 12` (and hence `n ≤ 12 * d + 18`). -/
theorem thm4_deq_rankOne_linear_lb {n d : ℕ} (hdeq : HasDeqCost (rankOneComm n) d) :
    n ≤ 8 * d + 12 := by
  by_contra hlt
  push Not at hlt
  have hge : 8 * d + 13 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have h9 := thm9_gamma2_rankOne_sq_ge hn3
  obtain ⟨π, hdep, heval⟩ := hdeq
  have hM_eq : boolMat (fun x y => π.eval x y) = boolMat (rankOneComm n) := by
    ext x y; simp [boolMat, heval x y]
  have hγ_le : gamma2Norm (boolMat (rankOneComm n)) ≤ (3 : ℝ) ^ d := by
    rw [← hM_eq]
    exact (gamma2Norm_detEq_le π).trans (pow_le_pow_right₀ (by norm_num) hdep)
  have hγ2_le : gamma2Norm (boolMat (rankOneComm n)) ^ 2 ≤ (9 : ℝ) ^ d := by
    have hsq := pow_le_pow_left₀ (gamma2Norm_nonneg _) hγ_le 2
    calc gamma2Norm (boolMat (rankOneComm n)) ^ 2
        ≤ ((3 : ℝ) ^ d) ^ 2 := hsq
      _ = (9 : ℝ) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
  have hcomb_r : (9 : ℝ) * (4 : ℝ) ^ n ≤ 320 * (3 : ℝ) ^ n * (9 : ℝ) ^ d := by
    have hmul : (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤ (9 : ℝ) ^ d := h9.trans hγ2_le
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)] at hmul
    linarith
  have hcomb_nat : 9 * 4 ^ n ≤ 320 * 3 ^ n * 9 ^ d := by exact_mod_cast hcomb_r
  have hstep_d : ∀ k : ℕ, 320 * 3 ^ (8 * k + 13) * 9 ^ k < 9 * 4 ^ (8 * k + 13) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hstep : 3 ^ 8 * 9 < 4 ^ 8 := by decide
        calc 320 * 3 ^ (8 * (k + 1) + 13) * 9 ^ (k + 1)
            = (320 * 3 ^ (8 * k + 13) * 9 ^ k) * (3 ^ 8 * 9) := by
                rw [show 8 * (k + 1) + 13 = (8 * k + 13) + 8 by omega, pow_add, pow_succ]
                ring
          _ < (9 * 4 ^ (8 * k + 13)) * (3 ^ 8 * 9) :=
                Nat.mul_lt_mul_of_pos_right ih (by decide)
          _ < (9 * 4 ^ (8 * k + 13)) * 4 ^ 8 :=
                Nat.mul_lt_mul_of_pos_left hstep (by positivity)
          _ = 9 * 4 ^ (8 * (k + 1) + 13) := by
                rw [show 8 * (k + 1) + 13 = (8 * k + 13) + 8 by omega, pow_add]
                ring
  have hmono_n : 320 * 3 ^ n * 9 ^ d < 9 * 4 ^ n := by
    let m := n - (8 * d + 13)
    have hn_eq : n = (8 * d + 13) + m := by omega
    have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
    calc 320 * 3 ^ n * 9 ^ d
        = (320 * 3 ^ (8 * d + 13) * 9 ^ d) * 3 ^ m := by
            rw [hn_eq, pow_add]; ring
      _ < (9 * 4 ^ (8 * d + 13)) * 3 ^ m :=
            Nat.mul_lt_mul_of_pos_right (hstep_d d) (Nat.pow_pos (by decide))
      _ ≤ (9 * 4 ^ (8 * d + 13)) * 4 ^ m :=
            Nat.mul_le_mul_left _ h34
      _ = 9 * 4 ^ n := by rw [hn_eq, pow_add]; ring
  omega

private theorem sq_le_two_pow_ge_four : ∀ p : ℕ, 4 ≤ p → p * p ≤ 2 ^ p := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      nlinarith

private theorem exists_two_pow_gt_polylog_linear (B k : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ B * (Nat.log 2 (n * n + 2) + 1) ^ k + 12 < n := by
  let C := B * 3 ^ k + 12
  let q := C + k + 4
  have hq4 : 4 ≤ q := by dsimp only [q]; omega
  have hq_sq : q * q ≤ 2 ^ q := sq_le_two_pow_ge_four q hq4
  have hCkq : C + k * q ≤ q * q := by dsimp only [q]; nlinarith
  have hCk_pow : C + k * q ≤ 2 ^ q := hCkq.trans hq_sq
  let M := 2 ^ q
  have hM4 : 4 ≤ M := by
    dsimp only [M]
    calc 4 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq4
  let n := 2 ^ M
  have hn4 : 4 ≤ n := by
    dsimp only [n]
    calc 4 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM4
  have hlog : Nat.log 2 (n * n + 2) + 1 ≤ 3 * M := by
    have hnn : n * n + 2 < 2 ^ (2 * M + 1) := by
      have h1 : n * n = 2 ^ (2 * M) := by dsimp only [n]; rw [← pow_add, Nat.two_mul]
      have h2 : 2 ^ (2 * M + 1) = 2 * 2 ^ (2 * M) := by rw [pow_succ, Nat.mul_comm]
      have h4 : 4 ≤ 2 ^ (2 * M) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlg : Nat.log 2 (n * n + 2) ≤ 2 * M := by
      by_contra hgt
      have hge : 2 * M + 1 ≤ Nat.log 2 (n * n + 2) := by omega
      have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge)
        (Nat.pow_log_le_self 2 (by omega : n * n + 2 ≠ 0))
      omega
    omega
  have hC_gt : B * (Nat.log 2 (n * n + 2) + 1) ^ k + 12 ≤ C * M ^ k := by
    have hpow : (Nat.log 2 (n * n + 2) + 1) ^ k ≤ (3 * M) ^ k := Nat.pow_le_pow_left hlog k
    have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
    calc B * (Nat.log 2 (n * n + 2) + 1) ^ k + 12
        ≤ B * (3 * M) ^ k + 12 := Nat.add_le_add_right (Nat.mul_le_mul_left B hpow) 12
      _ = (B * 3 ^ k) * M ^ k + 12 := by rw [mul_pow]; ring
      _ ≤ (B * 3 ^ k) * M ^ k + 12 * M ^ k := by nlinarith
      _ = C * M ^ k := by dsimp only [C]; ring
  have hCM_lt : C * M ^ k < n := by
    have hCB : C < 2 ^ C := Nat.lt_two_pow_self
    calc C * M ^ k = C * (2 ^ q) ^ k := rfl
      _ < 2 ^ C * (2 ^ q) ^ k :=
          Nat.mul_lt_mul_of_pos_right hCB (Nat.pow_pos (Nat.two_pow_pos q))
      _ = 2 ^ (C + k * q) := by rw [← pow_mul, Nat.mul_comm q k, ← pow_add]
      _ ≤ 2 ^ (2 ^ q) := Nat.pow_le_pow_right (by decide) hCk_pow
      _ = n := rfl
  exact ⟨n, hn4, lt_of_le_of_lt hC_gt hCM_lt⟩

/-- **Theorem 4 (`rankOneFamily ∉ P^{Eq}`):**
`rankOneFamily` does not lie in deterministic polylogarithmic Equality-oracle complexity `P^{Eq}`. -/
theorem rankOneFamily_not_in_PEqcc : ¬ InPEqcc rankOneFamily := by
  rintro ⟨cost, ⟨C, k, hpoly⟩, hdeq⟩
  obtain ⟨n, _, hn_gt⟩ := exists_two_pow_gt_polylog_linear (8 * C) k
  have hlb := thm4_deq_rankOne_linear_lb (hdeq n)
  have hpc := hpoly n
  dsimp only [rankOneFamily] at hpc
  have hmul : 8 * cost n + 12 ≤ (8 * C) * (Nat.log 2 (n * n + 2) + 1) ^ k + 12 := by
    have hmul0 := Nat.mul_le_mul_left 8 hpc
    have hassoc : 8 * (C * (Nat.log 2 (n * n + 2) + 1) ^ k) =
        (8 * C) * (Nat.log 2 (n * n + 2) + 1) ^ k := by ring
    omega
  omega

/-- **Theorem 4 (`BPP₀^{cc} ⊈ P^{Eq}` & `coRP₀^{cc} ⊈ P^{Eq}`):**
`rankOneFamily` witnesses an exponential separation between constant-cost randomized
communication (`coRP₀^{cc} ⊆ BPP₀^{cc}`) and polylogarithmic deterministic Equality-oracle
communication (`P^{Eq}`). -/
theorem thm4_bpp0_not_subset_peq :
    InCoRP0cc rankOneFamily ∧ InBPP0cc rankOneFamily ∧ ¬ InPEqcc rankOneFamily ∧
    ∃ F : CommFamily, InBPP0cc F ∧ ¬ InPEqcc F :=
  ⟨rankOneFamily_in_coRP0cc, rankOneFamily_in_BPP0cc, rankOneFamily_not_in_PEqcc,
   rankOneFamily, rankOneFamily_in_BPP0cc, rankOneFamily_not_in_PEqcc⟩

/-- **Exact Asymptotic `D^{Eq}(RankOne_n) = Θ(n)`:**
pairs `Proposition 7` (`D^{Eq}(RankOne_n) ≤ 2n`) with `Theorem 4` (`n ≤ 8 · d + 12`). -/
theorem thm4_rankOne_exact_theta (n : ℕ) :
    HasDeqCost (rankOneComm n) (2 * n) ∧
    (∀ d : ℕ, HasDeqCost (rankOneComm n) d → n ≤ 8 * d + 12) :=
  ⟨hasDeqCost_rankOne_le_two_n n, fun _ hd => thm4_deq_rankOne_linear_lb hd⟩

/-! ## Section 4: `Corollaries 18–19` (Fourier `L₁` Norm & Parity Decision Trees) -/

/-- **`ε`-Parameterized `BPP` Approximation `γ̃₂^ε(M) ≤ 2^c` (`[P2-GHR25-HASBPP]`):**
generalizes `hasBPPCost_approxGamma2Norm_le` from `ε = 1 / 3` to arbitrary `ε ≥ 0`, preserving
explicit small constant errors such as `(55 / 64)^8 < 3 / 10 < 1 / 3` from `Theorem 6`. -/
theorem hasBPPCost_approxGamma2Norm_le_eps {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {c : ℕ} {eps : ℝ} (_heps : 0 ≤ eps)
    (hπ : ∃ π : PubRandProtocol X Y Bool, π.cost ≤ c ∧
      ∀ x y, (countFin (fun r => (π.prot r).eval x y != f x y) : ℝ) ≤ eps * (π.R : ℝ)) :
    ∃ B : Matrix X Y ℝ,
      (∀ x y, |B x y - boolMat f x y| ≤ eps) ∧ gamma2Norm B ≤ (2 : ℝ) ^ c := by
  classical
  obtain ⟨π, hcost, herr⟩ := hπ
  have hR_pos : 0 < π.R := π.hR
  let B : Matrix X Y ℝ :=
    ((π.R : ℝ)⁻¹) • ∑ r : Fin π.R, boolMat (fun x y => (π.prot r).eval x y)
  refine ⟨B, ?_, ?_⟩
  · intro x y
    let bad : Fin π.R → Bool := fun r => (π.prot r).eval x y != f x y
    have hbad : (countFin bad : ℝ) ≤ eps * (π.R : ℝ) := herr x y
    let S_bad : Finset (Fin π.R) := Finset.univ.filter fun r => bad r = true
    have hS_bad : (S_bad.card : ℝ) ≤ eps * (π.R : ℝ) := by
      have : S_bad.card = countFin bad := rfl
      simpa [this] using hbad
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
      _ ≤ (π.R : ℝ)⁻¹ * (eps * (π.R : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_bad (inv_nonneg.mpr hR_real.le)
      _ = eps := by field_simp [hR_real.ne']
  · dsimp only [B]
    rw [gamma2Norm_smul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hR_pos))]
    have hsum : gamma2Norm (∑ r : Fin π.R, boolMat (fun x y => (π.prot r).eval x y)) ≤
        (π.R : ℝ) * (2 : ℝ) ^ c := by
      calc gamma2Norm (∑ r : Fin π.R, _)
          ≤ ∑ r : Fin π.R, gamma2Norm (boolMat fun x y => (π.prot r).eval x y) :=
            gamma2Norm_sum_le _ _
        _ ≤ ∑ _r : Fin π.R, (2 : ℝ) ^ c := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact (PNP.CHHS23Gamma2AndEqOracleSeparationTheorem.gamma2Norm_detComm_le
              (π.prot r)).trans (pow_le_pow_right₀ (by norm_num) (le_trans (π.cost_le r) hcost))
        _ = (π.R : ℝ) * (2 : ℝ) ^ c := by simp
    have hR_real : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr hR_pos
    calc (π.R : ℝ)⁻¹ * gamma2Norm (∑ r : Fin π.R, _)
        ≤ (π.R : ℝ)⁻¹ * ((π.R : ℝ) * (2 : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hR_real.le)
      _ = (2 : ℝ) ^ c := by field_simp [hR_real.ne']

/-- Spectral / Fourier `L₁`-norm `‖ĝ‖₁ = ∑_{S ∈ {0, 1}^m} |ĝ(S)|`. -/
noncomputable def fourierL1Norm {m : ℕ} (g : Assignment m → ℝ) : ℝ :=
  ∑ S : Assignment m, |fourierCoeff ℝ g S|

private theorem zmod2_add_eq_one_iff (u v : ZMod 2) :
    decide (u + v = 1) = xor (decide (u = 1)) (decide (v = 1)) := by
  fin_cases u <;> fin_cases v <;> decide

private theorem hadamardSign_eq_walshCharF {m : ℕ} (x y : Assignment m) :
    hadamardSign x y = walshCharF ℝ x y := by
  have hind : ∀ s : Finset (Fin m),
      (∏ i ∈ s, if x i && y i then (-1 : ℝ) else 1) =
        walshSignF ℝ (decide ((∑ i ∈ s,
          (if x i then (1 : ZMod 2) else 0) * (if y i then 1 else 0)) = 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp [walshSignF]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, zmod2_add_eq_one_iff,
          PNP.XORCommFourierSparsityCore.walshSignF_xor]
        congr 1
        cases x a <;> cases y a <;> simp [walshSignF]
  simpa [hadamardSign, walshCharF, f2Dot, dotProduct, PNP.XORCommFourierSparsityCore.vecZMod]
    using hind Finset.univ

/-- **XOR `γ₂ ≤ ‖ĝ‖₁` Inequality (`gamma2Norm_xorMatrix_le_fourierL1`):**
for every real function `g : Assignment m → ℝ`, `gamma2Norm (xorMatrix g) ≤ fourierL1Norm g`. -/
theorem gamma2Norm_xorMatrix_le_fourierL1 {m : ℕ} (g : Assignment m → ℝ) :
    gamma2Norm (xorMatrix g) ≤ fourierL1Norm g := by
  let chiMat : Assignment m → Matrix (Assignment m) (Assignment m) ℝ :=
    fun S x y => walshCharF ℝ S x * walshCharF ℝ S y
  have hdecomp : xorMatrix g = ∑ S : Assignment m, fourierCoeff ℝ g S • chiMat S := by
    ext x y
    rw [Matrix.sum_apply]
    dsimp only [xorMatrix, Matrix.of_apply]
    rw [fourier_inversion (F := ℝ) two_ne_zero g (vecXor x y)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    dsimp only [chiMat]
    rw [PNP.XORCommFourierSparsityCore.walshCharF_mul_right ℝ S x y]
  have hchi : ∀ S : Assignment m, gamma2Norm (chiMat S) ≤ 1 := by
    intro S
    let X : Matrix (Fin 1) (Assignment m) ℝ := Matrix.of fun _ x => walshCharF ℝ S x
    let Y : Matrix (Fin 1) (Assignment m) ℝ := Matrix.of fun _ y => walshCharF ℝ S y
    have hXY : Xᵀ * Y = chiMat S := by
      ext x y
      change ∑ k : Fin 1, X k x * Y k y = chiMat S x y
      simp [X, Y, chiMat]
    have hX : colMaxNorm X ≤ 1 := by
      refine colMaxNorm_le_of_forall zero_le_one fun x => ?_
      have hsq : vecNormSq (fun a : Fin 1 => X a x) = 1 := by
        simp only [vecNormSq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq, X,
          Matrix.of_apply]
        exact PNP.XORCommFourierSparsityCore.walshCharF_mul_self ℝ S x
      rw [vecNorm, hsq, Real.sqrt_one]
    have hY : colMaxNorm Y ≤ 1 := by
      refine colMaxNorm_le_of_forall zero_le_one fun y => ?_
      have hsq : vecNormSq (fun a : Fin 1 => Y a y) = 1 := by
        simp only [vecNormSq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq, Y,
          Matrix.of_apply]
        exact PNP.XORCommFourierSparsityCore.walshCharF_mul_self ℝ S y
      rw [vecNorm, hsq, Real.sqrt_one]
    calc gamma2Norm (chiMat S) ≤ colMaxNorm X * colMaxNorm Y := gamma2Norm_le_of_factor X Y hXY
      _ ≤ 1 * 1 := mul_le_mul hX hY (colMaxNorm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  rw [hdecomp]
  calc gamma2Norm (∑ S : Assignment m, fourierCoeff ℝ g S • chiMat S)
      ≤ ∑ S : Assignment m, gamma2Norm (fourierCoeff ℝ g S • chiMat S) := gamma2Norm_sum_le _ _
    _ = ∑ S : Assignment m, |fourierCoeff ℝ g S| * gamma2Norm (chiMat S) := by
        refine Finset.sum_congr rfl fun S _ => gamma2Norm_smul _ _
    _ ≤ ∑ S : Assignment m, |fourierCoeff ℝ g S| * 1 := by
        refine Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hchi S) (abs_nonneg _)
    _ = fourierL1Norm g := by simp [fourierL1Norm]

/-- **XOR-Averaging `‖ĝ‖₁ ≤ γ₂(B)` Duality (`fourierL1_xorAvg_le_gamma2Norm`):**
any matrix `B` `eps`-approximating `boolMat (xorLift f)` averages to a function `g` satisfying
`‖g - boolZeroOne ℝ f‖_∞ ≤ eps` and `fourierL1Norm g ≤ gamma2Norm B`. -/
theorem fourierL1_xorAvg_le_gamma2Norm {m : ℕ} (f : Assignment m → Bool)
    {eps : ℝ} (B : Matrix (Assignment m) (Assignment m) ℝ)
    (hB : ∀ x y : Assignment m, |B x y - boolZeroOne ℝ f (vecXor x y)| ≤ eps) :
    let g : Assignment m → ℝ := fun z => ((2 : ℝ) ^ m)⁻¹ * ∑ x : Assignment m, B x (vecXor x z)
    (∀ z : Assignment m, |g z - boolZeroOne ℝ f z| ≤ eps) ∧
    fourierL1Norm g ≤ gamma2Norm B := by
  classical
  intro g
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · intro z
    have hdiff : g z - boolZeroOne ℝ f z =
        ((2 : ℝ) ^ m)⁻¹ * ∑ x : Assignment m, (B x (vecXor x z) - boolZeroOne ℝ f z) := by
      dsimp only [g]
      have h1 : boolZeroOne ℝ f z =
          ((2 : ℝ) ^ m)⁻¹ * ∑ _x : Assignment m, boolZeroOne ℝ f z := by
        rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [h2m_pos.ne']
      conv_lhs => rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h2m_pos)]
    have hsum : |∑ x : Assignment m, (B x (vecXor x z) - boolZeroOne ℝ f z)| ≤
        (2 : ℝ) ^ m * eps := by
      calc |∑ x : Assignment m, (B x (vecXor x z) - boolZeroOne ℝ f z)|
          ≤ ∑ x : Assignment m, |B x (vecXor x z) - boolZeroOne ℝ f z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Assignment m, eps := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hx := hB x (vecXor x z)
            simpa [PNP.XORCommFourierSparsityCore.vecXor_cancel_left] using hx
        _ = (2 : ℝ) ^ m * eps := by
            rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
              nsmul_eq_mul]
            norm_cast
    calc ((2 : ℝ) ^ m)⁻¹ * |∑ x : Assignment m, (B x (vecXor x z) - boolZeroOne ℝ f z)|
        ≤ ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * eps) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h2m_pos.le)
      _ = eps := by field_simp [h2m_pos.ne']
  · let sigma : Assignment m → ℝ := fun S => if 0 ≤ fourierCoeff ℝ g S then 1 else -1
    let C : Matrix (Assignment m) (Assignment m) ℝ :=
      hadamardMat m * Matrix.diagonal sigma * hadamardMat m
    have hC_norm : matOpNorm C ≤ 1 := by
      rw [matOpNorm_conj_of_symm_invol (hadamardMat_symm m) (hadamardMat_mul_self m)]
      refine matOpNorm_diagonal_le zero_le_one fun S => ?_
      dsimp only [sigma]
      split_ifs <;> norm_num
    have hC_entry : ∀ x y : Assignment m,
        C x y = ((2 : ℝ) ^ m)⁻¹ * ∑ S : Assignment m,
          sigma S * walshCharF ℝ S (vecXor x y) := by
      intro x y
      dsimp only [C]
      rw [Matrix.mul_apply]
      have hsq : (1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m)) =
          ((2 : ℝ) ^ m)⁻¹ := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt h2m_pos.le, one_div]
      calc ∑ S : Assignment m,
            (∑ k : Assignment m, hadamardMat m x k * (Matrix.diagonal sigma) k S) *
              hadamardMat m S y
          = ∑ S : Assignment m, (hadamardMat m x S * sigma S) * hadamardMat m S y := by
              refine Finset.sum_congr rfl fun S _ => ?_
              simp [Matrix.diagonal_apply]
        _ = ((2 : ℝ) ^ m)⁻¹ * ∑ S : Assignment m, sigma S * walshCharF ℝ S (vecXor x y) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              dsimp only [hadamardMat]
              rw [hadamardSign_eq_walshCharF x S, hadamardSign_eq_walshCharF S y,
                PNP.XORCommFourierSparsityCore.walshCharF_comm ℝ x S,
                ← PNP.XORCommFourierSparsityCore.walshCharF_mul_right ℝ S x y]
              calc (1 / Real.sqrt ((2 : ℝ) ^ m)) * walshCharF ℝ S x * sigma S *
                    ((1 / Real.sqrt ((2 : ℝ) ^ m)) * walshCharF ℝ S y)
                  = ((1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m))) *
                      (sigma S * (walshCharF ℝ S x * walshCharF ℝ S y)) := by ring
                _ = ((2 : ℝ) ^ m)⁻¹ * (sigma S * (walshCharF ℝ S x * walshCharF ℝ S y)) := by
                      rw [hsq]
    have hfrob_eq : frobInner B C = (2 : ℝ) ^ m * fourierL1Norm g := by
      dsimp only [frobInner]
      simp_rw [hC_entry]
      have hswap : (∑ x : Assignment m, ∑ y : Assignment m,
          B x y * (((2 : ℝ) ^ m)⁻¹ * ∑ S : Assignment m,
            sigma S * walshCharF ℝ S (vecXor x y))) =
          (2 : ℝ) ^ m * ∑ S : Assignment m, sigma S * fourierCoeff ℝ g S := by
        have hS_term : ∀ S : Assignment m,
            (2 : ℝ) ^ m * (sigma S * fourierCoeff ℝ g S) =
            ((2 : ℝ) ^ m)⁻¹ * sigma S *
              ∑ x : Assignment m, ∑ y : Assignment m, B x y * walshCharF ℝ S (vecXor x y) := by
          intro S
          have hxy : ∀ x : Assignment m,
              ∑ z : Assignment m, B x (vecXor x z) * walshCharF ℝ S z =
              ∑ y : Assignment m, B x y * walshCharF ℝ S (vecXor x y) := by
            intro x
            calc ∑ z : Assignment m, B x (vecXor x z) * walshCharF ℝ S z
                = ∑ z : Assignment m, B x (vecXor x (vecXor z x)) * walshCharF ℝ S (vecXor z x) :=
                    (sum_xor_shift x (fun z => B x (vecXor x z) * walshCharF ℝ S z)).symm
              _ = ∑ y : Assignment m, B x y * walshCharF ℝ S (vecXor x y) := by
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [PNP.XORCommFourierSparsityCore.vecXor_comm y x,
                      PNP.XORCommFourierSparsityCore.vecXor_cancel_left]
          dsimp only [fourierCoeff, g]
          have hsum_z : ∑ z : Assignment m,
              (((2 : ℝ) ^ m)⁻¹ * ∑ x : Assignment m, B x (vecXor x z)) * walshCharF ℝ S z =
              ((2 : ℝ) ^ m)⁻¹ *
                ∑ x : Assignment m, ∑ y : Assignment m, B x y * walshCharF ℝ S (vecXor x y) := by
            have h1 : ∀ z : Assignment m,
                (((2 : ℝ) ^ m)⁻¹ * ∑ x : Assignment m, B x (vecXor x z)) * walshCharF ℝ S z =
                ((2 : ℝ) ^ m)⁻¹ * ∑ x : Assignment m, B x (vecXor x z) * walshCharF ℝ S z := by
              intro z
              rw [mul_assoc, Finset.sum_mul]
            simp_rw [h1, ← Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun x _ => hxy x
          rw [hsum_z]
          field_simp [h2m_pos.ne']
        calc (∑ x : Assignment m, ∑ y : Assignment m,
              B x y * (((2 : ℝ) ^ m)⁻¹ * ∑ S : Assignment m,
                sigma S * walshCharF ℝ S (vecXor x y)))
            = ∑ x : Assignment m, ∑ y : Assignment m, ∑ S : Assignment m,
                ((2 : ℝ) ^ m)⁻¹ * sigma S * (B x y * walshCharF ℝ S (vecXor x y)) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun S _ => by ring
          _ = ∑ x : Assignment m, ∑ S : Assignment m, ∑ y : Assignment m,
                ((2 : ℝ) ^ m)⁻¹ * sigma S * (B x y * walshCharF ℝ S (vecXor x y)) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ S : Assignment m, ∑ x : Assignment m, ∑ y : Assignment m,
                ((2 : ℝ) ^ m)⁻¹ * sigma S * (B x y * walshCharF ℝ S (vecXor x y)) :=
                Finset.sum_comm
          _ = ∑ S : Assignment m, ((2 : ℝ) ^ m)⁻¹ * sigma S *
                ∑ x : Assignment m, ∑ y : Assignment m, B x y * walshCharF ℝ S (vecXor x y) := by
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ S : Assignment m, (2 : ℝ) ^ m * (sigma S * fourierCoeff ℝ g S) :=
                Finset.sum_congr rfl fun S _ => (hS_term S).symm
          _ = (2 : ℝ) ^ m * ∑ S : Assignment m, sigma S * fourierCoeff ℝ g S :=
                (Finset.mul_sum _ _ _).symm
      rw [hswap]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [sigma]
      split_ifs with hs
      · rw [one_mul, abs_of_nonneg hs]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]
    have hdual := abs_frobInner_le_gamma2Norm_mul_matOpNorm B C
    have hN : Real.sqrt (Fintype.card (Assignment m) : ℝ) *
        Real.sqrt (Fintype.card (Assignment m) : ℝ) = (2 : ℝ) ^ m := by
      rw [PNP.XORCommFourierSparsityCore.card_assignment, Nat.cast_pow, Nat.cast_ofNat]
      exact Real.mul_self_sqrt h2m_pos.le
    rw [hfrob_eq, hN] at hdual
    have hL1_nn : 0 ≤ fourierL1Norm g := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmul_le : (2 : ℝ) ^ m * fourierL1Norm g ≤ (2 : ℝ) ^ m * gamma2Norm B := by
      calc (2 : ℝ) ^ m * fourierL1Norm g
          = |(2 : ℝ) ^ m * fourierL1Norm g| :=
              (abs_of_nonneg (mul_nonneg h2m_pos.le hL1_nn)).symm
        _ ≤ (2 : ℝ) ^ m * gamma2Norm B * matOpNorm C := hdual
        _ ≤ (2 : ℝ) ^ m * gamma2Norm B * 1 :=
            mul_le_mul_of_nonneg_left hC_norm (mul_nonneg h2m_pos.le (gamma2Norm_nonneg B))
        _ = (2 : ℝ) ^ m * gamma2Norm B := mul_one _
    exact le_of_mul_le_mul_left hmul_le h2m_pos

/-- **Corollary 18 (Approximate Spectral Norm `O(1)` vs. Exact Spectral Norm `2^{Ω(n)}`):**
`rankOneBool n` admits an approximating function `g` with
`‖g - rankOneBool_{01} n‖_∞ ≤ (55 / 64)^8 < 3 / 10 < 1 / 3` and `‖ĝ‖₁ ≤ 2^64`, whereas its
exact Fourier `L₁`-norm satisfies `‖f̂‖₁^2 ≥ (9 / 320) · (4 / 3)^n` for `n ≥ 3` (and
`1 < ‖f̂‖₁` for `n ≥ 10`), separating `‖f̂‖₁,_{< 1/3}` from `‖f̂‖₁` without Cohen-idempotence
inversion. -/
theorem cor18_rankOne_approx_vs_exact_fourierL1 (n : ℕ) :
    (∃ g : Assignment (n * n) → ℝ,
      (∀ z : Assignment (n * n),
        |g z - boolZeroOne ℝ (rankOneBool n) z| ≤ (55 : ℝ) ^ 8 / 64 ^ 8) ∧
      (55 : ℝ) ^ 8 / 64 ^ 8 < 3 / 10 ∧ (3 : ℝ) / 10 < 1 / 3 ∧
      fourierL1Norm g ≤ (2 : ℝ) ^ 64) ∧
    (3 ≤ n → (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤
      fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) ^ 2) ∧
    (10 ≤ n → 1 < fourierL1Norm (boolZeroOne ℝ (rankOneBool n))) := by
  have heps_nn : (0 : ℝ) ≤ (55 : ℝ) ^ 8 / 64 ^ 8 := by norm_num
  obtain ⟨B, hB_err, hB_g2⟩ :=
    hasBPPCost_approxGamma2Norm_le_eps heps_nn (hasBPPCost_rankOne_eps n)
  have hB_err' : ∀ x y : Assignment (n * n),
      |B x y - boolZeroOne ℝ (rankOneBool n) (vecXor x y)| ≤ (55 : ℝ) ^ 8 / 64 ^ 8 := by
    intro x y
    have h := hB_err x y
    have hmat : boolMat (rankOneComm n) x y = boolZeroOne ℝ (rankOneBool n) (vecXor x y) := rfl
    rwa [hmat] at h
  obtain ⟨havg_err, havg_l1⟩ := fourierL1_xorAvg_le_gamma2Norm (rankOneBool n) B hB_err'
  have hmat_eq : boolMat (rankOneComm n) = xorMatrix (boolZeroOne ℝ (rankOneBool n)) := by
    ext x y; rfl
  have hg2_le : gamma2Norm (boolMat (rankOneComm n)) ≤
      fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) := by
    rw [hmat_eq]
    exact gamma2Norm_xorMatrix_le_fourierL1 _
  refine ⟨⟨_, havg_err, by norm_num, by norm_num, havg_l1.trans hB_g2⟩, ?_, ?_⟩
  · intro hn
    have h9 := thm9_gamma2_rankOne_sq_ge hn
    have hsq := pow_le_pow_left₀ (gamma2Norm_nonneg _) hg2_le 2
    exact h9.trans hsq
  · intro hn
    exact lt_of_lt_of_le (thm9_gamma2_rankOne_gt_one hn) hg2_le

/-- Every affine-equation cell indicator has Fourier `L₁`-norm at most `1`. -/
theorem fourierL1_affineCell_le_one {m : ℕ} {α : Type} :
    ∀ c : AffineCell m α,
      fourierL1Norm (fun x : Assignment m => if c.mem x then (1 : ℝ) else 0) ≤ 1
  | ⟨[], val⟩ => by
      dsimp only [fourierL1Norm]
      simp only [AffineCell.mem, List.all_nil, ↓reduceIte]
      have hconst : ∀ S : Assignment m,
          |fourierCoeff ℝ (fun _ : Assignment m => (1 : ℝ)) S| =
            if S = vecZero m then 1 else 0 := by
        intro S
        rw [PNP.XORCommFourierSparsityCore.fourierCoeff_const (F := ℝ) two_ne_zero 1 S]
        split_ifs <;> simp
      simp only [hconst, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_rfl
  | ⟨(a, b) :: rest, val⟩ => by
      have ih := fourierL1_affineCell_le_one ⟨rest, val⟩
      let h_rest : Assignment m → ℝ := fun x =>
        if (AffineCell.mk rest val).mem x then (1 : ℝ) else 0
      let h_cons : Assignment m → ℝ := fun x =>
        if (AffineCell.mk ((a, b) :: rest) val).mem x then (1 : ℝ) else 0
      change fourierL1Norm h_cons ≤ 1
      have hdecomp : ∀ x : Assignment m,
          h_cons x = (1 / 2 : ℝ) * h_rest x +
            ((1 / 2 : ℝ) * walshSignF ℝ b) * (h_rest x * walshCharF ℝ a x) := by
        intro x
        dsimp only [h_cons, h_rest, AffineCell.mem]
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
        have hpair : (if f2Dot a x = b then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) * (1 + walshSignF ℝ b * walshCharF ℝ a x) := by
          dsimp only [walshCharF]
          cases b <;> cases f2Dot a x <;> simp [walshSignF] <;> norm_num
        by_cases hr : (rest.all fun pr => f2Dot pr.1 x == pr.2) = true
        · by_cases hx : f2Dot a x = b
          · simp only [hr, hx, and_self, ↓reduceIte]
            have h1 : (1 / 2 : ℝ) * (1 + walshSignF ℝ b * walshCharF ℝ a x) = 1 := by
              rw [← hpair]; simp [hx]
            calc (1 : ℝ) = (1 / 2 : ℝ) * (1 + walshSignF ℝ b * walshCharF ℝ a x) * 1 := by
                  rw [h1, mul_one]
              _ = (1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * walshSignF ℝ b) * (1 * walshCharF ℝ a x) := by
                  ring
          · simp only [hr, hx, ↓reduceIte]
            have h0 : (1 / 2 : ℝ) * (1 + walshSignF ℝ b * walshCharF ℝ a x) = 0 := by
              rw [← hpair]; simp [hx]
            calc (0 : ℝ) = (1 / 2 : ℝ) * (1 + walshSignF ℝ b * walshCharF ℝ a x) * 1 := by
                  rw [h0, zero_mul]
              _ = (1 / 2 : ℝ) * 1 + ((1 / 2 : ℝ) * walshSignF ℝ b) * (1 * walshCharF ℝ a x) := by
                  ring
        · simp only [hr, Bool.false_eq_true, and_false, ↓reduceIte]
          ring
      have hfun : h_cons = fun x => (1 / 2 : ℝ) * h_rest x +
          ((1 / 2 : ℝ) * walshSignF ℝ b) * (h_rest x * walshCharF ℝ a x) := funext hdecomp
      have hcoeff : ∀ S : Assignment m,
          fourierCoeff ℝ h_cons S = (1 / 2 : ℝ) * fourierCoeff ℝ h_rest S +
            ((1 / 2 : ℝ) * walshSignF ℝ b) * fourierCoeff ℝ h_rest (vecXor S a) := by
        intro S
        rw [hfun, PNP.XORCommFourierSparsityCore.fourierCoeff_add,
          PNP.XORCommFourierSparsityCore.fourierCoeff_smul,
          PNP.XORCommFourierSparsityCore.fourierCoeff_smul]
        congr 2
        dsimp only [fourierCoeff]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, PNP.XORCommFourierSparsityCore.walshCharF_mul_left,
          PNP.XORCommFourierSparsityCore.vecXor_comm a S]
      have hL1_le : fourierL1Norm h_cons ≤ fourierL1Norm h_rest := by
        dsimp only [fourierL1Norm]
        have hterm : ∀ S : Assignment m,
            |fourierCoeff ℝ h_cons S| ≤ (1 / 2 : ℝ) * |fourierCoeff ℝ h_rest S| +
              (1 / 2 : ℝ) * |fourierCoeff ℝ h_rest (vecXor S a)| := by
          intro S
          rw [hcoeff S]
          have hsign : |((1 / 2 : ℝ) * walshSignF ℝ b)| = 1 / 2 := by
            cases b <;> simp [walshSignF]
          calc |(1 / 2 : ℝ) * fourierCoeff ℝ h_rest S +
                ((1 / 2 : ℝ) * walshSignF ℝ b) * fourierCoeff ℝ h_rest (vecXor S a)|
              ≤ |(1 / 2 : ℝ) * fourierCoeff ℝ h_rest S| +
                  |((1 / 2 : ℝ) * walshSignF ℝ b) * fourierCoeff ℝ h_rest (vecXor S a)| :=
                abs_add_le _ _
            _ = (1 / 2 : ℝ) * |fourierCoeff ℝ h_rest S| +
                  (1 / 2 : ℝ) * |fourierCoeff ℝ h_rest (vecXor S a)| := by
                rw [abs_mul, abs_mul, hsign, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc ∑ S : Assignment m, |fourierCoeff ℝ h_cons S|
            ≤ ∑ S : Assignment m, ((1 / 2 : ℝ) * |fourierCoeff ℝ h_rest S| +
                (1 / 2 : ℝ) * |fourierCoeff ℝ h_rest (vecXor S a)|) :=
              Finset.sum_le_sum fun S _ => hterm S
          _ = (1 / 2 : ℝ) * (∑ S : Assignment m, |fourierCoeff ℝ h_rest S|) +
                (1 / 2 : ℝ) * (∑ S : Assignment m, |fourierCoeff ℝ h_rest (vecXor S a)|) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = (1 / 2 : ℝ) * (∑ S : Assignment m, |fourierCoeff ℝ h_rest S|) +
                (1 / 2 : ℝ) * (∑ S : Assignment m, |fourierCoeff ℝ h_rest S|) := by
              rw [sum_xor_shift a (fun u => |fourierCoeff ℝ h_rest u|)]
          _ = ∑ S : Assignment m, |fourierCoeff ℝ h_rest S| := by ring
      exact hL1_le.trans ih

private theorem fourierL1Norm_add_le {m : ℕ} (g₁ g₂ : Assignment m → ℝ) :
    fourierL1Norm (fun x => g₁ x + g₂ x) ≤ fourierL1Norm g₁ + fourierL1Norm g₂ := by
  dsimp only [fourierL1Norm]
  calc ∑ S : Assignment m, |fourierCoeff ℝ (fun x => g₁ x + g₂ x) S|
      = ∑ S : Assignment m, |fourierCoeff ℝ g₁ S + fourierCoeff ℝ g₂ S| := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [PNP.XORCommFourierSparsityCore.fourierCoeff_add]
    _ ≤ ∑ S : Assignment m, (|fourierCoeff ℝ g₁ S| + |fourierCoeff ℝ g₂ S|) :=
          Finset.sum_le_sum fun S _ => abs_add_le _ _
    _ = ∑ S : Assignment m, |fourierCoeff ℝ g₁ S| +
          ∑ S : Assignment m, |fourierCoeff ℝ g₂ S| := Finset.sum_add_distrib

private theorem fourierL1Norm_pdt_restricted_le {m : ℕ} :
    ∀ (T : ParityDT m Bool) (eqs : List (Assignment m × Bool)),
      fourierL1Norm (fun x : Assignment m =>
        if (AffineCell.mk eqs true).mem x && T.eval x then (1 : ℝ) else 0) ≤
        (T.leaves : ℝ)
  | .leaf false, eqs => by
      have h0 : (fun x : Assignment m =>
          if (AffineCell.mk eqs true).mem x && (ParityDT.leaf false).eval x then (1 : ℝ) else 0) =
          fun _ => 0 := by
        funext x; simp [ParityDT.eval]
      rw [h0]
      have hz : fourierL1Norm (fun _ : Assignment m => (0 : ℝ)) = 0 := by
        dsimp only [fourierL1Norm, fourierCoeff]
        simp
      rw [hz]
      positivity
  | .leaf true, eqs => by
      have h1 : (fun x : Assignment m =>
          if (AffineCell.mk eqs true).mem x && (ParityDT.leaf true).eval x then (1 : ℝ) else 0) =
          fun x => if (AffineCell.mk eqs true).mem x then (1 : ℝ) else 0 := by
        funext x; simp [ParityDT.eval]
      rw [h1]
      exact (fourierL1_affineCell_le_one ⟨eqs, true⟩).trans (by simp [ParityDT.leaves])
  | .branch a k, eqs => by
      have ihF := fourierL1Norm_pdt_restricted_le (k false) ((a, false) :: eqs)
      have ihT := fourierL1Norm_pdt_restricted_le (k true) ((a, true) :: eqs)
      let gF : Assignment m → ℝ := fun x =>
        if (AffineCell.mk ((a, false) :: eqs) true).mem x && (k false).eval x then 1 else 0
      let gT : Assignment m → ℝ := fun x =>
        if (AffineCell.mk ((a, true) :: eqs) true).mem x && (k true).eval x then 1 else 0
      have hsum : (fun x : Assignment m =>
          if (AffineCell.mk eqs true).mem x && (ParityDT.branch a k).eval x then (1 : ℝ) else 0) =
          fun x => gF x + gT x := by
        funext x
        dsimp only [gF, gT, AffineCell.mem, ParityDT.eval]
        simp only [List.all_cons]
        by_cases hax : f2Dot a x = true <;>
          by_cases hrest : (eqs.all fun pr => f2Dot pr.1 x == pr.2) = true <;>
          simp [hax, hrest]
      rw [hsum]
      calc fourierL1Norm (fun x => gF x + gT x)
          ≤ fourierL1Norm gF + fourierL1Norm gT := fourierL1Norm_add_le gF gT
        _ ≤ ((k false).leaves : ℝ) + ((k true).leaves : ℝ) := add_le_add ihF ihT
        _ = ((ParityDT.branch a k).leaves : ℝ) := by
            dsimp only [ParityDT.leaves]
            push_cast
            ring

/-- **Corollary 19 (Deterministic vs. Randomized Parity Decision Tree Size `2^{Ω(n)}` vs. `O(1)`):**
every deterministic parity decision tree `T` computing `rankOneBool n` satisfies
`(9 / 320) · (4 / 3)^n ≤ (T.leaves)^2` for `n ≥ 3` (and `2 ≤ T.leaves` for `n ≥ 10`),
together with its monochromatic affine-subspace partition `pdt_to_affineSubspacePartition` of
size `≤ 2 ^ T.depth`, contrasting with `Theorem 6` (`rankOneBool_hasCoRPPDT_32_eps`: constant
depth `32` and false acceptance probability `≤ (55 / 64)^8 < 1 / 3`). -/
theorem cor19_rankOne_pdt_size_exp_lb {n : ℕ} (T : ParityDT (n * n) Bool)
    (hcomp : T.ComputesFn (rankOneBool n)) :
    (3 ≤ n → (9 : ℝ) / 320 * (4 / 3 : ℝ) ^ n ≤ (T.leaves : ℝ) ^ 2) ∧
    (10 ≤ n → 2 ≤ T.leaves) ∧
    (pdt_to_affineSubspacePartition T hcomp).cells.length ≤ 2 ^ T.depth := by
  have hpart := (pdt_to_affineSubspacePartition_spec T hcomp).1
  have hT_eq : (fun x : Assignment (n * n) =>
      if (AffineCell.mk ([] : List (Assignment (n * n) × Bool)) true).mem x && T.eval x
      then (1 : ℝ) else 0) = boolZeroOne ℝ (rankOneBool n) := by
    funext x
    simp [AffineCell.mem, boolZeroOne, hcomp x]
  have hL1_le : fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) ≤ (T.leaves : ℝ) := by
    rw [← hT_eq]
    exact fourierL1Norm_pdt_restricted_le T []
  have hcor18 := cor18_rankOne_approx_vs_exact_fourierL1 n
  refine ⟨?_, ?_, hpart⟩
  · intro hn3
    have hlb := hcor18.2.1 hn3
    have hnn : 0 ≤ fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq : fourierL1Norm (boolZeroOne ℝ (rankOneBool n)) ^ 2 ≤ (T.leaves : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn hL1_le 2
    exact hlb.trans hsq
  · intro hn10
    have hgt := hcor18.2.2 hn10
    have hleaf_gt : (1 : ℝ) < (T.leaves : ℝ) := lt_of_lt_of_le hgt hL1_le
    have hnat : 1 < T.leaves := by exact_mod_cast hleaf_gt
    omega

end PNP.GHR25Gamma2AndFourierSeparationTheorem


