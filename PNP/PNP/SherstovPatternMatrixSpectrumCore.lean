/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov Pattern Matrices & Exact Spectral Norm Theorem (`Theorem 4.3`)

This module formalizes Alexander A. Sherstov's `(N, n)` Pattern Matrix `PM(N, n, φ)`
(*The Pattern Matrix Method*, *SIAM J. Comput.* 40(6):1969–2000, 2011, `doi:10.1137/080733644`;
*STOC 2008*, pp. 85–94, `doi:10.1145/1374376.1374392`) and proves its exact singular-value and
spectral-norm decomposition (`Theorem 4.3`) purely algebraically using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Pattern Matrix Definitions (`Section 1`):**
   - For block count `n` and block size `t` (`N = n * t`, `0 < t`), defines row space
     `PMRow n t := Fin n → Fin t → Bool` (equivalent via `pmRowEquiv` to `Fin (n * t) → Bool`),
     block-selector space `PMChoice n t := Fin n → Fin t`, column space
     `PMCol n t := PMChoice n t × (Fin n → Bool)`, extraction map
     `pmExtract x (V, w) := fun i => xor (x i (V i)) (w i)`, and matrix
     `patternMatrix n t φ : Matrix (PMRow n t) (PMCol n t) ℝ`.

2. **Walsh Orthogonality & Block Gram Projections (`Section 2`):**
   - Expands `patternMatrix n t φ` in the Boolean Fourier basis
     `∑ S, fourierCoeff φ S • patternMatrix n t (walshChi S)`.
   - Proves pairwise orthogonality of the Walsh pattern matrices:
     `(patternMatrix n t (walshChi S))ᵀ * patternMatrix n t (walshChi T) = 0` and
     `patternMatrix n t (walshChi S) * (patternMatrix n t (walshChi T))ᵀ = 0` for `S ≠ T`.
   - Computes the exact diagonal Gram blocks `gramBlock n t S` and normalized symmetric
     pairwise-orthogonal projections `gramProj n t S` satisfying `P_Sᵀ = P_S`, `P_S² = P_S`,
     `P_S * P_T = 0` (`S ≠ T`), and Bessel's inequality `∑ S, vᵀ P_S v ≤ vᵀ v`.

3. **Exact Eigenbasis & Sherstov's Spectral Theorem (`Section 3`):**
   - Exhibits the complete family of orthogonal eigenvectors `pmEigenvec n t S v_S` with exact
     eigenvalues `fourierCoeff φ S ^ 2 * 2^(n * t) * t^(n - |S|) * 2^n`.
   - Proves the exact Rayleigh-quotient spectral upper bound (`patternMatrix_spectralNorm_le`),
     exact attainment (`patternMatrix_spectralNorm_attained`), exact Frobenius / Parseval identity
     (`patternMatrix_frobenius_sq`), and the normalized dual-matrix spectral bound
     (`patternMatrix_dual_spectral_bound`) for any dual polynomial orthogonal to degree `≤ d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.SherstovPatternMatrixSpectrumCore

open scoped BigOperators Matrix
open PNP.SherstovApproxDegreeDualCore

/-- Rewrite `(if P then a else b) = a` from `h : P` without invoking `simp`. -/
private theorem ite_eq_left' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

/-- Rewrite `(if P then a else b) = b` from `h : ¬P` without invoking `simp`. -/
private theorem ite_eq_right' {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-! ## Section 1: `(N, n)` Pattern Matrices & Dimensions -/

/-- Row index type of the `(n * t, n)` Pattern Matrix: `n` blocks of `t` bits each. -/
abbrev PMRow (n t : ℕ) : Type := Fin n → Fin t → Bool

/-- Block-selection index type `V(n * t, n)`: one coordinate `Fin t` per block `Fin n`. -/
abbrev PMChoice (n t : ℕ) : Type := Fin n → Fin t

/-- Column index type of the `(n * t, n)` Pattern Matrix: `V(n * t, n) × {0, 1}^n`. -/
abbrev PMCol (n t : ℕ) : Type := PMChoice n t × (Fin n → Bool)

/-- Explicit bijection between `PMRow n t` and flattened `(Fin (n * t) → Bool)` vectors. -/
def pmRowEquiv (n t : ℕ) : PMRow n t ≃ (Fin (n * t) → Bool) where
  toFun := blockFlatten
  invFun := blockUnflatten
  left_inv := blockUnflatten_flatten
  right_inv := blockFlatten_unflatten

/-- Cardinality of `PMRow n t` equals `2 ^ (n * t)`. -/
theorem card_pmRow (n t : ℕ) : Fintype.card (PMRow n t) = 2 ^ (n * t) := by
  rw [Fintype.card_congr (pmRowEquiv n t)]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- Cardinality of `PMChoice n t` equals `t ^ n`. -/
theorem card_pmChoice (n t : ℕ) : Fintype.card (PMChoice n t) = t ^ n := by
  simp [Fintype.card_fin]

/-- Cardinality of `PMCol n t` equals `t ^ n * 2 ^ n`. -/
theorem card_pmCol (n t : ℕ) : Fintype.card (PMCol n t) = t ^ n * 2 ^ n := by
  simp [PMCol, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Pattern-matrix input extraction `x|_V ⊕ w : Fin n → Bool`. -/
def pmExtract {n t : ℕ} (x : PMRow n t) (vw : PMCol n t) : Fin n → Bool :=
  fun i => xor (x i (vw.1 i)) (vw.2 i)

/-- The `(n * t, n)` Pattern Matrix `PM(n * t, n, φ)` indexed by `PMRow n t` and `PMCol n t`. -/
def patternMatrix (n t : ℕ) (φ : (Fin n → Bool) → ℝ) : Matrix (PMRow n t) (PMCol n t) ℝ :=
  fun x vw => φ (pmExtract x vw)

/-- Flattened-row view of `patternMatrix n t φ` over `(Fin (n * t) → Bool)`. -/
def patternMatrixFlat (n t : ℕ) (φ : (Fin n → Bool) → ℝ) :
    Matrix (Fin (n * t) → Bool) (PMCol n t) ℝ :=
  fun x vw => φ (pmExtract (blockUnflatten x) vw)

/-- `patternMatrix` is linear in `φ` under pointwise addition and scalar multiplication. -/
theorem patternMatrix_add (n t : ℕ) (φ ψ : (Fin n → Bool) → ℝ) :
    patternMatrix n t (φ + ψ) = patternMatrix n t φ + patternMatrix n t ψ := by
  ext x vw; rfl

/-- Scaling law for `patternMatrix`. -/
theorem patternMatrix_smul (n t : ℕ) (c : ℝ) (φ : (Fin n → Bool) → ℝ) :
    patternMatrix n t (c • φ) = c • patternMatrix n t φ := by
  ext x vw; rfl

/-- Fourier decomposition of `patternMatrix`:
`PM(n * t, n, φ) = ∑ S, φ̂(S) • PM(n * t, n, χ_S)`. -/
theorem patternMatrix_eq_sum_walsh (n t : ℕ) (φ : (Fin n → Bool) → ℝ) :
    patternMatrix n t φ =
      ∑ S : Finset (Fin n), fourierCoeff φ S • patternMatrix n t (walshChi S) := by
  ext x vw
  simp only [patternMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact fourier_expansion φ (pmExtract x vw)

/-- Multiplicative factorization of Walsh pattern-matrix entries:
`PM(n * t, n, χ_S)(x, (V, w)) = (∏ i ∈ S, sgn (x i (V i))) * χ_S(w)`. -/
theorem patternMatrix_walsh_entry (n t : ℕ) (S : Finset (Fin n)) (x : PMRow n t) (vw : PMCol n t) :
    patternMatrix n t (walshChi S) x vw =
      (∏ i ∈ S, sgn (x i (vw.1 i))) * walshChi S vw.2 := by
  simp only [patternMatrix, pmExtract, walshChi]
  simp_rw [sgn_xor]
  exact Finset.prod_mul_distrib

/-! ## Section 2: Walsh Orthogonality, Block Gram Matrices, & Bessel's Inequality -/

/-- Flip one bit `j₀` of a Boolean vector `u : Fin t → Bool`. -/
private def flipBit {t : ℕ} (j₀ : Fin t) (u : Fin t → Bool) : Fin t → Bool :=
  fun j => if j = j₀ then !u j else u j

private theorem flipBit_involutive {t : ℕ} (j₀ : Fin t) (u : Fin t → Bool) :
    flipBit j₀ (flipBit j₀ u) = u := by
  funext j
  dsimp only [flipBit]
  split_ifs <;> simp

private theorem sum_sgn_coord_zero {t : ℕ} (j₀ : Fin t) :
    (∑ u : Fin t → Bool, sgn (u j₀)) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := flipBit j₀
      invFun := flipBit j₀
      left_inv := flipBit_involutive j₀
      right_inv := flipBit_involutive j₀ }
  have hneg : ∀ u : Fin t → Bool, sgn ((e u) j₀) = -sgn (u j₀) := fun u => by
    dsimp only [e, Equiv.coe_fn_mk, flipBit]
    simp only [↓reduceIte]
    cases u j₀ <;> norm_num [sgn]
  have hsum : (∑ u : Fin t → Bool, sgn (u j₀)) = -(∑ u : Fin t → Bool, sgn (u j₀)) := by
    conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

private theorem sum_sgn_coord_mul_ne {t : ℕ} {j₀ j₁ : Fin t} (hne : j₀ ≠ j₁) :
    (∑ u : Fin t → Bool, sgn (u j₀) * sgn (u j₁)) = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := flipBit j₀
      invFun := flipBit j₀
      left_inv := flipBit_involutive j₀
      right_inv := flipBit_involutive j₀ }
  have hneg : ∀ u : Fin t → Bool, sgn ((e u) j₀) * sgn ((e u) j₁) = -(sgn (u j₀) * sgn (u j₁)) :=
    fun u => by
      dsimp only [e, Equiv.coe_fn_mk, flipBit]
      have h10 : j₁ ≠ j₀ := hne.symm
      simp only [↓reduceIte, h10]
      cases u j₀ <;> cases u j₁ <;> norm_num [sgn]
  have hsum : (∑ u : Fin t → Bool, sgn (u j₀) * sgn (u j₁)) =
      -(∑ u : Fin t → Bool, sgn (u j₀) * sgn (u j₁)) := by
    conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

private theorem sum_sgn_coord_mul_eq {t : ℕ} (j₀ : Fin t) :
    (∑ u : Fin t → Bool, sgn (u j₀) * sgn (u j₀)) = (2 ^ t : ℝ) := by
  simp_rw [sgn_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- Exact Gram block matrix `gramBlock n t S` on `PMCol n t`:
entry `((V, w), (V', w'))` is `2^(n * t) * χ_S(w) * χ_S(w')` if `V|_S = V'|_S`, else `0`. -/
def gramBlock (n t : ℕ) (S : Finset (Fin n)) : Matrix (PMCol n t) (PMCol n t) ℝ :=
  fun vw₁ vw₂ =>
    if ∀ i ∈ S, vw₁.1 i = vw₂.1 i then
      ((2 ^ (n * t) : ℕ) : ℝ) * walshChi S vw₁.2 * walshChi S vw₂.2
    else 0

/-- Exact Gram product of two Walsh pattern matrices: equals `gramBlock n t S` when `S = T` and
`0` when `S ≠ T`. -/
theorem pm_walsh_transpose_mul (n t : ℕ) (S T : Finset (Fin n)) :
    (patternMatrix n t (walshChi S))ᵀ * patternMatrix n t (walshChi T) =
      if S = T then gramBlock n t S else 0 := by
  classical
  ext vw₁ vw₂
  rw [Matrix.mul_apply]
  have hterm : ∀ x : PMRow n t,
      (patternMatrix n t (walshChi S))ᵀ vw₁ x * patternMatrix n t (walshChi T) x vw₂ =
        (walshChi S vw₁.2 * walshChi T vw₂.2) *
          ∏ i : Fin n,
            (if i ∈ S then sgn (x i (vw₁.1 i)) else 1) *
            (if i ∈ T then sgn (x i (vw₂.1 i)) else 1) := by
    intro x
    rw [Matrix.transpose_apply, patternMatrix_walsh_entry, patternMatrix_walsh_entry]
    have hS : (∏ i ∈ S, sgn (x i (vw₁.1 i))) =
        ∏ i : Fin n, if i ∈ S then sgn (x i (vw₁.1 i)) else 1 := by
      rw [← Finset.prod_filter]
      exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
    have hT : (∏ i ∈ T, sgn (x i (vw₂.1 i))) =
        ∏ i : Fin n, if i ∈ T then sgn (x i (vw₂.1 i)) else 1 := by
      rw [← Finset.prod_filter]
      exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
    rw [hS, hT]
    calc
      (∏ i : Fin n, if i ∈ S then sgn (x i (vw₁.1 i)) else 1) * walshChi S vw₁.2 *
          ((∏ i : Fin n, if i ∈ T then sgn (x i (vw₂.1 i)) else 1) * walshChi T vw₂.2)
        = (walshChi S vw₁.2 * walshChi T vw₂.2) *
            ((∏ i : Fin n, if i ∈ S then sgn (x i (vw₁.1 i)) else 1) *
             (∏ i : Fin n, if i ∈ T then sgn (x i (vw₂.1 i)) else 1)) := by ring
      _ = (walshChi S vw₁.2 * walshChi T vw₂.2) *
            ∏ i : Fin n,
              (if i ∈ S then sgn (x i (vw₁.1 i)) else 1) *
              (if i ∈ T then sgn (x i (vw₂.1 i)) else 1) := by rw [← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [(Fintype.prod_sum (fun i (u : Fin t → Bool) =>
      (if i ∈ S then sgn (u (vw₁.1 i)) else 1) *
      (if i ∈ T then sgn (u (vw₂.1 i)) else 1))).symm]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, gramBlock]
    by_cases hV : ∀ i ∈ S, vw₁.1 i = vw₂.1 i
    · have hif : (if ∀ i ∈ S, vw₁.1 i = vw₂.1 i then
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi S vw₁.2 * walshChi S vw₂.2 else 0) =
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi S vw₁.2 * walshChi S vw₂.2 :=
        ite_eq_left' _ _ hV
      rw [hif]
      have hfac : ∀ i : Fin n,
          (∑ u : Fin t → Bool,
            (if i ∈ S then sgn (u (vw₁.1 i)) else 1) *
            (if i ∈ S then sgn (u (vw₂.1 i)) else 1)) = (2 ^ t : ℝ) := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, hV i hi]
          exact sum_sgn_coord_mul_eq (vw₂.1 i)
        · simp only [hi, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul]
      push_cast
      ring
    · simp only [hV, ↓reduceIte]
      push Not at hV
      obtain ⟨i₀, hi₀S, hi₀ne⟩ := hV
      have hzero : (∏ i : Fin n, ∑ u : Fin t → Bool,
          (if i ∈ S then sgn (u (vw₁.1 i)) else 1) *
          (if i ∈ S then sgn (u (vw₂.1 i)) else 1)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp only [hi₀S, ↓reduceIte]
        exact sum_sgn_coord_mul_ne hi₀ne
      rw [hzero, mul_zero]
  · simp only [hST, ↓reduceIte, Matrix.zero_apply]
    have hex : ∃ i₀ : Fin n, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∉ S ∧ i₀ ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      exact ⟨fun hiS => (h i).1 hiS, fun hiT => by_contra fun hiS => (h i).2 hiS hiT⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : (∏ i : Fin n, ∑ u : Fin t → Bool,
        (if i ∈ S then sgn (u (vw₁.1 i)) else 1) *
        (if i ∈ T then sgn (u (vw₂.1 i)) else 1)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩
      · simp only [hS, hT, ↓reduceIte, mul_one]
        exact sum_sgn_coord_zero (vw₁.1 i₀)
      · simp only [hS, hT, ↓reduceIte, one_mul]
        exact sum_sgn_coord_zero (vw₂.1 i₀)
    rw [hzero, mul_zero]

/-- Orthogonality of row spaces for distinct Walsh characters:
`PM(n * t, n, χ_S) * PM(n * t, n, χ_T)ᵀ = 0` whenever `S ≠ T`. -/
theorem pm_walsh_mul_transpose_ne (n t : ℕ) {S T : Finset (Fin n)} (hST : S ≠ T) :
    patternMatrix n t (walshChi S) * (patternMatrix n t (walshChi T))ᵀ = 0 := by
  ext x₁ x₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hterm : ∀ vw : PMCol n t,
      patternMatrix n t (walshChi S) x₁ vw * (patternMatrix n t (walshChi T))ᵀ vw x₂ =
        ((∏ i ∈ S, sgn (x₁ i (vw.1 i))) * (∏ i ∈ T, sgn (x₂ i (vw.1 i)))) *
          (walshChi S vw.2 * walshChi T vw.2) := by
    intro vw
    rw [Matrix.transpose_apply, patternMatrix_walsh_entry, patternMatrix_walsh_entry]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun V _ => ?_
  dsimp only
  rw [← Finset.mul_sum, sum_walshChi_mul]
  simp [hST]

/-- `gramBlock` symmetry: `(gramBlock n t S)ᵀ = gramBlock n t S`. -/
theorem gramBlock_transpose (n t : ℕ) (S : Finset (Fin n)) :
    (gramBlock n t S)ᵀ = gramBlock n t S := by
  ext vw₁ vw₂
  dsimp only [Matrix.transpose_apply, gramBlock]
  by_cases h1 : ∀ i ∈ S, vw₂.1 i = vw₁.1 i
  · have h2 : ∀ i ∈ S, vw₁.1 i = vw₂.1 i := fun i hi => (h1 i hi).symm
    rw [ite_eq_left' _ _ h1, ite_eq_left' _ _ h2]
    ring
  · have h2 : ¬ ∀ i ∈ S, vw₁.1 i = vw₂.1 i := fun h => h1 fun i hi => (h i hi).symm
    rw [ite_eq_right' _ _ h1, ite_eq_right' _ _ h2]

/-- Eigenvalue associated with degree `S.card` in `PM(n * t, n, φ)`:
`2^(n * t) * t^(n - |S|) * 2^n`. -/
noncomputable def pmEigVal (n t : ℕ) (S : Finset (Fin n)) : ℝ :=
  ((2 ^ (n * t) * t ^ (n - S.card) * 2 ^ n : ℕ) : ℝ)

/-- Positivity of `pmEigVal n t S` when `0 < t`. -/
theorem pmEigVal_pos (n : ℕ) {t : ℕ} (ht : 0 < t) (S : Finset (Fin n)) :
    0 < pmEigVal n t S := by
  dsimp only [pmEigVal]
  exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos ht))
    (Nat.pow_pos (by decide)))

/-- Relation between `pmEigVal` and matrix dimensions `|PMRow n t| * |PMCol n t|`:
for `0 < t`, `pmEigVal n t S = |PMRow n t| * |PMCol n t| * (1 / t)^|S|`. -/
theorem pmEigVal_eq_dims_mul (n : ℕ) {t : ℕ} (ht : 0 < t) (S : Finset (Fin n)) :
    pmEigVal n t S =
      (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
        (1 / (t : ℝ)) ^ S.card := by
  rw [card_pmRow, card_pmCol]
  dsimp only [pmEigVal]
  have hS_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hpow : t ^ n = t ^ S.card * t ^ (n - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  have ht_pos : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [hpow]
  push_cast
  rw [one_div_pow]
  field_simp [ht_pos]

/-- Exact algebra of `gramBlock` multiplication:
`gramBlock S * gramBlock T = if S = T then pmEigVal n t S • gramBlock S else 0`. -/
theorem gramBlock_mul (n t : ℕ) (S T : Finset (Fin n)) :
    gramBlock n t S * gramBlock n t T =
      if S = T then pmEigVal n t S • gramBlock n t S else 0 := by
  classical
  ext vw₁ vw₃
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ V₂ : PMChoice n t, ∀ w₂ : Fin n → Bool,
      gramBlock n t S vw₁ (V₂, w₂) * gramBlock n t T (V₂, w₂) vw₃ =
        ((if (∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ T, V₂ i = vw₃.1 i) then
          ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi T vw₃.2 else 0)) *
          (walshChi S w₂ * walshChi T w₂) := by
    intro V₂ w₂
    dsimp only [gramBlock]
    (split_ifs with h1 h2 h3 <;> simp_all)
    ring
  have hsplit : (∑ V₂ : PMChoice n t, ∑ w₂ : Fin n → Bool,
      gramBlock n t S vw₁ (V₂, w₂) * gramBlock n t T (V₂, w₂) vw₃) =
      (∑ V₂ : PMChoice n t,
        if (∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ T, V₂ i = vw₃.1 i) then
          ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi T vw₃.2 else 0) *
      (∑ w₂ : Fin n → Bool, walshChi S w₂ * walshChi T w₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun V₂ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ => hterm V₂ w₂
  rw [hsplit, sum_walshChi_mul]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    by_cases hV : ∀ i ∈ S, vw₁.1 i = vw₃.1 i
    · have hcond : ∀ V₂ : PMChoice n t,
          ((∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i)) ↔
            (∀ i ∈ S, V₂ i = vw₁.1 i) := fun V₂ =>
        ⟨fun h i hi => (h.1 i hi).symm,
         fun h => ⟨fun i hi => (h i hi).symm, fun i hi => (h i hi).trans (hV i hi)⟩⟩
      let extChoice := { i : Fin n // i ∉ S } → Fin t
      let eFib : { V₂ : PMChoice n t // ∀ i ∈ S, V₂ i = vw₁.1 i } ≃ extChoice :=
        { toFun := fun V₂ i => V₂.1 i.1
          invFun := fun f => ⟨fun i => if hi : i ∈ S then vw₁.1 i else f ⟨i, hi⟩,
            fun i hi => by simp [hi]⟩
          left_inv := fun V₂ => by
            ext i
            by_cases hi : i ∈ S
            · simp [hi, V₂.2 i hi]
            · simp [hi]
          right_inv := fun f => by
            funext i
            simp [i.2] }
      have hcard_fib : (Finset.univ.filter (fun V₂ : PMChoice n t =>
          ∀ i ∈ S, V₂ i = vw₁.1 i)).card = t ^ (n - S.card) := by
        rw [← Fintype.card_subtype, Fintype.card_congr eFib]
        simp only [extChoice, Fintype.card_fun, Fintype.card_fin]
        congr 1
        have hcomp : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Finset.univ \ S := by
          ext i; simp
        have hsub : (Fintype.card { i : Fin n // i ∉ S }) = (Finset.univ \ S).card := by
          rw [← hcomp, Fintype.card_subtype]
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin]
      have hsumV : (∑ V₂ : PMChoice n t,
          if (∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i) then
            ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi S vw₃.2 else 0) =
          (t ^ (n - S.card) : ℝ) *
            (((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi S vw₃.2) := by
        have hrw : ∀ V₂ : PMChoice n t,
            (if (∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i) then
              ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi S vw₃.2 else 0) =
            if (∀ i ∈ S, V₂ i = vw₁.1 i) then
              ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi S vw₃.2 else 0 := by
          intro V₂
          by_cases h : ∀ i ∈ S, V₂ i = vw₁.1 i
          · have hc1 := (hcond V₂).mpr h
            rw [ite_eq_left' _ _ hc1, ite_eq_left' _ _ h]
          · have hnot : ¬ ((∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i)) :=
              fun hc => h ((hcond V₂).mp hc)
            rw [ite_eq_right' _ _ hnot, ite_eq_right' _ _ h]
        simp_rw [hrw, ← Finset.sum_filter, Finset.sum_const, hcard_fib, nsmul_eq_mul]
        push_cast
        rfl
      rw [hsumV]
      dsimp only [pmEigVal, gramBlock]
      have hif : (if ∀ i ∈ S, vw₁.1 i = vw₃.1 i then
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi S vw₁.2 * walshChi S vw₃.2 else 0) =
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi S vw₁.2 * walshChi S vw₃.2 :=
        ite_eq_left' _ _ hV
      rw [hif]
      push_cast
      ring
    · have hnone : ∀ V₂ : PMChoice n t,
          ¬ ((∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i)) := by
        intro V₂ ⟨h1, h2⟩
        exact hV fun i hi => (h1 i hi).trans (h2 i hi)
      have hsum0 : (∑ V₂ : PMChoice n t,
          if (∀ i ∈ S, vw₁.1 i = V₂ i) ∧ (∀ i ∈ S, V₂ i = vw₃.1 i) then
            ((2 ^ (n * t) : ℕ) : ℝ) ^ 2 * walshChi S vw₁.2 * walshChi S vw₃.2 else 0) = 0 :=
        Finset.sum_eq_zero fun V₂ _ => ite_eq_right' _ _ (hnone V₂)
      rw [hsum0, zero_mul]
      dsimp only [gramBlock]
      rw [ite_eq_right' _ _ hV, mul_zero]
  · rw [ite_eq_right' _ _ hST, mul_zero, ite_eq_right' _ _ hST]
    rfl

/-- Normalized spectral projection `gramProj n t S := (pmEigVal n t S)⁻¹ • gramBlock n t S`. -/
noncomputable def gramProj (n t : ℕ) (S : Finset (Fin n)) : Matrix (PMCol n t) (PMCol n t) ℝ :=
  (pmEigVal n t S)⁻¹ • gramBlock n t S

/-- Symmetry of `gramProj`. -/
theorem gramProj_transpose (n t : ℕ) (S : Finset (Fin n)) :
    (gramProj n t S)ᵀ = gramProj n t S := by
  dsimp only [gramProj]
  rw [Matrix.transpose_smul, gramBlock_transpose]

/-- Idempotence and mutual orthogonality of `gramProj` (`0 < t`):
`gramProj n t S * gramProj n t T = if S = T then gramProj n t S else 0`. -/
theorem gramProj_mul (n : ℕ) {t : ℕ} (ht : 0 < t) (S T : Finset (Fin n)) :
    gramProj n t S * gramProj n t T = if S = T then gramProj n t S else 0 := by
  dsimp only [gramProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, gramBlock_mul]
  by_cases hST : S = T
  · subst hST
    have hpos : pmEigVal n t S ≠ 0 := ne_of_gt (pmEigVal_pos n ht S)
    simp only [↓reduceIte, smul_smul]
    congr 1
    field_simp [hpos]
  · simp [hST]

/-- Exact spectral decomposition of `M(φ)ᵀ * M(φ)`:
`M(φ)ᵀ * M(φ) = ∑ S, (φ̂(S)^2 * pmEigVal n t S) • gramProj n t S`. -/
theorem patternMatrix_gram_decomp (n : ℕ) {t : ℕ} (ht : 0 < t) (φ : (Fin n → Bool) → ℝ) :
    (patternMatrix n t φ)ᵀ * patternMatrix n t φ =
      ∑ S : Finset (Fin n),
        ((fourierCoeff φ S) ^ 2 * pmEigVal n t S) • gramProj n t S := by
  rw [patternMatrix_eq_sum_walsh]
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, pm_walsh_transpose_mul]
  have hcollapse : ∀ S : Finset (Fin n),
      (∑ T : Finset (Fin n),
        fourierCoeff φ S • (fourierCoeff φ T • if S = T then gramBlock n t S else 0)) =
        (fourierCoeff φ S) ^ 2 • gramBlock n t S := by
    intro S
    rw [Finset.sum_eq_single S]
    · simp only [↓reduceIte, smul_smul, sq]
    · intro T _ hTS
      have hne : S ≠ T := hTS.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ S) h
  simp_rw [hcollapse]
  refine Finset.sum_congr rfl fun S _ => ?_
  dsimp only [gramProj]
  rw [smul_smul]
  have hpos : pmEigVal n t S ≠ 0 := ne_of_gt (pmEigVal_pos n ht S)
  congr 1
  field_simp [hpos]

/-- Nonnegativity of `vᵀ P_S v`. -/
theorem dotProduct_gramProj_nonneg (n : ℕ) {t : ℕ} (ht : 0 < t) (S : Finset (Fin n))
    (v : PMCol n t → ℝ) :
    0 ≤ dotProduct v (gramProj n t S *ᵥ v) := by
  have heq : dotProduct v (gramProj n t S *ᵥ v) =
      dotProduct (gramProj n t S *ᵥ v) (gramProj n t S *ᵥ v) := by
    calc
      dotProduct v (gramProj n t S *ᵥ v)
        = dotProduct v ((gramProj n t S * gramProj n t S) *ᵥ v) := by
          rw [gramProj_mul n ht S S]
          simp only [↓reduceIte]
      _ = dotProduct v (gramProj n t S *ᵥ (gramProj n t S *ᵥ v)) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (v ᵥ* gramProj n t S) (gramProj n t S *ᵥ v) :=
          Matrix.dotProduct_mulVec v (gramProj n t S) (gramProj n t S *ᵥ v)
      _ = dotProduct ((gramProj n t S)ᵀ *ᵥ v) (gramProj n t S *ᵥ v) := by
          rw [← Matrix.mulVec_transpose]
      _ = dotProduct (gramProj n t S *ᵥ v) (gramProj n t S *ᵥ v) := by
          rw [gramProj_transpose]
  rw [heq]
  exact Finset.sum_nonneg fun y _ => mul_self_nonneg _

/-- **Bessel's Inequality for Pattern Matrix Projections:**
For every `v : PMCol n t → ℝ` (`0 < t`), `∑ S, vᵀ P_S v ≤ vᵀ v`. -/
theorem bessel_gramProj (n : ℕ) {t : ℕ} (ht : 0 < t) (v : PMCol n t → ℝ) :
    (∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v)) ≤ dotProduct v v := by
  let projSum : PMCol n t → ℝ := ∑ S : Finset (Fin n), gramProj n t S *ᵥ v
  let r : PMCol n t → ℝ := v - projSum
  have hr_nonneg : 0 ≤ dotProduct r r := Finset.sum_nonneg fun y _ => mul_self_nonneg _
  have hcross : ∀ S T : Finset (Fin n),
      dotProduct (gramProj n t S *ᵥ v) (gramProj n t T *ᵥ v) =
        if S = T then dotProduct v (gramProj n t S *ᵥ v) else 0 := by
    intro S T
    calc
      dotProduct (gramProj n t S *ᵥ v) (gramProj n t T *ᵥ v)
        = dotProduct ((gramProj n t S)ᵀ *ᵥ v) (gramProj n t T *ᵥ v) := by
          rw [gramProj_transpose]
      _ = dotProduct (v ᵥ* gramProj n t S) (gramProj n t T *ᵥ v) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct v (gramProj n t S *ᵥ (gramProj n t T *ᵥ v)) :=
          (Matrix.dotProduct_mulVec v (gramProj n t S) (gramProj n t T *ᵥ v)).symm
      _ = dotProduct v ((gramProj n t S * gramProj n t T) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
      _ = if S = T then dotProduct v (gramProj n t S *ᵥ v) else 0 := by
          rw [gramProj_mul n ht S T]
          split_ifs <;> simp
  have hdot_vp : dotProduct v projSum =
      ∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v) := by
    dsimp only [projSum]
    rw [dotProduct_sum]
  have hdot_pv : dotProduct projSum v =
      ∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v) := by
    rw [dotProduct_comm, hdot_vp]
  have hdot_pp : dotProduct projSum projSum =
      ∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v) := by
    dsimp only [projSum]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [dotProduct_sum]
    simp_rw [hcross]
    simp
  have hexp : dotProduct r r = dotProduct v v -
      ∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v) := by
    dsimp only [r]
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hdot_vp, hdot_pv, hdot_pp]
    ring
  linarith

/-! ## Section 3: Exact Eigenvectors & Sherstov's Spectral Norm Theorem (`Theorem 4.3`) -/

/-- Explicit orthogonal eigenvector `pmEigenvec n t S vS` indexed by `(S, vS : S → Fin t)`:
takes value `χ_S(w)` when `V|_S = vS` and `0` otherwise. -/
def pmEigenvec (n t : ℕ) (S : Finset (Fin n)) (vS : S → Fin t) : PMCol n t → ℝ :=
  fun vw => if ∀ i : S, vw.1 i.1 = vS i then walshChi S vw.2 else 0

/-- Squared Euclidean norm of `pmEigenvec n t S vS` equals `t^(n - |S|) * 2^n`. -/
theorem pmEigenvec_norm_sq (n t : ℕ) (S : Finset (Fin n)) (vS : S → Fin t) :
    dotProduct (pmEigenvec n t S vS) (pmEigenvec n t S vS) =
      ((t ^ (n - S.card) * 2 ^ n : ℕ) : ℝ) := by
  let extChoice := { i : Fin n // i ∉ S } → Fin t
  let eFib : { V : PMChoice n t // ∀ i : S, V i.1 = vS i } ≃ extChoice :=
    { toFun := fun V i => V.1 i.1
      invFun := fun f => ⟨fun i => if hi : i ∈ S then vS ⟨i, hi⟩ else f ⟨i, hi⟩,
        fun i => by simp [i.2]⟩
      left_inv := fun V => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi, V.2 ⟨i, hi⟩]
        · simp [hi]
      right_inv := fun f => by
        funext i
        simp [i.2] }
  have hcard_fib : (Finset.univ.filter (fun V : PMChoice n t =>
      ∀ i : S, V i.1 = vS i)).card = t ^ (n - S.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eFib]
    simp only [extChoice, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hcomp : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Finset.univ \ S := by
      ext i; simp
    have hsub : (Fintype.card { i : Fin n // i ∉ S }) = (Finset.univ \ S).card := by
      rw [← hcomp, Fintype.card_subtype]
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]
  rw [dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ V : PMChoice n t,
      (∑ w : Fin n → Bool, pmEigenvec n t S vS (V, w) * pmEigenvec n t S vS (V, w)) =
        if ∀ i : S, V i.1 = vS i then (2 ^ n : ℝ) else 0 := by
    intro V
    dsimp only [pmEigenvec]
    split_ifs with hV
    · simp_rw [walshChi_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard_fib, nsmul_eq_mul]
  push_cast
  ring

/-- `gramProj n t T *ᵥ pmEigenvec n t S vS = if T = S then pmEigenvec n t S vS else 0`. -/
theorem gramProj_mulVec_eigenvec (n : ℕ) {t : ℕ} (ht : 0 < t) (S T : Finset (Fin n))
    (vS : S → Fin t) :
    gramProj n t T *ᵥ pmEigenvec n t S vS =
      if T = S then pmEigenvec n t S vS else 0 := by
  ext vw₁
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  dsimp only [gramProj, Matrix.smul_apply, smul_eq_mul, gramBlock, pmEigenvec]
  have hsplit : (∑ V₂ : PMChoice n t, ∑ w₂ : Fin n → Bool,
      ((pmEigVal n t T)⁻¹ *
        if ∀ i ∈ T, vw₁.1 i = V₂ i then
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2 * walshChi T w₂
        else 0) *
      (if ∀ i : S, V₂ i.1 = vS i then walshChi S w₂ else 0)) =
      (pmEigVal n t T)⁻¹ *
      (∑ V₂ : PMChoice n t,
        if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : S, V₂ i.1 = vS i) then
          ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
        else 0) *
      (∑ w₂ : Fin n → Bool, walshChi T w₂ * walshChi S w₂) := by
    symm
    calc
      (pmEigVal n t T)⁻¹ *
          (∑ V₂ : PMChoice n t,
            if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : S, V₂ i.1 = vS i) then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0) *
          (∑ w₂ : Fin n → Bool, walshChi T w₂ * walshChi S w₂)
        = (∑ V₂ : PMChoice n t, ((pmEigVal n t T)⁻¹ *
            if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : S, V₂ i.1 = vS i) then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0)) * ∑ w₂ : Fin n → Bool, walshChi T w₂ * walshChi S w₂ := by
          congr 1
          exact Finset.mul_sum _ _ _
      _ = ∑ V₂ : PMChoice n t, ((pmEigVal n t T)⁻¹ *
            if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : S, V₂ i.1 = vS i) then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0) * ∑ w₂ : Fin n → Bool, walshChi T w₂ * walshChi S w₂ :=
          Finset.sum_mul _ _ _
      _ = ∑ V₂ : PMChoice n t, (pmEigVal n t T)⁻¹ *
            ((if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : S, V₂ i.1 = vS i) then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0) * ∑ w₂ : Fin n → Bool, walshChi T w₂ * walshChi S w₂) := by
          refine Finset.sum_congr rfl fun V₂ _ => ?_
          rw [mul_assoc]
      _ = ∑ V₂ : PMChoice n t, ∑ w₂ : Fin n → Bool,
            ((pmEigVal n t T)⁻¹ *
              if ∀ i ∈ T, vw₁.1 i = V₂ i then
                ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2 * walshChi T w₂
              else 0) *
            (if ∀ i : S, V₂ i.1 = vS i then walshChi S w₂ else 0) := by
          refine Finset.sum_congr rfl fun V₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          (split_ifs <;> simp_all)
          ring
  rw [hsplit, sum_walshChi_mul]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    dsimp only [pmEigenvec]
    by_cases hV₁ : ∀ i : T, vw₁.1 i.1 = vS i
    · have hif : (if ∀ i : T, vw₁.1 i.1 = vS i then walshChi T vw₁.2 else 0) =
          walshChi T vw₁.2 :=
        ite_eq_left' _ _ hV₁
      rw [hif]
      have hcond : ∀ V₂ : PMChoice n t,
          ((∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i)) ↔
            (∀ i : T, V₂ i.1 = vS i) := fun V₂ =>
        ⟨fun h => h.2,
         fun h => ⟨fun i hi => (hV₁ ⟨i, hi⟩).trans (h ⟨i, hi⟩).symm, h⟩⟩
      let extChoice := { i : Fin n // i ∉ T } → Fin t
      let eFib : { V₂ : PMChoice n t // ∀ i : T, V₂ i.1 = vS i } ≃ extChoice :=
        { toFun := fun V₂ i => V₂.1 i.1
          invFun := fun f => ⟨fun i => if hi : i ∈ T then vS ⟨i, hi⟩ else f ⟨i, hi⟩,
            fun i => by simp [i.2]⟩
          left_inv := fun V₂ => by
            ext i
            by_cases hi : i ∈ T
            · simp [hi, V₂.2 ⟨i, hi⟩]
            · simp [hi]
          right_inv := fun f => by
            funext i
            simp [i.2] }
      have hcard_fib : (Finset.univ.filter (fun V₂ : PMChoice n t =>
          ∀ i : T, V₂ i.1 = vS i)).card = t ^ (n - T.card) := by
        rw [← Fintype.card_subtype, Fintype.card_congr eFib]
        simp only [extChoice, Fintype.card_fun, Fintype.card_fin]
        congr 1
        have hcomp : (Finset.univ.filter (fun i : Fin n => i ∉ T)) = Finset.univ \ T := by
          ext i; simp
        have hsub : (Fintype.card { i : Fin n // i ∉ T }) = (Finset.univ \ T).card := by
          rw [← hcomp, Fintype.card_subtype]
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin]
      have hsumV : (∑ V₂ : PMChoice n t,
          if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i) then
            ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
          else 0) =
          (t ^ (n - T.card) : ℝ) * (((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2) := by
        have hrw : ∀ V₂ : PMChoice n t,
            (if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i) then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0) =
            if ∀ i : T, V₂ i.1 = vS i then
              ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
            else 0 := fun V₂ => by
          by_cases h : ∀ i : T, V₂ i.1 = vS i
          · have hc1 := (hcond V₂).mpr h
            rw [ite_eq_left' _ _ hc1, ite_eq_left' _ _ h]
          · have hnot : ¬ ((∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i)) :=
              fun hc => h ((hcond V₂).mp hc)
            rw [ite_eq_right' _ _ hnot, ite_eq_right' _ _ h]
        simp_rw [hrw, ← Finset.sum_filter, Finset.sum_const, hcard_fib, nsmul_eq_mul]
        push_cast
        rfl
      rw [hsumV]
      have hpos : pmEigVal n t T ≠ 0 := ne_of_gt (pmEigVal_pos n ht T)
      dsimp only [pmEigVal] at hpos ⊢
      push_cast at hpos ⊢
      field_simp [hpos]
    · have hnone : ∀ V₂ : PMChoice n t,
          ¬ ((∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i)) := fun V₂ ⟨h1, h2⟩ =>
        hV₁ fun i => (h1 i.1 i.2).trans (h2 i)
      have hsum0 : (∑ V₂ : PMChoice n t,
          if (∀ i ∈ T, vw₁.1 i = V₂ i) ∧ (∀ i : T, V₂ i.1 = vS i) then
            ((2 ^ (n * t) : ℕ) : ℝ) * walshChi T vw₁.2
          else 0) = 0 :=
        Finset.sum_eq_zero fun V₂ _ => ite_eq_right' _ _ (hnone V₂)
      rw [hsum0, mul_zero, zero_mul]
      have hif : (if ∀ i : T, vw₁.1 i.1 = vS i then walshChi T vw₁.2 else 0) = 0 :=
        ite_eq_right' _ _ hV₁
      rw [hif]
  · rw [ite_eq_right' _ _ hTS, mul_zero, ite_eq_right' _ _ hTS]
    rfl

/-- Every `pmEigenvec n t S vS` is an exact eigenvector of `M(φ)ᵀ * M(φ)` with eigenvalue
`φ̂(S)^2 * pmEigVal n t S`. -/
theorem patternMatrix_gram_eigenvec (n : ℕ) {t : ℕ} (ht : 0 < t)
    (φ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) (vS : S → Fin t) :
    ((patternMatrix n t φ)ᵀ * patternMatrix n t φ) *ᵥ pmEigenvec n t S vS =
      ((fourierCoeff φ S) ^ 2 * pmEigVal n t S) • pmEigenvec n t S vS := by
  rw [patternMatrix_gram_decomp n ht φ, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, gramProj_mulVec_eigenvec n ht S]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [hTS]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- Maximum weighted Fourier magnitude `max_S |φ̂(S)| * √((1 / t)^|S|)`. -/
noncomputable def sherstovSpectralMax (n t : ℕ) (φ : (Fin n → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin n) =>
    |fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card)

/-- Exact Sherstov spectral norm formula `√(|PMRow n t| * |PMCol n t|) * sherstovSpectralMax n t φ`. -/
noncomputable def sherstovNormBound (n t : ℕ) (φ : (Fin n → Bool) → ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
    sherstovSpectralMax n t φ

/-- Equivalence between `Real.sqrt ((1 / t)^k)` and `((n : ℝ) / (n * t : ℕ)) ^ ((k : ℝ) / 2)`
when `0 < n` and `0 < t`. -/
theorem sqrt_inv_pow_eq_rpow {n t k : ℕ} (hn : 0 < n) (ht : 0 < t) :
    Real.sqrt ((1 / (t : ℝ)) ^ k) =
      ((n : ℝ) / ((n * t : ℕ) : ℝ)) ^ ((k : ℝ) / 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hfrac : (n : ℝ) / ((n * t : ℕ) : ℝ) = (1 / (t : ℝ)) := by
    push_cast
    field_simp [hn0, ne_of_gt ht0]
  rw [hfrac, Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 / (t : ℝ)) k,
    ← Real.rpow_mul (by positivity), mul_one_div]

/-- `sherstovNormBound n t φ` is always nonnegative. -/
theorem sherstovNormBound_nonneg (n t : ℕ) (φ : (Fin n → Bool) → ℝ) :
    0 ≤ sherstovNormBound n t φ := by
  dsimp only [sherstovNormBound]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h0 := Finset.le_sup' (fun S : Finset (Fin n) =>
    |fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card)) (Finset.mem_univ (∅ : Finset (Fin n)))
  exact le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h0

/-- **Sherstov's Exact Spectral-Norm Upper Bound (`Theorem 4.3`, upper bound):**
For all `n`, `0 < t`, `φ`, `u : PMRow n t → ℝ`, and `v : PMCol n t → ℝ`,
`|uᵀ M(φ) v| ≤ sherstovNormBound n t φ * √(uᵀ u) * √(vᵀ v)`. -/
theorem patternMatrix_spectralNorm_le (n : ℕ) {t : ℕ} (ht : 0 < t) (φ : (Fin n → Bool) → ℝ)
    (u : PMRow n t → ℝ) (v : PMCol n t → ℝ) :
    |dotProduct u (patternMatrix n t φ *ᵥ v)| ≤
      sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  let M := patternMatrix n t φ
  let MV := M *ᵥ v
  have hcs : (dotProduct u MV) ^ 2 ≤ dotProduct u u * dotProduct MV MV := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PMRow n t)) u MV
    simpa only [dotProduct, sq] using h
  have hMV_sq : dotProduct MV MV =
      ∑ S : Finset (Fin n),
        ((fourierCoeff φ S) ^ 2 * pmEigVal n t S) * dotProduct v (gramProj n t S *ᵥ v) := by
    dsimp only [MV]
    calc
      dotProduct (M *ᵥ v) (M *ᵥ v)
        = dotProduct (v ᵥ* Mᵀ) (M *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v (Mᵀ *ᵥ (M *ᵥ v)) := (Matrix.dotProduct_mulVec v Mᵀ (M *ᵥ v)).symm
      _ = dotProduct v ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by
        rw [patternMatrix_gram_decomp n ht φ, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcoeff_le : ∀ S : Finset (Fin n),
      (fourierCoeff φ S) ^ 2 * pmEigVal n t S ≤ (sherstovNormBound n t φ) ^ 2 := by
    intro S
    rw [pmEigVal_eq_dims_mul n ht S]
    have hmax : |fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card) ≤
        sherstovSpectralMax n t φ :=
      Finset.le_sup' (fun S : Finset (Fin n) =>
        |fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card)) (Finset.mem_univ S)
    have hsq1 : (|fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card)) ^ 2 ≤
        (sherstovSpectralMax n t φ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hmax 2
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq1
    dsimp only [sherstovNormBound]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hdim_nn : 0 ≤ (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) := by
      positivity
    calc
      (fourierCoeff φ S) ^ 2 *
          ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
            (1 / (t : ℝ)) ^ S.card)
        = (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
            ((fourierCoeff φ S) ^ 2 * (1 / (t : ℝ)) ^ S.card) := by ring
      _ ≤ (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
            (sherstovSpectralMax n t φ) ^ 2 := mul_le_mul_of_nonneg_left hsq1 hdim_nn
  have hMV_le : dotProduct MV MV ≤ (sherstovNormBound n t φ) ^ 2 * dotProduct v v := by
    rw [hMV_sq]
    calc
      ∑ S : Finset (Fin n),
          ((fourierCoeff φ S) ^ 2 * pmEigVal n t S) * dotProduct v (gramProj n t S *ᵥ v)
        ≤ ∑ S : Finset (Fin n),
            (sherstovNormBound n t φ) ^ 2 * dotProduct v (gramProj n t S *ᵥ v) :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_right (hcoeff_le S) (dotProduct_gramProj_nonneg n ht S v)
      _ = (sherstovNormBound n t φ) ^ 2 * ∑ S : Finset (Fin n), dotProduct v (gramProj n t S *ᵥ v) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (sherstovNormBound n t φ) ^ 2 * dotProduct v v :=
          mul_le_mul_of_nonneg_left (bessel_gramProj n ht v) (sq_nonneg _)
  have huu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun y _ => mul_self_nonneg _
  have hsq_all : (dotProduct u MV) ^ 2 ≤
      (sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) ^ 2 := by
    have hrw : (sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) ^ 2 =
        dotProduct u u * ((sherstovNormBound n t φ) ^ 2 * dotProduct v v) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt huu, Real.sq_sqrt hvv]
      ring
    rw [hrw]
    exact hcs.trans (mul_le_mul_of_nonneg_left hMV_le huu)
  have hrhs_nn : 0 ≤ sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) :=
    mul_nonneg (mul_nonneg (sherstovNormBound_nonneg n t φ) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_all hrhs_nn)

/-- **Sherstov's Exact Spectral-Norm Attainment (`Theorem 4.3`, lower bound / tightness):**
There exist nonzero vectors `u : PMRow n t → ℝ` and `v : PMCol n t → ℝ` achieving exact equality
`uᵀ M(φ) v = sherstovNormBound n t φ * √(uᵀ u) * √(vᵀ v)` (so `‖M(φ)‖_2` equals
`sherstovNormBound n t φ`). -/
theorem patternMatrix_spectralNorm_attained (n : ℕ) {t : ℕ} (ht : 0 < t)
    (φ : (Fin n → Bool) → ℝ) :
    ∃ (u : PMRow n t → ℝ) (v : PMCol n t → ℝ),
      v ≠ 0 ∧
      dotProduct u (patternMatrix n t φ *ᵥ v) =
        sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  obtain ⟨S₀, _, hS₀max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun S : Finset (Fin n) => |fourierCoeff φ S| * Real.sqrt ((1 / (t : ℝ)) ^ S.card))
  let v₀ : S₀ → Fin t := fun _ => ⟨0, ht⟩
  let v : PMCol n t → ℝ := pmEigenvec n t S₀ v₀
  have hv_sq : 0 < dotProduct v v := by
    rw [pmEigenvec_norm_sq]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos ht) (Nat.pow_pos (by decide)))
  have hv_ne : v ≠ 0 := by
    intro h0
    simp [h0] at hv_sq
  let u : PMRow n t → ℝ := patternMatrix n t φ *ᵥ v
  refine ⟨u, v, hv_ne, ?_⟩
  have huu : dotProduct u u = ((fourierCoeff φ S₀) ^ 2 * pmEigVal n t S₀) * dotProduct v v := by
    dsimp only [u]
    calc
      dotProduct (patternMatrix n t φ *ᵥ v) (patternMatrix n t φ *ᵥ v)
        = dotProduct (v ᵥ* (patternMatrix n t φ)ᵀ) (patternMatrix n t φ *ᵥ v) := by
          rw [Matrix.vecMul_transpose]
      _ = dotProduct v ((patternMatrix n t φ)ᵀ *ᵥ (patternMatrix n t φ *ᵥ v)) :=
          (Matrix.dotProduct_mulVec v _ _).symm
      _ = dotProduct v (((patternMatrix n t φ)ᵀ * patternMatrix n t φ) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
      _ = ((fourierCoeff φ S₀) ^ 2 * pmEigVal n t S₀) * dotProduct v v := by
          rw [patternMatrix_gram_eigenvec n ht φ S₀ v₀, dotProduct_smul, smul_eq_mul]
  have hval_eq : (fourierCoeff φ S₀) ^ 2 * pmEigVal n t S₀ = (sherstovNormBound n t φ) ^ 2 := by
    rw [pmEigVal_eq_dims_mul n ht S₀]
    dsimp only [sherstovNormBound, sherstovSpectralMax]
    rw [hS₀max, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs,
      Real.sq_sqrt (by positivity)]
    ring
  calc
    dotProduct u u = (sherstovNormBound n t φ) ^ 2 * dotProduct v v := by rw [huu, hval_eq]
    _ = sherstovNormBound n t φ *
          Real.sqrt ((sherstovNormBound n t φ) ^ 2 * dotProduct v v) *
          Real.sqrt (dotProduct v v) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sherstovNormBound_nonneg n t φ)]
        calc
          sherstovNormBound n t φ ^ 2 * dotProduct v v
            = sherstovNormBound n t φ * sherstovNormBound n t φ *
                (Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) := by
              rw [Real.mul_self_sqrt (le_of_lt hv_sq)]
              ring
          _ = sherstovNormBound n t φ *
                (sherstovNormBound n t φ * Real.sqrt (dotProduct v v)) *
                Real.sqrt (dotProduct v v) := by ring
    _ = sherstovNormBound n t φ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
        rw [← hval_eq, ← huu]

/-- Exact Frobenius norm squared and Parseval identity for `patternMatrix n t φ`:
`∑ x, ∑ vw, PM(n * t, n, φ)(x, vw)^2 = |PMRow n t| * |PMCol n t| * (2^{-n} ∑ z, φ(z)^2)`. -/
theorem patternMatrix_frobenius_sq (n t : ℕ) (φ : (Fin n → Bool) → ℝ) :
    (∑ x : PMRow n t, ∑ vw : PMCol n t, (patternMatrix n t φ x vw) ^ 2) =
      (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
        (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ z : Fin n → Bool, (φ z) ^ 2) := by
  have hinner : ∀ x : PMRow n t, ∀ V : PMChoice n t,
      (∑ w : Fin n → Bool, (φ (pmExtract x (V, w))) ^ 2) = ∑ z : Fin n → Bool, (φ z) ^ 2 := by
    intro x V
    let eW : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun w i => xor (x i (V i)) (w i)
        invFun := fun z i => xor (x i (V i)) (z i)
        left_inv := fun w => funext fun i => by dsimp only; cases x i (V i) <;> cases w i <;> rfl
        right_inv := fun z => funext fun i => by dsimp only; cases x i (V i) <;> cases z i <;> rfl }
    exact Fintype.sum_equiv eW (fun w => (φ (pmExtract x (V, w))) ^ 2) (fun z => (φ z) ^ 2)
      (fun _ => rfl)
  calc
    ∑ x : PMRow n t, ∑ vw : PMCol n t, (patternMatrix n t φ x vw) ^ 2
      = ∑ x : PMRow n t, ∑ V : PMChoice n t, ∑ w : Fin n → Bool, (φ (pmExtract x (V, w))) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
    _ = ∑ _x : PMRow n t, ∑ _V : PMChoice n t, ∑ z : Fin n → Bool, (φ z) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun V _ => hinner x V
    _ = (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMChoice n t) : ℝ) *
          ∑ z : Fin n → Bool, (φ z) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) *
          (((2 ^ n : ℕ) : ℝ)⁻¹ * ∑ z : Fin n → Bool, (φ z) ^ 2) := by
          rw [card_pmChoice, card_pmCol]
          push_cast
          field_simp

/-- Normalized lifted dual matrix `pmDualMatrix n t ψ := (|PMRow n t| * t^n)⁻¹ • PM(n * t, n, ψ)`
for a dual function `ψ : (Fin n → Bool) → ℝ`. -/
noncomputable def pmDualMatrix (n t : ℕ) (ψ : (Fin n → Bool) → ℝ) :
    Matrix (PMRow n t) (PMCol n t) ℝ :=
  ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)⁻¹ • patternMatrix n t ψ

/-- Exact `ℓ₁`-norm preservation, exact function correlation preservation, and exact Sherstov
spectral bound for `pmDualMatrix n t ψ` when `ψ` has `ℓ₁`-norm `1` and vanishes on degree `≤ d`. -/
theorem patternMatrix_dual_spectral_bound (n : ℕ) {t : ℕ} (ht : 0 < t) {d : ℕ}
    {ψ : (Fin n → Bool) → ℝ} (hl1 : (∑ z : Fin n → Bool, |ψ z|) = 1)
    (horth : ∀ S : Finset (Fin n), S.card ≤ d → (∑ z : Fin n → Bool, ψ z * walshChi S z) = 0) :
    (∑ x : PMRow n t, ∑ vw : PMCol n t, |pmDualMatrix n t ψ x vw|) = 1 ∧
    (∀ f : (Fin n → Bool) → ℝ,
      (∑ x : PMRow n t, ∑ vw : PMCol n t, pmDualMatrix n t ψ x vw * f (pmExtract x vw)) =
        ∑ z : Fin n → Bool, ψ z * f z) ∧
    (∀ (u : PMRow n t → ℝ) (v : PMCol n t → ℝ),
      Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
          |dotProduct u (pmDualMatrix n t ψ *ᵥ v)| ≤
        Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * Real.sqrt (dotProduct u u) *
          Real.sqrt (dotProduct v v)) := by
  let denom : ℝ := ((Fintype.card (PMRow n t) * t ^ n : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    exact Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos (Nat.pow_pos ht))
  have hsum_lift : ∀ g : (Fin n → Bool) → ℝ,
      (∑ x : PMRow n t, ∑ vw : PMCol n t, g (pmExtract x vw)) =
        denom * ∑ z : Fin n → Bool, g z := by
    intro g
    have hinner : ∀ x : PMRow n t, ∀ V : PMChoice n t,
        (∑ w : Fin n → Bool, g (pmExtract x (V, w))) = ∑ z : Fin n → Bool, g z := by
      intro x V
      let eW : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun w i => xor (x i (V i)) (w i)
          invFun := fun z i => xor (x i (V i)) (z i)
          left_inv := fun w => funext fun i => by dsimp only; cases x i (V i) <;> cases w i <;> rfl
          right_inv := fun z => funext fun i => by dsimp only; cases x i (V i) <;> cases z i <;> rfl }
      exact Fintype.sum_equiv eW (fun w => g (pmExtract x (V, w))) g (fun _ => rfl)
    calc
      ∑ x : PMRow n t, ∑ vw : PMCol n t, g (pmExtract x vw)
        = ∑ x : PMRow n t, ∑ V : PMChoice n t, ∑ w : Fin n → Bool, g (pmExtract x (V, w)) := by
            refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
      _ = ∑ _x : PMRow n t, ∑ _V : PMChoice n t, ∑ z : Fin n → Bool, g z := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun V _ => hinner x V
      _ = (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMChoice n t) : ℝ) *
            ∑ z : Fin n → Bool, g z := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = denom * ∑ z : Fin n → Bool, g z := by
            rw [card_pmChoice]
            dsimp only [denom]
            push_cast
            rfl
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ x : PMRow n t, ∀ vw : PMCol n t,
        |pmDualMatrix n t ψ x vw| = denom⁻¹ * |ψ (pmExtract x vw)| := by
      intro x vw
      dsimp only [pmDualMatrix, denom, Matrix.smul_apply, smul_eq_mul, patternMatrix]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)]
    simp_rw [hterm, ← Finset.mul_sum, hsum_lift (fun z => |ψ z|), hl1, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hdenom_pos)
  · intro f
    have hterm : ∀ x : PMRow n t, ∀ vw : PMCol n t,
        pmDualMatrix n t ψ x vw * f (pmExtract x vw) =
          denom⁻¹ * (ψ (pmExtract x vw) * f (pmExtract x vw)) := by
      intro x vw
      dsimp only [pmDualMatrix, denom, Matrix.smul_apply, smul_eq_mul, patternMatrix]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_lift (fun z => ψ z * f z)]
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hdenom_pos), one_mul]
  · intro u v
    have hspec := patternMatrix_spectralNorm_le n ht ψ u v
    have hmul : pmDualMatrix n t ψ *ᵥ v = denom⁻¹ • (patternMatrix n t ψ *ᵥ v) := by
      dsimp only [pmDualMatrix, denom]
      rw [Matrix.smul_mulVec]
    rw [hmul, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos)]
    have hmax_le : sherstovSpectralMax n t ψ ≤
        ((2 ^ n : ℕ) : ℝ)⁻¹ * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := by
      dsimp only [sherstovSpectralMax]
      refine Finset.sup'_le _ _ fun S _ => ?_
      by_cases hSd : S.card ≤ d
      · have hfc : fourierCoeff ψ S = 0 := by
          dsimp only [fourierCoeff]
          rw [horth S hSd, mul_zero]
        rw [hfc, abs_zero, zero_mul]
        positivity
      · have hSge : d + 1 ≤ S.card := by omega
        have hfc : |fourierCoeff ψ S| ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ := by
          have := abs_fourierCoeff_le_l1 ψ S
          rwa [hl1, mul_one] at this
        have ht1 : (1 / (t : ℝ)) ≤ 1 := by
          rw [one_div]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast ht)
        have hpow_le : (1 / (t : ℝ)) ^ S.card ≤ (1 / (t : ℝ)) ^ (d + 1) :=
          pow_le_pow_of_le_one (by positivity) ht1 hSge
        have hsqrt_le : Real.sqrt ((1 / (t : ℝ)) ^ S.card) ≤
            Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) := Real.sqrt_le_sqrt hpow_le
        exact mul_le_mul hfc hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have hdim_eq : (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) =
        denom * ((2 ^ n : ℕ) : ℝ) := by
      rw [card_pmRow, card_pmCol]
      dsimp only [denom]
      rw [card_pmRow]
      push_cast
      ring
    have hdim_nn : 0 ≤ (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) := by
      positivity
    have hbound : denom⁻¹ * |dotProduct u (patternMatrix n t ψ *ᵥ v)| ≤
        denom⁻¹ * (sherstovNormBound n t ψ * Real.sqrt (dotProduct u u) *
          Real.sqrt (dotProduct v v)) :=
      mul_le_mul_of_nonneg_left hspec (by positivity)
    have hdim_pos : 0 < (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) := by
      rw [hdim_eq]
      exact mul_pos hdenom_pos (by positivity)
    calc
      Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
          (denom⁻¹ * |dotProduct u (patternMatrix n t ψ *ᵥ v)|)
        ≤ Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
            (denom⁻¹ * (sherstovNormBound n t ψ * Real.sqrt (dotProduct u u) *
              Real.sqrt (dotProduct v v))) :=
          mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
      _ = ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) * denom⁻¹) *
            sherstovSpectralMax n t ψ * Real.sqrt (dotProduct u u) *
            Real.sqrt (dotProduct v v) := by
          dsimp only [sherstovNormBound]
          have hsq : Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
              Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) =
              (Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ) :=
            Real.mul_self_sqrt hdim_nn
          calc
            Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
                (denom⁻¹ * (Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
                  sherstovSpectralMax n t ψ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)))
              = denom⁻¹ * (Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ)) *
                  Real.sqrt ((Fintype.card (PMRow n t) : ℝ) * (Fintype.card (PMCol n t) : ℝ))) *
                  sherstovSpectralMax n t ψ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by ring
            _ = _ := by rw [hsq]; ring
      _ = ((2 ^ n : ℕ) : ℝ) * sherstovSpectralMax n t ψ * Real.sqrt (dotProduct u u) *
            Real.sqrt (dotProduct v v) := by
          rw [hdim_eq]
          field_simp [ne_of_gt hdenom_pos]
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ * Real.sqrt ((1 / (t : ℝ)) ^ (d + 1))) *
            Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = Real.sqrt ((1 / (t : ℝ)) ^ (d + 1)) * Real.sqrt (dotProduct u u) *
            Real.sqrt (dotProduct v v) := by
          rw [← mul_assoc ((2 ^ n : ℕ) : ℝ), mul_inv_cancel₀ (by positivity), one_mul]

end PNP.SherstovPatternMatrixSpectrumCore
