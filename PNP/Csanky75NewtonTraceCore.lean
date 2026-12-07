/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Leverrier–Faddeev and Newton Trace Identities for Matrices (Csanky 1975 Core)

This module formalizes the algebraic core of L. Csanky's parallel matrix inversion algorithm
(*Fast parallel matrix inversion algorithms*, *16th Annual Symposium on Foundations of Computer
Science (FOCS '75)*, pp. 11–12, October 1975, `doi:10.1109/sfcs.1975.14`; journal version
*SIAM J. Comput.* 5(4):618–623, 1976).

## Main Results

1. **Characteristic Polynomial Coefficients and Power Traces (`charCoeff`, `powerTrace`):**
   - For any `A : Matrix (Fin n) (Fin n) K` over a commutative ring `K`, defines
     `charCoeff A k` (`c_0 = 1, c_1, ..., c_n`, with `charpoly A = ∑_{k=0}^n c_k X^{n-k}`) and
     power traces `powerTrace A k = Matrix.trace (A ^ k)`.
   - Connects `charCoeff A n` to `A.det` (`det_eq_sign_charCoeff`, `charCoeff_n_eq_sign_det`)
     and `charCoeff A 1` to `-trace A` (`charCoeff_one`).
2. **Faddeev–Leverrier Polynomial Identity (`matPolyEquiv_adjugate_charmatrix_eq_faddeevPoly`):**
   - Defines the Faddeev–Leverrier matrix coefficients
     `faddeevCoeff A k = ∑ j ∈ range (k + 1), charCoeff A j • A ^ (k - j)` and proves that the
     polynomial `faddeevPoly A` equals `Matrix.matPolyEquiv (Matrix.adjugate (Matrix.charmatrix A))`
     over any commutative ring `K`, without eigenvalues or algebraic closures.
   - Proves the derivative–trace identity
     `Polynomial.derivative A.charpoly = Matrix.trace (Matrix.adjugate (Matrix.charmatrix A))`
     (`derivative_charpoly_eq_trace_adjugate`).
   - Derives the exact Faddeev–Leverrier adjugate formula
     `(-1) ^ (n - 1) • faddeevCoeff A (n - 1) = Matrix.adjugate A` (`faddeev_adjugate_eq`).
3. **Newton Trace Identities (`csanky_newton_trace_identity`):**
   - Proves over every commutative ring `K` and every `1 ≤ k ≤ n`:
     `(k : K) * charCoeff A k + ∑ j ∈ Finset.Icc 1 k, powerTrace A j * charCoeff A (k - j) = 0`.
4. **Newton Lower-Triangular Linear System (`newtonMatrix`, `csanky_newton_system_unique`):**
   - Packages Newton's identities as the exact `n × n` lower-triangular linear system
     `newtonMatrix A *ᵥ charCoeffVec A = -powerTraceVec A` with diagonal entries `1, 2, ..., n`
     and determinant `n!` (`newtonMatrix_det`).
   - Proves that over any characteristic-zero field `K`, `newtonMatrix A` is always invertible
     and its unique solution recovers `charCoeff A 1, ..., charCoeff A n` and `A.det`.
5. **Cayley–Hamilton Matrix Inverse (`csanky_cayley_hamilton_inverse`):**
   - Over any field `K`, when `0 < n` and `A.det ≠ 0`, proves `charCoeff A n ≠ 0` and
     `A⁻¹ = -(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)`.
-/

namespace PNP.Csanky75NewtonTraceCore

open Finset Matrix Polynomial

section CommRingCore

variable {K : Type*} [CommRing K]

/-- The `k`-th downward characteristic polynomial coefficient `c_k` of an `n × n` matrix `A`,
indexed so that `A.charpoly = X^n + c_1 X^{n-1} + ⋯ + c_n` (`c_0 = 1` and `c_n = (-1)^n det A`). -/
noncomputable def charCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : K :=
  if k ≤ n then A.charpoly.coeff (n - k) else 0

/-- The `k`-th power trace `s_k = tr(A^k)` of an `n × n` matrix `A`. -/
def powerTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : K :=
  Matrix.trace (A ^ k)

/-- For `k ≤ n`, `charCoeff A k` is the coefficient of `X^{n - k}` in `A.charpoly`. -/
@[simp]
theorem charCoeff_of_le {n k : ℕ} (A : Matrix (Fin n) (Fin n) K) (hk : k ≤ n) :
    charCoeff A k = A.charpoly.coeff (n - k) := by
  simp [charCoeff, hk]

/-- For `n < k`, `charCoeff A k = 0`. -/
@[simp]
theorem charCoeff_of_gt {n k : ℕ} (A : Matrix (Fin n) (Fin n) K) (hk : n < k) :
    charCoeff A k = 0 := by
  simp [charCoeff, Nat.not_le_of_gt hk]

/-- The leading downward coefficient `c_0` is always `1` (even over the trivial ring). -/
@[simp]
theorem charCoeff_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : charCoeff A 0 = 1 := by
  nontriviality K
  rw [charCoeff_of_le A (Nat.zero_le n), Nat.sub_zero]
  have hdeg : A.charpoly.natDegree = n := by
    simp [Fintype.card_fin]
  have hlead : A.charpoly.coeff A.charpoly.natDegree = 1 := A.charpoly_monic.leadingCoeff
  rwa [hdeg] at hlead

/-- The determinant of `A` equals `(-1)^n * c_n`. -/
theorem det_eq_sign_charCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.det = (-1 : K) ^ n * charCoeff A n := by
  rw [charCoeff_of_le A le_rfl, Nat.sub_self]
  simpa [Fintype.card_fin] using A.det_eq_sign_charpoly_coeff

/-- Equivalently, `c_n = (-1)^n * det A`. -/
theorem charCoeff_n_eq_sign_det {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    charCoeff A n = (-1 : K) ^ n * A.det := by
  rw [det_eq_sign_charCoeff, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- The zero-th power trace is the dimension `n` cast into `K`. -/
@[simp]
theorem powerTrace_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    powerTrace A 0 = (n : K) := by
  simp [powerTrace, Matrix.trace_one, Fintype.card_fin]

/-- The first power trace is `Matrix.trace A`. -/
@[simp]
theorem powerTrace_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    powerTrace A 1 = Matrix.trace A := by
  simp [powerTrace]

/-- For `n > 0`, the subleading coefficient `c_1` equals `-tr(A)`. -/
theorem charCoeff_one {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    charCoeff A 1 = -powerTrace A 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [charCoeff_of_le A hn, powerTrace_one]
  have h := A.trace_eq_neg_charpoly_coeff
  simp only [Fintype.card_fin] at h
  rw [h, neg_neg]

/-- Every coefficient of `A.charpoly` above degree `n` vanishes. -/
theorem charpoly_coeff_eq_zero_of_gt {n m : ℕ} (A : Matrix (Fin n) (Fin n) K) (hm : n < m) :
    A.charpoly.coeff m = 0 := by
  nontriviality K
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  simpa [Fintype.card_fin] using hm

/-- Expansion of `A.charpoly` in terms of `charCoeff A k`. -/
theorem charpoly_eq_sum_charCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.charpoly = ∑ k ∈ range (n + 1), C (charCoeff A k) * X ^ (n - k) := by
  ext m
  rw [finsetSum_coeff]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single (n - m)]
    · have hsub : n - (n - m) = m := Nat.sub_sub_self hm
      simp [coeff_C_mul, coeff_X_pow, hsub]
    · intro k hk hne
      rw [mem_range] at hk
      have hne' : m ≠ n - k := by omega
      simp [coeff_C_mul, coeff_X_pow, hne']
    · intro hnot
      exfalso
      exact hnot (mem_range.mpr (by omega))
  · have hgt : n < m := Nat.lt_of_not_ge hm
    rw [charpoly_coeff_eq_zero_of_gt A hgt, eq_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    have hne' : m ≠ n - k := by omega
    simp [coeff_C_mul, coeff_X_pow, hne']

/-- Downward-indexed form of the Cayley–Hamilton theorem:
`∑_{j=0}^{n} c_j • A^{n - j} = 0`. -/
theorem cayley_hamilton_charCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∑ j ∈ range (n + 1), charCoeff A j • A ^ (n - j) = 0 := by
  have hch := A.aeval_self_charpoly
  rw [charpoly_eq_sum_charCoeff A, map_sum] at hch
  simpa [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one] using hch

/-- The `k`-th Faddeev–Leverrier matrix coefficient `B_k = ∑_{j=0}^k c_j • A^{k - j}`. -/
noncomputable def faddeevCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  ∑ j ∈ range (k + 1), charCoeff A j • A ^ (k - j)

/-- `B_0 = I`. -/
@[simp]
theorem faddeevCoeff_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    faddeevCoeff A 0 = 1 := by
  simp only [faddeevCoeff, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    pow_zero, charCoeff_zero, one_smul]

/-- Faddeev–Leverrier matrix recurrence: `B_{k+1} = B_k * A + c_{k+1} • I`. -/
theorem faddeevCoeff_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    faddeevCoeff A (k + 1) =
      faddeevCoeff A k * A + charCoeff A (k + 1) • (1 : Matrix (Fin n) (Fin n) K) := by
  unfold faddeevCoeff
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [hsub, pow_succ, smul_mul_assoc]

/-- Commutativity of `faddeevCoeff A k` with `A`. -/
theorem faddeevCoeff_mul_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    faddeevCoeff A k * A = A * faddeevCoeff A k := by
  unfold faddeevCoeff
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

/-- For `n > 0`, `B_{n-1} * A + c_n • I = 0`. -/
theorem faddeevCoeff_pred_mul {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    faddeevCoeff A (n - 1) * A + charCoeff A n • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hrec := faddeevCoeff_succ A (n - 1)
  rw [h1] at hrec
  rw [← hrec]
  exact cayley_hamilton_charCoeff A

/-- Symmetric form: for `n > 0`, `A * B_{n-1} + c_n • I = 0`. -/
theorem mul_faddeevCoeff_pred {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    A * faddeevCoeff A (n - 1) + charCoeff A n • (1 : Matrix (Fin n) (Fin n) K) = 0 := by
  rw [← faddeevCoeff_mul_comm]
  exact faddeevCoeff_pred_mul hn A

/-- The Faddeev–Leverrier matrix polynomial `∑_{k=0}^{n-1} C(B_k) * X^{n - 1 - k}`. -/
noncomputable def faddeevPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (Matrix (Fin n) (Fin n) K)[X] :=
  ∑ k ∈ range n, C (faddeevCoeff A k) * X ^ (n - 1 - k)

/-- Exact coefficient formula for `faddeevPoly A`. -/
theorem faddeevPoly_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    (faddeevPoly A).coeff m = if m < n then faddeevCoeff A (n - 1 - m) else 0 := by
  unfold faddeevPoly
  rw [finsetSum_coeff]
  by_cases hm : m < n
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single (n - 1 - m)]
    · have hsub : n - 1 - (n - 1 - m) = m := by omega
      simp [coeff_C_mul, coeff_X_pow, hsub]
    · intro k hk hne
      rw [mem_range] at hk
      have hne' : m ≠ n - 1 - k := by omega
      simp [coeff_C_mul, coeff_X_pow, hne']
    · intro hnot
      exfalso
      exact hnot (mem_range.mpr (by omega))
  · simp only [hm, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    have hne' : m ≠ n - 1 - k := by omega
    simp [coeff_C_mul, coeff_X_pow, hne']

/-- Right cancellation of the monic linear factor `X - C a` in `R[X]` over any (possibly
non-commutative) ring `R`. -/
theorem mul_X_sub_C_right_cancel {R : Type*} [Ring R] {p q : R[X]} {a : R}
    (h : p * (X - C a) = q * (X - C a)) : p = q := by
  by_contra hne
  set r : R[X] := p - q
  have hr0 : r ≠ 0 := sub_ne_zero.mpr hne
  have hrmul : r * (X - C a) = 0 := by
    rw [sub_mul, h, sub_self]
  have hcoeff := congrArg (fun f : R[X] => f.coeff (r.natDegree + 1)) hrmul
  rw [coeff_zero, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C] at hcoeff
  have hgt : r.coeff (r.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  rw [hgt, zero_mul, sub_zero] at hcoeff
  exact (leadingCoeff_ne_zero.mpr hr0) hcoeff

/-- Fundamental polynomial identity for `faddeevPoly`:
`faddeevPoly A * (X - C A) = (charpoly A).map (algebraMap K (Matrix (Fin n) (Fin n) K))`. -/
theorem faddeevPoly_mul_X_sub_C {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    faddeevPoly A * (X - C A) = A.charpoly.map (algebraMap K (Matrix (Fin n) (Fin n) K)) := by
  apply Polynomial.ext
  intro m
  rw [mul_sub, coeff_sub, coeff_mul_C, coeff_map, Algebra.algebraMap_eq_smul_one]
  cases m with
  | zero =>
    rw [coeff_mul_X_zero, zero_sub, faddeevPoly_coeff]
    cases n with
    | zero =>
      ext i; exact Fin.elim0 i
    | succ n' =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      have hpred := faddeevCoeff_pred_mul (Nat.zero_lt_succ n') A
      change faddeevCoeff A n' * A + charCoeff A (n' + 1) • (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) K) = 0 at hpred
      have hcn : charCoeff A (n' + 1) = A.charpoly.coeff 0 := by
        rw [charCoeff_of_le A le_rfl, Nat.sub_self]
      rw [← hcn]
      exact (eq_neg_of_add_eq_zero_right hpred).symm
  | succ m =>
    rw [coeff_mul_X, faddeevPoly_coeff, faddeevPoly_coeff]
    by_cases hlt : m + 1 < n
    · have hm : m < n := Nat.lt_of_succ_lt hlt
      simp only [hm, hlt, ↓reduceIte]
      have hidx : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
      rw [hidx, faddeevCoeff_succ]
      have hc : charCoeff A (n - 1 - (m + 1) + 1) = A.charpoly.coeff (m + 1) := by
        rw [charCoeff_of_le A (by omega)]
        congr 1
        omega
      rw [hc, add_sub_cancel_left]
    · by_cases heq : m + 1 = n
      · subst heq
        have hm : m < m + 1 := Nat.lt_succ_self m
        simp only [hm, lt_irrefl, ↓reduceIte, zero_mul, sub_zero, Nat.add_sub_cancel,
          Nat.sub_self, faddeevCoeff_zero]
        have h0 := charCoeff_zero A
        rw [charCoeff_of_le A (Nat.zero_le _), Nat.sub_zero] at h0
        rw [h0, one_smul]
      · have hgt : n < m + 1 := by omega
        have hnotm : ¬ m < n := by omega
        simp only [hnotm, hlt, ↓reduceIte, zero_mul, sub_zero,
          charpoly_coeff_eq_zero_of_gt A hgt, zero_smul]

/-- **Faddeev–Leverrier Adjugate Polynomial Identity:**
`matPolyEquiv (Matrix.adjugate (Matrix.charmatrix A)) = faddeevPoly A` over any
commutative ring `K`. -/
theorem matPolyEquiv_adjugate_charmatrix_eq_faddeevPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    matPolyEquiv (Matrix.adjugate (Matrix.charmatrix A)) = faddeevPoly A := by
  apply mul_X_sub_C_right_cancel (a := A)
  rw [faddeevPoly_mul_X_sub_C, ← Matrix.matPolyEquiv_charmatrix, ← map_mul,
    Matrix.adjugate_mul, ← Matrix.charpoly, matPolyEquiv_smul_one]

/-- Helper for evaluating `updateRow j (Pi.single j 1)` along a permutation `σ`: the product
equals `∏ i ∈ univ.erase j, M (σ i) i` when `σ j = j` and vanishes otherwise. -/
private theorem prod_updateRow_single_diag {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (M.updateRow j (Pi.single j 1)) (σ i) i) =
      if σ j = j then ∏ i ∈ univ.erase j, M (σ i) i else 0 := by
  by_cases hfix : σ j = j
  · simp only [hfix, ↓reduceIte]
    rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
    have hdiag : (M.updateRow j (Pi.single j 1)) (σ j) j = 1 := by
      rw [hfix, updateRow_self, Pi.single_eq_same]
    rw [hdiag, one_mul]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : σ i ≠ j := by
      intro heq
      exact (mem_erase.mp hi).1 (σ.injective (heq.trans hfix.symm))
    rw [updateRow_ne hne]
  · simp only [hfix, ↓reduceIte]
    apply Finset.prod_eq_zero (i := σ.symm j) (mem_univ _)
    have hne : σ.symm j ≠ j := by
      intro heq
      apply hfix
      have := congrArg σ heq
      simpa using this.symm
    rw [Equiv.apply_symm_apply, updateRow_self, Pi.single_eq_of_ne hne]

/-- **Jacobi Derivative–Trace Formula for `charmatrix A`:**
Over any commutative ring `K`, `derivative (charpoly A) = trace (adjugate (charmatrix A))`. -/
theorem derivative_charpoly_eq_trace_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Polynomial.derivative A.charpoly = Matrix.trace (Matrix.adjugate (Matrix.charmatrix A)) := by
  rw [Matrix.charpoly, Matrix.det_apply, map_sum]
  have h1 :
      ∑ σ : Equiv.Perm (Fin n),
          Polynomial.derivative (Equiv.Perm.sign σ • ∏ i : Fin n, A.charmatrix (σ i) i) =
        ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
          Equiv.Perm.sign σ •
            ((∏ i ∈ univ.erase j, A.charmatrix (σ i) i) *
              Polynomial.derivative (A.charmatrix (σ j) j)) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, map_zsmul, Polynomial.derivative_prod_finset, Finset.smul_sum]
    simp_rw [← Units.smul_def]
  rw [h1, Finset.sum_comm]
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [prod_updateRow_single_diag]
  by_cases hfix : σ j = j
  · simp only [hfix, ↓reduceIte]
    rw [charmatrix_apply_eq, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  · simp only [hfix, ↓reduceIte]
    rw [charmatrix_apply_ne _ _ _ hfix, derivative_neg, derivative_C, neg_zero, mul_zero]

/-- Trace of the `k`-th Faddeev–Leverrier coefficient expands in terms of power traces. -/
theorem trace_faddeevCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Matrix.trace (faddeevCoeff A k) =
      (n : K) * charCoeff A k + ∑ r ∈ Icc 1 k, powerTrace A r * charCoeff A (k - r) := by
  unfold faddeevCoeff
  rw [Matrix.trace_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one, Fintype.card_fin, mul_comm (charCoeff A k) (n : K), add_comm]
  congr 1
  refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [mem_coe, mem_range] at hj₁ hj₂
    dsimp only at heq
    omega
  · intro r hr
    rw [mem_coe, mem_Icc] at hr
    refine ⟨k - r, ?_, ?_⟩
    · rw [mem_coe, mem_range]
      omega
    · dsimp only
      omega
  · intro j hj
    rw [mem_range] at hj
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm, Nat.sub_sub_self (Nat.le_of_lt hj)]
    rfl

/-- **Flagship Theorem 1 (Leverrier–Faddeev / Newton Trace Identities for Matrices):**
Over any commutative ring `K` and any `n × n` matrix `A`, the characteristic polynomial
coefficients `c_k = charCoeff A k` and power traces `s_j = trace (A ^ j)` satisfy
`k * c_k + ∑_{j=1}^{k} s_j * c_{k - j} = 0` for all `1 ≤ k ≤ n`. -/
theorem csanky_newton_trace_identity {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : K) * charCoeff A k + ∑ j ∈ Icc 1 k, powerTrace A j * charCoeff A (k - j) = 0 := by
  by_cases hlt : k < n
  · have hderiv := congrArg (fun p : K[X] => p.coeff (n - 1 - k))
      (derivative_charpoly_eq_trace_adjugate A)
    have hlhs : (Polynomial.derivative A.charpoly).coeff (n - 1 - k) =
        ((n - k : ℕ) : K) * charCoeff A k := by
      rw [coeff_derivative]
      have hidx : n - 1 - k + 1 = n - k := by omega
      rw [← Nat.cast_add_one, hidx, charCoeff_of_le A hkn, mul_comm]
    have hrhs : (Matrix.trace (Matrix.adjugate (Matrix.charmatrix A))).coeff (n - 1 - k) =
        Matrix.trace (faddeevCoeff A k) := by
      rw [Matrix.trace, finsetSum_coeff]
      have hterm : ∀ i : Fin n,
          (Matrix.adjugate (Matrix.charmatrix A) i i).coeff (n - 1 - k) =
            (faddeevCoeff A k) i i := by
        intro i
        have h := congrArg (fun p : (Matrix (Fin n) (Fin n) K)[X] => (p.coeff (n - 1 - k)) i i)
          (matPolyEquiv_adjugate_charmatrix_eq_faddeevPoly A)
        rw [matPolyEquiv_coeff_apply, faddeevPoly_coeff] at h
        have hcond : n - 1 - k < n := by omega
        simp only [hcond, ↓reduceIte] at h
        have hsub : n - 1 - (n - 1 - k) = k := by omega
        rwa [hsub] at h
      simp_rw [Matrix.diag_apply, hterm]
      rfl
    rw [hlhs, hrhs, trace_faddeevCoeff, Nat.cast_sub hkn] at hderiv
    have hzero :
        ((n : K) - (k : K)) * charCoeff A k -
          ((n : K) * charCoeff A k + ∑ r ∈ Icc 1 k, powerTrace A r * charCoeff A (k - r)) = 0 :=
      sub_eq_zero.mpr hderiv
    have hneg :
        -((k : K) * charCoeff A k + ∑ r ∈ Icc 1 k, powerTrace A r * charCoeff A (k - r)) = 0 := by
      calc -((k : K) * charCoeff A k + ∑ r ∈ Icc 1 k, powerTrace A r * charCoeff A (k - r))
          = ((n : K) - (k : K)) * charCoeff A k -
              ((n : K) * charCoeff A k + ∑ r ∈ Icc 1 k, powerTrace A r * charCoeff A (k - r)) := by
            ring
        _ = 0 := hzero
    exact neg_eq_zero.mp hneg
  · have hkn_eq : k = n := by omega
    subst hkn_eq
    have htr := congrArg Matrix.trace (cayley_hamilton_charCoeff A)
    rw [Matrix.trace_zero] at htr
    change Matrix.trace (faddeevCoeff A k) = 0 at htr
    rwa [trace_faddeevCoeff] at htr

/-- **Faddeev–Leverrier Exact Adjugate Formula:**
For `n > 0`, `(-1)^(n - 1) • faddeevCoeff A (n - 1) = Matrix.adjugate A` over any commutative
ring `K`. -/
theorem faddeev_adjugate_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    (-1 : K) ^ (n - 1) • faddeevCoeff A (n - 1) = Matrix.adjugate A := by
  have heval : (Matrix.adjugate (Matrix.charmatrix A)).map (Polynomial.eval 0) =
      Matrix.adjugate (-A) := by
    have hmap := RingHom.map_adjugate (Polynomial.evalRingHom (0 : K)) (Matrix.charmatrix A)
    have hcm : (Polynomial.evalRingHom (0 : K)).mapMatrix (Matrix.charmatrix A) = -A := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
    rw [hcm] at hmap
    simpa [RingHom.mapMatrix_apply] using hmap
  have hzero : faddeevCoeff A (n - 1) = Matrix.adjugate (-A) := by
    ext i j
    have h := congrArg (fun p : (Matrix (Fin n) (Fin n) K)[X] => (p.coeff 0) i j)
      (matPolyEquiv_adjugate_charmatrix_eq_faddeevPoly A)
    rw [matPolyEquiv_coeff_apply, faddeevPoly_coeff] at h
    simp only [hn, ↓reduceIte, Nat.sub_zero] at h
    rw [Polynomial.coeff_zero_eq_eval_zero] at h
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) heval
    simpa [Matrix.map_apply] using h.symm.trans he
  have hadj_neg : Matrix.adjugate (-A) = (-1 : K) ^ (n - 1) • Matrix.adjugate A := by
    have h := Matrix.adjugate_smul (-1 : K) A
    simpa [Fintype.card_fin] using h
  rw [hzero, hadj_neg, smul_smul, ← pow_add, Even.neg_one_pow ⟨n - 1, rfl⟩, one_smul]

/-- Matrix multiplication of `A` with its Faddeev–Leverrier adjugate yields `(det A) • 1`. -/
theorem mul_faddeev_adjugate {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    A * ((-1 : K) ^ (n - 1) • faddeevCoeff A (n - 1)) = A.det • 1 := by
  rw [faddeev_adjugate_eq hn A, Matrix.mul_adjugate]

/-- Left multiplication of the Faddeev–Leverrier adjugate by `A` yields `(det A) • 1`. -/
theorem faddeev_adjugate_mul {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) :
    ((-1 : K) ^ (n - 1) • faddeevCoeff A (n - 1)) * A = A.det • 1 := by
  rw [faddeev_adjugate_eq hn A, Matrix.adjugate_mul]

/-! ## Newton Lower-Triangular Linear System `L(A) · c = -s` -/

/-- The `n × n` lower-triangular Newton–Leverrier matrix `L(A)`:
- diagonal `(i, i)` is `i + 1`,
- strictly lower `(i, j)` (`j < i`) is `powerTrace A (i - j)`,
- strictly upper `(i, j)` (`i < j`) is `0`. -/
def newtonMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i = j then ((i.val + 1 : ℕ) : K)
    else if j.val < i.val then powerTrace A (i.val - j.val)
    else 0

/-- Vector of characteristic polynomial coefficients `(c_1, c_2, ..., c_n)`. -/
noncomputable def charCoeffVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Fin n → K :=
  fun i => charCoeff A (i.val + 1)

/-- Vector of power traces `(s_1, s_2, ..., s_n)`. -/
def powerTraceVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Fin n → K :=
  fun i => powerTrace A (i.val + 1)

/-- `newtonMatrix A` is lower-triangular. -/
theorem newtonMatrix_isLowerTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (newtonMatrix A).IsLowerTriangular := by
  intro i j hij
  have hij' : i.val < j.val := hij
  have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij')
  have hnot : ¬ j.val < i.val := by omega
  simp only [newtonMatrix, Matrix.of_apply, hne, hnot, ↓reduceIte]

/-- Diagonal entries of `newtonMatrix A` are `1, 2, ..., n`. -/
@[simp]
theorem newtonMatrix_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    newtonMatrix A i i = ((i.val + 1 : ℕ) : K) := by
  simp [newtonMatrix]

/-- Product of `1, 2, ..., n` over `Fin n` equals `n!`. -/
private theorem prod_fin_succ_eq_factorial (n : ℕ) :
    (∏ i : Fin n, (i.val + 1 : ℕ)) = Nat.factorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm, ← ih]
    simp

/-- The determinant of `newtonMatrix A` is always `(n! : K)` (independent of `A`!). -/
theorem newtonMatrix_det {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (newtonMatrix A).det = (Nat.factorial n : K) := by
  rw [Matrix.det_of_isLowerTriangular (newtonMatrix A) (newtonMatrix_isLowerTriangular A)]
  simp_rw [newtonMatrix_diag, ← Nat.cast_prod, prod_fin_succ_eq_factorial]

/-- **Newton Linear System Identity:**
`newtonMatrix A *ᵥ charCoeffVec A = -powerTraceVec A` holds over every commutative ring `K`. -/
theorem newtonMatrix_mulVec_charCoeffVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    newtonMatrix A *ᵥ charCoeffVec A = -powerTraceVec A := by
  ext i
  rw [Pi.neg_apply, Matrix.mulVec, dotProduct]
  have hnewt := csanky_newton_trace_identity A (Nat.succ_pos i.val) i.isLt
  have hsplit :
      ∑ r ∈ Icc 1 (i.val + 1), powerTrace A r * charCoeff A (i.val + 1 - r) =
        (∑ r ∈ Icc 1 i.val, powerTrace A r * charCoeff A (i.val + 1 - r)) +
          powerTrace A (i.val + 1) := by
    have hmem : i.val + 1 ∈ Icc 1 (i.val + 1) := mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩
    have herase : (Icc 1 (i.val + 1)).erase (i.val + 1) = Icc 1 i.val := by
      ext r
      simp only [mem_erase, mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hmem, herase, Nat.sub_self, charCoeff_zero, mul_one, add_comm]
  rw [hsplit] at hnewt
  have hsum :
      ∑ j : Fin n, newtonMatrix A i j * charCoeffVec A j =
        ((i.val + 1 : ℕ) : K) * charCoeff A (i.val + 1) +
          ∑ r ∈ Icc 1 i.val, powerTrace A r * charCoeff A (i.val + 1 - r) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), newtonMatrix_diag]
    congr 1
    have hfilter :
        ∑ j ∈ univ.erase i, newtonMatrix A i j * charCoeffVec A j =
          ∑ j ∈ univ.filter (fun j : Fin n => j.val < i.val),
            powerTrace A (i.val - j.val) * charCoeff A (j.val + 1) := by
      rw [← Finset.sum_subset (s₁ := univ.filter (fun j : Fin n => j.val < i.val))
        (s₂ := univ.erase i)]
      · apply Finset.sum_congr rfl
        intro j hj
        have hlt : j.val < i.val := (mem_filter.mp hj).2
        have hne : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hlt)
        simp only [newtonMatrix, Matrix.of_apply, charCoeffVec, hne, hlt, ↓reduceIte]
      · intro j hj
        have hlt : j.val < i.val := (mem_filter.mp hj).2
        exact mem_erase.mpr ⟨fun h => Nat.lt_irrefl _ (h ▸ hlt), mem_univ j⟩
      · intro j hj hnot
        have hne : j ≠ i := (mem_erase.mp hj).1
        have hnotlt : ¬ j.val < i.val := fun hlt => hnot (mem_filter.mpr ⟨mem_univ j, hlt⟩)
        simp only [newtonMatrix, Matrix.of_apply, hne.symm, hnotlt, ↓reduceIte, zero_mul]
    rw [hfilter]
    refine Finset.sum_nbij (fun j : Fin n => i.val - j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : j.val < i.val := (mem_filter.mp hj).2
      rw [mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val < i.val := (mem_filter.mp (mem_coe.mp hj₁)).2
      have h2 : j₂.val < i.val := (mem_filter.mp (mem_coe.mp hj₂)).2
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro r hr
      rw [mem_coe, mem_Icc] at hr
      refine ⟨⟨i.val - r, by omega⟩, ?_, ?_⟩
      · rw [mem_coe, mem_filter]
        exact ⟨mem_univ _, by dsimp only; omega⟩
      · dsimp only
        omega
    · intro j hj
      have hlt : j.val < i.val := (mem_filter.mp hj).2
      have hsub : i.val + 1 - (i.val - j.val) = j.val + 1 := by omega
      rw [hsub]
  rw [hsum]
  exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc, powerTraceVec] using hnewt)

end CommRingCore

section FieldCharZero

variable {K : Type*} [Field K]

/-- **Flagship Theorem 1b (Csanky's Cayley–Hamilton Inverse Formula):**
Over any field `K`, for `n > 0` and any invertible `A : Matrix (Fin n) (Fin n) K` (`A.det ≠ 0`),
the constant characteristic coefficient `c_n = charCoeff A n` is nonzero and
`A⁻¹ = -(c_n)⁻¹ • (A^{n-1} + c_1 A^{n-2} + ⋯ + c_{n-1} I)`. -/
theorem csanky_cayley_hamilton_inverse {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K)
    (hdet : A.det ≠ 0) :
    charCoeff A n ≠ 0 ∧
      A⁻¹ = -(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1) ∧
      A * (-(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)) = 1 ∧
      (-(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)) * A = 1 := by
  have hcn : charCoeff A n ≠ 0 := by
    rw [charCoeff_n_eq_sign_det]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hdet
  have hmul_right : A * (-(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)) = 1 := by
    have h0 := mul_faddeevCoeff_pred hn A
    have h1 : A * faddeevCoeff A (n - 1) = -(charCoeff A n • (1 : Matrix (Fin n) (Fin n) K)) :=
      eq_neg_of_add_eq_zero_left h0
    rw [Matrix.mul_smul, h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  have hmul_left : (-(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1)) * A = 1 := by
    rw [Matrix.smul_mul, faddeevCoeff_mul_comm, ← Matrix.mul_smul]
    exact hmul_right
  have hinv : A⁻¹ = -(charCoeff A n)⁻¹ • faddeevCoeff A (n - 1) :=
    Matrix.inv_eq_right_inv hmul_right
  exact ⟨hcn, hinv, hmul_right, hmul_left⟩

/-- Over any field `K` of characteristic zero, `newtonMatrix A` always has nonzero determinant
`n! ≠ 0`. -/
theorem newtonMatrix_det_ne_zero [CharZero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (newtonMatrix A).det ≠ 0 := by
  rw [newtonMatrix_det]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Over any characteristic-zero field `K`, `newtonMatrix A` is always a unit in
`Matrix (Fin n) (Fin n) K`. -/
theorem newtonMatrix_isUnit [CharZero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    IsUnit (newtonMatrix A) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (newtonMatrix_det_ne_zero A))

/-- Over any characteristic-zero field `K`, the characteristic polynomial coefficients
`charCoeffVec A` are given directly by `(newtonMatrix A)⁻¹ *ᵥ (-powerTraceVec A)`. -/
theorem charCoeffVec_eq_inv_mulVec_neg_powerTraceVec [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    charCoeffVec A = (newtonMatrix A)⁻¹ *ᵥ (-powerTraceVec A) := by
  have hinv : (newtonMatrix A)⁻¹ * newtonMatrix A = 1 :=
    Matrix.nonsing_inv_mul (newtonMatrix A) (Ne.isUnit (newtonMatrix_det_ne_zero A))
  rw [← newtonMatrix_mulVec_charCoeffVec A, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- **Uniqueness of the Newton–Leverrier System in Characteristic Zero:**
Over any field `K` with `CharZero K`, `charCoeffVec A` is the unique solution to
`newtonMatrix A *ᵥ v = -powerTraceVec A`, and for `n > 0` the last coordinate recovers
`A.det = (-1)^n * v ⟨n - 1, _⟩`. -/
theorem csanky_newton_system_unique [CharZero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (hv : newtonMatrix A *ᵥ v = -powerTraceVec A) :
    v = charCoeffVec A ∧
      ∀ (hn : 0 < n), A.det = (-1 : K) ^ n * v ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hinv : (newtonMatrix A)⁻¹ * newtonMatrix A = 1 :=
    Matrix.nonsing_inv_mul (newtonMatrix A) (Ne.isUnit (newtonMatrix_det_ne_zero A))
  have hveq : v = charCoeffVec A := by
    calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((newtonMatrix A)⁻¹ * newtonMatrix A) *ᵥ v := by rw [hinv]
      _ = (newtonMatrix A)⁻¹ *ᵥ (newtonMatrix A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (newtonMatrix A)⁻¹ *ᵥ (-powerTraceVec A) := by rw [hv]
      _ = charCoeffVec A := (charCoeffVec_eq_inv_mulVec_neg_powerTraceVec A).symm
  refine ⟨hveq, fun hn => ?_⟩
  rw [hveq, charCoeffVec]
  simp only [Nat.sub_add_cancel hn]
  exact det_eq_sign_charCoeff A

end FieldCharZero

end PNP.Csanky75NewtonTraceCore
