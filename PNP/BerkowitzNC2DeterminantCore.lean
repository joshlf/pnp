/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LinearAlgebraProofSystemCore
import PNP.MultilinearCircuitVsFormulaAtlas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Samuelson–Berkowitz Division-Free `O(log² n)`-Depth Determinant, Charpoly, & Adjugate Circuits

Formalizes the division-free Toeplitz-matrix factorization of the characteristic polynomial due to
Samuelson (1942) and Berkowitz (*On computing the determinant in small parallel time using a small
number of processors*, Information Processing Letters 18(3):147–150, 1984) over arbitrary
commutative rings `[CommRing R]`, compiles it into explicit polynomial-size `O(log² n)`-depth
algebraic DAG circuits (`PNP.IdealProofSystem.AlgCircuit`), and derives both `DET ∈ VNC² ⊆ VP` and
Boolean `DET_{𝔽₂} ∈ NC²`:

1. **Samuelson–Berkowitz Toeplitz Factorization & Polynomial Adjugate Identity (`Section 1`):**
   - Partitions any `(m + 1) × (m + 1)` matrix `A` into top-left entry `A 0 0`, top row `berkRow A`,
     left column `berkCol A`, and principal tail minor `berkMinor A`, defining the `(m + 2) × (m + 1)`
     lower-triangular Toeplitz matrix `berkowitzToeplitz A` with entries `1`, `-A 0 0`, and
     `-(berkRow A * (berkMinor A)^k * berkCol A) 0 0`.
   - Proves the exact resolvent-adjugate Horner expansion `(charmatrix M).adjugate = berkHornerMat M`
     over **every** `[CommRing R]` with zero division, combining Mathlib's `Matrix.aeval_self_charpoly`,
     `Matrix.charpoly_monic`, and `Matrix.isRegular_of_isLeftRegular_det`.
   - Deduces the **polynomial adjugate identity (`berkowitz_adjugate_eq_poly`)** expressing
     `A.adjugate` as `(-1)^(n - 1) • ∑_{j < n} χ_A.coeff (n - j) • A^(n - 1 - j)` over every
     `[CommRing R]`, together with `A * berkowitzAdjPoly A = A.det • 1 = berkowitzAdjPoly A * A`.
   - Proves the bordered determinant cofactor identity (`det_bordered_eq_adjugate_quad`) and deduces
     BOTH the single-step recurrence `berkowitz_step_charpoly` and **Berkowitz's Fundamental
     Identity (`berkowitz_charpoly_eq_prod_toeplitz`)**:
     `charpolyCoeffsVec A = berkowitzChainProd A = (∏_{t=0}^{n-1} T_{A_t}) · e_0`.

2. **`O(log² n)`-Depth Algebraic Circuit Primitives & Berkowitz Circuits (`Section 2`):**
   - Equips `IdealProofSystem.AlgCircuit` and `AlgBuilder` with syntactic circuit depth
     (`AlgCircuit.depth`, `AlgBuilder.wireDepth`), balanced binary-tree summation (`emitBalSum`:
     linear gates, `+ log₂ L + 1` depth), parallel matrix multiplication (`emitMatMul`: `2 r m c`
     gates, `+ log₂ m + 2` depth), parallel repeated-squaring power tables (`emitMatPows`: computes
     all `M^0, …, M^d` simultaneously in `O(d m^3)` gates and `O(log d · log m)` depth), and
     binary-tree matrix products (`emitBalMatProd`).
   - Constructs composable builder emitters (`emitBerkowitzCharPoly`, `emitBerkowitzDet`,
     `emitBerkowitzAdj`) and standalone circuits `berkowitzCharPolyCirc R n k`,
     `berkowitzDetCirc R n`, and `berkowitzAdjCirc R n i j` of polynomial size (`≤ C * (n + 2)^5`),
     `O(log² n)` depth (`≤ C * (Nat.log2 (n + 2) + 1)^2`), and polynomial formal degree, proving
     `berkowitzCharPolyCirc_computes_charpoly`, `berkowitzDetCirc_computes_det`, and
     `berkowitzAdjCirc_computes_adj` across all commutative `R`-algebras.

3. **`DET ∈ VNC² ⊆ VP` and Boolean `DET_{𝔽₂} ∈ NC²` (`Section 3`):**
   - Defines Valiant's division-free `O(log² n)`-depth algebraic complexity class `InVNC2 R`, proves
     `inVNC2_subset_inVP`, and establishes **`det_in_log2_depth_vp`** (`DET ∈ VNC² ⊆ VP`) over
     every `[CommRing R]` (complementing Tzameret & Cook, *JACM* 2021, and Mathlib's `Matrix` /
     `Charpoly` / `Adjugate` libraries).
   - Defines fan-in-2 De Morgan Boolean DAG circuits (`BoolNC2Circuit`, `InBoolNC2`), compiles
     arbitrary `AlgCircuit (ZMod 2)` circuits with `5×` gate overhead and `3×` depth overhead, and
     proves **`detF2_in_NC2`**.
-/

namespace PNP.BerkowitzNC2Determinant

open scoped BigOperators Polynomial
open Matrix Polynomial
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearCircuitVsFormulaAtlas

private theorem ite_pos {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private theorem ite_neg {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

/-! ## Section 1: Samuelson–Berkowitz Toeplitz Factorization & Polynomial Adjugate Identity -/

/-- Top row tail `[A_{0, 1}, …, A_{0, m}]` of an `(m + 1) × (m + 1)` matrix `A`. -/
def berkRow {R : Type} {m : Nat} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin 1) (Fin m) R :=
  Matrix.of fun _ j => A 0 j.succ

/-- Left column tail `[A_{1, 0}, …, A_{m, 0}]ᵀ` of an `(m + 1) × (m + 1)` matrix `A`. -/
def berkCol {R : Type} {m : Nat} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin m) (Fin 1) R :=
  Matrix.of fun i _ => A i.succ 0

/-- Principal `(m × m)` lower-right submatrix `M` of an `(m + 1) × (m + 1)` matrix `A`. -/
def berkMinor {R : Type} {m : Nat} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix Fin.succ Fin.succ

/-- Descending characteristic polynomial coefficient column vector
`[χ_A.coeff n, χ_A.coeff (n - 1), …, χ_A.coeff 0]ᵀ` of `A : Matrix (Fin n) (Fin n) R`. -/
noncomputable def charpolyCoeffsVec {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin 1) R :=
  Matrix.of fun i _ => A.charpoly.coeff (n - i.val)

/-- Top entry `(charpolyCoeffsVec A) 0 0` is always `1` because `A.charpoly` is monic of degree `n`. -/
theorem charpolyCoeffsVec_zero {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) : charpolyCoeffsVec A 0 0 = 1 := by
  dsimp only [charpolyCoeffsVec, Matrix.of_apply, Fin.val_zero, Nat.sub_zero]
  nontriviality R
  have hdeg : A.charpoly.natDegree = n := by
    have h := Matrix.charpoly_natDegree_eq_dim A
    simp only [Fintype.card_fin] at h
    exact h
  have hlead := A.charpoly_monic.leadingCoeff
  rwa [Polynomial.leadingCoeff, hdeg] at hlead

/-- Bottom entry `(charpolyCoeffsVec A) (Fin.last n) 0` is `χ_A.coeff 0`, satisfying
`(-1)^n * (charpolyCoeffsVec A (Fin.last n) 0) = A.det`. -/
theorem sign_mul_charpolyCoeffsVec_last {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    (-1 : R) ^ n * charpolyCoeffsVec A (Fin.last n) 0 = A.det := by
  dsimp only [charpolyCoeffsVec, Matrix.of_apply, Fin.val_last]
  rw [Nat.sub_self]
  have h := (Matrix.det_eq_sign_charpoly_coeff A).symm
  simp only [Fintype.card_fin] at h
  exact h

/-- **Samuelson–Berkowitz `(m + 2) × (m + 1)` Lower-Triangular Toeplitz Matrix (`berkowitzToeplitz`):**
For `A = [[a_{0,0}, R], [C, M]]`, entry `(i, j)` is:
- `0` if `i < j`,
- `1` if `i = j`,
- `-A 0 0` if `i = j + 1`,
- `-(R * M^(i - j - 2) * C) 0 0` if `i ≥ j + 2`. -/
def berkowitzToeplitz {R : Type} [CommRing R] {m : Nat}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 2)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i.val < j.val then 0
    else if i.val = j.val then 1
    else if i.val = j.val + 1 then -A 0 0
    else -(berkRow A * (berkMinor A) ^ (i.val - j.val - 2) * berkCol A) 0 0

/-- Horner prefix matrix `S_k(M) = ∑_{j=0}^k χ_M.coeff (m - j) • M^(k - j)`. -/
noncomputable def berkPrefixSum {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) : Nat → Matrix (Fin m) (Fin m) R
  | 0 => M.charpoly.coeff m • 1
  | k + 1 => M * berkPrefixSum M k + M.charpoly.coeff (m - (k + 1)) • 1

private theorem berkPrefixSum_zero_eq_one {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) : berkPrefixSum M 0 = 1 := by
  dsimp only [berkPrefixSum]
  have h1 : M.charpoly.coeff m = 1 := charpolyCoeffsVec_zero M
  rw [h1, one_smul]

private theorem berkPrefixSum_eq_sum {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) (k : Nat) (hk : k ≤ m) :
    berkPrefixSum M k = ∑ j ∈ Finset.range (k + 1), M.charpoly.coeff (m - j) • M ^ (k - j) := by
  induction k with
  | zero =>
      rw [Finset.range_one, Finset.sum_singleton]
      simp [berkPrefixSum]
  | succ k ih =>
      rw [berkPrefixSum, ih (Nat.le_of_succ_le hk), Finset.sum_range_succ _ (k + 1),
        Nat.sub_self, pow_zero]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [Algebra.mul_smul_comm, hsub, pow_succ']

private theorem berkPrefixSum_full_eq_zero {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) : berkPrefixSum M m = 0 := by
  rw [berkPrefixSum_eq_sum M m (Nat.le_refl m)]
  nontriviality R
  have hdeg : M.charpoly.natDegree = m := by
    have h := Matrix.charpoly_natDegree_eq_dim M
    simp only [Fintype.card_fin] at h
    exact h
  have hch := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, hdeg] at hch
  have hrev := (Finset.sum_range_reflect
    (fun r => M.charpoly.coeff r • M ^ r) (m + 1)).symm
  simp only [Nat.add_sub_cancel] at hrev
  rwa [← hrev]

/-- Polynomial matrix `B_M(X) = ∑_{k=0}^{m-1} X^(m - 1 - k) • berkPrefixSum M k` over `R[X]`. -/
noncomputable def berkHornerMat {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R[X] :=
  ∑ k ∈ Finset.range m,
    (berkPrefixSum M k).map (fun r => Polynomial.C r * Polynomial.X ^ (m - 1 - k))

private theorem charmatrix_mul_berkHornerMat {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) :
    Matrix.charmatrix M * berkHornerMat M = M.charpoly • (1 : Matrix (Fin m) (Fin m) R[X]) := by
  cases m with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
      ext i j
      have hC : Matrix.charmatrix M =
          Matrix.scalar (Fin (d + 1)) (X : R[X]) - M.map C := rfl
      rw [hC, Matrix.sub_mul, Matrix.sub_apply]
      have hX : (Matrix.scalar (Fin (d + 1)) (X : R[X]) * berkHornerMat M) i j =
          ∑ k ∈ Finset.range (d + 1), C (berkPrefixSum M k i j) * X ^ (d + 1 - k) := by
        rw [Matrix.scalar_apply, Matrix.diagonal_mul, berkHornerMat, Matrix.sum_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k < d + 1 := Finset.mem_range.mp hk
        have hexp : d + 1 - 1 - k + 1 = d + 1 - k := by omega
        simp only [Matrix.map_apply]
        rw [← mul_assoc, mul_comm X (C _), mul_assoc, ← pow_succ', hexp]
      have hM : (M.map (C : R →+* R[X]) * berkHornerMat M) i j =
          ∑ k ∈ Finset.range (d + 1), C ((M * berkPrefixSum M k) i j) * X ^ (d - k) := by
        rw [berkHornerMat, Matrix.mul_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.mul_apply, Matrix.map_apply, Nat.add_sub_cancel]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => (map_mul C _ _).symm
      rw [hX, hM, Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
      have hcomb :
          (∑ k ∈ Finset.range d, C (berkPrefixSum M (k + 1) i j) * X ^ (d + 1 - (k + 1))) +
            C (berkPrefixSum M 0 i j) * X ^ (d + 1) -
          ((∑ x ∈ Finset.range d, C ((M * berkPrefixSum M x) i j) * X ^ (d - x)) +
            C ((M * berkPrefixSum M d) i j)) =
          C (berkPrefixSum M 0 i j) * X ^ (d + 1) +
            (∑ k ∈ Finset.range d,
              C (berkPrefixSum M (k + 1) i j - (M * berkPrefixSum M k) i j) * X ^ (d - k)) -
            C ((M * berkPrefixSum M d) i j) := by
        have hsub_sum :
            (∑ k ∈ Finset.range d, C (berkPrefixSum M (k + 1) i j) * X ^ (d + 1 - (k + 1))) -
            (∑ k ∈ Finset.range d, C ((M * berkPrefixSum M k) i j) * X ^ (d - k)) =
            ∑ k ∈ Finset.range d,
              C (berkPrefixSum M (k + 1) i j - (M * berkPrefixSum M k) i j) * X ^ (d - k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.succ_sub_succ_eq_sub, ← sub_mul, ← map_sub]
        linear_combination hsub_sum
      rw [hcomb]
      have hstep : ∀ k : Nat,
          berkPrefixSum M (k + 1) i j - (M * berkPrefixSum M k) i j =
            M.charpoly.coeff (d + 1 - (k + 1)) * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) i j := by
        intro k
        simp only [berkPrefixSum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_sub_cancel_left]
      have hlast : -(C ((M * berkPrefixSum M d) i j) : R[X]) =
          C (M.charpoly.coeff 0 * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) i j) := by
        have hz : (M * berkPrefixSum M d + M.charpoly.coeff 0 • 1) i j = 0 := by
          have := berkPrefixSum_full_eq_zero M
          dsimp only [berkPrefixSum] at this
          rw [Nat.sub_self] at this
          rw [this]; rfl
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hz
        have hneg : -(M * berkPrefixSum M d) i j =
            M.charpoly.coeff 0 * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R) i j := by
          linear_combination -hz
        rw [← map_neg, hneg]
      rw [sub_eq_add_neg, hlast, berkPrefixSum_zero_eq_one]
      nontriviality R
      have hdeg : M.charpoly.natDegree = d + 1 := by
        have h := Matrix.charpoly_natDegree_eq_dim M
        simp only [Fintype.card_fin] at h
        exact h
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hstep, map_one,
          one_mul, Nat.succ_sub_succ_eq_sub]
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow M.charpoly, hdeg]
        have hrefl := Finset.sum_range_reflect
          (fun r => C (M.charpoly.coeff r) * X ^ r) (d + 2)
        have hsub2 : ∀ r : Nat, d + 2 - 1 - r = d + 1 - r := fun _ => by omega
        simp_rw [hsub2] at hrefl
        rw [← hrefl, Finset.sum_range_succ _ (d + 1), Finset.sum_range_succ' _ d]
        have hlead : M.charpoly.coeff (d + 1) = 1 := charpolyCoeffsVec_zero M
        simp only [Nat.sub_zero, hlead, map_one, one_mul,
          Nat.succ_sub_succ_eq_sub, Nat.sub_self, pow_zero, mul_one]
        rw [add_comm (X ^ (d + 1))]
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, hstep,
          map_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- **Exact Resolvent-Adjugate Expansion over `[CommRing R]` (`adjugate_charmatrix_eq_berkHornerMat`):**
For every `M : Matrix (Fin m) (Fin m) R`, `(charmatrix M).adjugate = berkHornerMat M` in
`Matrix (Fin m) (Fin m) R[X]`, proved without division via left regularity of monic `M.charpoly`. -/
theorem adjugate_charmatrix_eq_berkHornerMat {R : Type} [CommRing R] {m : Nat}
    (M : Matrix (Fin m) (Fin m) R) :
    (Matrix.charmatrix M).adjugate = berkHornerMat M := by
  have hreg : IsLeftRegular (Matrix.charmatrix M).det := M.charpoly_monic.isRegular.left
  refine (Matrix.isRegular_of_isLeftRegular_det hreg).left ?_
  dsimp only
  rw [Matrix.mul_adjugate, charmatrix_mul_berkHornerMat]; rfl

/-- Polynomial formula `(-1)^(n - 1) • ∑_{j < n} χ_A.coeff (n - j) • A^(n - 1 - j)` for `A.adjugate`. -/
noncomputable def berkowitzAdjPoly {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (-1 : R) ^ (n - 1) • ∑ j ∈ Finset.range n, A.charpoly.coeff (n - j) • A ^ (n - 1 - j)

/-- **Polynomial Adjugate Identity over Every `[CommRing R]` (`berkowitz_adjugate_eq_poly`):**
For every `n × n` matrix `A` over any commutative ring `R`, `A.adjugate = berkowitzAdjPoly A`,
and consequently `A * berkowitzAdjPoly A = A.det • 1 = berkowitzAdjPoly A * A`. -/
theorem berkowitz_adjugate_eq_poly {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    A.adjugate = berkowitzAdjPoly A ∧
    A * berkowitzAdjPoly A = A.det • 1 ∧
    berkowitzAdjPoly A * A = A.det • 1 := by
  suffices hadj : A.adjugate = berkowitzAdjPoly A by
    exact ⟨hadj, hadj ▸ Matrix.mul_adjugate A, hadj ▸ Matrix.adjugate_mul A⟩
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
      let ev0 : R[X] →+* R := Polynomial.evalRingHom 0
      have hmap := congrArg ev0.mapMatrix (adjugate_charmatrix_eq_berkHornerMat A)
      rw [RingHom.map_adjugate] at hmap
      have hcm : ev0.mapMatrix (Matrix.charmatrix A) = (-1 : R) • A := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [ev0, Matrix.charmatrix_apply_eq]
        · simp [ev0, Matrix.charmatrix_apply_ne _ _ _ hij]
      rw [hcm, Matrix.adjugate_smul] at hmap
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at hmap
      have hrhs : ev0.mapMatrix (berkHornerMat A) = berkPrefixSum A d := by
        ext i j
        dsimp only [ev0]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, berkHornerMat, Matrix.sum_apply,
          map_sum, Polynomial.coe_evalRingHom]
        rw [Finset.sum_range_succ]
        have hzero : ∑ x ∈ Finset.range d,
            Polynomial.eval 0 (C (berkPrefixSum A x i j) * X ^ (d + 1 - 1 - x)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hlt : x < d := Finset.mem_range.mp hx
          have hne : d + 1 - 1 - x ≠ 0 := by omega
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            zero_pow hne, mul_zero]
        rw [hzero, zero_add]
        simp
      rw [hrhs, berkPrefixSum_eq_sum A d (Nat.le_succ d)] at hmap
      have hsign : (-1 : R) ^ d * (-1 : R) ^ d = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc A.adjugate
          = (1 : R) • A.adjugate := (one_smul _ _).symm
        _ = ((-1 : R) ^ d * (-1 : R) ^ d) • A.adjugate := by rw [hsign]
        _ = (-1 : R) ^ d • ((-1 : R) ^ d • A.adjugate) := mul_smul _ _ _
        _ = berkowitzAdjPoly A := by
            rw [hmap]; simp only [berkowitzAdjPoly, Nat.add_sub_cancel]

/-- **Bordered Matrix Determinant Identity (`det_bordered_eq_adjugate_quad`):**
For any `(m + 1) × (m + 1)` matrix `H` over `[CommRing S]`,
`H.det = H 0 0 * (berkMinor H).det - (berkRow H * (berkMinor H).adjugate * berkCol H) 0 0`. -/
theorem det_bordered_eq_adjugate_quad {S : Type} [CommRing S] {m : Nat}
    (H : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    H.det = H 0 0 * (berkMinor H).det -
      (berkRow H * (berkMinor H).adjugate * berkCol H) 0 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have h0 : H.submatrix Fin.succ Fin.succ = berkMinor H := rfl
  rw [h0]
  cases m with
  | zero => simp [Matrix.mul_apply]
  | succ d =>
      rw [sub_eq_add_neg]
      congr 1
      have hterm : ∀ k : Fin (d + 1),
          (-1 : S) ^ (k.succ : Nat) * H 0 k.succ *
            (H.submatrix Fin.succ k.succ.succAbove).det =
          - ∑ i : Fin (d + 1), H 0 k.succ * (berkMinor H).adjugate k i * H i.succ 0 := by
        intro k
        rw [Matrix.det_succ_column_zero (H.submatrix Fin.succ k.succ.succAbove), Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcol0 : (H.submatrix Fin.succ k.succ.succAbove) i 0 = H i.succ 0 := rfl
        have hsub : (H.submatrix Fin.succ k.succ.succAbove).submatrix i.succAbove Fin.succ =
            (berkMinor H).submatrix i.succAbove k.succAbove := by
          ext r c
          dsimp only [Matrix.submatrix_apply, berkMinor]
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
        rw [hcol0, hsub, Matrix.adjugate_fin_succ_eq_det_submatrix (berkMinor H) k i]
        have hpow : (-1 : S) ^ (k.succ : Nat) * (-1 : S) ^ (i : Nat) =
            -((-1 : S) ^ (i + k : Nat)) := by
          rw [Fin.val_succ, pow_succ, mul_right_comm, ← pow_add, Nat.add_comm k.val i.val]
          ring
        linear_combination (H 0 k.succ * H i.succ 0 *
          ((berkMinor H).submatrix i.succAbove k.succAbove).det) * hpow
      simp_rw [hterm, Finset.sum_neg_distrib]
      congr 1
      simp only [Matrix.mul_apply, berkRow, berkCol, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]

/-- **Single-Step Samuelson–Berkowitz Polynomial Recurrence (`berkowitz_step_poly`):**
For any `(m + 1) × (m + 1)` matrix `A` over `[CommRing R]`,
`A.charpoly = (X - C (A 0 0)) * (berkMinor A).charpoly -
  ∑ k ∈ range m, C ((berkRow A * berkPrefixSum (berkMinor A) k * berkCol A) 0 0) * X ^ (m - 1 - k)`. -/
theorem berkowitz_step_poly {R : Type} [CommRing R] {m : Nat}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    A.charpoly = (X - C (A 0 0)) * (berkMinor A).charpoly -
      ∑ k ∈ Finset.range m,
        C ((berkRow A * berkPrefixSum (berkMinor A) k * berkCol A) 0 0) * X ^ (m - 1 - k) := by
  have hdet := det_bordered_eq_adjugate_quad (Matrix.charmatrix A)
  have hhead : Matrix.charmatrix A 0 0 = X - C (A 0 0) := Matrix.charmatrix_apply_eq A 0
  have hmin : berkMinor (Matrix.charmatrix A) = Matrix.charmatrix (berkMinor A) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [berkMinor, Matrix.charmatrix_apply_eq]
    · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      simp [berkMinor, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hne]
  have hrow : berkRow (Matrix.charmatrix A) = -(berkRow A).map C := by
    ext i j
    have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [berkRow, hne]
  have hcol : berkCol (Matrix.charmatrix A) = -(berkCol A).map C := by
    ext i j
    simp [berkCol]
  change (Matrix.charmatrix A).det = _
  rw [hdet, hhead, hmin, adjugate_charmatrix_eq_berkHornerMat, hrow, hcol]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  congr 1
  rw [berkHornerMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  trans ∑ x : Fin m, ∑ y : Fin m,
      C (berkRow A 0 y * berkPrefixSum (berkMinor A) k y x * berkCol A x 0) * X ^ (m - 1 - k)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [map_mul]; ring
  · simp_rw [← Finset.sum_mul, ← map_sum]
    congr 2
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

/-- **Single-Step Samuelson–Berkowitz Vector Recurrence (`berkowitz_step_charpoly`):**
For every `(m + 1) × (m + 1)` matrix `A` over `[CommRing R]`,
`charpolyCoeffsVec A = berkowitzToeplitz A * charpolyCoeffsVec (berkMinor A)`. -/
theorem berkowitz_step_charpoly {R : Type} [CommRing R] {m : Nat}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    charpolyCoeffsVec A = berkowitzToeplitz A * charpolyCoeffsVec (berkMinor A) := by
  ext i c0
  have hc0 : c0 = 0 := Subsingleton.elim c0 0
  subst hc0
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    rw [charpolyCoeffsVec_zero, Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp [berkowitzToeplitz, charpolyCoeffsVec_zero]
    · intro j hj
      have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      simp [berkowitzToeplitz, hpos]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hrm : r ≤ m := by have := i.isLt; omega
    let d := m - r
    have hsub_i : m + 1 - i.val = d := by dsimp only [d]; omega
    have hlhs : charpolyCoeffsVec A i 0 =
        (if r < m then (berkMinor A).charpoly.coeff (m - (r + 1)) else 0) -
        A 0 0 * (berkMinor A).charpoly.coeff (m - r) -
        ∑ j ∈ Finset.range r,
          (berkMinor A).charpoly.coeff (m - j) *
            (berkRow A * (berkMinor A) ^ (r - 1 - j) * berkCol A) 0 0 := by
      dsimp only [charpolyCoeffsVec, Matrix.of_apply]
      rw [hsub_i, berkowitz_step_poly A, coeff_sub, sub_mul, coeff_sub, coeff_C_mul]
      congr 1
      · congr 1
        by_cases hlt : r < m
        · have hd1 : d = (m - (r + 1)) + 1 := by dsimp only [d]; omega
          rw [ite_pos hlt, hd1, mul_comm X _, coeff_mul_X]
        · have hd0 : d = 0 := by dsimp only [d]; omega
          rw [ite_neg hlt, hd0, coeff_X_mul_zero]
      · rw [Polynomial.finsetSum_coeff]
        by_cases hr1 : 1 ≤ r
        · have hk0 : r - 1 < m := by omega
          rw [Finset.sum_eq_single_of_mem (r - 1) (Finset.mem_range.mpr hk0)]
          · have hexp : m - 1 - (r - 1) = d := by dsimp only [d]; omega
            have hr_eq : r - 1 + 1 = r := by omega
            rw [hexp, coeff_C_mul_X_pow, ite_pos rfl,
              berkPrefixSum_eq_sum (berkMinor A) (r - 1) (by omega), hr_eq,
              Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          · intro k hk hne
            have hkm : k < m := Finset.mem_range.mp hk
            have hneq : d ≠ m - 1 - k := by dsimp only [d]; omega
            rw [coeff_C_mul_X_pow, ite_neg hneq]
        · have hr0 : r = 0 := by omega
          subst hr0
          simp only [Finset.range_zero, Finset.sum_empty]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          have hneq : d ≠ m - 1 - k := by dsimp only [d]; omega
          rw [coeff_C_mul_X_pow, ite_neg hneq]
    let f : Nat → R := fun j =>
      (if r + 1 < j then 0
       else if r + 1 = j then 1
       else if r + 1 = j + 1 then -A 0 0
       else -(berkRow A * (berkMinor A) ^ (r + 1 - j - 2) * berkCol A) 0 0) *
      (berkMinor A).charpoly.coeff (m - j)
    have hfin : (∑ x : Fin (m + 1), berkowitzToeplitz A i x * charpolyCoeffsVec (berkMinor A) x 0) =
        ∑ j ∈ Finset.range (m + 1), f j := by
      rw [← Fin.sum_univ_eq_sum_range f]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [berkowitzToeplitz, charpolyCoeffsVec, Matrix.of_apply, hr, f]
    rw [hlhs, Matrix.mul_apply, hfin]
    by_cases hlt : r < m
    · rw [ite_pos hlt]
      have hsplit : ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ Finset.range (r + 2), f j := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
        have hjge : r + 1 < j := by rw [Finset.mem_range] at hnot; omega
        dsimp only [f]; rw [ite_pos hjge, zero_mul]
      rw [hsplit, Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ r]
      have hf_r1 : f (r + 1) = (berkMinor A).charpoly.coeff (m - (r + 1)) := by
        dsimp only [f]; simp
      have hf_r : f r = -A 0 0 * (berkMinor A).charpoly.coeff (m - r) := by
        dsimp only [f]
        have h1 : ¬ (r + 1 < r) := by omega
        have h2 : ¬ (r + 1 = r) := by omega
        rw [ite_neg h1, ite_neg h2, ite_pos rfl]
      have hf_low : ∑ j ∈ Finset.range r, f j =
          - ∑ j ∈ Finset.range r,
              (berkMinor A).charpoly.coeff (m - j) *
                (berkRow A * (berkMinor A) ^ (r - 1 - j) * berkCol A) 0 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        dsimp only [f]
        have h1 : ¬ (r + 1 < j) := by omega
        have h2 : ¬ (r + 1 = j) := by omega
        have h3 : ¬ (r + 1 = j + 1) := by omega
        have hsub : r + 1 - j - 2 = r - 1 - j := by omega
        rw [ite_neg h1, ite_neg h2, ite_neg h3, hsub]; ring
      rw [hf_r1, hf_r, hf_low]; ring
    · have hrm_eq : r = m := by omega
      subst hrm_eq
      rw [ite_neg hlt, Finset.sum_range_succ _ r]
      have hf_r : f r = -A 0 0 * (berkMinor A).charpoly.coeff (r - r) := by
        dsimp only [f]
        have h1 : ¬ (r + 1 < r) := by omega
        have h2 : ¬ (r + 1 = r) := by omega
        rw [ite_neg h1, ite_neg h2, ite_pos rfl]
      have hf_low : ∑ j ∈ Finset.range r, f j =
          - ∑ j ∈ Finset.range r,
              (berkMinor A).charpoly.coeff (r - j) *
                (berkRow A * (berkMinor A) ^ (r - 1 - j) * berkCol A) 0 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        dsimp only [f]
        have h1 : ¬ (r + 1 < j) := by omega
        have h2 : ¬ (r + 1 = j) := by omega
        have h3 : ¬ (r + 1 = j + 1) := by omega
        have hsub : r + 1 - j - 2 = r - 1 - j := by omega
        rw [ite_neg h1, ite_neg h2, ite_neg h3, hsub]; ring
      rw [hf_r, hf_low]; ring

/-- Direct recursive Toeplitz chain product `T_{A_0} * (T_{A_1} * … * [1])` producing a
`(n + 1) × 1` column vector without division. -/
def berkowitzChainProd {R : Type} [CommRing R] :
    {n : Nat} → Matrix (Fin n) (Fin n) R → Matrix (Fin (n + 1)) (Fin 1) R
  | 0, _ => 1
  | _ + 1, A => berkowitzToeplitz A * berkowitzChainProd (berkMinor A)

/-- Pad any `(r × c)` matrix into the top-left corner of a `(D × D)` zero-padded square matrix. -/
def padSquareMat {R : Type} [Zero R] (D : Nat) {r c : Nat} (M : Matrix (Fin r) (Fin c) R) :
    Matrix (Fin D) (Fin D) R :=
  Matrix.of fun i j =>
    if hi : i.val < r then
      if hj : j.val < c then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Pad a `(k × 1)` column vector with zeros to height `D`. -/
def padColVec {R : Type} [Zero R] (D : Nat) {k : Nat} (v : Matrix (Fin k) (Fin 1) R) :
    Matrix (Fin D) (Fin 1) R :=
  Matrix.of fun i _ => if hi : i.val < k then v ⟨i.val, hi⟩ 0 else 0

/-- Principal trailing submatrix `A[t.., t..]` of size `(n - 1 - t + 1) × (n - 1 - t + 1)`. -/
def berkTrailingSubmat {α : Type} {n : Nat} (A : Matrix (Fin n) (Fin n) α) (t : Fin n) :
    Matrix (Fin (n - 1 - t.val + 1)) (Fin (n - 1 - t.val + 1)) α :=
  Matrix.of fun i j => A ⟨t.val + i.val, by omega⟩ ⟨t.val + j.val, by omega⟩

/-- Uniform `(n + 1) × (n + 1)` padded square Berkowitz Toeplitz factor at elimination step
`t : Fin n` (embedding the `(n - t + 1) × (n - t)` Toeplitz matrix of `A_t` in the top-left). -/
def berkowitzPaddedToeplitz {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (t : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  padSquareMat (n + 1) (berkowitzToeplitz (berkTrailingSubmat A t))

/-- Standard unit column vector `[1, 0, …, 0]ᵀ ∈ R^((n + 1) × 1)`. -/
def berkUnitVec (R : Type) [Zero R] [One R] (n : Nat) : Matrix (Fin (n + 1)) (Fin 1) R :=
  Matrix.of fun i _ => if i.val = 0 then 1 else 0

private theorem padSquareMat_mul_padColVec {R : Type} [CommRing R] {D r c : Nat}
    (hc : c ≤ D) (T : Matrix (Fin r) (Fin c) R) (v : Matrix (Fin c) (Fin 1) R) :
    padSquareMat D T * padColVec D v = padColVec D (T * v) := by
  ext i c0
  have hc0 : c0 = 0 := Subsingleton.elim c0 0; subst hc0
  simp only [Matrix.mul_apply, padSquareMat, padColVec, Matrix.of_apply]
  by_cases hi : i.val < r
  · simp only [hi, ↓reduceDIte]
    let g : Nat → R := fun j =>
      (if hj : j < c then T ⟨i.val, hi⟩ ⟨j, hj⟩ else 0) *
      (if hj : j < c then v ⟨j, hj⟩ 0 else 0)
    rw [show (∑ x : Fin D,
          (if hj : x.val < c then T ⟨i.val, hi⟩ ⟨x.val, hj⟩ else 0) *
          (if hj : x.val < c then v ⟨x.val, hj⟩ 0 else 0)) =
        ∑ j ∈ Finset.range D, g j from Fin.sum_univ_eq_sum_range g D]
    have htrunc : ∑ j ∈ Finset.range D, g j = ∑ j ∈ Finset.range c, g j := by
      symm
      refine Finset.sum_subset (Finset.range_mono hc) fun j _ hnot => ?_
      have hjc : ¬ (j < c) := fun h => hnot (Finset.mem_range.mpr h)
      dsimp only [g]; simp only [hjc, ↓reduceDIte, zero_mul]
    rw [htrunc, ← Fin.sum_univ_eq_sum_range g c]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g]; simp only [x.isLt, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- **Berkowitz's Fundamental Identity (`berkowitz_charpoly_eq_prod_toeplitz`):**
Over EVERY commutative ring `[CommRing R]` with zero division, the descending characteristic
polynomial coefficient vector `charpolyCoeffsVec A` equals BOTH:
1. the recursive rectangular Toeplitz chain `berkowitzChainProd A`, and
2. the associative monoid product `((List.finRange n).map (berkowitzPaddedToeplitz A)).prod * berkUnitVec R n`. -/
theorem berkowitz_charpoly_eq_prod_toeplitz {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    charpolyCoeffsVec A = berkowitzChainProd A ∧
    charpolyCoeffsVec A =
      ((List.finRange n).map (berkowitzPaddedToeplitz A)).prod * berkUnitVec R n := by
  have hchain : ∀ {k : Nat} (B : Matrix (Fin k) (Fin k) R),
      charpolyCoeffsVec B = berkowitzChainProd B := by
    intro k
    induction k with
    | zero =>
        intro B; ext i j
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        subst hi; subst hj
        rw [charpolyCoeffsVec_zero]; rfl
    | succ m ih =>
        intro B; rw [berkowitz_step_charpoly B, ih (berkMinor B)]; rfl
  refine ⟨hchain A, ?_⟩
  have hpad : ∀ {k : Nat} (D : Nat) (_hD : k + 1 ≤ D) (B : Matrix (Fin k) (Fin k) R),
      ((List.finRange k).map (fun t : Fin k =>
        let m := k - 1 - t.val
        let subB : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
          Matrix.of fun i j => B ⟨t.val + i.val, by omega⟩ ⟨t.val + j.val, by omega⟩
        padSquareMat D (berkowitzToeplitz subB))).prod *
        (Matrix.of fun (i : Fin D) (_ : Fin 1) => if i.val = 0 then (1 : R) else 0) =
      padColVec D (berkowitzChainProd B) := by
    intro k
    induction k with
    | zero =>
        intro D hD B
        simp only [List.finRange_zero, List.map_nil, List.prod_nil, Matrix.one_mul]
        ext i c0
        have hc0 : c0 = 0 := Subsingleton.elim c0 0; subst hc0
        dsimp only [padColVec, berkowitzChainProd, Matrix.of_apply]
        by_cases hi0 : i.val = 0
        · have h0 : 0 < 0 + 1 := Nat.zero_lt_one
          simp only [hi0, ↓reduceIte, h0, ↓reduceDIte]
          have h00 : (⟨i.val, by omega⟩ : Fin 1) = 0 := Fin.ext hi0
          rw [h00, Matrix.one_apply_eq]
        · have hnlt : ¬ (i.val < 1) := by omega
          simp only [hi0, ↓reduceIte, hnlt, ↓reduceDIte]
    | succ m ih =>
        intro D hD B
        rw [List.finRange_succ, List.map_cons, List.prod_cons, Matrix.mul_assoc]
        have htail : ((List.finRange m).map Fin.succ).map (fun t : Fin (m + 1) =>
            let m' := m + 1 - 1 - t.val
            let subB : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
              Matrix.of fun i j => B ⟨t.val + i.val, by omega⟩ ⟨t.val + j.val, by omega⟩
            padSquareMat D (berkowitzToeplitz subB)) =
            (List.finRange m).map (fun t : Fin m =>
              let m' := m - 1 - t.val
              let subM : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
                Matrix.of fun i j =>
                  (berkMinor B) ⟨t.val + i.val, by omega⟩ ⟨t.val + j.val, by omega⟩
              padSquareMat D (berkowitzToeplitz subM)) := by
          rw [List.map_map]
          refine List.map_congr_left fun t _ => ?_
          ext p q
          dsimp only [Function.comp_def, Fin.val_succ, berkMinor, Matrix.submatrix_apply]
          simp only [padSquareMat, berkowitzToeplitz, berkRow, berkCol, berkMinor, Matrix.of_apply]
          by_cases hp : p.val < m + 1 - 1 - (t.val + 1) + 2
          · have hp' : p.val < m - 1 - t.val + 2 := by omega
            simp only [hp, hp', ↓reduceDIte]
            by_cases hq : q.val < m + 1 - 1 - (t.val + 1) + 1
            · have hq' : q.val < m - 1 - t.val + 1 := by omega
              simp only [hq, hq', ↓reduceDIte]
              split_ifs with c1 c2 c3
              · rfl
              · rfl
              · congr 1
              · congr 1
                have hdim : m + 1 - 1 - (t.val + 1) = m - 1 - t.val := by omega
                let e : Fin (m + 1 - 1 - (t.val + 1)) ≃ Fin (m - 1 - t.val) := finCongr hdim
                let sub1 : Matrix (Fin (m + 1 - 1 - (t.val + 1) + 1))
                    (Fin (m + 1 - 1 - (t.val + 1) + 1)) R :=
                  Matrix.of fun i j => B ⟨t.val + 1 + i.val, by omega⟩ ⟨t.val + 1 + j.val, by omega⟩
                let sub2 : Matrix (Fin (m - 1 - t.val + 1)) (Fin (m - 1 - t.val + 1)) R :=
                  Matrix.of fun i j =>
                    B ⟨(t.val + i.val) + 1, by omega⟩ ⟨(t.val + j.val) + 1, by omega⟩
                have hM_re : Matrix.reindex e e (berkMinor sub1) = berkMinor sub2 := by
                  ext u v
                  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, berkMinor, sub1, sub2,
                    Matrix.of_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ]
                  exact congrArg₂ B (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
                have hpow_re : Matrix.reindex e e ((berkMinor sub1) ^ (p.val - q.val - 2)) =
                    (berkMinor sub2) ^ (p.val - q.val - 2) := by
                  rw [← hM_re]
                  exact (Matrix.reindexAlgEquiv R R e).map_pow (berkMinor sub1)
                    (p.val - q.val - 2)
                change (berkRow sub1 * (berkMinor sub1) ^ (p.val - q.val - 2) * berkCol sub1) 0 0 =
                  (berkRow sub2 * (berkMinor sub2) ^ (p.val - q.val - 2) * berkCol sub2) 0 0
                rw [← hpow_re]
                simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                  Finset.sum_mul]
                rw [← e.symm.sum_comp]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← e.symm.sum_comp]
                refine Finset.sum_congr rfl fun v _ => ?_
                simp only [berkRow, berkCol, sub1, sub2, Matrix.of_apply, e, finCongr_symm,
                  finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero]
                exact congrArg₂ (· * ·)
                  (congrArg₂ (· * ·)
                    (congrArg₂ B (Fin.ext (by dsimp)) (Fin.ext (by dsimp; omega))) rfl)
                  (congrArg₂ B (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp)))
            · have hq' : ¬ (q.val < m - 1 - t.val + 1) := by omega
              simp only [hq, hq', ↓reduceDIte]
          · have hp' : ¬ (p.val < m - 1 - t.val + 2) := by omega
            simp only [hp, hp', ↓reduceDIte]
        rw [htail, ih D (by omega) (berkMinor B)]
        have hhead0 : (let m' := m + 1 - 1 - (0 : Fin (m + 1)).val
            let subB : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
              Matrix.of fun i j =>
                B ⟨(0 : Fin (m + 1)).val + i.val, by omega⟩
                  ⟨(0 : Fin (m + 1)).val + j.val, by omega⟩
            padSquareMat D (berkowitzToeplitz subB)) =
            padSquareMat D (berkowitzToeplitz B) := by
          dsimp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
          congr 2
          ext i j
          exact congrArg₂ B (Fin.ext (Nat.zero_add _)) (Fin.ext (Nat.zero_add _))
        rw [hhead0, padSquareMat_mul_padColVec (by omega), berkowitzChainProd]
  rw [hchain A]
  have hmain := hpad (n + 1) (Nat.le_refl _) A
  have hid : padColVec (n + 1) (berkowitzChainProd A) = berkowitzChainProd A := by
    ext i c0
    have hc0 : c0 = 0 := Subsingleton.elim c0 0; subst hc0
    dsimp only [padColVec, Matrix.of_apply]
    simp only [i.isLt, ↓reduceDIte]
  rw [← hid]
  exact hmain.symm

/-! ## Section 2: `O(log² n)`-Depth Algebraic Circuit Primitives & Berkowitz Circuits -/

/-- Syntactic depth of a single `AlgGate` given prior gate depths (`const`/`var` have depth `0`). -/
def evalGateDepth {R : Type} {V : Nat} (depths : List Nat) : AlgGate R V → Nat
  | .const _ => 0
  | .var _ => 0
  | .add i j => max (depths.getD i 0) (depths.getD j 0) + 1
  | .mul i j => max (depths.getD i 0) (depths.getD j 0) + 1

/-- Accumulate syntactic gate depths across a gate list. -/
def evalGateDepths {R : Type} {V : Nat} (depths : List Nat) : List (AlgGate R V) → List Nat
  | [] => depths
  | g :: gs => evalGateDepths (depths ++ [evalGateDepth depths g]) gs

/-- Syntactic depth of the output wire of `C : AlgCircuit R V`. -/
def _root_.PNP.IdealProofSystem.AlgCircuit.depth {R : Type} {V : Nat} (C : AlgCircuit R V) : Nat :=
  (evalGateDepths [] C.gates).getD C.out 0

/-- Syntactic depth of wire `w` in `b : AlgBuilder R V`. -/
def _root_.PNP.IdealProofSystem.AlgBuilder.wireDepth {R : Type} {V : Nat}
    (b : AlgBuilder R V) (w : Nat) : Nat :=
  (evalGateDepths [] b.gates).getD w 0

/-- `(b.toCircuit w).depth` equals `b.wireDepth w`. -/
@[simp] theorem _root_.PNP.IdealProofSystem.AlgBuilder.depth_toCircuit {R : Type} {V : Nat}
    (b : AlgBuilder R V) (w : Nat) :
    (b.toCircuit w).depth = b.wireDepth w := rfl

private theorem evalGateDepths_length {R : Type} {V : Nat}
    (ds : List Nat) (gs : List (AlgGate R V)) :
    (evalGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalGateDepths_append {R : Type} {V : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (AlgGate R V)) :
    evalGateDepths ds (gs₁ ++ gs₂) = evalGateDepths (evalGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalGateDepth ds g])

private theorem evalGateDepths_prefix_getD {R : Type} {V : Nat}
    (ds : List Nat) (gs : List (AlgGate R V)) (i : Nat) (hi : i < ds.length) :
    (evalGateDepths ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (ds ++ [evalGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalGateDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix monotonicity for `AlgBuilder.wireDepth`: earlier wires retain their exact depth. -/
theorem wireDepth_eq_of_isPrefix {R : Type} {V : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) {w : Nat} (hw : w < b₁.gates.length) :
    b₂.wireDepth w = b₁.wireDepth w := by
  obtain ⟨e, he⟩ := hp
  unfold AlgBuilder.wireDepth
  rw [he, evalGateDepths_append]
  apply evalGateDepths_prefix_getD
  rw [evalGateDepths_length, List.length_nil, Nat.zero_add]; exact hw

private theorem push_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (g : AlgGate R V) :
    (b.push g).1.wireDepth (b.push g).2 = evalGateDepth (evalGateDepths [] b.gates) g := by
  unfold AlgBuilder.push AlgBuilder.wireDepth
  dsimp only
  rw [evalGateDepths_append, evalGateDepths, evalGateDepths]
  have hlen : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [evalGateDepths_length, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]; rfl

private theorem seeded_base_depths {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) :
    3 ≤ b.gates.length ∧ b.wireDepth 0 = 0 ∧ b.wireDepth 1 = 0 ∧ b.wireDepth 2 = 0 := by
  have hi0 : 0 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  have hi1 : 1 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  have hi2 : 2 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  refine ⟨hs.length_le, ?_, ?_, ?_⟩
  · rw [wireDepth_eq_of_isPrefix hs hi0]; rfl
  · rw [wireDepth_eq_of_isPrefix hs hi1]; rfl
  · rw [wireDepth_eq_of_isPrefix hs hi2]; rfl

private theorem emitVar_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (v : Fin V) :
    (b.emitVar v).1.wireDepth (b.emitVar v).2 = 0 :=
  push_wireDepth b (.var v)

private theorem emitAdd_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (w₁ w₂ : Nat) :
    (b.emitAdd w₁ w₂).1.wireDepth (b.emitAdd w₁ w₂).2 = max (b.wireDepth w₁) (b.wireDepth w₂) + 1 :=
  push_wireDepth b (.add w₁ w₂)

private theorem emitMul_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (w₁ w₂ : Nat) :
    (b.emitMul w₁ w₂).1.wireDepth (b.emitMul w₁ w₂).2 = max (b.wireDepth w₁) (b.wireDepth w₂) + 1 :=
  push_wireDepth b (.mul w₁ w₂)

private theorem emitNeg_wireDepth {R : Type} [CommRing R] {V : Nat} {b : AlgBuilder R V}
    (hs : b.Seeded) (w : Nat) :
    (b.emitNeg w).1.wireDepth (b.emitNeg w).2 = b.wireDepth w + 1 := by
  have hb := seeded_base_depths hs
  have hp := push_wireDepth b (.mul 2 w)
  dsimp only [AlgBuilder.emitNeg]
  rw [hp]; dsimp only [evalGateDepth]
  change max (b.wireDepth 2) (b.wireDepth w) + 1 = _
  rw [hb.2.2.2, Nat.zero_max]

/-- Well-formed wire predicate bundling in-bounds wire index, formal degree `≤ D`, and syntactic
depth `≤ K`. -/
structure WireBounded {R : Type} {V : Nat} (b : AlgBuilder R V) (D K w : Nat) : Prop where
  lt : w < b.gates.length
  deg_le : b.wireDeg w ≤ D
  depth_le : b.wireDepth w ≤ K

/-- Monotonicity of `WireBounded` along builder prefixes and relaxed bounds. -/
theorem WireBounded.mono {R : Type} {V : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) {D₁ D₂ K₁ K₂ w : Nat} (hD : D₁ ≤ D₂) (hK : K₁ ≤ K₂)
    (hw : WireBounded b₁ D₁ K₁ w) : WireBounded b₂ D₂ K₂ w :=
  ⟨Nat.lt_of_lt_of_le hw.lt hp.length_le,
   (hp.wireDeg_eq hw.lt).trans_le (hw.deg_le.trans hD),
   (wireDepth_eq_of_isPrefix hp hw.lt).trans_le (hw.depth_le.trans hK)⟩

/-- Adjacent pairwise addition pass for binary-tree summation. -/
def emitPairAddPass {R : Type} {V : Nat} (b : AlgBuilder R V) :
    List Nat → AlgBuilder R V × List Nat
  | [] => (b, [])
  | [w] => (b, [w])
  | w₁ :: w₂ :: rest =>
      let s1 := b.emitAdd w₁ w₂
      let s2 := emitPairAddPass s1.1 rest
      (s2.1, s1.2 :: s2.2)

/-- Iterated binary-tree addition passes (`t` layers). -/
def emitBalSumLoop {R : Type} {V : Nat} :
    Nat → AlgBuilder R V → List Nat → AlgBuilder R V × List Nat
  | 0, b, ws => (b, ws)
  | t + 1, b, ws =>
      let s1 := emitPairAddPass b ws
      emitBalSumLoop t s1.1 s1.2

/-- **Balanced Binary-Tree Summation (`emitBalSum`):**
Sums any list of wires `ws` in `≤ ws.length` gates and depth overhead `≤ Nat.log2 ws.length + 1`. -/
def emitBalSum {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat) :
    AlgBuilder R V × Nat :=
  match ws with
  | [] => (b, 0)
  | _ :: _ =>
      let s := emitBalSumLoop (Nat.log2 ws.length + 1) b ws
      (s.1, s.2.getD 0 0)

private theorem emitPairAddPass_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    (ι : R →+* S) (x : Fin V → S) :
    ∀ (ws : List Nat) (b : AlgBuilder R V) (D K : Nat),
      (∀ w ∈ ws, WireBounded b D K w) →
      let res := emitPairAddPass b ws
      b.IsPrefix res.1 ∧
      res.1.gates.length + res.2.length ≤ b.gates.length + ws.length ∧
      res.2.length = (ws.length + 1) / 2 ∧
      (res.2.map (res.1.evalWire ι x)).sum = (ws.map (b.evalWire ι x)).sum ∧
      (∀ w ∈ res.2, WireBounded res.1 D (K + 1) w)
  | [], b, _, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, rfl, rfl, fun _ h => nomatch h⟩
  | [w], b, D, K, hws => by
      dsimp only [emitPairAddPass, List.length_singleton]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, rfl, rfl, fun u hu => ?_⟩
      rcases List.mem_singleton.mp hu with rfl
      exact (hws u List.mem_cons_self).mono (AlgBuilder.IsPrefix.refl b) (Nat.le_refl D) (Nat.le_succ K)
  | w₁ :: w₂ :: rest, b, D, K, hws => by
      dsimp only [emitPairAddPass]
      have hw1 := hws w₁ List.mem_cons_self
      have hw2 := hws w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha := b.emitAdd_spec w₁ w₂ ι x
      have had := emitAdd_wireDepth b w₁ w₂
      let s1 := b.emitAdd w₁ w₂
      have hs1_bnd : WireBounded s1.1 D (K + 1) s1.2 :=
        ⟨ha.2.2.1,
         ha.2.2.2.2.trans_le (Nat.max_le.mpr ⟨hw1.deg_le, hw2.deg_le⟩),
         had.trans_le (Nat.succ_le_succ (Nat.max_le.mpr ⟨hw1.depth_le, hw2.depth_le⟩))⟩
      have hrest : ∀ u ∈ rest, WireBounded s1.1 D K u := fun u hu =>
        (hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))).mono
          ha.1 (Nat.le_refl D) (Nat.le_refl K)
      have ih := emitPairAddPass_spec ι x rest s1.1 D K hrest
      let s2 := emitPairAddPass s1.1 rest
      refine ⟨ha.1.trans ih.1, ?_, ?_, ?_, ?_⟩
      · have hl1 := ha.2.1; have hl2 := ih.2.1
        dsimp only [s1, s2] at *
        simp only [List.length_cons] at *; omega
      · have hl2 := ih.2.2.1
        dsimp only [s1, s2] at *
        simp only [List.length_cons] at *; omega
      · simp only [List.map_cons, List.sum_cons]
        rw [ih.1.evalWire_eq ha.2.2.1, ha.2.2.2.1, ih.2.2.2.1]
        have hmap : List.map (s1.1.evalWire ι x) rest = List.map (b.evalWire ι x) rest :=
          List.map_congr_left fun u hu =>
            ha.1.evalWire_eq (hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))).lt ι x
        rw [hmap, add_assoc]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact hs1_bnd.mono ih.1 (Nat.le_refl D) (Nat.le_refl _)
        · exact ih.2.2.2.2 u htl

private theorem emitBalSumLoop_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    (ι : R →+* S) (x : Fin V → S) :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat) (D K : Nat),
      1 ≤ ws.length →
      (∀ w ∈ ws, WireBounded b D K w) →
      let res := emitBalSumLoop t b ws
      b.IsPrefix res.1 ∧
      res.1.gates.length + res.2.length ≤ b.gates.length + ws.length ∧
      1 ≤ res.2.length ∧
      (ws.length ≤ 2 ^ t → res.2.length = 1) ∧
      (res.2.map (res.1.evalWire ι x)).sum = (ws.map (b.evalWire ι x)).sum ∧
      (∀ w ∈ res.2, WireBounded res.1 D (K + t) w)
  | 0, b, ws, D, K, hpos, hws => by
      dsimp only [emitBalSumLoop]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, hpos,
       fun hle => by rw [Nat.pow_zero] at hle; omega, rfl,
       fun w hw => (hws w hw).mono (AlgBuilder.IsPrefix.refl b) (Nat.le_refl D) (Nat.le_refl K)⟩
  | t + 1, b, ws, D, K, hpos, hws => by
      dsimp only [emitBalSumLoop]
      have hp := emitPairAddPass_spec ι x ws b D K hws
      let s1 := emitPairAddPass b ws
      have hs1_pos : 1 ≤ s1.2.length := by have := hp.2.2.1; dsimp only [s1] at *; omega
      have ih := emitBalSumLoop_spec ι x t s1.1 s1.2 D (K + 1) hs1_pos hp.2.2.2.2
      refine ⟨hp.1.trans ih.1, ?_, ih.2.2.1, ?_, ih.2.2.2.2.1.trans hp.2.2.2.1, ?_⟩
      · have := hp.2.1; have := ih.2.1; dsimp only [s1] at *; omega
      · intro hle
        apply ih.2.2.2.1
        have hlen := hp.2.2.1
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
        dsimp only [s1] at *; omega
      · intro w hw
        exact (ih.2.2.2.2.2 w hw).mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl D) (by omega)

/-- Specification of `emitBalSum` on any seeded builder. -/
theorem emitBalSum_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (ws : List Nat) (D K : Nat)
    (hws : ∀ w ∈ ws, WireBounded b D K w) (ι : R →+* S) (x : Fin V → S) :
    let res := emitBalSum b ws
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + ws.length ∧
    res.1.evalWire ι x res.2 = (ws.map (b.evalWire ι x)).sum ∧
    WireBounded res.1 D (K + Nat.log2 ws.length + 1) res.2 := by
  cases ws with
  | nil =>
      have hb := hs.base_wires ι x
      have hbd := seeded_base_depths hs
      dsimp only [emitBalSum, List.length_nil]
      refine ⟨AlgBuilder.IsPrefix.refl b, by omega, hb.2.1,
        ⟨by omega, by rw [hb.2.2.2.2.1]; exact Nat.zero_le _,
         by rw [hbd.2.1]; exact Nat.zero_le _⟩⟩
  | cons w₀ tl =>
      dsimp only [emitBalSum]
      let ws := w₀ :: tl
      let steps := Nat.log2 ws.length + 1
      have hpos : 1 ≤ ws.length := by simp [ws]
      have hlt2 : ws.length ≤ 2 ^ steps := Nat.le_of_lt Nat.lt_log2_self
      have hl := emitBalSumLoop_spec ι x steps b ws D K hpos hws
      let s := emitBalSumLoop steps b ws
      have hlen1 : s.2.length = 1 := hl.2.2.2.1 hlt2
      obtain ⟨wOut, hwOut⟩ : ∃ u, s.2 = [u] := by
        cases hlist : s.2 with
        | nil => rw [hlist] at hlen1; cases hlen1
        | cons u rest =>
            have hrl : rest.length = 0 := by rw [hlist, List.length_cons] at hlen1; omega
            rw [List.eq_nil_of_length_eq_zero hrl]; exact ⟨u, rfl⟩
      have hget : s.2.getD 0 0 = wOut := by rw [hwOut]; rfl
      have hsum : s.1.evalWire ι x wOut = (ws.map (b.evalWire ι x)).sum := by
        have hs_eq := hl.2.2.2.2.1
        rw [show (emitBalSumLoop steps b ws).2 = [wOut] from hwOut,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs_eq
        exact hs_eq
      have hwb : WireBounded s.1 D (K + steps) wOut :=
        hl.2.2.2.2.2 wOut (by rw [hwOut]; exact List.mem_cons_self)
      refine ⟨hl.1, ?_, ?_, ?_⟩
      · have h1 := hl.2.1; have h2 := hlen1
        dsimp only [s, steps, ws] at *; omega
      · dsimp only [s, steps, ws] at hget hsum ⊢; rw [hget]; exact hsum
      · dsimp only [s, steps, ws] at hget hwb ⊢
        rw [hget]
        exact hwb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl D) (by omega)

/-- Evaluate a wire matrix `W : Matrix (Fin r) (Fin c) Nat` in `(S, ι)` at `x`. -/
def evalWireMat {R S : Type} [CommRing R] [CommRing S] {V r c : Nat}
    (b : AlgBuilder R V) (ι : R →+* S) (x : Fin V → S)
    (W : Matrix (Fin r) (Fin c) Nat) : Matrix (Fin r) (Fin c) S :=
  Matrix.of fun i j => b.evalWire ι x (W i j)

/-- Entrywise `WireBounded` predicate for a matrix of wires. -/
def MatWireBounded {R : Type} {V r c : Nat} (b : AlgBuilder R V) (D K : Nat)
    (W : Matrix (Fin r) (Fin c) Nat) : Prop :=
  ∀ (i : Fin r) (j : Fin c), WireBounded b D K (W i j)

/-- Monotonicity of `MatWireBounded` along builder prefixes and relaxed bounds. -/
theorem MatWireBounded.mono {R : Type} {V r c : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) {D₁ D₂ K₁ K₂ : Nat} (hD : D₁ ≤ D₂) (hK : K₁ ≤ K₂)
    {W : Matrix (Fin r) (Fin c) Nat} (hW : MatWireBounded b₁ D₁ K₁ W) :
    MatWireBounded b₂ D₂ K₂ W :=
  fun i j => (hW i j).mono hp hD hK

/-- Prefix invariance of `evalWireMat`. -/
theorem evalWireMat_mono {R S : Type} [CommRing R] [CommRing S] {V r c : Nat}
    {b₁ b₂ : AlgBuilder R V} (hp : b₁.IsPrefix b₂) {D K : Nat}
    {W : Matrix (Fin r) (Fin c) Nat} (hW : MatWireBounded b₁ D K W)
    (ι : R →+* S) (x : Fin V → S) :
    evalWireMat b₂ ι x W = evalWireMat b₁ ι x W := by
  ext i j; exact hp.evalWire_eq (hW i j).lt ι x

/-- Identity wire matrix `I_d` using seeded constant wires `1` (diagonal) and `0` (off-diagonal). -/
def idWireMat (d : Nat) : Matrix (Fin d) (Fin d) Nat :=
  Matrix.of fun i j => if i = j then 1 else 0

private theorem idWireMat_spec {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (d D K : Nat) (ι : R →+* S) (x : Fin V → S) :
    evalWireMat b ι x (idWireMat d) = 1 ∧ MatWireBounded b D K (idWireMat d) := by
  have hb := hs.base_wires ι x
  have hbd := seeded_base_depths hs
  refine ⟨?_, fun i j => ?_⟩
  · ext i j
    dsimp only [evalWireMat, idWireMat, Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = j
    · rw [ite_pos h, ite_pos h, hb.2.2.1]
    · rw [ite_neg h, ite_neg h, hb.2.1]
  · dsimp only [idWireMat, Matrix.of_apply]
    by_cases h : i = j
    · rw [ite_pos h]
      exact ⟨by omega, by rw [hb.2.2.2.2.2.1]; exact Nat.zero_le _,
        by rw [hbd.2.2.1]; exact Nat.zero_le _⟩
    · rw [ite_neg h]
      exact ⟨by omega, by rw [hb.2.2.2.2.1]; exact Nat.zero_le _,
        by rw [hbd.2.1]; exact Nat.zero_le _⟩

/-- Sequentially emit a `Fin k`-indexed family of outputs on an `AlgBuilder`. -/
def emitFinFun {R : Type} {V : Nat} {β : Type} :
    (k : Nat) → (AlgBuilder R V → Fin k → AlgBuilder R V × β) → AlgBuilder R V →
    AlgBuilder R V × (Fin k → β)
  | 0, _, b => (b, fun i => i.elim0)
  | k + 1, f, b =>
      let s0 := f b 0
      let sRest := emitFinFun k (fun b' j => f b' j.succ) s0.1
      (sRest.1, Fin.cases s0.2 sRest.2)

private theorem emitFinFun_spec {R : Type} [CommRing R] {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β)
      (Q : AlgBuilder R V → Fin k → β → Prop)
      (_hQ_mono : ∀ {b₁ b₂} (i : Fin k) (y : β), Q b₁ i y → b₁.IsPrefix b₂ → Q b₂ i y)
      (G : Nat) {b : AlgBuilder R V} (_hs : b.Seeded)
      (_hf : ∀ {b' : AlgBuilder R V} (i : Fin k), b.IsPrefix b' → b'.Seeded →
        b'.IsPrefix (f b' i).1 ∧ (f b' i).1.gates.length ≤ b'.gates.length + G ∧
        Q (f b' i).1 i (f b' i).2),
      let res := emitFinFun k f b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + k * G ∧
      (∀ i : Fin k, Q res.1 i (res.2 i))
  | 0, _, _, _, _, b, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp only [emitFinFun]; omega, fun i => i.elim0⟩
  | k + 1, f, Q, hQ_mono, G, b, hs, hf => by
      dsimp only [emitFinFun]
      have h0 := hf 0 (AlgBuilder.IsPrefix.refl b) hs
      let s0 := f b 0
      have ih := emitFinFun_spec k (fun b' j => f b' j.succ) (fun b' j y => Q b' j.succ y)
        (fun j y hq hp => hQ_mono j.succ y hq hp) G (hs.mono h0.1)
        (fun j hpb' hs' => hf j.succ (h0.1.trans hpb') hs')
      refine ⟨h0.1.trans ih.1, ?_, fun i => ?_⟩
      · have hl0 := h0.2.1; have hli := ih.2.1
        have hm : (k + 1) * G = G + k * G := by rw [Nat.succ_mul, Nat.add_comm]
        dsimp only [s0] at *; rw [hm]; omega
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hQ_mono 0 s0.2 h0.2.2 ih.1
        · exact ih.2.2 j

/-- Emit an `(r × c)` wire matrix entry-by-entry via `emitFinFun`. -/
def emitMatFromFn {R : Type} {V : Nat} (r c : Nat)
    (f : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat) (b : AlgBuilder R V) :
    AlgBuilder R V × Matrix (Fin r) (Fin c) Nat :=
  let s := emitFinFun r (fun b₁ i => emitFinFun c (fun b₂ j => f b₂ i j) b₁) b
  (s.1, Matrix.of s.2)

private theorem emitMatFromFn_spec {R : Type} [CommRing R] {V r c : Nat}
    (f : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat)
    (Q : AlgBuilder R V → Fin r → Fin c → Nat → Prop)
    (hQ_mono : ∀ {b₁ b₂} (i : Fin r) (j : Fin c) (w : Nat),
      Q b₁ i j w → b₁.IsPrefix b₂ → Q b₂ i j w)
    (G : Nat) {b : AlgBuilder R V} (hs : b.Seeded)
    (hf : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c), b.IsPrefix b' → b'.Seeded →
      b'.IsPrefix (f b' i j).1 ∧ (f b' i j).1.gates.length ≤ b'.gates.length + G ∧
      Q (f b' i j).1 i j (f b' i j).2) :
    let res := emitMatFromFn r c f b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + r * c * G ∧
    (∀ (i : Fin r) (j : Fin c), Q res.1 i j (res.2 i j)) := by
  dsimp only [emitMatFromFn]
  have houter := emitFinFun_spec r (fun b₁ i => emitFinFun c (fun b₂ j => f b₂ i j) b₁)
    (fun b' i row => ∀ j : Fin c, Q b' i j (row j))
    (fun i row hq hp j => hQ_mono i j (row j) (hq j) hp)
    (c * G) hs
    (fun i hpi hsi => emitFinFun_spec c (fun b₂ j => f b₂ i j) (fun b' j w => Q b' i j w)
      (fun j w hq hp => hQ_mono i j w hq hp) G hsi (fun j hpj hsj => hf i j (hpi.trans hpj) hsj))
  refine ⟨houter.1, ?_, fun i j => houter.2.2 i j⟩
  rw [Nat.mul_assoc]; exact houter.2.1

/-- Emit dot product `∑ l : Fin m, A i l * B l j` in `≤ 2 * m` gates and depth `+ log₂ m + 2`. -/
def emitDotProd {R : Type} {V r m c : Nat}
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat)
    (i : Fin r) (j : Fin c) (b : AlgBuilder R V) : AlgBuilder R V × Nat :=
  let sP := emitFinFun m (fun b' l => b'.emitMul (A i l) (B l j)) b
  emitBalSum sP.1 ((List.finRange m).map sP.2)

/-- **Parallel `O(log m)`-Depth Matrix Multiplication (`emitMatMul`):**
Multiplies `(r × m)` and `(m × c)` wire matrices in `≤ 2 * r * c * m` gates and depth increase
`≤ Nat.log2 m + 2`. -/
def emitMatMul {R : Type} {V r m c : Nat} (b : AlgBuilder R V)
    (A : Matrix (Fin r) (Fin m) Nat) (B : Matrix (Fin m) (Fin c) Nat) :
    AlgBuilder R V × Matrix (Fin r) (Fin c) Nat :=
  emitMatFromFn r c (fun b' i j => emitDotProd A B i j b') b

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h)
    exact (Nat.le_log2 hb).mpr (le_trans (Nat.log2_self_le ha) h)

private theorem pow_log2_succ_le_two_mul {n : Nat} (hn : 1 ≤ n) :
    n < 2 ^ (Nat.log2 n + 1) ∧ 2 ^ (Nat.log2 n + 1) ≤ 2 * n := by
  refine ⟨Nat.lt_log2_self, ?_⟩
  have hle := Nat.log2_self_le (by omega : n ≠ 0)
  rw [Nat.pow_succ]
  omega

private theorem list_finRange_map_sum {S : Type} [AddCommMonoid S] {m : Nat} (f : Fin m → S) :
    ((List.finRange m).map f).sum = ∑ l : Fin m, f l := by
  have hfin : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext l; simp
  rw [← hfin, ← List.sum_toFinset _ (List.nodup_finRange m)]

private theorem list_range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc, ← ih]

private theorem map_getD_of_lt {α β : Type} (f : α → β) (xs : List α) (k : Nat)
    (hk : k < xs.length) (d : α) :
    f (xs.getD k d) = (xs.map f).getD k (f d) := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk)

private theorem list_range_map_getD {α : Type} (g : Nat → α) (N k : Nat) (hk : k < N) (z : α) :
    ((List.range N).map g).getD k z = g k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

/-- Specification of `emitMatMul`. -/
theorem emitMatMul_spec {R S : Type} [CommRing R] [CommRing S] {V r m c : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded)
    {DA DB KA KB : Nat} {A : Matrix (Fin r) (Fin m) Nat} {B : Matrix (Fin m) (Fin c) Nat}
    (hA : MatWireBounded b DA KA A) (hB : MatWireBounded b DB KB B)
    (ι : R →+* S) (x : Fin V → S) :
    let res := emitMatMul b A B
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * r * c * m ∧
    evalWireMat res.1 ι x res.2 = evalWireMat b ι x A * evalWireMat b ι x B ∧
    MatWireBounded res.1 (DA + DB) (max KA KB + Nat.log2 m + 2) res.2 := by
  let K0 := max KA KB
  have hcell : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c),
      b.IsPrefix b' → b'.Seeded →
      let out := emitDotProd A B i j b'
      b'.IsPrefix out.1 ∧
      out.1.gates.length ≤ b'.gates.length + 2 * m ∧
      out.1.evalWire ι x out.2 = (evalWireMat b ι x A * evalWireMat b ι x B) i j ∧
      WireBounded out.1 (DA + DB) (K0 + Nat.log2 m + 2) out.2 := by
    intro b' i j hpb hs'
    dsimp only [emitDotProd]
    have hp := emitFinFun_spec m (fun b₁ l => b₁.emitMul (A i l) (B l j))
      (fun b₂ l w =>
        b₂.evalWire ι x w = b.evalWire ι x (A i l) * b.evalWire ι x (B l j) ∧
        WireBounded b₂ (DA + DB) (K0 + 1) w)
      (fun l w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
        hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
      1 hs'
      (fun {b₁} l hpb1 _ => by
        have hpb_all := hpb.trans hpb1
        have hAi := (hA i l).mono hpb_all (Nat.le_refl _) (Nat.le_max_left KA KB)
        have hBj := (hB l j).mono hpb_all (Nat.le_refl _) (Nat.le_max_right KA KB)
        have hm := b₁.emitMul_spec (A i l) (B l j) ι x
        have hmd := emitMul_wireDepth b₁ (A i l) (B l j)
        refine ⟨hm.1, by have := hm.2.1; omega, ?_, ?_⟩
        · rw [hm.2.2.2.1, hpb_all.evalWire_eq (hA i l).lt ι x,
            hpb_all.evalWire_eq (hB l j).lt ι x]
        · exact ⟨hm.2.2.1,
            hm.2.2.2.2.trans_le (Nat.add_le_add hAi.deg_le hBj.deg_le),
            hmd.trans_le (Nat.succ_le_succ (Nat.max_le.mpr ⟨hAi.depth_le, hBj.depth_le⟩))⟩)
    let sP := emitFinFun m (fun b₁ l => b₁.emitMul (A i l) (B l j)) b'
    let ws := (List.finRange m).map sP.2
    have hws_bnd : ∀ w ∈ ws, WireBounded sP.1 (DA + DB) (K0 + 1) w := by
      intro w hw
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
      exact (hp.2.2 l).2
    have hsum := emitBalSum_spec (hs'.mono hp.1) ws (DA + DB) (K0 + 1) hws_bnd ι x
    have hlen_ws : ws.length = m := by simp [ws]
    refine ⟨hp.1.trans hsum.1, ?_, ?_, ?_⟩
    · have hl1 := hp.2.1; have hl2 := hsum.2.1; have hlw := hlen_ws
      dsimp only [sP, ws] at *; omega
    · rw [hsum.2.2.1]
      dsimp only [ws]
      rw [List.map_map]
      have hcongr : (List.finRange m).map ((sP.1.evalWire ι x) ∘ sP.2) =
          (List.finRange m).map (fun l => b.evalWire ι x (A i l) * b.evalWire ι x (B l j)) :=
        List.map_congr_left fun l _ => (hp.2.2 l).1
      rw [hcongr, list_finRange_map_sum]
      simp only [Matrix.mul_apply, evalWireMat, Matrix.of_apply]
    · have hwb := hsum.2.2.2
      rw [hlen_ws] at hwb
      exact hwb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) (by omega)
  have hm := emitMatFromFn_spec (fun b' i j => emitDotProd A B i j b')
    (fun b₂ i j w =>
      b₂.evalWire ι x w = (evalWireMat b ι x A * evalWireMat b ι x B) i j ∧
      WireBounded b₂ (DA + DB) (K0 + Nat.log2 m + 2) w)
    (fun i j w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    (2 * m) hs
    (fun i j hpb hs' => by
      have hc := hcell i j hpb hs'
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩)
  refine ⟨hm.1, ?_, ?_, fun i j => (hm.2.2 i j).2⟩
  · have hl := hm.2.1
    have harith : r * c * (2 * m) = 2 * r * c * m := by ring
    dsimp only [emitMatMul]
    rw [harith] at hl; exact hl
  · ext i j
    exact (hm.2.2 i j).1

/-- Left-multiply a list of `(m × m)` wire matrices by a fixed wire matrix `P` in parallel depth. -/
def emitLeftMulList {R : Type} {V m : Nat} (b : AlgBuilder R V)
    (P : Matrix (Fin m) (Fin m) Nat) :
    List (Matrix (Fin m) (Fin m) Nat) → AlgBuilder R V × List (Matrix (Fin m) (Fin m) Nat)
  | [] => (b, [])
  | Q :: qs =>
      let s1 := emitMatMul b P Q
      let s2 := emitLeftMulList s1.1 P qs
      (s2.1, s1.2 :: s2.2)

private theorem emitLeftMulList_spec {R S : Type} [CommRing R] [CommRing S] {V m : Nat}
    (ι : R →+* S) (x : Fin V → S) (P : Matrix (Fin m) (Fin m) Nat) :
    ∀ (qs : List (Matrix (Fin m) (Fin m) Nat)) {b : AlgBuilder R V} (_hs : b.Seeded)
      {DP DQ K : Nat} (_hP : MatWireBounded b DP K P)
      (_hqs : ∀ Q ∈ qs, MatWireBounded b DQ K Q),
      let res := emitLeftMulList b P qs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + qs.length * (2 * m * m * m) ∧
      res.2.length = qs.length ∧
      res.2.map (evalWireMat res.1 ι x) =
        qs.map (fun Q => evalWireMat b ι x P * evalWireMat b ι x Q) ∧
      (∀ M ∈ res.2, MatWireBounded res.1 (DP + DQ) (K + Nat.log2 m + 2) M)
  | [], b, _, _, _, _, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b,
       by dsimp only [emitLeftMulList, List.length_nil, Nat.zero_mul]; omega,
       rfl, rfl, fun _ h => nomatch h⟩
  | Q :: qs, b, hs, DP, DQ, K, hP, hqs => by
      dsimp only [emitLeftMulList]
      have hQ := hqs Q List.mem_cons_self
      have hm1 := emitMatMul_spec hs hP hQ ι x
      let s1 := emitMatMul b P Q
      have hP1 : MatWireBounded s1.1 DP K P := hP.mono hm1.1 (Nat.le_refl _) (Nat.le_refl _)
      have hqs1 : ∀ Q' ∈ qs, MatWireBounded s1.1 DQ K Q' := fun Q' hQ' =>
        (hqs Q' (List.mem_cons_of_mem _ hQ')).mono hm1.1 (Nat.le_refl _) (Nat.le_refl _)
      have ih := emitLeftMulList_spec ι x P qs (hs.mono hm1.1) hP1 hqs1
      let s2 := emitLeftMulList s1.1 P qs
      have hs1_bnd : MatWireBounded s1.1 (DP + DQ) (K + Nat.log2 m + 2) s1.2 := by
        have hbnd := hm1.2.2.2
        rw [Nat.max_self] at hbnd
        exact hbnd
      refine ⟨hm1.1.trans ih.1, ?_, ?_, ?_, ?_⟩
      · have hl1 := hm1.2.1; have hl2 := ih.2.1
        dsimp only [s1, s2] at *
        simp only [List.length_cons, Nat.succ_mul] at *
        omega
      · simp only [List.length_cons]; exact congrArg Nat.succ ih.2.2.1
      · simp only [List.map_cons]
        rw [evalWireMat_mono ih.1 hs1_bnd, hm1.2.2.1, ih.2.2.2.1]
        congr 1
        refine List.map_congr_left fun Q' hQ' => ?_
        rw [evalWireMat_mono hm1.1 hP,
          evalWireMat_mono hm1.1 (hqs Q' (List.mem_cons_of_mem _ hQ'))]
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | htl
        · exact hs1_bnd.mono ih.1 (Nat.le_refl _) (Nat.le_refl _)
        · exact ih.2.2.2.2 M htl

/-- Parallel repeated-squaring power table emitting `(M^(2^L), [I, M, …, M^(2^L - 1)])`. -/
def emitMatPowTable {R : Type} {V m : Nat} :
    Nat → AlgBuilder R V → Matrix (Fin m) (Fin m) Nat →
    AlgBuilder R V × (Matrix (Fin m) (Fin m) Nat × List (Matrix (Fin m) (Fin m) Nat))
  | 0, b, M => (b, (M, [idWireMat m]))
  | L + 1, b, M =>
      let s0 := emitMatPowTable L b M
      let P := s0.2.1
      let tbl := s0.2.2
      let sSq := emitMatMul s0.1 P P
      let sHi := emitLeftMulList sSq.1 P tbl
      (sHi.1, (sSq.2, tbl ++ sHi.2))

private theorem emitMatPowTable_spec {R S : Type} [CommRing R] [CommRing S] {V m : Nat}
    (ι : R →+* S) (x : Fin V → S) (M : Matrix (Fin m) (Fin m) Nat) :
    ∀ (L : Nat) {b : AlgBuilder R V} (_hs : b.Seeded) {D K : Nat}
      (_hM : MatWireBounded b D K M),
      let res := emitMatPowTable L b M
      let step := Nat.log2 m + 2
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 2 * (2 ^ L - 1) * (2 * m * m * m) ∧
      res.2.2.length = 2 ^ L ∧
      evalWireMat res.1 ι x res.2.1 = (evalWireMat b ι x M) ^ (2 ^ L) ∧
      res.2.2.map (evalWireMat res.1 ι x) =
        (List.range (2 ^ L)).map (fun k => (evalWireMat b ι x M) ^ k) ∧
      MatWireBounded res.1 (2 ^ L * D) (K + L * step) res.2.1 ∧
      (∀ Q ∈ res.2.2, MatWireBounded res.1 (2 ^ L * D) (K + L * step) Q)
  | 0, b, hs, D, K, hM => by
      dsimp only [emitMatPowTable]
      have hid := idWireMat_spec hs m (2 ^ 0 * D) (K + 0 * (Nat.log2 m + 2)) ι x
      refine ⟨AlgBuilder.IsPrefix.refl b, by simp, rfl, by simp, ?_, ?_, ?_⟩
      · simp [hid.1]
      · simpa using hM
      · intro Q hQ
        rcases List.mem_singleton.mp hQ with rfl
        exact hid.2
  | L + 1, b, hs, D, K, hM => by
      dsimp only [emitMatPowTable]
      let step := Nat.log2 m + 2
      let G := 2 * m * m * m
      have ih := emitMatPowTable_spec ι x M L hs hM
      let s0 := emitMatPowTable L b M
      let P := s0.2.1
      let tbl := s0.2.2
      have hs0 : s0.1.Seeded := hs.mono ih.1
      have hP0 : MatWireBounded s0.1 (2 ^ L * D) (K + L * step) P := ih.2.2.2.2.2.1
      have htbl0 : ∀ Q ∈ tbl, MatWireBounded s0.1 (2 ^ L * D) (K + L * step) Q := ih.2.2.2.2.2.2
      have hSq := emitMatMul_spec hs0 hP0 hP0 ι x
      let sSq := emitMatMul s0.1 P P
      have hsSq : sSq.1.Seeded := hs0.mono hSq.1
      have hP_sq : MatWireBounded sSq.1 (2 ^ L * D) (K + L * step) P :=
        hP0.mono hSq.1 (Nat.le_refl _) (Nat.le_refl _)
      have htbl_sq : ∀ Q ∈ tbl, MatWireBounded sSq.1 (2 ^ L * D) (K + L * step) Q := fun Q hQ =>
        (htbl0 Q hQ).mono hSq.1 (Nat.le_refl _) (Nat.le_refl _)
      have hHi := emitLeftMulList_spec ι x P tbl hsSq hP_sq htbl_sq
      let sHi := emitLeftMulList sSq.1 P tbl
      have hdeg_add : 2 ^ L * D + 2 ^ L * D = 2 ^ (L + 1) * D := by
        rw [Nat.pow_succ]; ring
      have hdep_add : K + L * step + step = K + (L + 1) * step := by
        rw [Nat.succ_mul, Nat.add_assoc]
      have hSq_bnd : MatWireBounded sSq.1 (2 ^ (L + 1) * D) (K + (L + 1) * step) sSq.2 := by
        have hb := hSq.2.2.2
        rw [Nat.max_self, hdeg_add] at hb
        exact hb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) (by dsimp only [step] at *; omega)
      refine ⟨ih.1.trans (hSq.1.trans hHi.1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hl0 := ih.2.1; have hl1 := hSq.2.1; have hl2 := hHi.2.1
        have htl := ih.2.2.1
        have hp2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        dsimp only [s0, sSq, sHi, P, tbl] at *
        rw [htl] at hl2
        change sHi.1.gates.length ≤ b.gates.length + 2 * (2 ^ (L + 1) - 1) * G
        change s0.1.gates.length ≤ b.gates.length + 2 * (2 ^ L - 1) * G at hl0
        change sSq.1.gates.length ≤ s0.1.gates.length + G at hl1
        change sHi.1.gates.length ≤ sSq.1.gates.length + 2 ^ L * G at hl2
        have hcoef : 2 * (2 ^ L - 1) + 1 + 2 ^ L ≤ 2 * (2 ^ (L + 1) - 1) := by omega
        calc sHi.1.gates.length
            ≤ b.gates.length + (2 * (2 ^ L - 1) * G + G + 2 ^ L * G) := by omega
          _ = b.gates.length + (2 * (2 ^ L - 1) + 1 + 2 ^ L) * G := by ring
          _ ≤ b.gates.length + 2 * (2 ^ (L + 1) - 1) * G :=
              Nat.add_le_add_left (Nat.mul_le_mul_right G hcoef) _
      · rw [List.length_append, hHi.2.2.1, ih.2.2.1, Nat.pow_succ]; omega
      · rw [evalWireMat_mono hHi.1 hSq_bnd, hSq.2.2.1, ih.2.2.2.1, ← pow_add]
        congr 1; rw [Nat.pow_succ]; omega
      · rw [List.map_append]
        have hlo : tbl.map (evalWireMat sHi.1 ι x) = tbl.map (evalWireMat s0.1 ι x) :=
          List.map_congr_left fun Q hQ =>
            evalWireMat_mono (hSq.1.trans hHi.1) (htbl0 Q hQ) ι x
        have hhi : sHi.2.map (evalWireMat sHi.1 ι x) =
            (List.range (2 ^ L)).map (fun k => (evalWireMat b ι x M) ^ (2 ^ L + k)) := by
          rw [hHi.2.2.2.1]
          have hP_eq : evalWireMat sSq.1 ι x P = (evalWireMat b ι x M) ^ (2 ^ L) :=
            (evalWireMat_mono hSq.1 hP0 ι x).trans ih.2.2.2.1
          have hmap_tbl : tbl.map (fun Q => evalWireMat sSq.1 ι x P * evalWireMat sSq.1 ι x Q) =
              (tbl.map (evalWireMat s0.1 ι x)).map (fun A => (evalWireMat b ι x M) ^ (2 ^ L) * A) := by
            rw [List.map_map]
            refine List.map_congr_left fun Q hQ => ?_
            dsimp only [Function.comp_def]
            rw [hP_eq, evalWireMat_mono hSq.1 (htbl0 Q hQ) ι x]
          rw [hmap_tbl, ih.2.2.2.2.1, List.map_map]
          refine List.map_congr_left fun k _ => ?_
          dsimp only [Function.comp_def]
          rw [← pow_add]
        have hp2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
        rw [hlo, ih.2.2.2.2.1, hhi, hp2, list_range_add, List.map_append, List.map_map]; rfl
      · exact hSq_bnd.mono hHi.1 (Nat.le_refl _) (Nat.le_refl _)
      · intro Q hQ
        rcases List.mem_append.mp hQ with hlo | hhi
        · exact (htbl0 Q hlo).mono (hSq.1.trans hHi.1)
            (by rw [Nat.pow_succ]; nlinarith [Nat.one_le_two_pow (n := L)])
            (by dsimp only [step] at *; omega)
        · have hb := hHi.2.2.2.2 Q hhi
          rw [hdeg_add] at hb
          exact hb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _)
            (by dsimp only [step] at *; omega)

/-- **Parallel Repeated-Squaring Matrix Power Family (`emitMatPows`):**
Emits wire matrices for all powers `M^0, M^1, …, M^d` simultaneously in `≤ 8 * (d + 1) * m^3`
gates and circuit depth increase `≤ (Nat.log2 (d + 1) + 1) * (Nat.log2 m + 2)`. -/
def emitMatPows {R : Type} {V m : Nat} (b : AlgBuilder R V) (d : Nat)
    (M : Matrix (Fin m) (Fin m) Nat) :
    AlgBuilder R V × (Fin (d + 1) → Matrix (Fin m) (Fin m) Nat) :=
  let L := Nat.log2 (d + 1) + 1
  let s := emitMatPowTable L b M
  (s.1, fun k => s.2.2.getD k.val (idWireMat m))

/-- Specification of `emitMatPows`. -/
theorem emitMatPows_spec {R S : Type} [CommRing R] [CommRing S] {V m : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (d : Nat)
    {D K : Nat} {M : Matrix (Fin m) (Fin m) Nat} (hM : MatWireBounded b D K M)
    (ι : R →+* S) (x : Fin V → S) :
    let res := emitMatPows b d M
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 8 * (d + 1) * m * m * m ∧
    (∀ k : Fin (d + 1), evalWireMat res.1 ι x (res.2 k) = (evalWireMat b ι x M) ^ k.val) ∧
    (∀ k : Fin (d + 1),
      MatWireBounded res.1 (2 * (d + 1) * D)
        (K + (Nat.log2 (d + 1) + 1) * (Nat.log2 m + 2)) (res.2 k)) := by
  dsimp only [emitMatPows]
  let L := Nat.log2 (d + 1) + 1
  have hlog := pow_log2_succ_le_two_mul (by omega : 1 ≤ d + 1)
  have ht := emitMatPowTable_spec ι x M L hs hM
  let s := emitMatPowTable L b M
  refine ⟨ht.1, ?_, fun k => ?_, fun k => ?_⟩
  · have hl := ht.2.1
    have h2L : 2 ^ L ≤ 2 * (d + 1) := hlog.2
    have hcoef : 2 * (2 ^ L - 1) * (2 * m * m * m) ≤ 8 * (d + 1) * m * m * m := by
      calc 2 * (2 ^ L - 1) * (2 * m * m * m)
          ≤ 2 * (2 * (d + 1)) * (2 * m * m * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le _ _) h2L))
        _ = 8 * (d + 1) * m * m * m := by ring
    dsimp only [s, L] at *; omega
  · have hk_lt : k.val < 2 ^ L := Nat.lt_trans k.isLt hlog.1
    have hlen : k.val < s.2.2.length := by rw [ht.2.2.1]; exact hk_lt
    rw [map_getD_of_lt (evalWireMat s.1 ι x) s.2.2 k.val hlen (idWireMat m),
      ht.2.2.2.2.1, list_range_map_getD _ (2 ^ L) k.val hk_lt]
  · have hk_lt : k.val < s.2.2.length := by rw [ht.2.2.1]; exact Nat.lt_trans k.isLt hlog.1
    have hmem : ∀ {α : Type} (xs : List α) (idx : Nat), idx < xs.length → ∀ d₀ : α,
        xs.getD idx d₀ ∈ xs := by
      intro α xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x xs ih =>
          intro idx h d₀
          cases idx with
          | zero => exact List.mem_cons_self
          | succ idx => exact List.mem_cons_of_mem _ (ih idx (Nat.lt_of_succ_lt_succ h) d₀)
    exact (ht.2.2.2.2.2.2 _ (hmem s.2.2 k.val hk_lt (idWireMat m))).mono
      (AlgBuilder.IsPrefix.refl _) (Nat.mul_le_mul_right D hlog.2) (Nat.le_refl _)

/-- Adjacent pairwise matrix-multiplication pass for binary-tree matrix products. -/
def emitPairMatMulPass {R : Type} {V d : Nat} (b : AlgBuilder R V) :
    List (Matrix (Fin d) (Fin d) Nat) → AlgBuilder R V × List (Matrix (Fin d) (Fin d) Nat)
  | [] => (b, [])
  | [M] => (b, [M])
  | M₁ :: M₂ :: rest =>
      let s1 := emitMatMul b M₁ M₂
      let s2 := emitPairMatMulPass s1.1 rest
      (s2.1, s1.2 :: s2.2)

private theorem emitPairMatMulPass_spec {R S : Type} [CommRing R] [CommRing S] {V d : Nat}
    (ι : R →+* S) (x : Fin V → S) :
    ∀ (mats : List (Matrix (Fin d) (Fin d) Nat)) {b : AlgBuilder R V} (_hs : b.Seeded)
      (D K : Nat) (_hmats : ∀ M ∈ mats, MatWireBounded b D K M),
      let res := emitPairMatMulPass b mats
      b.IsPrefix res.1 ∧
      res.1.gates.length + 2 * d * d * d * res.2.length ≤
        b.gates.length + 2 * d * d * d * mats.length ∧
      res.2.length = (mats.length + 1) / 2 ∧
      (res.2.map (evalWireMat res.1 ι x)).prod = (mats.map (evalWireMat b ι x)).prod ∧
      (∀ M ∈ res.2, MatWireBounded res.1 (2 * D) (K + Nat.log2 d + 2) M)
  | [], b, _, _, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _,
       by simp [emitPairMatMulPass], rfl, fun _ h => nomatch h⟩
  | [M], b, _, D, K, hmats => by
      dsimp only [emitPairMatMulPass, List.length_singleton]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, rfl, rfl, fun Q hQ => ?_⟩
      rcases List.mem_singleton.mp hQ with rfl
      exact (hmats Q List.mem_cons_self).mono (AlgBuilder.IsPrefix.refl b) (by omega) (by omega)
  | M₁ :: M₂ :: rest, b, hs, D, K, hmats => by
      dsimp only [emitPairMatMulPass]
      let G := 2 * d * d * d
      have hM1 := hmats M₁ List.mem_cons_self
      have hM2 := hmats M₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm1 := emitMatMul_spec hs hM1 hM2 ι x
      let s1 := emitMatMul b M₁ M₂
      have hs1_bnd : MatWireBounded s1.1 (2 * D) (K + Nat.log2 d + 2) s1.2 := by
        have hb := hm1.2.2.2
        rw [Nat.max_self, show D + D = 2 * D by omega] at hb
        exact hb
      have hrest : ∀ Q ∈ rest, MatWireBounded s1.1 D K Q := fun Q hQ =>
        (hmats Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ))).mono
          hm1.1 (Nat.le_refl _) (Nat.le_refl _)
      have ih := emitPairMatMulPass_spec ι x rest (hs.mono hm1.1) D K hrest
      let s2 := emitPairMatMulPass s1.1 rest
      refine ⟨hm1.1.trans ih.1, ?_, ?_, ?_, ?_⟩
      · have hl1 := hm1.2.1; have hl2 := ih.2.1
        dsimp only [s1, s2] at *
        simp only [List.length_cons] at *
        change s2.1.gates.length + G * (s2.2.length + 1) ≤
          b.gates.length + G * (rest.length + 1 + 1)
        change s1.1.gates.length ≤ b.gates.length + G at hl1
        change s2.1.gates.length + G * s2.2.length ≤ s1.1.gates.length + G * rest.length at hl2
        have hmul1 : G * (s2.2.length + 1) = G * s2.2.length + G := by ring
        have hmul2 : G * (rest.length + 1 + 1) = G * rest.length + G + G := by ring
        omega
      · have hl2 := ih.2.2.1
        dsimp only [s1, s2] at *
        simp only [List.length_cons] at *; omega
      · simp only [List.map_cons, List.prod_cons]
        rw [evalWireMat_mono ih.1 hs1_bnd, hm1.2.2.1, ih.2.2.2.1]
        have hmap : rest.map (evalWireMat s1.1 ι x) = rest.map (evalWireMat b ι x) :=
          List.map_congr_left fun Q hQ =>
            evalWireMat_mono hm1.1
              (hmats Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hQ))) ι x
        rw [hmap, _root_.mul_assoc]
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | htl
        · exact hs1_bnd.mono ih.1 (Nat.le_refl _) (Nat.le_refl _)
        · exact ih.2.2.2.2 Q htl

/-- Iterated binary-tree matrix-multiplication passes (`t` layers). -/
def emitBalMatProdLoop {R : Type} {V d : Nat} :
    Nat → AlgBuilder R V → List (Matrix (Fin d) (Fin d) Nat) →
    AlgBuilder R V × List (Matrix (Fin d) (Fin d) Nat)
  | 0, b, mats => (b, mats)
  | t + 1, b, mats =>
      let s1 := emitPairMatMulPass b mats
      emitBalMatProdLoop t s1.1 s1.2

private theorem emitBalMatProdLoop_spec {R S : Type} [CommRing R] [CommRing S] {V d : Nat}
    (ι : R →+* S) (x : Fin V → S) :
    ∀ (t : Nat) {b : AlgBuilder R V} (_hs : b.Seeded)
      (mats : List (Matrix (Fin d) (Fin d) Nat)) (D K : Nat),
      1 ≤ mats.length →
      (∀ M ∈ mats, MatWireBounded b D K M) →
      let res := emitBalMatProdLoop t b mats
      b.IsPrefix res.1 ∧
      res.1.gates.length + 2 * d * d * d * res.2.length ≤
        b.gates.length + 2 * d * d * d * mats.length ∧
      1 ≤ res.2.length ∧
      (mats.length ≤ 2 ^ t → res.2.length = 1) ∧
      (res.2.map (evalWireMat res.1 ι x)).prod = (mats.map (evalWireMat b ι x)).prod ∧
      (∀ M ∈ res.2, MatWireBounded res.1 (2 ^ t * D) (K + t * (Nat.log2 d + 2)) M)
  | 0, b, _, mats, D, K, hpos, hmats => by
      dsimp only [emitBalMatProdLoop]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, hpos,
        fun hle => by rw [Nat.pow_zero] at hle; omega, rfl, fun M hM => ?_⟩
      exact (hmats M hM).mono (AlgBuilder.IsPrefix.refl b) (by simp) (by simp)
  | t + 1, b, hs, mats, D, K, hpos, hmats => by
      dsimp only [emitBalMatProdLoop]
      have hp := emitPairMatMulPass_spec ι x mats hs D K hmats
      let s1 := emitPairMatMulPass b mats
      have hs1_pos : 1 ≤ s1.2.length := by have := hp.2.2.1; dsimp only [s1] at *; omega
      have ih := emitBalMatProdLoop_spec ι x t (hs.mono hp.1) s1.2 (2 * D)
        (K + Nat.log2 d + 2) hs1_pos hp.2.2.2.2
      refine ⟨hp.1.trans ih.1, ?_, ih.2.2.1, ?_, ih.2.2.2.2.1.trans hp.2.2.2.1, ?_⟩
      · have h1 := hp.2.1; have h2 := ih.2.1; dsimp only [s1] at *; omega
      · intro hle
        apply ih.2.2.2.1
        have hlen := hp.2.2.1
        have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
        dsimp only [s1] at *; omega
      · intro M hM
        have hb := ih.2.2.2.2.2 M hM
        have hdeg : 2 ^ t * (2 * D) = 2 ^ (t + 1) * D := by rw [Nat.pow_succ]; ring
        have hdep : K + Nat.log2 d + 2 + t * (Nat.log2 d + 2) =
            K + (t + 1) * (Nat.log2 d + 2) := by rw [Nat.succ_mul]; omega
        exact hb.mono (AlgBuilder.IsPrefix.refl _) (by omega) (by omega)

/-- **Balanced Binary-Tree Square Matrix Product (`emitBalMatProd`):**
Multiplies a list `mats` of `(d × d)` wire matrices in `≤ 2 * d^3 * mats.length` gates and
circuit depth increase `≤ (Nat.log2 mats.length + 1) * (Nat.log2 d + 2)`. -/
def emitBalMatProd {R : Type} {V d : Nat} (b : AlgBuilder R V)
    (mats : List (Matrix (Fin d) (Fin d) Nat)) :
    AlgBuilder R V × Matrix (Fin d) (Fin d) Nat :=
  match mats with
  | [] => (b, idWireMat d)
  | _ :: _ =>
      let s := emitBalMatProdLoop (Nat.log2 mats.length + 1) b mats
      (s.1, s.2.getD 0 (idWireMat d))

/-- Specification of `emitBalMatProd`. -/
theorem emitBalMatProd_spec {R S : Type} [CommRing R] [CommRing S] {V d : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (mats : List (Matrix (Fin d) (Fin d) Nat)) (D K : Nat)
    (hmats : ∀ M ∈ mats, MatWireBounded b D K M) (ι : R →+* S) (x : Fin V → S) :
    let res := emitBalMatProd b mats
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * d * d * d * mats.length ∧
    evalWireMat res.1 ι x res.2 = (mats.map (evalWireMat b ι x)).prod ∧
    MatWireBounded res.1 (2 * (mats.length + 1) * D)
      (K + (Nat.log2 mats.length + 1) * (Nat.log2 d + 2)) res.2 := by
  cases mats with
  | nil =>
      dsimp only [emitBalMatProd, List.length_nil, List.map_nil, List.prod_nil]
      have hid := idWireMat_spec hs d (2 * (0 + 1) * D)
        (K + (Nat.log2 0 + 1) * (Nat.log2 d + 2)) ι x
      exact ⟨AlgBuilder.IsPrefix.refl b, by simp, hid.1, hid.2⟩
  | cons M₀ tl =>
      dsimp only [emitBalMatProd]
      let mats := M₀ :: tl
      let steps := Nat.log2 mats.length + 1
      have hpos : 1 ≤ mats.length := by simp [mats]
      have hlog := pow_log2_succ_le_two_mul hpos
      have hl := emitBalMatProdLoop_spec ι x steps hs mats D K hpos hmats
      let s := emitBalMatProdLoop steps b mats
      have hlen1 : s.2.length = 1 := hl.2.2.2.1 (Nat.le_of_lt hlog.1)
      obtain ⟨MOut, hMOut⟩ : ∃ Q, s.2 = [Q] := by
        cases hlist : s.2 with
        | nil => rw [hlist] at hlen1; cases hlen1
        | cons Q rest =>
            have hrl : rest.length = 0 := by rw [hlist, List.length_cons] at hlen1; omega
            rw [List.eq_nil_of_length_eq_zero hrl]; exact ⟨Q, rfl⟩
      have hget : s.2.getD 0 (idWireMat d) = MOut := by rw [hMOut]; rfl
      have hprod : evalWireMat s.1 ι x MOut = (mats.map (evalWireMat b ι x)).prod := by
        have hp_eq := hl.2.2.2.2.1
        rw [show (emitBalMatProdLoop steps b mats).2 = [MOut] from hMOut,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp_eq
        exact hp_eq
      have hwb : MatWireBounded s.1 (2 ^ steps * D) (K + steps * (Nat.log2 d + 2)) MOut :=
        hl.2.2.2.2.2 MOut (by rw [hMOut]; exact List.mem_cons_self)
      refine ⟨hl.1, ?_, ?_, ?_⟩
      · have h1 := hl.2.1; have h2 := hlen1
        dsimp only [s, steps, mats] at *
        have hposG : 0 ≤ 2 * d * d * d * 1 := Nat.zero_le _
        omega
      · dsimp only [s, steps, mats] at hget hprod ⊢; rw [hget]; exact hprod
      · dsimp only [s, steps, mats] at hget hwb hlog ⊢
        rw [hget]
        refine hwb.mono (AlgBuilder.IsPrefix.refl _) ?_ (Nat.le_refl _)
        exact Nat.mul_le_mul_right D (Nat.le_trans hlog.2 (by omega))

/-- Pure wire-routing assembly of a padded `(n + 1) × (n + 1)` Berkowitz Toeplitz matrix from
precomputed `-subA 0 0` and quadratic form wires `-(R * M^k * C) 0 0` (`0` gates added). -/
def assemblePaddedToeplitzWires (n m neg0 : Nat) (quads : Fin (m + 1) → Nat) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Nat :=
  Matrix.of fun i j =>
    if hi : i.val < m + 2 then
      if hj : j.val < m + 1 then
        if i.val < j.val then 0
        else if i.val = j.val then 1
        else if i.val = j.val + 1 then neg0
        else quads ⟨i.val - j.val - 2, by omega⟩
      else 0
    else 0

private theorem assemblePaddedToeplitzWires_spec {R S : Type} [CommRing R] [CommRing S]
    {V n m : Nat} {bF : AlgBuilder R V} (hsF : bF.Seeded) {D' K' neg0 : Nat}
    {quads : Fin (m + 1) → Nat} (ι : R →+* S) (x : Fin V → S)
    (subA : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hneg0_ev : bF.evalWire ι x neg0 = -subA 0 0)
    (hneg0_bnd : WireBounded bF D' K' neg0)
    (hquads_ev : ∀ k : Fin (m + 1),
      bF.evalWire ι x (quads k) = -(berkRow subA * (berkMinor subA) ^ k.val * berkCol subA) 0 0)
    (hquads_bnd : ∀ k : Fin (m + 1), WireBounded bF D' K' (quads k)) :
    evalWireMat bF ι x (assemblePaddedToeplitzWires n m neg0 quads) =
      padSquareMat (n + 1) (berkowitzToeplitz subA) ∧
    MatWireBounded bF D' K' (assemblePaddedToeplitzWires n m neg0 quads) := by
  have hb_base := hsF.base_wires ι x
  have hbd_base := seeded_base_depths hsF
  have h0_bnd : WireBounded bF D' K' 0 :=
    ⟨by omega, by rw [hb_base.2.2.2.2.1]; exact Nat.zero_le _,
     by rw [hbd_base.2.1]; exact Nat.zero_le _⟩
  have h1_bnd : WireBounded bF D' K' 1 :=
    ⟨by omega, by rw [hb_base.2.2.2.2.2.1]; exact Nat.zero_le _,
     by rw [hbd_base.2.2.1]; exact Nat.zero_le _⟩
  refine ⟨?_, fun i j => ?_⟩
  · ext i j
    dsimp only [evalWireMat, assemblePaddedToeplitzWires, padSquareMat, berkowitzToeplitz,
      Matrix.of_apply]
    by_cases hi : i.val < m + 2
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.val < m + 1
      · simp only [hj, ↓reduceDIte]
        split_ifs with c1 c2 c3
        · exact hb_base.2.1
        · exact hb_base.2.2.1
        · exact hneg0_ev
        · exact hquads_ev ⟨i.val - j.val - 2, by omega⟩
      · simp only [hj, ↓reduceDIte]; exact hb_base.2.1
    · simp only [hi, ↓reduceDIte]; exact hb_base.2.1
  · dsimp only [assemblePaddedToeplitzWires, Matrix.of_apply]
    by_cases hi : i.val < m + 2
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.val < m + 1
      · simp only [hj, ↓reduceDIte]
        split_ifs with c1 c2 c3
        · exact h0_bnd
        · exact h1_bnd
        · exact hneg0_bnd
        · exact hquads_bnd ⟨i.val - j.val - 2, by omega⟩
      · simp only [hj, ↓reduceDIte]; exact h0_bnd
    · simp only [hi, ↓reduceDIte]; exact h0_bnd

/-- Emit the `(n + 1) × (n + 1)` padded Berkowitz Toeplitz wire matrix at elimination step
`t : Fin n` in `O(n^4)` gates and `O(log² n)` depth increase. -/
def emitSinglePaddedToeplitz {R : Type} {V n : Nat} (b : AlgBuilder R V)
    (W : Matrix (Fin n) (Fin n) Nat) (t : Fin n) :
    AlgBuilder R V × Matrix (Fin (n + 1)) (Fin (n + 1)) Nat :=
  let m := n - 1 - t.val
  let subW := berkTrailingSubmat W t
  let rowW : Matrix (Fin 1) (Fin m) Nat := Matrix.of fun _ j => subW 0 j.succ
  let colW : Matrix (Fin m) (Fin 1) Nat := Matrix.of fun i _ => subW i.succ 0
  let minW : Matrix (Fin m) (Fin m) Nat := subW.submatrix Fin.succ Fin.succ
  let sPows := emitMatPows b m minW
  let sNeg0 := sPows.1.emitNeg (subW 0 0)
  let sQuads := emitFinFun (m + 1) (fun b' k =>
    let s1 := emitMatMul b' rowW (sPows.2 k)
    let s2 := emitMatMul s1.1 s1.2 colW
    s2.1.emitNeg (s2.2 0 0)) sNeg0.1
  (sQuads.1, assemblePaddedToeplitzWires n m sNeg0.2 sQuads.2)

private theorem emitSinglePaddedToeplitz_spec {R S : Type} [CommRing R] [CommRing S] {V n : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) {D K : Nat} {W : Matrix (Fin n) (Fin n) Nat}
    (hW : MatWireBounded b D K W) (t : Fin n) (ι : R →+* S) (x : Fin V → S) :
    let res := emitSinglePaddedToeplitz b W t
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 14 * (n + 2) ^ 4 ∧
    evalWireMat res.1 ι x res.2 = berkowitzPaddedToeplitz (evalWireMat b ι x W) t ∧
    MatWireBounded res.1 (4 * (n + 2) * D) (K + 7 * L ^ 2) res.2 := by
  dsimp only [emitSinglePaddedToeplitz]
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  let m := n - 1 - t.val
  have hm_lt : m < n := by have := t.isLt; dsimp only [m]; omega
  have hlog_m : Nat.log2 m ≤ L - 1 := by
    have := nat_log2_mono (by omega : m ≤ n + 2); dsimp only [L]; omega
  have hlog_m1 : Nat.log2 (m + 1) + 1 ≤ L := by
    have := nat_log2_mono (by omega : m + 1 ≤ n + 2); dsimp only [L]; omega
  have hstep_m : Nat.log2 m + 2 ≤ 2 * L := by omega
  let subW := berkTrailingSubmat W t
  let rowW : Matrix (Fin 1) (Fin m) Nat := Matrix.of fun _ j => subW 0 j.succ
  let colW : Matrix (Fin m) (Fin 1) Nat := Matrix.of fun i _ => subW i.succ 0
  let minW : Matrix (Fin m) (Fin m) Nat := subW.submatrix Fin.succ Fin.succ
  have hsubW : MatWireBounded b D K subW := fun i j => hW _ _
  have hrowW : MatWireBounded b D K rowW := fun _ j => hsubW 0 j.succ
  have hcolW : MatWireBounded b D K colW := fun i _ => hsubW i.succ 0
  have hminW : MatWireBounded b D K minW := fun i j => hsubW i.succ j.succ
  have hpows := emitMatPows_spec hs m hminW ι x
  let sPows := emitMatPows b m minW
  have hsP : sPows.1.Seeded := hs.mono hpows.1
  have hw00 := (hsubW 0 0).mono hpows.1 (Nat.le_refl _) (Nat.le_refl _)
  have hneg0 := sPows.1.emitNeg_spec hsP (subW 0 0) ι x
  have hneg0_d := emitNeg_wireDepth hsP (subW 0 0)
  let sNeg0 := sPows.1.emitNeg (subW 0 0)
  have hsN : sNeg0.1.Seeded := hsP.mono hneg0.1
  have hneg0_bnd : WireBounded sNeg0.1 D (K + 1) sNeg0.2 :=
    ⟨hneg0.2.2.1,
     hneg0.2.2.2.2.trans_le hw00.deg_le,
     hneg0_d.trans_le (Nat.succ_le_succ hw00.depth_le)⟩
  let subA := berkTrailingSubmat (evalWireMat b ι x W) t
  have hneg0_ev : sNeg0.1.evalWire ι x sNeg0.2 = - subA 0 0 := by
    rw [hneg0.2.2.2.1, hpows.1.evalWire_eq (hsubW 0 0).lt ι x]; rfl
  have hrow_ev : evalWireMat b ι x rowW = berkRow subA := rfl
  have hcol_ev : evalWireMat b ι x colW = berkCol subA := rfl
  have hmin_ev : evalWireMat b ι x minW = berkMinor subA := rfl
  let K_pows := K + 2 * L ^ 2
  have hpows_bnd : ∀ k : Fin (m + 1),
      MatWireBounded sNeg0.1 (2 * (n + 2) * D) K_pows (sPows.2 k) := by
    intro k
    refine (hpows.2.2.2 k).mono hneg0.1 ?_ ?_
    · exact Nat.mul_le_mul_right D (by omega)
    · dsimp only [K_pows]
      have hmul : (Nat.log2 (m + 1) + 1) * (Nat.log2 m + 2) ≤ L * (2 * L) :=
        Nat.mul_le_mul hlog_m1 hstep_m
      have hsq : L * (2 * L) = 2 * L ^ 2 := by ring
      omega
  have hquads := emitFinFun_spec (m + 1)
    (fun b' k =>
      let s1 := emitMatMul b' rowW (sPows.2 k)
      let s2 := emitMatMul s1.1 s1.2 colW
      s2.1.emitNeg (s2.2 0 0))
    (fun b₂ k w =>
      b₂.evalWire ι x w = -(berkRow subA * (berkMinor subA) ^ k.val * berkCol subA) 0 0 ∧
      WireBounded b₂ (4 * (n + 2) * D) (K + 7 * L ^ 2) w)
    (fun k w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    (2 * m * m + 2 * m + 1) hsN
    (fun {b'} k hpb' hs' => by
      dsimp only
      have hpb_all := hpows.1.trans (hneg0.1.trans hpb')
      have hr' := hrowW.mono hpb_all (Nat.le_refl _) (show K ≤ K_pows by dsimp [K_pows]; omega)
      have hc' := hcolW.mono hpb_all (Nat.le_refl _) (show K ≤ K_pows by dsimp [K_pows]; omega)
      have hp' := (hpows_bnd k).mono hpb' (Nat.le_refl _) (Nat.le_refl _)
      have hm1 := emitMatMul_spec hs' hr' hp' ι x
      let s1 := emitMatMul b' rowW (sPows.2 k)
      have hc1 := hc'.mono hm1.1 (Nat.le_refl _)
        (show K_pows ≤ max K_pows K_pows + Nat.log2 m + 2 by omega)
      have hm2 := emitMatMul_spec (hs'.mono hm1.1) hm1.2.2.2 hc1 ι x
      let s2 := emitMatMul s1.1 s1.2 colW
      have hs2 : s2.1.Seeded := (hs'.mono hm1.1).mono hm2.1
      have hn3 := s2.1.emitNeg_spec hs2 (s2.2 0 0) ι x
      have hn3_d := emitNeg_wireDepth hs2 (s2.2 0 0)
      have hs2_00 := hm2.2.2.2 0 0
      refine ⟨hm1.1.trans (hm2.1.trans hn3.1), ?_, ?_, ?_⟩
      · have hl1 := hm1.2.1; have hl2 := hm2.2.1; have hl3 := hn3.2.1
        have hr1 : 2 * 1 * m * m = 2 * m * m := by ring
        have hr2 : 2 * 1 * 1 * m = 2 * m := by ring
        rw [hr1] at hl1; rw [hr2] at hl2
        dsimp only [s1, s2] at *; omega
      · rw [hn3.2.2.2.1]
        have hev2 : s2.1.evalWire ι x (s2.2 0 0) = (evalWireMat s2.1 ι x s2.2) 0 0 := rfl
        rw [hev2, hm2.2.2.1, hm1.2.2.1]
        rw [evalWireMat_mono hpb_all hrowW, evalWireMat_mono (hpb_all.trans hm1.1) hcolW,
          evalWireMat_mono (hneg0.1.trans hpb') (hpows.2.2.2 k), hpows.2.2.1 k,
          hrow_ev, hcol_ev, hmin_ev]
      · refine ⟨hn3.2.2.1, ?_, ?_⟩
        · have hd := hn3.2.2.2.2.trans_le hs2_00.deg_le
          refine hd.trans ?_
          have hlin : D + 2 * (n + 2) * D + D ≤ 4 * (n + 2) * D := by nlinarith
          exact hlin
        · have hdp := hn3_d.trans_le (Nat.succ_le_succ hs2_00.depth_le)
          refine hdp.trans ?_
          dsimp only [K_pows]
          have hsq : 1 ≤ L ^ 2 := by nlinarith
          have h4L : 4 * L + 1 ≤ 5 * L ^ 2 := by nlinarith
          omega)
  let sQuads := emitFinFun (m + 1)
    (fun b' k =>
      let s1 := emitMatMul b' rowW (sPows.2 k)
      let s2 := emitMatMul s1.1 s1.2 colW
      s2.1.emitNeg (s2.2 0 0)) sNeg0.1
  have hpref_all := hpows.1.trans (hneg0.1.trans hquads.1)
  have hs_final : sQuads.1.Seeded := hs.mono hpref_all
  have hass := assemblePaddedToeplitzWires_spec (n := n) hs_final ι x subA
    ((hquads.1.evalWire_eq hneg0_bnd.lt ι x).trans hneg0_ev)
    (hneg0_bnd.mono hquads.1 (by nlinarith) (by nlinarith))
    (fun k => (hquads.2.2 k).1)
    (fun k => (hquads.2.2 k).2)
  refine ⟨hpref_all, ?_, ?_, hass.2⟩
  · have hl1 := hpows.2.1; have hl2 := hneg0.2.1; have hl3 := hquads.2.1
    dsimp only [sPows, sNeg0, sQuads, m, subW, rowW, colW, minW] at *
    have hm_le : n - 1 - t.val + 1 ≤ n + 2 := by omega
    have hm_le2 : n - 1 - t.val ≤ n + 2 := by omega
    have hpoly :
        8 * (n - 1 - t.val + 1) * (n - 1 - t.val) * (n - 1 - t.val) * (n - 1 - t.val) + 1 +
          (n - 1 - t.val + 1) * (2 * (n - 1 - t.val) * (n - 1 - t.val) + 2 * (n - 1 - t.val) + 1) ≤
        14 * (n + 2) ^ 4 := by
      set u := n - 1 - t.val
      clear * - hm_le hm_le2
      have h1 : 8 * (u + 1) * u * u * u ≤ 8 * ((n + 2) ^ 4) := by
        calc 8 * (u + 1) * u * u * u
            = 8 * ((u + 1) * u * u * u) := by ring
          _ ≤ 8 * ((n + 2) * (n + 2) * (n + 2) * (n + 2)) :=
              Nat.mul_le_mul_left 8 (by gcongr)
          _ = 8 * ((n + 2) ^ 4) := by ring
      have h2 : 2 * u * u + 2 * u + 1 ≤ 5 * ((n + 2) * (n + 2)) := by nlinarith
      have h3 : (u + 1) * (2 * u * u + 2 * u + 1) ≤ 5 * ((n + 2) ^ 4) := by
        calc (u + 1) * (2 * u * u + 2 * u + 1)
            ≤ (n + 2) * (5 * ((n + 2) * (n + 2))) := Nat.mul_le_mul hm_le h2
          _ = 5 * ((n + 2) * (n + 2) * (n + 2)) * 1 := by ring
          _ ≤ 5 * ((n + 2) * (n + 2) * (n + 2)) * (n + 2) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 5 * ((n + 2) ^ 4) := by ring
      have hpos : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow 4 (n + 2) (by omega)
      omega
    clear * - hl1 hl2 hl3 hpoly
    omega
  · exact hass.1

/-- **Composable `O(log² n)`-Depth Characteristic Polynomial Emitter (`emitBerkowitzCharPoly`):**
Given any `(n × n)` wire matrix `W`, emits `n + 1` wires computing the descending characteristic
polynomial vector `charpolyCoeffsVec (evalWireMat b ι x W)` in `≤ 16 * (n + 2)^5` gates and
`O(log² n)` circuit depth increase. -/
def emitBerkowitzCharPoly {R : Type} {V n : Nat} (b : AlgBuilder R V)
    (W : Matrix (Fin n) (Fin n) Nat) : AlgBuilder R V × (Fin (n + 1) → Nat) :=
  let sTs := emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' W t) b
  let sProd := emitBalMatProd sTs.1 ((List.finRange n).map sTs.2)
  (sProd.1, fun i => sProd.2 i 0)

/-- Specification of `emitBerkowitzCharPoly`. -/
theorem emitBerkowitzCharPoly_spec {R S : Type} [CommRing R] [CommRing S] {V n : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) {D K : Nat} {W : Matrix (Fin n) (Fin n) Nat}
    (hW : MatWireBounded b D K W) (ι : R →+* S) (x : Fin V → S) :
    let res := emitBerkowitzCharPoly b W
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 16 * (n + 2) ^ 5 ∧
    (∀ i : Fin (n + 1),
      res.1.evalWire ι x (res.2 i) = charpolyCoeffsVec (evalWireMat b ι x W) i 0) ∧
    (∀ i : Fin (n + 1),
      WireBounded res.1 (8 * (n + 2) ^ 2 * D) (K + 9 * L ^ 2) (res.2 i)) := by
  dsimp only [emitBerkowitzCharPoly]
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hTs := emitFinFun_spec n (fun b' t => emitSinglePaddedToeplitz b' W t)
    (fun b₂ t T =>
      evalWireMat b₂ ι x T = berkowitzPaddedToeplitz (evalWireMat b ι x W) t ∧
      MatWireBounded b₂ (4 * (n + 2) * D) (K + 7 * L ^ 2) T)
    (fun t T hq hp1 => ⟨(evalWireMat_mono hp1 hq.2 ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    (14 * (n + 2) ^ 4) hs
    (fun {b'} t hpb' hs' => by
      have hsp := emitSinglePaddedToeplitz_spec hs' (hW.mono hpb' (Nat.le_refl _) (Nat.le_refl _))
        t ι x
      rw [evalWireMat_mono hpb' hW ι x] at hsp
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩)
  let sTs := emitFinFun n (fun b' t => emitSinglePaddedToeplitz b' W t) b
  let mats := (List.finRange n).map sTs.2
  have hmats_bnd : ∀ M ∈ mats, MatWireBounded sTs.1 (4 * (n + 2) * D) (K + 7 * L ^ 2) M := by
    intro M hM
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hM
    exact (hTs.2.2 t).2
  have hProd := emitBalMatProd_spec (hs.mono hTs.1) mats (4 * (n + 2) * D) (K + 7 * L ^ 2)
    hmats_bnd ι x
  let sProd := emitBalMatProd sTs.1 mats
  have hlen_m : mats.length = n := by simp [mats]
  refine ⟨hTs.1.trans hProd.1, ?_, fun i => ?_, fun i => ?_⟩
  · have hl1 := hTs.2.1; have hl2 := hProd.2.1
    rw [hlen_m] at hl2
    dsimp only [sTs, sProd, mats] at *
    have h1 : n * (14 * (n + 2) ^ 4) ≤ 14 * (n + 2) ^ 5 := by
      have : (n + 2) ^ 5 = (n + 2) * (n + 2) ^ 4 := by ring
      nlinarith [Nat.zero_le ((n + 2) ^ 4)]
    have h2 : 2 * (n + 1) * (n + 1) * (n + 1) * n ≤ 2 * (n + 2) ^ 5 := by
      have hp5 : (n + 2) ^ 5 = (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by ring
      have ha : n + 1 ≤ n + 2 := by omega
      have hb : n ≤ n + 2 := by omega
      have hc : (n + 1) * (n + 1) * (n + 1) * n ≤
          (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by
        calc (n + 1) * (n + 1) * (n + 1) * n
            ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr
          _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * 1 := by omega
          _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) :=
              Nat.mul_le_mul_left _ (by omega)
      calc 2 * (n + 1) * (n + 1) * (n + 1) * n
          = 2 * ((n + 1) * (n + 1) * (n + 1) * n) := by ring
        _ ≤ 2 * ((n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2)) := Nat.mul_le_mul_left 2 hc
        _ = 2 * (n + 2) ^ 5 := by rw [← hp5]
    omega
  · have hev : sProd.1.evalWire ι x (sProd.2 i 0) = (evalWireMat sProd.1 ι x sProd.2) i 0 := rfl
    rw [hev, hProd.2.2.1]
    have hmap : mats.map (evalWireMat sTs.1 ι x) =
        (List.finRange n).map (berkowitzPaddedToeplitz (evalWireMat b ι x W)) := by
      dsimp only [mats]
      rw [List.map_map]
      exact List.map_congr_left fun t _ => (hTs.2.2 t).1
    rw [hmap, (berkowitz_charpoly_eq_prod_toeplitz (evalWireMat b ι x W)).2]
    let P := ((List.finRange n).map (berkowitzPaddedToeplitz (evalWireMat b ι x W))).prod
    change P i 0 = (P * berkUnitVec S n) i 0
    rw [Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp [berkUnitVec]
    · intro j hj
      simp [berkUnitVec, hj]
  · have hwb := hProd.2.2.2 i 0
    rw [hlen_m] at hwb
    refine hwb.mono (AlgBuilder.IsPrefix.refl _) ?_ ?_
    · have : 2 * (n + 1) * (4 * (n + 2) * D) ≤ 8 * (n + 2) ^ 2 * D := by
        have hsq : 8 * (n + 2) ^ 2 = 8 * (n + 2) * (n + 2) := by ring
        nlinarith
      exact this
    · have hln : Nat.log2 n + 1 ≤ L := by
        have := nat_log2_mono (by omega : n ≤ n + 2); dsimp only [L]; omega
      have hln1 : Nat.log2 (n + 1) + 2 ≤ 2 * L := by
        have := nat_log2_mono (by omega : n + 1 ≤ n + 2); dsimp only [L]; omega
      have hmul : (Nat.log2 n + 1) * (Nat.log2 (n + 1) + 2) ≤ L * (2 * L) :=
        Nat.mul_le_mul hln hln1
      have hsq : L * (2 * L) = 2 * L ^ 2 := by ring
      dsimp only [L] at *; omega

private theorem neg_one_pow_mod2 {S : Type} [CommRing S] (n : Nat) :
    (-1 : S) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [ite_pos hk, ite_neg hk1]; ring
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [ite_neg hk, ite_pos hk1]; ring

/-- **Composable `O(log² n)`-Depth Determinant Emitter (`emitBerkowitzDet`):**
Emits a single wire evaluating to `(evalWireMat b ι x W).det` over any commutative ring in
`≤ 17 * (n + 2)^5` gates and `O(log² n)` circuit depth increase. -/
def emitBerkowitzDet {R : Type} {V n : Nat} (b : AlgBuilder R V)
    (W : Matrix (Fin n) (Fin n) Nat) : AlgBuilder R V × Nat :=
  let s := emitBerkowitzCharPoly b W
  if n % 2 = 0 then (s.1, s.2 (Fin.last n)) else s.1.emitNeg (s.2 (Fin.last n))

/-- Specification of `emitBerkowitzDet`. -/
theorem emitBerkowitzDet_spec {R S : Type} [CommRing R] [CommRing S] {V n : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) {D K : Nat} {W : Matrix (Fin n) (Fin n) Nat}
    (hW : MatWireBounded b D K W) (ι : R →+* S) (x : Fin V → S) :
    let res := emitBerkowitzDet b W
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 17 * (n + 2) ^ 5 ∧
    res.1.evalWire ι x res.2 = (evalWireMat b ι x W).det ∧
    WireBounded res.1 (8 * (n + 2) ^ 2 * D) (K + 10 * L ^ 2) res.2 := by
  dsimp only [emitBerkowitzDet]
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by dsimp only [L]; omega)
  have hc := emitBerkowitzCharPoly_spec hs hW ι x
  let s := emitBerkowitzCharPoly b W
  have hdet := sign_mul_charpolyCoeffsVec_last (evalWireMat b ι x W)
  rw [neg_one_pow_mod2] at hdet
  have hp5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow 5 (n + 2) (by omega)
  by_cases hn : n % 2 = 0
  · rw [ite_pos hn]
    rw [ite_pos hn, one_mul] at hdet
    refine ⟨hc.1, ?_, (hc.2.2.1 (Fin.last n)).trans hdet, ?_⟩
    · have hl := hc.2.1; dsimp only [s] at *; omega
    · exact (hc.2.2.2 (Fin.last n)).mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _)
        (by dsimp only [L] at *; omega)
  · rw [ite_neg hn]
    rw [ite_neg hn, neg_one_mul] at hdet
    have hs1 : s.1.Seeded := hs.mono hc.1
    have hn1 := s.1.emitNeg_spec hs1 (s.2 (Fin.last n)) ι x
    have hnd := emitNeg_wireDepth hs1 (s.2 (Fin.last n))
    have hlast := hc.2.2.2 (Fin.last n)
    refine ⟨hc.1.trans hn1.1, ?_, ?_, ?_⟩
    · have hl1 := hc.2.1; have hl2 := hn1.2.1; dsimp only [s] at *; omega
    · rw [hn1.2.2.2.1, hc.2.2.1 (Fin.last n), hdet]
    · exact ⟨hn1.2.2.1, hn1.2.2.2.2.trans_le hlast.deg_le,
        (hnd.trans_le (Nat.succ_le_succ hlast.depth_le)).trans (by dsimp only [L] at *; omega)⟩

/-- **Composable `O(log² n)`-Depth Adjugate Matrix Emitter (`emitBerkowitzAdj`):**
Emits an `(n × n)` wire matrix evaluating to `(evalWireMat b ι x W).adjugate` over every
commutative ring in `≤ 28 * (n + 2)^5` gates and `O(log² n)` circuit depth increase. -/
def emitBerkowitzAdj {R : Type} {V n : Nat} (b : AlgBuilder R V)
    (W : Matrix (Fin n) (Fin n) Nat) : AlgBuilder R V × Matrix (Fin n) (Fin n) Nat :=
  let sC := emitBerkowitzCharPoly b W
  let sP := emitMatPows sC.1 n W
  emitMatFromFn n n (fun b' i k =>
    let sTerms := emitFinFun n (fun b₂ j =>
      b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k)) b'
    let sSum := emitBalSum sTerms.1 ((List.finRange n).map sTerms.2)
    if (n - 1) % 2 = 0 then sSum else sSum.1.emitNeg sSum.2) sP.1

/-- Specification of `emitBerkowitzAdj`. -/
theorem emitBerkowitzAdj_spec {R S : Type} [CommRing R] [CommRing S] {V n : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) {D K : Nat} {W : Matrix (Fin n) (Fin n) Nat}
    (hW : MatWireBounded b D K W) (ι : R →+* S) (x : Fin V → S) :
    let res := emitBerkowitzAdj b W
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 28 * (n + 2) ^ 5 ∧
    evalWireMat res.1 ι x res.2 = (evalWireMat b ι x W).adjugate ∧
    MatWireBounded res.1 (10 * (n + 2) ^ 2 * D) (K + 12 * L ^ 2) res.2 := by
  dsimp only [emitBerkowitzAdj]
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := by nlinarith
  have hc := emitBerkowitzCharPoly_spec hs hW ι x
  let sC := emitBerkowitzCharPoly b W
  have hsC : sC.1.Seeded := hs.mono hc.1
  have hW_c : MatWireBounded sC.1 D K W := hW.mono hc.1 (Nat.le_refl _) (Nat.le_refl _)
  have hp := emitMatPows_spec hsC n hW_c ι x
  let sP := emitMatPows sC.1 n W
  have hsP : sP.1.Seeded := hsC.mono hp.1
  let A := evalWireMat b ι x W
  have hW_ev : evalWireMat sC.1 ι x W = A := evalWireMat_mono hc.1 hW ι x
  have hlog_n1 : Nat.log2 (n + 1) + 1 ≤ L := by
    have := nat_log2_mono (by omega : n + 1 ≤ n + 2); dsimp only [L]; omega
  have hstep_n : Nat.log2 n + 2 ≤ 2 * L := by
    have := nat_log2_mono (by omega : n ≤ n + 2); dsimp only [L]; omega
  have hlog_n : Nat.log2 n + 1 ≤ L := by
    have := nat_log2_mono (by omega : n ≤ n + 2); dsimp only [L]; omega
  have hp_dep : K + (Nat.log2 (n + 1) + 1) * (Nat.log2 n + 2) ≤ K + 9 * L ^ 2 := by
    have hm : (Nat.log2 (n + 1) + 1) * (Nat.log2 n + 2) ≤ L * (2 * L) :=
      Nat.mul_le_mul hlog_n1 hstep_n
    nlinarith
  have hm := emitMatFromFn_spec
    (fun b' i k =>
      let sTerms := emitFinFun n (fun b₂ j =>
        b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k)) b'
      let sSum := emitBalSum sTerms.1 ((List.finRange n).map sTerms.2)
      if (n - 1) % 2 = 0 then sSum else sSum.1.emitNeg sSum.2)
    (fun b₂ i k w =>
      b₂.evalWire ι x w = A.adjugate i k ∧
      WireBounded b₂ (10 * (n + 2) ^ 2 * D) (K + 12 * L ^ 2) w)
    (fun i k w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    (2 * n + 1) hsP
    (fun {b'} i k hpb' hs' => by
      have hTerms := emitFinFun_spec n
        (fun b₂ j => b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k))
        (fun b₃ j w =>
          b₃.evalWire ι x w = A.charpoly.coeff (n - j.val) * (A ^ (n - 1 - j.val)) i k ∧
          WireBounded b₃ (10 * (n + 2) ^ 2 * D) (K + 9 * L ^ 2 + 1) w)
        (fun j w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
          hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
        1 hs'
        (fun {b₂} j hpb₂ _ => by
          let cj : Fin (n + 1) := ⟨j.val, by omega⟩
          let pj : Fin (n + 1) := ⟨n - 1 - j.val, by omega⟩
          have hprefC := hp.1.trans (hpb'.trans hpb₂)
          have hprefP := hpb'.trans hpb₂
          have hwc := (hc.2.2.2 cj).mono hprefC (Nat.le_refl _) (Nat.le_refl _)
          have hwp := (hp.2.2.2 pj i k).mono hprefP (Nat.le_refl _) hp_dep
          have hmul := b₂.emitMul_spec (sC.2 cj) (sP.2 pj i k) ι x
          have hmd := emitMul_wireDepth b₂ (sC.2 cj) (sP.2 pj i k)
          refine ⟨hmul.1, by have := hmul.2.1; dsimp only [cj, pj] at *; omega, ?_, ?_⟩
          · rw [hmul.2.2.2.1, hprefC.evalWire_eq (hc.2.2.2 cj).lt ι x,
              hprefP.evalWire_eq (hp.2.2.2 pj i k).lt ι x, hc.2.2.1 cj]
            have hp_ev : sP.1.evalWire ι x (sP.2 pj i k) = (evalWireMat sP.1 ι x (sP.2 pj)) i k := rfl
            rw [hp_ev, hp.2.2.1 pj, hW_ev]
            rfl
          · refine ⟨hmul.2.2.1, ?_, ?_⟩
            · refine (hmul.2.2.2.2.trans_le (Nat.add_le_add hwc.deg_le hwp.deg_le)).trans ?_
              have hsum_deg : 8 * (n + 2) ^ 2 * D + 2 * (n + 1) * D ≤ 10 * (n + 2) ^ 2 * D := by
                have : (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
                nlinarith
              exact hsum_deg
            · exact hmd.trans_le (Nat.succ_le_succ (Nat.max_le.mpr ⟨hwc.depth_le, hwp.depth_le⟩)))
      let sTerms := emitFinFun n
        (fun b₂ j => b₂.emitMul (sC.2 ⟨j.val, by omega⟩) (sP.2 ⟨n - 1 - j.val, by omega⟩ i k)) b'
      let ws := (List.finRange n).map sTerms.2
      have hws_bnd : ∀ w ∈ ws, WireBounded sTerms.1 (10 * (n + 2) ^ 2 * D) (K + 9 * L ^ 2 + 1) w := by
        intro w hw
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
        exact (hTerms.2.2 j).2
      have hSum := emitBalSum_spec (hs'.mono hTerms.1) ws (10 * (n + 2) ^ 2 * D)
        (K + 9 * L ^ 2 + 1) hws_bnd ι x
      let sSum := emitBalSum sTerms.1 ws
      have hlen_ws : ws.length = n := by simp [ws]
      have hsum_ev : sSum.1.evalWire ι x sSum.2 =
          ∑ r ∈ Finset.range n, A.charpoly.coeff (n - r) * (A ^ (n - 1 - r)) i k := by
        rw [hSum.2.2.1]
        dsimp only [ws]
        rw [List.map_map]
        have hcongr : (List.finRange n).map ((sTerms.1.evalWire ι x) ∘ sTerms.2) =
            (List.finRange n).map
              (fun j : Fin n => A.charpoly.coeff (n - j.val) * (A ^ (n - 1 - j.val)) i k) :=
          List.map_congr_left fun j _ => (hTerms.2.2 j).1
        rw [hcongr, list_finRange_map_sum,
          Fin.sum_univ_eq_sum_range (fun r => A.charpoly.coeff (n - r) * (A ^ (n - 1 - r)) i k) n]
      have hadj_ik : A.adjugate i k =
          (-1 : S) ^ (n - 1) *
            ∑ r ∈ Finset.range n, A.charpoly.coeff (n - r) * (A ^ (n - 1 - r)) i k := by
        rw [(berkowitz_adjugate_eq_poly A).1]
        simp only [berkowitzAdjPoly, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [neg_one_pow_mod2] at hadj_ik
      have hsum_bnd : WireBounded sSum.1 (10 * (n + 2) ^ 2 * D)
          (K + 9 * L ^ 2 + 1 + Nat.log2 n + 1) sSum.2 := by
        have hb := hSum.2.2.2
        rw [hlen_ws] at hb
        exact hb
      by_cases hmod : (n - 1) % 2 = 0
      · rw [ite_pos hmod]
        rw [ite_pos hmod, one_mul] at hadj_ik
        refine ⟨hTerms.1.trans hSum.1, ?_, hsum_ev.trans hadj_ik.symm, ?_⟩
        · have hl1 := hTerms.2.1; have hl2 := hSum.2.1; have hlw := hlen_ws
          dsimp only [sTerms, sSum, ws] at *; omega
        · refine hsum_bnd.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) ?_
          have : L ≤ L ^ 2 := by nlinarith
          omega
      · rw [ite_neg hmod]
        rw [ite_neg hmod, neg_one_mul] at hadj_ik
        have hsS : sSum.1.Seeded := (hs'.mono hTerms.1).mono hSum.1
        have hnS := sSum.1.emitNeg_spec hsS sSum.2 ι x
        have hnd := emitNeg_wireDepth hsS sSum.2
        refine ⟨hTerms.1.trans (hSum.1.trans hnS.1), ?_, ?_, ?_⟩
        · have hl1 := hTerms.2.1; have hl2 := hSum.2.1; have hl3 := hnS.2.1; have hlw := hlen_ws
          dsimp only [sTerms, sSum, ws] at *; omega
        · rw [hnS.2.2.2.1, hsum_ev, hadj_ik]
        · refine ⟨hnS.2.2.1, hnS.2.2.2.2.trans_le hsum_bnd.deg_le, ?_⟩
          refine (hnd.trans_le (Nat.succ_le_succ hsum_bnd.depth_le)).trans ?_
          have : L ≤ L ^ 2 := by nlinarith
          omega)
  refine ⟨hc.1.trans (hp.1.trans hm.1), ?_, ?_, fun i k => (hm.2.2 i k).2⟩
  · have hl1 := hc.2.1; have hl2 := hp.2.1; have hl3 := hm.2.1
    dsimp only [sC, sP] at *
    have hpow5 : (n + 2) ^ 5 = (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by ring
    have hp_le : 8 * (n + 1) * n * n * n ≤ 8 * (n + 2) ^ 5 := by
      have ha : n + 1 ≤ n + 2 := by omega
      have hb : n ≤ n + 2 := by omega
      have hc1 : (n + 1) * n * n * n ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by
        calc (n + 1) * n * n * n
            ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr
          _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * 1 := by omega
          _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) :=
              Nat.mul_le_mul_left _ (by omega)
      calc 8 * (n + 1) * n * n * n
          = 8 * ((n + 1) * n * n * n) := by ring
        _ ≤ 8 * ((n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2)) := Nat.mul_le_mul_left 8 hc1
        _ = 8 * (n + 2) ^ 5 := by rw [← hpow5]
    have hm_le : n * n * (2 * n + 1) ≤ 4 * (n + 2) ^ 5 := by
      have hc2 : n * n * (2 * n + 1) ≤ 3 * ((n + 2) * (n + 2) * (n + 2)) := by nlinarith
      have hc3 : (n + 2) * (n + 2) * (n + 2) ≤
          (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by
        calc (n + 2) * (n + 2) * (n + 2)
            = (n + 2) * (n + 2) * (n + 2) * 1 * 1 := by ring
          _ ≤ (n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2) := by gcongr <;> omega
      nlinarith
    omega
  · ext i k
    exact (hm.2.2 i k).1

/-- Seed an `AlgBuilder R (n * n)` with the `(n × n)` matrix of variable wires `flatMatIdx i j`. -/
def initVarMat (R : Type) [CommRing R] (n : Nat) :
    AlgBuilder R (n * n) × Matrix (Fin n) (Fin n) Nat :=
  emitMatFromFn n n (fun b i j => b.emitVar (flatMatIdx i j)) (AlgBuilder.init R (n * n))

private theorem initVarMat_spec (R : Type) [CommRing R] {S : Type} [CommRing S] (n : Nat)
    (ι : R →+* S) (x : Fin (n * n) → S) :
    let res := initVarMat R n
    res.1.Seeded ∧
    res.1.gates.length ≤ 3 + n * n ∧
    evalWireMat res.1 ι x res.2 = (Matrix.of fun i j : Fin n => x (flatMatIdx i j)) ∧
    MatWireBounded res.1 1 0 res.2 := by
  dsimp only [initVarMat]
  have hs0 : (AlgBuilder.init R (n * n)).Seeded := AlgBuilder.IsPrefix.refl _
  have hm := emitMatFromFn_spec (fun b i j => b.emitVar (flatMatIdx i j))
    (fun b₂ i j w => b₂.evalWire ι x w = x (flatMatIdx i j) ∧ WireBounded b₂ 1 0 w)
    (fun i j w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs0
    (fun {b'} i j _ _ => by
      have hv := b'.emitVar_spec (flatMatIdx i j) ι x
      have hvd := emitVar_wireDepth b' (flatMatIdx i j)
      exact ⟨hv.1, by rw [hv.2.1], hv.2.2.2.1, hv.2.2.1, hv.2.2.2.2.le, hvd.le⟩)
  refine ⟨hs0.mono hm.1, ?_, ?_, fun i j => (hm.2.2 i j).2⟩
  · have hl := hm.2.1
    have hinit : (AlgBuilder.init R (n * n)).gates.length = 3 := rfl
    rw [hinit, Nat.mul_one] at hl; exact hl
  · ext i j; exact (hm.2.2 i j).1

/-- **Standalone `O(log² n)`-Depth Characteristic Polynomial Circuit (`berkowitzCharPolyCirc`):**
Division-free algebraic circuit over `R` on `n * n` matrix entry variables computing the `k`-th
coefficient `χ_A.coeff k` of the characteristic polynomial of `A`. -/
def berkowitzCharPolyCirc (R : Type) [CommRing R] (n : Nat) (k : Fin (n + 1)) :
    AlgCircuit R (n * n) :=
  let s0 := initVarMat R n
  let sC := emitBerkowitzCharPoly s0.1 s0.2
  sC.1.toCircuit (sC.2 ⟨n - k.val, by omega⟩)

/-- **Standalone `O(log² n)`-Depth Determinant Circuit (`berkowitzDetCirc`):**
Division-free Samuelson–Berkowitz algebraic circuit over `R` on `n * n` matrix entry variables
computing `A.det` in `≤ 18 * (n + 2)^5` size and `≤ 10 * (log₂ (n + 2) + 1)^2` depth. -/
def berkowitzDetCirc (R : Type) [CommRing R] (n : Nat) : AlgCircuit R (n * n) :=
  let s0 := initVarMat R n
  let sD := emitBerkowitzDet s0.1 s0.2
  sD.1.toCircuit sD.2

/-- **Standalone `O(log² n)`-Depth Adjugate Entry Circuit (`berkowitzAdjCirc`):**
Division-free algebraic circuit over `R` on `n * n` matrix entry variables computing entry `(i, j)`
of `A.adjugate` in `≤ 29 * (n + 2)^5` size and `≤ 12 * (log₂ (n + 2) + 1)^2` depth. -/
def berkowitzAdjCirc (R : Type) [CommRing R] (n : Nat) (i j : Fin n) : AlgCircuit R (n * n) :=
  let s0 := initVarMat R n
  let sA := emitBerkowitzAdj s0.1 s0.2
  sA.1.toCircuit (sA.2 i j)

/-- Exactness and `O(log² n)`-depth bounds for `berkowitzCharPolyCirc`. -/
theorem berkowitzCharPolyCirc_computes_charpoly (R : Type) [CommRing R] (n : Nat)
    (k : Fin (n + 1)) :
    (berkowitzCharPolyCirc R n k).size ≤ 17 * (n + 2) ^ 5 ∧
    (berkowitzCharPolyCirc R n k).depth ≤ 9 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    (berkowitzCharPolyCirc R n k).formalDegree ≤ 8 * (n + 2) ^ 2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (n * n) → S),
      (berkowitzCharPolyCirc R n k).evalHom ι x =
        (Matrix.of fun i j : Fin n => x (flatMatIdx i j)).charpoly.coeff k.val := by
  have h0 := initVarMat_spec R n (RingHom.id R) (fun _ => 0)
  let s0 := initVarMat R n
  have hc0 := emitBerkowitzCharPoly_spec h0.1 h0.2.2.2 (RingHom.id R) (fun _ => 0)
  let idx : Fin (n + 1) := ⟨n - k.val, by omega⟩
  refine ⟨?_, ?_, ?_, fun {S} _ ι x => ?_⟩
  · change (emitBerkowitzCharPoly s0.1 s0.2).1.gates.length + 1 ≤ 17 * (n + 2) ^ 5
    have hl0 := h0.2.1; have hlc := hc0.2.1
    dsimp only [s0] at *
    have hpow : 3 + n * n + 1 ≤ (n + 2) ^ 5 := by
      have h2 : 3 + n * n + 1 ≤ (n + 2) * (n + 2) := by nlinarith
      have h5 : (n + 2) ^ 5 = (n + 2) * (n + 2) * ((n + 2) ^ 3) := by ring
      have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      nlinarith
    omega
  · dsimp only [berkowitzCharPolyCirc, AlgBuilder.depth_toCircuit]
    have hd := (hc0.2.2.2 idx).depth_le
    simpa only [Nat.zero_add] using hd
  · dsimp only [berkowitzCharPolyCirc, AlgBuilder.formalDegree_toCircuit]
    have hdeg := (hc0.2.2.2 idx).deg_le
    simpa only [Nat.mul_one] using hdeg
  · dsimp only [berkowitzCharPolyCirc, AlgBuilder.evalHom_toCircuit]
    have h0S := initVarMat_spec R n ι x
    have hcS := emitBerkowitzCharPoly_spec h0S.1 h0S.2.2.2 ι x
    rw [hcS.2.2.1 idx, h0S.2.2.1]
    dsimp only [charpolyCoeffsVec, Matrix.of_apply, idx]
    have hsub : n - (n - k.val) = k.val := by have := k.isLt; omega
    rw [hsub]

/-- Exactness and `O(log² n)`-depth bounds for `berkowitzDetCirc`. -/
theorem berkowitzDetCirc_computes_det (R : Type) [CommRing R] (n : Nat) :
    (berkowitzDetCirc R n).size ≤ 18 * (n + 2) ^ 5 ∧
    (berkowitzDetCirc R n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    (berkowitzDetCirc R n).formalDegree ≤ 8 * (n + 2) ^ 2 ∧
    (berkowitzDetCirc R n).ComputesAt (detFamily R) n := by
  have h0 := initVarMat_spec R n (RingHom.id R) (fun _ => 0)
  let s0 := initVarMat R n
  have hd0 := emitBerkowitzDet_spec h0.1 h0.2.2.2 (RingHom.id R) (fun _ => 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (emitBerkowitzDet s0.1 s0.2).1.gates.length + 1 ≤ 18 * (n + 2) ^ 5
    have hl0 := h0.2.1; have hld := hd0.2.1
    dsimp only [s0] at *
    have hpow : 3 + n * n + 1 ≤ (n + 2) ^ 5 := by
      have h2 : 3 + n * n + 1 ≤ (n + 2) * (n + 2) := by nlinarith
      have h5 : (n + 2) ^ 5 = (n + 2) * (n + 2) * ((n + 2) ^ 3) := by ring
      have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      nlinarith
    omega
  · dsimp only [berkowitzDetCirc, AlgBuilder.depth_toCircuit]
    have hd := hd0.2.2.2.depth_le
    simpa only [Nat.zero_add] using hd
  · dsimp only [berkowitzDetCirc, AlgBuilder.formalDegree_toCircuit]
    have hdeg := hd0.2.2.2.deg_le
    simpa only [Nat.mul_one] using hdeg
  · dsimp only [AlgCircuit.ComputesAt, detFamily]
    intro S _ ι x
    dsimp only [berkowitzDetCirc, AlgBuilder.evalHom_toCircuit]
    have h0S := initVarMat_spec R n ι x
    have hdS := emitBerkowitzDet_spec h0S.1 h0S.2.2.2 ι x
    rw [hdS.2.2.1, h0S.2.2.1]

/-- Exactness and `O(log² n)`-depth bounds for `berkowitzAdjCirc`. -/
theorem berkowitzAdjCirc_computes_adj (R : Type) [CommRing R] (n : Nat) (i j : Fin n) :
    (berkowitzAdjCirc R n i j).size ≤ 29 * (n + 2) ^ 5 ∧
    (berkowitzAdjCirc R n i j).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    (berkowitzAdjCirc R n i j).formalDegree ≤ 10 * (n + 2) ^ 2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (n * n) → S),
      (berkowitzAdjCirc R n i j).evalHom ι x =
        (Matrix.of fun r c : Fin n => x (flatMatIdx r c)).adjugate i j := by
  have h0 := initVarMat_spec R n (RingHom.id R) (fun _ => 0)
  let s0 := initVarMat R n
  have ha0 := emitBerkowitzAdj_spec h0.1 h0.2.2.2 (RingHom.id R) (fun _ => 0)
  refine ⟨?_, ?_, ?_, fun {S} _ ι x => ?_⟩
  · change (emitBerkowitzAdj s0.1 s0.2).1.gates.length + 1 ≤ 29 * (n + 2) ^ 5
    have hl0 := h0.2.1; have hla := ha0.2.1
    dsimp only [s0] at *
    have hpow : 3 + n * n + 1 ≤ (n + 2) ^ 5 := by
      have h2 : 3 + n * n + 1 ≤ (n + 2) * (n + 2) := by nlinarith
      have h5 : (n + 2) ^ 5 = (n + 2) * (n + 2) * ((n + 2) ^ 3) := by ring
      have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      nlinarith
    omega
  · dsimp only [berkowitzAdjCirc, AlgBuilder.depth_toCircuit]
    have hd := (ha0.2.2.2 i j).depth_le
    simpa only [Nat.zero_add] using hd
  · dsimp only [berkowitzAdjCirc, AlgBuilder.formalDegree_toCircuit]
    have hdeg := (ha0.2.2.2 i j).deg_le
    simpa only [Nat.mul_one] using hdeg
  · dsimp only [berkowitzAdjCirc, AlgBuilder.evalHom_toCircuit]
    have h0S := initVarMat_spec R n ι x
    have haS := emitBerkowitzAdj_spec h0S.1 h0S.2.2.2 ι x
    have hev : (emitBerkowitzAdj s0.1 s0.2).1.evalWire ι x ((emitBerkowitzAdj s0.1 s0.2).2 i j) =
        (evalWireMat (emitBerkowitzAdj s0.1 s0.2).1 ι x (emitBerkowitzAdj s0.1 s0.2).2) i j := rfl
    rw [hev, haS.2.2.1, h0S.2.2.1]

/-! ## Section 3: `DET ∈ VNC² ⊆ VP` and Boolean `DET_{𝔽₂} ∈ NC²` -/

/-- `O(log² n)` depth growth predicate `f n ≤ C * (Nat.log2 (n + 2) + 1)^2`. -/
def IsLog2DepthBounded (f : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ n : Nat, f n ≤ C * (Nat.log2 (n + 2) + 1) ^ 2

/-- **Valiant's Algebraic Class `VNC²` (`InVNC2 R P`):**
Division-free polynomial-size, polynomial-degree, `O(log² n)`-depth algebraic circuit families. -/
def InVNC2 (R : Type) [CommRing R] (P : PolyFamily R) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit R (P.numVars n)) (cs ks cd kd cdep : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).formalDegree ≤ cd * (n + 2) ^ kd) ∧
    (∀ n : Nat, (C n).depth ≤ cdep * (Nat.log2 (n + 2) + 1) ^ 2) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- **Inclusion `VNC² ⊆ VP` (`inVNC2_subset_inVP`):**
Every polynomial family in `InVNC2 R` belongs to Valiant's class `InVP R`. -/
theorem inVNC2_subset_inVP {R : Type} [CommRing R] {P : PolyFamily R}
    (h : InVNC2 R P) : InVP R P := by
  obtain ⟨hv, C, cs, ks, cd, kd, _, hsz, hdeg, _, hcomp⟩ := h
  exact ⟨hv, C, cs, ks, cd, kd, hsz, hdeg, hcomp⟩

/-- **`DET ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`):**
Over every commutative ring `R`, the `n × n` determinant family `detFamily R` belongs to
`InVNC2 R` (witnessed by `berkowitzDetCirc R n` of size `≤ 18 * (n + 2)^5` and depth
`≤ 10 * (Nat.log2 (n + 2) + 1)^2`) and hence to `InVP R`. -/
theorem det_in_log2_depth_vp (R : Type) [CommRing R] :
    InVNC2 R (detFamily R) ∧ InVP R (detFamily R) := by
  have hvnc2 : InVNC2 R (detFamily R) := by
    refine ⟨⟨1, 2, fun n => by
        dsimp only [detFamily]
        have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
        omega⟩,
      fun n => berkowitzDetCirc R n, 18, 5, 8, 2, 10,
      fun n => (berkowitzDetCirc_computes_det R n).1,
      fun n => (berkowitzDetCirc_computes_det R n).2.2.1,
      fun n => (berkowitzDetCirc_computes_det R n).2.1,
      fun n => (berkowitzDetCirc_computes_det R n).2.2.2⟩
  exact ⟨hvnc2, inVNC2_subset_inVP hvnc2⟩

/-- Fan-in-2 De Morgan Boolean DAG gate (`const`, `var`, `not`, `and`, `or`). -/
inductive BoolNC2Gate (V : Nat) : Type where
  | const (b : Bool)
  | var (v : Fin V)
  | not (i : Nat)
  | and (i j : Nat)
  | or (i j : Nat)

/-- Evaluate a single `BoolNC2Gate` given input `x` and prior gate values `vals`. -/
def evalBoolGate {V : Nat} (x : Fin V → Bool) (vals : List Bool) : BoolNC2Gate V → Bool
  | .const b => b
  | .var v => x v
  | .not i => !(vals.getD i false)
  | .and i j => (vals.getD i false) && (vals.getD j false)
  | .or i j => (vals.getD i false) || (vals.getD j false)

/-- Evaluate a list of `BoolNC2Gate`s sequentially. -/
def evalBoolGates {V : Nat} (x : Fin V → Bool) (vals : List Bool) :
    List (BoolNC2Gate V) → List Bool
  | [] => vals
  | g :: gs => evalBoolGates x (vals ++ [evalBoolGate x vals g]) gs

/-- Syntactic depth of a single `BoolNC2Gate` (`const` and `var` have depth `0`). -/
def evalBoolGateDepth {V : Nat} (ds : List Nat) : BoolNC2Gate V → Nat
  | .const _ => 0
  | .var _ => 0
  | .not i => ds.getD i 0 + 1
  | .and i j => max (ds.getD i 0) (ds.getD j 0) + 1
  | .or i j => max (ds.getD i 0) (ds.getD j 0) + 1

/-- Accumulate syntactic gate depths across a `BoolNC2Gate` list. -/
def evalBoolGateDepths {V : Nat} (ds : List Nat) : List (BoolNC2Gate V) → List Nat
  | [] => ds
  | g :: gs => evalBoolGateDepths (ds ++ [evalBoolGateDepth ds g]) gs

/-- Fan-in-2 De Morgan Boolean DAG circuit over `V` Boolean inputs. -/
structure BoolNC2Circuit (V : Nat) : Type where
  gates : List (BoolNC2Gate V)
  out : Nat

/-- Positive syntactic size `gates.length + 1` of a `BoolNC2Circuit`. -/
def BoolNC2Circuit.size {V : Nat} (C : BoolNC2Circuit V) : Nat :=
  C.gates.length + 1

/-- Syntactic circuit depth of the output wire of `C : BoolNC2Circuit V`. -/
def BoolNC2Circuit.depth {V : Nat} (C : BoolNC2Circuit V) : Nat :=
  (evalBoolGateDepths [] C.gates).getD C.out 0

/-- Boolean evaluation of `C : BoolNC2Circuit V` on `x : Fin V → Bool`. -/
def BoolNC2Circuit.eval {V : Nat} (C : BoolNC2Circuit V) (x : Fin V → Bool) : Bool :=
  (evalBoolGates x [] C.gates).getD C.out false

private theorem evalBoolGates_append {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs₁ gs₂ : List (BoolNC2Gate V)) :
    evalBoolGates x vals (gs₁ ++ gs₂) = evalBoolGates x (evalBoolGates x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => exact ih (vals ++ [evalBoolGate x vals g])

private theorem evalBoolGates_length {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs : List (BoolNC2Gate V)) :
    (evalBoolGates x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBoolGates, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalBoolGates_prefix_getD {V : Nat} (x : Fin V → Bool) (vals : List Bool)
    (gs : List (BoolNC2Gate V)) (i : Nat) (hi : i < vals.length) :
    (evalBoolGates x vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (vals ++ [evalBoolGate x vals g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalBoolGates, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalBoolGateDepths_append {V : Nat} (ds : List Nat)
    (gs₁ gs₂ : List (BoolNC2Gate V)) :
    evalBoolGateDepths ds (gs₁ ++ gs₂) = evalBoolGateDepths (evalBoolGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalBoolGateDepth ds g])

private theorem evalBoolGateDepths_length {V : Nat} (ds : List Nat) (gs : List (BoolNC2Gate V)) :
    (evalBoolGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalBoolGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalBoolGateDepths_prefix_getD {V : Nat} (ds : List Nat)
    (gs : List (BoolNC2Gate V)) (i : Nat) (hi : i < ds.length) :
    (evalBoolGateDepths ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (ds ++ [evalBoolGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalBoolGateDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Map wire index `w` at step `k` into the 5-gate-per-step Boolean encoding (`0` is seeded `false`). -/
def f2BoolWire (k w : Nat) : Nat :=
  if w < k then 1 + 5 * w + 4 else 0

/-- Compile a single `AlgGate (ZMod 2) V` at step `k` into a fixed 5-gate De Morgan block. -/
def compileF2GateBlock {V : Nat} (k : Nat) : AlgGate (ZMod 2) V → List (BoolNC2Gate V)
  | .const c =>
      [.const false, .const false, .const false, .const false, .const (decide (c = 1))]
  | .var v =>
      [.const false, .const false, .const false, .const false, .var v]
  | .mul i j =>
      [.const false, .const false, .const false, .const false,
       .and (f2BoolWire k i) (f2BoolWire k j)]
  | .add i j =>
      let wi := f2BoolWire k i
      let wj := f2BoolWire k j
      let B := 1 + 5 * k
      [.not wi, .not wj, .and wi (B + 1), .and B wj, .or (B + 2) (B + 3)]

/-- Sequentially compile a list of `AlgGate (ZMod 2) V`s starting at step `k`. -/
def compileF2Gates {V : Nat} (k : Nat) : List (AlgGate (ZMod 2) V) → List (BoolNC2Gate V)
  | [] => []
  | g :: gs => compileF2GateBlock k g ++ compileF2Gates (k + 1) gs

/-- **Algebraic-to-Boolean `NC²` Circuit Compiler over `ZMod 2` (`algCircuitF2ToBoolCircuit`):**
Translates any `AlgCircuit (ZMod 2) V` into a fan-in-2 De Morgan `BoolNC2Circuit V` with at most
`5×` size overhead and `3×` depth overhead. -/
def algCircuitF2ToBoolCircuit {V : Nat} (C : AlgCircuit (ZMod 2) V) : BoolNC2Circuit V where
  gates := BoolNC2Gate.const false :: compileF2Gates 0 C.gates
  out := f2BoolWire C.gates.length C.out

private theorem zmod2_mul_eq_one_iff (a b : ZMod 2) :
    decide (a * b = 1) = (decide (a = 1) && decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_add_eq_one_iff (a b : ZMod 2) :
    decide (a + b = 1) =
      ((decide (a = 1) && !decide (b = 1)) || (!decide (a = 1) && decide (b = 1))) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem compileF2Gates_length {V : Nat} :
    ∀ (gs : List (AlgGate (ZMod 2) V)) (k : Nat),
      (compileF2Gates k gs).length = 5 * gs.length
  | [], _ => rfl
  | g :: gs, k => by
      rw [compileF2Gates, List.length_append, compileF2Gates_length gs (k + 1)]
      cases g <;> simp [compileF2GateBlock] <;> omega

private theorem getD_append_offset {α : Type} (xs ys : List α) (j : Nat) (_hj : j < ys.length)
    (d : α) : (xs ++ ys).getD (xs.length + j) d = ys.getD j d := by
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right xs.length j), Nat.add_sub_cancel_left]

private theorem evalAlgGates_len {R S : Type} [Zero S] [Add S] [Mul S] {V : Nat}
    (cm : R → S) (vm : Fin V → S) (vals : List S) (gs : List (AlgGate R V)) :
    (evalAlgGates cm vm vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalAlgGates, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem compileF2GateBlock_spec {V : Nat} (x : Fin V → Bool) (k : Nat)
    (g : AlgGate (ZMod 2) V) (aVals : List (ZMod 2)) (aDs : List Nat)
    (bVals : List Bool) (bDs : List Nat)
    (ha_len : aVals.length = k) (had_len : aDs.length = k)
    (hb_len : bVals.length = 1 + 5 * k) (hbd_len : bDs.length = 1 + 5 * k)
    (hb0_val : bVals.getD 0 false = false) (hb0_dep : bDs.getD 0 0 = 0)
    (hinv_val : ∀ u < k, bVals.getD (1 + 5 * u + 4) false = decide (aVals.getD u 0 = 1))
    (hinv_dep : ∀ u < k, bDs.getD (1 + 5 * u + 4) 0 ≤ 3 * aDs.getD u 0) :
    let blk := compileF2GateBlock k g
    let bVals' := evalBoolGates x bVals blk
    let bDs' := evalBoolGateDepths bDs blk
    let aVal := evalAlgGate (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) aVals g
    let aDep := evalGateDepth aDs g
    bVals'.getD 0 false = false ∧
    bDs'.getD 0 0 = 0 ∧
    (∀ u < k, bVals'.getD (1 + 5 * u + 4) false = decide (aVals.getD u 0 = 1)) ∧
    (∀ u < k, bDs'.getD (1 + 5 * u + 4) 0 ≤ 3 * aDs.getD u 0) ∧
    bVals'.getD (1 + 5 * k + 4) false = decide (aVal = 1) ∧
    bDs'.getD (1 + 5 * k + 4) 0 ≤ 3 * aDep := by
  have hwire_lt : ∀ w : Nat, f2BoolWire k w < bVals.length := by
    intro w; dsimp only [f2BoolWire]; rw [hb_len]; split_ifs <;> omega
  have hwire_lt_d : ∀ w : Nat, f2BoolWire k w < bDs.length := by
    intro w; dsimp only [f2BoolWire]; rw [hbd_len]; split_ifs <;> omega
  have hwire_val : ∀ w : Nat,
      bVals.getD (f2BoolWire k w) false = decide (aVals.getD w 0 = 1) := by
    intro w; dsimp only [f2BoolWire]
    by_cases hw : w < k
    · rw [ite_pos hw]; exact hinv_val w hw
    · rw [ite_neg hw, hb0_val]
      have hge : aVals.length ≤ w := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  have hwire_dep : ∀ w : Nat, bDs.getD (f2BoolWire k w) 0 ≤ 3 * aDs.getD w 0 := by
    intro w; dsimp only [f2BoolWire]
    by_cases hw : w < k
    · rw [ite_pos hw]; exact hinv_dep w hw
    · rw [ite_neg hw, hb0_dep]; exact Nat.zero_le _
  have h0_pres_v : (evalBoolGates x bVals (compileF2GateBlock k g)).getD 0 false = false := by
    rw [evalBoolGates_prefix_getD _ _ _ 0 (by omega)]; exact hb0_val
  have h0_pres_d : (evalBoolGateDepths bDs (compileF2GateBlock k g)).getD 0 0 = 0 := by
    rw [evalBoolGateDepths_prefix_getD _ _ 0 (by omega)]; exact hb0_dep
  have hu_pres_v : ∀ u < k,
      (evalBoolGates x bVals (compileF2GateBlock k g)).getD (1 + 5 * u + 4) false =
        decide (aVals.getD u 0 = 1) := by
    intro u hu
    rw [evalBoolGates_prefix_getD _ _ _ (1 + 5 * u + 4) (by omega)]
    exact hinv_val u hu
  have hu_pres_d : ∀ u < k,
      (evalBoolGateDepths bDs (compileF2GateBlock k g)).getD (1 + 5 * u + 4) 0 ≤
        3 * aDs.getD u 0 := by
    intro u hu
    rw [evalBoolGateDepths_prefix_getD _ _ (1 + 5 * u + 4) (by omega)]
    exact hinv_dep u hu
  refine ⟨h0_pres_v, h0_pres_d, hu_pres_v, hu_pres_d, ?_, ?_⟩
  · cases g with
    | const c =>
        dsimp only [compileF2GateBlock, evalBoolGates, evalBoolGate, evalAlgGate, RingHom.id_apply]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bVals
          [false, false, false, false, decide (c = 1)] 4 (by simp) false
        rw [hb_len] at hout; exact hout
    | var v =>
        dsimp only [compileF2GateBlock, evalBoolGates, evalBoolGate, evalAlgGate]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bVals [false, false, false, false, x v] 4 (by simp) false
        rw [hb_len] at hout; rw [hout]
        change x v = decide ((if x v = true then (1 : ZMod 2) else 0) = 1)
        cases x v <;> decide
    | mul i j =>
        dsimp only [compileF2GateBlock, evalBoolGates, evalBoolGate, evalAlgGate]
        have hgi : (bVals ++ [false] ++ [false] ++ [false] ++ [false]).getD (f2BoolWire k i) false =
            bVals.getD (f2BoolWire k i) false := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt i)]
        have hgj : (bVals ++ [false] ++ [false] ++ [false] ++ [false]).getD (f2BoolWire k j) false =
            bVals.getD (f2BoolWire k j) false := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt j)]
        rw [hgi, hgj]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bVals
          [false, false, false, false,
           bVals.getD (f2BoolWire k i) false && bVals.getD (f2BoolWire k j) false]
          4 (by simp) false
        rw [hb_len] at hout
        rw [hout, hwire_val i, hwire_val j, ← zmod2_mul_eq_one_iff]; rfl
    | add i j =>
        dsimp only [compileF2GateBlock, evalBoolGates, evalBoolGate, evalAlgGate]
        let vi := bVals.getD (f2BoolWire k i) false
        let vj := bVals.getD (f2BoolWire k j) false
        have h0_i : bVals.getD (f2BoolWire k i) false = vi := rfl
        have h1_j : (bVals ++ [!vi]).getD (f2BoolWire k j) false = vj := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hwire_lt j)]; rfl
        have h2_i : (bVals ++ [!vi] ++ [!vj]).getD (f2BoolWire k i) false = vi := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt i)]; rfl
        have h2_nj : (bVals ++ [!vi] ++ [!vj]).getD (1 + 5 * k + 1) false = !vj := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bVals [!vi, !vj] 1 (by simp) false
          rw [hb_len] at this; exact this
        have h3_ni : (bVals ++ [!vi] ++ [!vj] ++ [vi && !vj]).getD (1 + 5 * k) false = !vi := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bVals [!vi, !vj, vi && !vj] 0 (by simp) false
          rw [hb_len] at this; exact this
        have h3_j : (bVals ++ [!vi] ++ [!vj] ++ [vi && !vj]).getD (f2BoolWire k j) false = vj := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt j)]; rfl
        rw [h0_i, h1_j, h2_i, h2_nj, h3_ni, h3_j]
        have h4_l :
            (bVals ++ [!vi] ++ [!vj] ++ [vi && !vj] ++ [!vi && vj]).getD (1 + 5 * k + 2) false =
              (vi && !vj) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bVals [!vi, !vj, vi && !vj, !vi && vj] 2 (by simp) false
          rw [hb_len] at this; exact this
        have h4_r :
            (bVals ++ [!vi] ++ [!vj] ++ [vi && !vj] ++ [!vi && vj]).getD (1 + 5 * k + 3) false =
              (!vi && vj) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bVals [!vi, !vj, vi && !vj, !vi && vj] 3 (by simp) false
          rw [hb_len] at this; exact this
        rw [h4_l, h4_r]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bVals
          [!vi, !vj, vi && !vj, !vi && vj, (vi && !vj) || (!vi && vj)] 4 (by simp) false
        rw [hb_len] at hout
        rw [hout]
        dsimp only [vi, vj]
        rw [hwire_val i, hwire_val j, ← zmod2_add_eq_one_iff]; rfl
  · cases g with
    | const c =>
        dsimp only [compileF2GateBlock, evalBoolGateDepths, evalBoolGateDepth, evalGateDepth]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bDs [0, 0, 0, 0, 0] 4 (by simp) 0
        rw [hbd_len] at hout; rw [hout]; exact Nat.zero_le _
    | var v =>
        dsimp only [compileF2GateBlock, evalBoolGateDepths, evalBoolGateDepth, evalGateDepth]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bDs [0, 0, 0, 0, 0] 4 (by simp) 0
        rw [hbd_len] at hout; rw [hout]; exact Nat.zero_le _
    | mul i j =>
        dsimp only [compileF2GateBlock, evalBoolGateDepths, evalBoolGateDepth, evalGateDepth]
        have hgi : (bDs ++ [0] ++ [0] ++ [0] ++ [0]).getD (f2BoolWire k i) 0 =
            bDs.getD (f2BoolWire k i) 0 := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt_d i)]
        have hgj : (bDs ++ [0] ++ [0] ++ [0] ++ [0]).getD (f2BoolWire k j) 0 =
            bDs.getD (f2BoolWire k j) 0 := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt_d j)]
        rw [hgi, hgj]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hout := getD_append_offset bDs
          [0, 0, 0, 0, max (bDs.getD (f2BoolWire k i) 0) (bDs.getD (f2BoolWire k j) 0) + 1]
          4 (by simp) 0
        rw [hbd_len] at hout; rw [hout]
        change max (bDs.getD (f2BoolWire k i) 0) (bDs.getD (f2BoolWire k j) 0) + 1 ≤ _
        have hdi := hwire_dep i; have hdj := hwire_dep j
        omega
    | add i j =>
        dsimp only [compileF2GateBlock, evalBoolGateDepths, evalBoolGateDepth, evalGateDepth]
        let di := bDs.getD (f2BoolWire k i) 0
        let dj := bDs.getD (f2BoolWire k j) 0
        have h0_i : bDs.getD (f2BoolWire k i) 0 = di := rfl
        have h1_j : (bDs ++ [di + 1]).getD (f2BoolWire k j) 0 = dj := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hwire_lt_d j)]; rfl
        have h2_i : (bDs ++ [di + 1] ++ [dj + 1]).getD (f2BoolWire k i) 0 = di := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt_d i)]; rfl
        have h2_nj : (bDs ++ [di + 1] ++ [dj + 1]).getD (1 + 5 * k + 1) 0 = dj + 1 := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bDs [di + 1, dj + 1] 1 (by simp) 0
          rw [hbd_len] at this; exact this
        have h3_ni :
            (bDs ++ [di + 1] ++ [dj + 1] ++ [max di (dj + 1) + 1]).getD (1 + 5 * k) 0 =
              di + 1 := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bDs [di + 1, dj + 1, max di (dj + 1) + 1] 0 (by simp) 0
          rw [hbd_len] at this; exact this
        have h3_j :
            (bDs ++ [di + 1] ++ [dj + 1] ++ [max di (dj + 1) + 1]).getD (f2BoolWire k j) 0 =
              dj := by
          simp only [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hwire_lt_d j)]; rfl
        rw [h0_i, h1_j, h2_i, h2_nj, h3_ni, h3_j]
        let d2 := max di (dj + 1) + 1
        let d3 := max (di + 1) dj + 1
        have h4_l :
            (bDs ++ [di + 1] ++ [dj + 1] ++ [d2] ++ [d3]).getD (1 + 5 * k + 2) 0 = d2 := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bDs [di + 1, dj + 1, d2, d3] 2 (by simp) 0
          rw [hbd_len] at this; exact this
        have h4_r :
            (bDs ++ [di + 1] ++ [dj + 1] ++ [d2] ++ [d3]).getD (1 + 5 * k + 3) 0 = d3 := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bDs [di + 1, dj + 1, d2, d3] 3 (by simp) 0
          rw [hbd_len] at this; exact this
        rw [h4_l, h4_r]
        have hout :
            (bDs ++ [di + 1] ++ [dj + 1] ++ [d2] ++ [d3] ++ [max d2 d3 + 1]).getD
              (1 + 5 * k + 4) 0 = max d2 d3 + 1 := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          have := getD_append_offset bDs [di + 1, dj + 1, d2, d3, max d2 d3 + 1] 4 (by simp) 0
          rw [hbd_len] at this; exact this
        rw [hout]
        have hdi := hwire_dep i; have hdj := hwire_dep j
        dsimp only [d2, d3, di, dj] at *
        omega

private theorem compileF2Gates_spec {V : Nat} (x : Fin V → Bool) :
    ∀ (gs : List (AlgGate (ZMod 2) V)) (k : Nat)
      (aVals : List (ZMod 2)) (aDs : List Nat) (bVals : List Bool) (bDs : List Nat),
      aVals.length = k → aDs.length = k →
      bVals.length = 1 + 5 * k → bDs.length = 1 + 5 * k →
      bVals.getD 0 false = false → bDs.getD 0 0 = 0 →
      (∀ u < k, bVals.getD (1 + 5 * u + 4) false = decide (aVals.getD u 0 = 1)) →
      (∀ u < k, bDs.getD (1 + 5 * u + 4) 0 ≤ 3 * aDs.getD u 0) →
      let bValsF := evalBoolGates x bVals (compileF2Gates k gs)
      let bDsF := evalBoolGateDepths bDs (compileF2Gates k gs)
      let aValsF := evalAlgGates (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) aVals gs
      let aDsF := evalGateDepths aDs gs
      bValsF.getD 0 false = false ∧
      bDsF.getD 0 0 = 0 ∧
      (∀ u < k + gs.length, bValsF.getD (1 + 5 * u + 4) false = decide (aValsF.getD u 0 = 1)) ∧
      (∀ u < k + gs.length, bDsF.getD (1 + 5 * u + 4) 0 ≤ 3 * aDsF.getD u 0)
  | [], k, aVals, aDs, bVals, bDs, _, _, _, _, hb0_v, hb0_d, hinv_v, hinv_d => by
      dsimp only [compileF2Gates, evalBoolGates, evalBoolGateDepths, evalAlgGates, evalGateDepths,
        List.length_nil]
      rw [Nat.add_zero]
      exact ⟨hb0_v, hb0_d, hinv_v, hinv_d⟩
  | g :: gs, k, aVals, aDs, bVals, bDs, ha_l, had_l, hb_l, hbd_l, hb0_v, hb0_d, hinv_v, hinv_d => by
      dsimp only [compileF2Gates, evalAlgGates, evalGateDepths]
      rw [evalBoolGates_append, evalBoolGateDepths_append]
      have hstep := compileF2GateBlock_spec x k g aVals aDs bVals bDs ha_l had_l hb_l hbd_l
        hb0_v hb0_d hinv_v hinv_d
      let blk := compileF2GateBlock k g
      let bVals1 := evalBoolGates x bVals blk
      let bDs1 := evalBoolGateDepths bDs blk
      let aVal := evalAlgGate (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) aVals g
      let aDep := evalGateDepth aDs g
      have hblk_len : blk.length = 5 := by cases g <;> rfl
      have ha_l1 : (aVals ++ [aVal]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, ha_l]
      have had_l1 : (aDs ++ [aDep]).length = k + 1 := by
        rw [List.length_append, List.length_singleton, had_l]
      have hb_l1 : bVals1.length = 1 + 5 * (k + 1) := by
        dsimp only [bVals1]; rw [evalBoolGates_length, hb_l, hblk_len]; omega
      have hbd_l1 : bDs1.length = 1 + 5 * (k + 1) := by
        dsimp only [bDs1]; rw [evalBoolGateDepths_length, hbd_l, hblk_len]; omega
      have hinv_v1 : ∀ u < k + 1,
          bVals1.getD (1 + 5 * u + 4) false = decide ((aVals ++ [aVal]).getD u 0 = 1) := by
        intro u hu
        by_cases huk : u < k
        · have hu_lt : u < aVals.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
          exact hstep.2.2.1 u huk
        · have hueq : u = k := by omega
          subst hueq
          have ha_end := getD_append_offset aVals [aVal] 0 (by simp) 0
          rw [ha_l, Nat.add_zero] at ha_end
          rw [ha_end]; exact hstep.2.2.2.2.1
      have hinv_d1 : ∀ u < k + 1,
          bDs1.getD (1 + 5 * u + 4) 0 ≤ 3 * (aDs ++ [aDep]).getD u 0 := by
        intro u hu
        by_cases huk : u < k
        · have hu_lt : u < aDs.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
          exact hstep.2.2.2.1 u huk
        · have hueq : u = k := by omega
          subst hueq
          have hd_end := getD_append_offset aDs [aDep] 0 (by simp) 0
          rw [had_l, Nat.add_zero] at hd_end
          rw [hd_end]; exact hstep.2.2.2.2.2
      have ih := compileF2Gates_spec x gs (k + 1) (aVals ++ [aVal]) (aDs ++ [aDep])
        bVals1 bDs1 ha_l1 had_l1 hb_l1 hbd_l1 hstep.1 hstep.2.1 hinv_v1 hinv_d1
      have hlen_eq : k + (g :: gs).length = k + 1 + gs.length := by
        simp only [List.length_cons]; omega
      rw [hlen_eq]
      exact ih

/-- Exactness, `5×` size bound, and `3×` depth bound for `algCircuitF2ToBoolCircuit`. -/
theorem algCircuitF2ToBoolCircuit_spec {V : Nat} (C : AlgCircuit (ZMod 2) V) :
    (algCircuitF2ToBoolCircuit C).size ≤ 5 * C.size ∧
    (algCircuitF2ToBoolCircuit C).depth ≤ 3 * C.depth ∧
    ∀ x : Fin V → Bool,
      (algCircuitF2ToBoolCircuit C).eval x =
        decide (C.evalHom (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) = 1) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · dsimp only [algCircuitF2ToBoolCircuit, BoolNC2Circuit.size, AlgCircuit.size]
    rw [List.length_cons, compileF2Gates_length]; omega
  · dsimp only [algCircuitF2ToBoolCircuit, BoolNC2Circuit.depth, AlgCircuit.depth,
      evalBoolGateDepths, evalBoolGateDepth, List.nil_append]
    have hsp := compileF2Gates_spec (fun _ => false) C.gates 0 [] [] [false] [0]
      rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
    dsimp only [f2BoolWire]
    by_cases hout : C.out < C.gates.length
    · rw [ite_pos hout]
      exact hsp.2.2.2 C.out (by omega)
    · rw [ite_neg hout, hsp.2.1]; exact Nat.zero_le _
  · dsimp only [algCircuitF2ToBoolCircuit, BoolNC2Circuit.eval, AlgCircuit.evalHom,
      evalBoolGates, evalBoolGate, List.nil_append]
    have hsp := compileF2Gates_spec x C.gates 0 [] [] [false] [0]
      rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
    dsimp only [f2BoolWire]
    by_cases hout : C.out < C.gates.length
    · rw [ite_pos hout]
      exact hsp.2.2.1 C.out (by omega)
    · rw [ite_neg hout, hsp.1]
      have hlen :
          (evalAlgGates (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) [] C.gates).length =
            C.gates.length := by
        have := evalAlgGates_len (RingHom.id (ZMod 2))
          (fun v => if x v then (1 : ZMod 2) else 0) [] C.gates
        simpa using this
      have hge :
          (evalAlgGates (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0) [] C.gates).length ≤
            C.out := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      decide

/-- **Boolean Complexity Class `NC²` (`InBoolNC2`):**
Boolean function families `f : (n : Nat) → (Fin (vars n) → Bool) → Bool` computed by fan-in-2
De Morgan circuits of polynomial size and `O(log² n)` depth. -/
def InBoolNC2 (vars : Nat → Nat) (f : (n : Nat) → (Fin (vars n) → Bool) → Bool) : Prop :=
  IsPolyBounded vars ∧
  ∃ (C : (n : Nat) → BoolNC2Circuit (vars n)) (cs ks cdep : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).depth ≤ cdep * (Nat.log2 (n + 2) + 1) ^ 2) ∧
    (∀ (n : Nat) (x : Fin (vars n) → Bool), (C n).eval x = f n x)

/-- Boolean determinant predicate over `𝔽₂ = ZMod 2` on `n × n` `{0, 1}`-matrices. -/
def detF2Bool (n : Nat) (x : Fin (n * n) → Bool) : Bool :=
  decide ((Matrix.of fun i j : Fin n => if x (flatMatIdx i j) then (1 : ZMod 2) else 0).det = 1)

/-- **`DET_{𝔽₂} ∈ NC²` (`detF2_in_NC2`):**
Computing the `𝔽₂`-determinant of an `n × n` Boolean matrix belongs to `InBoolNC2` with fan-in-2
De Morgan circuit size `≤ 90 * (n + 2)^5` and depth `≤ 30 * (Nat.log2 (n + 2) + 1)^2`. -/
theorem detF2_in_NC2 : InBoolNC2 (fun n => n * n) detF2Bool := by
  refine ⟨⟨1, 2, fun n => by
      dsimp only
      have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    fun n => algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n),
    90, 5, 30, fun n => ?_, fun n => ?_, fun n x => ?_⟩
  · have hb := algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) n)
    have hd := (berkowitzDetCirc_computes_det (ZMod 2) n).1
    calc (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)).size
        ≤ 5 * (berkowitzDetCirc (ZMod 2) n).size := hb.1
      _ ≤ 5 * (18 * (n + 2) ^ 5) := Nat.mul_le_mul_left 5 hd
      _ = 90 * (n + 2) ^ 5 := by ring
  · have hb := algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) n)
    have hd := (berkowitzDetCirc_computes_det (ZMod 2) n).2.1
    calc (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)).depth
        ≤ 3 * (berkowitzDetCirc (ZMod 2) n).depth := hb.2.1
      _ ≤ 3 * (10 * (Nat.log2 (n + 2) + 1) ^ 2) := Nat.mul_le_mul_left 3 hd
      _ = 30 * (Nat.log2 (n + 2) + 1) ^ 2 := by ring
  · have hb := algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) n)
    have hcomp :
        (berkowitzDetCirc (ZMod 2) n).evalHom (RingHom.id (ZMod 2))
          (fun v => if x v then 1 else 0) =
        (detFamily (ZMod 2)).evalHom (RingHom.id (ZMod 2)) n (fun v => if x v then 1 else 0) :=
      (berkowitzDetCirc_computes_det (ZMod 2) n).2.2.2
        (RingHom.id (ZMod 2)) (fun v => if x v then 1 else 0)
    rw [hb.2.2 x, hcomp]
    rfl

end PNP.BerkowitzNC2Determinant
