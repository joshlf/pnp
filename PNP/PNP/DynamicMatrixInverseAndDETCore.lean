/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkowitzNC2DeterminantCore
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dynamic Matrix Inverse, Sherman–Morrison–Woodbury, Matrix Determinant Lemma, and `BNS '19` Reductions

This module formalizes the algebraic core of dynamic matrix inverse, dynamic determinant, and
dynamic reachability following van den Brand–Nanongkai–Saranurak (FOCS 2019), together with the
mandatory invertibility guard `1 + vᵀ A⁻¹ u ≠ 0` (including an explicit `ZMod p` counterexample
where `1 + vᵀ A⁻¹ u = 0 (mod p)` kills invertibility) and algebraic bridges to the repository's
`BerkowitzNC2DeterminantCore` (`DET ∈ VNC² ⊆ VP`, `DET_{𝔽₂} ∈ NC²`) and
`Mulmuley87ArbitraryFieldRankNC2Core` (`Rank_F` via Mulmuley's weighted block polynomial).

## Main Results

1. **Rank-1 Updates, Sherman–Morrison, and Woodbury Formulas over Arbitrary Fields (`Section 1`):**
   - Outer product `rankOneMat u v := Matrix.of (fun i j => u i * v j)` (`u vᵀ`) and rank-1 update
     `rankOneUpdate A u v := A + rankOneMat u v`.
   - **Sherman–Morrison Identity (`sherman_morrison_mul_left`, `sherman_morrison_mul_right`,
     `sherman_morrison_inv`):**
     Under the explicit invertibility hypotheses `IsUnit A.det` and `1 + dotProduct v (A⁻¹ *ᵥ u) ≠ 0`,
     `(A + u vᵀ)⁻¹ = A⁻¹ - (1 + vᵀ A⁻¹ u)⁻¹ • (A⁻¹ u) (vᵀ A⁻¹)` holds over EVERY field `F`
     (including prime fields `ZMod p` with `[Fact (Nat.Prime p)]`).
   - **General Rank-`k` Woodbury Matrix Identity (`woodbury_mul_right`, `woodbury_inv`):**
     For `U : Matrix (Fin n) (Fin k) F`, `V : Matrix (Fin k) (Fin n) F`, `IsUnit A.det`, and
     `IsUnit (1 + V * A⁻¹ * U).det` (the exact rank-`k` invertibility guard!),
     `(A + U V)⁻¹ = A⁻¹ - A⁻¹ U (1 + V A⁻¹ U)⁻¹ V A⁻¹`.
   - **Matrix Determinant Lemma (`matrix_determinant_lemma`, `rankOneUpdate_isUnit_det_iff`):**
     Proves `det(A + u vᵀ) = det(A) * (1 + vᵀ A⁻¹ u)` unconditionally for any invertible `A` over
     any field `F` (via the `(n + 1) × (n + 1)` Schur complement block factorization), and deduces
     the exact equivalence:
       `IsUnit (A + u vᵀ).det ↔ 1 + vᵀ A⁻¹ u ≠ 0`.

2. **Mandatory `ZMod p` Singular Counterexamples (`Section 2`):**
   - **Over `𝔽₅ = ZMod 5` (`zmod5_sherman_morrison_guard_violation`):**
     Explicit `2 × 2` invertible matrix `A = diag(1, 2)` (`det A = 2 ≠ 0 (mod 5)`) and rank-1
     update `u = [2, 1]`, `v = [2, 0]` where `1 + vᵀ A⁻¹ u = 1 + 4 = 5 ≡ 0 (mod 5)`, proving
     `det(A + u vᵀ) = 0 (mod 5)` and `¬ IsUnit (A + u vᵀ).det` — demonstrating why the
     `1 + vᵀ A⁻¹ u ≠ 0 (mod p)` guard is both necessary and sharp.
   - **Over `𝔽₂ = ZMod 2` (`zmod2_sherman_morrison_guard_violation`):**
     Explicit `2 × 2` witness `A = I₂`, `u = [1, 0]`, `v = [1, 0]` with
     `1 + vᵀ A⁻¹ u = 1 + 1 = 0 (mod 2)` and `det(A + u vᵀ) = 0 (mod 2)`.
   - **Non-singular `𝔽₅` Sherman–Morrison verification (`zmod5_sherman_morrison_nonsingular_witness`):**
     Explicit kernel-checked witness where `1 + vᵀ A⁻¹ u = 2 ≠ 0 (mod 5)` and the Sherman–Morrison
     formula reproduces `(A + u vᵀ)⁻¹` entrywise.

3. **`BNS '19` Dynamic Matrix Inverse / Determinant / Reachability & Algebraic `OuMv` (`Section 3`):**
   - **Sankowski / `BNS '19` Algebraic Reachability via `(I - A)⁻¹`:**
     For a nilpotent adjacency matrix `A` (e.g., any DAG adjacency matrix, such as the `HKNS '15`
     4-layer graph where `A⁴ = 0`), proves `(1 - A) * (∑_{k < 4} A^k) = 1`, hence `1 - A` is
     invertible with exact inverse `I + A + A² + A³` (`nilpotent_four_inv_eq_series`).
   - **Exact Algebraic `OuMv` ↔ Dynamic Matrix Inverse Query (`bns19_oumv_via_dynamic_inverse`):**
     For any field `F` and matrix `M : Matrix (Fin n) (Fin n) F`, constructs the `(2n + 2) × (2n + 2)`
     strictly upper block-triangular nilpotent matrix `B(M, u, v)` (`B⁴ = 0`) whose inverse entry
     `((1 - B)⁻¹)_{src, sink}` equals the exact field bilinear form `uᵀ M v`
     (`bns19_block_inv_src_sink_eq_bilinear`)!
   - **Algebraic `OuMv` via Dynamic Determinant (`bns19_oumv_via_dynamic_det`):**
     Adding a single back-edge `sink → src` of weight `-1` (a rank-1 update!) yields a matrix whose
     determinant equals `1 + uᵀ M v`, proving `uᵀ M v ≠ 0 ↔ det(1 - B + e_{sink} e_{src}ᵀ) ≠ 1`.
   - **Bridge to `BerkowitzNC2DeterminantCore` and `Mulmuley87ArbitraryFieldRankNC2Core`
     (`bns19_berkowitz_mulmuley_bridge`):**
     Connects `det(A + u vᵀ)` directly to `berkowitzDetCirc F n` (size `≤ 18 (n + 2)^5`, depth
     `≤ 10 (log₂(n + 2) + 1)^2`), `det_in_log2_depth_vp`, `detF2_in_NC2`, and
     `mulmuley_rank_via_berkowitz_circuit` (rank of a rank-1 updated matrix via `VNC²` circuits).

## References

- Jan van den Brand, Danupon Nanongkai, and Thatchaphol Saranurak, *Dynamic Matrix Inverse:
  Improved Algorithms and Matching Conditional Lower Bounds*, FOCS 2019, pp. 456–467,
  `doi:10.1109/FOCS.2019.00036`.
- Monika Henzinger, Sebastian Krinninger, Danupon Nanongkai, and Thatchaphol Saranurak,
  *Unifying and Strengthening Hardness for Dynamic Problems via the Online Matrix-Vector
  Multiplication Conjecture*, STOC 2015, pp. 21–30, `doi:10.1145/2746539.2746609`.
- Stuart J. Berkowitz, *On computing the determinant in small parallel time using a small number
  of processors*, Information Processing Letters 18(3):147–150, 1984,
  `doi:10.1016/0020-0190(84)90018-8`.
- Ketan Mulmuley, *A fast parallel algorithm to compute the rank of a matrix over an arbitrary
  field*, Combinatorica 7(1):101–104, 1987, `doi:10.1007/BF02579205`.
-/

namespace PNP.DynamicMatrixInverseAndDETCore

open Matrix Finset

/-! ## Section 1: Rank-1 Updates, Sherman–Morrison–Woodbury, and Matrix Determinant Lemma -/

section FieldAlgebra

variable {F : Type*} [Field F]

/-- Rank-1 outer product matrix `(u vᵀ)_{i,j} = u i * v j`. -/
def rankOneMat {n : ℕ} (u v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => u i * v j

/-- Rank-1 matrix update `A ↦ A + u vᵀ`. -/
def rankOneUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  A + rankOneMat u v

/-- Scalar Sherman–Morrison denominator `1 + vᵀ A⁻¹ u`. -/
noncomputable def smDenom {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) : F :=
  1 + dotProduct v (A⁻¹ *ᵥ u)

/-- Explicit Sherman–Morrison candidate inverse
`A⁻¹ - (1 + vᵀ A⁻¹ u)⁻¹ • (A⁻¹ u) (vᵀ A⁻¹)`. -/
noncomputable def shermanMorrisonCandidate {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (u v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  A⁻¹ - (smDenom A u v)⁻¹ • rankOneMat (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹)

/-- Left multiplication of an outer product by a matrix: `M * (u vᵀ) = (M u) vᵀ`. -/
theorem mul_rankOneMat {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    M * rankOneMat u v = rankOneMat (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  congr 1
  ext k
  ring

/-- Right multiplication of an outer product by a matrix: `(u vᵀ) * M = u (vᵀ M)`. -/
theorem rankOneMat_mul {n : ℕ} (u v : Fin n → F) (M : Matrix (Fin n) (Fin n) F) :
    rankOneMat u v * M = rankOneMat u (v ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.vecMul, dotProduct]
  rw [Finset.mul_sum]
  congr 1
  ext k
  ring

/-- Product of two rank-1 outer products: `(u₁ v₁ᵀ) * (u₂ v₂ᵀ) = (v₁ᵀ u₂) • (u₁ v₂ᵀ)`. -/
theorem rankOneMat_mul_rankOneMat {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → F) :
    rankOneMat u₁ v₁ * rankOneMat u₂ v₂ = (dotProduct v₁ u₂) • rankOneMat u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, rankOneMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct]
  calc ∑ k : Fin n, u₁ i * v₁ k * (u₂ k * v₂ j)
      = ∑ k : Fin n, (v₁ k * u₂ k) * (u₁ i * v₂ j) := by
          congr 1; ext k; ring
    _ = (∑ k : Fin n, v₁ k * u₂ k) * (u₁ i * v₂ j) := (Finset.sum_mul _ _ _).symm

/-- Associativity of the bilinear scalar `vᵀ (A⁻¹ u) = (vᵀ A⁻¹) u`. -/
theorem dotProduct_mulVec_eq_vecMul_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (u v : Fin n → F) :
    dotProduct v (A *ᵥ u) = dotProduct (v ᵥ* A) u := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul]
  calc ∑ i : Fin n, v i * ∑ j : Fin n, A i j * u j
      = ∑ i : Fin n, ∑ j : Fin n, v i * A i j * u j := by
          congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
    _ = ∑ j : Fin n, ∑ i : Fin n, v i * A i j * u j := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin n, v i * A i j) * u j := by
          congr 1; ext j; rw [Finset.sum_mul]

/-- **Sherman–Morrison Right-Inverse Identity (`sherman_morrison_mul_right`):**
Assuming `IsUnit A.det` and the mandatory non-singularity guard `smDenom A u v ≠ 0`
(i.e. `1 + vᵀ A⁻¹ u ≠ 0`), `(A + u vᵀ) * shermanMorrisonCandidate A u v = 1`. -/
theorem sherman_morrison_mul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) (hguard : smDenom A u v ≠ 0) :
    rankOneUpdate A u v * shermanMorrisonCandidate A u v = 1 := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  unfold rankOneUpdate shermanMorrisonCandidate
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, Matrix.mul_smul, Matrix.mul_smul,
    mul_rankOneMat, hAu, rankOneMat_mul, rankOneMat_mul_rankOneMat]
  have hdot : dotProduct v (A⁻¹ *ᵥ u) = smDenom A u v - 1 := by
    unfold smDenom; ring
  rw [hdot, smul_smul]
  have hcancel : (smDenom A u v)⁻¹ * (smDenom A u v - 1) = 1 - (smDenom A u v)⁻¹ := by
    field_simp [hguard]
  rw [hcancel]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Sherman–Morrison Left-Inverse Identity (`sherman_morrison_mul_left`):**
Assuming `IsUnit A.det` and `1 + vᵀ A⁻¹ u ≠ 0`,
`shermanMorrisonCandidate A u v * (A + u vᵀ) = 1`. -/
theorem sherman_morrison_mul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) (hguard : smDenom A u v ≠ 0) :
    shermanMorrisonCandidate A u v * rankOneUpdate A u v = 1 := by
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hvA : (v ᵥ* A⁻¹) ᵥ* A = v := by
    rw [Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
  unfold rankOneUpdate shermanMorrisonCandidate
  rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, hAA, Matrix.smul_mul, Matrix.smul_mul,
    rankOneMat_mul, hvA, mul_rankOneMat, rankOneMat_mul_rankOneMat,
    ← dotProduct_mulVec_eq_vecMul_dotProduct]
  have hdot : dotProduct v (A⁻¹ *ᵥ u) = smDenom A u v - 1 := by
    unfold smDenom; ring
  rw [hdot, smul_smul]
  have hcancel : (smDenom A u v)⁻¹ * (smDenom A u v - 1) = 1 - (smDenom A u v)⁻¹ := by
    field_simp [hguard]
  rw [hcancel]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Sherman–Morrison Formula (`sherman_morrison_inv`):**
Over any field `F`, if `IsUnit A.det` and `1 + vᵀ A⁻¹ u ≠ 0`, then `A + u vᵀ` is invertible and
`(A + u vᵀ)⁻¹ = A⁻¹ - (1 + vᵀ A⁻¹ u)⁻¹ • (A⁻¹ u)(vᵀ A⁻¹)`. -/
theorem sherman_morrison_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) (hguard : smDenom A u v ≠ 0) :
    IsUnit (rankOneUpdate A u v).det ∧
    (rankOneUpdate A u v)⁻¹ = shermanMorrisonCandidate A u v := by
  have hR := sherman_morrison_mul_right A u v hA hguard
  have hdet_mul : (rankOneUpdate A u v).det * (shermanMorrisonCandidate A u v).det = 1 := by
    rw [← Matrix.det_mul, hR, Matrix.det_one]
  have hU : IsUnit (rankOneUpdate A u v).det :=
    IsUnit.of_mul_eq_one _ hdet_mul
  refine ⟨hU, ?_⟩
  have hinvL : (rankOneUpdate A u v)⁻¹ * rankOneUpdate A u v = 1 :=
    Matrix.nonsing_inv_mul _ hU
  calc (rankOneUpdate A u v)⁻¹
      = (rankOneUpdate A u v)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (rankOneUpdate A u v)⁻¹ * (rankOneUpdate A u v * shermanMorrisonCandidate A u v) := by
          rw [hR]
    _ = ((rankOneUpdate A u v)⁻¹ * rankOneUpdate A u v) * shermanMorrisonCandidate A u v :=
          (Matrix.mul_assoc _ _ _).symm
    _ = 1 * shermanMorrisonCandidate A u v := by rw [hinvL]
    _ = shermanMorrisonCandidate A u v := Matrix.one_mul _

/-- **General Rank-`k` Woodbury Candidate Inverse (`woodburyCandidate`):**
For `A : n × n`, `U : n × k`, `V : k × n`, defines
`A⁻¹ - A⁻¹ U (1 + V A⁻¹ U)⁻¹ V A⁻¹`. -/
noncomputable def woodburyCandidate {n k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (U : Matrix (Fin n) (Fin k) F) (V : Matrix (Fin k) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  A⁻¹ - A⁻¹ * U * (1 + V * A⁻¹ * U)⁻¹ * V * A⁻¹

/-- **Sherman–Morrison–Woodbury Right-Inverse Identity (`woodbury_mul_right`):**
Over any field `F`, if `A` is invertible (`IsUnit A.det`) and `C = 1 + V A⁻¹ U` is invertible
(`IsUnit C.det`), then `(A + U * V) * woodburyCandidate A U V = 1`. -/
theorem woodbury_mul_right {n k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (U : Matrix (Fin n) (Fin k) F) (V : Matrix (Fin k) (Fin n) F)
    (hA : IsUnit A.det) (hC : IsUnit (1 + V * A⁻¹ * U).det) :
    (A + U * V) * woodburyCandidate A U V = 1 := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  let C : Matrix (Fin k) (Fin k) F := 1 + V * A⁻¹ * U
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  unfold woodburyCandidate
  change (A + U * V) * (A⁻¹ - A⁻¹ * U * C⁻¹ * V * A⁻¹) = 1
  have h1 : A * (A⁻¹ - A⁻¹ * U * C⁻¹ * V * A⁻¹) = 1 - U * C⁻¹ * V * A⁻¹ := by
    rw [Matrix.mul_sub, hAA]
    congr 1
    calc A * (A⁻¹ * U * C⁻¹ * V * A⁻¹)
        = (A * A⁻¹) * U * C⁻¹ * V * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * C⁻¹ * V * A⁻¹ := by rw [hAA, Matrix.one_mul]
  have h2 : (U * V) * (A⁻¹ - A⁻¹ * U * C⁻¹ * V * A⁻¹) =
      U * (1 - (V * A⁻¹ * U) * C⁻¹) * V * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h3 : 1 - (V * A⁻¹ * U) * C⁻¹ = C⁻¹ := by
    have hCV : V * A⁻¹ * U = C - 1 := by simp [C]
    rw [hCV, Matrix.sub_mul, Matrix.one_mul, hCC]
    abel
  rw [Matrix.add_mul, h1, h2, h3]
  abel

/-- **Sherman–Morrison–Woodbury Formula (`woodbury_inv`):**
Over any field `F`, if `A` is invertible (`IsUnit A.det`) and the `k × k` capacitance matrix
`C = 1 + V A⁻¹ U` is invertible (`IsUnit C.det`), then `A + U V` is invertible and
`(A + U V)⁻¹ = A⁻¹ - A⁻¹ U (1 + V A⁻¹ U)⁻¹ V A⁻¹`. -/
theorem woodbury_inv {n k : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (U : Matrix (Fin n) (Fin k) F) (V : Matrix (Fin k) (Fin n) F)
    (hA : IsUnit A.det) (hC : IsUnit (1 + V * A⁻¹ * U).det) :
    IsUnit (A + U * V).det ∧ (A + U * V)⁻¹ = woodburyCandidate A U V := by
  have hR := woodbury_mul_right A U V hA hC
  have hdet_mul : (A + U * V).det * (woodburyCandidate A U V).det = 1 := by
    rw [← Matrix.det_mul, hR, Matrix.det_one]
  have hU : IsUnit (A + U * V).det := IsUnit.of_mul_eq_one _ hdet_mul
  refine ⟨hU, ?_⟩
  have hinvL : (A + U * V)⁻¹ * (A + U * V) = 1 := Matrix.nonsing_inv_mul _ hU
  calc (A + U * V)⁻¹
      = (A + U * V)⁻¹ * ((A + U * V) * woodburyCandidate A U V) := by rw [hR, Matrix.mul_one]
    _ = ((A + U * V)⁻¹ * (A + U * V)) * woodburyCandidate A U V := (Matrix.mul_assoc _ _ _).symm
    _ = woodburyCandidate A U V := by rw [hinvL, Matrix.one_mul]

/-! ### Matrix Determinant Lemma via `(n + 1) × (n + 1)` Block Schur Complement -/

/-- Column matrix `Fin n × Fin 1` constructed from vector `u : Fin n → F`. -/
private def colVec {n : ℕ} (u : Fin n → F) : Matrix (Fin n) (Fin 1) F :=
  Matrix.of fun i _ => u i

/-- Row matrix `Fin 1 × Fin n` constructed from vector `v : Fin n → F`. -/
private def rowVec {n : ℕ} (v : Fin n → F) : Matrix (Fin 1) (Fin n) F :=
  Matrix.of fun _ j => v j

/-- **Matrix Determinant Lemma (`matrix_determinant_lemma`):**
For every field `F`, every invertible `A : Matrix (Fin n) (Fin n) F` (`IsUnit A.det`), and every
pair of vectors `u, v : Fin n → F`:
  `det(A + u vᵀ) = det(A) * (1 + vᵀ A⁻¹ u)`.

Proved via the `(Fin n ⊕ Fin 1)` Schur-complement identity comparing `M₁ * U` and `U * M₁` where
`M₁ = [[I, w], [-vᵀ, 1]]`, `U = [[I, 0], [vᵀ, 1]]`, and `w = A⁻¹ u`. -/
theorem matrix_determinant_lemma {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) :
    (rankOneUpdate A u v).det = A.det * smDenom A u v := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  let w : Fin n → F := A⁻¹ *ᵥ u
  have hfact : rankOneUpdate A u v = A * (1 + rankOneMat w v) := by
    unfold rankOneUpdate
    rw [Matrix.mul_add, Matrix.mul_one, mul_rankOneMat]
    have hAw : A *ᵥ w = u := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
    rw [hAw]
  rw [hfact, Matrix.det_mul]
  congr 1
  let cw : Matrix (Fin n) (Fin 1) F := colVec w
  let rv : Matrix (Fin 1) (Fin n) F := rowVec v
  let M₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F := Matrix.fromBlocks 1 cw (-rv) 1
  let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F := Matrix.fromBlocks 1 0 rv 1
  have hcw_rv : cw * rv = rankOneMat w v := by
    ext i j
    simp [Matrix.mul_apply, cw, rv, colVec, rowVec, rankOneMat]
  have hrv_cw : rv * cw = Matrix.of (fun _ _ : Fin 1 => dotProduct v w) := by
    ext i j
    simp [Matrix.mul_apply, cw, rv, colVec, rowVec, dotProduct]
  have hMU : M₁ * U =
      Matrix.fromBlocks (1 + rankOneMat w v) cw (0 : Matrix (Fin 1) (Fin n) F) 1 := by
    dsimp only [M₁, U]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp [hcw_rv]
    · simp
    · simp
    · simp
  have hUM : U * M₁ =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) F) cw (0 : Matrix (Fin 1) (Fin n) F)
        (Matrix.of fun _ _ : Fin 1 => smDenom A u v) := by
    dsimp only [M₁, U]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · ext i j
      simp only [Matrix.add_apply, hrv_cw, Matrix.mul_one, Matrix.of_apply, Matrix.one_apply,
        show i = j from Subsingleton.elim i j, ↓reduceIte, smDenom, w]
      ring
  have hdet1 : (M₁ * U).det = (1 + rankOneMat w v).det := by
    rw [hMU, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hdet2 : (U * M₁).det = smDenom A u v := by
    rw [hUM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fin_one]
    rfl
  rw [← hdet1, Matrix.det_mul, mul_comm, ← Matrix.det_mul, hdet2]

/-- **Exact Invertibility Guard Equivalence (`rankOneUpdate_isUnit_det_iff`):**
For any invertible `A`, `A + u vᵀ` is invertible iff `1 + vᵀ A⁻¹ u ≠ 0`. -/
theorem rankOneUpdate_isUnit_det_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) :
    IsUnit (rankOneUpdate A u v).det ↔ smDenom A u v ≠ 0 := by
  rw [matrix_determinant_lemma A u v hA, IsUnit.mul_iff, and_iff_right hA, isUnit_iff_ne_zero]

/-- **Necessity and Sufficiency of the Invertibility Guard (`sherman_morrison_guard_iff`):**
For invertible `A`, `smDenom A u v = 0 ↔ ¬ IsUnit (rankOneUpdate A u v).det`. -/
theorem sherman_morrison_guard_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F)
    (hA : IsUnit A.det) :
    smDenom A u v = 0 ↔ ¬ IsUnit (rankOneUpdate A u v).det := by
  rw [rankOneUpdate_isUnit_det_iff A u v hA, not_not]

end FieldAlgebra

/-! ## Section 2: Mandatory `ZMod p` Singular Counterexamples & Non-Singular Witnesses -/

section ZModCounterexamples

/-- Concrete `2 × 2` invertible matrix `diag(1, 2)` over `ZMod 5`. -/
def zmod5BaseA : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![1, 0], ![0, 2]]

/-- Explicit inverse `diag(1, 3)` of `zmod5BaseA` over `ZMod 5`. -/
def zmod5BaseAInv : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![1, 0], ![0, 3]]

/-- Singular update vector `u = [2, 1]` over `ZMod 5`. -/
def zmod5SingU : Fin 2 → ZMod 5 := ![2, 1]

/-- Singular update vector `v = [2, 0]` over `ZMod 5`. -/
def zmod5SingV : Fin 2 → ZMod 5 := ![2, 0]

/-- Non-singular update vector `u' = [1, 1]` over `ZMod 5`. -/
def zmod5GoodU : Fin 2 → ZMod 5 := ![1, 1]

/-- Non-singular update vector `v' = [1, 0]` over `ZMod 5`. -/
def zmod5GoodV : Fin 2 → ZMod 5 := ![1, 0]

private theorem zmod5_det_helper :
    zmod5BaseA 0 0 * zmod5BaseA 1 1 - zmod5BaseA 0 1 * zmod5BaseA 1 0 = (2 : ZMod 5) := by
  decide

private theorem zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private theorem zmod5_mul_helper : zmod5BaseA * zmod5BaseAInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem zmod5_sing_sm_helper :
    1 + dotProduct zmod5SingV (zmod5BaseAInv *ᵥ zmod5SingU) = 0 := by
  decide

/-- Concrete singular update vector `e₀ = [1, 0]` over `ZMod 2`. -/
def zmod2UnitE0 : Fin 2 → ZMod 2 := ![1, 0]

private theorem zmod2_sing_sm_helper :
    1 + dotProduct zmod2UnitE0 zmod2UnitE0 = 0 := by
  decide

private theorem zmod5_good_sm_helper :
    1 + dotProduct zmod5GoodV (zmod5BaseAInv *ᵥ zmod5GoodU) = (2 : ZMod 5) := by
  decide

private theorem zmod5_two_mul_two : (2 : ZMod 5) * 2 = 4 := by decide

private theorem zmod5BaseA_det_and_inv :
    IsUnit zmod5BaseA.det ∧ zmod5BaseA⁻¹ = zmod5BaseAInv := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdet : zmod5BaseA.det = (2 : ZMod 5) := by
    rw [Matrix.det_fin_two]
    exact zmod5_det_helper
  have hU : IsUnit zmod5BaseA.det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr zmod5_two_ne_zero
  have hmul : zmod5BaseA * zmod5BaseAInv = 1 := zmod5_mul_helper
  refine ⟨hU, ?_⟩
  have hL : zmod5BaseA⁻¹ * zmod5BaseA = 1 := Matrix.nonsing_inv_mul _ hU
  calc zmod5BaseA⁻¹
      = zmod5BaseA⁻¹ * (zmod5BaseA * zmod5BaseAInv) := by rw [hmul, Matrix.mul_one]
    _ = (zmod5BaseA⁻¹ * zmod5BaseA) * zmod5BaseAInv := (Matrix.mul_assoc _ _ _).symm
    _ = zmod5BaseAInv := by rw [hL, Matrix.one_mul]

/-- **Mandatory `𝔽₅ = ZMod 5` Guard Violation (`zmod5_sherman_morrison_guard_violation`):**
With `A = diag(1, 2)` (`det A = 2 ≠ 0 (mod 5)`), `u = [2, 1]`, and `v = [2, 0]`:
`1 + vᵀ A⁻¹ u = 1 + 4 = 5 ≡ 0 (mod 5)`, and `det(A + u vᵀ) = 0 (mod 5)`, killing invertibility! -/
theorem zmod5_sherman_morrison_guard_violation :
    IsUnit zmod5BaseA.det ∧
    smDenom zmod5BaseA zmod5SingU zmod5SingV = 0 ∧
    (rankOneUpdate zmod5BaseA zmod5SingU zmod5SingV).det = 0 ∧
    ¬ IsUnit (rankOneUpdate zmod5BaseA zmod5SingU zmod5SingV).det := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hU, hinv⟩ := zmod5BaseA_det_and_inv
  have hsm : smDenom zmod5BaseA zmod5SingU zmod5SingV = 0 := by
    unfold smDenom
    rw [hinv]
    exact zmod5_sing_sm_helper
  have hdet : (rankOneUpdate zmod5BaseA zmod5SingU zmod5SingV).det = 0 := by
    rw [matrix_determinant_lemma _ _ _ hU, hsm, mul_zero]
  refine ⟨hU, hsm, hdet, ?_⟩
  rw [hdet]
  exact not_isUnit_zero

/-- **Mandatory `𝔽₂ = ZMod 2` Guard Violation (`zmod2_sherman_morrison_guard_violation`):**
With `A = I₂` (`det A = 1`) and `u = v = [1, 0]`:
`1 + vᵀ A⁻¹ u = 1 + 1 = 0 (mod 2)` and `det(A + u vᵀ) = 0 (mod 2)`. -/
theorem zmod2_sherman_morrison_guard_violation :
    IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
    smDenom (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0 = 0 ∧
    (rankOneUpdate (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0).det = 0 ∧
    ¬ IsUnit
      (rankOneUpdate (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0).det := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hU : IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ = 1 := by
    have hL : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ * 1 = 1 := Matrix.nonsing_inv_mul _ hU
    simp only [Matrix.mul_one] at hL
    exact hL
  have hsm : smDenom (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0 = 0 := by
    unfold smDenom
    rw [hinv1, Matrix.one_mulVec]
    exact zmod2_sing_sm_helper
  have hdet :
      (rankOneUpdate (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) zmod2UnitE0 zmod2UnitE0).det = 0 := by
    rw [matrix_determinant_lemma _ _ _ hU, hsm, mul_zero]
  refine ⟨hU, hsm, hdet, ?_⟩
  rw [hdet]
  exact not_isUnit_zero

/-- **Non-Singular `𝔽₅` Sherman–Morrison Witness (`zmod5_sherman_morrison_nonsingular_witness`):**
With `A = diag(1, 2)`, `u' = [1, 1]`, `v' = [1, 0]`:
`1 + (v')ᵀ A⁻¹ u' = 2 ≠ 0 (mod 5)`, `det(A + u' (v')ᵀ) = 4 ≠ 0 (mod 5)`, and Sherman–Morrison
produces the exact matrix inverse. -/
theorem zmod5_sherman_morrison_nonsingular_witness :
    smDenom zmod5BaseA zmod5GoodU zmod5GoodV = (2 : ZMod 5) ∧
    smDenom zmod5BaseA zmod5GoodU zmod5GoodV ≠ 0 ∧
    (rankOneUpdate zmod5BaseA zmod5GoodU zmod5GoodV).det = (4 : ZMod 5) ∧
    IsUnit (rankOneUpdate zmod5BaseA zmod5GoodU zmod5GoodV).det ∧
    (rankOneUpdate zmod5BaseA zmod5GoodU zmod5GoodV)⁻¹ =
      shermanMorrisonCandidate zmod5BaseA zmod5GoodU zmod5GoodV := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hU, hinv⟩ := zmod5BaseA_det_and_inv
  have hsm : smDenom zmod5BaseA zmod5GoodU zmod5GoodV = (2 : ZMod 5) := by
    unfold smDenom
    rw [hinv]
    exact zmod5_good_sm_helper
  have hne : smDenom zmod5BaseA zmod5GoodU zmod5GoodV ≠ 0 := by
    rw [hsm]
    exact zmod5_two_ne_zero
  have hdetA : zmod5BaseA.det = (2 : ZMod 5) := by
    rw [Matrix.det_fin_two]
    exact zmod5_det_helper
  have hdet : (rankOneUpdate zmod5BaseA zmod5GoodU zmod5GoodV).det = (4 : ZMod 5) := by
    rw [matrix_determinant_lemma _ _ _ hU, hdetA, hsm]
    exact zmod5_two_mul_two
  have hSM := sherman_morrison_inv zmod5BaseA zmod5GoodU zmod5GoodV hU hne
  exact ⟨hsm, hne, hdet, hSM.1, hSM.2⟩

end ZModCounterexamples

/-! ## Section 3: `BNS '19` Dynamic Inverse / Determinant / Reachability & `Berkowitz` / `Mulmuley` Bridges -/

section BNS19AlgebraicReductions

/-- **Nilpotent Index-4 Exact Neumann Series (`nilpotent_four_mul_series`):**
If `B ^ 4 = 0` over a ring `R`, then `(1 - B) * (1 + B + B ^ 2 + B ^ 3) = 1`. -/
theorem nilpotent_four_mul_series {R : Type*} [Ring R] (B : R) (hB : B ^ 4 = 0) :
    (1 - B) * (1 + B + B ^ 2 + B ^ 3) = 1 := by
  have hpow4 : B ^ 4 = B * B ^ 3 := by rw [pow_succ']
  have hpow3 : B ^ 3 = B * B ^ 2 := by rw [pow_succ']
  have hpow2 : B ^ 2 = B * B := by rw [sq]
  calc (1 - B) * (1 + B + B ^ 2 + B ^ 3)
      = 1 + B + B ^ 2 + B ^ 3 - (B + B * B + B * B ^ 2 + B * B ^ 3) := by
          rw [sub_mul, one_mul, mul_add, mul_add, mul_add, mul_one]
    _ = 1 - B ^ 4 := by
          rw [← hpow2, ← hpow3, ← hpow4]
          abel
    _ = 1 := by rw [hB, sub_zero]

/-- Field specialization of `nilpotent_four_mul_series` for `n × n` matrices with `B ^ 4 = 0`. -/
theorem nilpotent_four_inv_eq_series {F : Type*} [Field F] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) F) (hB : B ^ 4 = 0) :
    IsUnit (1 - B).det ∧ (1 - B)⁻¹ = 1 + B + B ^ 2 + B ^ 3 := by
  have hmul : (1 - B) * (1 + B + B ^ 2 + B ^ 3) = 1 := nilpotent_four_mul_series B hB
  have hdet_mul : (1 - B).det * (1 + B + B ^ 2 + B ^ 3).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hU : IsUnit (1 - B).det := IsUnit.of_mul_eq_one _ hdet_mul
  have hL : (1 - B)⁻¹ * (1 - B) = 1 := Matrix.nonsing_inv_mul _ hU
  refine ⟨hU, ?_⟩
  calc (1 - B)⁻¹
      = (1 - B)⁻¹ * ((1 - B) * (1 + B + B ^ 2 + B ^ 3)) := by rw [hmul, Matrix.mul_one]
    _ = ((1 - B)⁻¹ * (1 - B)) * (1 + B + B ^ 2 + B ^ 3) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 + B + B ^ 2 + B ^ 3 := by rw [hL, Matrix.one_mul]

/-- Index type `Fin 1 ⊕ (Fin n ⊕ (Fin n ⊕ Fin 1))` for the `(2n + 2)`-vertex `BNS '19`
4-layer DAG reduction (`src ⊕ (left ⊕ (right ⊕ sink))`). -/
abbrev BNSIdx (n : ℕ) : Type := Fin 1 ⊕ (Fin n ⊕ (Fin n ⊕ Fin 1))

/-- Source vertex in `BNSIdx n`. -/
def bnsSrc (n : ℕ) : BNSIdx n := Sum.inl 0

/-- Left-layer vertex `i : Fin n` in `BNSIdx n`. -/
def bnsLeft {n : ℕ} (i : Fin n) : BNSIdx n := Sum.inr (Sum.inl i)

/-- Right-layer vertex `j : Fin n` in `BNSIdx n`. -/
def bnsRight {n : ℕ} (j : Fin n) : BNSIdx n := Sum.inr (Sum.inr (Sum.inl j))

/-- Sink vertex in `BNSIdx n`. -/
def bnsSink (n : ℕ) : BNSIdx n := Sum.inr (Sum.inr (Sum.inr 0))

/-- Explicit equivalence `BNSIdx n ≃ Fin (2 * n + 2)`. -/
def bnsIdxEquiv (n : ℕ) : BNSIdx n ≃ Fin (2 * n + 2) where
  toFun
    | Sum.inl _ => ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨1 + i.val, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl j)) => ⟨1 + n + j.val, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr _)) => ⟨2 * n + 1, by omega⟩
  invFun k :=
    if h0 : k.val = 0 then Sum.inl 0
    else if h1 : k.val < 1 + n then Sum.inr (Sum.inl ⟨k.val - 1, by omega⟩)
    else if h2 : k.val < 1 + 2 * n then Sum.inr (Sum.inr (Sum.inl ⟨k.val - (1 + n), by omega⟩))
    else Sum.inr (Sum.inr (Sum.inr 0))
  left_inv x := by
    rcases x with a | (i | (j | b))
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha; simp
    · have hi := i.isLt
      dsimp only
      split_ifs <;> first | omega | (congr 1; congr 1; exact Fin.ext (by dsimp; omega))
    · have hj := j.isLt
      dsimp only
      split_ifs <;> first | omega | (congr 1; congr 1; congr 1; exact Fin.ext (by dsimp; omega))
    · have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      dsimp only
      split_ifs <;> first | rfl | omega
  right_inv k := by
    have hk := k.isLt
    dsimp only
    split_ifs <;> exact Fin.ext (by dsimp; omega)

/-- Strictly upper block-triangular 4-layer adjacency matrix `B(M, u, v)` over `F`:
- `src → left i` with weight `u i`,
- `left i → right j` with weight `M i j`,
- `right j → sink` with weight `v j`,
- all other blocks `0`. -/
def bnsBlockAdj {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    Matrix (BNSIdx n) (BNSIdx n) F :=
  Matrix.fromBlocks
    (0 : Matrix (Fin 1) (Fin 1) F)
    (Matrix.of fun _ b => match b with
      | Sum.inl i => u i
      | Sum.inr _ => 0)
    (0 : Matrix (Fin n ⊕ (Fin n ⊕ Fin 1)) (Fin 1) F)
    (Matrix.fromBlocks
      (0 : Matrix (Fin n) (Fin n) F)
      (Matrix.of fun i b => match b with
        | Sum.inl j => M i j
        | Sum.inr _ => 0)
      (0 : Matrix (Fin n ⊕ Fin 1) (Fin n) F)
      (Matrix.fromBlocks
        (0 : Matrix (Fin n) (Fin n) F)
        (Matrix.of fun j _ => v j)
        (0 : Matrix (Fin 1) (Fin n) F)
        (0 : Matrix (Fin 1) (Fin 1) F)))

/-- Explicit `Fin (2 * n + 2)` matrix representation of `bnsBlockAdj` for `Berkowitz` / `Mulmuley`. -/
def bnsFinAdj {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F :=
  Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) (bnsBlockAdj M u v)

/-- **Exact Nilpotency (`B⁴ = 0`) and `(src, sink)` Entry of `B³`:**
In the 4-layer matrix `B = bnsBlockAdj M u v`:
- `(B ^ 2) x y = 0` unless `(x = src ∧ y = right j)` or `(x = left i ∧ y = sink)`,
- `B ^ 4 = 0`,
- `(B ^ 3) (bnsSrc n) (bnsSink n) = dotProduct u (M *ᵥ v)`,
- `(B ^ 1) (bnsSrc n) (bnsSink n) = 0` and `(B ^ 2) (bnsSrc n) (bnsSink n) = 0`. -/
theorem bnsBlockAdj_pow_properties {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    let B := bnsBlockAdj M u v
    B ^ 4 = 0 ∧
    B (bnsSrc n) (bnsSink n) = 0 ∧
    (B ^ 2) (bnsSrc n) (bnsSink n) = 0 ∧
    (B ^ 3) (bnsSrc n) (bnsSink n) = dotProduct u (M *ᵥ v) := by
  intro B
  have hB1 : B (bnsSrc n) (bnsSink n) = 0 := by simp [B, bnsBlockAdj, bnsSrc, bnsSink]
  have hB_src_src : ∀ a : Fin 1, B (bnsSrc n) (Sum.inl a) = 0 := fun _ => by
    simp [B, bnsBlockAdj, bnsSrc]
  have hB_src_right : ∀ j, B (bnsSrc n) (bnsRight j) = 0 := fun _ => by
    simp [B, bnsBlockAdj, bnsSrc, bnsRight]
  have hB_src_sink : B (bnsSrc n) (bnsSink n) = 0 := hB1
  have hB_left_left : ∀ i i', B (bnsLeft i) (bnsLeft i') = 0 := fun _ _ => by
    simp [B, bnsBlockAdj, bnsLeft]
  have hB_left_sink : ∀ i, B (bnsLeft i) (bnsSink n) = 0 := fun _ => by
    simp [B, bnsBlockAdj, bnsLeft, bnsSink]
  have hB_sink_any : ∀ x, B (bnsSink n) x = 0 := fun x => by
    rcases x with _ | (_ | (_ | _)) <;> simp [B, bnsBlockAdj, bnsSink]
  have hB_any_src : ∀ x, B x (bnsSrc n) = 0 := fun x => by
    rcases x with _ | (_ | (_ | _)) <;> simp [B, bnsBlockAdj, bnsSrc]
  have hB_right_non_sink : ∀ j x, x ≠ bnsSink n → B (bnsRight j) x = 0 := by
    intro j x hx
    rcases x with _ | (_ | (_ | a))
    · simp [B, bnsBlockAdj, bnsRight]
    · simp [B, bnsBlockAdj, bnsRight]
    · simp [B, bnsBlockAdj, bnsRight]
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha; exact absurd rfl hx
  have hB_src_left : ∀ i, B (bnsSrc n) (bnsLeft i) = u i := fun _ => by
    simp [B, bnsBlockAdj, bnsSrc, bnsLeft]
  have hB_left_right : ∀ i j, B (bnsLeft i) (bnsRight j) = M i j := fun _ _ => by
    simp [B, bnsBlockAdj, bnsLeft, bnsRight]
  have hB_right_sink : ∀ j, B (bnsRight j) (bnsSink n) = v j := fun _ => by
    simp [B, bnsBlockAdj, bnsRight, bnsSink]
  have hB2_entry : ∀ x y, (B ^ 2) x y =
      ∑ z : BNSIdx n, B x z * B z y := by
    intro x y; rw [sq, Matrix.mul_apply]
  have hB2_src_sink : (B ^ 2) (bnsSrc n) (bnsSink n) = 0 := by
    rw [hB2_entry]
    apply Finset.sum_eq_zero
    intro z _
    rcases z with a | (i | (j | b))
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      change B (bnsSrc n) (bnsSrc n) * B (bnsSrc n) (bnsSink n) = 0
      rw [hB_src_sink, mul_zero]
    · change B (bnsSrc n) (bnsLeft i) * B (bnsLeft i) (bnsSink n) = 0
      rw [hB_left_sink, mul_zero]
    · change B (bnsSrc n) (bnsRight j) * B (bnsRight j) (bnsSink n) = 0
      rw [hB_src_right, zero_mul]
    · have hb : b = 0 := Subsingleton.elim b 0; subst hb
      change B (bnsSrc n) (bnsSink n) * B (bnsSink n) (bnsSink n) = 0
      rw [hB_src_sink, zero_mul]
  have hB2_src_right : ∀ j, (B ^ 2) (bnsSrc n) (bnsRight j) = ∑ i : Fin n, u i * M i j := by
    intro j
    rw [hB2_entry, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    have h0 : B (bnsSrc n) (Sum.inl 0) * B (Sum.inl 0) (bnsRight j) = 0 := by
      rw [hB_src_src, zero_mul]
    rw [h0, zero_add, Fintype.sum_sum_type]
    have hrest : ∑ x : Fin n ⊕ Fin 1,
        B (bnsSrc n) (Sum.inr (Sum.inr x)) * B (Sum.inr (Sum.inr x)) (bnsRight j) = 0 := by
      rw [Fintype.sum_sum_type]
      have ha : ∑ x : Fin n,
          B (bnsSrc n) (Sum.inr (Sum.inr (Sum.inl x))) *
            B (Sum.inr (Sum.inr (Sum.inl x))) (bnsRight j) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        change B (bnsSrc n) (bnsRight x) * B (bnsRight x) (bnsRight j) = 0
        rw [hB_src_right, zero_mul]
      have hb : ∑ x : Fin 1,
          B (bnsSrc n) (Sum.inr (Sum.inr (Sum.inr x))) *
            B (Sum.inr (Sum.inr (Sum.inr x))) (bnsRight j) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have hx : x = 0 := Subsingleton.elim x 0; subst hx
        change B (bnsSrc n) (bnsSink n) * B (bnsSink n) (bnsRight j) = 0
        rw [hB_src_sink, zero_mul]
      rw [ha, hb, add_zero]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    change B (bnsSrc n) (bnsLeft i) * B (bnsLeft i) (bnsRight j) = u i * M i j
    rw [hB_src_left, hB_left_right]
  have hB2_only : ∀ x y, (B ^ 2) x y ≠ 0 →
      (∃ j, x = bnsSrc n ∧ y = bnsRight j) ∨ (∃ i, x = bnsLeft i ∧ y = bnsSink n) := by
    intro x y hne
    rw [hB2_entry] at hne
    have hex : ∃ z, B x z * B z y ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun z _ => h z)
    obtain ⟨z, hz⟩ := hex
    have hx : B x z ≠ 0 := left_ne_zero_of_mul hz
    have hy : B z y ≠ 0 := right_ne_zero_of_mul hz
    rcases x with a | (i | (j | b))
    · have ha : a = 0 := Subsingleton.elim a 0; subst ha
      rcases z with a' | (i' | (j' | b'))
      · exact absurd (hB_src_src a') hx
      · rcases y with ay | (iy | (jy | by'))
        · have hay : ay = 0 := Subsingleton.elim ay 0; subst hay
          exact absurd (hB_any_src (bnsLeft i')) hy
        · exact absurd (hB_left_left i' iy) hy
        · exact Or.inl ⟨jy, rfl, rfl⟩
        · have hby : by' = 0 := Subsingleton.elim by' 0; subst hby
          exact absurd (hB_left_sink i') hy
      · exact absurd (hB_src_right j') hx
      · have hb' : b' = 0 := Subsingleton.elim b' 0; subst hb'
        exact absurd hB_src_sink hx
    · rcases z with a' | (i' | (j' | b'))
      · have ha' : a' = 0 := Subsingleton.elim a' 0; subst ha'
        exact absurd (hB_any_src (bnsLeft i)) hx
      · exact absurd (hB_left_left i i') hx
      · by_cases hys : y = bnsSink n
        · exact Or.inr ⟨i, rfl, hys⟩
        · exact absurd (hB_right_non_sink j' y hys) hy
      · have hb' : b' = 0 := Subsingleton.elim b' 0; subst hb'
        exact absurd (hB_left_sink i) hx
    · by_cases hzs : z = bnsSink n
      · subst hzs; exact absurd (hB_sink_any y) hy
      · exact absurd (hB_right_non_sink j z hzs) hx
    · have hb : b = 0 := Subsingleton.elim b 0; subst hb
      exact absurd (hB_sink_any z) hx
  have hB3_only_src_sink : ∀ x y, (B ^ 3) x y ≠ 0 → x = bnsSrc n ∧ y = bnsSink n := by
    intro x y hne
    have hmul : (B ^ 3) x y = ∑ z : BNSIdx n, (B ^ 2) x z * B z y := by
      rw [pow_succ, Matrix.mul_apply]
    rw [hmul] at hne
    have hex : ∃ z, (B ^ 2) x z * B z y ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun z _ => h z)
    obtain ⟨z, hz⟩ := hex
    have hx : (B ^ 2) x z ≠ 0 := left_ne_zero_of_mul hz
    have hy : B z y ≠ 0 := right_ne_zero_of_mul hz
    rcases hB2_only x z hx with ⟨j, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · by_cases hys : y = bnsSink n
      · exact ⟨rfl, hys⟩
      · exact absurd (hB_right_non_sink j y hys) hy
    · exact absurd (hB_sink_any y) hy
  have hB4 : B ^ 4 = 0 := by
    ext x y
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hxz : (B ^ 3) x z = 0
    · rw [hxz, zero_mul]
    · obtain ⟨_, rfl⟩ := hB3_only_src_sink x z hxz
      rw [hB_sink_any y, mul_zero]
  have hB3_src_sink : (B ^ 3) (bnsSrc n) (bnsSink n) = dotProduct u (M *ᵥ v) := by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, Fin.default_eq_zero]
    have h0 : (B ^ 2) (bnsSrc n) (Sum.inl 0) * B (Sum.inl 0) (bnsSink n) = 0 := by
      change (B ^ 2) (bnsSrc n) (bnsSrc n) * B (bnsSrc n) (bnsSink n) = 0
      rw [hB_src_sink, mul_zero]
    rw [h0, zero_add, Fintype.sum_sum_type]
    have hL : ∑ i : Fin n,
        (B ^ 2) (bnsSrc n) (Sum.inr (Sum.inl i)) * B (Sum.inr (Sum.inl i)) (bnsSink n) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      change (B ^ 2) (bnsSrc n) (bnsLeft i) * B (bnsLeft i) (bnsSink n) = 0
      rw [hB_left_sink, mul_zero]
    rw [hL, zero_add, Fintype.sum_sum_type]
    have hSink : ∑ b : Fin 1,
        (B ^ 2) (bnsSrc n) (Sum.inr (Sum.inr (Sum.inr b))) *
          B (Sum.inr (Sum.inr (Sum.inr b))) (bnsSink n) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      have hb : b = 0 := Subsingleton.elim b 0; subst hb
      change (B ^ 2) (bnsSrc n) (bnsSink n) * B (bnsSink n) (bnsSink n) = 0
      rw [hB_sink_any, mul_zero]
    rw [hSink, add_zero]
    calc ∑ j : Fin n,
          (B ^ 2) (bnsSrc n) (Sum.inr (Sum.inr (Sum.inl j))) *
            B (Sum.inr (Sum.inr (Sum.inl j))) (bnsSink n)
        = ∑ j : Fin n, (∑ i : Fin n, u i * M i j) * v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            change (B ^ 2) (bnsSrc n) (bnsRight j) * B (bnsRight j) (bnsSink n) = _
            rw [hB2_src_right j, hB_right_sink j]
      _ = ∑ j : Fin n, ∑ i : Fin n, u i * (M i j * v j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n, u i * (M i j * v j) := Finset.sum_comm
      _ = dotProduct u (M *ᵥ v) := by
            simp only [dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  exact ⟨hB4, hB1, hB2_src_sink, hB3_src_sink⟩

private theorem reindex_mul_self {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommSemiring R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))

/-- **Exact `BNS '19` Dynamic Matrix Inverse Formula (`bns19_block_inv_src_sink_eq_bilinear`):**
Over every field `F`, `1 - bnsBlockAdj M u v` is invertible, and its `(src, sink)` inverse entry
equals the exact field bilinear form `uᵀ M v`. -/
theorem bns19_block_inv_src_sink_eq_bilinear {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    let B := bnsBlockAdj M u v
    IsUnit (1 - (Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) B)).det ∧
    (1 - (Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) B))⁻¹
        (bnsIdxEquiv n (bnsSrc n)) (bnsIdxEquiv n (bnsSink n)) =
      dotProduct u (M *ᵥ v) := by
  intro B
  let e := bnsIdxEquiv n
  let Bf := Matrix.reindex e e B
  obtain ⟨hB4, hB1, hB2, hB3⟩ := bnsBlockAdj_pow_properties M u v
  have hBf_pow : ∀ k : ℕ, Bf ^ k = Matrix.reindex e e (B ^ k) := by
    intro k
    induction k with
    | zero =>
        ext i j
        simp [Bf, Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih, reindex_mul_self]
  have hBf4 : Bf ^ 4 = 0 := by
    rw [hBf_pow 4, hB4]
    ext i j; simp
  obtain ⟨hU, hinv⟩ := nilpotent_four_inv_eq_series Bf hBf4
  refine ⟨hU, ?_⟩
  rw [hinv]
  have hne : e (bnsSrc n) ≠ e (bnsSink n) := by
    intro heq
    have := e.injective heq
    cases this
  simp only [Matrix.add_apply, Matrix.one_apply]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add, hBf_pow 2, hBf_pow 3]
  dsimp only [Bf, e]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change B (bnsSrc n) (bnsSink n) + (B ^ 2) (bnsSrc n) (bnsSink n) +
      (B ^ 3) (bnsSrc n) (bnsSink n) = dotProduct u (M *ᵥ v)
  dsimp only [B]
  rw [hB1, hB2, hB3, zero_add, zero_add]

/-- **Exact `BNS '19` Algebraic `OuMv` via Dynamic Inverse (`bns19_oumv_via_dynamic_inverse`):**
A query `(u, v)` yields `uᵀ M v ≠ 0` iff the `(src, sink)` entry of `(1 - bnsFinAdj M u v)⁻¹`
is nonzero. -/
theorem bns19_oumv_via_dynamic_inverse {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    dotProduct u (M *ᵥ v) ≠ 0 ↔
      (1 - bnsFinAdj M u v)⁻¹ (bnsIdxEquiv n (bnsSrc n)) (bnsIdxEquiv n (bnsSink n)) ≠ 0 := by
  unfold bnsFinAdj
  rw [(bns19_block_inv_src_sink_eq_bilinear M u v).2]

/-- Standard basis indicator vector on `Fin (2 * n + 2)` at `bnsIdxEquiv n x`. -/
def bnsUnitVec {F : Type*} [Field F] {n : ℕ} (x : BNSIdx n) : Fin (2 * n + 2) → F :=
  fun k => if k = bnsIdxEquiv n x then 1 else 0

/-- **Unit Upper-Triangular Determinant (`bns19_one_sub_det_eq_one`):**
Because `1 - bnsBlockAdj M u v` is block upper-triangular with identity blocks on the diagonal,
`(1 - bnsFinAdj M u v).det = 1`. -/
theorem bns19_one_sub_det_eq_one {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    (1 - bnsFinAdj M u v).det = 1 := by
  unfold bnsFinAdj
  have h1 : (1 : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F) =
      Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (bnsIdxEquiv n).symm i ≠ (bnsIdxEquiv n).symm j :=
        fun h => hij ((bnsIdxEquiv n).symm.injective h)
      simp [hij, hne]
  have hsub_r : Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) (1 : Matrix (BNSIdx n) (BNSIdx n) F) -
      Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) (bnsBlockAdj M u v) =
      Matrix.reindex (bnsIdxEquiv n) (bnsIdxEquiv n) (1 - bnsBlockAdj M u v) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h1, hsub_r, Matrix.det_reindex_self]
  have hsub : (1 : Matrix (BNSIdx n) (BNSIdx n) F) - bnsBlockAdj M u v =
      Matrix.fromBlocks 1
        (-(Matrix.of fun (_ : Fin 1) b => match b with
          | Sum.inl i => u i
          | Sum.inr _ => 0))
        0
        (Matrix.fromBlocks 1
          (-(Matrix.of fun i b => match b with
            | Sum.inl j => M i j
            | Sum.inr _ => 0))
          0
          (Matrix.fromBlocks 1 (-(Matrix.of fun j (_ : Fin 1) => v j)) 0 1)) := by
    unfold bnsBlockAdj
    ext i j
    rcases i with a | (i1 | (i2 | i3)) <;> rcases j with b | (j1 | (j2 | j3)) <;>
      simp [Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- **Algebraic `OuMv` via Dynamic Determinant (`bns19_oumv_via_dynamic_det`):**
Adding a single rank-1 back-edge `sink → src` (`e_{sink} e_{src}ᵀ`) to `1 - bnsFinAdj M u v`
gives `det(1 - B + e_{sink} e_{src}ᵀ) = 1 + uᵀ M v`, proving:
1. `uᵀ M v ≠ 0 ↔ det(rankOneUpdate (1 - bnsFinAdj M u v) e_{sink} e_{src}) ≠ 1`,
2. `IsUnit det(...) ↔ 1 + uᵀ M v ≠ 0`. -/
theorem bns19_oumv_via_dynamic_det {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    let A := 1 - bnsFinAdj M u v
    let eSrc := bnsUnitVec (F := F) (n := n) (bnsSrc n)
    let eSink := bnsUnitVec (F := F) (n := n) (bnsSink n)
    (rankOneUpdate A eSink eSrc).det = 1 + dotProduct u (M *ᵥ v) ∧
    (dotProduct u (M *ᵥ v) ≠ 0 ↔ (rankOneUpdate A eSink eSrc).det ≠ 1) ∧
    (IsUnit (rankOneUpdate A eSink eSrc).det ↔ 1 + dotProduct u (M *ᵥ v) ≠ 0) := by
  intro A eSrc eSink
  have hdetA : A.det = 1 := bns19_one_sub_det_eq_one M u v
  have hUA : IsUnit A.det := by rw [hdetA]; exact isUnit_one
  have hinv := (bns19_block_inv_src_sink_eq_bilinear M u v).2
  change (1 - bnsFinAdj M u v)⁻¹ _ _ = dotProduct u (M *ᵥ v) at hinv
  have hsm : smDenom A eSink eSrc = 1 + dotProduct u (M *ᵥ v) := by
    unfold smDenom
    congr 1
    have hdot : dotProduct eSrc (A⁻¹ *ᵥ eSink) =
        A⁻¹ (bnsIdxEquiv n (bnsSrc n)) (bnsIdxEquiv n (bnsSink n)) := by
      simp only [dotProduct, Matrix.mulVec, eSrc, eSink, bnsUnitVec]
      rw [Finset.sum_eq_single (bnsIdxEquiv n (bnsSrc n))]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single (bnsIdxEquiv n (bnsSink n))]
        · simp
        · intro k _ hk
          simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro k _ hk
        simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdot]
    exact hinv
  have hdet_eq : (rankOneUpdate A eSink eSrc).det = 1 + dotProduct u (M *ᵥ v) := by
    rw [matrix_determinant_lemma A eSink eSrc hUA, hdetA, one_mul, hsm]
  refine ⟨hdet_eq, ?_, ?_⟩
  · rw [hdet_eq]
    constructor
    · intro hne heq
      apply hne
      calc dotProduct u (M *ᵥ v) = (1 + dotProduct u (M *ᵥ v)) - 1 := by ring
        _ = 1 - 1 := by rw [heq]
        _ = 0 := sub_self 1
    · intro hne h0
      apply hne
      rw [h0, add_zero]
  · rw [hdet_eq, isUnit_iff_ne_zero]

/-- **Bridge to `BerkowitzNC2DeterminantCore` and `Mulmuley87ArbitraryFieldRankNC2Core`
(`bns19_berkowitz_mulmuley_bridge`):**
Connects dynamic rank-1 matrix updates and the `BNS '19` dynamic determinant reduction directly to:
1. `BerkowitzNC2Determinant`: `DET ∈ VNC² ⊆ VP` (`det_in_log2_depth_vp`), Boolean `DET_{𝔽₂} ∈ NC²`
   (`detF2_in_NC2`), and explicit `O(log² n)`-depth evaluation of `det(A + u vᵀ) = A.det * smDenom A u v`
   via `berkowitzDetCirc F n`;
2. `Mulmuley87ArbitraryFieldRankNC2`: exact rank formula on rank-1 updates
   `2 * (rankOneUpdate A u v).rank + (mulmuleyFinMat (rankOneUpdate A u v)).charpoly.natTrailingDegree = 2 * n`,
   exact `VNC²` integer-circuit computation of Mulmuley's coefficients (`berkowitzCharPolyCirc ℤ (2 * n) k`),
   and full-rank vs. singular rank-drop equivalence controlled by `1 + vᵀ A⁻¹ u ≠ 0`! -/
theorem bns19_berkowitz_mulmuley_bridge {F : Type} [Field F] {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) (hA : IsUnit A.det) :
    let U := rankOneUpdate A u v
    -- (1) `DET ∈ VNC² ⊆ VP` and `DET_{𝔽₂} ∈ NC²` from `BerkowitzNC2DeterminantCore`:
    (PNP.BerkowitzNC2Determinant.InVNC2 F (PNP.MultilinearCircuitVsFormulaAtlas.detFamily F) ∧
      PNP.IdealProofSystem.InVP F (PNP.MultilinearCircuitVsFormulaAtlas.detFamily F) ∧
      PNP.BerkowitzNC2Determinant.InBoolNC2 (fun m => m * m)
        PNP.BerkowitzNC2Determinant.detF2Bool) ∧
    -- (2) `berkowitzDetCirc F n` computes `det(A + u vᵀ) = A.det * (1 + vᵀ A⁻¹ u)` in `O(log² n)` depth:
    ((PNP.BerkowitzNC2Determinant.berkowitzDetCirc F n).size ≤ 18 * (n + 2) ^ 5 ∧
      (PNP.BerkowitzNC2Determinant.berkowitzDetCirc F n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      (PNP.BerkowitzNC2Determinant.berkowitzDetCirc F n).evalHom (RingHom.id F)
        (PNP.AlgebraicNaturalProofsCore.flatMat U) = A.det * smDenom A u v) ∧
    -- (3) Mulmuley rank formula & `O(log²(2n))`-depth `berkowitzCharPolyCirc` on `A + u vᵀ`:
    (2 * U.rank +
        (PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat U).charpoly.natTrailingDegree = n + n ∧
      (∀ k : Fin (n + n + 1),
        (PNP.BerkowitzNC2Determinant.berkowitzCharPolyCirc ℤ (n + n) k).size ≤
          17 * (n + n + 2) ^ 5 ∧
        (PNP.BerkowitzNC2Determinant.berkowitzCharPolyCirc ℤ (n + n) k).depth ≤
          9 * (Nat.log2 (n + n + 2) + 1) ^ 2 ∧
        (PNP.BerkowitzNC2Determinant.berkowitzCharPolyCirc ℤ (n + n) k).evalHom
            (Int.castRingHom (Polynomial F))
            (PNP.AlgebraicNaturalProofsCore.flatMat
              (PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat U)) =
          (PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuleyFinMat U).charpoly.coeff k.val) ∧
      -- (4) Guard violation `1 + vᵀ A⁻¹ u = 0` drops Mulmuley rank strictly below `n`:
      (smDenom A u v = 0 → U.rank < n)) := by
  intro U
  obtain ⟨hs, hd, _, hcomp⟩ := PNP.BerkowitzNC2Determinant.berkowitzDetCirc_computes_det F n
  obtain ⟨hvnc2, hvp⟩ := PNP.BerkowitzNC2Determinant.det_in_log2_depth_vp F
  obtain ⟨hmul_rank, hmul_circ⟩ :=
    PNP.Mulmuley87ArbitraryFieldRankNC2.mulmuley_rank_via_berkowitz_circuit U
  refine ⟨⟨hvnc2, hvp, PNP.BerkowitzNC2Determinant.detF2_in_NC2⟩, ⟨hs, hd, ?_⟩,
    hmul_rank, hmul_circ, ?_⟩
  · have hev := hcomp (RingHom.id F) (PNP.AlgebraicNaturalProofsCore.flatMat U)
    have hmat :
        (Matrix.of fun i j : Fin n =>
          PNP.AlgebraicNaturalProofsCore.flatMat U
            (PNP.AlgebraicNaturalProofsCore.flatMatIdx i j)) = U := by
      ext i j; simp
    dsimp only [PNP.MultilinearCircuitVsFormulaAtlas.detFamily] at hev
    exact hev.trans (by rw [hmat, matrix_determinant_lemma A u v hA])
  · intro hsm
    have hdet0 : U.det = 0 := by
      dsimp only [U]
      rw [matrix_determinant_lemma A u v hA, hsm, mul_zero]
    simpa [Fintype.card_fin] using
      PNP.Mulmuley87ArbitraryFieldRankNC2.rank_lt_card_of_det_eq_zero U hdet0

end BNS19AlgebraicReductions

end PNP.DynamicMatrixInverseAndDETCore
