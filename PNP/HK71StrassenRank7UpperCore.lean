/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import PNP.HK71BilinearTensorRankCore

/-!
# Strassen (1969) Rank-7 Upper Bound, Block Recursion, and Schur-Complement Inversion

This module formalizes **Volker Strassen**, *"Gaussian elimination is not optimal"*,
*Numerische Mathematik* 13(4):354–356 (1969), `doi:10.1007/bf02165411`, over **arbitrary
commutative rings** `[CommRing R]` (zero characteristic or division assumptions for multiplication)
and proves:

1. **Exact 7-Product `2 × 2` Decomposition (`strassen2x2`, `strassen2x2_eq_mul`,
   `strassen69_rank7_decomp`, `strassen69_two_by_two_rank_le_seven`):**
   - Explicitly defines Strassen's `7` bilinear products `M₁, …, M₇` over any `[CommRing R]` and
     proves `strassen2x2 A B = A * B`.
   - Constructs the explicit rank-`7` `BilinearDecomp R (matMulTensor R 2 2 2) 7`, yielding
     `bilinearRank (matMulTensor R 2 2 2) ≤ 7` over every commutative ring `R` (including `ℤ`,
     `ZMod 2`, `ℚ`, `ℝ`, `ℂ`, and all finite fields).
   - Also establishes Strassen's `2 × 2` by `2 × 3` upper bound `bilinearRank (matMulTensor R 2 2 3) ≤ 11`
     via splitting `⟨2, 2, 3⟩ = ⟨2, 2, 2⟩ ⊕ ⟨2, 2, 1⟩` (`7 + 4 = 11`).
2. **Recursive `2^k × 2^k` Block Strassen Algorithm (`strassenPow2`, `strassenPow2_eq_mul`,
   `strassenPow2MulCount`, `strassen69_pow2_rank_le`):**
   - Formalizes exact `2 × 2` block splitting (`splitBlockPow2`) and recombination
     (`joinBlockPow2`) for `Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R`, proves exact
     block multiplication compatibility, and defines the recursive `strassenPow2 k A B`.
   - Proves exact correctness `strassenPow2 k A B = A * B` for all `k : Nat`, exact recursive
     multiplication count `strassenPow2MulCount k = 7 ^ k`, strict improvement `7 ^ k < 8 ^ k`
     for all `k ≥ 1`, exact asymptotic identity `(7 : ℝ) ^ k = ((2 ^ k : Nat) : ℝ) ^ Real.logb 2 7`,
     and tensor-rank bound `bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k`.
3. **Strassen's Block Matrix Inversion & Schur-Complement Determinant Reduction
   (`schurComplement`, `blockInv2x2`, `blockInv2x2_mul_left`, `blockInv2x2_mul_right`,
   `blockDet_schur_complement`, `strassenInvMulCost`, `strassenInvMulCost_le`):**
   - Formalizes Strassen's exact `2 × 2` block Schur-complement inverse
     `blockInv2x2 A B C D Ainv Sinv` using `2` half-size inversions (`A⁻¹` and `S⁻¹` where
     `S = D - C A⁻¹ B`) and `6` half-size matrix multiplications.
   - Proves both exact two-sided inverse identities (`M * blockInv2x2 ... = 1` and
     `blockInv2x2 ... * M = 1`) over any `[CommRing R]` given `A⁻¹` and `S⁻¹`.
   - Proves the exact Schur-complement determinant factorization
     `det (fromBlocks A B C D) = det A * det (D - C * A⁻¹ * B)` (`blockDet_schur_complement`).
   - Proves the recursive multiplication cost `strassenInvMulCost k` satisfies
     `I(0) = 0`, `I(k + 1) = 2 * I(k) + 6 * 7^k`, and exact closed form
     `5 * strassenInvMulCost k = 6 * (7 ^ k - 2 ^ k)`, hence `strassenInvMulCost k ≤ 2 * 7 ^ k`
     (`O(n^{\log_2 7})`!).
-/

namespace PNP.HK71StrassenRank7UpperCore

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: Strassen's Exact 7-Product `2 × 2` Algorithm over Any `CommRing` -/

/-- Strassen's 7 bilinear products `M₁, …, M₇` for `2 × 2` matrices `A, B` over any ring `R`. -/
def strassenProducts {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) : Fin 7 → R
  | 0 => (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  | 1 => (A 1 0 + A 1 1) * B 0 0
  | 2 => A 0 0 * (B 0 1 - B 1 1)
  | 3 => A 1 1 * (B 1 0 - B 0 0)
  | 4 => (A 0 0 + A 0 1) * B 1 1
  | 5 => (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  | 6 => (A 0 1 - A 1 1) * (B 1 0 + B 1 1)

/-- Strassen's `2 × 2` matrix product recombined linearly from the 7 products `M₁, …, M₇`. -/
def strassen2x2 {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  let m := strassenProducts A B
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => m 0 + m 3 - m 4 + m 6
    | 0, 1 => m 2 + m 4
    | 1, 0 => m 1 + m 3
    | 1, 1 => m 0 - m 1 + m 2 + m 5

/-- **Exactness of Strassen's `2 × 2` Algorithm (`strassen2x2_eq_mul`):**
Over ANY ring `R` (no commutativity or characteristic assumption needed for the ring-element
identities, though we state `[Ring R]` so it works directly on block matrices `Matrix (Fin n) (Fin n) S`!),
`strassen2x2 A B = A * B`. -/
theorem strassen2x2_eq_mul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    strassen2x2 A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, strassen2x2, strassenProducts, Matrix.of_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, mul_add, add_mul, mul_sub, sub_mul] <;>
    abel

/-- Left linear-form matrices `U_0, …, U_6 : Matrix (Fin 2) (Fin 2) R` for Strassen's rank-7
bilinear decomposition of `⟨2, 2, 2⟩`. -/
def strassenLeftMat (R : Type*) [Ring R] : Fin 7 → Matrix (Fin 2) (Fin 2) R
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 0; 1, 1]
  | 2 => !![1, 0; 0, 0]
  | 3 => !![0, 0; 0, 1]
  | 4 => !![1, 1; 0, 0]
  | 5 => !![-1, 0; 1, 0]
  | 6 => !![0, 1; 0, -1]

/-- Middle linear-form matrices `V_0, …, V_6 : Matrix (Fin 2) (Fin 2) R` for Strassen's rank-7
bilinear decomposition of `⟨2, 2, 2⟩`. -/
def strassenMidMat (R : Type*) [Ring R] : Fin 7 → Matrix (Fin 2) (Fin 2) R
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 0; 0, 0]
  | 2 => !![0, 1; 0, -1]
  | 3 => !![-1, 0; 1, 0]
  | 4 => !![0, 0; 0, 1]
  | 5 => !![1, 1; 0, 0]
  | 6 => !![0, 0; 1, 1]

/-- Right output-weight matrices `W_0, …, W_6 : Matrix (Fin 2) (Fin 2) R` for Strassen's rank-7
bilinear decomposition of `⟨2, 2, 2⟩`. -/
def strassenRightMat (R : Type*) [Ring R] : Fin 7 → Matrix (Fin 2) (Fin 2) R
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 0; 1, -1]
  | 2 => !![0, 1; 0, 1]
  | 3 => !![1, 0; 1, 0]
  | 4 => !![-1, 1; 0, 0]
  | 5 => !![0, 0; 0, 1]
  | 6 => !![1, 0; 0, 0]

/-- **Strassen (1969) Explicit Rank-7 Decomposition (`strassen69_rank7_decomp`):**
`HasBilinearDecomp (matMulTensor R 2 2 2) 7` holds unconditionally over every commutative ring `R`. -/
theorem strassen69_rank7_decomp (R : Type*) [CommRing R] :
    HasBilinearDecomp (matMulTensor R 2 2 2) 7 := by
  rw [hasBilinearDecomp_matMulTensor_iff]
  refine ⟨strassenLeftMat R, strassenMidMat R, strassenRightMat R, fun A B i l => ?_⟩
  fin_cases i <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, strassenLeftMat, strassenMidMat,
      strassenRightMat, Fin.sum_univ_two, Fin.sum_univ_seven, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

/-- **Strassen (1969) Tensor-Rank Upper Bound (`strassen69_two_by_two_rank_le_seven`):**
Over every commutative ring `R`, `bilinearRank (matMulTensor R 2 2 2) ≤ 7`. -/
theorem strassen69_two_by_two_rank_le_seven (R : Type*) [CommRing R] :
    bilinearRank (matMulTensor R 2 2 2) ≤ 7 :=
  (bilinearRank_le_iff _).mpr (strassen69_rank7_decomp R)

/-- **Strassen–Hopcroft–Kerr `⟨2, 2, 3⟩` Upper Bound (`strassen69_two_by_two_by_three_rank_le_eleven`):**
Splitting `2 × 3` into `2 × 2` (7 multiplications via Strassen) plus `2 × 1` (4 multiplications)
yields `bilinearRank (matMulTensor R 2 2 3) ≤ 11` over every commutative ring `R`. -/
theorem strassen69_two_by_two_by_three_rank_le_eleven (R : Type*) [CommRing R] :
    bilinearRank (matMulTensor R 2 2 3) ≤ 11 := by
  -- Express `matMulTensor R 2 2 3 = T₁ + T₂` where `T₁` computes columns `0, 1` (embedded from
  -- `⟨2, 2, 2⟩`, rank `≤ 7`) and `T₂` computes column `2` (embedded from `⟨2, 2, 1⟩`, rank `≤ 4`).
  let M₂ : Matrix (Fin (2 * 3)) (Fin (2 * 2)) R := fun idx idx' =>
    let p := finProdFinEquiv.symm idx
    let p' := finProdFinEquiv.symm idx'
    if p.1 = p'.1 ∧ p.2.val = p'.2.val then 1 else 0
  let T₁ : Tensor3 R (2 * 2) (2 * 3) (2 * 3) :=
    mapModes (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) M₂ M₂ (matMulTensor R 2 2 2)
  let N₂ : Matrix (Fin (2 * 3)) (Fin (2 * 1)) R := fun idx idx' =>
    let p := finProdFinEquiv.symm idx
    let p' := finProdFinEquiv.symm idx'
    if p.1 = p'.1 ∧ p.2 = 2 then 1 else 0
  let T₂ : Tensor3 R (2 * 2) (2 * 3) (2 * 3) :=
    mapModes (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R) N₂ N₂ (matMulTensor R 2 2 1)
  have hT₁ : HasBilinearDecomp T₁ 7 :=
    (strassen69_rank7_decomp R).mapModes 1 M₂ M₂
  have h221 : HasBilinearDecomp (matMulTensor R 2 2 1) 4 := by
    rw [hasBilinearDecomp_matMulTensor_iff]
    let U : Fin 4 → Matrix (Fin 2) (Fin 2) R
      | 0 => !![1, 0; 0, 0]
      | 1 => !![0, 1; 0, 0]
      | 2 => !![0, 0; 1, 0]
      | 3 => !![0, 0; 0, 1]
    let V : Fin 4 → Matrix (Fin 2) (Fin 1) R
      | 0 => !![1; 0]
      | 1 => !![0; 1]
      | 2 => !![1; 0]
      | 3 => !![0; 1]
    let W : Fin 4 → Matrix (Fin 2) (Fin 1) R
      | 0 => !![1; 0]
      | 1 => !![1; 0]
      | 2 => !![0; 1]
      | 3 => !![0; 1]
    refine ⟨U, V, W, fun A B i l => ?_⟩
    fin_cases i <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, U, V, W, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  have hT₂ : HasBilinearDecomp T₂ 4 := h221.mapModes 1 N₂ N₂
  have hEq : matMulTensor R 2 2 3 = fun i j k => T₁ i j k + T₂ i j k := by
    funext idxA idxB idxC
    have hT₁_val : T₁ idxA idxB idxC =
        if (finProdFinEquiv.symm idxB).2.val < 2 ∧ (finProdFinEquiv.symm idxC).2.val < 2 then
          matMulTensor R 2 2 3 idxA idxB idxC else 0 := by
      simp only [T₁, mapModes, M₂, Matrix.one_apply]
      rw [Finset.sum_eq_single idxA]
      · simp only [↓reduceIte, one_mul]
        by_cases hB : (finProdFinEquiv.symm idxB).2.val < 2
        · by_cases hC : (finProdFinEquiv.symm idxC).2.val < 2
          · simp only [hB, hC, and_self, ↓reduceIte]
            let j₀ : Fin (2 * 2) :=
              finProdFinEquiv ((finProdFinEquiv.symm idxB).1, ⟨(finProdFinEquiv.symm idxB).2.val, hB⟩)
            let k₀ : Fin (2 * 2) :=
              finProdFinEquiv ((finProdFinEquiv.symm idxC).1, ⟨(finProdFinEquiv.symm idxC).2.val, hC⟩)
            rw [Finset.sum_eq_single j₀]
            · rw [Finset.sum_eq_single k₀]
              · simp only [j₀, k₀, Equiv.symm_apply_apply, and_self, ↓reduceIte, one_mul,
                  matMulTensor]
                refine if_congr ?_ rfl rfl
                exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, Fin.ext (by simpa using congrArg Fin.val c)⟩,
                  fun ⟨a, b, c⟩ => ⟨a, b, Fin.ext (by simpa using congrArg Fin.val c)⟩⟩
              · intro k' _ hne
                have hn : ¬ ((finProdFinEquiv.symm idxC).1 = (finProdFinEquiv.symm k').1 ∧
                    (finProdFinEquiv.symm idxC).2.val = (finProdFinEquiv.symm k').2.val) := by
                  rintro ⟨h1, h2⟩
                  apply hne
                  apply finProdFinEquiv.symm.injective
                  rw [Equiv.symm_apply_apply]
                  exact Prod.ext h1.symm (Fin.ext h2.symm)
                simp [hn]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · intro j' _ hne
              refine Finset.sum_eq_zero fun k' _ => ?_
              have hn : ¬ ((finProdFinEquiv.symm idxB).1 = (finProdFinEquiv.symm j').1 ∧
                  (finProdFinEquiv.symm idxB).2.val = (finProdFinEquiv.symm j').2.val) := by
                rintro ⟨h1, h2⟩
                apply hne
                apply finProdFinEquiv.symm.injective
                rw [Equiv.symm_apply_apply]
                exact Prod.ext h1.symm (Fin.ext h2.symm)
              simp [hn]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · simp only [hC, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
            have hn : ¬ ((finProdFinEquiv.symm idxC).1 = (finProdFinEquiv.symm k').1 ∧
                (finProdFinEquiv.symm idxC).2.val = (finProdFinEquiv.symm k').2.val) := by
              rintro ⟨_, h2⟩
              exact hC (h2 ▸ (finProdFinEquiv.symm k').2.isLt)
            simp [hn]
        · simp only [hB, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
          have hn : ¬ ((finProdFinEquiv.symm idxB).1 = (finProdFinEquiv.symm j').1 ∧
              (finProdFinEquiv.symm idxB).2.val = (finProdFinEquiv.symm j').2.val) := by
            rintro ⟨_, h2⟩
            exact hB (h2 ▸ (finProdFinEquiv.symm j').2.isLt)
          simp [hn]
      · intro i' _ hne
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ idxA) h
    have hT₂_val : T₂ idxA idxB idxC =
        if (finProdFinEquiv.symm idxB).2 = 2 ∧ (finProdFinEquiv.symm idxC).2 = 2 then
          matMulTensor R 2 2 3 idxA idxB idxC else 0 := by
      simp only [T₂, mapModes, N₂, Matrix.one_apply]
      rw [Finset.sum_eq_single idxA]
      · simp only [↓reduceIte, one_mul]
        by_cases hB : (finProdFinEquiv.symm idxB).2 = 2
        · by_cases hC : (finProdFinEquiv.symm idxC).2 = 2
          · simp only [hB, hC, and_self, ↓reduceIte]
            let j₀ : Fin (2 * 1) := finProdFinEquiv ((finProdFinEquiv.symm idxB).1, 0)
            let k₀ : Fin (2 * 1) := finProdFinEquiv ((finProdFinEquiv.symm idxC).1, 0)
            rw [Finset.sum_eq_single j₀]
            · rw [Finset.sum_eq_single k₀]
              · simp only [j₀, k₀, Equiv.symm_apply_apply, hB, hC, and_self, ↓reduceIte, one_mul,
                  matMulTensor]
              · intro k' _ hne
                have hn : (finProdFinEquiv.symm idxC).1 ≠ (finProdFinEquiv.symm k').1 := by
                  intro h1
                  apply hne
                  apply finProdFinEquiv.symm.injective
                  rw [Equiv.symm_apply_apply]
                  exact Prod.ext h1.symm (Subsingleton.elim _ _)
                simp [hn]
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · intro j' _ hne
              refine Finset.sum_eq_zero fun k' _ => ?_
              have hn : (finProdFinEquiv.symm idxB).1 ≠ (finProdFinEquiv.symm j').1 := by
                intro h1
                apply hne
                apply finProdFinEquiv.symm.injective
                rw [Equiv.symm_apply_apply]
                exact Prod.ext h1.symm (Subsingleton.elim _ _)
              simp [hn]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · simp only [hC, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
            simp only [mul_zero, zero_mul]
        · simp only [hB, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
          simp only [and_false, ↓reduceIte, zero_mul]
      · intro i' _ hne
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ idxA) h
    rw [hT₁_val, hT₂_val]
    have hB3 := (finProdFinEquiv.symm idxB).2.isLt
    have hC3 := (finProdFinEquiv.symm idxC).2.isLt
    by_cases hB2 : (finProdFinEquiv.symm idxB).2 = 2 <;>
    by_cases hC2 : (finProdFinEquiv.symm idxC).2 = 2
    · have hBn : ¬ (finProdFinEquiv.symm idxB).2.val < 2 := by rw [hB2]; decide
      split_ifs with h1 h2 h3
      · exfalso; exact hBn h1.1
      · exfalso; exact hBn h1.1
      · simp
      · exfalso; exact h3 ⟨hB2, hC2⟩
    · have hBn : ¬ (finProdFinEquiv.symm idxB).2.val < 2 := by rw [hB2]; decide
      have hBC : (finProdFinEquiv.symm idxB).2 ≠ (finProdFinEquiv.symm idxC).2 := by
        rw [hB2]; exact Ne.symm hC2
      have hM : matMulTensor R 2 2 3 idxA idxB idxC = 0 := by
        simp [matMulTensor, hBC]
      rw [hM]
      split_ifs <;> simp
    · have hCn : ¬ (finProdFinEquiv.symm idxC).2.val < 2 := by rw [hC2]; decide
      have hBC : (finProdFinEquiv.symm idxB).2 ≠ (finProdFinEquiv.symm idxC).2 := by
        rw [hC2]; exact hB2
      have hM : matMulTensor R 2 2 3 idxA idxB idxC = 0 := by
        simp [matMulTensor, hBC]
      rw [hM]
      split_ifs <;> simp
    · have hBlt : (finProdFinEquiv.symm idxB).2.val < 2 := by
        have : (finProdFinEquiv.symm idxB).2.val ≠ 2 := fun hv => hB2 (Fin.ext hv)
        omega
      have hClt : (finProdFinEquiv.symm idxC).2.val < 2 := by
        have : (finProdFinEquiv.symm idxC).2.val ≠ 2 := fun hv => hC2 (Fin.ext hv)
        omega
      split_ifs with h1 h2 h3
      · exfalso; exact hB2 h2.1
      · simp
      · exfalso; exact h1 ⟨hBlt, hClt⟩
      · exfalso; exact h1 ⟨hBlt, hClt⟩
  rw [hEq, bilinearRank_le_iff]
  exact hasBilinearDecomp_add hT₁ hT₂

/-! ## Section 2: Recursive Block Strassen Algorithm on `2^k × 2^k` Matrices (`7^k` Products) -/

/-- Index equivalence `Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k)` splitting a `2^{k+1}`-index into
its top-half/bottom-half bit `Fin 2` and sub-block index `Fin (2 ^ k)`. -/
def pow2BlockEquiv (k : Nat) : Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k) :=
  (finCongr (by rw [Nat.pow_succ, Nat.mul_comm])).trans finProdFinEquiv.symm

/-- View a `2^{k+1} × 2^{k+1}` matrix over `R` as a `2 × 2` matrix of `2^k × 2^k` blocks. -/
def splitBlockPow2 {R : Type*} {k : Nat}
    (A : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
  fun bi bj i j => A ((pow2BlockEquiv k).symm (bi, i)) ((pow2BlockEquiv k).symm (bj, j))

/-- Reassemble a `2 × 2` matrix of `2^k × 2^k` blocks into a `2^{k+1} × 2^{k+1}` matrix. -/
def joinBlockPow2 {R : Type*} {k : Nat}
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R :=
  fun x y =>
    let px := pow2BlockEquiv k x
    let py := pow2BlockEquiv k y
    M px.1 py.1 px.2 py.2

/-- `joinBlockPow2 (splitBlockPow2 A) = A`. -/
@[simp] theorem joinBlockPow2_splitBlockPow2 {R : Type*} {k : Nat}
    (A : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    joinBlockPow2 (splitBlockPow2 A) = A := by
  ext x y
  simp [joinBlockPow2, splitBlockPow2]

/-- `splitBlockPow2 (joinBlockPow2 M) = M`. -/
@[simp] theorem splitBlockPow2_joinBlockPow2 {R : Type*} {k : Nat}
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)) :
    splitBlockPow2 (joinBlockPow2 M) = M := by
  ext bi bj i j
  simp [splitBlockPow2, joinBlockPow2]

/-- Exact block matrix multiplication compatibility:
`splitBlockPow2 (A * B) = splitBlockPow2 A * splitBlockPow2 B`. -/
theorem splitBlockPow2_mul {R : Type*} [Semiring R] {k : Nat}
    (A B : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    splitBlockPow2 (A * B) = splitBlockPow2 A * splitBlockPow2 B := by
  ext bi bj i j
  simp only [splitBlockPow2, Matrix.mul_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp (pow2BlockEquiv k).symm]
  rw [Fintype.sum_prod_type]

/-- Recursive block Strassen multiplication `strassenPow2 k A B` for `2^k × 2^k` matrices over any
ring `R`, performing exactly `7` recursive half-size multiplications at each level. -/
def strassenPow2 {R : Type*} [Ring R] :
    (k : Nat) →
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => Matrix.of fun _ _ => A 0 0 * B 0 0
  | k + 1, A, B =>
    let a := splitBlockPow2 A
    let b := splitBlockPow2 B
    let m0 := strassenPow2 k (a 0 0 + a 1 1) (b 0 0 + b 1 1)
    let m1 := strassenPow2 k (a 1 0 + a 1 1) (b 0 0)
    let m2 := strassenPow2 k (a 0 0) (b 0 1 - b 1 1)
    let m3 := strassenPow2 k (a 1 1) (b 1 0 - b 0 0)
    let m4 := strassenPow2 k (a 0 0 + a 0 1) (b 1 1)
    let m5 := strassenPow2 k (a 1 0 - a 0 0) (b 0 0 + b 0 1)
    let m6 := strassenPow2 k (a 0 1 - a 1 1) (b 1 0 + b 1 1)
    joinBlockPow2 (Matrix.of fun bi bj =>
      match bi, bj with
      | 0, 0 => m0 + m3 - m4 + m6
      | 0, 1 => m2 + m4
      | 1, 0 => m1 + m3
      | 1, 1 => m0 - m1 + m2 + m5)

/-- **Exact Correctness of Recursive Block Strassen (`strassenPow2_eq_mul`):**
For every `k : Nat`, every ring `R`, and all `2^k × 2^k` matrices `A, B`,
`strassenPow2 k A B = A * B`. -/
theorem strassenPow2_eq_mul {R : Type*} [Ring R] :
    ∀ (k : Nat) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      strassenPow2 k A B = A * B
  | 0, A, B => by
    ext i j
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hi; subst hj
    simp [strassenPow2, Matrix.mul_apply]
  | k + 1, A, B => by
    dsimp only [strassenPow2]
    simp only [strassenPow2_eq_mul k]
    have h2 : Matrix.of (fun bi bj : Fin 2 =>
        match bi, bj with
        | 0, 0 =>
            (splitBlockPow2 A 0 0 + splitBlockPow2 A 1 1) *
                (splitBlockPow2 B 0 0 + splitBlockPow2 B 1 1) +
              splitBlockPow2 A 1 1 * (splitBlockPow2 B 1 0 - splitBlockPow2 B 0 0) -
              (splitBlockPow2 A 0 0 + splitBlockPow2 A 0 1) * splitBlockPow2 B 1 1 +
              (splitBlockPow2 A 0 1 - splitBlockPow2 A 1 1) *
                (splitBlockPow2 B 1 0 + splitBlockPow2 B 1 1)
        | 0, 1 =>
            splitBlockPow2 A 0 0 * (splitBlockPow2 B 0 1 - splitBlockPow2 B 1 1) +
              (splitBlockPow2 A 0 0 + splitBlockPow2 A 0 1) * splitBlockPow2 B 1 1
        | 1, 0 =>
            (splitBlockPow2 A 1 0 + splitBlockPow2 A 1 1) * splitBlockPow2 B 0 0 +
              splitBlockPow2 A 1 1 * (splitBlockPow2 B 1 0 - splitBlockPow2 B 0 0)
        | 1, 1 =>
            (splitBlockPow2 A 0 0 + splitBlockPow2 A 1 1) *
                (splitBlockPow2 B 0 0 + splitBlockPow2 B 1 1) -
              (splitBlockPow2 A 1 0 + splitBlockPow2 A 1 1) * splitBlockPow2 B 0 0 +
              splitBlockPow2 A 0 0 * (splitBlockPow2 B 0 1 - splitBlockPow2 B 1 1) +
              (splitBlockPow2 A 1 0 - splitBlockPow2 A 0 0) *
                (splitBlockPow2 B 0 0 + splitBlockPow2 B 0 1)) =
        strassen2x2 (splitBlockPow2 A) (splitBlockPow2 B) := by
      ext bi bj
      fin_cases bi <;> fin_cases bj <;> rfl
    rw [h2, strassen2x2_eq_mul, ← splitBlockPow2_mul, joinBlockPow2_splitBlockPow2]

/-- Exact scalar-multiplication recurrence of `strassenPow2 k`: `1` at `k = 0`, `7 * M(k)` at `k + 1`. -/
def strassenPow2MulCount : Nat → Nat
  | 0 => 1
  | k + 1 => 7 * strassenPow2MulCount k

/-- Exact scalar-addition/subtraction count of `strassenPow2 k`: `0` at `k = 0`,
`7 * A(k) + 18 * (2 ^ k) ^ 2` at `k + 1` (`10` input block combinations + `8` output combinations). -/
def strassenPow2AddCount : Nat → Nat
  | 0 => 0
  | k + 1 => 7 * strassenPow2AddCount k + 18 * (2 ^ k) ^ 2

/-- Closed-form exact multiplication count: `strassenPow2MulCount k = 7 ^ k`. -/
theorem strassenPow2MulCount_eq (k : Nat) : strassenPow2MulCount k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [strassenPow2MulCount, ih, Nat.pow_succ, Nat.mul_comm]

/-- Closed-form addition count: `strassenPow2AddCount k = 6 * (7 ^ k - 4 ^ k)`
(equivalently `strassenPow2AddCount k + 6 * 4 ^ k = 6 * 7 ^ k`). -/
theorem strassenPow2AddCount_closed (k : Nat) :
    strassenPow2AddCount k + 6 * 4 ^ k = 6 * 7 ^ k := by
  induction k with
  | zero => simp [strassenPow2AddCount]
  | succ k ih =>
    simp only [strassenPow2AddCount]
    have h4 : (2 ^ k) ^ 2 = 4 ^ k := by
      rw [← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul]
    rw [h4]
    have hpow4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow7 : 7 ^ (k + 1) = 7 * 7 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow4, hpow7]
    linarith

/-- Total arithmetic operations of `strassenPow2 k`:
`strassenPow2MulCount k + strassenPow2AddCount k = 7 * 7 ^ k - 6 * 4 ^ k ≤ 7 * 7 ^ k`. -/
theorem strassenPow2_totalOps_le (k : Nat) :
    strassenPow2MulCount k + strassenPow2AddCount k + 6 * 4 ^ k = 7 * 7 ^ k := by
  have hm := strassenPow2MulCount_eq k
  have ha := strassenPow2AddCount_closed k
  linarith

/-- Strict domination over schoolbook `O(n^3)` multiplication (`8^k`):
for every `k ≥ 1`, `strassenPow2MulCount k < 8 ^ k`. -/
theorem strassenPow2MulCount_lt_naive {k : Nat} (hk : 1 ≤ k) :
    strassenPow2MulCount k < 8 ^ k := by
  rw [strassenPow2MulCount_eq]
  exact Nat.pow_lt_pow_left (by omega) (by omega)

/-- Exact real-exponent identity `(7 : ℝ) ^ k = ((2 ^ k : Nat) : ℝ) ^ Real.logb 2 7`, witnessing
that `n = 2^k` matrices are multiplied in `n^{\log_2 7}` scalar multiplications. -/
theorem strassen69_pow2_real_exponent (k : Nat) :
    ((strassenPow2MulCount k : Nat) : ℝ) = ((2 ^ k : Nat) : ℝ) ^ Real.logb 2 7 := by
  rw [strassenPow2MulCount_eq]
  push_cast
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have h7pos : (0 : ℝ) < (7 : ℝ) := by norm_num
  have hbase : (2 : ℝ) ^ Real.logb 2 7 = (7 : ℝ) :=
    Real.rpow_logb h2pos (by norm_num) h7pos
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]

/-- **Iterated Kronecker Tensor-Rank Upper Bound (`strassen69_pow2_rank_le`):**
For every commutative ring `R` and every `k : Nat`,
`bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k`. -/
theorem strassen69_pow2_rank_le (R : Type*) [CommRing R] :
    ∀ k : Nat, bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k
  | 0 => by
    rw [bilinearRank_le_iff]
    simpa using hasBilinearDecomp_mul_left_mid (matMulTensor R 1 1 1)
  | k + 1 => by
    have ih := strassen69_pow2_rank_le R k
    have h2 := strassen69_two_by_two_rank_le_seven R
    have hkron := matMulTensor_kron_rank_le (F := R) (2 ^ k) (2 ^ k) (2 ^ k) 2 2 2
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow]
    calc
      bilinearRank (matMulTensor R (2 ^ k * 2) (2 ^ k * 2) (2 ^ k * 2))
          ≤ bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) *
              bilinearRank (matMulTensor R 2 2 2) := hkron
      _ ≤ 7 ^ k * 7 := Nat.mul_le_mul ih h2
      _ = 7 ^ (k + 1) := (Nat.pow_succ 7 k).symm

/-- **Strassen's `O(n^{\log_2 7})` General-`n` Padding Upper Bound (`strassen69_general_n_rank_le`):**
For any `n ≥ 1`, embedding `n × n` into `2^k × 2^k` (where `n ≤ 2^k < 2 * n`) yields
`bilinearRank (matMulTensor R n n n) ≤ 7 ^ k` (and hence `≤ 7 * n^{\log_2 7}`!). -/
theorem matMulTensor_mono_rank {F : Type*} [CommSemiring F]
    {m k n m' k' n' : Nat} (hm : m ≤ m') (hk : k ≤ k') (hn : n ≤ n') :
    bilinearRank (matMulTensor F m k n) ≤ bilinearRank (matMulTensor F m' k' n') := by
  let embM : Fin m → Fin m' := Fin.castLE hm
  let embK : Fin k → Fin k' := Fin.castLE hk
  let embN : Fin n → Fin n' := Fin.castLE hn
  let M₁ : Matrix (Fin (m * k)) (Fin (m' * k')) F := fun idx idx' =>
    let p := finProdFinEquiv.symm idx
    if idx' = finProdFinEquiv (embM p.1, embK p.2) then 1 else 0
  let M₂ : Matrix (Fin (k * n)) (Fin (k' * n')) F := fun idx idx' =>
    let p := finProdFinEquiv.symm idx
    if idx' = finProdFinEquiv (embK p.1, embN p.2) then 1 else 0
  let M₃ : Matrix (Fin (m * n)) (Fin (m' * n')) F := fun idx idx' =>
    let p := finProdFinEquiv.symm idx
    if idx' = finProdFinEquiv (embM p.1, embN p.2) then 1 else 0
  have hMap : mapModes M₁ M₂ M₃ (matMulTensor F m' k' n') = matMulTensor F m k n := by
    funext idxA idxB idxC
    simp only [mapModes, M₁, M₂, M₃]
    -- Collapse each sum to the single embedded index!
    set pA := finProdFinEquiv.symm idxA
    set pB := finProdFinEquiv.symm idxB
    set pC := finProdFinEquiv.symm idxC
    rw [Finset.sum_eq_single (finProdFinEquiv (embM pA.1, embK pA.2))]
    · rw [Finset.sum_eq_single (finProdFinEquiv (embK pB.1, embN pB.2))]
      · rw [Finset.sum_eq_single (finProdFinEquiv (embM pC.1, embN pC.2))]
        · simp only [↓reduceIte, one_mul, matMulTensor, Equiv.symm_apply_apply]
          refine if_congr ?_ rfl rfl
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨Fin.castLE_injective hm h1, Fin.castLE_injective hk h2,
              Fin.castLE_injective hn h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨congrArg embM h1, congrArg embK h2, congrArg embN h3⟩
        · intro k' _ hne
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j' _ hne
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hMap]
  exact bilinearRank_mapModes_le M₁ M₂ M₃ (matMulTensor F m' k' n')

/-- General `n`-size Strassen upper bound: for any `n ≤ 2 ^ k`,
`bilinearRank (matMulTensor R n n n) ≤ 7 ^ k`. -/
theorem strassen69_general_n_rank_le (R : Type*) [CommRing R] {n k : Nat} (hle : n ≤ 2 ^ k) :
    bilinearRank (matMulTensor R n n n) ≤ 7 ^ k :=
  le_trans (matMulTensor_mono_rank hle hle hle) (strassen69_pow2_rank_le R k)

/-! ## Section 3: Strassen's Block Matrix Inversion & Schur-Complement Determinant Reduction -/

/-- The **Schur complement** `S = D - C * A⁻¹ * B` of the top-left block `A` in `fromBlocks A B C D`. -/
def schurComplement {R : Type*} [Ring R] {m n : Nat}
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R)
    (Ainv : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  D - C * Ainv * B

/-- **Strassen's `2 × 2` Block Matrix Inverse Formula (`blockInv2x2`):**
Given `Ainv = A⁻¹` and `Sinv = (D - C A⁻¹ B)⁻¹`, computes `(fromBlocks A B C D)⁻¹` using only
`2` half-size inversions (`Ainv`, `Sinv`) and `6` half-size matrix multiplications:
1. `X := Ainv * B`,
2. `Y := C * Ainv`,
3. `S := D - C * X` (`= D - Y * B`),
4. `Z := Sinv * Y`,
5. `W := X * Z`,
6. `U := X * Sinv`,
producing `fromBlocks (Ainv + W) (-U) (-Z) Sinv`. -/
def blockInv2x2 {R : Type*} [Ring R] {m n : Nat}
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (Ainv : Matrix (Fin m) (Fin m) R)
    (Sinv : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
  let X := Ainv * B
  let Y := C * Ainv
  let Z := Sinv * Y
  let U := X * Sinv
  let W := X * Z
  Matrix.fromBlocks (Ainv + W) (-U) (-Z) Sinv

/-- **Right Inverse Identity for Strassen's Block Inversion (`blockInv2x2_mul_right`):**
Over any ring `R`, if `A * Ainv = 1` and `schurComplement B C D Ainv * Sinv = 1`, then
`Matrix.fromBlocks A B C D * blockInv2x2 B C Ainv Sinv = 1`. -/
theorem blockInv2x2_mul_right {R : Type*} [Ring R] {m n : Nat}
    (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R)
    (Ainv : Matrix (Fin m) (Fin m) R)
    (Sinv : Matrix (Fin n) (Fin n) R)
    (hA : A * Ainv = 1)
    (hS : schurComplement B C D Ainv * Sinv = 1) :
    Matrix.fromBlocks A B C D * blockInv2x2 B C Ainv Sinv = 1 := by
  dsimp only [blockInv2x2]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · -- Top-left block: `A * (Ainv + Ainv * B * (Sinv * (C * Ainv))) + B * (-(Sinv * (C * Ainv))) = 1`
    have h1 : A * (Ainv * B * (Sinv * (C * Ainv))) = B * (Sinv * (C * Ainv)) := by
      calc
        A * (Ainv * B * (Sinv * (C * Ainv)))
            = (A * Ainv) * B * (Sinv * (C * Ainv)) := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin m) (Fin m) R) * B * (Sinv * (C * Ainv)) := by rw [hA]
        _ = B * (Sinv * (C * Ainv)) := by simp only [Matrix.one_mul]
    rw [Matrix.mul_add, hA, h1, Matrix.mul_neg, add_assoc, add_neg_cancel, add_zero]
  · -- Top-right block: `A * (-(Ainv * B * Sinv)) + B * Sinv = 0`
    have h1 : A * (Ainv * B * Sinv) = B * Sinv := by
      calc
        A * (Ainv * B * Sinv) = (A * Ainv) * B * Sinv := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix (Fin m) (Fin m) R) * B * Sinv := by rw [hA]
        _ = B * Sinv := by simp only [Matrix.one_mul]
    rw [Matrix.mul_neg, h1, neg_add_cancel]
  · -- Bottom-left block: `C * (Ainv + Ainv * B * (Sinv * (C * Ainv))) + D * (-(Sinv * (C * Ainv))) = 0`
    have hS' : (D - C * Ainv * B) * Sinv = 1 := hS
    calc
      C * (Ainv + Ainv * B * (Sinv * (C * Ainv))) + D * -(Sinv * (C * Ainv))
          = C * Ainv + C * Ainv * B * Sinv * (C * Ainv) - D * Sinv * (C * Ainv) := by
            simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
      _ = C * Ainv - (D - C * Ainv * B) * Sinv * (C * Ainv) := by
            rw [Matrix.sub_mul, Matrix.sub_mul]
            abel
      _ = C * Ainv - (1 : Matrix (Fin n) (Fin n) R) * (C * Ainv) := by rw [hS']
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  · -- Bottom-right block: `C * (-(Ainv * B * Sinv)) + D * Sinv = 1`
    have hS' : (D - C * Ainv * B) * Sinv = 1 := hS
    calc
      C * -(Ainv * B * Sinv) + D * Sinv
          = D * Sinv - C * Ainv * B * Sinv := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
      _ = (D - C * Ainv * B) * Sinv := (Matrix.sub_mul D (C * Ainv * B) Sinv).symm
      _ = 1 := hS'

/-- **Left Inverse Identity for Strassen's Block Inversion (`blockInv2x2_mul_left`):**
Over any ring `R`, if `Ainv * A = 1` and `Sinv * schurComplement B C D Ainv = 1`, then
`blockInv2x2 B C Ainv Sinv * Matrix.fromBlocks A B C D = 1`. -/
theorem blockInv2x2_mul_left {R : Type*} [Ring R] {m n : Nat}
    (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R)
    (Ainv : Matrix (Fin m) (Fin m) R)
    (Sinv : Matrix (Fin n) (Fin n) R)
    (hA : Ainv * A = 1)
    (hS : Sinv * schurComplement B C D Ainv = 1) :
    blockInv2x2 B C Ainv Sinv * Matrix.fromBlocks A B C D = 1 := by
  dsimp only [blockInv2x2]
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · -- Top-left block
    have h1 : Ainv * B * (Sinv * (C * Ainv)) * A = Ainv * B * Sinv * C := by
      calc
        Ainv * B * (Sinv * (C * Ainv)) * A
            = Ainv * B * Sinv * C * (Ainv * A) := by simp only [Matrix.mul_assoc]
        _ = Ainv * B * Sinv * C * (1 : Matrix (Fin m) (Fin m) R) := by rw [hA]
        _ = Ainv * B * Sinv * C := by simp only [Matrix.mul_one]
    rw [Matrix.add_mul, hA, h1, Matrix.neg_mul, add_assoc, add_neg_cancel, add_zero]
  · -- Top-right block
    have hS' : Sinv * (D - C * Ainv * B) = 1 := hS
    calc
      (Ainv + Ainv * B * (Sinv * (C * Ainv))) * B + -(Ainv * B * Sinv) * D
          = Ainv * B + Ainv * B * (Sinv * (C * Ainv * B)) - Ainv * B * (Sinv * D) := by
            simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = Ainv * B - Ainv * B * (Sinv * (D - C * Ainv * B)) := by
            rw [Matrix.mul_sub, Matrix.mul_sub]
            abel
      _ = Ainv * B - Ainv * B * (1 : Matrix (Fin n) (Fin n) R) := by rw [hS']
      _ = 0 := by rw [Matrix.mul_one, sub_self]
  · -- Bottom-left block
    have h1 : Sinv * (C * Ainv) * A = Sinv * C := by
      calc
        Sinv * (C * Ainv) * A = Sinv * C * (Ainv * A) := by simp only [Matrix.mul_assoc]
        _ = Sinv * C * (1 : Matrix (Fin m) (Fin m) R) := by rw [hA]
        _ = Sinv * C := by simp only [Matrix.mul_one]
    rw [Matrix.neg_mul, h1, neg_add_cancel]
  · -- Bottom-right block
    have hS' : Sinv * (D - C * Ainv * B) = 1 := hS
    calc
      -(Sinv * (C * Ainv)) * B + Sinv * D
          = Sinv * D - Sinv * (C * Ainv * B) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
      _ = Sinv * (D - C * Ainv * B) := (Matrix.mul_sub Sinv D (C * Ainv * B)).symm
      _ = 1 := hS'

/-- **Schur-Complement Block-LDU Factorization (`fromBlocks_schur_factorization`):**
Over any ring `R`, whenever `A * Ainv = 1`,
`fromBlocks A B C D = fromBlocks 1 0 (C * Ainv) 1 * fromBlocks A B 0 (D - C * Ainv * B)`. -/
theorem fromBlocks_schur_factorization {R : Type*} [Ring R] {m n : Nat}
    (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R)
    (Ainv : Matrix (Fin m) (Fin m) R)
    (hA : Ainv * A = 1) :
    Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 0 (C * Ainv) 1 *
        Matrix.fromBlocks A B 0 (schurComplement B C D Ainv) := by
  rw [Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_assoc, hA, Matrix.mul_one, Matrix.one_mul, add_zero]
  · simp only [Matrix.one_mul, schurComplement, Matrix.mul_assoc, add_sub_cancel]

/-- **Schur-Complement Determinant Formula (`blockDet_schur_complement`):**
Over any commutative ring `R`, whenever `Ainv * A = 1`,
`det (fromBlocks A B C D) = det A * det (D - C * Ainv * B)`. -/
theorem blockDet_schur_complement {R : Type*} [CommRing R] {m n : Nat}
    (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R)
    (D : Matrix (Fin n) (Fin n) R)
    (Ainv : Matrix (Fin m) (Fin m) R)
    (hA : Ainv * A = 1) :
    (Matrix.fromBlocks A B C D).det = A.det * (schurComplement B C D Ainv).det := by
  rw [fromBlocks_schur_factorization A B C D Ainv hA, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, one_mul]

/-- Multiplication cost recurrence of Strassen's recursive `2^k × 2^k` block inversion algorithm:
`I(0) = 0` (1 scalar inversion, 0 multiplications), `I(k + 1) = 2 * I(k) + 6 * 7 ^ k`
(`2` half-size inversions + `6` half-size Strassen multiplications). -/
def strassenInvMulCost : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * strassenInvMulCost k + 6 * strassenPow2MulCount k

/-- Scalar-inversion count of Strassen's recursive `2^k × 2^k` block inversion: `2 ^ k` scalar
inversions total (only `O(n)` divisions!). -/
def strassenInvDivCount : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * strassenInvDivCount k

/-- Exact scalar-division count: `strassenInvDivCount k = 2 ^ k`. -/
theorem strassenInvDivCount_eq (k : Nat) : strassenInvDivCount k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [strassenInvDivCount, ih, Nat.pow_succ, Nat.mul_comm]

/-- **Exact Closed Form for Strassen's Block Inversion Multiplication Cost
(`strassenInvMulCost_closed`):**
`5 * strassenInvMulCost k + 6 * 2 ^ k = 6 * 7 ^ k` (i.e., `I(k) = (6/5) * (7^k - 2^k)`). -/
theorem strassenInvMulCost_closed (k : Nat) :
    5 * strassenInvMulCost k + 6 * 2 ^ k = 6 * 7 ^ k := by
  induction k with
  | zero => simp [strassenInvMulCost]
  | succ k ih =>
    simp only [strassenInvMulCost, strassenPow2MulCount_eq]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h7 : 7 ^ (k + 1) = 7 * 7 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2, h7]
    linarith

/-- **Strassen's `O(n^{\log_2 7})` Block Inversion & Determinant Upper Bound
(`strassenInvMulCost_le`):**
For every `k : Nat`, `strassenInvMulCost k ≤ 2 * 7 ^ k` (and indeed `5 * I(k) ≤ 6 * 7 ^ k`),
showing that matrix inversion and determinant (when leading principal minors are invertible)
have the **same** asymptotic exponent `log₂ 7 < 3` as matrix multiplication! -/
theorem strassenInvMulCost_le (k : Nat) :
    5 * strassenInvMulCost k ≤ 6 * 7 ^ k ∧ strassenInvMulCost k ≤ 2 * 7 ^ k := by
  have h := strassenInvMulCost_closed k
  omega

/-- **Complete Strassen (1969) Upper-Bound Package (`strassen69_upper_bound_package`):**
Combines all four pillars of Strassen (1969) over any commutative ring `R`:
1. `bilinearRank (matMulTensor R 2 2 2) ≤ 7`,
2. exact `2^k × 2^k` block Strassen correctness `strassenPow2 k A B = A * B` in `7 ^ k` scalar
   multiplications (`< 8 ^ k` for `k ≥ 1`, equal to `(2 ^ k)^{\log_2 7}`),
3. tensor-rank bound `bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k`,
4. exact Schur-complement block inversion & determinant reduction in `≤ (6/5) * 7 ^ k`
   multiplications and `2 ^ k` scalar inversions. -/
theorem strassen69_upper_bound_package (R : Type*) [CommRing R] :
    bilinearRank (matMulTensor R 2 2 2) ≤ 7 ∧
    (∀ k : Nat, ∀ A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R,
      strassenPow2 k A B = A * B) ∧
    (∀ k : Nat, strassenPow2MulCount k = 7 ^ k) ∧
    (∀ k : Nat, bilinearRank (matMulTensor R (2 ^ k) (2 ^ k) (2 ^ k)) ≤ 7 ^ k) ∧
    (∀ k : Nat, 5 * strassenInvMulCost k + 6 * 2 ^ k = 6 * 7 ^ k ∧
      strassenInvDivCount k = 2 ^ k) :=
  ⟨strassen69_two_by_two_rank_le_seven R,
   fun k A B => strassenPow2_eq_mul k A B,
   strassenPow2MulCount_eq,
   strassen69_pow2_rank_le R,
   fun k => ⟨strassenInvMulCost_closed k, strassenInvDivCount_eq k⟩⟩

end PNP.HK71StrassenRank7UpperCore
