/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HK71BilinearTensorRankCore
import PNP.IQSArbitraryCharNonCommRankCore
import Mathlib.Tactic.FieldSimp

/-!
# Commuting Extensions, Strassen Bridge, and Essential Uniqueness (Koiran 2024)

This module formalizes the structural theory of commuting extensions from Sections 1–3 of:
- Pascal Koiran, *"On the Uniqueness and Computation of Commuting Extensions"*,
  *Linear Algebra Appl.* (2024), `doi:10.1016/j.laa.2024.10.004`, `arXiv:2401.01302v1`.

## Main Definitions & Results

1. **Block Decomposition, Commuting Extensions, and `GL_{r-n}(K)` Gauge (`Section 1`):**
   - `IsCommutingExt`, `topLeftBlock`, `topRightBlock`, `botLeftBlock`, `botRightBlock`, and
     `ofBlocks` (`Eq. 1`).
   - `rhoAction` (`Eq. 2`), `ExtEquiv`, and `EssentiallyUnique`, showing `rhoAction` preserves
     products, traces, and commuting extensions.
2. **Strassen 1983 Bridge (`Section 2`):**
   - `diagCommutingExt_implies_hasMatrixFamilyRank` and `bilinearRank_le_of_diagCommutingExt` link
     simultaneously diagonalizable commuting extensions directly to
     `PNP.HK71BilinearTensorRankCore.HasMatrixFamilyRank` and `bilinearRank`.
   - `diagFactorization_lifts_to_commutingExt` and `hasMatrixFamilyRank_lifts_of_unit_in_span`
     lift full-support decompositions containing `I_n ∈ InMatrixSpan A`
     (`PNP.IQSArbitraryCharNonCommRankCore`) back to simultaneously diagonalizable commuting
     extensions.
3. **Boundary Witnesses (`Section 3`):**
   - `commutingExt_size_self` (`r = n`), `nilpotentExt` (`r = 2n` nilpotent non-uniqueness,
     `Eq. 3`), and `p = 2, r = 3` non-uniqueness over the explicit field `QSqrt2` (`Example 2`).
4. **Commutator Structure & Essential Uniqueness (`Sections 4–5`):**
   - `Lemma 3` (`lemma3_commutator_eq_blocks`, `lemma3_rank_commutator_le`,
     `lemma3_full_rank_decomp`), `Proposition 4` (`prop4_triple_dim_le`,
     `prop4_full_rank_decomp`), `Corollary 5` (`cor5_colSpace_block_eq_inter`), and `Lemma 6`
     (`lemma6_topRight_commutator`).
   - `Lemma 8` (`lemma8_directSum_eq_of_sum_eq`), `Lemma 9`
     (`lemma9_directSum_solve_iff_and_unique`), `Theorem 7` (`theorem7_eq_of_topRight_eq`),
     `Theorem 1` (`theorem1_minimality`, `theorem1_essentially_unique`), and `Theorem 10`
     (`theorem10_minimality`, `theorem10_essentially_unique`).
-/

set_option autoImplicit false

namespace PNP.Koiran24CommutingExtensionsCore

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.IQSArbitraryCharNonCommRankCore

/-! ## Section 1: Block Decomposition, Commuting Extensions, and `GL_{r-n}` Action -/

section Blocks

variable {K : Type*}

/-- Embeds a top-block index `i : Fin n` into `Fin r` given `n ≤ r`. -/
def castTop {n r : Nat} (hnr : n ≤ r) (i : Fin n) : Fin r :=
  Fin.castLE hnr i

/-- Embeds a bottom-block index `j : Fin (r - n)` into `Fin r` given `n ≤ r`. -/
def castBot {n r : Nat} (hnr : n ≤ r) (j : Fin (r - n)) : Fin r :=
  ⟨n + j.val, by omega⟩

/-- Equivalence between `Fin n ⊕ Fin (r - n)` and `Fin r` for block matrix reindexing. -/
def blockEquiv {n r : Nat} (hnr : n ≤ r) : Fin n ⊕ Fin (r - n) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hnr))

/-- Left embedding under `blockEquiv` equals `castTop`. -/
@[simp]
theorem blockEquiv_inl {n r : Nat} (hnr : n ≤ r) (i : Fin n) :
    blockEquiv hnr (.inl i) = castTop hnr i := by
  ext
  simp [blockEquiv, castTop]

/-- Right embedding under `blockEquiv` equals `castBot`. -/
@[simp]
theorem blockEquiv_inr {n r : Nat} (hnr : n ≤ r) (j : Fin (r - n)) :
    blockEquiv hnr (.inr j) = castBot hnr j := by
  ext
  simp [blockEquiv, castBot]

/-- Inverse of `blockEquiv` on `castTop`. -/
@[simp]
theorem blockEquiv_symm_castTop {n r : Nat} (hnr : n ≤ r) (i : Fin n) :
    (blockEquiv hnr).symm (castTop hnr i) = .inl i := by
  rw [← blockEquiv_inl hnr, (blockEquiv hnr).symm_apply_apply]

/-- Inverse of `blockEquiv` on `castBot`. -/
@[simp]
theorem blockEquiv_symm_castBot {n r : Nat} (hnr : n ≤ r) (j : Fin (r - n)) :
    (blockEquiv hnr).symm (castBot hnr j) = .inr j := by
  rw [← blockEquiv_inr hnr, (blockEquiv hnr).symm_apply_apply]

/-- Top-left `n × n` block of an `r × r` matrix (`n ≤ r`). -/
def topLeftBlock {n r : Nat} (hnr : n ≤ r) (Z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => Z (castTop hnr i) (castTop hnr j)

/-- Top-right `n × (r - n)` block of an `r × r` matrix (`n ≤ r`). -/
def topRightBlock {n r : Nat} (hnr : n ≤ r) (Z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin n) (Fin (r - n)) K :=
  fun i j => Z (castTop hnr i) (castBot hnr j)

/-- Bottom-left `(r - n) × n` block of an `r × r` matrix (`n ≤ r`). -/
def botLeftBlock {n r : Nat} (hnr : n ≤ r) (Z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin (r - n)) (Fin n) K :=
  fun i j => Z (castBot hnr i) (castTop hnr j)

/-- Bottom-right `(r - n) × (r - n)` block of an `r × r` matrix (`n ≤ r`). -/
def botRightBlock {n r : Nat} (hnr : n ≤ r) (Z : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin (r - n)) (Fin (r - n)) K :=
  fun i j => Z (castBot hnr i) (castBot hnr j)

/-- Assembles an `r × r` matrix from four blocks `(A, B, C, D)` (`Eq. 1`). -/
def ofBlocks {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.reindex (blockEquiv hnr) (blockEquiv hnr) (Matrix.fromBlocks A B C D)

/-- Top-left block of `ofBlocks hnr A B C D` is `A`. -/
@[simp]
theorem topLeftBlock_ofBlocks {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    topLeftBlock hnr (ofBlocks hnr A B C D) = A := by
  ext i j
  simp [topLeftBlock, ofBlocks]

/-- Top-right block of `ofBlocks hnr A B C D` is `B`. -/
@[simp]
theorem topRightBlock_ofBlocks {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    topRightBlock hnr (ofBlocks hnr A B C D) = B := by
  ext i j
  simp [topRightBlock, ofBlocks]

/-- Bottom-left block of `ofBlocks hnr A B C D` is `C`. -/
@[simp]
theorem botLeftBlock_ofBlocks {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    botLeftBlock hnr (ofBlocks hnr A B C D) = C := by
  ext i j
  simp [botLeftBlock, ofBlocks]

/-- Bottom-right block of `ofBlocks hnr A B C D` is `D`. -/
@[simp]
theorem botRightBlock_ofBlocks {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    botRightBlock hnr (ofBlocks hnr A B C D) = D := by
  ext i j
  simp [botRightBlock, ofBlocks]

/-- Every `r × r` matrix decomposes into its four blocks (`n ≤ r`). -/
theorem eq_ofBlocks {n r : Nat} (hnr : n ≤ r) (Z : Matrix (Fin r) (Fin r) K) :
    Z = ofBlocks hnr (topLeftBlock hnr Z) (topRightBlock hnr Z)
      (botLeftBlock hnr Z) (botRightBlock hnr Z) := by
  ext i j
  have hi : blockEquiv hnr ((blockEquiv hnr).symm i) = i := (blockEquiv hnr).apply_symm_apply i
  have hj : blockEquiv hnr ((blockEquiv hnr).symm j) = j := (blockEquiv hnr).apply_symm_apply j
  cases hsi : (blockEquiv hnr).symm i with
  | inl i' =>
    cases hsj : (blockEquiv hnr).symm j with
    | inl j' =>
      have hi' : i = castTop hnr i' := by rw [← hi, hsi, blockEquiv_inl]
      have hj' : j = castTop hnr j' := by rw [← hj, hsj, blockEquiv_inl]
      subst hi'; subst hj'
      simp [ofBlocks, topLeftBlock]
    | inr j' =>
      have hi' : i = castTop hnr i' := by rw [← hi, hsi, blockEquiv_inl]
      have hj' : j = castBot hnr j' := by rw [← hj, hsj, blockEquiv_inr]
      subst hi'; subst hj'
      simp [ofBlocks, topRightBlock]
  | inr i' =>
    cases hsj : (blockEquiv hnr).symm j with
    | inl j' =>
      have hi' : i = castBot hnr i' := by rw [← hi, hsi, blockEquiv_inr]
      have hj' : j = castTop hnr j' := by rw [← hj, hsj, blockEquiv_inl]
      subst hi'; subst hj'
      simp [ofBlocks, botLeftBlock]
    | inr j' =>
      have hi' : i = castBot hnr i' := by rw [← hi, hsi, blockEquiv_inr]
      have hj' : j = castBot hnr j' := by rw [← hj, hsj, blockEquiv_inr]
      subst hi'; subst hj'
      simp [ofBlocks, botRightBlock]

/-- Extensionality for `r × r` matrices in terms of their four blocks. -/
theorem ext_blocks {n r : Nat} (hnr : n ≤ r) {Z Z' : Matrix (Fin r) (Fin r) K}
    (hTL : topLeftBlock hnr Z = topLeftBlock hnr Z')
    (hTR : topRightBlock hnr Z = topRightBlock hnr Z')
    (hBL : botLeftBlock hnr Z = botLeftBlock hnr Z')
    (hBR : botRightBlock hnr Z = botRightBlock hnr Z') : Z = Z' := by
  rw [eq_ofBlocks hnr Z, eq_ofBlocks hnr Z', hTL, hTR, hBL, hBR]

/-- Block matrix product identity (`ofBlocks`). -/
theorem ofBlocks_mul [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin (r - n)) K)
    (C : Matrix (Fin (r - n)) (Fin n) K) (D : Matrix (Fin (r - n)) (Fin (r - n)) K)
    (A' : Matrix (Fin n) (Fin n) K) (B' : Matrix (Fin n) (Fin (r - n)) K)
    (C' : Matrix (Fin (r - n)) (Fin n) K) (D' : Matrix (Fin (r - n)) (Fin (r - n)) K) :
    ofBlocks hnr A B C D * ofBlocks hnr A' B' C' D' =
      ofBlocks hnr (A * A' + B * C') (A * B' + B * D')
        (C * A' + D * C') (C * B' + D * D') := by
  unfold ofBlocks
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Top-left block of a matrix product `Z * Z'`. -/
theorem topLeftBlock_mul [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (Z Z' : Matrix (Fin r) (Fin r) K) :
    topLeftBlock hnr (Z * Z') =
      topLeftBlock hnr Z * topLeftBlock hnr Z' +
        topRightBlock hnr Z * botLeftBlock hnr Z' := by
  conv_lhs => rw [eq_ofBlocks hnr Z, eq_ofBlocks hnr Z', ofBlocks_mul]
  exact topLeftBlock_ofBlocks hnr _ _ _ _

/-- Top-right block of a matrix product `Z * Z'`. -/
theorem topRightBlock_mul [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (Z Z' : Matrix (Fin r) (Fin r) K) :
    topRightBlock hnr (Z * Z') =
      topLeftBlock hnr Z * topRightBlock hnr Z' +
        topRightBlock hnr Z * botRightBlock hnr Z' := by
  conv_lhs => rw [eq_ofBlocks hnr Z, eq_ofBlocks hnr Z', ofBlocks_mul]
  exact topRightBlock_ofBlocks hnr _ _ _ _

/-- Bottom-left block of a matrix product `Z * Z'`. -/
theorem botLeftBlock_mul [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (Z Z' : Matrix (Fin r) (Fin r) K) :
    botLeftBlock hnr (Z * Z') =
      botLeftBlock hnr Z * topLeftBlock hnr Z' +
        botRightBlock hnr Z * botLeftBlock hnr Z' := by
  conv_lhs => rw [eq_ofBlocks hnr Z, eq_ofBlocks hnr Z', ofBlocks_mul]
  exact botLeftBlock_ofBlocks hnr _ _ _ _

/-- Bottom-right block of a matrix product `Z * Z'`. -/
theorem botRightBlock_mul [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (Z Z' : Matrix (Fin r) (Fin r) K) :
    botRightBlock hnr (Z * Z') =
      botLeftBlock hnr Z * topRightBlock hnr Z' +
        botRightBlock hnr Z * botRightBlock hnr Z' := by
  conv_lhs => rw [eq_ofBlocks hnr Z, eq_ofBlocks hnr Z', ofBlocks_mul]
  exact botRightBlock_ofBlocks hnr _ _ _ _

/-- Block representation of the identity matrix `1 : Matrix (Fin r) (Fin r) K`. -/
theorem ofBlocks_one [Semiring K] [DecidableEq K] {n r : Nat} (hnr : n ≤ r) :
    ofBlocks hnr (1 : Matrix (Fin n) (Fin n) K) 0 0 1 = 1 := by
  unfold ofBlocks
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Block trace identity `trace Z = trace (topLeftBlock Z) + trace (botRightBlock Z)`. -/
theorem trace_eq_block_sum [AddCommMonoid K] {n r : Nat} (hnr : n ≤ r)
    (Z : Matrix (Fin r) (Fin r) K) :
    Matrix.trace Z = Matrix.trace (topLeftBlock hnr Z) + Matrix.trace (botRightBlock hnr Z) := by
  have h1 : Matrix.trace Z = ∑ x : Fin n ⊕ Fin (r - n), Z (blockEquiv hnr x) (blockEquiv hnr x) := by
    unfold Matrix.trace Matrix.diag
    exact (Equiv.sum_comp (blockEquiv hnr) (fun i => Z i i)).symm
  rw [h1, Fintype.sum_sum_type]
  simp [Matrix.trace, Matrix.diag, topLeftBlock, botRightBlock]

/-- A tuple `(Z_0, ..., Z_{p-1})` of `r × r` matrices is a **commuting extension** of
`(A_0, ..., A_{p-1})` of size `r ≥ n` (`Eq. 1`) if the `Z_k` pairwise commute and each `A_k`
sits in the top-left `n × n` block of `Z_k`. -/
def IsCommutingExt [Semiring K] {p n r : Nat} (hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    (Z : Fin p → Matrix (Fin r) (Fin r) K) : Prop :=
  (∀ k l : Fin p, Z k * Z l = Z l * Z k) ∧ (∀ k : Fin p, topLeftBlock hnr (Z k) = A k)

/-- Existence of a commuting extension of size `r ≥ n` for a tuple `A`. -/
def HasCommutingExt [Semiring K] {p n r : Nat} (hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ Z : Fin p → Matrix (Fin r) (Fin r) K, IsCommutingExt hnr A Z

/-- Block-diagonal gauge matrix `diag(I_n, M)` of size `r`. -/
def gaugeDiag [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (M : Matrix (Fin (r - n)) (Fin (r - n)) K) : Matrix (Fin r) (Fin r) K :=
  ofBlocks hnr 1 0 0 M

/-- The `GL_{r-n}(K)` gauge action `ρ_M(Z) = diag(I_n, M⁻¹) * Z * diag(I_n, M)` (`Eq. 2`). -/
def rhoAction [Semiring K] {n r : Nat} (hnr : n ≤ r)
    (M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K)
    (Z : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K :=
  gaugeDiag hnr MInv * Z * gaugeDiag hnr M

/-- Explicit four-block action of `rhoAction` matching `Eq. (2)`. -/
theorem rhoAction_blocks [CommSemiring K] {n r : Nat} (hnr : n ≤ r)
    (M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K) (Z : Matrix (Fin r) (Fin r) K) :
    rhoAction hnr M MInv Z =
      ofBlocks hnr (topLeftBlock hnr Z) (topRightBlock hnr Z * M)
        (MInv * botLeftBlock hnr Z) (MInv * botRightBlock hnr Z * M) := by
  unfold rhoAction gaugeDiag
  conv_lhs =>
    rw [eq_ofBlocks hnr Z, ofBlocks_mul, ofBlocks_mul]
  simp

/-- Acting by `M = 1, MInv = 1` leaves `Z` unchanged. -/
@[simp]
theorem rhoAction_one [CommSemiring K] {n r : Nat} (hnr : n ≤ r)
    (Z : Matrix (Fin r) (Fin r) K) :
    rhoAction hnr (1 : Matrix (Fin (r - n)) (Fin (r - n)) K) 1 Z = Z := by
  rw [rhoAction_blocks]
  simp only [Matrix.mul_one, Matrix.one_mul]
  exact (eq_ofBlocks hnr Z).symm

/-- Multiplicativity `ρ_M(Z * Z') = ρ_M(Z) * ρ_M(Z')` whenever `M * MInv = 1`. -/
theorem rhoAction_mul [CommSemiring K] {n r : Nat} (hnr : n ≤ r)
    {M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K} (hMM : M * MInv = 1)
    (Z Z' : Matrix (Fin r) (Fin r) K) :
    rhoAction hnr M MInv (Z * Z') = rhoAction hnr M MInv Z * rhoAction hnr M MInv Z' := by
  classical
  have hG : gaugeDiag hnr M * gaugeDiag hnr MInv = 1 := by
    unfold gaugeDiag
    rw [ofBlocks_mul]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hMM]
    exact ofBlocks_one hnr
  calc
    rhoAction hnr M MInv (Z * Z')
        = gaugeDiag hnr MInv * Z * 1 * Z' * gaugeDiag hnr M := by
          simp only [rhoAction, Matrix.mul_one, Matrix.mul_assoc]
    _ = gaugeDiag hnr MInv * Z * (gaugeDiag hnr M * gaugeDiag hnr MInv) * Z' *
          gaugeDiag hnr M := by rw [hG]
    _ = rhoAction hnr M MInv Z * rhoAction hnr M MInv Z' := by
          simp only [rhoAction, Matrix.mul_assoc]

/-- Trace invariance `trace(ρ_M(Z)) = trace(Z)` whenever `M * MInv = 1`. -/
theorem rhoAction_trace [CommSemiring K] {n r : Nat} (hnr : n ≤ r)
    {M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K} (hMM : M * MInv = 1)
    (Z : Matrix (Fin r) (Fin r) K) :
    Matrix.trace (rhoAction hnr M MInv Z) = Matrix.trace Z := by
  rw [rhoAction_blocks, trace_eq_block_sum hnr, trace_eq_block_sum hnr Z]
  simp only [topLeftBlock_ofBlocks, botRightBlock_ofBlocks]
  congr 1
  calc
    Matrix.trace (MInv * botRightBlock hnr Z * M)
        = Matrix.trace (M * (MInv * botRightBlock hnr Z)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((M * MInv) * botRightBlock hnr Z) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (botRightBlock hnr Z) := by rw [hMM, Matrix.one_mul]

/-- The `GL_{r-n}` gauge action preserves commuting extensions (`Section 1`). -/
theorem rhoAction_isCommutingExt [CommSemiring K] {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z)
    {M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K} (hMM : M * MInv = 1) :
    IsCommutingExt hnr A (fun k => rhoAction hnr M MInv (Z k)) := by
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rw [← rhoAction_mul hnr hMM, ← rhoAction_mul hnr hMM, hZ.1 k l]
  · dsimp only
    rw [rhoAction_blocks, topLeftBlock_ofBlocks, hZ.2 k]

/-- Equivalence of commuting extensions of size `r` under the `GL_{r-n}(K)` action (`Eq. 2`). -/
def ExtEquiv [Semiring K] {p n r : Nat} (hnr : n ≤ r)
    (Z Z' : Fin p → Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ (M MInv : Matrix (Fin (r - n)) (Fin (r - n)) K),
    M * MInv = 1 ∧ MInv * M = 1 ∧ ∀ k : Fin p, Z' k = rhoAction hnr M MInv (Z k)

/-- Reflexivity of `ExtEquiv`. -/
theorem extEquiv_refl [CommSemiring K] {p n r : Nat} (hnr : n ≤ r)
    (Z : Fin p → Matrix (Fin r) (Fin r) K) : ExtEquiv hnr Z Z :=
  ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun k => (rhoAction_one hnr (Z k)).symm⟩

/-- Symmetry of `ExtEquiv`. -/
theorem extEquiv_symm [CommSemiring K] {p n r : Nat} (hnr : n ≤ r)
    {Z Z' : Fin p → Matrix (Fin r) (Fin r) K} (h : ExtEquiv hnr Z Z') : ExtEquiv hnr Z' Z := by
  rcases h with ⟨M, MInv, hMM, hMM', hZ'⟩
  refine ⟨MInv, M, hMM', hMM, fun k => ?_⟩
  rw [hZ' k, rhoAction_blocks, rhoAction_blocks]
  simp only [topLeftBlock_ofBlocks, topRightBlock_ofBlocks, botLeftBlock_ofBlocks,
    botRightBlock_ofBlocks]
  apply ext_blocks hnr
  · simp
  · simp [Matrix.mul_assoc, hMM]
  · simp [← Matrix.mul_assoc, hMM]
  · simp only [botRightBlock_ofBlocks]
    calc
      botRightBlock hnr (Z k)
          = (M * MInv) * botRightBlock hnr (Z k) * (M * MInv) := by
            rw [hMM, Matrix.one_mul, Matrix.mul_one]
      _ = M * (MInv * botRightBlock hnr (Z k) * M) * MInv := by
            simp only [Matrix.mul_assoc]

/-- Transitivity of `ExtEquiv`. -/
theorem extEquiv_trans [CommSemiring K] {p n r : Nat} (hnr : n ≤ r)
    {Z Z' Z'' : Fin p → Matrix (Fin r) (Fin r) K}
    (h1 : ExtEquiv hnr Z Z') (h2 : ExtEquiv hnr Z' Z'') : ExtEquiv hnr Z Z'' := by
  rcases h1 with ⟨M1, MInv1, hM1, hM1', hZ'⟩
  rcases h2 with ⟨M2, MInv2, hM2, hM2', hZ''⟩
  refine ⟨M1 * M2, MInv2 * MInv1, ?_, ?_, fun k => ?_⟩
  · calc
      M1 * M2 * (MInv2 * MInv1) = M1 * (M2 * MInv2) * MInv1 := by simp only [Matrix.mul_assoc]
      _ = M1 * MInv1 := by rw [hM2, Matrix.mul_one]
      _ = 1 := hM1
  · calc
      MInv2 * MInv1 * (M1 * M2) = MInv2 * (MInv1 * M1) * M2 := by simp only [Matrix.mul_assoc]
      _ = MInv2 * M2 := by rw [hM1', Matrix.mul_one]
      _ = 1 := hM2'
  · rw [hZ'' k, hZ' k, rhoAction_blocks, rhoAction_blocks, rhoAction_blocks]
    simp only [topLeftBlock_ofBlocks, topRightBlock_ofBlocks, botLeftBlock_ofBlocks,
      botRightBlock_ofBlocks, Matrix.mul_assoc]

/-- Essential uniqueness of size-`r` commuting extensions (`Section 1`): any two commuting
extensions of `A` of size `r` are equivalent under `ExtEquiv`. -/
def EssentiallyUnique [Semiring K] {p n r : Nat} (hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ Z Z' : Fin p → Matrix (Fin r) (Fin r) K,
    IsCommutingExt hnr A Z → IsCommutingExt hnr A Z' → ExtEquiv hnr Z Z'

/-- Padding a commuting extension of size `s ≤ r` with zero rows and columns yields a
commuting extension of size `r` (`Section 3.2`, minimality reduction). -/
def padCommutingExt [Zero K] {s r : Nat} (hsr : s ≤ r) (Z : Matrix (Fin s) (Fin s) K) :
    Matrix (Fin r) (Fin r) K :=
  ofBlocks hsr Z 0 0 0

/-- Padding preserves matrix multiplication (`padCommutingExt`). -/
theorem padCommutingExt_mul [Semiring K] {s r : Nat} (hsr : s ≤ r)
    (Z Z' : Matrix (Fin s) (Fin s) K) :
    padCommutingExt hsr (Z * Z') = padCommutingExt hsr Z * padCommutingExt hsr Z' := by
  unfold padCommutingExt
  rw [ofBlocks_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Padding a commuting extension of size `s` (`n ≤ s ≤ r`) yields a commuting extension of size `r`
whose top-right block vanishes on columns `≥ s - n`. -/
theorem padCommutingExt_isCommutingExt [Semiring K] {p n s r : Nat}
    (hns : n ≤ s) (hsr : s ≤ r) {A : Fin p → Matrix (Fin n) (Fin n) K}
    {Z : Fin p → Matrix (Fin s) (Fin s) K} (hZ : IsCommutingExt hns A Z) :
    IsCommutingExt (le_trans hns hsr) A (fun k => padCommutingExt hsr (Z k)) ∧
      ∀ k : Fin p, ∀ i : Fin n, ∀ j : Fin (r - n),
        s ≤ n + j.val → topRightBlock (le_trans hns hsr) (padCommutingExt hsr (Z k)) i j = 0 := by
  refine ⟨⟨fun k l => ?_, fun k => ?_⟩, fun k i j hj => ?_⟩
  · rw [← padCommutingExt_mul hsr, ← padCommutingExt_mul hsr, hZ.1 k l]
  · ext i j
    have hi : castTop (le_trans hns hsr) i = castTop hsr (castTop hns i) := Fin.ext rfl
    have hj' : castTop (le_trans hns hsr) j = castTop hsr (castTop hns j) := Fin.ext rfl
    rw [← hZ.2 k]
    simp only [topLeftBlock, padCommutingExt, hi, hj', ofBlocks,
      Matrix.reindex_apply, Matrix.submatrix_apply, blockEquiv_symm_castTop,
      Matrix.fromBlocks_apply₁₁]
  · simp only [topRightBlock, padCommutingExt, ofBlocks, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hs : (blockEquiv hsr).symm (castBot (le_trans hns hsr) j) with
    | inl j₁ =>
      exfalso
      have hj1 : j₁.val < s := j₁.isLt
      have hEq := congrArg Fin.val ((blockEquiv hsr).apply_symm_apply (castBot (le_trans hns hsr) j))
      rw [hs, blockEquiv_inl] at hEq
      simp only [castTop, castBot, Fin.val_castLE] at hEq
      omega
    | inr j₂ =>
      cases hi : (blockEquiv hsr).symm (castTop (le_trans hns hsr) i) with
      | inl i₁ => rfl
      | inr i₂ => rfl

end Blocks

/-! ## Section 2: Strassen's 1983 Bridge to `HK71BilinearTensorRankCore` & `IQS` -/

section StrassenBridge

/-- A tuple `(Z_k)` is a **simultaneously diagonalizable commuting extension** of `A` of size `r`
if `Z_k = RInv * D_k * R` with `RInv * R = 1`, `R * RInv = 1`, `D_k` diagonal, and
`topLeftBlock hnr (Z_k) = A_k`. -/
def IsDiagCommutingExt {K : Type*} [CommRing K] {p n r : Nat} (hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    (Z : Fin p → Matrix (Fin r) (Fin r) K) : Prop :=
  IsCommutingExt hnr A Z ∧
    ∃ (R RInv : Matrix (Fin r) (Fin r) K) (d : Fin p → Fin r → K),
      RInv * R = 1 ∧ R * RInv = 1 ∧ ∀ k : Fin p, Z k = RInv * Matrix.diagonal (d k) * R

/-- **Forward Strassen 1983 Bridge (`diagCommutingExt_implies_hasMatrixFamilyRank`):**
Any simultaneously diagonalizable commuting extension `Z_k = R⁻¹ D_k R` of size `r ≥ n` directly
witnesses `HasMatrixFamilyRank A r` (`HK71BilinearTensorRankCore`) with `U * V' = 1` and
`bilinearRank (fun k i j => A k i j) ≤ r`. -/
theorem diagCommutingExt_implies_hasMatrixFamilyRank {K : Type*} [CommRing K] {p n r : Nat}
    (hnr : n ≤ r) {A : Fin p → Matrix (Fin n) (Fin n) K}
    {Z : Fin p → Matrix (Fin r) (Fin r) K} (hZ : IsDiagCommutingExt hnr A Z) :
    HasMatrixFamilyRank A r ∧
      bilinearRank (fun k i j => A k i j) ≤ r ∧
      ∃ (U : Matrix (Fin n) (Fin r) K) (V' : Matrix (Fin r) (Fin n) K) (d : Fin p → Fin r → K),
        U * V' = 1 ∧ ∀ k : Fin p, A k = U * Matrix.diagonal (d k) * V' := by
  rcases hZ with ⟨hComm, R, RInv, d, hRInvR, _, hdiag⟩
  let U : Matrix (Fin n) (Fin r) K := Matrix.of fun i t => RInv (castTop hnr i) t
  let V' : Matrix (Fin r) (Fin n) K := Matrix.of fun t j => R t (castTop hnr j)
  have hUV' : U * V' = 1 := by
    ext i j
    have hEntry := congrFun (congrFun hRInvR (castTop hnr i)) (castTop hnr j)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry
    simp only [U, V', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [hEntry]
    have hEq : (i = j) ↔ (castTop hnr i = castTop hnr j) :=
      ⟨fun h => h ▸ rfl, fun h => Fin.ext (by simpa [castTop] using congrArg Fin.val h)⟩
    rw [if_congr hEq.symm rfl rfl]
  have hA : ∀ k : Fin p, A k = U * Matrix.diagonal (d k) * V' := by
    intro k
    rw [← hComm.2 k, hdiag k]
    ext i j
    simp only [topLeftBlock, U, V', Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have hRank : HasMatrixFamilyRank A r := by
    rw [hasMatrixFamilyRank_iff]
    refine ⟨fun t i => U i t, fun t j => V' t j, d, fun k => ?_⟩
    rw [hA k]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, rankOneMat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]; ring
    · intro t' _ ht'
      simp only [ht'.symm, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t) h
  exact ⟨hRank, (bilinearRank_le_iff _).mpr hRank, U, V', d, hUV', hA⟩

/-- **Strassen Lift from `U * V' = I_n` (`diagFactorization_lifts_to_commutingExt`):**
Over any field `K`, if `A_k = U * diag(d_k) * V'` (`U : M_{n,r}`, `V' : M_{r,n}`) with
`U * V' = I_n`, then `n ≤ r` and `(A_k)` admits a simultaneously diagonalizable commuting extension
of size `r` (`IsDiagCommutingExt`). -/
theorem diagFactorization_lifts_to_commutingExt {K : Type*} [Field K] {p n r : Nat}
    (U : Matrix (Fin n) (Fin r) K) (V' : Matrix (Fin r) (Fin n) K)
    (d : Fin p → Fin r → K) (hUV' : U * V' = 1)
    {A : Fin p → Matrix (Fin n) (Fin n) K}
    (hA : ∀ k : Fin p, A k = U * Matrix.diagonal (d k) * V') :
    ∃ (hnr : n ≤ r) (Z : Fin p → Matrix (Fin r) (Fin r) K),
      IsDiagCommutingExt hnr A Z := by
  classical
  have hU_surj : Function.Surjective U.mulVecLin := by
    intro y
    refine ⟨V'.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUV', Matrix.one_mulVec]
  have hU_range : LinearMap.range U.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hU_surj
  have hRK := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  rw [hU_range, finrank_top, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi, Fintype.card_fin] at hRK
  have hnr : n ≤ r := by omega
  have hker_dim : Module.finrank K (LinearMap.ker U.mulVecLin) = r - n := by omega
  let bKer : Module.Basis (Fin (r - n)) K (LinearMap.ker U.mulVecLin) :=
    Module.finBasisOfFinrankEq K (LinearMap.ker U.mulVecLin) hker_dim
  let V : Matrix (Fin r) (Fin (r - n)) K := fun i j => (bKer j).1 i
  let R : Matrix (Fin r) (Fin r) K :=
    fun i j => match (blockEquiv hnr).symm j with
      | .inl j₁ => V' i j₁
      | .inr j₂ => V i j₂
  have hR_inj : Function.Injective R.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    let w₁ : Fin n → K := fun j => w (castTop hnr j)
    let w₂ : Fin (r - n) → K := fun j => w (castBot hnr j)
    have hw_eq : R.mulVec w = V'.mulVec w₁ + V.mulVec w₂ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, w₁, w₂]
      have hcomp : (∑ j : Fin r, R i j * w j) =
          ∑ x : Fin n ⊕ Fin (r - n), R i (blockEquiv hnr x) * w (blockEquiv hnr x) :=
        (Equiv.sum_comp (blockEquiv hnr) (fun j => R i j * w j)).symm
      rw [hcomp, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
      · simp [R, blockEquiv_inl]
      · simp [R, blockEquiv_inr]
    have hzero : V'.mulVec w₁ + V.mulVec w₂ = 0 := by
      rw [← hw_eq]
      exact hw
    have hUV : U * V = 0 := by
      ext i j
      have hj := (bKer j).2
      rw [LinearMap.mem_ker] at hj
      have hj' := congrFun hj i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hj'
      simp only [Matrix.zero_apply, V]
      exact hj'
    have hw1 : w₁ = 0 := by
      have hApp := congrArg U.mulVec hzero
      simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hUV', hUV,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hApp
      exact hApp
    have hVw2 : V.mulVec w₂ = 0 := by
      rw [hw1, Matrix.mulVec_zero, zero_add] at hzero
      exact hzero
    have hw2 : w₂ = 0 := by
      have hlin : (∑ j : Fin (r - n), w₂ j • bKer j) = 0 := by
        ext i
        have hVi := congrFun hVw2 i
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
        simp only [Matrix.mulVec, dotProduct, V, Pi.zero_apply] at hVi
        convert hVi using 2
        ring
      have hli := bKer.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      funext j
      exact hli w₂ hlin j
    ext j
    cases hs : (blockEquiv hnr).symm j with
    | inl j₁ =>
      have hj : j = castTop hnr j₁ := by
        rw [← (blockEquiv hnr).apply_symm_apply j, hs, blockEquiv_inl]
      rw [hj]
      exact congrFun hw1 j₁
    | inr j₂ =>
      have hj : j = castBot hnr j₂ := by
        rw [← (blockEquiv hnr).apply_symm_apply j, hs, blockEquiv_inr]
      rw [hj]
      exact congrFun hw2 j₂
  have hR_unit : IsUnit R :=
    Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => hR_inj (by simpa [Matrix.mulVecLin_apply] using h))
  have hR_det : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit).ne_zero
  let RInv : Matrix (Fin r) (Fin r) K := R⁻¹
  have hRRInv : R * RInv = 1 := Matrix.mul_nonsing_inv R (IsUnit.mk0 _ hR_det)
  have hRInvR : RInv * R = 1 := Matrix.nonsing_inv_mul R (IsUnit.mk0 _ hR_det)
  have hU_top : ∀ i : Fin n, ∀ t : Fin r, RInv (castTop hnr i) t = U i t := by
    let Etop : Matrix (Fin n) (Fin r) K := fun i j => if castTop hnr i = j then 1 else 0
    have hUR : U * R = Etop := by
      ext i j
      simp only [Matrix.mul_apply, Etop]
      cases hs : (blockEquiv hnr).symm j with
      | inl j₁ =>
        have hj : j = castTop hnr j₁ := by
          rw [← (blockEquiv hnr).apply_symm_apply j, hs, blockEquiv_inl]
        have hEntry := congrFun (congrFun hUV' i) j₁
        simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry
        have hMatch : (∑ x : Fin r, U i x * R x j) = ∑ x : Fin r, U i x * V' x j₁ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [R, hs]
        rw [hMatch, hEntry, hj]
        have hEq : (i = j₁) ↔ (castTop hnr i = castTop hnr j₁) :=
          ⟨fun h => h ▸ rfl, fun h => Fin.ext (by simpa [castTop] using congrArg Fin.val h)⟩
        rw [if_congr hEq.symm rfl rfl]
      | inr j₂ =>
        have hj : j = castBot hnr j₂ := by
          rw [← (blockEquiv hnr).apply_symm_apply j, hs, blockEquiv_inr]
        have hj_ker := (bKer j₂).2
        rw [LinearMap.mem_ker] at hj_ker
        have hEntry := congrFun hj_ker i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hEntry
        have hMatch : (∑ x : Fin r, U i x * R x j) = ∑ x : Fin r, U i x * V x j₂ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [R, hs]
        rw [hMatch]
        change ∑ x : Fin r, U i x * (bKer j₂).1 x = _
        rw [hEntry, hj]
        have hne : castTop hnr i ≠ castBot hnr j₂ := by
          intro h
          have hv := congrArg Fin.val h
          simp [castTop, castBot] at hv
          omega
        simp [hne]
    have hMul : (U * R) * RInv = U := by
      rw [Matrix.mul_assoc, hRRInv, Matrix.mul_one]
    intro i t
    have hLHS : ((U * R) * RInv) i t = RInv (castTop hnr i) t := by
      rw [hUR, Matrix.mul_apply]
      dsimp only [Etop]
      rw [Finset.sum_eq_single (castTop hnr i)]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hLHS, hMul]
  let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => RInv * Matrix.diagonal (d k) * R
  refine ⟨hnr, Z, ⟨fun k l => ?_, fun k => ?_⟩, R, RInv, d, hRInvR, hRRInv, fun k => rfl⟩
  · calc
      Z k * Z l = RInv * (Matrix.diagonal (d k) * (R * RInv) * Matrix.diagonal (d l)) * R := by
            simp only [Z, Matrix.mul_assoc]
      _ = RInv * (Matrix.diagonal (d k) * Matrix.diagonal (d l)) * R := by
            rw [hRRInv, Matrix.mul_one]
      _ = RInv * (Matrix.diagonal (d l) * Matrix.diagonal (d k)) * R := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have hd : (fun i => d k i * d l i) = (fun i => d l i * d k i) := by
              funext i; exact mul_comm _ _
            rw [hd]
      _ = Z l * Z k := by
            simp only [Z, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc R RInv, hRRInv, Matrix.one_mul]
  · rw [hA k]
    ext i j
    simp only [topLeftBlock, Z, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hRx : R x (castTop hnr j) = V' x j := by simp [R]
    rw [hRx]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hU_top i y]

/-- **Strassen Lift with `I_n ∈ InMatrixSpan A` (`hasMatrixFamilyRank_lifts_of_unit_in_span`):**
If `A` has a rank-`r` decomposition `HasMatrixFamilyRank A r` (`HK71BilinearTensorRankCore`) and
`InMatrixSpan A 1` (`IQSArbitraryCharNonCommRankCore`, `1 = ∑ k, α_k • A_k`) with full support
`∀ t, ∑ k, α_k * c k t ≠ 0`, then `n ≤ r` and `A` admits a simultaneously diagonalizable commuting
extension of size `r`. -/
theorem hasMatrixFamilyRank_lifts_of_unit_in_span {K : Type*} [Field K] {p n r : Nat}
    {A : Fin p → Matrix (Fin n) (Fin n) K}
    (u : Fin r → Fin n → K) (v : Fin r → Fin n → K) (c : Fin p → Fin r → K)
    (hDecomp : ∀ k : Fin p, A k = ∑ t : Fin r, c k t • rankOneMat (u t) (v t))
    (α : Fin p → K) (hOne : (1 : Matrix (Fin n) (Fin n) K) = ∑ k : Fin p, α k • A k)
    (hFull : ∀ t : Fin r, ∑ k : Fin p, α k * c k t ≠ 0) :
    ∃ (hnr : n ≤ r) (Z : Fin p → Matrix (Fin r) (Fin r) K),
      IsDiagCommutingExt hnr A Z := by
  let w : Fin r → K := fun t => ∑ k : Fin p, α k * c k t
  let U : Matrix (Fin n) (Fin r) K := Matrix.of fun i t => w t * u t i
  let V' : Matrix (Fin r) (Fin n) K := Matrix.of fun t j => v t j
  let d : Fin p → Fin r → K := fun k t => c k t * (w t)⁻¹
  have hUV' : U * V' = 1 := by
    rw [hOne]
    ext i j
    simp only [U, V', w, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    calc
      ∑ t : Fin r, (∑ k : Fin p, α k * c k t) * u t i * v t j
          = ∑ t : Fin r, ∑ k : Fin p, α k * (c k t * (u t i * v t j)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin p, ∑ t : Fin r, α k * (c k t * (u t i * v t j)) := Finset.sum_comm
      _ = ∑ k : Fin p, α k * A k i j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, hDecomp k]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat]
  have hA : ∀ k : Fin p, A k = U * Matrix.diagonal (d k) * V' := by
    intro k
    rw [hDecomp k]
    ext i j
    simp only [U, V', d, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat]
    change _ = ∑ x : Fin r, (∑ y : Fin r, (w y * u y i) * Matrix.diagonal (fun t => c k t * (w t)⁻¹) y x) * v x j
    simp_rw [Matrix.diagonal_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]
      have hwt : w t ≠ 0 := hFull t
      calc
        c k t * (u t i * v t j) = (w t * (w t)⁻¹) * (c k t * (u t i * v t j)) := by
              rw [mul_inv_cancel₀ hwt, one_mul]
        _ = w t * u t i * (c k t * (w t)⁻¹) * v t j := by ring
    · intro t' _ ht'
      simp only [ht'.symm, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ t) h
  exact diagFactorization_lifts_to_commutingExt U V' d hUV' hA

end StrassenBridge

/-! ## Section 3: Boundary Witnesses (`r = n`, `r = 2n`, and `p = 2` over `ℚ[√2]`) -/

section BoundaryWitnesses

variable {K : Type*}

/-- At `r = n`, commuting extensions exist iff the input matrices already pairwise commute,
and essential uniqueness holds trivially (`GL_0`). -/
theorem commutingExt_size_self [CommSemiring K] {p n : Nat}
    (A : Fin p → Matrix (Fin n) (Fin n) K) :
    (HasCommutingExt (le_refl n) A ↔ ∀ k l : Fin p, A k * A l = A l * A k) ∧
      EssentiallyUnique (le_refl n) A := by
  constructor
  · constructor
    · rintro ⟨Z, hComm, hTL⟩ k l
      have hEq : ∀ m : Fin p, Z m = A m := fun m => by
        ext i j
        exact congrFun (congrFun (hTL m) i) j
      rw [← hEq k, ← hEq l, hComm k l]
    · intro hComm
      refine ⟨A, hComm, fun k => ?_⟩
      ext i j
      rfl
  · intro Z Z' hZ hZ'
    refine ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun k => ?_⟩
    rw [rhoAction_one]
    apply ext_blocks (le_refl n)
    · rw [hZ.2 k, hZ'.2 k]
    · ext i j; exact Fin.elim0 (Fin.cast (Nat.sub_self n) j)
    · ext i j; exact Fin.elim0 (Fin.cast (Nat.sub_self n) i)
    · ext i j; exact Fin.elim0 (Fin.cast (Nat.sub_self n) i)

/-- Explicit nilpotent size-`2n` commuting extension `N_k = [[A_k, -A_k], [A_k, -A_k]]`
(`Eq. 3`, attributed to Jeroen Zuiddam). -/
def nilpotentExt [Ring K] {p n : Nat} (A : Fin p → Matrix (Fin n) (Fin n) K) :
    Fin p → Matrix (Fin (n + n)) (Fin (n + n)) K :=
  fun k =>
    ofBlocks (Nat.le_add_right n n) (A k)
      (-(Matrix.of fun i (j : Fin (n + n - n)) => A k i ⟨j.val, by omega⟩))
      (Matrix.of fun (i : Fin (n + n - n)) j => A k ⟨i.val, by omega⟩ j)
      (-(Matrix.of fun (i j : Fin (n + n - n)) => A k ⟨i.val, by omega⟩ ⟨j.val, by omega⟩))

private theorem sum_fin_sub {K : Type*} [AddCommMonoid K] (n : Nat) (f : Fin n → K) :
    (∑ x : Fin (n + n - n), f ⟨x.val, by omega⟩) = ∑ x : Fin n, f x :=
  Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
    (fun x _ => ⟨⟨x.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)

/-- Every pairwise product `nilpotentExt A k * nilpotentExt A l` is zero (`Eq. 3`). -/
theorem nilpotentExt_mul_zero [CommRing K] {p n : Nat}
    (A : Fin p → Matrix (Fin n) (Fin n) K) (k l : Fin p) :
    nilpotentExt A k * nilpotentExt A l = 0 := by
  dsimp only [nilpotentExt]
  have hmul := ofBlocks_mul (Nat.le_add_right n n)
    (A k) (-(Matrix.of fun i (j : Fin (n + n - n)) => A k i ⟨j.val, by omega⟩))
    (Matrix.of fun (i : Fin (n + n - n)) j => A k ⟨i.val, by omega⟩ j)
    (-(Matrix.of fun (i j : Fin (n + n - n)) => A k ⟨i.val, by omega⟩ ⟨j.val, by omega⟩))
    (A l) (-(Matrix.of fun i (j : Fin (n + n - n)) => A l i ⟨j.val, by omega⟩))
    (Matrix.of fun (i : Fin (n + n - n)) j => A l ⟨i.val, by omega⟩ j)
    (-(Matrix.of fun (i j : Fin (n + n - n)) => A l ⟨i.val, by omega⟩ ⟨j.val, by omega⟩))
  rw [hmul]
  apply ext_blocks (Nat.le_add_right n n)
  · rw [topLeftBlock_ofBlocks, Matrix.neg_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_fin_sub n (fun x => A k i x * A l x j), add_neg_cancel]
    rfl
  · rw [topRightBlock_ofBlocks]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_fin_sub n (fun x => A k i x * A l x ⟨j.val, by omega⟩), neg_add_cancel]
    rfl
  · rw [botLeftBlock_ofBlocks, Matrix.neg_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_fin_sub n (fun x => A k ⟨i.val, by omega⟩ x * A l x j), add_neg_cancel]
    rfl
  · rw [botRightBlock_ofBlocks]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_fin_sub n (fun x => A k ⟨i.val, by omega⟩ x * A l x ⟨j.val, by omega⟩), neg_add_cancel]
    rfl

/-- `nilpotentExt A` is a commuting extension of size `2n` for every tuple `A`. -/
theorem nilpotentExt_isCommutingExt [CommRing K] {p n : Nat}
    (A : Fin p → Matrix (Fin n) (Fin n) K) :
    IsCommutingExt (Nat.le_add_right n n) A (nilpotentExt A) := by
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rw [nilpotentExt_mul_zero A k l, nilpotentExt_mul_zero A l k]
  · unfold nilpotentExt
    exact topLeftBlock_ofBlocks _ _ _ _ _

/-- Any extension `Z` having some `k` with `(Z k)^2 ≠ 0` is not `GL_n`-equivalent to
`nilpotentExt A` (Section 2 non-uniqueness at `r = 2n`). -/
theorem nilpotentExt_not_extEquiv_of_sq_ne_zero [CommRing K] {p n : Nat}
    (A : Fin p → Matrix (Fin n) (Fin n) K)
    {Z : Fin p → Matrix (Fin (n + n)) (Fin (n + n)) K}
    (k : Fin p) (hsq : Z k * Z k ≠ 0) :
    ¬ ExtEquiv (Nat.le_add_right n n) Z (nilpotentExt A) := by
  rintro ⟨M, MInv, hMM, _, hEq⟩
  have h1 := hEq k
  have hsq' : rhoAction (Nat.le_add_right n n) M MInv (Z k) *
      rhoAction (Nat.le_add_right n n) M MInv (Z k) = 0 := by
    rw [← h1, nilpotentExt_mul_zero]
  rw [← rhoAction_mul _ hMM] at hsq'
  let W : Matrix (Fin (n + n)) (Fin (n + n)) K := Z k * Z k
  have hInv : rhoAction (Nat.le_add_right n n) MInv M
      (rhoAction (Nat.le_add_right n n) M MInv W) = W := by
    rw [rhoAction_blocks, rhoAction_blocks]
    simp only [topLeftBlock_ofBlocks, topRightBlock_ofBlocks, botLeftBlock_ofBlocks,
      botRightBlock_ofBlocks]
    apply ext_blocks (Nat.le_add_right n n)
    · simp
    · simp [Matrix.mul_assoc, hMM]
    · simp [← Matrix.mul_assoc, hMM]
    · simp only [botRightBlock_ofBlocks]
      calc
        M * (MInv * botRightBlock (Nat.le_add_right n n) W * M) * MInv
            = (M * MInv) * botRightBlock (Nat.le_add_right n n) W * (M * MInv) := by
              simp only [Matrix.mul_assoc]
        _ = botRightBlock (Nat.le_add_right n n) W := by
              rw [hMM, Matrix.one_mul, Matrix.mul_one]
  change rhoAction (Nat.le_add_right n n) M MInv W = 0 at hsq'
  have hZero : rhoAction (Nat.le_add_right n n) MInv M (0 : Matrix (Fin (n + n)) (Fin (n + n)) K) = 0 := by
    rw [rhoAction_blocks]
    apply ext_blocks (Nat.le_add_right n n)
    · rw [topLeftBlock_ofBlocks]
    · rw [topRightBlock_ofBlocks]; ext i j; simp [topRightBlock, Matrix.mul_apply]
    · rw [botLeftBlock_ofBlocks]; ext i j; simp [botLeftBlock, Matrix.mul_apply]
    · rw [botRightBlock_ofBlocks]; ext i j; simp [botRightBlock, Matrix.mul_apply]
  rw [hsq', hZero] at hInv
  exact hsq hInv.symm

/-- Explicit non-uniqueness witness at `r = 2n` (`n ≥ 1`): the scalar tuple `A_k = 1` admits both
the diagonalizable extension `Z_k = 1` and the nilpotent extension `nilpotentExt A`, which are
inequivalent under `ExtEquiv`. -/
theorem nilpotentExt_nonunique_witness [Field K] {p n : Nat} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    let A : Fin p → Matrix (Fin n) (Fin n) K := fun _ => 1
    let Z : Fin p → Matrix (Fin (n + n)) (Fin (n + n)) K := fun _ => 1
    IsDiagCommutingExt (Nat.le_add_right n n) A Z ∧
      IsCommutingExt (Nat.le_add_right n n) A (nilpotentExt A) ∧
      ¬ ExtEquiv (Nat.le_add_right n n) Z (nilpotentExt A) := by
  intro A Z
  refine ⟨⟨⟨fun _ _ => rfl, fun _ => ?_⟩, 1, 1, fun _ _ => 1,
      Matrix.one_mul 1, Matrix.one_mul 1, fun _ => by simp [Z, Matrix.diagonal_one]⟩,
    nilpotentExt_isCommutingExt A, ?_⟩
  · ext i j
    simp [Z, topLeftBlock, castTop, Matrix.one_apply, A, Fin.ext_iff]
  · refine nilpotentExt_not_extEquiv_of_sq_ne_zero A ⟨0, hp⟩ ?_
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Z] at h00

/-- Explicit quadratic field `ℚ[√2]` represented as pairs `(re, im) : ℚ × ℚ` (`re + im * √2`)
for Koiran's Example 2 (`Section 2`). -/
@[ext]
structure QSqrt2 where
  -- Rational coefficient of `1`.
  re : Rat
  -- Rational coefficient of `√2`.
  im : Rat
  deriving DecidableEq, Repr

/-- Zero element of `QSqrt2`. -/
def qZero : QSqrt2 := ⟨0, 0⟩

/-- Unit element of `QSqrt2`. -/
def qOne : QSqrt2 := ⟨1, 0⟩

/-- Addition in `QSqrt2`. -/
def qAdd (x y : QSqrt2) : QSqrt2 := ⟨x.re + y.re, x.im + y.im⟩

/-- Negation in `QSqrt2`. -/
def qNeg (x : QSqrt2) : QSqrt2 := ⟨-x.re, -x.im⟩

/-- Subtraction in `QSqrt2`. -/
def qSub (x y : QSqrt2) : QSqrt2 := ⟨x.re - y.re, x.im - y.im⟩

/-- Multiplication in `QSqrt2`: `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2`. -/
def qMul (x y : QSqrt2) : QSqrt2 := ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Natural number scalar multiplication in `QSqrt2`. -/
def qSMulNat (n : Nat) (x : QSqrt2) : QSqrt2 := ⟨(n : Rat) * x.re, (n : Rat) * x.im⟩

/-- Integer scalar multiplication in `QSqrt2`. -/
def qSMulInt (n : Int) (x : QSqrt2) : QSqrt2 := ⟨(n : Rat) * x.re, (n : Rat) * x.im⟩

instance : Zero QSqrt2 := ⟨qZero⟩
instance : One QSqrt2 := ⟨qOne⟩
instance : Add QSqrt2 := ⟨qAdd⟩
instance : Neg QSqrt2 := ⟨qNeg⟩
instance : Sub QSqrt2 := ⟨qSub⟩
instance : Mul QSqrt2 := ⟨qMul⟩
instance : SMul Nat QSqrt2 := ⟨qSMulNat⟩
instance : SMul Int QSqrt2 := ⟨qSMulInt⟩

/-- Real part of `0 : QSqrt2`. -/
@[simp] theorem qZero_re : (0 : QSqrt2).re = 0 := rfl
/-- `√2` coefficient of `0 : QSqrt2`. -/
@[simp] theorem qZero_im : (0 : QSqrt2).im = 0 := rfl
/-- Real part of `1 : QSqrt2`. -/
@[simp] theorem qOne_re : (1 : QSqrt2).re = 1 := rfl
/-- `√2` coefficient of `1 : QSqrt2`. -/
@[simp] theorem qOne_im : (1 : QSqrt2).im = 0 := rfl
/-- Real part of `x + y` in `QSqrt2`. -/
@[simp] theorem qAdd_re (x y : QSqrt2) : (x + y).re = x.re + y.re := rfl
/-- `√2` coefficient of `x + y` in `QSqrt2`. -/
@[simp] theorem qAdd_im (x y : QSqrt2) : (x + y).im = x.im + y.im := rfl
/-- Real part of `-x` in `QSqrt2`. -/
@[simp] theorem qNeg_re (x : QSqrt2) : (-x).re = -x.re := rfl
/-- `√2` coefficient of `-x` in `QSqrt2`. -/
@[simp] theorem qNeg_im (x : QSqrt2) : (-x).im = -x.im := rfl
/-- Real part of `x - y` in `QSqrt2`. -/
@[simp] theorem qSub_re (x y : QSqrt2) : (x - y).re = x.re - y.re := rfl
/-- `√2` coefficient of `x - y` in `QSqrt2`. -/
@[simp] theorem qSub_im (x y : QSqrt2) : (x - y).im = x.im - y.im := rfl
/-- Real part of `x * y` in `QSqrt2`. -/
@[simp] theorem qMul_re (x y : QSqrt2) :
    (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
/-- `√2` coefficient of `x * y` in `QSqrt2`. -/
@[simp] theorem qMul_im (x y : QSqrt2) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
/-- Real part of `n • x` (`n : Nat`) in `QSqrt2`. -/
@[simp] theorem qSMulNat_re (n : Nat) (x : QSqrt2) : (n • x).re = (n : Rat) * x.re := rfl
/-- `√2` coefficient of `n • x` (`n : Nat`) in `QSqrt2`. -/
@[simp] theorem qSMulNat_im (n : Nat) (x : QSqrt2) : (n • x).im = (n : Rat) * x.im := rfl
/-- Real part of `n • x` (`n : Int`) in `QSqrt2`. -/
@[simp] theorem qSMulInt_re (n : Int) (x : QSqrt2) : (n • x).re = (n : Rat) * x.re := rfl
/-- `√2` coefficient of `n • x` (`n : Int`) in `QSqrt2`. -/
@[simp] theorem qSMulInt_im (n : Int) (x : QSqrt2) : (n • x).im = (n : Rat) * x.im := rfl

private theorem nat_sq_eq_two_mul_sq_zero :
    ∀ m k : Nat, k > 0 → m * m = 2 * (k * k) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k hk heq
    have hm_even : 2 ∣ m := by
      rcases Nat.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
      · exact ⟨m', by omega⟩
      · have : m * m = 2 * (2 * m' * m' + 2 * m') + 1 := by rw [hm']; ring
        omega
    rcases hm_even with ⟨m', rfl⟩
    have hk_sq : k * k = 2 * (m' * m') := by linarith
    have hk_even : 2 ∣ k := by
      rcases Nat.even_or_odd k with ⟨k', hk'⟩ | ⟨k', hk'⟩
      · exact ⟨k', by omega⟩
      · have : k * k = 2 * (2 * k' * k' + 2 * k') + 1 := by rw [hk']; ring
        omega
    rcases hk_even with ⟨k', rfl⟩
    have hnext : m' * m' = 2 * (k' * k') := by linarith
    have hm'_lt : m' < 2 * m' := by
      have hk'0 : k' > 0 := by omega
      have hm'0 : m' > 0 := by nlinarith
      omega
    exact ih m' hm'_lt k' (by omega) hnext

/-- Norm `a^2 - 2 b^2` of a nonzero element in `QSqrt2` is nonzero. -/
theorem qSqrt2_norm_ne_zero (x : QSqrt2) (hx : x ≠ 0) :
    x.re * x.re - 2 * x.im * x.im ≠ 0 := by
  intro hnorm
  by_cases him : x.im = 0
  · have hre : x.re = 0 := by
      have hsq : x.re * x.re = 0 := by
        calc
          x.re * x.re = x.re * x.re - 2 * x.im * x.im := by rw [him]; ring
          _ = 0 := hnorm
      exact mul_self_eq_zero.mp hsq
    apply hx
    ext
    · exact hre
    · exact him
  · let q : Rat := x.re / x.im
    have hq : q * q = 2 := by
      have : x.re * x.re = 2 * (x.im * x.im) := by linarith
      simp only [q]
      field_simp [him]
      linarith
    have hrat : q.num * q.num = 2 * ((q.den : Int) * (q.den : Int)) := by
      have hden : (q.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp q.den_pos)
      have hnum : (q.num : Rat) = q * (q.den : Rat) :=
        (div_eq_iff hden).mp (Rat.num_div_den q)
      have hmul : (q.num : Rat) * (q.num : Rat) = 2 * ((q.den : Rat) * (q.den : Rat)) := by
        rw [hnum]
        calc
          q * (q.den : Rat) * (q * (q.den : Rat))
              = (q * q) * ((q.den : Rat) * (q.den : Rat)) := by ring
          _ = 2 * ((q.den : Rat) * (q.den : Rat)) := by rw [hq]
      have hcast : ((q.num * q.num : Int) : Rat) =
          ((2 * ((q.den : Int) * (q.den : Int)) : Int) : Rat) := by
        push_cast
        exact hmul
      exact Int.cast_injective hcast
    have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
      zify
      simpa only [abs_mul_abs_self] using hrat
    exact nat_sq_eq_two_mul_sq_zero q.num.natAbs q.den q.den_pos hnat

/-- Multiplicative inverse on `QSqrt2`. -/
def qInv (x : QSqrt2) : QSqrt2 :=
  if x = 0 then 0
  else
    let d := x.re * x.re - 2 * x.im * x.im
    ⟨x.re / d, -x.im / d⟩

instance : Inv QSqrt2 := ⟨qInv⟩

/-- Field instance on `QSqrt2`. -/
instance : Field QSqrt2 where
  add := qAdd
  add_assoc := fun a b c => by
    ext
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero := qZero
  zero_add := fun a => by
    ext
    · change 0 + a.re = a.re; ring
    · change 0 + a.im = a.im; ring
  add_zero := fun a => by
    ext
    · change a.re + 0 = a.re; ring
    · change a.im + 0 = a.im; ring
  nsmul := qSMulNat
  nsmul_zero := fun x => by
    ext
    · change (0 : Rat) * x.re = 0; ring
    · change (0 : Rat) * x.im = 0; ring
  nsmul_succ := fun n x => by
    ext
    · change ((n + 1 : Nat) : Rat) * x.re = (n : Rat) * x.re + x.re; push_cast; ring
    · change ((n + 1 : Nat) : Rat) * x.im = (n : Rat) * x.im + x.im; push_cast; ring
  neg := qNeg
  sub := qSub
  sub_eq_add_neg := fun a b => by
    ext
    · change a.re - b.re = a.re + -b.re; ring
    · change a.im - b.im = a.im + -b.im; ring
  zsmul := qSMulInt
  zsmul_zero' := fun x => by
    ext
    · change ((0 : Int) : Rat) * x.re = 0; ring
    · change ((0 : Int) : Rat) * x.im = 0; ring
  zsmul_succ' := fun n x => by
    ext
    · rw [qSMulInt_re, qAdd_re, qSMulInt_re]; push_cast; ring
    · rw [qSMulInt_im, qAdd_im, qSMulInt_im]; push_cast; ring
  zsmul_neg' := fun n x => by
    ext
    · change ((Int.negSucc n : Int) : Rat) * x.re = -(((n + 1 : Int) : Rat) * x.re)
      push_cast; ring
    · change ((Int.negSucc n : Int) : Rat) * x.im = -(((n + 1 : Int) : Rat) * x.im)
      push_cast; ring
  neg_add_cancel := fun a => by
    ext
    · change -a.re + a.re = 0; ring
    · change -a.im + a.im = 0; ring
  add_comm := fun a b => by
    ext
    · change a.re + b.re = b.re + a.re; ring
    · change a.im + b.im = b.im + a.im; ring
  mul := qMul
  left_distrib := fun a b c => by
    ext
    · change a.re * (b.re + c.re) + 2 * a.im * (b.im + c.im) =
          (a.re * b.re + 2 * a.im * b.im) + (a.re * c.re + 2 * a.im * c.im)
      ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
      ring
  right_distrib := fun a b c => by
    ext
    · change (a.re + b.re) * c.re + 2 * (a.im + b.im) * c.im =
          (a.re * c.re + 2 * a.im * c.im) + (b.re * c.re + 2 * b.im * c.im)
      ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)
      ring
  zero_mul := fun a => by
    ext
    · change 0 * a.re + 2 * 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re = 0; ring
  mul_zero := fun a => by
    ext
    · change a.re * 0 + 2 * a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 = 0; ring
  mul_assoc := fun a b c => by
    ext
    · change (a.re * b.re + 2 * a.im * b.im) * c.re +
          2 * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + 2 * b.im * c.im) + 2 * a.im * (b.re * c.im + b.im * c.re)
      ring
    · change (a.re * b.re + 2 * a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 2 * b.im * c.im)
      ring
  one := qOne
  one_mul := fun a => by
    ext
    · change 1 * a.re + 2 * 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re = a.im; ring
  mul_one := fun a => by
    ext
    · change a.re * 1 + 2 * a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 = a.im; ring
  natCast := fun n => ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ := fun n => by
    ext
    · change ((n + 1 : Nat) : Rat) = (n : Rat) + 1; push_cast; ring
    · change (0 : Rat) = 0 + 0; ring
  intCast := fun n => ⟨n, 0⟩
  intCast_ofNat := fun n => rfl
  intCast_negSucc := fun n => by
    ext
    · change ((Int.negSucc n : Int) : Rat) = -((n + 1 : Nat) : Rat); push_cast; ring
    · change (0 : Rat) = -0; ring
  mul_comm := fun a b => by
    ext
    · change a.re * b.re + 2 * a.im * b.im = b.re * a.re + 2 * b.im * a.im; ring
    · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring
  inv := qInv
  inv_zero := by simp [qInv]
  mul_inv_cancel := fun x hx => by
    have hd : x.re * x.re - 2 * x.im * x.im ≠ 0 := qSqrt2_norm_ne_zero x hx
    change qMul x (qInv x) = qOne
    simp only [qInv, hx, ↓reduceIte]
    ext
    · change x.re * (x.re / (x.re * x.re - 2 * x.im * x.im)) +
          2 * x.im * (-x.im / (x.re * x.re - 2 * x.im * x.im)) = 1
      calc
        x.re * (x.re / (x.re * x.re - 2 * x.im * x.im)) +
            2 * x.im * (-x.im / (x.re * x.re - 2 * x.im * x.im))
            = (x.re * x.re - 2 * x.im * x.im) / (x.re * x.re - 2 * x.im * x.im) := by ring
        _ = 1 := div_self hd
    · change x.re * (-x.im / (x.re * x.re - 2 * x.im * x.im)) +
          x.im * (x.re / (x.re * x.re - 2 * x.im * x.im)) = 0
      ring
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg QSqrt2.re h
    change (0 : Rat) = 1 at this
    norm_num at this⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- The square root of `2` in `QSqrt2`. -/
def sqrt2 : QSqrt2 := ⟨0, 1⟩

/-- `sqrt2^2 = 2`. -/
@[simp]
theorem sqrt2_sq : sqrt2 * sqrt2 = (2 : QSqrt2) := by
  rw [← one_add_one_eq_two]
  ext
  · simp [sqrt2]; norm_num
  · simp [sqrt2]

/-- Example 2 input matrix `A = diag(1, 2)` (`Section 2`). -/
def ex2A : Matrix (Fin 2) (Fin 2) QSqrt2 :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 2
    | _, _ => 0

/-- Example 2 input matrix `B = [[0, 1], [1, 0]]` (`Section 2`). -/
def ex2B : Matrix (Fin 2) (Fin 2) QSqrt2 :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem vec3_0 {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl
private theorem vec3_1 {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl
private theorem vec3_2 {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl
private theorem vec3_mk0 {α : Type*} (a b c : α) (h : 0 < 3) : vec3 a b c ⟨0, h⟩ = a := rfl
private theorem vec3_mk1 {α : Type*} (a b c : α) (h : 1 < 3) : vec3 a b c ⟨1, h⟩ = b := rfl
private theorem vec3_mk2 {α : Type*} (a b c : α) (h : 2 < 3) : vec3 a b c ⟨2, h⟩ = c := rfl

/-- Example 2 commuting extension `A_ext(x, y)` (`Section 2`, Koiran `arXiv:2401.01302v1` p. 6). -/
def ex2Aext (x y : QSqrt2) : Matrix (Fin 3) (Fin 3) QSqrt2 :=
  Matrix.of (vec3
    (vec3 1 0 ((2 * sqrt2) / x))
    (vec3 0 2 ((-4) / x))
    (vec3 ((-y) / sqrt2) y ((-2 * y) / x)))

/-- Example 2 commuting extension `B_ext(x, y)` (`Section 2`, Koiran `arXiv:2401.01302v1` p. 6). -/
def ex2Bext (x y : QSqrt2) : Matrix (Fin 3) (Fin 3) QSqrt2 :=
  Matrix.of (vec3
    (vec3 0 1 ((-2) / y))
    (vec3 1 0 (sqrt2 / y))
    (vec3 (x / 2) ((-x) / (2 * sqrt2)) (x / (sqrt2 * y))))

private theorem sqrt2_ne_zero : sqrt2 ≠ 0 := by
  intro h
  have him := congrArg QSqrt2.im h
  change (1 : Rat) = 0 at him
  norm_num at him

private theorem two_ne_zero : (2 : QSqrt2) ≠ 0 := by
  rw [← one_add_one_eq_two]
  intro h
  have hre := congrArg QSqrt2.re h
  simp only [qAdd_re, qOne_re, qZero_re] at hre
  norm_num at hre

private theorem ex2_cell12 {x y : QSqrt2} (hx : x ≠ 0) (hy : y ≠ 0) :
    (0 : QSqrt2) * ((-2) / y) + 2 * (sqrt2 / y) + ((-4) / x) * (x / (sqrt2 * y)) = sqrt2 * 0 := by
  have h2s : (2 : QSqrt2) * (sqrt2 / y) = ((2 : QSqrt2) * (sqrt2 * sqrt2)) / (sqrt2 * y) := by
    rw [mul_div_assoc', div_eq_div_iff hy (mul_ne_zero sqrt2_ne_zero hy)]
    ring
  rw [sqrt2_sq] at h2s
  rw [zero_mul, zero_add, h2s, mul_zero]
  field_simp [hx, sqrt2_ne_zero, hy]
  ring

/-- `A_ext(x, y) * B_ext(x, y) = √2 · I_3` for any `x, y ≠ 0` (`Example 2`). -/
theorem ex2_prod_eq_sqrt2_smul_one {x y : QSqrt2} (hx : x ≠ 0) (hy : y ≠ 0) :
    ex2Aext x y * ex2Bext x y = sqrt2 • (1 : Matrix (Fin 3) (Fin 3) QSqrt2) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_three, smul_eq_mul]
      dsimp only [ex2Aext, ex2Bext, Matrix.of_apply]
      repeat
        first
        | rw [vec3_0]
        | rw [vec3_1]
        | rw [vec3_2]
        | rw [vec3_mk0]
        | rw [vec3_mk1]
        | rw [vec3_mk2]
      split_ifs with h <;>
        first
        | (exfalso; exact absurd (congrArg Fin.val h) (by decide))
        | (exfalso; exact h trivial)
        | exact ex2_cell12 hx hy
        | (field_simp [hx, hy, sqrt2_ne_zero, two_ne_zero]
           first
           | done
           | ((repeat rw [pow_two]); (repeat erw [sqrt2_sq]); (try simp); (try ring)))

/-- `(A_ext(x, y), B_ext(x, y))` is a size-`3` commuting extension of `(A, B)` over `ℚ[√2]`. -/
theorem ex2_isCommutingExt {x y : QSqrt2} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsCommutingExt (by omega : 2 ≤ 3)
      (Fin.cases ex2A (fun _ => ex2B) : Fin 2 → Matrix (Fin 2) (Fin 2) QSqrt2)
      (Fin.cases (ex2Aext x y) (fun _ => ex2Bext x y)) := by
  have hprod : ex2Aext x y * ex2Bext x y = sqrt2 • (1 : Matrix (Fin 3) (Fin 3) QSqrt2) :=
    ex2_prod_eq_sqrt2_smul_one hx hy
  have hBA : ex2Bext x y * ex2Aext x y = sqrt2 • (1 : Matrix (Fin 3) (Fin 3) QSqrt2) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          Fin.sum_univ_three, smul_eq_mul]
        dsimp only [ex2Aext, ex2Bext, Matrix.of_apply]
        repeat
          first
          | rw [vec3_0]
          | rw [vec3_1]
          | rw [vec3_2]
          | rw [vec3_mk0]
          | rw [vec3_mk1]
          | rw [vec3_mk2]
        split_ifs with h <;>
          first
          | (exfalso; exact absurd (congrArg Fin.val h) (by decide))
          | (exfalso; exact h trivial)
          | (field_simp [hx, hy, sqrt2_ne_zero, two_ne_zero]
             first
             | done
             | ((repeat rw [pow_two]); (repeat erw [sqrt2_sq]); (try simp); (try ring)))
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · fin_cases k <;> fin_cases l
    · rfl
    · exact hprod.trans hBA.symm
    · exact hBA.trans hprod.symm
    · rfl
  · fin_cases k <;> apply Matrix.ext <;> intro i j <;>
      fin_cases i <;> fin_cases j <;>
      rfl

/-- Trace of `ex2Aext x y` equals `3 - 2 * y / x`. -/
theorem ex2_trace_Aext (x y : QSqrt2) :
    Matrix.trace (ex2Aext x y) = 3 - 2 * y / x := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  dsimp only [ex2Aext, Matrix.of_apply]
  simp_rw [vec3_0, vec3_1, vec3_2]
  ring

/-- Essential uniqueness fails for `p = 2, n = 2, r = 3`: `(x, y) = (1, 1)` and `(1, 2)`
give inequivalent size-`3` commuting extensions of `(ex2A, ex2B)` over `ℚ[√2]`. -/
theorem ex2_not_extEquiv :
    let hnr : 2 ≤ 3 := by omega
    let Z1 : Fin 2 → Matrix (Fin 3) (Fin 3) QSqrt2 :=
      Fin.cases (ex2Aext 1 1) (fun _ => ex2Bext 1 1)
    let Z2 : Fin 2 → Matrix (Fin 3) (Fin 3) QSqrt2 :=
      Fin.cases (ex2Aext 1 2) (fun _ => ex2Bext 1 2)
    IsCommutingExt hnr (Fin.cases ex2A (fun _ => ex2B)) Z1 ∧
      IsCommutingExt hnr (Fin.cases ex2A (fun _ => ex2B)) Z2 ∧
      ¬ ExtEquiv hnr Z1 Z2 := by
  have h1ne : (1 : QSqrt2) ≠ 0 := one_ne_zero
  have h2ne : (2 : QSqrt2) ≠ 0 := by
    intro h
    have hre := congrArg QSqrt2.re h
    change (2 : Rat) = 0 at hre
    norm_num at hre
  refine ⟨ex2_isCommutingExt h1ne h1ne, ex2_isCommutingExt h1ne h2ne, ?_⟩
  rintro ⟨M, MInv, hMM, _, hEq⟩
  have htr : Matrix.trace (ex2Aext 1 2) = Matrix.trace (ex2Aext 1 1) := by
    have h0 := congrArg Matrix.trace (hEq 0)
    simpa [rhoAction_trace (by omega : 2 ≤ 3) hMM] using h0
  rw [ex2_trace_Aext 1 2, ex2_trace_Aext 1 1] at htr
  have hval : (-1 : QSqrt2) = 1 := by
    calc
      (-1 : QSqrt2) = 3 - 2 * 2 / 1 := by rw [div_one]; ring
      _ = 3 - 2 * 1 / 1 := htr
      _ = 1 := by rw [div_one]; ring
  have hre := congrArg QSqrt2.re hval
  change (-1 : Rat) = 1 at hre
  norm_num at hre

end BoundaryWitnesses

/-! ## Section 4: Commutator Identities and Direct-Sum Decompositions (`Section 3.1`) -/

section CommutatorDecomp

variable {K : Type*} [Field K]

/-- Column space `Im(M) = LinearMap.range M.mulVecLin` of an `m × n` matrix. -/
noncomputable def colSpace {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    Submodule K (Fin m → K) :=
  LinearMap.range M.mulVecLin

/-- Dimension of `colSpace M` equals `M.rank`. -/
theorem colSpace_finrank_eq_rank {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    Module.finrank K (colSpace M) = M.rank :=
  rfl

/-- `colSpace (M * N) ≤ colSpace M`. -/
theorem colSpace_mul_le {m k n : Nat}
    (M : Matrix (Fin m) (Fin k) K) (N : Matrix (Fin k) (Fin n) K) :
    colSpace (M * N) ≤ colSpace M := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  exact ⟨N.mulVec x, by simp [Matrix.mulVec_mulVec]⟩

/-- `colSpace (M + N) ≤ colSpace M ⊔ colSpace N`. -/
theorem colSpace_add_le {m n : Nat} (M N : Matrix (Fin m) (Fin n) K) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- `colSpace (M - N) ≤ colSpace M ⊔ colSpace N`. -/
theorem colSpace_sub_le {m n : Nat} (M N : Matrix (Fin m) (Fin n) K) :
    colSpace (M - N) ≤ colSpace M ⊔ colSpace N := by
  intro y hy
  rcases hy with ⟨x, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)

/-- `colSpace (-M) = colSpace M`. -/
@[simp]
theorem colSpace_neg {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    colSpace (-M) = colSpace M := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-x, by simp [Matrix.mulVec_neg]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨-x, by simp [Matrix.mulVec_neg]⟩

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def commMat {n : Nat} (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  A * B - B * A

/-- Commutator antisymmetry `[B, A] = -[A, B]`. -/
theorem commMat_swap {n : Nat} (A B : Matrix (Fin n) (Fin n) K) :
    commMat B A = -commMat A B := by
  simp [commMat, neg_sub]

/-- `colSpace [B, A] = colSpace [A, B]`. -/
@[simp]
theorem colSpace_commMat_swap {n : Nat} (A B : Matrix (Fin n) (Fin n) K) :
    colSpace (commMat B A) = colSpace (commMat A B) := by
  rw [commMat_swap, colSpace_neg]

/-- Subspace sum dimension bound `finrank (E ⊔ F) ≤ finrank E + finrank F`. -/
theorem finrank_sup_le {V : Type*} [AddCommGroup V] [Module K V]
    (E F : Submodule K V) [Module.Finite K E] [Module.Finite K F] :
    Module.finrank K (E ⊔ F : Submodule K V) ≤ Module.finrank K E + Module.finrank K F := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq E F
  omega

/-- Direct-sum criterion from dimension sum: if `finrank (E ⊔ F) = a + b` with
`finrank E ≤ a` and `finrank F ≤ b`, then `finrank E = a`, `finrank F = b`, and `Disjoint E F`. -/
theorem directSum_of_finrank_sup_eq {V : Type*} [AddCommGroup V] [Module K V]
    {E F : Submodule K V} [Module.Finite K E] [Module.Finite K F] {a b : Nat}
    (hE : Module.finrank K E ≤ a) (hF : Module.finrank K F ≤ b)
    (hSup : Module.finrank K (E ⊔ F : Submodule K V) = a + b) :
    Module.finrank K E = a ∧ Module.finrank K F = b ∧ Disjoint E F := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq E F
  have hInf0 : Module.finrank K (E ⊓ F : Submodule K V) = 0 := by omega
  have hBot : (E ⊓ F : Submodule K V) = ⊥ :=
    Submodule.finrank_eq_zero.mp hInf0
  refine ⟨by omega, by omega, disjoint_iff.mpr hBot⟩

/-- **Lemma 3 (`Eq. 4`):** For any commuting extension `(Z_k)` of `(A_k)`,
`[A_k, A_l] = B_l * C_k - B_k * C_l`. -/
theorem lemma3_commutator_eq_blocks {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (k l : Fin p) :
    commMat (A k) (A l) =
      topRightBlock hnr (Z l) * botLeftBlock hnr (Z k) -
        topRightBlock hnr (Z k) * botLeftBlock hnr (Z l) := by
  have hTL := congrArg (topLeftBlock hnr) (hZ.1 k l)
  rw [topLeftBlock_mul, topLeftBlock_mul, hZ.2 k, hZ.2 l] at hTL
  have hSub : A k * A l - A l * A k =
      topRightBlock hnr (Z l) * botLeftBlock hnr (Z k) -
        topRightBlock hnr (Z k) * botLeftBlock hnr (Z l) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [hTL, add_comm])
  exact hSub

/-- **Lemma 3 (`Eq. 7` & rank bound):**
`Im[A_k, A_l] ≤ Im(B_k) ⊔ Im(B_l)` and `rank [A_k, A_l] ≤ 2 * (r - n)`. -/
theorem lemma3_rank_commutator_le {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (k l : Fin p) :
    colSpace (commMat (A k) (A l)) ≤
        colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z l)) ∧
      (commMat (A k) (A l)).rank ≤ 2 * (r - n) := by
  have hEq := lemma3_commutator_eq_blocks hnr hZ k l
  have hSub : colSpace (commMat (A k) (A l)) ≤
      colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z l)) := by
    rw [hEq]
    refine (colSpace_sub_le _ _).trans ?_
    rw [sup_comm]
    exact sup_le_sup (colSpace_mul_le _ _) (colSpace_mul_le _ _)
  have hRk : (commMat (A k) (A l)).rank ≤ 2 * (r - n) := by
    have hm : Module.finrank K (colSpace (commMat (A k) (A l))) ≤
        Module.finrank K
          ((colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z l)) :
            Submodule K (Fin n → K))) :=
      Submodule.finrank_mono hSub
    have hBk : (topRightBlock hnr (Z k)).rank ≤ r - n := Matrix.rank_le_width _
    have hBl : (topRightBlock hnr (Z l)).rank ≤ r - n := Matrix.rank_le_width _
    have hSup := finrank_sup_le
      (colSpace (topRightBlock hnr (Z k))) (colSpace (topRightBlock hnr (Z l)))
    simp_rw [colSpace_finrank_eq_rank] at hm hSup
    omega
  exact ⟨hSub, hRk⟩

/-- **Lemma 3 (`Eqs. 5–6`):** When `rank [A_k, A_l] = 2 * (r - n)` in a size-`r` commuting
extension, we have `2 * (r - n) ≤ n`, `rank B_k = rank B_l = rank C_k = rank C_l = r - n`,
`Im[A_k, A_l] = Im(B_k) ⊕ Im(B_l)`, and `Im([A_k, A_l]ᵀ) = Im(C_kᵀ) ⊕ Im(C_lᵀ)`. -/
theorem lemma3_full_rank_decomp {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) {k l : Fin p}
    (hFull : (commMat (A k) (A l)).rank = 2 * (r - n)) :
    2 * (r - n) ≤ n ∧
      (topRightBlock hnr (Z k)).rank = r - n ∧
      (topRightBlock hnr (Z l)).rank = r - n ∧
      (botLeftBlock hnr (Z k)).rank = r - n ∧
      (botLeftBlock hnr (Z l)).rank = r - n ∧
      colSpace (commMat (A k) (A l)) =
        colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z l)) ∧
      Disjoint (colSpace (topRightBlock hnr (Z k))) (colSpace (topRightBlock hnr (Z l))) ∧
      colSpace (commMat (A k) (A l))ᵀ =
        colSpace (botLeftBlock hnr (Z k))ᵀ ⊔ colSpace (botLeftBlock hnr (Z l))ᵀ ∧
      Disjoint (colSpace (botLeftBlock hnr (Z k))ᵀ) (colSpace (botLeftBlock hnr (Z l))ᵀ) := by
  set Bk := topRightBlock hnr (Z k)
  set Bl := topRightBlock hnr (Z l)
  set Ck := botLeftBlock hnr (Z k)
  set Cl := botLeftBlock hnr (Z l)
  have hBound : 2 * (r - n) ≤ n := by
    have hh := Matrix.rank_le_height (commMat (A k) (A l))
    omega
  have hSub := (lemma3_rank_commutator_le hnr hZ k l).1
  have hBk_le : Module.finrank K (colSpace Bk) ≤ r - n := Matrix.rank_le_width Bk
  have hBl_le : Module.finrank K (colSpace Bl) ≤ r - n := Matrix.rank_le_width Bl
  have hSup_ge : 2 * (r - n) ≤
      Module.finrank K ((colSpace Bk ⊔ colSpace Bl : Submodule K (Fin n → K))) := by
    have := Submodule.finrank_mono hSub
    rw [colSpace_finrank_eq_rank, hFull] at this
    exact this
  have hSup_le :
      Module.finrank K ((colSpace Bk ⊔ colSpace Bl : Submodule K (Fin n → K))) ≤ 2 * (r - n) := by
    have := finrank_sup_le (colSpace Bk) (colSpace Bl)
    omega
  have hSup_eq :
      Module.finrank K ((colSpace Bk ⊔ colSpace Bl : Submodule K (Fin n → K))) =
        (r - n) + (r - n) := by omega
  obtain ⟨hBk_rk, hBl_rk, hDisjB⟩ := directSum_of_finrank_sup_eq hBk_le hBl_le hSup_eq
  have hEqB : colSpace (commMat (A k) (A l)) = colSpace Bk ⊔ colSpace Bl := by
    apply Submodule.eq_of_le_of_finrank_eq hSub
    rw [colSpace_finrank_eq_rank, hFull, hSup_eq]
    omega
  -- Transpose part (`Eq. 6`)
  have hTransEq : (commMat (A k) (A l))ᵀ = Ckᵀ * Blᵀ - Clᵀ * Bkᵀ := by
    rw [lemma3_commutator_eq_blocks hnr hZ k l, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul]
  have hSubT : colSpace (commMat (A k) (A l))ᵀ ≤ colSpace (Ckᵀ) ⊔ colSpace (Clᵀ) := by
    rw [hTransEq]
    exact (colSpace_sub_le _ _).trans (sup_le_sup (colSpace_mul_le _ _) (colSpace_mul_le _ _))
  have hCkT_le : Module.finrank K (colSpace (Ckᵀ)) ≤ r - n := Matrix.rank_le_width (Ckᵀ)
  have hClT_le : Module.finrank K (colSpace (Clᵀ)) ≤ r - n := Matrix.rank_le_width (Clᵀ)
  have hFullT : (commMat (A k) (A l))ᵀ.rank = 2 * (r - n) := by
    rw [Matrix.rank_transpose, hFull]
  have hSupT_ge : 2 * (r - n) ≤
      Module.finrank K ((colSpace (Ckᵀ) ⊔ colSpace (Clᵀ) : Submodule K (Fin n → K))) := by
    have := Submodule.finrank_mono hSubT
    rw [colSpace_finrank_eq_rank, hFullT] at this
    exact this
  have hSupT_le :
      Module.finrank K ((colSpace (Ckᵀ) ⊔ colSpace (Clᵀ) : Submodule K (Fin n → K))) ≤
        2 * (r - n) := by
    have := finrank_sup_le (colSpace (Ckᵀ)) (colSpace (Clᵀ))
    omega
  have hSupT_eq :
      Module.finrank K ((colSpace (Ckᵀ) ⊔ colSpace (Clᵀ) : Submodule K (Fin n → K))) =
        (r - n) + (r - n) := by
    omega
  obtain ⟨hCkT_rk, hClT_rk, hDisjC⟩ := directSum_of_finrank_sup_eq hCkT_le hClT_le hSupT_eq
  have hEqC : colSpace (commMat (A k) (A l))ᵀ = colSpace (Ckᵀ) ⊔ colSpace (Clᵀ) := by
    apply Submodule.eq_of_le_of_finrank_eq hSubT
    rw [colSpace_finrank_eq_rank, hFullT, hSupT_eq]
    omega
  have hCk_rk : Ck.rank = r - n := by rw [← Matrix.rank_transpose]; exact hCkT_rk
  have hCl_rk : Cl.rank = r - n := by rw [← Matrix.rank_transpose]; exact hClT_rk
  exact ⟨hBound, hBk_rk, hBl_rk, hCk_rk, hCl_rk, hEqB, hDisjB, hEqC, hDisjC⟩

/-- **Proposition 4 (`Eq. 9` & dimension bound):**
`Im[A_k, A_l] ⊔ Im[A_k, A_m] ≤ Im(B_k) ⊔ Im(B_l) ⊔ Im(B_m)` and has dimension `≤ 3 * (r - n)`. -/
theorem prop4_triple_dim_le {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (k l m : Fin p) :
    let Vklm : Submodule K (Fin n → K) :=
      colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m))
    Vklm ≤ colSpace (topRightBlock hnr (Z k)) ⊔
        (colSpace (topRightBlock hnr (Z l)) ⊔ colSpace (topRightBlock hnr (Z m))) ∧
      Module.finrank K Vklm ≤ 3 * (r - n) := by
  intro Vklm
  set Bk := topRightBlock hnr (Z k)
  set Bl := topRightBlock hnr (Z l)
  set Bm := topRightBlock hnr (Z m)
  have hkl := (lemma3_rank_commutator_le hnr hZ k l).1
  have hkm := (lemma3_rank_commutator_le hnr hZ k m).1
  have hSub : Vklm ≤ colSpace Bk ⊔ (colSpace Bl ⊔ colSpace Bm) := by
    refine sup_le ?_ ?_
    · exact hkl.trans (sup_le le_sup_left (le_sup_left.trans le_sup_right))
    · exact hkm.trans (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have hDim : Module.finrank K Vklm ≤ 3 * (r - n) := by
    have h1 := Submodule.finrank_mono hSub
    have h2 := finrank_sup_le (colSpace Bk) (colSpace Bl ⊔ colSpace Bm)
    have h3 := finrank_sup_le (colSpace Bl) (colSpace Bm)
    have hBk : Module.finrank K (colSpace Bk) ≤ r - n := Matrix.rank_le_width Bk
    have hBl : Module.finrank K (colSpace Bl) ≤ r - n := Matrix.rank_le_width Bl
    have hBm : Module.finrank K (colSpace Bm) ≤ r - n := Matrix.rank_le_width Bm
    omega
  exact ⟨hSub, hDim⟩

/-- **Proposition 4 (`Eq. 8`):** When `dim(Im[A_k, A_l] + Im[A_k, A_m]) = 3 * (r - n)`, we have
`3 * (r - n) ≤ n` (`r ≤ 4n/3`), `rank B_k = rank B_l = rank B_m = r - n`, and the direct-sum
decomposition `V_{klm} = Im(B_k) ⊕ Im(B_l) ⊕ Im(B_m)`. -/
theorem prop4_full_rank_decomp {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) {k l m : Fin p}
    (hFull : Module.finrank K
      ((colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m)) :
        Submodule K (Fin n → K))) = 3 * (r - n)) :
    3 * (r - n) ≤ n ∧
      (topRightBlock hnr (Z k)).rank = r - n ∧
      (topRightBlock hnr (Z l)).rank = r - n ∧
      (topRightBlock hnr (Z m)).rank = r - n ∧
      colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m)) =
        colSpace (topRightBlock hnr (Z k)) ⊔
          (colSpace (topRightBlock hnr (Z l)) ⊔ colSpace (topRightBlock hnr (Z m))) ∧
      Disjoint (colSpace (topRightBlock hnr (Z k)))
        (colSpace (topRightBlock hnr (Z l)) ⊔ colSpace (topRightBlock hnr (Z m))) ∧
      Disjoint (colSpace (topRightBlock hnr (Z l)))
        (colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z m))) ∧
      Disjoint (colSpace (topRightBlock hnr (Z m)))
        (colSpace (topRightBlock hnr (Z k)) ⊔ colSpace (topRightBlock hnr (Z l))) := by
  set Bk := topRightBlock hnr (Z k)
  set Bl := topRightBlock hnr (Z l)
  set Bm := topRightBlock hnr (Z m)
  set Vklm : Submodule K (Fin n → K) :=
    colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m))
  have hBound : 3 * (r - n) ≤ n := by
    have hh : Module.finrank K Vklm ≤ n := by
      have := Submodule.finrank_le Vklm
      rwa [Module.finrank_pi, Fintype.card_fin] at this
    omega
  have hSub := (prop4_triple_dim_le hnr hZ k l m).1
  have hBk_le : Module.finrank K (colSpace Bk) ≤ r - n := Matrix.rank_le_width Bk
  have hBl_le : Module.finrank K (colSpace Bl) ≤ r - n := Matrix.rank_le_width Bl
  have hBm_le : Module.finrank K (colSpace Bm) ≤ r - n := Matrix.rank_le_width Bm
  have hSum_le :
      Module.finrank K ((colSpace Bk ⊔ (colSpace Bl ⊔ colSpace Bm) : Submodule K (Fin n → K))) ≤
        3 * (r - n) := by
    have h1 := finrank_sup_le (colSpace Bk) (colSpace Bl ⊔ colSpace Bm)
    have h2 := finrank_sup_le (colSpace Bl) (colSpace Bm)
    omega
  have hSum_ge :
      3 * (r - n) ≤
        Module.finrank K ((colSpace Bk ⊔ (colSpace Bl ⊔ colSpace Bm) : Submodule K (Fin n → K))) := by
    have := Submodule.finrank_mono hSub
    rw [hFull] at this
    exact this
  have hSum_eq :
      Module.finrank K ((colSpace Bk ⊔ (colSpace Bl ⊔ colSpace Bm) : Submodule K (Fin n → K))) =
        (r - n) + 2 * (r - n) := by omega
  have hBlm_le :
      Module.finrank K ((colSpace Bl ⊔ colSpace Bm : Submodule K (Fin n → K))) ≤ 2 * (r - n) := by
    have := finrank_sup_le (colSpace Bl) (colSpace Bm)
    omega
  obtain ⟨hBk_rk, hBlm_eq, hDisj_k⟩ := directSum_of_finrank_sup_eq hBk_le hBlm_le hSum_eq
  obtain ⟨hBl_rk, hBm_rk, hDisj_lm⟩ :=
    directSum_of_finrank_sup_eq hBl_le hBm_le (hBlm_eq.trans (two_mul (r - n)))
  have hEqV : Vklm = colSpace Bk ⊔ (colSpace Bl ⊔ colSpace Bm) := by
    apply Submodule.eq_of_le_of_finrank_eq hSub
    rw [hFull, hSum_eq]
    omega
  have hDisj_l : Disjoint (colSpace Bl) (colSpace Bk ⊔ colSpace Bm) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_sup] at hx
    rcases hx with ⟨hxL, y, hyK, z, hzM, hyz⟩
    have hDiff : x - z = y := sub_eq_of_eq_add hyz.symm
    have hxz : x - z ∈ colSpace Bl ⊔ colSpace Bm :=
      Submodule.sub_mem _ (Submodule.mem_sup_left hxL) (Submodule.mem_sup_right hzM)
    have hy0 : y = 0 := by
      have hMem : y ∈ colSpace Bk ⊓ (colSpace Bl ⊔ colSpace Bm) := ⟨hyK, hDiff ▸ hxz⟩
      rw [hDisj_k.eq_bot] at hMem
      exact hMem
    rw [hy0, zero_add] at hyz
    have hx0 : x ∈ colSpace Bl ⊓ colSpace Bm := ⟨hxL, hyz ▸ hzM⟩
    rw [hDisj_lm.eq_bot] at hx0
    exact hx0
  have hDisj_m : Disjoint (colSpace Bm) (colSpace Bk ⊔ colSpace Bl) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, Submodule.mem_sup] at hx
    rcases hx with ⟨hxM, y, hyK, z, hzL, hyz⟩
    have hDiff : x - z = y := sub_eq_of_eq_add hyz.symm
    have hxz : x - z ∈ colSpace Bl ⊔ colSpace Bm :=
      Submodule.sub_mem _ (Submodule.mem_sup_right hxM) (Submodule.mem_sup_left hzL)
    have hy0 : y = 0 := by
      have hMem : y ∈ colSpace Bk ⊓ (colSpace Bl ⊔ colSpace Bm) := ⟨hyK, hDiff ▸ hxz⟩
      rw [hDisj_k.eq_bot] at hMem
      exact hMem
    rw [hy0, zero_add] at hyz
    have hx0 : x ∈ colSpace Bl ⊓ colSpace Bm := ⟨hyz ▸ hzL, hxM⟩
    rw [hDisj_lm.eq_bot] at hx0
    exact hx0
  exact ⟨hBound, hBk_rk, hBl_rk, hBm_rk, hEqV, hDisj_k, hDisj_l, hDisj_m⟩

/-- **Corollary 5:** Under the full-rank hypotheses of `Lemma 3` and `Proposition 4`,
`Im(B_k) = Im[A_k, A_l] ⊓ Im[A_k, A_m]`. -/
theorem cor5_colSpace_block_eq_inter {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) {k l m : Fin p}
    (hkl : (commMat (A k) (A l)).rank = 2 * (r - n))
    (hkm : (commMat (A k) (A m)).rank = 2 * (r - n))
    (hklm : Module.finrank K
      ((colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m)) :
        Submodule K (Fin n → K))) = 3 * (r - n)) :
    colSpace (topRightBlock hnr (Z k)) =
      colSpace (commMat (A k) (A l)) ⊓ colSpace (commMat (A k) (A m)) := by
  have h3kl := lemma3_full_rank_decomp hnr hZ hkl
  have h3km := lemma3_full_rank_decomp hnr hZ hkm
  have h4 := prop4_full_rank_decomp hnr hZ hklm
  set Bk := topRightBlock hnr (Z k)
  set Bl := topRightBlock hnr (Z l)
  set Bm := topRightBlock hnr (Z m)
  rw [h3kl.2.2.2.2.2.1, h3km.2.2.2.2.2.1]
  ext x
  constructor
  · intro hx
    exact ⟨Submodule.mem_sup_left hx, Submodule.mem_sup_left hx⟩
  · rintro ⟨hx1, hx2⟩
    rcases Submodule.mem_sup.mp hx1 with ⟨a, haK, b, hbL, hab⟩
    rcases Submodule.mem_sup.mp hx2 with ⟨c, hcK, d, hdM, hcd⟩
    have hEq : a - c = d - b := by
      calc
        a - c = (a + b) - (c + d) + (d - b) := by abel
        _ = (x - x) + (d - b) := by rw [hab, hcd]
        _ = d - b := by abel
    have hac : a - c ∈ colSpace Bk ⊓ (colSpace Bl ⊔ colSpace Bm) :=
      ⟨Submodule.sub_mem _ haK hcK,
       hEq ▸ Submodule.sub_mem _ (Submodule.mem_sup_right hdM) (Submodule.mem_sup_left hbL)⟩
    rw [h4.2.2.2.2.2.1.eq_bot] at hac
    have hdb : d - b = 0 := by
      have : a - c = 0 := hac
      rw [← hEq, this]
    have hbd : b = d := (sub_eq_zero.mp hdb).symm
    have hDisjLM : Disjoint (colSpace Bl) (colSpace Bm) := by
      have hDisjL := h4.2.2.2.2.2.2.1
      exact hDisjL.mono_right le_sup_right
    have hb0 : b ∈ colSpace Bl ⊓ colSpace Bm := ⟨hbL, hbd ▸ hdM⟩
    rw [hDisjLM.eq_bot] at hb0
    have hbZero : b = 0 := hb0
    rw [← hab, hbZero, add_zero]
    exact haK

/-- **Lemma 6:** Equating the top-right blocks of `Z_k * Z_l = Z_l * Z_k` gives
`B_l * D_k - B_k * D_l = A_k * B_l - A_l * B_k`. -/
theorem lemma6_topRight_commutator {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {Z : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (k l : Fin p) :
    topRightBlock hnr (Z l) * botRightBlock hnr (Z k) -
        topRightBlock hnr (Z k) * botRightBlock hnr (Z l) =
      A k * topRightBlock hnr (Z l) - A l * topRightBlock hnr (Z k) := by
  have hTR := congrArg (topRightBlock hnr) (hZ.1 k l)
  rw [topRightBlock_mul, topRightBlock_mul, hZ.2 k, hZ.2 l] at hTR
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hTR, add_comm])

end CommutatorDecomp

/-! ## Section 5: Essential Uniqueness (`Lemma 8`, `Lemma 9`, `Theorem 7`, `Theorem 1`, `Theorem 10`) -/

section Uniqueness

variable {K : Type*} [Field K]

/-- **Lemma 8:** If `P + Q = P' + Q'` with `Im(P), Im(P') ≤ E`, `Im(Q), Im(Q') ≤ F`, and
`Disjoint E F`, then `P = P'` and `Q = Q'`. -/
theorem lemma8_directSum_eq_of_sum_eq {m n : Nat}
    {P P' Q Q' : Matrix (Fin m) (Fin n) K}
    {E F : Submodule K (Fin m → K)}
    (hSum : P + Q = P' + Q')
    (hP : colSpace P ≤ E) (hP' : colSpace P' ≤ E)
    (hQ : colSpace Q ≤ F) (hQ' : colSpace Q' ≤ F)
    (hDisj : Disjoint E F) : P = P' ∧ Q = Q' := by
  have hDiff : P - P' = Q' - Q := by
    calc
      P - P' = (P + Q) - (P' + Q') + (Q' - Q) := by abel
      _ = 0 + (Q' - Q) := by rw [hSum, sub_self]
      _ = Q' - Q := zero_add _
  have hPP' : P = P' := by
    rw [← sub_eq_zero]
    ext i j
    let x : Fin m → K := (P - P').mulVec (fun t => if t = j then 1 else 0)
    have hxE : x ∈ E := by
      have hx1 : x ∈ colSpace (P - P') := ⟨_, rfl⟩
      exact (colSpace_sub_le P P' |>.trans (sup_le hP hP')) hx1
    have hxF : x ∈ F := by
      have hx1 : x ∈ colSpace (Q' - Q) := by
        rw [← hDiff]
        exact ⟨_, rfl⟩
      exact (colSpace_sub_le Q' Q |>.trans (sup_le hQ' hQ)) hx1
    have hx0 : x = 0 := by
      have hInf : x ∈ E ⊓ F := ⟨hxE, hxF⟩
      rw [hDisj.eq_bot] at hInf
      exact hInf
    have hxi := congrFun hx0 i
    simp only [x, Matrix.mulVec, dotProduct, Pi.zero_apply] at hxi
    rw [Finset.sum_eq_single j] at hxi
    · simpa using hxi
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQQ' : Q = Q' := by
    have h2 : P + Q = P + Q' := by rwa [← hPP'] at hSum
    exact add_left_cancel h2
  exact ⟨hPP', hQQ'⟩

/-- Full-column-rank left cancellation: if `P : Matrix (Fin m) (Fin d) K` has `P.rank = d` and
`P * X = P * X'`, then `X = X'`. -/
theorem mul_cancel_left_of_rank_eq_width {m d k : Nat}
    {P : Matrix (Fin m) (Fin d) K} (hRk : P.rank = d)
    {X X' : Matrix (Fin d) (Fin k) K} (hEq : P * X = P * X') : X = X' := by
  have hRK := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  change Module.finrank K (colSpace P) + Module.finrank K (LinearMap.ker P.mulVecLin) = _ at hRK
  rw [colSpace_finrank_eq_rank, hRk, Module.finrank_pi, Fintype.card_fin] at hRK
  have hKer : LinearMap.ker P.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hInj : Function.Injective P.mulVecLin := LinearMap.ker_eq_bot.mp hKer
  ext i j
  let colX : Fin d → K := fun t => X t j
  let colX' : Fin d → K := fun t => X' t j
  have hMul : P.mulVecLin colX = P.mulVecLin colX' := by
    ext r
    have hEntry := congrFun (congrFun hEq r) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, colX, colX']
      using hEntry
  exact congrFun (hInj hMul) i

/-- Full-row-rank right cancellation: if `C : Matrix (Fin d) (Fin n) K` has `C.rank = d` and
`X * C = X' * C`, then `X = X'`. -/
theorem mul_cancel_right_of_rank_eq_height {d n k : Nat}
    {C : Matrix (Fin d) (Fin n) K} (hRk : C.rank = d)
    {X X' : Matrix (Fin k) (Fin d) K} (hEq : X * C = X' * C) : X = X' := by
  have hT : Cᵀ * Xᵀ = Cᵀ * X'ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hEq]
  have hRkT : Cᵀ.rank = d := by rw [Matrix.rank_transpose]; exact hRk
  have hXT := mul_cancel_left_of_rank_eq_width hRkT hT
  exact Matrix.transpose_injective hXT

/-- **Lemma 9:** If `P, Q : Matrix (Fin n) (Fin d) K` both have rank `d` and
`Disjoint (colSpace P) (colSpace Q)`, then `∃ X Y, T = P * X + Q * Y` iff
`colSpace T ≤ colSpace P ⊔ colSpace Q`, and the solution `(X, Y)` is unique. -/
theorem lemma9_directSum_solve_iff_and_unique {n d k : Nat}
    {P Q : Matrix (Fin n) (Fin d) K}
    (hP : P.rank = d) (hQ : Q.rank = d) (hDisj : Disjoint (colSpace P) (colSpace Q))
    (T : Matrix (Fin n) (Fin k) K) :
    ((∃ (X Y : Matrix (Fin d) (Fin k) K), T = P * X + Q * Y) ↔
      colSpace T ≤ colSpace P ⊔ colSpace Q) ∧
    (∀ X X' Y Y' : Matrix (Fin d) (Fin k) K,
      P * X + Q * Y = P * X' + Q * Y' → X = X' ∧ Y = Y') := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, Y, rfl⟩
    exact (colSpace_add_le _ _).trans
      (sup_le ((colSpace_mul_le _ _).trans le_sup_left) ((colSpace_mul_le _ _).trans le_sup_right))
  · intro hSub
    have hCol : ∀ j : Fin k, ∃ (xj yj : Fin d → K),
        (fun i => T i j) = P.mulVec xj + Q.mulVec yj := by
      intro j
      have hMem : (fun i => T i j) ∈ colSpace P ⊔ colSpace Q := by
        apply hSub
        refine ⟨fun t => if t = j then 1 else 0, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ j) h
      rcases Submodule.mem_sup.mp hMem with ⟨p, ⟨xj, rfl⟩, q, ⟨yj, rfl⟩, hpq⟩
      exact ⟨xj, yj, hpq.symm⟩
    choose xj yj hxy using hCol
    refine ⟨Matrix.of fun t j => xj j t, Matrix.of fun t j => yj j t, ?_⟩
    ext i j
    have hij := congrFun (hxy j) i
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply] using hij
  · intro X X' Y Y' hEq
    obtain ⟨hPX, hQY⟩ := lemma8_directSum_eq_of_sum_eq hEq
      (colSpace_mul_le P X) (colSpace_mul_le P X')
      (colSpace_mul_le Q Y) (colSpace_mul_le Q Y') hDisj
    exact ⟨mul_cancel_left_of_rank_eq_width hP hPX,
      mul_cancel_left_of_rank_eq_width hQ hQY⟩

/-- Two full-column-rank `n × d` matrices with equal column spaces differ by right
multiplication by an invertible `d × d` matrix (`M * MInv = 1 ∧ MInv * M = 1`). -/
theorem exists_gl_gauge_of_colSpace_eq {n d : Nat}
    {B B' : Matrix (Fin n) (Fin d) K}
    (hB : B.rank = d) (hB' : B'.rank = d) (hEq : colSpace B = colSpace B') :
    ∃ (M MInv : Matrix (Fin d) (Fin d) K),
      M * MInv = 1 ∧ MInv * M = 1 ∧ B' = B * M := by
  have hFactor : ∀ {X Y : Matrix (Fin n) (Fin d) K},
      colSpace Y ≤ colSpace X → ∃ M : Matrix (Fin d) (Fin d) K, Y = X * M := by
    intro X Y hSub
    have hCol : ∀ j : Fin d, ∃ m : Fin d → K, (fun i => Y i j) = X.mulVec m := by
      intro j
      have hMem : (fun i => Y i j) ∈ colSpace X := by
        apply hSub
        refine ⟨fun t => if t = j then 1 else 0, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ j) h
      rcases hMem with ⟨m, hm⟩
      exact ⟨m, hm.symm⟩
    choose m hm using hCol
    refine ⟨Matrix.of fun t j => m j t, ?_⟩
    ext i j
    have hij := congrFun (hm j) i
    simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      using hij
  obtain ⟨M, hBM⟩ := hFactor (le_of_eq hEq.symm)
  obtain ⟨MInv, hB'M⟩ := hFactor (le_of_eq hEq)
  have hMM : B * (M * MInv) = B * (1 : Matrix (Fin d) (Fin d) K) := by
    rw [← Matrix.mul_assoc, ← hBM, ← hB'M, Matrix.mul_one]
  have hM'M : B' * (MInv * M) = B' * (1 : Matrix (Fin d) (Fin d) K) := by
    rw [← Matrix.mul_assoc, ← hB'M, ← hBM, Matrix.mul_one]
  exact ⟨M, MInv, mul_cancel_left_of_rank_eq_width hB hMM,
    mul_cancel_left_of_rank_eq_width hB' hM'M, hBM⟩

/-- Hypothesis `(H_{klm})` (`Section 3.3` & `Theorem 1`): the pairwise commutator images of the
triple `(A_k, A_l, A_m)` have dimension `2 * (r - n)` and the three pairwise sums of
commutator images have dimension `3 * (r - n)`. -/
def TripleHypothesis {p n r : Nat} (_hnr : n ≤ r)
    (A : Fin p → Matrix (Fin n) (Fin n) K) (k l m : Fin p) : Prop :=
  (commMat (A k) (A l)).rank = 2 * (r - n) ∧
  (commMat (A k) (A m)).rank = 2 * (r - n) ∧
  (commMat (A l) (A m)).rank = 2 * (r - n) ∧
  Module.finrank K ((colSpace (commMat (A k) (A l)) ⊔ colSpace (commMat (A k) (A m)) :
    Submodule K (Fin n → K))) = 3 * (r - n) ∧
  Module.finrank K ((colSpace (commMat (A l) (A k)) ⊔ colSpace (commMat (A l) (A m)) :
    Submodule K (Fin n → K))) = 3 * (r - n) ∧
  Module.finrank K ((colSpace (commMat (A m) (A k)) ⊔ colSpace (commMat (A m) (A l)) :
    Submodule K (Fin n → K))) = 3 * (r - n)

/-- **Theorem 7 (Generalized to any triple `(k, l, m)`):**
Under `TripleHypothesis hnr A k l m`, if two commuting extensions `Z, Z'` of size `r` have
equal top-right block at `k` (`topRightBlock hnr (Z k) = topRightBlock hnr (Z' k)`), then
`Z k = Z' k`, `Z l = Z' l`, and `Z m = Z' m`. -/
theorem theorem7_triple_eq_of_topRight_eq {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {k l m : Fin p}
    (hH : TripleHypothesis hnr A k l m)
    {Z Z' : Fin p → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (hZ' : IsCommutingExt hnr A Z')
    (hBk : topRightBlock hnr (Z k) = topRightBlock hnr (Z' k)) :
    Z k = Z' k ∧ Z l = Z' l ∧ Z m = Z' m := by
  rcases hH with ⟨hkl, hkm, hlm, hVklm, hVlkm, hVmkl⟩
  have h3kl := lemma3_full_rank_decomp hnr hZ hkl
  have h3kl' := lemma3_full_rank_decomp hnr hZ' hkl
  have h3km := lemma3_full_rank_decomp hnr hZ hkm
  have h3km' := lemma3_full_rank_decomp hnr hZ' hkm
  have h3lm := lemma3_full_rank_decomp hnr hZ hlm
  have h3lm' := lemma3_full_rank_decomp hnr hZ' hlm
  have hImBk : colSpace (topRightBlock hnr (Z k)) = colSpace (topRightBlock hnr (Z' k)) :=
    congrArg colSpace hBk
  have hImBl : colSpace (topRightBlock hnr (Z l)) = colSpace (topRightBlock hnr (Z' l)) := by
    have hVlk : (commMat (A l) (A k)).rank = 2 * (r - n) := by
      rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hkl
    rw [cor5_colSpace_block_eq_inter hnr hZ hVlk hlm hVlkm,
      cor5_colSpace_block_eq_inter hnr hZ' hVlk hlm hVlkm]
  have hImBm : colSpace (topRightBlock hnr (Z m)) = colSpace (topRightBlock hnr (Z' m)) := by
    have hVmk : (commMat (A m) (A k)).rank = 2 * (r - n) := by
      rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hkm
    have hVml : (commMat (A m) (A l)).rank = 2 * (r - n) := by
      rw [← colSpace_finrank_eq_rank, colSpace_commMat_swap, colSpace_finrank_eq_rank]; exact hlm
    rw [cor5_colSpace_block_eq_inter hnr hZ hVmk hVml hVmkl,
      cor5_colSpace_block_eq_inter hnr hZ' hVmk hVml hVmkl]
  -- Step 1: `C_l = C_l'` from `[A_k, A_l]` (`Eq. 10`)
  have hEq10 : topRightBlock hnr (Z l) * botLeftBlock hnr (Z k) +
      (-(topRightBlock hnr (Z k) * botLeftBlock hnr (Z l))) =
      topRightBlock hnr (Z' l) * botLeftBlock hnr (Z' k) +
      (-(topRightBlock hnr (Z' k) * botLeftBlock hnr (Z' l))) := by
    simp only [← sub_eq_add_neg]
    exact (lemma3_commutator_eq_blocks hnr hZ k l).symm.trans (lemma3_commutator_eq_blocks hnr hZ' k l)
  obtain ⟨hBlCk, hBkCl⟩ := lemma8_directSum_eq_of_sum_eq hEq10
    (colSpace_mul_le _ _) ((colSpace_mul_le _ _).trans (le_of_eq hImBl.symm))
    (by rw [colSpace_neg]; exact colSpace_mul_le _ _)
    (by rw [colSpace_neg]; exact (colSpace_mul_le _ _).trans (le_of_eq hImBk.symm))
    h3kl.2.2.2.2.2.2.1.symm
  have hBkCl' : topRightBlock hnr (Z k) * botLeftBlock hnr (Z l) =
      topRightBlock hnr (Z k) * botLeftBlock hnr (Z' l) := by
    have hNeg := neg_inj.mp hBkCl
    rwa [← hBk] at hNeg
  have hCl : botLeftBlock hnr (Z l) = botLeftBlock hnr (Z' l) :=
    mul_cancel_left_of_rank_eq_width h3kl.2.1 hBkCl'
  -- Step 2: `B_m = B_m'` and `B_l C_m = B_l' C_m'` from `[A_l, A_m]` (`Eq. 11`)
  have hEq11 : topRightBlock hnr (Z m) * botLeftBlock hnr (Z l) +
      (-(topRightBlock hnr (Z l) * botLeftBlock hnr (Z m))) =
      topRightBlock hnr (Z' m) * botLeftBlock hnr (Z' l) +
      (-(topRightBlock hnr (Z' l) * botLeftBlock hnr (Z' m))) := by
    simp only [← sub_eq_add_neg]
    exact (lemma3_commutator_eq_blocks hnr hZ l m).symm.trans (lemma3_commutator_eq_blocks hnr hZ' l m)
  obtain ⟨hBmCl, hBlCm⟩ := lemma8_directSum_eq_of_sum_eq hEq11
    (colSpace_mul_le _ _) ((colSpace_mul_le _ _).trans (le_of_eq hImBm.symm))
    (by rw [colSpace_neg]; exact colSpace_mul_le _ _)
    (by rw [colSpace_neg]; exact (colSpace_mul_le _ _).trans (le_of_eq hImBl.symm))
    h3lm.2.2.2.2.2.2.1.symm
  have hBm : topRightBlock hnr (Z m) = topRightBlock hnr (Z' m) := by
    rw [← hCl] at hBmCl
    exact mul_cancel_right_of_rank_eq_height h3kl.2.2.2.2.1 hBmCl
  -- Step 3: `C_k = C_k'` and `C_m = C_m'` from `[A_k, A_m]` (`Eq. 12`)
  have hEq12 : topRightBlock hnr (Z m) * botLeftBlock hnr (Z k) +
      (-(topRightBlock hnr (Z k) * botLeftBlock hnr (Z m))) =
      topRightBlock hnr (Z' m) * botLeftBlock hnr (Z' k) +
      (-(topRightBlock hnr (Z' k) * botLeftBlock hnr (Z' m))) := by
    simp only [← sub_eq_add_neg]
    exact (lemma3_commutator_eq_blocks hnr hZ k m).symm.trans (lemma3_commutator_eq_blocks hnr hZ' k m)
  obtain ⟨hBmCk, hBkCm⟩ := lemma8_directSum_eq_of_sum_eq hEq12
    (colSpace_mul_le _ _) ((colSpace_mul_le _ _).trans (le_of_eq hImBm.symm))
    (by rw [colSpace_neg]; exact colSpace_mul_le _ _)
    (by rw [colSpace_neg]; exact (colSpace_mul_le _ _).trans (le_of_eq hImBk.symm))
    h3km.2.2.2.2.2.2.1.symm
  have hCk : botLeftBlock hnr (Z k) = botLeftBlock hnr (Z' k) := by
    rw [← hBm] at hBmCk
    exact mul_cancel_left_of_rank_eq_width h3km.2.2.1 hBmCk
  have hCm : botLeftBlock hnr (Z m) = botLeftBlock hnr (Z' m) := by
    have hNeg := neg_inj.mp hBkCm
    rw [← hBk] at hNeg
    exact mul_cancel_left_of_rank_eq_width h3km.2.1 hNeg
  -- Step 4: `B_l = B_l'` from `B_l C_m = B_l' C_m'`
  have hBl : topRightBlock hnr (Z l) = topRightBlock hnr (Z' l) := by
    have hNeg := neg_inj.mp hBlCm
    rw [← hCm] at hNeg
    exact mul_cancel_right_of_rank_eq_height h3km.2.2.2.2.1 hNeg
  -- Step 5: Bottom-right blocks `(D_k, D_l, D_m)` via `Lemma 6` + `Lemma 9`
  have hSolvePair : ∀ {a b : Fin p},
      (topRightBlock hnr (Z a)).rank = r - n →
      (topRightBlock hnr (Z b)).rank = r - n →
      Disjoint (colSpace (topRightBlock hnr (Z a))) (colSpace (topRightBlock hnr (Z b))) →
      topRightBlock hnr (Z a) = topRightBlock hnr (Z' a) →
      topRightBlock hnr (Z b) = topRightBlock hnr (Z' b) →
      botRightBlock hnr (Z a) = botRightBlock hnr (Z' a) ∧
        botRightBlock hnr (Z b) = botRightBlock hnr (Z' b) := by
    intro a b ha hb hDisj hBa hBb
    have hL := lemma6_topRight_commutator hnr hZ a b
    have hL' := lemma6_topRight_commutator hnr hZ' a b
    rw [← hBa, ← hBb, ← hL] at hL'
    have hEqSys : topRightBlock hnr (Z b) * botRightBlock hnr (Z a) +
        topRightBlock hnr (Z a) * (-botRightBlock hnr (Z b)) =
        topRightBlock hnr (Z b) * botRightBlock hnr (Z' a) +
        topRightBlock hnr (Z a) * (-botRightBlock hnr (Z' b)) := by
      calc
        _ = topRightBlock hnr (Z b) * botRightBlock hnr (Z a) -
              topRightBlock hnr (Z a) * botRightBlock hnr (Z b) := by
            simp [sub_eq_add_neg, Matrix.mul_neg]
        _ = topRightBlock hnr (Z b) * botRightBlock hnr (Z' a) -
              topRightBlock hnr (Z a) * botRightBlock hnr (Z' b) := hL'.symm
        _ = _ := by simp [sub_eq_add_neg, Matrix.mul_neg]
    have hUniq := (lemma9_directSum_solve_iff_and_unique hb ha hDisj.symm 0).2
      (botRightBlock hnr (Z a)) (botRightBlock hnr (Z' a))
      (-botRightBlock hnr (Z b)) (-botRightBlock hnr (Z' b)) hEqSys
    exact ⟨hUniq.1, neg_inj.mp hUniq.2⟩
  obtain ⟨hDk, hDl⟩ := hSolvePair h3kl.2.1 h3kl.2.2.1 h3kl.2.2.2.2.2.2.1 hBk hBl
  obtain ⟨_, hDm⟩ := hSolvePair h3km.2.1 h3km.2.2.1 h3km.2.2.2.2.2.2.1 hBk hBm
  refine ⟨?_, ?_, ?_⟩
  · exact ext_blocks hnr (by rw [hZ.2 k, hZ'.2 k]) hBk hCk hDk
  · exact ext_blocks hnr (by rw [hZ.2 l, hZ'.2 l]) hBl hCl hDl
  · exact ext_blocks hnr (by rw [hZ.2 m, hZ'.2 m]) hBm hCm hDm

/-- **Theorem 7 (`p = 3`):** Two size-`r` commuting extensions of `(A_0, A_1, A_2)` satisfying
`TripleHypothesis hnr A 0 1 2` that agree on `B_0` are identical. -/
theorem theorem7_eq_of_topRight_eq {n r : Nat} (hnr : n ≤ r)
    {A : Fin 3 → Matrix (Fin n) (Fin n) K} (hH : TripleHypothesis hnr A 0 1 2)
    {Z Z' : Fin 3 → Matrix (Fin r) (Fin r) K}
    (hZ : IsCommutingExt hnr A Z) (hZ' : IsCommutingExt hnr A Z')
    (hB0 : topRightBlock hnr (Z 0) = topRightBlock hnr (Z' 0)) : Z = Z' := by
  obtain ⟨h0, h1, h2⟩ := theorem7_triple_eq_of_topRight_eq hnr hH hZ hZ' hB0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **Theorem 1 (Minimality, `Section 3.2`):** Under `TripleHypothesis hnr A k l m`, `A` has no
commuting extension of size `s < r` (`n ≤ s`). -/
theorem theorem1_minimality {p n r : Nat} (hnr : n ≤ r)
    {A : Fin p → Matrix (Fin n) (Fin n) K} {k l m : Fin p}
    (hH : TripleHypothesis hnr A k l m)
    {s : Nat} (hns : n ≤ s) (hsr : s < r) :
    ¬ HasCommutingExt hns A := by
  rintro ⟨Zs, hZs⟩
  have hle : s ≤ r := Nat.le_of_lt hsr
  obtain ⟨hPad, hZero⟩ := padCommutingExt_isCommutingExt hns hle hZs
  have h3 := lemma3_full_rank_decomp hnr hPad hH.1
  have hB_rk := h3.2.1
  have hB_le : (topRightBlock hnr (padCommutingExt hle (Zs k))).rank ≤ s - n := by
    let B' : Matrix (Fin n) (Fin (s - n)) K :=
      fun i j => topRightBlock hnr (padCommutingExt hle (Zs k)) i ⟨j.val, by omega⟩
    have hEq : (topRightBlock hnr (padCommutingExt hle (Zs k))).mulVecLin.range ≤
        B'.mulVecLin.range := by
      rintro y ⟨x, rfl⟩
      refine ⟨fun j => x ⟨j.val, by omega⟩, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B']
      have hSplit : ∀ t : Fin (r - n),
          topRightBlock hnr (padCommutingExt hle (Zs k)) i t * x t =
            if ht : t.val < s - n then
              topRightBlock hnr (padCommutingExt hle (Zs k)) i ⟨t.val, by omega⟩ *
                x ⟨t.val, by omega⟩
            else 0 := by
        intro t
        split_ifs with ht
        · rfl
        · rw [hZero k i t (by omega), zero_mul]
      rw [Finset.sum_congr rfl fun t _ => hSplit t]
      have hSum : (∑ t : Fin (r - n),
          if ht : t.val < s - n then
            topRightBlock hnr (padCommutingExt hle (Zs k)) i ⟨t.val, by omega⟩ *
              x ⟨t.val, by omega⟩
          else 0) =
          ∑ t : Fin (s - n),
            topRightBlock hnr (padCommutingExt hle (Zs k)) i ⟨t.val, by omega⟩ *
              x ⟨t.val, by omega⟩ := by
        let g : Fin (r - n) → K := fun t =>
          if ht : t.val < s - n then
            topRightBlock hnr (padCommutingExt hle (Zs k)) i ⟨t.val, by omega⟩ *
              x ⟨t.val, by omega⟩
          else 0
        change ∑ t : Fin (r - n), g t = _
        have hSub : s - n ≤ r - n := by omega
        have heq : (∑ t : Fin (r - n), g t) =
            ∑ t : Fin (s - n) ⊕ Fin ((r - n) - (s - n)), g (blockEquiv hSub t) :=
          (Equiv.sum_comp (blockEquiv hSub) g).symm
        rw [heq, Fintype.sum_sum_type]
        have hz : (∑ t : Fin ((r - n) - (s - n)), g (blockEquiv hSub (.inr t))) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          simp only [g, blockEquiv_inr, castBot]
          have hnt : ¬ ((s - n) + t.val < s - n) := by omega
          simp [hnt]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        have heq_idx : blockEquiv hSub (.inl t) = ⟨t.val, by omega⟩ :=
          Fin.ext (by simp [blockEquiv_inl, castTop])
        rw [heq_idx]
        simp only [g, t.isLt, ↓reduceDIte]
      exact hSum.symm
    have hMono := Submodule.finrank_mono hEq
    exact hMono.trans (Matrix.rank_le_width B')
  omega

/-- **Theorem 1 (Essential Uniqueness, `p = 3`):** Under `TripleHypothesis hnr A 0 1 2`, any
commuting extension of `A` of size `r` is essentially unique (`EssentiallyUnique hnr A`). -/
theorem theorem1_essentially_unique {n r : Nat} (hnr : n ≤ r)
    {A : Fin 3 → Matrix (Fin n) (Fin n) K} (hH : TripleHypothesis hnr A 0 1 2) :
    EssentiallyUnique hnr A := by
  intro Z Z' hZ hZ'
  have hIm0 : colSpace (topRightBlock hnr (Z 0)) = colSpace (topRightBlock hnr (Z' 0)) := by
    rw [cor5_colSpace_block_eq_inter hnr hZ hH.1 hH.2.1 hH.2.2.2.1,
      cor5_colSpace_block_eq_inter hnr hZ' hH.1 hH.2.1 hH.2.2.2.1]
  have h3 := lemma3_full_rank_decomp hnr hZ hH.1
  have h3' := lemma3_full_rank_decomp hnr hZ' hH.1
  obtain ⟨M, MInv, hMM, hMM', hBM⟩ := exists_gl_gauge_of_colSpace_eq h3.2.1 h3'.2.1 hIm0
  let Z'' : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => rhoAction hnr MInv M (Z' k)
  have hZ'' : IsCommutingExt hnr A Z'' := rhoAction_isCommutingExt hnr hZ' hMM'
  have hB0 : topRightBlock hnr (Z 0) = topRightBlock hnr (Z'' 0) := by
    simp only [Z'', rhoAction_blocks, topRightBlock_ofBlocks, hBM, Matrix.mul_assoc, hMM,
      Matrix.mul_one]
  have hEq : Z = Z'' := theorem7_eq_of_topRight_eq hnr hH hZ hZ'' hB0
  have hEquiv : ExtEquiv hnr Z' Z'' := ⟨MInv, M, hMM', hMM, fun _ => rfl⟩
  rw [← hEq] at hEquiv
  exact extEquiv_symm hnr hEquiv

/-- **Theorem 10 (`p ≥ 3` Minimality & Essential Uniqueness, `Section 3.3`):**
If `p ≥ 3` and for every `l ≥ 1` (`l ≠ 0`) there exists `m ∉ {0, l}` satisfying
`TripleHypothesis hnr A 0 l m`, then `A` has no commuting extension of size `s < r` and
every size-`r` commuting extension is essentially unique (`EssentiallyUnique hnr A`). -/
theorem theorem10_uniqueness {p n r : Nat} [NeZero p] (hnr : n ≤ r) (hp : 3 ≤ p)
    {A : Fin p → Matrix (Fin n) (Fin n) K}
    (hH : ∀ l : Fin p, l ≠ 0 → ∃ m : Fin p, m ≠ 0 ∧ m ≠ l ∧ TripleHypothesis hnr A 0 l m) :
    (∀ s : Nat, ∀ hns : n ≤ s, s < r → ¬ HasCommutingExt hns A) ∧
      EssentiallyUnique hnr A := by
  let l₁ : Fin p := ⟨1, by omega⟩
  have hl₁ : l₁ ≠ 0 := by intro h; have := congrArg Fin.val h; simp [l₁] at this
  obtain ⟨m₁, _, _, hH01m⟩ := hH l₁ hl₁
  refine ⟨fun s hns hsr => theorem1_minimality hnr hH01m hns hsr, ?_⟩
  intro Z Z' hZ hZ'
  have hIm0 : colSpace (topRightBlock hnr (Z 0)) = colSpace (topRightBlock hnr (Z' 0)) := by
    rw [cor5_colSpace_block_eq_inter hnr hZ hH01m.1 hH01m.2.1 hH01m.2.2.2.1,
      cor5_colSpace_block_eq_inter hnr hZ' hH01m.1 hH01m.2.1 hH01m.2.2.2.1]
  have h3 := lemma3_full_rank_decomp hnr hZ hH01m.1
  have h3' := lemma3_full_rank_decomp hnr hZ' hH01m.1
  obtain ⟨M, MInv, hMM, hMM', hBM⟩ := exists_gl_gauge_of_colSpace_eq h3.2.1 h3'.2.1 hIm0
  let Z'' : Fin p → Matrix (Fin r) (Fin r) K := fun k => rhoAction hnr MInv M (Z' k)
  have hZ'' : IsCommutingExt hnr A Z'' := rhoAction_isCommutingExt hnr hZ' hMM'
  have hB0 : topRightBlock hnr (Z 0) = topRightBlock hnr (Z'' 0) := by
    simp only [Z'', rhoAction_blocks, topRightBlock_ofBlocks, hBM, Matrix.mul_assoc, hMM,
      Matrix.mul_one]
  have hEq : Z = Z'' := by
    funext k
    by_cases hk : k = 0
    · subst hk
      exact (theorem7_triple_eq_of_topRight_eq hnr hH01m hZ hZ'' hB0).1
    · obtain ⟨m, _, _, hH0km⟩ := hH k hk
      exact (theorem7_triple_eq_of_topRight_eq hnr hH0km hZ hZ'' hB0).2.1
  have hEquiv : ExtEquiv hnr Z' Z'' := ⟨MInv, M, hMM', hMM, fun _ => rfl⟩
  rw [← hEq] at hEquiv
  exact extEquiv_symm hnr hEquiv

end Uniqueness

end PNP.Koiran24CommutingExtensionsCore
