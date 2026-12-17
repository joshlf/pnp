/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.IQSArbitraryCharNonCommRankCore
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bläser–Jindal–Pandey Second Wong Sequences, Wong Index, and Rank Bounds

This module formalizes the linear-algebraic core of Markus Bläser, Gorav Jindal, and Anurag Pandey,
*"Greedy Strikes Again: A Deterministic PTAS for Commutative Rank of Matrix Spaces"* (*CCC 2017*,
LIPIcs Vol. 79, Art. 33, pp. 33:1–33:16, `doi:10.4230/LIPIcs.CCC.2017.33`):

1. **Commutative and Non-Commutative Rank (`Definitions 1–5`, `Lemma 6` / `Lemma 22`):**
   - Defines `commRank B` and `ncRank B` over an arbitrary field `F`, reusing `MatrixSpace`,
     `InMatrixSpan`, `IsCShrunk`, and `imageSubspace` (from `DerksenMakamMatrixSemiInvariantsCore`
     and `IQSArbitraryCharNonCommRankCore`).
   - Proves `lemma6_commRank_le_ncRank` (`commRank B ≤ ncRank B`) and left–right `GL_n × GL_n`
     invariance of `commRank`.
2. **Image-Outer Second Wong Sequences, Interleaving Bridge, Pseudo-Inverses, and `GL`-Invariance
   (`Definitions 9–10, 13`, `Lemmas 11, 16, 24, 25`):**
   - Defines `blaserWongSeq B A` (`W_0 = ⊥`, `W_{k+1} = B(A⁻¹(W_k))`) and proves the exact
     interleaving identity `blaserWongSeq B A (k + 1) = imageSubspace B (wongSeq B A (k + 1))`
     connecting it to the preimage-outer sequence `IQSArbitraryCharNonCommRankCore.wongSeq`.
   - Defines `wongIndex B A`, `IsPseudoInverse A A'`, proves `exists_rank_normal_form` and
     `exists_pseudoInverse`, proves `lemma11_wongSeq_pseudoInverse` (with the explicit `A ∈ B`
     hypothesis and `i = 1` vs `i ≥ 2` split), and proves `GL_n × GL_n` covariance
     (`lemma16_wongSeq_leftRightAction`, `lemma16_wongIndex_leftRightAction`).
3. **Block Rank Bounds, Vanishing Matrix Products, and Division-Free `Lemma 19`
   (`Fact 15`, `Lemmas 17–19`):**
   - Proves `fact15_block_zero22_rank_le` (`rank [L, B; A, 0] ≤ r + min (rank A) (rank B)`).
   - Proves `lemma17_wongIndex_eq_maxZeroPrefix` relating `wongIndex (pairSpace A B) A` in rank
     normal form to the vanishing prefix of `B₂₂, B₂₁ B₁₂, B₂₁ B₁₁ B₁₂, ...`.
   - Proves `lemma18_block_rank_bound` (`k * B.rank ≤ (k + 1) * r`) via column-elimination
     induction on `B₁₂.rank` preserving the vanishing-product invariant (with the `k = 1` base
     case handled without requiring `B₁₁` to be invertible).
   - Defines the generic symbolic matrix over `FractionRing (MvPolynomial (Fin m) F)`, proves
     `commRank_le_symbolicMatrixFrac_rank`, and establishes the division-free form of `Lemma 19`
     (`w * commRank B ≤ (w + 1) * A.rank`), valid unconditionally for all `w ≥ 0`.
-/

set_option autoImplicit false

namespace PNP.BlaserJP17WongIndexAndRankBoundCore

open scoped BigOperators Matrix
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore

/-! ## Section 1: Commutative Rank, Non-Commutative Rank, and Basic Helpers -/

/-- Commutative rank of a matrix space `B = ⟨B_1, ..., B_m⟩ ⊆ F^{n × n}`: the maximum rank of any
matrix in `InMatrixSpan B`. -/
noncomputable def commRank {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) : Nat :=
  letI := Classical.decPred fun r : Nat => ∃ M : Matrix (Fin n) (Fin n) F,
    InMatrixSpan B M ∧ M.rank = r
  Finset.sup ((Finset.range (n + 1)).filter fun r => ∃ M, InMatrixSpan B M ∧ M.rank = r) id

/-- The zero matrix lies in the linear span of any matrix tuple. -/
theorem zero_inMatrixSpan {F : Type*} [Semiring F] {m n : Nat} (B : MatrixSpace F m n) :
    InMatrixSpan B 0 :=
  ⟨fun _ => 0, by simp⟩

/-- Every `n × n` matrix over a field has rank at most `n`. -/
theorem rank_le_n {F : Type*} [Field F] {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    M.rank ≤ n := by
  simpa using Matrix.rank_le_width M

/-- Every matrix in `InMatrixSpan B` has rank at most `commRank B`. -/
theorem rank_le_commRank {F : Type*} [Field F] {m n : Nat} {B : MatrixSpace F m n}
    {M : Matrix (Fin n) (Fin n) F} (hM : InMatrixSpan B M) :
    M.rank ≤ commRank B := by
  classical
  unfold commRank
  refine Finset.le_sup (f := id) ?_
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (rank_le_n M), M, hM, rfl⟩

/-- `commRank B` is attained by some matrix in `InMatrixSpan B`. -/
theorem exists_inMatrixSpan_rank_eq_commRank {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) :
    ∃ M : Matrix (Fin n) (Fin n) F, InMatrixSpan B M ∧ M.rank = commRank B := by
  classical
  let S := (Finset.range (n + 1)).filter
    fun r => ∃ M : Matrix (Fin n) (Fin n) F, InMatrixSpan B M ∧ M.rank = r
  have hne : S.Nonempty := ⟨0, by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos n, 0, zero_inMatrixSpan B, Matrix.rank_zero⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup S hne id
  obtain ⟨M, hM, hMr⟩ := (Finset.mem_filter.mp hr).2
  exact ⟨M, hM, by simpa [commRank, S, hMr] using hmax.symm⟩

/-- Upper-bound characterization of `commRank B`. -/
theorem commRank_le_iff {F : Type*} [Field F] {m n k : Nat} (B : MatrixSpace F m n) :
    commRank B ≤ k ↔ ∀ M : Matrix (Fin n) (Fin n) F, InMatrixSpan B M → M.rank ≤ k := by
  constructor
  · intro h M hM; exact (rank_le_commRank hM).trans h
  · intro h; obtain ⟨M, hM, hMr⟩ := exists_inMatrixSpan_rank_eq_commRank B
    rw [← hMr]; exact h M hM

/-- `commRank B ≤ n` for any `n × n` matrix space `B`. -/
theorem commRank_le_n {F : Type*} [Field F] {m n : Nat} (B : MatrixSpace F m n) :
    commRank B ≤ n :=
  (commRank_le_iff B).mpr fun M _ => rank_le_n M

/-- The commutative rank of a singleton matrix space `⟨A⟩` equals `A.rank`. -/
theorem commRank_singleton {F : Type*} [Field F] {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    commRank (fun _ : Fin 1 => A) = A.rank := by
  apply le_antisymm
  · rw [commRank_le_iff]; rintro M ⟨c, rfl⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    by_cases hc : c 0 = 0
    · rw [hc, zero_smul, Matrix.rank_zero]; exact Nat.zero_le _
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]
  · exact rank_le_commRank ⟨fun _ => 1, by simp⟩

/-- Membership in `InMatrixSpan` transforms equivariantly under `leftRightAction P Q`. -/
theorem inMatrixSpan_leftRightAction_iff {F : Type*} [Field F] {m n : Nat}
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsGLMat P) (hQ : IsGLMat Q)
    (B : MatrixSpace F m n) (M : Matrix (Fin n) (Fin n) F) :
    InMatrixSpan (leftRightAction P Q B) (P * M * Q) ↔ InMatrixSpan B M := by
  constructor
  · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩
    have hsum : ∑ i : Fin m, c i • leftRightAction P Q B i =
        P * (∑ i : Fin m, c i • B i) * Q := by
      simp only [leftRightAction, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum] at hc
    have hcancel := congrArg (fun X => P⁻¹ * X * Q⁻¹) hc
    have hinv : ∀ X : Matrix (Fin n) (Fin n) F, P⁻¹ * (P * X * Q) * Q⁻¹ = X := fun X => by
      calc P⁻¹ * (P * X * Q) * Q⁻¹
          = (P⁻¹ * P) * X * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
        _ = X := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
            Matrix.one_mul, Matrix.mul_one]
    rwa [hinv M, hinv _] at hcancel
  · rintro ⟨c, rfl⟩; refine ⟨c, ?_⟩
    simp only [leftRightAction, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Left–right multiplication by invertible matrices preserves `Matrix.rank`. -/
theorem rank_mul_left_right_eq {F : Type*} [Field F] {n : Nat}
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsGLMat P) (hQ : IsGLMat Q)
    (M : Matrix (Fin n) (Fin n) F) :
    (P * M * Q).rank = M.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Q (P * M) hQ,
    Matrix.rank_mul_eq_right_of_isUnit_det P M hP]

/-- `commRank` is invariant under invertible left–right action `P B Q`. -/
theorem commRank_leftRightAction {F : Type*} [Field F] {m n : Nat}
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsGLMat P) (hQ : IsGLMat Q)
    (B : MatrixSpace F m n) :
    commRank (leftRightAction P Q B) = commRank B := by
  apply le_antisymm
  · rw [commRank_le_iff]; rintro M ⟨c, rfl⟩
    have hsum : ∑ i : Fin m, c i • leftRightAction P Q B i =
        P * (∑ i : Fin m, c i • B i) * Q := by
      simp only [leftRightAction, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum, rank_mul_left_right_eq hP hQ]; exact rank_le_commRank ⟨c, rfl⟩
  · rw [commRank_le_iff]; intro M hM
    rw [← rank_mul_left_right_eq hP hQ M]
    exact rank_le_commRank ((inMatrixSpan_leftRightAction_iff hP hQ B M).mpr hM)

/-- Non-commutative rank (`Definition 5`): `n - max { c ≤ n | ∃ V, IsCShrunk B V c }`. -/
noncomputable def ncRank {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) : Nat :=
  letI := Classical.decPred fun c : Nat => ∃ V : Submodule F (Fin n → F), IsCShrunk B V c
  n - Finset.sup ((Finset.range (n + 1)).filter fun c => ∃ V, IsCShrunk B V c) id

/-- **`Lemma 6` / `Lemma 22` (`lemma6_commRank_le_ncRank`):**
For every matrix space `B ≤ F^{n × n}`, `commRank B ≤ ncRank B`. -/
theorem lemma6_commRank_le_ncRank {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) :
    commRank B ≤ ncRank B := by
  classical
  let S := (Finset.range (n + 1)).filter fun c =>
    ∃ V : Submodule F (Fin n → F), IsCShrunk B V c
  have hne : S.Nonempty := ⟨0, by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.succ_pos n, ⊥, by simp [IsCShrunk]⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup S hne id
  have hnc : ncRank B = n - c := by unfold ncRank; exact congrArg (n - ·) hmax
  rw [hnc, commRank_le_iff]; intro M hM
  obtain ⟨V, hV⟩ := (Finset.mem_filter.mp hc).2
  have h1 := rank_le_of_inMatrixSpan_subspace hM V
  unfold IsCShrunk at hV; omega

/-- Two-matrix linear space `⟨A, B⟩` represented as a `2`-tuple. -/
def pairSpace {R : Type*} {n : Nat}
    (A B : Matrix (Fin n) (Fin n) R) : MatrixSpace R 2 n :=
  fun i => if i = 0 then A else B

/-- `A` lies in `InMatrixSpan (pairSpace A B)`. -/
theorem inMatrixSpan_pairSpace_left {F : Type*} [Field F] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) F) :
    InMatrixSpan (pairSpace A B) A :=
  ⟨fun i => if i = 0 then 1 else 0, by simp [pairSpace, Fin.sum_univ_two]⟩

/-- `B` lies in `InMatrixSpan (pairSpace A B)`. -/
theorem inMatrixSpan_pairSpace_right {F : Type*} [Field F] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) F) :
    InMatrixSpan (pairSpace A B) B :=
  ⟨fun i => if i = 0 then 0 else 1, by simp [pairSpace, Fin.sum_univ_two]⟩

/-- `imageSubspace (pairSpace A B) V = A(V) ⊔ B(V)`. -/
theorem imageSubspace_pairSpace {F : Type*} [Field F] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) F) (V : Submodule F (Fin n → F)) :
    imageSubspace (pairSpace A B) V =
      Submodule.map A.mulVecLin V ⊔ Submodule.map B.mulVecLin V := by
  unfold imageSubspace
  apply le_antisymm
  · refine iSup_le fun i => ?_; fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl)

/-- `leftRightAction P Q (pairSpace A B) = pairSpace (P * A * Q) (P * B * Q)`. -/
theorem leftRightAction_pairSpace {R : Type*} [Semiring R] {n : Nat}
    (P Q A B : Matrix (Fin n) (Fin n) R) :
    leftRightAction P Q (pairSpace A B) = pairSpace (P * A * Q) (P * B * Q) := by
  funext i; fin_cases i <;> rfl

/-- Monotonicity of `imageSubspace` when every generator of `B₁` lies in `InMatrixSpan B₂`. -/
theorem imageSubspace_le_of_inMatrixSpan {F : Type*} [Field F] {m₁ m₂ n : Nat}
    {B₁ : MatrixSpace F m₁ n} {B₂ : MatrixSpace F m₂ n}
    (hsub : ∀ i : Fin m₁, InMatrixSpan B₂ (B₁ i)) (V : Submodule F (Fin n → F)) :
    imageSubspace B₁ V ≤ imageSubspace B₂ V := by
  refine iSup_le fun i => ?_
  rintro _ ⟨v, hv, rfl⟩
  exact inMatrixSpan_mulVec_mem (hsub i) V hv

/-! ## Section 2: Second Wong Sequences, Interleaving Bridge, Pseudo-Inverses, and `GL`-Invariance -/

/-- Image-outer second Wong sequence (`Definition 9`) of `(A, B)`:
`W_0 = ⊥`, `W_{k+1} = B(A⁻¹(W_k))`. -/
def blaserWongSeq {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    Nat → Submodule F (Fin n → F)
  | 0 => ⊥
  | k + 1 => imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A k))

/-- Base step `blaserWongSeq B A 0 = ⊥`. -/
@[simp]
theorem blaserWongSeq_zero {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    blaserWongSeq B A 0 = ⊥ :=
  rfl

/-- First step `blaserWongSeq B A 1 = B(ker A)`. -/
theorem blaserWongSeq_one {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    blaserWongSeq B A 1 = imageSubspace B (LinearMap.ker A.mulVecLin) :=
  rfl

/-- **Exact Interleaving Bridge to `IQSArbitraryCharNonCommRankCore.wongSeq`:**
For every `k : Nat`, `blaserWongSeq B A (k + 1) = imageSubspace B (wongSeq B A (k + 1))`. -/
theorem blaserWongSeq_succ_eq_imageSubspace_iqsWongSeq {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, blaserWongSeq B A (k + 1) = imageSubspace B (wongSeq B A (k + 1))
  | 0 => by rw [blaserWongSeq_one, wongSeq_one]
  | k + 1 => by
      change imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A (k + 1))) =
        imageSubspace B (Submodule.comap A.mulVecLin (imageSubspace B (wongSeq B A (k + 1))))
      rw [blaserWongSeq_succ_eq_imageSubspace_iqsWongSeq B A k]

/-- Single-step monotonicity `blaserWongSeq B A k ≤ blaserWongSeq B A (k + 1)`. -/
theorem blaserWongSeq_le_succ {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, blaserWongSeq B A k ≤ blaserWongSeq B A (k + 1)
  | 0 => bot_le
  | k + 1 => imageSubspace_mono B (Submodule.comap_mono (blaserWongSeq_le_succ B A k))

/-- Monotonicity of `blaserWongSeq` in its step index. -/
theorem blaserWongSeq_mono {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) {k l : Nat} (hkl : k ≤ l) :
    blaserWongSeq B A k ≤ blaserWongSeq B A l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ iht => exact iht.trans (blaserWongSeq_le_succ B A t)

/-- Monotonicity of `blaserWongSeq` under matrix-space inclusion. -/
theorem blaserWongSeq_mono_space {F : Type*} [Field F] {m₁ m₂ n : Nat}
    {B₁ : MatrixSpace F m₁ n} {B₂ : MatrixSpace F m₂ n}
    (hsub : ∀ i : Fin m₁, InMatrixSpan B₂ (B₁ i))
    (A : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, blaserWongSeq B₁ A k ≤ blaserWongSeq B₂ A k
  | 0 => le_rfl
  | k + 1 =>
      (imageSubspace_le_of_inMatrixSpan hsub _).trans
        (imageSubspace_mono B₂ (Submodule.comap_mono (blaserWongSeq_mono_space hsub A k)))

/-- Wong index (`Definition 13`): the largest `k ≤ n` with `blaserWongSeq B A k ≤ Im(A)`. -/
noncomputable def wongIndex {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) : Nat :=
  letI := Classical.decPred fun k : Nat => blaserWongSeq B A k ≤ LinearMap.range A.mulVecLin
  Finset.sup ((Finset.range (n + 1)).filter
    fun k => blaserWongSeq B A k ≤ LinearMap.range A.mulVecLin) id

/-- `wongIndex B A ≤ n`. -/
theorem wongIndex_le_n {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    wongIndex B A ≤ n := by
  classical
  unfold wongIndex
  refine Finset.sup_le fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)

/-- For `k ≤ n`, `blaserWongSeq B A k ≤ Im(A)` holds if and only if `k ≤ wongIndex B A`. -/
theorem blaserWongSeq_le_range_iff_le_wongIndex {F : Type*} [Field F] {m n k : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) (hk : k ≤ n) :
    blaserWongSeq B A k ≤ LinearMap.range A.mulVecLin ↔ k ≤ wongIndex B A := by
  classical
  let S := (Finset.range (n + 1)).filter
    fun j => blaserWongSeq B A j ≤ LinearMap.range A.mulVecLin
  have hne : S.Nonempty := ⟨0, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.succ_pos n, bot_le⟩⟩
  constructor
  · intro hle
    exact Finset.le_sup (f := id)
      (by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hk, hle⟩)
  · intro hkw
    obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup S hne id
    have hkw' : k ≤ w := by simpa [wongIndex, S, hmax] using hkw
    exact (blaserWongSeq_mono B A hkw').trans (Finset.mem_filter.mp hw).2

/-- For `k ≤ n`, `wongIndex B A < k` holds iff `¬ (blaserWongSeq B A k ≤ Im(A))`. -/
theorem wongIndex_lt_iff {F : Type*} [Field F] {m n k : Nat}
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) (hk : k ≤ n) :
    wongIndex B A < k ↔ ¬ (blaserWongSeq B A k ≤ LinearMap.range A.mulVecLin) := by
  rw [blaserWongSeq_le_range_iff_le_wongIndex B A hk, not_le]

/-- Pseudo-inverse predicate (`Definition 10`): `A'` is invertible and satisfies
`A (A' y) = y` for every `y ∈ Im(A)`. -/
def IsPseudoInverse {F : Type*} [Field F] {n : Nat}
    (A A' : Matrix (Fin n) (Fin n) F) : Prop :=
  IsGLMat A' ∧ ∀ y ∈ LinearMap.range A.mulVecLin, A.mulVec (A'.mulVec y) = y

/-- Iterated subspace image `(B A')^k (V)` used in `Lemma 11` / `Lemma 24`. -/
def iterImageSubspace {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (A' : Matrix (Fin n) (Fin n) F)
    (V : Submodule F (Fin n → F)) : Nat → Submodule F (Fin n → F)
  | 0 => V
  | k + 1 => imageSubspace B (Submodule.map A'.mulVecLin (iterImageSubspace B A' V k))

/-- **`Lemma 11` / `Lemma 24` (`lemma11_wongSeq_pseudoInverse`):**
If `A ∈ B` and `A'` is a pseudo-inverse of `A`, then for every `i ≥ 1` with `W_{i-1} ≤ Im(A)`,
`blaserWongSeq B A i = (B A')^i (ker (A * A'))`. -/
theorem lemma11_wongSeq_pseudoInverse {F : Type*} [Field F] {m n : Nat}
    {B : MatrixSpace F m n} {A A' : Matrix (Fin n) (Fin n) F}
    (hA : InMatrixSpan B A) (hA' : IsPseudoInverse A A') :
    ∀ i : Nat, 1 ≤ i → blaserWongSeq B A (i - 1) ≤ LinearMap.range A.mulVecLin →
      blaserWongSeq B A i = iterImageSubspace B A' (LinearMap.ker (A * A').mulVecLin) i := by
  have hker_eq : Submodule.map A'.mulVecLin (LinearMap.ker (A * A').mulVecLin) =
      LinearMap.ker A.mulVecLin := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [← Matrix.mulVec_mulVec] at hx
    · intro hv
      refine ⟨A'⁻¹.mulVec v, ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv A' hA'.1, Matrix.mul_one]
        exact hv
      · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A' hA'.1, Matrix.one_mulVec]
  intro i
  induction i with
  | zero => intro h0; omega
  | succ k ih =>
      intro _ hsub
      cases k with
      | zero =>
          change imageSubspace B (LinearMap.ker A.mulVecLin) =
            imageSubspace B (Submodule.map A'.mulVecLin (LinearMap.ker (A * A').mulVecLin))
          rw [hker_eq]
      | succ t =>
          have hih := ih (Nat.succ_pos t) ((blaserWongSeq_le_succ B A t).trans hsub)
          change imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A (t + 1))) =
            imageSubspace B (Submodule.map A'.mulVecLin
              (iterImageSubspace B A' (LinearMap.ker (A * A').mulVecLin) (t + 1)))
          rw [← hih]
          apply le_antisymm
          · have hcomap : Submodule.comap A.mulVecLin (blaserWongSeq B A (t + 1)) ≤
                Submodule.map A'.mulVecLin (blaserWongSeq B A (t + 1)) ⊔
                  LinearMap.ker A.mulVecLin := by
              intro x hx
              have hAA' : A.mulVec (A'.mulVec (A.mulVec x)) = A.mulVec x := hA'.2 _ (hsub hx)
              have hker : x - A'.mulVec (A.mulVec x) ∈ LinearMap.ker A.mulVecLin := by
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hAA', sub_self]
              have hde : x = A'.mulVec (A.mulVec x) + (x - A'.mulVec (A.mulVec x)) := by abel
              rw [hde]; exact Submodule.add_mem_sup ⟨A.mulVec x, hx, rfl⟩ hker
            have h1 : imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A (t + 1))) ≤
                imageSubspace B (Submodule.map A'.mulVecLin (blaserWongSeq B A (t + 1))) ⊔
                  blaserWongSeq B A 1 := by
              calc
                imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A (t + 1)))
                    ≤ imageSubspace B (Submodule.map A'.mulVecLin (blaserWongSeq B A (t + 1)) ⊔
                        LinearMap.ker A.mulVecLin) := imageSubspace_mono B hcomap
                _ = imageSubspace B (Submodule.map A'.mulVecLin (blaserWongSeq B A (t + 1))) ⊔
                      blaserWongSeq B A 1 := by
                      unfold blaserWongSeq imageSubspace
                      simp only [Submodule.map_sup, iSup_sup_eq]; rfl
            have hW_le : blaserWongSeq B A (t + 1) ≤
                imageSubspace B (Submodule.map A'.mulVecLin (blaserWongSeq B A (t + 1))) := by
              intro y hy; rw [← hA'.2 y (hsub hy)]
              exact inMatrixSpan_mulVec_mem hA _ ⟨y, hy, rfl⟩
            exact h1.trans (sup_le le_rfl ((blaserWongSeq_mono B A (Nat.succ_pos t)).trans hW_le))
          · refine imageSubspace_mono B ?_
            rintro _ ⟨y, hy, rfl⟩
            show A.mulVec (A'.mulVec y) ∈ blaserWongSeq B A (t + 1)
            rw [hA'.2 y (hsub hy)]; exact hy

/-- **`Lemma 16` / `Lemma 25` (`lemma16_wongSeq_leftRightAction`):**
Under invertible `P, Q`, the second Wong sequence of `(P A Q, P B Q)` is `k ↦ P (W_k)`. -/
theorem lemma16_wongSeq_leftRightAction {F : Type*} [Field F] {m n : Nat}
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsGLMat P) (hQ : IsGLMat Q)
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, blaserWongSeq (leftRightAction P Q B) (P * A * Q) k =
      Submodule.map P.mulVecLin (blaserWongSeq B A k)
  | 0 => by simp
  | k + 1 => by
      change imageSubspace (leftRightAction P Q B)
          (Submodule.comap (P * A * Q).mulVecLin
            (blaserWongSeq (leftRightAction P Q B) (P * A * Q) k)) =
        Submodule.map P.mulVecLin
          (imageSubspace B (Submodule.comap A.mulVecLin (blaserWongSeq B A k)))
      rw [lemma16_wongSeq_leftRightAction hP hQ B A k]
      have hcomap : Submodule.comap (P * A * Q).mulVecLin
            (Submodule.map P.mulVecLin (blaserWongSeq B A k)) =
          Submodule.map Q⁻¹.mulVecLin (Submodule.comap A.mulVecLin (blaserWongSeq B A k)) := by
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨w, hw, hPw⟩
          refine ⟨Q.mulVec x, ?_, ?_⟩
          · have hinj := congrArg (fun v => P⁻¹.mulVec v) hPw
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec,
              Matrix.mulVec_mulVec, ← Matrix.mul_assoc P⁻¹ (P * A) Q, ← Matrix.mul_assoc P⁻¹ P A,
              Matrix.nonsing_inv_mul P hP, Matrix.one_mul, ← Matrix.mulVec_mulVec] at hinj
            exact hinj.symm ▸ hw
          · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
        · rintro ⟨u, hu, rfl⟩
          refine ⟨A.mulVec u, hu, ?_⟩
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
      rw [hcomap]
      ext y
      simp only [Submodule.mem_map, mem_imageSubspace_iff, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩
        choose v hv hvu using hu
        refine ⟨∑ i : Fin m, (B i).mulVec (v i), ⟨v, hv, rfl⟩, ?_⟩
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hvu i, leftRightAction]
        calc P.mulVec ((B i).mulVec (v i))
            = (P * B i).mulVec (v i) := Matrix.mulVec_mulVec _ _ _
          _ = (P * B i * Q * Q⁻¹).mulVec (v i) := by
                rw [Matrix.mul_assoc (P * B i), Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
          _ = (P * B i * Q).mulVec (Q⁻¹.mulVec (v i)) := (Matrix.mulVec_mulVec _ _ _).symm
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨fun i => Q⁻¹.mulVec (v i), fun i => ⟨v i, hv i, rfl⟩, ?_⟩
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [leftRightAction]
        calc P.mulVec ((B i).mulVec (v i))
            = (P * B i).mulVec (v i) := Matrix.mulVec_mulVec _ _ _
          _ = (P * B i * Q * Q⁻¹).mulVec (v i) := by
                rw [Matrix.mul_assoc (P * B i), Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
          _ = (P * B i * Q).mulVec (Q⁻¹.mulVec (v i)) := (Matrix.mulVec_mulVec _ _ _).symm

/-- `wongIndex` is invariant under invertible left–right action `(P A Q, P B Q)`. -/
theorem lemma16_wongIndex_leftRightAction {F : Type*} [Field F] {m n : Nat}
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsGLMat P) (hQ : IsGLMat Q)
    (B : MatrixSpace F m n) (A : Matrix (Fin n) (Fin n) F) :
    wongIndex (leftRightAction P Q B) (P * A * Q) = wongIndex B A := by
  have hrange : LinearMap.range (P * A * Q).mulVecLin =
      Submodule.map P.mulVecLin (LinearMap.range A.mulVecLin) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨A.mulVec (Q.mulVec x), ⟨Q.mulVec x, rfl⟩, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨Q⁻¹.mulVec x, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * A) Q Q⁻¹, Matrix.mul_nonsing_inv Q hQ,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hinjP : Function.Injective P.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
  have hiff : ∀ k ≤ n,
      blaserWongSeq (leftRightAction P Q B) (P * A * Q) k ≤ LinearMap.range (P * A * Q).mulVecLin ↔
        blaserWongSeq B A k ≤ LinearMap.range A.mulVecLin := fun k _ => by
    rw [lemma16_wongSeq_leftRightAction hP hQ B A k, hrange,
      Submodule.map_le_map_iff_of_injective hinjP]
  apply le_antisymm
  · rw [← blaserWongSeq_le_range_iff_le_wongIndex B A (wongIndex_le_n _ _)]
    exact (hiff _ (wongIndex_le_n _ _)).mp
      ((blaserWongSeq_le_range_iff_le_wongIndex _ _ (wongIndex_le_n _ _)).mpr le_rfl)
  · rw [← blaserWongSeq_le_range_iff_le_wongIndex _ _ (wongIndex_le_n _ _)]
    exact (hiff _ (wongIndex_le_n _ _)).mpr
      ((blaserWongSeq_le_range_iff_le_wongIndex B A (wongIndex_le_n _ _)).mpr le_rfl)

/-- Canonical index equivalence `Fin r ⊕ Fin (n - r) ≃ Fin n` for `r ≤ n`. -/
def rankEquiv {r n : Nat} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))

/-- Canonical block rank-`r` normal form `fromBlocks I_r 0 0 0` on `Fin r ⊕ Fin s`. -/
def diagRankBlock (r s : Nat) (F : Type*) [Zero F] [One F] :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F :=
  Matrix.fromBlocks 1 0 0 0

private theorem isGLMat_toMatrix'_of_equiv {F : Type*} [Field F] {n : Nat}
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    IsGLMat (LinearMap.toMatrix' e.toLinearMap) := by
  show IsUnit (LinearMap.toMatrix' e.toLinearMap).det
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, by
    rw [← LinearMap.toMatrix'_mul]
    have h1 : e.toLinearMap * e.symm.toLinearMap = 1 := LinearMap.ext fun x => e.apply_symm_apply x
    rw [h1, LinearMap.toMatrix'_one], by
    rw [← LinearMap.toMatrix'_mul]
    have h2 : e.symm.toLinearMap * e.toLinearMap = 1 := LinearMap.ext fun x => e.symm_apply_apply x
    rw [h2, LinearMap.toMatrix'_one]⟩, rfl⟩

/-- **Rank Normal Form (`exists_rank_normal_form`):**
Every `n × n` matrix `A` over a field `F` with `r = A.rank` admits invertible matrices `P, Q`
such that `P * A * Q = Matrix.reindex (rankEquiv hr) (rankEquiv hr) (diagRankBlock r (n - r) F)`. -/
theorem exists_rank_normal_form {F : Type*} [Field F] {n : Nat}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ P Q : Matrix (Fin n) (Fin n) F, IsGLMat P ∧ IsGLMat Q ∧
      P * A * Q = Matrix.reindex (rankEquiv (rank_le_n A)) (rankEquiv (rank_le_n A))
        (diagRankBlock A.rank (n - A.rank) F) := by
  classical
  let r := A.rank
  let s := n - r
  have hr : r ≤ n := rank_le_n A
  let e := rankEquiv hr
  let K := LinearMap.ker A.mulVecLin
  let R := LinearMap.range A.mulVecLin
  obtain ⟨U, hUK⟩ := Submodule.exists_isCompl K
  obtain ⟨V, hRV⟩ := Submodule.exists_isCompl R
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hRdim : Module.finrank F R = r := rfl
  have hKeq : Module.finrank F K = Module.finrank F A.mulVecLin.ker := rfl
  have hReq : Module.finrank F R = Module.finrank F A.mulVecLin.range := rfl
  have hKdim : Module.finrank F K = s := by omega
  have hUsum := Submodule.finrank_add_eq_of_isCompl hUK
  rw [Module.finrank_pi, Fintype.card_fin] at hUsum
  have hUdim : Module.finrank F U = r := by omega
  have hVsum := Submodule.finrank_add_eq_of_isCompl hRV
  rw [Module.finrank_pi, Fintype.card_fin] at hVsum
  have hVdim : Module.finrank F V = s := by omega
  let eU : (Fin r → F) ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ (by simp [hUdim])
  let eK : (Fin s → F) ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ (by simp [hKdim])
  let eV : (Fin s → F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ (by simp [hVdim])
  let fUR : U →ₗ[F] R :=
    { toFun := fun u => ⟨A.mulVec u.1, ⟨u.1, rfl⟩⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hfUR_bij : Function.Bijective fUR := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
      have huK : u.1 ∈ K := by rw [LinearMap.mem_ker] at hu ⊢; exact congrArg Subtype.val hu
      have huBot : u.1 ∈ K ⊓ U := ⟨huK, u.2⟩
      rw [hUK.inf_eq_bot, Submodule.mem_bot] at huBot
      exact Subtype.ext huBot
    · rintro ⟨y, ⟨x, rfl⟩⟩
      have hx : x ∈ K ⊔ U := by rw [hUK.sup_eq_top]; trivial
      obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change A.mulVec u = A.mulVec (k + u)
      have hk0 : A.mulVec k = 0 := hk
      rw [Matrix.mulVec_add, hk0, zero_add]
  let eqUR : U ≃ₗ[F] R := LinearEquiv.ofBijective fUR hfUR_bij
  let eqSum := LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) F F
  let Q_lin : (Fin r ⊕ Fin s → F) ≃ₗ[F] (Fin n → F) :=
    eqSum.trans ((LinearEquiv.prodCongr eU eK).trans
      ((LinearEquiv.prodComm F U K).trans (Submodule.prodEquivOfIsCompl K U hUK)))
  let Pinv_lin : (Fin r ⊕ Fin s → F) ≃ₗ[F] (Fin n → F) :=
    eqSum.trans ((LinearEquiv.prodCongr (eU.trans eqUR) eV).trans
      (Submodule.prodEquivOfIsCompl R V hRV))
  let eVec : (Fin n → F) ≃ₗ[F] (Fin r ⊕ Fin s → F) := LinearEquiv.funCongrLeft F F e
  let Q_end : (Fin n → F) ≃ₗ[F] (Fin n → F) := eVec.trans Q_lin
  let P_end : (Fin n → F) ≃ₗ[F] (Fin n → F) := Pinv_lin.symm.trans eVec.symm
  let P := LinearMap.toMatrix' P_end.toLinearMap
  let Q := LinearMap.toMatrix' Q_end.toLinearMap
  refine ⟨P, Q, isGLMat_toMatrix'_of_equiv P_end, isGLMat_toMatrix'_of_equiv Q_end, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v; funext i
  have h1 : (P * A * Q).mulVec v = P_end (A.mulVec (Q_end v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPapp : ∀ u, P.mulVec u = P_end u := fun u => by
      dsimp only [P]; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    have hQapp : ∀ u, Q.mulVec u = Q_end u := fun u => by
      dsimp only [Q]; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [hQapp, hPapp]
  have hAQ : A.mulVec (Q_end v) = Pinv_lin (fun p => match p with
      | Sum.inl x => v (e (Sum.inl x))
      | Sum.inr _ => 0) := by
    have hQapp : Q_end v = (eU (fun x => v (e (Sum.inl x)))).1 +
        (eK (fun y => v (e (Sum.inr y)))).1 := by
      simp [Q_end, Q_lin, eqSum, eVec]
      rfl
    rw [hQapp, Matrix.mulVec_add]
    have hK0 : A.mulVec (eK (fun y => v (e (Sum.inr y)))).1 = 0 := (eK _).2
    rw [hK0, add_zero]
    have hzeroV : eV 0 = 0 := map_zero eV
    change (eqUR (eU (fun x => v (e (Sum.inl x))))).1 =
      (eqUR (eU (fun x => v (e (Sum.inl x))))).1 + (eV 0).1
    rw [hzeroV]; simp
  have hL : ((P * A * Q).mulVec v) i =
      (match e.symm i with | Sum.inl x => v (e (Sum.inl x)) | Sum.inr _ => 0) := by
    rw [h1, hAQ]
    simp only [P_end, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, eVec,
      LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    cases e.symm i <;> rfl
  have hR : ((Matrix.reindex e e (diagRankBlock r s F)).mulVec v) i =
      (match e.symm i with | Sum.inl x => v (e (Sum.inl x)) | Sum.inr _ => 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, diagRankBlock]
    rw [← Equiv.sum_comp e]; simp only [Equiv.symm_apply_apply]
    cases e.symm i with
    | inl a => simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.one_apply]
    | inr b => simp [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  change ((P * A * Q).mulVec v) i = ((Matrix.reindex e e (diagRankBlock r s F)).mulVec v) i
  exact hL.trans hR.symm

/-- Every matrix `A : Matrix (Fin n) (Fin n) F` admits a pseudo-inverse `A'`. -/
theorem exists_pseudoInverse {F : Type*} [Field F] {n : Nat}
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ A' : Matrix (Fin n) (Fin n) F, IsPseudoInverse A A' := by
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_rank_normal_form A
  refine ⟨Q * P, ?_, ?_⟩
  · show IsUnit (Q * P).det; rw [Matrix.det_mul]; exact hQ.mul hP
  · rintro _ ⟨x, rfl⟩
    have hD2 : diagRankBlock A.rank (n - A.rank) F * diagRankBlock A.rank (n - A.rank) F =
        diagRankBlock A.rank (n - A.rank) F := by
      simp [diagRankBlock, Matrix.fromBlocks_multiply]
    have hPAQ2 : (P * A * Q) * (P * A * Q) = P * A * Q := by
      rw [hPAQ]
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (rankEquiv (rank_le_n A))]
      simp only [Equiv.symm_apply_apply, ← Matrix.mul_apply, hD2]
    have hA : A * (Q * P) * A = A := by
      have hmul := congrArg (fun M => P⁻¹ * M * Q⁻¹) hPAQ2
      have hL : P⁻¹ * ((P * A * Q) * (P * A * Q)) * Q⁻¹ = A * (Q * P) * A := by
        calc P⁻¹ * ((P * A * Q) * (P * A * Q)) * Q⁻¹
            = (P⁻¹ * P) * (A * (Q * P) * A) * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
          _ = A * (Q * P) * A := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
              Matrix.one_mul, Matrix.mul_one]
      have hR : P⁻¹ * (P * A * Q) * Q⁻¹ = A := by
        calc P⁻¹ * (P * A * Q) * Q⁻¹ = (P⁻¹ * P) * A * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
          _ = A := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
              Matrix.one_mul, Matrix.mul_one]
      rw [hL, hR] at hmul; exact hmul
    have hvec := congrArg (fun M => M.mulVec x) hA
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hvec

/-! ## Section 3: `Fact 15`, `Lemma 17`, `Lemma 18`, Symbolic Matrices, and Division-Free `Lemma 19` -/

/-- **`Fact 15` (`fact15_block_zero22_rank_le`):**
A block matrix `[L, B; A, 0]` with `r` top rows and `r` left columns satisfies
`rank [L, B; A, 0] ≤ r + min A.rank B.rank`. -/
theorem fact15_block_zero22_rank_le {F : Type*} [Field F] {r s : Nat}
    (L : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin r) (Fin s) F)
    (A : Matrix (Fin s) (Fin r) F) :
    (Matrix.fromBlocks L B A 0).rank ≤ r + min A.rank B.rank := by
  have htop_le : ∀ (X : Matrix (Fin r) (Fin r) F) (Y : Matrix (Fin r) (Fin s) F),
      (Matrix.fromBlocks X Y (0 : Matrix (Fin s) (Fin r) F) 0).rank ≤ r := fun X Y => by
    let emb : (Fin r → F) →ₗ[F] (Fin r ⊕ Fin s → F) :=
      { toFun := fun u => Sum.elim u 0
        map_add' := fun _ _ => by funext p; cases p <;> simp
        map_smul' := fun _ _ => by funext p; cases p <;> simp }
    let M := Matrix.fromBlocks X Y (0 : Matrix (Fin s) (Fin r) F) 0
    have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range emb := by
      rintro _ ⟨w, rfl⟩
      refine ⟨fun i => (M.mulVec w) (Sum.inl i), ?_⟩
      funext p; cases p with
      | inl _ => rfl
      | inr _ => simp [emb, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    calc M.rank ≤ Module.finrank F (LinearMap.range emb) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank F (Fin r → F) := LinearMap.finrank_range_le emb
      _ = r := by simp
  have hbot_le : ∀ (Z : Matrix (Fin s) (Fin r) F),
      (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) (0 : Matrix (Fin r) (Fin s) F) Z
        (0 : Matrix (Fin s) (Fin s) F)).rank ≤ Z.rank := fun Z => by
    let emb : (Fin s → F) →ₗ[F] (Fin r ⊕ Fin s → F) :=
      { toFun := fun u => Sum.elim 0 u
        map_add' := fun _ _ => by funext p; cases p <;> simp
        map_smul' := fun _ _ => by funext p; cases p <;> simp }
    let M := Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) (0 : Matrix (Fin r) (Fin s) F) Z
      (0 : Matrix (Fin s) (Fin s) F)
    have hsub : LinearMap.range M.mulVecLin ≤ Submodule.map emb (LinearMap.range Z.mulVecLin) := by
      rintro _ ⟨w, rfl⟩
      refine ⟨Z.mulVec (fun i => w (Sum.inl i)), ⟨fun i => w (Sum.inl i), rfl⟩, ?_⟩
      funext p; cases p with
      | inl _ => simp [emb, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
      | inr _ => simp [emb, M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  have hadd : ∀ (X Y : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F), (X + Y).rank ≤ X.rank + Y.rank :=
    fun X Y => by
      have hsub : LinearMap.range (X + Y).mulVecLin ≤
          LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
        rintro _ ⟨w, rfl⟩
        rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
        exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range X.mulVecLin)
        (LinearMap.range Y.mulVecLin)
      have hmono := Submodule.finrank_mono hsub
      change Module.finrank F (LinearMap.range (X + Y).mulVecLin) ≤
        Module.finrank F (LinearMap.range X.mulVecLin) +
          Module.finrank F (LinearMap.range Y.mulVecLin)
      omega
  have h1 : (Matrix.fromBlocks L B A 0).rank ≤ r + A.rank := by
    have hde : Matrix.fromBlocks L B A (0 : Matrix (Fin s) (Fin s) F) =
        Matrix.fromBlocks L B 0 0 + Matrix.fromBlocks 0 0 A 0 := by
      rw [Matrix.fromBlocks_add]; simp
    rw [hde]; exact (hadd _ _).trans (Nat.add_le_add (htop_le L B) (hbot_le A))
  have h2 : (Matrix.fromBlocks L B A 0).rank ≤ r + B.rank := by
    rw [← Matrix.rank_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    have hde : Matrix.fromBlocks Lᵀ Aᵀ Bᵀ (0 : Matrix (Fin s) (Fin s) F) =
        Matrix.fromBlocks Lᵀ Aᵀ 0 0 + Matrix.fromBlocks 0 0 Bᵀ 0 := by
      rw [Matrix.fromBlocks_add]; simp
    rw [hde, ← Matrix.rank_transpose B]
    exact (hadd _ _).trans (Nat.add_le_add (htop_le Lᵀ Aᵀ) (hbot_le Bᵀ))
  exact (le_min h1 h2).trans (by omega)

/-- Vanishing-product sequence `D_0 = B₂₂`, `D_{k+1} = B₂₁ * B₁₁^k * B₁₂` of a block matrix `B`. -/
def blockProd {R : Type*} [Semiring R] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) : Nat → Matrix (Fin s) (Fin s) R
  | 0 => B.toBlocks₂₂
  | k + 1 => B.toBlocks₂₁ * (B.toBlocks₁₁ ^ k) * B.toBlocks₁₂

/-- Maximum `ℓ ≤ cap` such that `blockProd B j = 0` for all `j < ℓ`. -/
noncomputable def maxZeroPrefix {R : Type*} [Semiring R] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) (cap : Nat) : Nat :=
  open Classical in
  Finset.sup ((Finset.range (cap + 1)).filter fun ℓ => ∀ j < ℓ, blockProd B j = 0) id

/-- `∀ j < k, blockProd B j = 0` iff `k ≤ maxZeroPrefix B cap` (for `k ≤ cap`). -/
theorem forall_blockProd_zero_iff_le_maxZeroPrefix {R : Type*} [Semiring R] {r s cap k : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) (hk : k ≤ cap) :
    (∀ j < k, blockProd B j = 0) ↔ k ≤ maxZeroPrefix B cap := by
  classical
  unfold maxZeroPrefix
  let S := (Finset.range (cap + 1)).filter fun ℓ => ∀ j < ℓ, blockProd B j = 0
  have hne : S.Nonempty := ⟨0, by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.succ_pos _, fun _ h => by omega⟩⟩
  constructor
  · intro h
    refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hk, h⟩
  · intro hle j hj
    obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup S hne id
    have hkw : k ≤ w := by simpa [S, hmax] using hle
    exact (Finset.mem_filter.mp hw).2 j (lt_of_lt_of_le hj hkw)

/-- `maxZeroPrefix B cap ≤ cap`. -/
theorem maxZeroPrefix_le_cap {R : Type*} [Semiring R] {r s cap : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R) :
    maxZeroPrefix B cap ≤ cap := by
  classical
  unfold maxZeroPrefix
  refine Finset.sup_le fun ℓ hℓ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hℓ).1)

private def inlVecLin {F : Type*} [Field F] {r n : Nat} (hr : r ≤ n) :
    (Fin r → F) →ₗ[F] (Fin n → F) where
  toFun x i := match (rankEquiv hr).symm i with | Sum.inl a => x a | Sum.inr _ => 0
  map_add' _ _ := by funext i; cases h : (rankEquiv hr).symm i <;> simp [h]
  map_smul' _ _ := by funext i; cases h : (rankEquiv hr).symm i <;> simp [h]

private def krylovTopSubspace {F : Type*} [Field F] {r n : Nat} (hr : r ≤ n)
    (B' : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) F) (k : Nat) :
    Submodule F (Fin n → F) :=
  ⨆ (j : Fin k), LinearMap.range
    ((inlVecLin hr).comp (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVecLin)

private theorem block_mulVec_reindex {F : Type*} [Field F] {r n : Nat} (hr : r ≤ n)
    (M : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) F)
    (v : Fin n → F) (p : Fin r ⊕ Fin (n - r)) :
    ((Matrix.reindex (rankEquiv hr) (rankEquiv hr) M).mulVec v) (rankEquiv hr p) =
      match p with
      | Sum.inl a =>
          (M.toBlocks₁₁.mulVec (fun i => v (rankEquiv hr (Sum.inl i)))) a +
            (M.toBlocks₁₂.mulVec (fun j => v (rankEquiv hr (Sum.inr j)))) a
      | Sum.inr b =>
          (M.toBlocks₂₁.mulVec (fun i => v (rankEquiv hr (Sum.inl i)))) b +
            (M.toBlocks₂₂.mulVec (fun j => v (rankEquiv hr (Sum.inr j)))) b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (rankEquiv hr)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  cases p <;> rfl

/-- **`Lemma 17` (`lemma17_wongSeq_le_range_iff`):**
For `A = reindex (diagRankBlock r (n - r))` and `B = reindex B'`, the `k`-th Wong subspace lies in
`Im(A)` iff the first `k` block products `D_0, ..., D_{k-1}` of `B'` vanish. -/
theorem lemma17_wongSeq_le_range_iff {F : Type*} [Field F] {r n : Nat} (hr : r ≤ n)
    (B' : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) F) :
    let e := rankEquiv hr
    let A := Matrix.reindex e e (diagRankBlock r (n - r) F)
    let B := Matrix.reindex e e B'
    ∀ k : Nat, (blaserWongSeq (pairSpace A B) A k ≤ LinearMap.range A.mulVecLin ↔
      ∀ j < k, blockProd B' j = 0) := by
  intro e A B
  have hA_apply : ∀ w : Fin n → F, A.mulVec w = inlVecLin hr (fun a => w (e (Sum.inl a))) := by
    intro w; funext i; rw [← e.apply_symm_apply i]
    have h := block_mulVec_reindex hr (diagRankBlock r (n - r) F) w (e.symm i)
    cases hp : e.symm i <;> simpa [A, diagRankBlock, inlVecLin, e, hp] using h
  have hrangeA : ∀ v : Fin n → F,
      v ∈ LinearMap.range A.mulVecLin ↔ ∀ b : Fin (n - r), v (e (Sum.inr b)) = 0 := by
    intro v; constructor
    · rintro ⟨w, rfl⟩ b; simp [hA_apply, inlVecLin, e]
    · intro hv; refine ⟨v, ?_⟩; funext i; rw [Matrix.mulVecLin_apply, hA_apply, ← e.apply_symm_apply i]
      cases e.symm i with
      | inl a => simp [inlVecLin, e]
      | inr b => simp [inlVecLin, e, hv b]
  have hkrylov : ∀ k : Nat, (∀ j < k, blockProd B' j = 0) →
      blaserWongSeq (pairSpace A B) A k = krylovTopSubspace hr B' k := by
    intro k; induction k with
    | zero => intro _; simp [krylovTopSubspace]
    | succ t iht =>
        intro hzero
        have ht := iht fun j hj => hzero j (Nat.lt_succ_of_lt hj)
        have hB22 : B'.toBlocks₂₂ = 0 := hzero 0 (Nat.succ_pos t)
        have hB21_top : ∀ v ∈ krylovTopSubspace hr B' t,
            B'.toBlocks₂₁.mulVec (fun a => v (e (Sum.inl a))) = 0 := by
          intro v hv
          refine Submodule.iSup_induction
            (motive := fun x => B'.toBlocks₂₁.mulVec (fun a => x (e (Sum.inl a))) = 0)
            (p := fun j : Fin t => LinearMap.range
              ((inlVecLin hr).comp (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVecLin))
            hv (fun j x hx => ?_) (by change B'.toBlocks₂₁.mulVec 0 = 0; exact Matrix.mulVec_zero _)
            (fun x y hx hy => by
              change B'.toBlocks₂₁.mulVec ((fun a => x (e (Sum.inl a))) +
                (fun a => y (e (Sum.inl a)))) = 0
              rw [Matrix.mulVec_add, hx, hy, add_zero])
          obtain ⟨y, rfl⟩ := hx
          dsimp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
          have hfun : (fun a => ((inlVecLin hr) ((B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVec y))
              (e (Sum.inl a))) = (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVec y := by
            funext a; simp [inlVecLin, e]
          rw [hfun, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          have hj0 : blockProd B' (j.val + 1) = 0 := hzero (j.val + 1) (Nat.succ_lt_succ j.isLt)
          change (blockProd B' (j.val + 1)).mulVec y = 0; rw [hj0, Matrix.zero_mulVec]
        change imageSubspace (pairSpace A B)
            (Submodule.comap A.mulVecLin (blaserWongSeq (pairSpace A B) A t)) =
          krylovTopSubspace hr B' (t + 1)
        rw [ht, imageSubspace_pairSpace]
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rintro _ ⟨w, hw, rfl⟩
            have hmono : krylovTopSubspace hr B' t ≤ krylovTopSubspace hr B' (t + 1) :=
              iSup_le fun j => le_iSup_of_le (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (t + 1)) le_rfl
            exact hmono hw
          · rintro _ ⟨w, hw, rfl⟩
            have hw_inl : inlVecLin hr (fun a => w (e (Sum.inl a))) ∈ krylovTopSubspace hr B' t := by
              simpa [hA_apply] using hw
            have hbot : ∀ b : Fin (n - r), (B.mulVec w) (e (Sum.inr b)) = 0 := by
              intro b
              have h := block_mulVec_reindex hr B' w (Sum.inr b)
              dsimp only at h
              rw [h, hB22, Matrix.zero_mulVec, Pi.zero_apply, add_zero]
              have h0 := hB21_top _ hw_inl
              have hfun : (fun a => inlVecLin hr (fun c => w (e (Sum.inl c))) (e (Sum.inl a))) =
                  (fun a => w (e (Sum.inl a))) := by funext a; simp [inlVecLin, e]
              rw [hfun] at h0; exact congrFun h0 b
            have hBw : B.mulVec w =
                inlVecLin hr (B'.toBlocks₁₁.mulVec (fun c => w (e (Sum.inl c)))) +
                inlVecLin hr (B'.toBlocks₁₂.mulVec (fun d => w (e (Sum.inr d)))) := by
              funext i; rw [← e.apply_symm_apply i]
              cases hp : e.symm i with
              | inl a => simpa [B, inlVecLin, e, hp] using block_mulVec_reindex hr B' w (Sum.inl a)
              | inr b => simp [inlVecLin, e, hbot b]
            rw [Matrix.mulVecLin_apply, hBw]
            refine Submodule.add_mem _ ?_ (Submodule.mem_iSup_of_mem ⟨0, Nat.succ_pos t⟩
              ⟨fun d => w (e (Sum.inr d)), by simp⟩)
            let shift : (Fin n → F) →ₗ[F] (Fin n → F) :=
              { toFun := fun u => inlVecLin hr (B'.toBlocks₁₁.mulVec (fun c => u (e (Sum.inl c))))
                map_add' := fun u1 u2 => by
                  change inlVecLin hr (B'.toBlocks₁₁.mulVec
                    ((fun c => u1 (e (Sum.inl c))) + (fun c => u2 (e (Sum.inl c))))) = _
                  rw [Matrix.mulVec_add, map_add]
                map_smul' := fun c u => by
                  change inlVecLin hr (B'.toBlocks₁₁.mulVec (c • fun a => u (e (Sum.inl a)))) = _
                  rw [Matrix.mulVec_smul, map_smul]; rfl }
            have hshift_eq : inlVecLin hr (B'.toBlocks₁₁.mulVec (fun c => w (e (Sum.inl c)))) =
                shift (inlVecLin hr (fun c => w (e (Sum.inl c)))) := by
              simp [shift, inlVecLin, e]
            rw [hshift_eq]
            refine Submodule.iSup_induction
              (motive := fun x => shift x ∈ krylovTopSubspace hr B' (t + 1))
              (p := fun j : Fin t => LinearMap.range
                ((inlVecLin hr).comp (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVecLin))
              hw_inl (fun j x hx => ?_) (by simp)
              (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
            obtain ⟨y, rfl⟩ := hx
            refine Submodule.mem_iSup_of_mem ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨y, ?_⟩
            have hpow : B'.toBlocks₁₁ ^ (j.val + 1) * B'.toBlocks₁₂ =
                B'.toBlocks₁₁ * (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂) := by
              rw [pow_succ', Matrix.mul_assoc]
            simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, shift, LinearMap.coe_mk,
              AddHom.coe_mk, hpow, ← Matrix.mulVec_mulVec]
            congr 1; funext a; simp [inlVecLin, e]
        · refine iSup_le fun j => ?_; rintro _ ⟨y, rfl⟩
          cases hj : j.val with
          | zero =>
              let w : Fin n → F := fun i => match e.symm i with | Sum.inl _ => 0 | Sum.inr d => y d
              have hw : w ∈ Submodule.comap A.mulVecLin (krylovTopSubspace hr B' t) := by
                rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hA_apply]
                have h0 : (fun a => w (e (Sum.inl a))) = 0 := by funext a; simp [w, e]
                rw [h0, map_zero]; exact Submodule.zero_mem _
              refine Submodule.mem_sup_right ⟨w, hw, ?_⟩
              funext i; rw [← e.apply_symm_apply i]
              have h := block_mulVec_reindex hr B' w (e.symm i)
              have hw1 : (fun c => w (e (Sum.inl c))) = 0 := by funext c; simp [w, e]
              have hw2 : (fun d => w (e (Sum.inr d))) = y := by funext d; simp [w, e]
              cases hp : e.symm i with
              | inl a => simpa [B, inlVecLin, e, hp, hw1, hw2, hj] using h
              | inr b => simpa [B, inlVecLin, e, hp, hw1, hB22] using h
          | succ u =>
              have hu : u < t := by omega
              let w := inlVecLin hr ((B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y)
              have hw : w ∈ Submodule.comap A.mulVecLin (krylovTopSubspace hr B' t) := by
                rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hA_apply]
                have hsame : inlVecLin hr (fun a => w (e (Sum.inl a))) = w := by
                  funext i; cases e.symm i <;> simp [w, inlVecLin, e]
                rw [hsame]; exact Submodule.mem_iSup_of_mem ⟨u, hu⟩ ⟨y, rfl⟩
              refine Submodule.mem_sup_right ⟨w, hw, ?_⟩
              funext i; rw [← e.apply_symm_apply i]
              have h := block_mulVec_reindex hr B' w (e.symm i)
              have hw1 : (fun c => w (e (Sum.inl c))) =
                  (B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y := by funext c; simp [w, inlVecLin, e]
              have hw2 : (fun d => w (e (Sum.inr d))) = 0 := by funext d; simp [w, inlVecLin, e]
              cases hp : e.symm i with
              | inl a =>
                  have hpow : B'.toBlocks₁₁ ^ (u + 1) * B'.toBlocks₁₂ =
                      B'.toBlocks₁₁ * (B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂) := by
                    rw [pow_succ', Matrix.mul_assoc]
                  simpa [B, inlVecLin, e, hp, hw1, hw2, hj, hpow, Matrix.mulVec_mulVec] using h
              | inr b =>
                  have hmul0 : (B'.toBlocks₂₁.mulVec
                      ((B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y)) b = 0 := by
                    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
                    change ((blockProd B' (u + 1)).mulVec y) b = 0
                    rw [hzero (u + 1) (Nat.succ_lt_succ hu), Matrix.zero_mulVec]; rfl
                  simpa [B, inlVecLin, e, hp, hw1, hw2, hmul0] using h
  intro k; induction k with
  | zero => simp
  | succ t iht =>
      constructor
      · intro hle
        have hprev := iht.mp ((blaserWongSeq_le_succ (pairSpace A B) A t).trans hle)
        intro j hj
        by_cases hjt : j < t
        · exact hprev j hjt
        · obtain rfl : j = t := by omega
          have hWt := hkrylov j hprev
          cases j with
          | zero =>
              ext b d
              let w : Fin n → F := fun i => match e.symm i with
                | Sum.inl _ => 0 | Sum.inr c => if c = d then 1 else 0
              have hw : w ∈ Submodule.comap A.mulVecLin (blaserWongSeq (pairSpace A B) A 0) := by
                rw [Submodule.mem_comap, blaserWongSeq_zero, Submodule.mem_bot,
                  Matrix.mulVecLin_apply, hA_apply]
                have h0 : (fun a => w (e (Sum.inl a))) = 0 := by funext a; simp [w, e]
                rw [h0, map_zero]
              have h0 := (hrangeA (B.mulVec w)).mp (hle (mulVec_mem_imageSubspace (pairSpace A B) _ 1 hw)) b
              have h := block_mulVec_reindex hr B' w (Sum.inr b)
              dsimp only at h
              have hw1 : (fun c => w (e (Sum.inl c))) = 0 := by funext c; simp [w, e]
              rw [h, hw1, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at h0
              have hstd : (B'.toBlocks₂₂.mulVec (fun c => w (e (Sum.inr c)))) b = B'.toBlocks₂₂ b d := by
                simp [Matrix.mulVec, dotProduct, w, e]
              simpa [blockProd, e, hstd] using h0
          | succ u =>
              ext b d
              let y : Fin (n - r) → F := fun c => if c = d then 1 else 0
              let w := inlVecLin hr ((B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y)
              have hw : w ∈ Submodule.comap A.mulVecLin (blaserWongSeq (pairSpace A B) A (u + 1)) := by
                rw [Submodule.mem_comap, hWt, Matrix.mulVecLin_apply, hA_apply]
                have hsame : inlVecLin hr (fun a => w (e (Sum.inl a))) = w := by
                  funext i; cases e.symm i <;> simp [w, inlVecLin, e]
                rw [hsame]; exact Submodule.mem_iSup_of_mem ⟨u, Nat.lt_succ_self u⟩ ⟨y, rfl⟩
              have h0 := (hrangeA (B.mulVec w)).mp (hle (mulVec_mem_imageSubspace (pairSpace A B) _ 1 hw)) b
              have h := block_mulVec_reindex hr B' w (Sum.inr b)
              dsimp only at h
              have hw1 : (fun c => w (e (Sum.inl c))) =
                  (B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y := by funext c; simp [w, inlVecLin, e]
              have hw2 : (fun c => w (e (Sum.inr c))) = 0 := by funext c; simp [w, inlVecLin, e]
              rw [h, hw1, hw2, Matrix.mulVec_zero, Pi.zero_apply, add_zero,
                Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h0
              have hstd : ((B'.toBlocks₂₁ * B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂).mulVec y) b =
                  (B'.toBlocks₂₁ * B'.toBlocks₁₁ ^ u * B'.toBlocks₁₂) b d := by
                simp [Matrix.mulVec, dotProduct, y]
              simpa [blockProd, hstd] using h0
      · intro hzero
        rw [hkrylov (t + 1) hzero]; intro v hv; rw [hrangeA]
        refine Submodule.iSup_induction (motive := fun x => ∀ b, x (e (Sum.inr b)) = 0)
          (p := fun j : Fin (t + 1) => LinearMap.range
            ((inlVecLin hr).comp (B'.toBlocks₁₁ ^ j.val * B'.toBlocks₁₂).mulVecLin))
          hv (fun j x hx b => by obtain ⟨y, rfl⟩ := hx; simp [inlVecLin, e])
          (fun _ => rfl) (fun x y hx hy b => by simp [hx b, hy b])

/-- **`Lemma 17` (`lemma17_wongIndex_eq_maxZeroPrefix`):**
In rank normal form, `wongIndex (pairSpace A B) A = maxZeroPrefix B' n`. -/
theorem lemma17_wongIndex_eq_maxZeroPrefix {F : Type*} [Field F] {r n : Nat} (hr : r ≤ n)
    (B' : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) F) :
    let e := rankEquiv hr
    let A := Matrix.reindex e e (diagRankBlock r (n - r) F)
    let B := Matrix.reindex e e B'
    wongIndex (pairSpace A B) A = maxZeroPrefix B' n := by
  intro e A B
  apply le_antisymm
  · rw [← forall_blockProd_zero_iff_le_maxZeroPrefix B' (wongIndex_le_n _ _)]
    exact (lemma17_wongSeq_le_range_iff hr B' _).mp
      ((blaserWongSeq_le_range_iff_le_wongIndex _ _ (wongIndex_le_n _ _)).mpr le_rfl)
  · rw [← blaserWongSeq_le_range_iff_le_wongIndex _ _ (maxZeroPrefix_le_cap B')]
    exact (lemma17_wongSeq_le_range_iff hr B' _).mpr
      ((forall_blockProd_zero_iff_le_maxZeroPrefix B' (maxZeroPrefix_le_cap B')).mpr le_rfl)

/-- **`Lemma 18` (`k = 1` base case without invertibility of `B₁₁`):**
Whenever `B₂₂ = 0`, `B.rank ≤ 2 * r`. -/
theorem lemma18_base_k1 {F : Type*} [Field F] {r s : Nat}
    (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F) (h0 : blockProd B 0 = 0) :
    B.rank ≤ 2 * r := by
  have hde : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]; rw [show B.toBlocks₂₂ = 0 from h0]
  rw [hde]
  have hf := fact15_block_zero22_rank_le B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁
  have hB12 : B.toBlocks₁₂.rank ≤ r := by simpa using Matrix.rank_le_height B.toBlocks₁₂
  have hmin : min B.toBlocks₂₁.rank B.toBlocks₁₂.rank ≤ r := (min_le_right _ _).trans hB12
  omega

private theorem exists_col_support_equiv {F : Type*} [Field F] {r s : Nat}
    (M : Matrix (Fin r) (Fin s) F) :
    ∃ (S : Matrix (Fin s) (Fin s) F) (T : Finset (Fin s)),
      IsGLMat S ∧ T.card = M.rank ∧ ∀ c : Fin s, c ∉ T → (M * S).col c = 0 := by
  classical
  let K := LinearMap.ker M.mulVecLin
  obtain ⟨U, hUK⟩ := Submodule.exists_isCompl K
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hMdim : Module.finrank F (LinearMap.range M.mulVecLin) = M.rank := rfl
  have hKeq : Module.finrank F K = Module.finrank F M.mulVecLin.ker := rfl
  have hUsum := Submodule.finrank_add_eq_of_isCompl hUK
  rw [Module.finrank_pi, Fintype.card_fin] at hUsum
  have hUdim : Module.finrank F U = M.rank := by omega
  have hKdim : Module.finrank F K = s - M.rank := by omega
  have hle : M.rank ≤ s := by simpa using Matrix.rank_le_width M
  let e := rankEquiv hle
  let eU : (Fin M.rank → F) ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ (by simp [hUdim])
  let eK : (Fin (s - M.rank) → F) ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ (by simp [hKdim])
  let S_lin : (Fin s → F) ≃ₗ[F] (Fin s → F) :=
    (LinearEquiv.funCongrLeft F F e).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ F F).trans
        ((LinearEquiv.prodCongr eU eK).trans
          ((LinearEquiv.prodComm F U K).trans (Submodule.prodEquivOfIsCompl K U hUK))))
  let S := LinearMap.toMatrix' S_lin.toLinearMap
  let T : Finset (Fin s) := Finset.univ.image (e ∘ Sum.inl)
  have hTcard : T.card = M.rank := by
    dsimp only [T]; rw [Finset.card_image_of_injective _ (e.injective.comp Sum.inl_injective)]; simp
  refine ⟨S, T, isGLMat_toMatrix'_of_equiv S_lin, hTcard, fun c hc => ?_⟩
  funext i; change (M * S) i c = 0
  have hcol : ((M * S).mulVec (Pi.single c 1)) i = (M * S) i c := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hcol, ← Matrix.mulVec_mulVec]
  have hSc : S.mulVec (Pi.single c 1) ∈ K := by
    have hSapp : S.mulVec (Pi.single c 1) = S_lin (Pi.single c 1) := by
      dsimp only [S]; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [hSapp]
    cases hp : e.symm c with
    | inl a =>
        exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by
          dsimp only [Function.comp_apply]; rw [← hp, Equiv.apply_symm_apply]⟩) hc
    | inr b =>
        have hzeroU : (fun a : Fin M.rank => Pi.single (M := fun _ => F) c (1 : F) (e (Sum.inl a))) = 0 := by
          funext a
          have hne : e (Sum.inl a) ≠ c := fun heq => by
            have := congrArg e.symm heq; rw [Equiv.symm_apply_apply, hp] at this
            cases this
          simp [Pi.single_eq_of_ne hne]
        have hval : S_lin (Pi.single c 1) =
            (eK (fun b' => Pi.single (M := fun _ => F) c (1 : F) (e (Sum.inr b')))).1 := by
          have h1 : S_lin (Pi.single c 1) =
              (eU (fun a : Fin M.rank => Pi.single (M := fun _ => F) c (1 : F) (e (Sum.inl a)))).1 +
              (eK (fun b' => Pi.single (M := fun _ => F) c (1 : F) (e (Sum.inr b')))).1 := by
            simp [S_lin]; rfl
          rw [h1, hzeroU, map_zero, Submodule.coe_zero, zero_add]
        rw [hval]; exact (eK _).2
  exact congrFun (show M.mulVec (S.mulVec (Pi.single c 1)) = 0 from hSc) i

private def colReplaceMat {F : Type*} [Field F] {s : Nat} (c₀ : Fin s) (u₀ : Fin s → F) :
    Matrix (Fin s) (Fin s) F :=
  Matrix.of fun i j => if j = c₀ then u₀ i else if i = j then 1 else 0

private theorem isGLMat_colReplaceMat {F : Type*} [Field F] {s : Nat}
    (c₀ : Fin s) (u₀ : Fin s → F) (h0 : u₀ c₀ ≠ 0) :
    IsGLMat (colReplaceMat c₀ u₀) := by
  let invM : Matrix (Fin s) (Fin s) F := Matrix.of fun i j =>
    if j = c₀ then (if i = c₀ then (u₀ c₀)⁻¹ else -(u₀ c₀)⁻¹ * u₀ i)
    else if i = j then 1 else 0
  have hmul : colReplaceMat c₀ u₀ * invM = 1 := by
    ext i j
    simp only [Matrix.mul_apply, colReplaceMat, invM, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = c₀
    · rw [hj]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have hrest : ∑ k ∈ Finset.univ.erase c₀,
          (if k = c₀ then u₀ i else if i = k then 1 else 0) *
          (if k = c₀ then (u₀ c₀)⁻¹ else -(u₀ c₀)⁻¹ * u₀ k) =
          if i = c₀ then 0 else -(u₀ c₀)⁻¹ * u₀ i := by
        by_cases hi : i = c₀
        · rw [hi]
          refine (Finset.sum_eq_zero fun k hk => ?_).trans (by simp)
          have hne : k ≠ c₀ := (Finset.mem_erase.mp hk).1
          simp [hne, hne.symm]
        · have hi_mem : i ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro k hk hki
            have hne : k ≠ c₀ := (Finset.mem_erase.mp hk).1
            simp [hne, Ne.symm hki]
          · intro hni; exact absurd hi_mem hni
      simp only [↓reduceIte]
      rw [hrest]
      by_cases hi : i = c₀
      · rw [hi]; simp [mul_inv_cancel₀ h0]
      · simp only [hi, ↓reduceIte]; field_simp [h0]; ring
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj; simp [hkj]
      · intro hnj; exact absurd (Finset.mem_univ j) hnj
  exact Matrix.isUnit_det_of_right_inverse hmul

private theorem rank_le_card_of_col_zero_outside {F : Type*} [Field F] {r s : Nat}
    (M : Matrix (Fin r) (Fin s) F) (T : Finset (Fin s)) (h : ∀ c ∉ T, M.col c = 0) :
    M.rank ≤ T.card := by
  let lin : (T → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun w i => ∑ c : T, M i c.1 * w c
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring }
  have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range lin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun c => v c.1, ?_⟩
    funext i
    simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_coe_sort T (fun c => M i c * v c)]
    refine Finset.sum_subset (Finset.subset_univ T) fun c _ hc => ?_
    have hc0 : M i c = 0 := by simpa [Matrix.col_apply] using congrFun (h c hc) i
    rw [hc0, zero_mul]
  calc M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank F (LinearMap.range lin) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank F (T → F) := LinearMap.finrank_range_le lin
    _ = T.card := by rw [Module.finrank_pi, Fintype.card_coe]

/-- **`Lemma 18` (`lemma18_block_rank_bound`):**
Let `B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F` satisfy `k ≥ 1`, `∀ j < k, blockProd B j = 0`,
and `IsGLMat B.toBlocks₁₁`. Then `k * B.rank ≤ (k + 1) * r`. -/
theorem lemma18_block_rank_bound {F : Type*} [Field F] {r s k : Nat} (hk : 1 ≤ k) :
    ∀ (ρ : Nat) (B : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) F),
      B.toBlocks₁₂.rank ≤ ρ → (∀ j < k, blockProd B j = 0) → IsGLMat B.toBlocks₁₁ →
      k * B.rank ≤ (k + 1) * r := by
  intro ρ; induction ρ with
  | zero =>
      intro B hρ hzero _
      have h0 : B.toBlocks₁₂.rank = 0 := Nat.le_zero.mp hρ
      have hde : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ 0 := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]; rw [show B.toBlocks₂₂ = 0 from hzero 0 hk]
      have hf := fact15_block_zero22_rank_le B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁
      rw [h0, min_eq_right (Nat.zero_le _), add_zero] at hf
      have : k * B.rank ≤ k * r := by rw [hde]; exact Nat.mul_le_mul_left k hf
      nlinarith
  | succ ρ ih =>
      intro B hρ hzero hB11
      by_cases hk1 : k = 1
      · subst hk1; simpa using lemma18_base_k1 B (hzero 0 (by omega))
      have hk2 : 2 ≤ k := by omega
      let m := k - 1
      have hB22 : B.toBlocks₂₂ = 0 := hzero 0 hk
      let K : Submodule F (Fin r → F) :=
        ⨆ (j : Fin m), LinearMap.range (B.toBlocks₁₁ ^ j.val * B.toBlocks₁₂).mulVecLin
      have hK_ker : K ≤ LinearMap.ker B.toBlocks₂₁.mulVecLin := by
        refine iSup_le fun j => ?_; rintro _ ⟨y, rfl⟩
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        change (blockProd B (j.val + 1)).mulVec y = 0
        rw [hzero (j.val + 1) (by omega), Matrix.zero_mulVec]
      by_cases hdim : m * B.toBlocks₁₂.rank ≤ Module.finrank F K
      · have hrn := LinearMap.finrank_range_add_finrank_ker B.toBlocks₂₁.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at hrn
        have hK_le := Submodule.finrank_mono hK_ker
        have hcomb : m * B.toBlocks₁₂.rank + B.toBlocks₂₁.rank ≤ r := by
          change m * B.toBlocks₁₂.rank + Module.finrank F (LinearMap.range B.toBlocks₂₁.mulVecLin) ≤ r
          omega
        let d := min B.toBlocks₂₁.rank B.toBlocks₁₂.rank
        have hd : k * d ≤ r := by
          have hmd : m * d ≤ m * B.toBlocks₁₂.rank := Nat.mul_le_mul_left m (min_le_right _ _)
          have hd1 : d ≤ B.toBlocks₂₁.rank := min_le_left _ _
          have hkd : k * d = m * d + d := by
            have : k = m + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        have hde : B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ 0 := by
          conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]; rw [hB22]
        have hf : B.rank ≤ r + d := by
          rw [hde]; exact fact15_block_zero22_rank_le B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁
        have hmul := Nat.mul_le_mul_left k hf
        rw [Nat.mul_add] at hmul; nlinarith
      · push Not at hdim
        let V := LinearMap.range B.toBlocks₁₂.mulVecLin
        let Φ : (Fin m → V) →ₗ[F] K :=
          { toFun := fun w => ⟨∑ j : Fin m, (B.toBlocks₁₁ ^ j.val).mulVec (w j).1,
              Submodule.sum_mem K fun j _ => by
                obtain ⟨y, hy⟩ := (w j).2
                exact Submodule.mem_iSup_of_mem j ⟨y, by
                  simp only [Matrix.mulVecLin_apply] at hy ⊢; rw [← hy, Matrix.mulVec_mulVec]⟩⟩
            map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_add, Finset.sum_add_distrib])
            map_smul' := fun _ _ => Subtype.ext (by simp [Matrix.mulVec_smul, Finset.smul_sum]) }
        have hdom : Module.finrank F (Fin m → V) = m * B.toBlocks₁₂.rank := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]; rfl
        have hnotinj : ¬ Function.Injective Φ := fun hinj => by
          have := LinearMap.finrank_le_finrank_of_injective hinj; omega
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
        push Not at hnotinj; obtain ⟨w, hwker, hwne⟩ := hnotinj
        have hwsum : ∑ j : Fin m, (B.toBlocks₁₁ ^ j.val).mulVec (w j).1 = 0 :=
          congrArg Subtype.val hwker
        have hex : ∃ j : Nat, ∃ hj : j < m, w ⟨j, hj⟩ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hwne (funext fun j => hall j.val j.isLt)
        classical
        let j₀ := Nat.find hex
        obtain ⟨hj₀_lt, hj₀_ne⟩ := Nat.find_spec hex
        have hlt_zero : ∀ j : Fin m, j.val < j₀ → w j = 0 := fun j hj => by
          by_contra hne; exact Nat.find_min hex hj ⟨j.isLt, hne⟩
        have hpow_gl : IsGLMat (B.toBlocks₁₁ ^ j₀) := by
          show IsUnit (B.toBlocks₁₁ ^ j₀).det; rw [Matrix.det_pow]; exact hB11.pow j₀
        let z : Fin r → F := ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀ < j.val),
          (B.toBlocks₁₁ ^ (j.val - j₀ - 1)).mulVec (w j).1
        have hshift : (w ⟨j₀, hj₀_lt⟩).1 + B.toBlocks₁₁.mulVec z = 0 := by
          have h0 := congrArg (fun v => (B.toBlocks₁₁ ^ j₀)⁻¹.mulVec v) hwsum
          rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at h0
          have hsplit : ∑ j : Fin m, (B.toBlocks₁₁ ^ j₀)⁻¹.mulVec ((B.toBlocks₁₁ ^ j.val).mulVec (w j).1) =
              (w ⟨j₀, hj₀_lt⟩).1 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀ < j.val),
                (B.toBlocks₁₁ ^ (j.val - j₀)).mulVec (w j).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j₀, hj₀_lt⟩ : Fin m))]
            congr 1
            · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpow_gl, Matrix.one_mulVec]
            · rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin m => j₀ < j.val))
                (fun j hj => by
                  rw [Finset.mem_erase]
                  refine ⟨fun heq => ?_, Finset.mem_univ _⟩
                  have hlt := (Finset.mem_filter.mp hj).2
                  have hval : j.val = j₀ := congrArg Fin.val heq
                  omega)]
              · refine Finset.sum_congr rfl fun j hj => ?_
                have hgt := (Finset.mem_filter.mp hj).2
                have hde : B.toBlocks₁₁ ^ j.val = B.toBlocks₁₁ ^ j₀ * B.toBlocks₁₁ ^ (j.val - j₀) := by
                  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
                rw [hde, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
                  Matrix.nonsing_inv_mul _ hpow_gl, Matrix.one_mul]
              · intro j hj hnot
                have hne : j.val ≠ j₀ := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
                have hle : j.val ≤ j₀ := by
                  by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
                rw [hlt_zero j (by omega)]; simp
          rw [hsplit] at h0; rw [Matrix.mulVec_sum]
          convert h0 using 2
          refine Finset.sum_congr rfl fun j hj => ?_
          have hgt := (Finset.mem_filter.mp hj).2
          have hde : j.val - j₀ = (j.val - j₀ - 1) + 1 := by omega
          rw [Matrix.mulVec_mulVec]
          conv_rhs => rw [hde, pow_succ']
        have hz_ker : B.toBlocks₂₁.mulVec z = 0 := hK_ker (Submodule.sum_mem K fun j hj => by
          have hgt := (Finset.mem_filter.mp hj).2
          obtain ⟨y, hy⟩ := (w j).2
          exact Submodule.mem_iSup_of_mem ⟨j.val - j₀ - 1, by omega⟩ ⟨y, by
            simp only [Matrix.mulVecLin_apply] at hy ⊢; rw [← hy, Matrix.mulVec_mulVec]⟩)
        obtain ⟨S, T, hS, hTcard, hSzero⟩ := exists_col_support_equiv B.toBlocks₁₂
        have hw0_mem : (w ⟨j₀, hj₀_lt⟩).1 ∈ LinearMap.range (B.toBlocks₁₂ * S).mulVecLin := by
          obtain ⟨y, hy⟩ := (w ⟨j₀, hj₀_lt⟩).2
          refine ⟨S⁻¹.mulVec y, ?_⟩
          simp only [Matrix.mulVecLin_apply] at hy ⊢
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, Matrix.mul_one, hy]
        obtain ⟨u, hu⟩ := hw0_mem
        let u₀ : Fin s → F := fun c => if c ∈ T then u c else 0
        have hu₀_eq : (B.toBlocks₁₂ * S).mulVec u₀ = (w ⟨j₀, hj₀_lt⟩).1 := by
          rw [← hu]; funext i; simp only [Matrix.mulVec, dotProduct, u₀]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c ∈ T
          · simp [hc]
          · have hc0 : (B.toBlocks₁₂ * S) i c = 0 := congrFun (hSzero c hc) i; simp [hc, hc0]
        have hu₀_ne : ∃ c₀ ∈ T, u₀ c₀ ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : u₀ = 0 := funext fun c => by
            by_cases hc : c ∈ T
            · exact hall c hc
            · simp [u₀, hc]
          rw [h0, Matrix.mulVec_zero] at hu₀_eq
          exact hj₀_ne (Subtype.ext hu₀_eq.symm)
        obtain ⟨c₀, hc₀T, hc₀ne⟩ := hu₀_ne
        let S₂ := colReplaceMat c₀ u₀
        have hS₂ := isGLMat_colReplaceMat c₀ u₀ hc₀ne
        let C : Matrix (Fin r) (Fin s) F := Matrix.of fun i j => if j = c₀ then z i else 0
        let R_op := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) F) 0 0 (S * S₂) *
          Matrix.fromBlocks 1 C 0 1
        have hR_op : IsUnit R_op.det := by
          rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
          simp only [Matrix.det_one, one_mul, mul_one, Matrix.det_mul]
          exact hS.mul hS₂
        let M₁₂ := B.toBlocks₁₂ * (S * S₂) + B.toBlocks₁₁ * C
        let B' := B * R_op
        have hB'_eq : B' = Matrix.fromBlocks B.toBlocks₁₁ M₁₂ B.toBlocks₂₁ (B.toBlocks₂₁ * C) := by
          conv_lhs =>
            dsimp only [B', R_op]
            rw [← Matrix.fromBlocks_toBlocks B, hB22, Matrix.fromBlocks_multiply,
              Matrix.fromBlocks_multiply]
          simp [M₁₂, add_comm]
        have hB21C : B.toBlocks₂₁ * C = 0 := by
          ext i j; simp only [Matrix.mul_apply, C, Matrix.of_apply, Matrix.zero_apply]
          by_cases hj : j = c₀
          · obtain rfl : j = c₀ := hj; simpa [Matrix.mulVec, dotProduct] using congrFun hz_ker i
          · simp [hj]
        have hcol_c₀ : M₁₂.col c₀ = 0 := by
          funext i
          rw [Matrix.col_apply, Pi.zero_apply]
          dsimp only [M₁₂]
          rw [Matrix.add_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          have h1 : ∑ k : Fin s, (B.toBlocks₁₂ * S) i k * S₂ k c₀ = (w ⟨j₀, hj₀_lt⟩).1 i := by
            simpa [Matrix.mulVec, dotProduct, S₂, colReplaceMat] using congrFun hu₀_eq i
          have h2 : ∑ k : Fin r, B.toBlocks₁₁ i k * C k c₀ = (B.toBlocks₁₁.mulVec z) i := by
            simp [Matrix.mulVec, dotProduct, C]
          rw [h1, h2]; exact congrFun hshift i
        have hcol_ne : ∀ c : Fin s, c ≠ c₀ → M₁₂.col c = (B.toBlocks₁₂ * S).col c := by
          intro c hc; funext i
          rw [Matrix.col_apply, Matrix.col_apply]
          dsimp only [M₁₂]
          rw [Matrix.add_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          have h1 : ∑ k : Fin s, (B.toBlocks₁₂ * S) i k * S₂ k c = (B.toBlocks₁₂ * S) i c := by
            rw [Finset.sum_eq_single c]
            · simp [S₂, colReplaceMat, hc]
            · intro k _ hkc; simp [S₂, colReplaceMat, hc, hkc]
            · intro hnc; exact absurd (Finset.mem_univ c) hnc
          have h2 : ∑ k : Fin r, B.toBlocks₁₁ i k * C k c = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [C, hc]
          rw [h1, h2, add_zero]
        have hB'_rank : B'.rank = B.rank := Matrix.rank_mul_eq_left_of_isUnit_det R_op B hR_op
        have hB'11 : IsGLMat B'.toBlocks₁₁ := by rw [hB'_eq, Matrix.toBlocks_fromBlocks₁₁]; exact hB11
        have hB'zero : ∀ j < k, blockProd B' j = 0 := fun j hj => by
          cases j with
          | zero => rw [blockProd, hB'_eq, Matrix.toBlocks_fromBlocks₂₂, hB21C]
          | succ t =>
              rw [blockProd, hB'_eq, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₁₁,
                Matrix.toBlocks_fromBlocks₁₂]
              ext i c
              rw [Matrix.mul_apply, Matrix.zero_apply]
              by_cases hc : c = c₀
              · rw [hc]
                refine Finset.sum_eq_zero fun a _ => ?_
                have h0 : M₁₂ a c₀ = 0 := by simpa [Matrix.col_apply] using congrFun hcol_c₀ a
                rw [h0, mul_zero]
              · have h0 : (B.toBlocks₂₁ * B.toBlocks₁₁ ^ t * (B.toBlocks₁₂ * S)) i c = 0 := by
                  rw [← Matrix.mul_assoc]
                  change ((blockProd B (t + 1)) * S) i c = 0
                  rw [hzero (t + 1) hj, Matrix.zero_mul]; rfl
                rw [← h0, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun a _ => ?_
                have ha : M₁₂ a c = (B.toBlocks₁₂ * S) a c := by
                  simpa [Matrix.col_apply] using congrFun (hcol_ne c hc) a
                rw [ha]
        have hB'12_le : B'.toBlocks₁₂.rank ≤ ρ := by
          rw [hB'_eq, Matrix.toBlocks_fromBlocks₁₂]
          have hsupp : ∀ c : Fin s, c ∉ T.erase c₀ → M₁₂.col c = 0 := fun c hc => by
            by_cases hcc₀ : c = c₀
            · rw [hcc₀]; exact hcol_c₀
            · rw [hcol_ne c hcc₀, hSzero c (fun hT => hc (Finset.mem_erase.mpr ⟨hcc₀, hT⟩))]
          have hle_card : M₁₂.rank ≤ (T.erase c₀).card :=
            rank_le_card_of_col_zero_outside M₁₂ (T.erase c₀) hsupp
          have hcard_er : (T.erase c₀).card = B.toBlocks₁₂.rank - 1 := by
            rw [Finset.card_erase_of_mem hc₀T, hTcard]
          omega
        rw [← hB'_rank]; exact ih B' hB'12_le hB'zero hB'11

/-- Every rank-`r` matrix over a field admits an `r × r` submatrix with nonzero determinant. -/
theorem exists_det_submatrix_ne_zero_of_rank {F : Type*} [Field F] {m n : Nat}
    (M : Matrix (Fin m) (Fin n) F) :
    ∃ (rowIdx : Fin M.rank → Fin m) (colIdx : Fin M.rank → Fin n),
      (M.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  have hcol_span : Module.finrank F (Submodule.span F (Set.range M.col)) = M.rank :=
    (Matrix.rank_eq_finrank_span_cols M).symm
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent F (Set.range M.col)
  have hI_fin : I.Finite := (Set.finite_range M.col).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = M.rank := by
    have hsp : Module.finrank F (Submodule.span F (Set.range (Subtype.val : I → Fin m → F))) = M.rank := by
      rw [Subtype.range_coe, hI_span, hcol_span]
    rw [← hsp, finrank_span_eq_card hI_ind]
  let eI : Fin M.rank ≃ I := (Fintype.equivFinOfCardEq hI_card).symm
  have hI_mem : ∀ a : Fin M.rank, ∃ c : Fin n, M.col c = (eI a).1 := fun a => hI_sub (eI a).2
  choose colIdx hcolIdx using hI_mem
  let C : Matrix (Fin m) (Fin M.rank) F := M.submatrix id colIdx
  have hC_cols : LinearIndependent F C.col := by
    have h1 : LinearIndependent F (fun a : Fin M.rank => (eI a).1) :=
      hI_ind.comp eI eI.injective
    convert h1 using 1; funext a; exact hcolIdx a
  have hC_rank : C.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hC_cols, Fintype.card_fin]
  have hrow_span : Module.finrank F (Submodule.span F (Set.range C.row)) = M.rank := by
    have h1 : Module.finrank F (Submodule.span F (Set.range C.row)) = C.rank :=
      (Matrix.rank_eq_finrank_span_cols Cᵀ).symm.trans (Matrix.rank_transpose C)
    exact h1.trans hC_rank
  obtain ⟨J, hJ_sub, hJ_span, hJ_ind⟩ := exists_linearIndependent F (Set.range C.row)
  have hJ_fin : J.Finite := (Set.finite_range C.row).subset hJ_sub
  let _ : Fintype J := hJ_fin.fintype
  have hJ_card : Fintype.card J = M.rank := by
    have hsp : Module.finrank F (Submodule.span F (Set.range (Subtype.val : J → Fin M.rank → F))) = M.rank := by
      rw [Subtype.range_coe, hJ_span, hrow_span]
    exact (finrank_span_eq_card hJ_ind).symm.trans hsp
  let eJ : Fin M.rank ≃ J := (Fintype.equivFinOfCardEq hJ_card).symm
  have hJ_mem : ∀ a : Fin M.rank, ∃ r : Fin m, C.row r = (eJ a).1 := fun a => hJ_sub (eJ a).2
  choose rowIdx hrowIdx using hJ_mem
  refine ⟨rowIdx, colIdx, ?_⟩
  have hrows : LinearIndependent F (M.submatrix rowIdx colIdx).row := by
    have h1 : LinearIndependent F (fun a : Fin M.rank => (eJ a).1) :=
      hJ_ind.comp eJ eJ.injective
    convert h1 using 1; funext a; exact hrowIdx a
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

/-- Generic linear matrix `∑_i x_i B_i` over `MvPolynomial (Fin m) F`. -/
noncomputable def symbolicMatrixPoly {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) F) :=
  ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) F) • (B i).map MvPolynomial.C

/-- Ring homomorphism embedding `F` into `FractionRing (MvPolynomial (Fin m) F)`. -/
noncomputable def scalarToFrac (F : Type*) [Field F] (m : Nat) :
    F →+* FractionRing (MvPolynomial (Fin m) F) :=
  (algebraMap (MvPolynomial (Fin m) F) (FractionRing (MvPolynomial (Fin m) F))).comp
    MvPolynomial.C

/-- Embed an `F`-matrix into `FractionRing (MvPolynomial (Fin m) F)`. -/
noncomputable def embedMatrixFrac {F : Type*} [Field F] {m n : Nat}
    (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin m) F)) :=
  A.map (scalarToFrac F m)

/-- Generic linear matrix `∑_i x_i B_i` over `FractionRing (MvPolynomial (Fin m) F)`. -/
noncomputable def symbolicMatrixFrac {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) :
    Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin m) F)) :=
  (symbolicMatrixPoly B).map (algebraMap (MvPolynomial (Fin m) F) _)

/-- Evaluating `symbolicMatrixPoly B` at `c : Fin m → F` recovers `∑_i c_i B_i`. -/
theorem symbolicMatrixPoly_map_eval {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) (c : Fin m → F) :
    (symbolicMatrixPoly B).map (MvPolynomial.eval c) = ∑ i : Fin m, c i • B i := by
  ext r col
  simp only [symbolicMatrixPoly, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Determinant commutes with entrywise `RingHom` mapping `Matrix.map`. -/
theorem det_map_eq {R S : Type*} [CommRing R] [CommRing S] {n : Nat}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

/-- Unconditional inequality `commRank B ≤ (symbolicMatrixFrac B).rank` over every field `F`. -/
theorem commRank_le_symbolicMatrixFrac_rank {F : Type*} [Field F] {m n : Nat}
    (B : MatrixSpace F m n) :
    commRank B ≤ (symbolicMatrixFrac B).rank := by
  rw [commRank_le_iff]; rintro M ⟨c, rfl⟩
  obtain ⟨rowIdx, colIdx, hdet⟩ := exists_det_submatrix_ne_zero_of_rank (∑ i : Fin m, c i • B i)
  have hpoly_ne : ((symbolicMatrixPoly B).submatrix rowIdx colIdx).det ≠ 0 := by
    intro h0; apply hdet
    have hev := congrArg (MvPolynomial.eval c) h0
    rw [map_zero, ← det_map_eq, ← Matrix.submatrix_map, symbolicMatrixPoly_map_eval] at hev
    exact hev
  have hfrac_ne : ((symbolicMatrixFrac B).submatrix rowIdx colIdx).det ≠ 0 := by
    have hsub : (symbolicMatrixFrac B).submatrix rowIdx colIdx =
        ((symbolicMatrixPoly B).submatrix rowIdx colIdx).map
          (algebraMap (MvPolynomial (Fin m) F) _) := by
      rw [symbolicMatrixFrac, Matrix.submatrix_map]
    rw [hsub, det_map_eq]
    intro h0
    exact hpoly_ne ((IsFractionRing.injective (MvPolynomial (Fin m) F)
      (FractionRing (MvPolynomial (Fin m) F))) (by simpa using h0))
  have hrk := Matrix.rank_of_det_ne_zero hfrac_ne
  rw [Fintype.card_fin] at hrk
  exact hrk ▸ Matrix.rank_submatrix_le (symbolicMatrixFrac B) rowIdx colIdx

/-- Scalar embedding preserves `Matrix.rank` over fields. -/
theorem embedMatrixFrac_rank {F : Type*} [Field F] {m n : Nat}
    (A : Matrix (Fin n) (Fin n) F) :
    (embedMatrixFrac (m := m) A).rank = A.rank := by
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_rank_normal_form A
  let φ := scalarToFrac F m
  have hPφ : IsGLMat (P.map φ) := by show IsUnit (P.map φ).det; rw [det_map_eq]; exact hP.map φ
  have hQφ : IsGLMat (Q.map φ) := by show IsUnit (Q.map φ).det; rw [det_map_eq]; exact hQ.map φ
  have hmul : P.map φ * embedMatrixFrac (m := m) A * Q.map φ =
      Matrix.reindex (rankEquiv (rank_le_n A)) (rankEquiv (rank_le_n A))
        (diagRankBlock A.rank (n - A.rank) (FractionRing (MvPolynomial (Fin m) F))) := by
    have h1 : (P * A * Q).map φ = P.map φ * A.map φ * Q.map φ := by
      rw [Matrix.map_mul, Matrix.map_mul]
    change P.map φ * A.map φ * Q.map φ = _
    rw [← h1, hPAQ]; ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, diagRankBlock]
    cases (rankEquiv (rank_le_n A)).symm i <;> cases (rankEquiv (rank_le_n A)).symm j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [← rank_mul_left_right_eq hPφ hQφ, hmul, Matrix.rank_reindex]
  have hD : diagRankBlock A.rank (n - A.rank) (FractionRing (MvPolynomial (Fin m) F)) =
      Matrix.diagonal (fun p : Fin A.rank ⊕ Fin (n - A.rank) =>
        match p with | Sum.inl _ => (1 : FractionRing (MvPolynomial (Fin m) F)) | Sum.inr _ => 0) := by
    ext p q; cases p <;> cases q <;> simp [diagRankBlock, Matrix.diagonal, Matrix.one_apply]
  classical
  rw [hD, Matrix.rank_diagonal]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin A.rank)
  exact
    { toFun := fun ⟨p, hp⟩ => match p, hp with | Sum.inl a, _ => a | Sum.inr _, h => absurd rfl h
      invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
      left_inv := fun ⟨p, hp⟩ => by cases p with | inl a => rfl | inr _ => exact absurd rfl hp
      right_inv := fun _ => rfl }

/-- **`Lemma 19` (Division-Free Form, Unconditional for All `w ≥ 0`):**
Given `A ∈ InMatrixSpan B` over an arbitrary field `F`, let `K = FractionRing (MvPolynomial (Fin m) F)`,
`A_K = embedMatrixFrac A`, `B_sym = symbolicMatrixFrac B`, and `w = wongIndex (pairSpace A_K B_sym) A_K`.
Then `w * B_sym.rank ≤ (w + 1) * A.rank` and `w * commRank B ≤ (w + 1) * A.rank`. -/
theorem lemma19_symbolic_commRank_bound {F : Type*} [Field F] {m n : Nat}
    {B : MatrixSpace F m n} {A : Matrix (Fin n) (Fin n) F} (hA : InMatrixSpan B A) :
    let A_K := embedMatrixFrac (m := m) A
    let B_sym := symbolicMatrixFrac B
    let w := wongIndex (pairSpace A_K B_sym) A_K
    w * B_sym.rank ≤ (w + 1) * A.rank ∧ w * commRank B ≤ (w + 1) * A.rank := by
  intro A_K B_sym w
  have hmain : w * B_sym.rank ≤ (w + 1) * A.rank := by
    by_cases hw0 : w = 0
    · rw [hw0]; simp
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw0
    obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_rank_normal_form A
    let φ := scalarToFrac F m
    let PK := P.map φ
    let QK := Q.map φ
    have hPK : IsGLMat PK := by show IsUnit (P.map φ).det; rw [det_map_eq]; exact hP.map φ
    have hQK : IsGLMat QK := by show IsUnit (Q.map φ).det; rw [det_map_eq]; exact hQ.map φ
    let e := rankEquiv (rank_le_n A)
    have hPAQ_K : PK * A_K * QK =
        Matrix.reindex e e (diagRankBlock A.rank (n - A.rank)
          (FractionRing (MvPolynomial (Fin m) F))) := by
      have h1 : (P * A * Q).map φ = PK * A_K * QK := by
        change (P * A * Q).map φ = P.map φ * A.map φ * Q.map φ
        rw [Matrix.map_mul, Matrix.map_mul]
      rw [← h1, hPAQ]; ext i j
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, diagRankBlock]
      cases e.symm i <;> cases e.symm j <;>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    let B' := Matrix.reindex e.symm e.symm (PK * B_sym * QK)
    have hB'_re : Matrix.reindex e e B' = PK * B_sym * QK := by simp [B']
    have hw_eq : w = maxZeroPrefix B' n := by
      have h1 := (lemma16_wongIndex_leftRightAction hPK hQK (pairSpace A_K B_sym) A_K).symm
      rw [leftRightAction_pairSpace, hPAQ_K, ← hB'_re] at h1
      exact h1.trans (lemma17_wongIndex_eq_maxZeroPrefix (rank_le_n A) B')
    have hzero : ∀ j < w, blockProd B' j = 0 :=
      (forall_blockProd_zero_iff_le_maxZeroPrefix B' (wongIndex_le_n _ _)).mpr (le_of_eq hw_eq)
    obtain ⟨a, ha⟩ := hA
    have hB11_gl : IsGLMat B'.toBlocks₁₁ := by
      let B_poly' : Matrix (Fin A.rank ⊕ Fin (n - A.rank)) (Fin A.rank ⊕ Fin (n - A.rank))
          (MvPolynomial (Fin m) F) :=
        Matrix.reindex e.symm e.symm (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C)
      let K := FractionRing (MvPolynomial (Fin m) F)
      have hB11_map : B'.toBlocks₁₁ =
          B_poly'.toBlocks₁₁.map (algebraMap (MvPolynomial (Fin m) F) K) := by
        ext i j
        simp only [B', B_poly', Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.map_apply, PK, QK, B_sym, symbolicMatrixFrac, φ, scalarToFrac]
        have hmul : (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C).map
            (algebraMap (MvPolynomial (Fin m) F) K) =
            P.map ((algebraMap (MvPolynomial (Fin m) F) K).comp MvPolynomial.C) *
              (symbolicMatrixPoly B).map (algebraMap (MvPolynomial (Fin m) F) K) *
              Q.map ((algebraMap (MvPolynomial (Fin m) F) K).comp MvPolynomial.C) := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
          rfl
        exact congrFun (congrFun hmul.symm (e (Sum.inl i))) (e (Sum.inl j))
      have heval_det : MvPolynomial.eval a B_poly'.toBlocks₁₁.det = 1 := by
        rw [← det_map_eq]
        have h1 : B_poly'.toBlocks₁₁.map (MvPolynomial.eval a) = 1 := by
          ext i j
          simp only [B_poly', Matrix.toBlocks₁₁, Matrix.map_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply]
          have hmul : (P.map MvPolynomial.C * symbolicMatrixPoly B * Q.map MvPolynomial.C).map
              (MvPolynomial.eval a) = P * A * Q := by
            rw [Matrix.map_mul, Matrix.map_mul, symbolicMatrixPoly_map_eval, ← ha]
            have hP_ev : (P.map MvPolynomial.C).map (MvPolynomial.eval a) = P := by ext r c; simp
            have hQ_ev : (Q.map MvPolynomial.C).map (MvPolynomial.eval a) = Q := by ext r c; simp
            rw [hP_ev, hQ_ev]
          have hent := congrFun (congrFun hmul (e (Sum.inl i))) (e (Sum.inl j))
          rw [hPAQ] at hent
          simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, diagRankBlock,
            Matrix.fromBlocks_apply₁₁] using hent
        rw [h1, Matrix.det_one]
      have hdet_ne : B_poly'.toBlocks₁₁.det ≠ 0 := fun h0 => by
        have := congrArg (MvPolynomial.eval a) h0; rw [heval_det, map_zero] at this
        exact one_ne_zero this
      show IsUnit B'.toBlocks₁₁.det
      rw [hB11_map, det_map_eq]
      exact isUnit_iff_ne_zero.mpr fun h0 => hdet_ne
        (IsFractionRing.injective (MvPolynomial (Fin m) F) K (h0.trans (map_zero _).symm))
    have hlem18 := lemma18_block_rank_bound hw1 B'.toBlocks₁₂.rank B' le_rfl hzero hB11_gl
    have hBrk : B'.rank = B_sym.rank := by
      dsimp only [B']; rw [Matrix.rank_reindex, rank_mul_left_right_eq hPK hQK]
    rwa [hBrk] at hlem18
  exact ⟨hmain, (Nat.mul_le_mul_left w (commRank_le_symbolicMatrixFrac_rank B)).trans hmain⟩

end PNP.BlaserJP17WongIndexAndRankBoundCore
