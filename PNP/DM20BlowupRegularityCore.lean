/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.IQSArbitraryCharNonCommRankCore
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Linear Matrices, Blow-Up Regularity, and Higman Linearization Barrier (Derksen–Makam 2020)

This module develops the foundational framework for Harm Derksen and Visu Makam, *"The regularity
lemma is false over small fields"*, *Communications in Algebra* 48(3):1335–1340 (2020)
(`https://doi.org/10.1080/00927872.2019.1684507`, `arXiv:1812.02223`), directly extending the
live matrix-tuple and Wong-sequence infrastructure in `PNP.DerksenMakamMatrixSemiInvariantsCore`
and `PNP.IQSArbitraryCharNonCommRankCore`:

1. **Linear Matrices, Subspaces, and `(r, s)` Blow-Up Rank (`Section 1`, Defs 1.1–1.2, 2.1,
   2.3–2.4, Remark 2.5):**
   - Defines `LinMat K m p q`, scalar evaluation `linMatScalarEval`, matrix blow-up evaluation
     `linMatEval`, the parametrized matrix subspace `subspaceOfLinMat`, its `(r, s)`-th tensor
     blow-up `blowupSubspace`, and exact subspace/linear-matrix ranks `subspaceRank`,
     `subspaceBlowupRank`, `linMatRank`, `linMatBlowupRank`.
   - Proves **Remark 2.5** (`linMatRank_eq_subspaceRank` and `linMatBlowupRank_eq_subspaceBlowupRank`)
     and bridges directly to `DerksenMakamMatrixSemiInvariantsCore.kronPencilEval`,
     `BlowupRegularAt`, `InSemiInvNullCone`, and `IQSArbitraryCharNonCommRankCore.MatrixSpace`,
     `InMatrixSpan`, `IsCShrunk`, and `wongSeq_limit_shrunk_of_contained`.
2. **Repaired `Example 2.2` (`Section 2`):**
   - Bridges the `3 × 3` skew-symmetric linear matrix of Example 2.2 to
     `DerksenMakamMatrixSemiInvariantsCore.skew3Tuple`, proving exact block evaluation
     (`[-A_2, -A_3, 0]` in the bottom row) and formally refuting the printed substitution typo
     `[-A_3, -A_2, 0]` whenever `A_2 ≠ A_3`.
3. **Block-Diagonal Rank Additivity, Unit Equivalence, and `GL_d`-Invariance (`Section 3`):**
   - Proves `rank_fromBlocks_diag`, `rank_one_kronecker`, left/right unit invariance of matrix
     rank, and `GL_d` left-scaling invariance `linMatEval_rank_left_unit`.
4. **Ring of Matrix Functions, Higman Linearizations, `Proposition 3.2`, `Corollary 3.3`, and
   `r = 0` Boundary Necessity (`Section 4`):**
   - Defines the non-commutative polynomial evaluation algebra homomorphism
     `ncEval : FreeAlgebra K (Fin m) →ₐ[K] ((Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K)`,
     the Higman normal form `higmanNormalForm s d M`, block equivalence `IsBlockEquivalent`,
     Higman linearizations `IsHigmanLinearizationAt` / `IsHigmanLinearization`, and the `t_0`-padded
     linear matrix `padLinMat L r` (`D_{f,r}`).
   - Proves **Proposition 3.2** (`d * (s + r - 1) < rk(D_{f,r}^{d,d}) < d * (s + r)` and
     `¬ d ∣ rk(D_{f,r}^{d,d})` for every `r ≥ 1`), **Corollary 3.3**
     (`¬ SatisfiesRegularityAt (subspaceOfLinMat (padLinMat L r)) d`), and the sharp `r = 0`
     necessity theorem (`prop32_requires_r_pos`) showing that padding `r ≥ 1` is indispensable.
-/

set_option autoImplicit false

namespace PNP.DM20BlowupRegularityCore

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore

/-! ## Section 1: Linear Matrices, Matrix Subspaces, Blow-Ups, and Anchor Bridges -/

/-- A `p × q` linear matrix `L(t_1, …, t_m) = t_1 X_1 + ⋯ + t_m X_m` in `m` indeterminates over
a ring `R` (Definition 2.1). For square `n × n` matrices, `LinMat R m n n` is definitionally equal
to `MatrixTuple R m n` and `MatrixSpace R m n`. -/
abbrev LinMat (R : Type*) (m p q : ℕ) : Type _ :=
  Fin m → Matrix (Fin p) (Fin q) R

/-- Specialization of a linear matrix `L` at a scalar tuple `a : Fin m → R`:
`L(a_1, …, a_m) = ∑_i a_i • L_i`. -/
def linMatScalarEval {R : Type*} [Semiring R] {m p q : ℕ}
    (L : LinMat R m p q) (a : Fin m → R) : Matrix (Fin p) (Fin q) R :=
  ∑ i : Fin m, a i • L i

/-- Matrix substitution / `(r, s)`-blow-up evaluation of a linear matrix `L` at an `m`-tuple of
`r × s` matrices `A`: `L(A_1, …, A_m) = ∑_i L_i ⊗ A_i`. -/
def linMatEval {R : Type*} [Semiring R] {m p q r s : ℕ}
    (L : LinMat R m p q) (A : Fin m → Matrix (Fin r) (Fin s) R) :
    Matrix (Fin p × Fin r) (Fin q × Fin s) R :=
  ∑ i : Fin m, L i ⊗ₖ A i

/-- For square linear matrices `L : MatrixSpace R m n` and `d × d` evaluations `B`,
`linMatEval L B` coincides definitionally with `DerksenMakamMatrixSemiInvariantsCore.kronPencilEval`. -/
theorem linMatEval_eq_kronPencilEval {R : Type*} [Semiring R] {m n d : ℕ}
    (L : MatrixSpace R m n) (B : MatrixTuple R m d) :
    linMatEval L B = kronPencilEval L B :=
  rfl

/-- A linear subspace `X ⊆ Mat_{p,q}(K)` of `p × q` matrices over a field `K`. -/
abbrev LinearMatrixSubspace (K : Type*) [Field K] (p q : ℕ) : Type _ :=
  Submodule K (Matrix (Fin p) (Fin q) K)

/-- The linear subspace `X_L ⊆ Mat_{p,q}(K)` parametrized by a linear matrix `L` (Section 2). -/
def subspaceOfLinMat {K : Type*} [Field K] {m p q : ℕ}
    (L : LinMat K m p q) : LinearMatrixSubspace K p q :=
  Submodule.span K (Set.range L)

/-- Membership characterization of `subspaceOfLinMat L`: `M ∈ X_L` iff `M = L(a_1, …, a_m)` for
some scalars `a : Fin m → K`. -/
theorem mem_subspaceOfLinMat_iff {K : Type*} [Field K] {m p q : ℕ}
    (L : LinMat K m p q) (M : Matrix (Fin p) (Fin q) K) :
    M ∈ subspaceOfLinMat L ↔ ∃ a : Fin m → K, linMatScalarEval L a = M := by
  constructor
  · intro hM
    unfold subspaceOfLinMat at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨i, rfl⟩
      classical
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      unfold linMatScalarEval
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · exact ⟨0, by simp [linMatScalarEval]⟩
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      refine ⟨a + b, ?_⟩
      simp [linMatScalarEval, add_smul, Finset.sum_add_distrib]
    · rintro c _ _ ⟨a, rfl⟩
      refine ⟨fun i => c * a i, ?_⟩
      simp [linMatScalarEval, mul_smul, Finset.smul_sum]
  · rintro ⟨a, rfl⟩
    unfold linMatScalarEval subspaceOfLinMat
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Bridge to `IQSArbitraryCharNonCommRankCore.InMatrixSpan`: for square linear matrices `L`,
`M ∈ subspaceOfLinMat L ↔ InMatrixSpan L M`. -/
theorem mem_subspaceOfLinMat_iff_inMatrixSpan {K : Type*} [Field K] {m n : ℕ}
    (L : MatrixSpace K m n) (M : Matrix (Fin n) (Fin n) K) :
    M ∈ subspaceOfLinMat L ↔ InMatrixSpan L M := by
  rw [mem_subspaceOfLinMat_iff]
  unfold InMatrixSpan linMatScalarEval
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, ha.symm⟩

/-- The `(r, s)`-th tensor blow-up `X^{r,s} = X ⊗ Mat_{r,s}(K) ⊆ Mat_{pr,qs}(K)` of a linear
matrix subspace `X` (Definition 1.2). -/
def blowupSubspace {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) (r s : ℕ) :
    Submodule K (Matrix (Fin p × Fin r) (Fin q × Fin s) K) :=
  Submodule.span K { M | ∃ A ∈ X, ∃ B : Matrix (Fin r) (Fin s) K, M = A ⊗ₖ B }

private theorem kronecker_add_left {R : Type*} [Semiring R] {p q r s : ℕ}
    (A₁ A₂ : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin r) (Fin s) R) :
    (A₁ + A₂) ⊗ₖ B = A₁ ⊗ₖ B + A₂ ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, add_mul]

private theorem kronecker_add_right {R : Type*} [Semiring R] {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (B₁ B₂ : Matrix (Fin r) (Fin s) R) :
    A ⊗ₖ (B₁ + B₂) = A ⊗ₖ B₁ + A ⊗ₖ B₂ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, mul_add]

private theorem kronecker_smul_left {R : Type*} [CommSemiring R] {p q r s : ℕ}
    (c : R) (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin r) (Fin s) R) :
    (c • A) ⊗ₖ B = A ⊗ₖ (c • B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kronecker_smul_eq {R : Type*} [CommSemiring R] {p q r s : ℕ}
    (c : R) (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin r) (Fin s) R) :
    c • (A ⊗ₖ B) = A ⊗ₖ (c • B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem kronecker_sum_left {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {p q r s : ℕ} (S : Finset ι) (f : ι → Matrix (Fin p) (Fin q) R)
    (B : Matrix (Fin r) (Fin s) R) :
    (∑ i ∈ S, f i) ⊗ₖ B = ∑ i ∈ S, f i ⊗ₖ B := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Exact characterization of the `(r, s)` blow-up of a parametrized subspace `X_L`:
`M ∈ (subspaceOfLinMat L)^{r,s}` iff `M = linMatEval L A` for some `A : Fin m → Mat_{r,s}(K)`. -/
theorem mem_blowupSubspace_subspaceOfLinMat_iff {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) (M : Matrix (Fin p × Fin r) (Fin q × Fin s) K) :
    M ∈ blowupSubspace (subspaceOfLinMat L) r s ↔
      ∃ A : Fin m → Matrix (Fin r) (Fin s) K, linMatEval L A = M := by
  constructor
  · intro hM
    unfold blowupSubspace at hM
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨X, hX, B, rfl⟩
      obtain ⟨a, rfl⟩ := (mem_subspaceOfLinMat_iff L X).mp hX
      refine ⟨fun i => a i • B, ?_⟩
      unfold linMatEval linMatScalarEval
      rw [kronecker_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (kronecker_smul_left (a i) (L i) B).symm
    · refine ⟨fun _ => 0, ?_⟩
      unfold linMatEval
      refine Finset.sum_eq_zero fun i _ => ?_
      ext ⟨a, c⟩ ⟨b, d⟩
      simp [Matrix.kroneckerMap_apply]
    · rintro _ _ _ _ ⟨A₁, rfl⟩ ⟨A₂, rfl⟩
      refine ⟨fun i => A₁ i + A₂ i, ?_⟩
      unfold linMatEval
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => kronecker_add_right (L i) (A₁ i) (A₂ i)
    · rintro c _ _ ⟨A, rfl⟩
      refine ⟨fun i => c • A i, ?_⟩
      unfold linMatEval
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => (kronecker_smul_eq c (L i) (A i)).symm
  · rintro ⟨A, rfl⟩
    unfold linMatEval blowupSubspace
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
    exact ⟨L i, Submodule.subset_span ⟨i, rfl⟩, A i, rfl⟩

/-- Matrix rank is always bounded above by the number of rows. -/
theorem matrix_rank_le_card_rows {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β K) : M.rank ≤ Fintype.card α := by
  have hle := Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw [Module.finrank_pi] at hle
  exact hle

/-- Matrix rank is bounded above by the number of columns. -/
theorem matrix_rank_le_card_cols {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β K) : M.rank ≤ Fintype.card β := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  have hrank : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
  omega

/-- The rank `rk(X) = max { rk(M) | M ∈ X }` of a linear subspace of matrices `X ⊆ Mat_{p,q}(K)`
(Definition 1.1). -/
noncomputable def subspaceRank {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) : ℕ :=
  sSup { k : ℕ | ∃ M ∈ X, M.rank = k }

private theorem subspaceRank_set_bddAbove {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) :
    BddAbove { k : ℕ | ∃ M ∈ X, M.rank = k } := by
  refine ⟨p, ?_⟩
  rintro k ⟨M, _, rfl⟩
  simpa [Fintype.card_fin] using matrix_rank_le_card_rows M

private theorem subspaceRank_set_nonempty {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) :
    { k : ℕ | ∃ M ∈ X, M.rank = k }.Nonempty :=
  ⟨(0 : Matrix (Fin p) (Fin q) K).rank, 0, X.zero_mem, rfl⟩

/-- Every matrix `M ∈ X` has rank at most `subspaceRank X`. -/
theorem rank_le_subspaceRank {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) {M : Matrix (Fin p) (Fin q) K} (hM : M ∈ X) :
    M.rank ≤ subspaceRank X :=
  le_csSup (subspaceRank_set_bddAbove X) ⟨M, hM, rfl⟩

/-- The maximum rank `subspaceRank X` is attained by some matrix `M ∈ X`. -/
theorem exists_mem_rank_eq_subspaceRank {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) :
    ∃ M ∈ X, M.rank = subspaceRank X :=
  Nat.sSup_mem (subspaceRank_set_nonempty X) (subspaceRank_set_bddAbove X)

/-- Upper-bound characterization of `subspaceRank X`: `rk(X) ≤ b ↔ ∀ M ∈ X, rk(M) ≤ b`. -/
theorem subspaceRank_le_iff {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) (b : ℕ) :
    subspaceRank X ≤ b ↔ ∀ M ∈ X, M.rank ≤ b := by
  constructor
  · intro h M hM
    exact le_trans (rank_le_subspaceRank X hM) h
  · intro h
    obtain ⟨M, hM, hEq⟩ := exists_mem_rank_eq_subspaceRank X
    rw [← hEq]
    exact h M hM

/-- Strict upper-bound characterization of `subspaceRank X`: `rk(X) < b ↔ ∀ M ∈ X, rk(M) < b`. -/
theorem subspaceRank_lt_iff {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) (b : ℕ) :
    subspaceRank X < b ↔ ∀ M ∈ X, M.rank < b := by
  constructor
  · intro h M hM
    exact lt_of_le_of_lt (rank_le_subspaceRank X hM) h
  · intro h
    obtain ⟨M, hM, hEq⟩ := exists_mem_rank_eq_subspaceRank X
    rw [← hEq]
    exact h M hM

/-- The `(r, s)`-th blow-up rank `rk(X^{r,s})` of a linear matrix subspace `X`. -/
noncomputable def subspaceBlowupRank {K : Type*} [Field K] {p q : ℕ}
    (X : LinearMatrixSubspace K p q) (r s : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ M ∈ blowupSubspace X r s, M.rank = k }

private theorem blowupRank_set_bddAbove {K : Type*} [Field K] {p q r s : ℕ}
    (X : LinearMatrixSubspace K p q) :
    BddAbove { k : ℕ | ∃ M ∈ blowupSubspace X r s, M.rank = k } := by
  refine ⟨p * r, ?_⟩
  rintro k ⟨M, _, rfl⟩
  simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows M

private theorem blowupRank_set_nonempty {K : Type*} [Field K] {p q r s : ℕ}
    (X : LinearMatrixSubspace K p q) :
    { k : ℕ | ∃ M ∈ blowupSubspace X r s, M.rank = k }.Nonempty :=
  ⟨(0 : Matrix (Fin p × Fin r) (Fin q × Fin s) K).rank, 0, (blowupSubspace X r s).zero_mem, rfl⟩

/-- The rank `rk(L) = max { rk(L(a_1, …, a_m)) | a_i ∈ K }` of a linear matrix `L`
(Definition 2.3). -/
noncomputable def linMatRank {K : Type*} [Field K] {m p q : ℕ}
    (L : LinMat K m p q) : ℕ :=
  sSup { k : ℕ | ∃ a : Fin m → K, (linMatScalarEval L a).rank = k }

/-- The `(r, s)`-th blow-up rank `rk(L^{r,s}) = max { rk(L(A_1, …, A_m)) | A_i ∈ Mat_{r,s}(K) }`
of a linear matrix `L` (Definition 2.4). -/
noncomputable def linMatBlowupRank {K : Type*} [Field K] {m p q : ℕ}
    (L : LinMat K m p q) (r s : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank = k }

private theorem linMatBlowupRank_set_bddAbove {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) :
    BddAbove { k : ℕ | ∃ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank = k } := by
  refine ⟨p * r, ?_⟩
  rintro k ⟨A, rfl⟩
  simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows (linMatEval L A)

private theorem linMatBlowupRank_set_nonempty {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) :
    { k : ℕ | ∃ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank = k }.Nonempty :=
  ⟨(linMatEval L (fun _ => 0)).rank, fun _ => 0, rfl⟩

/-- Every evaluation `linMatEval L A` has rank at most `linMatBlowupRank L r s`. -/
theorem rank_linMatEval_le_linMatBlowupRank {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) (A : Fin m → Matrix (Fin r) (Fin s) K) :
    (linMatEval L A).rank ≤ linMatBlowupRank L r s :=
  le_csSup (linMatBlowupRank_set_bddAbove L) ⟨A, rfl⟩

/-- `linMatBlowupRank L r s` is attained by some matrix tuple `A`. -/
theorem exists_eval_rank_eq_linMatBlowupRank {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) :
    ∃ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank = linMatBlowupRank L r s :=
  Nat.sSup_mem (linMatBlowupRank_set_nonempty L) (linMatBlowupRank_set_bddAbove L)

/-- Upper-bound characterization of `linMatBlowupRank L r s`. -/
theorem linMatBlowupRank_le_iff {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) (b : ℕ) :
    linMatBlowupRank L r s ≤ b ↔
      ∀ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank ≤ b := by
  constructor
  · intro h A
    exact le_trans (rank_linMatEval_le_linMatBlowupRank L A) h
  · intro h
    obtain ⟨A, hA⟩ := exists_eval_rank_eq_linMatBlowupRank (r := r) (s := s) L
    rw [← hA]
    exact h A

/-- Strict upper-bound characterization of `linMatBlowupRank L r s`. -/
theorem linMatBlowupRank_lt_iff {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) (b : ℕ) :
    linMatBlowupRank L r s < b ↔
      ∀ A : Fin m → Matrix (Fin r) (Fin s) K, (linMatEval L A).rank < b := by
  constructor
  · intro h A
    exact lt_of_le_of_lt (rank_linMatEval_le_linMatBlowupRank L A) h
  · intro h
    obtain ⟨A, hA⟩ := exists_eval_rank_eq_linMatBlowupRank (r := r) (s := s) L
    rw [← hA]
    exact h A

/-- **Remark 2.5 (Part 1):** The rank of a linear matrix `L` equals the rank of its parametrized
subspace `X_L`. -/
theorem linMatRank_eq_subspaceRank {K : Type*} [Field K] {m p q : ℕ}
    (L : LinMat K m p q) :
    linMatRank L = subspaceRank (subspaceOfLinMat L) := by
  unfold linMatRank subspaceRank
  congr 1
  ext k
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨linMatScalarEval L a, (mem_subspaceOfLinMat_iff L _).mpr ⟨a, rfl⟩, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_subspaceOfLinMat_iff L M).mp hM
    exact ⟨a, rfl⟩

/-- **Remark 2.5 (Part 2):** The `(r, s)` blow-up rank of a linear matrix `L` equals the `(r, s)`
blow-up rank of its parametrized subspace `X_L`. -/
theorem linMatBlowupRank_eq_subspaceBlowupRank {K : Type*} [Field K] {m p q r s : ℕ}
    (L : LinMat K m p q) :
    linMatBlowupRank L r s = subspaceBlowupRank (subspaceOfLinMat L) r s := by
  unfold linMatBlowupRank subspaceBlowupRank
  congr 1
  ext k
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨linMatEval L A, (mem_blowupSubspace_subspaceOfLinMat_iff L _).mpr ⟨A, rfl⟩, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨A, rfl⟩ := (mem_blowupSubspace_subspaceOfLinMat_iff L M).mp hM
    exact ⟨A, rfl⟩

/-- The Ivanyos–Qiao–Subrahmanyam regularity condition at blow-up dimension `d` (Theorem 1.3):
`d ∣ rk(X^{d,d})`. -/
def SatisfiesRegularityAt {K : Type*} [Field K] {n : ℕ}
    (X : LinearMatrixSubspace K n n) (d : ℕ) : Prop :=
  d ∣ subspaceBlowupRank X d d

/-- Over any field `K`, a square matrix `M : Matrix α α K` has full rank `Fintype.card α` iff
its determinant is nonzero (`M.det ≠ 0`). -/
theorem matrix_rank_eq_card_iff_det_ne_zero {K : Type*} [Field K] {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    M.rank = Fintype.card α ↔ M.det ≠ 0 := by
  constructor
  · intro hrank hdet
    have hnot : ¬ IsUnit M.det := by rw [hdet]; exact not_isUnit_zero
    have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hsurj : Function.Surjective M.mulVecLin :=
        LinearMap.injective_iff_surjective.mp hinj
      let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
      let N : Matrix α α K := Matrix.toLin'.symm e.symm.toLinearMap
      have hmul : N * M = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun v => funext fun i => ?_
        have hcomp : (e.symm.toLinearMap.comp M.mulVecLin) v = v := e.left_inv v
        have hv := congrFun hcomp i
        simpa [N, Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_apply] using hv
      have hdet_mul : N.det * M.det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact hnot (isUnit_iff_exists_inv'.mpr ⟨N.det, hdet_mul⟩)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
      by_contra h0
      exact hker_ne (Submodule.finrank_eq_zero.mp (by omega))
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi] at hrn
    have hrank' : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
    omega
  · intro hdet
    by_contra hne
    have hle := matrix_rank_le_card_rows M
    have hlt : M.rank < Fintype.card α := Nat.lt_of_le_of_ne hle hne
    exact hdet (det_eq_zero_of_rank_lt hlt)

/-- Strict rank deficiency characterization: `M.rank < Fintype.card α ↔ M.det = 0`. -/
theorem matrix_rank_lt_card_iff_det_eq_zero {K : Type*} [Field K] {α : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α α K) :
    M.rank < Fintype.card α ↔ M.det = 0 := by
  have hle := matrix_rank_le_card_rows M
  constructor
  · exact det_eq_zero_of_rank_lt
  · intro hdet
    have hne : M.rank ≠ Fintype.card α := fun h =>
      (matrix_rank_eq_card_iff_det_ne_zero M).mp h hdet
    exact Nat.lt_of_le_of_ne hle hne

/-- **Section 1.2 Invariant-Theoretic Bridge (`DerksenMakamMatrixSemiInvariantsCore`):**
a square matrix tuple `L` is blow-up regular at dimension `d` iff `rk(L^{d,d}) = n * d`. -/
theorem blowupRegularAt_iff_linMatBlowupRank_eq {K : Type*} [Field K] {m n d : ℕ}
    (L : MatrixSpace K m n) :
    BlowupRegularAt L d ↔ linMatBlowupRank L d d = n * d := by
  constructor
  · rintro ⟨B, hB⟩
    have hrank : (linMatEval L B).rank = n * d := by
      rw [linMatEval_eq_kronPencilEval]
      have hcard : Fintype.card (Fin n × Fin d) = n * d := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [← hcard]
      exact (matrix_rank_eq_card_iff_det_ne_zero _).mpr hB
    have hle : linMatBlowupRank L d d ≤ n * d := by
      rw [linMatBlowupRank_le_iff]
      intro A
      simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows (linMatEval L A)
    have hge := rank_linMatEval_le_linMatBlowupRank L B
    omega
  · intro heq
    obtain ⟨B, hB⟩ := exists_eval_rank_eq_linMatBlowupRank (r := d) (s := d) L
    refine ⟨B, ?_⟩
    unfold semiInvariantDet
    rw [← linMatEval_eq_kronPencilEval]
    have hcard : Fintype.card (Fin n × Fin d) = n * d := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (matrix_rank_eq_card_iff_det_ne_zero _).mp (by rw [hB, heq, hcard])

/-- **Null-Cone Bridge:** `L` lies in the `SL_n × SL_n` semi-invariant null cone iff every
positive blow-up `L^{d,d}` (`d ≥ 1`) is rank-deficient (`rk(L^{d,d}) < n * d`). -/
theorem inSemiInvNullCone_iff_linMatBlowupRank_lt {K : Type*} [Field K] {m n : ℕ}
    (L : MatrixSpace K m n) :
    InSemiInvNullCone L ↔ ∀ d : ℕ, 1 ≤ d → linMatBlowupRank L d d < n * d := by
  rw [inSemiInvNullCone_iff_not_blowupRegular]
  refine forall₂_congr fun d _ => ?_
  rw [blowupRegularAt_iff_linMatBlowupRank_eq]
  have hle : linMatBlowupRank L d d ≤ n * d := by
    rw [linMatBlowupRank_le_iff]
    intro A
    simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows (linMatEval L A)
  omega

/-- **Bridge to `IQSArbitraryCharNonCommRankCore.IsCShrunk`:** any `c`-shrunk subspace `V` caps
the `(d, d)` blow-up rank of `X_L` via `rk(X_L^{d,d}) + d * c ≤ n * d`. -/
theorem cShrunk_implies_subspaceBlowupRank_le {K : Type*} [Field K] {m n d c : ℕ}
    (L : MatrixSpace K m n) {V : Submodule K (Fin n → K)} (hsh : IsCShrunk L V c) :
    subspaceBlowupRank (subspaceOfLinMat L) d d + d * c ≤ n * d := by
  rw [← linMatBlowupRank_eq_subspaceBlowupRank]
  obtain ⟨B, hB⟩ := exists_eval_rank_eq_linMatBlowupRank (r := d) (s := d) L
  rw [← hB, linMatEval_eq_kronPencilEval]
  exact cShrunk_implies_blowup_rank_le L B hsh

/-- **Bridge to `IQSArbitraryCharNonCommRankCore.wongSeq_limit_shrunk_of_contained`:** whenever
the stabilized second Wong subspace maps into `range A₀`, every blow-up rank of `X_L` is bounded
above by `d * A₀.rank`. -/
theorem wongSeq_limit_caps_subspaceBlowupRank {K : Type*} [Field K] {m n d : ℕ}
    (hn : 1 ≤ n) (L : MatrixSpace K m n) (A₀ : Matrix (Fin n) (Fin n) K)
    (hcont : imageSubspace L (wongSeq L A₀ n) ≤ LinearMap.range A₀.mulVecLin) :
    subspaceBlowupRank (subspaceOfLinMat L) d d ≤ d * A₀.rank := by
  rw [← linMatBlowupRank_eq_subspaceBlowupRank, linMatBlowupRank_le_iff]
  intro B
  rw [linMatEval_eq_kronPencilEval]
  exact (wongSeq_limit_shrunk_of_contained hn L A₀ hcont).2.2 d B

/-! ## Section 2: Repaired `Example 2.2` (`3 × 3` Skew-Symmetric Linear Matrix) -/

/-- The `3 × 3` skew-symmetric linear matrix `L(t_1, t_2, t_3)` of Example 2.2, coinciding with
`DerksenMakamMatrixSemiInvariantsCore.skew3Tuple`. -/
abbrev example22LinMat (R : Type*) [Ring R] : LinMat R 3 3 3 :=
  skew3Tuple R

/-- Every scalar specialization `L(a_1, a_2, a_3)` of Example 2.2 is skew-symmetric with zero
diagonal (`Mᵀ = -M` and `M i i = 0`), and every such `3 × 3` matrix arises uniquely this way. -/
theorem example22_scalarEval_skew_iff {R : Type*} [Ring R] (M : Matrix (Fin 3) (Fin 3) R) :
    (∃ a : Fin 3 → R, linMatScalarEval (example22LinMat R) a = M) ↔
      (Mᵀ = -M ∧ ∀ i : Fin 3, M i i = 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, linMatScalarEval,
        Fin.sum_univ_three, example22LinMat, skew3Tuple]
      fin_cases i <;> fin_cases j <;> simp
    · intro i
      simp only [linMatScalarEval, Fin.sum_univ_three, example22LinMat, skew3Tuple]
      fin_cases i <;> simp
  · rintro ⟨hskew, hdiag⟩
    refine ⟨![M 0 1, M 0 2, M 1 2], ?_⟩
    ext i j
    have h10 : M 1 0 = -M 0 1 := by simpa using congrFun (congrFun hskew 0) 1
    have h20 : M 2 0 = -M 0 2 := by simpa using congrFun (congrFun hskew 0) 2
    have h21 : M 2 1 = -M 1 2 := by simpa using congrFun (congrFun hskew 1) 2
    simp only [linMatScalarEval, Fin.sum_univ_three, example22LinMat, skew3Tuple]
    fin_cases i <;> fin_cases j <;> simp [hdiag 0, hdiag 1, hdiag 2, h10, h20, h21]

/-- **Repaired `Example 2.2` Block Substitution:** `linMatEval (example22LinMat R) A` has bottom
block row `[-A 1, -A 2, 0]` (`[-A_2, -A_3, 0]` in 1-based notation), preserving block
skew-symmetry. -/
theorem example22_eval_repaired {R : Type*} [Ring R] {r s : ℕ}
    (A : Fin 3 → Matrix (Fin r) (Fin s) R) (p : Fin 3 × Fin r) (q : Fin 3 × Fin s) :
    linMatEval (example22LinMat R) A p q =
      match p.1.val, q.1.val with
      | 0, 1 => A 0 p.2 q.2
      | 0, 2 => A 1 p.2 q.2
      | 1, 0 => -(A 0 p.2 q.2)
      | 1, 2 => A 2 p.2 q.2
      | 2, 0 => -(A 1 p.2 q.2)
      | 2, 1 => -(A 2 p.2 q.2)
      | _, _ => 0 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [linMatEval, Matrix.sum_apply, Fin.sum_univ_three, Matrix.kroneckerMap_apply,
    example22LinMat, skew3Tuple]
  fin_cases i <;> fin_cases j <;> simp

/-- The published bottom-row typo in `Example 2.2`, which writes `[-A_3, -A_2, 0]` instead of
`[-A_2, -A_3, 0]`. -/
def example22PrintedEval {R : Type*} [Ring R] {r s : ℕ}
    (A : Fin 3 → Matrix (Fin r) (Fin s) R) :
    Matrix (Fin 3 × Fin r) (Fin 3 × Fin s) R :=
  Matrix.of fun p q =>
    match p.1.val, q.1.val with
    | 0, 1 => A 0 p.2 q.2
    | 0, 2 => A 1 p.2 q.2
    | 1, 0 => -(A 0 p.2 q.2)
    | 1, 2 => A 2 p.2 q.2
    | 2, 0 => -(A 2 p.2 q.2)
    | 2, 1 => -(A 1 p.2 q.2)
    | _, _ => 0

/-- **Formal Refutation of the Published `Example 2.2` Bottom-Row Substitution:**
`example22PrintedEval A` agrees with `linMatEval (example22LinMat R) A` iff `A 1 = A 2`, and fails
on an explicit `1 × 1` witness over every nontrivial ring `R`. -/
theorem example22_printed_erratum {R : Type*} [Ring R] [Nontrivial R] :
    (∀ {r s : ℕ} (A : Fin 3 → Matrix (Fin r) (Fin s) R),
      example22PrintedEval A = linMatEval (example22LinMat R) A ↔ A 1 = A 2) ∧
    (∃ A : Fin 3 → Matrix (Fin 1) (Fin 1) R,
      example22PrintedEval A ≠ linMatEval (example22LinMat R) A) := by
  have hiff : ∀ {r s : ℕ} (A : Fin 3 → Matrix (Fin r) (Fin s) R),
      example22PrintedEval A = linMatEval (example22LinMat R) A ↔ A 1 = A 2 := by
    intro r s A
    constructor
    · intro h
      ext a b
      have h20 := congrFun (congrFun h (⟨2, by decide⟩, a)) (⟨0, by decide⟩, b)
      rw [example22_eval_repaired] at h20
      simp only [example22PrintedEval, Matrix.of_apply] at h20
      exact (neg_inj.mp h20).symm
    · intro h12
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [example22_eval_repaired]
      simp only [example22PrintedEval, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [h12]
  refine ⟨hiff, ?_⟩
  let A : Fin 3 → Matrix (Fin 1) (Fin 1) R :=
    ![0, Matrix.of fun _ _ => (1 : R), 0]
  refine ⟨A, ?_⟩
  intro h
  rw [hiff] at h
  have h00 : (1 : R) = 0 := congrFun (congrFun h 0) 0
  exact one_ne_zero h00

/-! ## Section 3: Block-Diagonal Rank Additivity, Unit Equivalence, and `GL_d`-Invariance -/

/-- Multiplying on the left by an invertible matrix preserves matrix rank. -/
theorem rank_mul_left_isUnit {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {P : Matrix α α K} (hP : IsUnit P) (M : Matrix α β K) :
    (P * M).rank = M.rank := by
  obtain ⟨u, rfl⟩ := hP
  let e : (α → K) ≃ₗ[K] (α → K) :=
    { toFun := u.val.mulVec
      invFun := u.inv.mulVec
      left_inv := fun v => by
        rw [Matrix.mulVec_mulVec, u.inv_val, Matrix.one_mulVec]
      right_inv := fun v => by
        rw [Matrix.mulVec_mulVec, u.val_inv, Matrix.one_mulVec]
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun c x => Matrix.mulVec_smul _ c x }
  have hcomp : (u.val * M).mulVecLin = e.toLinearMap.comp M.mulVecLin := by
    ext v i
    simp [e, Matrix.mulVec_mulVec]
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq e (LinearMap.range M.mulVecLin)

/-- Multiplying on the right by an invertible matrix preserves matrix rank. -/
theorem rank_mul_right_isUnit {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (M : Matrix α β K) {Q : Matrix β β K} (hQ : IsUnit Q) :
    (M * Q).rank = M.rank := by
  obtain ⟨u, rfl⟩ := hQ
  have hrange : LinearMap.range (M * u.val).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨u.val.mulVec x, by rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨u.inv.mulVec x, ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, u.val_inv, Matrix.mul_one]
  unfold Matrix.rank
  rw [hrange]

/-- Two matrices `M, N` are unit-equivalent (`IsBlockEquivalent`) if `P * M * Q = N` for invertible
matrices `P, Q`. -/
def IsBlockEquivalent {R : Type*} [Semiring R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M N : Matrix α β R) : Prop :=
  ∃ (P : Matrix α α R) (Q : Matrix β β R), IsUnit P ∧ IsUnit Q ∧ P * M * Q = N

/-- Unit-equivalent matrices over any field have identical rank. -/
theorem IsBlockEquivalent.rank_eq {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M N : Matrix α β K} (h : IsBlockEquivalent M N) :
    M.rank = N.rank := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := h
  rw [rank_mul_right_isUnit _ hQ, rank_mul_left_isUnit hP]

/-- Over a commutative ring `R`, a square matrix is a unit iff its determinant is a unit. -/
theorem isUnit_matrix_of_isUnit_det {R : Type*} [CommRing R] {α : Type*}
    [Fintype α] [DecidableEq α] {P : Matrix α α R} (hP : IsUnit P.det) :
    IsUnit P :=
  (Matrix.isUnit_iff_isUnit_det P).mpr hP

/-- **Block-Diagonal Rank Additivity (`rank_fromBlocks_diag`):**
over any field `K`, `rank(fromBlocks A 0 0 B) = rank(A) + rank(B)`. -/
theorem rank_fromBlocks_diag {K : Type*} [Field K] {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (A : Matrix α₁ β₁ K) (B : Matrix α₂ β₂ K) :
    (Matrix.fromBlocks A (0 : Matrix α₁ β₂ K) (0 : Matrix α₂ β₁ K) B).rank =
      A.rank + B.rank := by
  let M := Matrix.fromBlocks A (0 : Matrix α₁ β₂ K) (0 : Matrix α₂ β₁ K) B
  have hmul : ∀ v : β₁ ⊕ β₂ → K,
      M.mulVec v = Sum.elim (A.mulVec (v ∘ Sum.inl)) (B.mulVec (v ∘ Sum.inr)) := by
    intro v
    funext x
    cases x with
    | inl i =>
        simp [M, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec]
    | inr j =>
        simp [M, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec]
  let e : (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) ≃ₗ[K]
      LinearMap.range M.mulVecLin :=
    { toFun := fun p =>
        ⟨Sum.elim p.1.1 p.2.1, by
          obtain ⟨v₁, hv₁⟩ := p.1.2
          obtain ⟨v₂, hv₂⟩ := p.2.2
          refine ⟨Sum.elim v₁ v₂, ?_⟩
          show M.mulVec (Sum.elim v₁ v₂) = Sum.elim p.1.1 p.2.1
          rw [hmul]
          funext x
          cases x with
          | inl i => exact congrFun hv₁ i
          | inr j => exact congrFun hv₂ j⟩
      invFun := fun y =>
        (⟨y.1 ∘ Sum.inl, by
            obtain ⟨v, hv⟩ := y.2
            refine ⟨v ∘ Sum.inl, ?_⟩
            funext i
            have hvi := congrFun (hmul v) (Sum.inl i)
            have hyi := congrFun hv (Sum.inl i)
            simpa [Matrix.mulVecLin_apply] using hvi.symm.trans hyi⟩,
         ⟨y.1 ∘ Sum.inr, by
            obtain ⟨v, hv⟩ := y.2
            refine ⟨v ∘ Sum.inr, ?_⟩
            funext j
            have hvj := congrFun (hmul v) (Sum.inr j)
            have hyj := congrFun hv (Sum.inr j)
            simpa [Matrix.mulVecLin_apply] using hvj.symm.trans hyj⟩)
      left_inv := fun ⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩ => by
        ext i <;> rfl
      right_inv := fun ⟨y, _⟩ => by
        apply Subtype.ext
        funext x
        cases x <;> rfl
      map_add' := fun p q => by
        apply Subtype.ext
        funext x
        cases x <;> rfl
      map_smul' := fun c p => by
        apply Subtype.ext
        funext x
        cases x <;> rfl }
  unfold Matrix.rank
  rw [← e.finrank_eq, Module.finrank_prod]

/-- Rank of a block-diagonal Kronecker identity `I_r ⊗ A`:
`rank((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ A) = r * A.rank`. -/
theorem rank_one_kronecker {K : Type*} [Field K] {p q : ℕ}
    (r : ℕ) (A : Matrix (Fin p) (Fin q) K) :
    ((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ A).rank = r * A.rank := by
  induction r with
  | zero =>
      have h0 : ((1 : Matrix (Fin 0) (Fin 0) K) ⊗ₖ A).rank ≤ 0 := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          matrix_rank_le_card_rows ((1 : Matrix (Fin 0) (Fin 0) K) ⊗ₖ A)
      omega
  | succ k ih =>
      let eR : Fin (k + 1) × Fin p ≃ Fin p ⊕ (Fin k × Fin p) :=
        { toFun := fun x =>
            Fin.cases (Sum.inl x.2) (fun j => Sum.inr (j, x.2)) x.1
          invFun := Sum.elim (fun a => (0, a)) (fun y => (y.1.succ, y.2))
          left_inv := fun ⟨i, a⟩ => by
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          right_inv := fun x => by
            cases x with
            | inl a => rfl
            | inr y => rfl }
      let eC : Fin (k + 1) × Fin q ≃ Fin q ⊕ (Fin k × Fin q) :=
        { toFun := fun x =>
            Fin.cases (Sum.inl x.2) (fun j => Sum.inr (j, x.2)) x.1
          invFun := Sum.elim (fun b => (0, b)) (fun y => (y.1.succ, y.2))
          left_inv := fun ⟨i, b⟩ => by
            cases i using Fin.cases with
            | zero => rfl
            | succ j => rfl
          right_inv := fun x => by
            cases x with
            | inl b => rfl
            | inr y => rfl }
      have hre : Matrix.reindex eR eC ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) ⊗ₖ A) =
          Matrix.fromBlocks A 0 0 ((1 : Matrix (Fin k) (Fin k) K) ⊗ₖ A) := by
        ext x y
        cases x with
        | inl a =>
            cases y with
            | inl b => simp [eR, eC, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
            | inr y =>
                simp [eR, eC, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply_ne (Fin.succ_ne_zero y.1).symm]
        | inr x =>
            cases y with
            | inl b =>
                simp [eR, eC, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply_ne (Fin.succ_ne_zero x.1)]
            | inr y =>
                simp [eR, eC, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hrank_eq : ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) ⊗ₖ A).rank =
          (Matrix.reindex eR eC ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) ⊗ₖ A)).rank :=
        (Matrix.rank_reindex eR eC _).symm
      rw [hrank_eq, hre, rank_fromBlocks_diag, ih]
      ring

/-- Left multiplication by `I_p ⊗ G` scales every substituted matrix block on the left by `G`:
`(I_p ⊗ G) * L(A_1, …, A_m) = L(G * A_1, …, G * A_m)`. -/
theorem one_kronecker_mul_linMatEval {R : Type*} [CommSemiring R] {m p q d : ℕ}
    (L : LinMat R m p q) (G : Matrix (Fin d) (Fin d) R)
    (A : Fin m → Matrix (Fin d) (Fin d) R) :
    ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ G) * linMatEval L A =
      linMatEval L (fun i => G * A i) := by
  unfold linMatEval
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **`GL_d`-Invariance of Linear-Matrix Evaluation Rank:** if `G ∈ GL_d(K)`, then
`rank(L(G * A_1, …, G * A_m)) = rank(L(A_1, …, A_m))`. -/
theorem linMatEval_rank_left_unit {K : Type*} [Field K] {m p q d : ℕ}
    (L : LinMat K m p q) {G : Matrix (Fin d) (Fin d) K} (hG : IsUnit G.det)
    (A : Fin m → Matrix (Fin d) (Fin d) K) :
    (linMatEval L (fun i => G * A i)).rank = (linMatEval L A).rank := by
  rw [← one_kronecker_mul_linMatEval]
  have hunit : IsUnit ((1 : Matrix (Fin p) (Fin p) K) ⊗ₖ G) := by
    apply isUnit_matrix_of_isUnit_det
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
    exact hG.pow _
  exact rank_mul_left_isUnit hunit _

/-! ## Section 4: Matrix Functions, Higman Linearizations, `Prop 3.2`, `Cor 3.3`, & `r = 0` Barrier -/

/-- Evaluation algebra homomorphism `ev_d : K⟨T_1, …, T_m⟩ → (Mat_{d,d}(K)^m → Mat_{d,d}(K))`
interpreting each non-commutative polynomial as a matrix function (Section 3). -/
noncomputable def ncEval {K : Type*} [CommSemiring K] (m d : ℕ) :
    FreeAlgebra K (Fin m) →ₐ[K]
      ((Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K) :=
  FreeAlgebra.lift K (fun i A => A i)

/-- Evaluating the generator `T_i` at `A` returns `A i`. -/
@[simp]
theorem ncEval_ι {K : Type*} [CommSemiring K] {m d : ℕ}
    (i : Fin m) (A : Fin m → Matrix (Fin d) (Fin d) K) :
    ncEval m d (FreeAlgebra.ι K i) A = A i := by
  unfold ncEval
  exact congrFun (FreeAlgebra.lift_ι_apply (fun j (B : Fin m → Matrix (Fin d) (Fin d) K) => B j) i) A

/-- Target block-diagonal Higman normal form `diag(I_d, …, I_d, M)` of block size `s × s`
(`1 ≤ s`) with `s - 1` identity blocks followed by `M` in the bottom-right corner (Lemma 3.1). -/
def higmanNormalForm {R : Type*} [Semiring R] (s d : ℕ)
    (M : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin s × Fin d) (Fin s × Fin d) R :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1.val + 1 = s then M p.2 q.2 else (1 : Matrix (Fin d) (Fin d) R) p.2 q.2
    else 0

/-- Exact rank of `higmanNormalForm s d M` for every `1 ≤ s`:
`rank(diag(I_d, …, I_d, M)) = d * (s - 1) + rank(M)`. -/
theorem rank_higmanNormalForm {K : Type*} [Field K] {s d : ℕ} (hs : 1 ≤ s)
    (M : Matrix (Fin d) (Fin d) K) :
    (higmanNormalForm s d M).rank = d * (s - 1) + M.rank := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  let e : Fin (k + 1) × Fin d ≃ (Fin k × Fin d) ⊕ Fin d :=
    { toFun := fun x =>
        if h : x.1.val < k then Sum.inl (⟨x.1.val, h⟩, x.2) else Sum.inr x.2
      invFun := Sum.elim (fun y => (⟨y.1.val, by omega⟩, y.2)) (fun a => (⟨k, by omega⟩, a))
      left_inv := fun ⟨i, a⟩ => by
        by_cases hi : i.val < k
        · simp [hi]
        · have hik : i.val = k := by omega
          simp only [hi, ↓reduceDIte, Sum.elim_inr]
          exact Prod.ext (Fin.ext hik.symm) rfl
      right_inv := fun x => by
        cases x with
        | inl y => simp [y.1.isLt]
        | inr a => simp }
  have hre : Matrix.reindex e e (higmanNormalForm (k + 1) d M) =
      Matrix.fromBlocks ((1 : Matrix (Fin k) (Fin k) K) ⊗ₖ (1 : Matrix (Fin d) (Fin d) K))
        0 0 M := by
    ext x y
    cases x with
    | inl x =>
        cases y with
        | inl y =>
            have hne : x.1.val + 1 ≠ k + 1 := by omega
            have hfin : (⟨x.1.val, by omega⟩ : Fin (k + 1)) = ⟨y.1.val, by omega⟩ ↔ x.1 = y.1 := by
              simp [Fin.ext_iff]
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
              Sum.elim_inl, higmanNormalForm, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.kroneckerMap_apply, hfin, hne, ↓reduceIte]
            by_cases hxy : x.1 = y.1
            · have h11 : (1 : Matrix (Fin k) (Fin k) K) x.1 y.1 = 1 := by
                rw [hxy, Matrix.one_apply_eq]
              simp [hxy, h11]
            · simp [hxy, Matrix.one_apply_ne hxy]
        | inr b =>
            have hne : (⟨x.1.val, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, higmanNormalForm, hne]
    | inr a =>
        cases y with
        | inl y =>
            have hne : (⟨k, by omega⟩ : Fin (k + 1)) ≠ ⟨y.1.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, higmanNormalForm, hne]
        | inr b =>
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, higmanNormalForm]
  have hrank_eq : (higmanNormalForm (k + 1) d M).rank =
      (Matrix.reindex e e (higmanNormalForm (k + 1) d M)).rank :=
    (Matrix.rank_reindex e e _).symm
  rw [hrank_eq, hre, rank_fromBlocks_diag, rank_one_kronecker]
  have h1 : (1 : Matrix (Fin d) (Fin d) K).rank = d := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (1 : Matrix (Fin d) (Fin d) K)).mpr
      (by rw [Matrix.det_one]; exact one_ne_zero)
    simp only [Fintype.card_fin] at h
    exact h
  rw [h1, Nat.add_sub_cancel]
  ring

/-- Predicate asserting that an `s × s` linear matrix `L(t_0, t_1, …, t_m)` is a Higman
linearization of a matrix function `f` at blow-up dimension `d`: for every `A`,
`L(I_d, A_1, …, A_m)` is block-equivalent to `diag(I_d, …, I_d, f(A_1, …, A_m))` (Lemma 3.1). -/
def IsHigmanLinearizationAt {R : Type*} [Semiring R] {m s d : ℕ}
    (L : LinMat R (m + 1) s s)
    (f : (Fin m → Matrix (Fin d) (Fin d) R) → Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ A : Fin m → Matrix (Fin d) (Fin d) R,
    IsBlockEquivalent (linMatEval L (Fin.cons 1 A)) (higmanNormalForm s d (f A))

/-- Universal Higman linearization predicate for a non-commutative polynomial
`p : FreeAlgebra K (Fin m)` across all matrix dimensions `d` (Lemma 3.1). -/
def IsHigmanLinearization {K : Type*} [CommSemiring K] {m s : ℕ}
    (L : LinMat K (m + 1) s s) (p : FreeAlgebra K (Fin m)) : Prop :=
  ∀ d : ℕ, IsHigmanLinearizationAt L (fun A => ncEval m d p A)

/-- Exact rank consequence of a Higman linearization at `t_0 = I_d`:
`rank(L(I_d, A_1, …, A_m)) = d * (s - 1) + rank(f(A_1, …, A_m))`. -/
theorem IsHigmanLinearizationAt.rank_eval_one {K : Type*} [Field K] {m s d : ℕ}
    (hs : 1 ≤ s) {L : LinMat K (m + 1) s s}
    {f : (Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K}
    (hL : IsHigmanLinearizationAt L f) (A : Fin m → Matrix (Fin d) (Fin d) K) :
    (linMatEval L (Fin.cons 1 A)).rank = d * (s - 1) + (f A).rank := by
  rw [(hL A).rank_eq, rank_higmanNormalForm hs]

/-- The `t_0`-padded linear matrix `D_{f,r} = diag(L_f, t_0, …, t_0)` of size `(s + r) × (s + r)`
(Section 3.1). Index `0` corresponds to `t_0`, and `i.succ` corresponds to `t_{i+1}`. -/
def padLinMat {R : Type*} [Semiring R] {m s : ℕ}
    (L : LinMat R (m + 1) s s) (r : ℕ) : LinMat R (m + 1) (s + r) (s + r) :=
  fun k => Matrix.of fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then L k ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if _hj : j.val < s then 0
      else if k = 0 ∧ i.val = j.val then 1 else 0

/-- Exact rank decomposition of `D_{f,r}(A_0, A_1, …, A_m)`:
`rank(D_{f,r}(A)) = rank(L(A)) + r * rank(A_0)`. -/
theorem rank_padLinMatEval {K : Type*} [Field K] {m s r d : ℕ}
    (L : LinMat K (m + 1) s s) (A : Fin (m + 1) → Matrix (Fin d) (Fin d) K) :
    (linMatEval (padLinMat L r) A).rank = (linMatEval L A).rank + r * (A 0).rank := by
  let e : Fin (s + r) × Fin d ≃ (Fin s × Fin d) ⊕ (Fin r × Fin d) :=
    { toFun := fun x =>
        if h : x.1.val < s then Sum.inl (⟨x.1.val, h⟩, x.2)
        else Sum.inr (⟨x.1.val - s, by omega⟩, x.2)
      invFun := Sum.elim
        (fun y => (⟨y.1.val, by omega⟩, y.2))
        (fun z => (⟨z.1.val + s, by omega⟩, z.2))
      left_inv := fun ⟨i, a⟩ => by
        by_cases hi : i.val < s
        · simp [hi]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      right_inv := fun x => by
        cases x with
        | inl y => simp [y.1.isLt]
        | inr z =>
            have hnot : ¬ (z.1.val + s < s) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
            exact Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl }
  have hre : Matrix.reindex e e (linMatEval (padLinMat L r) A) =
      Matrix.fromBlocks (linMatEval L A) 0 0 ((1 : Matrix (Fin r) (Fin r) K) ⊗ₖ A 0) := by
    ext x y
    cases x with
    | inl x =>
        cases y with
        | inl y =>
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
              Sum.elim_inl, linMatEval, Matrix.sum_apply, Matrix.kroneckerMap_apply,
              Matrix.fromBlocks_apply₁₁, padLinMat, Matrix.of_apply, x.1.isLt, y.1.isLt,
              ↓reduceDIte]
        | inr z =>
            have hnz : ¬ (z.1.val + s < s) := by omega
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
              Sum.elim_inl, Sum.elim_inr, linMatEval, Matrix.sum_apply, Matrix.kroneckerMap_apply,
              Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, padLinMat, Matrix.of_apply,
              x.1.isLt, hnz, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    | inr z =>
        cases y with
        | inl y =>
            have hnz : ¬ (z.1.val + s < s) := by omega
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
              Sum.elim_inl, Sum.elim_inr, linMatEval, Matrix.sum_apply, Matrix.kroneckerMap_apply,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, padLinMat, Matrix.of_apply,
              y.1.isLt, hnz, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        | inr w =>
            have hnz : ¬ (z.1.val + s < s) := by omega
            have hnw : ¬ (w.1.val + s < s) := by omega
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk,
              Sum.elim_inr, linMatEval, Matrix.sum_apply, Matrix.kroneckerMap_apply,
              Matrix.fromBlocks_apply₂₂, padLinMat, Matrix.of_apply, hnz, hnw, ↓reduceDIte]
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · by_cases hzw : z.1 = w.1
              · have h11 : (1 : Matrix (Fin r) (Fin r) K) z.1 w.1 = 1 := by
                  rw [hzw, Matrix.one_apply_eq]
                simp [hzw, h11]
              · have hne_v : z.1.val ≠ w.1.val := fun h => hzw (Fin.ext h)
                simp [hne_v, Matrix.one_apply_ne hzw]
            · intro k _ hk0
              simp [hk0]
            · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hrank_eq : (linMatEval (padLinMat L r) A).rank =
      (Matrix.reindex e e (linMatEval (padLinMat L r) A)).rank :=
    (Matrix.rank_reindex e e _).symm
  rw [hrank_eq, hre, rank_fromBlocks_diag, rank_one_kronecker]

/-- When `A 0` is invertible and `L` is a Higman linearization of `f` (`1 ≤ s`), the padded
evaluation rank satisfies
`rank(D_{f,r}(A_0, A_1, …, A_m)) = d * (s + r - 1) + rank(f(A_0⁻¹ A_1, …, A_0⁻¹ A_m))`. -/
theorem rank_padLinMatEval_of_unit {K : Type*} [Field K] {m s r d : ℕ}
    (hs : 1 ≤ s) {L : LinMat K (m + 1) s s}
    {f : (Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K}
    (hL : IsHigmanLinearizationAt L f)
    (A : Fin (m + 1) → Matrix (Fin d) (Fin d) K) (hA0 : IsUnit (A 0).det) :
    (linMatEval (padLinMat L r) A).rank =
      d * (s + r - 1) + (f (fun i => (A 0)⁻¹ * A i.succ)).rank := by
  rw [rank_padLinMatEval]
  have hinv_unit : IsUnit (A 0)⁻¹.det := by
    have hmul : (A 0)⁻¹ * A 0 = 1 := Matrix.nonsing_inv_mul (A 0) hA0
    have hdet : (A 0)⁻¹.det * (A 0).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨(A 0).det, hdet⟩
  have hscale : (linMatEval L A).rank =
      (linMatEval L (Fin.cons 1 (fun i => (A 0)⁻¹ * A i.succ))).rank := by
    rw [← linMatEval_rank_left_unit L hinv_unit A]
    congr 2
    funext k
    cases k using Fin.cases with
    | zero =>
        simp [Matrix.nonsing_inv_mul (A 0) hA0]
    | succ i =>
        simp
  have hA0_rank : (A 0).rank = d := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (A 0)).mpr hA0.ne_zero
    simpa [Fintype.card_fin] using h
  rw [hscale, hL.rank_eval_one hs, hA0_rank]
  have hsub : s + r - 1 = (s - 1) + r := by omega
  rw [hsub]
  ring

/-- Strict sandwich between consecutive multiples of `d` rules out divisibility by `d`. -/
theorem not_dvd_of_between_mul {d q k : ℕ}
    (hlo : d * q < k) (hhi : k < d * (q + 1)) : ¬ (d ∣ k) := by
  rintro ⟨t, rfl⟩
  have hlt1 : q < t := Nat.lt_of_mul_lt_mul_left hlo
  have hlt2 : t < q + 1 := Nat.lt_of_mul_lt_mul_left hhi
  omega

/-- **Proposition 3.2 (Derksen–Makam 2020):** Let `L` be an `s × s` Higman linearization (`s ≥ 1`)
of a matrix function `f` at blow-up dimension `d`, and let `r ≥ 1`. If `f(A)` is singular for
every `A ∈ Mat_{d,d}(K)^m` and `f` does not vanish identically (`∃ B, f B ≠ 0`), then:
1. `d * (s + r - 1) < rk(D_{f,r}^{d,d})`,
2. `rk(D_{f,r}^{d,d}) < d * (s + r)`, and
3. `d ∤ rk(D_{f,r}^{d,d})`. -/
theorem proposition_3_2 {K : Type*} [Field K] {m s r d : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (L : LinMat K (m + 1) s s)
    (f : (Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K)
    (hL : IsHigmanLinearizationAt L f)
    (hsing : ∀ A : Fin m → Matrix (Fin d) (Fin d) K, (f A).det = 0)
    (hnz : ∃ B : Fin m → Matrix (Fin d) (Fin d) K, f B ≠ 0) :
    d * (s + r - 1) < linMatBlowupRank (padLinMat L r) d d ∧
    linMatBlowupRank (padLinMat L r) d d < d * (s + r) ∧
    ¬ (d ∣ linMatBlowupRank (padLinMat L r) d d) := by
  have hlt : linMatBlowupRank (padLinMat L r) d d < d * (s + r) := by
    rw [linMatBlowupRank_lt_iff]
    intro A
    by_cases hA0 : (A 0).det = 0
    · rw [rank_padLinMatEval]
      have hL_le : (linMatEval L A).rank ≤ s * d := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          matrix_rank_le_card_rows (linMatEval L A)
      have hA0_lt : (A 0).rank < d := by
        have h := (matrix_rank_lt_card_iff_det_eq_zero (A 0)).mpr hA0
        simpa [Fintype.card_fin] using h
      have hrmul : r * (A 0).rank < r * d :=
        Nat.mul_lt_mul_of_pos_left hA0_lt (by omega)
      have htot : d * (s + r) = s * d + r * d := by ring
      omega
    · have hunit : IsUnit (A 0).det := isUnit_iff_ne_zero.mpr hA0
      rw [rank_padLinMatEval_of_unit hs hL A hunit]
      have hf_lt : (f (fun i => (A 0)⁻¹ * A i.succ)).rank < d := by
        have h := (matrix_rank_lt_card_iff_det_eq_zero (f (fun i => (A 0)⁻¹ * A i.succ))).mpr
          (hsing _)
        simpa [Fintype.card_fin] using h
      have hstep : d * (s + r - 1) + d = d * (s + r) := by
        have : s + r = (s + r - 1) + 1 := by omega
        calc d * (s + r - 1) + d = d * ((s + r - 1) + 1) := by ring
          _ = d * (s + r) := by rw [← this]
      omega
  have hgt : d * (s + r - 1) < linMatBlowupRank (padLinMat L r) d d := by
    obtain ⟨B, hB⟩ := hnz
    have h1_unit : IsUnit (1 : Matrix (Fin d) (Fin d) K).det := by
      rw [Matrix.det_one]; exact isUnit_one
    have hrank_B : (linMatEval (padLinMat L r) (Fin.cons 1 B)).rank =
        d * (s + r - 1) + (f B).rank := by
      have h := rank_padLinMatEval_of_unit (r := r) hs hL (Fin.cons 1 B) h1_unit
      have h1inv : (1 : Matrix (Fin d) (Fin d) K)⁻¹ = 1 := by
        rw [← Matrix.mul_one (1 : Matrix (Fin d) (Fin d) K)⁻¹, Matrix.nonsing_inv_mul _ h1_unit]
      have harg : (fun i => ((Fin.cons 1 B : Fin (m + 1) → Matrix (Fin d) (Fin d) K) 0)⁻¹ *
          (Fin.cons 1 B : Fin (m + 1) → Matrix (Fin d) (Fin d) K) i.succ) = B := by
        funext i
        simp [h1inv]
      rw [harg] at h
      exact h
    have hfB_pos : 0 < (f B).rank := by
      by_contra h0
      have hr0 : (f B).rank = 0 := by omega
      apply hB
      ext i j
      have hrange : LinearMap.range (f B).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      let ej : Fin d → K := fun k => if k = j then 1 else 0
      have hmem : (f B).mulVec ej ∈ LinearMap.range (f B).mulVecLin := ⟨ej, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have hi := congrFun hmem i
      have hcol : (f B).mulVec ej i = f B i j := by
        simp [Matrix.mulVec, dotProduct, ej]
      rw [hcol] at hi
      exact hi
    have hle := rank_linMatEval_le_linMatBlowupRank (padLinMat L r) (Fin.cons 1 B)
    omega
  refine ⟨hgt, hlt, ?_⟩
  have hlt' : linMatBlowupRank (padLinMat L r) d d < d * ((s + r - 1) + 1) := by
    have hmul : d * ((s + r - 1) + 1) = d * (s + r) := by
      congr 1; omega
    omega
  exact not_dvd_of_between_mul hgt hlt'

/-- **Corollary 3.3 (Derksen–Makam 2020):** Under the hypotheses of Proposition 3.2, the linear
subspace `X_{f,r}` parametrized by `D_{f,r}` violates the IQS regularity condition at blow-up
dimension `d` (`¬ d ∣ rk(X_{f,r}^{d,d})`). -/
theorem corollary_3_3 {K : Type*} [Field K] {m s r d : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (L : LinMat K (m + 1) s s)
    (f : (Fin m → Matrix (Fin d) (Fin d) K) → Matrix (Fin d) (Fin d) K)
    (hL : IsHigmanLinearizationAt L f)
    (hsing : ∀ A : Fin m → Matrix (Fin d) (Fin d) K, (f A).det = 0)
    (hnz : ∃ B : Fin m → Matrix (Fin d) (Fin d) K, f B ≠ 0) :
    d * (s + r - 1) < subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d ∧
    subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d < d * (s + r) ∧
    ¬ SatisfiesRegularityAt (subspaceOfLinMat (padLinMat L r)) d := by
  unfold SatisfiesRegularityAt
  rw [← linMatBlowupRank_eq_subspaceBlowupRank]
  exact proposition_3_2 hs hr L f hL hsing hnz

/-- `FreeAlgebra`-native specialization of **Proposition 3.2** and **Corollary 3.3** for any
non-commutative polynomial `p : FreeAlgebra K (Fin m)` with universal Higman linearization `L`. -/
theorem corollary_3_3_freeAlgebra {K : Type*} [Field K] {m s r d : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (L : LinMat K (m + 1) s s) (p : FreeAlgebra K (Fin m))
    (hL : IsHigmanLinearization L p)
    (hsing : ∀ A : Fin m → Matrix (Fin d) (Fin d) K, (ncEval m d p A).det = 0)
    (hnz : ncEval m d p ≠ 0) :
    d * (s + r - 1) < subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d ∧
    subspaceBlowupRank (subspaceOfLinMat (padLinMat L r)) d d < d * (s + r) ∧
    ¬ SatisfiesRegularityAt (subspaceOfLinMat (padLinMat L r)) d := by
  have hex : ∃ B : Fin m → Matrix (Fin d) (Fin d) K, ncEval m d p B ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnz (funext hall)
  exact corollary_3_3 hs hr L (fun A => ncEval m d p A) (hL d) hsing hex

/-- **Sharp `r ≥ 1` Boundary Necessity Theorem:** If an `s × s` linear matrix `L(t_0, …, t_m)`
admits an invertible evaluation at `t_0 = 0`, then without padding (`r = 0`) its `(d, d)` blow-up
has full rank `s * d` and therefore DOES satisfy the regularity condition `d ∣ rk(X_L^{d,d})`. -/
theorem prop32_requires_r_pos {K : Type*} [Field K] {m s d : ℕ}
    (L : LinMat K (m + 1) s s)
    (hinv0 : ∃ B : Fin m → Matrix (Fin d) (Fin d) K,
      IsUnit (linMatEval L (Fin.cons 0 B)).det) :
    linMatBlowupRank L d d = s * d ∧
    SatisfiesRegularityAt (subspaceOfLinMat L) d := by
  obtain ⟨B, hB⟩ := hinv0
  have hfull : (linMatEval L (Fin.cons 0 B)).rank = s * d := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (linMatEval L (Fin.cons 0 B))).mpr hB.ne_zero
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hle : linMatBlowupRank L d d ≤ s * d := by
    rw [linMatBlowupRank_le_iff]
    intro A
    simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows (linMatEval L A)
  have hge := rank_linMatEval_le_linMatBlowupRank L (Fin.cons 0 B)
  have heq : linMatBlowupRank L d d = s * d := by omega
  refine ⟨heq, ?_⟩
  unfold SatisfiesRegularityAt
  rw [← linMatBlowupRank_eq_subspaceBlowupRank, heq]
  exact dvd_mul_left d s

end PNP.DM20BlowupRegularityCore
