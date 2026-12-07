/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import PNP.DeterministicQueryLiftingCore

/-!
# Lovett Discrepancy, Real Matrix Rank, `L²` Factorization, and Nisan–Wigderson Rank-Halving

This module develops the linear-algebraic and communication-complexity foundations for Shachar
Lovett's theorem (*J. ACM* 63(1):1–9, 2016, `doi:10.1145/2724704`; *STOC 2014*, pp. 842–846,
`doi:10.1145/2591796.2591799`):

1. **Boolean Communication Matrices, Real Rank, & Submatrix Monotonicity (`Section 1`):**
   - Defines `boolMatrix`, `signedMatrix`, real rank `matRank`, `signedRank`, and submatrix rank
     `subMatRank M A B` over `ℝ`.
   - Proves complement rank bound `subMatRank_complement_le` (`rank(¬M) ≤ rank(M) + 1`),
     submatrix monotonicity `subMatRank_mono`, and constructive rank-`≤ 1` decomposition
     (`rank_le_one_decomp`) yielding `2`-bit protocols and `4`-rectangle partitions.
2. **Mehlhorn–Schmidt Lower Bound & Row/Column Deduplication (`Section 2`):**
   - Proves `matRank M ≤ P.size` for every `MonoRectPartition M` (`matRank_le_rectPartition_size`)
     and deduces Mehlhorn–Schmidt (`mehlhorn_schmidt_log2_rank_le_ccCost`: `log₂(rank(M)) ≤ D^{cc}(M)`).
   - Proves the `2^r` distinct-row and distinct-column bound (`dedup_rows_cols`) via column/row
     spanning sets of size `r`.
3. **Block Rank-Halving & Nisan–Wigderson (1995) Rank-Halving Protocol Theorem (`Section 3`):**
   - Proves via rank-nullity (`block_rank_halving_of_mono_rect`) that any monochromatic sub-rectangle
     `A' × B' ⊆ A × B` satisfies `rank(A', B) + rank(A, B') ≤ rank(A, B) + 1` (and `≤ rank(A, B)`
     on all-`false` rectangles).
   - Proves **Nisan–Wigderson (1995)** for arbitrary monotone density exponents `φ`: both the
     deterministic protocol bound `nisan_wigderson_protocol_of_rect_density`
     (`D^{cc}(M) ≤ 2 · ⌈log₂ r⌉ · (φ(r) + ⌈log₂(2r + 2)⌉) + 2`) and the recursive partition-number
     bound `nisan_wigderson_partition_of_rect_density` (`χ(M) ≤ nwPartBound φ r`).
4. **Discrepancy, `L²` Orthonormal Factorization, & Zero-Error Cleanup (`Section 4`):**
   - Defines combinatorial rectangle discrepancy `rectDiscrepancy` and proves the protocol correlation
     bound (`detComm_discrepancy_method`) and monochromatic-rectangle discrepancy lower bound.
   - Proves `rowspace_orthonormal_factorization`: every `A × B` real matrix `M` of rank `r` factors
     as `M x y = ⟪u x, v y⟫` in `EuclideanSpace ℝ (Fin r)` with `‖u x‖² = E_y[M(x, y)²]` and
     `E_y[‖v y‖²] = r`.
   - Proves `zero_error_cleanup_of_sparse`: any `{0, 1}` matrix of rank `≤ r` (`r ≥ 1`) with `1`-density
     `≤ 1/(4r)` contains a strictly all-`0` rectangle of density `≥ 1/4`.

## References

- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`; preliminary version in *STOC 2014*, pp. 842–846,
  `doi:10.1145/2591796.2591799`.
- Kurt Mehlhorn and Erik M. Schmidt (1982), *Las Vegas is better than determinism in VLSI and
  distributed computing*, *STOC 1982*, pp. 330–337.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LovettDiscrepancyAndRankCore

open scoped BigOperators RealInnerProductSpace
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition rectPartition_le_two_pow_ccCost)

/-! ## Section 1: Boolean Communication Matrices, Real Rank, and Rank-1 Decomposition -/

/-- The `{0, 1}`-valued real communication matrix of `M : X → Y → Bool`. -/
def boolMatrix {X Y : Type*} (M : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if M x y then 1 else 0

/-- The `{±1}`-valued real communication matrix of `M : X → Y → Bool` (`false ↦ 1`, `true ↦ -1`). -/
def signedMatrix {X Y : Type*} (M : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if M x y then (-1 : ℝ) else 1

/-- Real rank of `boolMatrix M`. -/
noncomputable def matRank {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) : Nat :=
  (boolMatrix M).rank

/-- Real rank of `signedMatrix M`. -/
noncomputable def signedRank {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) : Nat :=
  (signedMatrix M).rank

/-- Real rank of the submatrix of `boolMatrix M` restricted to `A × B`. -/
noncomputable def subMatRank {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) : Nat :=
  ((boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank

/-- Submatrix rank agrees with `matRank` on `Finset.univ × Finset.univ`. -/
theorem subMatRank_univ {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    subMatRank M Finset.univ Finset.univ = matRank M := by
  classical
  let eX : (Finset.univ : Finset X) ≃ X := Equiv.subtypeUnivEquiv Finset.mem_univ
  let eY : (Finset.univ : Finset Y) ≃ Y := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h1 : ((boolMatrix M).submatrix (Subtype.val : Finset.univ → X)
      (Subtype.val : Finset.univ → Y)) = (boolMatrix M).submatrix eX eY := by
    ext x y; rfl
  unfold subMatRank matRank
  rw [h1]
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  have hback : ((boolMatrix M).submatrix eX eY).submatrix eX.symm eY.symm = boolMatrix M := by
    ext x y; simp
  conv_lhs => rw [← hback]
  exact Matrix.rank_submatrix_le _ _ _

/-- Submatrix rank is monotone under inclusion `A' ⊆ A` and `B' ⊆ B`. -/
theorem subMatRank_mono {X Y : Type*} (M : X → Y → Bool)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    subMatRank M A' B' ≤ subMatRank M A B := by
  let fA : A' → A := fun x => ⟨x.1, hA x.2⟩
  let fB : B' → B := fun y => ⟨y.1, hB y.2⟩
  have hsub : ((boolMatrix M).submatrix (Subtype.val : A' → X) (Subtype.val : B' → Y)) =
      (((boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).submatrix fA fB) := by
    ext x y; rfl
  unfold subMatRank
  rw [hsub]
  exact Matrix.rank_submatrix_le _ fA fB

/-- Rank subadditivity for real matrices over `ℝ`. -/
theorem matrix_rank_add_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hsub : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  exact (Submodule.finrank_mono hsub).trans (by omega)

/-- Scalar multiplication cannot increase matrix rank over `ℝ`. -/
theorem matrix_rank_smul_le {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (A : Matrix α β ℝ) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

/-- Rank invariance under negation for real matrices over `ℝ`. -/
theorem matrix_rank_neg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    (-A).rank = A.rank := by
  rw [Matrix.rank, Matrix.rank]
  have hmul : (-A).mulVecLin = -A.mulVecLin := by
    ext x i; simp [Matrix.mulVec, dotProduct]
  rw [hmul, LinearMap.range_neg]

/-- The all-ones matrix has rank at most `1`. -/
theorem matrix_rank_allOnes_le_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] :
    (Matrix.of (fun (_ : α) (_ : β) => (1 : ℝ))).rank ≤ 1 := by
  have heq : Matrix.of (fun (_ : α) (_ : β) => (1 : ℝ)) =
      Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j; simp [Matrix.vecMulVec]
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

/-- Complementing a Boolean matrix increases its real rank by at most `1`. -/
theorem subMatRank_complement_le {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) :
    subMatRank (fun x y => !M x y) A B ≤ subMatRank M A B + 1 := by
  classical
  have hdec : ((boolMatrix (fun x y => !M x y)).submatrix
      (Subtype.val : A → X) (Subtype.val : B → Y)) =
      Matrix.of (fun (_ : A) (_ : B) => (1 : ℝ)) +
        (-((boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))) := by
    ext x y
    simp only [boolMatrix, Matrix.submatrix_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.neg_apply]
    by_cases h : M x.1 y.1 = true <;> simp [h]
  unfold subMatRank
  rw [hdec]
  refine (matrix_rank_add_le _ _).trans ?_
  rw [matrix_rank_neg]
  have h1 : (Matrix.of (fun (_ : A) (_ : B) => (1 : ℝ))).rank ≤ 1 := matrix_rank_allOnes_le_one
  omega

/-- Global version of `subMatRank_complement_le`: `matRank (¬M) ≤ matRank M + 1`. -/
theorem complement_matRank_le {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Bool) :
    matRank (fun x y => !M x y) ≤ matRank M + 1 := by
  rw [← subMatRank_univ, ← subMatRank_univ]
  exact subMatRank_complement_le M Finset.univ Finset.univ

/-- Expresses `signedMatrix M` as `J - 2 • boolMatrix M`. -/
theorem signedMatrix_eq_allOnes_sub_two_smul {X Y : Type*} (M : X → Y → Bool) :
    signedMatrix M = Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ)) - 2 • boolMatrix M := by
  ext x y
  simp only [signedMatrix, boolMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  cases M x y <;> norm_num

/-- Rank comparison `signedRank M ≤ matRank M + 1`. -/
theorem signedRank_le_matRank_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) : signedRank M ≤ matRank M + 1 := by
  classical
  have hdec : signedMatrix M =
      Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ)) + (-((2 : ℝ) • boolMatrix M)) := by
    rw [signedMatrix_eq_allOnes_sub_two_smul, sub_eq_add_neg]
    congr 2
    ext x y
    simp [Matrix.smul_apply, smul_eq_mul]
  unfold signedRank matRank
  rw [hdec]
  refine (matrix_rank_add_le _ _).trans ?_
  rw [matrix_rank_neg]
  have hsmul : ((2 : ℝ) • boolMatrix M).rank ≤ (boolMatrix M).rank := matrix_rank_smul_le 2 _
  have h1 : (Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))).rank ≤ 1 := matrix_rank_allOnes_le_one
  omega

/-- Rank comparison `matRank M ≤ signedRank M + 1`. -/
theorem matRank_le_signedRank_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) : matRank M ≤ signedRank M + 1 := by
  classical
  have hdec : boolMatrix M =
      ((1 / 2 : ℝ) • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))) +
        ((-1 / 2 : ℝ) • signedMatrix M) := by
    ext x y
    simp only [boolMatrix, signedMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    cases M x y <;> norm_num
  unfold matRank signedRank
  rw [hdec]
  refine (matrix_rank_add_le _ _).trans ?_
  have h1 : ((1 / 2 : ℝ) • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))).rank ≤ 1 :=
    (matrix_rank_smul_le _ _).trans matrix_rank_allOnes_le_one
  have h2 : ((-1 / 2 : ℝ) • signedMatrix M).rank ≤ (signedMatrix M).rank :=
    matrix_rank_smul_le _ _
  omega

/-- Characterization of rank-`0` submatrices: `subMatRank M A B = 0` iff `M` vanishes on `A × B`. -/
theorem subMatRank_eq_zero_iff {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) :
    subMatRank M A B = 0 ↔ ∀ x ∈ A, ∀ y ∈ B, M x y = false := by
  classical
  unfold subMatRank
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h x hx y hy
    have h0 : ((boolMatrix M).submatrix (Subtype.val : A → X)
        (Subtype.val : B → Y)).mulVec (Pi.single ⟨y, hy⟩ 1) ⟨x, hx⟩ = 0 := by
      have := congrFun (congrArg (fun f : (B → ℝ) →ₗ[ℝ] (A → ℝ) => f (Pi.single ⟨y, hy⟩ 1)) h)
        ⟨x, hx⟩
      simpa using this
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, boolMatrix, Matrix.of_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    cases hxy : M x y
    · rfl
    · simp [hxy] at h0
  · intro h
    ext v ⟨x, hx⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      boolMatrix, Matrix.of_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ⟨y, hy⟩ _ => ?_
    simp [h x hx y hy]

/-- Constructive rank-`≤ 1` decomposition on `A × B`: either `M` is identically `false` on `A × B`,
or there exist `fA : X → Bool` and `gB : Y → Bool` such that `M x y = (fA x && gB y)` on `A × B`. -/
theorem rank_le_one_decomp {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (hr : subMatRank M A B ≤ 1) :
    (∀ x ∈ A, ∀ y ∈ B, M x y = false) ∨
      ∃ (fA : X → Bool) (gB : Y → Bool), ∀ x ∈ A, ∀ y ∈ B, M x y = (fA x && gB y) := by
  classical
  by_cases hall : ∀ x ∈ A, ∀ y ∈ B, M x y = false
  · exact Or.inl hall
  push Not at hall
  obtain ⟨x₀, hx₀, y₀, hy₀, hM₀⟩ := hall
  have hM₀_true : M x₀ y₀ = true := Bool.eq_true_of_not_eq_false hM₀
  right
  refine ⟨fun x => M x y₀, fun y => M x₀ y, fun x hx y hy => ?_⟩
  let S := (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  have hcol0_ne : S.col ⟨y₀, hy₀⟩ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨x₀, hx₀⟩
    simp [S, boolMatrix, hM₀_true] at this
  have hrank_span : Module.finrank ℝ (Submodule.span ℝ (Set.range S.col)) ≤ 1 := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hr
  have hmem_span : ∀ y : B, S.col y ∈ Submodule.span ℝ {S.col ⟨y₀, hy₀⟩} := by
    intro y
    have hline : Submodule.span ℝ {S.col ⟨y₀, hy₀⟩} = Submodule.span ℝ (Set.range S.col) := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ rfl
        exact Submodule.subset_span ⟨⟨y₀, hy₀⟩, rfl⟩
      · have hdim1 : Module.finrank ℝ (Submodule.span ℝ {S.col ⟨y₀, hy₀⟩}) = 1 :=
          finrank_span_singleton hcol0_ne
        omega
    rw [hline]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem_span ⟨y, hy⟩)
  have hx0_eq : c * S ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ = S ⟨x₀, hx₀⟩ ⟨y, hy⟩ := by
    have := congrFun hc ⟨x₀, hx₀⟩
    simpa [smul_eq_mul] using this
  have hxy_eq : c * S ⟨x, hx⟩ ⟨y₀, hy₀⟩ = S ⟨x, hx⟩ ⟨y, hy⟩ := by
    have := congrFun hc ⟨x, hx⟩
    simpa [smul_eq_mul] using this
  have hc_val : c = if M x₀ y then 1 else 0 := by
    simpa [S, boolMatrix, hM₀_true] using hx0_eq
  rw [hc_val] at hxy_eq
  cases hx₀y : M x₀ y <;> cases hxy₀ : M x y₀ <;> cases hxy : M x y <;>
    simp [S, boolMatrix, hx₀y, hxy₀, hxy] at hxy_eq ⊢

/-- A rank-`≤ 1` Boolean matrix `M` on `A × B` yields a deterministic protocol of cost `≤ 2`
computing `M` on `A × B`. -/
theorem detComm_of_subMatRank_le_one {X Y : Type} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (hr : subMatRank M A B ≤ 1) :
    ∃ π : DetCommProtocol X Y Bool, π.ccCost ≤ 2 ∧ ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
  rcases rank_le_one_decomp M A B hr with h0 | ⟨fA, gB, hfg⟩
  · refine ⟨.leaf false, by simp [DetCommProtocol.ccCost], fun x hx y hy => ?_⟩
    exact (h0 x hx y hy).symm
  · refine ⟨.alice fA (.leaf false) (.bob gB (.leaf false) (.leaf true)),
      by simp [DetCommProtocol.ccCost], fun x hx y hy => ?_⟩
    rw [hfg x hx y hy]
    cases hfa : fA x <;> cases hgb : gB y <;> simp [DetCommProtocol.eval, hfa, hgb]

/-- Precompose a `DetCommProtocol` with Alice/Bob input maps without changing cost. -/
def detProtoComap {X Y X' Y' α : Type} (fa : X' → X) (fb : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf a => .leaf a
  | .alice f l r => .alice (fun x => f (fa x)) (detProtoComap fa fb l) (detProtoComap fa fb r)
  | .bob g l r => .bob (fun y => g (fb y)) (detProtoComap fa fb l) (detProtoComap fa fb r)

/-- Evaluation of `detProtoComap`. -/
theorem detProtoComap_eval {X Y X' Y' α : Type} (fa : X' → X) (fb : Y' → Y) :
    ∀ (π : DetCommProtocol X Y α) (x : X') (y : Y'),
      (detProtoComap fa fb π).eval x y = π.eval (fa x) (fb y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      simp only [detProtoComap, DetCommProtocol.eval, detProtoComap_eval fa fb l,
        detProtoComap_eval fa fb r]
  | .bob g l r, x, y => by
      simp only [detProtoComap, DetCommProtocol.eval, detProtoComap_eval fa fb l,
        detProtoComap_eval fa fb r]

/-- `detProtoComap` preserves communication cost. -/
theorem detProtoComap_ccCost {X Y X' Y' α : Type} (fa : X' → X) (fb : Y' → Y) :
    ∀ π : DetCommProtocol X Y α, (detProtoComap fa fb π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp only [detProtoComap, DetCommProtocol.ccCost, detProtoComap_ccCost fa fb l,
        detProtoComap_ccCost fa fb r]
  | .bob _ l r => by
      simp only [detProtoComap, DetCommProtocol.ccCost, detProtoComap_ccCost fa fb l,
        detProtoComap_ccCost fa fb r]

/-- A rank-`≤ 1` Boolean matrix `M` has a `MonoRectPartition` of size `≤ 4`. -/
theorem rectPartition_of_rank_le_one {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (hr : matRank M ≤ 1) :
    ∃ P : MonoRectPartition M, P.size ≤ 4 := by
  have h1 : subMatRank M Finset.univ Finset.univ ≤ 1 := by
    rw [subMatRank_univ]; exact hr
  obtain ⟨π, hcost, heval⟩ := detComm_of_subMatRank_le_one M Finset.univ Finset.univ h1
  have hcomp : π.ComputesFn M := fun x y => heval x (Finset.mem_univ x) y (Finset.mem_univ y)
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  refine ⟨P, hP.trans ?_⟩
  exact (Nat.pow_le_pow_right (by decide) hcost).trans (by decide)

/-! ## Section 2: Mehlhorn–Schmidt Lower Bound & Row/Column Deduplication -/

-- The rank-`≤ 1` real matrix induced by a `MonoRect`.
private def monoRectMatrix {X Y : Type} (r : MonoRect X Y Bool) : Matrix X Y ℝ :=
  if r.val then Matrix.vecMulVec (fun x => if r.A x then 1 else 0)
    (fun y => if r.B y then 1 else 0)
  else 0

private theorem monoRectMatrix_apply {X Y : Type} (r : MonoRect X Y Bool) (x : X) (y : Y) :
    monoRectMatrix r x y = if r.mem x y && r.val then 1 else 0 := by
  unfold monoRectMatrix MonoRect.mem
  cases hrv : r.val <;> cases hra : r.A x <;> cases hrb : r.B y <;>
    simp [hrv, hra, hrb, Matrix.vecMulVec]

private theorem monoRectMatrix_rank_le_one {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : MonoRect X Y Bool) : (monoRectMatrix r).rank ≤ 1 := by
  unfold monoRectMatrix
  split_ifs
  · exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank_zero]; exact Nat.zero_le 1

private theorem list_sum_monoRectMatrix_rank_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq Y] : ∀ rs : List (MonoRect X Y Bool),
      ((rs.map monoRectMatrix).sum).rank ≤ rs.length
  | [] => by simp [Matrix.rank_zero]
  | r :: rs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := matrix_rank_add_le (monoRectMatrix r) (rs.map monoRectMatrix).sum
      have h2 := monoRectMatrix_rank_le_one r
      have h3 := list_sum_monoRectMatrix_rank_le rs
      omega

private theorem boolMatrix_eq_sum_monoRectPartition {X Y : Type} {M : X → Y → Bool}
    (P : MonoRectPartition M) :
    boolMatrix M = (P.parts.map monoRectMatrix).sum := by
  ext x y
  simp only [boolMatrix, Matrix.of_apply]
  have hsum : ∀ (rs : List (MonoRect X Y Bool)),
      (∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i ≠ j →
        ¬ ((rs[i]'hi).mem x y = true ∧ (rs[j]'hj).mem x y = true)) →
      (∀ r ∈ rs, r.mem x y = true → M x y = r.val) →
      (∃ r ∈ rs, r.mem x y = true) →
      ((rs.map monoRectMatrix).sum) x y = if M x y then 1 else 0 := by
    intro rs hdisj hmono hcov
    induction rs with
    | nil => obtain ⟨_, hr, _⟩ := hcov; cases hr
    | cons r₀ rs ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_apply]
        by_cases hm₀ : r₀.mem x y = true
        · have hrest : ∀ r ∈ rs, r.mem x y = false := by
            intro r hr
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
            by_contra htrue
            have htrue' : rs[j].mem x y = true := Bool.eq_true_of_not_eq_false htrue
            exact hdisj 0 (j + 1) (by simp) (by simp [hj]) (by omega) ⟨hm₀, htrue'⟩
          have hsum_zero : ((rs.map monoRectMatrix).sum) x y = 0 := by
            clear ih hdisj hmono hcov
            induction rs with
            | nil => simp
            | cons a as iha =>
                simp only [List.map_cons, List.sum_cons, Matrix.add_apply]
                have ha0 : monoRectMatrix a x y = 0 := by
                  rw [monoRectMatrix_apply, hrest a List.mem_cons_self]
                  simp
                rw [ha0, zero_add]
                exact iha fun r hr => hrest r (List.mem_cons_of_mem a hr)
          rw [hsum_zero, add_zero, monoRectMatrix_apply, hm₀, Bool.true_and,
            ← hmono r₀ List.mem_cons_self hm₀]
        · have hdisj' : ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length), i ≠ j →
              ¬ ((rs[i]'hi).mem x y = true ∧ (rs[j]'hj).mem x y = true) := by
            intro i j hi hj hne hmem
            exact hdisj (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega) hmem
          have hmono' : ∀ r ∈ rs, r.mem x y = true → M x y = r.val :=
            fun r hr => hmono r (List.mem_cons_of_mem r₀ hr)
          have hcov' : ∃ r ∈ rs, r.mem x y = true := by
            obtain ⟨r, hr, hrm⟩ := hcov
            rcases List.mem_cons.mp hr with rfl | hrs
            · exact absurd hrm hm₀
            · exact ⟨r, hrs, hrm⟩
          have h0 : monoRectMatrix r₀ x y = 0 := by
            have hm0f : r₀.mem x y = false := Bool.eq_false_iff.mpr hm₀
            simp [monoRectMatrix_apply, hm0f]
          rw [h0, zero_add]
          exact ih hdisj' hmono' hcov'
  exact (hsum P.parts
    (fun i j hi hj hne => P.disjoint i j hi hj hne x y)
    (fun r hr hm => P.monochromatic r hr x y hm)
    (P.covers x y)).symm

/-- **Matrix Rank vs. Partition Number:** Every monochromatic rectangle partition of `M` has size
at least `matRank M`. -/
theorem matRank_le_rectPartition_size {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} (P : MonoRectPartition M) :
    matRank M ≤ P.size := by
  classical
  unfold matRank MonoRectPartition.size
  rw [boolMatrix_eq_sum_monoRectPartition P]
  exact list_sum_monoRectMatrix_rank_le P.parts

/-- **Mehlhorn–Schmidt (1982) Lower Bound (Exponential Form):** `matRank M ≤ 2 ^ c` whenever
`HasCCCost M c`. -/
theorem mehlhorn_schmidt_rank_le_two_pow_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    matRank M ≤ 2 ^ c := by
  obtain ⟨π, hcost, hcomp⟩ := hcc
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  exact (matRank_le_rectPartition_size P).trans
    (hP.trans (Nat.pow_le_pow_right (by decide) hcost))

/-- **Mehlhorn–Schmidt (1982) Lower Bound (`log₂` Form):** `Nat.log 2 (matRank M) ≤ c` whenever
`HasCCCost M c`. -/
theorem mehlhorn_schmidt_log2_rank_le_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    Nat.log 2 (matRank M) ≤ c := by
  have hle := mehlhorn_schmidt_rank_le_two_pow_ccCost hcc
  by_cases h0 : matRank M = 0
  · simp [h0]
  · by_contra hgt
    have hlt : c + 1 ≤ Nat.log 2 (matRank M) := by omega
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt).trans
      (Nat.pow_log_le_self 2 h0)
    have h2 : 2 ^ c < 2 ^ (c + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2 ^ c := Nat.pow_pos (by decide)
      omega
    omega

/-- **Mehlhorn–Schmidt (1982) Lower Bound (`clog` Form):** `Nat.clog 2 (matRank M) ≤ c` whenever
`HasCCCost M c`. -/
theorem mehlhorn_schmidt_clog2_rank_le_ccCost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c : Nat} (hcc : HasCCCost M c) :
    Nat.clog 2 (matRank M) ≤ c :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (mehlhorn_schmidt_rank_le_two_pow_ccCost hcc)

/-- Deduplicate rows of a Boolean submatrix `A × B`, keeping at most `2 ^ subMatRank M A B`
distinct rows. -/
theorem dedup_rows {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    ∃ (A₀ : Finset X) (repA : X → X),
      A₀ ⊆ A ∧
      (∀ x ∈ A, repA x ∈ A₀ ∧ ∀ y ∈ B, M (repA x) y = M x y) ∧
      A₀.card ≤ 2 ^ subMatRank M A B := by
  classical
  let rowSig : A → (B → Bool) := fun x y => M x.1 y.1
  let imgSig : Finset (B → Bool) := Finset.univ.image rowSig
  have hex_rep : ∀ s ∈ imgSig, ∃ x ∈ A, ∀ y : B, M x y.1 = s y := by
    intro s hs
    obtain ⟨x, _, hxs⟩ := Finset.mem_image.mp hs
    refine ⟨x.1, x.2, fun y => ?_⟩
    have := congrFun hxs y
    simpa [rowSig] using this
  choose pick hpickA hpickEq using hex_rep
  let A₀ : Finset X := imgSig.attach.image fun s => pick s.1 s.2
  have hA₀_sub : A₀ ⊆ A := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpickA s.1 s.2
  let repA : X → X := fun x =>
    if hx : x ∈ A then
      pick (rowSig ⟨x, hx⟩) (Finset.mem_image_of_mem rowSig (Finset.mem_univ _))
    else x
  have hrep_prop : ∀ x ∈ A, repA x ∈ A₀ ∧ ∀ y ∈ B, M (repA x) y = M x y := by
    intro x hx
    simp only [repA, hx, ↓reduceDIte]
    set sig := rowSig ⟨x, hx⟩
    have hmem : sig ∈ imgSig := Finset.mem_image_of_mem rowSig (Finset.mem_univ _)
    refine ⟨Finset.mem_image.mpr ⟨⟨sig, hmem⟩, Finset.mem_attach _ _, rfl⟩, fun y hy => ?_⟩
    exact hpickEq sig hmem ⟨y, hy⟩
  let S := (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  obtain ⟨κ, colIdx, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ (fun j : B => S.col j)
  have hfin_κ : Finite κ := Finite.of_injective colIdx hinj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Fintype.card κ = subMatRank M A B := by
    have hdim := (finrank_span_eq_card hli).symm
    have hsp : Submodule.span ℝ (Set.range (S.col ∘ colIdx)) = Submodule.span ℝ (Set.range S.col) :=
      hspan
    have hrk : subMatRank M A B = Module.finrank ℝ (Submodule.span ℝ (Set.range S.col)) :=
      Matrix.rank_eq_finrank_span_cols S
    rw [hrk, ← hsp]
    exact hdim
  let proj : imgSig → (κ → Bool) := fun s k => s.1 (colIdx k)
  have hproj_inj : Function.Injective proj := by
    intro s₁ s₂ heq
    apply Subtype.ext
    ext ⟨y, hy⟩
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp s₁.2
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp s₂.2
    have hcol_mem : S.col ⟨y, hy⟩ ∈ Submodule.span ℝ (Set.range (S.col ∘ colIdx)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hcol_mem
    have h1 := congrFun hc x₁
    have h2 := congrFun hc x₂
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Matrix.col_apply] at h1 h2
    have hagree : ∀ k ∈ c.support, S x₁ (colIdx k) = S x₂ (colIdx k) := by
      intro k _
      have hk := congrFun heq k
      simp only [proj] at hk
      rw [← hx₁, ← hx₂] at hk
      simp only [rowSig] at hk
      simp only [S, boolMatrix, Matrix.submatrix_apply, Matrix.of_apply, hk]
    have hsum_eq : (∑ k ∈ c.support, c k * S x₁ (colIdx k)) =
        ∑ k ∈ c.support, c k * S x₂ (colIdx k) :=
      Finset.sum_congr rfl fun k hk => by rw [hagree k hk]
    have hS_eq : S x₁ ⟨y, hy⟩ = S x₂ ⟨y, hy⟩ := by rw [← h1, ← h2, hsum_eq]
    simp only [S, boolMatrix, Matrix.submatrix_apply, Matrix.of_apply] at hS_eq
    rw [← hx₁, ← hx₂]
    cases hx1 : M x₁.1 y <;> cases hx2 : M x₂.1 y <;> simp [rowSig, hx1, hx2] at hS_eq ⊢
  have hcard_img : imgSig.card ≤ 2 ^ subMatRank M A B := by
    calc imgSig.card
        = Fintype.card imgSig := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (κ → Bool) := Fintype.card_le_of_injective proj hproj_inj
      _ = 2 ^ Fintype.card κ := by simp [Fintype.card_fun, Fintype.card_bool]
      _ = 2 ^ subMatRank M A B := by rw [hcard_κ]
  have hcard_A₀ : A₀.card ≤ imgSig.card :=
    (Finset.card_image_le).trans (by simp)
  exact ⟨A₀, repA, hA₀_sub, hrep_prop, hcard_A₀.trans hcard_img⟩

/-- Deduplicate both rows and columns of a Boolean submatrix `A × B`, keeping at most
`2 ^ subMatRank M A B` rows and at most `2 ^ subMatRank M A B` columns. -/
theorem dedup_rows_cols {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    ∃ (A₀ : Finset X) (B₀ : Finset Y) (repA : X → X) (repB : Y → Y),
      A₀ ⊆ A ∧ B₀ ⊆ B ∧
      (∀ x ∈ A, repA x ∈ A₀) ∧ (∀ y ∈ B, repB y ∈ B₀) ∧
      (∀ x ∈ A, ∀ y ∈ B, M (repA x) (repB y) = M x y) ∧
      A₀.card ≤ 2 ^ subMatRank M A B ∧
      B₀.card ≤ 2 ^ subMatRank M A B := by
  obtain ⟨A₀, repA, hA₀_sub, hA₀_prop, hA₀_card⟩ := dedup_rows M A B
  have htrans : subMatRank (fun y x => M x y) B A = subMatRank M A B := by
    unfold subMatRank
    have heq : (boolMatrix fun y x => M x y).submatrix (Subtype.val : B → Y)
        (Subtype.val : A → X) =
        ((boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))ᵀ := by
      ext y x; rfl
    rw [heq, Matrix.rank_transpose]
  obtain ⟨B₀, repB, hB₀_sub, hB₀_prop, hB₀_card⟩ := dedup_rows (fun y x => M x y) B A
  rw [htrans] at hB₀_card
  refine ⟨A₀, B₀, repA, repB, hA₀_sub, hB₀_sub, fun x hx => (hA₀_prop x hx).1,
    fun y hy => (hB₀_prop y hy).1, fun x hx y hy => ?_, hA₀_card, hB₀_card⟩
  have h1 := (hA₀_prop x hx).2 (repB y) (hB₀_sub (hB₀_prop y hy).1)
  have h2 := (hB₀_prop y hy).2 x hx
  exact h1.trans h2

/-! ## Section 3: Block Rank-Halving Lemma & Nisan–Wigderson (1995) Rank-Halving Theorem -/

/-- **Block Rank-Halving Lemma:** If `A' ⊆ A` and `B' ⊆ B` are nonempty and `M` takes constant
value `v` on `A' × B'`, then `subMatRank M A' B + subMatRank M A B' ≤ subMatRank M A B` when
`v = false`, and `≤ subMatRank M A B + 1` when `v = true`. -/
theorem block_rank_halving_of_mono_rect {X Y : Type*} (M : X → Y → Bool)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAne : A'.Nonempty) (_hBne : B'.Nonempty) {v : Bool}
    (hmono : ∀ x ∈ A', ∀ y ∈ B', M x y = v) :
    subMatRank M A' B + subMatRank M A B' ≤
      subMatRank M A B + if v then 1 else 0 := by
  classical
  let SA := (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  let SA' := (boolMatrix M).submatrix (Subtype.val : A' → X) (Subtype.val : B → Y)
  let SB' := (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B' → Y)
  let W : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range SA.row)
  let W₁ : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range SA'.row)
  let W₂ : Submodule ℝ (B' → ℝ) := Submodule.span ℝ (Set.range SB'.row)
  let π : (B → ℝ) →ₗ[ℝ] (B' → ℝ) :=
    { toFun := fun f y => f ⟨y.1, hB y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW_dim : Module.finrank ℝ W = subMatRank M A B := (Matrix.rank_eq_finrank_span_row SA).symm
  have hW₁_dim : Module.finrank ℝ W₁ = subMatRank M A' B := (Matrix.rank_eq_finrank_span_row SA').symm
  have hW₂_dim : Module.finrank ℝ W₂ = subMatRank M A B' := (Matrix.rank_eq_finrank_span_row SB').symm
  have hW₁_le_W : W₁ ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨x, hA hx⟩, rfl⟩
  have hmap_W : W.map π = W₂ := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨SA.row x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
  have hrange_eq : LinearMap.range (π.domRestrict W) = W₂ := by
    rw [← hmap_W]
    ext f
    simp [LinearMap.mem_range, Submodule.mem_map]
  have hker_iso : Module.finrank ℝ (LinearMap.ker (π.domRestrict W)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) := by
    let e : LinearMap.ker (π.domRestrict W) ≃ₗ[ℝ]
        (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) :=
      { toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange_eq, hW₂_dim, hker_iso] at hrn
  cases hv : v
  · have hW₁_ker : W₁ ≤ LinearMap.ker π := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      ext ⟨y, hy⟩
      simp [π, SA', boolMatrix, hmono x hx y hy, hv]
    have hker_lb : subMatRank M A' B ≤ Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) := by
      rw [← hW₁_dim]
      exact Submodule.finrank_mono (le_inf hW₁_le_W hW₁_ker)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · obtain ⟨x₀, hx₀⟩ := hAne
    let W' : Submodule ℝ (B → ℝ) :=
      Submodule.span ℝ (Set.range fun x : A' => SA'.row x - SA'.row ⟨x₀, hx₀⟩)
    have hW'_le_W : W' ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨x, hA hx⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨x₀, hA hx₀⟩, rfl⟩)
    have hW'_ker : W' ≤ LinearMap.ker π := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      ext ⟨y, hy⟩
      simp [π, SA', boolMatrix, hmono x hx y hy, hmono x₀ hx₀ y hy, hv]
    have hW₁_sub : W₁ ≤ W' ⊔ Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have heq : SA'.row x = (SA'.row x - SA'.row ⟨x₀, hx₀⟩) + SA'.row ⟨x₀, hx₀⟩ := by
        abel
      rw [heq]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨x, rfl⟩)
        (Submodule.subset_span (Set.mem_singleton _))
    have hdim_sup : Module.finrank ℝ W₁ ≤ Module.finrank ℝ W' + 1 := by
      have hmono_w : Module.finrank ℝ W₁ ≤
          Module.finrank ℝ (W' ⊔ Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩} : Submodule ℝ (B → ℝ)) :=
        Submodule.finrank_mono hW₁_sub
      have hadd_w := Submodule.finrank_sup_add_finrank_inf_eq W'
        (Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩})
      have h1 : Module.finrank ℝ (Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩}) ≤ 1 := by
        by_cases h0 : SA'.row ⟨x₀, hx₀⟩ = 0
        · rw [h0, Set.singleton_zero, Submodule.span_zero]
          simp
        · rw [finrank_span_singleton h0]
      omega
    have hker_lb : subMatRank M A' B ≤
        Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) + 1 := by
      rw [← hW₁_dim]
      exact hdim_sup.trans (Nat.add_le_add_right (Submodule.finrank_mono (le_inf hW'_le_W hW'_ker)) 1)
    simp only [↓reduceIte]
    omega

/-- Any nonempty monochromatic sub-rectangle halves the submatrix rank along at least one side
(`≤ (r + 1) / 2`). -/
theorem mono_rect_halves_rank {X Y : Type*} (M : X → Y → Bool)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAne : A'.Nonempty) (hBne : B'.Nonempty) {v : Bool}
    (hmono : ∀ x ∈ A', ∀ y ∈ B', M x y = v) :
    subMatRank M A' B ≤ (subMatRank M A B + 1) / 2 ∨
      subMatRank M A B' ≤ (subMatRank M A B + 1) / 2 := by
  have hsum := (block_rank_halving_of_mono_rect M hA hB hAne hBne hmono).trans
    (Nat.add_le_add_left (by split_ifs <;> omega : (if v then 1 else 0) ≤ 1) _)
  omega

/-- Elementary integer binomial bound `2 * (K - 1) ^ K ≤ K ^ K` for all `K ≥ 1`. -/
private theorem two_mul_pred_pow_le_pow (K : Nat) (hK : 1 ≤ K) :
    2 * (K - 1) ^ K ≤ K ^ K := by
  cases K with
  | zero => omega
  | succ m =>
      simp only [Nat.succ_sub_one]
      have hbin : ∀ t : Nat, m ^ t + t * m ^ (t - 1) ≤ (m + 1) ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ j ih =>
            cases j with
            | zero => simp
            | succ k =>
                have ih' : m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
                  simpa only [Nat.add_sub_cancel] using ih
                have hexp : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
                    m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
                  rw [pow_succ', pow_succ']
                  ring
                have hmul : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) ≤ (m + 1) ^ (k + 2) := by
                  rw [pow_succ' (m + 1) (k + 1)]
                  exact Nat.mul_le_mul_left (m + 1) ih'
                simp only [Nat.add_sub_cancel]
                calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
                    ≤ m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k :=
                      Nat.le_add_right _ _
                  _ = (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := hexp.symm
                  _ ≤ (m + 1) ^ (k + 2) := hmul
      have hb := hbin (m + 1)
      have hle : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.le_succ m)
      simp only [Nat.add_sub_cancel] at hb
      omega

private def aliceSendBits {X Y α : Type} (f : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (f x) j)
        (aliceSendBits f j leaf)
        (aliceSendBits f j (fun low => leaf (2 ^ j + low)))

private theorem aliceSendBits_eval {X Y α : Type} (f : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (aliceSendBits f j leaf).eval x y = (leaf (f x % 2 ^ j)).eval x y
  | 0, leaf => by simp [aliceSendBits, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [aliceSendBits, DetCommProtocol.eval]
      have hdiv : (f x / 2 ^ j) % 2 = if Nat.testBit (f x) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (f x / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (f x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (f x / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((f x / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (f x / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : f x % 2 ^ (j + 1) =
          f x % 2 ^ j + 2 ^ j * ((f x / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (f x % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (f x % 2 ^ (j + 1)) % 2 ^ j = f x % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (f x % 2 ^ (j + 1)) / 2 ^ j = (f x / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (f x) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (f x / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (f x) j = true
      · simp only [htb, ↓reduceIte]
        rw [aliceSendBits_eval f x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (f x) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_eval f x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem aliceSendBits_ccCost_le {X Y α : Type} (f : X → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (aliceSendBits f j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [aliceSendBits, DetCommProtocol.ccCost]
      have hL := aliceSendBits_ccCost_le f j leaf d h
      have hR := aliceSendBits_ccCost_le f j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

private def bobSendBits {X Y α : Type} (g : Y → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .bob (fun y => Nat.testBit (g y) j)
        (bobSendBits g j leaf)
        (bobSendBits g j (fun low => leaf (2 ^ j + low)))

private theorem bobSendBits_eval {X Y α : Type} (g : Y → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (bobSendBits g j leaf).eval x y = (leaf (g y % 2 ^ j)).eval x y
  | 0, leaf => by simp [bobSendBits, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [bobSendBits, DetCommProtocol.eval]
      have hdiv : (g y / 2 ^ j) % 2 = if Nat.testBit (g y) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (g y / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (g y / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (g y / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((g y / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (g y / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : g y % 2 ^ (j + 1) =
          g y % 2 ^ j + 2 ^ j * ((g y / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (g y % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (g y % 2 ^ (j + 1)) % 2 ^ j = g y % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (g y % 2 ^ (j + 1)) / 2 ^ j = (g y / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (g y) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (g y / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (g y) j = true
      · simp only [htb, ↓reduceIte]
        rw [bobSendBits_eval g x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (g y) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBits_eval g x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem bobSendBits_ccCost_le {X Y α : Type} (g : Y → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (bobSendBits g j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [bobSendBits, DetCommProtocol.ccCost]
      have hL := bobSendBits_ccCost_le g j leaf d h
      have hR := bobSendBits_ccCost_le g j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

private structure HalvingPiece (X Y : Type*) where
  isAlice : Bool
  A_piece : Finset X
  B_piece : Finset Y

private structure HalvingDecomp {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (s : Nat) where
  pieces : List (HalvingPiece X Y)
  sub : ∀ p ∈ pieces, p.A_piece ⊆ A ∧ p.B_piece ⊆ B
  rank_le : ∀ p ∈ pieces, subMatRank M p.A_piece p.B_piece ≤ (s + 1) / 2
  covers : ∀ x ∈ A, ∀ y ∈ B, ∃ p ∈ pieces, x ∈ p.A_piece ∧ y ∈ p.B_piece
  disjoint : ∀ (i j : Nat) (hi : i < pieces.length) (hj : j < pieces.length), i ≠ j →
    ∀ x y, ¬ ((x ∈ (pieces[i]'hi).A_piece ∧ y ∈ (pieces[i]'hi).B_piece) ∧
      (x ∈ (pieces[j]'hj).A_piece ∧ y ∈ (pieces[j]'hj).B_piece))
  early_disj : ∀ (i j : Nat) (hi : i < pieces.length) (hj : j < pieces.length), i < j →
    ((pieces[i]'hi).isAlice = true → Disjoint (pieces[i]'hi).A_piece (pieces[j]'hj).A_piece) ∧
    ((pieces[i]'hi).isAlice = false → Disjoint (pieces[i]'hi).B_piece (pieces[j]'hj).B_piece)

private theorem halvingDecomp_build {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B)))
    (s : Nat) (hs : 2 ≤ s) (A : Finset X) (B : Finset Y)
    (hA_card : A.card ≤ 2 ^ s) (hB_card : B.card ≤ 2 ^ s)
    (hrk : subMatRank M A B ≤ s) :
    ∃ D : HalvingDecomp M A B s, D.pieces.length ≤ 2 ^ (φ s) * (2 * s + 1) := by
  classical
  let K := 2 ^ (φ s)
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by decide)
  have hfuel : ∀ (n t : Nat) (A_cur : Finset X) (B_cur : Finset Y),
      A_cur ⊆ A → B_cur ⊆ B →
      t + n = K * (2 * s + 1) →
      K ^ t * (A_cur.card * B_cur.card) ≤ (K - 1) ^ t * 2 ^ (2 * s) →
      ∃ D : HalvingDecomp M A_cur B_cur s, D.pieces.length ≤ n := by
    intro n
    induction n with
    | zero =>
        intro t A_cur B_cur hAc hBc htn hpot
        have ht_eq : t = K * (2 * s + 1) := by omega
        subst ht_eq
        have hpow_le : 2 ^ (2 * s + 1) * (K - 1) ^ (K * (2 * s + 1)) ≤ K ^ (K * (2 * s + 1)) := by
          rw [pow_mul, pow_mul, ← mul_pow]
          exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow K hK) (2 * s + 1)
        have h2s : 2 * 2 ^ (2 * s) = 2 ^ (2 * s + 1) := by
          rw [pow_succ, mul_comm]
        have hzero : A_cur.card * B_cur.card = 0 := by
          by_contra hnz
          have hge1 : 1 ≤ A_cur.card * B_cur.card := Nat.pos_of_ne_zero hnz
          have hkpos : 0 < K ^ (K * (2 * s + 1)) := Nat.pow_pos (by omega)
          have hbad : 2 * K ^ (K * (2 * s + 1)) ≤ K ^ (K * (2 * s + 1)) := by
            calc 2 * K ^ (K * (2 * s + 1))
                ≤ K ^ (K * (2 * s + 1)) * (A_cur.card * B_cur.card) * 2 := by nlinarith
              _ ≤ (K - 1) ^ (K * (2 * s + 1)) * 2 ^ (2 * s) * 2 := by omega
              _ = 2 ^ (2 * s + 1) * (K - 1) ^ (K * (2 * s + 1)) := by rw [← h2s]; ring
              _ ≤ K ^ (K * (2 * s + 1)) := hpow_le
          omega
        rcases Nat.mul_eq_zero.mp hzero with hA0 | hB0
        · have hAe : A_cur = ∅ := Finset.card_eq_zero.mp hA0
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx
            disjoint := by simp
            early_disj := by simp
          }, by simp⟩
        · have hBe : B_cur = ∅ := Finset.card_eq_zero.mp hB0
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun _ _ y hy => by simp [hBe] at hy
            disjoint := by simp
            early_disj := by simp
          }, by simp⟩
    | succ n' ih =>
        intro t A_cur B_cur hAc hBc htn hpot
        by_cases hAne : A_cur.Nonempty
        · by_cases hBne : B_cur.Nonempty
          · have hr_cur : subMatRank M A_cur B_cur ≤ s :=
              (subMatRank_mono M hAc hBc).trans hrk
            by_cases hr2 : subMatRank M A_cur B_cur ≤ 1
            · have hr_half : subMatRank M A_cur B_cur ≤ (s + 1) / 2 := by omega
              exact ⟨{
                pieces := [⟨true, A_cur, B_cur⟩]
                sub := fun p hp => by simp at hp; subst hp; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
                rank_le := fun p hp => by simp at hp; subst hp; exact hr_half
                covers := fun x hx y hy => ⟨⟨true, A_cur, B_cur⟩, by simp, hx, hy⟩
                disjoint := fun i j hi hj hne => by simp at hi hj; omega
                early_disj := fun i j hi hj hij => by simp at hi hj; omega
              }, by simp⟩
            · have hge2 : 2 ≤ subMatRank M A_cur B_cur := by omega
              obtain ⟨A', B', v, hA'sub, hB'sub, hA'ne, hB'ne, hmono, hdens⟩ :=
                hRect A_cur B_cur hAne hBne hge2
              have hφ_le : 2 ^ (φ (subMatRank M A_cur B_cur)) ≤ K :=
                Nat.pow_le_pow_right (by decide) (hφ_mono _ _ hr_cur)
              have hdensK : A_cur.card * B_cur.card ≤ A'.card * B'.card * K :=
                hdens.trans (Nat.mul_le_mul_left _ hφ_le)
              have hA'_bound : A_cur.card ≤ A'.card * K := by
                have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                have hBpos : 0 < B_cur.card := hBne.card_pos
                have hmul : A_cur.card * B_cur.card ≤ (A'.card * K) * B_cur.card := by
                  calc A_cur.card * B_cur.card
                      ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A'.card * B_cur.card * K := by gcongr
                    _ = (A'.card * K) * B_cur.card := by ring
                exact Nat.le_of_mul_le_mul_right hmul hBpos
              have hB'_bound : B_cur.card ≤ B'.card * K := by
                have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                have hApos : 0 < A_cur.card := hAne.card_pos
                have hmul : A_cur.card * B_cur.card ≤ A_cur.card * (B'.card * K) := by
                  calc A_cur.card * B_cur.card
                      ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A_cur.card * B'.card * K := by gcongr
                    _ = A_cur.card * (B'.card * K) := by ring
                exact Nat.le_of_mul_le_mul_left hmul hApos
              rcases mono_rect_halves_rank M hA'sub hB'sub hA'ne hB'ne hmono with hL | hR
              · have hrL : subMatRank M A' B_cur ≤ (s + 1) / 2 :=
                  hL.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))
                let A_rem := A_cur \ A'
                have hrem_pot : K ^ (t + 1) * (A_rem.card * B_cur.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by
                  have hA_rem : K * A_rem.card ≤ (K - 1) * A_cur.card := by
                    have hdiff : A_rem.card = A_cur.card - A'.card :=
                      Finset.card_sdiff_of_subset hA'sub
                    have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                    rw [hdiff]
                    zify [hA'le, hK]
                    nlinarith
                  calc K ^ (t + 1) * (A_rem.card * B_cur.card)
                      = K ^ t * ((K * A_rem.card) * B_cur.card) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (((K - 1) * A_cur.card) * B_cur.card) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_rem B_cur
                  (Finset.sdiff_subset.trans hAc) hBc (by omega) hrem_pot
                let head : HalvingPiece X Y := ⟨true, A', B_cur⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨hA'sub, Finset.Subset.rfl⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1.trans Finset.sdiff_subset, hpD.2⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrL
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hxA' : x ∈ A'
                    · exact ⟨head, List.mem_cons_self, hxA', hy⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ := D'.covers x (Finset.mem_sdiff.mpr ⟨hx, hxA'⟩) y hy
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  disjoint := fun i j hi hj hne x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩ => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => exact hne rfl
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            have hnot : x ∉ A' := (Finset.mem_sdiff.mp (hp.1 hxj)).2
                            exact hnot hxi
                    | succ i' =>
                        cases j with
                        | zero =>
                            have hp := D'.sub (D'.pieces[i']'(by simpa using hi))
                              (List.getElem_mem _)
                            have hnot : x ∉ A' := (Finset.mem_sdiff.mp (hp.1 hxi)).2
                            exact hnot hxj
                        | succ j' =>
                            exact D'.disjoint i' j' (by simpa using hi) (by simpa using hj)
                              (by omega) x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun _ => Finset.disjoint_left.mpr fun x hxA' hx_rem => ?_,
                              fun h => by simp [head] at h⟩
                            exact (Finset.mem_sdiff.mp (hp.1 hx_rem)).2 hxA'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
              · have hrR : subMatRank M A_cur B' ≤ (s + 1) / 2 :=
                  hR.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))
                let B_rem := B_cur \ B'
                have hrem_pot : K ^ (t + 1) * (A_cur.card * B_rem.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by
                  have hB_rem : K * B_rem.card ≤ (K - 1) * B_cur.card := by
                    have hdiff : B_rem.card = B_cur.card - B'.card :=
                      Finset.card_sdiff_of_subset hB'sub
                    have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                    rw [hdiff]
                    zify [hB'le, hK]
                    nlinarith
                  calc K ^ (t + 1) * (A_cur.card * B_rem.card)
                      = K ^ t * (A_cur.card * (K * B_rem.card)) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (A_cur.card * ((K - 1) * B_cur.card)) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_cur B_rem
                  hAc (Finset.sdiff_subset.trans hBc) (by omega) hrem_pot
                let head : HalvingPiece X Y := ⟨false, A_cur, B'⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨Finset.Subset.rfl, hB'sub⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1, hpD.2.trans Finset.sdiff_subset⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrR
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hyB' : y ∈ B'
                    · exact ⟨head, List.mem_cons_self, hx, hyB'⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ := D'.covers x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB'⟩)
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  disjoint := fun i j hi hj hne x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩ => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => exact hne rfl
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            have hnot : y ∉ B' := (Finset.mem_sdiff.mp (hp.2 hyj)).2
                            exact hnot hyi
                    | succ i' =>
                        cases j with
                        | zero =>
                            have hp := D'.sub (D'.pieces[i']'(by simpa using hi))
                              (List.getElem_mem _)
                            have hnot : y ∉ B' := (Finset.mem_sdiff.mp (hp.2 hyi)).2
                            exact hnot hyj
                        | succ j' =>
                            exact D'.disjoint i' j' (by simpa using hi) (by simpa using hj)
                              (by omega) x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun h => by simp [head] at h,
                              fun _ => Finset.disjoint_left.mpr fun y hyB' hy_rem => ?_⟩
                            exact (Finset.mem_sdiff.mp (hp.2 hy_rem)).2 hyB'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
          · have hBe : B_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            exact ⟨{
              pieces := []
              sub := by simp
              rank_le := by simp
              covers := fun _ _ y hy => by simp [hBe] at hy
              disjoint := by simp
              early_disj := by simp
            }, Nat.zero_le _⟩
        · have hAe : A_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx
            disjoint := by simp
            early_disj := by simp
          }, Nat.zero_le _⟩
  have hinit : K ^ 0 * (A.card * B.card) ≤ (K - 1) ^ 0 * 2 ^ (2 * s) := by
    simp only [pow_zero, one_mul]
    calc A.card * B.card ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hA_card hB_card
      _ = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
  exact hfuel (K * (2 * s + 1)) 0 A B Finset.Subset.rfl Finset.Subset.rfl (Nat.zero_add _) hinit

private def findAlicePiece {X Y : Type*} [DecidableEq X] :
    List (HalvingPiece X Y) → X → Nat
  | [], _ => 0
  | p :: ps, x =>
      if p.isAlice && decide (x ∈ p.A_piece) then 0 else findAlicePiece ps x + 1

private def findBobPiece {X Y : Type*} [DecidableEq Y] :
    List (HalvingPiece X Y) → Y → Nat
  | [], _ => 0
  | p :: ps, y =>
      if !p.isAlice && decide (y ∈ p.B_piece) then 0 else findBobPiece ps y + 1

private theorem findAlicePiece_le {X Y : Type*} [DecidableEq X] (x : X) :
    ∀ ps : List (HalvingPiece X Y), findAlicePiece ps x ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      dsimp only [findAlicePiece]
      split_ifs <;> simp [findAlicePiece_le x ps]

private theorem findBobPiece_le {X Y : Type*} [DecidableEq Y] (y : Y) :
    ∀ ps : List (HalvingPiece X Y), findBobPiece ps y ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      dsimp only [findBobPiece]
      split_ifs <;> simp [findBobPiece_le y ps]

private theorem findAlicePiece_eq_of_mem {X Y : Type*} [DecidableEq X]
    (ps : List (HalvingPiece X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hA : (ps[k]'hk).isAlice = true) (hmem : x ∈ (ps[k]'hk).A_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = true →
      x ∉ (ps[j]'(hj.trans hk)).A_piece) :
    findAlicePiece ps x = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hA hmem
          simp [findAlicePiece, hA, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = true ∧ x ∈ p.A_piece) := by
            intro ⟨hpa, hpx⟩
            exact hnone 0 (Nat.zero_lt_succ k') hpa hpx
          have hcond : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findAlicePiece]
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hA) (by simpa using hmem)
            (fun j hj hja => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hja))
          omega

private theorem findAlicePiece_gt_of_none {X Y : Type*} [DecidableEq X]
    (ps : List (HalvingPiece X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) → (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = true →
      x ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).A_piece) :
    k < findAlicePiece ps x := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = true ∧ x ∈ p.A_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findAlicePiece]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hja =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hja)
          omega

private theorem findBobPiece_eq_of_mem {X Y : Type*} [DecidableEq Y]
    (ps : List (HalvingPiece X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hB : (ps[k]'hk).isAlice = false) (hmem : y ∈ (ps[k]'hk).B_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = false →
      y ∉ (ps[j]'(hj.trans hk)).B_piece) :
    findBobPiece ps y = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hB hmem
          simp [findBobPiece, hB, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = false ∧ y ∈ p.B_piece) := by
            intro ⟨hpb, hpy⟩
            exact hnone 0 (Nat.zero_lt_succ k') hpb hpy
          have hcond : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findBobPiece]
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hB) (by simpa using hmem)
            (fun j hj hjb => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hjb))
          omega

private theorem findBobPiece_gt_of_none {X Y : Type*} [DecidableEq Y]
    (ps : List (HalvingPiece X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) → (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = false →
      y ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).B_piece) :
    k < findBobPiece ps y := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = false ∧ y ∈ p.B_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findBobPiece]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hjb =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hjb)
          omega

private theorem min_findAlice_findBob_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {A : Finset X} {B : Finset Y} {s : Nat}
    (D : HalvingDecomp M A B s) {x : X} {y : Y} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ (hk : min (findAlicePiece D.pieces x) (findBobPiece D.pieces y) < D.pieces.length),
      x ∈ (D.pieces[min (findAlicePiece D.pieces x) (findBobPiece D.pieces y)]'hk).A_piece ∧
      y ∈ (D.pieces[min (findAlicePiece D.pieces x) (findBobPiece D.pieces y)]'hk).B_piece := by
  obtain ⟨p, hp, hxp, hyp⟩ := D.covers x hx y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hnoA : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = true →
      x ∉ (D.pieces[j]'(hj.trans hk)).A_piece := by
    intro j hj hja hxj
    have hdisj := (D.early_disj j k (hj.trans hk) hk hj).1 hja
    exact Finset.disjoint_left.mp hdisj hxj hxp
  have hnoB : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = false →
      y ∉ (D.pieces[j]'(hj.trans hk)).B_piece := by
    intro j hj hjb hyj
    have hdisj := (D.early_disj j k (hj.trans hk) hk hj).2 hjb
    exact Finset.disjoint_left.mp hdisj hyj hyp
  cases hpk : (D.pieces[k]'hk).isAlice
  · have hb_eq := findBobPiece_eq_of_mem D.pieces y k hk hpk hyp hnoB
    have ha_gt := findAlicePiece_gt_of_none D.pieces x k hk fun j hj hja => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoA j hlt hja
      · simp [hpk] at hja
    have hmin : min (findAlicePiece D.pieces x) (findBobPiece D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]
  · have ha_eq := findAlicePiece_eq_of_mem D.pieces x k hk hpk hxp hnoA
    have hb_gt := findBobPiece_gt_of_none D.pieces y k hk fun j hj hjb => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoB j hlt hjb
      · simp [hpk] at hjb
    have hmin : min (findAlicePiece D.pieces x) (findBobPiece D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]

/-- **Nisan–Wigderson (1995) Rank-Halving Protocol Theorem:**
If every rank-`≥ 2` submatrix `A × B` of `M` contains a monochromatic rectangle of density at least
`2 ^ (-φ (subMatRank M A B))` (for monotone `φ`), then `M` has deterministic communication
complexity at most `2 * Nat.clog 2 r * (φ r + Nat.clog 2 (2 * r + 2)) + 2`, where
`r = matRank M`. -/
theorem nisan_wigderson_protocol_of_rect_density {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B))) :
    HasCCCost M (2 * Nat.clog 2 (matRank M) * (φ (matRank M) + Nat.clog 2 (2 * matRank M + 2)) + 2) := by
  classical
  let R := matRank M
  have hbuild : ∀ s : Nat, s ≤ R →
      ∀ (A : Finset X) (B : Finset Y), subMatRank M A B ≤ s →
        ∃ π : DetCommProtocol X Y Bool,
          π.ccCost ≤ 2 * Nat.clog 2 s * (φ R + Nat.clog 2 (2 * R + 2)) + 2 ∧
          ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro hsR A B hrAB
        by_cases hs1 : s ≤ 1
        · obtain ⟨π, hcost, heval⟩ := detComm_of_subMatRank_le_one M A B (hrAB.trans hs1)
          exact ⟨π, hcost.trans (Nat.le_add_left _ _), heval⟩
        · have hs2 : 2 ≤ s := by omega
          obtain ⟨A₀, B₀, repA, repB, hA₀sub, hB₀sub, hrepA, hrepB, hMeq, hA₀c, hB₀c⟩ :=
            dedup_rows_cols M A B
          have hr₀ : subMatRank M A₀ B₀ ≤ s := (subMatRank_mono M hA₀sub hB₀sub).trans hrAB
          have hA₀cs : A₀.card ≤ 2 ^ s := hA₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
          have hB₀cs : B₀.card ≤ 2 ^ s := hB₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
          obtain ⟨D, hDlen⟩ := halvingDecomp_build M φ hφ_mono hRect s hs2 A₀ B₀ hA₀cs hB₀cs hr₀
          let s' := (s + 1) / 2
          have hs'_lt : s' < s := by omega
          have hs'_R : s' ≤ R := hs'_lt.le.trans hsR
          have hsub_proto : ∀ (k : Nat) (hk : k < D.pieces.length),
              ∃ π : DetCommProtocol X Y Bool,
                π.ccCost ≤ 2 * Nat.clog 2 s' * (φ R + Nat.clog 2 (2 * R + 2)) + 2 ∧
                ∀ x ∈ (D.pieces[k]'hk).A_piece, ∀ y ∈ (D.pieces[k]'hk).B_piece,
                  π.eval x y = M x y :=
            fun k hk => ih s' hs'_lt hs'_R (D.pieces[k]'hk).A_piece (D.pieces[k]'hk).B_piece
              (D.rank_le _ (List.getElem_mem hk))
          choose subP hsubCost hsubEval using hsub_proto
          let L := φ R + Nat.clog 2 (2 * R + 2)
          have hlen_lt : D.pieces.length < 2 ^ L := by
            have h1 : D.pieces.length ≤ 2 ^ φ s * (2 * s + 1) := hDlen
            have h2 : 2 ^ φ s ≤ 2 ^ φ R := Nat.pow_le_pow_right (by decide) (hφ_mono s R hsR)
            have h3 : 2 * s + 1 < 2 * R + 2 := by omega
            have h4 : 2 * R + 2 ≤ 2 ^ Nat.clog 2 (2 * R + 2) := Nat.le_pow_clog (by decide) _
            calc D.pieces.length
                ≤ 2 ^ φ s * (2 * s + 1) := h1
              _ < 2 ^ φ R * (2 * R + 2) := by
                  have hpos : 0 < 2 ^ φ R := Nat.pow_pos (by decide)
                  nlinarith
              _ ≤ 2 ^ φ R * 2 ^ Nat.clog 2 (2 * R + 2) :=
                  Nat.mul_le_mul_left _ h4
              _ = 2 ^ L := by rw [← pow_add]
          let leafProto : Nat → Nat → DetCommProtocol X Y Bool := fun iA iB =>
            let idx := min iA iB
            if hk : idx < D.pieces.length then subP idx hk else .leaf false
          let π₀ : DetCommProtocol X Y Bool :=
            aliceSendBits (findAlicePiece D.pieces) L fun iA =>
              bobSendBits (findBobPiece D.pieces) L fun iB => leafProto iA iB
          refine ⟨detProtoComap repA repB π₀, ?_, ?_⟩
          · rw [detProtoComap_ccCost]
            have hclog : Nat.clog 2 s = Nat.clog 2 s' + 1 := by
              have h1 : 1 < s := by omega
              rw [Nat.clog_of_one_lt (by decide : 1 < 2) h1]
              have harg : (s + 2 - 1) / 2 = s' := by
                dsimp only [s']
                omega
              rw [harg]
            have hcost_leaf : ∀ iA iB, (leafProto iA iB).ccCost ≤
                2 * Nat.clog 2 s' * (φ R + Nat.clog 2 (2 * R + 2)) + 2 := by
              intro iA iB
              dsimp only [leafProto]
              split_ifs with hk
              · exact hsubCost _ hk
              · simp [DetCommProtocol.ccCost]
            have hcost_bob : ∀ iA, (bobSendBits (findBobPiece D.pieces) L (leafProto iA)).ccCost ≤
                2 * Nat.clog 2 s' * (φ R + Nat.clog 2 (2 * R + 2)) + 2 + L :=
              fun iA => bobSendBits_ccCost_le _ L _ _ (hcost_leaf iA)
            have hcost_top := aliceSendBits_ccCost_le (findAlicePiece D.pieces) L _ _ hcost_bob
            refine hcost_top.trans (le_of_eq ?_)
            rw [hclog]
            dsimp only [L]
            ring
          · intro x hx y hy
            rw [detProtoComap_eval]
            have hx₀ : repA x ∈ A₀ := hrepA x hx
            have hy₀ : repB y ∈ B₀ := hrepB y hy
            have ha_lt : findAlicePiece D.pieces (repA x) < 2 ^ L :=
              (findAlicePiece_le (repA x) D.pieces).trans_lt hlen_lt
            have hb_lt : findBobPiece D.pieces (repB y) < 2 ^ L :=
              (findBobPiece_le (repB y) D.pieces).trans_lt hlen_lt
            dsimp only [π₀]
            rw [aliceSendBits_eval, bobSendBits_eval, Nat.mod_eq_of_lt ha_lt,
              Nat.mod_eq_of_lt hb_lt]
            obtain ⟨hk, hmemA, hmemB⟩ := min_findAlice_findBob_eq D hx₀ hy₀
            simp only [leafProto, hk, ↓reduceDIte]
            exact (hsubEval _ hk (repA x) hmemA (repB y) hmemB).trans (hMeq x hx y hy)
  obtain ⟨π, hcost, heval⟩ := hbuild R (le_refl R) Finset.univ Finset.univ (by rw [subMatRank_univ])
  exact ⟨π, hcost, fun x y => heval x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- Recursive partition-size upper bound produced by Nisan–Wigderson rank-halving. -/
def nwPartBound (φ : Nat → Nat) : Nat → Nat
  | 0 => 1
  | 1 => 4
  | s + 2 =>
      let r := s + 2
      2 ^ (φ r) * (2 * r + 1) * nwPartBound φ ((r + 1) / 2)
termination_by s => s
decreasing_by
  omega

private theorem nwPartBound_succ_succ (φ : Nat → Nat) (m : Nat) :
    nwPartBound φ (m + 2) =
      2 ^ (φ (m + 2)) * (2 * (m + 2) + 1) * nwPartBound φ ((m + 2 + 1) / 2) := by
  rw [nwPartBound]

private structure SubRectPartition {X Y : Type} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) where
  parts : List (MonoRect X Y Bool)
  covers : ∀ x ∈ A, ∀ y ∈ B, ∃ r ∈ parts, r.mem x y = true
  disjoint : ∀ (i j : Nat) (hi : i < parts.length) (hj : j < parts.length), i ≠ j →
    ∀ x ∈ A, ∀ y ∈ B, ¬ ((parts[i]'hi).mem x y = true ∧ (parts[j]'hj).mem x y = true)
  monochromatic : ∀ r ∈ parts, ∀ x ∈ A, ∀ y ∈ B, r.mem x y = true → M x y = r.val

private theorem list_filter_len_le_one_of_disjoint {β : Type*} (p : β → Bool) :
    ∀ (l : List β),
      (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j →
        ¬ (p (l[i]'hi) = true ∧ p (l[j]'hj) = true)) →
      (l.filter p).length ≤ 1
  | [], _ => by simp
  | b :: bs, hdisj => by
      have hdisj' : ∀ (i j : Nat) (hi : i < bs.length) (hj : j < bs.length), i ≠ j →
          ¬ (p (bs[i]'hi) = true ∧ p (bs[j]'hj) = true) := by
        intro i j hi hj hne
        exact hdisj (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
      have hih := list_filter_len_le_one_of_disjoint p bs hdisj'
      simp only [List.filter_cons]
      cases hpb : p b
      · simpa using hih
      · have hnone : ∀ b' ∈ bs, p b' = false := by
          intro b' hb'
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'
          by_contra htrue
          have ht : p bs[j] = true := Bool.eq_true_of_not_eq_false htrue
          exact hdisj 0 (j + 1) (by simp) (by simp [hj]) (by omega) ⟨hpb, ht⟩
        have hlen0 : (bs.filter p).length = 0 := by
          clear hdisj hdisj' hih
          induction bs with
          | nil => rfl
          | cons c cs ihc =>
              simp only [List.filter_cons, hnone c List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
              exact ihc fun z hz => hnone z (List.mem_cons_of_mem c hz)
        simp [hlen0]

private theorem list_filter_len_one_unique_local {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (l.filter p).length ≤ 1 →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → ¬ (p (l[i]'hi) = true ∧ p (l[j]'hj) = true)
  | [], _, i, j, hi, _, _ => by simp at hi
  | a :: as, hlen, i, j, hi, hj, hne => by
      intro ⟨hpi, hpj⟩
      have hsub_le : (as.filter p).length ≤ 1 :=
        (List.Sublist.length_le ((List.sublist_cons_self a as).filter p)).trans hlen
      cases i with
      | zero =>
          cases j with
          | zero => exact hne rfl
          | succ j' =>
              have hj' : j' < as.length := by simpa [List.length_cons] using hj
              have hmem : as[j']'hj' ∈ as.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem _, hpj⟩
              have hpos : 0 < (as.filter p).length :=
                List.length_pos_of_ne_nil (fun hn => by rw [hn] at hmem; cases hmem)
              have hpi0 : p a = true := by simpa using hpi
              have hcons : (a :: as).filter p = a :: as.filter p := by
                simp [List.filter_cons, hpi0]
              rw [hcons, List.length_cons] at hlen
              omega
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < as.length := by simpa [List.length_cons] using hi
              have hmem : as[i']'hi' ∈ as.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem _, hpi⟩
              have hpos : 0 < (as.filter p).length :=
                List.length_pos_of_ne_nil (fun hn => by rw [hn] at hmem; cases hmem)
              have hpj0 : p a = true := by simpa using hpj
              have hcons : (a :: as).filter p = a :: as.filter p := by
                simp [List.filter_cons, hpj0]
              rw [hcons, List.length_cons] at hlen
              omega
          | succ j' =>
              exact list_filter_len_one_unique_local p as hsub_le i' j'
                (by simpa [List.length_cons] using hi) (by simpa [List.length_cons] using hj)
                (by omega) ⟨hpi, hpj⟩

private theorem list_flatMap_filter_zero {α β : Type*} (L : List α)
    (g : α → List β) (memB : β → Bool)
    (hz : ∀ a ∈ L, ((g a).filter memB).length = 0) :
    ((L.flatMap g).filter memB).length = 0 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      rw [hz a List.mem_cons_self, ih fun b hb => hz b (List.mem_cons_of_mem a hb)]

private theorem flatMap_filter_len_le_one {α β : Type*} (L : List α)
    (g : α → List β) (memP : α → Bool) (memB : β → Bool)
    (huniqP : ∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i ≠ j →
      ¬ (memP (L[i]'hi) = true ∧ memP (L[j]'hj) = true))
    (hsubB : ∀ a ∈ L, ((g a).filter memB).length ≤ if memP a then 1 else 0) :
    ((L.flatMap g).filter memB).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons a as ih =>
      have huniq' : ∀ (i j : Nat) (hi : i < as.length) (hj : j < as.length), i ≠ j →
          ¬ (memP (as[i]'hi) = true ∧ memP (as[j]'hj) = true) := by
        intro i j hi hj hne
        exact huniqP (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
      have hih := ih huniq' fun x hx => hsubB x (List.mem_cons_of_mem a hx)
      have ha_sub := hsubB a List.mem_cons_self
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      cases hma : memP a
      · simp only [hma, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at ha_sub
        omega
      · have has_zero : ((as.flatMap g).filter memB).length = 0 := by
          refine list_flatMap_filter_zero as g memB fun b hb => ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          have hbf : memP as[j] = false := by
            by_contra hb_ne
            have hb_t : memP as[j] = true := Bool.eq_true_of_not_eq_false hb_ne
            exact huniqP 0 (j + 1) (by simp) (by simp [hj]) (by omega) ⟨hma, hb_t⟩
          have hb_len := hsubB as[j] (List.mem_cons_of_mem a (List.getElem_mem hj))
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hb_len
          exact hb_len
        simp only [hma, ↓reduceIte] at ha_sub
        omega

/-- **Nisan–Wigderson (1995) Partition-Number Theorem:**
Under the same density hypothesis as `nisan_wigderson_protocol_of_rect_density`, `M` has a
`MonoRectPartition` of size at most `nwPartBound φ (matRank M)`. -/
theorem nisan_wigderson_partition_of_rect_density {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B))) :
    HasRectPartition M (nwPartBound φ (matRank M)) := by
  classical
  have hbuild : ∀ (s : Nat) (A : Finset X) (B : Finset Y), subMatRank M A B ≤ s →
      ∃ P : SubRectPartition M A B, P.parts.length ≤ nwPartBound φ s := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro A B hrAB
        by_cases hs0 : s = 0
        · subst hs0
          have hz := (subMatRank_eq_zero_iff M A B).mp (Nat.le_zero.mp hrAB)
          refine ⟨{
            parts := [⟨fun _ => true, fun _ => true, false⟩]
            covers := fun x _ y _ => ⟨_, List.mem_cons_self, by simp [MonoRect.mem]⟩
            disjoint := fun i j hi hj hne => by simp at hi hj; omega
            monochromatic := fun r hr x hx y hy _ => by
              simp only [List.mem_singleton] at hr; subst hr; exact hz x hx y hy
          }, by simp [nwPartBound]⟩
        · by_cases hs1 : s = 1
          · subst hs1
            rcases rank_le_one_decomp M A B hrAB with h0 | ⟨fA, gB, hfg⟩
            · refine ⟨{
                parts := [⟨fun _ => true, fun _ => true, false⟩]
                covers := fun x _ y _ => ⟨_, List.mem_cons_self, by simp [MonoRect.mem]⟩
                disjoint := fun i j hi hj hne => by simp at hi hj; omega
                monochromatic := fun r hr x hx y hy _ => by
                  simp only [List.mem_singleton] at hr; subst hr; exact h0 x hx y hy
              }, by simp [nwPartBound]⟩
            · let rTT : MonoRect X Y Bool := ⟨fA, gB, true⟩
              let rTF : MonoRect X Y Bool := ⟨fA, fun y => !gB y, false⟩
              let rFT : MonoRect X Y Bool := ⟨fun x => !fA x, gB, false⟩
              let rFF : MonoRect X Y Bool := ⟨fun x => !fA x, fun y => !gB y, false⟩
              refine ⟨{
                parts := [rTT, rTF, rFT, rFF]
                covers := fun x _ y _ => by
                  cases hx : fA x <;> cases hy : gB y
                  · exact ⟨rFF, by simp, by simp [rFF, MonoRect.mem, hx, hy]⟩
                  · exact ⟨rFT, by simp, by simp [rFT, MonoRect.mem, hx, hy]⟩
                  · exact ⟨rTF, by simp, by simp [rTF, MonoRect.mem, hx, hy]⟩
                  · exact ⟨rTT, by simp, by simp [rTT, MonoRect.mem, hx, hy]⟩
                disjoint := fun i j hi hj hne x _ y _ ⟨hmi, hmj⟩ => by
                  change i < 4 at hi
                  change j < 4 at hj
                  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
                    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
                    simp_all [rTT, rTF, rFT, rFF, MonoRect.mem]
                monochromatic := fun r hr x hx y hy hmem => by
                  rw [hfg x hx y hy]
                  rcases List.mem_cons.mp hr with rfl | hr
                  · simp_all [rTT, MonoRect.mem]
                  rcases List.mem_cons.mp hr with rfl | hr
                  · simp_all [rTF, MonoRect.mem]
                  rcases List.mem_cons.mp hr with rfl | hr
                  · simp_all [rFT, MonoRect.mem]
                  simp only [List.mem_singleton] at hr; subst hr
                  simp_all [rFF, MonoRect.mem]
              }, by simp [nwPartBound]⟩
          · have hs2 : 2 ≤ s := by omega
            obtain ⟨A₀, B₀, repA, repB, hA₀sub, hB₀sub, hrepA, hrepB, hMeq, hA₀c, hB₀c⟩ :=
              dedup_rows_cols M A B
            have hr₀ : subMatRank M A₀ B₀ ≤ s := (subMatRank_mono M hA₀sub hB₀sub).trans hrAB
            have hA₀cs : A₀.card ≤ 2 ^ s := hA₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
            have hB₀cs : B₀.card ≤ 2 ^ s := hB₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
            obtain ⟨D, hDlen⟩ := halvingDecomp_build M φ hφ_mono hRect s hs2 A₀ B₀ hA₀cs hB₀cs hr₀
            let s' := (s + 1) / 2
            have hs'_lt : s' < s := by omega
            have hsub_part : ∀ p ∈ D.pieces, ∃ P : SubRectPartition M p.A_piece p.B_piece,
                P.parts.length ≤ nwPartBound φ s' :=
              fun p hp => ih s' hs'_lt p.A_piece p.B_piece (D.rank_le p hp)
            choose subPart hsubLen using hsub_part
            let restrictRect : HalvingPiece X Y → MonoRect X Y Bool → MonoRect X Y Bool :=
              fun p r => ⟨fun x => decide (repA x ∈ p.A_piece) && r.A (repA x),
                          fun y => decide (repB y ∈ p.B_piece) && r.B (repB y), r.val⟩
            let piecesWithIdx := D.pieces.attach
            let allParts : List (MonoRect X Y Bool) :=
              piecesWithIdx.flatMap fun p => (subPart p.1 p.2).parts.map (restrictRect p.1)
            have hlen_all : allParts.length ≤ D.pieces.length * nwPartBound φ s' := by
              have hflat : ∀ (ps : List { p : HalvingPiece X Y // p ∈ D.pieces }),
                  (ps.flatMap fun p => (subPart p.1 p.2).parts.map (restrictRect p.1)).length ≤
                    ps.length * nwPartBound φ s' := by
                intro ps
                induction ps with
                | nil => simp
                | cons p ps ihp =>
                    simp only [List.flatMap_cons, List.length_append, List.length_map,
                      List.length_cons, Nat.succ_mul]
                    have h1 := hsubLen p.1 p.2
                    omega
              calc allParts.length
                  ≤ piecesWithIdx.length * nwPartBound φ s' := hflat piecesWithIdx
                _ = D.pieces.length * nwPartBound φ s' := by simp [piecesWithIdx]
            have hbound_nw : D.pieces.length * nwPartBound φ s' ≤ nwPartBound φ s := by
              obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
              rw [nwPartBound_succ_succ]
              exact Nat.mul_le_mul_right _ hDlen
            have hcov : ∀ x ∈ A, ∀ y ∈ B, ∃ r ∈ allParts, r.mem x y = true := by
              intro x hx y hy
              obtain ⟨p, hp, hxp, hyp⟩ := D.covers (repA x) (hrepA x hx) (repB y) (hrepB y hy)
              obtain ⟨r, hr, hrm⟩ := (subPart p hp).covers (repA x) hxp (repB y) hyp
              refine ⟨restrictRect p r, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_attach _ _,
                List.mem_map.mpr ⟨r, hr, rfl⟩⟩, ?_⟩
              simp only [restrictRect, MonoRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hrm ⊢
              exact ⟨⟨hxp, hrm.1⟩, ⟨hyp, hrm.2⟩⟩
            have hmono : ∀ r ∈ allParts, ∀ x ∈ A, ∀ y ∈ B, r.mem x y = true → M x y = r.val := by
              intro r hr x hx y hy hm
              obtain ⟨⟨p, hp⟩, _, hrp⟩ := List.mem_flatMap.mp hr
              obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hrp
              simp only [restrictRect, MonoRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hm
              have hm₀ : r₀.mem (repA x) (repB y) = true := by
                simp [MonoRect.mem, hm.1.2, hm.2.2]
              have hval := (subPart p hp).monochromatic r₀ hr₀ (repA x) hm.1.1 (repB y) hm.2.1 hm₀
              exact (hMeq x hx y hy).symm.trans hval
            have hdisj : ∀ (i j : Nat) (hi : i < allParts.length) (hj : j < allParts.length),
                i ≠ j → ∀ x ∈ A, ∀ y ∈ B,
                  ¬ ((allParts[i]'hi).mem x y = true ∧ (allParts[j]'hj).mem x y = true) := by
              intro i j hi hj hne x _hx y _hy
              let memP : { p : HalvingPiece X Y // p ∈ D.pieces } → Bool :=
                fun p => decide (repA x ∈ p.1.A_piece ∧ repB y ∈ p.1.B_piece)
              have huniqP : ∀ (i' j' : Nat) (hi' : i' < piecesWithIdx.length)
                  (hj' : j' < piecesWithIdx.length), i' ≠ j' →
                  ¬ (memP (piecesWithIdx[i']'hi') = true ∧ memP (piecesWithIdx[j']'hj') = true) := by
                intro i' j' hi' hj' hne' ⟨hpi, hpj⟩
                have hi'' : i' < D.pieces.length := by simpa [piecesWithIdx] using hi'
                have hj'' : j' < D.pieces.length := by simpa [piecesWithIdx] using hj'
                simp only [memP, decide_eq_true_eq, piecesWithIdx, List.getElem_attach] at hpi hpj
                exact D.disjoint i' j' hi'' hj'' hne' (repA x) (repB y) ⟨hpi, hpj⟩
              have hsubB : ∀ p ∈ piecesWithIdx,
                  (((subPart p.1 p.2).parts.map (restrictRect p.1)).filter
                    (fun r => r.mem x y)).length ≤ if memP p then 1 else 0 := by
                intro p _
                by_cases hmp : memP p = true
                · simp only [hmp, ↓reduceIte]
                  have hmp' : repA x ∈ p.1.A_piece ∧ repB y ∈ p.1.B_piece := by
                    simpa [memP] using hmp
                  have hlen_sub := list_filter_len_le_one_of_disjoint
                    (fun r : MonoRect X Y Bool => r.mem (repA x) (repB y))
                    (subPart p.1 p.2).parts
                    (fun u v hu hv huv =>
                      (subPart p.1 p.2).disjoint u v hu hv huv (repA x) hmp'.1 (repB y) hmp'.2)
                  have hfilter_eq : (((subPart p.1 p.2).parts.map (restrictRect p.1)).filter
                      (fun r => r.mem x y)).length =
                      ((subPart p.1 p.2).parts.filter (fun r => r.mem (repA x) (repB y))).length := by
                    induction (subPart p.1 p.2).parts with
                    | nil => simp
                    | cons r₀ rs ihr =>
                        have hreq : (restrictRect p.1 r₀).mem x y = r₀.mem (repA x) (repB y) := by
                          simp [restrictRect, MonoRect.mem, hmp'.1, hmp'.2]
                        simp only [List.map_cons, List.filter_cons, hreq]
                        cases r₀.mem (repA x) (repB y) <;> simp [ihr]
                  rw [hfilter_eq]
                  exact hlen_sub
                · have hmpf : memP p = false := Bool.eq_false_iff.mpr hmp
                  simp only [hmpf, Bool.false_eq_true, ↓reduceIte, Nat.le_zero]
                  have hnot : ¬ (repA x ∈ p.1.A_piece ∧ repB y ∈ p.1.B_piece) := by
                    simpa [memP] using hmp
                  induction (subPart p.1 p.2).parts with
                  | nil => simp
                  | cons r₀ rs ihr =>
                      have hreq : (restrictRect p.1 r₀).mem x y = false := by
                        simp only [restrictRect, MonoRect.mem, Bool.and_eq_false_iff,
                          decide_eq_false_iff_not]
                        tauto
                      simp only [List.map_cons, List.filter_cons, hreq, Bool.false_eq_true, ↓reduceIte]
                      exact ihr
              have hlen1 := flatMap_filter_len_le_one piecesWithIdx
                (fun p => (subPart p.1 p.2).parts.map (restrictRect p.1)) memP
                (fun r => r.mem x y) huniqP hsubB
              exact list_filter_len_one_unique_local (fun r => r.mem x y) allParts hlen1 i j hi hj hne
            exact ⟨{
              parts := allParts
              covers := hcov
              disjoint := hdisj
              monochromatic := hmono
            }, hlen_all.trans hbound_nw⟩
  obtain ⟨P, hP⟩ := hbuild (matRank M) Finset.univ Finset.univ (by rw [subMatRank_univ])
  exact ⟨{
    parts := P.parts
    covers := fun x y => P.covers x (Finset.mem_univ x) y (Finset.mem_univ y)
    disjoint := fun i j hi hj hne x y =>
      P.disjoint i j hi hj hne x (Finset.mem_univ x) y (Finset.mem_univ y)
    monochromatic := fun r hr x y hm =>
      P.monochromatic r hr x (Finset.mem_univ x) y (Finset.mem_univ y) hm
  }, hP⟩

/-! ## Section 4: Rectangle Discrepancy, `L²` Orthonormal Factorization, & Zero-Error Cleanup -/

/-- Unnormalized combinatorial rectangle discrepancy `∑_{A × B} (-1)^{M x y}`. -/
def rectDiscrepancy {X Y : Type*} (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : Int :=
  ∑ x ∈ A, ∑ y ∈ B, if M x y then (-1 : Int) else 1

/-- Any monochromatic rectangle `A × B` achieves maximum discrepancy `A.card * B.card`. -/
theorem disc_natAbs_eq_of_mono_rect {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) {v : Bool} (hmono : ∀ x ∈ A, ∀ y ∈ B, M x y = v) :
    (rectDiscrepancy M A B).natAbs = A.card * B.card := by
  unfold rectDiscrepancy
  have hsum : (∑ x ∈ A, ∑ y ∈ B, if M x y then (-1 : Int) else 1) =
      ((A.card * B.card : Nat) : Int) * (if v then (-1 : Int) else 1) := by
    calc (∑ x ∈ A, ∑ y ∈ B, if M x y then (-1 : Int) else 1)
        = ∑ _x ∈ A, ∑ _y ∈ B, (if v then (-1 : Int) else 1) := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          rw [hmono x hx y hy]
      _ = ((A.card * B.card : Nat) : Int) * (if v then (-1 : Int) else 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hsum, Int.natAbs_mul, Int.natAbs_natCast]
  cases v <;> simp

private theorem int_natAbs_sum_le {α : Type*} (s : Finset α) (g : α → Int) :
    (∑ a ∈ s, g a).natAbs ≤ ∑ a ∈ s, (g a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Two-Party Discrepancy Method:** If every rectangle `A × B` has
`(rectDiscrepancy M A B).natAbs ≤ D`, then every deterministic protocol `π` satisfies
`|∑_{A × B} (-1)^{M} (-1)^{π}| ≤ 2 ^ π.ccCost * D`. -/
theorem detComm_discrepancy_method {X Y : Type} (M : X → Y → Bool) (D : Nat)
    (hD : ∀ (A : Finset X) (B : Finset Y), (rectDiscrepancy M A B).natAbs ≤ D) :
    ∀ (π : DetCommProtocol X Y Bool) (A : Finset X) (B : Finset Y),
      (∑ x ∈ A, ∑ y ∈ B,
        (if M x y then (-1 : Int) else 1) * (if π.eval x y then (-1 : Int) else 1)).natAbs ≤
        2 ^ π.ccCost * D := by
  classical
  intro π
  induction π with
  | leaf out =>
      intro A B
      have hfac : (∑ x ∈ A, ∑ y ∈ B,
          (if M x y then (-1 : Int) else 1) *
            (if (DetCommProtocol.leaf out).eval x y then (-1 : Int) else 1)) =
          (if out then (-1 : Int) else 1) * rectDiscrepancy M A B := by
        unfold rectDiscrepancy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [DetCommProtocol.eval]
        exact mul_comm _ _
      rw [hfac, Int.natAbs_mul]
      have hs : (if out then (-1 : Int) else 1).natAbs = 1 := by cases out <;> decide
      rw [hs, Nat.one_mul]
      simpa [DetCommProtocol.ccCost] using hD A B
  | alice f l r ihl ihr =>
      intro A B
      have hsplit := Finset.sum_filter_add_sum_filter_not A (fun x => f x = true)
        (fun x => ∑ y ∈ B, (if M x y then (-1 : Int) else 1) *
          (if (DetCommProtocol.alice f l r).eval x y then (-1 : Int) else 1))
      have h1 : (∑ x ∈ A.filter (fun x => f x = true), ∑ y ∈ B,
          (if M x y then (-1 : Int) else 1) *
            (if (DetCommProtocol.alice f l r).eval x y then (-1 : Int) else 1)) =
          ∑ x ∈ A.filter (fun x => f x = true), ∑ y ∈ B,
            (if M x y then (-1 : Int) else 1) * (if r.eval x y then (-1 : Int) else 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hfx : f x = true := (Finset.mem_filter.mp hx).2
        simp [DetCommProtocol.eval, hfx]
      have h2 : (∑ x ∈ A.filter (fun x => ¬ f x = true), ∑ y ∈ B,
          (if M x y then (-1 : Int) else 1) *
            (if (DetCommProtocol.alice f l r).eval x y then (-1 : Int) else 1)) =
          ∑ x ∈ A.filter (fun x => ¬ f x = true), ∑ y ∈ B,
            (if M x y then (-1 : Int) else 1) * (if l.eval x y then (-1 : Int) else 1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hfx : ¬ f x = true := (Finset.mem_filter.mp hx).2
        simp [DetCommProtocol.eval, hfx]
      rw [← hsplit, h1, h2]
      have hr := ihr (A.filter (fun x => f x = true)) B
      have hl := ihl (A.filter (fun x => ¬ f x = true)) B
      have hpr : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hpl : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      calc _ ≤ _ := Int.natAbs_add_le _ _
        _ ≤ 2 ^ r.ccCost * D + 2 ^ l.ccCost * D := Nat.add_le_add hr hl
        _ ≤ 2 ^ max l.ccCost r.ccCost * D + 2 ^ max l.ccCost r.ccCost * D :=
            Nat.add_le_add (Nat.mul_le_mul_right D hpr) (Nat.mul_le_mul_right D hpl)
        _ = 2 ^ (DetCommProtocol.alice f l r).ccCost * D := by
            simp only [DetCommProtocol.ccCost, pow_succ]
            ring
  | bob g l r ihl ihr =>
      intro A B
      have hrow : ∀ x ∈ A, (∑ y ∈ B, (if M x y then (-1 : Int) else 1) *
          (if (DetCommProtocol.bob g l r).eval x y then (-1 : Int) else 1)) =
          (∑ y ∈ B.filter (fun y => g y = true),
            (if M x y then (-1 : Int) else 1) * (if r.eval x y then (-1 : Int) else 1)) +
          ∑ y ∈ B.filter (fun y => ¬ g y = true),
            (if M x y then (-1 : Int) else 1) * (if l.eval x y then (-1 : Int) else 1) := by
        intro x _
        rw [← Finset.sum_filter_add_sum_filter_not B (fun y => g y = true)]
        congr 1
        · refine Finset.sum_congr rfl fun y hy => ?_
          have hgy : g y = true := (Finset.mem_filter.mp hy).2
          simp [DetCommProtocol.eval, hgy]
        · refine Finset.sum_congr rfl fun y hy => ?_
          have hgy : ¬ g y = true := (Finset.mem_filter.mp hy).2
          simp [DetCommProtocol.eval, hgy]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      have hr := ihr A (B.filter (fun y => g y = true))
      have hl := ihl A (B.filter (fun y => ¬ g y = true))
      have hpr : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have hpl : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      calc _ ≤ _ := Int.natAbs_add_le _ _
        _ ≤ 2 ^ r.ccCost * D + 2 ^ l.ccCost * D := Nat.add_le_add hr hl
        _ ≤ 2 ^ max l.ccCost r.ccCost * D + 2 ^ max l.ccCost r.ccCost * D :=
            Nat.add_le_add (Nat.mul_le_mul_right D hpr) (Nat.mul_le_mul_right D hpl)
        _ = 2 ^ (DetCommProtocol.bob g l r).ccCost * D := by
            simp only [DetCommProtocol.ccCost, pow_succ]
            ring

/-- **`L²`-Normalized Row-Space Orthonormal Factorization:**
Every real matrix `M : A → B → ℝ` of rank `r = (Matrix.of M).rank` (with `B` finite and nonempty)
factors as `M x y = inner ℝ (u x) (v y)` in `EuclideanSpace ℝ (Fin r)` satisfying exact
Parseval row norm `‖u x‖ ^ 2 = |B|⁻¹ * ∑ y, (M x y) ^ 2` and total column norm-squared
`∑ y, ‖v y‖ ^ 2 = |B| * r`. -/
theorem rowspace_orthonormal_factorization {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (M : A → B → ℝ) :
    let r := (Matrix.of M).rank
    ∃ (u : A → EuclideanSpace ℝ (Fin r)) (v : B → EuclideanSpace ℝ (Fin r)),
      (∀ x y, inner ℝ (u x) (v y) = M x y) ∧
      (∀ x, ‖u x‖ ^ 2 = (Fintype.card B : ℝ)⁻¹ * ∑ y : B, (M x y) ^ 2) ∧
      (∑ y : B, ‖v y‖ ^ 2 = (Fintype.card B : ℝ) * (r : ℝ)) := by
  classical
  let S : Matrix A B ℝ := Matrix.of M
  let r : Nat := S.rank
  let eB : EuclideanSpace ℝ B ≃ₗ[ℝ] (B → ℝ) := WithLp.linearEquiv 2 ℝ (B → ℝ)
  let rowVec : A → EuclideanSpace ℝ B := fun x => eB.symm (S.row x)
  let V : Submodule ℝ (EuclideanSpace ℝ B) := Submodule.span ℝ (Set.range rowVec)
  have hmapV : V.map (eB : EuclideanSpace ℝ B →ₗ[ℝ] (B → ℝ)) =
      Submodule.span ℝ (Set.range S.row) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe, rowVec, LinearEquiv.apply_symm_apply]
      exact Submodule.subset_span ⟨x, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨rowVec x, Submodule.subset_span ⟨x, rfl⟩,
        by simp only [LinearEquiv.coe_coe, rowVec, LinearEquiv.apply_symm_apply]⟩
  have hfinV : Module.finrank ℝ V = r := by
    have he := eB.finrank_map_eq V
    rw [hmapV, ← Matrix.rank_eq_finrank_span_row S] at he
    exact he.symm
  let b : OrthonormalBasis (Fin r) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hfinV)
  let rowMem : ∀ x : A, V := fun x => ⟨rowVec x, Submodule.subset_span ⟨x, rfl⟩⟩
  let cardB : ℝ := Fintype.card B
  have hcardB_pos : 0 < cardB := Nat.cast_pos.mpr Fintype.card_pos
  let sB : ℝ := Real.sqrt cardB
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr hcardB_pos
  have hsB_sq : sB ^ 2 = cardB := Real.sq_sqrt hcardB_pos.le
  let u : A → EuclideanSpace ℝ (Fin r) := fun x => WithLp.toLp 2 fun k => sB⁻¹ * b.repr (rowMem x) k
  let v : B → EuclideanSpace ℝ (Fin r) :=
    fun y => WithLp.toLp 2 fun k => sB * ((b k : V) : EuclideanSpace ℝ B) y
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro x y
    rw [PiLp.inner_apply]
    have hterm : ∀ k : Fin r, inner ℝ (u x k) (v y k) =
        b.repr (rowMem x) k * ((b k : V) : EuclideanSpace ℝ B) y := by
      intro k
      simp only [u, v, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
      field_simp [hsB_pos.ne']
    simp_rw [hterm]
    have hsum := congrArg (fun z : V => eB (z : EuclideanSpace ℝ B) y) (b.sum_repr (rowMem x))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.linearEquiv_apply] at hsum
    refine hsum.trans ?_
    simp [rowMem, rowVec, S, Matrix.row_apply]
  · intro x
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin r, ‖u x k‖ ^ 2 = cardB⁻¹ * (b.repr (rowMem x) k) ^ 2 := by
      intro k
      simp only [u, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, hsB_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    have hparseval : ∑ k : Fin r, (b.repr (rowMem x) k) ^ 2 = ‖rowMem x‖ ^ 2 := by
      have hn := b.repr.norm_map (rowMem x)
      have hsq : ‖b.repr (rowMem x)‖ ^ 2 = ‖rowMem x‖ ^ 2 := by rw [hn]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [hparseval]
    have hrow : ‖rowMem x‖ ^ 2 = ∑ y : B, (M x y) ^ 2 := by
      change ‖rowVec x‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [rowVec, eB, S, WithLp.coe_symm_linearEquiv, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    rw [hrow]
  · simp_rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ y : B, ∀ k : Fin r, ‖v y k‖ ^ 2 = cardB * (((b k : V) : EuclideanSpace ℝ B) y) ^ 2 := by
      intro y k
      simp only [v, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, hsB_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hnorm1 : ∀ k : Fin r, ∑ y : B, (((b k : V) : EuclideanSpace ℝ B) y) ^ 2 = 1 := by
      intro k
      have hn : ‖(b k : V)‖ = 1 := b.orthonormal.1 k
      have hn' : ‖((b k : V) : EuclideanSpace ℝ B)‖ ^ 2 = 1 := by
        change ‖(b k : V)‖ ^ 2 = 1
        rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn'
      simpa [Real.norm_eq_abs, sq_abs] using hn'
    simp_rw [hnorm1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rfl

/-- **Zero-Error Cleanup Lemma:** Any `{0, 1}` submatrix `A × B` of rank `≤ r` (`r ≥ 1`) whose
`true`-density is at most `1 / (4 * r)` contains a strictly all-`false` monochromatic rectangle
`A₀ × B₀` of density at least `1 / 4` (`4 * A₀.card * B₀.card ≥ A.card * B.card`). -/
theorem zero_error_cleanup_of_sparse {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (r : Nat) (hr_pos : 1 ≤ r)
    (hrk : subMatRank M A B ≤ r) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsparse : ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) ≤ A.card * B.card) :
    ∃ (A₀ : Finset X) (B₀ : Finset Y),
      A₀ ⊆ A ∧ B₀ ⊆ B ∧ A₀.Nonempty ∧ B₀.Nonempty ∧
      A.card * B.card ≤ 4 * A₀.card * B₀.card ∧
      ∀ x ∈ A₀, ∀ y ∈ B₀, M x y = false := by
  classical
  let : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  let M_sub : A → B → ℝ := fun x y => if M x.1 y.1 then 1 else 0
  obtain ⟨u, v, huv, hu_norm, hv_norm⟩ := rowspace_orthonormal_factorization M_sub
  let r_cur : Nat := (Matrix.of M_sub).rank
  have hr_cur_le : r_cur ≤ r := by
    have heq : Matrix.of M_sub =
        (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y) := rfl
    change (Matrix.of M_sub).rank ≤ r
    rw [heq]
    exact hrk
  let A₀ : Finset X := A.filter (fun x => (B.filter (fun y => M x y = true)).card * (2 * r) < B.card)
  let B₀ : Finset Y := B.filter (fun y =>
    if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 ≤ 2 * (r : ℝ) else False)
  have hA₀_sub : A₀ ⊆ A := Finset.filter_subset _ _
  have hB₀_sub : B₀ ⊆ B := Finset.filter_subset _ _
  -- Bound `(A \ A₀).card`
  have hA_rem_card : 2 * (A \ A₀).card ≤ A.card := by
    have hsum_rem : (A \ A₀).card * B.card ≤
        (∑ x ∈ A, (B.filter (fun y => M x y = true)).card) * (2 * r) := by
      have hterm : ∀ x ∈ A \ A₀, B.card ≤ (B.filter (fun y => M x y = true)).card * (2 * r) := by
        intro x hx
        have hxA := (Finset.mem_sdiff.mp hx).1
        have hxNot := (Finset.mem_sdiff.mp hx).2
        simp only [A₀, Finset.mem_filter, hxA, true_and, not_lt] at hxNot
        exact hxNot
      calc (A \ A₀).card * B.card
          = ∑ _x ∈ A \ A₀, B.card := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A \ A₀, (B.filter (fun y => M x y = true)).card * (2 * r) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ x ∈ A, (B.filter (fun y => M x y = true)).card * (2 * r) :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = (∑ x ∈ A, (B.filter (fun y => M x y = true)).card) * (2 * r) := by
            rw [← Finset.sum_mul]
    have hsum_prod : ∑ x ∈ A, (B.filter (fun y => M x y = true)).card =
        ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    have h2 : 2 * (A \ A₀).card * B.card ≤ A.card * B.card := by
      calc 2 * (A \ A₀).card * B.card
          = 2 * ((A \ A₀).card * B.card) := by ring
        _ ≤ 2 * (((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (2 * r)) := by
            apply Nat.mul_le_mul_left
            rwa [← hsum_prod]
        _ = ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card * (4 * r) := by ring
        _ ≤ A.card * B.card := hsparse
    exact Nat.le_of_mul_le_mul_right h2 hBne.card_pos
  have hA₀_card : A.card ≤ 2 * A₀.card := by
    have hsplit := Finset.card_sdiff_add_card_inter A A₀
    have hinter : A ∩ A₀ = A₀ := Finset.inter_eq_right.mpr hA₀_sub
    rw [hinter] at hsplit
    omega
  have hA₀_ne : A₀.Nonempty := Finset.card_pos.mp (by have := hAne.card_pos; omega)
  -- Bound `(B \ B₀).card`
  have hB_rem_card : 2 * (B \ B₀).card ≤ B.card := by
    by_cases hrem : (B \ B₀).Nonempty
    · have hstrict : ((B \ B₀).card : ℝ) * (2 * (r : ℝ)) < (B.card : ℝ) * (r : ℝ) := by
        have hterm : ∀ y ∈ B \ B₀, 2 * (r : ℝ) < if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0 := by
          intro y hy
          have hyB := (Finset.mem_sdiff.mp hy).1
          have hyNot := (Finset.mem_sdiff.mp hy).2
          simp only [B₀, Finset.mem_filter, hyB, true_and, ↓reduceDIte, not_le] at hyNot
          simpa [hyB] using hyNot
        have hlt_sum := Finset.sum_lt_sum_of_nonempty hrem hterm
        have hsub_sum : ∑ y ∈ B \ B₀, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) ≤
            ∑ y ∈ B, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ => by
            split_ifs <;> positivity
        have heq_sum : ∑ y ∈ B, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) =
            ∑ y : B, ‖v y‖ ^ 2 := by
          rw [← Finset.sum_coe_sort B]
          refine Finset.sum_congr rfl fun y _ => by simp [y.2]
        have hr_le_real : (r_cur : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr_cur_le
        have hB_nonneg : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        calc ((B \ B₀).card : ℝ) * (2 * (r : ℝ))
            = ∑ _y ∈ B \ B₀, 2 * (r : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ y ∈ B \ B₀, (if hy : y ∈ B then ‖v ⟨y, hy⟩‖ ^ 2 else 0) := hlt_sum
          _ ≤ ∑ y : B, ‖v y‖ ^ 2 := hsub_sum.trans_eq heq_sum
          _ = (B.card : ℝ) * (r_cur : ℝ) := by
              have hr_cur_eq : (Matrix.of M_sub).rank = r_cur := rfl
              simpa [Fintype.card_coe, hr_cur_eq] using hv_norm
          _ ≤ (B.card : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_le_real hB_nonneg
      have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have h2 : (2 * ((B \ B₀).card : ℝ)) * (r : ℝ) < (B.card : ℝ) * (r : ℝ) := by
        linarith
      have h3 : (2 * ((B \ B₀).card : ℝ)) < (B.card : ℝ) := (mul_lt_mul_iff_left₀ hr_pos_real).mp h2
      have h4 : 2 * (B \ B₀).card < B.card := by exact_mod_cast h3
      omega
    · have hemp : (B \ B₀).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrem)
      omega
  have hB₀_card : B.card ≤ 2 * B₀.card := by
    have hsplit := Finset.card_sdiff_add_card_inter B B₀
    have hinter : B ∩ B₀ = B₀ := Finset.inter_eq_right.mpr hB₀_sub
    rw [hinter] at hsplit
    omega
  have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by have := hBne.card_pos; omega)
  refine ⟨A₀, B₀, hA₀_sub, hB₀_sub, hA₀_ne, hB₀_ne, ?_, ?_⟩
  · calc A.card * B.card ≤ (2 * A₀.card) * (2 * B₀.card) := Nat.mul_le_mul hA₀_card hB₀_card
      _ = 4 * A₀.card * B₀.card := by ring
  · intro x hx y hy
    by_contra htrue
    have hM_true : M x y = true := Bool.eq_true_of_not_eq_false htrue
    have hxA : x ∈ A := hA₀_sub hx
    have hyB : y ∈ B := hB₀_sub hy
    have hxcnt : (B.filter (fun y => M x y = true)).card * (2 * r) < B.card :=
      (Finset.mem_filter.mp hx).2
    have hynorm : ‖v ⟨y, hyB⟩‖ ^ 2 ≤ 2 * (r : ℝ) := by
      have h := (Finset.mem_filter.mp hy).2
      simpa [hyB] using h
    have hu_sq : ‖u ⟨x, hxA⟩‖ ^ 2 < (2 * (r : ℝ))⁻¹ := by
      have hsum_x : ∑ y' : B, (M_sub ⟨x, hxA⟩ y') ^ 2 =
          ((B.filter (fun y' => M x y' = true)).card : ℝ) := by
        have h1 : ∀ y' : B, (M_sub ⟨x, hxA⟩ y') ^ 2 = if M x y'.1 = true then 1 else 0 := by
          intro y'
          dsimp only [M_sub]
          cases M x y'.1 <;> norm_num
        simp_rw [h1]
        rw [Finset.card_filter, ← Finset.sum_coe_sort B]
        push_cast
        rfl
      rw [hu_norm ⟨x, hxA⟩, hsum_x, Fintype.card_coe]
      have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
      have hrpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
      have hcnt_real : ((B.filter (fun y' => M x y' = true)).card : ℝ) * (2 * (r : ℝ)) < B.card := by
        exact_mod_cast hxcnt
      rw [inv_mul_lt_iff₀ hBpos]
      calc ((B.filter (fun y' => M x y' = true)).card : ℝ)
          = (((B.filter (fun y' => M x y' = true)).card : ℝ) * (2 * (r : ℝ))) * (2 * (r : ℝ))⁻¹ := by
            field_simp
        _ < (B.card : ℝ) * (2 * (r : ℝ))⁻¹ := mul_lt_mul_of_pos_right hcnt_real (inv_pos.mpr hrpos)
    have hcs : (inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)) ^ 2 ≤ ‖u ⟨x, hxA⟩‖ ^ 2 * ‖v ⟨y, hyB⟩‖ ^ 2 := by
      have h1 : |inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)| ≤ ‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖ :=
        abs_real_inner_le_norm _ _
      calc (inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)) ^ 2
          = |inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖u ⟨x, hxA⟩‖ * ‖v ⟨y, hyB⟩‖) ^ 2 := by gcongr
        _ = ‖u ⟨x, hxA⟩‖ ^ 2 * ‖v ⟨y, hyB⟩‖ ^ 2 := by ring
    have hinner1 : inner ℝ (u ⟨x, hxA⟩) (v ⟨y, hyB⟩) = 1 := by
      rw [huv]
      simp [M_sub, hM_true]
    rw [hinner1, one_pow] at hcs
    have hlt1 : ‖u ⟨x, hxA⟩‖ ^ 2 * ‖v ⟨y, hyB⟩‖ ^ 2 < 1 := by
      have hrpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
      have hv_nn : 0 ≤ ‖v ⟨y, hyB⟩‖ ^ 2 := sq_nonneg _
      calc ‖u ⟨x, hxA⟩‖ ^ 2 * ‖v ⟨y, hyB⟩‖ ^ 2
          ≤ ‖u ⟨x, hxA⟩‖ ^ 2 * (2 * (r : ℝ)) := by gcongr
        _ < (2 * (r : ℝ))⁻¹ * (2 * (r : ℝ)) := mul_lt_mul_of_pos_right hu_sq hrpos
        _ = 1 := inv_mul_cancel₀ hrpos.ne'
    linarith

end PNP.LovettDiscrepancyAndRankCore
