/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IQSArbitraryCharNonCommRankCore
import PNP.DerksenMakamMatrixSemiInvariantsCore
import PNP.EGOWDepth3AndDepth4RankBarrier
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Wong Sequences, Commutative Edmonds (`IKQS '15`), and `GMOW '19` Tensor Rank Barriers

This module formalizes two foundational pillars of symbolic matrix rank (`SMR`), symbolic
determinant identity testing (`SDIT`), and higher-order tensor rank barriers:

1. **First and Second Generalized Wong Sequences (`Section 1`, `IKQS '14/'15`):**
   - Defines the **first generalized Wong sequence** `firstWongSeq A A₀ k`
     (`U_0 = ⊥`, `U_{k+1} = A(A₀⁻¹(U_k))`) alongside the second generalized Wong sequence
     `wongSeq A A₀ k` from `PNP.IQSArbitraryCharNonCommRankCore`, following Gábor Ivanyos,
     Marek Karpinski, Youming Qiao, and Miklos Santha (*STACS '14*, `doi:10.4230/LIPIcs.STACS.2014.397`;
     *J. Comput. Syst. Sci.* 81(7):1373–1386, 2015, `doi:10.1016/j.jcss.2015.04.006`).
   - Establishes exact interleaving (`wongSeq A A₀ (k + 1) = A₀⁻¹(firstWongSeq A A₀ k)`,
     `firstWongSeq A A₀ (k + 1) = A(wongSeq A A₀ (k + 1))`), `n`-step stabilization, the exact
     preimage dimension formula (`finrank_wongSeq_succ_of_le_range`), and shrunk-subspace
     certification (`firstWongSeq_contained_implies_shrunk`).
2. **Constructive Commutative Edmonds `SMR` for Rank-1 Spanned Spaces (`Section 2`, `IKQS '14/'15`):**
   - Characterizes rank-1 matrices via outer products (`exists_outerMat_of_rank_le_one`) and
     defines rank-1 spanned matrix spaces `IsRankOneSpanned A`.
   - Proves **constructively over every field `F`** (including `ZMod 2` and `ℚ`): whenever `A₀`
     lies in a rank-1 spanned space `A` and `wongSeq A A₀ n` does not certify a shrunk subspace,
     a minimal-length Wong augmenting chain `(idx_0, …, idx_{L-1})` explicitly yields
     `M = A₀ + ∑ j, A (idx j) ∈ InMatrixSpan A` with `A₀.rank + 1 ≤ M.rank`
     (`ikqs_rankOne_augment_of_not_contained`), establishing exact equality
     `commRank(A) = ncRank(A)` (`ikqs_rankOne_commRank_eq_ncRank`) in polynomial arithmetic time
     (`ikqs_rankOne_poly_bound`).
   - Explicitly guards **skew-symmetric matrix spaces** (`skew3_not_rankOneSpanned_and_commRank_lt_ncRank`),
     proving that `skew3Tuple F` sits strictly outside rank-1 Edmonds–Rado (`commRank ≤ 2 < 3 = ncRank`).
3. **Simultaneously Triangularizable `SDIT` / `SMR` (`Section 3`, `IKQS '14/'15`):**
   - Formalizes `IsSimTriangularizable A` (simultaneous reduction to `Matrix.IsUpperTriangular`),
     proving exact determinant factorization (`simTriang_det_eval_eq_prod`) and the deterministic
     `O(m · n²)` line-search characterization (`ikqs_simTriang_sdit_iff`) whenever `Infinite F`
     (such as `ℚ`) or `n + 1 ≤ Fintype.card F`.
   - Exhibits the explicit `3 × 3` diagonal `ZMod 2` counterexample `diagF2FailTuple`
     (`simTriang_f2_counterexample`, verified by `decide`), where `|ZMod 2| = 2 < 3` forces every
     matrix in the span to be singular (`rank ≤ 2`) even though `ncRank = 3` and `commRank(ℚ) = 3`.
4. **`GMOW '19` Numeric-to-Symbolic `k > 2` Tensor Flattening Barrier (`Section 4`, `GMOW '19`):**
   - Extends `EGOW` (`k = 2` matrix rank measures in `PNP.EGOWDepth3AndDepth4RankBarrier`) to
     general order-`k` (`k > 2`) tensor flattenings `KTensorFlattening F d n k m` following
     Ankit Garg, Visu Makam, Rafael Oliveira, and Avi Wigderson (*FOCS '19*, pp. 824–844,
     `doi:10.1109/FOCS.2019.00054`).
   - Proves unconditionally over every field `F` (`gmow_symbolic_poly_decomp_rank_ceiling`) that
     any symbolic polynomial `k`-tensor decomposition of rank `R` on rank-1 `d`-tensors implies a
     global `k`-tensor rank ceiling `R * k^d * n ^ (d - ceilDivNat d k)` across all `d`-tensors.
   - Establishes pointwise-to-polynomial lifting over infinite fields (`gmow_eval_to_poly_of_infinite`),
     packages the `[CharZero F] [IsAlgClosed F]` numeric-to-symbolic rank transfer interface
     (`GMOWNumericToSymbolicTransfer`), derives the `k = 3, d = 4` gap (`O(n²)` vs. `Ω(n³)` generic
     `4`-tensor rank, `gmow_k3_d4_barrier`), and exhibits the sharp `ZMod p` finite-field trap
     (`gmow_posChar_eval_vs_poly_trap`).

## Prior Art and Partitioning

This module builds directly on `PNP.IQSArbitraryCharNonCommRankCore`,
`PNP.DerksenMakamMatrixSemiInvariantsCore`, and `PNP.EGOWDepth3AndDepth4RankBarrier`, and is
cleanly partitioned from `https://github.com/google-deepmind/formal-papers` (`OperatorScaling/*`,
`FreeSkewField.lean`) and `https://github.com/cslib-community/cslib-frontier` (`SparseOrbit.lean`,
`OperatorScaling.lean`).
-/

set_option autoImplicit false

namespace PNP.GeneralizedWongCommEdmondsAndGMOWCore

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.EGOWSimplePolyRankCeilingCore

/-! ## Section 1: First and Second Generalized Wong Sequences (`IKQS '14/'15`) -/

/-- The **first generalized Wong sequence** `(U_k)_{k ≥ 0}` of a matrix space `A` relative to a
pivot `A₀` over an arbitrary field `F`: `U_0 = ⊥`, `U_{k+1} = A(A₀⁻¹(U_k))`. -/
def firstWongSeq {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    Nat → Submodule F (Fin n → F)
  | 0 => ⊥
  | k + 1 => imageSubspace A (Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ k))

/-- Base step `firstWongSeq A A₀ 0 = ⊥`. -/
@[simp]
theorem firstWongSeq_zero {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    firstWongSeq A A₀ 0 = ⊥ :=
  rfl

/-- First nontrivial subspace `firstWongSeq A A₀ 1 = A(ker A₀)`. -/
@[simp]
theorem firstWongSeq_one {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    firstWongSeq A A₀ 1 = imageSubspace A (LinearMap.ker A₀.mulVecLin) :=
  rfl

/-- Single-step monotonicity `firstWongSeq A A₀ k ≤ firstWongSeq A A₀ (k + 1)`. -/
theorem firstWongSeq_le_succ {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat, firstWongSeq A A₀ k ≤ firstWongSeq A A₀ (k + 1)
  | 0 => bot_le
  | k + 1 => imageSubspace_mono A (Submodule.comap_mono (firstWongSeq_le_succ A A₀ k))

/-- Monotonicity of the first Wong sequence: `k ≤ l → U_k ≤ U_l`. -/
theorem firstWongSeq_mono {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) {k l : Nat} (hkl : k ≤ l) :
    firstWongSeq A A₀ k ≤ firstWongSeq A A₀ l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ iht => exact iht.trans (firstWongSeq_le_succ A A₀ t)

/-- Once `U_k = U_{k+1}`, the first Wong sequence stays constant for all `j ≥ k`. -/
theorem firstWongSeq_constant_of_eq_succ {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) {k : Nat}
    (heq : firstWongSeq A A₀ k = firstWongSeq A A₀ (k + 1)) :
    ∀ j : Nat, k ≤ j → firstWongSeq A A₀ j = firstWongSeq A A₀ k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ t _ iht =>
      show imageSubspace A (Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ t)) =
        firstWongSeq A A₀ k
      rw [iht]
      exact heq.symm

/-- Stabilization of `firstWongSeq A A₀` in at most `n` steps inside `F^n`. -/
theorem firstWongSeq_stabilizes_at_n {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    firstWongSeq A A₀ n = firstWongSeq A A₀ (n + 1) := by
  by_contra hne
  have hstrict : ∀ k ≤ n, firstWongSeq A A₀ k < firstWongSeq A A₀ (k + 1) := by
    intro k hk
    apply lt_of_le_of_ne (firstWongSeq_le_succ A A₀ k)
    intro heq
    have hn1 := firstWongSeq_constant_of_eq_succ A A₀ heq (n + 1) (by omega)
    have hn0 := firstWongSeq_constant_of_eq_succ A A₀ heq n hk
    exact hne (hn0.trans hn1.symm)
  have hdim : ∀ k ≤ n + 1, k ≤ Module.finrank F (firstWongSeq A A₀ k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ t iht =>
        intro ht
        have hlt : Module.finrank F (firstWongSeq A A₀ t) <
            Module.finrank F (firstWongSeq A A₀ (t + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (hstrict t (by omega))
        have hprev := iht (by omega)
        omega
  have htop : Module.finrank F (firstWongSeq A A₀ (n + 1)) ≤ n := by
    have hle := Submodule.finrank_le (firstWongSeq A A₀ (n + 1))
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    exact hle
  have hbot := hdim (n + 1) le_rfl
  omega

/-- Exact interleaving: `wongSeq A A₀ (k + 1) = A₀⁻¹(firstWongSeq A A₀ k)` and
`firstWongSeq A A₀ (k + 1) = A(wongSeq A A₀ (k + 1))` for all `k : Nat`. -/
theorem wongSeq_firstWongSeq_interleave {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    ∀ k : Nat,
      wongSeq A A₀ (k + 1) = Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ k) ∧
      firstWongSeq A A₀ (k + 1) = imageSubspace A (wongSeq A A₀ (k + 1))
  | 0 => ⟨by rw [wongSeq_one, firstWongSeq_zero]; rfl,
          by rw [firstWongSeq_one, wongSeq_one]⟩
  | k + 1 =>
      let ih := wongSeq_firstWongSeq_interleave A A₀ k
      ⟨by show Submodule.comap A₀.mulVecLin (imageSubspace A (wongSeq A A₀ (k + 1))) =
            Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ (k + 1))
          rw [ih.2],
       by show imageSubspace A (Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ (k + 1))) =
            imageSubspace A (wongSeq A A₀ (k + 2))
          have hw : wongSeq A A₀ (k + 2) =
              Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ (k + 1)) := by
            show Submodule.comap A₀.mulVecLin (imageSubspace A (wongSeq A A₀ (k + 1))) = _
            rw [ih.2]
          rw [hw]⟩

/-- Containment of the stabilized first Wong sequence in `range A₀` is equivalent to containment
of `imageSubspace A (wongSeq A A₀ n)` in `range A₀`. -/
theorem firstWongSeq_stabilizes_iff_wongSeq_contained {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) :
    firstWongSeq A A₀ n ≤ LinearMap.range A₀.mulVecLin ↔
      imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hint := (wongSeq_firstWongSeq_interleave A A₀ k).2
    rw [hint]

/-- Exact preimage rank-nullity identity for `wongSeq A A₀ (k + 1)`: whenever
`firstWongSeq A A₀ k ≤ range A₀`, `finrank(W_{k+1}) + A₀.rank = n + finrank(U_k)`. -/
theorem finrank_wongSeq_succ_of_le_range {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F) {k : Nat}
    (hle : firstWongSeq A A₀ k ≤ LinearMap.range A₀.mulVecLin) :
    Module.finrank F (wongSeq A A₀ (k + 1)) + A₀.rank =
      n + Module.finrank F (firstWongSeq A A₀ k) := by
  have hw : wongSeq A A₀ (k + 1) = Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ k) :=
    (wongSeq_firstWongSeq_interleave A A₀ k).1
  rw [hw]
  let f : Submodule.comap A₀.mulVecLin (firstWongSeq A A₀ k) →ₗ[F] firstWongSeq A A₀ k :=
    { toFun := fun x => ⟨A₀.mulVec x.1, x.2⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hle hy
    exact ⟨⟨x, by simpa [Matrix.mulVecLin_apply, hx] using hy⟩, Subtype.ext hx⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top] at hrn_f
  let kerEquiv : LinearMap.ker f ≃ₗ[F] LinearMap.ker A₀.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx ⊢
        exact congrArg Subtype.val hx⟩
      invFun := fun x => ⟨⟨x.1, by
        have hx := x.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
        rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hx]
        exact (firstWongSeq A A₀ k).zero_mem⟩, by
        have hx := x.2
        rw [LinearMap.mem_ker] at hx ⊢
        exact Subtype.ext hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_eq : Module.finrank F (LinearMap.ker f) =
      Module.finrank F (LinearMap.ker A₀.mulVecLin) :=
    kerEquiv.finrank_eq
  have hrn_A0 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
  have hdom : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hrank : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
  omega

/-- **First-Wong Shrunk-Subspace Certification (`firstWongSeq_contained_implies_shrunk`):**
If `1 ≤ n` and `firstWongSeq A A₀ n ≤ range A₀`, then `wongSeq A A₀ n` is an exact
`(n - A₀.rank)`-shrunk subspace certifying `InMatrixSpan A M → M.rank ≤ A₀.rank` and
`∀ d B, (kronPencilEval A B).rank ≤ d * A₀.rank`. -/
theorem firstWongSeq_contained_implies_shrunk {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) (A₀ : Matrix (Fin n) (Fin n) F)
    (hcont : firstWongSeq A A₀ n ≤ LinearMap.range A₀.mulVecLin) :
    IsCShrunk A (wongSeq A A₀ n) (n - A₀.rank) ∧
    (∀ M : Matrix (Fin n) (Fin n) F, InMatrixSpan A M → M.rank ≤ A₀.rank) ∧
    (∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * A₀.rank) := by
  have hwcont : imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin :=
    (firstWongSeq_stabilizes_iff_wongSeq_contained A A₀).mp hcont
  have hopt := wongSeq_limit_shrunk_of_contained hn A A₀ hwcont
  refine ⟨hopt.2.1, fun M hM => ?_, hopt.2.2⟩
  have hbd := rank_le_of_inMatrixSpan_subspace hM (wongSeq A A₀ n)
  have hsh := hopt.2.1
  unfold IsCShrunk at hsh
  have hrank_le : A₀.rank ≤ n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
    have hdom : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi, Fintype.card_fin]
    have hrk : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
    omega
  omega

/-! ## Section 2: Constructive Commutative Edmonds `SMR` for Rank-1 Spanned Spaces -/

/-- Outer product rank-`≤ 1` matrix `(u ⊗ w^T)_{i,j} = u_i * w_j`. -/
def outerMat {F : Type*} [Mul F] {n : Nat} (u w : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => u i * w j

/-- Matrix-vector application of an outer product: `(u ⊗ w^T) *ᵥ v = (w ⬝ᵥ v) • u`. -/
theorem outerMat_mulVec {F : Type*} [CommSemiring F] {n : Nat} (u w v : Fin n → F) :
    (outerMat u w).mulVec v = (dotProduct w v) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, outerMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Every outer product matrix has rank at most `1`. -/
theorem outerMat_rank_le_one {F : Type*} [Field F] {n : Nat} (u w : Fin n → F) :
    (outerMat u w).rank ≤ 1 := by
  have hsub : LinearMap.range (outerMat u w).mulVecLin ≤
      Submodule.span F ({u} : Set (Fin n → F)) := by
    rintro y ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, outerMat_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card ({u} : Set (Fin n → F))).trans (by simp))

/-- Every matrix of rank at most `1` over a field `F` factors as `outerMat u w`. -/
theorem exists_outerMat_of_rank_le_one {F : Type*} [Field F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} (hrk : M.rank ≤ 1) :
    ∃ u w : Fin n → F, M = outerMat u w := by
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨0, 0, by ext i j; simp [outerMat]⟩
  · have hex_col : ∃ j₀ : Fin n, M.mulVec (basisVec j₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hM0
      ext i j
      have h0 := congrFun (hall j) i
      simpa [Matrix.mulVec, dotProduct, basisVec] using h0
    obtain ⟨j₀, hj₀⟩ := hex_col
    let u : Fin n → F := M.mulVec (basisVec j₀)
    have hu_mem : u ∈ LinearMap.range M.mulVecLin := ⟨basisVec j₀, rfl⟩
    have hpos : 0 < Module.finrank F (LinearMap.range M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu_mem⟩, by simpa using hj₀⟩
    have hrank1 : Module.finrank F (LinearMap.range M.mulVecLin) = 1 := by
      have : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
      omega
    have hspan_eq : Submodule.span F ({u} : Set (Fin n → F)) = LinearMap.range M.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
      · rw [finrank_span_singleton hj₀, hrank1]
    have hcol : ∀ j : Fin n, ∃ c : F, M.mulVec (basisVec j) = c • u := by
      intro j
      have hmem : M.mulVec (basisVec j) ∈ Submodule.span F ({u} : Set (Fin n → F)) := by
        rw [hspan_eq]
        exact ⟨basisVec j, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    choose w hw using hcol
    refine ⟨u, w, ?_⟩
    ext i j
    have hij := congrFun (hw j) i
    have hlhs : (M.mulVec (basisVec j)) i = M i j := by
      simp [Matrix.mulVec, dotProduct, basisVec]
    rw [hlhs] at hij
    simpa [outerMat, mul_comm] using hij

/-- Predicate asserting that `A` is a **rank-1 spanned** matrix space (`∀ i, (A i).rank ≤ 1`),
the exact class of `IKQS '15` / Edmonds' commutative matrix rank problem. -/
def IsRankOneSpanned {F : Type*} [Field F] {m n : Nat} (A : MatrixSpace F m n) : Prop :=
  ∀ i : Fin m, (A i).rank ≤ 1

/-- Explicit outer-product factorization of a rank-1 spanned matrix tuple. -/
theorem isRankOneSpanned_factors {F : Type*} [Field F] {m n : Nat}
    {A : MatrixSpace F m n} (hA : IsRankOneSpanned A) :
    ∃ (u w : Fin m → Fin n → F), ∀ i : Fin m, A i = outerMat (u i) (w i) := by
  have h1 : ∀ i : Fin m, ∃ uw : (Fin n → F) × (Fin n → F), A i = outerMat uw.1 uw.2 := fun i =>
    let ⟨u, w, h⟩ := exists_outerMat_of_rank_le_one (hA i)
    ⟨(u, w), h⟩
  choose uw huw using h1
  exact ⟨fun i => (uw i).1, fun i => (uw i).2, huw⟩

/-- Explicit representation of `imageSubspace A V` for outer-product generators
`A i = outerMat (u i) (w i)`. -/
theorem imageSubspace_outerMat_eq {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (u w : Fin m → Fin n → F)
    (hfact : ∀ i : Fin m, A i = outerMat (u i) (w i))
    (V : Submodule F (Fin n → F)) :
    imageSubspace A V =
      Submodule.span F { x | ∃ i : Fin m, (∃ v ∈ V, dotProduct (w i) v ≠ 0) ∧ x = u i } := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro y ⟨v, hv, rfl⟩
    rw [Matrix.mulVecLin_apply, hfact i, outerMat_mulVec]
    by_cases hdot : dotProduct (w i) v = 0
    · simp [hdot]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ⟨v, hv, hdot⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, ⟨v, hv, hdot⟩, rfl⟩
    have hmem : (A i).mulVec v ∈ imageSubspace A V := mulVec_mem_imageSubspace A V i hv
    rw [hfact i, outerMat_mulVec] at hmem
    have hsmul := Submodule.smul_mem (imageSubspace A V) (dotProduct (w i) v)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hdot, one_smul] at hsmul

private structure PrefixChain {F : Type*} [Field F] {m n : Nat}
    (A₀ : Matrix (Fin n) (Fin n) F) (u w : Fin m → Fin n → F)
    (C : Submodule F (Fin n → F)) where
  len : Nat
  len_pos : 0 < len
  idx : Fin len → Fin m
  vec : Fin len → (Fin n → F)
  v0_ker : vec ⟨0, len_pos⟩ ∈ LinearMap.ker A₀.mulVecLin
  step_vec : ∀ j : Nat, (hj : j + 1 < len) →
    vec ⟨j + 1, hj⟩ ∈ C ∧ A₀.mulVec (vec ⟨j + 1, hj⟩) = u (idx ⟨j, Nat.lt_of_succ_lt hj⟩)
  dot_ne : ∀ j : Fin len, dotProduct (w (idx j)) (vec j) ≠ 0

private structure AugChain {F : Type*} [Field F] {m n : Nat}
    (A₀ : Matrix (Fin n) (Fin n) F) (u w : Fin m → Fin n → F)
    (C : Submodule F (Fin n → F)) extends PrefixChain A₀ u w C where
  end_esc : u (idx ⟨len - 1, Nat.sub_lt len_pos (by decide)⟩) ∉ LinearMap.range A₀.mulVecLin

private theorem exists_mem_dotProduct_ne_zero_of_mem_span {F : Type*} [Field F] {n : Nat}
    {S : Set (Fin n → F)} (w v : Fin n → F)
    (hv : v ∈ Submodule.span F S) (hne : dotProduct w v ≠ 0) :
    ∃ v₀ ∈ S, dotProduct w v₀ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have h0 : dotProduct w v = 0 := by
    clear hne
    induction hv using Submodule.span_induction with
    | mem x hx => exact hnone x hx
    | zero => simp
    | add x y _ _ ihx ihy => rw [dotProduct_add, ihx, ihy, add_zero]
    | smul a x _ ihx => rw [dotProduct_smul, smul_eq_mul, ihx, mul_zero]
  exact hne h0

private theorem exists_augChain {F : Type*} [Field F] {m n : Nat}
    {A : MatrixSpace F m n} {A₀ : Matrix (Fin n) (Fin n) F}
    {u w : Fin m → Fin n → F} (hfact : ∀ i, A i = outerMat (u i) (w i))
    {C : Submodule F (Fin n → F)} (hcompl : IsCompl C (LinearMap.ker A₀.mulVecLin))
    (hnesc : ¬ imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin) :
    Nonempty (AugChain A₀ u w C) := by
  classical
  let k : Nat := Nat.find (⟨n, hnesc⟩ : ∃ t : Nat, ¬ imageSubspace A (wongSeq A A₀ t) ≤
      LinearMap.range A₀.mulVecLin)
  have hk_nesc : ¬ imageSubspace A (wongSeq A A₀ k) ≤ LinearMap.range A₀.mulVecLin :=
    Nat.find_spec (⟨n, hnesc⟩ : ∃ t : Nat, ¬ imageSubspace A (wongSeq A A₀ t) ≤
      LinearMap.range A₀.mulVecLin)
  have hk_min : ∀ t < k, imageSubspace A (wongSeq A A₀ t) ≤ LinearMap.range A₀.mulVecLin :=
    fun t ht => by
      by_contra hnot
      exact Nat.find_min _ ht hnot
  let fC : C →ₗ[F] LinearMap.range A₀.mulVecLin :=
    { toFun := fun x => ⟨A₀.mulVec x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hfC_inj : Function.Injective fC := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker A₀.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
      have heq := congrArg Subtype.val hxy
      exact sub_eq_zero.mpr heq
    have hmemC : x.1 - y.1 ∈ C := C.sub_mem x.2 y.2
    have hbot : x.1 - y.1 ∈ C ⊓ LinearMap.ker A₀.mulVecLin := ⟨hmemC, hsub⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext (sub_eq_zero.mp hbot)
  have hfC_surj : Function.Surjective fC := by
    rintro ⟨y, z, rfl⟩
    have hz := hcompl.sup_eq_top
    have hz_mem : z ∈ C ⊔ LinearMap.ker A₀.mulVecLin := hz ▸ Submodule.mem_top
    obtain ⟨c, hc, k0, hk0, hcz⟩ := Submodule.mem_sup.mp hz_mem
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    simp only [fC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
    rw [← hcz, Matrix.mulVec_add]
    have hk0' : A₀.mulVec k0 = 0 := by simpa [LinearMap.mem_ker] using hk0
    simp [hk0']
  let e : C ≃ₗ[F] LinearMap.range A₀.mulVecLin := LinearEquiv.ofBijective fC ⟨hfC_inj, hfC_surj⟩
  let ReachSet : Set (Fin n → F) :=
    { v | v ∈ C ∧ ∃ (pc : PrefixChain A₀ u w C),
      A₀.mulVec v = u (pc.idx ⟨pc.len - 1, Nat.sub_lt pc.len_pos (by decide)⟩) }
  let ReachSub : Submodule F (Fin n → F) :=
    LinearMap.ker A₀.mulVecLin ⊔ Submodule.span F ReachSet
  have hReach_sub : ∀ t ≤ k, wongSeq A A₀ t ≤ ReachSub := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [wongSeq_zero]
        exact bot_le
    | succ s ihs =>
        intro hsk
        by_cases hs0 : s = 0
        · subst hs0
          rw [wongSeq_one]
          exact le_sup_left
        · have hs_le_k : s ≤ k := by omega
          have hs_lt_k : s < k := by omega
          have hW_sub : wongSeq A A₀ s ≤ ReachSub := ihs hs_le_k
          have himg_le : imageSubspace A (wongSeq A A₀ s) ≤ LinearMap.range A₀.mulVecLin :=
            hk_min s hs_lt_k
          intro y hy
          have hy_img : A₀.mulVec y ∈ imageSubspace A (wongSeq A A₀ s) := by
            simpa [wongSeq, Matrix.mulVecLin_apply] using hy
          have hdecomp : y ∈ C ⊔ LinearMap.ker A₀.mulVecLin := hcompl.sup_eq_top ▸ Submodule.mem_top
          obtain ⟨c, hcC, z0, hz0_ker, hcz⟩ := Submodule.mem_sup.mp hdecomp
          have hc_eq_y : A₀.mulVec c = A₀.mulVec y := by
            rw [← hcz, Matrix.mulVec_add]
            have hz0' : A₀.mulVec z0 = 0 := by simpa [LinearMap.mem_ker] using hz0_ker
            simp [hz0']
          have hc_img : A₀.mulVec c ∈ imageSubspace A (wongSeq A A₀ s) := hc_eq_y ▸ hy_img
          have hsub_reach : ∀ x ∈ imageSubspace A (wongSeq A A₀ s),
              x ∈ Submodule.map A₀.mulVecLin (Submodule.span F ReachSet) := by
            rw [imageSubspace_outerMat_eq A u w hfact]
            intro x hx
            induction hx using Submodule.span_induction with
            | mem _ hmem =>
                rcases hmem with ⟨i, ⟨v, hv_W, hv_dot⟩, rfl⟩
                have hui_range : u i ∈ LinearMap.range A₀.mulVecLin := by
                  apply himg_le
                  rw [imageSubspace_outerMat_eq A u w hfact]
                  exact Submodule.subset_span ⟨i, ⟨v, hv_W, hv_dot⟩, rfl⟩
                let vC := e.symm ⟨u i, hui_range⟩
                have hvC_eq : A₀.mulVec vC.1 = u i := by
                  have h := e.apply_symm_apply ⟨u i, hui_range⟩
                  exact congrArg Subtype.val h
                have hv_R : v ∈ ReachSub := hW_sub hv_W
                obtain ⟨zk, hzk, vr, hvr, hv_sum⟩ := Submodule.mem_sup.mp hv_R
                have hnz_split : dotProduct (w i) zk ≠ 0 ∨ dotProduct (w i) vr ≠ 0 := by
                  by_contra hboth
                  push Not at hboth
                  apply hv_dot
                  rw [← hv_sum, dotProduct_add, hboth.1, hboth.2, add_zero]
                have hpc_i : ∃ pc : PrefixChain A₀ u w C,
                    u (pc.idx ⟨pc.len - 1, Nat.sub_lt pc.len_pos (by decide)⟩) = u i := by
                  rcases hnz_split with hzk_nz | hvr_nz
                  · exact ⟨{ len := 1
                             len_pos := by decide
                             idx := fun _ => i
                             vec := fun _ => zk
                             v0_ker := hzk
                             step_vec := fun _ hj => by omega
                             dot_ne := fun j => by
                               have hj0 : j = 0 := Fin.ext (by omega)
                               subst hj0; exact hzk_nz }, rfl⟩
                  · obtain ⟨v0, ⟨hv0C, pc0, hpc0⟩, hdot0⟩ :=
                      exists_mem_dotProduct_ne_zero_of_mem_span (w i) vr hvr hvr_nz
                    let pcNew : PrefixChain A₀ u w C :=
                      { len := pc0.len + 1
                        len_pos := Nat.succ_pos _
                        idx := fun j => if hj : j.val < pc0.len then pc0.idx ⟨j.val, hj⟩ else i
                        vec := fun j => if hj : j.val < pc0.len then pc0.vec ⟨j.val, hj⟩ else v0
                        v0_ker := by
                          simp only [pc0.len_pos, ↓reduceDIte]
                          exact pc0.v0_ker
                        step_vec := fun j hj => by
                          by_cases hj_lt : j + 1 < pc0.len
                          · have hj0 : j < pc0.len := by omega
                            simpa only [hj_lt, hj0, ↓reduceDIte] using pc0.step_vec j hj_lt
                          · have hj_eq : j + 1 = pc0.len := by omega
                            have hj0 : j < pc0.len := by omega
                            have hj_last : j = pc0.len - 1 := by omega
                            simp only [hj_lt, hj0, ↓reduceDIte]
                            refine ⟨hv0C, ?_⟩
                            rw [hpc0]
                            congr 2
                            exact Fin.ext hj_last.symm
                        dot_ne := fun j => by
                          by_cases hj_lt : j.val < pc0.len
                          · simp only [hj_lt, ↓reduceDIte]
                            exact pc0.dot_ne ⟨j.val, hj_lt⟩
                          · simp only [hj_lt, ↓reduceDIte]
                            exact hdot0 }
                    refine ⟨pcNew, ?_⟩
                    have hge : ¬ (⟨pcNew.len - 1, Nat.sub_lt pcNew.len_pos (by decide)⟩ :
                        Fin pcNew.len).val < pc0.len := by
                      simp [pcNew]
                    simp only [pcNew, hge, ↓reduceDIte]
                obtain ⟨pc, hpc⟩ := hpc_i
                have hvC_reach : vC.1 ∈ ReachSet := ⟨vC.2, pc, hpc ▸ hvC_eq⟩
                exact ⟨vC.1, Submodule.subset_span hvC_reach, hvC_eq⟩
            | zero => exact Submodule.zero_mem _
            | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
            | smul a _ _ ih => exact Submodule.smul_mem _ a ih
          have hc_in_map : A₀.mulVec c ∈ Submodule.map A₀.mulVecLin (Submodule.span F ReachSet) :=
            hsub_reach (A₀.mulVec c) hc_img
          obtain ⟨c', hc'_span, hc'_eq⟩ := hc_in_map
          have hc'_C : c' ∈ C := by
            have hsubC : Submodule.span F ReachSet ≤ C := Submodule.span_le.mpr (fun x hx => hx.1)
            exact hsubC hc'_span
          have hc_eq_c' : c = c' :=
            congrArg Subtype.val (@hfC_inj ⟨c, hcC⟩ ⟨c', hc'_C⟩ (Subtype.ext hc'_eq.symm))
          rw [← hcz, hc_eq_c']
          exact Submodule.add_mem _ (Submodule.mem_sup_right hc'_span) (Submodule.mem_sup_left hz0_ker)
  have hk_esc : ∃ (i_end : Fin m) (y : Fin n → F),
      y ∈ wongSeq A A₀ k ∧ dotProduct (w i_end) y ≠ 0 ∧
      u i_end ∉ LinearMap.range A₀.mulVecLin := by
    by_contra hnone
    push Not at hnone
    apply hk_nesc
    rw [imageSubspace_outerMat_eq A u w hfact, Submodule.span_le]
    rintro _ ⟨i, ⟨y, hy, hdot⟩, rfl⟩
    exact hnone i y hy hdot
  obtain ⟨i_end, y, hyW, hy_dot, hi_esc⟩ := hk_esc
  have hy_reach : y ∈ ReachSub := hReach_sub k le_rfl hyW
  obtain ⟨zk, hzk, vr, hvr, hy_sum⟩ := Submodule.mem_sup.mp hy_reach
  have hnz_split : dotProduct (w i_end) zk ≠ 0 ∨ dotProduct (w i_end) vr ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hy_dot
    rw [← hy_sum, dotProduct_add, hboth.1, hboth.2, add_zero]
  rcases hnz_split with hzk_nz | hvr_nz
  · exact ⟨{ len := 1
             len_pos := by decide
             idx := fun _ => i_end
             vec := fun _ => zk
             v0_ker := hzk
             step_vec := fun _ hj => by omega
             dot_ne := fun j => by
               have hj0 : j = 0 := Fin.ext (by omega)
               subst hj0; exact hzk_nz
             end_esc := hi_esc }⟩
  · obtain ⟨v0, ⟨hv0C, pc0, hpc0⟩, hdot0⟩ :=
      exists_mem_dotProduct_ne_zero_of_mem_span (w i_end) vr hvr hvr_nz
    exact ⟨{ len := pc0.len + 1
             len_pos := Nat.succ_pos _
             idx := fun j => if hj : j.val < pc0.len then pc0.idx ⟨j.val, hj⟩ else i_end
             vec := fun j => if hj : j.val < pc0.len then pc0.vec ⟨j.val, hj⟩ else v0
             v0_ker := by
               simp only [pc0.len_pos, ↓reduceDIte]
               exact pc0.v0_ker
             step_vec := fun j hj => by
               by_cases hj_lt : j + 1 < pc0.len
               · have hj0 : j < pc0.len := by omega
                 simpa only [hj_lt, hj0, ↓reduceDIte] using pc0.step_vec j hj_lt
               · have hj_eq : j + 1 = pc0.len := by omega
                 have hj0 : j < pc0.len := by omega
                 have hj_last : j = pc0.len - 1 := by omega
                 simp only [hj_lt, hj0, ↓reduceDIte]
                 refine ⟨hv0C, ?_⟩
                 rw [hpc0]
                 congr 2
                 exact Fin.ext hj_last.symm
             dot_ne := fun j => by
               by_cases hj_lt : j.val < pc0.len
               · simp only [hj_lt, ↓reduceDIte]
                 exact pc0.dot_ne ⟨j.val, hj_lt⟩
               · simp only [hj_lt, ↓reduceDIte]
                 exact hdot0
             end_esc := by
               have hnot : ¬ (pc0.len + 1 - 1 < pc0.len) := by omega
               simpa [hnot] using hi_esc }⟩

private theorem augChain_minimal_properties {F : Type*} [Field F] {m n : Nat}
    {A₀ : Matrix (Fin n) (Fin n) F} {u w : Fin m → Fin n → F}
    {C : Submodule F (Fin n → F)} (hcompl : IsCompl C (LinearMap.ker A₀.mulVecLin))
    (ch : AugChain A₀ u w C)
    (hmin : ∀ ch' : AugChain A₀ u w C, ch.len ≤ ch'.len) :
    (∀ a b : Fin ch.len, b.val < a.val → dotProduct (w (ch.idx a)) (ch.vec b) = 0) ∧
    Function.Injective ch.idx := by
  have hno_short : ∀ a b : Fin ch.len, b.val < a.val →
      dotProduct (w (ch.idx a)) (ch.vec b) = 0 := by
    intro a b hab
    by_contra hnz
    let drop := a.val - b.val
    have hdrop_pos : 1 ≤ drop := by omega
    let newLen := ch.len - drop
    have hnew_lt : newLen < ch.len := by omega
    have hnew_pos : 0 < newLen := by omega
    let mapV : Nat → Nat := fun j => if j ≤ b.val then j else j + drop
    let mapI : Nat → Nat := fun j => if j < b.val then j else j + drop
    have hmapV_lt : ∀ j : Nat, j < newLen → mapV j < ch.len := by
      intro j hj; dsimp only [mapV]; split_ifs <;> omega
    have hmapI_lt : ∀ j : Nat, j < newLen → mapI j < ch.len := by
      intro j hj; dsimp only [mapI]; split_ifs <;> omega
    let ch' : AugChain A₀ u w C :=
      { len := newLen
        len_pos := hnew_pos
        idx := fun j => ch.idx ⟨mapI j.val, hmapI_lt j.val j.isLt⟩
        vec := fun j => ch.vec ⟨mapV j.val, hmapV_lt j.val j.isLt⟩
        v0_ker := by
          have h0 : mapV 0 = 0 := by simp [mapV]
          have hsub0 : (⟨mapV 0, hmapV_lt 0 hnew_pos⟩ : Fin ch.len) = ⟨0, ch.len_pos⟩ :=
            Fin.ext h0
          rw [hsub0]
          exact ch.v0_ker
        step_vec := fun j hj => by
          by_cases hjb : j + 1 ≤ b.val
          · have hj_lt_b : j < b.val := by omega
            have hmV : mapV (j + 1) = j + 1 := by simp [mapV, hjb]
            have hmI : mapI j = j := by simp [mapI, hj_lt_b]
            have hstep := ch.step_vec j (by omega)
            have hsubV : (⟨mapV (j + 1), hmapV_lt (j + 1) hj⟩ : Fin ch.len) = ⟨j + 1, by omega⟩ :=
              Fin.ext hmV
            have hsubI : (⟨mapI j, hmapI_lt j (by omega)⟩ : Fin ch.len) = ⟨j, by omega⟩ :=
              Fin.ext hmI
            rw [hsubV, hsubI]
            exact hstep
          · have hmV : mapV (j + 1) = j + drop + 1 := by
              dsimp only [mapV]; (split_ifs; all_goals omega)
            have hmI : mapI j = j + drop := by
              dsimp only [mapI]; (split_ifs; all_goals omega)
            have hstep := ch.step_vec (j + drop) (by omega)
            have hsubV : (⟨mapV (j + 1), hmapV_lt (j + 1) hj⟩ : Fin ch.len) =
                ⟨j + drop + 1, by omega⟩ := Fin.ext hmV
            have hsubI : (⟨mapI j, hmapI_lt j (by omega)⟩ : Fin ch.len) = ⟨j + drop, by omega⟩ :=
              Fin.ext hmI
            rw [hsubV, hsubI]
            exact hstep
        dot_ne := fun j => by
          by_cases hjb : j.val < b.val
          · have hjb_le : j.val ≤ b.val := by omega
            have hmV : mapV j.val = j.val := by simp [mapV, hjb_le]
            have hmI : mapI j.val = j.val := by simp [mapI, hjb]
            have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) =
                ⟨j.val, by omega⟩ := Fin.ext hmV
            have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) =
                ⟨j.val, by omega⟩ := Fin.ext hmI
            rw [hsubV, hsubI]
            exact ch.dot_ne ⟨j.val, by omega⟩
          · by_cases hjeq : j.val = b.val
            · have hmV : mapV j.val = b.val := by simp [mapV, hjeq]
              have hmI : mapI j.val = a.val := by dsimp only [mapI]; (split_ifs; all_goals omega)
              have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) = b :=
                Fin.ext hmV
              have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) = a :=
                Fin.ext hmI
              rw [hsubV, hsubI]
              exact hnz
            · have hmV : mapV j.val = j.val + drop := by
                dsimp only [mapV]; (split_ifs; all_goals omega)
              have hmI : mapI j.val = j.val + drop := by
                dsimp only [mapI]; (split_ifs; all_goals omega)
              have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) =
                  ⟨j.val + drop, by omega⟩ := Fin.ext hmV
              have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) =
                  ⟨j.val + drop, by omega⟩ := Fin.ext hmI
              rw [hsubV, hsubI]
              exact ch.dot_ne ⟨j.val + drop, by omega⟩
        end_esc := by
          have hmI : mapI (newLen - 1) = ch.len - 1 := by
            dsimp only [mapI]; (split_ifs; all_goals omega)
          have hsubI : (⟨mapI (newLen - 1), hmapI_lt (newLen - 1)
              (Nat.sub_lt hnew_pos (by decide))⟩ : Fin ch.len) =
              ⟨ch.len - 1, Nat.sub_lt ch.len_pos (by decide)⟩ := Fin.ext hmI
          rw [hsubI]
          exact ch.end_esc }
    have hle := hmin ch'
    change ch.len ≤ newLen at hle
    dsimp only [newLen, drop] at hle
    omega
  refine ⟨hno_short, fun a b hab => ?_⟩
  by_contra hne
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (by omega)
  have hb_last : b.val < ch.len - 1 := by
    by_contra hnot
    have hbeq : b = ⟨ch.len - 1, Nat.sub_lt ch.len_pos (by decide)⟩ :=
      Fin.ext (by dsimp only; have := b.isLt; omega)
    have ha_lt : a.val + 1 < ch.len := by omega
    have hrange : u (ch.idx a) ∈ LinearMap.range A₀.mulVecLin :=
      ⟨ch.vec ⟨a.val + 1, ha_lt⟩, (ch.step_vec a.val ha_lt).2⟩
    rw [hab, hbeq] at hrange
    exact ch.end_esc hrange
  have ha1 : a.val + 1 < ch.len := by omega
  have hb1 : b.val + 1 < ch.len := by omega
  have hstepA := ch.step_vec a.val ha1
  have hstepB := ch.step_vec b.val hb1
  have hdiff_ker : ch.vec ⟨a.val + 1, ha1⟩ - ch.vec ⟨b.val + 1, hb1⟩ ∈ LinearMap.ker A₀.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
    have hsubA : (⟨a.val, Nat.lt_of_succ_lt ha1⟩ : Fin ch.len) = a := Fin.ext rfl
    have hsubB : (⟨b.val, Nat.lt_of_succ_lt hb1⟩ : Fin ch.len) = b := Fin.ext rfl
    rw [hstepA.2, hstepB.2, hsubA, hsubB, hab, sub_self]
  have hdiff_C : ch.vec ⟨a.val + 1, ha1⟩ - ch.vec ⟨b.val + 1, hb1⟩ ∈ C :=
    C.sub_mem hstepA.1 hstepB.1
  have hbot : ch.vec ⟨a.val + 1, ha1⟩ - ch.vec ⟨b.val + 1, hb1⟩ ∈ C ⊓ LinearMap.ker A₀.mulVecLin :=
    ⟨hdiff_C, hdiff_ker⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
  have hveq : ch.vec ⟨a.val + 1, ha1⟩ = ch.vec ⟨b.val + 1, hb1⟩ := sub_eq_zero.mp hbot
  let drop := b.val - a.val
  have hdrop_pos : 0 < drop := by omega
  let newLen := ch.len - drop
  have hnew_lt : newLen < ch.len := by omega
  have hnew_pos : 0 < newLen := by omega
  let mapV : Nat → Nat := fun j => if j ≤ a.val + 1 then j else j + drop
  let mapI : Nat → Nat := fun j => if j ≤ a.val then j else j + drop
  have hmapV_lt : ∀ j : Nat, j < newLen → mapV j < ch.len := by
    intro j hj; dsimp only [mapV]; split_ifs <;> omega
  have hmapI_lt : ∀ j : Nat, j < newLen → mapI j < ch.len := by
    intro j hj; dsimp only [mapI]; split_ifs <;> omega
  let ch' : AugChain A₀ u w C :=
    { len := newLen
      len_pos := hnew_pos
      idx := fun j => ch.idx ⟨mapI j.val, hmapI_lt j.val j.isLt⟩
      vec := fun j => ch.vec ⟨mapV j.val, hmapV_lt j.val j.isLt⟩
      v0_ker := by
        have h0 : mapV 0 = 0 := by simp [mapV]
        have hsub0 : (⟨mapV 0, hmapV_lt 0 hnew_pos⟩ : Fin ch.len) = ⟨0, ch.len_pos⟩ :=
          Fin.ext h0
        rw [hsub0]
        exact ch.v0_ker
      step_vec := fun j hj => by
        by_cases hja : j ≤ a.val
        · have hj1 : j + 1 ≤ a.val + 1 := by omega
          have hmV : mapV (j + 1) = j + 1 := by simp [mapV, hj1]
          have hmI : mapI j = j := by simp [mapI, hja]
          have hsubV : (⟨mapV (j + 1), hmapV_lt (j + 1) hj⟩ : Fin ch.len) = ⟨j + 1, by omega⟩ :=
            Fin.ext hmV
          have hsubI : (⟨mapI j, hmapI_lt j (by omega)⟩ : Fin ch.len) = ⟨j, by omega⟩ :=
            Fin.ext hmI
          rw [hsubV, hsubI]
          exact ch.step_vec j (by omega)
        · have hmV : mapV (j + 1) = j + drop + 1 := by
            dsimp only [mapV]; (split_ifs; all_goals omega)
          have hmI : mapI j = j + drop := by
            dsimp only [mapI]; (split_ifs; all_goals omega)
          have hsubV : (⟨mapV (j + 1), hmapV_lt (j + 1) hj⟩ : Fin ch.len) =
              ⟨j + drop + 1, by omega⟩ := Fin.ext hmV
          have hsubI : (⟨mapI j, hmapI_lt j (by omega)⟩ : Fin ch.len) = ⟨j + drop, by omega⟩ :=
            Fin.ext hmI
          rw [hsubV, hsubI]
          exact ch.step_vec (j + drop) (by omega)
      dot_ne := fun j => by
        by_cases hja : j.val ≤ a.val
        · have hj1 : j.val ≤ a.val + 1 := by omega
          have hmV : mapV j.val = j.val := by simp [mapV, hj1]
          have hmI : mapI j.val = j.val := by simp [mapI, hja]
          have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) = ⟨j.val, by omega⟩ :=
            Fin.ext hmV
          have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) = ⟨j.val, by omega⟩ :=
            Fin.ext hmI
          rw [hsubV, hsubI]
          exact ch.dot_ne ⟨j.val, by omega⟩
        · by_cases hja1 : j.val = a.val + 1
          · have hmV : mapV j.val = a.val + 1 := by simp [mapV, hja1]
            have hmI : mapI j.val = b.val + 1 := by
              dsimp only [mapI]; (split_ifs; all_goals omega)
            have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) = ⟨a.val + 1, ha1⟩ :=
              Fin.ext hmV
            have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) = ⟨b.val + 1, hb1⟩ :=
              Fin.ext hmI
            rw [hsubV, hsubI, hveq]
            exact ch.dot_ne ⟨b.val + 1, hb1⟩
          · have hmV : mapV j.val = j.val + drop := by
              dsimp only [mapV]; (split_ifs; all_goals omega)
            have hmI : mapI j.val = j.val + drop := by
              dsimp only [mapI]; (split_ifs; all_goals omega)
            have hsubV : (⟨mapV j.val, hmapV_lt j.val j.isLt⟩ : Fin ch.len) =
                ⟨j.val + drop, by omega⟩ := Fin.ext hmV
            have hsubI : (⟨mapI j.val, hmapI_lt j.val j.isLt⟩ : Fin ch.len) =
                ⟨j.val + drop, by omega⟩ := Fin.ext hmI
            rw [hsubV, hsubI]
            exact ch.dot_ne ⟨j.val + drop, by omega⟩
      end_esc := by
        have hmI : mapI (newLen - 1) = ch.len - 1 := by
          dsimp only [mapI]; (split_ifs; all_goals omega)
        have hsubI : (⟨mapI (newLen - 1), hmapI_lt (newLen - 1)
            (Nat.sub_lt hnew_pos (by decide))⟩ : Fin ch.len) =
            ⟨ch.len - 1, Nat.sub_lt ch.len_pos (by decide)⟩ := Fin.ext hmI
        rw [hsubI]
        exact ch.end_esc }
  have hle := hmin ch'
  change ch.len ≤ newLen at hle
  dsimp only [newLen, drop] at hle
  omega

/-- **`IKQS '15` Constructive Rank-1 Edmonds–Wong Augmentation (`ikqs_rankOne_augment_of_not_contained`):**
Over **every field `F`** (arbitrary characteristic, including `ZMod 2` and `ℚ`), if `A` is rank-1
spanned (`IsRankOneSpanned A`), `A₀ ∈ InMatrixSpan A`, and `wongSeq A A₀ n` does not satisfy
`imageSubspace A (wongSeq A A₀ n) ≤ range A₀`, then there exists an explicit nonempty subset
`S : Finset (Fin m)` such that `M := A₀ + ∑ i ∈ S, A i ∈ InMatrixSpan A` and
**`A₀.rank + 1 ≤ M.rank`**. -/
theorem ikqs_rankOne_augment_of_not_contained {F : Type*} [Field F] {m n : Nat}
    (A : MatrixSpace F m n) (hR1 : IsRankOneSpanned A)
    {A₀ : Matrix (Fin n) (Fin n) F} (hspan : InMatrixSpan A A₀)
    (hnesc : ¬ imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin) :
    ∃ S : Finset (Fin m), S.Nonempty ∧
      InMatrixSpan A (A₀ + ∑ i ∈ S, A i) ∧
      A₀.rank + 1 ≤ (A₀ + ∑ i ∈ S, A i).rank := by
  classical
  obtain ⟨u, w, hfact⟩ := isRankOneSpanned_factors hR1
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl (LinearMap.ker A₀.mulVecLin)
  have hex_len : ∃ L : Nat, ∃ ch : AugChain A₀ u w C, ch.len = L :=
    let ⟨ch0⟩ := exists_augChain hfact hcompl.symm hnesc
    ⟨ch0.len, ch0, rfl⟩
  obtain ⟨ch, hch_len⟩ := Nat.find_spec hex_len
  have hmin : ∀ ch' : AugChain A₀ u w C, ch.len ≤ ch'.len := by
    intro ch'
    rw [hch_len]
    exact Nat.find_min' hex_len ⟨ch', rfl⟩
  obtain ⟨hno_short, hinj⟩ := augChain_minimal_properties hcompl.symm ch hmin
  let S : Finset (Fin m) := Finset.univ.image ch.idx
  have hS_ne : S.Nonempty := ⟨ch.idx ⟨0, ch.len_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let M : Matrix (Fin n) (Fin n) F := A₀ + ∑ i ∈ S, A i
  have hM_eq : M = A₀ + ∑ j : Fin ch.len, A (ch.idx j) := by
    simp only [M, S, Finset.sum_image (fun x _ y _ h => hinj h)]
  have hM_span : InMatrixSpan A M := by
    obtain ⟨c, rfl⟩ := hspan
    refine ⟨fun i => c i + if i ∈ S then 1 else 0, ?_⟩
    ext r col
    simp only [M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hadd : (∑ i : Fin m, (c i + if i ∈ S then 1 else 0) * A i r col) =
        (∑ i : Fin m, c i * A i r col) + ∑ i : Fin m, (if i ∈ S then 1 else 0) * A i r col := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hadd]
    congr 1
    have hfilt : (∑ i : Fin m, (if i ∈ S then (1 : F) else 0) * A i r col) =
        ∑ i ∈ S, A i r col := by
      trans ∑ i : Fin m, if i ∈ S then A i r col else 0
      · refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun i _ => rfl
    exact hfilt.symm
  let v0 := ch.vec ⟨0, ch.len_pos⟩
  have hv0_nz : v0 ≠ 0 := by
    intro h0
    have hdot := ch.dot_ne ⟨0, ch.len_pos⟩
    simp only [v0, h0, dotProduct_zero] at hdot
    exact hdot rfl
  have hv0_not_C : v0 ∉ C := by
    intro hC
    have hbot : v0 ∈ C ⊓ LinearMap.ker A₀.mulVecLin := ⟨hC, ch.v0_ker⟩
    rw [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hv0_nz hbot
  let Vaug : Submodule F (Fin n → F) := C ⊔ Submodule.span F ({v0} : Set (Fin n → F))
  have hinj_M : ∀ y ∈ Vaug, M.mulVec y = 0 → y = 0 := by
    intro y hy hMy
    obtain ⟨x, hxC, z, hz_span, hy_eq⟩ := Submodule.mem_sup.mp hy
    rw [Submodule.mem_span_singleton] at hz_span
    obtain ⟨α, rfl⟩ := hz_span
    have hMy_exp : A₀.mulVec x + ∑ j : Fin ch.len, dotProduct (w (ch.idx j)) y • u (ch.idx j) = 0 := by
      have h1 : M.mulVec y = A₀.mulVec y + ∑ j : Fin ch.len, (A (ch.idx j)).mulVec y := by
        rw [hM_eq, Matrix.add_mulVec, Matrix.sum_mulVec]
      rw [h1] at hMy
      have hyA : A₀.mulVec y = A₀.mulVec x := by
        rw [← hy_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
        have hk : A₀.mulVec v0 = 0 := by simpa [LinearMap.mem_ker] using ch.v0_ker
        simp [hk]
      rw [hyA] at hMy
      have hterm : ∀ j : Fin ch.len,
          (A (ch.idx j)).mulVec y = dotProduct (w (ch.idx j)) y • u (ch.idx j) :=
        fun j => by rw [hfact (ch.idx j), outerMat_mulVec]
      simpa [hterm] using hMy
    let β : Fin ch.len → F := fun j => dotProduct (w (ch.idx j)) y
    let last : Fin ch.len := ⟨ch.len - 1, Nat.sub_lt ch.len_pos (by decide)⟩
    have hlast_zero : β last = 0 := by
      by_contra hne
      have hin : u (ch.idx last) ∈ LinearMap.range A₀.mulVecLin := by
        have hsplit : ∑ j : Fin ch.len, β j • u (ch.idx j) =
            β last • u (ch.idx last) + ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j) :=
          (Finset.add_sum_erase Finset.univ (fun j => β j • u (ch.idx j)) (Finset.mem_univ last)).symm
        have hcomb : β last • u (ch.idx last) =
            -(A₀.mulVec x + ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j)) := by
          have := hMy_exp
          change A₀.mulVec x + ∑ j : Fin ch.len, β j • u (ch.idx j) = 0 at this
          rw [hsplit] at this
          exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using this)
        have hu_eq : u (ch.idx last) =
            (β last)⁻¹ • (-(A₀.mulVec x + ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j))) := by
          rw [← hcomb, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hu_eq]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _ ⟨x, rfl⟩ ?_))
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have hj_ne : j ≠ last := (Finset.mem_erase.mp hj).1
        have hj_lt : j.val + 1 < ch.len := by
          have := j.isLt
          have : j.val ≠ ch.len - 1 := fun h => hj_ne (Fin.ext h)
          omega
        exact ⟨ch.vec ⟨j.val + 1, hj_lt⟩, (ch.step_vec j.val hj_lt).2⟩
      exact ch.end_esc hin
    have hsum_init : A₀.mulVec x + ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j) = 0 := by
      have hsplit : ∑ j : Fin ch.len, β j • u (ch.idx j) =
          β last • u (ch.idx last) + ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j) :=
        (Finset.add_sum_erase Finset.univ (fun j => β j • u (ch.idx j)) (Finset.mem_univ last)).symm
      change A₀.mulVec x + ∑ j : Fin ch.len, β j • u (ch.idx j) = 0 at hMy_exp
      rw [hsplit, hlast_zero, zero_smul, zero_add] at hMy_exp
      exact hMy_exp
    let xComb : Fin n → F := - ∑ t : Fin (ch.len - 1),
        β ⟨t.val, by omega⟩ • ch.vec ⟨t.val + 1, by omega⟩
    have hxComb_C : xComb ∈ C := Submodule.neg_mem _ (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (ch.step_vec t.val (by omega)).1)
    have hA0_xComb : A₀.mulVec xComb = - ∑ j ∈ Finset.univ.erase last, β j • u (ch.idx j) := by
      simp only [xComb, Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.mulVec_smul]
      congr 1
      let fMap : Fin (ch.len - 1) → Fin ch.len := fun t => ⟨t.val, by omega⟩
      have hf_inj : Function.Injective fMap := fun t1 t2 h =>
        Fin.ext (by simpa [fMap] using congrArg Fin.val h)
      have himg : Finset.univ.image fMap = Finset.univ.erase last := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, fMap]
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨fun heq => ?_, trivial⟩
          have ht := t.isLt
          have hv : t.val = ch.len - 1 := by simpa [last] using congrArg Fin.val heq
          omega
        · rintro ⟨hne, _⟩
          dsimp only [last] at hne
          have hj_lt := j.isLt
          have hj : j.val < ch.len - 1 := by
            have : j.val ≠ ch.len - 1 := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨j.val, hj⟩, rfl⟩
      rw [← himg, Finset.sum_image (fun a _ b _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [(ch.step_vec t.val (by omega)).2]
    have hdiff_ker : x - xComb ∈ LinearMap.ker A₀.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hA0_xComb]
      exact sub_eq_zero.mpr (eq_neg_of_add_eq_zero_left hsum_init)
    have hdiff_C : x - xComb ∈ C := C.sub_mem hxC hxComb_C
    have hbot : x - xComb ∈ C ⊓ LinearMap.ker A₀.mulVecLin := ⟨hdiff_C, hdiff_ker⟩
    rw [hcompl.symm.inf_eq_bot, Submodule.mem_bot] at hbot
    have hx_eq : x = xComb := sub_eq_zero.mp hbot
    have hy_comb : y = α • v0 - ∑ t : Fin (ch.len - 1),
        β ⟨t.val, by omega⟩ • ch.vec ⟨t.val + 1, by omega⟩ := by
      rw [← hy_eq, hx_eq, add_comm]
      simp [xComb, v0, sub_eq_add_neg]
    have hlen_pos : 0 < ch.len := ch.len_pos
    have hbeta_zero : ∀ d : Nat, d < ch.len → β ⟨ch.len - 1 - d, by omega⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro hd
          rcases d with _ | d'
          · simpa [last] using hlast_zero
          · have hd'_lt : d' < ch.len := by omega
            let r : Fin ch.len := ⟨ch.len - 1 - d', by omega⟩
            have hr_eq : β r = 0 := ih d' (by omega) hd'_lt
            have hr_val : r.val = ch.len - 1 - d' := rfl
            have hr_pos : 1 ≤ r.val := by omega
            let rPrev : Fin (ch.len - 1) := ⟨r.val - 1, by omega⟩
            have hrPrev_val_nat : rPrev.val = r.val - 1 := rfl
            have hrPrev_val : (⟨rPrev.val, by omega⟩ : Fin ch.len) =
                ⟨ch.len - 1 - (d' + 1), by omega⟩ := Fin.ext (by omega)
            have hdot_y : dotProduct (w (ch.idx r)) y = 0 := hr_eq
            rw [hy_comb, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot_y
            have hv0_kill : dotProduct (w (ch.idx r)) v0 = 0 :=
              hno_short r ⟨0, ch.len_pos⟩ hr_pos
            have hsum_kill : dotProduct (w (ch.idx r))
                (∑ t : Fin (ch.len - 1), β ⟨t.val, by omega⟩ • ch.vec ⟨t.val + 1, by omega⟩) =
                β ⟨rPrev.val, by omega⟩ *
                  dotProduct (w (ch.idx r)) (ch.vec ⟨rPrev.val + 1, by omega⟩) := by
              rw [dotProduct_sum, Finset.sum_eq_single rPrev]
              · simp [dotProduct_smul, smul_eq_mul]
              · intro t _ hne
                have ht_isLt : t.val < ch.len - 1 := t.isLt
                have ht_ne : t.val ≠ rPrev.val := fun h => hne (Fin.ext h)
                by_cases ht_lt : t.val < rPrev.val
                · have ht1_len : t.val + 1 < ch.len := by omega
                  have ht1_r : t.val + 1 < r.val := by omega
                  have h0 := hno_short r ⟨t.val + 1, ht1_len⟩ ht1_r
                  simp [dotProduct_smul, smul_eq_mul, h0]
                · have ht_ge : r.val ≤ t.val := by omega
                  let dt := ch.len - 1 - t.val
                  have hdt_lt_d : dt < d' + 1 := by simp only [dt]; omega
                  have hdt_lt_len : dt < ch.len := by omega
                  have hdt_eq : (⟨ch.len - 1 - dt, by omega⟩ : Fin ch.len) =
                      ⟨t.val, by omega⟩ := Fin.ext (by simp only [dt]; omega)
                  have hbt : β ⟨t.val, by omega⟩ = 0 := by
                    rw [← hdt_eq]
                    exact ih dt hdt_lt_d hdt_lt_len
                  simp [hbt]
              · intro hmem; exact absurd (Finset.mem_univ rPrev) hmem
            rw [hv0_kill, mul_zero, zero_sub, hsum_kill, neg_eq_zero, mul_eq_zero] at hdot_y
            have hstep_dot : dotProduct (w (ch.idx r)) (ch.vec ⟨rPrev.val + 1, by omega⟩) ≠ 0 := by
              have hreq : (⟨rPrev.val + 1, by omega⟩ : Fin ch.len) = r :=
                Fin.ext (by simp [rPrev]; omega)
              rw [hreq]
              exact ch.dot_ne r
            rcases hdot_y with hb0 | hcontra
            · rwa [← hrPrev_val]
            · exact absurd hcontra hstep_dot
    have hall_beta : ∀ j : Fin ch.len, β j = 0 := by
      intro j
      let dj := ch.len - 1 - j.val
      have hdj_lt : dj < ch.len := by omega
      have hj_eq : (⟨ch.len - 1 - dj, by omega⟩ : Fin ch.len) = j := Fin.ext (by simp [dj]; omega)
      rw [← hj_eq]
      exact hbeta_zero dj hdj_lt
    have hx_zero : x = 0 := by
      rw [hx_eq]
      simp only [xComb, neg_eq_zero]
      exact Finset.sum_eq_zero fun t _ => by simp [hall_beta ⟨t.val, by omega⟩]
    have hy_alpha : y = α • v0 := by
      rw [← hy_eq, hx_zero, zero_add]
    have hbeta0 : α * dotProduct (w (ch.idx ⟨0, ch.len_pos⟩)) v0 = 0 := by
      have h0 := hall_beta ⟨0, ch.len_pos⟩
      simpa [β, hy_alpha, dotProduct_smul, smul_eq_mul] using h0
    rcases mul_eq_zero.mp hbeta0 with rfl | hcontra
    · simp [hy_alpha]
    · exact absurd hcontra (ch.dot_ne ⟨0, ch.len_pos⟩)
  -- Rank comparison via injectivity on `Vaug`
  let fM : Vaug →ₗ[F] LinearMap.range M.mulVecLin :=
    { toFun := fun v => ⟨M.mulVec v.1, ⟨v.1, rfl⟩⟩
      map_add' := fun a b => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c a => by ext i; simp [Matrix.mulVec_smul] }
  have hfM_inj : Function.Injective fM := by
    intro a b hab
    have hsub : M.mulVec (a.1 - b.1) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hab)
    have hzero := hinj_M (a.1 - b.1) (Vaug.sub_mem a.2 b.2) hsub
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hle_rank : Module.finrank F Vaug ≤ M.rank := by
    have h := LinearMap.finrank_le_finrank_of_injective hfM_inj
    exact h
  have hinf_bot : C ⊓ Submodule.span F ({v0} : Set (Fin n → F)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzC, hzSpan⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzSpan
    obtain ⟨c, rfl⟩ := hzSpan
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv0_not_C
      have hmem := C.smul_mem c⁻¹ hzC
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
  have hdim_Vaug : Module.finrank F Vaug = Module.finrank F C + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span F ({v0} : Set (Fin n → F)))
    have hbot0 : Module.finrank F (⊥ : Submodule F (Fin n → F)) = 0 := by simp
    rw [hinf_bot, hbot0, add_zero, finrank_span_singleton hv0_nz] at h
    exact h
  have hdim_C : Module.finrank F C = A₀.rank := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A₀.mulVecLin) C
    have hbot0 : Module.finrank F (⊥ : Submodule F (Fin n → F)) = 0 := by simp
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, hbot0, add_zero] at h1
    have hdom : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi, Fintype.card_fin]
    have h2 := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
    have hrk : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
    omega
  refine ⟨S, hS_ne, hM_span, ?_⟩
  dsimp only [M] at hle_rank
  omega

private theorem ikqs_rankOne_iter {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) (hR1 : IsRankOneSpanned A) :
    ∀ gap : Nat, ∀ A₀ : Matrix (Fin n) (Fin n) F,
      InMatrixSpan A A₀ → n - A₀.rank ≤ gap →
      ∃ (M : Matrix (Fin n) (Fin n) F) (V : Submodule F (Fin n → F)),
        InMatrixSpan A M ∧
        IsCShrunk A V (n - M.rank) ∧
        (∀ M' : Matrix (Fin n) (Fin n) F, InMatrixSpan A M' → M'.rank ≤ M.rank) ∧
        (∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * M.rank) := by
  intro gap
  induction gap with
  | zero =>
      intro A₀ hspan hgap
      have hrk_le : A₀.rank ≤ n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
        have hdom : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi, Fintype.card_fin]
        have hrk : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
        omega
      have hrk_eq : A₀.rank = n := by omega
      have hfull : LinearMap.range A₀.mulVecLin = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [Module.finrank_pi, Fintype.card_fin]
        exact hrk_eq
      have hcont : firstWongSeq A A₀ n ≤ LinearMap.range A₀.mulVecLin := by
        rw [hfull]; exact le_top
      obtain ⟨hsh, hcomm, hnc⟩ := firstWongSeq_contained_implies_shrunk hn A A₀ hcont
      exact ⟨A₀, wongSeq A A₀ n, hspan, hsh, hcomm, hnc⟩
  | succ g ih =>
      intro A₀ hspan hgap
      by_cases hcont : imageSubspace A (wongSeq A A₀ n) ≤ LinearMap.range A₀.mulVecLin
      · have hfcont : firstWongSeq A A₀ n ≤ LinearMap.range A₀.mulVecLin :=
          (firstWongSeq_stabilizes_iff_wongSeq_contained A A₀).mpr hcont
        obtain ⟨hsh, hcomm, hnc⟩ := firstWongSeq_contained_implies_shrunk hn A A₀ hfcont
        exact ⟨A₀, wongSeq A A₀ n, hspan, hsh, hcomm, hnc⟩
      · obtain ⟨S, _, hM_span, hM_gt⟩ := ikqs_rankOne_augment_of_not_contained A hR1 hspan hcont
        let M := A₀ + ∑ i ∈ S, A i
        have hrk_le : A₀.rank < n := by
          have hrn := LinearMap.finrank_range_add_finrank_ker A₀.mulVecLin
          have hdom : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi, Fintype.card_fin]
          have hrk : A₀.rank = Module.finrank F (LinearMap.range A₀.mulVecLin) := rfl
          by_contra hnot
          have htop : LinearMap.range A₀.mulVecLin = ⊤ := by
            refine Submodule.eq_top_of_finrank_eq ?_
            rw [Module.finrank_pi, Fintype.card_fin]
            omega
          apply hcont
          rw [htop]; exact le_top
        have hM_le : M.rank ≤ n := by
          have := Matrix.rank_le_card_height M
          simpa using this
        have hM_gt' : A₀.rank + 1 ≤ M.rank := hM_gt
        exact ih M hM_span (by omega)

/-- **`IKQS '15` Commutative Edmonds Theorem (`ikqs_rankOne_commRank_eq_ncRank`):**
Over **every field `F`** (including `ZMod 2` and `ℚ`), for every `1 ≤ n` and every rank-1 spanned
matrix space `A : MatrixSpace F m n`, there exist a matrix `M ∈ InMatrixSpan A` and an
`(n - M.rank)`-shrunk subspace `V` certifying that `M` simultaneously maximizes commutative rank
(`∀ M' ∈ span A, M'.rank ≤ M.rank`) and non-commutative rank
(`∀ d B, (kronPencilEval A B).rank ≤ d * M.rank`). Thus `commRank(A) = ncRank(A)`. -/
theorem ikqs_rankOne_commRank_eq_ncRank {F : Type*} [Field F] {m n : Nat}
    (hn : 1 ≤ n) (A : MatrixSpace F m n) (hR1 : IsRankOneSpanned A) :
    ∃ (M : Matrix (Fin n) (Fin n) F) (V : Submodule F (Fin n → F)),
      InMatrixSpan A M ∧
      IsCShrunk A V (n - M.rank) ∧
      (∀ M' : Matrix (Fin n) (Fin n) F, InMatrixSpan A M' → M'.rank ≤ M.rank) ∧
      (∀ (d : Nat) (B : MatrixTuple F m d), (kronPencilEval A B).rank ≤ d * M.rank) := by
  have h0 : InMatrixSpan A (0 : Matrix (Fin n) (Fin n) F) :=
    ⟨0, by ext r c; simp⟩
  exact ikqs_rankOne_iter hn A hR1 n 0 h0 (Nat.sub_le _ _)

/-- Polynomial arithmetic complexity bound (`≤ (m + 1) * n ^ 5`) for `IKQS '15` rank-1 Wong
augmentation across at most `n` rank-increase phases (`iqsTotalArithOps`). -/
theorem ikqs_rankOne_poly_bound (m n : Nat) :
    iqsTotalArithOps m n ≤ (m + 1) * n ^ 5 :=
  iqsTotalArithOps_le m n

/-- **Scope Guard — Skew-Symmetric Spaces Outside Rank-1 Edmonds–Rado
(`skew3_not_rankOneSpanned_and_commRank_lt_ncRank`):**
Over **every field `F`** (including `ℚ`, `ZMod 2`, and `ZMod 3`), the canonical `3 × 3` skew-symmetric
space `skew3Tuple F` is **not** rank-1 spanned (`(skew3Tuple F 0).rank = 2`), every commutative
matrix in `InMatrixSpan (skew3Tuple F)` has rank `≤ 2` (`det = 0`), yet its `d = 2` Kronecker
blow-up achieves full rank `6 = 2 * 3` (`ncRank = 3 > 2 = commRank`). -/
theorem skew3_not_rankOneSpanned_and_commRank_lt_ncRank (F : Type*) [Field F] :
    ¬ IsRankOneSpanned (skew3Tuple F) ∧
    (skew3Tuple F 0).rank = 2 ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F, InMatrixSpan (skew3Tuple F) M → M.rank ≤ 2) ∧
    (kronPencilEval (skew3Tuple F) (skew3WitnessB F)).rank = 6 := by
  have hrank0 : (skew3Tuple F 0).rank = 2 := by
    let e : Fin 2 → Fin 3 := fun i => i.castSucc
    have hsub : (skew3Tuple F 0).submatrix e e = !![(0 : F), 1; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e, skew3Tuple]
    have hdet : ((skew3Tuple F 0).submatrix e e).det = (1 : F) := by
      rw [hsub, Matrix.det_fin_two]
      simp
    have hge2 : 2 ≤ (skew3Tuple F 0).rank := by
      have h1 := Matrix.rank_of_det_ne_zero (A := (skew3Tuple F 0).submatrix e e)
        (by rw [hdet]; exact one_ne_zero)
      have hle := Matrix.rank_submatrix_le (skew3Tuple F 0) e e
      simpa using h1.ge.trans hle
    have hle2 : (skew3Tuple F 0).rank ≤ 2 := by
      by_contra hgt
      have h3 : (skew3Tuple F 0).rank = 3 := by
        have hle := Matrix.rank_le_card_height (skew3Tuple F 0)
        simp at hle; omega
      have hker0 : LinearMap.ker (skew3Tuple F 0).mulVecLin = ⊥ := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (skew3Tuple F 0).mulVecLin
        have hdom : Module.finrank F (Fin 3 → F) = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
        have hrk : (skew3Tuple F 0).rank = Module.finrank F (LinearMap.range (skew3Tuple F 0).mulVecLin) := rfl
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hmul : (skew3Tuple F 0).mulVec ![0, 0, 1] = 0 := by
        ext i; fin_cases i <;> simp [skew3Tuple, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h001 : (![0, 0, 1] : Fin 3 → F) = 0 := by
        rw [← Submodule.mem_bot (R := F), ← hker0, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hmul
      have h10 := congrFun h001 2
      simp at h10
    exact le_antisymm hle2 hge2
  refine ⟨fun h => ?_, hrank0, fun M hM => ?_, ?_⟩
  · have := h 0; omega
  · obtain ⟨c, rfl⟩ := hM
    have hdet : (∑ i : Fin 3, c i • skew3Tuple F i).det = 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        skew3Tuple, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero,
        add_zero, zero_add]
      ring
    by_contra hgt
    have h3 : (∑ i : Fin 3, c i • skew3Tuple F i).rank = 3 := by
      have hle := Matrix.rank_le_card_height (∑ i : Fin 3, c i • skew3Tuple F i)
      simp at hle; omega
    have hker0 : LinearMap.ker (∑ i : Fin 3, c i • skew3Tuple F i).mulVecLin = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin 3, c i • skew3Tuple F i).mulVecLin
      have hdom : Module.finrank F (Fin 3 → F) = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
      have hrk : (∑ i : Fin 3, c i • skew3Tuple F i).rank =
          Module.finrank F (LinearMap.range (∑ i : Fin 3, c i • skew3Tuple F i).mulVecLin) := rfl
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hunit : ¬ IsUnit (∑ i : Fin 3, c i • skew3Tuple F i).det := by simp [hdet]
    have hnot_inj2 : ¬ Function.Injective (∑ i : Fin 3, c i • skew3Tuple F i).mulVec :=
      fun hinj => hunit ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.mulVec_injective_iff_isUnit).mp hinj))
    obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot_inj2
    have hmem : u - v ∈ LinearMap.ker (∑ i : Fin 3, c i • skew3Tuple F i).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, huv, sub_self]
    rw [hker0, Submodule.mem_bot (R := F)] at hmem
    exact hne (sub_eq_zero.mp hmem)
  · have hinv := (skew3_blowup2_invertible F).1
    have hdet1 : (kronPencilEval (skew3Tuple F) (skew3WitnessB F)).det ≠ 0 := by
      simpa [semiInvariantDet] using hinv.ne_zero
    have hr := Matrix.rank_of_det_ne_zero hdet1
    simpa using hr

/-! ## Section 3: Simultaneously Triangularizable `SDIT` / `SMR` (`IKQS '14/'15`) -/

/-- A matrix space `A : MatrixSpace F m n` is **simultaneously triangularizable** if there exist
invertible matrices `P, Q ∈ GL_n(F)` such that `P * A_i * Q` is upper triangular for every `i`. -/
def IsSimTriangularizable {F : Type*} [Field F] {m n : Nat} (A : MatrixSpace F m n) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) F,
    IsUnit P.det ∧ IsUnit Q.det ∧ ∀ i : Fin m, (P * A i * Q).IsUpperTriangular

/-- Any linear combination of upper-triangular matrices is upper-triangular. -/
theorem sum_smul_isUpperTriangular {F : Type*} [CommRing F] {m n : Nat}
    (T : MatrixTuple F m n) (hT : ∀ i : Fin m, (T i).IsUpperTriangular) (c : Fin m → F) :
    (∑ i : Fin m, c i • T i).IsUpperTriangular := by
  intro a b hab
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun i _ => by rw [hT i hab, mul_zero]

/-- Exact determinant factorization for simultaneously triangularizable spaces:
`P.det * (∑ i, c i • A i).det * Q.det = ∏ k, ∑ i, c i * (P * A i * Q) k k`. -/
theorem simTriang_det_eval_eq_prod {F : Type*} [Field F] {m n : Nat}
    {A : MatrixSpace F m n} {P Q : Matrix (Fin n) (Fin n) F}
    (hT : ∀ i : Fin m, (P * A i * Q).IsUpperTriangular) (c : Fin m → F) :
    P.det * (∑ i : Fin m, c i • A i).det * Q.det =
      ∏ k : Fin n, ∑ i : Fin m, c i * (P * A i * Q) k k := by
  have hmul : P * (∑ i : Fin m, c i • A i) * Q = ∑ i : Fin m, c i • (P * A i * Q) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hdet_lhs : P.det * (∑ i : Fin m, c i • A i).det * Q.det =
      (∑ i : Fin m, c i • (P * A i * Q)).det := by
    rw [← hmul, Matrix.det_mul, Matrix.det_mul]
  rw [hdet_lhs, Matrix.det_of_isUpperTriangular (sum_smul_isUpperTriangular _ hT c)]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **`IKQS '15` Simultaneously Triangularizable `SDIT` Theorem (`ikqs_simTriang_sdit_iff`):**
Let `A : MatrixSpace F m n` be simultaneously triangularized by `P, Q ∈ GL_n(F)`. Whenever
`Infinite F` (e.g., `ℚ`) or `n + 1 ≤ Fintype.card F`, there exists a nonsingular matrix in
`InMatrixSpan A` **if and only if** every diagonal index `k : Fin n` has at least one generator `i`
with `(P * A i * Q) k k ≠ 0`. -/
theorem ikqs_simTriang_sdit_iff {F : Type*} [Field F] {m n : Nat}
    (hF : Infinite F ∨ ∃ (hFin : Fintype F), n + 1 ≤ @Fintype.card F hFin)
    {A : MatrixSpace F m n} {P Q : Matrix (Fin n) (Fin n) F}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hT : ∀ i : Fin m, (P * A i * Q).IsUpperTriangular) :
    (∃ M : Matrix (Fin n) (Fin n) F, InMatrixSpan A M ∧ M.det ≠ 0) ↔
      (∀ k : Fin n, ∃ i : Fin m, (P * A i * Q) k k ≠ 0) := by
  classical
  constructor
  · rintro ⟨M, ⟨c, rfl⟩, hdet⟩ k
    have hprod := simTriang_det_eval_eq_prod hT c
    have hlhs_nz : P.det * (∑ i : Fin m, c i • A i).det * Q.det ≠ 0 :=
      mul_ne_zero (mul_ne_zero hP.ne_zero hdet) hQ.ne_zero
    rw [hprod] at hlhs_nz
    have hk_nz : ∑ i : Fin m, c i * (P * A i * Q) k k ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hlhs_nz k (Finset.mem_univ k)
    by_contra hnone
    push Not at hnone
    apply hk_nz
    exact Finset.sum_eq_zero fun i _ => by rw [hnone i, mul_zero]
  · intro hdiag
    have hstep : ∀ K : Nat, K ≤ n → ∃ c : Fin m → F,
        ∀ k : Fin n, k.val < K → ∑ i : Fin m, c i * (P * A i * Q) k k ≠ 0 := by
      intro K
      induction K with
      | zero =>
          intro _
          exact ⟨0, fun k hk => by omega⟩
      | succ K ih =>
          intro hKn
          obtain ⟨c, hc⟩ := ih (by omega)
          let k₀ : Fin n := ⟨K, hKn⟩
          obtain ⟨i₀, hi₀⟩ := hdiag k₀
          let lin : Fin (K + 1) → Polynomial F := fun j =>
            let kj : Fin n := ⟨j.val, by omega⟩
            Polynomial.C (∑ i : Fin m, c i * (P * A i * Q) kj kj) +
              Polynomial.X * Polynomial.C ((P * A i₀ * Q) kj kj)
          let polyProd : Polynomial F := ∏ j : Fin (K + 1), lin j
          have hlin_ne : ∀ j : Fin (K + 1), lin j ≠ 0 := by
            intro j
            by_cases hjK : j.val < K
            · intro h0
              have hev := congrArg (Polynomial.eval 0) h0
              simp only [lin, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
                Polynomial.eval_X, zero_mul, add_zero, Polynomial.eval_zero] at hev
              exact hc ⟨j.val, by omega⟩ hjK hev
            · have hj_eq : j.val = K := by omega
              intro h0
              have hc1 := congrArg (fun p : Polynomial F => p.coeff 1) h0
              simp only [lin, Polynomial.coeff_add, Polynomial.coeff_C_succ,
                Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_add,
                Polynomial.coeff_zero] at hc1
              have hkj : (⟨j.val, by omega⟩ : Fin n) = k₀ := Fin.ext hj_eq
              rw [hkj] at hc1
              exact hi₀ hc1
          have hpoly_ne : polyProd ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ => hlin_ne j
          have hdeg_le : polyProd.natDegree ≤ K + 1 := by
            refine (Polynomial.natDegree_prod_le Finset.univ lin).trans ?_
            calc ∑ j : Fin (K + 1), (lin j).natDegree
                ≤ ∑ _j : Fin (K + 1), 1 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  refine (Polynomial.natDegree_add_le _ _).trans ?_
                  simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
                  exact (Polynomial.natDegree_mul_le).trans (by simp)
              _ = K + 1 := by simp
          have hex_t : ∃ t₀ : F, polyProd.eval t₀ ≠ 0 := by
            rcases hF with hinf | ⟨hFin, hcard⟩
            · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset polyProd.roots.toFinset
              refine ⟨t₀, fun hev => ht₀ ?_⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
              exact hev
            · have hcard_roots : polyProd.roots.toFinset.card < @Fintype.card F hFin := by
                have h1 : polyProd.roots.toFinset.card ≤ polyProd.roots.card :=
                  Multiset.toFinset_card_le _
                have h2 : polyProd.roots.card ≤ polyProd.natDegree :=
                  Polynomial.card_roots' polyProd
                omega
              have hlt : polyProd.roots.toFinset.card < (@Finset.univ F hFin).card := by
                simpa using hcard_roots
              obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              refine ⟨t₀, fun hev => ht₀ ?_⟩
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
              exact hev
          obtain ⟨t₀, ht₀⟩ := hex_t
          refine ⟨fun i => c i + if i = i₀ then t₀ else 0, fun k hk => ?_⟩
          let j : Fin (K + 1) := ⟨k.val, hk⟩
          have hj_nz : (lin j).eval t₀ ≠ 0 := by
            have hprod_ev : polyProd.eval t₀ = ∏ s : Fin (K + 1), (lin s).eval t₀ := by
              simp [polyProd, Polynomial.eval_prod]
            rw [hprod_ev] at ht₀
            exact Finset.prod_ne_zero_iff.mp ht₀ j (Finset.mem_univ j)
          have hsum_eq : ∑ i : Fin m, (c i + if i = i₀ then t₀ else 0) * (P * A i * Q) k k =
              (lin j).eval t₀ := by
            have hsplit : (∑ i : Fin m, (c i + if i = i₀ then t₀ else 0) * (P * A i * Q) k k) =
                (∑ i : Fin m, c i * (P * A i * Q) k k) +
                ∑ i : Fin m, (if i = i₀ then t₀ else 0) * (P * A i * Q) k k := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsplit]
            have hsingle : (∑ i : Fin m, (if i = i₀ then t₀ else 0) * (P * A i * Q) k k) =
                t₀ * (P * A i₀ * Q) k k := by
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro i _ hne; simp [hne]
              · intro hi; exact absurd (Finset.mem_univ i₀) hi
            rw [hsingle]
            simp only [lin, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_X, j]
          rw [hsum_eq]
          exact hj_nz
    obtain ⟨c, hc⟩ := hstep n le_rfl
    refine ⟨∑ i : Fin m, c i • A i, ⟨c, rfl⟩, ?_⟩
    intro hdet
    have hprod := simTriang_det_eval_eq_prod hT c
    rw [hdet, mul_zero, zero_mul] at hprod
    have hprod_nz : (∏ k : Fin n, ∑ i : Fin m, c i * (P * A i * Q) k k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hc k k.isLt
    exact hprod_nz hprod.symm

/-- Rational specialization of `ikqs_simTriang_sdit_iff` over `ℚ` (`Infinite ℚ`). -/
theorem ikqs_simTriang_sdit_rat {m n : Nat} {A : MatrixSpace ℚ m n}
    {P Q : Matrix (Fin n) (Fin n) ℚ} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hT : ∀ i : Fin m, (P * A i * Q).IsUpperTriangular) :
    (∃ M : Matrix (Fin n) (Fin n) ℚ, InMatrixSpan A M ∧ M.det ≠ 0) ↔
      (∀ k : Fin n, ∃ i : Fin m, (P * A i * Q) k k ≠ 0) :=
  ikqs_simTriang_sdit_iff (Or.inl inferInstance) hP hQ hT

/-- Canonical `3 × 3` diagonal matrix tuple `diag(1, 0, 1), diag(0, 1, 1)` demonstrating why
`|F| ≥ n + 1` is essential even for simultaneously diagonal spaces (`x y (x + y) = 0` on `ZMod 2`). -/
def diagF2FailTuple (R : Type*) [Zero R] [One R] : MatrixTuple R 2 3
  | 0 => !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | 1 => !![0, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Choice-free determinant expression `c 0 * c 1 * (c 0 + c 1)` for `diagF2FailTuple`. -/
def diagF2FailDet {R : Type*} [CommRing R] (c : Fin 2 → R) : R :=
  c 0 * c 1 * (c 0 + c 1)

/-- **`ZMod 2` Simultaneous-Diagonal Field-Size Trap (`simTriang_f2_counterexample`):**
`diagF2FailTuple` is simultaneously diagonal (hence `IsSimTriangularizable`), attains full rank `3`
over `ℚ` (`(1 • A₀ + 2 • A₁).det = 6 ≠ 0`), has full non-commutative rank `3` over **every** field
`F`, yet over `ZMod 2` (`|ZMod 2| = 2 < 3`) **every** linear combination `c 0 • A₀ + c 1 • A₁`
has `det = 0` (`decide`). -/
theorem simTriang_f2_counterexample :
    IsSimTriangularizable (diagF2FailTuple ℚ) ∧
    ((1 : ℚ) • diagF2FailTuple ℚ 0 + (2 : ℚ) • diagF2FailTuple ℚ 1).det = 6 ∧
    (∀ F : Type*, [Field F] → IsFullNCRankFR (diagF2FailTuple F)) ∧
    (∀ c : Fin 2 → ZMod 2, (c 0 • diagF2FailTuple (ZMod 2) 0 +
      c 1 • diagF2FailTuple (ZMod 2) 1).det = 0) := by
  refine ⟨⟨1, 1, by simp, by simp, fun i => ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [diagF2FailTuple]
  · have hm : (1 : ℚ) • diagF2FailTuple ℚ 0 + (2 : ℚ) • diagF2FailTuple ℚ 1 =
        !![1, 0, 0; 0, 2, 0; 0, 0, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [diagF2FailTuple]; try norm_num)
    rw [hm, Matrix.det_fin_three]
    norm_num
  · intro F _ V
    by_cases hV0 : Module.finrank F V = 0
    · omega
    · by_cases hV1 : Module.finrank F V = 1
      · have hV_ne_bot : V ≠ ⊥ := by
          intro hbot
          have h0 : Module.finrank F V = 0 := by rw [hbot]; simp
          omega
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne_bot
        have hnz : (diagF2FailTuple F 0).mulVec v ≠ 0 ∨
            (diagF2FailTuple F 1).mulVec v ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hv_ne
          have h00 := congrFun hboth.1 0
          have h02 := congrFun hboth.1 2
          have h11 := congrFun hboth.2 1
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagF2FailTuple] at h00 h02 h11
          ext i; fin_cases i <;> assumption
        rcases hnz with h0 | h1
        · have hmem : (diagF2FailTuple F 0).mulVec v ∈ imageSubspace (diagF2FailTuple F) V :=
            mulVec_mem_imageSubspace _ _ 0 hv_mem
          have hpos : 0 < Module.finrank F (imageSubspace (diagF2FailTuple F) V) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hmem⟩, by simpa using h0⟩
          omega
        · have hmem : (diagF2FailTuple F 1).mulVec v ∈ imageSubspace (diagF2FailTuple F) V :=
            mulVec_mem_imageSubspace _ _ 1 hv_mem
          have hpos : 0 < Module.finrank F (imageSubspace (diagF2FailTuple F) V) :=
            Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hmem⟩, by simpa using h1⟩
          omega
      · by_cases hV3 : Module.finrank F V = 3
        · have hVtop : V = ⊤ := by
            refine Submodule.eq_top_of_finrank_eq ?_
            rw [Module.finrank_pi, Fintype.card_fin]
            exact hV3
          rw [hVtop]
          have himg_top : imageSubspace (diagF2FailTuple F) ⊤ = ⊤ := by
            rw [eq_top_iff]
            intro y _
            let v0 : Fin 3 → F := fun i => if i = 0 then y 0 else if i = 2 then y 2 else 0
            let v1 : Fin 3 → F := fun i => if i = 1 then y 1 else 0
            have hy : y = (diagF2FailTuple F 0).mulVec v0 + (diagF2FailTuple F 1).mulVec v1 := by
              ext i; fin_cases i <;>
                simp [v0, v1, diagF2FailTuple, dotProduct, Fin.sum_univ_three]
            rw [hy]
            exact Submodule.add_mem _ (mulVec_mem_imageSubspace _ _ 0 trivial)
              (mulVec_mem_imageSubspace _ _ 1 trivial)
          rw [himg_top]
        · have hV_le : Module.finrank F V ≤ 3 := by
            have := Submodule.finrank_le V
            rwa [Module.finrank_pi, Fintype.card_fin] at this
          have hV2 : Module.finrank F V = 2 := by omega
          by_contra hlt
          have himg_le1 : Module.finrank F (imageSubspace (diagF2FailTuple F) V) ≤ 1 := by omega
          have hdim_sub : ∀ i : Fin 2,
              Module.finrank F (Submodule.map (diagF2FailTuple F i).mulVecLin V) ≤ 1 := fun i =>
            (Submodule.finrank_mono (le_iSup (fun j => Submodule.map (diagF2FailTuple F j).mulVecLin V) i)).trans
              himg_le1
          have hker_le1 : ∀ i : Fin 2,
              Module.finrank F (LinearMap.ker (diagF2FailTuple F i).mulVecLin) ≤ 1 := by
            intro i
            fin_cases i
            · have hk : LinearMap.ker (diagF2FailTuple F 0).mulVecLin ≤
                  Submodule.span F ({![0, 1, 0]} : Set (Fin 3 → F)) := by
                intro x hx
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
                have h0 := congrFun hx 0
                have h2 := congrFun hx 2
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagF2FailTuple] at h0 h2
                rw [Submodule.mem_span_singleton]
                exact ⟨x 1, by ext t; fin_cases t <;> simp [h0, h2]⟩
              exact (Submodule.finrank_mono hk).trans
                ((finrank_span_le_card ({![0, 1, 0]} : Set (Fin 3 → F))).trans (by simp))
            · have hk : LinearMap.ker (diagF2FailTuple F 1).mulVecLin ≤
                  Submodule.span F ({![1, 0, 0]} : Set (Fin 3 → F)) := by
                intro x hx
                rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
                have h1 := congrFun hx 1
                have h2 := congrFun hx 2
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagF2FailTuple] at h1 h2
                rw [Submodule.mem_span_singleton]
                exact ⟨x 0, by ext t; fin_cases t <;> simp [h1, h2]⟩
              exact (Submodule.finrank_mono hk).trans
                ((finrank_span_le_card ({![1, 0, 0]} : Set (Fin 3 → F))).trans (by simp))
          have hdim_map_ge1 : ∀ i : Fin 2,
              1 ≤ Module.finrank F (Submodule.map (diagF2FailTuple F i).mulVecLin V) := by
            intro i
            let f := (diagF2FailTuple F i).mulVecLin.comp V.subtype
            have hrn := LinearMap.finrank_range_add_finrank_ker f
            have hrange : LinearMap.range f = Submodule.map (diagF2FailTuple F i).mulVecLin V := by
              ext y; simp [f]
            have hker_sub : Module.finrank F (LinearMap.ker f) ≤
                Module.finrank F (LinearMap.ker (diagF2FailTuple F i).mulVecLin) := by
              let g : LinearMap.ker f →ₗ[F] LinearMap.ker (diagF2FailTuple F i).mulVecLin :=
                { toFun := fun x => ⟨x.1.1, by
                    rw [LinearMap.mem_ker]
                    exact LinearMap.mem_ker.mp x.2⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              exact LinearMap.finrank_le_finrank_of_injective (f := g) fun a b hab => by
                have h1 : a.1.1 = b.1.1 :=
                  congrArg (fun z : LinearMap.ker (diagF2FailTuple F i).mulVecLin => z.1) hab
                exact Subtype.ext (Subtype.ext h1)
            have h1 := hker_le1 i
            have hdom : Module.finrank F V = 2 := hV2
            rw [hrange, hdom] at hrn
            omega
          have himg_eq1 : Module.finrank F (imageSubspace (diagF2FailTuple F) V) = 1 :=
            le_antisymm himg_le1 ((hdim_map_ge1 0).trans (Submodule.finrank_mono
              (le_iSup (fun j => Submodule.map (diagF2FailTuple F j).mulVecLin V) 0)))
          have heq0 : Submodule.map (diagF2FailTuple F 0).mulVecLin V =
              imageSubspace (diagF2FailTuple F) V :=
            Submodule.eq_of_le_of_finrank_eq
              (le_iSup (fun j => Submodule.map (diagF2FailTuple F j).mulVecLin V) 0)
              (by have := hdim_sub 0; have := hdim_map_ge1 0; omega)
          have heq1 : Submodule.map (diagF2FailTuple F 1).mulVecLin V =
              imageSubspace (diagF2FailTuple F) V :=
            Submodule.eq_of_le_of_finrank_eq
              (le_iSup (fun j => Submodule.map (diagF2FailTuple F j).mulVecLin V) 1)
              (by have := hdim_sub 1; have := hdim_map_ge1 1; omega)
          have hV_e2 : V ≤ Submodule.span F ({![0, 0, 1]} : Set (Fin 3 → F)) := by
            intro v hv
            have hm0 : (diagF2FailTuple F 0).mulVec v ∈ Submodule.map (diagF2FailTuple F 1).mulVecLin V := by
              rw [heq1, ← heq0]
              exact ⟨v, hv, rfl⟩
            obtain ⟨u0, _, hu0⟩ := hm0
            have hu0_0 := congrFun hu0 0
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagF2FailTuple] at hu0_0
            have hm1 : (diagF2FailTuple F 1).mulVec v ∈ Submodule.map (diagF2FailTuple F 0).mulVecLin V := by
              rw [heq0, ← heq1]
              exact ⟨v, hv, rfl⟩
            obtain ⟨u1, _, hu1⟩ := hm1
            have hu1_1 := congrFun hu1 1
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, diagF2FailTuple] at hu1_1
            rw [Submodule.mem_span_singleton]
            refine ⟨v 2, ?_⟩
            ext t; fin_cases t
            · simp [← hu0_0]
            · simp [← hu1_1]
            · simp
          have hle_1 : Module.finrank F V ≤ 1 :=
            le_trans (Submodule.finrank_mono hV_e2)
              ((finrank_span_le_card ({![0, 0, 1]} : Set (Fin 3 → F))).trans_eq (by simp))
          omega
  · intro c
    have hm : c 0 • diagF2FailTuple (ZMod 2) 0 + c 1 • diagF2FailTuple (ZMod 2) 1 =
        !![c 0, 0, 0; 0, c 1, 0; 0, 0, c 0 + c 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagF2FailTuple]
    rw [hm, Matrix.det_fin_three]
    have hzero : ∀ a b : ZMod 2, a * b * (a + b) = 0 := by decide
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero, zero_mul, add_zero]
    exact hzero (c 0) (c 1)

/-! ## Section 4: `GMOW '19` Numeric-to-Symbolic `k > 2` Tensor Flattening Barrier -/

/-- A linear order-`k` tensor flattening map from `d`-tensors `TensorSpace F d n` to
`k`-tensors `TensorSpace F k m` (`GMOW '19`, extending `EGOW` `k = 2` matrix measures). -/
abbrev KTensorFlattening (F : Type*) [CommSemiring F] (d n k m : Nat) : Type _ :=
  TensorSpace F d n →ₗ[F] TensorSpace F k m

/-- Uniform numeric `k`-tensor rank bound on all rank-1 `d`-tensors:
`∀ v : Fin d → Fin n → F, tensorRank_k(Φ (v_0 ⊗ … ⊗ v_{d-1})) ≤ r`. -/
def IsNumericBoundedKTensorRank {F : Type*} [CommSemiring F] {d n k m : Nat}
    (Φ : KTensorFlattening F d n k m) (r : Nat) : Prop :=
  ∀ v : Fin d → (Fin n → F), HasTensorRankAtMost (Φ (rankOneTensor v)) r

/-- Canonical multilinear exponent vector `(i, idx i) ↦ 1` on `Fin d × Fin n`. -/
noncomputable def expOfTuple {d n : Nat} (idx : Fin d → Fin n) : (Fin d × Fin n) →₀ Nat :=
  ∑ i : Fin d, Finsupp.single (i, idx i) 1

/-- Restricted multilinear exponent vector supported on `T ⊆ Finset.univ`. -/
noncomputable def expSubset {d n : Nat} (idx : Fin d → Fin n) (T : Finset (Fin d)) :
    (Fin d × Fin n) →₀ Nat :=
  ∑ i ∈ T, Finsupp.single (i, idx i) 1

/-- `expSubset idx Finset.univ` coincides with `expOfTuple idx`. -/
theorem expSubset_univ {d n : Nat} (idx : Fin d → Fin n) :
    expSubset idx Finset.univ = expOfTuple idx :=
  rfl

/-- Explicit entry formula for `expSubset idx T`. -/
theorem expSubset_apply {d n : Nat} (idx : Fin d → Fin n) (T : Finset (Fin d)) (p : Fin d × Fin n) :
    expSubset idx T p = if p.1 ∈ T ∧ p.2 = idx p.1 then 1 else 0 := by
  classical
  simp only [expSubset, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  by_cases h1 : p.1 ∈ T
  · by_cases h2 : p.2 = idx p.1
    · rw [Finset.sum_eq_single p.1]
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hx : (p.1, idx p.1) = p := Prod.ext rfl h2.symm
        simp [hx]
      · intro i _ hne
        have : (i, idx i) ≠ p := fun h => hne (congrArg Prod.fst h)
        simp [this]
      · intro hn; exact absurd h1 hn
    · simp only [h1, h2, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => by
        have : (i, idx i) ≠ p := by
          intro h
          have hp1 : i = p.1 := congrArg Prod.fst h
          have hp2 : idx i = p.2 := congrArg Prod.snd h
          exact h2 (hp1 ▸ hp2.symm)
        simp [this]
  · simp only [h1, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by
      have : (i, idx i) ≠ p := fun h => h1 (congrArg Prod.fst h ▸ hi)
      simp [this]

/-- Injectivity of `expOfTuple` on `(Fin d → Fin n)`. -/
theorem expOfTuple_injective {d n : Nat} :
    Function.Injective (expOfTuple (d := d) (n := n)) := by
  intro idx1 idx2 heq
  funext i
  have h := DFunLike.congr_fun heq (i, idx1 i)
  change expSubset idx1 Finset.univ (i, idx1 i) = expSubset idx2 Finset.univ (i, idx1 i) at h
  rw [expSubset_apply, expSubset_apply] at h
  simp only [Finset.mem_univ, true_and, ↓reduceIte] at h
  by_cases h2 : idx1 i = idx2 i
  · exact h2
  · simp [h2] at h

/-- Symbolic polynomial representation of `Φ (rankOneTensor v)` at output entry `α : Fin k → Fin m`
as a multilinear polynomial in `MvPolynomial (Fin d × Fin n) F`. -/
noncomputable def flatteningEntryPoly {F : Type*} [CommSemiring F] {d n k m : Nat}
    (Φ : KTensorFlattening F d n k m) (α : Fin k → Fin m) :
    MvPolynomial (Fin d × Fin n) F :=
  ∑ idx : Fin d → Fin n,
    MvPolynomial.monomial (expOfTuple idx) (Φ (basisTensor idx) α)

/-- Evaluating `flatteningEntryPoly Φ α` at `Function.uncurry v` equals `Φ (rankOneTensor v) α`. -/
theorem eval_flatteningEntryPoly {F : Type*} [CommSemiring F] {d n k m : Nat}
    (Φ : KTensorFlattening F d n k m) (α : Fin k → Fin m) (v : Fin d → (Fin n → F)) :
    MvPolynomial.eval (Function.uncurry v) (flatteningEntryPoly Φ α) =
      Φ (rankOneTensor v) α := by
  classical
  have hrank1 : rankOneTensor v = ∑ idx : Fin d → Fin n,
      (∏ i : Fin d, v i (idx i)) • basisTensor (F := F) idx := by
    conv_lhs => rw [eq_sum_basisTensor (rankOneTensor v)]
    rfl
  rw [hrank1, map_sum]
  simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    flatteningEntryPoly, map_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hpow : (expOfTuple idx).prod (fun p e => (Function.uncurry v p) ^ e) =
      ∏ i : Fin d, v i (idx i) := by
    have hsup : (expOfTuple idx).support = Finset.univ.image (fun i => (i, idx i)) := by
      ext p
      simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
      change expSubset idx Finset.univ p ≠ 0 ↔ _
      rw [expSubset_apply]
      constructor
      · intro h
        by_cases h2 : p.2 = idx p.1
        · exact ⟨p.1, Prod.ext rfl h2.symm⟩
        · simp [h2] at h
      · rintro ⟨i, rfl⟩
        simp
    rw [Finsupp.prod, hsup, Finset.prod_image]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : expOfTuple idx (i, idx i) = 1 := by
        change expSubset idx Finset.univ (i, idx i) = 1
        rw [expSubset_apply]; simp
      simp [h1]
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  rw [hpow, mul_comm]

/-- A **symbolic polynomial `k`-tensor decomposition** of rank `R` for `Φ`:
polynomial factors `P : Fin R → Fin k → Fin m → MvPolynomial (Fin d × Fin n) F` reproducing
`flatteningEntryPoly Φ α` identically in `MvPolynomial (Fin d × Fin n) F` for every `α`. -/
def HasSymbolicPolyDecomp {F : Type*} [CommSemiring F] {d n k m : Nat}
    (Φ : KTensorFlattening F d n k m) (R : Nat) : Prop :=
  ∃ P : Fin R → Fin k → Fin m → MvPolynomial (Fin d × Fin n) F,
    ∀ α : Fin k → Fin m,
      flatteningEntryPoly Φ α = ∑ t : Fin R, ∏ a : Fin k, P t a (α a)

private theorem exists_finset_card_of_infinite (F : Type*) [Infinite F] [DecidableEq F] :
    ∀ k : Nat, ∃ S : Finset F, S.card = k
  | 0 => ⟨∅, rfl⟩
  | k + 1 => by
      obtain ⟨S, hS⟩ := exists_finset_card_of_infinite F k
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
      exact ⟨insert x S, by rw [Finset.card_insert_of_notMem hx, hS]⟩

/-- Over any `[Infinite F]`, a pointwise symbolic polynomial decomposition `∀ v α, ...` lifts
unconditionally to an exact `MvPolynomial` identity `HasSymbolicPolyDecomp Φ R` (`GMOW '19`). -/
theorem gmow_eval_to_poly_of_infinite {F : Type*} [Field F] [Infinite F] {d n k m R : Nat}
    (Φ : KTensorFlattening F d n k m)
    (P : Fin R → Fin k → Fin m → MvPolynomial (Fin d × Fin n) F)
    (heval : ∀ (v : Fin d → (Fin n → F)) (α : Fin k → Fin m),
      Φ (rankOneTensor v) α =
        ∑ t : Fin R, ∏ a : Fin k, MvPolynomial.eval (Function.uncurry v) (P t a (α a))) :
    HasSymbolicPolyDecomp Φ R := by
  classical
  refine ⟨P, fun α => ?_⟩
  let diff : MvPolynomial (Fin d × Fin n) F :=
    flatteningEntryPoly Φ α - ∑ t : Fin R, ∏ a : Fin k, P t a (α a)
  suffices hzero : diff = 0 from sub_eq_zero.mp hzero
  let eVar : (Fin d × Fin n) ≃ Fin (d * n) := finProdFinEquiv
  let diff' : MvPolynomial (Fin (d * n)) F := MvPolynomial.rename eVar diff
  have hzero' : diff' = 0 := by
    let N := (Finset.univ : Finset (Fin (d * n))).sup (fun w => diff'.degreeOf w) + 1
    obtain ⟨S, hScard⟩ := exists_finset_card_of_infinite F N
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; omega)
    apply mvPoly_eq_zero_of_eval_zero_grid diff' S hSne
    · intro w
      rw [hScard]
      exact Nat.lt_succ_of_le
        (Finset.le_sup (f := fun u => MvPolynomial.degreeOf u diff') (Finset.mem_univ w))
    · intro w _
      let v : Fin d → (Fin n → F) := fun i j => w (eVar (i, j))
      have hfn : (fun x => w (eVar x)) = Function.uncurry v := by
        ext ⟨i, j⟩; rfl
      have hren : MvPolynomial.eval w diff' = MvPolynomial.eval (Function.uncurry v) diff := by
        simp [diff', MvPolynomial.eval_rename, Function.comp_def, hfn]
      rw [hren]
      simp only [diff, map_sub, eval_flatteningEntryPoly, map_sum, map_prod]
      exact sub_eq_zero.mpr (heval v α)
  have hinj : Function.Injective (MvPolynomial.rename (R := F) eVar) :=
    MvPolynomial.rename_injective eVar eVar.injective
  exact hinj (by simpa [diff'] using hzero')

private theorem expSubset_add_sdiff {d n : Nat} (idx : Fin d → Fin n)
    {T U : Finset (Fin d)} (hUT : U ⊆ T) :
    expSubset idx U + expSubset idx (T \ U) = expSubset idx T := by
  ext p
  simp only [Finsupp.add_apply, expSubset_apply]
  by_cases hT : p.1 ∈ T <;> by_cases hU : p.1 ∈ U <;> by_cases hp : p.2 = idx p.1
  · simp [hT, hU, hp]
  · simp [hT, hU, hp]
  · simp [hT, hU, hp]
  · simp [hT, hU, hp]
  · exact absurd (hUT hU) hT
  · exact absurd (hUT hU) hT
  · simp [hT, hU, hp]
  · simp [hT, hU, hp]

private theorem coeff_expSubset_mul {F : Type*} [CommSemiring F] {d n : Nat}
    (idx : Fin d → Fin n) (T : Finset (Fin d)) (A B : MvPolynomial (Fin d × Fin n) F) :
    (A * B).coeff (expSubset idx T) =
      ∑ U ∈ T.powerset,
        A.coeff (expSubset idx U) * B.coeff (expSubset idx (T \ U)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  let f : Finset (Fin d) → ((Fin d × Fin n) →₀ Nat) × ((Fin d × Fin n) →₀ Nat) :=
    fun U => (expSubset idx U, expSubset idx (T \ U))
  have hf_inj : Set.InjOn f (T.powerset : Set (Finset (Fin d))) := by
    intro U1 hU1 U2 hU2 heq
    have h1 : expSubset idx U1 = expSubset idx U2 := congrArg Prod.fst heq
    ext i
    have hi := DFunLike.congr_fun h1 (i, idx i)
    rw [expSubset_apply, expSubset_apply] at hi
    by_cases ha : i ∈ U1 <;> by_cases hb : i ∈ U2
    · exact iff_of_true ha hb
    · simp [ha, hb] at hi
    · simp [ha, hb] at hi
    · exact iff_of_false ha hb
  have himg : T.powerset.image f = Finset.antidiagonal (expSubset idx T) := by
    ext ⟨m1, m2⟩
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_antidiagonal, f, Prod.mk.injEq]
    constructor
    · rintro ⟨U, hUT, rfl, rfl⟩
      exact expSubset_add_sdiff idx hUT
    · intro hsum
      let U := T.filter fun i => m1 (i, idx i) = 1
      have hUT : U ⊆ T := Finset.filter_subset _ _
      refine ⟨U, hUT, ?_, ?_⟩
      · ext p
        have hp := DFunLike.congr_fun hsum p
        simp only [Finsupp.add_apply, expSubset_apply] at hp
        rw [expSubset_apply]
        by_cases h1 : p.1 ∈ T
        · by_cases h2 : p.2 = idx p.1
          · have hsum1 : m1 p + m2 p = 1 := by simpa [h1, h2] using hp
            have hle1 : m1 p ≤ 1 := by omega
            have hm1_cases : m1 p = 0 ∨ m1 p = 1 := by omega
            have hp_eq : p = (p.1, idx p.1) := Prod.ext rfl h2
            rcases hm1_cases with h0 | h1v
            · have hnot : ¬ (p.1 ∈ U ∧ p.2 = idx p.1) := by
                intro ⟨hu, _⟩
                have := (Finset.mem_filter.mp hu).2
                rw [← hp_eq, h0] at this
                exact absurd this (by decide)
              simp [hnot, h0]
            · have hin : p.1 ∈ U := Finset.mem_filter.mpr ⟨h1, by rw [← hp_eq]; exact h1v⟩
              simp [hin, h2, h1v]
          · have hp0 : m1 p + m2 p = 0 := by simpa [h1, h2] using hp
            have hm0 : m1 p = 0 := by omega
            simp [h2, hm0]
        · have hp0 : m1 p + m2 p = 0 := by simpa [h1] using hp
          have hm0 : m1 p = 0 := by omega
          have hnot : p.1 ∉ U := fun hu => h1 (hUT hu)
          simp [hnot, hm0]
      · ext p
        have hp := DFunLike.congr_fun hsum p
        simp only [Finsupp.add_apply, expSubset_apply] at hp
        rw [expSubset_apply]
        by_cases h1 : p.1 ∈ T
        · by_cases h2 : p.2 = idx p.1
          · have hsum1 : m1 p + m2 p = 1 := by simpa [h1, h2] using hp
            have hp_eq : p = (p.1, idx p.1) := Prod.ext rfl h2
            have hm1_cases : m1 p = 0 ∨ m1 p = 1 := by omega
            rcases hm1_cases with h0 | h1v
            · have hnot : p.1 ∉ U := by
                intro hu
                have := (Finset.mem_filter.mp hu).2
                rw [← hp_eq, h0] at this
                exact absurd this (by decide)
              have hin : p.1 ∈ T \ U := Finset.mem_sdiff.mpr ⟨h1, hnot⟩
              simp [hin, h2]
              omega
            · have hin : p.1 ∈ U := Finset.mem_filter.mpr ⟨h1, by rw [← hp_eq]; exact h1v⟩
              have hnot : p.1 ∉ T \ U := fun h => (Finset.mem_sdiff.mp h).2 hin
              simp [hnot]
              omega
          · have hp0 : m1 p + m2 p = 0 := by simpa [h1, h2] using hp
            have hm0 : m2 p = 0 := by omega
            simp [h2, hm0]
        · have hp0 : m1 p + m2 p = 0 := by simpa [h1] using hp
          have hm0 : m2 p = 0 := by omega
          have hnot : p.1 ∉ T \ U := fun h => h1 (Finset.mem_sdiff.mp h).1
          simp [hnot, hm0]
  rw [← himg, Finset.sum_image hf_inj]

private theorem coeff_expSubset_prod {F : Type*} [CommSemiring F] {d n : Nat}
    (idx : Fin d → Fin n) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (T : Finset (Fin d)) (Q : ι → MvPolynomial (Fin d × Fin n) F) :
    (∏ a ∈ s, Q a).coeff (expSubset idx T) =
      ∑ π ∈ (T.pi fun _ => s),
        ∏ a ∈ s, (Q a).coeff (expSubset idx (T.filter fun i => ∃ hi : i ∈ T, π i hi = a)) := by
  classical
  induction s using Finset.induction generalizing T with
  | empty =>
      simp only [Finset.prod_empty, MvPolynomial.coeff_one]
      by_cases hT : T = ∅
      · subst hT
        have h0 : expSubset idx (∅ : Finset (Fin d)) = 0 := by
          simp [expSubset]
        rw [h0]
        simp only [↓reduceIte]
        have hpi_sing : ((∅ : Finset (Fin d)).pi fun _ => (∅ : Finset ι)) =
            {Finset.Pi.empty (fun _ => ι)} := by
          ext g
          simp only [Finset.mem_pi, Finset.notMem_empty, false_implies, implies_true,
            Finset.mem_singleton, true_iff]
          funext i hi
          exact absurd hi (Finset.notMem_empty i)
        rw [hpi_sing, Finset.sum_singleton]
      · have hne : expSubset idx T ≠ 0 := by
          obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
          intro h0
          have h := DFunLike.congr_fun h0 (i0, idx i0)
          rw [expSubset_apply] at h
          simp [hi0] at h
        have hpi : (T.pi fun _ => (∅ : Finset ι)) = ∅ := by
          ext g
          obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
          simp only [Finset.mem_pi, Finset.notMem_empty, imp_false, iff_false, not_forall]
          exact ⟨i0, not_not.mpr hi0⟩
        have hne_sym : (0 : (Fin d × Fin n) →₀ Nat) ≠ expSubset idx T := hne.symm
        simp only [hne_sym, ↓reduceIte, hpi, Finset.sum_empty]
  | @insert a₀ s' ha₀ ih =>
      rw [Finset.prod_insert ha₀, coeff_expSubset_mul idx T]
      simp_rw [ih, Finset.mul_sum]
      let fwd : ∀ U ∈ T.powerset, (∀ i ∈ T \ U, ι) → (∀ i ∈ T, ι) := fun U _ π' i hi =>
        if hiU : i ∈ U then a₀ else π' i (Finset.mem_sdiff.mpr ⟨hi, hiU⟩)
      rw [Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun x hx => fwd x.1 (Finset.mem_sigma.mp hx).1 x.2)
        (fun π hπ => ⟨T.filter (fun i => ∃ hi : i ∈ T, π i hi = a₀),
          fun i hi => π i (Finset.mem_sdiff.mp hi).1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨U, π'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi] at hx ⊢
        intro i hi
        dsimp only [fwd]
        split_ifs with hiU
        · exact Finset.mem_insert_self a₀ s'
        · exact Finset.mem_insert_of_mem (hx.2 i (Finset.mem_sdiff.mpr ⟨hi, hiU⟩))
      · intro π hπ
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi, Finset.mem_filter,
          Finset.mem_sdiff] at hπ ⊢
        refine ⟨Finset.filter_subset _ _, fun i ⟨hiT, hne⟩ => ?_⟩
        have hmem := hπ i hiT
        rcases Finset.mem_insert.mp hmem with ha | hs
        · exact absurd ⟨hiT, hiT, ha⟩ hne
        · exact hs
      · rintro ⟨U, π'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi] at hx
        have hU : T.filter (fun i => ∃ hi : i ∈ T, fwd U (Finset.mem_powerset.mpr hx.1) π' i hi = a₀) = U := by
          ext i
          simp only [Finset.mem_filter, fwd]
          constructor
          · rintro ⟨hiT, _, hval⟩
            by_cases hiU : i ∈ U
            · exact hiU
            · simp [hiU] at hval
              exact absurd hval (fun h => ha₀ (h ▸ hx.2 i (Finset.mem_sdiff.mpr ⟨hiT, hiU⟩)))
          · intro hiU
            refine ⟨hx.1 hiU, hx.1 hiU, by simp [hiU]⟩
        refine Sigma.ext hU (Function.hfunext rfl fun i j hij => ?_)
        cases hij
        have hdom : (i ∈ T \ T.filter (fun i => ∃ hi : i ∈ T,
            fwd U (Finset.mem_powerset.mpr hx.1) π' i hi = a₀)) = (i ∈ T \ U) := by
          rw [hU]
        refine Function.hfunext hdom fun hi1 hi2 _ => heq_of_eq ?_
        have hiU : i ∉ U := (Finset.mem_sdiff.mp hi2).2
        simp [fwd, hiU]
      · intro π hπ
        ext i hi
        dsimp only [fwd]
        split_ifs with hif
        · exact ((Finset.mem_filter.mp hif).2.choose_spec).symm
        · rfl
      · rintro ⟨U, π'⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi] at hx
        rw [Finset.prod_insert ha₀]
        congr 1
        · congr 2
          ext i
          simp only [Finset.mem_filter, fwd]
          constructor
          · intro hiU; exact ⟨hx.1 hiU, hx.1 hiU, by simp [hiU]⟩
          · rintro ⟨hiT, _, heq⟩
            by_cases hiU : i ∈ U
            · exact hiU
            · simp only [hiU, ↓reduceDIte] at heq
              exact absurd (heq ▸ hx.2 i (Finset.mem_sdiff.mpr ⟨hiT, hiU⟩)) ha₀
        · refine Finset.prod_congr rfl fun a ha => ?_
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_sdiff, fwd]
          constructor
          · rintro ⟨⟨hiT, hiU⟩, _, heq⟩
            exact ⟨hiT, hiT, by simp [hiU, heq]⟩
          · rintro ⟨hiT, _, heq⟩
            by_cases hiU : i ∈ U
            · simp only [hiU, ↓reduceDIte] at heq
              exact absurd (heq ▸ ha) ha₀
            · simp only [hiU, ↓reduceDIte] at heq
              exact ⟨⟨hiT, hiU⟩, ⟨hiT, hiU⟩, heq⟩

/-- Ceiling integer division `⌈a / b⌉` (`(a + b - 1) / b`). -/
def ceilDivNat (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- `ceilDivNat 0 b = 0` for any `b`. -/
@[simp]
theorem ceilDivNat_zero_left {b : Nat} : ceilDivNat 0 b = 0 := by
  cases b with
  | zero => simp [ceilDivNat]
  | succ b' =>
      simp only [ceilDivNat, zero_add, Nat.add_sub_cancel]
      exact Nat.div_eq_of_lt (Nat.lt_succ_self b')

/-- Exact characterization `ceilDivNat a b ≤ c ↔ a ≤ b * c` for `0 < b`. -/
theorem ceilDivNat_le_iff_le_mul {a b c : Nat} (hb : 0 < b) :
    ceilDivNat a b ≤ c ↔ a ≤ b * c := by
  cases a with
  | zero => simp [ceilDivNat_zero_left]
  | succ a' =>
      have hadd : a' + 1 + b - 1 = a' + b := by omega
      simp only [ceilDivNat, hadd]
      rw [Nat.div_le_iff_le_mul_add_pred hb, mul_comm]
      omega

/-- **`GMOW '19` Symbolic `k`-Tensor Rank Ceiling (`gmow_symbolic_poly_decomp_rank_ceiling`):**
Over **every field `F`**, if a linear `k`-tensor flattening `Φ : TensorSpace F d n →ₗ[F] TensorSpace F k m`
(`1 ≤ k`) possesses a symbolic polynomial decomposition of rank `R` on rank-1 `d`-tensors
(`HasSymbolicPolyDecomp Φ R`), then for **every** `d`-tensor `T : TensorSpace F d n`,
`HasTensorRankAtMost (Φ T) (R * k ^ d * n ^ (d - ceilDivNat d k))`. -/
theorem gmow_symbolic_poly_decomp_rank_ceiling {F : Type*} [Field F] {d n k m R : Nat}
    (hk : 1 ≤ k) (Φ : KTensorFlattening F d n k m) (hdec : HasSymbolicPolyDecomp Φ R)
    (T : TensorSpace F d n) :
    HasTensorRankAtMost (Φ T) (R * k ^ d * n ^ (d - ceilDivNat d k)) := by
  classical
  obtain ⟨P, hP⟩ := hdec
  have hT_exp : T = ∑ idx : Fin d → Fin n, T idx • basisTensor (F := F) idx :=
    eq_sum_basisTensor T
  have hPhi_coeff : ∀ α : Fin k → Fin m,
      Φ T α = ∑ idx : Fin d → Fin n, T idx *
        ∑ t : Fin R, ∑ π : Fin d → Fin k,
          ∏ a : Fin k, (P t a (α a)).coeff (expSubset idx (Finset.univ.filter fun i => π i = a)) := by
    intro α
    conv_lhs => rw [hT_exp, map_sum]
    simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    congr 1
    have hcoeff_lhs : (flatteningEntryPoly Φ α).coeff (expOfTuple idx) =
        Φ (basisTensor idx) α := by
      simp only [flatteningEntryPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro idx' _ hne
        have : expOfTuple idx' ≠ expOfTuple idx := fun h => hne (expOfTuple_injective h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ idx) hmem
    rw [← hcoeff_lhs, hP α, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod := coeff_expSubset_prod idx (Finset.univ : Finset (Fin k))
      (Finset.univ : Finset (Fin d)) (fun a => P t a (α a))
    rw [expSubset_univ] at hprod
    rw [hprod]
    let ePi : (Fin d → Fin k) ≃ ↥((Finset.univ : Finset (Fin d)).pi fun _ =>
        (Finset.univ : Finset (Fin k))) :=
      { toFun := fun π => ⟨fun i _ => π i, Finset.mem_pi.mpr fun _ _ => Finset.mem_univ _⟩
        invFun := fun g i => g.1 i (Finset.mem_univ i)
        left_inv := fun _ => rfl
        right_inv := fun g => Subtype.ext rfl }
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin d)).pi fun _ =>
        (Finset.univ : Finset (Fin k)))]
    rw [← Equiv.sum_comp ePi]
    refine Finset.sum_congr rfl fun π _ => ?_
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 2
    ext i
    simp [ePi]
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hd0 : d = 0
    · subst hd0
      let idx0 : Fin 0 → Fin 0 := Fin.elim0
      have hPhi0 : ∀ α, Φ T α = T idx0 * ∑ t : Fin R, ∑ π : Fin 0 → Fin k,
          ∏ a : Fin k, (P t a (α a)).coeff 0 := by
        intro α
        rw [hPhi_coeff α, Finset.sum_eq_single idx0]
        · congr 1
        · intro idx _ hne; exact absurd (Subsingleton.elim idx idx0) hne
        · intro h; exact absurd (Finset.mem_univ idx0) h
      have heq_len : R * k ^ 0 * 0 ^ (0 - ceilDivNat 0 k) = R := by simp [ceilDivNat_zero_left]
      let vs : Fin (R * k ^ 0 * 0 ^ (0 - ceilDivNat 0 k)) → Fin k → (Fin m → F) := fun s a j =>
        let t : Fin R := ⟨s.val, by omega⟩
        if a = ⟨0, hk⟩ then T idx0 * (P t a j).coeff 0
        else (P t a j).coeff 0
      refine ⟨vs, ?_⟩
      funext α
      rw [hPhi0 α, Finset.sum_apply]
      let eR : Fin R ≃ Fin (R * k ^ 0 * 0 ^ (0 - ceilDivNat 0 k)) := finCongr heq_len.symm
      rw [← Equiv.sum_comp eR.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum_pi : (∑ π : Fin 0 → Fin k,
          ∏ a : Fin k, (P (eR.symm i) a (α a)).coeff 0) =
          ∏ a : Fin k, (P (eR.symm i) a (α a)).coeff 0 := by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro π _ hne; exact absurd (Subsingleton.elim π Fin.elim0) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_pi]
      have h0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      simp only [rankOneTensor]
      rw [← Finset.mul_prod_erase Finset.univ _ h0, ← Finset.mul_prod_erase Finset.univ _ h0]
      simp only [vs, ↓reduceIte]
      have hsub_t : (⟨i.val, by omega⟩ : Fin R) = eR.symm i := Fin.ext rfl
      rw [hsub_t, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun a ha => ?_
      have hne0 : a ≠ ⟨0, hk⟩ := (Finset.mem_erase.mp ha).1
      simp [hne0]
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hemp : IsEmpty (Fin d → Fin 0) := ⟨fun f => Fin.elim0 (f ⟨0, hd_pos⟩)⟩
      have hT0 : T = 0 := funext fun idx => (hemp.false idx).elim
      have hPhi0 : Φ T = 0 := by rw [hT0, map_zero]
      refine ⟨fun _ _ _ => 0, ?_⟩
      rw [hPhi0]
      funext α
      simp only [Finset.sum_apply, rankOneTensor, Pi.zero_apply]
      symm
      exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hk_pos : 0 < k := hk
  let bestMode : (Fin d → Fin k) → Fin k := fun π =>
    Classical.choose (Finset.exists_max_image Finset.univ
      (fun a : Fin k => (Finset.univ.filter fun i : Fin d => π i = a).card)
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩)
  have hbest_spec : ∀ π : Fin d → Fin k, ∀ a : Fin k,
      (Finset.univ.filter fun i : Fin d => π i = a).card ≤
        (Finset.univ.filter fun i : Fin d => π i = bestMode π).card :=
    fun π a => (Classical.choose_spec (Finset.exists_max_image Finset.univ
      (fun a : Fin k => (Finset.univ.filter fun i : Fin d => π i = a).card)
      ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩)).2 a (Finset.mem_univ a)
  have hbest_ceil : ∀ π : Fin d → Fin k,
      ceilDivNat d k ≤ (Finset.univ.filter fun i : Fin d => π i = bestMode π).card := by
    intro π
    let cmax := (Finset.univ.filter fun i : Fin d => π i = bestMode π).card
    have hsum_d : ∑ a : Fin k, (Finset.univ.filter fun i : Fin d => π i = a).card = d := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
        (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
        (fun i _ => Finset.mem_univ (π i))
      simpa using hpart.symm
    have hle_prod : d ≤ k * cmax := by
      calc d = ∑ a : Fin k, (Finset.univ.filter fun i : Fin d => π i = a).card := hsum_d.symm
        _ ≤ ∑ _a : Fin k, cmax := Finset.sum_le_sum fun a _ => hbest_spec π a
        _ = k * cmax := by simp [cmax]
    exact (ceilDivNat_le_iff_le_mul hk_pos).mpr hle_prod
  let restSet : (Fin d → Fin k) → Finset (Fin d) := fun π =>
    Finset.univ.filter fun i : Fin d => π i ≠ bestMode π
  have hrest_card : ∀ π : Fin d → Fin k,
      (restSet π).card ≤ d - ceilDivNat d k := by
    intro π
    let S := Finset.univ.filter fun i : Fin d => π i = bestMode π
    have hdisj : S ∪ restSet π = Finset.univ := by
      ext i; simp [S, restSet]; exact eq_or_ne (π i) (bestMode π)
    have hsum : (Finset.univ.filter fun i : Fin d => π i = bestMode π).card +
        (restSet π).card = d := by
      have hu : S.card + (restSet π).card = d := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 => h2 h1),
          hdisj, Finset.card_univ, Fintype.card_fin]
      exact hu
    have hceil := hbest_ceil π
    omega
  let mergeIdx : ∀ (π : Fin d → Fin k), (↥(restSet π) → Fin n) →
      (↥(Finset.univ.filter fun i : Fin d => π i = bestMode π) → Fin n) →
      (Fin d → Fin n) := fun π τ σ i =>
    if hi : π i ≠ bestMode π then τ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    else σ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_not.mp hi⟩⟩
  let splitEquiv (π : Fin d → Fin k) :
      (Fin d → Fin n) ≃
        (↥(restSet π) → Fin n) ×
          (↥(Finset.univ.filter fun i : Fin d => π i = bestMode π) → Fin n) :=
    { toFun := fun idx => (fun i => idx i.1, fun i => idx i.1)
      invFun := fun p => mergeIdx π p.1 p.2
      left_inv := fun idx => by
        funext i; dsimp only [mergeIdx]; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · have hi : π i.1 ≠ bestMode π := (Finset.mem_filter.mp i.2).2
          simp [mergeIdx, hi]
        · dsimp only [mergeIdx]
          split_ifs with hne
          · exact absurd (Finset.mem_filter.mp i.2).2 hne
          · rfl }
  let padIdx : ∀ (π : Fin d → Fin k), (↥(restSet π) → Fin n) → (Fin d → Fin n) := fun π τ i =>
    if hi : π i ≠ bestMode π then τ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    else ⟨0, hn_pos⟩
  have hexp_rest : ∀ (π : Fin d → Fin k) (τ : ↥(restSet π) → Fin n)
      (σ : ↥(Finset.univ.filter fun i : Fin d => π i = bestMode π) → Fin n)
      {a : Fin k} (ha : a ≠ bestMode π),
      expSubset (mergeIdx π τ σ) (Finset.univ.filter fun i => π i = a) =
        expSubset (padIdx π τ) (Finset.univ.filter fun i => π i = a) := by
    intro π τ σ a ha
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi : π i = a := (Finset.mem_filter.mp hi).2
    have hne : π i ≠ bestMode π := hpi ▸ ha
    simp [mergeIdx, padIdx, hne]
  let vecFactor : (t : Fin R) → (π : Fin d → Fin k) → (↥(restSet π) → Fin n) →
      Fin k → (Fin m → F) := fun t π τ a j =>
    if _ha : a = bestMode π then
      ∑ σ : (↥(Finset.univ.filter fun i : Fin d => π i = bestMode π) → Fin n),
        T (mergeIdx π τ σ) *
          (P t a j).coeff (expSubset (mergeIdx π τ σ)
            (Finset.univ.filter fun i => π i = bestMode π))
    else
      (P t a j).coeff (expSubset (padIdx π τ) (Finset.univ.filter fun i => π i = a))
  let TotalIdx := Σ (p : Fin R × (Fin d → Fin k)), (↥(restSet p.2) → Fin n)
  have hcard_total : Fintype.card TotalIdx ≤ R * k ^ d * n ^ (d - ceilDivNat d k) := by
    rw [Fintype.card_sigma]
    calc ∑ p : Fin R × (Fin d → Fin k), Fintype.card (↥(restSet p.2) → Fin n)
        = ∑ p : Fin R × (Fin d → Fin k), n ^ (restSet p.2).card := by
          refine Finset.sum_congr rfl fun p _ => by simp
      _ ≤ ∑ _p : Fin R × (Fin d → Fin k), n ^ (d - ceilDivNat d k) :=
          Finset.sum_le_sum fun p _ => Nat.pow_le_pow_right hn_pos (hrest_card p.2)
      _ = Fintype.card (Fin R × (Fin d → Fin k)) * n ^ (d - ceilDivNat d k) := by simp
      _ = R * k ^ d * n ^ (d - ceilDivNat d k) := by
          simp [Fintype.card_prod, Fintype.card_fin]
  let eTotal := Fintype.equivFin TotalIdx
  let vs : Fin (R * k ^ d * n ^ (d - ceilDivNat d k)) → Fin k → (Fin m → F) := fun s =>
    if hs : s.val < Fintype.card TotalIdx then
      let q := eTotal.symm ⟨s.val, hs⟩
      vecFactor q.1.1 q.1.2 q.2
    else fun _ _ => 0
  refine ⟨vs, ?_⟩
  funext α
  rw [Finset.sum_apply]
  have hsum_pad : ∑ s : Fin (R * k ^ d * n ^ (d - ceilDivNat d k)), rankOneTensor (vs s) α =
      ∑ q : TotalIdx, rankOneTensor (vecFactor q.1.1 q.1.2 q.2) α := by
    let Ssub : Finset (Fin (R * k ^ d * n ^ (d - ceilDivNat d k))) :=
      Finset.univ.filter fun s => s.val < Fintype.card TotalIdx
    have hsub_eq : ∑ s : Fin (R * k ^ d * n ^ (d - ceilDivNat d k)), rankOneTensor (vs s) α =
        ∑ s ∈ Ssub, rankOneTensor (vs s) α := by
      let pSub : Fin (R * k ^ d * n ^ (d - ceilDivNat d k)) → Prop :=
        fun s => s.val < Fintype.card TotalIdx
      rw [← Finset.sum_subset (Finset.filter_subset pSub Finset.univ)]
      intro s _ hs_not
      have hge : ¬ s.val < Fintype.card TotalIdx := fun h =>
        hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      simp only [vs, hge, ↓reduceDIte, rankOneTensor]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl
    rw [hsub_eq]
    symm
    refine Finset.sum_bij'
      (fun q _ => ⟨(eTotal q).val, lt_of_lt_of_le (eTotal q).isLt hcard_total⟩)
      (fun s hs => eTotal.symm ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eTotal q).isLt⟩
    · intro s _; exact Finset.mem_univ _
    · intro q _; simp
    · intro s _; simp
    · intro q _
      have hs : (eTotal q).val < Fintype.card TotalIdx := (eTotal q).isLt
      have hq_any : ∀ h : (eTotal q).val < Fintype.card TotalIdx,
          eTotal.symm ⟨(eTotal q).val, h⟩ = q := fun h => by
        have he : (⟨(eTotal q).val, h⟩ : Fin (Fintype.card TotalIdx)) = eTotal q := Fin.ext rfl
        rw [he, Equiv.symm_apply_apply]
      have hvs : vs ⟨(eTotal q).val, lt_of_lt_of_le (eTotal q).isLt hcard_total⟩ =
          vecFactor q.1.1 q.1.2 q.2 := by
        simp only [vs, hs, ↓reduceDIte]
        exact congrArg (fun x : TotalIdx => vecFactor x.1.1 x.1.2 x.2) (hq_any hs)
      rw [hvs]
  rw [hsum_pad, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [hPhi_coeff α]
  calc ∑ idx : Fin d → Fin n, T idx * ∑ t : Fin R, ∑ π : Fin d → Fin k,
          ∏ a : Fin k, (P t a (α a)).coeff (expSubset idx (Finset.univ.filter fun i => π i = a))
      = ∑ t : Fin R, ∑ π : Fin d → Fin k, ∑ idx : Fin d → Fin n, T idx *
          ∏ a : Fin k, (P t a (α a)).coeff (expSubset idx (Finset.univ.filter fun i => π i = a)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ t : Fin R, ∑ π : Fin d → Fin k, ∑ τ : (↥(restSet π) → Fin n),
          rankOneTensor (vecFactor t π τ) α := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ => ?_
          rw [← Equiv.sum_comp (splitEquiv π).symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hprod_pull : ∀ σ : ↥(Finset.univ.filter fun i : Fin d => π i = bestMode π) → Fin n,
              T ((splitEquiv π).symm (τ, σ)) * ∏ a : Fin k,
                (P t a (α a)).coeff (expSubset ((splitEquiv π).symm (τ, σ))
                  (Finset.univ.filter fun i => π i = a)) =
              (T (mergeIdx π τ σ) * (P t (bestMode π) (α (bestMode π))).coeff
                  (expSubset (mergeIdx π τ σ) (Finset.univ.filter fun i => π i = bestMode π))) *
                ∏ a ∈ Finset.univ.erase (bestMode π),
                  (P t a (α a)).coeff (expSubset (padIdx π τ)
                    (Finset.univ.filter fun i => π i = a)) := by
            intro σ
            have hsp : (splitEquiv π).symm (τ, σ) = mergeIdx π τ σ := rfl
            have hb_mem : bestMode π ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
            rw [hsp, ← Finset.mul_prod_erase Finset.univ _ hb_mem]
            have hrest : ∏ a ∈ Finset.univ.erase (bestMode π),
                (P t a (α a)).coeff (expSubset (mergeIdx π τ σ)
                  (Finset.univ.filter fun i => π i = a)) =
                ∏ a ∈ Finset.univ.erase (bestMode π),
                  (P t a (α a)).coeff (expSubset (padIdx π τ)
                    (Finset.univ.filter fun i => π i = a)) := by
              refine Finset.prod_congr rfl fun a ha => ?_
              rw [hexp_rest π τ σ (Finset.mem_erase.mp ha).1]
            rw [hrest, mul_assoc]
          simp_rw [hprod_pull, ← Finset.sum_mul]
          have hb_mem : bestMode π ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
          symm
          calc rankOneTensor (vecFactor t π τ) α
              = vecFactor t π τ (bestMode π) (α (bestMode π)) *
                  ∏ a ∈ Finset.univ.erase (bestMode π), vecFactor t π τ a (α a) :=
                (Finset.mul_prod_erase Finset.univ (fun a => vecFactor t π τ a (α a)) hb_mem).symm
            _ = _ := by
                congr 1
                · simp [vecFactor]
                · refine Finset.prod_congr rfl fun a ha => ?_
                  simp [vecFactor, (Finset.mem_erase.mp ha).1]

/-- **`GMOW '19` Numeric-to-Symbolic Rank Transfer Interface (`GMOWNumericToSymbolicTransfer`):**
Over an algebraically closed field of characteristic `0` (`[Field F] [CharZero F] [IsAlgClosed F]`),
packages the `GMOW '19` (*FOCS '19*, `doi:10.1109/FOCS.2019.00054`) numeric-to-symbolic transfer:
any linear `k`-tensor flattening `Φ` whose numeric `k`-tensor rank on all rank-1 `d`-tensors is
uniformly bounded by `r` has a symbolic polynomial decomposition of bounded rank
`symBound(r, d, k)` independent of `n`. -/
structure GMOWNumericToSymbolicTransfer (F : Type*) [Field F] [CharZero F] [IsAlgClosed F]
    (d k r : Nat) where
  -- Symbolic decomposition rank ceiling `R = symBound` produced by numeric-to-symbolic transfer.
  symBound : Nat
  -- Every linear `k`-tensor flattening bounded by `r` on rank-1 `d`-tensors has a rank-`symBound`
  -- symbolic polynomial decomposition.
  transfer : ∀ {n m : Nat} (Φ : KTensorFlattening F d n k m),
    IsNumericBoundedKTensorRank Φ r → HasSymbolicPolyDecomp Φ symBound

/-- **`GMOW '19` General `k`-Tensor Barrier (`gmow_kTensor_barrier_of_transfer`):**
Under `[CharZero F] [IsAlgClosed F]` and a numeric-to-symbolic transfer `tr`, every linear
`k`-tensor flattening (`1 ≤ k < d`) bounded by `r` on rank-1 `d`-tensors has global `k`-tensor rank
at most `tr.symBound * k^d * n ^ (d - ceilDivNat d k)` across all `d`-tensors, whereas generic
`d`-tensors have `d`-tensor rank strictly exceeding any bound `R` with `d * R * n < n ^ d`. -/
theorem gmow_kTensor_barrier_of_transfer {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {d k r n m R_gen : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hgen : d * R_gen * n < n ^ d)
    (tr : GMOWNumericToSymbolicTransfer F d k r)
    (Φ : KTensorFlattening F d n k m) (hnum : IsNumericBoundedKTensorRank Φ r) :
    (∀ T : TensorSpace F d n,
      HasTensorRankAtMost (Φ T) (tr.symBound * k ^ d * n ^ (d - ceilDivNat d k))) ∧
    (∃ T_hard : TensorSpace F d n, ¬ HasTensorRankAtMost T_hard R_gen) := by
  refine ⟨fun T => gmow_symbolic_poly_decomp_rank_ceiling hk Φ (tr.transfer Φ hnum) T, ?_⟩
  exact generic_dtensor_rank_lower_bound F hn hgen

/-- **`GMOW '19` Concrete `k = 3, d = 4` Separation (`O(n²)` vs. `Ω(n³)`):**
Specializing `k = 3` (`3`-tensor flattenings) and `d = 4` (`4`-tensors) gives `4 - ceilDivNat 4 3 = 2`,
capping every `3`-tensor flattening at `O(n²)` while generic `4`-tensors require `Ω(n³)`. -/
theorem gmow_k3_d4_barrier {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {r n m R_gen : Nat} (hn : 1 ≤ n) (hgen : 4 * R_gen * n < n ^ 4)
    (tr : GMOWNumericToSymbolicTransfer F 4 3 r)
    (Φ : KTensorFlattening F 4 n 3 m) (hnum : IsNumericBoundedKTensorRank Φ r) :
    (∀ T : TensorSpace F 4 n,
      HasTensorRankAtMost (Φ T) (tr.symBound * 81 * n ^ 2)) ∧
    (∃ T_hard : TensorSpace F 4 n, ¬ HasTensorRankAtMost T_hard R_gen) := by
  have hceil : 4 - ceilDivNat 4 3 = 2 := by decide
  have hpow : 3 ^ 4 = 81 := by decide
  have hmain := gmow_kTensor_barrier_of_transfer (by decide : 1 ≤ 3) hn hgen tr Φ hnum
  rwa [hceil, hpow] at hmain

/-- **Sharpness Guard (`gmow_posChar_eval_vs_poly_trap`):**
Over any prime finite field `ZMod p` (`[Fact p.Prime]`), the nonzero polynomial `X^p - X`
vanishes pointwise on all of `ZMod p` (blocking naive finite-field numeric-to-symbolic transfer),
whereas over any `[Infinite F]` (such as `[CharZero F]`) polynomial vanishing on all inputs is
equivalent to zero in `MvPolynomial`. -/
theorem gmow_posChar_eval_vs_poly_trap (p : Nat) [Fact p.Prime] :
    (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) ≠ 0 ∧
    (∀ x : ZMod p, (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).eval x = 0) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  refine ⟨?_, fun x => ?_⟩
  · intro h0
    have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff p) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_X_of_ne_one (by omega : p ≠ 1), sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  · simp [ZMod.pow_card]

end PNP.GeneralizedWongCommEdmondsAndGMOWCore
