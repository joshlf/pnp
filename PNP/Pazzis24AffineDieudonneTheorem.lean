/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Pazzis24SchurAndRangeCore
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Affine Rectangular Dieudonné Theorem over Arbitrary Fields (Pazzis 2025, Theorem 2.1)

This module proves the affine rectangular generalization of Dieudonné's theorem on spaces of bounded
rank matrices over an arbitrary field `F`, following Clément de Seguins Pazzis,
*"A connection between Schur and Dieudonné's theorems on spaces of bounded rank matrices"*,
*Linear Algebra Appl.* (2025), `doi:10.1016/j.laa.2025.05.001`, `arXiv:2409.19631`:

1. **GL Basis-Change Helpers, Block Projections, and Upper Bound (`Theorem 2.1(a)`, Section 1):**
   - `affineDieudonne_dim_le`: For EVERY field `F`, `1 ≤ n ≤ p`, and every affine subspace
     `S ⊆ M_{n,p}(F)` containing no rank-`n` matrix (`RankLe S (n - 1)`), `S.dim ≤ (n - 1) * p`.
     Includes the explicit `n = 1` base case (`RankLe S 0 → S.dim = 0`) and handles affine shifts
     directly via `extraction_lemma` on `S`.
   - `slice_dim_eq_cases` and `colEval_rank_cases`: At equality `S.dim = (n - 1) * p`, every nonzero
     `y ∈ F^n` has `dim(sliceAt S.dir y) ∈ {0, p - 1, p}`, and by trace-duality Eq. `(1)`, every
     column-evaluation operator `colEval S.dir y` has rank in `{0, 1, p}`.
2. **Algebraically Closed Warm-Up & `|F| > n` Descent (`Sections 3.3–3.4`, Section 2):**
   - `affineDieudonne_classification_isAlgClosed`: Complete proof for `[IsAlgClosed F]`, using
     Schur's theorem directly for `p = 2` and spectral hyperplane extraction + Schur Cases `(A)` and
     `(B)` for `p ≥ 3` (using strict inequality `1 + (n - 1) + (n - 2)(p - 1) < (n - 1) p`).
   - `affineDieudonne_classification_hasAtLeastCard_succ`: Reduction from `|F| ≥ n + 1` to
     `AlgebraicClosure F` via coordinate-wise minor vanishing and homogeneous-system rank descent.
3. **Full Arbitrary-Field Classification (`Theorem 2.1`, `Theorem 1.1`, Section 3):**
   - `affineDieudonne_classification`: Over ANY field `F` (arbitrary characteristic and cardinality,
     including `GF(2)` and `GF(3)`), every `S ⊆ M_{n,p}(F)` (`1 ≤ n ≤ p`, `RankLe S (n - 1)`,
     `S.dim = (n - 1) * p`) satisfies one of:
     (i) all `M ∈ S` share a nonzero left annihilator (`∃ y ≠ 0, Mᵀ *ᵥ y = 0`),
     (ii) `n = p` and all `M ∈ S` share a nonzero right annihilator (`∃ x ≠ 0, M *ᵥ x = 0`), or
     (iii) `n = p = 2`, `|F| = 2`, and `S` is not a linear subspace (`¬ S.mem 0`).
   - `dieudonne_square_classification` (`Theorem 1.1` for `n = p`) and
     `linearDieudonne_classification` (linear safety eliminating `(iii)` even over `GF(2)`).
4. **Sharpness & Exceptional Witnesses (Section 4):**
   - `sporadic_witness_gf2`: Explicit `GF(2)` `2 × 2` affine subspace `{!![a, b; 0, 1 - a]}`
     realizing `(iii)` with `1 ∈ S.dir` and neither left nor right common annihilator.
   - `strict_bound_p_ge_three_iff`: Exact arithmetic separation between `p ≥ 3` and `p = 2`.
-/

namespace PNP.Pazzis24AffineDieudonneTheorem

open scoped BigOperators Matrix
open PNP.Rubei24InlineLowerRankCore
open PNP.Rubei24AffineRankRangeTheorem
open PNP.LandsbergExactMatMulRankCore
open PNP.LQ17MatrixSpaceWongCore
open PNP.Pazzis24SchurAndRangeCore

/-! ## Section 1: GL Basis-Change Helpers, Block Projections, and `dim S ≤ (n - 1) * p` -/

private theorem exists_gl_mulVec_eq_single {F : Type*} [Field F] {m : Nat}
    {v : Fin m → F} (hv : v ≠ 0) (i₀ : Fin m) :
    ∃ Q : Matrix (Fin m) (Fin m) F, Q.det ≠ 0 ∧ Q.mulVec (Pi.single i₀ 1) = v := by
  obtain ⟨k, hk⟩ : ∃ k : Fin m, v k ≠ 0 := Function.ne_iff.mp hv
  let B : Matrix (Fin m) (Fin m) F :=
    Matrix.of fun r c => if c = k then v r else if r = c then 1 else 0
  have hB_ker : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hwk : w k = 0 := by
      have hk0 := congrFun hw k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        Pi.zero_apply] at hk0
      rw [Finset.sum_eq_single k] at hk0
      · simp only [↓reduceIte] at hk0
        exact (mul_eq_zero.mp hk0).resolve_left hk
      · intro c _ hc
        simp [hc, hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext r
    by_cases hrk : r = k
    · rw [hrk, hwk]; rfl
    · have hr0 := congrFun hw r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        Pi.zero_apply] at hr0
      rw [Finset.sum_eq_single r] at hr0
      · simp only [hrk, ↓reduceIte, one_mul] at hr0
        exact hr0
      · intro c _ hc
        by_cases hck : c = k
        · subst hck; simp [hwk]
        · simp [hck, hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  let σ : Equiv.Perm (Fin m) := Equiv.swap i₀ k
  let Q : Matrix (Fin m) (Fin m) F := B.submatrix id σ
  have hQ_ker : LinearMap.ker Q.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    let w' : Fin m → F := fun c => w (σ.symm c)
    have hBw' : B.mulVec w' = 0 := by
      ext r
      have hr := congrFun hw r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply,
        id_eq, Pi.zero_apply] at hr ⊢
      rw [← Equiv.sum_comp σ]
      refine Eq.trans ?_ hr
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [w']
    have hw'0 : w' = 0 := by
      have hmem : w' ∈ LinearMap.ker B.mulVecLin := hBw'
      rwa [hB_ker, Submodule.mem_bot] at hmem
    ext c
    simpa [w'] using congrFun hw'0 (σ c)
  have hQ_det : Q.det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hmem : w ∈ LinearMap.ker Q.mulVecLin := hw0
    rw [hQ_ker, Submodule.mem_bot] at hmem
    exact hw_ne hmem
  refine ⟨Q, hQ_det, ?_⟩
  ext r
  simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single i₀]
  · simp [B, σ]
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det_nonsing_inv_ne_zero {F : Type*} [Field F] {m : Nat}
    {Q : Matrix (Fin m) (Fin m) F} (hQ : Q.det ≠ 0) :
    Q⁻¹.det ≠ 0 := by
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hPQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hunit
  have hdet := congrArg Matrix.det hPQ
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

private theorem exists_gl_mulVec_single_eq {F : Type*} [Field F] {m : Nat}
    {v : Fin m → F} (hv : v ≠ 0) (i₀ : Fin m) :
    ∃ P : Matrix (Fin m) (Fin m) F, P.det ≠ 0 ∧ P.mulVec v = Pi.single i₀ 1 := by
  obtain ⟨Q, hQ, hQv⟩ := exists_gl_mulVec_eq_single hv i₀
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  refine ⟨Q⁻¹, det_nonsing_inv_ne_zero hQ, ?_⟩
  rw [← hQv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hunit, Matrix.one_mulVec]

private theorem exists_gl_cols_orth_at_nonzero {F : Type*} [Field F] {m : Nat}
    {z : Fin m → F} (hz : z ≠ 0) (i₀ : Fin m) :
    ∃ Q : Matrix (Fin m) (Fin m) F, Q.det ≠ 0 ∧ Qᵀ.mulVec z = Pi.single i₀ 1 := by
  obtain ⟨P, hP, hPz⟩ := exists_gl_mulVec_single_eq hz i₀
  refine ⟨Pᵀ, by simpa [Matrix.det_transpose] using hP, by simpa using hPz⟩

private theorem sliceAt_mapLR_left {F : Type*} [Field F] {n p : Nat}
    (S : AffMatSubspace F n p) {P : Matrix (Fin n) (Fin n) F} (hP : P.det ≠ 0)
    (y : Fin n → F) :
    sliceAt (S.mapLR hP (by simp : (1 : Matrix (Fin p) (Fin p) F).det ≠ 0)).dir
      (P.mulVec y) = sliceAt S.dir y := by
  ext φ
  simp only [mem_sliceAt_iff, AffMatSubspace.mapLR, Submodule.mem_map, LinearEquiv.coe_coe]
  have hI : (1 : Matrix (Fin p) (Fin p) F).det ≠ 0 := by simp
  have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  constructor
  · rintro ⟨X, hX, hEq⟩
    have h1 := congrArg (fun M => P⁻¹ * M) hEq
    change P⁻¹ * (P * X * (1 : Matrix (Fin p) (Fin p) F)) =
      P⁻¹ * Matrix.vecMulVec (P.mulVec y) φ at h1
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul,
      mul_vecMulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hunitP,
      Matrix.one_mulVec] at h1
    rwa [← h1]
  · intro hmem
    refine ⟨Matrix.vecMulVec y φ, hmem, ?_⟩
    change P * Matrix.vecMulVec y φ * (1 : Matrix (Fin p) (Fin p) F) =
      Matrix.vecMulVec (P.mulVec y) φ
    rw [Matrix.mul_one, mul_vecMulVec]

private theorem exists_gl_pair_vecMulVec_last {F : Type*} [Field F] {n p : Nat}
    {y : Fin n → F} (hy : y ≠ 0) {φ : Fin p → F} (hφ : φ ≠ 0)
    (i₀ : Fin n) (j₀ : Fin p) :
    ∃ (P : Matrix (Fin n) (Fin n) F) (Q : Matrix (Fin p) (Fin p) F),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ P.mulVec y = Pi.single i₀ 1 ∧ Qᵀ.mulVec φ = Pi.single j₀ 1 := by
  obtain ⟨P, hP, hPy⟩ := exists_gl_mulVec_single_eq hy i₀
  obtain ⟨Q, hQ, hQφ⟩ := exists_gl_cols_orth_at_nonzero hφ j₀
  exact ⟨P, Q, hP, hQ, hPy, hQφ⟩

private theorem dotProduct_eq_zero_of_forall_dotProduct {F : Type*} [Field F] {p : Nat}
    {w : Fin p → F} (h : ∀ v : Fin p → F, v ⬝ᵥ w = 0) : w = 0 := by
  ext j
  have hj := h (Pi.single j 1)
  simpa using hj

private theorem matrix_eq_zero_of_forall_mulVec {F : Type*} [Field F] {m n : Nat}
    {A : Matrix (Fin m) (Fin n) F} (h : ∀ x : Fin n → F, A.mulVec x = 0) : A = 0 := by
  ext i j
  have hj := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hj

private def topLeftLinear (F : Type*) [Field F] {n p : Nat} (hn : 0 < n) (hp : 0 < p) :
    Matrix (Fin n) (Fin p) F →ₗ[F] Matrix (Fin (n - 1)) (Fin (p - 1)) F where
  toFun A := topLeftBlock hn hp A
  map_add' A B := by ext i j; simp [topLeftBlock]
  map_smul' c A := by ext i j; simp [topLeftBlock]

private def topRowsLinear (F : Type*) [Field F] {n p : Nat} (_hn : 0 < n) :
    Matrix (Fin n) (Fin p) F →ₗ[F] Matrix (Fin (n - 1)) (Fin p) F where
  toFun A := Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp

private def lastRowLinear (F : Type*) [Field F] {n p : Nat} (hn : 0 < n) :
    Matrix (Fin n) (Fin p) F →ₗ[F] (Fin p → F) where
  toFun A j := A ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lastColTopLinear (F : Type*) [Field F] {n p : Nat} (_hn : 0 < n) (hp : 0 < p) :
    Matrix (Fin n) (Fin p) F →ₗ[F] (Fin (n - 1) → F) where
  toFun A i :=
    A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def padZeroColLastLinear (F : Type*) [Field F] {m p : Nat} (_hp : 0 < p) :
    Matrix (Fin m) (Fin (p - 1)) F →ₗ[F] Matrix (Fin m) (Fin p) F where
  toFun C := Matrix.of fun i j =>
    if hj : j.val < p - 1 then C i ⟨j.val, hj⟩ else 0
  map_add' C₁ C₂ := by
    ext i j; by_cases hj : j.val < p - 1 <;> simp [hj]
  map_smul' a C := by
    ext i j; by_cases hj : j.val < p - 1 <;> simp [hj]

private def dropLastColLinear (F : Type*) [Field F] {m p : Nat} :
    Matrix (Fin m) (Fin p) F →ₗ[F] Matrix (Fin m) (Fin (p - 1)) F where
  toFun N := Matrix.of fun i j => N i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

private def fullRankRectMatrix (F : Type*) [Field F] (n p : Nat) :
    Matrix (Fin n) (Fin p) F :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

private theorem fullRankRectMatrix_rank {F : Type*} [Field F] {n p : Nat} (hnp : n ≤ p) :
    (fullRankRectMatrix F n p).rank = n := by
  apply le_antisymm (matrix_rank_le_rows _)
  let colIdx : Fin n → Fin p := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hnp⟩
  apply rank_ge_of_invertible_submatrix id colIdx
  have hId : (fullRankRectMatrix F n p).submatrix id colIdx = 1 := by
    ext i j
    simp [fullRankRectMatrix, colIdx, Matrix.one_apply, Fin.ext_iff]
  rw [hId, Matrix.det_one]
  exact one_ne_zero

private theorem sum_fin_split_last {R : Type*} [AddCommMonoid R] {n : Nat}
    (hn : 0 < n) (f : Fin n → R) :
    ∑ i : Fin n, f i =
      (∑ i : Fin (n - 1), f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) +
        f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem rank_smul_ne_zero {F : Type*} [Field F] {n p : Nat}
    {c : F} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin p) F) :
    (c • M).rank = M.rank := by
  have heq : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨c • x, by rw [Matrix.mulVec_smul]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  exact congrArg (fun S : Submodule F (Fin n → F) => Module.finrank F S) heq

private theorem exists_sliceAt_ne_top {F : Type*} [Field F] {n p : Nat}
    (hn : 0 < n) (hnp : n ≤ p) {S : AffMatSubspace F n p} (hle : RankLe S (n - 1)) :
    ∃ y : Fin n → F, y ≠ 0 ∧ sliceAt S.dir y ≠ ⊤ := by
  by_contra hnone
  push Not at hnone
  have hAllVec : ∀ (y : Fin n → F) (φ : Fin p → F), Matrix.vecMulVec y φ ∈ S.dir := by
    intro y φ
    by_cases hy : y = 0
    · subst hy; simp
    · have htop := hnone y hy
      rw [← mem_sliceAt_iff, htop]
      trivial
  have hdir_top : S.dir = ⊤ := by
    rw [eq_top_iff]
    intro A _
    have hA : A = ∑ i : Fin n, ∑ j : Fin p,
        A i j • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Pi.single_apply]
      rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      S.dir.smul_mem _ (hAllVec _ _)
  let B := fullRankRectMatrix F n p
  have hBmem : S.mem B := by
    rw [AffMatSubspace.mem, hdir_top]
    trivial
  have hBrk : B.rank = n := fullRankRectMatrix_rank hnp
  have hBle := hle B hBmem
  omega

/-- **Affine Rectangular Dieudonné Upper Bound (`Theorem 2.1(a)`, Arbitrary Field `F`):**
Over EVERY field `F` (arbitrary characteristic and cardinality), for `1 ≤ n ≤ p`, any affine
subspace `S ⊆ M_{n,p}(F)` containing no rank-`n` matrix satisfies `S.dim ≤ (n - 1) * p`. -/
theorem affineDieudonne_dim_le {F : Type*} [Field F] :
    ∀ {n : Nat}, 1 ≤ n → ∀ {p : Nat}, n ≤ p → ∀ {S : AffMatSubspace F n p},
      RankLe S (n - 1) → S.dim ≤ (n - 1) * p := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    cases n with
    | zero =>
      intro _ p _ S hle
      have hbot : S.dir = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X hX
        have hB : S.base.rank = 0 := Nat.eq_zero_of_le_zero (hle S.base S.base_mem)
        have hBX : (S.base + X).rank = 0 := Nat.eq_zero_of_le_zero (hle (S.base + X) (S.add_mem hX))
        rw [Pazzis24SchurAndRangeCore.rank_eq_zero_iff] at hB hBX
        simpa [hB] using hBX
      simp [AffMatSubspace.dim, hbot]
    | succ m =>
      intro _ p hmp S hle
      let n' := m + 2
      have hn'_pos : 0 < n' := by omega
      have hm1_le : 1 ≤ m + 1 := by omega
      have hm1_p1 : m + 1 ≤ p - 1 := by omega
      have hp_pos : 0 < p := by omega
      obtain ⟨y, hy, hy_ne_top⟩ := exists_sliceAt_ne_top hn'_pos hmp hle
      by_cases hbot : sliceAt S.dir y = ⊥
      · let nLast : Fin n' := ⟨n' - 1, Nat.sub_lt hn'_pos Nat.zero_lt_one⟩
        obtain ⟨P, hP, hPy⟩ := exists_gl_mulVec_single_eq hy nLast
        have hI : (1 : Matrix (Fin p) (Fin p) F).det ≠ 0 := by simp
        let S' := S.mapLR hP hI
        have hslice' : sliceAt S'.dir (Pi.single nLast 1) = ⊥ := by
          rw [← hPy, sliceAt_mapLR_left S hP y, hbot]
        let fTop := topRowsLinear F hn'_pos (p := p)
        have hker : LinearMap.ker (fTop.domRestrict S'.dir) = ⊥ := by
          rw [LinearMap.ker_eq_bot']
          intro ⟨D, hD⟩ hD0
          have htop0 : ∀ i : Fin (n' - 1), ∀ j : Fin p,
              D ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n' 1)⟩ j = 0 := by
            intro i j
            have := congrFun (congrFun hD0 i) j
            simpa [fTop, topRowsLinear] using this
          have hD_outer : D = Matrix.vecMulVec (Pi.single nLast 1) (fun j => D nLast j) := by
            ext i j
            by_cases hi : i.val < n' - 1
            · have hi_ne : i ≠ nLast := fun h => by
                have hv := congrArg Fin.val h; dsimp [nLast] at hv; omega
              simp [Matrix.vecMulVec_apply, hi_ne, htop0 ⟨i.val, hi⟩ j]
            · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
              rw [hi_eq]; simp [Matrix.vecMulVec_apply]
          have hmem : (fun j => D nLast j) ∈ sliceAt S'.dir (Pi.single nLast 1) := by
            rw [mem_sliceAt_iff, ← hD_outer]; exact hD
          rw [hslice', Submodule.mem_bot] at hmem
          have hD0' : D = 0 := by
            rw [hD_outer, hmem]
            ext i j; simp [Matrix.vecMulVec_apply]
          exact Subtype.ext hD0'
        have hinj : Function.Injective (fTop.domRestrict S'.dir) :=
          LinearMap.ker_eq_bot.mp hker
        have hle_dim : Module.finrank F S'.dir ≤ Module.finrank F (Matrix (Fin (n' - 1)) (Fin p) F) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        have hS'_dim : Module.finrank F S'.dir = S'.dim := rfl
        dsimp only [S'] at hS'_dim
        rw [S.dim_mapLR hP hI] at hS'_dim
        rw [hS'_dim] at hle_dim
        dsimp only [n'] at hle_dim
        simpa [AffMatSubspace.dim, Module.finrank_matrix, Fintype.card_fin] using hle_dim
      · have hne0 : ∃ φ : Fin p → F, φ ≠ 0 ∧ φ ∈ sliceAt S.dir y := by
          by_contra hno
          push Not at hno
          apply hbot
          rw [Submodule.eq_bot_iff]
          exact fun φ hφ => by_contra fun hne => hno φ hne hφ
        obtain ⟨φ, hφ_ne, hφ_mem⟩ := hne0
        let nLast : Fin n' := ⟨n' - 1, Nat.sub_lt hn'_pos Nat.zero_lt_one⟩
        let pLast : Fin p := ⟨p - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩
        obtain ⟨P, Q, hP, hQ, hPy, hQφ⟩ := exists_gl_pair_vecMulVec_last hy hφ_ne nLast pLast
        let S' := S.mapLR hP hQ
        have hE_dir : Matrix.single nLast pLast (1 : F) ∈ S'.dir := by
          have hvec : Matrix.vecMulVec y φ ∈ S.dir := hφ_mem
          have hmap : P * Matrix.vecMulVec y φ * Q ∈ S'.dir := ⟨_, hvec, rfl⟩
          have hEq : P * Matrix.vecMulVec y φ * Q = Matrix.single nLast pLast (1 : F) := by
            rw [mul_vecMulVec, vecMulVec_mul, hPy, hQφ]
            ext i j
            simp only [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
            by_cases hi : nLast = i <;> by_cases hj : pLast = j
            · subst hi; subst hj; simp
            · subst hi; simp [hj, Ne.symm hj]
            · subst hj; simp [hi, Ne.symm hi]
            · simp [hi, hj, Ne.symm hi, Ne.symm hj]
          rwa [← hEq]
        have hle' : RankLe S' (n' - 1) := S.rankLe_mapLR hP hQ hle
        let gK := topLeftLinear F hn'_pos hp_pos
        let SK : AffMatSubspace F (m + 1) (p - 1) :=
          ⟨gK S'.base, S'.dir.map gK⟩
        have hSK_le : RankLe SK ((m + 1) - 1) := by
          intro K hK
          obtain ⟨D, hD, hDeq⟩ := hK
          have hM_mem : S'.mem (S'.base + D) := S'.add_mem hD
          have hME_mem : S'.mem ((S'.base + D) + Matrix.single nLast pLast 1) := by
            have hadd : (S'.base + D) + Matrix.single nLast pLast (1 : F) =
                S'.base + (D + Matrix.single nLast pLast 1) := add_assoc _ _ _
            rw [hadd]
            exact S'.add_mem (S'.dir.add_mem hD hE_dir)
          have hA : (S'.base + D).rank < n' := by have := hle' _ hM_mem; omega
          have hAE : ((S'.base + D) + Matrix.single nLast pLast 1).rank < n' := by
            have := hle' _ hME_mem; omega
          have hExt := extraction_lemma hn'_pos hmp (S'.base + D) hA hAE
          have hK_eq : K = gK (S'.base + D) := by
            rw [map_add, hDeq]; abel
          rw [hK_eq]
          change (topLeftBlock hn'_pos hp_pos (S'.base + D)).rank ≤ m
          omega
        have hSK_dim : SK.dim ≤ ((m + 1) - 1) * (p - 1) := ih hm1_le hm1_p1 hSK_le
        let gC := lastColTopLinear F hn'_pos hp_pos
        let Ψ : Matrix (Fin n') (Fin p) F →ₗ[F]
            (Matrix (Fin (m + 1)) (Fin (p - 1)) F × (Fin (m + 1) → F)) :=
          gK.prod gC
        have hΨ_ran : Module.finrank F (LinearMap.range (Ψ.domRestrict S'.dir)) ≤
            SK.dim + (m + 1) := by
          have hsub : LinearMap.range (Ψ.domRestrict S'.dir) ≤ SK.dir.prod ⊤ := by
            rintro ⟨K, c⟩ ⟨⟨D, hD⟩, hEq⟩
            simp only [LinearMap.domRestrict_apply, Ψ, LinearMap.prod_apply] at hEq
            have hKeq := congrArg Prod.fst hEq
            exact ⟨⟨D, hD, hKeq⟩, trivial⟩
          let eProd : ↥(SK.dir.prod (⊤ : Submodule F (Fin (m + 1) → F))) ≃ₗ[F]
              (SK.dir × (Fin (m + 1) → F)) :=
            { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
              invFun := fun p => ⟨(p.1.1, p.2), p.1.2, trivial⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => Prod.ext (Subtype.ext rfl) (by simp) }
          have hle1 := Submodule.finrank_mono hsub
          rw [eProd.finrank_eq, Module.finrank_prod] at hle1
          simpa [SK, AffMatSubspace.dim, Module.finrank_pi, Fintype.card_fin] using hle1
        have hslice'_ne : sliceAt S'.dir (Pi.single nLast 1) ≠ ⊤ := by
          intro htop
          apply hy_ne_top
          rw [eq_top_iff]
          intro φ' _
          rw [mem_sliceAt_iff]
          have hmem' : Matrix.vecMulVec (Pi.single nLast 1) (Qᵀ.mulVec φ') ∈ S'.dir := by
            rw [← mem_sliceAt_iff, htop]; trivial
          obtain ⟨X, hX, hXeq⟩ := hmem'
          have hX_vec : P * X * Q = Matrix.vecMulVec (Pi.single nLast 1) (Qᵀ.mulVec φ') := hXeq
          have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
          have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
          have hX_orig : X = P⁻¹ * Matrix.vecMulVec (Pi.single nLast 1) (Qᵀ.mulVec φ') * Q⁻¹ := by
            have h1 := congrArg (fun M => P⁻¹ * M * Q⁻¹) hX_vec
            have h1' : P⁻¹ * (P * X * Q) * Q⁻¹ = X := by
              calc P⁻¹ * (P * X * Q) * Q⁻¹
                  = (P⁻¹ * P) * X * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
                _ = X := by
                  rw [Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul,
                    Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
            exact h1'.symm.trans h1
          have hclean : P⁻¹ * Matrix.vecMulVec (Pi.single nLast 1) (Qᵀ.mulVec φ') * Q⁻¹ =
              Matrix.vecMulVec y φ' := by
            rw [mul_vecMulVec, vecMulVec_mul]
            have hPy' : P⁻¹.mulVec (Pi.single nLast 1) = y := by
              rw [← hPy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hunitP, Matrix.one_mulVec]
            have hQφ' : (Q⁻¹)ᵀ.mulVec (Qᵀ.mulVec φ') = φ' := by
              rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q hunitQ,
                Matrix.transpose_one, Matrix.one_mulVec]
            rw [hPy', hQφ']
          rwa [hX_orig, hclean] at hX
        let kerMap : LinearMap.ker (Ψ.domRestrict S'.dir) →ₗ[F]
            sliceAt S'.dir (Pi.single nLast 1) :=
          { toFun := fun ⟨⟨D, hD⟩, hker⟩ => ⟨fun j => D nLast j, by
              have hΨ0 : Ψ D = 0 := by simpa [Ψ] using hker
              have hK0 : gK D = 0 := congrArg Prod.fst hΨ0
              have hC0 : gC D = 0 := congrArg Prod.snd hΨ0
              have hD_vec : D = Matrix.vecMulVec (Pi.single nLast 1) (fun j => D nLast j) := by
                ext i j
                by_cases hi : i.val < n' - 1
                · have hi_ne : i ≠ nLast := fun h => by
                    have hv := congrArg Fin.val h; dsimp [nLast] at hv; omega
                  simp only [Matrix.vecMulVec_apply, Pi.single_apply, hi_ne, ↓reduceIte, zero_mul]
                  by_cases hj : j.val < p - 1
                  · have := congrFun (congrFun hK0 ⟨i.val, hi⟩) ⟨j.val, hj⟩
                    simpa [gK, topLeftLinear, topLeftBlock] using this
                  · have hj_eq : j = pLast := Fin.ext (by
                      dsimp [pLast]; have := j.isLt; omega)
                    have hc0 := congrFun hC0 ⟨i.val, hi⟩
                    simp only [gC, lastColTopLinear, LinearMap.coe_mk, Pi.zero_apply] at hc0
                    rw [hj_eq]; exact hc0
                · have hi_eq : i = nLast := Fin.ext (by
                    dsimp [nLast]; have := i.isLt; omega)
                  rw [hi_eq]; simp [Matrix.vecMulVec_apply]
              rw [mem_sliceAt_iff, ← hD_vec]; exact hD⟩
            map_add' _ _ := rfl
            map_smul' _ _ := rfl }
        have hker_inj : Function.Injective kerMap := by
          rintro ⟨⟨D₁, hD₁⟩, hk₁⟩ ⟨⟨D₂, hD₂⟩, hk₂⟩ hEq
          have hrow : (fun j => D₁ nLast j) = (fun j => D₂ nLast j) := congrArg Subtype.val hEq
          have hΨ1 : Ψ D₁ = 0 := by simpa [Ψ] using hk₁
          have hΨ2 : Ψ D₂ = 0 := by simpa [Ψ] using hk₂
          apply Subtype.ext; apply Subtype.ext
          ext i j
          by_cases hi : i.val < n' - 1
          · by_cases hj : j.val < p - 1
            · have h1 := congrFun (congrFun (congrArg Prod.fst hΨ1) ⟨i.val, hi⟩) ⟨j.val, hj⟩
              have h2 := congrFun (congrFun (congrArg Prod.fst hΨ2) ⟨i.val, hi⟩) ⟨j.val, hj⟩
              simp only [Ψ, LinearMap.prod_apply, gK, topLeftLinear, topLeftBlock,
                LinearMap.coe_mk] at h1 h2
              exact h1.trans h2.symm
            · have hj_eq : j = pLast := Fin.ext (by dsimp [pLast]; have := j.isLt; omega)
              have h1 := congrFun (congrArg Prod.snd hΨ1) ⟨i.val, hi⟩
              have h2 := congrFun (congrArg Prod.snd hΨ2) ⟨i.val, hi⟩
              rw [hj_eq]
              simp only [Ψ, LinearMap.prod_apply, gC, lastColTopLinear, LinearMap.coe_mk] at h1 h2
              exact h1.trans h2.symm
          · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
            rw [hi_eq]; exact congrFun hrow j
        have hker_le : Module.finrank F (LinearMap.ker (Ψ.domRestrict S'.dir)) ≤
            Module.finrank F (sliceAt S'.dir (Pi.single nLast 1)) :=
          LinearMap.finrank_le_finrank_of_injective hker_inj
        have hslice'_lt : Module.finrank F (sliceAt S'.dir (Pi.single nLast 1)) < p := by
          have hle_p := Submodule.finrank_le (sliceAt S'.dir (Pi.single nLast 1))
          rw [Module.finrank_pi, Fintype.card_fin] at hle_p
          refine lt_of_le_of_ne hle_p ?_
          intro heq
          apply hslice'_ne
          exact Submodule.eq_top_of_finrank_eq (by
            simpa [Module.finrank_pi, Fintype.card_fin] using heq)
        have hnr := LinearMap.finrank_range_add_finrank_ker (Ψ.domRestrict S'.dir)
        have hS'_dim : S'.dim = S.dim := S.dim_mapLR hP hQ
        change S.dim ≤ (m + 1) * p
        rw [← hS'_dim]
        change Module.finrank F S'.dir ≤ (m + 1) * p
        rw [← hnr]
        have hSK_dim' : SK.dim ≤ m * (p - 1) := by simpa using hSK_dim
        have hslice'_le : Module.finrank F (sliceAt S'.dir (Pi.single nLast 1)) ≤ p - 1 := by omega
        have hcalc : Module.finrank F (LinearMap.range (Ψ.domRestrict S'.dir)) +
            Module.finrank F (LinearMap.ker (Ψ.domRestrict S'.dir)) ≤
            (m * (p - 1) + (m + 1)) + (p - 1) := by omega
        have halg : (m * (p - 1) + (m + 1)) + (p - 1) = (m + 1) * p := by
          have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
          nlinarith
        omega

private theorem slice_dim_eq_cases_aux {F : Type*} [Field F] {n p : Nat}
    (hn : 2 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p)
    {y : Fin n → F} (hy : y ≠ 0) :
    Module.finrank F (sliceAt S.dir y) = 0 ∨
    Module.finrank F (sliceAt S.dir y) = p - 1 ∨
    Module.finrank F (sliceAt S.dir y) = p := by
  by_cases hbot : sliceAt S.dir y = ⊥
  · left; simp [hbot]
  · by_cases htop : sliceAt S.dir y = ⊤
    · right; right
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    · right; left
      have hn_pos : 0 < n := by omega
      have hp_pos : 0 < p := by omega
      obtain ⟨φ, hφ_ne, hφ_mem⟩ := show ∃ φ : Fin p → F, φ ≠ 0 ∧ φ ∈ sliceAt S.dir y by
        by_contra hno; push Not at hno; apply hbot
        rw [Submodule.eq_bot_iff]; exact fun φ hφ => by_contra fun hne => hno φ hne hφ
      let nLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
      let pLast : Fin p := ⟨p - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩
      obtain ⟨P, Q, hP, hQ, hPy, hQφ⟩ := exists_gl_pair_vecMulVec_last hy hφ_ne nLast pLast
      let S' := S.mapLR hP hQ
      have hE_dir : Matrix.single nLast pLast (1 : F) ∈ S'.dir := by
        have hmap : P * Matrix.vecMulVec y φ * Q ∈ S'.dir := ⟨_, hφ_mem, rfl⟩
        have hEq : P * Matrix.vecMulVec y φ * Q = Matrix.single nLast pLast (1 : F) := by
          rw [mul_vecMulVec, vecMulVec_mul, hPy, hQφ]
          ext i j
          simp only [Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply]
          by_cases hi : nLast = i <;> by_cases hj : pLast = j
          · subst hi; subst hj; simp
          · subst hi; simp [hj, Ne.symm hj]
          · subst hj; simp [hi, Ne.symm hi]
          · simp [hi, hj, Ne.symm hi, Ne.symm hj]
        rwa [← hEq]
      have hle' : RankLe S' (n - 1) := S.rankLe_mapLR hP hQ hle
      let gK := topLeftLinear F hn_pos hp_pos
      let SK : AffMatSubspace F (n - 1) (p - 1) := ⟨gK S'.base, S'.dir.map gK⟩
      have hSK_le : RankLe SK ((n - 1) - 1) := by
        intro K hK
        obtain ⟨D, hD, hDeq⟩ := hK
        have hM_mem : S'.mem (S'.base + D) := S'.add_mem hD
        have hME_mem : S'.mem ((S'.base + D) + Matrix.single nLast pLast 1) := by
          have hadd : (S'.base + D) + Matrix.single nLast pLast (1 : F) =
              S'.base + (D + Matrix.single nLast pLast 1) := add_assoc _ _ _
          rw [hadd]; exact S'.add_mem (S'.dir.add_mem hD hE_dir)
        have hA : (S'.base + D).rank < n := by have := hle' _ hM_mem; omega
        have hAE : ((S'.base + D) + Matrix.single nLast pLast 1).rank < n := by
          have := hle' _ hME_mem; omega
        have hExt := extraction_lemma hn_pos hnp (S'.base + D) hA hAE
        have hK_eq : K = gK (S'.base + D) := by rw [map_add, hDeq]; abel
        rw [hK_eq]
        change (topLeftBlock hn_pos hp_pos (S'.base + D)).rank ≤ (n - 1) - 1
        omega
      have hSK_dim : SK.dim ≤ ((n - 1) - 1) * (p - 1) :=
        affineDieudonne_dim_le (by omega) (by omega) hSK_le
      let gC := lastColTopLinear F hn_pos hp_pos
      let Ψ : Matrix (Fin n) (Fin p) F →ₗ[F]
          (Matrix (Fin (n - 1)) (Fin (p - 1)) F × (Fin (n - 1) → F)) := gK.prod gC
      have hΨ_ran : Module.finrank F (LinearMap.range (Ψ.domRestrict S'.dir)) ≤
          SK.dim + (n - 1) := by
        have hsub : LinearMap.range (Ψ.domRestrict S'.dir) ≤ SK.dir.prod ⊤ := by
          rintro ⟨K, c⟩ ⟨⟨D, hD⟩, hEq⟩
          exact ⟨⟨D, hD, congrArg Prod.fst hEq⟩, trivial⟩
        let eProd : ↥(SK.dir.prod (⊤ : Submodule F (Fin (n - 1) → F))) ≃ₗ[F]
            (SK.dir × (Fin (n - 1) → F)) :=
          { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
            invFun := fun p => ⟨(p.1.1, p.2), p.1.2, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => Prod.ext (Subtype.ext rfl) (by simp) }
        have hle1 := Submodule.finrank_mono hsub
        rw [eProd.finrank_eq, Module.finrank_prod] at hle1
        simpa [SK, AffMatSubspace.dim, Module.finrank_pi, Fintype.card_fin] using hle1
      let sliceEquiv : sliceAt S'.dir (Pi.single nLast 1) ≃ₗ[F] sliceAt S.dir y :=
        { toFun := fun ⟨ψ, hψ⟩ => ⟨(Q⁻¹)ᵀ.mulVec ψ, by
            rw [mem_sliceAt_iff] at hψ ⊢
            have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
            have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
            obtain ⟨X, hX, hXeq⟩ := hψ
            have hX' : X = P⁻¹ * Matrix.vecMulVec (Pi.single nLast 1) ψ * Q⁻¹ := by
              have h1 := congrArg (fun M => P⁻¹ * M * Q⁻¹) hXeq
              have h1' : P⁻¹ * (P * X * Q) * Q⁻¹ = X := by
                calc P⁻¹ * (P * X * Q) * Q⁻¹
                    = (P⁻¹ * P) * X * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
                  _ = X := by
                    rw [Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul,
                      Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
              exact h1'.symm.trans h1
            have hclean : P⁻¹ * Matrix.vecMulVec (Pi.single nLast 1) ψ * Q⁻¹ =
                Matrix.vecMulVec y ((Q⁻¹)ᵀ.mulVec ψ) := by
              rw [mul_vecMulVec, vecMulVec_mul]
              have hPy' : P⁻¹.mulVec (Pi.single nLast 1) = y := by
                rw [← hPy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hunitP, Matrix.one_mulVec]
              rw [hPy']
            rwa [hX', hclean] at hX⟩
          invFun := fun ⟨φ', hφ'⟩ => ⟨Qᵀ.mulVec φ', by
            rw [mem_sliceAt_iff] at hφ' ⊢
            refine ⟨Matrix.vecMulVec y φ', hφ', ?_⟩
            change P * Matrix.vecMulVec y φ' * Q = Matrix.vecMulVec (Pi.single nLast 1) (Qᵀ.mulVec φ')
            rw [mul_vecMulVec, vecMulVec_mul, hPy]⟩
          left_inv := fun ⟨ψ, _⟩ => Subtype.ext (by
            dsimp
            have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul Q hunitQ,
              Matrix.transpose_one, Matrix.one_mulVec])
          right_inv := fun ⟨φ', _⟩ => Subtype.ext (by
            dsimp
            have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv Q hunitQ,
              Matrix.transpose_one, Matrix.one_mulVec])
          map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ => Subtype.ext (by dsimp; rw [Matrix.mulVec_add])
          map_smul' := fun c ⟨x, _⟩ => Subtype.ext (by dsimp; rw [Matrix.mulVec_smul]) }
      have hslice_eq : Module.finrank F (sliceAt S'.dir (Pi.single nLast 1)) =
          Module.finrank F (sliceAt S.dir y) := sliceEquiv.finrank_eq
      let kerMap : LinearMap.ker (Ψ.domRestrict S'.dir) →ₗ[F]
          sliceAt S'.dir (Pi.single nLast 1) :=
        { toFun := fun ⟨⟨D, hD⟩, hker⟩ => ⟨fun j => D nLast j, by
            have hΨ0 : Ψ D = 0 := by simpa [Ψ] using hker
            have hK0 : gK D = 0 := congrArg Prod.fst hΨ0
            have hC0 : gC D = 0 := congrArg Prod.snd hΨ0
            have hD_vec : D = Matrix.vecMulVec (Pi.single nLast 1) (fun j => D nLast j) := by
              ext i j
              by_cases hi : i.val < n - 1
              · have hi_ne : i ≠ nLast := fun h => by
                  have hv := congrArg Fin.val h; dsimp [nLast] at hv; omega
                simp only [Matrix.vecMulVec_apply, Pi.single_apply, hi_ne, ↓reduceIte, zero_mul]
                by_cases hj : j.val < p - 1
                · have := congrFun (congrFun hK0 ⟨i.val, hi⟩) ⟨j.val, hj⟩
                  simpa [gK, topLeftLinear, topLeftBlock] using this
                · have hj_eq : j = pLast := Fin.ext (by dsimp [pLast]; have := j.isLt; omega)
                  have hc0 : D ⟨i.val, lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ pLast = 0 :=
                    congrFun hC0 ⟨i.val, hi⟩
                  have hi_eq : (⟨i.val, lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ : Fin n) = i :=
                    Fin.ext rfl
                  rw [hi_eq] at hc0
                  rw [hj_eq, hc0]
              · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
                rw [hi_eq]; simp [Matrix.vecMulVec_apply]
            rw [mem_sliceAt_iff, ← hD_vec]; exact hD⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      have hker_inj : Function.Injective kerMap := by
        rintro ⟨⟨D₁, hD₁⟩, hk₁⟩ ⟨⟨D₂, hD₂⟩, hk₂⟩ hEq
        have hrow : (fun j => D₁ nLast j) = (fun j => D₂ nLast j) := congrArg Subtype.val hEq
        have hΨ1 : Ψ D₁ = 0 := by simpa [Ψ] using hk₁
        have hΨ2 : Ψ D₂ = 0 := by simpa [Ψ] using hk₂
        apply Subtype.ext; apply Subtype.ext
        ext i j
        by_cases hi : i.val < n - 1
        · by_cases hj : j.val < p - 1
          · have h1 := congrFun (congrFun (congrArg Prod.fst hΨ1) ⟨i.val, hi⟩) ⟨j.val, hj⟩
            have h2 := congrFun (congrFun (congrArg Prod.fst hΨ2) ⟨i.val, hi⟩) ⟨j.val, hj⟩
            simp only [Ψ, LinearMap.prod_apply, gK, topLeftLinear, topLeftBlock,
              LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
            exact h1.trans h2.symm
          · have hj_eq : j = pLast := Fin.ext (by dsimp [pLast]; have := j.isLt; omega)
            have h1 := congrFun (congrArg Prod.snd hΨ1) ⟨i.val, hi⟩
            have h2 := congrFun (congrArg Prod.snd hΨ2) ⟨i.val, hi⟩
            rw [hj_eq]
            simp only [Ψ, LinearMap.prod_apply, gC, lastColTopLinear, LinearMap.coe_mk] at h1 h2
            exact h1.trans h2.symm
        · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
          rw [hi_eq]; exact congrFun hrow j
      have hker_le := LinearMap.finrank_le_finrank_of_injective hker_inj
      have hslice_lt : Module.finrank F (sliceAt S.dir y) < p := by
        have hle_p := Submodule.finrank_le (sliceAt S.dir y)
        rw [Module.finrank_pi, Fintype.card_fin] at hle_p
        refine lt_of_le_of_ne hle_p fun heq => htop (Submodule.eq_top_of_finrank_eq (by
          simpa [Module.finrank_pi, Fintype.card_fin] using heq))
      have hnr := LinearMap.finrank_range_add_finrank_ker (Ψ.domRestrict S'.dir)
      have hS'_dim : S'.dim = S.dim := S.dim_mapLR hP hQ
      rw [hdim] at hS'_dim
      change Module.finrank F S'.dir = (n - 1) * p at hS'_dim
      have hmul_id : ((n - 1) - 1) * (p - 1) + (n - 1) + (p - 1) = (n - 1) * p := by
        have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
        have hn1 : n - 1 = ((n - 1) - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n - 1)).symm
        nlinarith
      omega

/-- **Slice Dimension Dichotomy (`Eq. (1)` Left Side):**
When `1 ≤ n ≤ p`, `RankLe S (n - 1)`, and `S.dim = (n - 1) * p`, every nonzero `y ∈ F^n` satisfies
`dim(sliceAt S.dir y) ∈ {0, p - 1, p}`. -/
theorem slice_dim_eq_cases {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p)
    {y : Fin n → F} (hy : y ≠ 0) :
    Module.finrank F (sliceAt S.dir y) = 0 ∨
    Module.finrank F (sliceAt S.dir y) = p - 1 ∨
    Module.finrank F (sliceAt S.dir y) = p := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hbot : S.dir = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro X hX
      have hB : S.base.rank = 0 := Nat.eq_zero_of_le_zero (hle S.base S.base_mem)
      have hBX : (S.base + X).rank = 0 := Nat.eq_zero_of_le_zero (hle (S.base + X) (S.add_mem hX))
      rw [Pazzis24SchurAndRangeCore.rank_eq_zero_iff] at hB hBX
      rw [hB, zero_add] at hBX
      exact hBX
    have hslice_bot : sliceAt S.dir y = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro φ hφ
      rw [mem_sliceAt_iff, hbot, Submodule.mem_bot] at hφ
      by_contra hφ0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ0
      have hij := congrFun (congrFun hφ i) j
      simp only [Matrix.vecMulVec_apply, Pi.zero_apply, Matrix.zero_apply] at hij hi hj
      exact mul_ne_zero hi hj hij
    left; simp [hslice_bot]
  · exact slice_dim_eq_cases_aux hn2 hnp hle hdim hy

/-- **Column-Evaluation Rank Trichotomy (`Theorem 2.1` Core Observation):**
At equality `S.dim = (n - 1) * p`, every `colEval S.dir y` (`y ∈ F^n`) has rank in `{0, 1, p}`. -/
theorem colEval_rank_cases {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) (y : Fin n → F) :
    Module.finrank F (LinearMap.range (colEval S.dir y)) = 0 ∨
    Module.finrank F (LinearMap.range (colEval S.dir y)) = 1 ∨
    Module.finrank F (LinearMap.range (colEval S.dir y)) = p := by
  by_cases hy : y = 0
  · subst hy
    left
    have h0 : colEval S.dir (0 : Fin n → F) = 0 := by
      ext V i; simp [colEval]
    simp [h0]
  · have hEq := rank_colEval_add_finrank_sliceAt S.dir y
    rcases slice_dim_eq_cases hn hnp hle hdim hy with h0 | hp1 | hp
    · right; right; omega
    · right; left; omega
    · left; omega

private theorem rankOne_subspace_of_p_ge_3 {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) (hp3 : 3 ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    ∃ T₁ : Submodule F (Fin n → F),
      ∀ y : Fin n → F, y ∈ T₁ ↔ Module.finrank F (LinearMap.range (colEval S.dir y)) ≤ 1 := by
  refine ⟨{
    carrier := { y : Fin n → F | Module.finrank F (LinearMap.range (colEval S.dir y)) ≤ 1 }
    zero_mem' := by
      change Module.finrank F (LinearMap.range (colEval S.dir (0 : Fin n → F))) ≤ 1
      have h0 : colEval S.dir (0 : Fin n → F) = 0 := by ext V i; simp [colEval]
      rw [h0, LinearMap.range_zero, finrank_bot]
      exact zero_le_one
    add_mem' := fun {y₁ y₂} hy₁ hy₂ => by
      change Module.finrank F (LinearMap.range (colEval S.dir (y₁ + y₂))) ≤ 1
      have hsum : LinearMap.range (colEval S.dir (y₁ + y₂)) ≤
          LinearMap.range (colEval S.dir y₁) ⊔ LinearMap.range (colEval S.dir y₂) := by
        rintro _ ⟨V, rfl⟩
        have hEq : colEval S.dir (y₁ + y₂) V = colEval S.dir y₁ V + colEval S.dir y₂ V := by
          ext i; simp [colEval, Matrix.mulVec_add]
        rw [hEq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨V, rfl⟩)
          (Submodule.mem_sup_right ⟨V, rfl⟩)
      have hrk_le : Module.finrank F (LinearMap.range (colEval S.dir (y₁ + y₂))) ≤ 2 := by
        calc Module.finrank F (LinearMap.range (colEval S.dir (y₁ + y₂)))
            ≤ Module.finrank F
                ↥(LinearMap.range (colEval S.dir y₁) ⊔ LinearMap.range (colEval S.dir y₂)) :=
              Submodule.finrank_mono hsum
          _ ≤ Module.finrank F (LinearMap.range (colEval S.dir y₁)) +
                Module.finrank F (LinearMap.range (colEval S.dir y₂)) :=
              Submodule.finrank_add_le_finrank_add_finrank _ _
          _ ≤ 1 + 1 := Nat.add_le_add hy₁ hy₂
          _ = 2 := rfl
      rcases colEval_rank_cases hn hnp hle hdim (y₁ + y₂) with h0 | h1 | hp
      · rw [h0]; omega
      · simp [h1]
      · rw [hp] at hrk_le; omega
    smul_mem' := fun c {y} hy => by
      have hsub : LinearMap.range (colEval S.dir (c • y)) ≤
          LinearMap.range (colEval S.dir y) := by
        rintro _ ⟨V, rfl⟩
        refine ⟨c • V, ?_⟩
        ext i; simp [colEval, Matrix.mulVec_smul]
      exact (Submodule.finrank_mono hsub).trans hy
  }, fun _ => Iff.rfl⟩

private theorem finrank_traceOrth_eq_p {F : Type*} [Field F] {n p : Nat}
    {S : AffMatSubspace F n p} (hdim : S.dim = (n - 1) * p) (hn : 1 ≤ n) :
    Module.finrank F (traceOrth S.dir) = p := by
  have h1 := finrank_add_finrank_traceOrth S.dir
  change S.dim + Module.finrank F (traceOrth S.dir) = n * p at h1
  rw [hdim] at h1
  have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  nlinarith

/-! ## Section 2: Algebraically Closed Warm-Up and `|F| > n` Descent (`Sections 3.3–3.4`) -/

private theorem base_mem_dir_of_hasAtLeastCard {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) (hF : HasAtLeastCard F (n + 1))
    {S : AffMatSubspace F n p} (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    S.base ∈ S.dir := by
  have hdir_le : RankLe ⟨0, S.dir⟩ (n - 1) := by
    intro D hD
    rw [AffMatSubspace.mem, sub_zero] at hD
    have hlt : D.rank < n := by
      apply rank_lt_of_affineLine_rank_lt hnp hF (A₀ := S.base)
      intro t
      have hmem : S.mem (S.base + t • D) := S.add_mem (S.dir.smul_mem t hD)
      have hle_t := hle _ hmem
      have hn1 : 1 ≤ n := hn
      omega
    omega
  by_contra hnot
  let S_ext : Submodule F (Matrix (Fin n) (Fin p) F) := S.dir ⊔ Submodule.span F {S.base}
  have hS_ext_le : RankLe ⟨0, S_ext⟩ (n - 1) := by
    intro M hM
    rw [AffMatSubspace.mem, sub_zero] at hM
    obtain ⟨D, hD, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hM
    rw [Submodule.mem_span_singleton] at hZ
    obtain ⟨t, rfl⟩ := hZ
    by_cases ht : t = 0
    · subst ht; simp only [zero_smul, add_zero]
      exact hdir_le D (by rw [AffMatSubspace.mem, sub_zero]; exact hD)
    · have hmem : S.mem (S.base + t⁻¹ • D) := S.add_mem (S.dir.smul_mem t⁻¹ hD)
      have hrank : (S.base + t⁻¹ • D).rank ≤ n - 1 := hle _ hmem
      have hEq : D + t • S.base = t • (S.base + t⁻¹ • D) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
      rw [hEq, rank_smul_ne_zero ht]
      exact hrank
  have hdim_ext := affineDieudonne_dim_le hn hnp hS_ext_le
  have hfin_ext : Module.finrank F S_ext = S.dim + 1 := by
    have hdisj : Disjoint S.dir (Submodule.span F {S.base}) := by
      rw [Submodule.disjoint_def]
      intro M hM hMsp
      rw [Submodule.mem_span_singleton] at hMsp
      obtain ⟨c, rfl⟩ := hMsp
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply hnot
        have h1 := S.dir.smul_mem c⁻¹ hM
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S.dir (Submodule.span F {S.base})
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    have hsp1 : Module.finrank F (Submodule.span F {S.base}) = 1 := by
      apply finrank_span_singleton
      intro (h0 : S.base = 0); exact hnot (h0 ▸ S.dir.zero_mem)
    rw [hsp1] at h1
    simpa [S_ext, AffMatSubspace.dim] using h1
  change Module.finrank F S_ext ≤ (n - 1) * p at hdim_ext
  omega

private theorem exists_eigenvalue_mulVec {K : Type*} [Field K] [IsAlgClosed K]
    {m : Nat} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) K) :
    ∃ (μ : K) (v : Fin m → K), v ≠ 0 ∧ A.mulVec v = μ • v := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨μ, hμ⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional (𝕜 := K) A
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_ne_iff] at hμ
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  refine ⟨μ, v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact hv0.symm

private theorem outcome_i_from_n_eq_one {F : Type*} [Field F] {p : Nat}
    {S : AffMatSubspace F 1 p} (hle : RankLe S 0) :
    ∃ y : Fin 1 → F, y ≠ 0 ∧ ∀ M : Matrix (Fin 1) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0 := by
  refine ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0), fun M hM => ?_⟩
  have hM0 : M = 0 :=
    (Pazzis24SchurAndRangeCore.rank_eq_zero_iff M).mp (Nat.eq_zero_of_le_zero (hle M hM))
  simp [hM0]

private theorem trace_vecMulVec_mul {F : Type*} [CommRing F] {n p : Nat}
    (w : Fin p → F) (z : Fin n → F) (M : Matrix (Fin n) (Fin p) F) :
    Matrix.trace (Matrix.vecMulVec w z * M) = (Mᵀ.mulVec z) ⬝ᵥ w := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem dual_hyperplane_annihilator {F : Type*} [Field F] {n : Nat}
    (H : Submodule F (Fin n → F)) (hH : Module.finrank F H = n - 1) (hn : 1 ≤ n) :
    ∃ z : Fin n → F, z ≠ 0 ∧ ∀ y : Fin n → F, y ∈ H ↔ y ⬝ᵥ z = 0 := by
  have hdot : Module.finrank F (dotOrth H) = 1 := by
    have h1 := finrank_add_finrank_dotOrth H
    rw [hH] at h1
    omega
  have hne : dotOrth H ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hdot; omega
  obtain ⟨z, hzH, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨z, hz0, fun y => ?_⟩
  constructor
  · intro hy
    rw [dotProduct_comm]
    exact (mem_dotOrth_iff H z).mp hzH y hy
  · intro hdot0
    have hsub : Submodule.span F {z} = dotOrth H := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hzH
      · rw [finrank_span_singleton hz0, hdot]
    have horth : y ∈ dotOrth (dotOrth H) := by
      intro w hw
      rw [← hsub, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      simp [dotProduct_smul, hdot0]
    rwa [dotOrth_dotOrth] at horth

private theorem outcome_from_row_or_col_zero_linear {F : Type*} [Field F] {n p : Nat}
    (hn : 0 < n) (hp : 0 < p) {D : Submodule F (Matrix (Fin n) (Fin p) F)}
    (hnp_or : ∀ M ∈ D, (∀ j : Fin p, M ⟨0, hn⟩ j = 0) ∨
      (n = p ∧ ∀ i : Fin n, M i ⟨0, hp⟩ = 0)) :
    (∀ M ∈ D, ∀ j : Fin p, M ⟨0, hn⟩ j = 0) ∨
    (n = p ∧ ∀ M ∈ D, ∀ i : Fin n, M i ⟨0, hp⟩ = 0) := by
  by_cases hrow : ∀ M ∈ D, ∀ j : Fin p, M ⟨0, hn⟩ j = 0
  · exact Or.inl hrow
  · push Not at hrow
    obtain ⟨M₁, hM₁, j₁, hj₁⟩ := hrow
    rcases hnp_or M₁ hM₁ with hM₁_row | ⟨rfl, hM₁_col⟩
    · exact absurd (hM₁_row j₁) hj₁
    · right
      refine ⟨rfl, fun M₂ hM₂ i => ?_⟩
      by_contra hcol2
      rcases hnp_or M₂ hM₂ with hM₂_row | ⟨_, hM₂_col⟩
      · have hsum := hnp_or (M₁ + M₂) (D.add_mem hM₁ hM₂)
        rcases hsum with hsum_row | ⟨_, hsum_col⟩
        · have h1 := hsum_row j₁
          simp only [Matrix.add_apply, hM₂_row j₁, add_zero] at h1
          exact hj₁ h1
        · have h2 := hsum_col i
          simp only [Matrix.add_apply, hM₁_col i, zero_add] at h2
          exact hcol2 h2
      · exact hcol2 (hM₂_col i)

private def dropZeroRowColLinear (F : Type*) [Field F] {n p : Nat} :
    Matrix (Fin (n + 1)) (Fin (p + 1)) F →ₗ[F] Matrix (Fin n) (Fin p) F where
  toFun M := Matrix.of fun i j => M i.succ j.succ
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

private theorem linearIndependent_rows_of_rank_eq {F : Type*} [Field F] {n p : Nat}
    {A : Matrix (Fin n) (Fin p) F} (hrk : A.rank = n) :
    LinearIndependent F (fun i : Fin n => A.row i) := by
  have hker : LinearMap.ker Aᵀ.mulVecLin = ⊥ := by
    have hnr := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hnr
    have hAT : Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = n := by
      change Aᵀ.rank = n
      rwa [Matrix.rank_transpose]
    rw [hAT] at hnr
    exact Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmul : Aᵀ.mulVec c = 0 := by
    ext j
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      Pi.zero_apply] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    simpa [mul_comm] using hj
  have hmem : c ∈ LinearMap.ker Aᵀ.mulVecLin := hmul
  rw [hker, Submodule.mem_bot] at hmem
  exact congrFun hmem i

private theorem rank_eq_succ_of_topRow_unit_bottomRight {F : Type*} [Field F] {n p : Nat}
    {M : Matrix (Fin (n + 1)) (Fin (p + 1)) F}
    (h00 : M 0 0 = 1) (h0j : ∀ j : Fin p, M 0 j.succ = 0)
    (hbot : (dropZeroRowColLinear F M).rank = n) :
    M.rank = n + 1 := by
  have hli_bot := linearIndependent_rows_of_rank_eq hbot
  have hli_all : LinearIndependent F (fun i : Fin (n + 1) => M.row i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_succ : ∀ i : Fin n, c i.succ = 0 := by
      have h0 : ∑ i : Fin n, c i.succ • (dropZeroRowColLinear F M).row i = 0 := by
        ext j
        have hj := congrFun hc j.succ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          Pi.zero_apply] at hj ⊢
        rw [Fin.sum_univ_succ, h0j j, mul_zero, zero_add] at hj
        exact hj
      exact Fintype.linearIndependent_iff.mp hli_bot (fun i => c i.succ) h0
    have hc0 : c 0 = 0 := by
      have h0 := congrFun hc 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        Pi.zero_apply] at h0
      rw [Fin.sum_univ_succ] at h0
      have hrest : ∑ i : Fin n, c i.succ * M i.succ 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc_succ i, zero_mul]
      rw [hrest, add_zero, h00, mul_one] at h0
      exact h0
    intro i
    cases i using Fin.cases with
    | zero => exact hc0
    | succ k => exact hc_succ k
  exact rank_eq_height_of_linearIndependent_rows hli_all

private theorem isAlgClosed_caseB_contradiction {F : Type*} [Field F] {n₁ p₁ : Nat}
    (hn₁ : 1 ≤ n₁) (hp₁ : 2 ≤ p₁) (hle₁ : n₁ ≤ p₁)
    {S : AffMatSubspace F (n₁ + 1) (p₁ + 1)}
    (hS_lin : ∀ M, S.mem M ↔ M ∈ S.dir)
    (hle : RankLe S n₁) (hdim : S.dim = n₁ * (p₁ + 1))
    (hrow0 : ∀ M ∈ S.dir, ∀ j : Fin p₁, M 0 j.succ = 0) :
    ∀ M ∈ S.dir, ∀ j : Fin (p₁ + 1), M 0 j = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨D_raw, hD_raw, j_nz, hj_nz⟩ := hne
  have hj0 : j_nz = 0 := by
    cases j_nz using Fin.cases with
    | zero => rfl
    | succ j => exact absurd (hrow0 D_raw hD_raw j) hj_nz
  subst hj0
  let D₀ : Matrix (Fin (n₁ + 1)) (Fin (p₁ + 1)) F := (D_raw 0 0)⁻¹ • D_raw
  have hD₀ : D₀ ∈ S.dir := S.dir.smul_mem _ hD_raw
  have hD₀_00 : D₀ 0 0 = 1 := by simp [D₀, inv_mul_cancel₀ hj_nz]
  let a : S.dir →ₗ[F] F :=
    { toFun := fun D => D.1 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ha_surj : LinearMap.range a = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨c • ⟨D₀, hD₀⟩, ?_⟩
    change (c • D₀) 0 0 = c
    simp [hD₀_00]
  have hker_dim : Module.finrank F (LinearMap.ker a) + 1 = S.dim := by
    have hnr := LinearMap.finrank_range_add_finrank_ker a
    rw [ha_surj, finrank_top, Module.finrank_self] at hnr
    change 1 + Module.finrank F (LinearMap.ker a) = Module.finrank F S.dir at hnr
    rw [add_comm] at hnr
    exact hnr
  let S₁ : AffMatSubspace F (n₁ + 1) (p₁ + 1) :=
    ⟨D₀, (LinearMap.ker a).map S.dir.subtype⟩
  have hS₁_dim : S₁.dim = Module.finrank F (LinearMap.ker a) :=
    Submodule.finrank_map_subtype_eq S.dir (LinearMap.ker a)
  let gBR := dropZeroRowColLinear F (n := n₁) (p := p₁)
  let SK : AffMatSubspace F n₁ p₁ := ⟨gBR D₀, S₁.dir.map gBR⟩
  have hSK_le : RankLe SK (n₁ - 1) := by
    intro K hK
    obtain ⟨X, hX, hXeq⟩ := hK
    obtain ⟨⟨D, hD⟩, hDa0, rfl⟩ := hX
    have hDX_mem : D₀ + D ∈ S.dir := S.dir.add_mem hD₀ hD
    have hDX_rk : (D₀ + D).rank ≤ n₁ := hle _ ((hS_lin _).mpr hDX_mem)
    have h00 : (D₀ + D) 0 0 = 1 := by
      have haD : D 0 0 = 0 := hDa0
      simp [hD₀_00, haD]
    have h0j : ∀ j : Fin p₁, (D₀ + D) 0 j.succ = 0 := fun j => hrow0 _ hDX_mem j
    have hK_eq : K = gBR (D₀ + D) := by
      rw [map_add]
      have h1 : gBR D = K - gBR D₀ := hXeq
      rw [h1]; abel
    by_contra hge
    have hK_rk : K.rank = n₁ := le_antisymm (matrix_rank_le_rows K) (by omega)
    rw [hK_eq] at hK_rk
    have h_full := rank_eq_succ_of_topRow_unit_bottomRight h00 h0j hK_rk
    omega
  have hSK_dim : SK.dim ≤ (n₁ - 1) * p₁ := affineDieudonne_dim_le hn₁ hle₁ hSK_le
  let colMap : LinearMap.ker (gBR.domRestrict S₁.dir) →ₗ[F] (Fin n₁ → F) :=
    { toFun := fun ⟨⟨X, _⟩, _⟩ i => X i.succ 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hcol_inj : Function.Injective colMap := by
    rintro ⟨⟨X₁, hX₁⟩, hk₁⟩ ⟨⟨X₂, hX₂⟩, hk₂⟩ hEq
    obtain ⟨⟨D₁, hD₁⟩, hD₁0, rfl⟩ := hX₁
    obtain ⟨⟨D₂, hD₂⟩, hD₂0, rfl⟩ := hX₂
    apply Subtype.ext; apply Subtype.ext
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hD₁0.trans hD₂0.symm
      | succ k => exact (hrow0 D₁ hD₁ k).trans (hrow0 D₂ hD₂ k).symm
    | succ r =>
      cases j using Fin.cases with
      | zero => exact congrFun hEq r
      | succ k =>
        have h1 := congrFun (congrFun hk₁ r) k
        have h2 := congrFun (congrFun hk₂ r) k
        simp only [LinearMap.domRestrict_apply, gBR, dropZeroRowColLinear,
          LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
        exact h1.trans h2.symm
  have hker_le : Module.finrank F (LinearMap.ker (gBR.domRestrict S₁.dir)) ≤ n₁ := by
    have := LinearMap.finrank_le_finrank_of_injective hcol_inj
    simpa [Module.finrank_pi, Fintype.card_fin] using this
  have hnr := LinearMap.finrank_range_add_finrank_ker (gBR.domRestrict S₁.dir)
  have hran_eq : LinearMap.range (gBR.domRestrict S₁.dir) = SK.dir := by
    ext K
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨X, hX⟩, rfl⟩; exact ⟨X, hX, rfl⟩
    · rintro ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩
  rw [hran_eq] at hnr
  change SK.dim + Module.finrank F (LinearMap.ker (gBR.domRestrict S₁.dir)) = S₁.dim at hnr
  have hstrict : 1 + n₁ + (n₁ - 1) * p₁ < n₁ * (p₁ + 1) := by
    have h1 : 1 ≤ n₁ := hn₁
    have h2 : 2 ≤ p₁ := hp₁
    have hn_eq : n₁ = (n₁ - 1) + 1 := (Nat.sub_add_cancel h1).symm
    nlinarith
  omega

private theorem isAlgClosed_caseA_outcome {F : Type*} [Field F] {n p : Nat}
    (hn : 2 ≤ n) (hnp : n ≤ p) {D : Submodule F (Matrix (Fin n) (Fin p) F)}
    (hD_le : ∀ M ∈ D, M.rank ≤ n - 1)
    (hA_orth : ∀ V ∈ traceOrth D, ∀ z : Fin n → F, z ⟨0, by omega⟩ = 0 →
      V.mulVec z ∈ Submodule.span F {Pi.single (⟨0, by omega⟩ : Fin p) (1 : F)}) :
    (∀ M ∈ D, ∀ j : Fin p, M ⟨0, by omega⟩ j = 0) ∨
    (n = p ∧ ∀ M ∈ D, ∀ i : Fin n, M i ⟨0, by omega⟩ = 0) := by
  have hn_pos : 0 < n := by omega
  have hp_pos : 0 < p := by omega
  have htr_vanish : ∀ (V : Matrix (Fin p) (Fin n) F) (i : Fin p) (j : Fin n),
      V ∈ traceOrth D → i ≠ ⟨0, hp_pos⟩ → j ≠ ⟨0, hn_pos⟩ → V i j = 0 := by
    intro V i j hV hi hj
    have hmem := hA_orth V hV (Pi.single j 1) (by simp [hj])
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hci := congrFun hc i
    simpa [Matrix.mulVec_single, Pi.single_apply, hi] using hci.symm
  have h_all_zero_border : ∀ M : Matrix (Fin n) (Fin p) F,
      (∀ j : Fin p, M ⟨0, hn_pos⟩ j = 0) →
      (∀ i : Fin n, M i ⟨0, hp_pos⟩ = 0) → M ∈ D := by
    intro M hrow hcol
    rw [← traceOrth_traceOrth D]
    intro V hV
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = ⟨0, hn_pos⟩
    · subst hj; rw [hrow i, mul_zero]
    · by_cases hi : i = ⟨0, hp_pos⟩
      · subst hi; rw [hcol j, mul_zero]
      · rw [htr_vanish V i j hV hi hj, zero_mul]
  apply outcome_from_row_or_col_zero_linear hn_pos hp_pos
  intro M hM
  by_contra hboth
  push Not at hboth
  obtain ⟨hrow_ne, hcol_ne⟩ := hboth
  have hrow_ex : ∃ j : Fin p, M ⟨0, hn_pos⟩ j ≠ 0 := hrow_ne
  have hcol_cond : (∃ i : Fin n, M i ⟨0, hp_pos⟩ ≠ 0) ∨ n < p := by
    rcases Nat.eq_or_lt_of_le hnp with rfl | hlt
    · exact Or.inl (hcol_ne rfl)
    · exact Or.inr hlt
  obtain ⟨B, hBrow, hBcol, hBrk⟩ := substitution_lemma hn_pos hnp M hrow_ex hcol_cond
  have hBM_mem : B - M ∈ D := by
    apply h_all_zero_border
    · intro j; simp [hBrow j]
    · intro i; simp [hBcol i]
  have hB_mem : B ∈ D := by
    have h1 := D.add_mem hBM_mem hM
    simpa [sub_add_cancel] using h1
  have hBle := hD_le B hB_mem
  omega

/-- **Algebraically Closed Rectangular Affine Dieudonné (`Sections 3.2–3.3`):**
For an algebraically closed field `F`, `1 ≤ n ≤ p`, `RankLe S (n - 1)`, and `S.dim = (n - 1) * p`,
all matrices in `S` either share a nonzero left annihilator or have `n = p` and share a nonzero
right annihilator. -/
theorem affineDieudonne_classification_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {n p : Nat} (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
    (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0) := by
  have hF_inf : HasAtLeastCard F (n + 1) := hasAtLeastCard_of_infinite (n + 1)
  have hbase_mem : S.base ∈ S.dir := base_mem_dir_of_hasAtLeastCard hn hnp hF_inf hle hdim
  have hS_lin : ∀ M : Matrix (Fin n) (Fin p) F, S.mem M ↔ M ∈ S.dir := by
    intro M
    rw [AffMatSubspace.mem]
    constructor
    · intro hM; simpa using S.dir.add_mem hM hbase_mem
    · intro hM; exact S.dir.sub_mem hM hbase_mem
  have hdir_le : ∀ D ∈ S.dir, D.rank ≤ n - 1 := fun D hD => hle D ((hS_lin D).mpr hD)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · left; exact outcome_i_from_n_eq_one hle
  · by_cases hp2 : p ≤ 2
    · have hn_eq : n = 2 := by omega
      have hp_eq : p = 2 := by omega
      subst hn_eq; subst hp_eq
      have hne_bot : S.dir ≠ ⊥ := by
        intro hbot
        have : S.dim = 0 := by simp [AffMatSubspace.dim, hbot]
        omega
      rcases schur_rank_le_one_matrix S.dir hne_bot hdir_le with
        ⟨v, U₀, hv, hS_eq⟩ | ⟨u, V₀, hu, hS_eq⟩
      · right
        refine ⟨rfl, ?_⟩
        obtain ⟨x, hx_ne, hx_orth⟩ : ∃ x : Fin 2 → F, x ≠ 0 ∧ v ⬝ᵥ x = 0 := by
          let sub : Submodule F (Fin 2 → F) := dotOrth (Submodule.span F {v})
          have hfin : Module.finrank F sub = 1 := by
            have h1 := finrank_add_finrank_dotOrth (Submodule.span F {v})
            rw [finrank_span_singleton hv] at h1
            change 1 + Module.finrank F sub = 2 at h1
            omega
          have hne : sub ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hfin; omega
          obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          exact ⟨x, hx_ne, dotProduct_comm v x ▸
            (mem_dotOrth_iff _ _).mp hx_mem v (Submodule.mem_span_singleton_self v)⟩
        refine ⟨x, hx_ne, fun M hM => ?_⟩
        rw [hS_lin, hS_eq] at hM
        obtain ⟨w, _, rfl⟩ := hM
        change (Matrix.vecMulVec w v).mulVec x = 0
        rw [vecMulVec_mulVec, hx_orth, zero_smul]
      · left
        obtain ⟨y, hy_ne, hy_orth⟩ : ∃ y : Fin 2 → F, y ≠ 0 ∧ u ⬝ᵥ y = 0 := by
          let sub : Submodule F (Fin 2 → F) := dotOrth (Submodule.span F {u})
          have hfin : Module.finrank F sub = 1 := by
            have h1 := finrank_add_finrank_dotOrth (Submodule.span F {u})
            rw [finrank_span_singleton hu] at h1
            change 1 + Module.finrank F sub = 2 at h1
            omega
          have hne : sub ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hfin; omega
          obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          exact ⟨y, hy_ne, dotProduct_comm u y ▸
            (mem_dotOrth_iff _ _).mp hy_mem u (Submodule.mem_span_singleton_self u)⟩
        refine ⟨y, hy_ne, fun M hM => ?_⟩
        rw [hS_lin, hS_eq] at hM
        obtain ⟨w, _, rfl⟩ := hM
        change (Matrix.vecMulVec u w)ᵀ.mulVec y = 0
        have htr_vec : (Matrix.vecMulVec u w)ᵀ = Matrix.vecMulVec w u := by
          ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        rw [htr_vec, vecMulVec_mulVec, hy_orth, zero_smul]
    · have hp3 : 3 ≤ p := by omega
      have hn_pos : 0 < n := by omega
      have hp_pos : 0 < p := by omega
      obtain ⟨T₁, hT₁⟩ := rankOne_subspace_of_p_ge_3 hn hnp hp3 hle hdim
      have htr_dim : Module.finrank F (traceOrth S.dir) = p := finrank_traceOrth_eq_p hdim hn
      let bT : Module.Basis (Fin p) F (traceOrth S.dir) :=
        (Module.finBasis F (traceOrth S.dir)).reindex (Fintype.equivFinOfCardEq (by simp [htr_dim]))
      let eT : (traceOrth S.dir →ₗ[F] (Fin p → F)) ≃ₗ[F] Matrix (Fin p) (Fin p) F :=
        LinearMap.toMatrix bT (Pi.basisFun F (Fin p))
      have hH_exists : ∃ H : Submodule F (Fin n → F),
          Module.finrank F H = n - 1 ∧ H ≤ T₁ := by
        by_cases htop : T₁ = ⊤
        · let H : Submodule F (Fin n → F) :=
            dotOrth (Submodule.span F {(Pi.single ⟨0, hn_pos⟩ (1 : F) : Fin n → F)})
          refine ⟨H, ?_, fun _ _ => htop ▸ trivial⟩
          have h1 := finrank_add_finrank_dotOrth
            (Submodule.span F {(Pi.single ⟨0, hn_pos⟩ (1 : F) : Fin n → F)})
          have hsp1 : Module.finrank F
              (Submodule.span F {(Pi.single ⟨0, hn_pos⟩ (1 : F) : Fin n → F)}) = 1 := by
            apply finrank_span_singleton
            intro h0
            have h1 := congrFun h0 ⟨0, hn_pos⟩
            simp at h1
          rw [hsp1] at h1
          change 1 + Module.finrank F H = n at h1
          omega
        · have hy₁ : ∃ y₁ : Fin n → F, y₁ ∉ T₁ := by
            by_contra hnone; push Not at hnone
            apply htop; rw [eq_top_iff]; exact fun y _ => hnone y
          obtain ⟨y₁, hy₁⟩ := hy₁
          have hrk₁ : Module.finrank F (LinearMap.range (colEval S.dir y₁)) = p := by
            have hnot1 : ¬ Module.finrank F (LinearMap.range (colEval S.dir y₁)) ≤ 1 :=
              fun h => hy₁ ((hT₁ y₁).mpr h)
            rcases colEval_rank_cases hn hnp hle hdim y₁ with h0 | h1 | hp
            · exact absurd (by omega) hnot1
            · exact absurd (by omega) hnot1
            · exact hp
          let M₁ : Matrix (Fin p) (Fin p) F := eT (colEval S.dir y₁)
          have hM₁_det : M₁.det ≠ 0 := by
            have hrange_eq : LinearMap.range M₁.mulVecLin =
                LinearMap.range (colEval S.dir y₁) := by
              ext z
              simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, M₁, eT]
              constructor
              · rintro ⟨w, rfl⟩
                refine ⟨bT.equivFun.symm w, ?_⟩
                ext i
                simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
                  Pi.basisFun_repr]
                have hbw : bT.equivFun.symm w = ∑ j : Fin p, w j • bT j := by
                  simp [Module.Basis.equivFun_symm_apply]
                rw [hbw, map_sum]
                simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_congr rfl fun j _ => mul_comm _ _
              · rintro ⟨V, rfl⟩
                refine ⟨bT.equivFun V, ?_⟩
                ext i
                simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
                  Pi.basisFun_repr, Module.Basis.equivFun_apply]
                have hV : V = ∑ j : Fin p, (bT.repr V j) • bT j := (bT.sum_repr V).symm
                conv_rhs => rw [hV, map_sum]
                simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
                refine Finset.sum_congr rfl fun j _ => mul_comm _ _
            have hM₁_rk : M₁.rank = p := by change Module.finrank F _ = p; rw [hrange_eq, hrk₁]
            intro hd0
            obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
            have hker : LinearMap.ker M₁.mulVecLin = ⊥ := by
              have hnr := LinearMap.finrank_range_add_finrank_ker M₁.mulVecLin
              rw [Module.finrank_pi, Fintype.card_fin] at hnr
              change M₁.rank + Module.finrank F (LinearMap.ker M₁.mulVecLin) = p at hnr
              rw [hM₁_rk] at hnr
              exact Submodule.finrank_eq_zero.mp (by omega)
            have hmem : w ∈ LinearMap.ker M₁.mulVecLin := hw0
            rw [hker, Submodule.mem_bot] at hmem
            exact hw_ne hmem
          have hunit₁ : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁_det
          have hsup : ∀ y₂ : Fin n → F, ∃ μ : F, y₂ - μ • y₁ ∈ T₁ := by
            intro y₂
            let M₂ : Matrix (Fin p) (Fin p) F := eT (colEval S.dir y₂)
            obtain ⟨μ, v, hv_ne, hv_eig⟩ := exists_eigenvalue_mulVec hp_pos (M₁⁻¹ * M₂)
            have hM_comb : (eT (colEval S.dir (y₂ - μ • y₁))).mulVec v = 0 := by
              have hlin : eT (colEval S.dir (y₂ - μ • y₁)) = M₂ - μ • M₁ := by
                have hc : colEval S.dir (y₂ - μ • y₁) =
                    colEval S.dir y₂ - μ • colEval S.dir y₁ := by
                  ext V i; simp [colEval, Matrix.mulVec_sub, Matrix.mulVec_smul]
                rw [hc, map_sub, map_smul]
              rw [hlin, Matrix.sub_mulVec, Matrix.smul_mulVec]
              have h1 := congrArg (fun z => M₁.mulVec z) hv_eig
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M₁ hunit₁,
                Matrix.one_mul, Matrix.mulVec_smul] at h1
              rw [h1, sub_self]
            have hcomb_rk_lt : (eT (colEval S.dir (y₂ - μ • y₁))).rank < p := by
              have hnr := LinearMap.finrank_range_add_finrank_ker
                (eT (colEval S.dir (y₂ - μ • y₁))).mulVecLin
              rw [Module.finrank_pi, Fintype.card_fin] at hnr
              have hker_pos : 0 < Module.finrank F
                  (LinearMap.ker (eT (colEval S.dir (y₂ - μ • y₁))).mulVecLin) :=
                Nat.pos_of_ne_zero fun h0 => hv_ne (by
                  have hbot : LinearMap.ker (eT (colEval S.dir (y₂ - μ • y₁))).mulVecLin = ⊥ :=
                    Submodule.finrank_eq_zero.mp h0
                  have hmem : v ∈ LinearMap.ker (eT (colEval S.dir (y₂ - μ • y₁))).mulVecLin :=
                    hM_comb
                  rwa [hbot, Submodule.mem_bot] at hmem)
              change (eT (colEval S.dir (y₂ - μ • y₁))).rank + Module.finrank F _ = p at hnr
              omega
            have hcol_lt : Module.finrank F (LinearMap.range (colEval S.dir (y₂ - μ • y₁))) < p := by
              let M' := eT (colEval S.dir (y₂ - μ • y₁))
              have hrange_eq : LinearMap.range M'.mulVecLin =
                  LinearMap.range (colEval S.dir (y₂ - μ • y₁)) := by
                ext z
                simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, M', eT]
                constructor
                · rintro ⟨w, rfl⟩
                  refine ⟨bT.equivFun.symm w, ?_⟩
                  ext i
                  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, Pi.basisFun_repr]
                  have hbw : bT.equivFun.symm w = ∑ j : Fin p, w j • bT j := by
                    simp [Module.Basis.equivFun_symm_apply]
                  rw [hbw, map_sum]
                  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
                  refine Finset.sum_congr rfl fun j _ => mul_comm _ _
                · rintro ⟨V, rfl⟩
                  refine ⟨bT.equivFun V, ?_⟩
                  ext i
                  simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
                    Pi.basisFun_repr, Module.Basis.equivFun_apply]
                  have hV : V = ∑ j : Fin p, (bT.repr V j) • bT j := (bT.sum_repr V).symm
                  conv_rhs => rw [hV, map_sum]
                  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
                  refine Finset.sum_congr rfl fun j _ => mul_comm _ _
              rw [← hrange_eq]; exact hcomb_rk_lt
            refine ⟨μ, (hT₁ _).mpr ?_⟩
            rcases colEval_rank_cases hn hnp hle hdim (y₂ - μ • y₁) with h0 | h1 | hp
            · rw [h0]; omega
            · simp [h1]
            · rw [hp] at hcol_lt; omega
          refine ⟨T₁, ?_, le_rfl⟩
          have hsup_top : T₁ ⊔ Submodule.span F {y₁} = ⊤ := by
            rw [eq_top_iff]
            intro y₂ _
            obtain ⟨μ, hμ⟩ := hsup y₂
            have hEq : y₂ = (y₂ - μ • y₁) + μ • y₁ := by abel
            rw [hEq]
            exact Submodule.add_mem _ (Submodule.mem_sup_left hμ)
              (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₁)))
          have hdisj : Disjoint T₁ (Submodule.span F {y₁}) := by
            rw [Submodule.disjoint_def]
            intro z hz1 hz2
            rw [Submodule.mem_span_singleton] at hz2
            obtain ⟨c, rfl⟩ := hz2
            by_cases hc : c = 0
            · simp [hc]
            · exfalso; apply hy₁
              have h1 := T₁.smul_mem c⁻¹ hz1
              rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq T₁ (Submodule.span F {y₁})
          rw [hsup_top, finrank_top, Module.finrank_pi, Fintype.card_fin,
            hdisj.eq_bot, finrank_bot, add_zero,
            finrank_span_singleton (fun (h0 : y₁ = 0) => hy₁ (h0 ▸ T₁.zero_mem))] at h1
          omega
      obtain ⟨H, hH_dim, hH_le⟩ := hH_exists
      obtain ⟨h_ann, hh_ann_ne, hh_ann_iff⟩ := dual_hyperplane_annihilator H hH_dim hn
      let SH : Submodule F (traceOrth S.dir →ₗ[F] (Fin p → F)) := H.map (colEvalMap S.dir)
      by_cases hSH_bot : SH = ⊥
      · left
        refine ⟨h_ann, hh_ann_ne, fun M hM => ?_⟩
        rw [hS_lin] at hM
        let R : Submodule F (Matrix (Fin p) (Fin n) F) :=
          LinearMap.range (outerLeftLinear h_ann : (Fin p → F) →ₗ[F] Matrix (Fin p) (Fin n) F)
        have htr_sub : traceOrth S.dir ≤ R := by
          intro V hV
          have hV_ann : ∀ y ∈ H, V.mulVec y = 0 := by
            intro y hy
            have hmem : colEvalMap S.dir y ∈ SH := ⟨y, hy, rfl⟩
            rw [hSH_bot, Submodule.mem_bot] at hmem
            exact funext fun i => by
              have hi := congrArg (fun f : traceOrth S.dir →ₗ[F] (Fin p → F) => f ⟨V, hV⟩ i) hmem
              simpa [colEvalMap, colEval] using hi
          have hdot_sp : dotOrth H = Submodule.span F {h_ann} := by
            have h1 := finrank_add_finrank_dotOrth H
            rw [hH_dim] at h1
            apply Submodule.eq_of_le_of_finrank_eq
            · intro z hz
              by_contra hnot
              have hli : LinearIndependent F ![h_ann, z] := by
                rw [Fintype.linearIndependent_iff]
                intro a ha k
                have hlin : a 0 • h_ann + a 1 • z = 0 := by
                  simpa [Fin.sum_univ_two] using ha
                have ha1 : a 1 = 0 := by
                  by_contra hc1
                  apply hnot
                  have hEq : z = (-((a 1)⁻¹ * a 0)) • h_ann := by
                    have h1' := eq_neg_of_add_eq_zero_right hlin
                    have h2' := congrArg (fun w => (a 1)⁻¹ • w) h1'
                    simpa [smul_smul, inv_mul_cancel₀ hc1, one_smul, neg_smul] using h2'
                  rw [hEq, Submodule.mem_span_singleton]
                  exact ⟨_, rfl⟩
                have ha0 : a 0 = 0 := by
                  rw [ha1, zero_smul, add_zero] at hlin
                  exact (smul_eq_zero.mp hlin).resolve_right hh_ann_ne
                fin_cases k <;> assumption
              have hle2 : 2 ≤ Module.finrank F (dotOrth H) := by
                have := Submodule.finrank_mono (R := F) (Submodule.span_le.mpr (by
                  intro w hw; simp only [Set.mem_range, Fin.exists_fin_two] at hw
                  rcases hw with rfl | rfl
                  · intro y hy; rw [dotProduct_comm]; exact (hh_ann_iff y).mp hy
                  · exact hz) : Submodule.span F (Set.range ![h_ann, z]) ≤ dotOrth H)
                rw [finrank_span_eq_card hli, Fintype.card_fin] at this
                exact this
              omega
            · rw [finrank_span_singleton hh_ann_ne]; omega
          have hcol_row : ∀ i : Fin p, ∃ c : F, V.row i = c • h_ann := by
            intro i
            have hi_orth : V.row i ∈ dotOrth H := by
              intro y hy
              have := congrFun (hV_ann y hy) i
              simpa [Matrix.mulVec, dotProduct] using this
            have hi_mem : V.row i ∈ Submodule.span F {h_ann} := hdot_sp ▸ hi_orth
            rw [Submodule.mem_span_singleton] at hi_mem
            obtain ⟨c, hc⟩ := hi_mem
            exact ⟨c, hc.symm⟩
          choose c hc using hcol_row
          refine ⟨c, ?_⟩
          ext i j
          simpa [outerLeftLinear, Matrix.vecMulVec_apply] using (congrFun (hc i) j).symm
        have hR_dim : Module.finrank F R = p := by
          rw [LinearMap.finrank_range_of_inj (outerLeftLinear_injective hh_ann_ne),
            Module.finrank_pi, Fintype.card_fin]
        have htr_eq : traceOrth S.dir = R :=
          Submodule.eq_of_le_of_finrank_eq htr_sub (by rw [htr_dim, hR_dim])
        apply dotProduct_eq_zero_of_forall_dotProduct
        intro u
        rw [dotProduct_comm, ← trace_vecMulVec_mul u h_ann M]
        have hu_mem : Matrix.vecMulVec u h_ann ∈ traceOrth S.dir := by
          rw [htr_eq]; exact ⟨u, rfl⟩
        exact hu_mem M hM
      · have hSH_rk : ∀ L ∈ SH, Module.finrank F (LinearMap.range L) ≤ 1 := by
          rintro _ ⟨y, hy, rfl⟩
          exact (hT₁ y).mp (hH_le hy)
        obtain ⟨R_L, hR_L, hR_L_col⟩ := exists_gl_mulVec_eq_single hh_ann_ne ⟨0, hn_pos⟩
        let P : Matrix (Fin n) (Fin n) F := R_Lᵀ
        have hP : P.det ≠ 0 := by simpa [P, Matrix.det_transpose] using hR_L
        have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
        have hP_ann : ∀ y : Fin n → F, y ∈ H ↔ (P.mulVec y) ⟨0, hn_pos⟩ = 0 := by
          intro y
          rw [hh_ann_iff, ← hR_L_col]
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, P, Matrix.transpose_apply]
          have hsum : ∑ i : Fin n, R_L i ⟨0, hn_pos⟩ * y i =
              ∑ i : Fin n, y i * ∑ j : Fin n, R_L i j * (if j = ⟨0, hn_pos⟩ then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
            · simp [mul_comm]
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
        rcases schur_rank_le_one SH hSH_bot hSH_rk with
          ⟨φ, U₀, hφ, hSH_eq⟩ | ⟨x, U₀, hx, hSH_eq⟩
        · exfalso
          have hφ_surj : LinearMap.range φ = ⊤ := by
            rw [eq_top_iff]
            intro a _
            obtain ⟨V, hV⟩ : ∃ V, φ V ≠ 0 := by
              by_contra hnone; push Not at hnone; apply hφ; ext V; exact hnone V
            refine ⟨(a * (φ V)⁻¹) • V, ?_⟩
            simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hV]
          have hker_dim : Module.finrank F (LinearMap.ker φ) = p - 1 := by
            have hnr := LinearMap.finrank_range_add_finrank_ker φ
            rw [hφ_surj, finrank_top, Module.finrank_self, htr_dim] at hnr
            omega
          have hI : (1 : Matrix (Fin p) (Fin p) F).det ≠ 0 := by simp
          let S' : AffMatSubspace F n p := S.mapLR hP hI
          have hS'_lin : ∀ M, S'.mem M ↔ M ∈ S'.dir := by
            intro M
            rw [S.mem_mapLR_iff, show (1 : Matrix (Fin p) (Fin p) F)⁻¹ = 1 by simp,
              Matrix.mul_one, hS_lin]
            constructor
            · intro hM; exact ⟨P⁻¹ * M, hM, by
                change P * (P⁻¹ * M) * (1 : Matrix (Fin p) (Fin p) F) = M
                rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hunitP, Matrix.one_mul]⟩
            · rintro ⟨X, hX, rfl⟩
              change P⁻¹ * (P * X * (1 : Matrix (Fin p) (Fin p) F)) ∈ S.dir
              rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul]
              exact hX
          let e₀ : Fin n → F := Pi.single ⟨0, hn_pos⟩ 1
          have hker_V' : ∀ V : traceOrth S.dir, V ∈ LinearMap.ker φ →
              V.1 * P⁻¹ ∈ traceOrth S'.dir ∧
                V.1 * P⁻¹ = Matrix.vecMulVec (fun i => (V.1 * P⁻¹) i ⟨0, hn_pos⟩) e₀ := by
            intro V hV
            have htr_mem : V.1 * P⁻¹ ∈ traceOrth S'.dir := by
              rintro _ ⟨M, hM, rfl⟩
              have hM_eq : (mulLeftRightEquiv hP hI) M = P * M * (1 : Matrix (Fin p) (Fin p) F) := rfl
              change Matrix.trace ((V.1 * P⁻¹) * ((mulLeftRightEquiv hP hI) M)) = 0
              rw [hM_eq, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc V.1 P⁻¹ P,
                Matrix.nonsing_inv_mul P hunitP, Matrix.mul_one]
              exact V.2 M hM
            refine ⟨htr_mem, ?_⟩
            have hV_ann : ∀ y ∈ H, V.1.mulVec y = 0 := by
              intro y hy
              have hmem : colEvalMap S.dir y ∈ SH := ⟨y, hy, rfl⟩
              rw [hSH_eq] at hmem
              obtain ⟨u, _, hu_eq⟩ := hmem
              have hev := congrArg (fun f : traceOrth S.dir →ₗ[F] (Fin p → F) => f V) hu_eq
              have h0 : φ V = 0 := hV
              change (rankOneLeft φ u) V = V.1.mulVec y at hev
              simp only [rankOneLeft, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
                h0, zero_smul] at hev
              exact hev.symm
            have hcol_zero : ∀ k : Fin n, k ≠ ⟨0, hn_pos⟩ → (V.1 * P⁻¹).col k = 0 := by
              intro k hk
              let y : Fin n → F := P⁻¹.mulVec (Pi.single k 1)
              have hy_H : y ∈ H := by
                rw [hP_ann]
                have hPy : P.mulVec y = Pi.single k 1 := by
                  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hunitP, Matrix.one_mulVec]
                rw [hPy]
                simp [hk]
              ext i
              have hi := congrFun (hV_ann y hy_H) i
              rw [show y = P⁻¹.mulVec (Pi.single k 1) from rfl, Matrix.mulVec_mulVec,
                Matrix.mulVec_single, op_smul_eq_smul, one_smul] at hi
              exact hi
            ext i k
            by_cases hk : k = ⟨0, hn_pos⟩
            · subst hk; simp [Matrix.vecMulVec_apply, e₀]
            · have hc := congrFun (hcol_zero k hk) i
              simpa [Matrix.vecMulVec_apply, e₀, hk] using hc
          let H' : Submodule F (Fin p → F) :=
            { carrier := { w : Fin p → F | Matrix.vecMulVec w e₀ ∈ traceOrth S'.dir }
              zero_mem' := by simp
              add_mem' := fun {w₁ w₂} hw₁ hw₂ => by
                change Matrix.vecMulVec (w₁ + w₂) e₀ ∈ traceOrth S'.dir
                have hEq : Matrix.vecMulVec (w₁ + w₂) e₀ =
                    Matrix.vecMulVec w₁ e₀ + Matrix.vecMulVec w₂ e₀ := by
                  ext i j; simp [Matrix.vecMulVec_apply, add_mul]
                rw [hEq]
                exact (traceOrth S'.dir).add_mem hw₁ hw₂
              smul_mem' := fun c {w} hw => by
                change Matrix.vecMulVec (c • w) e₀ ∈ traceOrth S'.dir
                have hEq : Matrix.vecMulVec (c • w) e₀ = c • Matrix.vecMulVec w e₀ := by
                  ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
                rw [hEq]
                exact (traceOrth S'.dir).smul_mem c hw }
          let injMap : LinearMap.ker φ →ₗ[F] H' :=
            { toFun := fun ⟨V, hV⟩ => ⟨fun i => (V.1 * P⁻¹) i ⟨0, hn_pos⟩, by
                obtain ⟨hm, heq⟩ := hker_V' V hV
                simpa [H', ← heq] using hm⟩
              map_add' := fun ⟨V₁, _⟩ ⟨V₂, _⟩ => Subtype.ext (by
                ext i; simp [Matrix.add_mul])
              map_smul' := fun c ⟨V, _⟩ => Subtype.ext (by
                ext i; simp [Matrix.smul_mul]) }
          have hinj : Function.Injective injMap := by
            rintro ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩ hEq
            have hcol : (fun i => (V₁.1 * P⁻¹) i ⟨0, hn_pos⟩) =
                (fun i => (V₂.1 * P⁻¹) i ⟨0, hn_pos⟩) := congrArg Subtype.val hEq
            have hmat : V₁.1 * P⁻¹ = V₂.1 * P⁻¹ := by
              rw [(hker_V' V₁ hV₁).2, (hker_V' V₂ hV₂).2, hcol]
            have hV_eq : V₁.1 = V₂.1 := by
              have h1 := congrArg (fun M => M * P) hmat
              simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP] using h1
            exact Subtype.ext (Subtype.ext hV_eq)
          have hH'_dim_ge : p - 1 ≤ Module.finrank F H' := by
            have := LinearMap.finrank_le_finrank_of_injective hinj
            omega
          have hS'_dim : S'.dim = S.dim := S.dim_mapLR hP hI
          have htr'_dim : Module.finrank F (traceOrth S'.dir) = p :=
            finrank_traceOrth_eq_p (hS'_dim.trans hdim) hn
          have hH'_le_p : Module.finrank F H' ≤ p := by
            have := Submodule.finrank_le H'
            rwa [Module.finrank_pi, Fintype.card_fin] at this
          have hH'_ne_top : H' ≠ ⊤ := by
            intro htop
            have htr_sub_H : LinearMap.range (outerLeftLinear e₀ :
                (Fin p → F) →ₗ[F] Matrix (Fin p) (Fin n) F) ≤ traceOrth S'.dir := by
              rintro _ ⟨w, rfl⟩
              have hw : w ∈ H' := by rw [htop]; trivial
              exact hw
            have htr_eq_H : traceOrth S'.dir = LinearMap.range
                (outerLeftLinear e₀ : (Fin p → F) →ₗ[F] Matrix (Fin p) (Fin n) F) := by
              have he₀ : e₀ ≠ 0 := by
                intro h0; have h1 := congrFun h0 ⟨0, hn_pos⟩; simp [e₀] at h1
              apply (Submodule.eq_of_le_of_finrank_eq htr_sub_H ?_).symm
              rw [htr'_dim, LinearMap.finrank_range_of_inj (outerLeftLinear_injective he₀),
                Module.finrank_pi, Fintype.card_fin]
            apply hSH_bot
            rw [Submodule.eq_bot_iff]
            rintro _ ⟨y, hy, rfl⟩
            ext ⟨V, hV⟩ i
            have hV' : V * P⁻¹ ∈ traceOrth S'.dir := by
              rintro _ ⟨M, hM, rfl⟩
              have hM_eq : (mulLeftRightEquiv hP hI) M = P * M * (1 : Matrix (Fin p) (Fin p) F) := rfl
              change Matrix.trace ((V * P⁻¹) * ((mulLeftRightEquiv hP hI) M)) = 0
              rw [hM_eq, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc V P⁻¹ P,
                Matrix.nonsing_inv_mul P hunitP, Matrix.mul_one]
              exact hV M hM
            rw [htr_eq_H] at hV'
            obtain ⟨w, hw⟩ := hV'
            have hPy0 : (P.mulVec y) ⟨0, hn_pos⟩ = 0 := (hP_ann y).mp hy
            have h0 : (V * P⁻¹).mulVec (P.mulVec y) = 0 := by
              rw [← hw]
              change (Matrix.vecMulVec w e₀).mulVec (P.mulVec y) = 0
              rw [vecMulVec_mulVec, dotProduct_comm, dotProduct_single, mul_one, hPy0, zero_smul]
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP,
              Matrix.mul_one] at h0
            exact congrFun h0 i
          have hH'_dim : Module.finrank F H' = p - 1 := by
            have hlt : Module.finrank F H' < p :=
              lt_of_le_of_ne hH'_le_p fun heq => hH'_ne_top (Submodule.eq_top_of_finrank_eq (by
                simpa [Module.finrank_pi, Fintype.card_fin] using heq))
            omega
          obtain ⟨z₀, hz₀_ne, hz₀_iff⟩ := dual_hyperplane_annihilator H' hH'_dim hp_pos
          obtain ⟨Q, hQ, hQz₀⟩ := exists_gl_cols_orth_at_nonzero hz₀_ne ⟨0, hp_pos⟩
          let I' : Matrix (Fin n) (Fin n) F := 1
          have hI' : I'.det ≠ 0 := by simp [I']
          let S'' : AffMatSubspace F n p := S'.mapLR hI' hQ
          have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
          have hS''_lin : ∀ M, S''.mem M ↔ M ∈ S''.dir := by
            intro M
            rw [S'.mem_mapLR_iff, show I'⁻¹ = 1 by simp [I'], Matrix.one_mul, hS'_lin]
            constructor
            · intro hM
              exact ⟨M * Q⁻¹, hM, by
                change (1 : Matrix (Fin n) (Fin n) F) * (M * Q⁻¹) * Q = M
                rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hunitQ, Matrix.mul_one]⟩
            · rintro ⟨X, hX, rfl⟩
              change ((1 : Matrix (Fin n) (Fin n) F) * X * Q) * Q⁻¹ ∈ S'.dir
              rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
              exact hX
          have hS''_row0 : ∀ M ∈ S''.dir, ∀ j : Fin p, j ≠ ⟨0, hp_pos⟩ →
              M ⟨0, hn_pos⟩ j = 0 := by
            rintro _ ⟨M', hM', rfl⟩ j hj
            change (I' * M' * Q) ⟨0, hn_pos⟩ j = 0
            rw [Matrix.one_mul]
            have hcol_mem : Q.col j ∈ H' := by
              rw [hz₀_iff]
              have h1 := congrFun hQz₀ j
              have hdot : Q.col j ⬝ᵥ z₀ = Qᵀ.mulVec z₀ j := by
                simp [Matrix.mulVec, dotProduct, mul_comm]
              rw [hdot, h1]
              simp [hj]
            have htr0 := hcol_mem M' hM'
            rw [trace_vecMulVec_mul] at htr0
            simpa [e₀, Matrix.mulVec_single, dotProduct, Matrix.transpose_apply,
              Matrix.mul_apply, mul_comm] using htr0
          let n₁ := n - 1
          let p₁ := p - 1
          let eRow : Fin n ≃ Fin (n₁ + 1) := finCongr (by omega)
          let eCol : Fin p ≃ Fin (p₁ + 1) := finCongr (by omega)
          let reidx : Matrix (Fin n) (Fin p) F ≃ₗ[F] Matrix (Fin (n₁ + 1)) (Fin (p₁ + 1)) F :=
            Matrix.reindexLinearEquiv F F eRow eCol
          let S''' : AffMatSubspace F (n₁ + 1) (p₁ + 1) :=
            ⟨reidx S''.base, S''.dir.map reidx.toLinearMap⟩
          have hS'''_lin : ∀ M, S'''.mem M ↔ M ∈ S'''.dir := by
            intro M
            rw [AffMatSubspace.mem, Submodule.mem_map]
            have hbase''' : S'''.base ∈ S'''.dir := by
              refine ⟨S''.base, (hS''_lin S''.base).mp S''.base_mem, rfl⟩
            constructor
            · rintro ⟨X, hX, hEq⟩
              have hM_eq : M = reidx S''.base + reidx X := by
                have := congrArg (fun Z => reidx S''.base + Z) hEq.symm
                simpa [S'''] using this
              rw [hM_eq]
              exact ⟨S''.base + X, S''.dir.add_mem ((hS''_lin S''.base).mp S''.base_mem) hX,
                map_add _ _ _⟩
            · rintro ⟨X, hX, rfl⟩
              exact ⟨X - S''.base, S''.dir.sub_mem hX ((hS''_lin S''.base).mp S''.base_mem), by
                rw [map_sub]; abel⟩
          have hS'''_le : RankLe S''' n₁ := by
            intro M hM
            rw [hS'''_lin] at hM
            obtain ⟨M₀, hM₀, rfl⟩ := hM
            have hle_M₀ := S'.rankLe_mapLR hI' hQ (S.rankLe_mapLR hP hI hle) M₀ ((hS''_lin M₀).mpr hM₀)
            simpa [reidx, Matrix.rank_reindex, n₁] using hle_M₀
          have hS'''_dim : S'''.dim = n₁ * (p₁ + 1) := by
            have h1 : S'''.dim = S''.dim := LinearEquiv.finrank_map_eq reidx S''.dir
            have h2 : S''.dim = S'.dim := S'.dim_mapLR hI' hQ
            have h3 : S'.dim = S.dim := S.dim_mapLR hP hI
            have hp1_eq : p₁ + 1 = p := by omega
            rw [h1, h2, h3, hdim, hp1_eq]
          have hS'''_row0 : ∀ M ∈ S'''.dir, ∀ j : Fin p₁, M 0 j.succ = 0 := by
            rintro _ ⟨M₀, hM₀, rfl⟩ j
            have hne0 : eCol.symm j.succ ≠ ⟨0, hp_pos⟩ := by
              intro h; have := congrArg Fin.val h; simp [eCol] at this
            have h0_eq : eRow.symm 0 = ⟨0, hn_pos⟩ := Fin.ext rfl
            simpa [reidx, h0_eq] using hS''_row0 M₀ hM₀ (eCol.symm j.succ) hne0
          have hall0 := isAlgClosed_caseB_contradiction (by omega) (by omega) (by omega)
            hS'''_lin hS'''_le hS'''_dim hS'''_row0
          have h_all_row0_S'' : ∀ M ∈ S''.dir, ∀ j : Fin p, M ⟨0, hn_pos⟩ j = 0 := by
            intro M hM j
            have h0_eq : eRow.symm 0 = ⟨0, hn_pos⟩ := Fin.ext rfl
            have h := hall0 (reidx M) ⟨M, hM, rfl⟩ (eCol j)
            simpa [reidx, h0_eq] using h
          have h_all_row0_S' : ∀ M ∈ S'.dir, ∀ j : Fin p, M ⟨0, hn_pos⟩ j = 0 := by
            intro M hM j
            have hMQ : I' * M * Q ∈ S''.dir := ⟨M, hM, rfl⟩
            have hj_eq : ∀ k : Fin p, (M * Q) ⟨0, hn_pos⟩ k = 0 := by
              intro k; simpa [I'] using h_all_row0_S'' (I' * M * Q) hMQ k
            have hM_eq : M = (M * Q) * Q⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
            rw [hM_eq, Matrix.mul_apply]
            exact Finset.sum_eq_zero fun k _ => by rw [hj_eq k, zero_mul]
          have htr_sub_S' : LinearMap.range (outerLeftLinear e₀ :
              (Fin p → F) →ₗ[F] Matrix (Fin p) (Fin n) F) ≤ traceOrth S'.dir := by
            rintro _ ⟨w, rfl⟩ M hM
            dsimp only [outerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk]
            rw [trace_vecMulVec_mul]
            have h0 : Mᵀ.mulVec e₀ = 0 := by
              ext j
              change (Mᵀ.mulVec (Pi.single ⟨0, hn_pos⟩ 1)) j = 0
              rw [Matrix.mulVec_single, op_smul_eq_smul, one_smul]
              exact h_all_row0_S' M hM j
            rw [h0, zero_dotProduct]
          have htr_eq_S' : traceOrth S'.dir = LinearMap.range
              (outerLeftLinear e₀ : (Fin p → F) →ₗ[F] Matrix (Fin p) (Fin n) F) := by
            have he₀ : e₀ ≠ 0 := by
              intro h0; have h1 := congrFun h0 ⟨0, hn_pos⟩; simp [e₀] at h1
            apply (Submodule.eq_of_le_of_finrank_eq htr_sub_S' ?_).symm
            rw [htr'_dim, LinearMap.finrank_range_of_inj (outerLeftLinear_injective he₀),
              Module.finrank_pi, Fintype.card_fin]
          apply hSH_bot
          rw [Submodule.eq_bot_iff]
          rintro _ ⟨y, hy, rfl⟩
          ext ⟨V, hV⟩ i
          have hV' : V * P⁻¹ ∈ traceOrth S'.dir := by
            rintro _ ⟨M, hM, rfl⟩
            have hM_eq : (mulLeftRightEquiv hP hI) M = P * M * (1 : Matrix (Fin p) (Fin p) F) := rfl
            change Matrix.trace ((V * P⁻¹) * ((mulLeftRightEquiv hP hI) M)) = 0
            rw [hM_eq, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc V P⁻¹ P,
              Matrix.nonsing_inv_mul P hunitP, Matrix.mul_one]
            exact hV M hM
          rw [htr_eq_S'] at hV'
          obtain ⟨w, hw⟩ := hV'
          have hPy0 : (P.mulVec y) ⟨0, hn_pos⟩ = 0 := (hP_ann y).mp hy
          have h0 : (V * P⁻¹).mulVec (P.mulVec y) = 0 := by
            rw [← hw]
            change (Matrix.vecMulVec w e₀).mulVec (P.mulVec y) = 0
            rw [vecMulVec_mulVec, dotProduct_comm, dotProduct_single, mul_one, hPy0, zero_smul]
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP,
            Matrix.mul_one] at h0
          exact congrFun h0 i
        · obtain ⟨Q_inv, hQ_inv, hQx⟩ := exists_gl_mulVec_single_eq hx ⟨0, hp_pos⟩
          let Q : Matrix (Fin p) (Fin p) F := Q_inv⁻¹
          have hQ : Q.det ≠ 0 := det_nonsing_inv_ne_zero hQ_inv
          have hunitQ_inv : IsUnit Q_inv.det := isUnit_iff_ne_zero.mpr hQ_inv
          have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
          let S' : AffMatSubspace F n p := S.mapLR hP hQ
          have hS'_lin : ∀ M, S'.mem M ↔ M ∈ S'.dir := by
            intro M
            rw [S.mem_mapLR_iff, hS_lin]
            constructor
            · intro hM
              exact ⟨P⁻¹ * M * Q⁻¹, hM, by
                change P * (P⁻¹ * M * Q⁻¹) * Q = M
                calc P * (P⁻¹ * M * Q⁻¹) * Q
                    = (P * P⁻¹) * M * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
                  _ = M := by
                    rw [Matrix.mul_nonsing_inv P hunitP, Matrix.one_mul,
                      Matrix.nonsing_inv_mul Q hunitQ, Matrix.mul_one]⟩
            · rintro ⟨X, hX, rfl⟩
              have hEqX : P⁻¹ * (P * X * Q) * Q⁻¹ = X := by
                calc P⁻¹ * (P * X * Q) * Q⁻¹
                    = (P⁻¹ * P) * X * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
                  _ = X := by
                    rw [Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul,
                      Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
              change P⁻¹ * (P * X * Q) * Q⁻¹ ∈ S.dir
              rwa [hEqX]
          have hS'_le : ∀ M ∈ S'.dir, M.rank ≤ n - 1 := fun M hM =>
            S.rankLe_mapLR hP hQ hle M ((hS'_lin M).mpr hM)
          have hA_orth : ∀ V' ∈ traceOrth S'.dir, ∀ z : Fin n → F, z ⟨0, hn_pos⟩ = 0 →
              V'.mulVec z ∈ Submodule.span F {Pi.single (⟨0, hp_pos⟩ : Fin p) (1 : F)} := by
            intro V' hV' z hz0
            let y : Fin n → F := P⁻¹.mulVec z
            have hy_H : y ∈ H := by
              rw [hP_ann]
              have hPy : P.mulVec y = z := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hunitP, Matrix.one_mulVec]
              rwa [hPy]
            let V : Matrix (Fin p) (Fin n) F := Q * V' * P
            have hV : V ∈ traceOrth S.dir := by
              intro M hM
              have hMQ : P * M * Q ∈ S'.dir := ⟨M, hM, rfl⟩
              have htr := hV' (P * M * Q) hMQ
              have hcyc : Matrix.trace (V * M) = Matrix.trace (V' * (P * M * Q)) := by
                calc Matrix.trace ((Q * V' * P) * M)
                    = Matrix.trace (Q * (V' * P * M)) := by simp [Matrix.mul_assoc]
                  _ = Matrix.trace ((V' * P * M) * Q) := Matrix.trace_mul_comm Q _
                  _ = Matrix.trace (V' * (P * M * Q)) := by simp [Matrix.mul_assoc]
              rwa [hcyc]
            have hmem : colEvalMap S.dir y ∈ SH := ⟨y, hy_H, rfl⟩
            rw [hSH_eq] at hmem
            obtain ⟨φ, _, hφeq⟩ := hmem
            have hev := congrArg (fun f : traceOrth S.dir →ₗ[F] (Fin p → F) => f ⟨V, hV⟩) hφeq
            have hV_span : V.mulVec y ∈ Submodule.span F {x} := by
              change φ ⟨V, hV⟩ • x = (colEval S.dir y) ⟨V, hV⟩ at hev
              rw [show V.mulVec y = (colEval S.dir y) ⟨V, hV⟩ from rfl, ← hev]
              exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
            rw [Submodule.mem_span_singleton] at hV_span ⊢
            obtain ⟨c, hc⟩ := hV_span
            refine ⟨c, ?_⟩
            have hVz : V'.mulVec z = Q_inv.mulVec (V.mulVec y) := by
              have hPV : V.mulVec y = Q.mulVec (V'.mulVec z) := by
                simp only [V, y, Matrix.mulVec_mulVec]
                rw [Matrix.mul_assoc (Q * V') P P⁻¹, Matrix.mul_nonsing_inv P hunitP, Matrix.mul_one]
              rw [hPV, Matrix.mulVec_mulVec]
              have hQQ : Q_inv * Q = 1 := Matrix.mul_nonsing_inv Q_inv hunitQ_inv
              rw [hQQ, Matrix.one_mulVec]
            rw [hVz, ← hc, Matrix.mulVec_smul, hQx]
          rcases isAlgClosed_caseA_outcome hn2 hnp hS'_le hA_orth with hrow | ⟨rfl, hcol⟩
          · left
            refine ⟨Pᵀ.mulVec (Pi.single ⟨0, hn_pos⟩ 1), ?_, fun M hM => ?_⟩
            · intro h0
              have h1 := congrArg (fun z => (Pᵀ)⁻¹.mulVec z) h0
              have hunitPT : IsUnit Pᵀ.det := isUnit_iff_ne_zero.mpr (by simpa using hP)
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hunitPT, Matrix.one_mulVec,
                Matrix.mulVec_zero] at h1
              have h2 := congrFun h1 ⟨0, hn_pos⟩
              simp at h2
            · rw [hS_lin] at hM
              have hM' : P * M * Q ∈ S'.dir := ⟨M, hM, rfl⟩
              have h0_eq : (P * M * Q)ᵀ.mulVec (Pi.single ⟨0, hn_pos⟩ 1) = 0 := by
                ext j
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
                rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
                · simp [hrow _ hM' j]
                · intro i _ hi; simp [hi]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hM_mul : P * M = (P * M * Q) * Q⁻¹ := by
                rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
              have hPM : (P * M)ᵀ.mulVec (Pi.single ⟨0, hn_pos⟩ 1) = 0 := by
                rw [hM_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, h0_eq, Matrix.mulVec_zero]
              rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
              exact hPM
          · right
            refine ⟨rfl, x, hx, fun M hM => ?_⟩
            rw [hS_lin] at hM
            have hM' : P * M * Q ∈ S'.dir := ⟨M, hM, rfl⟩
            have h0_col : (P * M * Q).mulVec (Pi.single ⟨0, hp_pos⟩ 1) = 0 := by
              ext i
              simp [Matrix.mulVec_single, hcol _ hM' i]
            have hQ_col : Q.mulVec (Pi.single ⟨0, hp_pos⟩ 1) = x := by
              rw [← hQx, Matrix.mulVec_mulVec]
              have hQQ : Q * Q_inv = 1 := Matrix.nonsing_inv_mul Q_inv hunitQ_inv
              rw [hQQ, Matrix.one_mulVec]
            have hstep : (P * M * Q).mulVec (Pi.single ⟨0, hp_pos⟩ 1) = P.mulVec (M.mulVec x) := by
              calc (P * M * Q).mulVec (Pi.single ⟨0, hp_pos⟩ 1)
                  = (P * M).mulVec (Q.mulVec (Pi.single ⟨0, hp_pos⟩ 1)) :=
                    (Matrix.mulVec_mulVec _ _ _).symm
                _ = (P * M).mulVec x := by rw [hQ_col]
                _ = P.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
            rw [hstep] at h0_col
            have h1 := congrArg (fun w => P⁻¹.mulVec w) h0_col
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hunitP, Matrix.one_mulVec,
              Matrix.mulVec_zero] at h1
            exact h1

private theorem all_comb_det_zero_in_algClosure {F : Type*} [Field F] {n p d : Nat}
    (hn : 1 ≤ n) (hF : HasAtLeastCard F (n + 1)) (_hnp : n ≤ p)
    {S : AffMatSubspace F n p} (hle : RankLe S (n - 1))
    (basisMat : Fin d → Matrix (Fin n) (Fin p) F)
    (hbasis : ∀ i : Fin d, basisMat i ∈ S.dir) :
    ∀ (m : Nat), m ≤ d → ∀ (c : Fin d → AlgebraicClosure F)
      (_ : ∀ i : Fin d, m ≤ i.val → ∃ x : F, c i = algebraMap F (AlgebraicClosure F) x)
      (colIdx : Fin n → Fin p) (_ : Function.Injective colIdx),
      ((S.base.map (algebraMap F (AlgebraicClosure F)) +
        ∑ i : Fin d, c i • (basisMat i).map (algebraMap F (AlgebraicClosure F))).submatrix
          id colIdx).det = 0 := by
  classical
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  intro m
  induction m with
  | zero =>
    intro _ c hc colIdx hinj
    choose x hx using fun i : Fin d => hc i (Nat.zero_le i.val)
    let M_F : Matrix (Fin n) (Fin p) F := S.base + ∑ i : Fin d, x i • basisMat i
    have hM_mem : S.mem M_F := S.add_mem (Submodule.sum_mem _ fun i _ => S.dir.smul_mem _ (hbasis i))
    have hM_rk : M_F.rank < n := by have hle_M := hle M_F hM_mem; omega
    have hdetF : (M_F.submatrix id colIdx).det = 0 := by
      by_contra hne
      have hge := rank_ge_of_invertible_submatrix id colIdx hne
      omega
    have hEq : (S.base.map ι + ∑ i : Fin d, c i • (basisMat i).map ι).submatrix id colIdx =
        (M_F.submatrix id colIdx).map ι := by
      dsimp only [K, ι]
      ext r s
      simp only [Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, M_F, hx, map_add, map_sum, map_mul]
    rw [hEq, show ((M_F.submatrix id colIdx).map ι).det = ι (M_F.submatrix id colIdx).det from
      (RingHom.map_det ι _).symm, hdetF, map_zero]
  | succ m ih =>
    intro hm1 c hc colIdx hinj
    let k₀ : Fin d := ⟨m, hm1⟩
    let A₀ : Matrix (Fin n) (Fin p) K :=
      S.base.map ι + ∑ i ∈ Finset.univ.erase k₀, c i • (basisMat i).map ι
    let V₀ : Matrix (Fin n) (Fin p) K := (basisMat k₀).map ι
    let P : Polynomial K := (linearPolyMat (A₀.submatrix id colIdx) (V₀.submatrix id colIdx)).det
    have hdeg : P.natDegree < n + 1 := by
      have h1 := natDegree_det_le_of_entry_le_one
        (linearPolyMat (A₀.submatrix id colIdx) (V₀.submatrix id colIdx))
        (natDegree_linearPolyMat_le_one _ _)
      dsimp only [P]; omega
    have heval : ∀ t : F, P.eval (ι t) = 0 := by
      intro t
      dsimp only [P]
      rw [eval_det_linearPolyMat]
      have hsub : A₀.submatrix id colIdx + ι t • V₀.submatrix id colIdx =
          (A₀ + ι t • V₀).submatrix id colIdx := by ext i j; simp
      rw [hsub]
      let c' : Fin d → K := Function.update c k₀ (ι t)
      have hc' : ∀ i : Fin d, m ≤ i.val → ∃ x : F, c' i = ι x := by
        intro i hi
        by_cases hik : i = k₀
        · subst hik; exact ⟨t, by simp [c']⟩
        · have hne : i.val ≠ m := fun h => hik (Fin.ext h)
          dsimp only [c']
          rw [Function.update_of_ne hik]
          exact hc i (by omega)
      have hsum_eq : S.base.map ι + ∑ i : Fin d, c' i • (basisMat i).map ι = A₀ + ι t • V₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hrest : ∑ i ∈ Finset.univ.erase k₀, c' i • (basisMat i).map ι =
            ∑ i ∈ Finset.univ.erase k₀, c i • (basisMat i).map ι := by
          refine Finset.sum_congr rfl fun i hi => ?_
          dsimp only [c']
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [c', Function.update_self, A₀, V₀]
        abel
      rw [← hsum_eq]
      exact ih (by omega) c' hc' colIdx hinj
    have hP0 : P = 0 := by
      by_contra hPne
      obtain ⟨s, hs⟩ := hF
      have hsub : s.image ι ⊆ P.roots.toFinset := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨t, _, rfl⟩ := hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact heval t
      have h1 : s.card = (s.image ι).card :=
        (Finset.card_image_of_injective s (RingHom.injective ι)).symm
      have h2 := Finset.card_le_card hsub
      have h3 := Multiset.toFinset_card_le P.roots
      have h4 := Polynomial.card_roots' P
      omega
    have hsplit : S.base.map ι + ∑ i : Fin d, c i • (basisMat i).map ι = A₀ + c k₀ • V₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [A₀, V₀]
      abel
    rw [hsplit]
    have hev := congrArg (fun Q => Q.eval (c k₀)) hP0
    simp only [P, Polynomial.eval_zero, eval_det_linearPolyMat] at hev
    have hsub : A₀.submatrix id colIdx + c k₀ • V₀.submatrix id colIdx =
        (A₀ + c k₀ • V₀).submatrix id colIdx := by ext i j; simp
    rwa [← hsub]

private theorem exists_homog_sol_of_map_eq_zero {F : Type*} [Field F] {R C : Nat}
    (M : Matrix (Fin R) (Fin C) F) {v : Fin C → AlgebraicClosure F} (hv : v ≠ 0)
    (hMv : (M.map (algebraMap F (AlgebraicClosure F))).mulVec v = 0) :
    ∃ w : Fin C → F, w ≠ 0 ∧ M.mulVec w = 0 := by
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hMrk_lt : M.rank < C := by
    by_cases hCR : C ≤ R
    · by_contra hge
      have hMT_rk : C ≤ Mᵀ.rank := by
        have := Matrix.rank_transpose M
        omega
      by_cases hall : ∀ colIdx : Fin C → Fin R, Function.Injective colIdx →
          (Mᵀ.submatrix id colIdx).det = 0
      · have hlt := rank_lt_of_all_submatrix_det_zero hCR Mᵀ hall
        omega
      · push Not at hall
        obtain ⟨colIdx, _, hdet⟩ := hall
        have hdetK : ((M.map ι)ᵀ.submatrix id colIdx).det ≠ 0 := by
          have hEq : (M.map ι)ᵀ.submatrix id colIdx = (Mᵀ.submatrix id colIdx).map ι := by
            ext i j; simp
          rw [hEq, show ((Mᵀ.submatrix id colIdx).map ι).det = ι (Mᵀ.submatrix id colIdx).det from
            (RingHom.map_det ι _).symm, map_ne_zero]
          exact hdet
        have hK_rk : C ≤ (M.map ι)ᵀ.rank := rank_ge_of_invertible_submatrix id colIdx hdetK
        have hK_rk' : (M.map ι).rank = C :=
          le_antisymm (matrix_rank_le_cols _) (by simpa [Matrix.rank_transpose] using hK_rk)
        have hker : LinearMap.ker (M.map ι).mulVecLin = ⊥ := by
          have hnr := LinearMap.finrank_range_add_finrank_ker (M.map ι).mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hnr
          change (M.map ι).rank + Module.finrank K (LinearMap.ker (M.map ι).mulVecLin) = C at hnr
          rw [hK_rk'] at hnr
          exact Submodule.finrank_eq_zero.mp (by omega)
        have hv_mem : v ∈ LinearMap.ker (M.map ι).mulVecLin := hMv
        rw [hker, Submodule.mem_bot] at hv_mem
        exact hv hv_mem
    · have h1 := matrix_rank_le_rows M
      omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    have hnr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hnr
    change M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = C at hnr
    rw [hbot, finrank_bot, add_zero] at hnr
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨w, hw_ne, hw_mem⟩

/-- **Large-Field Descent (`Section 3.4`, `|F| > n`):**
If `|F| ≥ n + 1`, `1 ≤ n ≤ p`, `RankLe S (n - 1)`, and `S.dim = (n - 1) * p`, then
all matrices in `S` either share a nonzero left annihilator or have `n = p` and share a nonzero
right annihilator. -/
theorem affineDieudonne_classification_hasAtLeastCard_succ {F : Type*} [Field F]
    {n p : Nat} (hn : 1 ≤ n) (hnp : n ≤ p) (hF : HasAtLeastCard F (n + 1))
    {S : AffMatSubspace F n p} (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
    (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0) := by
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  let d := S.dim
  let b : Module.Basis (Fin d) F S.dir :=
    (Module.finBasis F S.dir).reindex (Fintype.equivFinOfCardEq (by simp [d, AffMatSubspace.dim]))
  let basisMat : Fin d → Matrix (Fin n) (Fin p) F := fun i => (b i).1
  let SK : AffMatSubspace K n p :=
    ⟨S.base.map ι, Submodule.span K (Set.range fun i : Fin d => (basisMat i).map ι)⟩
  have hSK_le : RankLe SK (n - 1) := by
    intro M hM
    rw [AffMatSubspace.mem, Submodule.mem_span_range_iff_exists_fun] at hM
    obtain ⟨c, hc⟩ := hM
    have hM_eq : M = S.base.map ι + ∑ i : Fin d, c i • (basisMat i).map ι := by
      have h1 : M - S.base.map ι = ∑ i : Fin d, c i • (basisMat i).map ι := by
        simpa [SK] using hc.symm
      calc M = S.base.map ι + (M - S.base.map ι) := (add_sub_cancel _ _).symm
        _ = S.base.map ι + ∑ i : Fin d, c i • (basisMat i).map ι := by rw [h1]
    rw [hM_eq]
    have hlt : (S.base.map ι + ∑ i : Fin d, c i • (basisMat i).map ι).rank < n := by
      apply rank_lt_of_all_submatrix_det_zero hnp
      intro colIdx hinj
      exact all_comb_det_zero_in_algClosure hn hF hnp hle basisMat (fun i => (b i).2)
        d le_rfl c (fun i hi => absurd hi (by have := i.isLt; omega)) colIdx hinj
    omega
  have hli_K : LinearIndependent K (fun i : Fin d => (basisMat i).map ι) := by
    let B : Matrix (Fin d) (Fin (n * p)) F :=
      Matrix.of fun i k =>
        basisMat i (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hli_F : LinearIndependent F (fun i : Fin d => B.row i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hmat0 : ∑ j : Fin d, c j • (b j).1 = 0 := by
        ext r s
        have hrs := congrFun hc (finProdFinEquiv (r, s))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          B, Matrix.of_apply, finProdFinEquiv.symm_apply_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at hrs ⊢
        exact hrs
      have hsub0 : ∑ j : Fin d, c j • b j = 0 := Subtype.ext (by
        simpa [AddSubmonoidClass.coe_finsetSum] using hmat0)
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsub0 i
    have hBrk : B.rank = d := rank_eq_height_of_linearIndependent_rows hli_F
    have hd_le : d ≤ n * p := by
      have h1 := Submodule.finrank_le S.dir
      simpa [d, AffMatSubspace.dim, Module.finrank_matrix, Fintype.card_fin] using h1
    have hsub_det : ∃ colIdx : Fin d → Fin (n * p),
        Function.Injective colIdx ∧ (B.submatrix id colIdx).det ≠ 0 := by
      by_contra hno
      push Not at hno
      have hlt := rank_lt_of_all_submatrix_det_zero hd_le B hno
      omega
    obtain ⟨colIdx, _, hdet⟩ := hsub_det
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hK_mul : ((B.submatrix id colIdx).map ι)ᵀ.mulVec c = 0 := by
      ext s
      have hs := congrFun (congrFun hc (finProdFinEquiv.symm (colIdx s)).1)
        (finProdFinEquiv.symm (colIdx s)).2
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Matrix.map_apply, B, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.zero_apply, Pi.zero_apply] at hs ⊢
      rw [← hs]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdetK : ((B.submatrix id colIdx).map ι)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, show ((B.submatrix id colIdx).map ι).det =
        ι (B.submatrix id colIdx).det from (RingHom.map_det ι _).symm, map_ne_zero]
      exact hdet
    have hker_bot : ∀ v : Fin d → K, ((B.submatrix id colIdx).map ι)ᵀ.mulVec v = 0 → v = 0 := by
      intro v hv
      by_contra hv_ne
      exact hdetK (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩)
    intro i
    rw [hker_bot c hK_mul]; rfl
  have hSK_dim : SK.dim = (n - 1) * p := by
    change Module.finrank K (Submodule.span K (Set.range fun i : Fin d => (basisMat i).map ι)) = _
    rw [finrank_span_eq_card hli_K, Fintype.card_fin]
    exact hdim
  rcases affineDieudonne_classification_isAlgClosed hn hnp hSK_le hSK_dim with
    ⟨yK, hyK_ne, hyK_ann⟩ | ⟨rfl, xK, hxK_ne, hxK_ann⟩
  · left
    let sys : Matrix ((Unit ⊕ Fin d) × Fin p) (Fin n) F :=
      Matrix.of fun r i => match r.1 with
        | Sum.inl () => S.base i r.2
        | Sum.inr k => basisMat k i r.2
    have hsys : (sys.map ι).mulVec yK = 0 := by
      ext ⟨s, j⟩
      cases s with
      | inl _ =>
        have hM := congrFun (hyK_ann (S.base.map ι) SK.base_mem) j
        simpa [sys, Matrix.mulVec, dotProduct, Matrix.transpose_apply, SK] using hM
      | inr k =>
        have hM_mem : SK.mem (S.base.map ι + (basisMat k).map ι) :=
          SK.add_mem (Submodule.subset_span ⟨k, rfl⟩)
        have h0 := congrFun (hyK_ann (S.base.map ι) SK.base_mem) j
        have h1 := congrFun (hyK_ann _ hM_mem) j
        simp only [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply] at h1
        rw [h0] at h1
        simp only [Pi.zero_apply, zero_add] at h1
        simpa [sys, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1
    let eRow : (Unit ⊕ Fin d) × Fin p ≃ Fin (Fintype.card ((Unit ⊕ Fin d) × Fin p)) :=
      Fintype.equivFin ((Unit ⊕ Fin d) × Fin p)
    let sysFin : Matrix (Fin (Fintype.card ((Unit ⊕ Fin d) × Fin p))) (Fin n) F :=
      sys.reindex eRow (Equiv.refl _)
    have hsysFin : (sysFin.map (algebraMap F (AlgebraicClosure F))).mulVec yK = 0 := by
      ext r
      have hr := congrFun hsys (eRow.symm r)
      simpa [sysFin, Matrix.reindex_apply, Matrix.mulVec, dotProduct, K, ι] using hr
    obtain ⟨y, hy_ne, hy_sysFin⟩ := exists_homog_sol_of_map_eq_zero sysFin hyK_ne hsysFin
    refine ⟨y, hy_ne, fun M hM => ?_⟩
    have hM_eq : M = S.base + ∑ k : Fin d, (b.repr ⟨M - S.base, hM⟩ k) • basisMat k := by
      have hsub := congrArg Subtype.val (b.sum_repr ⟨M - S.base, hM⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsub
      calc M = S.base + (M - S.base) := by abel
        _ = S.base + ∑ k : Fin d, (b.repr ⟨M - S.base, hM⟩ k) • basisMat k := by rw [hsub]
    rw [hM_eq, Matrix.transpose_add, Matrix.add_mulVec, Matrix.transpose_sum,
      Matrix.sum_mulVec]
    have hB0 : S.baseᵀ.mulVec y = 0 := by
      ext j
      have hj := congrFun hy_sysFin (eRow (Sum.inl (), j))
      simpa [sysFin, sys, Matrix.reindex_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply] using hj
    have hBk0 : ∀ k : Fin d, (basisMat k)ᵀ.mulVec y = 0 := by
      intro k
      ext j
      have hj := congrFun hy_sysFin (eRow (Sum.inr k, j))
      simpa [sysFin, sys, Matrix.reindex_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply] using hj
    rw [hB0, zero_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, hBk0 k, smul_zero]
  · right
    refine ⟨rfl, ?_⟩
    let sys : Matrix ((Unit ⊕ Fin d) × Fin n) (Fin n) F :=
      Matrix.of fun r j => match r.1 with
        | Sum.inl () => S.base r.2 j
        | Sum.inr k => basisMat k r.2 j
    have hsys : (sys.map ι).mulVec xK = 0 := by
      ext ⟨s, i⟩
      cases s with
      | inl _ =>
        have hM := congrFun (hxK_ann (S.base.map ι) SK.base_mem) i
        simpa [sys, Matrix.mulVec, dotProduct, SK] using hM
      | inr k =>
        have hM_mem : SK.mem (S.base.map ι + (basisMat k).map ι) :=
          SK.add_mem (Submodule.subset_span ⟨k, rfl⟩)
        have h0 := congrFun (hxK_ann (S.base.map ι) SK.base_mem) i
        have h1 := congrFun (hxK_ann _ hM_mem) i
        simp only [Matrix.add_mulVec, Pi.add_apply] at h1
        rw [h0] at h1
        simp only [Pi.zero_apply, zero_add] at h1
        simpa [sys, Matrix.mulVec, dotProduct] using h1
    let eRow : (Unit ⊕ Fin d) × Fin n ≃ Fin (Fintype.card ((Unit ⊕ Fin d) × Fin n)) :=
      Fintype.equivFin ((Unit ⊕ Fin d) × Fin n)
    let sysFin : Matrix (Fin (Fintype.card ((Unit ⊕ Fin d) × Fin n))) (Fin n) F :=
      sys.reindex eRow (Equiv.refl _)
    have hsysFin : (sysFin.map (algebraMap F (AlgebraicClosure F))).mulVec xK = 0 := by
      ext r
      have hr := congrFun hsys (eRow.symm r)
      simpa [sysFin, Matrix.reindex_apply, Matrix.mulVec, dotProduct, K, ι] using hr
    obtain ⟨x, hx_ne, hx_sysFin⟩ := exists_homog_sol_of_map_eq_zero sysFin hxK_ne hsysFin
    refine ⟨x, hx_ne, fun M hM => ?_⟩
    have hM_eq : M = S.base + ∑ k : Fin d, (b.repr ⟨M - S.base, hM⟩ k) • basisMat k := by
      have hsub := congrArg Subtype.val (b.sum_repr ⟨M - S.base, hM⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsub
      calc M = S.base + (M - S.base) := by abel
        _ = S.base + ∑ k : Fin d, (b.repr ⟨M - S.base, hM⟩ k) • basisMat k := by rw [hsub]
    rw [hM_eq, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hB0 : S.base.mulVec x = 0 := by
      ext i
      have hi := congrFun hx_sysFin (eRow (Sum.inl (), i))
      simpa [sysFin, sys, Matrix.reindex_apply, Matrix.mulVec, dotProduct] using hi
    have hBk0 : ∀ k : Fin d, (basisMat k).mulVec x = 0 := by
      intro k
      ext i
      have hi := congrFun hx_sysFin (eRow (Sum.inr k, i))
      simpa [sysFin, sys, Matrix.reindex_apply, Matrix.mulVec, dotProduct] using hi
    rw [hB0, zero_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.smul_mulVec, hBk0 k, smul_zero]

/-! ## Section 3: Arbitrary-Field Hybrid Proof (`Theorem 2.1`, `Theorem 1.1`, Linear Safety) -/

private theorem case_C_affine {F : Type*} [Field F] {n p : Nat}
    (hn : 2 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p)
    (hC : ∀ y : Fin n → F, Module.finrank F (LinearMap.range (colEval S.dir y)) < p) :
    n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have htr_dim : Module.finrank F (traceOrth S.dir) = p := finrank_traceOrth_eq_p hdim hn1
  let SF : Submodule F (traceOrth S.dir →ₗ[F] (Fin p → F)) := LinearMap.range (colEvalMap S.dir)
  have hSF_rk : ∀ L ∈ SF, Module.finrank F (LinearMap.range L) ≤ 1 := by
    rintro _ ⟨y, rfl⟩
    change Module.finrank F (LinearMap.range (colEval S.dir y)) ≤ 1
    rcases colEval_rank_cases hn1 hnp hle hdim y with h0 | h1 | hp
    · rw [h0]; omega
    · exact h1.le
    · exact absurd hp (Nat.ne_of_lt (hC y))
  have hSF_ne : SF ≠ ⊥ := by
    intro hbot
    have htr_0 : ∀ V ∈ traceOrth S.dir, V = 0 := by
      intro V hV
      apply matrix_eq_zero_of_forall_mulVec
      intro y
      have hmem : colEvalMap S.dir y ∈ SF := ⟨y, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrArg (fun f : traceOrth S.dir →ₗ[F] (Fin p → F) => f ⟨V, hV⟩) hmem
    have htr_bot : traceOrth S.dir = ⊥ := by
      rw [Submodule.eq_bot_iff]
      exact htr_0
    rw [htr_bot, finrank_bot] at htr_dim
    omega
  rcases schur_rank_le_one SF hSF_ne hSF_rk with
    ⟨φ, _, hφ, hSF_eq⟩ | ⟨x, _, hx, hSF_eq⟩
  · exfalso
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro a _
      obtain ⟨V, hV⟩ : ∃ V, φ V ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hφ; ext V; exact hnone V
      refine ⟨(a * (φ V)⁻¹) • V, ?_⟩
      simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hV]
    have hker_dim : Module.finrank F (LinearMap.ker φ) = p - 1 := by
      have hnr := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_self, htr_dim] at hnr
      omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hker_dim; omega
    obtain ⟨V, hV_ker, hV_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hV_ann : ∀ y : Fin n → F, V.1.mulVec y = 0 := by
      intro y
      have hmem : colEvalMap S.dir y ∈ SF := ⟨y, rfl⟩
      rw [hSF_eq] at hmem
      obtain ⟨u, _, hu_eq⟩ := hmem
      have hev := congrArg (fun f : traceOrth S.dir →ₗ[F] (Fin p → F) => f V) hu_eq
      have h0 : φ V = 0 := hV_ker
      change (rankOneLeft φ u) V = V.1.mulVec y at hev
      simp only [rankOneLeft, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smulRight_apply,
        h0, zero_smul] at hev
      exact hev.symm
    exact hV_ne (Subtype.ext (matrix_eq_zero_of_forall_mulVec hV_ann))
  · let R : Submodule F (Matrix (Fin p) (Fin n) F) :=
      LinearMap.range (outerRightLinear x : (Fin n → F) →ₗ[F] Matrix (Fin p) (Fin n) F)
    have htr_sub : traceOrth S.dir ≤ R := by
      intro V hV
      have hcol : ∀ j : Fin n, ∃ c : F, V.col j = c • x := by
        intro j
        have hmem : colEvalMap S.dir (Pi.single j 1) ∈ SF := ⟨Pi.single j 1, rfl⟩
        rw [hSF_eq] at hmem
        obtain ⟨f, _, hf_eq⟩ := hmem
        have hev := congrArg (fun g : traceOrth S.dir →ₗ[F] (Fin p → F) => g ⟨V, hV⟩) hf_eq
        have hj_eq : V.col j = V.mulVec (Pi.single j 1) := by ext i; simp [Matrix.mulVec_single]
        rw [hj_eq, show V.mulVec (Pi.single j 1) = colEvalMap S.dir (Pi.single j 1) ⟨V, hV⟩ from rfl,
          ← hev]
        exact ⟨f ⟨V, hV⟩, rfl⟩
      choose c hc using hcol
      refine ⟨c, ?_⟩
      ext i j
      simpa [outerRightLinear, Matrix.vecMulVec_apply, mul_comm] using (congrFun (hc j) i).symm
    have hR_dim : Module.finrank F R = n := by
      rw [LinearMap.finrank_range_of_inj (outerRightLinear_injective hx),
        Module.finrank_pi, Fintype.card_fin]
    have hle_np : p ≤ n := by
      have := Submodule.finrank_mono htr_sub
      omega
    have hnp_eq : n = p := le_antisymm hnp hle_np
    subst hnp_eq
    refine ⟨rfl, x, hx, ?_⟩
    have htr_eq : traceOrth S.dir = R :=
      Submodule.eq_of_le_of_finrank_eq htr_sub (by rw [htr_dim, hR_dim])
    have hdir_iff : ∀ D : Matrix (Fin n) (Fin n) F, D ∈ S.dir ↔ D.mulVec x = 0 := by
      intro D
      rw [← traceOrth_traceOrth S.dir]
      constructor
      · intro hD
        apply dotProduct_eq_zero_of_forall_dotProduct
        intro w
        rw [dotProduct_comm, ← trace_mul_vecMulVec]
        have hw_mem : Matrix.vecMulVec x w ∈ traceOrth S.dir := by
          rw [htr_eq]; exact ⟨w, rfl⟩
        exact hD _ hw_mem
      · intro hDx V hV
        rw [htr_eq] at hV
        obtain ⟨w, rfl⟩ := hV
        change Matrix.trace (D * Matrix.vecMulVec x w) = 0
        rw [trace_mul_vecMulVec, hDx, zero_dotProduct]
    have hbase_ann : S.base.mulVec x = 0 := by
      by_contra hne0
      have hn_pos : 0 < n := by omega
      obtain ⟨Q, hQ, hQx⟩ := exists_gl_mulVec_eq_single hx ⟨0, hn_pos⟩
      obtain ⟨P, hP, hPBx⟩ := exists_gl_mulVec_single_eq hne0 ⟨0, hn_pos⟩
      have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
      have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
      let B : Matrix (Fin n) (Fin n) F := P * S.base * Q
      let U : Matrix (Fin n) (Fin n) F := P⁻¹ * (1 - B) * Q⁻¹
      have hU_mem : U ∈ S.dir := by
        rw [hdir_iff]
        have hBQ : B.mulVec (Pi.single ⟨0, hn_pos⟩ 1) = Pi.single ⟨0, hn_pos⟩ 1 := by
          dsimp only [B]
          rw [Matrix.mul_assoc P S.base Q, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQx, hPBx]
        have h1B : (1 - B).mulVec (Pi.single ⟨0, hn_pos⟩ 1) = 0 := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBQ, sub_self]
        have hQinv : Q⁻¹.mulVec x = Pi.single ⟨0, hn_pos⟩ 1 := by
          rw [← hQx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hunitQ, Matrix.one_mulVec]
        dsimp only [U]
        rw [Matrix.mul_assoc P⁻¹ (1 - B) Q⁻¹, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hQinv, h1B, Matrix.mulVec_zero]
      have hSU_eq : S.base + U = P⁻¹ * Q⁻¹ := by
        have hB : P⁻¹ * B * Q⁻¹ = S.base := by
          simp only [B, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P,
            Matrix.nonsing_inv_mul P hunitP, Matrix.one_mul, Matrix.mul_nonsing_inv Q hunitQ,
            Matrix.mul_one]
        calc S.base + U
            = P⁻¹ * B * Q⁻¹ + P⁻¹ * (1 - B) * Q⁻¹ := by rw [hB]
          _ = P⁻¹ * (B + (1 - B)) * Q⁻¹ := by
              rw [Matrix.mul_add, Matrix.add_mul]
          _ = P⁻¹ * Q⁻¹ := by simp
      have hSU_rk : (S.base + U).rank = n := by
        have hP_rk : P⁻¹.rank = (1 : Matrix (Fin n) (Fin n) F).rank := by
          have h := rank_mul_left_of_det_ne_zero (det_nonsing_inv_ne_zero hP)
            (1 : Matrix (Fin n) (Fin n) F)
          rwa [Matrix.mul_one] at h
        rw [hSU_eq, rank_mul_right_of_det_ne_zero _ (det_nonsing_inv_ne_zero hQ),
          hP_rk, Matrix.rank_one, Fintype.card_fin]
      have hle' := hle (S.base + U) (S.add_mem hU_mem)
      omega
    intro M hM
    rw [AffMatSubspace.mem, hdir_iff] at hM
    rw [Matrix.sub_mulVec, hbase_ann, sub_zero] at hM
    exact hM

private theorem rank_eq_succ_of_zeroLastCol_lastRow {F : Type*} [Field F] {n p : Nat}
    (hn : 2 ≤ n) (hnp : n ≤ p)
    {M : Matrix (Fin n) (Fin p) F}
    {C : Matrix (Fin (n - 1)) (Fin (p - 1)) F}
    (hC_rk : C.rank = n - 1)
    (hTop : ∀ (i : Fin (n - 1)) (j : Fin p),
      M ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j =
        if hj : j.val < p - 1 then C i ⟨j.val, hj⟩ else 0)
    (hBot : M ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩
      ⟨p - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ ≠ 0) :
    M.rank = n := by
  have hn_pos : 0 < n := by omega
  have hp_pos : 0 < p := by omega
  let nLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  let pLast : Fin p := ⟨p - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩
  have hli_C := linearIndependent_rows_of_rank_eq hC_rk
  have hli_M : LinearIndependent F (fun i : Fin n => M.row i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcn : c nLast = 0 := by
      have hp := congrFun hc pLast
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        Pi.zero_apply] at hp
      rw [Finset.sum_eq_single nLast] at hp
      · exact (mul_eq_zero.mp hp).resolve_right hBot
      · intro i _ hi
        have hi_lt : i.val < n - 1 := by
          have := i.isLt
          have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
          omega
        have htop_0 := hTop ⟨i.val, hi_lt⟩ pLast
        have hnot : ¬ (pLast.val < p - 1) := by dsimp [pLast]; omega
        simp only [hnot, ↓reduceDIte] at htop_0
        have hi_eq : (⟨(⟨i.val, hi_lt⟩ : Fin (n - 1)).val,
            lt_of_lt_of_le hi_lt (Nat.sub_le n 1)⟩ : Fin n) = i := Fin.ext rfl
        rw [hi_eq] at htop_0
        rw [htop_0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htop_li : ∀ i : Fin (n - 1), c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ = 0 := by
      have hlin : ∑ i : Fin (n - 1), c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ •
          C.row i = 0 := by
        ext j
        have hj := congrFun hc ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          Pi.zero_apply] at hj ⊢
        have hsum_split : ∑ i : Fin n, c i * M i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ =
            (∑ i : Fin (n - 1), c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ *
              C i j) + c nLast * M nLast ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ := by
          rw [sum_fin_split_last hn_pos]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := hTop i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
          simp only [j.isLt, ↓reduceDIte] at hi
          rw [hi]
        rw [hsum_split, hcn, zero_mul, add_zero] at hj
        exact hj
      exact Fintype.linearIndependent_iff.mp hli_C
        (fun i => c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) hlin
    intro i
    by_cases hi : i.val < n - 1
    · exact htop_li ⟨i.val, hi⟩
    · have hieq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
      rw [hieq, hcn]
  exact rank_eq_height_of_linearIndependent_rows hli_M

private theorem case_D_affine {F : Type*} [Field F] {n p : Nat}
    (hn : 2 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p)
    (hD : ∃ y : Fin n → F, y ≠ 0 ∧ Module.finrank F (LinearMap.range (colEval S.dir y)) = p) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
    (n = 2 ∧ p = 2 ∧ (∀ c : F, c = 0 ∨ c = 1) ∧ ¬ S.mem 0) := by
  obtain ⟨y₀, hy₀_ne, hy₀_rk⟩ := hD
  have hn_pos : 0 < n := by omega
  have hp_pos : 0 < p := by omega
  let nLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  let pLast : Fin p := ⟨p - 1, Nat.sub_lt hp_pos Nat.zero_lt_one⟩
  have hslice_bot : sliceAt S.dir y₀ = ⊥ := by
    have hEq := rank_colEval_add_finrank_sliceAt S.dir y₀
    rw [hy₀_rk] at hEq
    exact Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨P, hP, hPy⟩ := exists_gl_mulVec_single_eq hy₀_ne nLast
  have hunitP : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hI : (1 : Matrix (Fin p) (Fin p) F).det ≠ 0 := by simp
  let S' := S.mapLR hP hI
  have hslice' : sliceAt S'.dir (Pi.single nLast 1) = ⊥ := by
    rw [← hPy, sliceAt_mapLR_left S hP y₀, hslice_bot]
  let fTop := topRowsLinear F hn_pos (p := p)
  have hker : LinearMap.ker (fTop.domRestrict S'.dir) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ⟨D, hD_mem⟩ hD0
    have htop0 : ∀ i : Fin (n - 1), ∀ j : Fin p,
        D ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j = 0 := fun i j => by
      simpa [fTop, topRowsLinear] using congrFun (congrFun hD0 i) j
    have hD_outer : D = Matrix.vecMulVec (Pi.single nLast 1) (fun j => D nLast j) := by
      ext i j
      by_cases hi : i.val < n - 1
      · have hi_ne : i ≠ nLast := fun h => by
          have hv := congrArg Fin.val h; dsimp [nLast] at hv; omega
        simp [Matrix.vecMulVec_apply, hi_ne, htop0 ⟨i.val, hi⟩ j]
      · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
        rw [hi_eq]; simp [Matrix.vecMulVec_apply]
    have hmem : (fun j => D nLast j) ∈ sliceAt S'.dir (Pi.single nLast 1) := by
      rw [mem_sliceAt_iff, ← hD_outer]; exact hD_mem
    rw [hslice', Submodule.mem_bot] at hmem
    apply Subtype.ext
    change D = 0
    rw [hD_outer, hmem]
    ext i j; simp [Matrix.vecMulVec_apply]
  have hinj : Function.Injective (fTop.domRestrict S'.dir) := LinearMap.ker_eq_bot.mp hker
  have hS'_dim : S'.dim = (n - 1) * p := (S.dim_mapLR hP hI).trans hdim
  have hbij : Function.Bijective (fTop.domRestrict S'.dir) := by
    refine ⟨hinj, ?_⟩
    have hsurj : LinearMap.range (fTop.domRestrict S'.dir) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj]
      change S'.dim = Module.finrank F (Matrix (Fin (n - 1)) (Fin p) F)
      rw [hS'_dim, Module.finrank_matrix]
      simp only [Fintype.card_fin, Module.finrank_self, mul_one]
    intro N
    change N ∈ LinearMap.range (fTop.domRestrict S'.dir)
    rw [hsurj]; trivial
  let eDir : S'.dir ≃ₗ[F] Matrix (Fin (n - 1)) (Fin p) F :=
    LinearEquiv.ofBijective (fTop.domRestrict S'.dir) hbij
  let liftDir : Matrix (Fin (n - 1)) (Fin p) F →ₗ[F] Matrix (Fin n) (Fin p) F :=
    S'.dir.subtype ∘ₗ eDir.symm.toLinearMap
  have h_liftDir_top : ∀ N : Matrix (Fin (n - 1)) (Fin p) F, fTop (liftDir N) = N := fun N =>
    eDir.apply_symm_apply N
  have h_liftDir_mem : ∀ N : Matrix (Fin (n - 1)) (Fin p) F, liftDir N ∈ S'.dir := fun N =>
    (eDir.symm N).2
  let L : Matrix (Fin (n - 1)) (Fin p) F →ₗ[F] (Fin p → F) :=
    lastRowLinear F hn_pos ∘ₗ liftDir
  let c₀ : Fin p → F := lastRowLinear F hn_pos S'.base - L (fTop S'.base)
  let φ : Matrix (Fin (n - 1)) (Fin p) F → (Fin p → F) := fun N => L N + c₀
  let lift : Matrix (Fin (n - 1)) (Fin p) F → Matrix (Fin n) (Fin p) F :=
    fun N => S'.base + liftDir (N - fTop S'.base)
  have h_lift_mem : ∀ N, S'.mem (lift N) := fun N => S'.add_mem (h_liftDir_mem _)
  have h_lift_top : ∀ N, fTop (lift N) = N := fun N => by
    simp only [lift, map_add, h_liftDir_top, add_sub_cancel]
  have h_lift_bot : ∀ N, lastRowLinear F hn_pos (lift N) = φ N := fun N => by
    simp only [lift, map_add, map_sub, L, LinearMap.comp_apply, φ, c₀]
    abel
  have h_mem_eq_lift : ∀ M, S'.mem M → M = lift (fTop M) := by
    intro M hM
    have hsub : M - lift (fTop M) ∈ S'.dir := by
      have hM_dir : M - S'.base ∈ S'.dir := hM
      have hL_dir : lift (fTop M) - S'.base ∈ S'.dir := h_lift_mem (fTop M)
      simpa using S'.dir.sub_mem hM_dir hL_dir
    have htop : fTop (M - lift (fTop M)) = 0 := by
      rw [map_sub, h_lift_top, sub_self]
    have h0 : (⟨M - lift (fTop M), hsub⟩ : S'.dir) = 0 := by
      apply hinj
      simpa [fTop] using htop
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  have hS'_le : RankLe S' (n - 1) := S.rankLe_mapLR hP hI hle
  by_cases hall_v : ∀ (v : Fin p → F) (N : Matrix (Fin (n - 1)) (Fin p) F),
      N.mulVec v = 0 → v ⬝ᵥ φ N = 0
  · left
    have hφ0 : φ 0 = 0 := by
      apply dotProduct_eq_zero_of_forall_dotProduct
      intro v
      exact hall_v v 0 (by simp)
    have hφ_eq_L : ∀ N, φ N = L N := fun N => by
      have hc0 : c₀ = 0 := by simpa [φ] using hφ0
      simp [φ, hc0]
    have hcomp : ∀ N : Matrix (Fin (n - 1)) (Fin p) F,
        L N ∈ LinearMap.range Nᵀ.mulVecLin := by
      intro N
      rw [range_transpose_eq_dotOrth_ker]
      intro v hv
      rw [dotProduct_comm, ← hφ_eq_L N]
      exact hall_v v N hv
    obtain ⟨y', hy'⟩ := rowSpaceCompatible_eq_vecMul L hcomp
    let y₀ : Fin n → F := fun i =>
      if hi : i.val < n - 1 then y' ⟨i.val, hi⟩ else -1
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      have hlast := congrFun h0 nLast
      have hnot : ¬ (nLast.val < n - 1) := by dsimp [nLast]; omega
      simp only [y₀, hnot, ↓reduceDIte, Pi.zero_apply] at hlast
      exact absurd hlast (by norm_num)
    have hy₀_ann : ∀ M : Matrix (Fin n) (Fin p) F, S'.mem M → Mᵀ.mulVec y₀ = 0 := by
      intro M hM
      rw [h_mem_eq_lift M hM]
      let N := fTop M
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hsum_split : ∑ i : Fin n, lift N i j * y₀ i =
          (∑ i : Fin (n - 1), N i j * y' i) + φ N j * (-1) := by
        rw [sum_fin_split_last hn_pos]
        have hbot_eq : lift N nLast j * y₀ nLast = φ N j * (-1) := by
          have hnot : ¬ (nLast.val < n - 1) := by dsimp [nLast]; omega
          have hlast_r : lift N nLast j = φ N j := congrFun (h_lift_bot N) j
          simp [y₀, hnot, hlast_r]
        rw [hbot_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have htop_r : lift N ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j = N i j :=
          congrFun (congrFun (h_lift_top N) i) j
        have hy_r : y₀ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ = y' i := by
          simp [y₀, i.isLt]
        rw [htop_r, hy_r]
      rw [hsum_split, hφ_eq_L N, hy' N]
      have hNT : (Nᵀ.mulVec y') j = ∑ i : Fin (n - 1), N i j * y' i := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hNT]
      ring
    refine ⟨Pᵀ.mulVec y₀, ?_, fun M hM => ?_⟩
    · intro h0
      have h1 := congrArg (fun z => (Pᵀ)⁻¹.mulVec z) h0
      have hunitPT : IsUnit Pᵀ.det := isUnit_iff_ne_zero.mpr (by simpa using hP)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hunitPT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact hy₀_ne h1
    · have hM' : S'.mem (P * M * (1 : Matrix (Fin p) (Fin p) F)) := by
        rw [S.mem_mapLR_iff, show (1 : Matrix (Fin p) (Fin p) F)⁻¹ = 1 by simp,
          Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunitP,
          Matrix.one_mul]
        exact hM
      have hPM := hy₀_ann _ hM'
      rw [Matrix.mul_one, Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hPM
      exact hPM
  · right
    push Not at hall_v
    obtain ⟨v, N₀, hN₀_v, hv_ne0⟩ := hall_v
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hv_ne0; exact hv_ne0 rfl
    obtain ⟨Q, hQ, hQv⟩ := exists_gl_mulVec_eq_single hv_ne pLast
    have hunitQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
    let pad := padZeroColLastLinear F (m := n - 1) hp_pos
    let α_lin : Matrix (Fin (n - 1)) (Fin (p - 1)) F →ₗ[F] F :=
      { toFun := fun C => v ⬝ᵥ L (pad C * Q⁻¹)
        map_add' := fun C₁ C₂ => by
          rw [map_add, Matrix.add_mul, map_add, dotProduct_add]
        map_smul' := fun a C => by
          rw [map_smul, Matrix.smul_mul, map_smul, dotProduct_smul]
          simp [smul_eq_mul] }
    let a₀ : F := v ⬝ᵥ c₀
    have hα_vanish : ∀ C : Matrix (Fin (n - 1)) (Fin (p - 1)) F,
        C.rank = n - 1 → α_lin C + a₀ = 0 := by
      intro C hCrk
      by_contra hne_0
      let N := pad C * Q⁻¹
      let M' := lift N * Q
      have hM'_top : ∀ (i : Fin (n - 1)) (j : Fin p),
          M' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j =
            if hj : j.val < p - 1 then C i ⟨j.val, hj⟩ else 0 := by
        intro i j
        have hM'r : M' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ j =
            (N * Q) i j := by
          simp only [M', Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk_eq : lift N ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ k = N i k := by
            simpa [fTop, topRowsLinear] using congrFun (congrFun (h_lift_top N) i) k
          rw [hk_eq]
        have hNQ : N * Q = pad C := by
          simp only [N, Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hunitQ, Matrix.mul_one]
        rw [hM'r, hNQ]
        simp [pad, padZeroColLastLinear]
      have hM'_bot : M' nLast pLast ≠ 0 := by
        have hlast : M' nLast pLast = v ⬝ᵥ φ N := by
          simp only [M', Matrix.mul_apply, dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hQk : Q k pLast = v k := by
            have := congrFun hQv k
            simpa [Matrix.mulVec_single] using this
          have hLk : lift N nLast k = φ N k := congrFun (h_lift_bot N) k
          rw [hQk, hLk, mul_comm]
        rw [hlast]
        simpa [φ, α_lin, a₀, N, dotProduct_add] using hne_0
      have hM'_rk : M'.rank = n := rank_eq_succ_of_zeroLastCol_lastRow hn hnp hCrk hM'_top hM'_bot
      have h_lift_rk : (lift N).rank = n := by
        have h := rank_mul_right_of_det_ne_zero (lift N) hQ
        change M'.rank = (lift N).rank at h
        rw [hM'_rk] at h
        exact h.symm
      have hle' := hS'_le (lift N) (h_lift_mem N)
      omega
    have hα_ne0 : α_lin ≠ 0 := by
      intro h0
      have hC_ex := fullRankRectMatrix_rank (F := F) (show n - 1 ≤ p - 1 by omega)
      have ha₀ : a₀ = 0 := by
        have := hα_vanish (fullRankRectMatrix F (n - 1) (p - 1)) hC_ex
        simpa [h0] using this
      let C₀ := dropLastColLinear F (N₀ * Q)
      have hpad_eq : pad C₀ = N₀ * Q := by
        ext i j
        by_cases hj : j.val < p - 1
        · simp [pad, padZeroColLastLinear, hj, C₀, dropLastColLinear]
        · have hj_eq : j = pLast := Fin.ext (by dsimp [pLast]; have := j.isLt; omega)
          rw [hj_eq]
          have hp_not : ¬ (pLast.val < p - 1) := by dsimp [pLast]; omega
          have hpad0 : pad C₀ i pLast = 0 := by
            change (if hj' : pLast.val < p - 1 then C₀ i ⟨pLast.val, hj'⟩ else 0) = 0
            simp only [hp_not, ↓reduceDIte]
          have hcol : (N₀ * Q) i pLast = (N₀.mulVec v) i := by
            calc (N₀ * Q) i pLast
                = (N₀ * Q).mulVec (Pi.single pLast 1) i := by simp [Matrix.mulVec_single]
              _ = N₀.mulVec (Q.mulVec (Pi.single pLast 1)) i := by rw [Matrix.mulVec_mulVec]
              _ = (N₀.mulVec v) i := by rw [hQv]
          rw [hpad0, hcol, hN₀_v]; rfl
      have hN₀_eq : N₀ = pad C₀ * Q⁻¹ := by
        rw [hpad_eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hunitQ, Matrix.mul_one]
      have hv0 : v ⬝ᵥ φ N₀ = 0 := by
        have h1 : v ⬝ᵥ φ N₀ = α_lin C₀ + a₀ := by
          simp [φ, α_lin, a₀, hN₀_eq, dotProduct_add]
        rw [h1, show α_lin C₀ = 0 by simp [h0], ha₀, add_zero]
      exact hv_ne0 hv0
    obtain ⟨C₁, hC₁⟩ : ∃ C₁ : Matrix (Fin (n - 1)) (Fin (p - 1)) F, α_lin C₁ ≠ 0 := by
      by_contra hno; push Not at hno; apply hα_ne0; ext C; exact hno C
    let C₀ := (α_lin C₁)⁻¹ • C₁
    have hαC₀ : α_lin C₀ = 1 := by simp [C₀, inv_mul_cancel₀ hC₁]
    have hp_eq2 : p = 2 := by
      by_contra hp_gt
      have hp3 : 3 ≤ p := by omega
      let a : F := 1
      let Ka : AffMatSubspace F (n - 1) (p - 1) :=
        ⟨(a - a₀) • C₀, LinearMap.ker α_lin⟩
      have hKa_le : RankLe Ka ((n - 1) - 1) := by
        intro C hC
        have hαC : α_lin C + a₀ = 1 := by
          have hsub : C - (a - a₀) • C₀ ∈ LinearMap.ker α_lin := hC
          have h1 : α_lin C - (1 - a₀) * 1 = 0 := by
            simpa [map_sub, map_smul, hαC₀, a] using hsub
          linear_combination h1
        by_contra hge
        have hCrk : C.rank = n - 1 := le_antisymm (matrix_rank_le_rows C) (by omega)
        have h0 := hα_vanish C hCrk
        rw [hαC] at h0
        exact one_ne_zero h0
      have hKa_dim := affineDieudonne_dim_le (by omega) (by omega) hKa_le
      have hker_dim : Ka.dim + 1 = (n - 1) * (p - 1) := by
        have hsurj : LinearMap.range α_lin = ⊤ := by
          rw [eq_top_iff]; intro c _; exact ⟨c • C₀, by simp [hαC₀]⟩
        have hnr := LinearMap.finrank_range_add_finrank_ker α_lin
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix] at hnr
        simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hnr
        change 1 + Ka.dim = (n - 1) * (p - 1) at hnr
        omega
      have hbad : (n - 1) * (p - 1) - 1 ≤ ((n - 1) - 1) * (p - 1) := by omega
      have h1 : 1 ≤ n - 1 := by omega
      have hgood : ((n - 1) - 1) * (p - 1) + 1 < (n - 1) * (p - 1) := by
        have hn1 : n - 1 = ((n - 1) - 1) + 1 := (Nat.sub_add_cancel h1).symm
        have hp1 : 2 ≤ p - 1 := by omega
        nlinarith
      omega
    have hn_eq2 : n = 2 := by omega
    subst hn_eq2; subst hp_eq2
    let E₁ : Matrix (Fin 1) (Fin 1) F := 1
    let l₁ : F := α_lin E₁
    have hE₁_eq : ∀ C : Matrix (Fin 1) (Fin 1) F, C = C 0 0 • E₁ := fun C => by
      ext i j; fin_cases i; fin_cases j; simp [E₁]
    have hl₁_ne : l₁ ≠ 0 := by
      intro hl0
      apply hα_ne0
      ext C
      rw [hE₁_eq C, map_smul, show α_lin E₁ = 0 from hl0, smul_zero]; rfl
    have ha₀_eq : a₀ = -l₁ := by
      have hE₁_rk : E₁.rank = 1 := by
        change (1 : Matrix (Fin 1) (Fin 1) F).rank = 1
        rw [Matrix.rank_one, Fintype.card_fin]
      have h1 : α_lin E₁ + a₀ = 0 := hα_vanish E₁ hE₁_rk
      exact eq_neg_of_add_eq_zero_right h1
    have hF2 : ∀ c : F, c = 0 ∨ c = 1 := by
      intro c
      by_cases hc : c = 0
      · left; exact hc
      · right
        let C_c : Matrix (Fin 1) (Fin 1) F := c • E₁
        have hCc_rk : C_c.rank = 1 := by
          have h1 : (1 : Matrix (Fin 1) (Fin 1) F).rank = 1 := by
            rw [Matrix.rank_one, Fintype.card_fin]
          have hEq : C_c = c • (1 : Matrix (Fin 1) (Fin 1) F) := rfl
          rw [hEq, rank_smul_ne_zero hc, h1]
        have h0 := hα_vanish C_c hCc_rk
        have hlin : α_lin C_c = c * l₁ := by
          simp [C_c, map_smul, smul_eq_mul, l₁]
        rw [hlin, ha₀_eq] at h0
        have hmul : (c - 1) * l₁ = 0 := by linear_combination h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hl₁_ne)
    have hnot0 : ¬ S.mem 0 := by
      intro hmem0
      have hmem0' : S'.mem 0 := by
        rw [S.mem_mapLR_iff]; simpa using hmem0
      have h0eq := h_mem_eq_lift 0 hmem0'
      have hφ0 : φ 0 = 0 := by
        have := congrArg (lastRowLinear F hn_pos) h0eq
        rw [show fTop 0 = 0 from map_zero fTop, h_lift_bot 0] at this
        exact this.symm
      have hc0 : c₀ = 0 := by simpa [φ] using hφ0
      have ha₀_0 : a₀ = 0 := by simp [a₀, hc0]
      rw [ha₀_eq, neg_eq_zero] at ha₀_0
      exact hl₁_ne ha₀_0
    exact ⟨rfl, rfl, hF2, hnot0⟩

/-- **Affine Rectangular Dieudonné Classification (`Theorem 2.1`, Arbitrary Field `F`):**
Over EVERY field `F` (arbitrary characteristic and cardinality, including `GF(2)` and `GF(3)`), for
`1 ≤ n ≤ p` and every affine subspace `S ⊆ M_{n,p}(F)` with `RankLe S (n - 1)` and
`S.dim = (n - 1) * p`:
(i) all `M ∈ S` share a nonzero left annihilator (`∃ y ≠ 0, Mᵀ *ᵥ y = 0`), OR
(ii) `n = p` and all `M ∈ S` share a nonzero right annihilator (`∃ x ≠ 0, M *ᵥ x = 0`), OR
(iii) `n = p = 2`, `|F| = 2` (`∀ c : F, c = 0 ∨ c = 1`), and `S` is not linear (`¬ S.mem 0`). -/
theorem affineDieudonne_classification {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
    (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0) ∨
    (n = 2 ∧ p = 2 ∧ (∀ c : F, c = 0 ∨ c = 1) ∧ ¬ S.mem 0) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · left; exact outcome_i_from_n_eq_one hle
  · by_cases hC : ∀ y : Fin n → F, Module.finrank F (LinearMap.range (colEval S.dir y)) < p
    · right; left; exact case_C_affine hn2 hnp hle hdim hC
    · push Not at hC
      obtain ⟨y, hy_ge⟩ := hC
      have hy_ne : y ≠ 0 := by
        intro h0; subst h0
        have : colEval S.dir (0 : Fin n → F) = 0 := by ext V i; simp [colEval]
        rw [this, LinearMap.range_zero, finrank_bot] at hy_ge
        omega
      have hy_eq : Module.finrank F (LinearMap.range (colEval S.dir y)) = p := by
        rcases colEval_rank_cases hn hnp hle hdim y with h0 | h1 | hp
        · omega
        · omega
        · exact hp
      rcases case_D_affine hn2 hnp hle hdim ⟨y, hy_ne, hy_eq⟩ with h_i | h_iii
      · left; exact h_i
      · right; right; exact h_iii

/-- **Classical Square Dieudonné Theorem (`Theorem 1.1`, Linear Subspaces `M_{n,n}(F)`):**
Every `(n - 1) n`-dimensional linear subspace `S ≤ M_{n,n}(F)` (`1 ≤ n`) of singular matrices over
ANY field `F` either has all matrices sharing a nonzero left annihilator or all matrices sharing a
nonzero right annihilator. -/
theorem dieudonne_square_classification {F : Type*} [Field F] {n : Nat}
    (hn : 1 ≤ n) {D : Submodule F (Matrix (Fin n) (Fin n) F)}
    (hsing : ∀ M ∈ D, M.rank ≤ n - 1)
    (hdim : Module.finrank F D = (n - 1) * n) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M ∈ D, Mᵀ.mulVec y = 0) ∨
    (∃ x : Fin n → F, x ≠ 0 ∧ ∀ M ∈ D, M.mulVec x = 0) := by
  let S : AffMatSubspace F n n := ⟨0, D⟩
  have hmem : ∀ M, S.mem M ↔ M ∈ D := fun M => by simp [AffMatSubspace.mem, S]
  have hle : RankLe S (n - 1) := fun M hM => hsing M ((hmem M).mp hM)
  rcases affineDieudonne_classification hn le_rfl hle hdim with
    ⟨y, hy, hann⟩ | ⟨_, x, hx, hann⟩ | ⟨_, _, _, hnot0⟩
  · left; exact ⟨y, hy, fun M hM => hann M ((hmem M).mpr hM)⟩
  · right; exact ⟨x, hx, fun M hM => hann M ((hmem M).mpr hM)⟩
  · exfalso; exact hnot0 ((hmem 0).mpr D.zero_mem)

/-- **Linear Rectangular Dieudonné Theorem (Sporadic Exception Elimination):**
For EVERY field `F` (including `GF(2)`), if an affine subspace `S ⊆ M_{n,p}(F)` with `1 ≤ n ≤ p`,
`RankLe S (n - 1)`, and `S.dim = (n - 1) * p` contains `0` (`S.mem 0`), the sporadic `GF(2)` case
`(iii)` never occurs. -/
theorem linearDieudonne_classification {F : Type*} [Field F] {n p : Nat}
    (hn : 1 ≤ n) (hnp : n ≤ p) {S : AffMatSubspace F n p}
    (h0 : S.mem 0) (hle : RankLe S (n - 1)) (hdim : S.dim = (n - 1) * p) :
    (∃ y : Fin n → F, y ≠ 0 ∧ ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → Mᵀ.mulVec y = 0) ∨
    (n = p ∧ ∃ x : Fin p → F, x ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin p) F, S.mem M → M.mulVec x = 0) := by
  rcases affineDieudonne_classification hn hnp hle hdim with h_i | h_ii | ⟨_, _, _, hnot0⟩
  · exact Or.inl h_i
  · exact Or.inr h_ii
  · exact absurd h0 hnot0

/-! ## Section 4: Sharpness & Exceptional `GF(2)` Witnesses -/

/-- **The Sporadic `GF(2)` `2 × 2` Affine Witness `S₀ = { !![a, b; 0, 1 - a] : a, b ∈ ZMod 2 }`:**
Realizes Outcome `(iii)` of `Theorem 2.1` over `ZMod 2`: `S₀.dim = 2`, every matrix in `S₀` has rank
`1 ≤ 2 - 1`, `1 ∈ S₀.dir` (showing `S₀.dir` is NOT rank-bounded while `S₀` is), `0 ∉ S₀`, and
neither a common left annihilator nor a common right annihilator exists. -/
def sporadicWitnessGF2 : AffMatSubspace (ZMod 2) 2 2 where
  base := !![0, 0; 0, 1]
  dir := Submodule.span (ZMod 2) {!![1, 0; 0, 1], !![0, 1; 0, 0]}

/-- Verification of every property of the sporadic `GF(2)` affine witness `sporadicWitnessGF2`. -/
theorem sporadic_witness_gf2 :
    RankLe sporadicWitnessGF2 1 ∧
    sporadicWitnessGF2.dim = 2 ∧
    ¬ sporadicWitnessGF2.mem 0 ∧
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ sporadicWitnessGF2.dir ∧
    ¬ (∃ y : Fin 2 → ZMod 2, y ≠ 0 ∧
      ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), sporadicWitnessGF2.mem M → Mᵀ.mulVec y = 0) ∧
    ¬ (∃ x : Fin 2 → ZMod 2, x ≠ 0 ∧
      ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), sporadicWitnessGF2.mem M → M.mulVec x = 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 1]
  let A₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
  have h1_dir : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ sporadicWitnessGF2.dir := by
    have hEq : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = A₁ := by decide
    rw [hEq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hmem_iff : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      sporadicWitnessGF2.mem M ↔ ∃ a b : ZMod 2, M = !![a, b; 0, 1 - a] := by
    intro M
    simp only [AffMatSubspace.mem, sporadicWitnessGF2, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b, ?_⟩
      have hM : M = !![0, 0; 0, 1] + (a • !![1, 0; 0, 1] + b • !![0, 1; 0, 0]) := by
        rw [hab]; abel
      rw [hM]
      fin_cases a <;> fin_cases b <;> decide
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, b, ?_⟩
      fin_cases a <;> fin_cases b <;> decide
  refine ⟨?_, ?_, ?_, h1_dir, ?_, ?_⟩
  · intro M hM
    obtain ⟨a, b, rfl⟩ := (hmem_iff M).mp hM
    have hdet0 : (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0 := by
      fin_cases a <;> fin_cases b <;> decide
    by_contra hge
    have hrk2 : (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank = 2 :=
      le_antisymm (matrix_rank_le_rows _) (by omega)
    have hker : LinearMap.ker (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin = ⊥ := by
      have hnr := LinearMap.finrank_range_add_finrank_ker
        (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hnr
      change (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank + _ = 2 at hnr
      rw [hrk2] at hnr
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hmem_ker : w ∈ LinearMap.ker
        (!![a, b; 0, 1 - a] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVecLin := hw0
    rw [hker, Submodule.mem_bot] at hmem_ker
    exact hw_ne hmem_ker
  · have hli : LinearIndependent (ZMod 2) ![A₁, A₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 • A₁ + c 1 • A₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      have h00 := congrFun (congrFun h0 0) 0
      have h01 := congrFun (congrFun h0 0) 1
      fin_cases i
      · simpa [A₁, A₂] using h00
      · simpa [A₁, A₂] using h01
    have hrange : Set.range ![A₁, A₂] = {A₁, A₂} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hsp : sporadicWitnessGF2.dir = Submodule.span (ZMod 2) (Set.range ![A₁, A₂]) := by
      rw [hrange]
      rfl
    change Module.finrank (ZMod 2) sporadicWitnessGF2.dir = 2
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  · intro h0
    obtain ⟨a, b, hab⟩ := (hmem_iff 0).mp h0
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · rintro ⟨y, hy_ne, hy_ann⟩
    have hM1 : sporadicWitnessGF2.mem !![0, 0; 0, 1] := (hmem_iff _).mpr ⟨0, 0, rfl⟩
    have hM2 : sporadicWitnessGF2.mem !![1, 0; 0, 0] :=
      (hmem_iff _).mpr ⟨1, 0, by decide⟩
    have hM3 : sporadicWitnessGF2.mem !![0, 1; 0, 1] :=
      (hmem_iff _).mpr ⟨0, 1, by decide⟩
    have h1 := hy_ann _ hM1
    have h2 := hy_ann _ hM2
    have h3 := hy_ann _ hM3
    have hy0 : y 0 = 0 := by
      have := congrFun h2 0
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
    have hy1 : y 1 = 0 := by
      have := congrFun h1 1
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this
    apply hy_ne
    ext i; fin_cases i <;> assumption
  · rintro ⟨x, hx_ne, hx_ann⟩
    have hM1 : sporadicWitnessGF2.mem !![0, 0; 0, 1] := (hmem_iff _).mpr ⟨0, 0, rfl⟩
    have hM2 : sporadicWitnessGF2.mem !![1, 0; 0, 0] :=
      (hmem_iff _).mpr ⟨1, 0, by decide⟩
    have h1 := hx_ann _ hM1
    have h2 := hx_ann _ hM2
    have hx0 : x 0 = 0 := by
      have := congrFun h2 0
      simpa [Matrix.mulVec, dotProduct] using this
    have hx1 : x 1 = 0 := by
      have := congrFun h1 1
      simpa [Matrix.mulVec, dotProduct] using this
    apply hx_ne
    ext i; fin_cases i <;> assumption

/-- **Strict Inequality Separation (`p ≥ 3` vs. `p = 2`):**
For `n ≥ 2` and `p ≥ 3`, `1 + (n - 1) + (n - 2) * (p - 1) < (n - 1) * p` holds strictly (with gap
`p - 2 ≥ 1`), whereas at `p = 2` equality holds (`1 + 1 + 0 = 2`). -/
theorem strict_bound_p_ge_three_iff {n p : Nat} (hn : 2 ≤ n) :
    (1 + (n - 1) + (n - 2) * (p - 1) < (n - 1) * p) ↔ 3 ≤ p := by
  have hn1 : n - 1 = (n - 2) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n - 1)).symm
  constructor
  · intro hlt
    by_contra hp2
    have hp_le : p ≤ 2 := by omega
    by_cases hp0 : p = 0
    · subst hp0; simp at hlt
    · by_cases hp1 : p = 1
      · subst hp1; simp at hlt
      · have hp2_eq : p = 2 := by omega
        subst hp2_eq
        simp at hlt
        omega
  · intro hp3
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
    nlinarith

end PNP.Pazzis24AffineDieudonneTheorem
