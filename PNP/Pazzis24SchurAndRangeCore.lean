/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Rubei24AffineRankRangeTheorem
import PNP.LQ17MatrixSpaceWongCore
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Schur's Rank-One Subspace Theorem, Range-Compatible Maps, Trace Duality, and Matrix Reduction Lemmas

This module develops the inline `0`-black-box linear-algebraic foundations used in Clément de Seguins
Pazzis, *"A connection between Schur and Dieudonné's theorems on spaces of bounded rank matrices"*,
*Linear Algebra Appl.* (2025), `doi:10.1016/j.laa.2025.05.001`, `arXiv:2409.19631`, together with
the inline range-compatibility theorem from *"Range-compatible homomorphisms on matrix spaces"*
(*Linear Algebra Appl.* 484:237–289, 2015, `arXiv:1307.3574`, Proposition 2.5(a)):

1. **Rank-One Outer Products & Schur's Theorem (`Theorem 1.2`, Section 1):**
   - Characterizes rank-`1` matrices as nonzero outer products `Matrix.vecMulVec u v`, proves the
     `rank(u₀ ⊗ v₀ + u₁ ⊗ v₁) = 2` independence criterion, and discharges **Theorem 1.2 (Schur)**
     over every field `F` (including `char(F) = 2` and `|F| = 2`) in both concrete matrix form
     (`schur_rank_le_one_matrix`) and coordinate-free `U →ₗ[F] V` form (`schur_rank_le_one`).
2. **Range-Compatible Matrix Homomorphisms (`arXiv:1307.3574 Prop. 2.5(a)`, Section 2):**
   - Proves over every field `F` that any `F`-linear map `φ : M_{m,p}(F) → F^p` whose values
     always lie in the row space of the input matrix is left-multiplication `A ↦ Aᵀ *ᵥ y`
     (`rowSpaceCompatible_eq_vecMul`), yielding both `L(A) = Y * A` (`rowSpaceCompatible_eq_leftMul`)
     and `L(A) = A * B` (`rangeCompatible_eq_rightMul`).
   - Records the `GF(4)` additive Frobenius counterexample (`prop25b_gf4_frobenius_counterexample`)
     showing `F`-linearity cannot be dropped at `n = 1` over non-prime fields.
3. **Trace Duality & Column-Evaluation Rank Identity (`Eq. (1)`, Section 3):**
   - Defines the trace annihilator `traceOrth S ≤ M_{p,n}(F)`, proves double orthogonality
     `traceOrth (traceOrth S) = S` and `dim S + dim S^⊥ = n * p`, and proves Pazzis's exact
     duality formula `rk(colEval S y) + dim(sliceAt S y) = p` (`rank_colEval_add_finrank_sliceAt`).
4. **Substitution (`Lemma 3.1`), Extraction (`Lemma 3.2`), and Line Minor Vanishing (Section 4):**
   - Proves `substitution_lemma` and `extraction_lemma` constructively over arbitrary fields `F`,
     together with sharp full-line (`|F| ≥ n + 1`) and punctured-line (`|F| ≥ n + 2`) rank-drop
     lemmas and the explicit `ZMod 3` vs `GF(4)` separation witness.
-/

set_option autoImplicit false

namespace PNP.Pazzis24SchurAndRangeCore

open scoped BigOperators Matrix
open PNP.Rubei24InlineLowerRankCore
open PNP.Rubei24AffineRankRangeTheorem
open PNP.LandsbergExactMatMulRankCore
open PNP.LQ17MatrixSpaceWongCore

/-! ## Section 1: Rank-One Outer Products and Inline Schur's Theorem (`Theorem 1.2`) -/

/-- Left-fixed outer product map `u ↦ Matrix.vecMulVec u v` from `F^n` to `M_{n,p}(F)`. -/
def outerLeftLinear {F : Type*} [CommRing F] {n p : Nat} (v : Fin p → F) :
    (Fin n → F) →ₗ[F] Matrix (Fin n) (Fin p) F where
  toFun u := Matrix.vecMulVec u v
  map_add' u₁ u₂ := by ext i j; simp [Matrix.vecMulVec_apply, add_mul]
  map_smul' c u := by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]

/-- Right-fixed outer product map `v ↦ Matrix.vecMulVec u v` from `F^p` to `M_{n,p}(F)`. -/
def outerRightLinear {F : Type*} [CommRing F] {n p : Nat} (u : Fin n → F) :
    (Fin p → F) →ₗ[F] Matrix (Fin n) (Fin p) F where
  toFun v := Matrix.vecMulVec u v
  map_add' v₁ v₂ := by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
  map_smul' c v := by ext i j; simp [Matrix.vecMulVec_apply]; ring

/-- `outerLeftLinear v` is injective whenever `v ≠ 0`. -/
theorem outerLeftLinear_injective {F : Type*} [Field F] {n p : Nat}
    {v : Fin p → F} (hv : v ≠ 0) :
    Function.Injective (outerLeftLinear (n := n) v) := by
  intro u₁ u₂ hEq
  have hj : ∃ j : Fin p, v j ≠ 0 := by
    by_contra hall
    apply hv
    ext j
    by_contra hne
    exact hall ⟨j, hne⟩
  obtain ⟨j, hj⟩ := hj
  ext i
  have h := congrFun (congrFun hEq i) j
  simp only [outerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply] at h
  exact mul_right_cancel₀ hj h

/-- `outerRightLinear u` is injective whenever `u ≠ 0`. -/
theorem outerRightLinear_injective {F : Type*} [Field F] {n p : Nat}
    {u : Fin n → F} (hu : u ≠ 0) :
    Function.Injective (outerRightLinear (p := p) u) := by
  intro v₁ v₂ hEq
  have hi : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall
    apply hu
    ext i
    by_contra hne
    exact hall ⟨i, hne⟩
  obtain ⟨i, hi⟩ := hi
  ext j
  have h := congrFun (congrFun hEq i) j
  simp only [outerRightLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply] at h
  exact mul_left_cancel₀ hi h

/-- Matrix-vector action of an outer product: `(vecMulVec u v) *ᵥ x = (v ⬝ᵥ x) • u`. -/
theorem vecMulVec_mulVec {F : Type*} [CommRing F] {n p : Nat}
    (u : Fin n → F) (v x : Fin p → F) :
    (Matrix.vecMulVec u v).mulVec x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Left-multiplication of an outer product by a matrix:
`P * vecMulVec u v = vecMulVec (P *ᵥ u) v`. -/
theorem mul_vecMulVec {F : Type*} [CommRing F] {m n p : Nat}
    (P : Matrix (Fin m) (Fin n) F) (u : Fin n → F) (v : Fin p → F) :
    P * Matrix.vecMulVec u v = Matrix.vecMulVec (P.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Right-multiplication of an outer product by a matrix:
`vecMulVec u v * Q = vecMulVec u (Qᵀ *ᵥ v)`. -/
theorem vecMulVec_mul {F : Type*} [CommRing F] {n p q : Nat}
    (u : Fin n → F) (v : Fin p → F) (Q : Matrix (Fin p) (Fin q) F) :
    Matrix.vecMulVec u v * Q = Matrix.vecMulVec u (Qᵀ.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- A nonzero matrix has rank `0` iff it is `0`. -/
theorem rank_eq_zero_iff {F : Type*} [Field F] {n p : Nat}
    (A : Matrix (Fin n) (Fin p) F) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro hr
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    ext i j
    have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
  · rintro rfl
    have hbot : LinearMap.range (0 : Matrix (Fin n) (Fin p) F).mulVecLin = ⊥ := by
      ext y; simp
    exact Submodule.finrank_eq_zero.mpr hbot

/-- Every matrix of rank `≤ 1` is an outer product `Matrix.vecMulVec u v`. -/
theorem exists_vecMulVec_of_rank_le_one {F : Type*} [Field F] {n p : Nat}
    {A : Matrix (Fin n) (Fin p) F} (hr : A.rank ≤ 1) :
    ∃ (u : Fin n → F) (v : Fin p → F), A = Matrix.vecMulVec u v := by
  by_cases h0 : A = 0
  · subst h0
    refine ⟨0, 0, ?_⟩
    ext i j; simp [Matrix.vecMulVec_apply]
  · have hr_pos : 0 < A.rank := by
      by_contra hle
      exact h0 ((rank_eq_zero_iff A).mp (by omega))
    have hcol : ∃ j₀ : Fin p, A.col j₀ ≠ 0 := by
      by_contra hall
      apply h0
      ext i j
      have hc : A.col j = 0 := by
        by_contra hne
        exact hall ⟨j, hne⟩
      exact congrFun hc i
    obtain ⟨j₀, hj₀⟩ := hcol
    let u : Fin n → F := A.col j₀
    have hu_mem : u ∈ LinearMap.range A.mulVecLin := by
      refine ⟨Pi.single j₀ 1, ?_⟩
      ext i
      simp [u, Matrix.mulVec_single]
    have hsp : Submodule.span F {u} = LinearMap.range A.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact hu_mem
      · rw [finrank_span_singleton hj₀]
        have h1 : A.rank = 1 := by omega
        exact h1.symm
    have hv : ∀ j : Fin p, ∃ c : F, A.col j = c • u := by
      intro j
      have hmem : A.col j ∈ Submodule.span F {u} := by
        rw [hsp]
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp [Matrix.mulVec_single]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, hc.symm⟩
    choose v hv using hv
    refine ⟨u, v, ?_⟩
    ext i j
    have hcolj := congrFun (hv j) i
    simpa [Matrix.vecMulVec_apply, mul_comm] using hcolj

/-- A matrix has rank `1` iff it equals `vecMulVec u v` with `u ≠ 0` and `v ≠ 0`. -/
theorem rank_eq_one_iff_exists_vecMulVec {F : Type*} [Field F] {n p : Nat}
    (A : Matrix (Fin n) (Fin p) F) :
    A.rank = 1 ↔ ∃ (u : Fin n → F) (v : Fin p → F), u ≠ 0 ∧ v ≠ 0 ∧ A = Matrix.vecMulVec u v := by
  constructor
  · intro hr
    obtain ⟨u, v, rfl⟩ := exists_vecMulVec_of_rank_le_one hr.le
    refine ⟨u, v, ?_, ?_, rfl⟩
    · intro hu; subst hu
      have h0 : Matrix.vecMulVec (0 : Fin n → F) v = 0 := by ext i j; simp
      rw [h0, (rank_eq_zero_iff 0).mpr rfl] at hr
      exact one_ne_zero hr.symm
    · intro hv; subst hv
      have h0 : Matrix.vecMulVec u (0 : Fin p → F) = 0 := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [h0, (rank_eq_zero_iff 0).mpr rfl] at hr
      exact one_ne_zero hr.symm
  · rintro ⟨u, v, hu, hv, rfl⟩
    apply le_antisymm (matrix_rank_vecMulVec_le_one u v)
    have hne : Matrix.vecMulVec u v ≠ 0 := by
      intro h0
      have h0' : outerRightLinear u v = outerRightLinear u 0 := by
        ext i j
        have hij := congrFun (congrFun h0 i) j
        simpa [outerRightLinear, Matrix.vecMulVec_apply] using hij
      exact hv (outerRightLinear_injective hu h0')
    by_contra hlt
    have hr0 : (Matrix.vecMulVec u v).rank = 0 := by omega
    exact hne ((rank_eq_zero_iff _).mp hr0)

/-- If `{u₀, u₁}` and `{v₀, v₁}` are each linearly independent, then
`vecMulVec u₀ v₀ + vecMulVec u₁ v₁` has rank `2`. -/
theorem rank_vecMulVec_add_vecMulVec_eq_two {F : Type*} [Field F] {n p : Nat}
    {u₀ u₁ : Fin n → F} {v₀ v₁ : Fin p → F}
    (hu : LinearIndependent F ![u₀, u₁])
    (hv : LinearIndependent F ![v₀, v₁]) :
    (Matrix.vecMulVec u₀ v₀ + Matrix.vecMulVec u₁ v₁).rank = 2 := by
  let M := Matrix.vecMulVec u₀ v₀ + Matrix.vecMulVec u₁ v₁
  have hle : M.rank ≤ 2 :=
    (matrix_rank_add_le _ _).trans
      (Nat.add_le_add (matrix_rank_vecMulVec_le_one u₀ v₀) (matrix_rank_vecMulVec_le_one u₁ v₁))
  have hv₀_not : v₀ ∉ Submodule.span F {v₁} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hlin := Fintype.linearIndependent_iff.mp hv ![1, -c] (by
      rw [Fin.sum_univ_two]
      simp [hc])
    have h0 := hlin 0
    simp at h0
  have hv₁_not : v₁ ∉ Submodule.span F {v₀} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hlin := Fintype.linearIndependent_iff.mp hv ![-c, 1] (by
      rw [Fin.sum_univ_two]
      simp [hc])
    have h1 := hlin 1
    simp at h1
  obtain ⟨x₀, hx₀1, hx₀0⟩ := exists_dotProduct_eq_one_and_orth (Submodule.span F {v₁}) hv₀_not
  obtain ⟨x₁, hx₁1, hx₁0⟩ := exists_dotProduct_eq_one_and_orth (Submodule.span F {v₀}) hv₁_not
  have hx₀v₁ : v₁ ⬝ᵥ x₀ = 0 := by
    rw [dotProduct_comm]
    exact hx₀0 v₁ (Submodule.subset_span (Set.mem_singleton v₁))
  have hx₁v₀ : v₀ ⬝ᵥ x₁ = 0 := by
    rw [dotProduct_comm]
    exact hx₁0 v₀ (Submodule.subset_span (Set.mem_singleton v₀))
  have hx₀v₀ : v₀ ⬝ᵥ x₀ = 1 := by rw [dotProduct_comm]; exact hx₀1
  have hx₁v₁ : v₁ ⬝ᵥ x₁ = 1 := by rw [dotProduct_comm]; exact hx₁1
  have hMx₀ : M.mulVec x₀ = u₀ := by
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hx₀v₀, hx₀v₁, one_smul, zero_smul,
      add_zero]
  have hMx₁ : M.mulVec x₁ = u₁ := by
    rw [Matrix.add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hx₁v₀, hx₁v₁, zero_smul, one_smul,
      zero_add]
  have hsp : Submodule.span F {u₀, u₁} ≤ LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨x₀, hMx₀⟩
    · exact ⟨x₁, hMx₁⟩
  have hdim : Module.finrank F (Submodule.span F ({u₀, u₁} : Set (Fin n → F))) = 2 := by
    have hrange : Set.range (![u₀, u₁] : Fin 2 → (Fin n → F)) = {u₀, u₁} := by
      ext y; simp [eq_comm, or_comm]
    rw [← hrange, finrank_span_eq_card hu]
    simp
  have hge : 2 ≤ M.rank := hdim ▸ Submodule.finrank_mono hsp
  exact le_antisymm hle hge

private theorem linearIndependent_pair_of_notMem {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {u₀ u₁ : V} (hu₀ : u₀ ≠ 0)
    (hnot : u₁ ∉ Submodule.span F {u₀}) :
    LinearIndependent F ![u₀, u₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hnot
    have h_eq : u₁ = (-(c 1)⁻¹ * c 0) • u₀ := by
      have hsum : c 1 • u₁ = -(c 0 • u₀) := eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun z => (c 1)⁻¹ • z) hsum
      simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h2
      rw [h2, ← neg_smul, neg_mul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u₀))
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    by_contra h0
    apply hu₀
    have h2 := congrArg (fun z => (c 0)⁻¹ • z) hc
    simpa [smul_smul, inv_mul_cancel₀ h0] using h2
  intro i
  fin_cases i <;> assumption

/-- **Schur's Theorem (`Theorem 1.2`, Matrix Form, Arbitrary Field `F`):**
Every nonzero linear subspace `S ≤ M_{n,p}(F)` whose elements all have rank `≤ 1` satisfies either:
`(i)` all matrices in `S` have rows proportional to a single nonzero vector `v : F^p`
(`S = U₀.map (outerLeftLinear v)`), OR
`(ii)` all matrices in `S` have columns proportional to a single nonzero vector `u : F^n`
(`S = V₀.map (outerRightLinear u)`). -/
theorem schur_rank_le_one_matrix {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F))
    (hne : S ≠ ⊥) (hrk : ∀ A ∈ S, A.rank ≤ 1) :
    (∃ (v : Fin p → F) (U₀ : Submodule F (Fin n → F)),
        v ≠ 0 ∧ S = U₀.map (outerLeftLinear v)) ∨
    (∃ (u : Fin n → F) (V₀ : Submodule F (Fin p → F)),
        u ≠ 0 ∧ S = V₀.map (outerRightLinear u)) := by
  have hA₀ : ∃ A₀ ∈ S, A₀ ≠ 0 := by
    by_contra hall
    apply hne
    rw [Submodule.eq_bot_iff]
    intro A hA
    by_contra hA0
    exact hall ⟨A, hA, hA0⟩
  obtain ⟨A₀, hA₀S, hA₀0⟩ := hA₀
  have hA₀rk : A₀.rank = 1 := by
    have hle := hrk A₀ hA₀S
    have hpos : 0 < A₀.rank := by
      by_contra h0
      exact hA₀0 ((rank_eq_zero_iff A₀).mp (by omega))
    omega
  obtain ⟨u₀, v₀, hu₀, hv₀, hA₀eq⟩ := (rank_eq_one_iff_exists_vecMulVec A₀).mp hA₀rk
  by_cases hAllCol : ∀ A ∈ S, ∃ v : Fin p → F, A = Matrix.vecMulVec u₀ v
  · right
    let V₀ : Submodule F (Fin p → F) := S.comap (outerRightLinear u₀)
    refine ⟨u₀, V₀, hu₀, ?_⟩
    ext A
    constructor
    · intro hA
      obtain ⟨v, rfl⟩ := hAllCol A hA
      exact ⟨v, hA, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
  · left
    push Not at hAllCol
    obtain ⟨A₁, hA₁S, hA₁ne⟩ := hAllCol
    have hA₁0 : A₁ ≠ 0 := by
      intro h0
      apply hA₁ne 0
      rw [h0]
      ext i j; simp [Matrix.vecMulVec_apply]
    have hA₁rk : A₁.rank = 1 := by
      have hle := hrk A₁ hA₁S
      have hpos : 0 < A₁.rank := by
        by_contra h0
        exact hA₁0 ((rank_eq_zero_iff A₁).mp (by omega))
      omega
    obtain ⟨u₁, v₁, hu₁, hv₁, hA₁eq⟩ := (rank_eq_one_iff_exists_vecMulVec A₁).mp hA₁rk
    have hu₁_not : u₁ ∉ Submodule.span F {u₀} := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply hA₁ne (c • v₁)
      have : u₁ = c • u₀ := hc.symm
      rw [hA₁eq, this]
      ext i j; simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hu_li : LinearIndependent F ![u₀, u₁] := linearIndependent_pair_of_notMem hu₀ hu₁_not
    have hv₁_mem : v₁ ∈ Submodule.span F {v₀} := by
      by_contra hv_not
      have hv_li : LinearIndependent F ![v₀, v₁] :=
        linearIndependent_pair_of_notMem hv₀ hv_not
      have hsum_mem : A₀ + A₁ ∈ S := S.add_mem hA₀S hA₁S
      have hsum_rk : (A₀ + A₁).rank = 2 := by
        rw [hA₀eq, hA₁eq]
        exact rank_vecMulVec_add_vecMulVec_eq_two hu_li hv_li
      have hle := hrk (A₀ + A₁) hsum_mem
      omega
    have hAllRow : ∀ B ∈ S, ∃ u : Fin n → F, B = Matrix.vecMulVec u v₀ := by
      intro B hBS
      by_cases hB0 : B = 0
      · subst hB0
        refine ⟨0, ?_⟩
        ext i j; simp [Matrix.vecMulVec_apply]
      · have hBrk : B.rank = 1 := by
          have hle := hrk B hBS
          have hpos : 0 < B.rank := by
            by_contra h0
            exact hB0 ((rank_eq_zero_iff B).mp (by omega))
          omega
        obtain ⟨u, v, hu, hv, hBeq⟩ := (rank_eq_one_iff_exists_vecMulVec B).mp hBrk
        have hnot_both : u ∉ Submodule.span F {u₀} ∨ u ∉ Submodule.span F {u₁} := by
          by_contra hboth
          push Not at hboth
          obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hboth.1
          obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hboth.2
          have hlin := Fintype.linearIndependent_iff.mp hu_li ![c₀, -c₁] (by
            rw [Fin.sum_univ_two]
            simp [hc₀, hc₁])
          have hz0 := hlin 0
          simp only [Matrix.cons_val_zero] at hz0
          apply hu
          rw [← hc₀, hz0, zero_smul]
        have hv_mem : v ∈ Submodule.span F {v₀} := by
          rcases hnot_both with hnot0 | hnot1
          · by_contra hv_not
            have hv_li := linearIndependent_pair_of_notMem hv₀ hv_not
            have hu_li' := linearIndependent_pair_of_notMem hu₀ hnot0
            have h2 := rank_vecMulVec_add_vecMulVec_eq_two hu_li' hv_li
            rw [← hA₀eq, ← hBeq] at h2
            have hle := hrk (A₀ + B) (S.add_mem hA₀S hBS)
            omega
          · have hv_mem1 : v ∈ Submodule.span F {v₁} := by
              by_contra hv_not
              have hv_li := linearIndependent_pair_of_notMem hv₁ hv_not
              have hu_li' := linearIndependent_pair_of_notMem hu₁ hnot1
              have h2 := rank_vecMulVec_add_vecMulVec_eq_two hu_li' hv_li
              rw [← hA₁eq, ← hBeq] at h2
              have hle := hrk (A₁ + B) (S.add_mem hA₁S hBS)
              omega
            exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem) hv_mem1
        obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hv_mem
        refine ⟨k • u, ?_⟩
        rw [hBeq, ← hk]
        ext i j; simp [Matrix.vecMulVec_apply]; ring
    let U₀ : Submodule F (Fin n → F) := S.comap (outerLeftLinear v₀)
    refine ⟨v₀, U₀, hv₀, ?_⟩
    ext A
    constructor
    · intro hA
      obtain ⟨u, rfl⟩ := hAllRow A hA
      exact ⟨u, hA, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu

/-- Rank-one linear map `x ↦ f x • y` in `U →ₗ[F] V` with fixed `f : U*`. -/
def rankOneLeft {F U V : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (f : Module.Dual F U) : V →ₗ[F] (U →ₗ[F] V) where
  toFun y := f.smulRight y
  map_add' y₁ y₂ := by ext x; simp [smul_add]
  map_smul' c y := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.smulRight_apply]
    exact smul_comm (f x) c y

/-- Rank-one linear map `x ↦ f x • y` in `U →ₗ[F] V` with fixed `y : V`. -/
def rankOneRight {F U V : Type*} [CommRing F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (y : V) : Module.Dual F U →ₗ[F] (U →ₗ[F] V) where
  toFun f := f.smulRight y
  map_add' f₁ f₂ := by ext x; simp [add_smul]
  map_smul' c f := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
    exact mul_smul c (f x) y

/-- **Schur's Theorem (`Theorem 1.2`, Coordinate-Free `Hom(U, V)` Form, Arbitrary Field `F`):**
For finite-dimensional spaces `U, V` over ANY field `F` and any nonzero `S ≤ Hom(U, V)` whose
elements all have rank `≤ 1`, either `S = rankOneLeft f '' V₀` (`f ≠ 0`, `V₀ ≤ V`) or
`S = rankOneRight y '' U₀` (`y ≠ 0`, `U₀ ≤ U*`). -/
theorem schur_rank_le_one {F U V : Type*} [Field F] [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Submodule F (U →ₗ[F] V)) (hne : S ≠ ⊥)
    (hrk : ∀ T ∈ S, Module.finrank F (LinearMap.range T) ≤ 1) :
    (∃ (f : Module.Dual F U) (V₀ : Submodule F V),
        f ≠ 0 ∧ S = V₀.map (rankOneLeft f)) ∨
    (∃ (y : V) (U₀ : Submodule F (Module.Dual F U)),
        y ≠ 0 ∧ S = U₀.map (rankOneRight y)) := by
  classical
  let p := Module.finrank F U
  let n := Module.finrank F V
  let bU : Module.Basis (Fin p) F U :=
    (Module.finBasis F U).reindex (Fintype.equivFinOfCardEq (by simp [p]))
  let bV : Module.Basis (Fin n) F V :=
    (Module.finBasis F V).reindex (Fintype.equivFinOfCardEq (by simp [n]))
  let eMat : (U →ₗ[F] V) ≃ₗ[F] Matrix (Fin n) (Fin p) F := LinearMap.toMatrix bU bV
  let SM : Submodule F (Matrix (Fin n) (Fin p) F) := S.map eMat.toLinearMap
  have hSM_ne : SM ≠ ⊥ := by
    intro hbot
    apply hne
    rw [Submodule.eq_bot_iff]
    intro T hT
    have hmem : eMat T ∈ SM := ⟨T, hT, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact eMat.injective (by simpa using hmem)
  have hSM_rk : ∀ A ∈ SM, A.rank ≤ 1 := by
    rintro _ ⟨T, hT, rfl⟩
    have hEq : (eMat T).mulVecLin =
        bV.equivFun.toLinearMap ∘ₗ T ∘ₗ bU.equivFun.symm.toLinearMap := by
      apply LinearMap.ext
      intro x
      apply funext
      intro i
      simp only [eMat, Matrix.mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply]
      have hx : bU.equivFun.symm x = ∑ j : Fin p, x j • bU j := by
        simp [Module.Basis.equivFun_symm_apply]
      rw [hx, map_sum]
      simp only [map_smul, smul_eq_mul, map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have hrange : LinearMap.range (eMat T).mulVecLin =
        (LinearMap.range T).map bV.equivFun.toLinearMap := by
      ext z
      simp only [hEq, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨T (bU.equivFun.symm x), ⟨bU.equivFun.symm x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨bU.equivFun u, by simp⟩
    change Module.finrank F (LinearMap.range (eMat T).mulVecLin) ≤ 1
    rw [hrange, LinearEquiv.finrank_map_eq]
    exact hrk T hT
  have houter : ∀ (y : V) (f : Module.Dual F U),
      eMat (f.smulRight y) = Matrix.vecMulVec (bV.repr y) (fun j => f (bU j)) := by
    intro y f
    ext i j
    simp only [eMat, LinearMap.toMatrix_apply, LinearMap.smulRight_apply, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    exact mul_comm _ _
  rcases schur_rank_le_one_matrix SM hSM_ne hSM_rk with ⟨v, U₀, hv, hSMeq⟩ | ⟨u, V₀, hu, hSMeq⟩
  · left
    let f : Module.Dual F U := bU.constr F v
    have hf : f ≠ 0 := by
      intro hf0
      apply hv
      ext j
      have hj := congrArg (fun φ : Module.Dual F U => φ (bU j)) hf0
      simpa [f] using hj
    let V₀' : Submodule F V := U₀.map bV.equivFun.symm.toLinearMap
    refine ⟨f, V₀', hf, ?_⟩
    have hrepr_symm : ∀ (w : Fin n → F) (i : Fin n),
        bV.repr (bV.equivFun.symm w) i = w i := fun w i => by
      rw [← Module.Basis.equivFun_apply]
      exact congrFun (bV.equivFun.apply_symm_apply w) i
    ext T
    constructor
    · intro hT
      have hmem : eMat T ∈ SM := ⟨T, hT, rfl⟩
      rw [hSMeq] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      refine ⟨bV.equivFun.symm w, ⟨w, hw, rfl⟩, ?_⟩
      apply eMat.injective
      change eMat (f.smulRight (bV.equivFun.symm w)) = eMat T
      rw [houter, ← hweq]
      ext i j
      simp only [Matrix.vecMulVec_apply, outerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk,
        f, Module.Basis.constr_basis]
      rw [hrepr_symm w i]
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      have hmem : outerLeftLinear v w ∈ SM := by
        rw [hSMeq]
        exact ⟨w, hw, rfl⟩
      obtain ⟨T', hT', hT'eq⟩ := hmem
      have hT'eq' : eMat T' = outerLeftLinear v w := hT'eq
      have hEq : eMat (rankOneLeft f (bV.equivFun.symm w)) = eMat T' := by
        change eMat (f.smulRight (bV.equivFun.symm w)) = eMat T'
        rw [houter, hT'eq']
        ext i j
        simp only [Matrix.vecMulVec_apply, outerLeftLinear, LinearMap.coe_mk, AddHom.coe_mk,
          f, Module.Basis.constr_basis]
        rw [hrepr_symm w i]
      have hT_eq : rankOneLeft f (bV.equivFun.symm w) = T' := eMat.injective hEq
      change rankOneLeft f (bV.equivFun.symm w) ∈ S
      rw [hT_eq]
      exact hT'
  · right
    let y : V := bV.equivFun.symm u
    have hy : y ≠ 0 := by
      intro hy0
      apply hu
      have h1 := congrArg bV.equivFun hy0
      rw [map_zero] at h1
      dsimp only [y] at h1
      rw [bV.equivFun.apply_symm_apply] at h1
      exact h1
    let φMap : (Fin p → F) →ₗ[F] Module.Dual F U :=
      { toFun := fun v => bU.constr F v
        map_add' := fun v₁ v₂ => by apply bU.ext; intro i; simp
        map_smul' := fun c v => by apply bU.ext; intro i; simp }
    let U₀' : Submodule F (Module.Dual F U) := V₀.map φMap
    refine ⟨y, U₀', hy, ?_⟩
    have hrepr_y : ∀ i : Fin n, bV.repr y i = u i := fun i => by
      rw [← Module.Basis.equivFun_apply]
      exact congrFun (bV.equivFun.apply_symm_apply u) i
    ext T
    constructor
    · intro hT
      have hmem : eMat T ∈ SM := ⟨T, hT, rfl⟩
      rw [hSMeq] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      refine ⟨φMap w, ⟨w, hw, rfl⟩, ?_⟩
      apply eMat.injective
      change eMat ((φMap w).smulRight y) = eMat T
      rw [houter, ← hweq]
      ext i j
      simp only [Matrix.vecMulVec_apply, outerRightLinear, LinearMap.coe_mk, AddHom.coe_mk,
        φMap, Module.Basis.constr_basis]
      rw [hrepr_y i]
    · rintro ⟨f, ⟨w, hw, rfl⟩, rfl⟩
      have hmem : outerRightLinear u w ∈ SM := by
        rw [hSMeq]
        exact ⟨w, hw, rfl⟩
      obtain ⟨T', hT', hT'eq⟩ := hmem
      have hT'eq' : eMat T' = outerRightLinear u w := hT'eq
      have hEq : eMat (rankOneRight y (φMap w)) = eMat T' := by
        change eMat ((φMap w).smulRight y) = eMat T'
        rw [houter, hT'eq']
        ext i j
        simp only [Matrix.vecMulVec_apply, outerRightLinear, LinearMap.coe_mk, AddHom.coe_mk,
          φMap, Module.Basis.constr_basis]
        rw [hrepr_y i]
      have hT_eq : rankOneRight y (φMap w) = T' := eMat.injective hEq
      change rankOneRight y (φMap w) ∈ S
      rw [hT_eq]
      exact hT'

/-! ## Section 2: Inline Range-Compatible Homomorphisms (`arXiv:1307.3574 Prop. 2.5(a)`) -/

/-- **Row-Space-Compatible Linear Maps to `F^p` (`1307.3574 Prop. 2.5(a)`, Vector Case):**
Over ANY field `F` (arbitrary characteristic and cardinality, including `|F| = 2`), every
`F`-linear map `φ : M_{m,p}(F) →ₗ[F] F^p` satisfying `∀ A, φ A ∈ range Aᵀ` has the form
`φ A = Aᵀ *ᵥ y` for a fixed `y : F^m`. -/
theorem rowSpaceCompatible_eq_vecMul {F : Type*} [Field F] {m p : Nat}
    (φ : Matrix (Fin m) (Fin p) F →ₗ[F] (Fin p → F))
    (hcomp : ∀ A : Matrix (Fin m) (Fin p) F, φ A ∈ LinearMap.range Aᵀ.mulVecLin) :
    ∃ y : Fin m → F, ∀ A : Matrix (Fin m) (Fin p) F, φ A = Aᵀ.mulVec y := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨0, fun A => ?_⟩
    ext j; exact Fin.elim0 j
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  let E : Fin m → Fin p → Matrix (Fin m) (Fin p) F := fun i j =>
    Matrix.of fun r c => if r = i ∧ c = j then (1 : F) else 0
  have hE_coord : ∀ (i : Fin m) (j k : Fin p), k ≠ j → (φ (E i j)) k = 0 := by
    intro i j k hkj
    obtain ⟨w, hw⟩ := hcomp (E i j)
    have hk := congrArg (fun v : Fin p → F => v k) hw
    have hmul : (E i j)ᵀ.mulVec w k = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, E, Matrix.of_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [hkj]
    rw [← hk, Matrix.mulVecLin_apply, hmul]
  have hE_eq : ∀ (i : Fin m) (j k : Fin p), (φ (E i j)) j = (φ (E i k)) k := by
    intro i j k
    by_cases hjk : j = k
    · subst hjk; rfl
    · obtain ⟨w, hw⟩ := hcomp (E i j + E i k)
      have hj_eq : (φ (E i j + E i k)) j = w i := by
        have h1 := congrArg (fun v : Fin p → F => v j) hw
        have hmul : (E i j + E i k)ᵀ.mulVec w j = w i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply, E,
            Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp [hjk]
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← h1, Matrix.mulVecLin_apply, hmul]
      have hk_eq : (φ (E i j + E i k)) k = w i := by
        have h1 := congrArg (fun v : Fin p → F => v k) hw
        have hmul : (E i j + E i k)ᵀ.mulVec w k = w i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply, E,
            Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp [Ne.symm hjk]
          · intro r _ hr; simp [hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← h1, Matrix.mulVecLin_apply, hmul]
      have hj_lin : (φ (E i j + E i k)) j = (φ (E i j)) j := by
        rw [map_add, Pi.add_apply, hE_coord i k j hjk, add_zero]
      have hk_lin : (φ (E i j + E i k)) k = (φ (E i k)) k := by
        rw [map_add, Pi.add_apply, hE_coord i j k (Ne.symm hjk), zero_add]
      rw [← hj_lin, hj_eq, ← hk_eq, hk_lin]
  let j₀ : Fin p := ⟨0, hp_pos⟩
  let y : Fin m → F := fun i => (φ (E i j₀)) j₀
  refine ⟨y, fun A => ?_⟩
  have hA_eq : A = ∑ i : Fin m, ∑ j : Fin p, A i j • E i j := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hA_eq]
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k]
  · change A i k * (φ (E i k)) k = A i k * y i
    rw [hE_eq i k j₀]
  · intro j _ hj
    rw [hE_coord i j k hj.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Row-Space-Compatible Matrix Homomorphisms (`1307.3574 Prop. 2.5(a)`, Left-Multiplication):**
Every `F`-linear map `L : M_{m,p}(F) →ₗ[F] M_{q,p}(F)` satisfying
`∀ A, range (L A)ᵀ ≤ range Aᵀ` has the form `L A = Y * A` for a fixed `Y : M_{q,m}(F)`. -/
theorem rowSpaceCompatible_eq_leftMul {F : Type*} [Field F] {m p q : Nat}
    (L : Matrix (Fin m) (Fin p) F →ₗ[F] Matrix (Fin q) (Fin p) F)
    (hcomp : ∀ A : Matrix (Fin m) (Fin p) F,
      LinearMap.range (L A)ᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin) :
    ∃ Y : Matrix (Fin q) (Fin m) F, ∀ A : Matrix (Fin m) (Fin p) F, L A = Y * A := by
  have hrow : ∀ r : Fin q, ∃ y : Fin m → F, ∀ A : Matrix (Fin m) (Fin p) F,
      (fun j => L A r j) = Aᵀ.mulVec y := by
    intro r
    let φr : Matrix (Fin m) (Fin p) F →ₗ[F] (Fin p → F) :=
      { toFun := fun A j => L A r j
        map_add' := fun A B => by ext j; simp
        map_smul' := fun c A => by ext j; simp }
    apply rowSpaceCompatible_eq_vecMul φr
    intro A
    apply hcomp A
    refine ⟨Pi.single r 1, ?_⟩
    ext j
    simp [φr]
  choose Y hY using hrow
  refine ⟨Matrix.of Y, fun A => ?_⟩
  ext r j
  have h1 := congrFun (hY r A) j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Column-Range-Compatible Matrix Homomorphisms (`arXiv:1307.3574 Prop. 2.5(a)`):**
Over ANY field `F` (arbitrary characteristic and cardinality, including `|F| = 2`), every
`F`-linear map `L : M_{m,p}(F) →ₗ[F] M_{m,q}(F)` satisfying `∀ A, range (L A) ≤ range A` has the
form `L A = A * B` for a fixed matrix `B : M_{p,q}(F)`. -/
theorem rangeCompatible_eq_rightMul {F : Type*} [Field F] {m p q : Nat}
    (L : Matrix (Fin m) (Fin p) F →ₗ[F] Matrix (Fin m) (Fin q) F)
    (hcomp : ∀ A : Matrix (Fin m) (Fin p) F,
      LinearMap.range (L A).mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ B : Matrix (Fin p) (Fin q) F, ∀ A : Matrix (Fin m) (Fin p) F, L A = A * B := by
  let L' : Matrix (Fin p) (Fin m) F →ₗ[F] Matrix (Fin q) (Fin m) F :=
    { toFun := fun A => (L Aᵀ)ᵀ
      map_add' := fun A B => by simp [Matrix.transpose_add]
      map_smul' := fun c A => by simp [Matrix.transpose_smul] }
  have hcomp' : ∀ A : Matrix (Fin p) (Fin m) F,
      LinearMap.range (L' A)ᵀ.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
    intro A
    simpa [L'] using hcomp Aᵀ
  obtain ⟨Y, hY⟩ := rowSpaceCompatible_eq_leftMul L' hcomp'
  refine ⟨Yᵀ, fun A => ?_⟩
  have h1 := congrArg Matrix.transpose (hY Aᵀ)
  simpa [L', Matrix.transpose_mul] using h1

/-- **Sharpness Witness (`arXiv:1307.3574 Prop. 2.5(b)`, `GF(4)` Frobenius Endomorphism):**
Over `GF4` (`char = 2`, `|GF4| = 4`), the additive map `A ↦ !![(A 0 0) ^ 2]` preserves column
ranges on `M_{1,1}(GF4)` (`range(L A) ≤ range A`), yet fails `L A = A * B` for every
`B : M_{1,1}(GF4)` — proving `F`-linearity cannot be weakened to mere additivity when `n = 1`
over non-prime fields. -/
theorem prop25b_gf4_frobenius_counterexample :
    ∃ L : Matrix (Fin 1) (Fin 1) GF4 →+ Matrix (Fin 1) (Fin 1) GF4,
      (∀ A : Matrix (Fin 1) (Fin 1) GF4,
        LinearMap.range (L A).mulVecLin ≤ LinearMap.range A.mulVecLin) ∧
      ¬ ∃ B : Matrix (Fin 1) (Fin 1) GF4,
        ∀ A : Matrix (Fin 1) (Fin 1) GF4, L A = A * B := by
  let f : GF4 →+ GF4 :=
    { toFun := fun x => x * x
      map_zero' := by decide
      map_add' := by decide }
  let L : Matrix (Fin 1) (Fin 1) GF4 →+ Matrix (Fin 1) (Fin 1) GF4 :=
    { toFun := fun A => Matrix.of fun _ _ => f (A 0 0)
      map_zero' := by ext i j; fin_cases i; fin_cases j; simp [f]
      map_add' := fun A B => by
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.of_apply, Matrix.add_apply]
        exact f.map_add (A 0 0) (B 0 0) }
  refine ⟨L, ?_, ?_⟩
  · intro A
    by_cases hA : A 0 0 = 0
    · have h0 : L A = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [L, f, hA]
      rw [h0]
      rintro y ⟨x, rfl⟩
      exact ⟨0, by simp⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨fun _ => (A 0 0)⁻¹ * (L A).mulVec x 0, ?_⟩
      ext i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have hmul_eq : A.mulVec (fun _ => (A 0 0)⁻¹ * (L A).mulVec x 0) 0 =
          A 0 0 * ((A 0 0)⁻¹ * (L A).mulVec x 0) := by
        simp [Matrix.mulVec, dotProduct]
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hmul_eq, ← mul_assoc,
        mul_inv_cancel₀ hA, one_mul]
  · rintro ⟨B, hB⟩
    let M₁ : Matrix (Fin 1) (Fin 1) GF4 := 1
    let Mω : Matrix (Fin 1) (Fin 1) GF4 := Matrix.of fun _ _ => GF4.omega
    have h1 := congrFun (congrFun (hB M₁) 0) 0
    have h2 := congrFun (congrFun (hB Mω) 0) 0
    have hB00 : B 0 0 = 1 := by
      have hl : L M₁ 0 0 = 1 := by decide
      have hr : (M₁ * B) 0 0 = B 0 0 := by simp [M₁]
      rw [hl, hr] at h1
      exact h1.symm
    have hl2 : L Mω 0 0 = GF4.omega2 := by decide
    have hr2 : (Mω * B) 0 0 = GF4.omega * B 0 0 := by
      simp [Mω, Matrix.mul_apply]
    rw [hl2, hr2, hB00, mul_one] at h2
    exact absurd h2 (by decide)

/-! ## Section 3: Trace Duality and Exact Column-Evaluation Formula (`Eq. (1)`) -/

/-- Trace annihilator `S^⊥ := { V ∈ M_{p,n}(F) : ∀ A ∈ S, tr(V * A) = 0 }`. -/
def traceOrth {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) : Submodule F (Matrix (Fin p) (Fin n) F) where
  carrier := { V | ∀ A ∈ S, Matrix.trace (V * A) = 0 }
  zero_mem' A _ := by simp
  add_mem' h₁ h₂ A hA := by
    rw [Matrix.add_mul, Matrix.trace_add, h₁ A hA, h₂ A hA, add_zero]
  smul_mem' c V hV A hA := by
    rw [Matrix.smul_mul, Matrix.trace_smul, hV A hA, smul_zero]

/-- Membership characterization for `traceOrth S`. -/
@[simp]
theorem mem_traceOrth_iff {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (V : Matrix (Fin p) (Fin n) F) :
    V ∈ traceOrth S ↔ ∀ A ∈ S, Matrix.trace (V * A) = 0 :=
  Iff.rfl

/-- Exact trace pairing identity for rank-one outer products:
`tr(V * vecMulVec y φ) = (V *ᵥ y) ⬝ᵥ φ`. -/
theorem trace_mul_vecMulVec {F : Type*} [CommRing F] {n p : Nat}
    (V : Matrix (Fin p) (Fin n) F) (y : Fin n → F) (φ : Fin p → F) :
    Matrix.trace (V * Matrix.vecMulVec y φ) = (V.mulVec y) ⬝ᵥ φ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def matFlattenEquiv (F : Type*) [Field F] (n p : Nat) :
    Matrix (Fin n) (Fin p) F ≃ₗ[F] (Fin (n * p) → F) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j => v (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp
  right_inv v := by
    ext k
    change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
    rw [finProdFinEquiv.apply_symm_apply]
  map_add' A B := by ext k; simp
  map_smul' c A := by ext k; simp

private theorem matFlattenEquiv_apply_pair {F : Type*} [Field F] {n p : Nat}
    (M : Matrix (Fin n) (Fin p) F) (i : Fin n) (j : Fin p) :
    matFlattenEquiv F n p M (finProdFinEquiv (i, j)) = M i j := by
  change M (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = M i j
  rw [finProdFinEquiv.symm_apply_apply]

private theorem trace_mul_eq_dotProduct_flatten {F : Type*} [Field F] {n p : Nat}
    (V : Matrix (Fin p) (Fin n) F) (A : Matrix (Fin n) (Fin p) F) :
    Matrix.trace (V * A) = (matFlattenEquiv F n p Vᵀ) ⬝ᵥ (matFlattenEquiv F n p A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [matFlattenEquiv_apply_pair, matFlattenEquiv_apply_pair, Matrix.transpose_apply]

/-- Dimension complement identity under trace duality:
`dim S + dim (traceOrth S) = n * p`. -/
theorem finrank_add_finrank_traceOrth {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) :
    Module.finrank F S + Module.finrank F (traceOrth S) = n * p := by
  let eA := matFlattenEquiv F n p
  let eV : Matrix (Fin p) (Fin n) F ≃ₗ[F] (Fin (n * p) → F) :=
    (transposeEquiv F p n).trans eA
  have hOrth : (traceOrth S).map eV.toLinearMap = dotOrth (S.map eA.toLinearMap) := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_dotOrth_iff, mem_traceOrth_iff]
    constructor
    · rintro ⟨V, hV, rfl⟩ u ⟨A, hA, rfl⟩
      change eA Vᵀ ⬝ᵥ eA A = 0
      rw [← trace_mul_eq_dotProduct_flatten V A]
      exact hV A hA
    · intro hw
      refine ⟨eV.symm w, fun A hA => ?_, eV.apply_symm_apply w⟩
      have h1 := hw (eA A) ⟨A, hA, rfl⟩
      have heq : eA (eV.symm w)ᵀ = w := eV.apply_symm_apply w
      rw [trace_mul_eq_dotProduct_flatten, heq]
      exact h1
  have hdimS : Module.finrank F (S.map eA.toLinearMap) = Module.finrank F S :=
    LinearEquiv.finrank_map_eq eA S
  have hdimT : Module.finrank F ((traceOrth S).map eV.toLinearMap) =
      Module.finrank F (traceOrth S) :=
    LinearEquiv.finrank_map_eq eV (traceOrth S)
  rw [← hdimS, ← hdimT, hOrth]
  exact finrank_add_finrank_dotOrth (S.map eA.toLinearMap)

/-- Double-orthogonality identity for trace duality: `traceOrth (traceOrth S) = S`. -/
@[simp]
theorem traceOrth_traceOrth {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) :
    traceOrth (traceOrth S) = S := by
  have hle : S ≤ traceOrth (traceOrth S) := by
    intro A hA V hV
    rw [Matrix.trace_mul_comm]
    exact hV A hA
  have h1 := finrank_add_finrank_traceOrth S
  have h2 := finrank_add_finrank_traceOrth (traceOrth S)
  rw [mul_comm p n] at h2
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Column evaluation map `y^ : traceOrth S →ₗ[F] F^p` sending `V ↦ V *ᵥ y`. -/
def colEval {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (y : Fin n → F) :
    traceOrth S →ₗ[F] (Fin p → F) where
  toFun V := V.1.mulVec y
  map_add' V₁ V₂ := Matrix.add_mulVec V₁.1 V₂.1 y
  map_smul' c V := Matrix.smul_mulVec c V.1 y

/-- Linear dependence of `colEval S y` on `y : F^n`. -/
def colEvalMap {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) :
    (Fin n → F) →ₗ[F] (traceOrth S →ₗ[F] (Fin p → F)) where
  toFun := colEval S
  map_add' y₁ y₂ := by
    ext V i
    simp [colEval, Matrix.mulVec_add]
  map_smul' c y := by
    ext V i
    simp [colEval, Matrix.mulVec_smul]

/-- Rank-one slice `S(y) := { φ ∈ F^p : vecMulVec y φ ∈ S }`. -/
def sliceAt {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (y : Fin n → F) : Submodule F (Fin p → F) :=
  S.comap (outerRightLinear y)

/-- Membership characterization for `sliceAt S y`. -/
@[simp]
theorem mem_sliceAt_iff {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (y : Fin n → F) (φ : Fin p → F) :
    φ ∈ sliceAt S y ↔ Matrix.vecMulVec y φ ∈ S :=
  Iff.rfl

/-- Exact duality between rank-one slices and `colEval` ranges:
`sliceAt S y = dotOrth (range (colEval S y))`. -/
theorem sliceAt_eq_dotOrth_range_colEval {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (y : Fin n → F) :
    sliceAt S y = dotOrth (LinearMap.range (colEval S y)) := by
  ext φ
  rw [mem_sliceAt_iff, mem_dotOrth_iff]
  conv_lhs => rw [← traceOrth_traceOrth S]
  constructor
  · rintro hmem _ ⟨V, rfl⟩
    change φ ⬝ᵥ V.1.mulVec y = 0
    rw [dotProduct_comm, ← trace_mul_vecMulVec, Matrix.trace_mul_comm]
    exact hmem V.1 V.2
  · intro horth V hV
    rw [Matrix.trace_mul_comm, trace_mul_vecMulVec, dotProduct_comm]
    exact horth (V.mulVec y) ⟨⟨V, hV⟩, rfl⟩

/-- **Pazzis `Eq. (1)` (`rk y^ + dim S(y) = p`):**
For every `S ≤ M_{n,p}(F)` and every `y ∈ F^n`,
`rk(colEval S y) + dim(sliceAt S y) = p`. -/
theorem rank_colEval_add_finrank_sliceAt {F : Type*} [Field F] {n p : Nat}
    (S : Submodule F (Matrix (Fin n) (Fin p) F)) (y : Fin n → F) :
    Module.finrank F (LinearMap.range (colEval S y)) + Module.finrank F (sliceAt S y) = p := by
  rw [sliceAt_eq_dotOrth_range_colEval]
  exact finrank_add_finrank_dotOrth (LinearMap.range (colEval S y))

/-! ## Section 4: Substitution (`Lemma 3.1`), Extraction (`Lemma 3.2`), and Line Minor Vanishing -/

/-- A matrix with linearly independent rows has rank equal to its row count `n`. -/
theorem rank_eq_height_of_linearIndependent_rows {F : Type*} [Field F] {n p : Nat}
    {M : Matrix (Fin n) (Fin p) F} (h : LinearIndependent F (fun i : Fin n => M.row i)) :
    M.rank = n := by
  have hr : M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
  rw [hr]
  apply le_antisymm (matrix_rank_le_cols Mᵀ)
  have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v₁ v₂ hv
    have h0 : Mᵀ.mulVec (v₁ - v₂) = 0 := by
      simp only [Matrix.mulVecLin_apply] at hv
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hlin : ∑ i : Fin n, (v₁ - v₂) i • M.row i = 0 := by
      ext j
      have hj := congrFun h0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
      simpa [mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp h (v₁ - v₂) hlin
    ext i
    exact sub_eq_zero.mp (hv0 i)
  have hnr := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnr
  exact hnr.ge

private theorem exists_inj_avoid {a b : Nat} (hle : a + 1 ≤ b) (j₀ : Fin b) :
    ∃ f : Fin a ↪ Fin b, ∀ i : Fin a, f i ≠ j₀ := by
  let g : Fin a → Fin b := fun i =>
    if i.val < j₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hg_val : ∀ i : Fin a, (g i).val = if i.val < j₀.val then i.val else i.val + 1 := by
    intro i; dsimp [g]; split_ifs <;> rfl
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ hEq
    have hv := congrArg Fin.val hEq
    rw [hg_val i₁, hg_val i₂] at hv
    split_ifs at hv <;> apply Fin.ext <;> omega
  refine ⟨⟨g, hg_inj⟩, fun i h => ?_⟩
  have hv := congrArg Fin.val h
  change (g i).val = j₀.val at hv
  rw [hg_val i] at hv
  split_ifs at hv <;> omega

private theorem exists_equiv_avoid {n : Nat} (i₀ : Fin n) {b : Nat} (hle : n ≤ b)
    (j₀ : Fin b) :
    ∃ f : Fin n → Fin b, Function.Injective f ∧ f i₀ = j₀ := by
  have hn_pos : 0 < n := Fin.pos i₀
  have hle' : (n - 1) + 1 ≤ b := by omega
  obtain ⟨g, hg⟩ := exists_inj_avoid hle' j₀
  let idx : (i : Fin n) → i ≠ i₀ → Fin (n - 1) := fun i hi =>
    if hlt : i.val < i₀.val then ⟨i.val, by have := i₀.isLt; omega⟩
    else ⟨i.val - 1, by
      have hne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
      have := i.isLt; have := i₀.isLt; omega⟩
  have hidx_val : ∀ (i : Fin n) (hi : i ≠ i₀),
      (idx i hi).val = if i.val < i₀.val then i.val else i.val - 1 := by
    intro i hi; dsimp [idx]; split_ifs <;> rfl
  let f : Fin n → Fin b := fun i => if hi : i = i₀ then j₀ else g (idx i hi)
  refine ⟨f, ?_, by simp [f]⟩
  intro i₁ i₂ hEq
  by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
  · rw [h1, h2]
  · exfalso
    have h' : j₀ = g (idx i₂ h2) := by simpa [f, h1, h2] using hEq
    exact hg (idx i₂ h2) h'.symm
  · exfalso
    have h' : g (idx i₁ h1) = j₀ := by simpa [f, h1, h2] using hEq
    exact hg (idx i₁ h1) h'
  · have h' : g (idx i₁ h1) = g (idx i₂ h2) := by simpa [f, h1, h2] using hEq
    have hidx := g.injective h'
    have hv := congrArg Fin.val hidx
    rw [hidx_val i₁ h1, hidx_val i₂ h2] at hv
    have hne1 : i₁.val ≠ i₀.val := fun h => h1 (Fin.ext h)
    have hne2 : i₂.val ≠ i₀.val := fun h => h2 (Fin.ext h)
    split_ifs at hv <;> apply Fin.ext <;> omega

/-- **Substitution Lemma (`Lemma 3.1`, Arbitrary Field `F`):**
Let `0 < n ≤ p` and `A ∈ M_{n,p}(F)` have nonzero first row (`row 0`). If either `col 0` is
nonzero or `n < p`, then keeping row `0` and column `0` of `A` intact and modifying only the
lower-right `(n - 1) × (p - 1)` entries yields a full-rank matrix `B` (`B.rank = n`). -/
theorem substitution_lemma {F : Type*} [Field F] {n p : Nat}
    (hn : 0 < n) (hnp : n ≤ p) (A : Matrix (Fin n) (Fin p) F)
    (hrow : ∃ j : Fin p, A ⟨0, hn⟩ j ≠ 0)
    (hcol : (∃ i : Fin n, A i ⟨0, lt_of_lt_of_le hn hnp⟩ ≠ 0) ∨ n < p) :
    ∃ B : Matrix (Fin n) (Fin p) F,
      (∀ j : Fin p, B ⟨0, hn⟩ j = A ⟨0, hn⟩ j) ∧
      (∀ i : Fin n, B i ⟨0, lt_of_lt_of_le hn hnp⟩ = A i ⟨0, lt_of_lt_of_le hn hnp⟩) ∧
      B.rank = n := by
  have hp_pos : 0 < p := lt_of_lt_of_le hn hnp
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · subst hn1
    refine ⟨A, fun _ => rfl, fun _ => rfl, ?_⟩
    apply rank_eq_height_of_linearIndependent_rows
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    rw [Fin.sum_univ_one] at hc
    obtain ⟨j, hj⟩ := hrow
    have hcj := congrFun hc j
    simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right hj
  have hn' : 1 < n := hn2
  let n1 := n - 1
  let p1 := p - 1
  have hn1 : n = n1 + 1 := (Nat.sub_add_cancel hn).symm
  have hp1 : p = p1 + 1 := (Nat.sub_add_cancel hp_pos).symm
  have hn1_pos : 0 < n1 := by omega
  have hnp1 : n1 ≤ p1 := by omega
  by_cases ha : A ⟨0, hn⟩ ⟨0, hp_pos⟩ ≠ 0
  · let B : Matrix (Fin n) (Fin p) F := Matrix.of fun i j =>
      if i.val = 0 ∨ j.val = 0 then A i j
      else (A i ⟨0, hp_pos⟩ * (A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ * A ⟨0, hn⟩ j) +
        (if i.val = j.val then 1 else 0)
    refine ⟨B, fun j => by simp [B], fun i => by simp [B], ?_⟩
    apply rank_eq_height_of_linearIndependent_rows
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_rest : ∀ i : Fin n, i.val ≠ 0 → c i = 0 := by
      intro i hi0
      let j : Fin p := ⟨i.val, lt_of_lt_of_le i.isLt hnp⟩
      have hj0 : j.val ≠ 0 := hi0
      have h0 : ∑ r : Fin n, c r * B r ⟨0, hp_pos⟩ = 0 := by
        simpa [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hc ⟨0, hp_pos⟩
      have hi_eq : ∑ r : Fin n, c r * B r j = 0 := by
        simpa [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hc j
      have hc0_val : c ⟨0, hn⟩ = -(∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          c r * A r ⟨0, hp_pos⟩) * (A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun r : Fin n => c r * B r ⟨0, hp_pos⟩) (Finset.mem_univ ⟨0, hn⟩)
        rw [h0] at hsplit
        have hB0 : B ⟨0, hn⟩ ⟨0, hp_pos⟩ = A ⟨0, hn⟩ ⟨0, hp_pos⟩ := by simp [B]
        have hBr : ∀ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            c r * B r ⟨0, hp_pos⟩ = c r * A r ⟨0, hp_pos⟩ := fun r _ => by simp [B]
        rw [hB0, Finset.sum_congr rfl hBr] at hsplit
        have hmul : c ⟨0, hn⟩ * A ⟨0, hn⟩ ⟨0, hp_pos⟩ =
            -(∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), c r * A r ⟨0, hp_pos⟩) :=
          eq_neg_of_add_eq_zero_left hsplit
        calc c ⟨0, hn⟩ = (c ⟨0, hn⟩ * A ⟨0, hn⟩ ⟨0, hp_pos⟩) * (A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = _ := by rw [hmul]
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun r : Fin n => c r * B r j) (Finset.mem_univ ⟨0, hn⟩)
      rw [hi_eq] at hsplit2
      have hB0j : B ⟨0, hn⟩ j = A ⟨0, hn⟩ j := by simp [B]
      have hBrj : ∀ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), c r * B r j =
          (c r * A r ⟨0, hp_pos⟩) * ((A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ * A ⟨0, hn⟩ j) +
            (if r = i then c i else 0) := by
        intro r hr
        have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hr_eq : B r j =
            (A r ⟨0, hp_pos⟩ * (A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ * A ⟨0, hn⟩ j) +
              (if r.val = j.val then 1 else 0) := by
          simp [B, hr0, hj0]
        rw [hr_eq, mul_add]
        congr 1
        · ring
        · by_cases hri : r = i
          · subst hri; simp [j]
          · have hne : r.val ≠ j.val := fun h => hri (Fin.ext h)
            simp [hri, hne]
      rw [hB0j, Finset.sum_congr rfl hBrj, Finset.sum_add_distrib, ← Finset.sum_mul,
        hc0_val] at hsplit2
      have hcancel :
          -(∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), c r * A r ⟨0, hp_pos⟩) *
              (A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ * A ⟨0, hn⟩ j +
            (∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), c r * A r ⟨0, hp_pos⟩) *
              ((A ⟨0, hn⟩ ⟨0, hp_pos⟩)⁻¹ * A ⟨0, hn⟩ j) = 0 := by ring
      have hi_mem : i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n) :=
        Finset.mem_erase.mpr ⟨fun h => hi0 (congrArg Fin.val h), Finset.mem_univ _⟩
      rw [← add_assoc, hcancel, zero_add, Finset.sum_ite_eq'] at hsplit2
      simp only [hi_mem, ↓reduceIte] at hsplit2
      exact hsplit2
    have hc0 : c ⟨0, hn⟩ = 0 := by
      have h0 := congrFun hc ⟨0, hp_pos⟩
      simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h0
      rw [Finset.sum_eq_single ⟨0, hn⟩] at h0
      · have hB00 : B ⟨0, hn⟩ ⟨0, hp_pos⟩ = A ⟨0, hn⟩ ⟨0, hp_pos⟩ := by simp [B]
        rw [hB00] at h0
        exact (mul_eq_zero.mp h0).resolve_right ha
      · intro r _ hr
        have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
        rw [hc_rest r hr0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro i
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, hn⟩ := Fin.ext hi0
      simpa [this] using hc0
    · exact hc_rest i hi0
  · have ha0 : A ⟨0, hn⟩ ⟨0, hp_pos⟩ = 0 := not_ne_iff.mp ha
    have hj₀ : ∃ j₀ : Fin p, j₀.val ≠ 0 ∧ A ⟨0, hn⟩ j₀ ≠ 0 := by
      obtain ⟨j, hj⟩ := hrow
      by_cases hj0 : j.val = 0
      · exfalso
        have hj_eq : j = ⟨0, hp_pos⟩ := Fin.ext hj0
        rw [hj_eq] at hj
        exact hj ha0
      · exact ⟨j, hj0, hj⟩
    obtain ⟨j₀, hj₀_ne, hj₀⟩ := hj₀
    by_cases hcol0 : ∃ i₀ : Fin n, i₀.val ≠ 0 ∧ A i₀ ⟨0, hp_pos⟩ ≠ 0
    · obtain ⟨i₀, hi₀_ne, hi₀⟩ := hcol0
      let i₀' : Fin n1 := ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
      let j₀' : Fin p1 := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
      obtain ⟨f, hf_inj, hf_i₀⟩ := exists_equiv_avoid i₀' hnp1 j₀'
      let B : Matrix (Fin n) (Fin p) F := Matrix.of fun i j =>
        if i.val = 0 ∨ j.val = 0 then A i j
        else if j.val - 1 = (f ⟨i.val - 1, by have := i.isLt; omega⟩).val ∧ i.val ≠ i₀.val
          then 1 else 0
      refine ⟨B, fun j => by simp [B], fun i => by simp [B], ?_⟩
      apply rank_eq_height_of_linearIndependent_rows
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c ⟨0, hn⟩ = 0 := by
        have hcol_j₀ := congrFun hc j₀
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hcol_j₀
        have hrest : ∀ r : Fin n, r.val ≠ 0 → B r j₀ = 0 := by
          intro r hr0
          by_cases hri₀ : r = i₀
          · subst hri₀
            simp [B, hr0, hj₀_ne]
          · have hne : j₀.val - 1 ≠ (f ⟨r.val - 1, by have := r.isLt; omega⟩).val := by
              intro heq
              have hfeq : f ⟨r.val - 1, by have := r.isLt; omega⟩ = f i₀' := by
                rw [hf_i₀]; apply Fin.ext; dsimp [j₀']; omega
              have hidx := hf_inj hfeq
              have hv := congrArg Fin.val hidx
              dsimp [i₀'] at hv
              apply hri₀; apply Fin.ext; omega
            simp [B, hr0, hj₀_ne, hne]
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun r : Fin n => c r * B r j₀) (Finset.mem_univ ⟨0, hn⟩)
        rw [hcol_j₀] at hsplit
        have hsum0 : ∑ r ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), c r * B r j₀ = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
          rw [hrest r hr0, mul_zero]
        rw [hsum0, add_zero] at hsplit
        have hB0j : B ⟨0, hn⟩ j₀ = A ⟨0, hn⟩ j₀ := by simp [B]
        rw [hB0j] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_right hj₀
      have hc_other : ∀ r : Fin n, r.val ≠ 0 → r ≠ i₀ → c r = 0 := by
        intro r hr0 hri₀
        let jr : Fin p := ⟨(f ⟨r.val - 1, by have := r.isLt; omega⟩).val + 1,
          by have := (f ⟨r.val - 1, by have := r.isLt; omega⟩).isLt; omega⟩
        have hjr0 : jr.val ≠ 0 := by dsimp [jr]; omega
        have hcol_jr := congrFun hc jr
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hcol_jr
        rw [Finset.sum_eq_single r] at hcol_jr
        · have hBrr : B r jr = 1 := by
            have hval : jr.val - 1 = (f ⟨r.val - 1, by have := r.isLt; omega⟩).val := rfl
            have hne : r.val ≠ i₀.val := fun h => hri₀ (Fin.ext h)
            simp [B, hr0, hjr0, hval, hne]
          rw [hBrr, mul_one] at hcol_jr
          exact hcol_jr
        · intro s _ hs
          by_cases hs0 : s.val = 0
          · have hs_eq : s = ⟨0, hn⟩ := Fin.ext hs0
            rw [hs_eq, hc0, zero_mul]
          · by_cases hsi₀ : s = i₀
            · subst hsi₀
              have hB0 : B s jr = 0 := by simp [B, hs0, hjr0]
              rw [hB0, mul_zero]
            · have hne : jr.val - 1 ≠ (f ⟨s.val - 1, by have := s.isLt; omega⟩).val := by
                intro heq
                have hfeq : f ⟨s.val - 1, by have := s.isLt; omega⟩ =
                    f ⟨r.val - 1, by have := r.isLt; omega⟩ := by
                  apply Fin.ext; dsimp [jr] at heq; omega
                have hidx := hf_inj hfeq
                have hv := congrArg Fin.val hidx
                dsimp only at hv
                apply hs; apply Fin.ext; omega
              have hB0 : B s jr = 0 := by simp [B, hs0, hjr0, hne]
              rw [hB0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hci₀ : c i₀ = 0 := by
        have hcol0_eq := congrFun hc ⟨0, hp_pos⟩
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hcol0_eq
        rw [Finset.sum_eq_single i₀] at hcol0_eq
        · have hB_i₀ : B i₀ ⟨0, hp_pos⟩ = A i₀ ⟨0, hp_pos⟩ := by simp [B]
          rw [hB_i₀] at hcol0_eq
          exact (mul_eq_zero.mp hcol0_eq).resolve_right hi₀
        · intro s _ hs
          by_cases hs0 : s.val = 0
          · have hs_eq : s = ⟨0, hn⟩ := Fin.ext hs0
            rw [hs_eq, hc0, zero_mul]
          · rw [hc_other s hs0 hs, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hi_eq, hc0]
      · by_cases hii₀ : i = i₀
        · rw [hii₀, hci₀]
        · exact hc_other i hi0 hii₀
    · have hnp_lt : n < p := by
        rcases hcol with ⟨i, hi⟩ | hlt
        · exfalso
          by_cases hi0 : i.val = 0
          · have : i = ⟨0, hn⟩ := Fin.ext hi0
            rw [this] at hi
            exact hi ha0
          · exact hcol0 ⟨i, hi0, hi⟩
        · exact hlt
      let j₀' : Fin p1 := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
      obtain ⟨f, hf⟩ := exists_inj_avoid (by omega : n1 + 1 ≤ p1) j₀'
      let B : Matrix (Fin n) (Fin p) F := Matrix.of fun i j =>
        if i.val = 0 ∨ j.val = 0 then A i j
        else if j.val - 1 = (f ⟨i.val - 1, by have := i.isLt; omega⟩).val then 1 else 0
      refine ⟨B, fun j => by simp [B], fun i => by simp [B], ?_⟩
      apply rank_eq_height_of_linearIndependent_rows
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c ⟨0, hn⟩ = 0 := by
        have hcol_j₀ := congrFun hc j₀
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hcol_j₀
        rw [Finset.sum_eq_single ⟨0, hn⟩] at hcol_j₀
        · have hB0j : B ⟨0, hn⟩ j₀ = A ⟨0, hn⟩ j₀ := by simp [B]
          rw [hB0j] at hcol_j₀
          exact (mul_eq_zero.mp hcol_j₀).resolve_right hj₀
        · intro r _ hr
          have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
          have hne : j₀.val - 1 ≠ (f ⟨r.val - 1, by have := r.isLt; omega⟩).val := by
            intro heq
            apply hf ⟨r.val - 1, by have := r.isLt; omega⟩
            apply Fin.ext; dsimp [j₀']; omega
          have hB0 : B r j₀ = 0 := by simp [B, hr0, hj₀_ne, hne]
          rw [hB0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro r
      by_cases hr0 : r.val = 0
      · have hr_eq : r = ⟨0, hn⟩ := Fin.ext hr0
        rw [hr_eq, hc0]
      · let jr : Fin p := ⟨(f ⟨r.val - 1, by have := r.isLt; omega⟩).val + 1,
          by have := (f ⟨r.val - 1, by have := r.isLt; omega⟩).isLt; omega⟩
        have hjr0 : jr.val ≠ 0 := by dsimp [jr]; omega
        have hcol_jr := congrFun hc jr
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hcol_jr
        rw [Finset.sum_eq_single r] at hcol_jr
        · have hBrr : B r jr = 1 := by
            have hval : jr.val - 1 = (f ⟨r.val - 1, by have := r.isLt; omega⟩).val := rfl
            simp [B, hr0, hjr0, hval]
          rw [hBrr, mul_one] at hcol_jr
          exact hcol_jr
        · intro s _ hs
          by_cases hs0 : s.val = 0
          · have hs_eq : s = ⟨0, hn⟩ := Fin.ext hs0
            rw [hs_eq, hc0, zero_mul]
          · have hne : jr.val - 1 ≠ (f ⟨s.val - 1, by have := s.isLt; omega⟩).val := by
              intro heq
              have hfeq : f ⟨s.val - 1, by have := s.isLt; omega⟩ =
                  f ⟨r.val - 1, by have := r.isLt; omega⟩ := by
                apply Fin.ext; dsimp [jr] at heq; omega
              have hidx := f.injective hfeq
              have hv := congrArg Fin.val hidx
              dsimp only at hv
              apply hs; apply Fin.ext; omega
            have hB0 : B s jr = 0 := by simp [B, hs0, hjr0, hne]
            rw [hB0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Top-left `(n - 1) × (p - 1)` submatrix of an `n × p` matrix (with `0 < n`, `0 < p`). -/
def topLeftBlock {F : Type*} {n p : Nat} (_hn : 0 < n) (_hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) F) : Matrix (Fin (n - 1)) (Fin (p - 1)) F :=
  Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩

/-- **Extraction Lemma (`Lemma 3.2`, Arbitrary Field `F`):**
Let `0 < n ≤ p` and `E_last := Matrix.single ⟨n - 1, _⟩ ⟨p - 1, _⟩ 1`. If both `A.rank < n` and
`(A + E_last).rank < n`, then `(topLeftBlock hn hp A).rank < n - 1`. -/
theorem extraction_lemma {F : Type*} [Field F] {n p : Nat}
    (hn : 0 < n) (hnp : n ≤ p) (A : Matrix (Fin n) (Fin p) F)
    (hA : A.rank < n)
    (hAE : (A + Matrix.single (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n)
      (⟨p - 1, Nat.sub_lt (lt_of_lt_of_le hn hnp) Nat.zero_lt_one⟩ : Fin p) (1 : F)).rank < n) :
    (topLeftBlock hn (lt_of_lt_of_le hn hnp) A).rank < n - 1 := by
  have hp : 0 < p := lt_of_lt_of_le hn hnp
  let nLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let pLast : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
  let E : Matrix (Fin n) (Fin p) F := Matrix.single nLast pLast (1 : F)
  let K := topLeftBlock hn hp A
  by_contra hge
  have hKrk : K.rank = n - 1 := le_antisymm (matrix_rank_le_rows K) (not_lt.mp hge)
  have hK_ker : LinearMap.ker Kᵀ.mulVecLin = ⊥ := by
    have hnr := LinearMap.finrank_range_add_finrank_ker Kᵀ.mulVecLin
    have hr : Module.finrank F (LinearMap.range Kᵀ.mulVecLin) = n - 1 := by
      change Kᵀ.rank = n - 1
      rwa [Matrix.rank_transpose]
    rw [hr, Module.finrank_pi, Fintype.card_fin] at hnr
    exact Submodule.finrank_eq_zero.mp (by omega)
  have exists_annih : ∀ M : Matrix (Fin n) (Fin p) F, M.rank < n →
      ∃ w : Fin n → F, w ≠ 0 ∧ Mᵀ.mulVec w = 0 := by
    intro M hM
    have hnr := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    have hr : Module.finrank F (LinearMap.range Mᵀ.mulVecLin) < n := by
      change Mᵀ.rank < n
      rwa [Matrix.rank_transpose]
    rw [Module.finrank_pi, Fintype.card_fin] at hnr
    have hker_pos : 0 < Module.finrank F (LinearMap.ker Mᵀ.mulVecLin) := by omega
    have hker_ne : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hker_pos
      exact Nat.lt_irrefl 0 hker_pos
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    exact ⟨w, hw_ne, hw_mem⟩
  have h_sum_split : ∀ (g : Fin n → F),
      ∑ i : Fin n, g i = (∑ i : Fin (n - 1), g ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) +
        g nLast := by
    intro g
    have hsp := Finset.add_sum_erase Finset.univ g (Finset.mem_univ nLast)
    rw [← hsp, add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun i _ => (⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n))
      (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp [nLast] at this; have := i.isLt; omega, Finset.mem_univ _⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb => ⟨⟨b.val, by
        have hne : b.val ≠ n - 1 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have := b.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have h_mulVec_split : ∀ (w : Fin n → F), w nLast = 0 →
      (∀ j : Fin (p - 1), Aᵀ.mulVec w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ = 0) →
      w = 0 := by
    intro w hwn hw0
    let w' : Fin (n - 1) → F := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
    have hKw' : Kᵀ.mulVec w' = 0 := by
      ext j
      have hj := hw0 j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hj ⊢
      rw [h_sum_split, hwn, mul_zero, add_zero] at hj
      simpa [K, topLeftBlock, w'] using hj
    have hw'0 : w' = 0 := by
      have hmem : w' ∈ LinearMap.ker Kᵀ.mulVecLin := hKw'
      rwa [hK_ker, Submodule.mem_bot] at hmem
    ext i
    by_cases hi : i.val < n - 1
    · exact congrFun hw'0 ⟨i.val, hi⟩
    · have hi_eq : i = nLast := Fin.ext (by dsimp [nLast]; have := i.isLt; omega)
      rw [hi_eq, hwn]
      rfl
  obtain ⟨w₁_raw, hw₁_ne, hw₁_ann⟩ := exists_annih A hA
  have hw₁_last : w₁_raw nLast ≠ 0 := fun h0 => hw₁_ne (h_mulVec_split w₁_raw h0 fun j => by
    have := congrFun hw₁_ann ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
    simpa using this)
  let w₁ := (w₁_raw nLast)⁻¹ • w₁_raw
  have hw₁_one : w₁ nLast = 1 := by simp [w₁, inv_mul_cancel₀ hw₁_last]
  have hw₁_zero : Aᵀ.mulVec w₁ = 0 := by
    simp only [w₁, Matrix.mulVec_smul, hw₁_ann, smul_zero]
  obtain ⟨w₂_raw, hw₂_ne, hw₂_ann⟩ := exists_annih (A + E) hAE
  have hE_first : ∀ j : Fin (p - 1),
      (A + E)ᵀ.mulVec w₂_raw ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ =
        Aᵀ.mulVec w₂_raw ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hj_ne : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ : Fin p) ≠ pLast := by
      intro h; have := congrArg Fin.val h; dsimp [pLast] at this; have := j.isLt; omega
    have hE0 : E i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ = 0 :=
      Matrix.single_apply_of_col_ne _ _ hj_ne.symm _
    rw [hE0, add_zero]
  have hw₂_last : w₂_raw nLast ≠ 0 := fun h0 => hw₂_ne (h_mulVec_split w₂_raw h0 fun j => by
    have h1 := congrFun hw₂_ann ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
    rw [hE_first j] at h1
    simpa using h1)
  let w₂ := (w₂_raw nLast)⁻¹ • w₂_raw
  have hw₂_one : w₂ nLast = 1 := by simp [w₂, inv_mul_cancel₀ hw₂_last]
  have hw₂_zero : (A + E)ᵀ.mulVec w₂ = 0 := by
    simp only [w₂, Matrix.mulVec_smul, hw₂_ann, smul_zero]
  have hdiff_last : (w₁ - w₂) nLast = 0 := by simp [hw₁_one, hw₂_one]
  have hdiff_first : ∀ j : Fin (p - 1),
      Aᵀ.mulVec (w₁ - w₂) ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ = 0 := by
    intro j
    rw [Matrix.mulVec_sub]
    have h1 := congrFun hw₁_zero ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
    have h2 := congrFun hw₂_zero ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩
    have h2' : Aᵀ.mulVec w₂ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ = 0 := by
      have heq : (A + E)ᵀ.mulVec w₂ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ =
          Aᵀ.mulVec w₂ ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hj_ne : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ : Fin p) ≠ pLast := by
          intro h; have := congrArg Fin.val h; dsimp [pLast] at this; have := j.isLt; omega
        have hE0 : E i ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le p 1)⟩ = 0 :=
          Matrix.single_apply_of_col_ne _ _ hj_ne.symm _
        rw [hE0, add_zero]
      rw [← heq]
      exact h2
    simp [h1, h2']
  have hw_eq : w₁ = w₂ := sub_eq_zero.mp (h_mulVec_split (w₁ - w₂) hdiff_last hdiff_first)
  have hlast1 : Aᵀ.mulVec w₁ pLast = 0 := congrFun hw₁_zero pLast
  have hlast2 : (A + E)ᵀ.mulVec w₂ pLast = 0 := congrFun hw₂_zero pLast
  have hE_last : Eᵀ.mulVec w₂ pLast = 1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single nLast]
    · simp only [E, Matrix.single_apply_same, hw₂_one, mul_one]
    · intro i _ hi
      have h0 : E i pLast = 0 := Matrix.single_apply_of_row_ne hi.symm _ _ _
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply, ← hw_eq, hlast1, zero_add,
    hw_eq, hE_last] at hlast2
  exact one_ne_zero hlast2

/-- A matrix `M : M_{n,p}(F)` whose `n × n` column submatrices all have determinant `0` has
rank strictly less than `n`. -/
theorem rank_lt_of_all_submatrix_det_zero {F : Type*} [Field F] {n p : Nat}
    (_hn : n ≤ p) (M : Matrix (Fin n) (Fin p) F)
    (hdet : ∀ (colIdx : Fin n → Fin p), Function.Injective colIdx →
      (M.submatrix id colIdx).det = 0) :
    M.rank < n := by
  by_contra hge
  have hr : M.rank = n := le_antisymm (matrix_rank_le_rows M) (not_lt.mp hge)
  have hrow_eq : Module.finrank F (Submodule.span F (Set.range (fun j : Fin p => M.col j))) = n := by
    have hsp : Submodule.span F (Set.range (fun j : Fin p => M.col j)) =
        LinearMap.range M.mulVecLin := by
      ext y
      constructor
      · intro hy
        rw [Submodule.mem_span_range_iff_exists_fun] at hy
        obtain ⟨c, rfl⟩ := hy
        refine ⟨c, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      · rintro ⟨x, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨x, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsp]
    exact hr
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ :=
    exists_linearIndependent F (Set.range (fun j : Fin p => M.col j))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hs_card : Fintype.card s = n := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_sp, hrow_eq] at h1
    exact h1.symm
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hchoose : ∀ i : Fin n, ∃ j : Fin p, M.col j = (e i : Fin n → F) := fun i =>
    hs_sub (e i).2
  choose colIdx hcolIdx using hchoose
  have hli_cols : LinearIndependent F (fun i : Fin n => M.col (colIdx i)) := by
    have hEq : (fun i : Fin n => M.col (colIdx i)) = fun i : Fin n => (e i : Fin n → F) :=
      funext hcolIdx
    rw [hEq]
    exact hs_li.comp e e.injective
  have hinj : Function.Injective colIdx := by
    intro a b hab
    by_contra hne
    have hlin := Fintype.linearIndependent_iff.mp hli_cols (Pi.single a 1 - Pi.single b 1) (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab, sub_self])
    have ha := hlin a
    simp [hne] at ha
  have hsub_det : (M.submatrix id colIdx).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    apply det_ne_zero_of_linearIndependent_rows
    have hrows : (M.submatrix id colIdx)ᵀ = fun i : Fin n => M.col (colIdx i) := by
      ext i j; rfl
    rw [hrows]
    exact hli_cols
  exact hsub_det (hdet colIdx hinj)

/-- **Full Affine-Line Rank Drop (`|F| ≥ n + 1`):**
If `|F| ≥ n + 1`, `n ≤ p`, and `∀ t : F, (A₀ + t • V).rank < n`, then `V.rank < n`. -/
theorem rank_lt_of_affineLine_rank_lt {F : Type*} [Field F] {n p : Nat}
    (hnp : n ≤ p) (hF : HasAtLeastCard F (n + 1))
    {A₀ V : Matrix (Fin n) (Fin p) F}
    (hall : ∀ t : F, (A₀ + t • V).rank < n) :
    V.rank < n := by
  apply rank_lt_of_all_submatrix_det_zero hnp
  intro colIdx _
  let P : Polynomial F := (linearPolyMat (A₀.submatrix id colIdx) (V.submatrix id colIdx)).det
  have hdeg : P.natDegree < n + 1 := by
    have h1 := natDegree_det_le_of_entry_le_one
      (linearPolyMat (A₀.submatrix id colIdx) (V.submatrix id colIdx))
      (natDegree_linearPolyMat_le_one _ _)
    dsimp only [P]; omega
  have heval : ∀ t : F, P.eval t = 0 := by
    intro t
    dsimp only [P]
    rw [eval_det_linearPolyMat]
    have hsub : (A₀.submatrix id colIdx + t • V.submatrix id colIdx) =
        (A₀ + t • V).submatrix id colIdx := by
      ext i j; simp
    rw [hsub]
    by_contra hne
    have hge := rank_ge_of_invertible_submatrix id colIdx hne
    have hlt := hall t
    omega
  have hP0 : P = 0 := poly_eq_zero_of_eval_eq_zero_of_hasAtLeastCard hF hdeg heval
  have hlead : P.coeff n = (V.submatrix id colIdx).det := by
    change (linearPolyMat (A₀.submatrix id colIdx) (V.submatrix id colIdx)).det.coeff n = _
    rw [Matrix.det_apply, Matrix.det_apply]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    have hC : ((Equiv.Perm.sign σ : ℤ) : Polynomial F) =
        Polynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    rw [hC, Polynomial.coeff_C_mul]
    congr 1
    have hdeg_f : ∀ i : Fin n, (linearPolyMat (A₀.submatrix id colIdx)
        (V.submatrix id colIdx) (σ i) i).natDegree ≤ 1 := fun i =>
      natDegree_linearPolyMat_le_one _ _ _ _
    have hc1 : ∀ i : Fin n, (linearPolyMat (A₀.submatrix id colIdx)
        (V.submatrix id colIdx) (σ i) i).coeff 1 = (V.submatrix id colIdx) (σ i) i := by
      intro i
      simp [linearPolyMat, Polynomial.coeff_add]
    have hgen : ∀ (S : Finset (Fin n)) (f : Fin n → Polynomial F),
        (∀ i ∈ S, (f i).natDegree ≤ 1) →
        (∏ i ∈ S, f i).coeff S.card = ∏ i ∈ S, (f i).coeff 1 := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => intro _ _; simp
      | @insert a s ha ih =>
          intro f hf
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
            Finset.prod_insert ha]
          have hdeg_prod : (∏ i ∈ s, f i).natDegree ≤ s.card := by
            refine (Polynomial.natDegree_prod_le _ _).trans ?_
            calc ∑ i ∈ s, (f i).natDegree ≤ ∑ _i ∈ s, 1 :=
                  Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
              _ = s.card := by simp
          have hdeg_a : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
          have hmul := Polynomial.coeff_mul (f a) (∏ i ∈ s, f i) (s.card + 1)
          rw [hmul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsingle : ∀ k ∈ Finset.range (s.card + 2), k ≠ 1 →
              (f a).coeff k * (∏ i ∈ s, f i).coeff (s.card + 1 - k) = 0 := by
            intro k _ hne
            rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
            · have hk_eq : k = 0 := by omega
              subst hk_eq
              have hgt : s.card < s.card + 1 - 0 := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_prod hgt),
                mul_zero]
            · exact absurd rfl hne
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_a (by omega)),
                zero_mul]
          rw [Finset.sum_eq_single 1]
          · simp [ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
          · intro k hk hne; exact hsingle k hk hne
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simpa using (hgen Finset.univ
      (fun i => linearPolyMat (A₀.submatrix id colIdx) (V.submatrix id colIdx) (σ i) i)
      (fun i _ => hdeg_f i)).trans (Finset.prod_congr rfl fun i _ => hc1 i)
  rw [hP0, Polynomial.coeff_zero] at hlead
  exact hlead.symm

/-- **Punctured Affine-Line Rank Drop (`|F| ≥ n + 2`):**
If `|F| ≥ n + 2`, `n ≤ p`, and `∀ t : F, t ≠ 0 → (B + t • A).rank < n`, then BOTH
`B.rank < n` AND `A.rank < n`. -/
theorem rank_lt_of_puncturedLine_rank_lt {F : Type*} [Field F] {n p : Nat}
    (hnp : n ≤ p) (hF : HasAtLeastCard F (n + 2))
    {B A : Matrix (Fin n) (Fin p) F}
    (hpunct : ∀ t : F, t ≠ 0 → (B + t • A).rank < n) :
    B.rank < n ∧ A.rank < n := by
  have hB : B.rank < n := by
    apply rank_lt_of_all_submatrix_det_zero hnp
    intro colIdx _
    let P : Polynomial F := (linearPolyMat (B.submatrix id colIdx) (A.submatrix id colIdx)).det
    have hdeg : P.natDegree + 1 < n + 2 := by
      have h1 := natDegree_det_le_of_entry_le_one
        (linearPolyMat (B.submatrix id colIdx) (A.submatrix id colIdx))
        (natDegree_linearPolyMat_le_one _ _)
      dsimp only [P]; omega
    have heval : ∀ t : F, t ≠ 0 → P.eval t = 0 := by
      intro t ht
      dsimp only [P]
      rw [eval_det_linearPolyMat]
      have hsub : (B.submatrix id colIdx + t • A.submatrix id colIdx) =
          (B + t • A).submatrix id colIdx := by
        ext i j; simp
      rw [hsub]
      by_contra hne
      have hge := rank_ge_of_invertible_submatrix id colIdx hne
      have hlt := hpunct t ht
      omega
    have hP0 : P = 0 := poly_eq_zero_of_eval_ne_zero_eq_zero hF hdeg heval
    have hc0 : P.eval 0 = (B.submatrix id colIdx).det := by
      dsimp only [P]
      rw [eval_det_linearPolyMat, zero_smul, add_zero]
    rw [hP0, Polynomial.eval_zero] at hc0
    exact hc0.symm
  have hA : A.rank < n := by
    apply rank_lt_of_affineLine_rank_lt hnp (hasAtLeastCard_mono hF (by omega))
    intro t
    by_cases ht : t = 0
    · subst ht; simpa using hB
    · exact hpunct t ht
  exact ⟨hB, hA⟩

/-- **Sharpness Counterexample (`ZMod 3`, `|F| = 3 = n + 1`):**
Over `ZMod 3` (`|F| = 3 = 2 + 1`), `B = !![0, 1; 1, 0]` and `A = 1` satisfy `(B + t • A).rank < 2`
for every `t ∈ (ZMod 3)ˣ`, yet `B.rank = 2` and `A.rank = 2`. -/
theorem puncturedLine_zmod3_counterexample :
    ∃ B A : Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∀ t : ZMod 3, t ≠ 0 → (B + t • A).rank < 2) ∧
      B.rank = 2 ∧ A.rank = 2 := by
  let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 1, 0]
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
  refine ⟨B, A, ?_, ?_, ?_⟩
  · intro t ht
    have ht12 : t = 1 ∨ t = 2 := by
      fin_cases t
      · exact absurd rfl ht
      · left; rfl
      · right; rfl
    have hdet0 : (B + t • A).det = 0 := by
      rcases ht12 with rfl | rfl <;> decide
    by_contra hge
    have h2 : (B + t • A).rank = 2 := le_antisymm (matrix_rank_le_rows _) (not_lt.mp hge)
    have hker : LinearMap.ker (B + t • A).mulVecLin = ⊥ := by
      have hnr := LinearMap.finrank_range_add_finrank_ker (B + t • A).mulVecLin
      have hr : Module.finrank (ZMod 3) (LinearMap.range (B + t • A).mulVecLin) = 2 := h2
      rw [hr, Module.finrank_pi, Fintype.card_fin] at hnr
      exact Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hmem : w ∈ LinearMap.ker (B + t • A).mulVecLin := hw0
    rw [hker, Submodule.mem_bot] at hmem
    exact hw_ne hmem
  · apply le_antisymm (matrix_rank_le_rows B)
    apply rank_ge_of_invertible_submatrix id id
    decide
  · apply le_antisymm (matrix_rank_le_rows A)
    apply rank_ge_of_invertible_submatrix id id
    decide

/-- **Positive Boundary Verification (`GF(4)`, `|GF4| = 4 = n + 2`):**
Over `GF4` (`char = 2`, `|GF4| = 4 > 2 + 1`), vanishing on `(GF4)ˣ` forces both `B.rank < 2`
and `A.rank < 2`. -/
theorem puncturedLine_gf4_valid {p : Nat} (hp : 2 ≤ p)
    {B A : Matrix (Fin 2) (Fin p) GF4}
    (hpunct : ∀ t : GF4, t ≠ 0 → (B + t • A).rank < 2) :
    B.rank < 2 ∧ A.rank < 2 :=
  rank_lt_of_puncturedLine_rank_lt hp (hasAtLeastCard_of_fintype (by decide)) hpunct

end PNP.Pazzis24SchurAndRangeCore
