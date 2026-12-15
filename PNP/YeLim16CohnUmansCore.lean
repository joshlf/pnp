/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HK71BilinearTensorRankCore
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ye–Lim (2016) Structure Tensors and Generalized Cohn–Umans Framework

This module formalizes the foundational tensor-rank and generalized Cohn–Umans machinery of
Ke Ye and Lek-Heng Lim, *"Fast Structured Matrix Computations: Tensor Rank and Cohn–Umans
Method"* (`arXiv:1601.00292v2`, *Foundations of Computational Mathematics*, 2018,
`doi:10.1007/s10208-016-9332-x`, Sections 2–5), without any black-box external theorems:

1. **Structure Tensors of Bilinear Maps and Algebras (`Section 1`):**
   - Defines matrix–vector multiplication tensors `matVecTensor`, matrix-subspace multiplication
     tensors `subspaceMatVecTensor`, finite-dimensional coordinate algebra tensors `algTensor`,
     the Lie algebra `so(3)` cross-product tensor `so3Tensor`, and quadratic-extension / complex
     multiplication `cplxMulTensor` with Gauss's 3-multiplication decomposition
     (`gauss_cplxMul_rank_le_three`).
2. **Slice Bounds, Rectangular Subspace Invariance, and Field Dependence (`Section 2`):**
   - Proves `prop3_2_rank_ge_of_linearIndependent` and `subspaceMatVec_rank_ge_finrank`, yielding
     `cor3_3_matVec_rank_eq : bilinearRank (matVecTensor F m n) = m * n` for positive `m, n`.
   - Proves rectangular left-invertible mode invariance `bilinearRank_mapModes_eq_of_leftInv`
     (`Proposition 4.3` and `Corollary 4.4`) and subalgebra rank monotonicity
     `prop4_1_subalg_rank_le` (`Proposition 4.1` and `Corollary 4.2`).
   - Proves exact field-sensitivity (`Section 4`): `fieldSensitiveTensor F` has bilinear rank `3`
     over every field `F` where `-1` is a non-square (e.g. `ℚ`, `ZMod 3`), and rank `2` over
     every field with `i^2 = -1` and `2 ≠ 0` (e.g. `ZMod 5`).
3. **Generalized Cohn–Umans Method and Triple Product Property (`Section 3`):**
   - Defines single-target `BilinRealization` and direct-sum `SumBilinRealization` over arbitrary
     commutative semirings (`Theorem 5.2`: `thm5_2_generalized_cohn_umans` and
     `sumBilinRealization_rank_le`).
   - Defines Cohn–Umans `TripleProductProp` on a finite group `G` and proves
     `thm5_1_tpp_realizes_matMul` (`Theorem 5.1`: `R(⟨m, k, n⟩) ≤ R(μ_{F[G]})`).
   - Proves universal pointwise realization `thm5_3_universal_pointwise_realization`
     (`Theorem 5.3`), explicit DFT-diagonalized cyclic algebra realization `F[x]/(x^r - 1)`
     (`cor5_4_cyclic_poly_realization`, proving `rank = r` inline without Wedderburn's theorem),
     PI-ideal quotient realization (`Construction 5.5`), and base-`p` integer multiplication over
     `ℤ[X]` (`Example 5.7`: `intMul_realized_by_poly`).
-/

set_option autoImplicit false

namespace PNP.YeLim16CohnUmansCore

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: Structure Tensors of Bilinear Maps and Algebras -/

/-- Structure tensor of a finite-dimensional algebra (or magma) defined by multiplication
structure constants `c i j k` in a fixed basis (`c i j k = coeff_k(e_i * e_j)`). -/
def algTensor {F : Type*} {n : Nat} (c : Fin n → Fin n → Fin n → F) : Tensor3 F n n n :=
  c

/-- Full `m × n` matrix–vector multiplication tensor `matVecTensor F m n`, computing
`(A, x) ↦ A *ᵥ x` on flattened matrices `flattenMat A : Fin (m * n) → F`. -/
def matVecTensor (F : Type*) [Zero F] [One F] (m n : Nat) : Tensor3 F (m * n) n m :=
  fun idxA j i => if finProdFinEquiv.symm idxA = (i, j) then 1 else 0

/-- Evaluating `matVecTensor F m n` on `(flattenMat A, x)` equals `A.mulVec x`. -/
theorem evalBilinear_matVecTensor {F : Type*} [CommSemiring F] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) F) (x : Fin n → F) :
    evalBilinear (matVecTensor F m n) (flattenMat A) x = A.mulVec x := by
  funext i
  simp only [evalBilinear, matVecTensor, flattenMat, Matrix.mulVec, dotProduct]
  rw [sum_fin_mul]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and, hne.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun j _ => ?_
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, hne, false_and, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `matVecTensor F m n` is a mode-reindexing of `matMulTensor F m n 1`, so both tensors have
identical `bilinearRank`. -/
theorem bilinearRank_matVecTensor_eq_matMul {F : Type*} [CommSemiring F] (m n : Nat) :
    bilinearRank (matVecTensor F m n) = bilinearRank (matMulTensor F m n 1) := by
  let e₁ : Fin (m * n) ≃ Fin (m * n) := Equiv.refl _
  let e₂ : Fin n ≃ Fin (n * 1) :=
    ⟨fun j => finProdFinEquiv (j, 0),
     fun idx => (finProdFinEquiv.symm idx).1,
     fun j => by simp,
     fun idx => by
       apply finProdFinEquiv.symm.injective
       rw [Equiv.symm_apply_apply]
       exact Prod.ext rfl (Subsingleton.elim _ _)⟩
  let e₃ : Fin m ≃ Fin (m * 1) :=
    ⟨fun i => finProdFinEquiv (i, 0),
     fun idx => (finProdFinEquiv.symm idx).1,
     fun i => by simp,
     fun idx => by
       apply finProdFinEquiv.symm.injective
       rw [Equiv.symm_apply_apply]
       exact Prod.ext rfl (Subsingleton.elim _ _)⟩
  have hEq : matVecTensor F m n = reindexTensor3 e₁ e₂ e₃ (matMulTensor F m n 1) := by
    funext idxA j i
    simp only [reindexTensor3, matVecTensor, matMulTensor, e₁, e₂, e₃, Equiv.refl_apply,
      Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl, trivial⟩
    · rintro ⟨h1, h2, _⟩
      exact Prod.ext h1 h2
  rw [hEq, bilinearRank_reindexTensor3]

/-- Structure tensor for matrix–vector multiplication restricted to the linear span of a matrix
family `B : Fin s → Matrix (Fin m) (Fin n) F`:
`evalBilinear (subspaceMatVecTensor B) c x = (∑ l, c l • B l) *ᵥ x`. -/
def subspaceMatVecTensor {F : Type*} {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) : Tensor3 F s n m :=
  fun l j i => B l i j

/-- Evaluating `subspaceMatVecTensor B` on `(c, x)` computes `(∑ l, c l • B l) *ᵥ x`. -/
theorem evalBilinear_subspaceMatVecTensor {F : Type*} [CommSemiring F] {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) (c : Fin s → F) (x : Fin n → F) :
    evalBilinear (subspaceMatVecTensor B) c x = (∑ l : Fin s, c l • B l).mulVec x := by
  funext i
  simp only [evalBilinear, subspaceMatVecTensor, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Left slices of `subspaceMatVecTensor B` are transposes `(B l)ᵀ` of the basis matrices. -/
theorem leftSlice_subspaceMatVecTensor {F : Type*} {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) (l : Fin s) :
    leftSlice (subspaceMatVecTensor B) l = (B l)ᵀ :=
  rfl

/-- Structure tensor of the 3-dimensional Lie algebra `so(3)` of `3 × 3` skew-symmetric matrices
over any commutative ring `F`, using integer Levi-Civita constants `ε_{ij}^k ∈ {-1, 0, 1}`. -/
def so3Tensor (F : Type*) [CommRing F] : Tensor3 F 3 3 3 :=
  fun i j k =>
    if i = 0 ∧ j = 1 ∧ k = 2 then 1 else
    if i = 1 ∧ j = 2 ∧ k = 0 then 1 else
    if i = 2 ∧ j = 0 ∧ k = 1 then 1 else
    if i = 1 ∧ j = 0 ∧ k = 2 then -1 else
    if i = 2 ∧ j = 1 ∧ k = 0 then -1 else
    if i = 0 ∧ j = 2 ∧ k = 1 then -1 else 0

/-- Bilinear evaluation of `so3Tensor` computes the `3D` cross product `(u × v)`. -/
theorem evalBilinear_so3Tensor {F : Type*} [CommRing F] (u v : Fin 3 → F) :
    evalBilinear (so3Tensor F) u v =
      ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  funext k
  fin_cases k <;>
  · simp [evalBilinear, so3Tensor, Fin.sum_univ_three]
    ring

/-- Structure tensor of `F[i]/(i^2 + 1)` multiplication `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`
over any commutative ring `F` (`Example 2.5`). -/
def cplxMulTensor (F : Type*) [CommRing F] : Tensor3 F 2 2 2 :=
  fun i j k =>
    if k = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
    else (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0)

/-- Bilinear evaluation of `cplxMulTensor` on `![a, b]` and `![c, d]` yields `![ac - bd, ad + bc]`. -/
theorem evalBilinear_cplxMulTensor {F : Type*} [CommRing F] (a b c d : F) :
    evalBilinear (cplxMulTensor F) ![a, b] ![c, d] = ![a * c - b * d, a * d + b * c] := by
  funext k
  fin_cases k <;> simp [evalBilinear, cplxMulTensor, Fin.sum_univ_two]
  · ring

/-- Gauss's 3-multiplication decomposition of `cplxMulTensor F` over every `[CommRing F]` (`Eq. (2.4)`):
`(a+b)(c+d)`, `ac`, `bd`. -/
theorem gauss_cplxMul_hasBilinearDecomp {F : Type*} [CommRing F] :
    HasBilinearDecomp (cplxMulTensor F) 3 := by
  refine ⟨⟨
    ![![1, 1], ![1, 0], ![0, 1]],
    ![![1, 1], ![1, 0], ![0, 1]],
    ![![0, 1], ![1, -1], ![-1, -1]],
    fun i j k => ?_⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  · simp [cplxMulTensor, Fin.sum_univ_three]

/-- Gauss's identity gives `bilinearRank (cplxMulTensor F) ≤ 3` over every commutative ring `F`. -/
theorem gauss_cplxMul_rank_le_three {F : Type*} [CommRing F] :
    bilinearRank (cplxMulTensor F) ≤ 3 :=
  (bilinearRank_le_iff _).mpr gauss_cplxMul_hasBilinearDecomp

/-! ## Section 2: Slice Bounds, Rectangular Subspace Invariance, and Field Sensitivity -/

/-- **Proposition 3.2 (Slice-Dimension Lower Bounds):**
For any tensor `T : Tensor3 F a b c` over a field `F`, `bilinearRank T` is bounded below by the
dimension of its left, middle, and right slice spans. -/
theorem prop3_2_slice_dim_lower_bounds {F : Type*} [Field F] {a b c : Nat} (T : Tensor3 F a b c) :
    Module.finrank F (Submodule.span F (Set.range (leftSlice T))) ≤ bilinearRank T ∧
    Module.finrank F (Submodule.span F (Set.range (midSlice T))) ≤ bilinearRank T ∧
    Module.finrank F (Submodule.span F (Set.range (rightSlice T))) ≤ bilinearRank T :=
  ⟨rank_ge_leftSliceDim T, rank_ge_midSliceDim T, rank_ge_rightSliceDim T⟩

/-- Lower bound for `subspaceMatVecTensor B`: the bilinear rank is at least the dimension of the
matrix subspace `span (range B)` (`Proposition 3.2` for matrix–vector subspaces). -/
theorem subspaceMatVec_rank_ge_finrank {F : Type*} [Field F] {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) :
    Module.finrank F (Submodule.span F (Set.range B)) ≤ bilinearRank (subspaceMatVecTensor B) := by
  let tEquiv : Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
    Matrix.transposeLinearEquiv (Fin m) (Fin n) F F
  have hMap : Submodule.map tEquiv.toLinearMap (Submodule.span F (Set.range B)) =
      Submodule.span F (Set.range (leftSlice (subspaceMatVecTensor B))) := by
    rw [LinearMap.map_span]
    congr 1
    ext M
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe, tEquiv,
      leftSlice_subspaceMatVecTensor]
    constructor
    · rintro ⟨N, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩; exact ⟨B l, ⟨l, rfl⟩, rfl⟩
  have hDim : Module.finrank F (Submodule.span F (Set.range B)) =
      Module.finrank F (Submodule.span F (Set.range (leftSlice (subspaceMatVecTensor B)))) := by
    rw [← hMap, (tEquiv.submoduleMap (Submodule.span F (Set.range B))).finrank_eq]
  rw [hDim]
  exact rank_ge_leftSliceDim (subspaceMatVecTensor B)

/-- If the basis matrices `B : Fin s → Matrix (Fin m) (Fin n) F` are linearly independent, then
`s ≤ bilinearRank (subspaceMatVecTensor B)`. -/
theorem prop3_2_rank_ge_of_linearIndependent {F : Type*} [Field F] {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) (hli : LinearIndependent F B) :
    s ≤ bilinearRank (subspaceMatVecTensor B) := by
  have hfin : Module.finrank F (Submodule.span F (Set.range B)) = s := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hlb := subspaceMatVec_rank_ge_finrank B
  rw [hfin] at hlb
  exact hlb

/-- **Corollary 3.3:** Over every field `F` and positive `m, n`, the `m × n` matrix–vector
product tensor has exact bilinear rank `m * n`. -/
theorem cor3_3_matVec_rank_eq {F : Type*} [Field F] {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    bilinearRank (matVecTensor F m n) = m * n := by
  rw [bilinearRank_matVecTensor_eq_matMul]
  exact matMulTensor_rank_vec hm hn

/-- **Proposition 4.3 / Corollary 4.4 (Ambient Subspace Invariance of Tensor Rank):**
If linear maps `M₁, M₂, M₃` between possibly different finite-dimensional coordinate spaces possess
left inverses `N₁ * M₁ = 1`, `N₂ * M₂ = 1`, `N₃ * M₃ = 1`, then `mapModes M₁ M₂ M₃ T` has the exact
same bilinear rank as `T`. -/
theorem bilinearRank_mapModes_eq_of_leftInv {F : Type*} [CommSemiring F]
    {a b c a' b' c' : Nat}
    (M₁ : Matrix (Fin a') (Fin a) F) (N₁ : Matrix (Fin a) (Fin a') F)
    (M₂ : Matrix (Fin b') (Fin b) F) (N₂ : Matrix (Fin b) (Fin b') F)
    (M₃ : Matrix (Fin c') (Fin c) F) (N₃ : Matrix (Fin c) (Fin c') F)
    (h₁ : N₁ * M₁ = 1) (h₂ : N₂ * M₂ = 1) (h₃ : N₃ * M₃ = 1)
    (T : Tensor3 F a b c) :
    bilinearRank (mapModes M₁ M₂ M₃ T) = bilinearRank T := by
  apply le_antisymm
  · exact bilinearRank_mapModes_le M₁ M₂ M₃ T
  · have hback : mapModes N₁ N₂ N₃ (mapModes M₁ M₂ M₃ T) = T := by
      rw [mapModes_mapModes, h₁, h₂, h₃, mapModes_one]
    calc
      bilinearRank T = bilinearRank (mapModes N₁ N₂ N₃ (mapModes M₁ M₂ M₃ T)) := by rw [hback]
      _ ≤ bilinearRank (mapModes M₁ M₂ M₃ T) := bilinearRank_mapModes_le N₁ N₂ N₃ _

/-- **Proposition 4.1 (Subalgebra Rank Monotonicity):**
If algebra tensor `T_A` restricts from algebra tensor `T_B` via embedding matrix `J` and left
projection `Π` (`T_A = mapModes Jᵀ Jᵀ Π T_B`), then `bilinearRank T_A ≤ bilinearRank T_B`. -/
theorem prop4_1_subalg_rank_le {F : Type*} [CommSemiring F] {a b : Nat}
    (T_A : Tensor3 F a a a) (T_B : Tensor3 F b b b)
    (J : Matrix (Fin b) (Fin a) F) (Pi : Matrix (Fin a) (Fin b) F)
    (hEmbed : T_A = mapModes Jᵀ Jᵀ Pi T_B) :
    bilinearRank T_A ≤ bilinearRank T_B := by
  rw [hEmbed]
  exact bilinearRank_mapModes_le Jᵀ Jᵀ Pi T_B

/-- **Corollary 4.2:** If `matMulTensor F n n n` is realized inside an algebra tensor `T_B`, then
`bilinearRank (matMulTensor F n n n) ≤ bilinearRank T_B`. -/
theorem cor4_2_matMul_embed_rank_le {F : Type*} [CommSemiring F] {n b : Nat}
    (T_B : Tensor3 F b b b)
    (J₁ J₂ : Matrix (Fin b) (Fin (n * n)) F) (Pi : Matrix (Fin (n * n)) (Fin b) F)
    (hEmbed : matMulTensor F n n n = mapModes J₁ᵀ J₂ᵀ Pi T_B) :
    bilinearRank (matMulTensor F n n n) ≤ bilinearRank T_B := by
  rw [hEmbed]
  exact bilinearRank_mapModes_le J₁ᵀ J₂ᵀ Pi T_B

/-- Section 4 field-sensitivity tensor `e_0 ⊗ (e_0⊗e_0 - e_1⊗e_1) + e_1 ⊗ (e_0⊗e_1 + e_1⊗e_0)`
(identically `cplxMulTensor F`). -/
def fieldSensitiveTensor (F : Type*) [CommRing F] : Tensor3 F 2 2 2 :=
  cplxMulTensor F

/-- Left slices of `fieldSensitiveTensor F` are linearly independent over every `[Field F]`. -/
theorem fieldSensitiveTensor_left_li {F : Type*} [Field F] :
    LinearIndependent F (leftSlice (fieldSensitiveTensor F)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · have h0 := congrFun (congrFun hg 0) 0
    simpa [fieldSensitiveTensor, leftSlice, cplxMulTensor] using h0
  · have h1 := congrFun (congrFun hg 0) 1
    simpa [fieldSensitiveTensor, leftSlice, cplxMulTensor] using h1

/-- Auxiliary `2 × 2` rank-1 kernel contradiction helper for non-square `-1` lower bounds:
if two linearly independent `2 × 2` matrices span a family of matrix rank `≤ 2` yet every nontrivial
linear combination `s • S 0 + t • S 1` is invertible, we derive a contradiction. -/
theorem twoByTwo_span_rank_le_two_det_zero {F : Type*} [Field F]
    (S : Fin 2 → Matrix (Fin 2) (Fin 2) F) (hli : LinearIndependent F S)
    (hS : HasMatrixFamilyRank S 2)
    (hdet_nz : ∀ s t : F, s ≠ 0 ∨ t ≠ 0 → (s • S 0 + t • S 1).det ≠ 0) :
    False := by
  rw [hasMatrixFamilyRank_iff] at hS
  obtain ⟨u, v, c, hc⟩ := hS
  let M : Matrix (Fin 2) (Fin 2) F := ![![c 0 0, c 0 1], ![c 1 0, c 1 1]]
  have hMdet : M.det ≠ 0 := by
    intro hdet
    rw [Matrix.det_fin_two] at hdet
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
    have hcols : ∃ s t : F, (s ≠ 0 ∨ t ≠ 0) ∧
        s * c 0 0 + t * c 1 0 = 0 ∧ s * c 0 1 + t * c 1 1 = 0 := by
      by_cases h00 : c 0 0 = 0 ∧ c 1 0 = 0
      · by_cases h01 : c 0 1 = 0 ∧ c 1 1 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h00.1, h00.2], by simp [h01.1, h01.2]⟩
        · have hne' : c 0 1 ≠ 0 ∨ c 1 1 ≠ 0 := by
            by_contra h; push Not at h; exact h01 h
          refine ⟨c 1 1, -c 0 1, ?_, by simp [h00.1, h00.2], by ring⟩
          rcases hne' with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h
      · have hne : c 0 0 ≠ 0 ∨ c 1 0 ≠ 0 := by
          by_contra h; push Not at h; exact h00 h
        refine ⟨c 1 0, -c 0 0, ?_, by ring, ?_⟩
        · rcases hne with h | h
          · exact Or.inr (neg_ne_zero.mpr h)
          · exact Or.inl h
        · calc
            c 1 0 * c 0 1 + -c 0 0 * c 1 1 = -(c 0 0 * c 1 1 - c 0 1 * c 1 0) := by ring
            _ = 0 := by rw [hdet, neg_zero]
    obtain ⟨s, t, hst, hq0, hq1⟩ := hcols
    have hZ : (fun k : Fin 2 => if k = 0 then s else t) 0 • S 0 +
        (fun k : Fin 2 => if k = 0 then s else t) 1 • S 1 = 0 := by
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [hc 0, hc 1]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, Fin.sum_univ_two, rankOneMat]
      calc
        s * (c 0 0 * (u 0 a * v 0 b) + c 0 1 * (u 1 a * v 1 b)) +
            t * (c 1 0 * (u 0 a * v 0 b) + c 1 1 * (u 1 a * v 1 b))
            = (s * c 0 0 + t * c 1 0) * (u 0 a * v 0 b) +
              (s * c 0 1 + t * c 1 1) * (u 1 a * v 1 b) := by ring
        _ = 0 := by rw [hq0, hq1]; ring
    have hZ' : ∑ k : Fin 2, (if k = 0 then s else t) • S k = 0 := by
      rw [Fin.sum_univ_two]
      exact hZ
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun k => if k = 0 then s else t) hZ'
    rcases hst with hs0 | ht0
    · exact hs0 (by simpa using hcoeff 0)
    · exact ht0 (by simpa using hcoeff 1)
  have hex : ∃ s t : F, s * c 0 0 + t * c 1 0 = 1 ∧ s * c 0 1 + t * c 1 1 = 0 := by
    refine ⟨c 1 1 * M.det⁻¹, -c 0 1 * M.det⁻¹, ?_, ?_⟩
    · have hdet' : M.det = c 0 0 * c 1 1 - c 0 1 * c 1 0 := by
        rw [Matrix.det_fin_two]
        simp [M]
      field_simp [hMdet]
      rw [hdet']; ring
    · ring
  obtain ⟨s, t, h1, h2⟩ := hex
  have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, zero_mul, zero_mul, add_zero] at h1
    exact zero_ne_one h1
  let A : Matrix (Fin 2) (Fin 2) F := s • S 0 + t • S 1
  have hA_rk1 : A = rankOneMat (u 0) (v 0) := by
    ext a b
    simp only [A, hc 0, hc 1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, rankOneMat]
    calc
      s * (c 0 0 * (u 0 a * v 0 b) + c 0 1 * (u 1 a * v 1 b)) +
          t * (c 1 0 * (u 0 a * v 0 b) + c 1 1 * (u 1 a * v 1 b))
          = (s * c 0 0 + t * c 1 0) * (u 0 a * v 0 b) +
            (s * c 0 1 + t * c 1 1) * (u 1 a * v 1 b) := by ring
      _ = u 0 a * v 0 b := by rw [h1, h2]; ring
  have hAdet0 : A.det = 0 := by
    rw [hA_rk1, Matrix.det_fin_two]
    simp [rankOneMat]; ring
  exact hdet_nz s t hst_ne hAdet0

/-- **Section 4 Field Sensitivity (Non-Square `-1` Case):**
Over any field `F` in which `-1` is not a square (`∀ z : F, z ^ 2 ≠ -1`, e.g., `ℚ` or `ZMod 3`),
`bilinearRank (fieldSensitiveTensor F) = 3`. -/
theorem fieldSensitiveTensor_rank_eq_three_of_no_sqrt_neg_one {F : Type*} [Field F]
    (hno : ∀ z : F, z ^ 2 ≠ -1) :
    bilinearRank (fieldSensitiveTensor F) = 3 := by
  apply le_antisymm gauss_cplxMul_rank_le_three
  by_contra hlt
  have hle : bilinearRank (fieldSensitiveTensor F) ≤ 2 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  have hfam : HasMatrixFamilyRank (leftSlice (fieldSensitiveTensor F)) 2 :=
    (bilinearRank_le_iff _).mp hle
  refine twoByTwo_span_rank_le_two_det_zero _ fieldSensitiveTensor_left_li hfam fun s t hst hdet => ?_
  have hAdet_val : (s • leftSlice (fieldSensitiveTensor F) 0 +
      t • leftSlice (fieldSensitiveTensor F) 1).det = s ^ 2 + t ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fieldSensitiveTensor, leftSlice,
      cplxMulTensor, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, and_self, and_false,
      false_and, or_self, true_or, false_or, mul_one, mul_zero, add_zero, zero_add]
    ring
  rw [hAdet_val] at hdet
  by_cases ht0 : t = 0
  · subst ht0
    have hsq : s * s = 0 := by simpa [sq] using hdet
    have hs0 : s = 0 := mul_self_eq_zero.mp hsq
    rcases hst with h | h
    · exact h hs0
    · exact h rfl
  · have hdiv : (s * t⁻¹) ^ 2 = -1 := by
      have hsq' : s ^ 2 = -t ^ 2 := eq_neg_of_add_eq_zero_left hdet
      field_simp [ht0]
      exact hsq'
    exact hno (s * t⁻¹) hdiv

/-- **Section 4 Field Sensitivity (Square Root of `-1` Case):**
Over any field `F` with `(2 : F) ≠ 0` and an element `i : F` satisfying `i ^ 2 = -1` (e.g. `ZMod 5`),
`bilinearRank (fieldSensitiveTensor F) = 2`. -/
theorem fieldSensitiveTensor_rank_eq_two_of_sqrt_neg_one {F : Type*} [Field F]
    (i : F) (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) :
    bilinearRank (fieldSensitiveTensor F) = 2 := by
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    let inv2 : F := (2 : F)⁻¹
    let inv2i : F := -(i * inv2)
    refine ⟨⟨
      ![![1, i], ![1, -i]],
      ![![1, i], ![1, -i]],
      ![![inv2, inv2i], ![inv2, -inv2i]],
      fun p q r => ?_⟩⟩
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
    · simp only [fieldSensitiveTensor, cplxMulTensor, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one, ↓reduceIte, and_self, and_false, false_and, or_self,
        or_true, inv2, inv2i]
      field_simp [h2]
      ring_nf
      try simp [hi]
  · exact rank_ge_of_linearIndependent_leftSlice _ fieldSensitiveTensor_left_li

/-! ## Section 3: Generalized Cohn–Umans Method and Triple Product Property -/

/-- A generalized Cohn–Umans realization (`Eq. (5.3)`) of a target 3-tensor `T` into a host
bilinear 3-tensor `T'`, consisting of linear input embeddings `embLeft, embMid` and linear output
projection `proj` satisfying `P (T'(L x, R y)) = T(x, y)`. -/
structure BilinRealization {F : Type*} [CommSemiring F] {a b c a' b' c' : Nat}
    (T : Tensor3 F a b c) (T' : Tensor3 F a' b' c') where
  -- Linear embedding of the left input space `F^a → F^{a'}`.
  embLeft : Matrix (Fin a') (Fin a) F
  -- Linear embedding of the middle input space `F^b → F^{b'}`.
  embMid : Matrix (Fin b') (Fin b) F
  -- Linear projection from the host output space `F^{c'} → F^c`.
  proj : Matrix (Fin c) (Fin c') F
  -- Commutative diagram equation `T = mapModes embLeftᵀ embMidᵀ proj T'`.
  commutes : T = mapModes embLeftᵀ embMidᵀ proj T'

-- Auxiliary coordinate evaluation identity for `mapModes embLeftᵀ embMidᵀ proj T'`.
private theorem evalBilinear_mapModes_transpose {F : Type*} [CommSemiring F]
    {a b c a' b' c' : Nat}
    (T' : Tensor3 F a' b' c')
    (embLeft : Matrix (Fin a') (Fin a) F)
    (embMid : Matrix (Fin b') (Fin b) F)
    (proj : Matrix (Fin c) (Fin c') F)
    (x : Fin a → F) (y : Fin b → F) :
    evalBilinear (mapModes embLeftᵀ embMidᵀ proj T') x y =
      proj.mulVec (evalBilinear T' (embLeft.mulVec x) (embMid.mulVec y)) := by
  funext k
  simp only [evalBilinear, mapModes, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i, ∑ j, (∑ i', ∑ j', ∑ k',
        embLeft i' i * embMid j' j * proj k k' * T' i' j' k') * x i * y j
        = ∑ q : Fin a × Fin b, ∑ p : Fin a' × Fin b' × Fin c',
            embLeft p.1 q.1 * embMid p.2.1 q.2 * proj k p.2.2 *
              T' p.1 p.2.1 p.2.2 * x q.1 * y q.2 := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ p : Fin a' × Fin b' × Fin c', ∑ q : Fin a × Fin b,
          embLeft p.1 q.1 * embMid p.2.1 q.2 * proj k p.2.2 *
            T' p.1 p.2.1 p.2.2 * x q.1 * y q.2 := Finset.sum_comm
    _ = ∑ k', proj k k' * ∑ i', ∑ j', T' i' j' k' *
          (∑ i, embLeft i' i * x i) * (∑ j, embMid j' j * y j) := by
          have hL :
              (∑ p : Fin a' × Fin b' × Fin c', ∑ q : Fin a × Fin b,
                embLeft p.1 q.1 * embMid p.2.1 q.2 * proj k p.2.2 *
                  T' p.1 p.2.1 p.2.2 * x q.1 * y q.2) =
              ∑ k', ∑ i', ∑ j', ∑ i, ∑ j,
                embLeft i' i * embMid j' j * proj k k' * T' i' j' k' * x i * y j := by
            let g : Fin c' → Fin a' → Fin b' → F := fun k' i' j' =>
              ∑ i, ∑ j, embLeft i' i * embMid j' j * proj k k' * T' i' j' k' * x i * y j
            have h1 :
                (∑ p : Fin a' × Fin b' × Fin c', ∑ q : Fin a × Fin b,
                  embLeft p.1 q.1 * embMid p.2.1 q.2 * proj k p.2.2 *
                    T' p.1 p.2.1 p.2.2 * x q.1 * y q.2) =
                ∑ i', ∑ j', ∑ k', g k' i' j' := by
              simp only [Fintype.sum_prod_type, g]
            have h2 : (∑ i', ∑ j', ∑ k', g k' i' j') = ∑ k', ∑ i', ∑ j', g k' i' j' := by
              calc
                ∑ i', ∑ j', ∑ k', g k' i' j'
                    = ∑ i', ∑ k', ∑ j', g k' i' j' := by
                      refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
                _ = ∑ k', ∑ i', ∑ j', g k' i' j' := Finset.sum_comm
            exact h1.trans h2
          rw [hL]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [mul_assoc (T' i' j' k'), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Construct a `BilinRealization` directly from bilinear evaluation commutativity
`∀ x y, proj *ᵥ evalBilinear T' (embLeft *ᵥ x) (embMid *ᵥ y) = evalBilinear T x y`. -/
def BilinRealization.ofEval {F : Type*} [CommSemiring F] {a b c a' b' c' : Nat}
    (T : Tensor3 F a b c) (T' : Tensor3 F a' b' c')
    (embLeft : Matrix (Fin a') (Fin a) F)
    (embMid : Matrix (Fin b') (Fin b) F)
    (proj : Matrix (Fin c) (Fin c') F)
    (hEval : ∀ (x : Fin a → F) (y : Fin b → F),
      proj.mulVec (evalBilinear T' (embLeft.mulVec x) (embMid.mulVec y)) = evalBilinear T x y) :
    BilinRealization T T' where
  embLeft := embLeft
  embMid := embMid
  proj := proj
  commutes := by
    apply tensor3_eq_of_evalBilinear_eq
    intro x y
    rw [evalBilinear_mapModes_transpose, hEval x y]

/-- **Theorem 5.2 (Generalized Cohn–Umans Rank Bound):**
Whenever `T` admits a `BilinRealization` into `T'`, `bilinearRank T ≤ bilinearRank T'`. -/
theorem thm5_2_generalized_cohn_umans {F : Type*} [CommSemiring F] {a b c a' b' c' : Nat}
    {T : Tensor3 F a b c} {T' : Tensor3 F a' b' c'} (R : BilinRealization T T') :
    bilinearRank T ≤ bilinearRank T' := by
  rw [R.commutes]
  exact bilinearRank_mapModes_le R.embLeftᵀ R.embMidᵀ R.proj T'

/-- Direct-sum generalized Cohn–Umans realization (`Eq. (5.3)` with `⊕`-decomposed host space):
`T` decomposes as a sum of realizations into host tensors `T' l`. -/
structure SumBilinRealization {F : Type*} [CommSemiring F] {a b c s : Nat}
    (dims : Fin s → Nat × Nat × Nat)
    (T : Tensor3 F a b c)
    (T' : ∀ l : Fin s, Tensor3 F (dims l).1 (dims l).2.1 (dims l).2.2) where
  -- Left embeddings into each host summand.
  embLeft : ∀ l : Fin s, Matrix (Fin (dims l).1) (Fin a) F
  -- Middle embeddings into each host summand.
  embMid : ∀ l : Fin s, Matrix (Fin (dims l).2.1) (Fin b) F
  -- Output projections from each host summand back to `F^c`.
  proj : ∀ l : Fin s, Matrix (Fin c) (Fin (dims l).2.2) F
  -- Summing the projected summand evaluations reproduces `evalBilinear T`.
  eval_sum : ∀ (x : Fin a → F) (y : Fin b → F),
    (∑ l : Fin s, (proj l).mulVec (evalBilinear (T' l) ((embLeft l).mulVec x)
      ((embMid l).mulVec y))) = evalBilinear T x y

/-- Direct-sum generalized Cohn–Umans rank upper bound:
`bilinearRank T ≤ ∑ l, bilinearRank (T' l)`. -/
theorem sumBilinRealization_rank_le {F : Type*} [CommSemiring F] {a b c s : Nat}
    {dims : Fin s → Nat × Nat × Nat} {T : Tensor3 F a b c}
    {T' : ∀ l : Fin s, Tensor3 F (dims l).1 (dims l).2.1 (dims l).2.2}
    (R : SumBilinRealization dims T T') :
    bilinearRank T ≤ ∑ l : Fin s, bilinearRank (T' l) := by
  have hSub : ∀ l : Fin s, HasBilinearDecomp
      (mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l)) (bilinearRank (T' l)) :=
    fun l => (hasBilinearDecomp_bilinearRank (T' l)).mapModes _ _ _
  have hSum : ∀ (S : Finset (Fin s)),
      HasBilinearDecomp (fun i j k =>
        ∑ l ∈ S, mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l) i j k)
        (∑ l ∈ S, bilinearRank (T' l)) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun _ _ _ => by simp⟩⟩
    | @insert l S' hl ih =>
      rw [Finset.sum_insert hl]
      obtain ⟨D⟩ := hasBilinearDecomp_add (hSub l) ih
      refine ⟨⟨D.left, D.mid, D.right, fun i j k => ?_⟩⟩
      simpa [Finset.sum_insert hl] using D.decomp i j k
  have hAll := hSum Finset.univ
  have hEq : T = fun i j k =>
      ∑ l : Fin s, mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l) i j k := by
    apply tensor3_eq_of_evalBilinear_eq
    intro x y
    rw [← R.eval_sum x y]
    funext k
    simp only [Finset.sum_apply]
    have hTerm : ∀ l : Fin s,
        (R.proj l).mulVec (evalBilinear (T' l) ((R.embLeft l).mulVec x)
          ((R.embMid l).mulVec y)) k =
        evalBilinear (mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l)) x y k := by
      intro l
      rw [evalBilinear_mapModes_transpose]
    simp_rw [hTerm, evalBilinear]
    calc
      ∑ l : Fin s, ∑ i : Fin a, ∑ j : Fin b,
          mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l) i j k * x i * y j
          = ∑ i : Fin a, ∑ l : Fin s, ∑ j : Fin b,
              mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l) i j k * x i * y j :=
            Finset.sum_comm
      _ = ∑ i : Fin a, ∑ j : Fin b, ∑ l : Fin s,
            mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l) (T' l) i j k * x i * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin a, ∑ j : Fin b,
            (∑ l : Fin s, mapModes (R.embLeft l)ᵀ (R.embMid l)ᵀ (R.proj l)
              (T' l) i j k) * x i * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
  rw [hEq]
  exact (bilinearRank_le_iff _).mpr hAll

/-- Structure tensor of the group algebra `F[G]` with respect to `Fintype.equivFin G`. -/
noncomputable def groupAlgTensor (F : Type*) [Zero F] [One F]
    (G : Type*) [Fintype G] [DecidableEq G] [Mul G] :
    Tensor3 F (Fintype.card G) (Fintype.card G) (Fintype.card G) :=
  let e := Fintype.equivFin G
  fun i j k => if e.symm i * e.symm j = e.symm k then 1 else 0

/-- Cohn–Umans **Triple Product Property (`TPP`)**: quotient condition
`(S i₁)⁻¹ * S i₂ * ((T j₁)⁻¹ * T j₂) * ((U l₁)⁻¹ * U l₂) = 1 → i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂`. -/
def TripleProductProp {G : Type*} [Group G] {m k n : Nat}
    (S : Fin m → G) (T : Fin k → G) (U : Fin n → G) : Prop :=
  ∀ i₁ i₂ j₁ j₂ l₁ l₂,
    (S i₁)⁻¹ * S i₂ * ((T j₁)⁻¹ * T j₂) * ((U l₁)⁻¹ * U l₂) = 1 →
    i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂

/-- When `S, T, U` are injective subgroups (closed under `a⁻¹ * b`), the paper's `S i₁ * T j₁ * U l₁`
uniqueness implies `TripleProductProp`. -/
theorem tripleProductProp_of_subgroups {G : Type*} [Group G] {m k n : Nat}
    (S : Fin m → G) (T : Fin k → G) (U : Fin n → G)
    (hS : ∀ i₁ i₂, ∃ i, (S i₁)⁻¹ * S i₂ = S i)
    (hT : ∀ j₁ j₂, ∃ j, (T j₁)⁻¹ * T j₂ = T j)
    (hU : ∀ l₁ l₂, ∃ l, (U l₁)⁻¹ * U l₂ = U l)
    (hS1 : ∃ i₀, S i₀ = 1) (hT1 : ∃ j₀, T j₀ = 1) (hU1 : ∃ l₀, U l₀ = 1)
    (hS_inj : Function.Injective S) (hT_inj : Function.Injective T)
    (hU_inj : Function.Injective U)
    (hmul : ∀ i₁ i₂ j₁ j₂ l₁ l₂,
      S i₁ * T j₁ * U l₁ = S i₂ * T j₂ * U l₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ l₁ = l₂) :
    TripleProductProp S T U := by
  intro i₁ i₂ j₁ j₂ l₁ l₂ h
  obtain ⟨is, his⟩ := hS i₁ i₂
  obtain ⟨jt, hjt⟩ := hT j₁ j₂
  obtain ⟨lu, hlu⟩ := hU l₁ l₂
  obtain ⟨i₀, hi₀⟩ := hS1
  obtain ⟨j₀, hj₀⟩ := hT1
  obtain ⟨l₀, hl₀⟩ := hU1
  have h1 : S is * T jt * U lu = S i₀ * T j₀ * U l₀ := by
    rw [← his, ← hjt, ← hlu, hi₀, hj₀, hl₀, mul_one, mul_one, h]
  obtain ⟨hi, hj, hl⟩ := hmul is i₀ jt j₀ lu l₀ h1
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (S i₁)⁻¹ * S i₂ = 1 := by rw [his, hi, hi₀]
    exact hS_inj (inv_mul_eq_one.mp hEq)
  · have hEq : (T j₁)⁻¹ * T j₂ = 1 := by rw [hjt, hj, hj₀]
    exact hT_inj (inv_mul_eq_one.mp hEq)
  · have hEq : (U l₁)⁻¹ * U l₂ = 1 := by rw [hlu, hl, hl₀]
    exact hU_inj (inv_mul_eq_one.mp hEq)

/-- **Theorem 5.1 (Cohn–Umans Triple Product Property Realization):**
Whenever `(S, T, U)` satisfies `TripleProductProp` in a finite group `G`, the group algebra
`groupAlgTensor F G` realizes `matMulTensor F m k n` (`R(⟨m, k, n⟩) ≤ R(μ_{F[G]})`). -/
noncomputable def thm5_1_tpp_realizes_matMul (F : Type*) [CommSemiring F]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m k n : Nat}
    (S : Fin m → G) (T : Fin k → G) (U : Fin n → G)
    (htpp : TripleProductProp S T U) :
    BilinRealization (matMulTensor F m k n) (groupAlgTensor F G) := by
  classical
  let e := Fintype.equivFin G
  let embLeft : Matrix (Fin (Fintype.card G)) (Fin (m * k)) F := fun g idxA =>
    let pA := finProdFinEquiv.symm idxA
    if e.symm g = S pA.1 * (T pA.2)⁻¹ then 1 else 0
  let embMid : Matrix (Fin (Fintype.card G)) (Fin (k * n)) F := fun g idxB =>
    let pB := finProdFinEquiv.symm idxB
    if e.symm g = T pB.1 * (U pB.2)⁻¹ then 1 else 0
  let proj : Matrix (Fin (m * n)) (Fin (Fintype.card G)) F := fun idxC g =>
    let pC := finProdFinEquiv.symm idxC
    if e.symm g = S pC.1 * (U pC.2)⁻¹ then 1 else 0
  refine BilinRealization.ofEval (matMulTensor F m k n) (groupAlgTensor F G) embLeft embMid proj
    fun x y => ?_
  funext idxC
  set pC := finProdFinEquiv.symm idxC
  have hProj : ∀ v : Fin (Fintype.card G) → F,
      proj.mulVec v idxC = v (e (S pC.1 * (U pC.2)⁻¹)) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, proj]
    rw [Finset.sum_eq_single (e (S pC.1 * (U pC.2)⁻¹))]
    · simp only [pC, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
    · intro g _ hne
      have hne' : e.symm g ≠ S pC.1 * (U pC.2)⁻¹ :=
        fun h => hne (e.symm.injective (by simp [h]))
      simp only [pC, hne', ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hProj]
  simp only [evalBilinear, groupAlgTensor, Matrix.mulVec, dotProduct, embLeft, embMid]
  have hL : ∀ g : Fin (Fintype.card G),
      (∑ idxA : Fin (m * k),
        (if e.symm g = S (finProdFinEquiv.symm idxA).1 * (T (finProdFinEquiv.symm idxA).2)⁻¹
          then (1 : F) else 0) * x idxA) =
      ∑ idxA : Fin (m * k),
        if e.symm g = S (finProdFinEquiv.symm idxA).1 * (T (finProdFinEquiv.symm idxA).2)⁻¹
        then x idxA else 0 := by
    intro g; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hR : ∀ g : Fin (Fintype.card G),
      (∑ idxB : Fin (k * n),
        (if e.symm g = T (finProdFinEquiv.symm idxB).1 * (U (finProdFinEquiv.symm idxB).2)⁻¹
          then (1 : F) else 0) * y idxB) =
      ∑ idxB : Fin (k * n),
        if e.symm g = T (finProdFinEquiv.symm idxB).1 * (U (finProdFinEquiv.symm idxB).2)⁻¹
        then y idxB else 0 := by
    intro g; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp only [hL, hR]
  have hExpand :
      (∑ g₁ : Fin (Fintype.card G), ∑ g₂ : Fin (Fintype.card G),
        (if e.symm g₁ * e.symm g₂ = S pC.1 * (U pC.2)⁻¹ then (1 : F) else 0) *
          (∑ idxA : Fin (m * k),
            if e.symm g₁ = S (finProdFinEquiv.symm idxA).1 *
              (T (finProdFinEquiv.symm idxA).2)⁻¹ then x idxA else 0) *
          (∑ idxB : Fin (k * n),
            if e.symm g₂ = T (finProdFinEquiv.symm idxB).1 *
              (U (finProdFinEquiv.symm idxB).2)⁻¹ then y idxB else 0)) =
      ∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n),
        ∑ g₁ : Fin (Fintype.card G), ∑ g₂ : Fin (Fintype.card G),
          (if e.symm g₁ * e.symm g₂ = S pC.1 * (U pC.2)⁻¹ ∧
              e.symm g₁ = S (finProdFinEquiv.symm idxA).1 *
                (T (finProdFinEquiv.symm idxA).2)⁻¹ ∧
              e.symm g₂ = T (finProdFinEquiv.symm idxB).1 *
                (U (finProdFinEquiv.symm idxB).2)⁻¹
           then x idxA * y idxB else 0) := by
    have h1 :
        (∑ g₁, ∑ g₂,
          (if e.symm g₁ * e.symm g₂ = S pC.1 * (U pC.2)⁻¹ then (1 : F) else 0) *
            (∑ idxA, if e.symm g₁ = S (finProdFinEquiv.symm idxA).1 *
              (T (finProdFinEquiv.symm idxA).2)⁻¹ then x idxA else 0) *
            (∑ idxB, if e.symm g₂ = T (finProdFinEquiv.symm idxB).1 *
              (U (finProdFinEquiv.symm idxB).2)⁻¹ then y idxB else 0)) =
        ∑ g₁, ∑ g₂, ∑ idxA, ∑ idxB,
          (if e.symm g₁ * e.symm g₂ = S pC.1 * (U pC.2)⁻¹ ∧
              e.symm g₁ = S (finProdFinEquiv.symm idxA).1 *
                (T (finProdFinEquiv.symm idxA).2)⁻¹ ∧
              e.symm g₂ = T (finProdFinEquiv.symm idxB).1 *
                (U (finProdFinEquiv.symm idxB).2)⁻¹
           then x idxA * y idxB else 0) := by
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxA _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxB _ => ?_
      have hite3 (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (a b : F) :
          (if P then (1 : F) else 0) * ((if Q then a else 0) * (if R then b else 0)) =
            if P ∧ Q ∧ R then a * b else 0 := by
        by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR' : R <;> simp [hP, hQ, hR']
      exact hite3 _ _ _ (x idxA) (y idxB)
    rw [h1]
    let f : (Fin (Fintype.card G) × Fin (Fintype.card G)) →
        (Fin (m * k) × Fin (k * n)) → F := fun pg pi =>
      if e.symm pg.1 * e.symm pg.2 = S pC.1 * (U pC.2)⁻¹ ∧
          e.symm pg.1 = S (finProdFinEquiv.symm pi.1).1 *
            (T (finProdFinEquiv.symm pi.1).2)⁻¹ ∧
          e.symm pg.2 = T (finProdFinEquiv.symm pi.2).1 *
            (U (finProdFinEquiv.symm pi.2).2)⁻¹
      then x pi.1 * y pi.2 else 0
    have hL' : (∑ g₁, ∑ g₂, ∑ idxA, ∑ idxB, f (g₁, g₂) (idxA, idxB)) =
        ∑ pg, ∑ pi, f pg pi := by simp only [Fintype.sum_prod_type]
    have hR' : (∑ idxA, ∑ idxB, ∑ g₁, ∑ g₂, f (g₁, g₂) (idxA, idxB)) =
        ∑ pi, ∑ pg, f pg pi := by simp only [Fintype.sum_prod_type]
    exact hL'.trans (Finset.sum_comm.trans hR'.symm)
  simp only [e, Equiv.symm_apply_apply] at hExpand ⊢
  rw [hExpand]
  calc
    ∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n),
        ∑ g₁ : Fin (Fintype.card G), ∑ g₂ : Fin (Fintype.card G),
          (if e.symm g₁ * e.symm g₂ = S pC.1 * (U pC.2)⁻¹ ∧
              e.symm g₁ = S (finProdFinEquiv.symm idxA).1 *
                (T (finProdFinEquiv.symm idxA).2)⁻¹ ∧
              e.symm g₂ = T (finProdFinEquiv.symm idxB).1 *
                (U (finProdFinEquiv.symm idxB).2)⁻¹
           then x idxA * y idxB else 0)
        = ∑ idxA : Fin (m * k), ∑ idxB : Fin (k * n),
            matMulTensor F m k n idxA idxB idxC * x idxA * y idxB := by
          refine Finset.sum_congr rfl fun idxA _ => Finset.sum_congr rfl fun idxB _ => ?_
          set pA := finProdFinEquiv.symm idxA
          set pB := finProdFinEquiv.symm idxB
          let gA := e (S pA.1 * (T pA.2)⁻¹)
          let gB := e (T pB.1 * (U pB.2)⁻¹)
          rw [Finset.sum_eq_single gA]
          · rw [Finset.sum_eq_single gB]
            · simp only [gA, gB, Equiv.symm_apply_apply, and_true]
              have heq_iff : S pA.1 * (T pA.2)⁻¹ * (T pB.1 * (U pB.2)⁻¹) = S pC.1 * (U pC.2)⁻¹ ↔
                  pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 := by
                constructor
                · intro hmul
                  have hquot :
                      (S pC.1)⁻¹ * S pA.1 * ((T pA.2)⁻¹ * T pB.1) * ((U pB.2)⁻¹ * U pC.2) = 1 := by
                    have hstep : (S pC.1)⁻¹ * (S pA.1 * (T pA.2)⁻¹ * (T pB.1 * (U pB.2)⁻¹)) *
                        U pC.2 = (S pC.1)⁻¹ * (S pC.1 * (U pC.2)⁻¹) * U pC.2 := by
                      rw [hmul]
                    simpa [mul_assoc] using hstep
                  obtain ⟨h1, h2, h3⟩ := htpp pC.1 pA.1 pA.2 pB.1 pB.2 pC.2 hquot
                  exact ⟨h1.symm, h2, h3⟩
                · rintro ⟨h1, h2, h3⟩
                  rw [h1, h2, h3]
                  simp [mul_assoc]
              have hIfEq :
                  (if S pA.1 * (T pA.2)⁻¹ * (T pB.1 * (U pB.2)⁻¹) = S pC.1 * (U pC.2)⁻¹
                   then x idxA * y idxB else 0) =
                  (if pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 then x idxA * y idxB else 0) := by
                simp only [heq_iff]
              change (if S pA.1 * (T pA.2)⁻¹ * (T pB.1 * (U pB.2)⁻¹) = S pC.1 * (U pC.2)⁻¹
                  then x idxA * y idxB else 0) = _
              rw [hIfEq]
              simp only [matMulTensor, pA, pB, pC]
              split_ifs <;> ring
            · intro g₂ _ hne
              have hne' : e.symm g₂ ≠ T pB.1 * (U pB.2)⁻¹ :=
                fun h => hne (e.symm.injective (by simp [gB, h]))
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ gB) h
          · intro g₁ _ hne
            refine Finset.sum_eq_zero fun g₂ _ => ?_
            have hne' : e.symm g₁ ≠ S pA.1 * (T pA.2)⁻¹ :=
              fun h => hne (e.symm.injective (by simp [gA, h]))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ gA) h

/-- Corollary of `Theorem 5.1` and `Theorem 5.2`: `R(⟨m, k, n⟩) ≤ R(μ_{F[G]})`. -/
theorem thm5_1_tpp_rank_le (F : Type*) [CommSemiring F]
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m k n : Nat}
    (S : Fin m → G) (T : Fin k → G) (U : Fin n → G)
    (htpp : TripleProductProp S T U) :
    bilinearRank (matMulTensor F m k n) ≤ bilinearRank (groupAlgTensor F G) :=
  thm5_2_generalized_cohn_umans (thm5_1_tpp_realizes_matMul F S T U htpp)

/-- Structure tensor of the pointwise algebra `F^r`. -/
def pointwiseAlgTensor (F : Type*) [Zero F] [One F] (r : Nat) : Tensor3 F r r r :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- `pointwiseAlgTensor F r` has exact bilinear rank `r` over every field `F`. -/
theorem bilinearRank_pointwiseAlgTensor {F : Type*} [Field F] (r : Nat) :
    bilinearRank (pointwiseAlgTensor F r) = r := by
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    refine ⟨⟨fun t => stdBasisVec t, fun t => stdBasisVec t, fun t => stdBasisVec t,
      fun i j k => ?_⟩⟩
    rw [Finset.sum_eq_single i]
    · simp only [pointwiseAlgTensor, stdBasisVec, ↓reduceIte, one_mul]
      by_cases hji : j = i <;> by_cases hki : k = i
      · subst hji; subst hki; simp
      · subst hji; simp [hki, Ne.symm hki]
      · simp [hji, Ne.symm hji]
      · simp [hji, Ne.symm hji]
    · intro t _ hne
      simp [stdBasisVec, hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · apply rank_ge_of_linearIndependent_leftSlice
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun (congrFun hg i) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, leftSlice,
      pointwiseAlgTensor] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro t _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **Theorem 5.3 (Universal Pointwise Realization):**
Any bilinear 3-tensor `T` admitting a rank-`r` decomposition is realized by the pointwise algebra
`pointwiseAlgTensor F r`, attaining `bilinearRank T ≤ r`. -/
noncomputable def thm5_3_universal_pointwise_realization {F : Type*} [CommSemiring F]
    {a b c r : Nat} {T : Tensor3 F a b c} (hD : HasBilinearDecomp T r) :
    BilinRealization T (pointwiseAlgTensor F r) := by
  classical
  let D := Classical.choice hD
  have hspec := D.decomp
  refine BilinRealization.ofEval T (pointwiseAlgTensor F r)
    (fun t i => D.left t i) (fun t j => D.mid t j) (fun k t => D.right t k) fun x y => ?_
  funext k
  simp only [evalBilinear, pointwiseAlgTensor, Matrix.mulVec, dotProduct]
  calc
    ∑ t, D.right t k * ∑ i', ∑ j', (if i' = j' ∧ j' = t then (1 : F) else 0) *
        (∑ i, D.left i' i * x i) * (∑ j, D.mid j' j * y j)
        = ∑ t, D.right t k * ((∑ i, D.left t i * x i) * (∑ j, D.mid t j * y j)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [Finset.sum_eq_single t]
          · rw [Finset.sum_eq_single t]
            · simp
            · intro j' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro i' _ hne
            refine Finset.sum_eq_zero fun j' _ => ?_
            by_cases h1 : i' = j' <;> by_cases h2 : j' = t
            · exfalso; exact hne (h1.trans h2)
            · simp [h1, h2]
            · simp [h2, hne]
            · simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ t) h
    _ = ∑ i, ∑ j, (∑ t, D.left t i * D.mid t j * D.right t k) * x i * y j := by
          have h1 :
              (∑ t, D.right t k * ((∑ i, D.left t i * x i) * (∑ j, D.mid t j * y j))) =
              ∑ t, ∑ i, ∑ j, D.left t i * D.mid t j * D.right t k * x i * y j := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          let f : Fin r → (Fin a × Fin b) → F :=
            fun t p => D.left t p.1 * D.mid t p.2 * D.right t k * x p.1 * y p.2
          have hL : (∑ t, ∑ i, ∑ j, f t (i, j)) = ∑ t, ∑ p, f t p := by
            simp only [Fintype.sum_prod_type]
          have hR : (∑ i, ∑ j, ∑ t, f t (i, j)) = ∑ p, ∑ t, f t p := by
            simp only [Fintype.sum_prod_type]
          rw [hL, Finset.sum_comm, ← hR]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i, ∑ j, T i j k * x i * y j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hspec i j k]

/-- Structure tensor of the polynomial quotient algebra `F[x]/(x^n - f)` in the standard power
basis `1, x, ..., x^(n-1)`. -/
def polyModBinomTensor (F : Type*) [CommSemiring F] (n : Nat) (f : F) : Tensor3 F n n n :=
  fun i j k =>
    if i.val + j.val < n then (if k.val = i.val + j.val then 1 else 0)
    else (if k.val + n = i.val + j.val then f else 0)

-- Standalone telescoping sum identity `(∑ t : Fin n, z^(t+1)) - (∑ t : Fin n, z^t) = z^n - 1`.
private theorem geom_sum_telescope {F : Type*} [CommRing F] (n : Nat) (hn : 1 ≤ n) (z : F) :
    (∑ t : Fin n, z ^ (t.val + 1)) - (∑ t : Fin n, z ^ t.val) = z ^ n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    cases m with
    | zero => simp
    | succ m' =>
      have hih := ih (Nat.succ_pos m')
      calc
        (∑ x : Fin (m' + 1), z ^ (x.val + 1)) + z ^ (m' + 1 + 1) -
            ((∑ x : Fin (m' + 1), z ^ x.val) + z ^ (m' + 1))
            = ((∑ x : Fin (m' + 1), z ^ (x.val + 1)) - ∑ x : Fin (m' + 1), z ^ x.val) +
              (z ^ (m' + 1 + 1) - z ^ (m' + 1)) := by ring
        _ = (z ^ (m' + 1) - 1) + (z ^ (m' + 1 + 1) - z ^ (m' + 1)) := by rw [hih]
        _ = z ^ (m' + 1 + 1) - 1 := by ring

-- Explicit Vandermonde DFT matrix `W_{r, c} = ω^(r * c)` and inverse `n⁻¹ * (ω⁻¹)^(r * c)`.
private def dftMat {F : Type*} [Field F] (n : Nat) (ω : F) : Matrix (Fin n) (Fin n) F :=
  fun r c => ω ^ (r.val * c.val)

private def idftMat {F : Type*} [Field F] (n : Nat) (ω : F) : Matrix (Fin n) (Fin n) F :=
  fun r c => (n : F)⁻¹ * (ω⁻¹) ^ (r.val * c.val)

private theorem idftMat_mul_dftMat {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    {ω : F} (hωn : ω ^ n = 1) (hωp : ∀ k : ℕ, 0 < k → k < n → ω ^ k ≠ 1)
    (hn0 : (n : F) ≠ 0) :
    idftMat n ω * dftMat n ω = 1 := by
  have hω0 : ω ≠ 0 := by
    intro h0
    have hpow : ω ^ n = 0 := by rw [h0]; exact zero_pow (Nat.ne_of_gt hn)
    rw [hωn] at hpow
    exact one_ne_zero hpow
  ext i j
  simp only [Matrix.mul_apply, idftMat, dftMat, Matrix.one_apply, mul_assoc]
  rw [← Finset.mul_sum]
  have hprod : ∀ t : Fin n, (ω⁻¹) ^ (i.val * t.val) * ω ^ (t.val * j.val) =
      ((ω⁻¹) ^ i.val * ω ^ j.val) ^ t.val := by
    intro t
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm t.val j.val]
  simp_rw [hprod]
  let z : F := (ω⁻¹) ^ i.val * ω ^ j.val
  have hzn : z ^ n = 1 := by
    dsimp [z]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val n, Nat.mul_comm j.val n]
    have hpow_i : (ω⁻¹) ^ (n * i.val) = 1 := by
      rw [pow_mul, inv_pow, hωn, inv_one, one_pow]
    have hpow_j : ω ^ (n * j.val) = 1 := by
      rw [pow_mul, hωn, one_pow]
    rw [hpow_i, hpow_j, mul_one]
  by_cases hij : i = j
  · subst hij
    have hz1 : z = 1 := by
      dsimp [z]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero i.val hω0)]
    have hsum1 : (∑ t : Fin n, z ^ t.val) = (n : F) := by
      simp [hz1]
    change (n : F)⁻¹ * (∑ t : Fin n, z ^ t.val) = if i = i then 1 else 0
    rw [hsum1, inv_mul_cancel₀ hn0]
    simp
  · have hz_ne1 : z ≠ 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hdz : z = ω ^ (j.val - i.val) := by
          have hj : j.val = i.val + (j.val - i.val) := (Nat.add_sub_cancel' hlt.le).symm
          calc
            (ω⁻¹) ^ i.val * ω ^ j.val = (ω⁻¹) ^ i.val * ω ^ (i.val + (j.val - i.val)) := by
              rw [← hj]
            _ = ((ω⁻¹) ^ i.val * ω ^ i.val) * ω ^ (j.val - i.val) := by rw [pow_add]; ring
            _ = ω ^ (j.val - i.val) := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero i.val hω0), one_mul]
        rw [hdz]
        exact hωp (j.val - i.val) (Nat.sub_pos_of_lt hlt) (by omega)
      · have hdz : z = (ω ^ (i.val - j.val))⁻¹ := by
          have hi : i.val = j.val + (i.val - j.val) := (Nat.add_sub_cancel' hgt.le).symm
          calc
            (ω⁻¹) ^ i.val * ω ^ j.val = (ω⁻¹) ^ (j.val + (i.val - j.val)) * ω ^ j.val := by
              rw [← hi]
            _ = ((ω⁻¹) ^ j.val * ω ^ j.val) * (ω⁻¹) ^ (i.val - j.val) := by rw [pow_add]; ring
            _ = (ω ^ (i.val - j.val))⁻¹ := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j.val hω0), one_mul, ← inv_pow]
        rw [hdz]
        intro hinv
        exact hωp (i.val - j.val) (Nat.sub_pos_of_lt hgt) (by omega) (inv_eq_one.mp hinv)
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    have hsum0 : (∑ t : Fin n, z ^ t.val) = 0 := by
      have hmul : (z - 1) * (∑ t : Fin n, z ^ t.val) = 0 := by
        have hsp : (z - 1) * (∑ t : Fin n, z ^ t.val) =
            (∑ t : Fin n, z ^ (t.val + 1)) - (∑ t : Fin n, z ^ t.val) := by
          rw [sub_mul, Finset.mul_sum, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']
        rw [hsp, geom_sum_telescope n hn z, hzn, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hsub
    change (n : F)⁻¹ * (∑ t : Fin n, z ^ t.val) = if i = j then 1 else 0
    rw [hsum0, mul_zero]
    simp [hij]

-- DFT diagonalizes multiplication in `F[x]/(x^n - 1)` into pointwise multiplication in `F^n`.
private theorem dftMat_polyModXSubOne_eq {F : Type*} [Field F] {n : Nat}
    {ω : F} (hωn : ω ^ n = 1) (x y : Fin n → F) :
    (dftMat n ω).mulVec (evalBilinear (polyModBinomTensor F n 1) x y) =
      evalBilinear (pointwiseAlgTensor F n) ((dftMat n ω).mulVec x) ((dftMat n ω).mulVec y) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, dftMat, evalBilinear, pointwiseAlgTensor]
  have hEvalR : ∀ i j : Fin n,
      (∑ k : Fin n, ω ^ (r.val * k.val) *
        (if i.val + j.val < n then if k.val = i.val + j.val then (1 : F) else 0
         else if k.val + n = i.val + j.val then 1 else 0)) =
      ω ^ (r.val * i.val) * ω ^ (r.val * j.val) := by
    intro i j
    by_cases hlt : i.val + j.val < n
    · let k₀ : Fin n := ⟨i.val + j.val, hlt⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [k₀, hlt, ↓reduceIte, mul_one, mul_add, pow_add]
      · intro k _ hne
        have hne' : k.val ≠ i.val + j.val := fun h => hne (Fin.ext h)
        simp [hlt, hne']
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hge : n ≤ i.val + j.val := Nat.le_of_not_lt hlt
      have hk₀ : i.val + j.val - n < n := by omega
      let k₀ : Fin n := ⟨i.val + j.val - n, hk₀⟩
      rw [Finset.sum_eq_single k₀]
      · have hkn : k₀.val + n = i.val + j.val := Nat.sub_add_cancel hge
        simp only [hlt, ↓reduceIte, hkn, mul_one]
        calc
          ω ^ (r.val * k₀.val) = ω ^ (r.val * k₀.val) * (ω ^ n) ^ r.val := by
            rw [hωn, one_pow, mul_one]
          _ = ω ^ (r.val * k₀.val + r.val * n) := by
            rw [← pow_mul, ← pow_add, Nat.mul_comm n r.val]
          _ = ω ^ (r.val * (k₀.val + n)) := by rw [← mul_add]
          _ = ω ^ (r.val * (i.val + j.val)) := by rw [hkn]
          _ = ω ^ (r.val * i.val) * ω ^ (r.val * j.val) := by rw [mul_add, pow_add]
      · intro k _ hne
        have hne' : k.val + n ≠ i.val + j.val := by
          intro h
          apply hne
          exact Fin.ext (by dsimp [k₀]; omega)
        simp [hlt, hne']
      · intro h; exact absurd (Finset.mem_univ k₀) h
  calc
    ∑ k, ω ^ (r.val * k.val) * ∑ i, ∑ j, polyModBinomTensor F n 1 i j k * x i * y j
        = ∑ i, ∑ j, (∑ k, ω ^ (r.val * k.val) * polyModBinomTensor F n 1 i j k) *
            x i * y j := by
          have h1 :
              (∑ k, ω ^ (r.val * k.val) * ∑ i, ∑ j,
                polyModBinomTensor F n 1 i j k * x i * y j) =
              ∑ k, ∑ i, ∑ j, ω ^ (r.val * k.val) *
                (polyModBinomTensor F n 1 i j k * x i * y j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
          rw [h1]
          let f : Fin n → (Fin n × Fin n) → F := fun k p =>
            ω ^ (r.val * k.val) * (polyModBinomTensor F n 1 p.1 p.2 k * x p.1 * y p.2)
          have hL : (∑ k, ∑ i, ∑ j, f k (i, j)) = ∑ k, ∑ p, f k p := by
            simp only [Fintype.sum_prod_type]
          have hR : (∑ i, ∑ j, ∑ k, f k (i, j)) = ∑ p, ∑ k, f k p := by
            simp only [Fintype.sum_prod_type]
          rw [hL, Finset.sum_comm, ← hR]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ i, ω ^ (r.val * i.val) * x i) * (∑ j, ω ^ (r.val * j.val) * y j) := by
          have hSub : ∀ i j : Fin n,
              (∑ k, ω ^ (r.val * k.val) * polyModBinomTensor F n 1 i j k) =
              ω ^ (r.val * i.val) * ω ^ (r.val * j.val) := hEvalR
          simp_rw [hSub]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i', ∑ j', (if i' = j' ∧ j' = r then (1 : F) else 0) *
          (∑ i, ω ^ (i'.val * i.val) * x i) * (∑ j, ω ^ (j'.val * j.val) * y j) := by
          symm
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ r) h
          · intro i' _ hne
            refine Finset.sum_eq_zero fun j' _ => ?_
            by_cases h1 : i' = j' <;> by_cases h2 : j' = r
            · exfalso; exact hne (h1.trans h2)
            · simp [h1, h2]
            · simp [h2, hne]
            · simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ r) h

/-- **Cyclic Polynomial Algebra Rank & Realization (`Corollary 5.4` without Wedderburn BB):**
Over any field `F` with a primitive `n`-th root of unity `ω` (`1 ≤ n`) and `(n : F) ≠ 0`,
`F[x]/(x^n - 1)` is explicitly DFT-isomorphic to `F^n`, giving exact rank `n` and realizing every
rank-`n` tensor `T`. -/
theorem bilinearRank_polyModXSubOne {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    {ω : F} (hωn : ω ^ n = 1) (hωp : ∀ k : ℕ, 0 < k → k < n → ω ^ k ≠ 1)
    (hn0 : (n : F) ≠ 0) :
    bilinearRank (polyModBinomTensor F n 1) = n := by
  let W := dftMat n ω
  let Winv := idftMat n ω
  have hWinvW : Winv * W = 1 := idftMat_mul_dftMat hn hωn hωp hn0
  have hWWinv : W * Winv = 1 := mul_eq_one_comm.mp hWinvW
  have hEq : polyModBinomTensor F n 1 = mapModes Wᵀ Wᵀ Winv (pointwiseAlgTensor F n) := by
    apply tensor3_eq_of_evalBilinear_eq
    intro x y
    rw [evalBilinear_mapModes_transpose]
    calc
      evalBilinear (polyModBinomTensor F n 1) x y
          = (1 : Matrix (Fin n) (Fin n) F).mulVec
              (evalBilinear (polyModBinomTensor F n 1) x y) := (Matrix.one_mulVec _).symm
      _ = (Winv * W).mulVec (evalBilinear (polyModBinomTensor F n 1) x y) := by rw [hWinvW]
      _ = Winv.mulVec (W.mulVec (evalBilinear (polyModBinomTensor F n 1) x y)) := by
          rw [Matrix.mulVec_mulVec]
      _ = Winv.mulVec (evalBilinear (pointwiseAlgTensor F n) (W.mulVec x) (W.mulVec y)) := by
          rw [dftMat_polyModXSubOne_eq hωn]
  rw [hEq, bilinearRank_mapModes_eq_of_inv Wᵀ Winvᵀ Wᵀ Winvᵀ Winv W
      (by rw [← Matrix.transpose_mul, hWWinv, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, hWWinv, Matrix.transpose_one])
      hWWinv,
    bilinearRank_pointwiseAlgTensor]

/-- **Corollary 5.4 (Cyclic Quotient Realization of Arbitrary Rank-`r` Tensors):**
Whenever `F` has a primitive `r`-th root of unity (`1 ≤ r`, `(r : F) ≠ 0`), any tensor `T` with
`HasBilinearDecomp T r` admits a `BilinRealization` into `polyModBinomTensor F r 1`. -/
noncomputable def cor5_4_cyclic_poly_realization {F : Type*} [Field F] {a b c r : Nat}
    (hr : 1 ≤ r) {ω : F} (hωn : ω ^ r = 1) (hωp : ∀ k : ℕ, 0 < k → k < r → ω ^ k ≠ 1)
    (hr0 : (r : F) ≠ 0) {T : Tensor3 F a b c} (hD : HasBilinearDecomp T r) :
    BilinRealization T (polyModBinomTensor F r 1) := by
  let Rpt := thm5_3_universal_pointwise_realization hD
  let W := dftMat r ω
  let Winv := idftMat r ω
  have hWinvW : Winv * W = 1 := idftMat_mul_dftMat hr hωn hωp hr0
  have hWWinv : W * Winv = 1 := mul_eq_one_comm.mp hWinvW
  refine BilinRealization.ofEval T (polyModBinomTensor F r 1)
    (Winv * Rpt.embLeft) (Winv * Rpt.embMid) (Rpt.proj * W) fun x y => ?_
  have hDft : W.mulVec (evalBilinear (polyModBinomTensor F r 1)
      ((Winv * Rpt.embLeft).mulVec x) ((Winv * Rpt.embMid).mulVec y)) =
      evalBilinear (pointwiseAlgTensor F r) (Rpt.embLeft.mulVec x) (Rpt.embMid.mulVec y) := by
    rw [dftMat_polyModXSubOne_eq hωn]
    change evalBilinear (pointwiseAlgTensor F r)
        (W.mulVec ((Winv * Rpt.embLeft).mulVec x))
        (W.mulVec ((Winv * Rpt.embMid).mulVec y)) = _
    rw [Matrix.mulVec_mulVec x W (Winv * Rpt.embLeft),
      Matrix.mulVec_mulVec y W (Winv * Rpt.embMid),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWWinv, Matrix.one_mul, Matrix.one_mul]
  change (Rpt.proj * W).mulVec _ = _
  rw [← Matrix.mulVec_mulVec _ Rpt.proj W, hDft, ← evalBilinear_mapModes_transpose, ← Rpt.commutes]

/-- **Construction 5.5 (Quotient / PI-Algebra Realization):**
If linear embeddings `embLeft : F^a → F^p`, `embMid : F^b → F^p` into a quotient algebra `T_alg`
satisfy the defining target relations on basis pairs `(i, j)` up to an output projection `proj`,
they form a `BilinRealization T T_alg` (`bilinearRank T ≤ bilinearRank T_alg`). -/
def construction5_5_pi_realization {F : Type*} [CommSemiring F] {a b c p : Nat}
    (T : Tensor3 F a b c) (T_alg : Tensor3 F p p p)
    (embLeft : Matrix (Fin p) (Fin a) F)
    (embMid : Matrix (Fin p) (Fin b) F)
    (proj : Matrix (Fin c) (Fin p) F)
    (hBasis : ∀ (i : Fin a) (j : Fin b) (k : Fin c),
      ∑ k' : Fin p, proj k k' * ∑ i' : Fin p, ∑ j' : Fin p,
        T_alg i' j' k' * embLeft i' i * embMid j' j = T i j k) :
    BilinRealization T T_alg where
  embLeft := embLeft
  embMid := embMid
  proj := proj
  commutes := by
    funext i j k
    simp only [mapModes, Matrix.transpose_apply]
    symm
    calc
      ∑ i', ∑ j', ∑ k', embLeft i' i * embMid j' j * proj k k' * T_alg i' j' k'
          = ∑ i', ∑ k', ∑ j', embLeft i' i * embMid j' j * proj k k' * T_alg i' j' k' := by
            refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
      _ = ∑ k', ∑ i', ∑ j', proj k k' * (T_alg i' j' k' * embLeft i' i * embMid j' j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i' _ =>
              Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ k', proj k k' * ∑ i', ∑ j', T_alg i' j' k' * embLeft i' i * embMid j' j := by
            refine Finset.sum_congr rfl fun k' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum]
      _ = T i j k := hBasis i j k

/-- **Example 5.7 (Integer Multiplication Realized via `ℤ[X]`, Eq. (5.4)):**
For any base `p : ℤ` and polynomial encodings `f, g : Polynomial ℤ` evaluating to `m = f(p)`,
`n = g(p)`, evaluating the polynomial product `(f * g)` at `p` yields `m * n`. -/
theorem intMul_realized_by_poly (p : ℤ) (f g : Polynomial ℤ) :
    Polynomial.eval p (f * g) = Polynomial.eval p f * Polynomial.eval p g :=
  Polynomial.eval_mul

/-- Base-`p` digit expansion `basePRep p digits` commutes with polynomial evaluation in `ℤ[X]`:
for any base `p ≥ 2` and natural number `n`, evaluating its base-`p` digit polynomial at `(p : ℤ)`
recovers `(n : ℤ)`, realizing integer multiplication via `Eq. (5.4)`. -/
noncomputable def basePPoly (p n : Nat) : Polynomial ℤ :=
  if p ≤ 1 then Polynomial.C (n : ℤ)
  else
    let rec go : Nat → Nat → Polynomial ℤ
      | 0, _ => 0
      | fuel + 1, m =>
        if m = 0 then 0
        else Polynomial.C ((m % p : Nat) : ℤ) + Polynomial.X * go fuel (m / p)
    go (n + 1) n

-- Helper correctness lemma for `basePPoly.go`.
private theorem basePPoly_go_eval (p : Nat) (hp : 2 ≤ p) (fuel m : Nat) (hm : m < fuel) :
    Polynomial.eval (p : ℤ) (basePPoly.go p fuel m) = (m : ℤ) := by
  induction fuel generalizing m with
  | zero => omega
  | succ f ih =>
    unfold basePPoly.go
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simp only [hm0, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      have hdiv : m / p < f := by
        have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp
        omega
      rw [ih (m / p) hdiv]
      have hmod : (m % p : ℤ) + (p : ℤ) * (m / p : ℤ) = (m : ℤ) := by
        exact_mod_cast (by
          rw [Nat.add_comm]
          exact Nat.div_add_mod m p)
      exact hmod

/-- Base-`p` integer multiplication diagram (`Example 5.7`): for any `p ≥ 2` and `m, n : Nat`,
`Polynomial.eval (p : ℤ) (basePPoly p m * basePPoly p n) = (m : ℤ) * (n : ℤ)`. -/
theorem intMul_baseP_diagram {p : Nat} (hp : 2 ≤ p) (m n : Nat) :
    Polynomial.eval (p : ℤ) (basePPoly p m * basePPoly p n) = (m : ℤ) * (n : ℤ) := by
  have hp1 : ¬ (p ≤ 1) := by omega
  rw [Polynomial.eval_mul]
  simp only [basePPoly, hp1, ↓reduceIte]
  rw [basePPoly_go_eval p hp (m + 1) m (Nat.lt_succ_self m),
    basePPoly_go_eval p hp (n + 1) n (Nat.lt_succ_self n)]

end PNP.YeLim16CohnUmansCore
