/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YeLim16StructuredRankCore
import PNP.IQSArbitraryCharNonCommRankCore
import PNP.BinaryMachine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ye–Lim (2016) `2 × 2` Commutator, Simultaneous Products, Koszul Syzygies, and Cross-Domain Bridges

This module formalizes Sections 16–17 of Ke Ye and Lek-Heng Lim, *"Fast Structured Matrix
Computations: Tensor Rank and Cohn–Umans Method"* (`arXiv:1601.00292v2`, *Foundations of
Computational Mathematics*, 2018), together with explicit proofs and witnesses for errata
`[YeLim16-E3]`, `[YeLim16-E4]`, and `[YeLim16-E5]`, without any black-box external theorems:

1. **Inline Zero-BB `9 × 9` Koszul Syzygy Bound (`Section 16`, Lemma 16.2 & `[YeLim16-E5]`):**
   - Defines `koszulOp` and the `9 × 9` Koszul flattening matrix `koszulMat T` of a `3 × 3 × 3`
     tensor (`[0, X₂, -X₁; -X₂, 0, X₀; X₁, -X₀, 0]`).
   - Proves inline over every field `F` (including characteristic `2`) that every rank-1 term has
     `rank ≤ 2` via `ker(⟨w, ·⟩)` rank-nullity, hence `(koszulMat T).rank ≤ 2 * r`, giving
     `5 ≤ bilinearRank T` whenever `(koszulMat T).det ≠ 0`.
   - Explicitly witnesses erratum `[YeLim16-E5]`: substituting `+X₀` for `-X₀` in the `(2,1)`
     block produces `det = 0` on both `so3Tensor` and `sl2CommTensor`, whereas the repaired sign
     gives `det = -2` on `so3Tensor` and `det = 2` on `sl2CommTensor`.

2. **`2 × 2` Matrix Commutator (`Section 16`, Corollary 16.1 & `[YeLim16-E4]`):**
   - Defines `commTensor2 F` (`(A, B) ↦ AB - BA`) and `sl2CommTensor F`, proving exact rank
     equivalence `bilinearRank (commTensor2 F) = bilinearRank (sl2CommTensor F)`.
   - Witnesses erratum `[YeLim16-E4]`: repairs the `(1,0)` entry `c(e - h) - (a - d)g` (vs. the
     paper's `-a - d` typo which fails on `A = I, B = E₁₀` whenever `(2 : F) ≠ 0`).
   - Proves `5 ≤ bilinearRank (commTensor2 F) ∧ bilinearRank (commTensor2 F) ≤ 6` over every
     field `F` with `(2 : F) ≠ 0`.

3. **Simultaneous `2 × 2` Matrix Products (`Section 17` & `[YeLim16-E3]`):**
   - Realizes `(AB, AB^f)` via explicit `F[D₄]` diagonal Wedderburn decomposition over any field
     with `(2 : F) ≠ 0` (`bilinearRank (simulMatMulFTensor F) = 8`), witnessing `Proposition 17.3`'s
     output-span dimension `8 ≠ 4` and extending to `2 × (2n)` (`Corollary 17.4`: rank `≤ 8 * n`).
   - Realizes `(AB, AB^g)` via `F[x]/(x⁸ - 1)` (`Proposition 17.5`, `Proposition 17.6`: rank `= 8`
     when `(8 : F) ≠ 0` and primitive `8`-th root `ω` exists, witnessed at `ZMod 17` with `ω = 2`).
   - Witnesses `[YeLim16-E3]`: the missing `u₀ = cg + df` constant term in the truncated `i = 1..7`
     projection (`-2` witness) and `Corollary 17.7`'s `⌊n/2⌋` vs. `n` row-pair swap typo.

4. **Cross-Domain Bridges:**
   - Connects `IQS18` `skew3Tuple` non-commutative rank (`commRank ≤ 2 < ncRank = 3`) with the
     Koszul lower bound (`5 ≤ bilinearRank ≤ 6`) over `ZMod 3`.
   - Connects `BinaryMachine.evaluate_actual_transitions` clocked `TM0` execution with certified
     simultaneous product and commutator bilinear-rank packages.
-/

set_option autoImplicit false

namespace PNP.YeLim16SimultaneousProductsTheorem

open scoped BigOperators Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.YeLim16CohnUmansCore
open PNP.YeLim16StructuredRankCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore

/-! ## Section 1: Inline Zero-BB `9 × 9` Koszul Syzygy Bound (`§16` & `[YeLim16-E5]`) -/

/-- `3 × 3` skew-symmetric cross-product operator `koszulOp v` associated with `v : Fin 3 → F`:
`[[0, v 2, -v 1], [-v 2, 0, v 0], [v 1, -v 0, 0]]`. -/
def koszulOp {F : Type*} [CommRing F] (v : Fin 3 → F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

/-- `9 × 9` Koszul flattening matrix `koszulMat T` of a `3 × 3 × 3` tensor `T` along its third
mode (`X_k i j = T i j k`):
`[[0, X₂, -X₁], [-X₂, 0, X₀], [X₁, -X₀, 0]]`. -/
def koszulMat {F : Type*} [CommRing F] (T : Tensor3 F 3 3 3) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) F :=
  fun p q => koszulOp (fun k => T p.2 q.2 k) p.1 q.1

/-- Erroneous Koszul flattening `koszulMatBuggy T` with `+X₀` instead of `-X₀` in block `(2, 1)`
(`(3, 2)` in 1-based indexing), witnessing erratum `[YeLim16-E5]`. -/
def koszulMatBuggy {F : Type*} [CommRing F] (T : Tensor3 F 3 3 3) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) F :=
  fun p q =>
    if p.1 = 2 ∧ q.1 = 1 then T p.2 q.2 0
    else koszulMat T p q

-- Helper: matrix rank subadditivity under binary addition `(A + B).rank ≤ A.rank + B.rank`.
private theorem matrix_rank_add_le {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    (A B : Matrix α β F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hRange : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  calc
    (A + B).rank
        ≤ Module.finrank F ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
          Submodule.finrank_mono hRange
    _ ≤ A.rank + B.rank :=
          Submodule.finrank_add_le_finrank_add_finrank _ _

-- Helper: matrix rank subadditivity over finite sums.
private theorem matrix_rank_sum_le {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    {ι : Type*} (S : Finset ι) (M : ι → Matrix α β F) :
    (∑ t ∈ S, M t).rank ≤ ∑ t ∈ S, (M t).rank := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert t S' ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

-- Helper: for any vector `v : Fin 3 → F` over any field `F` (including char `2`), `(koszulOp v).rank ≤ 2`.
private theorem koszulOp_rank_le_two {F : Type*} [Field F] (v : Fin 3 → F) :
    (koszulOp v).rank ≤ 2 := by
  by_cases hv : v = 0
  · subst hv
    have hZero : koszulOp (0 : Fin 3 → F) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [koszulOp]
    rw [hZero, Matrix.rank_zero]
    omega
  · obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 3, v k ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hv (funext hAll)
    let ell : (Fin 3 → F) →ₗ[F] F :=
      { toFun := fun x => v 0 * x 0 + v 1 * x 1 + v 2 * x 2
        map_add' := fun x y => by simp only [Pi.add_apply]; ring
        map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hSub : LinearMap.range (koszulOp v).mulVecLin ≤ LinearMap.ker ell := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        koszulOp]
      norm_num
      ring
    have hSurj : LinearMap.range ell = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      refine ⟨Pi.single k₀ (c * (v k₀)⁻¹), ?_⟩
      fin_cases k₀ <;>
        simp [ell] <;>
        rw [mul_left_comm, mul_inv_cancel₀ (by simpa using hk₀), mul_one]
    have hRange1 : Module.finrank F ↥(LinearMap.range ell) = 1 := by
      rw [hSurj, finrank_top, Module.finrank_self]
    have hRN := LinearMap.finrank_range_add_finrank_ker ell
    have hFin3 : Module.finrank F (Fin 3 → F) = 3 := Module.finrank_fin_fun F
    have hKer2 : Module.finrank F ↥(LinearMap.ker ell) = 2 := by omega
    calc
      (koszulOp v).rank ≤ Module.finrank F ↥(LinearMap.ker ell) := Submodule.finrank_mono hSub
      _ = 2 := hKer2

/-- Each rank-1 tensor `u ⊗ v ⊗ w : Tensor3 F 3 3 3` has Koszul matrix rank at most `2` over
every field `F` (including characteristic `2`). -/
theorem koszulMat_rank_one_le_two {F : Type*} [Field F] (u v w : Fin 3 → F) :
    (koszulMat (fun i j k => u i * v j * w k)).rank ≤ 2 := by
  let phi : ↥(LinearMap.range (koszulOp w).mulVecLin) →ₗ[F] (Fin 3 × Fin 3 → F) :=
    { toFun := fun x p => u p.2 * x.1 p.1
      map_add' := fun x y => by funext p; simp [mul_add]
      map_smul' := fun c x => by funext p; simp; ring }
  have hFactor :
      LinearMap.range (koszulMat (fun i j k => u i * v j * w k)).mulVecLin ≤ LinearMap.range phi := by
    rintro _ ⟨y, rfl⟩
    let z : Fin 3 → F := fun q => ∑ j : Fin 3, v j * y (q, j)
    refine ⟨⟨(koszulOp w).mulVec z, ⟨z, rfl⟩⟩, ?_⟩
    funext p
    rcases p with ⟨p1, p2⟩
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, koszulMat, Fintype.sum_prod_type]
    have hRow : ∀ q : Fin 3,
        (∑ j : Fin 3, koszulOp (fun k => u p2 * v j * w k) p1 q * y (q, j)) =
        u p2 * (koszulOp w p1 q * z q) := by
      intro q
      dsimp only [z]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      fin_cases p1 <;> fin_cases q <;> simp [koszulOp] <;> ring
    symm
    exact (Finset.sum_congr rfl fun q _ => hRow q).trans (Finset.mul_sum _ _ _).symm
  have hLePhi : Module.finrank F ↥(LinearMap.range phi) ≤
      Module.finrank F ↥(LinearMap.range (koszulOp w).mulVecLin) :=
    LinearMap.finrank_range_le phi
  exact (Submodule.finrank_mono hFactor).trans (hLePhi.trans (koszulOp_rank_le_two w))

/-- For any `T : Tensor3 F 3 3 3` admitting a bilinear decomposition of rank `r` over a field `F`,
the `9 × 9` Koszul matrix satisfies `(koszulMat T).rank ≤ 2 * r`. -/
theorem koszulMat_rank_le_two_mul_rank {F : Type*} [Field F] {T : Tensor3 F 3 3 3} {r : Nat}
    (hD : HasBilinearDecomp T r) :
    (koszulMat T).rank ≤ 2 * r := by
  obtain ⟨D⟩ := hD
  have hSum : koszulMat T =
      ∑ t : Fin r, koszulMat (fun i j k => D.left t i * D.mid t j * D.right t k) := by
    ext p q
    simp only [Matrix.sum_apply, koszulMat]
    have hSlice : ∀ i j : Fin 3, (fun k => T i j k) =
        fun k => ∑ t : Fin r, D.left t i * D.mid t j * D.right t k := by
      intro i j; funext k; exact D.decomp i j k
    rw [hSlice p.2 q.2]
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases q1 <;>
      simp [koszulOp, Finset.sum_neg_distrib]
  rw [hSum]
  calc
    (∑ t : Fin r, koszulMat (fun i j k => D.left t i * D.mid t j * D.right t k)).rank
        ≤ ∑ t : Fin r, (koszulMat (fun i j k => D.left t i * D.mid t j * D.right t k)).rank :=
          matrix_rank_sum_le Finset.univ
            (fun t => koszulMat (fun i j k => D.left t i * D.mid t j * D.right t k))
    _ ≤ ∑ _t : Fin r, 2 := Finset.sum_le_sum fun t _ =>
          koszulMat_rank_one_le_two (D.left t) (D.mid t) (D.right t)
    _ = 2 * r := by simp [Nat.mul_comm]

/-- **Inline Koszul Syzygy Lower Bound (`§16`, Lemma 16.2):**
Over any field `F`, if `(koszulMat T).det ≠ 0`, then `5 ≤ bilinearRank T`. -/
theorem koszulMat_det_ne_zero_lower_bound {F : Type*} [Field F] {T : Tensor3 F 3 3 3}
    (hdet : (koszulMat T).det ≠ 0) :
    5 ≤ bilinearRank T := by
  have hKerBot : LinearMap.ker (koszulMat T).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hEq0 := (Matrix.exists_mulVec_eq_zero_iff (M := koszulMat T)).mp ⟨v, hv0, hv⟩
    exact hdet hEq0
  have hRN := LinearMap.finrank_range_add_finrank_ker (koszulMat T).mulVecLin
  have hKer0 : Module.finrank F ↥(LinearMap.ker (koszulMat T).mulVecLin) = 0 := by
    rw [hKerBot, finrank_bot]
  have hDim9 : Module.finrank F (Fin 3 × Fin 3 → F) = 9 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self]
    simp
  have hRank9 : (koszulMat T).rank = 9 := by
    change Module.finrank F ↥(LinearMap.range (koszulMat T).mulVecLin) = 9
    omega
  have hUpper : (koszulMat T).rank ≤ 2 * bilinearRank T :=
    koszulMat_rank_le_two_mul_rank (hasBilinearDecomp_bilinearRank T)
  omega

-- Block equivalence permuting `Fin 3 × Fin 3` into the `3 + 2 + 2 + 2` block decomposition of
-- `koszulMat (so3Tensor F)`.
private def eSo3Koszul : Fin 3 × Fin 3 ≃ Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) where
  toFun p :=
    match p with
    | (0, 0) => Sum.inl 0
    | (1, 1) => Sum.inl 1
    | (2, 2) => Sum.inl 2
    | (0, 1) => Sum.inr (Sum.inl 0)
    | (1, 0) => Sum.inr (Sum.inl 1)
    | (0, 2) => Sum.inr (Sum.inr (Sum.inl 0))
    | (2, 0) => Sum.inr (Sum.inr (Sum.inl 1))
    | (1, 2) => Sum.inr (Sum.inr (Sum.inr 0))
    | (2, 1) => Sum.inr (Sum.inr (Sum.inr 1))
  invFun s :=
    match s with
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 1)
    | Sum.inl 2 => (2, 2)
    | Sum.inr (Sum.inl 0) => (0, 1)
    | Sum.inr (Sum.inl 1) => (1, 0)
    | Sum.inr (Sum.inr (Sum.inl 0)) => (0, 2)
    | Sum.inr (Sum.inr (Sum.inl 1)) => (2, 0)
    | Sum.inr (Sum.inr (Sum.inr 0)) => (1, 2)
    | Sum.inr (Sum.inr (Sum.inr 1)) => (2, 1)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv s := by
    rcases s with i | (i | (i | i)) <;> fin_cases i <;> rfl

/-- Over every commutative ring `F`, `(koszulMat (so3Tensor F)).det = -2`. -/
theorem koszulMat_det_so3Tensor (F : Type*) [CommRing F] :
    (koszulMat (so3Tensor F)).det = -2 := by
  have hZ : (koszulMat (so3Tensor ℤ)).det = -2 := by
    let B3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]
    let B2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, 0]
    let Mblock : Matrix (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))
        (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))) ℤ :=
      Matrix.fromBlocks B3 0 0 (Matrix.fromBlocks B2 0 0 (Matrix.fromBlocks B2 0 0 B2))
    have hRe : Matrix.reindex eSo3Koszul eSo3Koszul (koszulMat (so3Tensor ℤ)) = Mblock := by
      ext r c
      rcases r with r0 | (r0 | (r0 | r0)) <;>
        fin_cases r0 <;>
        rcases c with c0 | (c0 | (c0 | c0)) <;>
        fin_cases c0 <;>
        decide
    have hDetRe := Matrix.det_reindex_self eSo3Koszul (koszulMat (so3Tensor ℤ))
    rw [← hDetRe, hRe]
    simp only [Mblock, Matrix.det_fromBlocks_zero₂₁]
    have h3 : B3.det = 2 := by
      rw [Matrix.det_fin_three]; decide
    have h2 : B2.det = -1 := by
      rw [Matrix.det_fin_two]; decide
    rw [h3, h2]
    norm_num
  have hMap : (Int.castRingHom F).mapMatrix (koszulMat (so3Tensor ℤ)) =
      koszulMat (so3Tensor F) := by
    ext p q
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [RingHom.mapMatrix_apply, koszulMat, koszulOp, so3Tensor]
  have hCast := congrArg (Int.castRingHom F) hZ
  rw [RingHom.map_det, hMap] at hCast
  simpa using hCast

/-- Over every field `F` with `(2 : F) ≠ 0`, `5 ≤ bilinearRank (so3Tensor F)`. -/
theorem so3Tensor_rank_ge_five {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    5 ≤ bilinearRank (so3Tensor F) := by
  apply koszulMat_det_ne_zero_lower_bound
  rw [koszulMat_det_so3Tensor]
  exact neg_ne_zero.mpr h2

/-- Over every commutative ring `F`, `bilinearRank (so3Tensor F) ≤ 6` via the `6` Levi–Civita
monomial terms. -/
theorem so3Tensor_rank_le_six (F : Type*) [CommRing F] :
    bilinearRank (so3Tensor F) ≤ 6 := by
  rw [bilinearRank_le_iff]
  let L : Fin 6 → Fin 3 → F :=
    ![![0, 1, 0], ![0, 0, -1], ![0, 0, 1], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0]]
  let M : Fin 6 → Fin 3 → F :=
    ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  let R : Fin 6 → Fin 3 → F :=
    ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]
  refine ⟨⟨L, M, R, fun i j k => ?_⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [so3Tensor, L, M, R, Fin.sum_univ_six]

/-- **Erratum `[YeLim16-E5]` Sign-Typo Witness on `so3Tensor`:**
Over every commutative ring `F`, replacing `-X₀` by `+X₀` in the `(2, 1)` block produces
`(koszulMatBuggy (so3Tensor F)).det = 0`. -/
theorem yeLim16_e5_so3_buggy_det_zero (F : Type*) [CommRing F] :
    (koszulMatBuggy (so3Tensor F)).det = 0 := by
  have hZ : (koszulMatBuggy (so3Tensor ℤ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    let v : Fin 3 × Fin 3 → ℤ := fun p =>
      if p = (0, 0) ∨ p = (1, 1) then -1 else if p = (2, 2) then 1 else 0
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have h0 : v (2, 2) = 0 := congrFun hv (2, 2)
      simp [v] at h0
    · funext p
      rcases p with ⟨p1, p2⟩
      fin_cases p1 <;> fin_cases p2 <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          koszulMatBuggy, koszulMat, koszulOp, so3Tensor, v]
  have hMap : (Int.castRingHom F).mapMatrix (koszulMatBuggy (so3Tensor ℤ)) =
      koszulMatBuggy (so3Tensor F) := by
    ext p q
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [RingHom.mapMatrix_apply, koszulMatBuggy, koszulMat, koszulOp, so3Tensor]
  have hCast := congrArg (Int.castRingHom F) hZ
  rw [RingHom.map_det, hMap] at hCast
  simpa using hCast

/-! ## Section 2: `2 × 2` Matrix Commutator (`§16`, Corollary 16.1 & `[YeLim16-E4]`) -/

-- Auxiliary index unpacking for `Fin 4 ≃ Fin 2 × Fin 2` avoiding `Fin.divNat`/`Fin.modNat` unfolding.
private def unflat2 (i : Fin 4) : Fin 2 × Fin 2 :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (1, 1)

private theorem flattenMat_fin2 {F : Type*} (A : Matrix (Fin 2) (Fin 2) F) :
    flattenMat A = ![A 0 0, A 0 1, A 1 0, A 1 1] := by
  funext idx
  fin_cases idx <;> simp [flattenMat] <;> rfl

/-- `2 × 2` matrix commutator tensor `commTensor2 F` computing `(A, B) ↦ A * B - B * A` on
flattened `2 × 2` matrices via `unflat2`. -/
def commTensor2 (F : Type*) [CommRing F] : Tensor3 F 4 4 4 :=
  fun idxA idxB idxC =>
    let pA := unflat2 idxA
    let pB := unflat2 idxB
    let pC := unflat2 idxC
    (if pC.1 = pA.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 then (1 : F) else 0) -
      (if pC.1 = pB.1 ∧ pB.2 = pA.1 ∧ pA.2 = pC.2 then 1 else 0)

/-- Evaluating `commTensor2 F` on `(flattenMat A, flattenMat B)` equals `flattenMat (A * B - B * A)`. -/
theorem evalBilinear_commTensor2 {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    evalBilinear (commTensor2 F) (flattenMat A) (flattenMat B) = flattenMat (A * B - B * A) := by
  rw [flattenMat_fin2 A, flattenMat_fin2 B, flattenMat_fin2 (A * B - B * A)]
  funext idxC
  fin_cases idxC <;>
    simp [evalBilinear, commTensor2, unflat2, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

/-- Repaired explicit coordinate formula for `[A, B] = AB - BA` (`§16`, `[YeLim16-E4]`):
uses `-(a - d) * g` in the `(1, 0)` entry `c * (e - h) - (a - d) * g`. -/
def comm2RepairedEval {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  let e := B 0 0; let f := B 0 1; let g := B 1 0; let h := B 1 1
  !![b * g - c * f, (a - d) * f - b * (e - h);
     c * (e - h) - (a - d) * g, c * f - b * g]

/-- Erroneous coordinate formula `comm2TypoEval` using the paper's `-a - d` sign typo (`-(a + d) * g`)
in the `(1, 0)` entry, witnessing `[YeLim16-E4]`. -/
def comm2TypoEval {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  let e := B 0 0; let f := B 0 1; let g := B 1 0; let h := B 1 1
  !![b * g - c * f, (a - d) * f - b * (e - h);
     c * (e - h) - (a + d) * g, c * f - b * g]

/-- **Erratum `[YeLim16-E4]` Verification:** For all `2 × 2` matrices `A, B` over any commutative
ring `F`, `comm2RepairedEval A B = A * B - B * A`. -/
theorem yeLim16_e4_comm2_repaired_eq {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    comm2RepairedEval A B = A * B - B * A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm2RepairedEval, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Erratum `[YeLim16-E4]` Refutation of Paper's `-a - d` Typo:**
For `A = 1` and `B = !![0, 0; 1, 0]`, whenever `(2 : F) ≠ 0`, `comm2TypoEval A B 1 0 = -2 ≠ 0`
even though `[1, B] = 0`. -/
theorem yeLim16_e4_comm2_typo_fails {F : Type*} [CommRing F] (h2 : (2 : F) ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) F := 1
    let B : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]
    (A * B - B * A) 1 0 = 0 ∧ comm2TypoEval A B 1 0 = -2 ∧ comm2TypoEval A B 1 0 ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) F := 1
  let B : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 0]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have hAB : (A * B - B * A) 1 0 = 0 := by simp [A, B]
  have hTypo : comm2TypoEval A B 1 0 = -2 := by
    simp [A, B, comm2TypoEval, h10]
    ring
  exact ⟨hAB, hTypo, by rw [hTypo]; exact neg_ne_zero.mpr h2⟩

/-- Reduced `3 × 3 × 3` Lie-bracket tensor `sl2CommTensor F` of `2 × 2` matrices in coordinates
`(x₀, x₁, x₂) = (a - d, b, c)` and `(y₀, y₁, y₂) = (e - h, f, g)`, producing
`(b g - c f, (a - d) f - b (e - h), c (e - h) - (a - d) g)`. -/
def sl2CommTensor (F : Type*) [CommRing F] : Tensor3 F 3 3 3 :=
  fun i j k =>
    if k = 0 then (if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0)
    else if k = 1 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)
    else (if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else 0)

/-- Evaluating `sl2CommTensor F` reproduces `(x₁ y₂ - x₂ y₁, x₀ y₁ - x₁ y₀, x₂ y₀ - x₀ y₂)`. -/
theorem evalBilinear_sl2CommTensor {F : Type*} [CommRing F] (x y : Fin 3 → F) :
    evalBilinear (sl2CommTensor F) x y =
      ![x 1 * y 2 - x 2 * y 1, x 0 * y 1 - x 1 * y 0, x 2 * y 0 - x 0 * y 2] := by
  funext k
  fin_cases k <;>
    simp [evalBilinear, sl2CommTensor, Fin.sum_univ_three] <;> ring

/-- Direct `BilinRealization` embedding `sl2CommTensor F` into `commTensor2 F`. -/
def comm2RealizesSl2 (F : Type*) [CommRing F] :
    BilinRealization (sl2CommTensor F) (commTensor2 F) :=
  let emb : Matrix (Fin 4) (Fin 3) F :=
    !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]
  let proj : Matrix (Fin 3) (Fin 4) F :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]
  BilinRealization.ofEval (sl2CommTensor F) (commTensor2 F) emb emb proj fun x y => by
    funext k
    fin_cases k <;>
      simp [evalBilinear, sl2CommTensor, commTensor2, emb, proj,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, unflat2]

/-- Direct `BilinRealization` factoring `commTensor2 F` through `sl2CommTensor F`. -/
def sl2RealizesComm2 (F : Type*) [CommRing F] :
    BilinRealization (commTensor2 F) (sl2CommTensor F) :=
  let emb : Matrix (Fin 3) (Fin 4) F :=
    !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0]
  let proj : Matrix (Fin 4) (Fin 3) F :=
    !![1, 0, 0; 0, 1, 0; 0, 0, 1; -1, 0, 0]
  BilinRealization.ofEval (commTensor2 F) (sl2CommTensor F) emb emb proj fun x y => by
    funext idxC
    fin_cases idxC <;>
      simp [evalBilinear, sl2CommTensor, commTensor2, emb, proj,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four, unflat2] <;> ring

/-- Exact rank equality `bilinearRank (commTensor2 F) = bilinearRank (sl2CommTensor F)` over
every commutative ring `F`. -/
theorem bilinearRank_commTensor2_eq_sl2 (F : Type*) [CommRing F] :
    bilinearRank (commTensor2 F) = bilinearRank (sl2CommTensor F) :=
  le_antisymm
    (thm5_2_generalized_cohn_umans (sl2RealizesComm2 F))
    (thm5_2_generalized_cohn_umans (comm2RealizesSl2 F))

-- Block permutation equivalence for `koszulMat (sl2CommTensor F)` (`{0,5,7}`, `{1,6}`, `{2,3}`, `{4,8}`).
private def eCommKoszul : Fin 3 × Fin 3 ≃ Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) where
  toFun p :=
    match p with
    | (0, 0) => Sum.inl 0
    | (1, 2) => Sum.inl 1
    | (2, 1) => Sum.inl 2
    | (0, 1) => Sum.inr (Sum.inl 0)
    | (2, 0) => Sum.inr (Sum.inl 1)
    | (0, 2) => Sum.inr (Sum.inr (Sum.inl 0))
    | (1, 0) => Sum.inr (Sum.inr (Sum.inl 1))
    | (1, 1) => Sum.inr (Sum.inr (Sum.inr 0))
    | (2, 2) => Sum.inr (Sum.inr (Sum.inr 1))
  invFun s :=
    match s with
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 2)
    | Sum.inl 2 => (2, 1)
    | Sum.inr (Sum.inl 0) => (0, 1)
    | Sum.inr (Sum.inl 1) => (2, 0)
    | Sum.inr (Sum.inr (Sum.inl 0)) => (0, 2)
    | Sum.inr (Sum.inr (Sum.inl 1)) => (1, 0)
    | Sum.inr (Sum.inr (Sum.inr 0)) => (1, 1)
    | Sum.inr (Sum.inr (Sum.inr 1)) => (2, 2)
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv s := by
    rcases s with i | (i | (i | i)) <;> fin_cases i <;> rfl

/-- Over every commutative ring `F`, `(koszulMat (sl2CommTensor F)).det = 2`. -/
theorem koszulMat_det_sl2CommTensor (F : Type*) [CommRing F] :
    (koszulMat (sl2CommTensor F)).det = 2 := by
  have hZ : (koszulMat (sl2CommTensor ℤ)).det = 2 := by
    let B3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, -1; -1, 0, -1; -1, -1, 0]
    let B2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    let Mblock : Matrix (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))
        (Fin 3 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))) ℤ :=
      Matrix.fromBlocks B3 0 0 (Matrix.fromBlocks B2 0 0 (Matrix.fromBlocks B2 0 0 B2))
    have hRe : Matrix.reindex eCommKoszul eCommKoszul (koszulMat (sl2CommTensor ℤ)) = Mblock := by
      ext r c
      rcases r with r0 | (r0 | (r0 | r0)) <;>
        fin_cases r0 <;>
        rcases c with c0 | (c0 | (c0 | c0)) <;>
        fin_cases c0 <;>
        decide
    have hDetRe := Matrix.det_reindex_self eCommKoszul (koszulMat (sl2CommTensor ℤ))
    rw [← hDetRe, hRe]
    simp only [Mblock, Matrix.det_fromBlocks_zero₂₁]
    have h3 : B3.det = -2 := by rw [Matrix.det_fin_three]; decide
    have h2 : B2.det = -1 := by rw [Matrix.det_fin_two]; decide
    rw [h3, h2]
    norm_num
  have hMap : (Int.castRingHom F).mapMatrix (koszulMat (sl2CommTensor ℤ)) =
      koszulMat (sl2CommTensor F) := by
    ext p q
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [RingHom.mapMatrix_apply, koszulMat, koszulOp, sl2CommTensor]
  have hCast := congrArg (Int.castRingHom F) hZ
  rw [RingHom.map_det, hMap] at hCast
  simpa using hCast

/-- **Erratum `[YeLim16-E5]` Sign-Typo Witness on `sl2CommTensor` (`commTensor2`):**
Replacing `-X₀` by `+X₀` in block `(2, 1)` produces `(koszulMatBuggy (sl2CommTensor F)).det = 0`. -/
theorem yeLim16_e5_comm2_buggy_det_zero (F : Type*) [CommRing F] :
    (koszulMatBuggy (sl2CommTensor F)).det = 0 := by
  have hZ : (koszulMatBuggy (sl2CommTensor ℤ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    let v : Fin 3 × Fin 3 → ℤ := fun p =>
      if p = (0, 0) ∨ p = (1, 2) then -1 else if p = (2, 1) then 1 else 0
    refine ⟨v, ?_, ?_⟩
    · intro hv
      have h0 : v (2, 1) = 0 := congrFun hv (2, 1)
      simp [v] at h0
    · funext p
      rcases p with ⟨p1, p2⟩
      fin_cases p1 <;> fin_cases p2 <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
          koszulMatBuggy, koszulMat, koszulOp, sl2CommTensor, v]
  have hMap : (Int.castRingHom F).mapMatrix (koszulMatBuggy (sl2CommTensor ℤ)) =
      koszulMatBuggy (sl2CommTensor F) := by
    ext p q
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [RingHom.mapMatrix_apply, koszulMatBuggy, koszulMat, koszulOp, sl2CommTensor]
  have hCast := congrArg (Int.castRingHom F) hZ
  rw [RingHom.map_det, hMap] at hCast
  simpa using hCast

/-- Combined `[YeLim16-E5]` Koszul sign witness over any commutative ring `F` with `(2 : F) ≠ 0`:
the buggy `+X₀` matrix has zero determinant on both `so3Tensor` and `sl2CommTensor`, while the
repaired Koszul matrix has invertible determinants `-2` and `+2`. -/
theorem yeLim16_e5_koszul_sign_witness {F : Type*} [CommRing F] (h2 : (2 : F) ≠ 0) :
    (koszulMatBuggy (so3Tensor F)).det = 0 ∧
    (koszulMat (so3Tensor F)).det = -2 ∧
    (koszulMat (so3Tensor F)).det ≠ 0 ∧
    (koszulMatBuggy (sl2CommTensor F)).det = 0 ∧
    (koszulMat (sl2CommTensor F)).det = 2 ∧
    (koszulMat (sl2CommTensor F)).det ≠ 0 :=
  ⟨yeLim16_e5_so3_buggy_det_zero F, koszulMat_det_so3Tensor F,
   by rw [koszulMat_det_so3Tensor]; exact neg_ne_zero.mpr h2,
   yeLim16_e5_comm2_buggy_det_zero F, koszulMat_det_sl2CommTensor F,
   by rw [koszulMat_det_sl2CommTensor]; exact h2⟩

/-- **Corollary 16.1 (`2 × 2` Commutator Bilinear Rank Bounds):**
Over every field `F` with `(2 : F) ≠ 0`, `5 ≤ bilinearRank (commTensor2 F) ∧ bilinearRank (commTensor2 F) ≤ 6`. -/
theorem cor16_1_commTensor2_rank_bounds {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    5 ≤ bilinearRank (commTensor2 F) ∧ bilinearRank (commTensor2 F) ≤ 6 := by
  rw [bilinearRank_commTensor2_eq_sl2]
  constructor
  · apply koszulMat_det_ne_zero_lower_bound
    rw [koszulMat_det_sl2CommTensor]
    exact h2
  · rw [bilinearRank_le_iff]
    let L : Fin 6 → Fin 3 → F :=
      ![![0, 1, 0], ![0, 0, -1], ![1, 0, 0], ![0, -1, 0], ![0, 0, 1], ![-1, 0, 0]]
    let M : Fin 6 → Fin 3 → F :=
      ![![0, 0, 1], ![0, 1, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 1]]
    let R : Fin 6 → Fin 3 → F :=
      ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1]]
    refine ⟨⟨L, M, R, fun i j k => ?_⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [sl2CommTensor, L, M, R, Fin.sum_univ_six]

/-! ## Section 3: Simultaneous `2 × 2` Matrix Products (`§17` & `[YeLim16-E3]`) -/

/-- Reordering modes `(i, j, k) ↦ (k, j, i)` preserves `bilinearRank`. -/
theorem bilinearRank_modeSwap13 {F : Type*} [CommSemiring F] {a b c : Nat}
    (T : Tensor3 F a b c) :
    bilinearRank (fun k j i => T i j k) = bilinearRank T := by
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    obtain ⟨D⟩ := hasBilinearDecomp_bilinearRank T
    refine ⟨⟨D.right, D.mid, D.left, fun k j i => ?_⟩⟩
    rw [D.decomp i j k]
    refine Finset.sum_congr rfl fun t _ => by ring
  · rw [bilinearRank_le_iff]
    obtain ⟨D⟩ := hasBilinearDecomp_bilinearRank (fun k j i => T i j k)
    refine ⟨⟨D.right, D.mid, D.left, fun i j k => ?_⟩⟩
    rw [D.decomp k j i]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Output-slice linear independence lower bound (`Proposition 3.2` on mode `3`):
if the `c` output-entry matrices `fun k i j => T i j k` are linearly independent over `F`, then
`c ≤ bilinearRank T`. -/
theorem rank_ge_of_output_linearIndependent {F : Type*} [Field F] {a b c : Nat}
    (T : Tensor3 F a b c) (hLI : LinearIndependent F (fun k i j => T i j k)) :
    c ≤ bilinearRank T := by
  rw [← bilinearRank_modeSwap13 T]
  exact prop3_2_rank_ge_of_linearIndependent (fun k i j => T i j k) hLI

/-- Row-flip operation `B^f` on `2 × 2` matrices (`§17`, Eq. (25)): switches rows `0` and `1`. -/
def matFlipRow2 {F : Type*} (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![B 1 0, B 1 1; B 0 0, B 0 1]

/-- Structure tensor `simulMatMulFTensor F : Tensor3 F 4 4 8` for the simultaneous `2 × 2`
product `(A, B) ↦ (A * B, A * matFlipRow2 B)`. -/
def simulMatMulFTensor (F : Type*) [CommSemiring F] : Tensor3 F 4 4 8 :=
  fun idxA idxB idxC =>
    let pA := unflat2 idxA
    let pB := unflat2 idxB
    if hc : idxC.val < 4 then
      let pC := unflat2 ⟨idxC.val, hc⟩
      if pC.1 = pA.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 then 1 else 0
    else
      let h8 := idxC.isLt
      let pC := unflat2 ⟨idxC.val - 4, by omega⟩
      if pC.1 = pA.1 ∧ (1 - pA.2.val) = pB.1.val ∧ pB.2 = pC.2 then 1 else 0

/-- Evaluating `simulMatMulFTensor F` on `(flattenMat A, flattenMat B)` yields `flattenMat (A * B)`
in slots `0..3` and `flattenMat (A * matFlipRow2 B)` in slots `4..7`. -/
theorem evalBilinear_simulMatMulFTensor {F : Type*} [CommSemiring F]
    (A B : Matrix (Fin 2) (Fin 2) F) (idxC : Fin 8) :
    evalBilinear (simulMatMulFTensor F) (flattenMat A) (flattenMat B) idxC =
      if hc : idxC.val < 4 then flattenMat (A * B) ⟨idxC.val, hc⟩
      else flattenMat (A * matFlipRow2 B) ⟨idxC.val - 4, by have := idxC.isLt; omega⟩ := by
  rw [flattenMat_fin2 A, flattenMat_fin2 B, flattenMat_fin2 (A * B),
    flattenMat_fin2 (A * matFlipRow2 B)]
  fin_cases idxC <;>
    simp [evalBilinear, simulMatMulFTensor, unflat2, matFlipRow2, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]

-- Cayley multiplication table for the dihedral group `D_4 = ⟨x, y | x^4 = y^2 = 1, yxy = x^{-1}⟩`
-- indexed as `0:1, 1:x, 2:x^2, 3:x^3, 4:y, 5:xy, 6:x^2 y, 7:x^3 y`.
private def d4MulIdx (i j : Fin 8) : Fin 8 :=
  let rx := i.val % 4
  let sy := i.val / 4
  let tx := j.val % 4
  let uy := j.val / 4
  let rot := if sy = 0 then (rx + tx) % 4 else (rx + (4 - tx)) % 4
  let flip := (sy + uy) % 2
  have hRot : rot < 4 := by dsimp [rot]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hFlip : flip < 2 := Nat.mod_lt _ (by omega)
  ⟨4 * flip + rot, by omega⟩

/-- Structure tensor `d4AlgTensor F` of the `8`-dimensional dihedral group algebra `F[D_4]` over
any commutative semiring `F` (with `0:1, 1:x, 2:x², 3:x³, 4:y, 5:xy, 6:x²y, 7:x³y`). -/
def d4AlgTensor (F : Type*) [Zero F] [One F] : Tensor3 F 8 8 8 :=
  fun i j k => if d4MulIdx i j = k then 1 else 0

-- Associativity of the explicit `d4MulIdx` multiplication table on `Fin 8`.
private theorem d4MulIdx_assoc (a b c : Fin 8) :
    d4MulIdx (d4MulIdx a b) c = d4MulIdx a (d4MulIdx b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- **Proposition 17.1 (`D₄` Realization of `(AB, AB^f)`):**
Explicit `BilinRealization` embedding `simulMatMulFTensor F` into `d4AlgTensor F` via
`A ↦ a x² + b y + c x²y + d 1` and `B ↦ e x³ + f x²y + g x³y + h 1` over any commutative semiring. -/
def prop17_1_d4_realizes_simulF (F : Type*) [CommSemiring F] :
    BilinRealization (simulMatMulFTensor F) (d4AlgTensor F) :=
  -- `flattenMat A = ![a, b, c, d]` maps to `(d, 0, a, 0, b, 0, c, 0)` on `(1, x, x^2, x^3, y, xy, x^2y, x^3y)`
  let embLeft : Matrix (Fin 8) (Fin 4) F :=
    !![0, 0, 0, 1;
       0, 0, 0, 0;
       1, 0, 0, 0;
       0, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 0]
  -- `flattenMat B = ![e, f, g, h]` maps to `(h, 0, 0, e, 0, 0, f, g)`
  let embMid : Matrix (Fin 8) (Fin 4) F :=
    !![0, 0, 0, 1;
       0, 0, 0, 0;
       0, 0, 0, 0;
       1, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0]
  -- Projection picks `(x, y, x^3 y, 1) = (1, 4, 7, 0)` for `AB` and `(xy, x^2, x^3, x^2 y)` for `AB^f`.
  let proj : Matrix (Fin 8) (Fin 8) F :=
    !![0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1;
       1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0]
  BilinRealization.ofEval (simulMatMulFTensor F) (d4AlgTensor F) embLeft embMid proj fun x y => by
    have hL : embLeft.mulVec x = ![x 3, 0, x 0, 0, x 1, 0, x 2, 0] := by
      funext i; fin_cases i <;> simp [embLeft, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hM : embMid.mulVec y = ![y 3, 0, 0, y 0, 0, 0, y 1, y 2] := by
      funext i; fin_cases i <;> simp [embMid, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hL, hM]
    funext k
    fin_cases k <;>
      simp [evalBilinear, simulMatMulFTensor, d4AlgTensor, d4MulIdx, proj,
        Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four, unflat2] <;> ring

-- Explicit `F[D_4]` block-diagonal Wedderburn isomorphism (`F^4 × M_2(F)`) realizing
-- `simulMatMulFTensor F` into `pointwiseAlgTensor F 8` whenever `(2 : F) ≠ 0`, because
-- `ρ₅(A_hat)` is diagonal.
private def simulF_pointwise_realization {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    BilinRealization (simulMatMulFTensor F) (pointwiseAlgTensor F 8) :=
  let h8 : (8 : F) ≠ 0 := by
    have hEq : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  let s : F := (8 : F)⁻¹
  -- 8 pointwise evaluations: ρ₁..ρ₄ and the 4 diagonal-times-matrix products of ρ₅
  let embLeft : Matrix (Fin 8) (Fin 4) F :=
    !![ 1,  1,  1,  1;
        1, -1, -1,  1;
        1,  1,  1,  1;
        1, -1, -1,  1;
       -1,  1, -1,  1;
       -1,  1, -1,  1;
       -1, -1,  1,  1;
       -1, -1,  1,  1]
  let embMid : Matrix (Fin 8) (Fin 4) F :=
    !![ 1,  1,  1,  1;
        1, -1, -1,  1;
       -1,  1, -1,  1;
       -1, -1,  1,  1;
        0, -1,  0,  1;
        1,  0, -1,  0;
       -1,  0, -1,  0;
        0,  1,  0,  1]
  let proj : Matrix (Fin 8) (Fin 8) F :=
    s • !![ 1,  1, -1, -1,  0, -2,  2,  0;
            1, -1,  1, -1,  2,  0,  0, -2;
            1, -1, -1,  1,  0, -2, -2,  0;
            1,  1,  1,  1,  2,  0,  0,  2;
            1, -1, -1,  1,  0,  2,  2,  0;
            1,  1,  1,  1, -2,  0,  0, -2;
            1,  1, -1, -1,  0,  2, -2,  0;
            1, -1,  1, -1, -2,  0,  0,  2]
  BilinRealization.ofEval (simulMatMulFTensor F) (pointwiseAlgTensor F 8) embLeft embMid proj
    fun x y => by
      let lx := embLeft.mulVec x
      let my := embMid.mulVec y
      have hL0 : lx 0 = x 0 + x 1 + x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]
      have hL1 : lx 1 = x 0 - x 1 - x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hL2 : lx 2 = x 0 + x 1 + x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]
      have hL3 : lx 3 = x 0 - x 1 - x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hL4 : lx 4 = -x 0 + x 1 - x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hL5 : lx 5 = -x 0 + x 1 - x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hL6 : lx 6 = -x 0 - x 1 + x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hL7 : lx 7 = -x 0 - x 1 + x 2 + x 3 := by
        simp [lx, embLeft, dotProduct, Fin.sum_univ_four]; ring
      have hM0 : my 0 = y 0 + y 1 + y 2 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]
      have hM1 : my 1 = y 0 - y 1 - y 2 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]; ring
      have hM2 : my 2 = -y 0 + y 1 - y 2 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]; ring
      have hM3 : my 3 = -y 0 - y 1 + y 2 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]; ring
      have hM4 : my 4 = -y 1 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]
      have hM5 : my 5 = y 0 - y 2 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]; ring
      have hM6 : my 6 = -y 0 - y 2 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]; ring
      have hM7 : my 7 = y 1 + y 3 := by
        simp [my, embMid, dotProduct, Fin.sum_univ_four]
      have hEv : evalBilinear (pointwiseAlgTensor F 8) (embLeft.mulVec x) (embMid.mulVec y) =
          ![lx 0 * my 0, lx 1 * my 1, lx 2 * my 2, lx 3 * my 3,
            lx 4 * my 4, lx 5 * my 5, lx 6 * my 6, lx 7 * my 7] := by
        funext t
        fin_cases t <;> simp [evalBilinear, pointwiseAlgTensor, lx, my, Fin.sum_univ_eight]
      rw [hEv]
      funext k
      fin_cases k <;>
        simp [Matrix.mulVec, dotProduct, proj, Fin.sum_univ_eight, s,
          hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7,
          hM0, hM1, hM2, hM3, hM4, hM5, hM6, hM7,
          evalBilinear, simulMatMulFTensor, Fin.sum_univ_four, unflat2] <;>
        field_simp [h8] <;> ring

/-- **Proposition 17.1 Bilinear Rank Upper Bound:** Over every field `F` with `(2 : F) ≠ 0`,
`bilinearRank (simulMatMulFTensor F) ≤ 8` (inline via the explicit `D₄` Wedderburn block
diagonalization, without external black-box Wedderburn theorems). -/
theorem prop17_1_simulMatMulF_rank_le {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    bilinearRank (simulMatMulFTensor F) ≤ 8 :=
  (thm5_2_generalized_cohn_umans (simulF_pointwise_realization h2)).trans
    (le_of_eq (bilinearRank_pointwiseAlgTensor (F := F) 8))

/-- Linear independence of the `8` output slices of `simulMatMulFTensor F` over every field `F`
(proving `8 ≤ bilinearRank (simulMatMulFTensor F)` without border rank). -/
theorem simulMatMulF_output_linearIndependent (F : Type*) [Field F] :
    LinearIndependent F (fun (k : Fin 8) (i j : Fin 4) => simulMatMulFTensor F i j k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  fin_cases k
  · have h := congrFun (congrFun hg 0) 0
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 1
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 0
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 1
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 2
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 3
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 2
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 3
    simpa [Fin.sum_univ_eight, simulMatMulFTensor, unflat2] using h

/-- **Proposition 17.3 (Exact Simultaneous `(AB, AB^f)` Rank, Repairing `dim 4 -> 8` Typo):**
Over every field `F` with `(2 : F) ≠ 0` (e.g., `ℚ` or `ZMod 3`),
`bilinearRank (simulMatMulFTensor F) = 8` and the output-slice span dimension is `8 ≠ 4`. -/
theorem prop17_3_simulMatMulF_rank_eq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    bilinearRank (simulMatMulFTensor F) = 8 ∧
    Module.finrank F (Submodule.span F
      (Set.range (fun (k : Fin 8) (i j : Fin 4) => simulMatMulFTensor F i j k))) = 8 := by
  have hLI := simulMatMulF_output_linearIndependent F
  have hRank : bilinearRank (simulMatMulFTensor F) = 8 :=
    le_antisymm (prop17_1_simulMatMulF_rank_le h2)
      (rank_ge_of_output_linearIndependent _ hLI)
  have hDim : Module.finrank F (Submodule.span F
      (Set.range (fun (k : Fin 8) (i j : Fin 4) => simulMatMulFTensor F i j k))) = 8 := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  exact ⟨hRank, hDim⟩

/-- Multi-column simultaneous product tensor `simulMatMulFMultiTensor F n` for `A : 2×2` and
`B : 2×(2n)` (`Corollary 17.4`), aggregating `n` adjacent `2 × 2` column-pair blocks `(AB_r, AB_r^f)`. -/
def simulMatMulFMultiTensor (F : Type*) [CommSemiring F] (n : Nat) :
    Tensor3 F 4 (4 * n) (8 * n) :=
  fun idxA idxB idxC =>
    let rB : Nat := idxB.val / 4
    let rC : Nat := idxC.val / 8
    if hEq : rB = rC then
      simulMatMulFTensor F idxA ⟨idxB.val % 4, Nat.mod_lt _ (by omega)⟩
        ⟨idxC.val % 8, Nat.mod_lt _ (by omega)⟩
    else 0

/-- **Corollary 17.4 (Multi-Column `(AB, AB^f)` Complexity):**
For any `n : ℕ` and any field `F` with `(2 : F) ≠ 0`,
`bilinearRank (simulMatMulFMultiTensor F n) ≤ 8 * n` (via `SumBilinRealization` across `n` copies). -/
theorem cor17_4_simulMatMulF_multi_rank_le {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (n : Nat) :
    bilinearRank (simulMatMulFMultiTensor F n) ≤ 8 * n := by
  let dims : Fin n → Nat × Nat × Nat := fun _ => (4, 4, 8)
  let T' : ∀ r : Fin n, Tensor3 F (dims r).1 (dims r).2.1 (dims r).2.2 :=
    fun _ => simulMatMulFTensor F
  let embLeft : Fin n → Matrix (Fin 4) (Fin 4) F := fun _ => 1
  let embMid : Fin n → Matrix (Fin 4) (Fin (4 * n)) F := fun r j' j =>
    if j.val / 4 = r.val ∧ j.val % 4 = j'.val then 1 else 0
  let proj : Fin n → Matrix (Fin (8 * n)) (Fin 8) F := fun r k k' =>
    if k.val / 8 = r.val ∧ k.val % 8 = k'.val then 1 else 0
  let R : SumBilinRealization dims (simulMatMulFMultiTensor F n) T' :=
    { embLeft := embLeft
      embMid := embMid
      proj := proj
      eval_sum := fun x y => by
        funext k
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, evalBilinear, T', dims,
          embLeft, embMid, proj, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hk8 : k.val / 8 < n := Nat.div_lt_of_lt_mul (by have := k.isLt; omega)
        let r₀ : Fin n := ⟨k.val / 8, hk8⟩
        rw [Finset.sum_eq_single r₀]
        · have hPrj : ∀ v : Fin 8 → F,
              (∑ x' : Fin 8, if k.val / 8 = r₀.val ∧ k.val % 8 = x'.val then v x' else 0) =
              v ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ := by
            intro v
            rw [Finset.sum_eq_single ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩]
            · simp [r₀]
            · intro x' _ hne
              have hne' : k.val % 8 ≠ x'.val := fun h => hne (Fin.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hPrj]
          have hMid : ∀ j' : Fin 4,
              (∑ j : Fin (4 * n), if j.val / 4 = r₀.val ∧ j.val % 4 = j'.val then y j else 0) =
              y ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ := by
            intro j'
            let j₀ : Fin (4 * n) :=
              ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩
            rw [Finset.sum_eq_single j₀]
            · have hd : j₀.val / 4 = r₀.val := by dsimp [j₀]; omega
              have hm : j₀.val % 4 = j'.val := by dsimp [j₀]; have := j'.isLt; omega
              simp only [hd, hm, and_self, ↓reduceIte]
              rfl
            · intro j _ hne
              have hne' : ¬ (j.val / 4 = r₀.val ∧ j.val % 4 = j'.val) := by
                rintro ⟨hd, hm⟩
                apply hne
                apply Fin.ext
                dsimp [j₀]
                have := Nat.div_add_mod j.val 4
                omega
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hMid]
          symm
          calc
            ∑ i : Fin 4, ∑ j : Fin (4 * n),
                simulMatMulFMultiTensor F n i j k * x i * y j
                = ∑ i : Fin 4, ∑ r : Fin n, ∑ j' : Fin 4,
                    simulMatMulFMultiTensor F n i
                      ⟨4 * r.val + j'.val, by have := r.isLt; have := j'.isLt; omega⟩ k *
                      x i * y ⟨4 * r.val + j'.val, by have := r.isLt; have := j'.isLt; omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  let eB : Fin (4 * n) ≃ Fin n × Fin 4 :=
                    { toFun := fun j =>
                        (⟨j.val / 4, Nat.div_lt_of_lt_mul (by have := j.isLt; omega)⟩,
                         ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩)
                      invFun := fun p =>
                        ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
                      left_inv := fun j => Fin.ext (by dsimp; omega)
                      right_inv := fun p => Prod.ext
                        (Fin.ext (by dsimp; have := p.2.isLt; omega))
                        (Fin.ext (by dsimp; have := p.2.isLt; omega)) }
                  calc
                    ∑ j : Fin (4 * n), simulMatMulFMultiTensor F n i j k * x i * y j
                        = ∑ p : Fin n × Fin 4, simulMatMulFMultiTensor F n i
                            ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ k *
                            x i * y ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ :=
                          Fintype.sum_equiv eB _ _ fun j => by
                            congr 2
                            · congr 1; exact Fin.ext (by dsimp [eB]; omega)
                            · exact Fin.ext (by dsimp [eB]; omega)
                    _ = _ := Fintype.sum_prod_type _
            _ = ∑ i : Fin 4, ∑ j' : Fin 4,
                    simulMatMulFTensor F i j' ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ *
                      x i * y ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single r₀]
                  · refine Finset.sum_congr rfl fun j' _ => ?_
                    have heq : (4 * r₀.val + j'.val) / 4 = k.val / 8 := by
                      have := j'.isLt; dsimp [r₀]; omega
                    have hMod4 : (⟨(4 * r₀.val + j'.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
                        j' := Fin.ext (by have := j'.isLt; dsimp; omega)
                    have hTerm : simulMatMulFMultiTensor F n i
                        ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ k =
                        simulMatMulFTensor F i j' ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ := by
                      unfold simulMatMulFMultiTensor
                      dsimp only
                      split_ifs
                      rw [hMod4]
                    rw [hTerm]
                  · intro r _ hne
                    refine Finset.sum_eq_zero fun j' _ => ?_
                    dsimp [simulMatMulFMultiTensor]
                    have := j'.isLt
                    have hne' : ¬ ((4 * r.val + j'.val) / 4 = k.val / 8) := by
                      intro h; apply hne; exact Fin.ext (by dsimp [r₀]; omega)
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => by ring
        · intro r _ hne
          refine Finset.sum_eq_zero fun x' _ => ?_
          have hne' : ¬ (k.val / 8 = r.val ∧ k.val % 8 = x'.val) := by
            rintro ⟨h, _⟩
            exact hne (Fin.ext (by dsimp [r₀]; exact h.symm))
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h }
  calc
    bilinearRank (simulMatMulFMultiTensor F n)
        ≤ ∑ _r : Fin n, bilinearRank (simulMatMulFTensor F) := sumBilinRealization_rank_le R
    _ ≤ ∑ _r : Fin n, 8 := Finset.sum_le_sum fun _ _ => prop17_1_simulMatMulF_rank_le h2
    _ = 8 * n := by simp [Nat.mul_comm]

/-- Combined row-flip and top-row swap `B^g` on `2 × 2` matrices (`§17`, Eq. (28)):
`!![B 1 1, B 1 0; B 0 0, B 0 1]`. -/
def matFlipRowSwapTop2 {F : Type*} (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![B 1 1, B 1 0; B 0 0, B 0 1]

/-- Structure tensor `simulMatMulGTensor F : Tensor3 F 4 4 8` for the simultaneous `2 × 2`
product `(A, B) ↦ (A * B, A * matFlipRowSwapTop2 B)`. -/
def simulMatMulGTensor (F : Type*) [CommSemiring F] : Tensor3 F 4 4 8 :=
  fun idxA idxB idxC =>
    let pA := unflat2 idxA
    let pB := unflat2 idxB
    if hc : idxC.val < 4 then
      let pC := unflat2 ⟨idxC.val, hc⟩
      if pC.1 = pA.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 then 1 else 0
    else
      let h8 := idxC.isLt
      let pC := unflat2 ⟨idxC.val - 4, by omega⟩
      let targetB0 : Nat := 1 - pA.2.val
      let targetB1 : Nat := if pA.2.val = 0 then 1 - pC.2.val else pC.2.val
      if pC.1 = pA.1 ∧ targetB0 = pB.1.val ∧ targetB1 = pB.2.val then 1 else 0

/-- Evaluating `simulMatMulGTensor F` on `(flattenMat A, flattenMat B)` yields `flattenMat (A * B)`
in slots `0..3` and `flattenMat (A * matFlipRowSwapTop2 B)` in slots `4..7`. -/
theorem evalBilinear_simulMatMulGTensor {F : Type*} [CommSemiring F]
    (A B : Matrix (Fin 2) (Fin 2) F) (idxC : Fin 8) :
    evalBilinear (simulMatMulGTensor F) (flattenMat A) (flattenMat B) idxC =
      if hc : idxC.val < 4 then flattenMat (A * B) ⟨idxC.val, hc⟩
      else flattenMat (A * matFlipRowSwapTop2 B) ⟨idxC.val - 4, by have := idxC.isLt; omega⟩ := by
  rw [flattenMat_fin2 A, flattenMat_fin2 B, flattenMat_fin2 (A * B),
    flattenMat_fin2 (A * matFlipRowSwapTop2 B)]
  fin_cases idxC <;>
    simp [evalBilinear, simulMatMulGTensor, unflat2, matFlipRowSwapTop2, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]

-- Helper matrices for `prop17_5_polyMod8_realizes_simulG` (`x ↦ a x³ + c x² + b x + d`, `y ↦ g x⁶ + e x⁴ + h x² + f`).
private def z8EmbLeft (F : Type*) [Zero F] [One F] : Matrix (Fin 8) (Fin 4) F :=
  !![0, 0, 0, 1;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

private def z8EmbMid (F : Type*) [Zero F] [One F] : Matrix (Fin 8) (Fin 4) F :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 0]

private def z8Proj (F : Type*) [Zero F] [One F] : Matrix (Fin 8) (Fin 8) F :=
  !![0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0]

/-- **Proposition 17.5 (`F[x]/(x⁸ - 1)` Realization of `(AB, AB^g)`):**
Explicit `BilinRealization` of `simulMatMulGTensor F` into `polyModBinomTensor F 8 1` via
`(a x³ + c x² + b x + d)(g x⁶ + e x⁴ + h x² + f) mod (x⁸ - 1)`, mapping all `8` coordinates
`u₀..u₇` onto `(AB, AB^g)` (including `u₀ = cg + df`). -/
def prop17_5_polyMod8_realizes_simulG (F : Type*) [CommSemiring F] :
    BilinRealization (simulMatMulGTensor F) (polyModBinomTensor F 8 1) :=
  BilinRealization.ofEval (simulMatMulGTensor F) (polyModBinomTensor F 8 1)
    (z8EmbLeft F) (z8EmbMid F) (z8Proj F) fun x y => by
      have hL : (z8EmbLeft F).mulVec x = ![x 3, x 1, x 2, x 0, 0, 0, 0, 0] := by
        funext i; fin_cases i <;> simp [z8EmbLeft, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hM : (z8EmbMid F).mulVec y = ![y 1, 0, y 3, 0, y 0, 0, y 2, 0] := by
        funext i; fin_cases i <;> simp [z8EmbMid, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hL, hM]
      funext k
      fin_cases k <;>
        simp [evalBilinear, polyModBinomTensor, simulMatMulGTensor, z8Proj,
          Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four, unflat2] <;>
        ring

/-- **Erratum `[YeLim16-E3]` `Prop. 17.5` Missing `u₀` Term Witness:**
The constant term `u₀` of `(a x³ + c x² + b x + d)(g x⁶ + e x⁴ + h x² + f) mod (x⁸ - 1)` is
`c * g + d * f` (`(AB^g)_{1,1}`). A projection summing only `i = 1..7` misses `u₀` (e.g., `-2` on
`A = !![0, 0; 1, 1]`, `B = !![0, -1; -1, 0]` when `(2 : F) ≠ 0`). -/
theorem yeLim16_e3_prop17_5_u0_missing_witness {F : Type*} [CommRing F] (h2 : (2 : F) ≠ 0) :
    let R := prop17_5_polyMod8_realizes_simulG F
    let A : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 1]
    let B : Matrix (Fin 2) (Fin 2) F := !![0, -1; -1, 0]
    let prod : Fin 8 → F := evalBilinear (polyModBinomTensor F 8 1)
      (R.embLeft.mulVec (flattenMat A)) (R.embMid.mulVec (flattenMat B))
    prod 0 = -2 ∧
    (R.proj.mulVec prod) ⟨7, by omega⟩ = -2 ∧
    (∑ i : Fin 8, if i.val = 0 then (0 : F) else R.proj ⟨7, by omega⟩ i * prod i) = 0 ∧
    -2 ≠ (0 : F) := by
  let A : Matrix (Fin 2) (Fin 2) F := !![0, 0; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) F := !![0, -1; -1, 0]
  have hL : (z8EmbLeft F).mulVec (flattenMat A) = ![1, 0, 1, 0, 0, 0, 0, 0] := by
    rw [flattenMat_fin2 A]
    funext i
    fin_cases i <;>
      simp [z8EmbLeft, A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hM : (z8EmbMid F).mulVec (flattenMat B) = ![-1, 0, 0, 0, 0, 0, -1, 0] := by
    rw [flattenMat_fin2 B]
    funext i
    fin_cases i <;>
      simp [z8EmbMid, B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hProd0 : evalBilinear (polyModBinomTensor F 8 1)
      ((z8EmbLeft F).mulVec (flattenMat A)) ((z8EmbMid F).mulVec (flattenMat B)) 0 = -2 := by
    rw [hL, hM]
    simp [evalBilinear, polyModBinomTensor, Fin.sum_univ_eight]
    ring
  have hProj7 : ∀ v : Fin 8 → F, (z8Proj F).mulVec v ⟨7, by omega⟩ = v 0 := by
    intro v
    simp [z8Proj, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  have hSumZero : ∀ v : Fin 8 → F,
      (∑ i : Fin 8, if i.val = 0 then (0 : F) else (z8Proj F) ⟨7, by omega⟩ i * v i) = 0 := by
    intro v
    simp [z8Proj, Fin.sum_univ_eight]
  dsimp only [prop17_5_polyMod8_realizes_simulG, BilinRealization.ofEval]
  refine ⟨hProd0, ?_, hSumZero _, neg_ne_zero.mpr h2⟩
  rw [hProj7]
  exact hProd0

/-- Linear independence of the `8` output slices of `simulMatMulGTensor F` over every field `F`. -/
theorem simulMatMulG_output_linearIndependent (F : Type*) [Field F] :
    LinearIndependent F (fun (k : Fin 8) (i j : Fin 4) => simulMatMulGTensor F i j k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  fin_cases k
  · have h := congrFun (congrFun hg 0) 0
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 1
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 0
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 1
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 3
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 0) 2
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 3
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h
  · have h := congrFun (congrFun hg 2) 2
    simpa [Fin.sum_univ_eight, simulMatMulGTensor, unflat2] using h

/-- **Proposition 17.6 (Exact Simultaneous `(AB, AB^g)` Rank via `F[x]/(x⁸ - 1)`):**
Over every field `F` with `(8 : F) ≠ 0` and primitive `8`-th root of unity `ω` (e.g. `ZMod 17`
with `ω = 2`), `bilinearRank (simulMatMulGTensor F) = 8`. -/
theorem prop17_6_simulMatMulG_rank_eq {F : Type*} [Field F] {ω : F}
    (hω8 : ω ^ 8 = 1) (hωp : ∀ k : ℕ, 0 < k → k < 8 → ω ^ k ≠ 1) (h80 : ((8 : Nat) : F) ≠ 0) :
    bilinearRank (simulMatMulGTensor F) = 8 := by
  apply le_antisymm
  · exact (thm5_2_generalized_cohn_umans (prop17_5_polyMod8_realizes_simulG F)).trans
      (le_of_eq (bilinearRank_polyModXSubOne (by omega) hω8 hωp h80))
  · exact rank_ge_of_output_linearIndependent _ (simulMatMulG_output_linearIndependent F)

/-- Multi-column simultaneous product tensor `simulMatMulGMultiTensor F n` for `A : 2×2` and
`B : 2×(2n)` (`Corollary 17.7`), transforming all `n` column pairs `(2k, 2k+1)` by `B^g`. -/
def simulMatMulGMultiTensor (F : Type*) [CommSemiring F] (n : Nat) :
    Tensor3 F 4 (4 * n) (8 * n) :=
  fun idxA idxB idxC =>
    let rB : Nat := idxB.val / 4
    let rC : Nat := idxC.val / 8
    if hEq : rB = rC then
      simulMatMulGTensor F idxA ⟨idxB.val % 4, Nat.mod_lt _ (by omega)⟩
        ⟨idxC.val % 8, Nat.mod_lt _ (by omega)⟩
    else 0

/-- **Repaired Corollary 17.7 (Multi-Column `(AB, AB^g)` Complexity in `8n` Mults):**
For any `n : ℕ` and any field `F` with `(8 : F) ≠ 0` and primitive `8`-th root of unity `ω`,
`bilinearRank (simulMatMulGMultiTensor F n) ≤ 8 * n` (using all `n` column-pair swaps). -/
theorem cor17_7_simulMatMulG_multi_rank_le {F : Type*} [Field F] {ω : F}
    (hω8 : ω ^ 8 = 1) (hωp : ∀ k : ℕ, 0 < k → k < 8 → ω ^ k ≠ 1) (h80 : ((8 : Nat) : F) ≠ 0)
    (n : Nat) :
    bilinearRank (simulMatMulGMultiTensor F n) ≤ 8 * n := by
  let dims : Fin n → Nat × Nat × Nat := fun _ => (4, 4, 8)
  let T' : ∀ r : Fin n, Tensor3 F (dims r).1 (dims r).2.1 (dims r).2.2 :=
    fun _ => simulMatMulGTensor F
  let embLeft : Fin n → Matrix (Fin 4) (Fin 4) F := fun _ => 1
  let embMid : Fin n → Matrix (Fin 4) (Fin (4 * n)) F := fun r j' j =>
    if j.val / 4 = r.val ∧ j.val % 4 = j'.val then 1 else 0
  let proj : Fin n → Matrix (Fin (8 * n)) (Fin 8) F := fun r k k' =>
    if k.val / 8 = r.val ∧ k.val % 8 = k'.val then 1 else 0
  let R : SumBilinRealization dims (simulMatMulGMultiTensor F n) T' :=
    { embLeft := embLeft
      embMid := embMid
      proj := proj
      eval_sum := fun x y => by
        funext k
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, evalBilinear, T', dims,
          embLeft, embMid, proj, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hk8 : k.val / 8 < n := Nat.div_lt_of_lt_mul (by have := k.isLt; omega)
        let r₀ : Fin n := ⟨k.val / 8, hk8⟩
        rw [Finset.sum_eq_single r₀]
        · have hPrj : ∀ v : Fin 8 → F,
              (∑ x' : Fin 8, if k.val / 8 = r₀.val ∧ k.val % 8 = x'.val then v x' else 0) =
              v ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ := by
            intro v
            rw [Finset.sum_eq_single ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩]
            · simp [r₀]
            · intro x' _ hne
              have hne' : k.val % 8 ≠ x'.val := fun h => hne (Fin.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hPrj]
          have hMid : ∀ j' : Fin 4,
              (∑ j : Fin (4 * n), if j.val / 4 = r₀.val ∧ j.val % 4 = j'.val then y j else 0) =
              y ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ := by
            intro j'
            let j₀ : Fin (4 * n) :=
              ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩
            rw [Finset.sum_eq_single j₀]
            · have hd : j₀.val / 4 = r₀.val := by dsimp [j₀]; omega
              have hm : j₀.val % 4 = j'.val := by dsimp [j₀]; have := j'.isLt; omega
              simp only [hd, hm, and_self, ↓reduceIte]
              rfl
            · intro j _ hne
              have hne' : ¬ (j.val / 4 = r₀.val ∧ j.val % 4 = j'.val) := by
                rintro ⟨hd, hm⟩
                apply hne
                apply Fin.ext
                dsimp [j₀]
                have := Nat.div_add_mod j.val 4
                omega
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hMid]
          symm
          calc
            ∑ i : Fin 4, ∑ j : Fin (4 * n),
                simulMatMulGMultiTensor F n i j k * x i * y j
                = ∑ i : Fin 4, ∑ r : Fin n, ∑ j' : Fin 4,
                    simulMatMulGMultiTensor F n i
                      ⟨4 * r.val + j'.val, by have := r.isLt; have := j'.isLt; omega⟩ k *
                      x i * y ⟨4 * r.val + j'.val, by have := r.isLt; have := j'.isLt; omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  let eB : Fin (4 * n) ≃ Fin n × Fin 4 :=
                    { toFun := fun j =>
                        (⟨j.val / 4, Nat.div_lt_of_lt_mul (by have := j.isLt; omega)⟩,
                         ⟨j.val % 4, Nat.mod_lt _ (by omega)⟩)
                      invFun := fun p =>
                        ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
                      left_inv := fun j => Fin.ext (by dsimp; omega)
                      right_inv := fun p => Prod.ext
                        (Fin.ext (by dsimp; have := p.2.isLt; omega))
                        (Fin.ext (by dsimp; have := p.2.isLt; omega)) }
                  calc
                    ∑ j : Fin (4 * n), simulMatMulGMultiTensor F n i j k * x i * y j
                        = ∑ p : Fin n × Fin 4, simulMatMulGMultiTensor F n i
                            ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ k *
                            x i * y ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩ :=
                          Fintype.sum_equiv eB _ _ fun j => by
                            congr 2
                            · congr 1; exact Fin.ext (by dsimp [eB]; omega)
                            · exact Fin.ext (by dsimp [eB]; omega)
                    _ = _ := Fintype.sum_prod_type _
            _ = ∑ i : Fin 4, ∑ j' : Fin 4,
                    simulMatMulGTensor F i j' ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ *
                      x i * y ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single r₀]
                  · refine Finset.sum_congr rfl fun j' _ => ?_
                    have heq : (4 * r₀.val + j'.val) / 4 = k.val / 8 := by
                      have := j'.isLt; dsimp [r₀]; omega
                    have hMod4 : (⟨(4 * r₀.val + j'.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
                        j' := Fin.ext (by have := j'.isLt; dsimp; omega)
                    have hTerm : simulMatMulGMultiTensor F n i
                        ⟨4 * r₀.val + j'.val, by have := r₀.isLt; have := j'.isLt; omega⟩ k =
                        simulMatMulGTensor F i j' ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ := by
                      unfold simulMatMulGMultiTensor
                      dsimp only
                      split_ifs
                      rw [hMod4]
                    rw [hTerm]
                  · intro r _ hne
                    refine Finset.sum_eq_zero fun j' _ => ?_
                    dsimp [simulMatMulGMultiTensor]
                    have := j'.isLt
                    have hne' : ¬ ((4 * r.val + j'.val) / 4 = k.val / 8) := by
                      intro h; apply hne; exact Fin.ext (by dsimp [r₀]; omega)
                    simp [hne']
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => by ring
        · intro r _ hne
          refine Finset.sum_eq_zero fun x' _ => ?_
          have hne' : ¬ (k.val / 8 = r.val ∧ k.val % 8 = x'.val) := by
            rintro ⟨h, _⟩
            exact hne (Fin.ext (by dsimp [r₀]; exact h.symm))
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h }
  calc
    bilinearRank (simulMatMulGMultiTensor F n)
        ≤ ∑ _r : Fin n, bilinearRank (simulMatMulGTensor F) := sumBilinRealization_rank_le R
    _ ≤ ∑ _r : Fin n, 8 :=
          Finset.sum_le_sum fun _ _ => le_of_eq (prop17_6_simulMatMulG_rank_eq hω8 hωp h80)
    _ = 8 * n := by simp [Nat.mul_comm]

/-- **Erratum `[YeLim16-E3]` `Corollary 17.7` `⌊n/2⌋` vs. `n` Swap Witness:**
In a `2 × (2n)` matrix (`n ≥ 1`), swapping only the first `n / 2` column pairs omits column pair
`n / 2 < n`: for `n = 1`, `1 / 2 = 0 < 1` leaves all `2` columns unswapped; for `n = 3`,
`3 / 2 = 1 < 3` leaves pairs `1` and `2` unswapped. -/
theorem yeLim16_e3_cor17_7_floor_half_refuted (n : Nat) (hn : 1 ≤ n) :
    n / 2 < n ∧ (1 : Nat) / 2 = 0 ∧ (3 : Nat) / 2 = 1 :=
  ⟨Nat.div_lt_self hn (by omega), rfl, rfl⟩

/-! ## Section 4: Cross-Domain Bridges (`IQS18` & `BinaryMachine` `Type 0` Clocked) -/

-- Explicit mode-permutation equivalence relating `subspaceMatVecTensor (skew3Tuple F)` to `so3Tensor F`.
private def skew3RealizesSo3 (F : Type*) [CommRing F] :
    BilinRealization (so3Tensor F) (subspaceMatVecTensor (skew3Tuple F)) :=
  let embLeft : Matrix (Fin 3) (Fin 3) F := !![0, 0, -1; 0, 1, 0; -1, 0, 0]
  let embMid : Matrix (Fin 3) (Fin 3) F := 1
  let proj : Matrix (Fin 3) (Fin 3) F := 1
  BilinRealization.ofEval (so3Tensor F) (subspaceMatVecTensor (skew3Tuple F))
    embLeft embMid proj fun x y => by
      funext k
      fin_cases k <;>
        simp [evalBilinear, so3Tensor, subspaceMatVecTensor, skew3Tuple, embLeft, embMid, proj,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private def so3RealizesSkew3 (F : Type*) [CommRing F] :
    BilinRealization (subspaceMatVecTensor (skew3Tuple F)) (so3Tensor F) :=
  let embLeft : Matrix (Fin 3) (Fin 3) F := !![0, 0, -1; 0, 1, 0; -1, 0, 0]
  let embMid : Matrix (Fin 3) (Fin 3) F := 1
  let proj : Matrix (Fin 3) (Fin 3) F := 1
  BilinRealization.ofEval (subspaceMatVecTensor (skew3Tuple F)) (so3Tensor F)
    embLeft embMid proj fun x y => by
      funext k
      fin_cases k <;>
        simp [evalBilinear, so3Tensor, subspaceMatVecTensor, skew3Tuple, embLeft, embMid, proj,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **`IQS18` × `YeLim16` Bridge:**
Over any field `F` with `(2 : F) ≠ 0`, the matrix–vector bilinear rank of `skew3Tuple F` equals
`bilinearRank (so3Tensor F)`, hence satisfies `5 ≤ bilinearRank ≤ 6` (strictly exceeding its
matrix-space rank `ncRank = 3`), and over `ZMod 3` coexists simultaneously with `commRank ≤ 2`
and full `ncRank = 3`. -/
theorem iqs18_skew3_yelim16_bridge :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      bilinearRank (subspaceMatVecTensor (skew3Tuple F)) = bilinearRank (so3Tensor F) ∧
      5 ≤ bilinearRank (subspaceMatVecTensor (skew3Tuple F)) ∧
      bilinearRank (subspaceMatVecTensor (skew3Tuple F)) ≤ 6) ∧
    (¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧
      BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
      IsFullNCRankFR (skew3Tuple (ZMod 3)) ∧
      5 ≤ bilinearRank (subspaceMatVecTensor (skew3Tuple (ZMod 3))) ∧
      bilinearRank (subspaceMatVecTensor (skew3Tuple (ZMod 3))) ≤ 6) := by
  have hGen : ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      bilinearRank (subspaceMatVecTensor (skew3Tuple F)) = bilinearRank (so3Tensor F) ∧
      5 ≤ bilinearRank (subspaceMatVecTensor (skew3Tuple F)) ∧
      bilinearRank (subspaceMatVecTensor (skew3Tuple F)) ≤ 6 := by
    intro F _ h2
    have hEq : bilinearRank (subspaceMatVecTensor (skew3Tuple F)) =
        bilinearRank (so3Tensor F) :=
      le_antisymm
        (thm5_2_generalized_cohn_umans (so3RealizesSkew3 F))
        (thm5_2_generalized_cohn_umans (skew3RealizesSo3 F))
    refine ⟨hEq, ?_, ?_⟩
    · rw [hEq]; exact so3Tensor_rank_ge_five h2
    · rw [hEq]; exact so3Tensor_rank_le_six F
  have hZ3 := (witness_poschar_commRank_lt_ncRank_f2_f3).2
  have hZ3Ranks := hGen (ZMod 3) (by decide)
  exact ⟨hGen, hZ3.1, hZ3.2.1, hZ3.2.2, hZ3Ranks.2.1, hZ3Ranks.2.2⟩

/-- **Concrete `ZMod 3` & `ZMod 17` Simultaneous Product Rank Package (`§17`):**
Over `ZMod 3` (`2 ≠ 0`), `(AB, AB^f)` has exact bilinear rank `8`; over `ZMod 17` (`ω = 2`,
`8 ≠ 0`), `(AB, AB^g)` has exact bilinear rank `8`. -/
theorem simultaneous_products_finite_field_witnesses [Fact (Nat.Prime 17)] :
    bilinearRank (simulMatMulFTensor (ZMod 3)) = 8 ∧
    bilinearRank (simulMatMulGTensor (ZMod 17)) = 8 := by
  have hF := (prop17_3_simulMatMulF_rank_eq (F := ZMod 3) (by decide)).1
  have hG := prop17_6_simulMatMulG_rank_eq (F := ZMod 17) (ω := 2)
    (by decide +revert) (fun k hk1 hk2 => by interval_cases k <;> decide +revert) (by decide +revert)
  exact ⟨hF, hG⟩

/-- **`Type 0` Clocked `BinaryMachine` × `YeLim16` Bridge (`evaluate_actual_transitions`):**
Any clocked `BinaryMachine.evaluate` acceptance witnesses a genuine `Turing.TM0` step-execution
trajectory within `fuel` steps alongside the exact bilinear rank equalities for `matVecTensor`,
`commTensor2`, `simulMatMulFTensor (ZMod 3)`, and `simulMatMulGTensor (ZMod 17)`. -/
theorem binaryMachine_yelim16_clocked_bridge [Fact (Nat.Prime 17)]
    (p : PNP.BinaryMachine.Program) (input : PNP.BinaryMachine.Word)
    (fuel : ℕ) {b : Bool}
    (hEval : PNP.BinaryMachine.evaluate p input fuel = some b) :
    (∃ t ≤ fuel, ∃ final,
      PNP.ClockedSearch.Executes (Turing.TM0.step (PNP.BinaryMachine.machine p))
        (Turing.TM0.init (List.map some input)) t final ∧
      Turing.TM0.step (PNP.BinaryMachine.machine p) final = none ∧
      final.Tape.head = some b) ∧
    (bilinearRank (simulMatMulFTensor (ZMod 3)) = 8 ∧
      bilinearRank (simulMatMulGTensor (ZMod 17)) = 8 ∧
      5 ≤ bilinearRank (commTensor2 (ZMod 3)) ∧
      bilinearRank (commTensor2 (ZMod 3)) ≤ 6) := by
  refine ⟨PNP.BinaryMachine.evaluate_actual_transitions p input fuel hEval, ?_⟩
  have hSim := simultaneous_products_finite_field_witnesses
  have hComm := cor16_1_commTensor2_rank_bounds (F := ZMod 3) (by decide)
  exact ⟨hSim.1, hSim.2, hComm.1, hComm.2⟩

end PNP.YeLim16SimultaneousProductsTheorem
