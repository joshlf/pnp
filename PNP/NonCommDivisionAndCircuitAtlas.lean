/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HrubesWigdersonMatrixInvFormulaLB
import PNP.RazShpilkaDeterministicNCPIT
import PNP.NonCommutativeFormulaIPSAndEFSim
import PNP.AlgebraicChasmAndVPBarrierAtlas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Non-Commutative Division Circuits, Rational Identity Testing, and Algebraic Hierarchy Atlas

This module completes the non-commutative division circuit and rational identity testing
synthesis (Hrubeš–Wigderson *ITCS* 2014 / *Theory of Computing* 11(14):357–393, 2015,
`doi:10.4086/toc.2015.v011a014`; Strassen *Numer. Math.* 1973; Raz–Shpilka *Comput. Complex.* 2005):

1. **Rational Identity Testing (RIT) ↔ Linear Matrix Pencil Singularity (`Section 1`)**:
   - Constructs the `(m + 1) × (m + 1)` bordered pencil `augPencil L r₀ c₀` for any linear
     pencil `L : LinearPencil R n m` (`L_0 + ∑ x_i L_i`).
   - Proves via Schur complement shear equivalence that whenever `L(M)` is invertible over
     `Matrix (Fin d) (Fin d) F`, the `(r₀, c₀)` entry `val = (L(M)⁻¹)_{r₀, c₀}` satisfies:
     * `IsUnit (augPencil L r₀ c₀).evalFlat M ↔ IsUnit val` (`val.det ≠ 0`);
     * `((augPencil L r₀ c₀).evalFlat M).rank = m * d + val.rank`;
     * `val = 0 ↔ ((augPencil L r₀ c₀).evalFlat M).rank ≤ m * d` (for `d = 1`, `det = 0`).
   - Combines `linearPencilDegreeSliceABP` with `razShpilkaZeroTest` to yield a deterministic
     polynomial-time PIT test (`rit_trunc_iff_razShpilka_all_slices`) for bounded-degree
     expansions of `NCDivFormula` around any defined scalar base point.
2. **Commutative Strassen (1973) Division Elimination & `[x₀, x₁]⁻¹` Contrast (`Section 2`)**:
   - Formalizes commutative division circuits `CommDivCircuit F n` and formal power-series
     evaluation modulo degree `> d` at the origin (`CommDivCircuit.EvalModDeg`).
   - Constructs the division-free compiler `strassenElimDiv` emitting `IdealProofSystem.AlgCircuit F n`
     of size `O(C.gates.length * (d + 1)^2)` computing the exact global polynomial `P : MvPolynomial`
     (`totalDegree ≤ d`) across all `x : Fin n → F` whenever `C` is defined at `0`.
   - Proves the sharp non-commutative contrast `commutator_inv_undefined_scalar_defined_matrix`:
     `(x₀ x₁ - x₁ x₀)⁻¹` is undefined at *every* commutative scalar point `x : Fin 2 → F` (`d = 1`),
     yet defined and invertible on explicit `2 × 2` matrices `![E₁₂, E₂₁]`.
3. **Grand Atlas Synthesis (`Section 3`)**:
   - Combines `NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit`, Higman linearization, bounded
     inversion-height matrix inverse, exact `(I_n - Y)⁻¹_{0,0}` Hankel rank `n`, RIT ↔ pencil
     singularity, Strassen vs. non-commutative division, `NonCommutativeFormulaIPSAndEFSim`, and
     `AlgebraicChasmAndVPBarrierAtlas` in `hrubes_wigderson_noncomm_division_grand_atlas`.
-/

namespace PNP.NonCommDivisionAndCircuitAtlas

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP
open PNP.NonCommDivisionCircuitsCore
open PNP.HigmanLinearizationAndMatrixInvUB
open PNP.HrubesWigdersonMatrixInvFormulaLB
open PNP.RazShpilkaDeterministicNCPIT

/-! ## Section 1: RIT ↔ Linear Matrix Pencil Singularity & Deterministic Bounded-Degree PIT -/

/-- Reindex a block matrix on `Fin m ⊕ Fin 1` into `Matrix (Fin (m + 1)) (Fin (m + 1)) S`. -/
def blockToFinSucc {S : Type*} {m : Nat}
    (A : Matrix (Fin m) (Fin m) S) (B : Matrix (Fin m) (Fin 1) S)
    (C : Matrix (Fin 1) (Fin m) S) (D : Matrix (Fin 1) (Fin 1) S) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) S :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

private lemma isUnit_reindex_iff {S : Type*} [Ring S] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix α α S) :
    IsUnit (Matrix.reindex e e M) ↔ IsUnit M := by
  have hmul : ∀ A B : Matrix α α S,
      Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := fun A B => by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun k => A (e.symm i) k * B k (e.symm j)).symm
  have hmul_symm : ∀ A B : Matrix β β S,
      Matrix.reindex e.symm e.symm (A * B) =
        Matrix.reindex e.symm e.symm A * Matrix.reindex e.symm e.symm B := fun A B => by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
  constructor
  · rintro ⟨u, hu⟩
    have huv : Matrix.reindex e e M * u.inv = 1 := hu ▸ u.val_inv
    have hvu : u.inv * Matrix.reindex e e M = 1 := hu ▸ u.inv_val
    refine ⟨⟨M, Matrix.reindex e.symm e.symm u.inv, ?_, ?_⟩, rfl⟩
    · have h := congrArg (Matrix.reindex e.symm e.symm) huv
      rw [hmul_symm] at h
      simpa using h
    · have h := congrArg (Matrix.reindex e.symm e.symm) hvu
      rw [hmul_symm] at h
      simpa using h
  · rintro ⟨u, hu⟩
    have huv : M * u.inv = 1 := hu ▸ u.val_inv
    have hvu : u.inv * M = 1 := hu ▸ u.inv_val
    refine ⟨⟨Matrix.reindex e e M, Matrix.reindex e e u.inv, ?_, ?_⟩, rfl⟩
    · have h := congrArg (Matrix.reindex e e) huv
      rw [hmul] at h
      simpa using h
    · have h := congrArg (Matrix.reindex e e) hvu
      rw [hmul] at h
      simpa using h

private lemma rank_reindex_eq {F : Type*} [Field F] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix α α F) :
    (Matrix.reindex e e M).rank = M.rank := by
  apply le_antisymm
  · change (M.submatrix e.symm e.symm).rank ≤ M.rank
    exact rank_submatrix_le M e.symm e.symm
  · have hback : M = (Matrix.reindex e e M).submatrix e e := by
      ext i j; simp [Matrix.reindex_apply]
    conv_lhs => rw [hback]
    exact rank_submatrix_le (Matrix.reindex e e M) e e

private lemma rank_mul_left_unit {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {U M : Matrix α α F} (hU : IsUnit U) : (U * M).rank = M.rank := by
  rcases hU with ⟨u, hu⟩
  have hL : u.inv * U = 1 := hu ▸ u.inv_val
  apply le_antisymm (Matrix.rank_mul_le_right U M)
  calc
    M.rank = (u.inv * (U * M)).rank := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
    _ ≤ (U * M).rank := Matrix.rank_mul_le_right u.inv (U * M)

private lemma rank_mul_right_unit {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {M V : Matrix α α F} (hV : IsUnit V) : (M * V).rank = M.rank := by
  rcases hV with ⟨v, hv⟩
  have hR : V * v.inv = 1 := hv ▸ v.val_inv
  apply le_antisymm (Matrix.rank_mul_le_left M V)
  calc
    M.rank = ((M * V) * v.inv).rank := by rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    _ ≤ (M * V).rank := Matrix.rank_mul_le_left (M * V) v.inv

private lemma rank_neg_eq {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α F) : (-M).rank = M.rank := by
  have hneg : -M = (-1 : Matrix α α F) * M := by simp
  have hU : IsUnit (-1 : Matrix α α F) := ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
  rw [hneg, rank_mul_left_unit hU]

private lemma rank_fromBlocks_one_zero_zero {F : Type*} [Field F] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (D : Matrix β β F) :
    (Matrix.fromBlocks (1 : Matrix α α F) 0 0 D).rank = Fintype.card α + D.rank := by
  let M : Matrix (α ⊕ β) (α ⊕ β) F := Matrix.fromBlocks (1 : Matrix α α F) 0 0 D
  let e : (α ⊕ β → F) ≃ₗ[F] ((α → F) × (β → F)) :=
    LinearEquiv.sumArrowLequivProdArrow α β F F
  have hconj : e.toLinearMap.comp (M.mulVecLin.comp e.symm.toLinearMap) =
      LinearMap.prodMap LinearMap.id D.mulVecLin := by
    refine LinearMap.ext fun p => ?_
    rcases p with ⟨u, v⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.prodMap_apply, LinearMap.id_apply, e]
      change M.mulVec (Sum.elim u v) (Sum.inl x) = u x
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.prodMap_apply, e]
      change M.mulVec (Sum.elim u v) (Sum.inr x) = D.mulVec v x
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  let P₁ : Submodule F (α → F) := LinearMap.range (LinearMap.id : (α → F) →ₗ[F] (α → F))
  let P₂ : Submodule F (β → F) := LinearMap.range D.mulVecLin
  let prodEq : ↥(P₁.prod P₂) ≃ₗ[F] (↥P₁ × ↥P₂) :=
    { toFun := fun v => (⟨v.1.1, (Submodule.mem_prod.mp v.2).1⟩,
        ⟨v.1.2, (Submodule.mem_prod.mp v.2).2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨(v.1.1, v.2.1), Submodule.mem_prod.mpr ⟨v.1.2, v.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hr1 : LinearMap.range (e.toLinearMap.comp (M.mulVecLin.comp e.symm.toLinearMap)) =
      (LinearMap.range M.mulVecLin).map e.toLinearMap := by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hr2 : LinearMap.range (e.toLinearMap.comp (M.mulVecLin.comp e.symm.toLinearMap)) =
      P₁.prod P₂ := by
    rw [hconj, LinearMap.range_prodMap]
  have hrange : LinearMap.range M.mulVecLin ≃ₗ[F] (↥P₁ × ↥P₂) :=
    (e.submoduleMap (LinearMap.range M.mulVecLin)).trans
      ((LinearEquiv.ofEq _ _ (hr1.symm.trans hr2)).trans prodEq)
  have hfin : Module.finrank F (LinearMap.range M.mulVecLin) =
      Module.finrank F P₁ + Module.finrank F P₂ := by
    rw [hrange.finrank_eq, Module.finrank_prod]
  have hid : Module.finrank F P₁ = Fintype.card α := by
    have heq : P₁ = ⊤ := LinearMap.range_id
    rw [(LinearEquiv.ofEq P₁ ⊤ heq).finrank_eq, finrank_top, Module.finrank_fintype_fun_eq_card]
  simpa [Matrix.rank, P₂, hid] using hfin

/-- Bordered `(m + 1) × (m + 1)` linear matrix pencil `[[L(x), e_{c₀}], [e_{r₀}^T, 0]]` whose
singularity tests whether `(L(x)⁻¹)_{r₀, c₀}` vanishes or is non-invertible. -/
def augPencil {R : Type*} [CommRing R] {n m : Nat} (L : LinearPencil R n m)
    (r₀ c₀ : Fin m) : LinearPencil R n (m + 1) where
  constPart := blockToFinSucc L.constPart
    (Matrix.of fun i _ => if i = c₀ then 1 else 0)
    (Matrix.of fun _ j => if j = r₀ then 1 else 0) 0
  varPart k := blockToFinSucc (L.varPart k) 0 0 0

private lemma augPencil_evalAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    (L : LinearPencil R n m) (r₀ c₀ : Fin m) (x : Fin n → S) :
    (augPencil L r₀ c₀).evalAlg x =
      blockToFinSucc (L.evalAlg x)
        (Matrix.of fun i _ => if i = c₀ then (1 : S) else 0)
        (Matrix.of fun _ j => if j = r₀ then (1 : S) else 0) 0 := by
  ext r c
  rcases finSumFinEquiv.surjective r with ⟨r', rfl⟩
  rcases finSumFinEquiv.surjective c with ⟨c', rfl⟩
  simp only [LinearPencil.evalAlg, augPencil, blockToFinSucc, Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases r' with
  | inl ri =>
    cases c' with
    | inl ci =>
      simp only [Matrix.fromBlocks_apply₁₁]
      rfl
    | inr cj =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.zero_apply, map_zero]
      by_cases h : ri = c₀ <;> simp [h]
  | inr ri =>
    cases c' with
    | inl ci =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply, map_zero]
      by_cases h : ci = r₀ <;> simp [h]
    | inr cj =>
      simp

private lemma schurComplement_aug_eq {S : Type*} [Ring S] {m : Nat}
    (AInv : Matrix (Fin m) (Fin m) S) (r₀ c₀ : Fin m) :
    schurComplement AInv
        (Matrix.of fun i (_ : Fin 1) => if i = c₀ then (1 : S) else 0)
        (Matrix.of fun (_ : Fin 1) j => if j = r₀ then (1 : S) else 0) 0 =
      Matrix.of fun (_ _ : Fin 1) => -(AInv r₀ c₀) := by
  ext _ _
  simp only [schurComplement, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply,
    Matrix.of_apply]
  congr 1
  rw [Finset.sum_eq_single c₀]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro j _ hj; simp [hj]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma isUnit_fromBlocks_diag {S : Type*} [Ring S] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A AInv : Matrix α α S} (hR : A * AInv = 1) (hL : AInv * A = 1) (D : Matrix β β S) :
    IsUnit (Matrix.fromBlocks A (0 : Matrix α β S) (0 : Matrix β α S) D) ↔ IsUnit D := by
  constructor
  · rintro ⟨u, hu⟩
    have huR : Matrix.fromBlocks A 0 0 D * u.inv = 1 := hu ▸ u.val_inv
    have huL : u.inv * Matrix.fromBlocks A 0 0 D = 1 := hu ▸ u.inv_val
    refine ⟨⟨D, fun i j => u.inv (Sum.inr i) (Sum.inr j), ?_, ?_⟩, rfl⟩
    · ext i j
      change (∑ k : β, D i k * u.inv (Sum.inr k) (Sum.inr j)) = (1 : Matrix β β S) i j
      have h := congrFun₂ huR (Sum.inr i) (Sum.inr j)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply] using h
    · ext i j
      change (∑ k : β, u.inv (Sum.inr i) (Sum.inr k) * D k j) = (1 : Matrix β β S) i j
      have h := congrFun₂ huL (Sum.inr i) (Sum.inr j)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply] using h
  · rintro ⟨d, hd⟩
    have hdR : D * d.inv = 1 := hd ▸ d.val_inv
    have hdL : d.inv * D = 1 := hd ▸ d.inv_val
    refine ⟨⟨Matrix.fromBlocks A 0 0 D, Matrix.fromBlocks AInv 0 0 d.inv, ?_, ?_⟩, rfl⟩
    · rw [Matrix.fromBlocks_multiply, hR, hdR]
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]
    · rw [Matrix.fromBlocks_multiply, hL, hdL]
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]

private lemma isUnit_fin1_of_neg_iff {S : Type*} [Ring S] (a : S) :
    IsUnit (Matrix.of fun (_ _ : Fin 1) => -a) ↔ IsUnit a := by
  constructor
  · rintro ⟨u, hu⟩
    have hR' : (Matrix.of fun (_ _ : Fin 1) => -a) * u.inv = 1 := hu ▸ u.val_inv
    have hL' : u.inv * (Matrix.of fun (_ _ : Fin 1) => -a) = 1 := hu ▸ u.inv_val
    have hcR := congrFun₂ hR' 0 0
    have hcL := congrFun₂ hL' 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, neg_mul] at hcR hcL
    refine ⟨⟨a, -(u.inv 0 0), ?_, ?_⟩, rfl⟩
    · simpa [mul_neg, neg_mul] using hcR
    · simpa [neg_mul] using hcL
  · rintro ⟨x, hx⟩
    have hR' : a * x.inv = 1 := hx ▸ x.val_inv
    have hL' : x.inv * a = 1 := hx ▸ x.inv_val
    refine ⟨⟨Matrix.of fun (_ _ : Fin 1) => -a, Matrix.of fun (_ _ : Fin 1) => -x.inv, ?_, ?_⟩,
      rfl⟩
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        neg_mul_neg]
      exact hR'
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        neg_mul_neg]
      exact hL'

/-- **Algebraic RIT ↔ Bordered Pencil Invertibility (`augPencil_isUnit_iff`):**
Whenever `L.evalAlg x` is invertible with two-sided inverse `LInv`, the bordered `(m + 1) × (m + 1)`
pencil `(augPencil L r₀ c₀).evalAlg x` is two-sided invertible in `Matrix (Fin (m + 1)) _ S`
if and only if the entry `LInv r₀ c₀` is two-sided invertible in `S`. -/
theorem augPencil_isUnit_iff {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    (L : LinearPencil R n m) (r₀ c₀ : Fin m) (x : Fin n → S)
    (LInv : Matrix (Fin m) (Fin m) S)
    (hR : L.evalAlg x * LInv = 1) (hL : LInv * L.evalAlg x = 1) :
    IsUnit ((augPencil L r₀ c₀).evalAlg x) ↔ IsUnit (LInv r₀ c₀) := by
  let B : Matrix (Fin m) (Fin 1) S := Matrix.of fun i _ => if i = c₀ then 1 else 0
  let C : Matrix (Fin 1) (Fin m) S := Matrix.of fun _ j => if j = r₀ then 1 else 0
  let M : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) S := Matrix.fromBlocks (L.evalAlg x) B C 0
  let U : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) S := shearLeft LInv C
  let V : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) S := shearRight LInv B
  have hshear := fromBlocks_shear_equiv B C (0 : Matrix (Fin 1) (Fin 1) S) hR hL
  rw [augPencil_evalAlg]
  change IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv M) ↔ _
  rw [isUnit_reindex_iff]
  have hU : IsUnit U :=
    ⟨⟨U, shearLeft (-LInv) C, (shearLeft_mul_inv LInv C).1, (shearLeft_mul_inv LInv C).2⟩, rfl⟩
  have hV : IsUnit V :=
    ⟨⟨V, shearRight (-LInv) B, (shearRight_mul_inv LInv B).1, (shearRight_mul_inv LInv B).2⟩, rfl⟩
  rcases hU with ⟨u, hu⟩
  rcases hV with ⟨v, hv⟩
  have hM_diag : IsUnit M ↔ IsUnit (Matrix.fromBlocks (L.evalAlg x) 0 0
      (schurComplement LInv B C 0)) := by
    rw [← hshear]
    change IsUnit M ↔ IsUnit (U * M * V)
    rw [← hu, ← hv, Units.isUnit_mul_units, Units.isUnit_units_mul]
  rw [hM_diag, isUnit_fromBlocks_diag hR hL, schurComplement_aug_eq]
  exact isUnit_fin1_of_neg_iff (LInv r₀ c₀)

private def flatBlockEquiv (m d : Nat) : Fin (m * d) ⊕ Fin d ≃ Fin ((m + 1) * d) where
  toFun
    | Sum.inl p =>
      let q := finProdFinEquiv.symm p
      finProdFinEquiv (finSumFinEquiv (Sum.inl q.1), q.2)
    | Sum.inr a =>
      finProdFinEquiv (finSumFinEquiv (Sum.inr 0), a)
  invFun p :=
    let q := finProdFinEquiv.symm p
    match finSumFinEquiv.symm q.1 with
    | Sum.inl i => Sum.inl (finProdFinEquiv (i, q.2))
    | Sum.inr _ => Sum.inr q.2
  left_inv x := by
    cases x with
    | inl p =>
      dsimp only
      simp only [Equiv.symm_apply_apply]
      congr 1
      exact finProdFinEquiv.apply_symm_apply p
    | inr a =>
      dsimp only
      simp
  right_inv p := by
    dsimp only
    rcases finProdFinEquiv.surjective p with ⟨⟨k, a⟩, rfl⟩
    simp only [Equiv.symm_apply_apply]
    rcases finSumFinEquiv.surjective k with ⟨k', rfl⟩
    cases k' with
    | inl i => simp
    | inr j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simp

private lemma flatBlockEquiv_inl (m d : Nat) (i : Fin m) (a : Fin d) :
    flatBlockEquiv m d (Sum.inl (finProdFinEquiv (i, a))) =
      finProdFinEquiv (finSumFinEquiv (Sum.inl i), a) :=
  congrArg (fun p : Fin m × Fin d => finProdFinEquiv (finSumFinEquiv (Sum.inl p.1), p.2))
    (finProdFinEquiv.symm_apply_apply (i, a))

private lemma flatBlockEquiv_inr (m d : Nat) (a : Fin d) :
    flatBlockEquiv m d (Sum.inr a) = finProdFinEquiv (finSumFinEquiv (Sum.inr 0), a) := rfl

private lemma evalFlat_entry {F : Type*} [Field F] {n m d : Nat}
    (L : LinearPencil F n m) (M : Fin n → Matrix (Fin d) (Fin d) F)
    (i j : Fin m) (a b : Fin d) :
    L.evalFlat M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = (L.evalAlg M i j) a b := by
  change (Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q => (L.evalAlg M p.1 q.1) p.2 q.2))
    (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = (L.evalAlg M i j) a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]

/-- **Rank Formula for Flattened Bordered Matrix Pencil (`augPencil_evalFlat_rank_eq`):**
Whenever `L.evalAlg M` is invertible over `Matrix (Fin d) (Fin d) F` with inverse `LInv`,
the flattened `(m + 1) d × (m + 1) d` matrix pencil evaluation `(augPencil L r₀ c₀).evalFlat M`
has exact rank `m * d + (LInv r₀ c₀).rank`. -/
theorem augPencil_evalFlat_rank_eq {F : Type*} [Field F] {n m d : Nat}
    (L : LinearPencil F n m) (r₀ c₀ : Fin m) (M : Fin n → Matrix (Fin d) (Fin d) F)
    (LInv : Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) F))
    (hR : L.evalAlg M * LInv = 1) (hL : LInv * L.evalAlg M = 1) :
    ((augPencil L r₀ c₀).evalFlat M).rank = m * d + (LInv r₀ c₀).rank := by
  let Bflat : Matrix (Fin (m * d)) (Fin d) F :=
    Matrix.of fun p b =>
      if (finProdFinEquiv.symm p).1 = c₀ ∧ (finProdFinEquiv.symm p).2 = b then 1 else 0
  let Cflat : Matrix (Fin d) (Fin (m * d)) F :=
    Matrix.of fun a q =>
      if (finProdFinEquiv.symm q).1 = r₀ ∧ a = (finProdFinEquiv.symm q).2 then 1 else 0
  let LInvFlat : Matrix (Fin (m * d)) (Fin (m * d)) F :=
    LinearPencil.flattenMatrixAlgEquiv F m d LInv
  have hLInvFlat_entry : ∀ i j a b,
      LInvFlat (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = LInv i j a b := fun i j a b => by
    change (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.of fun p q => LInv p.1 q.1 p.2 q.2))
      (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = LInv i j a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  have hflatR : L.evalFlat M * LInvFlat = 1 := by
    dsimp only [LinearPencil.evalFlat, LInvFlat]
    rw [← map_mul, hR, map_one]
  have hflatL : LInvFlat * L.evalFlat M = 1 := by
    dsimp only [LinearPencil.evalFlat, LInvFlat]
    rw [← map_mul, hL, map_one]
  have hre : Matrix.reindex (flatBlockEquiv m d).symm (flatBlockEquiv m d).symm
      ((augPencil L r₀ c₀).evalFlat M) =
      Matrix.fromBlocks (L.evalFlat M) Bflat Cflat 0 := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases x with
    | inl p =>
      rcases finProdFinEquiv.surjective p with ⟨⟨i, a⟩, rfl⟩
      cases y with
      | inl q =>
        rcases finProdFinEquiv.surjective q with ⟨⟨j, b⟩, rfl⟩
        rw [flatBlockEquiv_inl, flatBlockEquiv_inl, evalFlat_entry, augPencil_evalAlg]
        simp [blockToFinSucc, evalFlat_entry]
      | inr b =>
        rw [flatBlockEquiv_inl, flatBlockEquiv_inr, evalFlat_entry, augPencil_evalAlg]
        simp only [blockToFinSucc, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Bflat]
        by_cases hi : i = c₀ <;> by_cases hab : a = b <;> simp [hi, hab, Matrix.one_apply]
    | inr a =>
      cases y with
      | inl q =>
        rcases finProdFinEquiv.surjective q with ⟨⟨j, b⟩, rfl⟩
        rw [flatBlockEquiv_inr, flatBlockEquiv_inl, evalFlat_entry, augPencil_evalAlg]
        simp only [blockToFinSucc, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Cflat]
        by_cases hj : j = r₀ <;> by_cases hab : a = b <;> simp [hj, hab, Matrix.one_apply]
      | inr b =>
        rw [flatBlockEquiv_inr, flatBlockEquiv_inr, evalFlat_entry, augPencil_evalAlg]
        simp [blockToFinSucc]
  have hrank_re : ((augPencil L r₀ c₀).evalFlat M).rank =
      (Matrix.fromBlocks (L.evalFlat M) Bflat Cflat 0).rank := by
    rw [← hre, rank_reindex_eq]
  have hshear := fromBlocks_shear_equiv Bflat Cflat (0 : Matrix (Fin d) (Fin d) F) hflatR hflatL
  have hschur : schurComplement LInvFlat Bflat Cflat 0 = -(LInv r₀ c₀) := by
    ext a b
    simp only [schurComplement, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.neg_apply,
      Matrix.mul_apply]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single b]
      · simp only [Bflat, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single a]
          · simp only [Cflat, Matrix.of_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
              one_mul, mul_one, hLInvFlat_entry]
          · intro p _ hp
            simp only [Cflat, Matrix.of_apply, Equiv.symm_apply_apply, hp.symm, and_false,
              ↓reduceIte, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro i _ hi
          refine Finset.sum_eq_zero fun p _ => by
            simp only [Cflat, Matrix.of_apply, Equiv.symm_apply_apply, hi, false_and,
              ↓reduceIte, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro q _ hq
        simp only [Bflat, Matrix.of_apply, Equiv.symm_apply_apply, hq, and_false,
          ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro j _ hj
      refine Finset.sum_eq_zero fun q _ => by
        simp only [Bflat, Matrix.of_apply, Equiv.symm_apply_apply, hj, false_and,
          ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hU : IsUnit (shearLeft LInvFlat Cflat) :=
    ⟨⟨_, shearLeft (-LInvFlat) Cflat, (shearLeft_mul_inv LInvFlat Cflat).1,
      (shearLeft_mul_inv LInvFlat Cflat).2⟩, rfl⟩
  have hV : IsUnit (shearRight LInvFlat Bflat) :=
    ⟨⟨_, shearRight (-LInvFlat) Bflat, (shearRight_mul_inv LInvFlat Bflat).1,
      (shearRight_mul_inv LInvFlat Bflat).2⟩, rfl⟩
  have hLInvBlk : IsUnit (Matrix.fromBlocks LInvFlat (0 : Matrix (Fin (m * d)) (Fin d) F)
      (0 : Matrix (Fin d) (Fin (m * d)) F) (1 : Matrix (Fin d) (Fin d) F)) := by
    refine ⟨⟨Matrix.fromBlocks LInvFlat 0 0 1, Matrix.fromBlocks (L.evalFlat M) 0 0 1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.fromBlocks_multiply, hflatL]
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]
    · rw [Matrix.fromBlocks_multiply, hflatR]
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]
  have hprod_id :
      Matrix.fromBlocks LInvFlat (0 : Matrix (Fin (m * d)) (Fin d) F) 0 1 *
        (shearLeft LInvFlat Cflat * Matrix.fromBlocks (L.evalFlat M) Bflat Cflat 0 *
          shearRight LInvFlat Bflat) =
      Matrix.fromBlocks (1 : Matrix (Fin (m * d)) (Fin (m * d)) F) 0 0 (-(LInv r₀ c₀)) := by
    rw [hshear, hschur, Matrix.fromBlocks_multiply, hflatL]
    simp
  rw [hrank_re, ← rank_mul_left_unit hU, ← rank_mul_right_unit hV,
    ← rank_mul_left_unit hLInvBlk, hprod_id, rank_fromBlocks_one_zero_zero,
    Fintype.card_fin, rank_neg_eq]

private lemma matrix_eq_zero_iff_rank_eq_zero {F : Type*} [Field F] {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix α α F) : A = 0 ↔ A.rank = 0 := by
  constructor
  · rintro rfl; simp
  · intro hr
    by_contra hne
    have hex : ∃ i j : α, A i j ≠ 0 := by
      by_contra hall
      apply hne
      ext i j
      by_contra hij
      exact hall ⟨i, j, hij⟩
    obtain ⟨i, j, hij⟩ := hex
    have hv : A.mulVecLin (Pi.single j 1) ≠ 0 := by
      intro h0
      have hi := congrFun h0 i
      simp [Matrix.mulVec_single, hij] at hi
    have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
    have hne : LinearMap.range A.mulVecLin ≠ ⊥ := by
      intro hbot
      have h0 : A.mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot F, ← hbot]
        exact hmem
      exact hv h0
    have hpos : 0 < A.rank := by
      change 0 < Module.finrank F (LinearMap.range A.mulVecLin)
      exact Nat.pos_of_ne_zero fun hz => hne (Submodule.finrank_eq_zero.mp hz)
    omega

/-- **RIT Zero Test ↔ Augmented Linear Pencil Rank Drop (`rit_matrix_zero_iff_augPencil_rank_le`):**
For any `φ : NCDivFormula F n` defined at `d × d` matrices `M : Fin n → Matrix (Fin d) (Fin d) F`
(`φ.evalMatrix? M = some A`), let `L := higmanPencil φ` (`m := higmanDim φ ≤ 2 * φ.size`).
Then:
1. `IsUnit A ↔ IsUnit ((augPencil L r₀ c₀).evalFlat M)` (`((augPencil L r₀ c₀).evalFlat M).det ≠ 0`);
2. `A = 0 ↔ ((augPencil L r₀ c₀).evalFlat M).rank ≤ m * d`. -/
theorem rit_matrix_zero_iff_augPencil_rank_le {F : Type*} [Field F] [DecidableEq F]
    {n d : Nat} (φ : NCDivFormula F n) (M : Fin n → Matrix (Fin d) (Fin d) F)
    (A : Matrix (Fin d) (Fin d) F) (hφ : NCDivFormula.evalMatrix? φ M = some A) :
    let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
    let aug := augPencil (higmanPencil φ) (firstFin hm) (lastFin hm)
    (IsUnit A ↔ IsUnit (aug.evalFlat M)) ∧
    (A.det ≠ 0 ↔ (aug.evalFlat M).det ≠ 0) ∧
    (A = 0 ↔ (aug.evalFlat M).rank ≤ higmanDim φ * d) := by
  intro hm aug
  have hAlg : NCDivFormula.EvalInAlg φ M A := (NCDivFormula.evalMatrix?_eq_some_iff φ M A).mp hφ
  obtain ⟨LInv, hR, hL, hcorner⟩ := higmanLinearize_spec φ M A hAlg
  have hUnitAlg : IsUnit A ↔ IsUnit (aug.evalAlg M) := by
    rw [← hcorner]
    exact (augPencil_isUnit_iff (higmanPencil φ) (firstFin hm) (lastFin hm) M LInv hR hL).symm
  have hUnitFlat : IsUnit (aug.evalAlg M) ↔ IsUnit (aug.evalFlat M) :=
    aug.isUnit_evalAlg_iff_isUnit_evalFlat M
  have hRank : (aug.evalFlat M).rank = higmanDim φ * d + A.rank := by
    rw [← hcorner]
    exact augPencil_evalFlat_rank_eq (higmanPencil φ) (firstFin hm) (lastFin hm) M LInv hR hL
  refine ⟨hUnitAlg.trans hUnitFlat, ?_, ?_⟩
  · have h1 := Matrix.isUnit_iff_isUnit_det A
    have h2 := Matrix.isUnit_iff_isUnit_det (aug.evalFlat M)
    rw [isUnit_iff_ne_zero] at h1 h2
    exact h1.symm.trans ((hUnitAlg.trans hUnitFlat).trans h2)
  · rw [hRank, matrix_eq_zero_iff_rank_eq_zero]
    omega

/-- **Deterministic Polynomial-Time Bounded-Degree PIT via Raz–Shpilka (`rit_trunc_iff_razShpilka_all_slices`):**
For any `φ : NCDivFormula F n` defined at scalar base point `b : Fin n → F` (`EvalInAlg φ b v₀`),
its truncated power-series expansion `S : TruncNCSeries F n D` around `b` vanishes on all words of
length `≤ D` if and only if for every degree `d ≤ D`, `razShpilkaZeroTest` accepts the width-`m`
(`m ≤ 2 * φ.size`) homogeneous ABP `linearPencilDegreeSliceABP`. -/
theorem rit_trunc_iff_razShpilka_all_slices {F : Type*} [Field F] [DecidableEq F]
    {n D : Nat} (φ : NCDivFormula F n) (b : Fin n → F) (v₀ : F)
    (_hdef : NCDivFormula.EvalInAlg φ b v₀)
    (S : TruncNCSeries F n D)
    (hS : NCDivFormula.EvalInAlg φ
      (fun i => algebraMap F (TruncNCSeries F n D) (b i) + TruncNCSeries.var i) S) :
    let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
    let L := substAffinePencil (higmanPencil φ) b (fun i j => if i = j then 1 else 0)
    ∃ A0Inv : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) F,
      L.constPart * A0Inv = 1 ∧ A0Inv * L.constPart = 1 ∧
      (∀ d : Nat, d ≤ D →
        ((∀ w : List (Fin n), w.length = d → S.coeff w = 0) ↔
          razShpilkaZeroTest
            (linearPencilDegreeSliceABP L A0Inv d (firstFin hm) (lastFin hm)) = true)) := by
  intro hm L
  obtain ⟨LInv, hR, hL, hcorner⟩ := higmanLinearize_spec φ _ S hS
  have heval : L.evalTrunc D = (higmanPencil φ).evalAlg
      (fun i => algebraMap F (TruncNCSeries F n D) (b i) + TruncNCSeries.var i) := by
    have hsub := evalAlg_substAffinePencil (higmanPencil φ) b (fun i j => if i = j then 1 else 0)
      (TruncNCSeries.var (R := F) (n := n) (D := D))
    refine hsub.trans ?_
    congr 1
    funext i
    simp
  have hR' : L.evalTrunc D * LInv = 1 := heval.symm ▸ hR
  have hL' : LInv * L.evalTrunc D = 1 := heval.symm ▸ hL
  let A0Inv : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) F :=
    LInv.map TruncNCSeries.constantCoeffAlg
  have hAR : L.constPart * A0Inv = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun Q : Matrix _ _ (TruncNCSeries F n D) =>
      Q.map TruncNCSeries.constantCoeffAlg) hR'
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [L, LinearPencil.evalTrunc, A0Inv, apply_ite] using hij
  have hAL : A0Inv * L.constPart = 1 := by
    rw [← evalTrunc_map_constantCoeffAlg (D := D) L]
    have hmap := congrArg (fun Q : Matrix _ _ (TruncNCSeries F n D) =>
      Q.map TruncNCSeries.constantCoeffAlg) hL'
    ext r c
    have hij := congrFun₂ hmap r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at hij ⊢
    simpa [L, LinearPencil.evalTrunc, A0Inv, apply_ite] using hij
  refine ⟨A0Inv, hAR, hAL, fun d hd => ?_⟩
  have hInv_eq : linearPencilInvTrunc L A0Inv D = LInv := by
    have hspec := linearPencilInvTrunc_spec (D := D) L A0Inv hAR hAL
    calc
      linearPencilInvTrunc L A0Inv D = (linearPencilInvTrunc L A0Inv D) * 1 := (Matrix.mul_one _).symm
      _ = (linearPencilInvTrunc L A0Inv D) * (L.evalTrunc D * LInv) := by rw [hR']
      _ = ((linearPencilInvTrunc L A0Inv D) * L.evalTrunc D) * LInv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * LInv := by rw [hspec.2]
      _ = LInv := Matrix.one_mul LInv
  rw [raz_shpilka_ncabp_zero_iff]
  constructor
  · intro hz
    ext w
    rw [MonoidAlgebra.coeff_zero]
    by_cases hw : w.toList.length = d
    · have hslice := linearPencilDegreeSliceABP_coeff L A0Inv (firstFin hm) (lastFin hm) hw hd
      change (linearPencilDegreeSliceABP L A0Inv d (firstFin hm) (lastFin hm)).evalFormal.coeff
          (FreeMonoid.ofList w.toList) =
        (linearPencilInvTrunc L A0Inv D (firstFin hm) (lastFin hm)).coeff w.toList at hslice
      rw [FreeMonoid.ofList_toList, hInv_eq, hcorner] at hslice
      rw [hslice]
      exact hz w.toList hw
    · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne _ w hw
  · intro hzero w hw
    have hcw := congrArg (fun P : NCPoly F n => P.coeff (FreeMonoid.ofList w)) hzero
    rw [MonoidAlgebra.coeff_zero, linearPencilDegreeSliceABP_coeff L A0Inv
      (firstFin hm) (lastFin hm) (by simpa using hw) hd, hInv_eq, hcorner] at hcw
    exact hcw

/-! ## Section 2: Commutative Strassen (1973) Division Elimination & `[x₀, x₁]⁻¹` Contrast -/

/-- Gates of a commutative arithmetic DAG circuit with division. -/
inductive CommDivGate (R : Type) (n : Nat) where
  | const (c : R)
  | var (v : Fin n)
  | add (u w : Nat)
  | mul (u w : Nat)
  | inv (u : Nat)
  deriving DecidableEq, Repr

/-- Topological validity of a single `CommDivGate` at wire index `idx`. -/
def CommDivGate.valid {R : Type} {n : Nat} (idx : Nat) : CommDivGate R n → Bool
  | .const _ | .var _ => true
  | .add u w | .mul u w => decide (u < idx) && decide (w < idx)
  | .inv u => decide (u < idx)

/-- Topological validity across a list of `CommDivGate`s starting at index `idx`. -/
def commDivGatesValidFrom {R : Type} {n : Nat} : Nat → List (CommDivGate R n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && commDivGatesValidFrom (idx + 1) gs

/-- Commutative arithmetic DAG circuit with division gates. -/
structure CommDivCircuit (R : Type) (n : Nat) where
  -- Topologically ordered list of circuit gates.
  gates : List (CommDivGate R n)
  -- Designated output wire index.
  out : Nat
  deriving DecidableEq, Repr

/-- Gate count (`C.gates.length`) of a `CommDivCircuit`. -/
def CommDivCircuit.numGates {R : Type} {n : Nat} (C : CommDivCircuit R n) : Nat :=
  C.gates.length

/-- Positive syntactic size `C.gates.length + 1` of a `CommDivCircuit`. -/
def CommDivCircuit.size {R : Type} {n : Nat} (C : CommDivCircuit R n) : Nat :=
  C.gates.length + 1

/-- Well-formedness check for `CommDivCircuit`. -/
def CommDivCircuit.WellFormed {R : Type} {n : Nat} (C : CommDivCircuit R n) : Bool :=
  commDivGatesValidFrom 0 C.gates && decide (C.out < C.gates.length)

/-- Origin (`0 : Fin n → F`) scalar evaluation of a `CommDivGate` list (`none` if an `.inv`
gate divides by `0` at the origin). -/
def evalCommOriginWires? {F : Type} [Field F] [DecidableEq F] {n : Nat} :
    List (CommDivGate F n) → List F → Option (List F)
  | [], acc => some acc
  | .const c :: gs, acc => evalCommOriginWires? gs (acc ++ [c])
  | .var _ :: gs, acc => evalCommOriginWires? gs (acc ++ [0])
  | .add u w :: gs, acc => evalCommOriginWires? gs (acc ++ [acc.getD u 0 + acc.getD w 0])
  | .mul u w :: gs, acc => evalCommOriginWires? gs (acc ++ [acc.getD u 0 * acc.getD w 0])
  | .inv u :: gs, acc =>
    let c := acc.getD u 0
    if c = 0 then none else evalCommOriginWires? gs (acc ++ [c⁻¹])

/-- Predicate witnessing that `C` is well-formed and every `.inv` gate evaluates to a nonzero
scalar at the origin `0 : Fin n → F`. -/
def CommDivCircuit.DefinedAtOrigin {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : CommDivCircuit F n) : Bool :=
  C.WellFormed && (evalCommOriginWires? C.gates []).isSome

/-- Congruence of two multivariate polynomials up to total degree `d` via homogeneous parts. -/
def CongModDeg {R : Type} [CommSemiring R] {n : Nat} (d : Nat)
    (P Q : MvPolynomial (Fin n) R) : Prop :=
  ∀ k : Nat, k ≤ d → MvPolynomial.homogeneousComponent k P = MvPolynomial.homogeneousComponent k Q

/-- Sequential evaluation of commutative division gates modulo degree `> d` in `MvPolynomial (Fin n) F`,
requiring nonzero constant term `P.coeff 0 ≠ 0` and truncated series inverse `CongModDeg d (P * out) 1`
at every `.inv` gate. -/
inductive EvalCommModDeg {F : Type} [Field F] {n : Nat} (d : Nat) :
    List (MvPolynomial (Fin n) F) → List (CommDivGate F n) → List (MvPolynomial (Fin n) F) → Prop where
  | nil (acc : List (MvPolynomial (Fin n) F)) : EvalCommModDeg d acc [] acc
  | const (c : F) (gs : List (CommDivGate F n)) (acc vals : List (MvPolynomial (Fin n) F)) :
      EvalCommModDeg d (acc ++ [MvPolynomial.C c]) gs vals →
      EvalCommModDeg d acc (.const c :: gs) vals
  | var (v : Fin n) (gs : List (CommDivGate F n)) (acc vals : List (MvPolynomial (Fin n) F)) :
      EvalCommModDeg d (acc ++ [MvPolynomial.X v]) gs vals →
      EvalCommModDeg d acc (.var v :: gs) vals
  | add (u w : Nat) (gs : List (CommDivGate F n)) (acc vals : List (MvPolynomial (Fin n) F)) :
      EvalCommModDeg d (acc ++ [acc.getD u 0 + acc.getD w 0]) gs vals →
      EvalCommModDeg d acc (.add u w :: gs) vals
  | mul (u w : Nat) (gs : List (CommDivGate F n)) (acc vals : List (MvPolynomial (Fin n) F)) :
      EvalCommModDeg d (acc ++ [acc.getD u 0 * acc.getD w 0]) gs vals →
      EvalCommModDeg d acc (.mul u w :: gs) vals
  | inv (u : Nat) (q : MvPolynomial (Fin n) F) (gs : List (CommDivGate F n))
      (acc vals : List (MvPolynomial (Fin n) F)) :
      (acc.getD u 0).coeff 0 ≠ 0 →
      CongModDeg d (acc.getD u 0 * q) 1 →
      EvalCommModDeg d (acc ++ [q]) gs vals →
      EvalCommModDeg d acc (.inv u :: gs) vals

/-- Output-level formal power-series evaluation modulo degree `> d` at the origin `0`. -/
def CommDivCircuit.EvalModDeg {F : Type} [Field F] {n : Nat} (C : CommDivCircuit F n)
    (d : Nat) (P : MvPolynomial (Fin n) F) : Prop :=
  ∃ vals : List (MvPolynomial (Fin n) F),
    EvalCommModDeg d [] C.gates vals ∧ CongModDeg d (vals.getD C.out 0) P

private lemma homogeneousComponent_mul_full {F : Type} [CommSemiring F] {n : Nat}
    (P Q : MvPolynomial (Fin n) F) (k : Nat) :
    MvPolynomial.homogeneousComponent k (P * Q) =
      ∑ a ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent a P * MvPolynomial.homogeneousComponent (k - a) Q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = k
  · simp only [hd, ↓reduceIte]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = k := by
      have := Finset.mem_antidiagonal.mp hx
      rw [← map_add, this, hd]
    rw [Finset.sum_eq_single x.1.degree]
    · have hx2 : x.2.degree = k - x.1.degree := by omega
      simp [hx2]
    · intro a _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun x hx => ?_
    have hsum_deg : x.1.degree + x.2.degree = d.degree := by
      have := Finset.mem_antidiagonal.mp hx
      rw [← map_add, this]
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases h1 : x.1.degree = a <;> by_cases h2 : x.2.degree = k - a
    · exfalso; apply hd; omega
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]

private lemma homogeneousComponent_C_eq {F : Type} [CommSemiring F] {n : Nat} (c : F) (k : Nat) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.C c : MvPolynomial (Fin n) F) =
      if k = 0 then MvPolynomial.C c else 0 := by
  cases k with
  | zero => simp [MvPolynomial.homogeneousComponent_zero]
  | succ k' =>
    apply MvPolynomial.homogeneousComponent_eq_zero
    simp

private lemma homogeneousComponent_one_eq {F : Type} [CommSemiring F] {n : Nat} (k : Nat) :
    MvPolynomial.homogeneousComponent k (1 : MvPolynomial (Fin n) F) =
      if k = 0 then 1 else 0 := by
  simpa using homogeneousComponent_C_eq (F := F) (n := n) 1 k

private lemma homogeneousComponent_X_eq {F : Type} [CommRing F] {n : Nat} (v : Fin n) (k : Nat) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.X v : MvPolynomial (Fin n) F) =
      if k = 1 then MvPolynomial.X v else 0 := by
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte]
    exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X F v)
  · ext d
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hd : d.degree = k
    · simp only [hd, hk, ↓reduceIte, MvPolynomial.coeff_X]
      split_ifs with hsingle
      · subst hsingle; exfalso; apply hk; simp [← hd]
      · rfl
    · simp [hd, hk]

private lemma evalAlgGates_append {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) (acc : List S)
    (gs₁ gs₂ : List (IdealProofSystem.AlgGate R n)) :
    IdealProofSystem.evalAlgGates cMap vMap acc (gs₁ ++ gs₂) =
      IdealProofSystem.evalAlgGates cMap vMap (IdealProofSystem.evalAlgGates cMap vMap acc gs₁) gs₂ := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs₁ ih => exact ih _

private lemma evalAlgGates_length {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) (acc : List S)
    (gs : List (IdealProofSystem.AlgGate R n)) :
    (IdealProofSystem.evalAlgGates cMap vMap acc gs).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [IdealProofSystem.evalAlgGates]
  | cons g gs ih => simp [IdealProofSystem.evalAlgGates, ih]; omega

private lemma evalAlgGates_prefix_getD {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) (acc : List S)
    (gs : List (IdealProofSystem.AlgGate R n)) {idx : Nat} (hidx : idx < acc.length) :
    (IdealProofSystem.evalAlgGates cMap vMap acc gs).getD idx 0 = acc.getD idx 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [IdealProofSystem.evalAlgGates]
    rw [ih _ (by simp; omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hidx]

private lemma evalAlgGate_ext_prefix {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) (acc ext : List S) (g : IdealProofSystem.AlgGate R n)
    (hg : g.valid acc.length = true) :
    IdealProofSystem.evalAlgGate cMap vMap (acc ++ ext) g =
      IdealProofSystem.evalAlgGate cMap vMap acc g := by
  cases g with
  | const _ | var _ => rfl
  | add i j | mul i j =>
    simp only [IdealProofSystem.AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [IdealProofSystem.evalAlgGate, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hg.1, List.getElem?_append_left hg.2]

private lemma evalAlgGates_layer_spec {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) (l : List (IdealProofSystem.AlgGate R n)) :
    ∀ (acc : List S),
      (∀ (k : Nat) (hk : k < l.length), (l[k]'hk).valid acc.length = true) →
      (∀ (k : Nat) (hk : k < l.length),
        (IdealProofSystem.evalAlgGates cMap vMap acc l).getD (acc.length + k) 0 =
          IdealProofSystem.evalAlgGate cMap vMap acc (l[k]'hk)) := by
  induction l with
  | nil => intro acc _ k hk; simp at hk
  | cons g gs ih =>
    intro acc hvalid k hk
    let v0 := IdealProofSystem.evalAlgGate cMap vMap acc g
    have hg0 : g.valid acc.length = true := hvalid 0 (by simp)
    have hgs : ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid (acc ++ [v0]).length = true := by
      intro j hj
      have hv := hvalid (j + 1) (by simp; omega)
      cases g' : gs[j]'hj with
      | const _ | var _ => simp [IdealProofSystem.AlgGate.valid]
      | add a b | mul a b =>
        simp only [g', List.getElem_cons_succ, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
          decide_eq_true_eq, List.length_append, List.length_singleton] at hv ⊢
        omega
    cases k with
    | zero =>
      simp only [IdealProofSystem.evalAlgGates, Nat.add_zero]
      rw [evalAlgGates_prefix_getD cMap vMap (acc ++ [v0]) gs (by simp),
        List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    | succ k' =>
      have hk' : k' < gs.length := by simp at hk; omega
      have ihk := ih (acc ++ [v0]) hgs k' hk'
      simp only [IdealProofSystem.evalAlgGates]
      rw [show acc.length + (k' + 1) = (acc ++ [v0]).length + k' by simp; omega, ihk]
      have hvk : (gs[k']'hk').valid acc.length = true := hvalid (k' + 1) (by simp; omega)
      simpa using evalAlgGate_ext_prefix cMap vMap acc [v0] (gs[k']'hk') hvk

private lemma algGatesValid_append {R : Type} {n : Nat}
    (gs₁ gs₂ : List (IdealProofSystem.AlgGate R n)) (idx : Nat) :
    IdealProofSystem.algGatesValid idx (gs₁ ++ gs₂) =
      (IdealProofSystem.algGatesValid idx gs₁ &&
        IdealProofSystem.algGatesValid (idx + gs₁.length) gs₂) := by
  induction gs₁ generalizing idx with
  | nil => simp [IdealProofSystem.algGatesValid]
  | cons g gs₁ ih =>
    simp only [List.cons_append, IdealProofSystem.algGatesValid, ih (idx + 1), List.length_cons,
      Bool.and_assoc]
    rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private lemma algGatesValid_add_range {F : Type} {n : Nat}
    (gs : List (IdealProofSystem.AlgGate F n)) (hgs : IdealProofSystem.algGatesValid 0 gs = true)
    (l : List (IdealProofSystem.AlgGate F n))
    (hl : ∀ (k : Nat) (hk : k < l.length), (l[k]'hk).valid (gs.length + k) = true) :
    IdealProofSystem.algGatesValid 0 (gs ++ l) = true := by
  rw [algGatesValid_append, hgs, Bool.true_and]
  have aux : ∀ (m : Nat) (xs : List (IdealProofSystem.AlgGate F n)),
      (∀ (k : Nat) (hk : k < xs.length), (xs[k]'hk).valid (m + k) = true) →
      IdealProofSystem.algGatesValid m xs = true := by
    intro m xs hxs
    induction xs generalizing m with
    | nil => rfl
    | cons y ys ih =>
      simp only [IdealProofSystem.algGatesValid, Bool.and_eq_true]
      refine ⟨hxs 0 (by simp), ih (m + 1) fun k hk => ?_⟩
      have h := hxs (k + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at h
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  simpa using aux gs.length l hl

private lemma strassen_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma strassen_getD_append_right {α : Type*} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma algGate_valid_mono {R : Type} {n : Nat} {g : IdealProofSystem.AlgGate R n}
    {a b : Nat} (hab : a ≤ b) (h : g.valid a = true) : g.valid b = true := by
  cases g with
  | const _ | var _ => rfl
  | add i j | mul i j =>
    simp only [IdealProofSystem.AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    omega

private def emitSumWires {F : Type} [Zero F] {n : Nat} :
    List (IdealProofSystem.AlgGate F n) → List Nat → List (IdealProofSystem.AlgGate F n) × Nat
  | gs, [] => (gs ++ [.const 0], gs.length)
  | gs, [w] => (gs, w)
  | gs, w :: ws =>
    let (gs₁, rest) := emitSumWires gs ws
    (gs₁ ++ [.add w rest], gs₁.length)

private lemma emitSumWires_spec {F : Type} [CommRing F] {n : Nat}
    (gs : List (IdealProofSystem.AlgGate F n)) (ws : List Nat)
    (hgs : IdealProofSystem.algGatesValid 0 gs = true)
    (hws : ∀ w ∈ ws, w < gs.length) :
    ∃ ext : List (IdealProofSystem.AlgGate F n),
      (emitSumWires gs ws).1 = gs ++ ext ∧
      (ws ≠ [] → ext.length = ws.length - 1) ∧
      ext.length ≤ ws.length + 1 ∧
      IdealProofSystem.algGatesValid 0 (emitSumWires gs ws).1 = true ∧
      (emitSumWires gs ws).2 < (emitSumWires gs ws).1.length ∧
      ∀ (vals : List (MvPolynomial (Fin n) F)),
        vals = IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] gs →
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
          (emitSumWires gs ws).1).getD (emitSumWires gs ws).2 0 =
          (ws.map fun idx => vals.getD idx 0).sum := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨[.const 0], rfl, fun h => absurd rfl h, by simp, ?_, by simp [emitSumWires], ?_⟩
    · simp [emitSumWires, algGatesValid_append, hgs, IdealProofSystem.algGatesValid,
        IdealProofSystem.AlgGate.valid]
    · intro vals hvals
      have hvlen : vals.length = gs.length := by
        rw [hvals, evalAlgGates_length]; simp
      simp only [emitSumWires, evalAlgGates_append, IdealProofSystem.evalAlgGates,
        IdealProofSystem.evalAlgGate]
      rw [← hvals, ← hvlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
        Nat.sub_self]
      simp [map_zero]
  | cons w ws ih =>
    cases ws with
    | nil =>
      have hw : w < gs.length := hws w (by simp)
      refine ⟨[], by simp [emitSumWires], fun _ => rfl, by simp, by simp [emitSumWires, hgs], hw, ?_⟩
      intro vals hvals
      rw [hvals]
      simp [emitSumWires]
    | cons w₂ ws₂ =>
      have hw : w < gs.length := hws w (by simp)
      have hws' : ∀ u ∈ (w₂ :: ws₂), u < gs.length := fun u hu => hws u (by simp [hu])
      obtain ⟨ext₁, heq₁, hne₁, hlen₁, hval₁, hout₁, hev₁⟩ := ih gs hgs hws'
      set res₁ := emitSumWires gs (w₂ :: ws₂)
      have hw_lt₁ : w < res₁.1.length := by rw [heq₁, List.length_append]; omega
      have hlen₁_eq : ext₁.length = ws₂.length := hne₁ (by simp)
      refine ⟨ext₁ ++ [.add w res₁.2], ?_, fun _ => by simp [hlen₁_eq],
        by simp [hlen₁_eq], ?_, by simp [emitSumWires], ?_⟩
      · simp [emitSumWires, res₁, heq₁, List.append_assoc]
      · change IdealProofSystem.algGatesValid 0 (res₁.1 ++ [.add w res₁.2]) = true
        rw [algGatesValid_append]
        simp [hval₁, IdealProofSystem.algGatesValid, IdealProofSystem.AlgGate.valid,
          hw_lt₁, hout₁]
      · intro vals hvals
        have hvals₁ := hev₁ vals hvals
        set acc₁ := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res₁.1
        have hacc₁_len : acc₁.length = res₁.1.length := by simp [acc₁, evalAlgGates_length]
        have hw_acc₁ : acc₁.getD w 0 = vals.getD w 0 := by
          dsimp only [acc₁]
          rw [heq₁, evalAlgGates_append, ← hvals]
          exact evalAlgGates_prefix_getD _ _ _ ext₁ (by rw [hvals, evalAlgGates_length]; simp [hw])
        simp only [emitSumWires, evalAlgGates_append, IdealProofSystem.evalAlgGates,
          IdealProofSystem.evalAlgGate]
        change (acc₁ ++ [acc₁.getD w 0 + acc₁.getD res₁.2 0]).getD res₁.1.length 0 = _
        rw [strassen_getD_append_right acc₁ _ res₁.1.length 0 (by omega), hacc₁_len, Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [hw_acc₁, hvals₁]
        simp only [List.map_cons, List.sum_cons]

/-- Exact Strassen (1973) homogeneous component compiler eliminating all `.inv` gates from a
commutative division circuit around `0` up to total degree `d` using `O(s * (d + 1)^2)`
division-free `AlgGate`s. -/
def strassenElimDivAux {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat) :
    List (CommDivGate F n) → List F → List (IdealProofSystem.AlgGate F n) →
      List (Fin (d + 1) → Nat) → List (IdealProofSystem.AlgGate F n) × List (Fin (d + 1) → Nat)
  | [], _, outGs, wMap => (outGs, wMap)
  | .const c :: gs, cs, outGs, wMap =>
    let base := outGs.length
    let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 0 then IdealProofSystem.AlgGate.const c else .const (0 : F)
    strassenElimDivAux d gs (cs ++ [c]) (outGs ++ layer)
      (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
  | .var v :: gs, cs, outGs, wMap =>
    let base := outGs.length
    let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
      if k.val = 1 then (IdealProofSystem.AlgGate.var v : IdealProofSystem.AlgGate F n)
      else .const (0 : F)
    strassenElimDivAux d gs (cs ++ [0]) (outGs ++ layer)
      (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
  | .add u w :: gs, cs, outGs, wMap =>
    let base := outGs.length
    let wu := wMap.getD u (fun _ => 0)
    let ww := wMap.getD w (fun _ => 0)
    let layer : List (IdealProofSystem.AlgGate F n) :=
      List.ofFn fun k : Fin (d + 1) => IdealProofSystem.AlgGate.add (wu k) (ww k)
    strassenElimDivAux d gs (cs ++ [cs.getD u 0 + cs.getD w 0]) (outGs ++ layer)
      (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
  | .mul u w :: gs, cs, outGs, wMap =>
    let wu := wMap.getD u (fun _ => 0)
    let ww := wMap.getD w (fun _ => 0)
    let (outGs', vWires) :=
      (List.range (d + 1)).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (ww ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
          (curGs₂, acc.2 ++ [sumW]))
        (outGs, [])
    strassenElimDivAux d gs (cs ++ [cs.getD u 0 * cs.getD w 0]) outGs'
      (wMap ++ [(fun k => vWires.getD k.val 0 : Fin (d + 1) → Nat)])
  | .inv u :: gs, cs, outGs, wMap =>
    let c₀ := cs.getD u 0
    let c₀Inv := if c₀ = 0 then (0 : F) else c₀⁻¹
    let wu := wMap.getD u (fun _ => 0)
    let outGs0 := outGs ++ [.const c₀Inv]
    let v0 := outGs.length
    let (outGs', vWires) :=
      (List.range d).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let curVs := acc.2
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (curVs.getD (k - a.val) 0)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
          let negWire := curGs₁.length
          let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
          (curGs₂, curVs ++ [negWire + 1]))
        (outGs0, [v0])
    strassenElimDivAux d gs (cs ++ [c₀Inv]) outGs'
      (wMap ++ [(fun k => vWires.getD k.val 0 : Fin (d + 1) → Nat)])

/-- Division-free `IdealProofSystem.AlgCircuit F n` compiled from `C : CommDivCircuit F n` up to
total degree `d` via Strassen's homogeneous component elimination. -/
def strassenElimDiv {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : CommDivCircuit F n) (d : Nat) : IdealProofSystem.AlgCircuit F n :=
  let (gs, wMap) := strassenElimDivAux d C.gates [] [] []
  let outWires := List.ofFn fun k : Fin (d + 1) => wMap.getD C.out (fun _ => 0) k
  let (gsFinal, outIdx) := emitSumWires gs outWires
  ⟨gsFinal, outIdx⟩

private lemma strassen_mul_wf_step {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat)
    (wu ww : Fin (d + 1) → Nat) (initGs : List (IdealProofSystem.AlgGate F n))
    (hinit : IdealProofSystem.algGatesValid 0 initGs = true)
    (hwu : ∀ k : Fin (d + 1), wu k < initGs.length)
    (hww : ∀ k : Fin (d + 1), ww k < initGs.length) :
    ∀ m : Nat, m ≤ d + 1 →
      let res := (List.range m).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (ww ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
          (curGs₂, acc.2 ++ [sumW]))
        (initGs, [])
      ∃ ext : List (IdealProofSystem.AlgGate F n),
        res.1 = initGs ++ ext ∧
        ext.length ≤ m * (2 * (d + 1)) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = m ∧
        (∀ i < m, res.2.getD i 0 < res.1.length) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨[], by simp, by simp, hinit, rfl, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hvlen₀, hvbnd₀⟩ := ih (Nat.le_of_lt hm)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set acc₀ := (List.range k).foldl
      (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) j =>
        let curGs := acc.1
        let base := curGs.length
        let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (j + 1) =>
          IdealProofSystem.AlgGate.mul
            (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
            (ww ⟨min (j - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        let prodWires := List.ofFn fun a : Fin (j + 1) => base + a.val
        let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
        (curGs₂, acc.2 ++ [sumW]))
      (initGs, [])
    let base := acc₀.1.length
    let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
      IdealProofSystem.AlgGate.mul
        (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        (ww ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    let prodWires : List Nat := List.ofFn fun a : Fin (k + 1) => base + a.val
    have hwu₀ : ∀ j : Fin (d + 1), wu j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hwu j; omega
    have hww₀ : ∀ j : Fin (d + 1), ww j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hww j; omega
    have hprods_valid_mono : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid (base + j) = true := fun j hj => by
      have hv : (prods[j]'hj).valid base = true := by
        simp only [prods, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hwu₀ _, hww₀ _⟩
      exact algGate_valid_mono (Nat.le_add_right base j) hv
    have hmid_val : IdealProofSystem.algGatesValid 0 (acc₀.1 ++ prods) = true :=
      algGatesValid_add_range acc₀.1 hval₀ prods hprods_valid_mono
    have hpw_lt : ∀ w ∈ prodWires, w < (acc₀.1 ++ prods).length := by
      intro w hw
      obtain ⟨a, _, rfl⟩ := List.mem_ofFn.mp hw
      simp [base, prods, a.isLt]
    obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, _⟩ :=
      emitSumWires_spec (acc₀.1 ++ prods) prodWires hmid_val hpw_lt
    have hextSum_len : extSum.length = k := by
      have h1 := hneSum (by simp [prodWires])
      simpa [prodWires] using h1
    refine ⟨ext₀ ++ (prods ++ extSum), ?_, ?_, hvalSum, by simp [hvlen₀], ?_⟩
    · rw [heqSum, heq₀]; simp [List.append_assoc]
    · simp only [List.length_append, prods, List.length_ofFn, hextSum_len]
      nlinarith
    · intro i hi
      by_cases hik : i < k
      · rw [strassen_getD_append_left _ _ _ _ (by omega), heqSum, List.length_append,
          List.length_append]
        have := hvbnd₀ i hik
        omega
      · have hieq : i = k := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        exact houtSum

private lemma strassen_mul_step {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat)
    (wu ww : Fin (d + 1) → Nat) (pu pw : MvPolynomial (Fin n) F)
    (initGs : List (IdealProofSystem.AlgGate F n))
    (hinit : IdealProofSystem.algGatesValid 0 initGs = true)
    (hwu : ∀ k : Fin (d + 1), wu k < initGs.length)
    (hww : ∀ k : Fin (d + 1), ww k < initGs.length)
    (hevu : ∀ k : Fin (d + 1),
      (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] initGs).getD (wu k) 0 =
        MvPolynomial.homogeneousComponent k.val pu)
    (hevw : ∀ k : Fin (d + 1),
      (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] initGs).getD (ww k) 0 =
        MvPolynomial.homogeneousComponent k.val pw) :
    ∀ m : Nat, m ≤ d + 1 →
      let res := (List.range m).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (ww ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
          (curGs₂, acc.2 ++ [sumW]))
        (initGs, [])
      ∃ ext : List (IdealProofSystem.AlgGate F n),
        res.1 = initGs ++ ext ∧
        ext.length ≤ m * (2 * (d + 1)) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = m ∧
        (∀ i < m, res.2.getD i 0 < res.1.length) ∧
        (∀ i < m,
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res.1).getD
              (res.2.getD i 0) 0 =
            MvPolynomial.homogeneousComponent i (pu * pw)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨[], by simp, by simp, hinit, rfl, fun _ h => by omega, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hvlen₀, hvbnd₀, hvev₀⟩ := ih (Nat.le_of_lt hm)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set acc₀ := (List.range k).foldl
      (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) j =>
        let curGs := acc.1
        let base := curGs.length
        let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (j + 1) =>
          IdealProofSystem.AlgGate.mul
            (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
            (ww ⟨min (j - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        let prodWires := List.ofFn fun a : Fin (j + 1) => base + a.val
        let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
        (curGs₂, acc.2 ++ [sumW]))
      (initGs, [])
    have hk_le : k ≤ d := by omega
    let base := acc₀.1.length
    let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
      IdealProofSystem.AlgGate.mul
        (wu ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        (ww ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    let prodWires : List Nat := List.ofFn fun a : Fin (k + 1) => base + a.val
    have hwu₀ : ∀ j : Fin (d + 1), wu j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hwu j; omega
    have hww₀ : ∀ j : Fin (d + 1), ww j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hww j; omega
    have hprods_valid_base : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid base = true := by
      intro j hj
      simp only [prods, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hwu₀ _, hww₀ _⟩
    have hprods_valid_mono : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid (base + j) = true := fun j hj =>
      algGate_valid_mono (Nat.le_add_right base j) (hprods_valid_base j hj)
    have hmid_val : IdealProofSystem.algGatesValid 0 (acc₀.1 ++ prods) = true :=
      algGatesValid_add_range acc₀.1 hval₀ prods hprods_valid_mono
    have hpw_lt : ∀ w ∈ prodWires, w < (acc₀.1 ++ prods).length := by
      intro w hw
      obtain ⟨a, _, rfl⟩ := List.mem_ofFn.mp hw
      simp [base, prods, a.isLt]
    obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, hevSum⟩ :=
      emitSumWires_spec (acc₀.1 ++ prods) prodWires hmid_val hpw_lt
    have hextSum_len : extSum.length = k := by
      have h1 := hneSum (by simp [prodWires])
      simpa [prodWires] using h1
    have hres_eq : (emitSumWires (acc₀.1 ++ prods) prodWires).1 =
        initGs ++ (ext₀ ++ (prods ++ extSum)) := by
      rw [heqSum, heq₀]; simp [List.append_assoc]
    have hlen' : (ext₀ ++ (prods ++ extSum)).length ≤ (k + 1) * (2 * (d + 1)) := by
      simp only [List.length_append, prods, List.length_ofFn, hextSum_len]
      nlinarith
    have hprev_ev : ∀ i < k,
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (emitSumWires (acc₀.1 ++ prods) prodWires).1).getD
            (acc₀.2.getD i 0) 0 =
          MvPolynomial.homogeneousComponent i (pu * pw) := by
      intro i hi
      rw [heqSum, List.append_assoc, evalAlgGates_append,
        evalAlgGates_prefix_getD _ _ _ (prods ++ extSum) (by
          rw [evalAlgGates_length]; simp; exact hvbnd₀ i hi)]
      exact hvev₀ i hi
    have hev_prods : ∀ a : Fin (k + 1),
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] (acc₀.1 ++ prods)).getD
            (base + a.val) 0 =
          MvPolynomial.homogeneousComponent a.val pu *
            MvPolynomial.homogeneousComponent (k - a.val) pw := by
      intro a
      rw [evalAlgGates_append]
      set vals₀ := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] acc₀.1
      have hlen_v₀ : vals₀.length = base := by simp [vals₀, base, evalAlgGates_length]
      have hlayer := evalAlgGates_layer_spec (R := F) (S := MvPolynomial (Fin n) F)
        MvPolynomial.C MvPolynomial.X prods vals₀ (by rw [hlen_v₀]; exact hprods_valid_base)
        a.val (by simp only [prods, List.length_ofFn]; exact a.isLt)
      rw [← hlen_v₀, hlayer]
      simp only [prods, List.getElem_ofFn, IdealProofSystem.evalAlgGate]
      have hmin1 : (⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) =
          ⟨a.val, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hmin2 : (⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) =
          ⟨k - a.val, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hgetU : vals₀.getD (wu ⟨a.val, by omega⟩) 0 =
          MvPolynomial.homogeneousComponent a.val pu := by
        dsimp only [vals₀]
        rw [heq₀, evalAlgGates_append,
          evalAlgGates_prefix_getD _ _ _ ext₀ (by rw [evalAlgGates_length]; simp; exact hwu _)]
        exact hevu _
      have hgetW : vals₀.getD (ww ⟨k - a.val, by omega⟩) 0 =
          MvPolynomial.homogeneousComponent (k - a.val) pw := by
        dsimp only [vals₀]
        rw [heq₀, evalAlgGates_append,
          evalAlgGates_prefix_getD _ _ _ ext₀ (by rw [evalAlgGates_length]; simp; exact hww _)]
        exact hevw _
      rw [hmin1, hmin2, hgetU, hgetW]
    have hcur_ev :
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (emitSumWires (acc₀.1 ++ prods) prodWires).1).getD
            (emitSumWires (acc₀.1 ++ prods) prodWires).2 0 =
          MvPolynomial.homogeneousComponent k (pu * pw) := by
      rw [hevSum _ rfl, homogeneousComponent_mul_full]
      simp only [prodWires, List.map_ofFn]
      have hmap : (List.ofFn fun a : Fin (k + 1) =>
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (acc₀.1 ++ prods)).getD (base + a.val) 0) =
          List.ofFn fun a : Fin (k + 1) =>
            MvPolynomial.homogeneousComponent a.val pu *
              MvPolynomial.homogeneousComponent (k - a.val) pw := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn]
          exact hev_prods ⟨idx, by simpa using h1⟩
      change (List.ofFn fun a : Fin (k + 1) =>
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (acc₀.1 ++ prods)).getD (base + a.val) 0).sum = _
      rw [hmap, List.sum_ofFn]
      exact Fin.sum_univ_eq_sum_range (fun a =>
        MvPolynomial.homogeneousComponent a pu * MvPolynomial.homogeneousComponent (k - a) pw)
        (k + 1)
    refine ⟨ext₀ ++ (prods ++ extSum), hres_eq, hlen', hvalSum, by simp [hvlen₀], ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · rw [strassen_getD_append_left _ _ _ _ (by omega), heqSum, List.length_append,
          List.length_append]
        have := hvbnd₀ i hik
        omega
      · have hieq : i = k := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        exact houtSum
    · intro i hi
      by_cases hik : i < k
      · rw [strassen_getD_append_left _ _ _ _ (by omega)]
        exact hprev_ev i hik
      · have hieq : i = k := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        exact hcur_ev

private lemma strassen_inv_wf_step {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat)
    (wu : Fin (d + 1) → Nat) (c₀Inv : F)
    (initGs : List (IdealProofSystem.AlgGate F n))
    (hinit : IdealProofSystem.algGatesValid 0 initGs = true)
    (hwu : ∀ k : Fin (d + 1), wu k < initGs.length) :
    let outGs0 := initGs ++ [.const c₀Inv]
    let v0 := initGs.length
    ∀ m : Nat, m ≤ d →
      let res := (List.range m).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let curVs := acc.2
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (curVs.getD (k - a.val) 0)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
          let negWire := curGs₁.length
          let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
          (curGs₂, curVs ++ [negWire + 1]))
        (outGs0, [v0])
      ∃ ext : List (IdealProofSystem.AlgGate F n),
        res.1 = initGs ++ ext ∧
        ext.length ≤ 1 + m * (2 * (d + 1) + 1) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = m + 1 ∧
        (∀ i < m + 1, res.2.getD i 0 < res.1.length) := by
  intro outGs0 v0 m hm
  induction m with
  | zero =>
    refine ⟨[.const c₀Inv], by simp [outGs0], by simp, ?_, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simp [outGs0, v0]⟩
    simp [outGs0, algGatesValid_append, hinit, IdealProofSystem.algGatesValid,
      IdealProofSystem.AlgGate.valid]
  | succ k ih =>
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hvlen₀, hvbnd₀⟩ := ih (Nat.le_of_lt hm)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set acc₀ := (List.range k).foldl
      (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) j =>
        let curGs := acc.1
        let curVs := acc.2
        let base := curGs.length
        let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (j + 1) =>
          IdealProofSystem.AlgGate.mul
            (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
            (curVs.getD (j - a.val) 0)
        let prodWires := List.ofFn fun a : Fin (j + 1) => base + a.val
        let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
        let negWire := curGs₁.length
        let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
        (curGs₂, curVs ++ [negWire + 1]))
      (outGs0, [v0])
    have hk_lt : k < d := hm
    let base := acc₀.1.length
    let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
      IdealProofSystem.AlgGate.mul
        (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        (acc₀.2.getD (k - a.val) 0)
    let prodWires : List Nat := List.ofFn fun a : Fin (k + 1) => base + a.val
    have hwu₀ : ∀ j : Fin (d + 1), wu j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hwu j; omega
    have hprods_valid_mono : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid (base + j) = true := fun j hj => by
      have hj' : j < k + 1 := by simpa [prods] using hj
      have hv : (prods[j]'hj).valid base = true := by
        simp only [prods, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hwu₀ _, hvbnd₀ (k - j) (by omega)⟩
      exact algGate_valid_mono (Nat.le_add_right base j) hv
    have hmid_val : IdealProofSystem.algGatesValid 0 (acc₀.1 ++ prods) = true :=
      algGatesValid_add_range acc₀.1 hval₀ prods hprods_valid_mono
    have hpw_lt : ∀ w ∈ prodWires, w < (acc₀.1 ++ prods).length := by
      intro w hw
      obtain ⟨a, _, rfl⟩ := List.mem_ofFn.mp hw
      simp [base, prods, a.isLt]
    obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, _⟩ :=
      emitSumWires_spec (acc₀.1 ++ prods) prodWires hmid_val hpw_lt
    have hextSum_len : extSum.length = k := by
      have h1 := hneSum (by simp [prodWires])
      simpa [prodWires] using h1
    set curGs₁ := (emitSumWires (acc₀.1 ++ prods) prodWires).1
    set sWire := (emitSumWires (acc₀.1 ++ prods) prodWires).2
    let negWire := curGs₁.length
    let tail2 : List (IdealProofSystem.AlgGate F n) := [.const (-c₀Inv), .mul negWire sWire]
    have hval_final : IdealProofSystem.algGatesValid 0 (curGs₁ ++ tail2) = true := by
      rw [algGatesValid_append]
      simp [hvalSum, tail2, IdealProofSystem.algGatesValid, IdealProofSystem.AlgGate.valid,
        negWire, houtSum.trans (Nat.lt_succ_self _)]
    refine ⟨ext₀ ++ (prods ++ extSum ++ tail2), ?_, ?_, hval_final, by simp [hvlen₀], ?_⟩
    · dsimp only [tail2, negWire]
      rw [heqSum, heq₀]
      simp [List.append_assoc]
    · simp only [List.length_append, prods, List.length_ofFn, hextSum_len, tail2,
        List.length_cons, List.length_nil]
      nlinarith
    · intro i hi
      by_cases hik : i < k + 1
      · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
        have := hvbnd₀ i hik
        have hlt : acc₀.2.getD i 0 < curGs₁.length := by
          rw [heqSum, List.length_append, List.length_append]; omega
        omega
      · have hieq : i = k + 1 := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        simp

private lemma strassen_inv_step {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat)
    (wu : Fin (d + 1) → Nat) (pu q : MvPolynomial (Fin n) F)
    (hc0 : pu.coeff 0 ≠ 0) (hq : CongModDeg d (pu * q) 1)
    (initGs : List (IdealProofSystem.AlgGate F n))
    (hinit : IdealProofSystem.algGatesValid 0 initGs = true)
    (hwu : ∀ k : Fin (d + 1), wu k < initGs.length)
    (hevu : ∀ k : Fin (d + 1),
      (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] initGs).getD (wu k) 0 =
        MvPolynomial.homogeneousComponent k.val pu) :
    let c₀ := pu.coeff 0
    let c₀Inv := if c₀ = 0 then (0 : F) else c₀⁻¹
    let outGs0 := initGs ++ [.const c₀Inv]
    let v0 := initGs.length
    ∀ m : Nat, m ≤ d →
      let res := (List.range m).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let curVs := acc.2
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (curVs.getD (k - a.val) 0)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
          let negWire := curGs₁.length
          let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
          (curGs₂, curVs ++ [negWire + 1]))
        (outGs0, [v0])
      ∃ ext : List (IdealProofSystem.AlgGate F n),
        res.1 = initGs ++ ext ∧
        ext.length ≤ 1 + m * (2 * (d + 1) + 1) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = m + 1 ∧
        (∀ i < m + 1, res.2.getD i 0 < res.1.length) ∧
        (∀ i < m + 1,
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res.1).getD
              (res.2.getD i 0) 0 =
            MvPolynomial.homogeneousComponent i q) := by
  intro c₀ c₀Inv outGs0 v0 m hm
  have hc0' : c₀ ≠ 0 := hc0
  have hc0Inv_eq : c₀Inv = c₀⁻¹ := by simp only [c₀Inv, hc0', ↓reduceIte]
  have hq0 : MvPolynomial.homogeneousComponent 0 q = MvPolynomial.C c₀Inv := by
    have h0 := hq 0 (Nat.zero_le d)
    rw [homogeneousComponent_mul_full, Finset.sum_range_one, Nat.sub_zero,
      MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_zero,
      homogeneousComponent_one_eq, ← map_mul] at h0
    simp only [↓reduceIte] at h0
    have hc : pu.coeff 0 * q.coeff 0 = 1 := by
      have := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff 0) h0
      simpa using this
    have hq_val : q.coeff 0 = c₀⁻¹ := by
      have : c₀ * q.coeff 0 = 1 := hc
      calc
        q.coeff 0 = 1 * q.coeff 0 := (one_mul _).symm
        _ = (c₀⁻¹ * c₀) * q.coeff 0 := by rw [inv_mul_cancel₀ hc0]
        _ = c₀⁻¹ * (c₀ * q.coeff 0) := mul_assoc _ _ _
        _ = c₀⁻¹ := by rw [this, mul_one]
    rw [MvPolynomial.homogeneousComponent_zero, hq_val, hc0Inv_eq]
  induction m with
  | zero =>
    refine ⟨[.const c₀Inv], by simp [outGs0], by simp, ?_, rfl, ?_, ?_⟩
    · simp [outGs0, algGatesValid_append, hinit, IdealProofSystem.algGatesValid,
        IdealProofSystem.AlgGate.valid]
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp [outGs0, v0]
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp only [List.range_zero, List.foldl_nil, List.getD_cons_zero, hq0, outGs0, v0]
      rw [evalAlgGates_append]
      set vals := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] initGs
      have hvlen : vals.length = initGs.length := by simp [vals, evalAlgGates_length]
      simp only [IdealProofSystem.evalAlgGates, IdealProofSystem.evalAlgGate]
      rw [strassen_getD_append_right vals _ initGs.length 0 (by omega), hvlen, Nat.sub_self]
      rfl
  | succ k ih =>
    obtain ⟨ext₀, heq₀, hlen₀, hval₀, hvlen₀, hvbnd₀, hvev₀⟩ := ih (Nat.le_of_lt hm)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set acc₀ := (List.range k).foldl
      (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) j =>
        let curGs := acc.1
        let curVs := acc.2
        let base := curGs.length
        let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (j + 1) =>
          IdealProofSystem.AlgGate.mul
            (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
            (curVs.getD (j - a.val) 0)
        let prodWires := List.ofFn fun a : Fin (j + 1) => base + a.val
        let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
        let negWire := curGs₁.length
        let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
        (curGs₂, curVs ++ [negWire + 1]))
      (outGs0, [v0])
    have hk_lt : k < d := hm
    let base := acc₀.1.length
    let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
      IdealProofSystem.AlgGate.mul
        (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
        (acc₀.2.getD (k - a.val) 0)
    let prodWires : List Nat := List.ofFn fun a : Fin (k + 1) => base + a.val
    have hwu₀ : ∀ j : Fin (d + 1), wu j < acc₀.1.length := fun j => by
      rw [heq₀, List.length_append]; have := hwu j; omega
    have hprods_valid_base : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid base = true := by
      intro j hj
      have hj' : j < k + 1 := by simpa [prods] using hj
      simp only [prods, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hwu₀ _, hvbnd₀ (k - j) (by omega)⟩
    have hprods_valid_mono : ∀ (j : Nat) (hj : j < prods.length),
        (prods[j]'hj).valid (base + j) = true := fun j hj =>
      algGate_valid_mono (Nat.le_add_right base j) (hprods_valid_base j hj)
    have hmid_val : IdealProofSystem.algGatesValid 0 (acc₀.1 ++ prods) = true :=
      algGatesValid_add_range acc₀.1 hval₀ prods hprods_valid_mono
    have hpw_lt : ∀ w ∈ prodWires, w < (acc₀.1 ++ prods).length := by
      intro w hw
      obtain ⟨a, _, rfl⟩ := List.mem_ofFn.mp hw
      simp [base, prods, a.isLt]
    obtain ⟨extSum, heqSum, hneSum, _, hvalSum, houtSum, hevSum⟩ :=
      emitSumWires_spec (acc₀.1 ++ prods) prodWires hmid_val hpw_lt
    have hextSum_len : extSum.length = k := by
      have h1 := hneSum (by simp [prodWires])
      simpa [prodWires] using h1
    set curGs₁ := (emitSumWires (acc₀.1 ++ prods) prodWires).1
    set sWire := (emitSumWires (acc₀.1 ++ prods) prodWires).2
    let negWire := curGs₁.length
    let tail2 : List (IdealProofSystem.AlgGate F n) := [.const (-c₀Inv), .mul negWire sWire]
    have hval_final : IdealProofSystem.algGatesValid 0 (curGs₁ ++ tail2) = true := by
      rw [algGatesValid_append]
      simp [hvalSum, tail2, IdealProofSystem.algGatesValid, IdealProofSystem.AlgGate.valid,
        negWire, houtSum.trans (Nat.lt_succ_self _)]
    have heq_final : curGs₁ ++ tail2 = initGs ++ (ext₀ ++ (prods ++ extSum ++ tail2)) := by
      rw [heqSum, heq₀]
      simp [List.append_assoc]
    have hlen_final : (ext₀ ++ (prods ++ extSum ++ tail2)).length ≤ 1 + (k + 1) * (2 * (d + 1) + 1) := by
      simp only [List.length_append, prods, List.length_ofFn, hextSum_len, tail2,
        List.length_cons, List.length_nil]
      nlinarith
    have hev_prods : ∀ a : Fin (k + 1),
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] (acc₀.1 ++ prods)).getD
            (base + a.val) 0 =
          MvPolynomial.homogeneousComponent (a.val + 1) pu *
            MvPolynomial.homogeneousComponent (k - a.val) q := by
      intro a
      rw [evalAlgGates_append]
      set vals₀ := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] acc₀.1
      have hlen_v₀ : vals₀.length = base := by simp [vals₀, base, evalAlgGates_length]
      have hlayer := evalAlgGates_layer_spec (R := F) (S := MvPolynomial (Fin n) F)
        MvPolynomial.C MvPolynomial.X prods vals₀ (by rw [hlen_v₀]; exact hprods_valid_base)
        a.val (by simp only [prods, List.length_ofFn]; exact a.isLt)
      rw [← hlen_v₀, hlayer]
      simp only [prods, List.getElem_ofFn, IdealProofSystem.evalAlgGate]
      have hmin1 : (⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) =
          ⟨a.val + 1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hgetU : vals₀.getD (wu ⟨a.val + 1, by omega⟩) 0 =
          MvPolynomial.homogeneousComponent (a.val + 1) pu := by
        dsimp only [vals₀]
        rw [heq₀, evalAlgGates_append,
          evalAlgGates_prefix_getD _ _ _ ext₀ (by rw [evalAlgGates_length]; simp; exact hwu _)]
        exact hevu _
      have hgetV : vals₀.getD (acc₀.2.getD (k - a.val) 0) 0 =
          MvPolynomial.homogeneousComponent (k - a.val) q :=
        hvev₀ (k - a.val) (by omega)
      rw [hmin1, hgetU, hgetV]
    have hsWire_ev :
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] curGs₁).getD sWire 0 =
          ∑ a ∈ Finset.range (k + 1),
            MvPolynomial.homogeneousComponent (a + 1) pu *
              MvPolynomial.homogeneousComponent (k - a) q := by
      dsimp only [curGs₁, sWire]
      rw [hevSum _ rfl]
      simp only [prodWires, List.map_ofFn]
      have hmap : (List.ofFn fun a : Fin (k + 1) =>
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (acc₀.1 ++ prods)).getD (base + a.val) 0) =
          List.ofFn fun a : Fin (k + 1) =>
            MvPolynomial.homogeneousComponent (a.val + 1) pu *
              MvPolynomial.homogeneousComponent (k - a.val) q := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_ofFn]
          exact hev_prods ⟨idx, by simpa using h1⟩
      change (List.ofFn fun a : Fin (k + 1) =>
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
            (acc₀.1 ++ prods)).getD (base + a.val) 0).sum = _
      rw [hmap, List.sum_ofFn]
      exact Fin.sum_univ_eq_sum_range (fun a =>
        MvPolynomial.homogeneousComponent (a + 1) pu * MvPolynomial.homogeneousComponent (k - a) q)
        (k + 1)
    have hq_rec : MvPolynomial.homogeneousComponent (k + 1) q =
        MvPolynomial.C (-c₀Inv) *
          ∑ a ∈ Finset.range (k + 1),
            MvPolynomial.homogeneousComponent (a + 1) pu *
              MvPolynomial.homogeneousComponent (k - a) q := by
      have hk1 := hq (k + 1) (by omega)
      rw [homogeneousComponent_mul_full, Finset.sum_range_succ', Nat.sub_zero,
        MvPolynomial.homogeneousComponent_zero, homogeneousComponent_one_eq] at hk1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hk1
      have hshift : ∀ a ∈ Finset.range (k + 1),
          MvPolynomial.homogeneousComponent (a + 1) pu *
            MvPolynomial.homogeneousComponent (k + 1 - (a + 1)) q =
          MvPolynomial.homogeneousComponent (a + 1) pu *
            MvPolynomial.homogeneousComponent (k - a) q := by
        intro a _
        rw [Nat.succ_sub_succ k a]
      rw [Finset.sum_congr rfl hshift] at hk1
      have hlin : MvPolynomial.C c₀ * MvPolynomial.homogeneousComponent (k + 1) q =
          -(∑ a ∈ Finset.range (k + 1),
            MvPolynomial.homogeneousComponent (a + 1) pu *
              MvPolynomial.homogeneousComponent (k - a) q) := eq_neg_of_add_eq_zero_right hk1
      calc
        MvPolynomial.homogeneousComponent (k + 1) q =
            1 * MvPolynomial.homogeneousComponent (k + 1) q := (one_mul _).symm
        _ = (MvPolynomial.C c₀Inv * MvPolynomial.C c₀) *
              MvPolynomial.homogeneousComponent (k + 1) q := by
            rw [← map_mul, hc0Inv_eq, inv_mul_cancel₀ hc0, map_one]
        _ = MvPolynomial.C c₀Inv *
              (MvPolynomial.C c₀ * MvPolynomial.homogeneousComponent (k + 1) q) := mul_assoc _ _ _
        _ = MvPolynomial.C (-c₀Inv) *
              ∑ a ∈ Finset.range (k + 1),
                MvPolynomial.homogeneousComponent (a + 1) pu *
                  MvPolynomial.homogeneousComponent (k - a) q := by
            rw [hlin, map_neg, mul_neg, neg_mul]
    refine ⟨ext₀ ++ (prods ++ extSum ++ tail2), heq_final, hlen_final, hval_final,
      by simp [hvlen₀], ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k + 1
      · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
        have := hvbnd₀ i hik
        have hlt : acc₀.2.getD i 0 < curGs₁.length := by
          rw [heqSum, List.length_append, List.length_append]
          omega
        omega
      · have hieq : i = k + 1 := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        simp
    · intro i hi
      by_cases hik : i < k + 1
      · rw [strassen_getD_append_left _ _ _ _ (by omega), evalAlgGates_append,
          evalAlgGates_prefix_getD _ _ _ tail2 (by
            rw [evalAlgGates_length]
            simp only [List.length_nil, Nat.zero_add]
            rw [heqSum, List.length_append, List.length_append]
            have := hvbnd₀ i hik
            omega)]
        rw [heqSum, List.append_assoc, evalAlgGates_append,
          evalAlgGates_prefix_getD _ _ _ (prods ++ extSum) (by
            rw [evalAlgGates_length]; simp; exact hvbnd₀ i hik)]
        exact hvev₀ i hik
      · have hieq : i = k + 1 := by omega
        subst hieq
        rw [strassen_getD_append_right _ _ _ _ (by omega), hvlen₀, Nat.sub_self]
        simp only [List.getD_cons_zero, evalAlgGates_append]
        set vals₁ := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] curGs₁
        have hv1len : vals₁.length = negWire := by simp [vals₁, negWire, evalAlgGates_length]
        have htail_ev : (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X vals₁ tail2).getD
            (negWire + 1) 0 =
            MvPolynomial.C (-c₀Inv) * vals₁.getD sWire 0 := by
          simp only [tail2, IdealProofSystem.evalAlgGates, IdealProofSystem.evalAlgGate]
          have h1 : (vals₁ ++ [MvPolynomial.C (-c₀Inv)]).getD negWire 0 = MvPolynomial.C (-c₀Inv) := by
            rw [strassen_getD_append_right vals₁ _ negWire 0 (by omega), hv1len, Nat.sub_self]
            rfl
          have h2 : (vals₁ ++ [MvPolynomial.C (-c₀Inv)]).getD sWire 0 = vals₁.getD sWire 0 :=
            strassen_getD_append_left vals₁ _ sWire 0 (by rw [hv1len]; exact houtSum)
          rw [h1, h2]
          have hlen2 : (vals₁ ++ [MvPolynomial.C (-c₀Inv)]).length = negWire + 1 := by
            simp [hv1len]
          rw [strassen_getD_append_right (vals₁ ++ [MvPolynomial.C (-c₀Inv)]) _ (negWire + 1) 0
            (by omega), hlen2, Nat.sub_self]
          rfl
        rw [htail_ev]
        change MvPolynomial.C (-c₀Inv) *
            (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] curGs₁).getD sWire 0 = _
        rw [hsWire_ev, hq_rec]

private lemma strassenElimDivAux_spec {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat) :
    ∀ (gs : List (CommDivGate F n)) (cs : List F)
      (outGs : List (IdealProofSystem.AlgGate F n)) (wMap : List (Fin (d + 1) → Nat))
      (accVals finalVals : List (MvPolynomial (Fin n) F)),
      cs.length = accVals.length →
      wMap.length = accVals.length →
      (∀ i < accVals.length, cs.getD i 0 = (accVals.getD i 0).coeff 0) →
      IdealProofSystem.algGatesValid 0 outGs = true →
      (∀ i < accVals.length, ∀ k : Fin (d + 1), wMap.getD i (fun _ => 0) k < outGs.length) →
      (∀ i < accVals.length, ∀ k : Fin (d + 1),
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] outGs).getD
            (wMap.getD i (fun _ => 0) k) 0 =
          MvPolynomial.homogeneousComponent k.val (accVals.getD i 0)) →
      commDivGatesValidFrom accVals.length gs = true →
      (evalCommOriginWires? gs cs).isSome = true →
      EvalCommModDeg d accVals gs finalVals →
      let res := strassenElimDivAux d gs cs outGs wMap
      ∃ extGs : List (IdealProofSystem.AlgGate F n),
        res.1 = outGs ++ extGs ∧
        extGs.length ≤ gs.length * (2 * (d + 1) ^ 2 + 1) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = finalVals.length ∧
        (∀ i < finalVals.length, ∀ k : Fin (d + 1), res.2.getD i (fun _ => 0) k < res.1.length) ∧
        (∀ i < finalVals.length, ∀ k : Fin (d + 1),
          (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res.1).getD
              (res.2.getD i (fun _ => 0) k) 0 =
            MvPolynomial.homogeneousComponent k.val (finalVals.getD i 0)) := by
  intro gs
  induction gs with
  | nil =>
    intro cs outGs wMap accVals finalVals hcsLen hwLen _ hval hwbnd hwev _ _ heval
    cases heval
    refine ⟨[], by simp [strassenElimDivAux], by simp, hval, hwLen, hwbnd, hwev⟩
  | cons g gs ih =>
    intro cs outGs wMap accVals finalVals hcsLen hwLen hc0 hval hwbnd hwev hgval horig heval
    simp only [commDivGatesValidFrom, Bool.and_eq_true] at hgval
    rcases hgval with ⟨hg_v, hgs_v⟩
    cases g with
    | const c =>
      cases heval with
      | const _ _ _ _ heval_tail =>
        let base := outGs.length
        let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
          if k.val = 0 then IdealProofSystem.AlgGate.const c else .const (0 : F)
        have hlayer_base : ∀ (k : Nat) (hk : k < layer.length), (layer[k]'hk).valid base = true := by
          intro k hk
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> simp [IdealProofSystem.AlgGate.valid]
        have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
          algGatesValid_add_range outGs hval layer fun k hk =>
            algGate_valid_mono (Nat.le_add_right base k) (hlayer_base k hk)
        have hcs' : ∀ i < (accVals ++ [MvPolynomial.C c]).length,
            (cs ++ [c]).getD i 0 = ((accVals ++ [MvPolynomial.C c]).getD i 0).coeff 0 := by
          intro i hi
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hc0 i hlt
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right cs [c] accVals.length 0 (by omega),
              strassen_getD_append_right accVals _ accVals.length 0 le_rfl, hcsLen, Nat.sub_self]
            simp
        have hwbnd' : ∀ i < (accVals ++ [MvPolynomial.C c]).length, ∀ k : Fin (d + 1),
            (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
              (outGs ++ layer).length := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
            exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
            simp [base, layer]; omega
        have hwev' : ∀ i < (accVals ++ [MvPolynomial.C c]).length, ∀ k : Fin (d + 1),
            (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] (outGs ++ layer)).getD
                ((wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k) 0 =
              MvPolynomial.homogeneousComponent k.val ((accVals ++ [MvPolynomial.C c]).getD i 0) := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), evalAlgGates_append,
              evalAlgGates_prefix_getD _ _ _ layer (by
                rw [evalAlgGates_length]; simp; exact hwbnd i hlt k),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hwev i hlt k
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self,
              strassen_getD_append_right _ _ _ _ le_rfl, Nat.sub_self, evalAlgGates_append]
            set vals := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] outGs
            have hvlen : vals.length = base := by simp [vals, base, evalAlgGates_length]
            have hlay := evalAlgGates_layer_spec (R := F) (S := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X layer vals (by rw [hvlen]; exact hlayer_base) k.val
              (by simp [layer]; omega)
            simp only [List.getD_cons_zero] at hlay ⊢
            rw [← hvlen, hlay]
            simp only [layer, List.getElem_ofFn, homogeneousComponent_C_eq]
            split_ifs <;> simp [IdealProofSystem.evalAlgGate]
        obtain ⟨extTail, heqTail, hlenTail, hvalTail, hwlenTail, hwbndTail, hwevTail⟩ :=
          ih (cs ++ [c]) (outGs ++ layer)
            (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
            (accVals ++ [MvPolynomial.C c]) finalVals
            (by simp [hcsLen]) (by simp [hwLen]) hcs' hlayer_val hwbnd' hwev'
            (by simpa [List.length_append] using hgs_v) horig heval_tail
        refine ⟨layer ++ extTail, ?_, ?_, hvalTail, hwlenTail, hwbndTail, hwevTail⟩
        · change (strassenElimDivAux d gs (cs ++ [c]) (outGs ++ layer) _).1 = _
          rw [heqTail, List.append_assoc]
        · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
          have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
          nlinarith
    | var v =>
      cases heval with
      | var _ _ _ _ heval_tail =>
        let base := outGs.length
        let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
          if k.val = 1 then (IdealProofSystem.AlgGate.var v : IdealProofSystem.AlgGate F n)
          else .const (0 : F)
        have hlayer_base : ∀ (k : Nat) (hk : k < layer.length), (layer[k]'hk).valid base = true := by
          intro k hk
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> simp [IdealProofSystem.AlgGate.valid]
        have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
          algGatesValid_add_range outGs hval layer fun k hk =>
            algGate_valid_mono (Nat.le_add_right base k) (hlayer_base k hk)
        have hcs' : ∀ i < (accVals ++ [MvPolynomial.X v]).length,
            (cs ++ [0]).getD i 0 = ((accVals ++ [MvPolynomial.X v]).getD i 0).coeff 0 := by
          intro i hi
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hc0 i hlt
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right cs [0] accVals.length 0 (by omega),
              strassen_getD_append_right accVals _ accVals.length 0 le_rfl, hcsLen, Nat.sub_self]
            simp
        have hwbnd' : ∀ i < (accVals ++ [MvPolynomial.X v]).length, ∀ k : Fin (d + 1),
            (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
              (outGs ++ layer).length := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
            exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
            simp [base, layer]; omega
        have hwev' : ∀ i < (accVals ++ [MvPolynomial.X v]).length, ∀ k : Fin (d + 1),
            (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] (outGs ++ layer)).getD
                ((wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k) 0 =
              MvPolynomial.homogeneousComponent k.val ((accVals ++ [MvPolynomial.X v]).getD i 0) := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), evalAlgGates_append,
              evalAlgGates_prefix_getD _ _ _ layer (by
                rw [evalAlgGates_length]; simp; exact hwbnd i hlt k),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hwev i hlt k
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self,
              strassen_getD_append_right _ _ _ _ le_rfl, Nat.sub_self, evalAlgGates_append]
            set vals := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] outGs
            have hvlen : vals.length = base := by simp [vals, base, evalAlgGates_length]
            have hlay := evalAlgGates_layer_spec (R := F) (S := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X layer vals (by rw [hvlen]; exact hlayer_base) k.val
              (by simp [layer]; omega)
            simp only [List.getD_cons_zero] at hlay ⊢
            rw [← hvlen, hlay]
            simp only [layer, List.getElem_ofFn, homogeneousComponent_X_eq]
            split_ifs <;> simp [IdealProofSystem.evalAlgGate]
        obtain ⟨extTail, heqTail, hlenTail, hvalTail, hwlenTail, hwbndTail, hwevTail⟩ :=
          ih (cs ++ [0]) (outGs ++ layer)
            (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
            (accVals ++ [MvPolynomial.X v]) finalVals
            (by simp [hcsLen]) (by simp [hwLen]) hcs' hlayer_val hwbnd' hwev'
            (by simpa [List.length_append] using hgs_v) horig heval_tail
        refine ⟨layer ++ extTail, ?_, ?_, hvalTail, hwlenTail, hwbndTail, hwevTail⟩
        · change (strassenElimDivAux d gs (cs ++ [0]) (outGs ++ layer) _).1 = _
          rw [heqTail, List.append_assoc]
        · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
          have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
          nlinarith
    | add u w =>
      cases heval with
      | add _ _ _ _ _ heval_tail =>
        simp only [CommDivGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_v
        let base := outGs.length
        let wu := wMap.getD u (fun _ => 0)
        let ww := wMap.getD w (fun _ => 0)
        let layer : List (IdealProofSystem.AlgGate F n) :=
          List.ofFn fun k : Fin (d + 1) => IdealProofSystem.AlgGate.add (wu k) (ww k)
        have hlayer_base : ∀ (k : Nat) (hk : k < layer.length), (layer[k]'hk).valid base = true := by
          intro k hk
          simp only [layer, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨hwbnd u hg_v.1 _, hwbnd w hg_v.2 _⟩
        have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
          algGatesValid_add_range outGs hval layer fun k hk =>
            algGate_valid_mono (Nat.le_add_right base k) (hlayer_base k hk)
        have hcs' : ∀ i < (accVals ++ [accVals.getD u 0 + accVals.getD w 0]).length,
            (cs ++ [cs.getD u 0 + cs.getD w 0]).getD i 0 =
              ((accVals ++ [accVals.getD u 0 + accVals.getD w 0]).getD i 0).coeff 0 := by
          intro i hi
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hc0 i hlt
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right cs _ accVals.length 0 (by omega),
              strassen_getD_append_right accVals _ accVals.length 0 le_rfl, hcsLen, Nat.sub_self]
            simp only [List.getD_cons_zero]
            rw [hc0 u hg_v.1, hc0 w hg_v.2, ← MvPolynomial.constantCoeff_eq,
              ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq, map_add]
        have hwbnd' : ∀ i < (accVals ++ [accVals.getD u 0 + accVals.getD w 0]).length,
            ∀ k : Fin (d + 1),
              (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
                (outGs ++ layer).length := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
            exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
            simp [base, layer]; omega
        have hwev' : ∀ i < (accVals ++ [accVals.getD u 0 + accVals.getD w 0]).length,
            ∀ k : Fin (d + 1),
              (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] (outGs ++ layer)).getD
                  ((wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k) 0 =
                MvPolynomial.homogeneousComponent k.val
                  ((accVals ++ [accVals.getD u 0 + accVals.getD w 0]).getD i 0) := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), evalAlgGates_append,
              evalAlgGates_prefix_getD _ _ _ layer (by
                rw [evalAlgGates_length]; simp; exact hwbnd i hlt k),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hwev i hlt k
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self,
              strassen_getD_append_right _ _ _ _ le_rfl, Nat.sub_self, evalAlgGates_append]
            set vals := IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] outGs
            have hvlen : vals.length = base := by simp [vals, base, evalAlgGates_length]
            have hlay := evalAlgGates_layer_spec (R := F) (S := MvPolynomial (Fin n) F)
              MvPolynomial.C MvPolynomial.X layer vals (by rw [hvlen]; exact hlayer_base) k.val
              (by simp [layer]; omega)
            simp only [List.getD_cons_zero] at hlay ⊢
            rw [← hvlen, hlay]
            simp only [layer, List.getElem_ofFn, IdealProofSystem.evalAlgGate]
            rw [show vals.getD (wu k) 0 = MvPolynomial.homogeneousComponent k.val (accVals.getD u 0)
              from hwev u hg_v.1 k]
            rw [show vals.getD (ww k) 0 = MvPolynomial.homogeneousComponent k.val (accVals.getD w 0)
              from hwev w hg_v.2 k]
            rw [map_add]
        obtain ⟨extTail, heqTail, hlenTail, hvalTail, hwlenTail, hwbndTail, hwevTail⟩ :=
          ih (cs ++ [cs.getD u 0 + cs.getD w 0]) (outGs ++ layer)
            (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
            (accVals ++ [accVals.getD u 0 + accVals.getD w 0]) finalVals
            (by simp [hcsLen]) (by simp [hwLen]) hcs' hlayer_val hwbnd' hwev'
            (by simpa [List.length_append] using hgs_v) horig heval_tail
        refine ⟨layer ++ extTail, ?_, ?_, hvalTail, hwlenTail, hwbndTail, hwevTail⟩
        · change (strassenElimDivAux d gs (cs ++ [cs.getD u 0 + cs.getD w 0])
            (outGs ++ layer) _).1 = _
          rw [heqTail, List.append_assoc]
        · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
          have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
          nlinarith
    | mul u w =>
      cases heval with
      | mul _ _ _ _ _ heval_tail =>
        simp only [CommDivGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_v
        obtain ⟨extMul, heqMul, hlenMul, hvalMul, hvlenMul, hvbndMul, hvevMul⟩ :=
          strassen_mul_step d (wMap.getD u (fun _ => 0)) (wMap.getD w (fun _ => 0))
            (accVals.getD u 0) (accVals.getD w 0) outGs hval
            (hwbnd u hg_v.1) (hwbnd w hg_v.2) (hwev u hg_v.1) (hwev w hg_v.2) (d + 1) le_rfl
        set resM := (List.range (d + 1)).foldl
          (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
            let curGs := acc.1
            let base := curGs.length
            let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
              IdealProofSystem.AlgGate.mul
                (wMap.getD u (fun _ => 0)
                  ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
                (wMap.getD w (fun _ => 0)
                  ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
            let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
            let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
            (curGs₂, acc.2 ++ [sumW]))
          (outGs, [])
        have hcs' : ∀ i < (accVals ++ [accVals.getD u 0 * accVals.getD w 0]).length,
            (cs ++ [cs.getD u 0 * cs.getD w 0]).getD i 0 =
              ((accVals ++ [accVals.getD u 0 * accVals.getD w 0]).getD i 0).coeff 0 := by
          intro i hi
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hc0 i hlt
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right cs _ accVals.length 0 (by omega),
              strassen_getD_append_right accVals _ accVals.length 0 le_rfl, hcsLen, Nat.sub_self]
            simp only [List.getD_cons_zero]
            rw [hc0 u hg_v.1, hc0 w hg_v.2, ← MvPolynomial.constantCoeff_eq,
              ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq, map_mul]
        have hwbnd' : ∀ i < (accVals ++ [accVals.getD u 0 * accVals.getD w 0]).length,
            ∀ k : Fin (d + 1),
              (wMap ++ [(fun k => resM.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
                resM.1.length := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), heqMul, List.length_append]
            exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
            exact hvbndMul k.val k.isLt
        have hwev' : ∀ i < (accVals ++ [accVals.getD u 0 * accVals.getD w 0]).length,
            ∀ k : Fin (d + 1),
              (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] resM.1).getD
                  ((wMap ++ [(fun k => resM.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i
                    (fun _ => 0) k) 0 =
                MvPolynomial.homogeneousComponent k.val
                  ((accVals ++ [accVals.getD u 0 * accVals.getD w 0]).getD i 0) := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), heqMul, evalAlgGates_append,
              evalAlgGates_prefix_getD _ _ _ extMul (by
                rw [evalAlgGates_length]; simp; exact hwbnd i hlt k),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hwev i hlt k
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self,
              strassen_getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            exact hvevMul k.val k.isLt
        obtain ⟨extTail, heqTail, hlenTail, hvalTail, hwlenTail, hwbndTail, hwevTail⟩ :=
          ih (cs ++ [cs.getD u 0 * cs.getD w 0]) resM.1
            (wMap ++ [(fun k => resM.2.getD k.val 0 : Fin (d + 1) → Nat)])
            (accVals ++ [accVals.getD u 0 * accVals.getD w 0]) finalVals
            (by simp [hcsLen]) (by simp [hwLen]) hcs' hvalMul hwbnd' hwev'
            (by simpa [List.length_append] using hgs_v) horig heval_tail
        refine ⟨extMul ++ extTail, ?_, ?_, hvalTail, hwlenTail, hwbndTail, hwevTail⟩
        · change (strassenElimDivAux d gs (cs ++ [cs.getD u 0 * cs.getD w 0]) resM.1 _).1 = _
          rw [heqTail, heqMul, List.append_assoc]
        · simp only [List.length_cons, List.length_append]
          have h1 : (d + 1) * (2 * (d + 1)) ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
          nlinarith
    | inv u =>
      cases heval with
      | inv _ q _ _ _ hc0_nz hq_inv heval_tail =>
        simp only [CommDivGate.valid, decide_eq_true_eq] at hg_v
        have hc0_eq : cs.getD u 0 = (accVals.getD u 0).coeff 0 := hc0 u hg_v
        have hcs_nz : cs.getD u 0 ≠ 0 := hc0_eq ▸ hc0_nz
        simp only [evalCommOriginWires?, hcs_nz, ↓reduceIte] at horig
        obtain ⟨extInv, heqInv, hlenInv, hvalInv, hvlenInv, hvbndInv, hvevInv⟩ :=
          strassen_inv_step d (wMap.getD u (fun _ => 0)) (accVals.getD u 0) q hc0_nz hq_inv
            outGs hval (hwbnd u hg_v) (hwev u hg_v) d le_rfl
        let c₀Inv := if cs.getD u 0 = 0 then (0 : F) else (cs.getD u 0)⁻¹
        have hc₀_inv_eq : c₀Inv = q.coeff 0 := by
          have h0 := hq_inv 0 (Nat.zero_le d)
          rw [homogeneousComponent_mul_full, Finset.sum_range_one, Nat.sub_zero,
            MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_zero,
            homogeneousComponent_one_eq, ← map_mul] at h0
          simp only [↓reduceIte] at h0
          have hc : (accVals.getD u 0).coeff 0 * q.coeff 0 = 1 := by
            have := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff 0) h0
            simpa using this
          have hq_val : q.coeff 0 = ((accVals.getD u 0).coeff 0)⁻¹ := by
            calc
              q.coeff 0 = 1 * q.coeff 0 := (one_mul _).symm
              _ = (((accVals.getD u 0).coeff 0)⁻¹ * (accVals.getD u 0).coeff 0) * q.coeff 0 := by
                  rw [inv_mul_cancel₀ hc0_nz]
              _ = ((accVals.getD u 0).coeff 0)⁻¹ * ((accVals.getD u 0).coeff 0 * q.coeff 0) :=
                  mul_assoc _ _ _
              _ = ((accVals.getD u 0).coeff 0)⁻¹ := by rw [hc, mul_one]
          dsimp only [c₀Inv]
          rw [hc0_eq, hq_val]
          simp only [hc0_nz, ↓reduceIte]
        let invFn : (List (IdealProofSystem.AlgGate F n) × List Nat) → Nat →
            List (IdealProofSystem.AlgGate F n) × List Nat := fun acc k =>
          let curGs := acc.1
          let curVs := acc.2
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wMap.getD u (fun _ => 0)
                ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (curVs.getD (k - a.val) 0)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
          let negWire := curGs₁.length
          let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
          (curGs₂, curVs ++ [negWire + 1])
        let resI := (List.range d).foldl invFn (outGs ++ [.const c₀Inv], [outGs.length])
        have hresI_pair : resI = (List.range d).foldl
            (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
              let curGs := acc.1
              let curVs := acc.2
              let base := curGs.length
              let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
                IdealProofSystem.AlgGate.mul
                  (wMap.getD u (fun _ => 0)
                    ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
                  (curVs.getD (k - a.val) 0)
              let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
              let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
              let negWire := curGs₁.length
              let curGs₂ := curGs₁ ++ [.const (-(if (accVals.getD u 0).coeff 0 = 0 then (0 : F)
                else ((accVals.getD u 0).coeff 0)⁻¹)), .mul negWire sWire]
              (curGs₂, curVs ++ [negWire + 1]))
            (outGs ++ [.const (if (accVals.getD u 0).coeff 0 = 0 then (0 : F)
              else ((accVals.getD u 0).coeff 0)⁻¹)], [outGs.length]) := by
          dsimp only [resI, invFn, c₀Inv]
          rw [hc0_eq]
        have hc₀_cs : c₀Inv = (cs.getD u 0)⁻¹ := by simp only [c₀Inv, hcs_nz, ↓reduceIte]
        have hcs' : ∀ i < (accVals ++ [q]).length,
            (cs ++ [c₀Inv]).getD i 0 = ((accVals ++ [q]).getD i 0).coeff 0 := by
          intro i hi
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hc0 i hlt
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right cs [c₀Inv] accVals.length 0 (by omega),
              strassen_getD_append_right accVals _ accVals.length 0 le_rfl, hcsLen, Nat.sub_self]
            simpa using hc₀_inv_eq
        have heqInv' : resI.1 = outGs ++ extInv := hresI_pair ▸ heqInv
        have hvalInv' : IdealProofSystem.algGatesValid 0 resI.1 = true := hresI_pair ▸ hvalInv
        have hvbndInv' : ∀ i < d + 1, resI.2.getD i 0 < resI.1.length := hresI_pair ▸ hvbndInv
        have hvevInv' : ∀ i < d + 1,
            (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] resI.1).getD
                (resI.2.getD i 0) 0 =
              MvPolynomial.homogeneousComponent i q := hresI_pair ▸ hvevInv
        have hwbnd' : ∀ i < (accVals ++ [q]).length, ∀ k : Fin (d + 1),
            (wMap ++ [(fun k => resI.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
              resI.1.length := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), heqInv', List.length_append]
            exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
            exact hvbndInv' k.val k.isLt
        have hwev' : ∀ i < (accVals ++ [q]).length, ∀ k : Fin (d + 1),
            (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] resI.1).getD
                ((wMap ++ [(fun k => resI.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i
                  (fun _ => 0) k) 0 =
              MvPolynomial.homogeneousComponent k.val ((accVals ++ [q]).getD i 0) := by
          intro i hi k
          by_cases hlt : i < accVals.length
          · rw [strassen_getD_append_left _ _ _ _ (by omega), heqInv', evalAlgGates_append,
              evalAlgGates_prefix_getD _ _ _ extInv (by
                rw [evalAlgGates_length]; simp; exact hwbnd i hlt k),
              strassen_getD_append_left _ _ _ _ hlt]
            exact hwev i hlt k
          · have hieq : i = accVals.length := by simp at hi; omega
            subst hieq
            rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self,
              strassen_getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            exact hvevInv' k.val k.isLt
        obtain ⟨extTail, heqTail, hlenTail, hvalTail, hwlenTail, hwbndTail, hwevTail⟩ :=
          ih (cs ++ [c₀Inv]) resI.1
            (wMap ++ [(fun k => resI.2.getD k.val 0 : Fin (d + 1) → Nat)])
            (accVals ++ [q]) finalVals
            (by simp [hcsLen]) (by simp [hwLen]) hcs' hvalInv' hwbnd' hwev'
            (by simpa [List.length_append] using hgs_v) (hc₀_cs.symm ▸ horig) heval_tail
        refine ⟨extInv ++ extTail, ?_, ?_, hvalTail, hwlenTail, hwbndTail, hwevTail⟩
        · change (strassenElimDivAux d gs (cs ++ [c₀Inv]) resI.1 _).1 = _
          rw [heqTail, heqInv', List.append_assoc]
        · simp only [List.length_cons, List.length_append]
          have h1 : 1 + d * (2 * (d + 1) + 1) ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
          nlinarith

private lemma strassenElimDivAux_wf_len {F : Type} [Field F] [DecidableEq F] {n : Nat} (d : Nat) :
    ∀ (gs : List (CommDivGate F n)) (cs : List F)
      (outGs : List (IdealProofSystem.AlgGate F n)) (wMap : List (Fin (d + 1) → Nat)),
      IdealProofSystem.algGatesValid 0 outGs = true →
      wMap.length = cs.length →
      (∀ i < cs.length, ∀ k : Fin (d + 1), wMap.getD i (fun _ => 0) k < outGs.length) →
      commDivGatesValidFrom cs.length gs = true →
      let res := strassenElimDivAux d gs cs outGs wMap
      ∃ ext : List (IdealProofSystem.AlgGate F n),
        res.1 = outGs ++ ext ∧
        ext.length ≤ gs.length * (2 * (d + 1) ^ 2 + 1) ∧
        IdealProofSystem.algGatesValid 0 res.1 = true ∧
        res.2.length = cs.length + gs.length ∧
        (∀ i < cs.length + gs.length, ∀ k : Fin (d + 1),
          res.2.getD i (fun _ => 0) k < res.1.length) := by
  intro gs
  induction gs with
  | nil =>
    intro cs outGs wMap hval hwLen hwbnd _
    exact ⟨[], by simp [strassenElimDivAux], by simp, hval,
      by simpa [strassenElimDivAux] using hwLen, hwbnd⟩
  | cons g gs ih =>
    intro cs outGs wMap hval hwLen hwbnd hgval
    simp only [commDivGatesValidFrom, Bool.and_eq_true] at hgval
    rcases hgval with ⟨hg_v, hgs_v⟩
    cases g with
    | const c =>
      let base := outGs.length
      let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 0 then IdealProofSystem.AlgGate.const c else .const (0 : F)
      have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
        algGatesValid_add_range outGs hval layer fun k hk => by
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> simp [IdealProofSystem.AlgGate.valid]
      have hwbnd' : ∀ i < (cs ++ [c]).length, ∀ k : Fin (d + 1),
          (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
            (outGs ++ layer).length := by
        intro i hi k
        by_cases hlt : i < cs.length
        · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
          exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
        · have hieq : i = cs.length := by simp at hi; omega
          subst hieq
          rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
          simp [base, layer]; omega
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hwbndT⟩ :=
        ih (cs ++ [c]) (outGs ++ layer) (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
          hlayer_val (by simp [hwLen]) hwbnd' (by simpa [List.length_append] using hgs_v)
      refine ⟨layer ++ extT, ?_, ?_, hvalT,
        by rw [strassenElimDivAux]; rw [hwlenT]; simp; omega,
        fun i hi k => by rw [strassenElimDivAux]; exact hwbndT i (by simp at hi ⊢; omega) k⟩
      · change (strassenElimDivAux d gs (cs ++ [c]) (outGs ++ layer) _).1 = _
        rw [heqT, List.append_assoc]
      · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
        have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
        nlinarith
    | var v =>
      let base := outGs.length
      let layer : List (IdealProofSystem.AlgGate F n) := List.ofFn fun k : Fin (d + 1) =>
        if k.val = 1 then (IdealProofSystem.AlgGate.var v : IdealProofSystem.AlgGate F n)
        else .const (0 : F)
      have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
        algGatesValid_add_range outGs hval layer fun k hk => by
          simp only [layer, List.getElem_ofFn]
          split_ifs <;> simp [IdealProofSystem.AlgGate.valid]
      have hwbnd' : ∀ i < (cs ++ [0]).length, ∀ k : Fin (d + 1),
          (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
            (outGs ++ layer).length := by
        intro i hi k
        by_cases hlt : i < cs.length
        · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
          exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
        · have hieq : i = cs.length := by simp at hi; omega
          subst hieq
          rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
          simp [base, layer]; omega
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hwbndT⟩ :=
        ih (cs ++ [0]) (outGs ++ layer) (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
          hlayer_val (by simp [hwLen]) hwbnd' (by simpa [List.length_append] using hgs_v)
      refine ⟨layer ++ extT, ?_, ?_, hvalT,
        by rw [strassenElimDivAux]; rw [hwlenT]; simp; omega,
        fun i hi k => by rw [strassenElimDivAux]; exact hwbndT i (by simp at hi ⊢; omega) k⟩
      · change (strassenElimDivAux d gs (cs ++ [0]) (outGs ++ layer) _).1 = _
        rw [heqT, List.append_assoc]
      · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
        have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
        nlinarith
    | add u w =>
      simp only [CommDivGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_v
      let base := outGs.length
      let wu := wMap.getD u (fun _ => 0)
      let ww := wMap.getD w (fun _ => 0)
      let layer : List (IdealProofSystem.AlgGate F n) :=
        List.ofFn fun k : Fin (d + 1) => IdealProofSystem.AlgGate.add (wu k) (ww k)
      have hlayer_val : IdealProofSystem.algGatesValid 0 (outGs ++ layer) = true :=
        algGatesValid_add_range outGs hval layer fun k hk => by
          simp only [layer, List.getElem_ofFn, IdealProofSystem.AlgGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨lt_of_lt_of_le (hwbnd u hg_v.1 _) (Nat.le_add_right _ _),
            lt_of_lt_of_le (hwbnd w hg_v.2 _) (Nat.le_add_right _ _)⟩
      have hwbnd' : ∀ i < (cs ++ [cs.getD u 0 + cs.getD w 0]).length, ∀ k : Fin (d + 1),
          (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
            (outGs ++ layer).length := by
        intro i hi k
        by_cases hlt : i < cs.length
        · rw [strassen_getD_append_left _ _ _ _ (by omega), List.length_append]
          exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
        · have hieq : i = cs.length := by simp at hi; omega
          subst hieq
          rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
          simp [base, layer]; omega
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hwbndT⟩ :=
        ih (cs ++ [cs.getD u 0 + cs.getD w 0]) (outGs ++ layer)
          (wMap ++ [(fun k => base + k.val : Fin (d + 1) → Nat)])
          hlayer_val (by simp [hwLen]) hwbnd' (by simpa [List.length_append] using hgs_v)
      refine ⟨layer ++ extT, ?_, ?_, hvalT,
        by rw [strassenElimDivAux]; rw [hwlenT]; simp; omega,
        fun i hi k => by rw [strassenElimDivAux]; exact hwbndT i (by simp at hi ⊢; omega) k⟩
      · change (strassenElimDivAux d gs (cs ++ [cs.getD u 0 + cs.getD w 0]) (outGs ++ layer) _).1 = _
        rw [heqT, List.append_assoc]
      · simp only [List.length_cons, List.length_append, layer, List.length_ofFn]
        have h1 : d + 1 ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
        nlinarith
    | mul u w =>
      simp only [CommDivGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg_v
      obtain ⟨extMul, heqMul, hlenMul, hvalMul, hvlenMul, hvbndMul⟩ :=
        strassen_mul_wf_step d (wMap.getD u (fun _ => 0)) (wMap.getD w (fun _ => 0))
          outGs hval (hwbnd u hg_v.1) (hwbnd w hg_v.2) (d + 1) le_rfl
      set resM := (List.range (d + 1)).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wMap.getD u (fun _ => 0)
                ⟨min a.val d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (wMap.getD w (fun _ => 0)
                ⟨min (k - a.val) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₂, sumW) := emitSumWires (curGs ++ prods) prodWires
          (curGs₂, acc.2 ++ [sumW]))
        (outGs, [])
      have hwbnd' : ∀ i < (cs ++ [cs.getD u 0 * cs.getD w 0]).length, ∀ k : Fin (d + 1),
          (wMap ++ [(fun k => resM.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
            resM.1.length := by
        intro i hi k
        by_cases hlt : i < cs.length
        · rw [strassen_getD_append_left _ _ _ _ (by omega), heqMul, List.length_append]
          exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
        · have hieq : i = cs.length := by simp at hi; omega
          subst hieq
          rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
          exact hvbndMul k.val k.isLt
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hwbndT⟩ :=
        ih (cs ++ [cs.getD u 0 * cs.getD w 0]) resM.1
          (wMap ++ [(fun k => resM.2.getD k.val 0 : Fin (d + 1) → Nat)])
          hvalMul (by simp [hwLen]) hwbnd' (by simpa [List.length_append] using hgs_v)
      refine ⟨extMul ++ extT, ?_, ?_, hvalT,
        by rw [strassenElimDivAux]; rw [hwlenT]; simp; omega,
        fun i hi k => by rw [strassenElimDivAux]; exact hwbndT i (by simp at hi ⊢; omega) k⟩
      · change (strassenElimDivAux d gs (cs ++ [cs.getD u 0 * cs.getD w 0]) resM.1 _).1 = _
        rw [heqT, heqMul, List.append_assoc]
      · simp only [List.length_cons, List.length_append]
        have h1 : (d + 1) * (2 * (d + 1)) ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
        nlinarith
    | inv u =>
      simp only [CommDivGate.valid, decide_eq_true_eq] at hg_v
      let c₀ := cs.getD u 0
      let c₀Inv := if c₀ = 0 then (0 : F) else c₀⁻¹
      let wu := wMap.getD u (fun _ => 0)
      obtain ⟨extI, heqI, hlenI, hvalI, hvlenI, hvbndI⟩ :=
        strassen_inv_wf_step d wu c₀Inv outGs hval (hwbnd u hg_v) d le_rfl
      set resI := (List.range d).foldl
        (fun (acc : List (IdealProofSystem.AlgGate F n) × List Nat) k =>
          let curGs := acc.1
          let curVs := acc.2
          let base := curGs.length
          let prods : List (IdealProofSystem.AlgGate F n) := List.ofFn fun a : Fin (k + 1) =>
            IdealProofSystem.AlgGate.mul
              (wu ⟨min (a.val + 1) d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
              (curVs.getD (k - a.val) 0)
          let prodWires := List.ofFn fun a : Fin (k + 1) => base + a.val
          let (curGs₁, sWire) := emitSumWires (curGs ++ prods) prodWires
          let negWire := curGs₁.length
          let curGs₂ := curGs₁ ++ [.const (-c₀Inv), .mul negWire sWire]
          (curGs₂, curVs ++ [negWire + 1]))
        (outGs ++ [.const c₀Inv], [outGs.length])
      have hwbnd' : ∀ i < (cs ++ [c₀Inv]).length, ∀ k : Fin (d + 1),
          (wMap ++ [(fun k => resI.2.getD k.val 0 : Fin (d + 1) → Nat)]).getD i (fun _ => 0) k <
            resI.1.length := by
        intro i hi k
        by_cases hlt : i < cs.length
        · rw [strassen_getD_append_left _ _ _ _ (by omega), heqI, List.length_append]
          exact lt_of_lt_of_le (hwbnd i hlt k) (Nat.le_add_right _ _)
        · have hieq : i = cs.length := by simp at hi; omega
          subst hieq
          rw [strassen_getD_append_right _ _ _ _ (by omega), hwLen, Nat.sub_self]
          exact hvbndI k.val k.isLt
      obtain ⟨extT, heqT, hlenT, hvalT, hwlenT, hwbndT⟩ :=
        ih (cs ++ [c₀Inv]) resI.1 (wMap ++ [(fun k => resI.2.getD k.val 0 : Fin (d + 1) → Nat)])
          hvalI (by simp [hwLen]) hwbnd' (by simpa [List.length_append] using hgs_v)
      refine ⟨extI ++ extT, ?_, ?_, hvalT,
        by rw [strassenElimDivAux]; rw [hwlenT]; simp; omega,
        fun i hi k => by rw [strassenElimDivAux]; exact hwbndT i (by simp at hi ⊢; omega) k⟩
      · change (strassenElimDivAux d gs (cs ++ [c₀Inv]) resI.1 _).1 = _
        rw [heqT, heqI, List.append_assoc]
      · simp only [List.length_cons, List.length_append]
        have h1 : 1 + d * (2 * (d + 1) + 1) ≤ 2 * (d + 1) ^ 2 + 1 := by nlinarith
        nlinarith

/-- **Strassen (1973) Commutative Division Elimination (`strassen_comm_division_elimination`):**
For every `C : CommDivCircuit F n` defined at the origin (`C.DefinedAtOrigin = true`) and any
degree bound `d : Nat`:
1. `(strassenElimDiv C d)` is a well-formed, division-free `IdealProofSystem.AlgCircuit F n`
   whose gate count is bounded by `C.gates.length * (2 * (d + 1)^2 + 1) + (d + 2)`.
2. Whenever `C` computes a multivariate polynomial `P : MvPolynomial (Fin n) F` of
   `P.totalDegree ≤ d` modulo degree `> d` around `0` (`C.EvalModDeg d P`), the compiled
   division-free circuit equals `P` globally as a formal polynomial:
   `(strassenElimDiv C d).toMvPoly = P`, and `(strassenElimDiv C d).eval x = P.eval x` at
   *every* point `x : Fin n → F`. -/
theorem strassen_comm_division_elimination {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (C : CommDivCircuit F n) (d : Nat) (hDef : C.DefinedAtOrigin = true) :
    (strassenElimDiv C d).WellFormed = true ∧
    (strassenElimDiv C d).numGates ≤ C.gates.length * (2 * (d + 1) ^ 2 + 1) + (d + 2) ∧
    ∀ P : MvPolynomial (Fin n) F,
      P.totalDegree ≤ d → C.EvalModDeg d P →
      (strassenElimDiv C d).toMvPoly = P ∧
      ∀ x : Fin n → F, (strassenElimDiv C d).eval x = P.eval x := by
  simp only [CommDivCircuit.DefinedAtOrigin, CommDivCircuit.WellFormed, Bool.and_eq_true,
    decide_eq_true_eq, Option.isSome_iff_exists] at hDef
  rcases hDef with ⟨⟨hValid, hOut⟩, ⟨_, hOrig⟩⟩
  obtain ⟨ext1, heq1, hlen1, hval1, hwlen1, hwbnd1⟩ :=
    strassenElimDivAux_wf_len d C.gates [] [] [] rfl rfl (fun _ h => by simp at h) hValid
  set res := strassenElimDivAux d C.gates [] [] []
  let outWires := List.ofFn fun k : Fin (d + 1) => res.2.getD C.out (fun _ => 0) k
  have how_bnd : ∀ w ∈ outWires, w < res.1.length := by
    intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hw
    exact hwbnd1 C.out (by simpa using hOut) k
  obtain ⟨extSum, heqSum, _, hlenSum, hvalSum, houtSum, _⟩ :=
    emitSumWires_spec res.1 outWires hval1 how_bnd
  have hWF : (strassenElimDiv C d).WellFormed = true := by
    simp only [IdealProofSystem.AlgCircuit.WellFormed, strassenElimDiv, Bool.and_eq_true]
    exact ⟨hvalSum, decide_eq_true houtSum⟩
  have hNG : (strassenElimDiv C d).numGates ≤ C.gates.length * (2 * (d + 1) ^ 2 + 1) + (d + 2) := by
    simp only [IdealProofSystem.AlgCircuit.numGates, strassenElimDiv]
    dsimp only [res] at heqSum
    rw [heqSum, heq1]
    simp only [List.length_append, List.nil_append]
    have h1 : extSum.length ≤ d + 2 := by simpa [outWires] using hlenSum
    omega
  refine ⟨hWF, hNG, fun P hdeg ⟨finalVals, heval, hcong⟩ => ?_⟩
  have hflen : finalVals.length = C.gates.length := by
    clear heq1 hval1 hwlen1 hwbnd1 heqSum hvalSum houtSum hWF hNG hcong
    have aux : ∀ (acc : List (MvPolynomial (Fin n) F)) (gs : List (CommDivGate F n))
        (fv : List (MvPolynomial (Fin n) F)),
        EvalCommModDeg d acc gs fv → fv.length = acc.length + gs.length := by
      intro acc gs fv h
      induction h <;>
        simp only [List.length_nil, List.length_cons, List.length_append] at * <;> omega
    simpa using aux [] C.gates finalVals heval
  obtain ⟨_, _, _, hvalA, _, _, hevA⟩ :=
    strassenElimDivAux_spec d C.gates [] [] [] [] finalVals rfl rfl
      (fun _ h => by simp at h) rfl (fun _ h => by simp at h) (fun _ h => by simp at h)
      hValid (by simp [hOrig]) heval
  obtain ⟨_, _, _, _, hvalS, _, hevS⟩ := emitSumWires_spec res.1 outWires hvalA how_bnd
  have htoMv : (strassenElimDiv C d).toMvPoly = P := by
    change (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X []
      (emitSumWires res.1 outWires).1).getD (emitSumWires res.1 outWires).2 0 = P
    rw [hevS _ rfl]
    have hmap : (List.ofFn fun k : Fin (d + 1) =>
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res.1).getD
          (res.2.getD C.out (fun _ => 0) k) 0) =
        List.ofFn fun k : Fin (d + 1) => MvPolynomial.homogeneousComponent k.val P := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_ofFn]
        rw [hevA C.out (by rw [hflen]; exact hOut) ⟨idx, by simpa using h1⟩,
          hcong idx (by simp at h1; omega)]
    change (List.map (fun idx =>
        (IdealProofSystem.evalAlgGates MvPolynomial.C MvPolynomial.X [] res.1).getD idx 0)
      (List.ofFn fun k : Fin (d + 1) => res.2.getD C.out (fun _ => 0) k)).sum = P
    rw [List.map_ofFn, Function.comp_def, hmap, List.sum_ofFn,
      Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.homogeneousComponent i P) (d + 1)]
    have hsum_eq : (∑ i ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent i P) =
        ∑ i ∈ Finset.range (P.totalDegree + 1), MvPolynomial.homogeneousComponent i P := by
      have hsub : Finset.range (P.totalDegree + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (Nat.succ_le_succ hdeg)
      rw [← Finset.sum_subset hsub]
      intro i hi hnot
      rw [Finset.mem_range] at hi hnot
      exact MvPolynomial.homogeneousComponent_eq_zero i P (by omega)
    rw [hsum_eq, MvPolynomial.sum_homogeneousComponent]
  refine ⟨htoMv, fun x => ?_⟩
  rw [IdealProofSystem.AlgCircuit.eval, ← IdealProofSystem.AlgCircuit.eval₂Hom_toMvPoly, htoMv]
  rfl

/-- Explicit commutator-inverse formula `(x₀ x₁ - x₁ x₀)⁻¹` in `NCDivFormula R 2`. -/
def commutatorInvFormula (R : Type*) [One R] [Neg R] : NCDivFormula R 2 :=
  .inv (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.mul (.var 1) (.var 0))))

private def matE12 (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![0, 1], ![0, 0]]

private def matE21 (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![0, 0], ![1, 0]]

/-- **Sharp Commutative vs. Non-Commutative Division Contrast
(`commutator_inv_undefined_scalar_defined_matrix`):**
Over every field `F`:
1. At *every* commutative scalar point `x : Fin 2 → F`, `commutatorInvFormula F` is undefined
   (`¬ DefinedAtAlg (commutatorInvFormula F) x`).
2. Over `Matrix (Fin 2) (Fin 2) F`, `commutatorInvFormula F` IS defined at `![matE12 F, matE21 F]`,
   evaluating via `evalMatrix?` to `some (Matrix.of ![![1, 0], ![0, -1]])`. -/
theorem commutator_inv_undefined_scalar_defined_matrix (F : Type*) [Field F] [DecidableEq F] :
    (∀ x : Fin 2 → F, ¬ NCDivFormula.DefinedAtAlg (commutatorInvFormula F) x) ∧
    NCDivFormula.evalMatrix? (commutatorInvFormula F) ![matE12 F, matE21 F] =
      some (Matrix.of ![![1, 0], ![0, (-1 : F)]]) ∧
    NCDivFormula.DefinedAtAlg (commutatorInvFormula F) ![matE12 F, matE21 F] := by
  have hscalar : ∀ x : Fin 2 → F, ¬ NCDivFormula.DefinedAtAlg (commutatorInvFormula F) x := by
    rintro x ⟨v, hv⟩
    cases hv with
    | inv hsub ha_mul _ =>
      cases hsub with
      | add hl hr =>
        cases hl with
        | mul hx0 hx1 =>
          cases hx0; cases hx1
          cases hr with
          | mul hc0 hr2 =>
            cases hc0
            cases hr2 with
            | mul hy1 hy0 =>
              cases hy1; cases hy0
              have ha0 : algebraMap F F (-1) = (-1 : F) := by simp
              have hzero : x 0 * x 1 + algebraMap F F (-1) * (x 1 * x 0) = 0 := by
                rw [ha0]; ring
              rw [hzero, zero_mul] at ha_mul
              exact zero_ne_one ha_mul
  have hcomm : matE12 F * matE21 F + algebraMap F (Matrix (Fin 2) (Fin 2) F) (-1) *
      (matE21 F * matE12 F) = Matrix.of ![![1, 0], ![0, (-1 : F)]] := by
    ext i j
    rw [Algebra.algebraMap_eq_smul_one]
    fin_cases i <;> fin_cases j <;> simp [matE12, matE21]
  have hdiag : Matrix.of ![![1, 0], ![0, (-1 : F)]] * Matrix.of ![![1, 0], ![0, (-1 : F)]] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hevalAlg : NCDivFormula.EvalInAlg (commutatorInvFormula F) ![matE12 F, matE21 F]
      (Matrix.of ![![1, 0], ![0, (-1 : F)]]) := by
    have h0 := NCDivFormula.EvalInAlg.var (R := F) (0 : Fin 2) ![matE12 F, matE21 F]
    have h1 := NCDivFormula.EvalInAlg.var (R := F) (1 : Fin 2) ![matE12 F, matE21 F]
    have hc := NCDivFormula.EvalInAlg.const (-1 : F) ![matE12 F, matE21 F]
    have hsub := NCDivFormula.EvalInAlg.add (NCDivFormula.EvalInAlg.mul h0 h1)
      (NCDivFormula.EvalInAlg.mul hc (NCDivFormula.EvalInAlg.mul h1 h0))
    have hsub' : NCDivFormula.EvalInAlg
        (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1 : F)) (.mul (.var 1) (.var 0))))
        ![matE12 F, matE21 F] (Matrix.of ![![1, 0], ![0, (-1 : F)]]) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
      rw [hcomm] at hsub
      exact hsub
    exact NCDivFormula.EvalInAlg.inv hsub' hdiag hdiag
  refine ⟨hscalar, ?_, ⟨_, hevalAlg⟩⟩
  exact (NCDivFormula.evalMatrix?_eq_some_iff _ _ _).mpr hevalAlg

/-! ## Section 3: Master Atlas Synthesis (`hrubes_wigderson_noncomm_division_grand_atlas`) -/

/-- Rational (`ℚ`) bridge composing Strassen division elimination with VSBR depth reduction
via `AlgebraicChasmAndVPBarrierAtlas.algCircuit_depth_reduction_cascade`. -/
theorem strassen_commDiv_to_vsbr_depth_reduction_bridge {n : Nat}
    (C : CommDivCircuit ℚ n) (d : Nat) (hDef : C.DefinedAtOrigin = true)
    (hhom : (strassenElimDiv C d).toMvPoly.IsHomogeneous d) :
    let C0 := strassenElimDiv C d
    let A := PNP.VSBRDepthReduction.algCircuitToArithDAG C0
    let H := PNP.VSBRDepthReduction.strassenHomogenizeAt A d d
    let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG
      (PNP.VSBRMainTheorem.vsbrCompile H)
    D.WellFormed ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤
        3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      D.toMvPoly = C0.toMvPoly := by
  have hs := (strassen_comm_division_elimination C d hDef).1
  have hcas := PNP.AlgebraicChasmAndVPBarrierAtlas.algCircuit_depth_reduction_cascade
    (strassenElimDiv C d) hs d hhom
  exact ⟨hcas.1.1, hcas.1.2.2.2.1, hcas.1.2.2.2.2⟩

/-- **Hrubeš–Wigderson Non-Commutative Division Formula & Circuit Grand Atlas:**
Collects every verified pillar of `NonCommDivisionCircuitsCore`,
`HigmanLinearizationAndMatrixInvUB`, `HrubesWigdersonMatrixInvFormulaLB`,
and `NonCommDivisionAndCircuitAtlas`, together with the proof-complexity and commutative VP/VNP
bridges in `NonCommutativeFormulaIPSAndEFSim` and `AlgebraicChasmAndVPBarrierAtlas`:
1. Strict hierarchy `NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit` (with explicit `2^{n-1}` vs `7n+2`
   exponential separation on `recPalPoly`);
2. Exponential `NCDivFormula` lower bounds for `palPoly`, `ncPermPoly`, and `ncDetPoly`;
3. Higman linearization (`dim ≤ 2 * φ.size`) & bounded inversion-height `matrixInverseMultiCircuit_spec`
   (`≤ 8 * n^3 + n^2 + 2` gates, `invHeight ≤ n`) together with exact `(I_n - Y)⁻¹_{0,0}` Hankel
   rank `= n`;
4. Rational Identity Testing ↔ bordered matrix pencil singularity (`rit_matrix_zero_iff_augPencil_rank_le`);
5. Commutative Strassen (1973) division elimination vs. non-commutative `[x₀, x₁]⁻¹` dichotomy;
6. Proof-complexity (`ncFormulaIPSSystem` / `ncFormulaExtIPSSystem` simulating `ER`/`TreeRes`)
   and commutative `mVP ⊊ mVNP` / `mVP ⊊ VP` algebraic chasm bridges. -/
theorem hrubes_wigderson_noncomm_division_grand_atlas (F : Type) [Field F] [DecidableEq F] :
    -- 1. Strict NCFormula ⊊ NCDivFormula ⊊ NCDivCircuit hierarchy
    ((∀ {m : Nat} (P : NCFormula F m),
        (NCDivFormula.ofNCFormula P).invHeight = 0 ∧
        ∀ {S : Type} [Ring S] [Algebra F S] (x : Fin m → S),
          NCDivFormula.EvalInAlg (NCDivFormula.ofNCFormula P) x (evalNCPolyAlg x P.evalFormal)) ∧
     (∀ D : Nat, NCDivFormula.EvalInAlg (invOneSubFormula F) TruncNCSeries.var
        (invOneSubSeries F D)) ∧
     (∀ n : Nat,
        (recPalCircuit F n).WellFormed = true ∧
        (recPalCircuit F n).isDivFree = true ∧
        (recPalCircuit F n).numGates = 7 * n + 1 ∧
        (∀ D : Nat, 2 * n ≤ D → ∀ (φ : NCDivFormula F (2 * n))
          (b : Fin (2 * n) → F) (v₀ : F),
          NCDivFormula.EvalInAlg φ b v₀ →
          NCDivFormula.EvalInAlg φ
            (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
            (evalNCPolyAlg
              (fun i => algebraMap F (TruncNCSeries F (2 * n) D) (b i) + TruncNCSeries.var i)
              (recPalPoly F n)) →
          2 ^ n ≤ 2 * φ.size))) ∧
    -- 2. Exponential NCDivFormula lower bounds for palPoly, ncPermPoly, and ncDetPoly
    ((∀ (n D : Nat), 2 * n ≤ D → ∀ (φ : NCDivFormula F 2) (b : Fin 2 → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F 2 D) (b i) + TruncNCSeries.var i)
            (palPoly F n)) →
        2 ^ n ≤ 2 * φ.size) ∧
     (∀ (m D : Nat), 2 * m ≤ D → ∀ (φ : NCDivFormula F ((2 * m) * (2 * m)))
        (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
            TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
              TruncNCSeries.var i)
            (ncPermPoly F (2 * m))) →
        2 ^ m ≤ 2 * φ.size) ∧
     (∀ (m D : Nat), 2 * m ≤ D → ∀ (φ : NCDivFormula F ((2 * m) * (2 * m)))
        (b : Fin ((2 * m) * (2 * m)) → F) (v₀ : F),
        NCDivFormula.EvalInAlg φ b v₀ →
        NCDivFormula.EvalInAlg φ
          (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
            TruncNCSeries.var i)
          (evalNCPolyAlg
            (fun i => algebraMap F (TruncNCSeries F ((2 * m) * (2 * m)) D) (b i) +
              TruncNCSeries.var i)
            (ncDetPoly F (2 * m))) →
        2 ^ m ≤ 2 * φ.size)) ∧
    -- 3. Higman linearization, O(n^3) matrix inverse circuit, and exact Hankel rank n
    ((∀ {n : Nat} (φ : NCDivFormula F n), higmanDim φ ≤ 2 * φ.size) ∧
     (∀ n D : Nat, ∀ s₀ t₀ : Fin n, ∀ k l : Nat, k + l ≤ D →
        let YInv := linearPencilInvTrunc (oneSubMatPencil F n) 1 D
        (hankelMatrixSeries (YInv s₀ t₀) k l).rank ≤ n ∧
          (∀ (hn : 1 ≤ n), 1 ≤ k → 1 ≤ l →
            (hankelMatrixSeries (YInv ⟨0, hn⟩ ⟨0, hn⟩) k l).rank = n))) ∧
    -- 4. RIT <-> bordered linear pencil singularity
    (∀ {n d : Nat} (φ : NCDivFormula F n) (M : Fin n → Matrix (Fin d) (Fin d) F)
        (A : Matrix (Fin d) (Fin d) F),
        NCDivFormula.evalMatrix? φ M = some A →
        let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
        let aug := augPencil (higmanPencil φ) (firstFin hm) (lastFin hm)
        (A = 0 ↔ (aug.evalFlat M).rank ≤ higmanDim φ * d) ∧
        (A.det ≠ 0 ↔ (aug.evalFlat M).det ≠ 0)) ∧
    -- 5. Commutative Strassen division elimination vs non-commutative [x_0, x_1]^{-1} contrast
    ((∀ {n : Nat} (C : CommDivCircuit F n) (d : Nat), C.DefinedAtOrigin = true →
        (strassenElimDiv C d).WellFormed = true ∧
        (strassenElimDiv C d).numGates ≤ C.gates.length * (2 * (d + 1) ^ 2 + 1) + (d + 2) ∧
        (∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d → C.EvalModDeg d P →
          (strassenElimDiv C d).toMvPoly = P)) ∧
     (∀ x : Fin 2 → F, ¬ NCDivFormula.DefinedAtAlg (commutatorInvFormula F) x) ∧
     NCDivFormula.DefinedAtAlg (commutatorInvFormula F) ![matE12 F, matE21 F]) ∧
    -- 6. Proof-complexity (NCFormula-IPS) and commutative algebraic chasm bridges
    ((PNP.BussFregePHP.PSimulates
        (PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPSSystem F)
        PNP.ExtendedResAndPR.erSystem ∧
      PNP.BussFregePHP.PSimulates
        (PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaIPSSystem F)
        PNP.BussFregePHP.treeResSystem) ∧
     (∃ F₀ : PNP.MonotoneAlgebraicCore.PolyFamily,
        F₀.IsMonotone ∧ PNP.MonotoneAlgebraicCore.InMVNP F₀ ∧
          ¬ PNP.MonotoneAlgebraicCore.InMVP F₀)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m P
    exact ⟨NCDivFormula.invHeight_ofNCFormula P, fun x => NCDivFormula.evalInAlg_ofNCFormula P x⟩
  · intro D
    exact (ncFormula_strict_subset_ncDivFormula.{0, 0} F).2.2.2.1 D
  · intro n
    exact ⟨(ncDivFormula_strict_subset_ncDivCircuit.{0, 0, 0} F).2 n |>.1,
      (ncDivFormula_strict_subset_ncDivCircuit.{0, 0, 0} F).2 n |>.2.1,
      (ncDivFormula_strict_subset_ncDivCircuit.{0, 0, 0} F).2 n |>.2.2.1,
      (ncDivFormula_strict_subset_ncDivCircuit.{0, 0, 0} F).2 n |>.2.2.2.2⟩
  · intro n D hd φ b v₀ hdef hagree
    exact pal_ncDivFormula_exp_lb hd φ b v₀ hdef hagree
  · intro m D hd φ b v₀ hdef hagree
    exact ncPerm_ncDivFormula_exp_lb hd φ b v₀ hdef hagree
  · intro m D hd φ b v₀ hdef hagree
    exact ncDet_ncDivFormula_exp_lb hd φ b v₀ hdef hagree
  · intro n φ
    exact higmanDim_le_two_mul_size φ
  · intro n D s₀ t₀ k l hkl
    exact matrixInv_hankelRank_eq s₀ t₀ hkl
  · intro n d φ M A hφ
    have hrit := rit_matrix_zero_iff_augPencil_rank_le φ M A hφ
    exact ⟨hrit.2.2, hrit.2.1⟩
  · intro n C d hDef
    have hs := strassen_comm_division_elimination C d hDef
    exact ⟨hs.1, hs.2.1, fun P hp hc => (hs.2.2 P hp hc).1⟩
  · exact (commutator_inv_undefined_scalar_defined_matrix F).1
  · exact (commutator_inv_undefined_scalar_defined_matrix F).2.2
  · exact ⟨PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaExtIPS_p_simulates_er F,
      PNP.NonCommutativeFormulaIPSAndEFSim.ncFormulaIPS_p_simulates_treeRes F⟩
  · exact PNP.AlgebraicChasmAndVPBarrierAtlas.algebraic_chasm_and_vp_vnp_horizon_atlas.1.1.2

end PNP.NonCommDivisionAndCircuitAtlas
