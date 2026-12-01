/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.NonCommDivisionCircuitsCore

/-!
# Higman Linearization and the `O(n^3)` Matrix Inversion Circuit Upper Bound

This module establishes the two foundational structural upper bounds of Hrubeš and Wigderson
(*Theory of Computing* 11(14):357–393, 2015, doi:10.4086/toc.2015.v011a014; *ITCS* 2014):

1. **Higman Linearization (`higmanLinearize`)**: Every `NCDivFormula R n` of syntactic size `s`
   compiles to a linear matrix pencil `L(x) = A_0 + ∑ i, A_i x_i` of dimension `m ≤ 2 * s` such
   that whenever `φ` is defined at `x` in an arbitrary `R`-algebra `S` (`EvalInAlg φ x val`),
   `L(x)` admits a two-sided inverse in `Matrix (Fin m) (Fin m) S` whose `(0, m - 1)` entry
   equals `val`. When `φ` is division-free (`invHeight = 0`), `L` is upper-triangular with unit
   diagonal and corresponds directly to a strictly upper-triangular `EABP`.

2. **Cubic-Size Matrix Inversion Circuit (`matrixInverseMultiCircuit`)**: Non-commutative
   `n × n` matrix inversion `X ↦ X⁻¹` is computed by a well-formed `MultiOutNCDivCircuit R (n * n) (n * n)`
   of size `≤ 8 * n^3 + n^2 + 2` and inversion height `≤ n`, proved correct via inductive
   `1 + k` non-commutative Schur-complement elimination for every `SchurInvertible` matrix over
   any `R`-algebra `S`, and specialized to `(1 - Y)⁻¹` over `TruncNCSeries` and `(1 - N)⁻¹` on
   any nilpotent matrix tuple `N`.
-/

namespace PNP.HigmanLinearizationAndMatrixInvUB

open scoped BigOperators Matrix
open PNP.NonCommutativeFormulaAndABP
open PNP.NonCommDivisionCircuitsCore

/-! ## Section 1: Linear Matrix Pencils and Kronecker Block Substitution -/

/-- A linear matrix pencil `L(x) = constPart + ∑ i, varPart i * x_i` of dimension `m × m` over
coefficients `R` in `n` indeterminates. -/
structure LinearPencil (R : Type*) (n m : Nat) : Type _ where
  -- Constant coefficient matrix `A_0`.
  constPart : Matrix (Fin m) (Fin m) R
  -- Coefficient matrices `A_i` paired with variables `x_i`.
  varPart : Fin n → Matrix (Fin m) (Fin m) R

namespace LinearPencil

/-- Entrywise evaluation of `L : LinearPencil R n m` at `x : Fin n → S` inside any `R`-algebra `S`. -/
def evalAlg {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    (L : LinearPencil R n m) (x : Fin n → S) : Matrix (Fin m) (Fin m) S :=
  Matrix.of fun r c =>
    algebraMap R S (L.constPart r c) + ∑ i : Fin n, algebraMap R S (L.varPart i r c) * x i

/-- Evaluation of `L` in the free non-commutative polynomial ring `NCPoly R n`. -/
noncomputable def evalNCPoly {R : Type*} [CommRing R] {n m : Nat}
    (L : LinearPencil R n m) : Matrix (Fin m) (Fin m) (NCPoly R n) :=
  L.evalAlg (fun i => ncX i)

/-- Evaluation of `L` in the truncated formal non-commutative power series ring `TruncNCSeries R n D`. -/
def evalTrunc {R : Type*} [CommRing R] {n m : Nat}
    (L : LinearPencil R n m) (D : Nat) : Matrix (Fin m) (Fin m) (TruncNCSeries R n D) :=
  L.evalAlg (fun i => TruncNCSeries.var i)

/-- `LinearPencil.evalAlg` commutes entrywise with every `R`-algebra homomorphism `ψ : S →ₐ[R] T`. -/
theorem evalAlg_mapAlgHom {R S T : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Ring T] [Algebra R T] {n m : Nat} (L : LinearPencil R n m) (ψ : S →ₐ[R] T)
    (x : Fin n → S) :
    L.evalAlg (fun i => ψ (x i)) = Matrix.map (L.evalAlg x) ψ := by
  ext r c
  simp only [evalAlg, Matrix.map_apply, Matrix.of_apply, map_add, AlgHom.commutes, map_sum,
    map_mul]

/-- Right-multiplying a linear pencil by a scalar matrix `Q : Matrix (Fin m) (Fin m) R` yields a
new linear pencil whose evaluation at any `x` equals `L.evalAlg x * Q.map (algebraMap R S)`. -/
def mulRightConst {R : Type*} [Semiring R] {n m : Nat}
    (L : LinearPencil R n m) (Q : Matrix (Fin m) (Fin m) R) : LinearPencil R n m where
  constPart := L.constPart * Q
  varPart i := L.varPart i * Q

/-- Evaluating `L.mulRightConst Q` at `x` equals `L.evalAlg x * Q.map (algebraMap R S)`. -/
theorem evalAlg_mulRightConst {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n m : Nat}
    (L : LinearPencil R n m) (Q : Matrix (Fin m) (Fin m) R) (x : Fin n → S) :
    (L.mulRightConst Q).evalAlg x = L.evalAlg x * Q.map (algebraMap R S) := by
  ext r c
  simp only [mulRightConst, evalAlg, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    map_sum, map_mul, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Algebra.commutes (Q i c) (x k), ← mul_assoc]

/-- Block-matrix algebra equivalence `Matrix α α (Matrix β β R) ≃ₐ[R] Matrix (α × β) (α × β) R`. -/
def matrixBlockAlgEquiv (α β R : Type*) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] : Matrix α α (Matrix β β R) ≃ₐ[R] Matrix (α × β) (α × β) R where
  toFun A := Matrix.of fun p q => A p.1 q.1 p.2 q.2
  invFun B := Matrix.of fun i j => Matrix.of fun r s => B (i, r) (j, s)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' A B := by
    ext ⟨i₁, r₁⟩ ⟨j₁, s₁⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  map_add' _ _ := rfl
  commutes' r := by
    ext ⟨i₁, r₁⟩ ⟨j₁, s₁⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Prod.ext_iff]
    by_cases hi : i₁ = j₁
    · subst hi
      by_cases hr : r₁ = s₁ <;> simp [Matrix.one_apply, hr]
    · simp [hi]

/-- Matrix reindexing as an `R`-algebra equivalence `Matrix α α R ≃ₐ[R] Matrix β β R`. -/
def reindexMatrixAlgEquiv (R : Type*) [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix α α R ≃ₐ[R] Matrix β β R where
  toFun := Matrix.reindex e e
  invFun := Matrix.reindex e.symm e.symm
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp
  map_mul' M N := (reindex_mul e M N).symm
  map_add' _ _ := rfl
  commutes' r := by
    ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.symm.apply_eq_iff_eq]

/-- Flattening `Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) R)` into
`Matrix (Fin (m * d)) (Fin (m * d)) R` as an `R`-algebra isomorphism. -/
def flattenMatrixAlgEquiv (R : Type*) [CommRing R] (m d : Nat) :
    Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) R) ≃ₐ[R]
      Matrix (Fin (m * d)) (Fin (m * d)) R :=
  (matrixBlockAlgEquiv (Fin m) (Fin d) R).trans
    (reindexMatrixAlgEquiv R finProdFinEquiv)

/-- Flattened Kronecker matrix evaluation `L.evalFlat M` in `Matrix (Fin (m * d)) (Fin (m * d)) R`. -/
def evalFlat {R : Type*} [CommRing R] {n m d : Nat}
    (L : LinearPencil R n m) (M : Fin n → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (m * d)) (Fin (m * d)) R :=
  flattenMatrixAlgEquiv R m d (L.evalAlg M)

/-- Flattening preserves two-sided invertibility (`IsUnit`). -/
theorem isUnit_evalAlg_iff_isUnit_evalFlat {R : Type*} [CommRing R] {n m d : Nat}
    (L : LinearPencil R n m) (M : Fin n → Matrix (Fin d) (Fin d) R) :
    IsUnit (L.evalAlg M) ↔ IsUnit (L.evalFlat M) := by
  constructor
  · intro h; exact h.map (flattenMatrixAlgEquiv R m d).toMonoidHom
  · intro h
    have h' := h.map (flattenMatrixAlgEquiv R m d).symm.toMonoidHom
    simpa [evalFlat] using h'

/-- Explicit Kronecker expansion entry formula for `L.evalFlat M`. -/
theorem evalFlat_eq_kronecker {R : Type*} [CommRing R] {n m d : Nat}
    (L : LinearPencil R n m) (M : Fin n → Matrix (Fin d) (Fin d) R) :
    L.evalFlat M =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.of fun p q => L.constPart p.1 q.1 • (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 +
          ∑ i : Fin n, L.varPart i p.1 q.1 • M i p.2 q.2) := by
  ext r c
  dsimp only [evalFlat, flattenMatrixAlgEquiv, AlgEquiv.trans_apply, reindexMatrixAlgEquiv]
  change (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.of fun p q => (L.evalAlg M p.1 q.1) p.2 q.2)) r c = _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, evalAlg,
    Algebra.algebraMap_eq_smul_one, smul_one_mul, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

end LinearPencil

/-! ## Section 2: Higman Linearization (`m ≤ 2 * φ.size`) and Division-Free `EABP` Specialization -/

section HigmanLinearization

/-- First index `0 : Fin m` provided `0 < m`. -/
def firstFin {m : Nat} (hm : 0 < m) : Fin m := ⟨0, hm⟩

/-- Last index `⟨m - 1, _⟩ : Fin m` provided `0 < m`. -/
def lastFin {m : Nat} (hm : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩

/-- Dimension `m` of Higman's linear matrix pencil for `φ : NCDivFormula R n`. -/
def higmanDim {R : Type*} {n : Nat} : NCDivFormula R n → Nat
  | .const _ => 2
  | .var _ => 2
  | .add f g => 1 + (higmanDim f + higmanDim g) + 1
  | .mul f g => higmanDim f + higmanDim g
  | .inv f => higmanDim f + 1

/-- Every Higman pencil has dimension at least `2`. -/
theorem two_le_higmanDim {R : Type*} {n : Nat} (φ : NCDivFormula R n) : 2 ≤ higmanDim φ := by
  induction φ with
  | const _ | var _ => simp [higmanDim]
  | add f g _ _ => simp [higmanDim]
  | mul f g _ _ => simp [higmanDim]; omega
  | inv f _ => simp [higmanDim]; omega

/-- Higman pencil dimension never exceeds twice the formula's syntactic size (`m ≤ 2 * φ.size`). -/
theorem higmanDim_le_two_mul_size {R : Type*} {n : Nat} (φ : NCDivFormula R n) :
    higmanDim φ ≤ 2 * φ.size := by
  induction φ with
  | const _ | var _ => simp [higmanDim, NCDivFormula.size]
  | add f g ihf ihg | mul f g ihf ihg =>
    simp only [higmanDim, NCDivFormula.size]
    omega
  | inv f ih =>
    simp only [higmanDim, NCDivFormula.size]
    omega

/-- Top row coupling `[-e_{f,0}^T | -e_{g,0}^T]` of dimension `1 × (m₁ + m₂)` used in `.add`. -/
private def addTopCoupling (R : Type*) [Ring R] (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Matrix (Fin 1) (Fin (m₁ + m₂)) R :=
  Matrix.reindex (Equiv.refl (Fin 1)) finSumFinEquiv
    (Matrix.of fun _ c =>
      Sum.casesOn c
        (fun c₁ => if c₁ = firstFin hm₁ then -1 else 0)
        (fun c₂ => if c₂ = firstFin hm₂ then -1 else 0))

/-- Right column coupling `[0; -e_{f,end}; -e_{g,end}]` of dimension `(1 + (m₁ + m₂)) × 1`
used in `.add`. -/
private def addRightCoupling (R : Type*) [Ring R] (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Matrix (Fin (1 + (m₁ + m₂))) (Fin 1) R :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin 1))
    (Matrix.of fun r _ =>
      Sum.casesOn r
        (fun _ => 0)
        (fun r₂ => Sum.casesOn (finSumFinEquiv.symm r₂)
          (fun r' => if r' = lastFin hm₁ then -1 else 0)
          (fun r' => if r' = lastFin hm₂ then -1 else 0)))

/-- Coupling `-E_{end,0}` of dimension `m₁ × m₂` used in `.mul`. -/
private def mulCoupling (R : Type*) [Ring R] (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Matrix (Fin m₁) (Fin m₂) R :=
  Matrix.of fun r c => if r = lastFin hm₁ ∧ c = firstFin hm₂ then -1 else 0

/-- Column vector `e_{m₁ - 1}` of dimension `m₁ × 1` used in `.inv`. -/
private def invRightCol (R : Type*) [One R] [Zero R] (m₁ : Nat) (hm₁ : 0 < m₁) :
    Matrix (Fin m₁) (Fin 1) R :=
  Matrix.of fun r _ => if r = lastFin hm₁ then 1 else 0

/-- Row vector `-e_0^T` of dimension `1 × m₁` used in `.inv`. -/
private def invBotRow (R : Type*) [Ring R] (m₁ : Nat) (hm₁ : 0 < m₁) :
    Matrix (Fin 1) (Fin m₁) R :=
  Matrix.of fun _ c => if c = firstFin hm₁ then -1 else 0

/-- Swap involution permutation matrix `Q` exchanging index `0` and index `m - 1` on `Fin m`. -/
private def swapFirstLastMat (R : Type*) [One R] [Zero R] {m : Nat} (hm : 0 < m) :
    Matrix (Fin m) (Fin m) R :=
  let σ : Equiv.Perm (Fin m) := Equiv.swap (firstFin hm) (lastFin hm)
  Matrix.of fun r c => if r = σ c then 1 else 0

private lemma swapFirstLastMat_sq {S : Type*} [Ring S] {m : Nat} (hm : 0 < m) :
    swapFirstLastMat S hm * swapFirstLastMat S hm = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapFirstLastMat, Matrix.of_apply]
  have hterm : ∀ k : Fin m,
      ((if r = Equiv.swap (firstFin hm) (lastFin hm) k then (1 : S) else 0) *
        if k = Equiv.swap (firstFin hm) (lastFin hm) c then 1 else 0) =
        if k = Equiv.swap (firstFin hm) (lastFin hm) c ∧
          r = Equiv.swap (firstFin hm) (lastFin hm) k then 1 else 0 := by
    intro k
    by_cases h1 : r = Equiv.swap (firstFin hm) (lastFin hm) k <;>
      by_cases h2 : k = Equiv.swap (firstFin hm) (lastFin hm) c <;>
      simp [h1, h2]
  simp_rw [hterm]
  by_cases hrc : r = c
  · subst hrc
    rw [Finset.sum_eq_single (Equiv.swap (firstFin hm) (lastFin hm) r)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hrc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h2 : k = Equiv.swap (firstFin hm) (lastFin hm) c
    · subst h2
      simp [hrc]
    · simp [h2]

/-- Explicit Higman linear matrix pencil construction for any `φ : NCDivFormula R n`. -/
def higmanPencil {R : Type*} [Ring R] {n : Nat} :
    (φ : NCDivFormula R n) → LinearPencil R n (higmanDim φ)
  | .const c =>
    { constPart := ![![1, -c], ![0, 1]]
      varPart := fun _ => 0 }
  | .var i =>
    { constPart := 1
      varPart := fun k => if k = i then (![![0, -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0 }
  | .add f g =>
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm₂ : 0 < higmanDim g := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim g)
    let Lf := higmanPencil f
    let Lg := higmanPencil g
    let innerConst :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R)
          (addTopCoupling R _ _ hm₁ hm₂)
          0
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks Lf.constPart 0 0 Lg.constPart)))
    let innerVar := fun i : Fin n =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) 0 0
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (Lf.varPart i) 0 0 (Lg.varPart i))))
    { constPart :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks innerConst (addRightCoupling R _ _ hm₁ hm₂) 0
            (1 : Matrix (Fin 1) (Fin 1) R))
      varPart := fun i =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (innerVar i) 0 0 (0 : Matrix (Fin 1) (Fin 1) R)) }
  | .mul f g =>
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm₂ : 0 < higmanDim g := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim g)
    let Lf := higmanPencil f
    let Lg := higmanPencil g
    { constPart :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks Lf.constPart (mulCoupling R _ _ hm₁ hm₂) 0 Lg.constPart)
      varPart := fun i =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (Lf.varPart i) 0 0 (Lg.varPart i)) }
  | .inv f =>
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm : 0 < higmanDim f + 1 := Nat.succ_pos _
    let Lf := higmanPencil f
    let M : LinearPencil R n (higmanDim f + 1) :=
      { constPart :=
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks Lf.constPart (invRightCol R _ hm₁) (invBotRow R _ hm₁) 0)
        varPart := fun i =>
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (Lf.varPart i) 0 0 0) }
    M.mulRightConst (swapFirstLastMat R hm)

private lemma evalAlg_fromBlocks {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {n m₁ m₂ : Nat} (L₁ : LinearPencil R n m₁) (L₂ : LinearPencil R n m₂)
    (E : Matrix (Fin m₁) (Fin m₂) R) (K : Matrix (Fin m₂) (Fin m₁) R) (x : Fin n → S) :
    ({ constPart := Matrix.reindex finSumFinEquiv finSumFinEquiv
         (Matrix.fromBlocks L₁.constPart E K L₂.constPart)
       varPart := fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
         (Matrix.fromBlocks (L₁.varPart i) 0 0 (L₂.varPart i)) } :
        LinearPencil R n (m₁ + m₂)).evalAlg x =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (L₁.evalAlg x) (E.map (algebraMap R S))
          (K.map (algebraMap R S)) (L₂.evalAlg x)) := by
  ext r c
  simp only [LinearPencil.evalAlg, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨r', hr⟩ := finSumFinEquiv.surjective r
  obtain ⟨c', hc⟩ := finSumFinEquiv.surjective c
  subst hr hc
  simp only [Equiv.symm_apply_apply]
  cases r' <;> cases c' <;> simp [Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma reindex_finSum_firstFin {m₁ m₂ : Nat} (hm₁ : 0 < m₁) (hm : 0 < m₁ + m₂) :
    finSumFinEquiv.symm (firstFin hm) = Sum.inl (firstFin hm₁) := by
  apply finSumFinEquiv.injective
  simp [firstFin, finSumFinEquiv_apply_left]

private lemma reindex_finSum_lastFin {m₁ m₂ : Nat} (hm₂ : 0 < m₂) (hm : 0 < m₁ + m₂) :
    finSumFinEquiv.symm (lastFin hm) = Sum.inr (lastFin hm₂) := by
  apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  ext
  simp only [lastFin, Fin.val_natAdd]
  omega

private lemma map_addTopCoupling {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (addTopCoupling R m₁ m₂ hm₁ hm₂).map (algebraMap R S) = addTopCoupling S m₁ m₂ hm₁ hm₂ := by
  ext r c
  rw [Matrix.map_apply]
  simp only [addTopCoupling, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  cases finSumFinEquiv.symm c <;> simp <;> split_ifs <;> simp

private lemma map_addRightCoupling {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (addRightCoupling R m₁ m₂ hm₁ hm₂).map (algebraMap R S) =
      addRightCoupling S m₁ m₂ hm₁ hm₂ := by
  ext r c
  rw [Matrix.map_apply]
  simp only [addRightCoupling, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  cases h₁ : finSumFinEquiv.symm r with
  | inl _ => simp
  | inr r₂ =>
    cases h₂ : finSumFinEquiv.symm r₂ with
    | inl _ => simp [h₂]; split_ifs <;> simp
    | inr _ => simp [h₂]; split_ifs <;> simp

private lemma map_mulCoupling {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m₁ m₂ : Nat) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (mulCoupling R m₁ m₂ hm₁ hm₂).map (algebraMap R S) = mulCoupling S m₁ m₂ hm₁ hm₂ := by
  ext r c
  rw [Matrix.map_apply]
  simp only [mulCoupling, Matrix.of_apply]
  split_ifs <;> simp

private lemma map_invRightCol {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m₁ : Nat) (hm₁ : 0 < m₁) :
    (invRightCol R m₁ hm₁).map (algebraMap R S) = invRightCol S m₁ hm₁ := by
  ext r c
  rw [Matrix.map_apply]
  simp only [invRightCol, Matrix.of_apply]
  split_ifs <;> simp

private lemma map_invBotRow {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (m₁ : Nat) (hm₁ : 0 < m₁) :
    (invBotRow R m₁ hm₁).map (algebraMap R S) = invBotRow S m₁ hm₁ := by
  ext r c
  rw [Matrix.map_apply]
  simp only [invBotRow, Matrix.of_apply]
  split_ifs <;> simp

private lemma map_swapFirstLastMat {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {m : Nat} (hm : 0 < m) :
    (swapFirstLastMat R hm).map (algebraMap R S) = swapFirstLastMat S hm := by
  ext r c
  rw [Matrix.map_apply]
  simp only [swapFirstLastMat, Matrix.of_apply]
  split_ifs <;> simp

private lemma reindex_blockDiagInv {S : Type*} [Ring S] {m₁ m₂ : Nat}
    {A AInv : Matrix (Fin m₁) (Fin m₁) S} {B BInv : Matrix (Fin m₂) (Fin m₂) S}
    (hAR : A * AInv = 1) (hAL : AInv * A = 1)
    (hBR : B * BInv = 1) (hBL : BInv * B = 1) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks AInv 0 0 BInv) = 1 ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks AInv 0 0 BInv) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) = 1 := by
  have hone : Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) S) 0 0 (1 : Matrix (Fin m₂) (Fin m₂) S) = 1 := by
    ext r c; cases r <;> cases c <;> simp [Matrix.one_apply]
  refine ⟨?_, ?_⟩
  · rw [reindex_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAR, hBR, hone, reindex_one]
  · rw [reindex_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAL, hBL, hone, reindex_one]

private lemma reindex_upperLeft1Inv {S : Type*} [Ring S] {m₁ m₂ : Nat}
    (C : Matrix (Fin m₁) (Fin m₂) S) {D DInv : Matrix (Fin m₂) (Fin m₂) S}
    (hDR : D * DInv = 1) (hDL : DInv * D = 1) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) S) C 0 D) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) S) (-(C * DInv)) 0 DInv) = 1 ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) S) (-(C * DInv)) 0 DInv) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) S) C 0 D) = 1 := by
  have hu := upperBlockInv C (mul_one (1 : Matrix (Fin m₁) (Fin m₁) S)) (mul_one 1) hDR hDL
  rw [Matrix.one_mul] at hu
  refine ⟨?_, ?_⟩
  · rw [reindex_mul]; exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.1).trans (reindex_one _)
  · rw [reindex_mul]; exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.2).trans (reindex_one _)

private lemma reindex_upperRight1Inv {S : Type*} [Ring S] {m₁ m₂ : Nat}
    {A AInv : Matrix (Fin m₁) (Fin m₁) S} (C : Matrix (Fin m₁) (Fin m₂) S)
    (hAR : A * AInv = 1) (hAL : AInv * A = 1) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A C 0 (1 : Matrix (Fin m₂) (Fin m₂) S)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks AInv (-(AInv * C)) 0 (1 : Matrix (Fin m₂) (Fin m₂) S)) = 1 ∧
      Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks AInv (-(AInv * C)) 0 (1 : Matrix (Fin m₂) (Fin m₂) S)) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A C 0 (1 : Matrix (Fin m₂) (Fin m₂) S)) = 1 := by
  have hu := upperBlockInv C hAR hAL (mul_one (1 : Matrix (Fin m₂) (Fin m₂) S)) (mul_one 1)
  rw [Matrix.mul_one] at hu
  refine ⟨?_, ?_⟩
  · rw [reindex_mul]; exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.1).trans (reindex_one _)
  · rw [reindex_mul]; exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.2).trans (reindex_one _)

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- **Higman Linearization Correctness**: Whenever `NCDivFormula.EvalInAlg φ x val` holds in any
`R`-algebra `S`, the linear matrix pencil `(higmanPencil φ).evalAlg x` is two-sided invertible in
`Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) S` and the `(0, m - 1)` entry of its inverse
equals `val`. -/
theorem higmanLinearize_spec {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    (φ : NCDivFormula R n) (x : Fin n → S) (val : S) (hval : NCDivFormula.EvalInAlg φ x val) :
    let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
    ∃ LInv : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) S,
      (higmanPencil φ).evalAlg x * LInv = 1 ∧
      LInv * (higmanPencil φ).evalAlg x = 1 ∧
      LInv (firstFin hm) (lastFin hm) = val := by
  induction hval with
  | const c x =>
    let p : LinearPencil R n 2 := higmanPencil (NCDivFormula.const c (n := n))
    have hp_c : p.constPart = ![![1, -c], ![0, 1]] := rfl
    have hp_v : p.varPart = fun _ => (0 : Matrix (Fin 2) (Fin 2) R) := rfl
    let L : Matrix (Fin 2) (Fin 2) S := p.evalAlg x
    let A : Matrix (Fin 2) (Fin 2) S := ![![1, -(algebraMap R S c)], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) S := ![![1, algebraMap R S c], ![0, 1]]
    have hA : L = A := by
      ext r c'
      dsimp only [L, A, LinearPencil.evalAlg]
      rw [hp_c, hp_v]
      simp only [Matrix.of_apply, Matrix.zero_apply, map_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [Fin.isValue]
    have hAB : A * B = 1 := by
      ext r c'
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [A, B, Fin.isValue]
    have hBA : B * A = 1 := by
      ext r c'
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [A, B, Fin.isValue]
    have hAB' : L * B = 1 := (congrArg (· * B) hA).trans hAB
    have hBA' : B * L = 1 := (congrArg (B * ·) hA).trans hBA
    exact ⟨B, hAB', hBA', by change B (0 : Fin 2) (1 : Fin 2) = algebraMap R S c; simp [B, Fin.isValue]⟩
  | var i x =>
    let p : LinearPencil R n 2 := higmanPencil (NCDivFormula.var (R := R) i (n := n))
    have hp_c : p.constPart = (1 : Matrix (Fin 2) (Fin 2) R) := rfl
    have hp_v : p.varPart = fun k =>
        if k = i then (![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0 := rfl
    let L : Matrix (Fin 2) (Fin 2) S := p.evalAlg x
    let A : Matrix (Fin 2) (Fin 2) S := ![![1, -(x i)], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) S := ![![1, x i], ![0, 1]]
    have hA : L = A := by
      ext r c'
      dsimp only [L, A, LinearPencil.evalAlg]
      rw [hp_c, hp_v]
      simp only [Matrix.of_apply]
      have hsum : (∑ k : Fin n, algebraMap R S
            ((if k = i then (![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0) r c') *
              x k) =
          algebraMap R S ((![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) r c') *
            x i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;>
        simp [Fin.isValue]
    have hAB : A * B = 1 := by
      ext r c'
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [A, B, Fin.isValue]
    have hBA : B * A = 1 := by
      ext r c'
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      revert r c'
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> simp [A, B, Fin.isValue]
    have hAB' : L * B = 1 := (congrArg (· * B) hA).trans hAB
    have hBA' : B * L = 1 := (congrArg (B * ·) hA).trans hBA
    exact ⟨B, hAB', hBA', by change B (0 : Fin 2) (1 : Fin 2) = x i; simp [B, Fin.isValue]⟩
  | @add f g x a b _ _ ihf ihg =>
    rcases ihf with ⟨LfInv, hfR, hfL, hfc⟩
    rcases ihg with ⟨LgInv, hgR, hgL, hgc⟩
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm₂ : 0 < higmanDim g := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim g)
    let hm_mid : 0 < higmanDim f + higmanDim g := Nat.add_pos_left hm₁ _
    let hm_inn : 0 < 1 + (higmanDim f + higmanDim g) := by omega
    let hm_all : 0 < 1 + (higmanDim f + higmanDim g) + 1 := by omega
    let Mmid := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((higmanPencil f).evalAlg x) 0 0 ((higmanPencil g).evalAlg x))
    let MmidInv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks LfInv 0 0 LgInv)
    have hmid_inv : Mmid * MmidInv = 1 ∧ MmidInv * Mmid = 1 :=
      reindex_blockDiagInv hfR hfL hgR hgL
    let Rtop := addTopCoupling S (higmanDim f) (higmanDim g) hm₁ hm₂
    let Ainn := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) S) Rtop 0 Mmid)
    let AinnInv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) S) (-(Rtop * MmidInv)) 0 MmidInv)
    have hainn_inv : Ainn * AinnInv = 1 ∧ AinnInv * Ainn = 1 :=
      reindex_upperLeft1Inv Rtop hmid_inv.1 hmid_inv.2
    let Ccol := addRightCoupling S (higmanDim f) (higmanDim g) hm₁ hm₂
    let Lall := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks Ainn Ccol 0 (1 : Matrix (Fin 1) (Fin 1) S))
    let LallInv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks AinnInv (-(AinnInv * Ccol)) 0 (1 : Matrix (Fin 1) (Fin 1) S))
    have hall_inv : Lall * LallInv = 1 ∧ LallInv * Lall = 1 :=
      reindex_upperRight1Inv Ccol hainn_inv.1 hainn_inv.2
    have heval : (higmanPencil (NCDivFormula.add f g)).evalAlg x = Lall := by
      let pMid : LinearPencil R n (higmanDim f + higmanDim g) :=
        { constPart := Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (higmanPencil f).constPart 0 0 (higmanPencil g).constPart)
          varPart := fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks ((higmanPencil f).varPart i) 0 0 ((higmanPencil g).varPart i)) }
      let pInn : LinearPencil R n (1 + (higmanDim f + higmanDim g)) :=
        { constPart := Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R)
              (addTopCoupling R _ _ hm₁ hm₂) 0 pMid.constPart)
          varPart := fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) 0 0 (pMid.varPart i)) }
      have hpMid : pMid.evalAlg x = Mmid := by
        simpa [pMid, Mmid] using evalAlg_fromBlocks (higmanPencil f) (higmanPencil g) 0 0 x
      have hpInn : pInn.evalAlg x = Ainn := by
        have h1 : (⟨1, fun _ => 0⟩ : LinearPencil R n 1).evalAlg x = 1 := by
          ext r c
          have hr : r = 0 := Subsingleton.elim r 0
          have hc : c = 0 := Subsingleton.elim c 0
          subst hr hc
          simp [LinearPencil.evalAlg]
        have h2 := evalAlg_fromBlocks ⟨1, fun _ => 0⟩ pMid (addTopCoupling R _ _ hm₁ hm₂) 0 x
        rw [h1, hpMid, map_addTopCoupling] at h2
        simpa [pInn, Ainn] using h2
      have h1_bot : (⟨1, fun _ => 0⟩ : LinearPencil R n 1).evalAlg x = 1 := by
        ext r c
        have hr : r = 0 := Subsingleton.elim r 0
        have hc : c = 0 := Subsingleton.elim c 0
        subst hr hc
        simp [LinearPencil.evalAlg]
      have h3 := evalAlg_fromBlocks pInn ⟨1, fun _ => 0⟩ (addRightCoupling R _ _ hm₁ hm₂) 0 x
      rw [hpInn, h1_bot, map_addRightCoupling] at h3
      dsimp only [higmanPencil, higmanDim]
      simpa [pInn, pMid, Lall] using h3
    refine ⟨LallInv, by rw [heval]; exact hall_inv.1, by rw [heval]; exact hall_inv.2, ?_⟩
    change LallInv (firstFin hm_all) (lastFin hm_all) = a + b
    have h0_eq : finSumFinEquiv.symm (firstFin hm_all) = Sum.inl (firstFin hm_inn) :=
      reindex_finSum_firstFin hm_inn hm_all
    have hlast_eq : finSumFinEquiv.symm (lastFin hm_all) = Sum.inr 0 :=
      reindex_finSum_lastFin (by decide : 0 < 1) hm_all
    simp only [LallInv, Matrix.reindex_apply, Matrix.submatrix_apply, h0_eq, hlast_eq,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin 1 ⊕ Fin (higmanDim f + higmanDim g) ≃ _)]
    simp only [Fintype.sum_sum_type]
    have h0_inn : finSumFinEquiv.symm (firstFin hm_inn) = Sum.inl 0 :=
      reindex_finSum_firstFin (by decide : 0 < 1) hm_inn
    have hleft_zero : (∑ z : Fin 1,
        AinnInv (firstFin hm_inn) (finSumFinEquiv (Sum.inl z)) * Ccol (finSumFinEquiv (Sum.inl z)) 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ccol, addRightCoupling]
    rw [hleft_zero, zero_add, ← Equiv.sum_comp (finSumFinEquiv : Fin (higmanDim f) ⊕ Fin (higmanDim g) ≃ _),
      Fintype.sum_sum_type]
    have hsum_f : (∑ z : Fin (higmanDim f),
        AinnInv (firstFin hm_inn) (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl z)))) *
          Ccol (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl z)))) 0) = -a := by
      rw [Finset.sum_eq_single (lastFin hm₁)]
      · have hA : AinnInv (firstFin hm_inn) (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (lastFin hm₁))))) =
            LfInv (firstFin hm₁) (lastFin hm₁) := by
          simp only [AinnInv, Matrix.reindex_apply, Matrix.submatrix_apply, h0_inn,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply]
          rw [← Equiv.sum_comp (finSumFinEquiv : Fin (higmanDim f) ⊕ Fin (higmanDim g) ≃ _),
            Fintype.sum_sum_type]
          have h1 : (∑ y : Fin (higmanDim f),
              Rtop 0 (finSumFinEquiv (Sum.inl y)) *
                MmidInv (finSumFinEquiv (Sum.inl y)) (finSumFinEquiv (Sum.inl (lastFin hm₁)))) =
              -LfInv (firstFin hm₁) (lastFin hm₁) := by
            rw [Finset.sum_eq_single (firstFin hm₁)]
            · simp [Rtop, addTopCoupling, MmidInv]
            · intro y _ hy
              simp [Rtop, addTopCoupling, hy]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have h2 : (∑ y : Fin (higmanDim g),
              Rtop 0 (finSumFinEquiv (Sum.inr y)) *
                MmidInv (finSumFinEquiv (Sum.inr y)) (finSumFinEquiv (Sum.inl (lastFin hm₁)))) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            simp [MmidInv]
          rw [h1, h2, add_zero, neg_neg]
        have hC : Ccol (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (lastFin hm₁))))) 0 = -1 := by
          simp [Ccol, addRightCoupling]
        rw [hA, hC, hfc, mul_neg_one]
      · intro z _ hz
        simp [Ccol, addRightCoupling, hz]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hsum_g : (∑ z : Fin (higmanDim g),
        AinnInv (firstFin hm_inn) (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z)))) *
          Ccol (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z)))) 0) = -b := by
      rw [Finset.sum_eq_single (lastFin hm₂)]
      · have hA : AinnInv (firstFin hm_inn) (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (lastFin hm₂))))) =
            LgInv (firstFin hm₂) (lastFin hm₂) := by
          simp only [AinnInv, Matrix.reindex_apply, Matrix.submatrix_apply, h0_inn,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply]
          rw [← Equiv.sum_comp (finSumFinEquiv : Fin (higmanDim f) ⊕ Fin (higmanDim g) ≃ _),
            Fintype.sum_sum_type]
          have h1 : (∑ y : Fin (higmanDim f),
              Rtop 0 (finSumFinEquiv (Sum.inl y)) *
                MmidInv (finSumFinEquiv (Sum.inl y)) (finSumFinEquiv (Sum.inr (lastFin hm₂)))) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            simp [MmidInv]
          have h2 : (∑ y : Fin (higmanDim g),
              Rtop 0 (finSumFinEquiv (Sum.inr y)) *
                MmidInv (finSumFinEquiv (Sum.inr y)) (finSumFinEquiv (Sum.inr (lastFin hm₂)))) =
              -LgInv (firstFin hm₂) (lastFin hm₂) := by
            rw [Finset.sum_eq_single (firstFin hm₂)]
            · simp [Rtop, addTopCoupling, MmidInv]
            · intro y _ hy
              simp [Rtop, addTopCoupling, hy]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [h1, h2, zero_add, neg_neg]
        have hC : Ccol (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (lastFin hm₂))))) 0 = -1 := by
          simp [Ccol, addRightCoupling]
        rw [hA, hC, hgc, mul_neg_one]
      · intro z _ hz
        simp [Ccol, addRightCoupling, hz]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum_f, hsum_g]
    abel
  | @mul f g x a b _ _ ihf ihg =>
    rcases ihf with ⟨LfInv, hfR, hfL, hfc⟩
    rcases ihg with ⟨LgInv, hgR, hgL, hgc⟩
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm₂ : 0 < higmanDim g := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim g)
    let hm_all : 0 < higmanDim f + higmanDim g := Nat.add_pos_left hm₁ _
    let ES := mulCoupling S (higmanDim f) (higmanDim g) hm₁ hm₂
    let Lmul := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((higmanPencil f).evalAlg x) ES 0 ((higmanPencil g).evalAlg x))
    let LmulInv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks LfInv (-(LfInv * ES * LgInv)) 0 LgInv)
    have hmul_inv : Lmul * LmulInv = 1 ∧ LmulInv * Lmul = 1 := by
      have hu := upperBlockInv ES hfR hfL hgR hgL
      refine ⟨?_, ?_⟩
      · rw [reindex_mul]
        exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.1).trans (reindex_one _)
      · rw [reindex_mul]
        exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) hu.2).trans (reindex_one _)
    have heval : (higmanPencil (NCDivFormula.mul f g)).evalAlg x = Lmul := by
      dsimp only [higmanPencil, higmanDim]
      have h0 := evalAlg_fromBlocks (higmanPencil f) (higmanPencil g)
        (mulCoupling R (higmanDim f) (higmanDim g) hm₁ hm₂) 0 x
      rw [map_mulCoupling] at h0
      simpa [Lmul] using h0
    refine ⟨LmulInv, by rw [heval]; exact hmul_inv.1, by rw [heval]; exact hmul_inv.2, ?_⟩
    change LmulInv (firstFin hm_all) (lastFin hm_all) = a * b
    have h0_eq : finSumFinEquiv.symm (firstFin hm_all) = Sum.inl (firstFin hm₁) :=
      reindex_finSum_firstFin hm₁ hm_all
    have hlast_eq : finSumFinEquiv.symm (lastFin hm_all) = Sum.inr (lastFin hm₂) :=
      reindex_finSum_lastFin hm₂ hm_all
    simp only [LmulInv, Matrix.reindex_apply, Matrix.submatrix_apply, h0_eq, hlast_eq,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (firstFin hm₂)]
    · rw [Finset.sum_eq_single (lastFin hm₁)]
      · have hES : ES (lastFin hm₁) (firstFin hm₂) = -1 := by simp [ES, mulCoupling]
        rw [hES, hfc, hgc]
        simp
      · intro r _ hr
        simp [ES, mulCoupling, hr]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro c _ hc
      have hzero : (∑ r : Fin (higmanDim f), LfInv (firstFin hm₁) r * ES r c) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [ES, mulCoupling, hc]
      rw [hzero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | @inv f x a v _ ha_mul h_mul_a ihf =>
    rcases ihf with ⟨LfInv, hfR, hfL, hfc⟩
    let hm₁ : 0 < higmanDim f := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim f)
    let hm : 0 < higmanDim f + 1 := Nat.succ_pos _
    let Bcol := invRightCol S (higmanDim f) hm₁
    let Crow := invBotRow S (higmanDim f) hm₁
    let M := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((higmanPencil f).evalAlg x) Bcol Crow 0)
    let SInv : Matrix (Fin 1) (Fin 1) S := fun _ _ => v
    have hsc : schurComplement LfInv Bcol Crow 0 = fun _ _ => a := by
      ext r c
      have hr : r = 0 := Subsingleton.elim r 0
      have hc : c = 0 := Subsingleton.elim c 0
      subst hr hc
      simp only [schurComplement, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply]
      rw [Finset.sum_eq_single (lastFin hm₁)]
      · rw [Finset.sum_eq_single (firstFin hm₁)]
        · have hC : Crow 0 (firstFin hm₁) = -1 := by simp [Crow, invBotRow]
          have hB : Bcol (lastFin hm₁) 0 = 1 := by simp [Bcol, invRightCol]
          rw [hC, hB, hfc]
          simp
        · intro y _ hy
          simp [Crow, invBotRow, hy]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro z _ hz
        simp [Bcol, invRightCol, hz]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hSS₁ : schurComplement LfInv Bcol Crow 0 * SInv = 1 := by
      ext r c
      have hr : r = 0 := Subsingleton.elim r 0
      have hc : c = 0 := Subsingleton.elim c 0
      subst hr hc
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton, hsc]
      simp [SInv, ha_mul]
    have hSS₂ : SInv * schurComplement LfInv Bcol Crow 0 = 1 := by
      ext r c
      have hr : r = 0 := Subsingleton.elim r 0
      have hc : c = 0 := Subsingleton.elim c 0
      subst hr hc
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton, hsc]
      simp [SInv, h_mul_a]
    have hM_inv := reindexSchurInv Bcol Crow 0 hfR hfL hSS₁ hSS₂
    let MInv := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (schurInvBlock LfInv Bcol Crow SInv)
    let Q := swapFirstLastMat S hm
    have heval : (higmanPencil (NCDivFormula.inv f)).evalAlg x = M * Q := by
      have hM : M = ({ constPart := Matrix.reindex finSumFinEquiv finSumFinEquiv
                          (Matrix.fromBlocks (higmanPencil f).constPart (invRightCol R _ hm₁)
                            (invBotRow R _ hm₁) 0)
                       varPart := fun i => Matrix.reindex finSumFinEquiv finSumFinEquiv
                          (Matrix.fromBlocks ((higmanPencil f).varPart i) 0 0 0) } :
            LinearPencil R n (higmanDim f + 1)).evalAlg x := by
        have h0 := evalAlg_fromBlocks (higmanPencil f)
          ({ constPart := 0, varPart := fun _ => 0 } : LinearPencil R n 1)
          (invRightCol R _ hm₁) (invBotRow R _ hm₁) x
        have hzero1 :
            ({ constPart := 0, varPart := fun _ => 0 } : LinearPencil R n 1).evalAlg x = 0 := by
          ext r c; simp [LinearPencil.evalAlg]
        rw [map_invRightCol, map_invBotRow, hzero1] at h0
        exact h0.symm
      dsimp only [higmanPencil, higmanDim]
      rw [LinearPencil.evalAlg_mulRightConst, map_swapFirstLastMat, ← hM]
    let L0 : Matrix (Fin (higmanDim f + 1)) (Fin (higmanDim f + 1)) S :=
      (higmanPencil (NCDivFormula.inv f)).evalAlg x
    have heval0 : L0 = M * Q := heval
    have hR0 : L0 * (Q * MInv) = 1 := by
      rw [heval0, _root_.mul_assoc M Q (Q * MInv), ← _root_.mul_assoc Q Q MInv,
        swapFirstLastMat_sq hm, Matrix.one_mul]
      exact hM_inv.1
    have hL0 : (Q * MInv) * L0 = 1 := by
      rw [heval0, _root_.mul_assoc Q MInv (M * Q), ← _root_.mul_assoc MInv M Q,
        hM_inv.2, Matrix.one_mul]
      exact swapFirstLastMat_sq hm
    refine ⟨Q * MInv, hR0, hL0, ?_⟩
    · change (Q * MInv) (firstFin hm) (lastFin hm) = v
      have hQM : (Q * MInv) (firstFin hm) (lastFin hm) = MInv (lastFin hm) (lastFin hm) := by
        rw [Matrix.mul_apply]
        simp only [Q, swapFirstLastMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (lastFin hm)]
        · simp [Equiv.swap_apply_right]
        · intro k _ hk
          have hne : firstFin hm ≠ Equiv.swap (firstFin hm) (lastFin hm) k := by
            intro heq
            have h1 := congrArg (Equiv.swap (firstFin hm) (lastFin hm)) heq
            simp at h1
            exact hk h1.symm
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hQM]
      have hlast_eq : finSumFinEquiv.symm (lastFin hm) = Sum.inr 0 :=
        reindex_finSum_lastFin (by decide : 0 < 1) hm
      simp only [MInv, schurInvBlock, Matrix.reindex_apply, Matrix.submatrix_apply, hlast_eq]
      rw [Matrix.fromBlocks_apply₂₂]

private lemma reindex_fromBlocks_apply {m₁ m₂ : Nat} {R : Type*}
    (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₁) (Fin m₂) R)
    (C : Matrix (Fin m₂) (Fin m₁) R) (D : Matrix (Fin m₂) (Fin m₂) R)
    (r' c' : Fin m₁ ⊕ Fin m₂) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
      (finSumFinEquiv r') (finSumFinEquiv c') = Matrix.fromBlocks A B C D r' c' := by
  simp [Matrix.reindex_apply]

/-- Whenever `φ` is division-free (`φ.invHeight = 0`), its Higman linear pencil is strictly
unit upper-triangular (`constPart` is unit upper-triangular and every `varPart i` is strictly
upper-triangular). -/
theorem higmanPencil_strictUpper_of_divFree {R : Type*} [Ring R] {n : Nat}
    (φ : NCDivFormula R n) (hφ : φ.invHeight = 0) :
    (∀ r : Fin (higmanDim φ), (higmanPencil φ).constPart r r = 1) ∧
    (∀ r c : Fin (higmanDim φ), c.val < r.val → (higmanPencil φ).constPart r c = 0) ∧
    (∀ (i : Fin n) (r c : Fin (higmanDim φ)), c.val ≤ r.val →
      (higmanPencil φ).varPart i r c = 0) := by
  induction φ with
  | const c =>
    refine ⟨?_, ?_, ?_⟩
    · intro r; revert r; refine fin2_cases ?_ ?_ <;> simp [higmanPencil, Fin.isValue]
    · intro r c' hlt
      revert r c' hlt
      refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;>
        (intro hlt; simp only [Fin.isValue, Fin.val_zero, Fin.val_one] at hlt;
          first | exact absurd hlt (by decide) | simp [higmanPencil, Fin.isValue])
    · intro i r c' _; simp [higmanPencil]
  | var j =>
    dsimp only [higmanDim]
    let p : LinearPencil R n 2 := higmanPencil (NCDivFormula.var j)
    have hp_c : p.constPart = 1 := rfl
    have hp_v : p.varPart = fun i =>
        if i = j then (![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro r
      change p.constPart r r = 1
      rw [hp_c]; simp
    · intro r c hlt
      have hne : r ≠ c := fun h => absurd (h ▸ hlt) (Nat.lt_irrefl _)
      change p.constPart r c = 0
      rw [hp_c]; simp [hne]
    · intro i r c hle
      change p.varPart i r c = 0
      rw [hp_v]
      dsimp only
      by_cases hij : i = j
      · have hif :
            (if i = j then (![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0) =
              ![![(0 : R), -1], ![0, 0]] := by
          simp [hij]
        rw [hif]
        revert r c hle
        refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;>
          (intro hle; simp at hle; try simp [Fin.isValue])
      · have hif :
            (if i = j then (![![(0 : R), -1], ![0, 0]] : Matrix (Fin 2) (Fin 2) R) else 0) =
              0 := by
          simp [hij]
        rw [hif]; rfl
  | add f g ihf ihg =>
    simp only [NCDivFormula.invHeight, Nat.max_eq_zero_iff] at hφ
    rcases ihf hφ.1 with ⟨hfd, hfl, hfv⟩
    rcases ihg hφ.2 with ⟨hgd, hgl, hgv⟩
    dsimp only [higmanPencil]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inr r₀ => fin_cases r₀; simp
      | inl r₁ =>
        obtain ⟨r₂, rfl⟩ := finSumFinEquiv.surjective r₁
        rw [Matrix.fromBlocks_apply₁₁, reindex_fromBlocks_apply]
        cases r₂ with
        | inl r₀ => fin_cases r₀; simp
        | inr r₂ =>
          obtain ⟨r₃, rfl⟩ := finSumFinEquiv.surjective r₂
          rw [Matrix.fromBlocks_apply₂₂, reindex_fromBlocks_apply]
          cases r₃ with
          | inl r₄ => simpa using hfd r₄
          | inr r₄ => simpa using hgd r₄
    · intro r c hlt
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      obtain ⟨c', rfl⟩ := finSumFinEquiv.surjective c
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inr r₀ =>
        cases c' with
        | inl c₁ => simp [Matrix.fromBlocks_apply₂₁]
        | inr c₀ =>
          fin_cases r₀; fin_cases c₀
          simp [finSumFinEquiv_apply_right] at hlt
      | inl r₁ =>
        cases c' with
        | inr c₀ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right,
            Fin.val_natAdd] at hlt
          have := r₁.isLt; omega
        | inl c₁ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hlt
          obtain ⟨r₂, rfl⟩ := finSumFinEquiv.surjective r₁
          obtain ⟨c₂, rfl⟩ := finSumFinEquiv.surjective c₁
          rw [Matrix.fromBlocks_apply₁₁, reindex_fromBlocks_apply]
          cases r₂ with
          | inl r₀ =>
            cases c₂ with
            | inl c₀ =>
              fin_cases r₀; fin_cases c₀
              simp [finSumFinEquiv_apply_left] at hlt
            | inr c₂ =>
              simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right,
                Fin.val_natAdd] at hlt
              have := r₀.isLt; omega
          | inr r₂ =>
            cases c₂ with
            | inl c₀ => simp [Matrix.fromBlocks_apply₂₁]
            | inr c₂ =>
              simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
              obtain ⟨r₃, rfl⟩ := finSumFinEquiv.surjective r₂
              obtain ⟨c₃, rfl⟩ := finSumFinEquiv.surjective c₂
              rw [Matrix.fromBlocks_apply₂₂, reindex_fromBlocks_apply]
              cases r₃ with
              | inl r₄ =>
                cases c₃ with
                | inl c₄ =>
                  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hlt
                  exact hfl r₄ c₄ (by omega)
                | inr c₄ =>
                  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd,
                    finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
                  have := r₄.isLt; omega
              | inr r₄ =>
                cases c₃ with
                | inl c₄ => simp [Matrix.fromBlocks_apply₂₁]
                | inr c₄ =>
                  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
                  exact hgl r₄ c₄ (by omega)
    · intro i r c hle
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      obtain ⟨c', rfl⟩ := finSumFinEquiv.surjective c
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inr _ => cases c' <;> simp
      | inl r₁ =>
        cases c' with
        | inr _ => simp
        | inl c₁ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hle
          obtain ⟨r₂, rfl⟩ := finSumFinEquiv.surjective r₁
          obtain ⟨c₂, rfl⟩ := finSumFinEquiv.surjective c₁
          rw [Matrix.fromBlocks_apply₁₁, reindex_fromBlocks_apply]
          cases r₂ with
          | inl _ => cases c₂ <;> simp
          | inr r₂ =>
            cases c₂ with
            | inl _ => simp
            | inr c₂ =>
              simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hle
              obtain ⟨r₃, rfl⟩ := finSumFinEquiv.surjective r₂
              obtain ⟨c₃, rfl⟩ := finSumFinEquiv.surjective c₂
              rw [Matrix.fromBlocks_apply₂₂, reindex_fromBlocks_apply]
              cases r₃ with
              | inl r₄ =>
                cases c₃ with
                | inl c₄ =>
                  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hle
                  exact hfv i r₄ c₄ (by omega)
                | inr c₄ =>
                  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd,
                    finSumFinEquiv_apply_right, Fin.val_natAdd] at hle
                  have := r₄.isLt; omega
              | inr r₄ =>
                cases c₃ with
                | inl c₄ => simp
                | inr c₄ =>
                  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hle
                  exact hgv i r₄ c₄ (by omega)
  | mul f g ihf ihg =>
    simp only [NCDivFormula.invHeight, Nat.max_eq_zero_iff] at hφ
    rcases ihf hφ.1 with ⟨hfd, hfl, hfv⟩
    rcases ihg hφ.2 with ⟨hgd, hgl, hgv⟩
    dsimp only [higmanPencil]
    refine ⟨?_, ?_, ?_⟩
    · intro r
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inl r₁ => simpa using hfd r₁
      | inr r₂ => simpa using hgd r₂
    · intro r c hlt
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      obtain ⟨c', rfl⟩ := finSumFinEquiv.surjective c
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inl r₁ =>
        cases c' with
        | inl c₁ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hlt
          exact hfl r₁ c₁ (by omega)
        | inr c₂ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right,
            Fin.val_natAdd] at hlt
          have := r₁.isLt; omega
      | inr r₂ =>
        cases c' with
        | inl c₁ => simp [Matrix.fromBlocks_apply₂₁]
        | inr c₂ =>
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hlt
          exact hgl r₂ c₂ (by omega)
    · intro i r c hle
      obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
      obtain ⟨c', rfl⟩ := finSumFinEquiv.surjective c
      rw [reindex_fromBlocks_apply]
      cases r' with
      | inl r₁ =>
        cases c' with
        | inl c₁ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hle
          exact hfv i r₁ c₁ (by omega)
        | inr c₂ =>
          simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finSumFinEquiv_apply_right,
            Fin.val_natAdd] at hle
          have := r₁.isLt; omega
      | inr r₂ =>
        cases c' with
        | inl c₁ => simp
        | inr c₂ =>
          simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hle
          exact hgv i r₂ c₂ (by omega)
  | inv _ _ => simp [NCDivFormula.invHeight] at hφ

/-- Extract an `EABP R n (higmanDim φ)` representing `1 - (higmanPencil φ).evalNCPoly` whenever
`φ` is division-free (`φ.invHeight = 0`). -/
def higmanToEABP {R : Type*} [Ring R] {n : Nat} (φ : NCDivFormula R n)
    (hφ : φ.invHeight = 0) : EABP R n (higmanDim φ) where
  eps := (1 : Matrix (Fin (higmanDim φ)) (Fin (higmanDim φ)) R) - (higmanPencil φ).constPart
  lin i := -((higmanPencil φ).varPart i)
  eps_upper r c hle := by
    rcases higmanPencil_strictUpper_of_divFree φ hφ with ⟨hd, hl, _⟩
    simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp [hd r]
    · have hlt : c.val < r.val := Nat.lt_of_le_of_ne hle (fun h => hrc (Fin.ext h.symm))
      simp [hrc, hl r c hlt]
  lin_upper i r c hle := by
    rcases higmanPencil_strictUpper_of_divFree φ hφ with ⟨_, _, hv⟩
    simp [hv i r c hle]

/-- For every division-free formula `φ`, `E := higmanToEABP φ hφ` satisfies
`1 - E.matPoly = (higmanPencil φ).evalNCPoly`, and `EABP.invSeries E.matPoly` provides the explicit
two-sided inverse of `(higmanPencil φ).evalNCPoly` whose `(0, m - 1)` entry computes
`φ.toNCFormula.evalFormal`. -/
theorem higmanToEABP_spec {R : Type*} [CommRing R] {n : Nat}
    (φ : NCDivFormula R n) (hφ : φ.invHeight = 0) :
    let E := higmanToEABP φ hφ
    let hm : 0 < higmanDim φ := Nat.lt_of_lt_of_le (by decide) (two_le_higmanDim φ)
    (1 - E.matPoly = (higmanPencil φ).evalNCPoly) ∧
    ((higmanPencil φ).evalNCPoly * EABP.invSeries E.matPoly = 1) ∧
    (EABP.invSeries E.matPoly * (higmanPencil φ).evalNCPoly = 1) ∧
    (EABP.invSeries E.matPoly (firstFin hm) (lastFin hm) = φ.toNCFormula.evalFormal) := by
  intro E hm
  have heq : 1 - E.matPoly = (higmanPencil φ).evalNCPoly := by
    funext r c
    dsimp only [E, EABP.matPoly, higmanToEABP, LinearPencil.evalNCPoly, LinearPencil.evalAlg]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    simp_rw [show ∀ (x : R), algebraMap R (NCPoly R n) x = ncC x from fun _ => rfl]
    by_cases hrc : r = c
    · subst hrc
      rcases higmanPencil_strictUpper_of_divFree φ hφ with ⟨hd, _, hv⟩
      simp [hd r, fun i => hv i r r (le_refl _)]
    · simp only [hrc, ↓reduceIte, zero_sub, Matrix.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, neg_add, neg_neg]
  have h1 := EABP.one_sub_mul_invSeries E.matPoly_strictUpper
  have h2 := EABP.invSeries_mul_one_sub E.matPoly_strictUpper
  rw [heq] at h1 h2
  have hself : evalNCPolyAlg (fun i : Fin n => (ncX i : NCPoly R n))
      φ.toNCFormula.evalFormal = φ.toNCFormula.evalFormal := by
    induction φ.toNCFormula with
    | const c => simp [NCFormula.evalFormal, evalNCPolyAlg_ncC]; rfl
    | var i => simp [NCFormula.evalFormal, evalNCPolyAlg_ncX]
    | add f g ihf ihg => simp [NCFormula.evalFormal, map_add, ihf, ihg]
    | neg f ih => simp [NCFormula.evalFormal, map_neg, ih]
    | mul f g ihf ihg => simp [NCFormula.evalFormal, map_mul, ihf, ihg]
  obtain ⟨LInv, hR, hL, hcorner⟩ :=
    higmanLinearize_spec φ (fun i => ncX i) φ.toNCFormula.evalFormal
      (hself ▸ NCDivFormula.EvalInAlg.of_invHeight_zero hφ (fun i => ncX i))
  have huniq : EABP.invSeries E.matPoly = LInv := by
    dsimp only [LinearPencil.evalNCPoly] at *
    calc
      EABP.invSeries E.matPoly = EABP.invSeries E.matPoly * 1 := (mul_one _).symm
      _ = EABP.invSeries E.matPoly * (((higmanPencil φ).evalAlg fun i => ncX i) * LInv) := by
        rw [hR]
      _ = (EABP.invSeries E.matPoly * ((higmanPencil φ).evalAlg fun i => ncX i)) * LInv :=
        (Matrix.mul_assoc _ _ _).symm
      _ = 1 * LInv := by rw [h2]
      _ = LInv := one_mul _
  refine ⟨heq, h1, h2, ?_⟩
  rw [huniq]
  exact hcorner

end HigmanLinearization

/-! ## Section 3: Non-Commutative `O(n^3)` Matrix Inversion Circuit (`matrixInverseMultiCircuit`) -/

section MatrixInversionCircuit

/-- Equivalence between `Fin 1 ⊕ Fin k` and `Fin (k + 1)` placing `Fin 1` at `0` and `Fin k`
at `Fin.succ`. -/
def headTailEquiv (k : Nat) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) where
  toFun
    | .inl _ => 0
    | .inr j => j.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    cases x with
    | inl z => fin_cases z; rfl
    | inr j => rfl
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Any `(k + 1) × (k + 1)` matrix `M` equals its `1 + k` block decomposition via `headTailEquiv`. -/
lemma eq_reindex_headTail_fromBlocks {S : Type*} {k : Nat} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) S) :
    M = Matrix.reindex (headTailEquiv k) (headTailEquiv k)
      (Matrix.fromBlocks
        (fun (_ _ : Fin 1) => M 0 0)
        (fun (_ : Fin 1) (j : Fin k) => M 0 j.succ)
        (fun (i : Fin k) (_ : Fin 1) => M i.succ 0)
        (fun (i j : Fin k) => M i.succ j.succ)) := by
  ext r c
  cases r using Fin.cases <;> cases c using Fin.cases <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, headTailEquiv] <;> rfl

/-- Inductive Schur-invertibility predicate for `k × k` matrices over an arbitrary `[Ring S]`,
expressing that repeated `1 + (k - 1)` border Schur-complement elimination encounters a two-sided
invertible `(0, 0)` pivot at every stage. -/
inductive SchurInvertible {S : Type*} [Ring S] : ∀ {k : Nat}, Matrix (Fin k) (Fin k) S → Prop where
  | zero (M : Matrix (Fin 0) (Fin 0) S) : SchurInvertible M
  | succ {k : Nat} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) S) (aInv : S) :
      M 0 0 * aInv = 1 →
      aInv * M 0 0 = 1 →
      SchurInvertible (fun i j : Fin k => M i.succ j.succ - M i.succ 0 * (aInv * M 0 j.succ)) →
      SchurInvertible M

/-- Every matrix `M : Matrix (Fin k) (Fin k) (TruncNCSeries F n D)` whose constant-term matrix is
the identity `I_k` is `SchurInvertible` over `TruncNCSeries F n D`. -/
theorem schurInvertible_of_const_eq_one {F : Type*} [Field F] [DecidableEq F] {n D : Nat} :
    ∀ {k : Nat} (M : Matrix (Fin k) (Fin k) (TruncNCSeries F n D)),
      (∀ i j : Fin k, (M i j).coeff [] = if i = j then 1 else 0) →
      SchurInvertible M
  | 0, M, _ => SchurInvertible.zero M
  | k + 1, M, hM => by
    let aInv := TruncNCSeries.invTruncWith (M 0 0) (1 : F)
    have h00 : (M 0 0).coeff [] = 1 := by simpa using hM 0 0
    have hR : M 0 0 * aInv = 1 :=
      TruncNCSeries.mul_invTruncWith (M 0 0) 1 (by simp [h00]) (by simp [h00])
    have hL : aInv * M 0 0 = 1 :=
      TruncNCSeries.invTruncWith_mul (M 0 0) 1 (by simp [h00])
    have ha0 : aInv.coeff [] = 1 := by
      have hc := congrArg (fun s : TruncNCSeries F n D => s.coeff []) hR
      rw [TruncNCSeries.coeff_mul_of_le (w := []) (M 0 0) aInv (Nat.zero_le D)] at hc
      simpa [h00] using hc
    refine SchurInvertible.succ M aInv hR hL (schurInvertible_of_const_eq_one _ fun i j => ?_)
    have hi0 : (M i.succ 0).coeff [] = 0 := by
      simpa [Fin.succ_ne_zero] using hM i.succ 0
    have h0j : (M 0 j.succ).coeff [] = 0 := by
      have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [hne] using hM 0 j.succ
    have hmul1 : (aInv * M 0 j.succ).coeff [] = 0 := by
      rw [TruncNCSeries.coeff_mul_of_le (w := []) _ _ (Nat.zero_le D)]
      simp [ha0, h0j]
    have hmul2 : (M i.succ 0 * (aInv * M 0 j.succ)).coeff [] = 0 := by
      rw [TruncNCSeries.coeff_mul_of_le (w := []) _ _ (Nat.zero_le D)]
      simp [hi0, hmul1]
    have hij : (M i.succ j.succ).coeff [] = if i = j then 1 else 0 := by
      simpa [Fin.succ_inj] using hM i.succ j.succ
    simp only [TruncNCSeries.coeff_sub, hij, hmul2, sub_zero]

private lemma gatesValidFrom_snoc_valid {R : Type*} {n : Nat}
    (gs : List (NCDivGate R n)) (g : NCDivGate R n)
    (hgs : gatesValidFrom 0 gs = true) (hg : NCDivGate.valid gs.length g = true) :
    gatesValidFrom 0 (gs ++ [g]) = true := by
  rw [gatesValidFrom_append]
  simp [hgs, gatesValidFrom, hg]

private lemma invHeightStep_foldl_append {R : Type*} {n : Nat}
    (gs ext : List (NCDivGate R n)) :
    invHeightWires (gs ++ ext) =
      ext.foldl (fun acc g => acc ++ [NCDivGate.invHeightStep acc g]) (invHeightWires gs) := by
  simp [invHeightWires, List.foldl_append]

private lemma invHeightWires_snoc {R : Type*} {n : Nat}
    (gs : List (NCDivGate R n)) (g : NCDivGate R n) :
    invHeightWires (gs ++ [g]) =
      invHeightWires gs ++ [NCDivGate.invHeightStep (invHeightWires gs) g] := by
  simp [invHeightWires, List.foldl_append]

/-- DAG emitter state invariant bundling gate extension, validity, wire-index bounds, inversion
height upper bound, and algebraic wire semantics. -/
private def emitNegOne {R : Type*} [CommRing R] {n : Nat}
    (gs : List (NCDivGate R n)) : List (NCDivGate R n) × Nat :=
  (gs ++ [.const (-1)], gs.length)

private def emitNeg {R : Type*} [CommRing R] {n : Nat}
    (u : Nat) (gs : List (NCDivGate R n)) : List (NCDivGate R n) × Nat :=
  let (gs₁, c) := emitNegOne gs
  (gs₁ ++ [.mul c u], gs₁.length)

private def emitSub {R : Type*} [CommRing R] {n : Nat}
    (u v : Nat) (gs : List (NCDivGate R n)) : List (NCDivGate R n) × Nat :=
  let (gs₁, nv) := emitNeg v gs
  (gs₁ ++ [.add u nv], gs₁.length)

private def emitDotAux {R : Type*} [CommRing R] {n : Nat} :
    (k : Nat) → (Fin k → Nat) → (Fin k → Nat) → List (NCDivGate R n) → List (NCDivGate R n) × Nat
  | 0, _, _, gs => (gs ++ [.const 0], gs.length)
  | k + 1, a, b, gs =>
    let (gs₁, rest) := emitDotAux k (fun i => a i.castSucc) (fun i => b i.castSucc) gs
    let (gs₂, prod) := (gs₁ ++ [.mul (a ⟨k, Nat.lt_succ_self _⟩) (b ⟨k, Nat.lt_succ_self _⟩)], gs₁.length)
    (gs₂ ++ [.add rest prod], gs₂.length)

private def emitDot {R : Type*} [CommRing R] {n : Nat} (k : Nat)
    (a b : Fin k → Nat) (gs : List (NCDivGate R n)) : List (NCDivGate R n) × Nat :=
  emitDotAux k a b gs

private lemma emitNeg_spec {R : Type*} [CommRing R] {n : Nat} (u : Nat)
    (gs : List (NCDivGate R n)) (hgs : gatesValidFrom 0 gs = true) (hu : u < gs.length) :
    let res := emitNeg u gs
    res.1.length = gs.length + 2 ∧
    gatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length ∧
    res.2 = gs.length + 1 ∧
    (∀ i < gs.length, (invHeightWires res.1).getD i 0 = (invHeightWires gs).getD i 0) ∧
    (invHeightWires res.1).getD res.2 0 = (invHeightWires gs).getD u 0 ∧
    (∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
      acc.length = gs.length →
      ∃ ext : List S, ext.length = 2 ∧
        (acc ++ ext).getD res.2 0 = -(acc.getD u 0) ∧
        ∀ vals, EvalWiresFromInAlg x acc (res.1.drop gs.length) vals ↔
          vals = acc ++ ext) := by
  dsimp [emitNeg, emitNegOne]
  have hgs₁ : gatesValidFrom 0 (gs ++ [(NCDivGate.const (-1) : NCDivGate R n)]) = true :=
    gatesValidFrom_snoc_valid gs (NCDivGate.const (-1)) hgs rfl
  have hg₂ : NCDivGate.valid (gs ++ [(NCDivGate.const (-1) : NCDivGate R n)]).length
      (NCDivGate.mul (R := R) (n := n) gs.length u) = true := by
    simp [NCDivGate.valid]; omega
  have hgs₂ : gatesValidFrom 0
      (gs ++ [(NCDivGate.const (-1) : NCDivGate R n)] ++
        [NCDivGate.mul (R := R) (n := n) gs.length u]) = true :=
    gatesValidFrom_snoc_valid _ _ hgs₁ hg₂
  refine ⟨by simp, hgs₂, by simp, by simp, ?_, ?_, ?_⟩
  · intro i hi
    rw [invHeightWires_snoc, invHeightWires_snoc]
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      ← List.getD_eq_getElem?_getD]
  · rw [invHeightWires_snoc, invHeightWires_snoc]
    simp only [NCDivGate.invHeightStep, List.getD_eq_getElem?_getD]
    have hlen1 : (invHeightWires gs ++ [0]).length = gs.length + 1 := by
      rw [List.length_append, List.length_singleton, invHeightWires_length]
    have hlen_c : (gs ++ [(NCDivGate.const (-1) : NCDivGate R n)]).length = gs.length + 1 := by
      rw [List.length_append, List.length_singleton]
    rw [List.getElem?_append_right (by rw [hlen1, hlen_c]), hlen1, hlen_c, Nat.sub_self]
    have h2 : ((invHeightWires gs ++ [0])[u]?).getD 0 = (invHeightWires gs).getD u 0 := by
      rw [List.getElem?_append_left (by rw [invHeightWires_length]; exact hu),
        List.getD_eq_getElem?_getD]
    rw [List.getElem?_cons_zero]
    simp [h2]
  · intro S _ _ x acc hacc
    refine ⟨[algebraMap R S (-1), -(acc.getD u 0)], by simp, ?_, ?_⟩
    · simp [← hacc, List.getD_eq_getElem?_getD]
    · intro vals
      have hdrop : (gs ++ [(NCDivGate.const (-1) : NCDivGate R n)] ++
            [NCDivGate.mul (R := R) (n := n) gs.length u]).drop gs.length =
          [NCDivGate.const (-1), NCDivGate.mul gs.length u] := by
        rw [List.append_assoc, List.cons_append, List.nil_append, List.drop_left]
      rw [hdrop]
      constructor
      · intro h
        cases h with
        | @cons _ _ _ _ v₁ hs₁ ht₁ =>
          cases ht₁ with
          | @cons _ _ _ _ v₂ hs₂ ht₂ =>
            cases ht₂
            simp only [NCDivGate.EvalStep] at hs₁ hs₂
            subst hs₁
            have hcu : (acc ++ [algebraMap R S (-1)]).getD gs.length 0 *
                (acc ++ [algebraMap R S (-1)]).getD u 0 = -(acc.getD u 0) := by
              rw [List.getD_eq_getElem?_getD, ← hacc, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
              simp
            rw [hs₂, hcu]
            simp [List.append_assoc]
      · rintro rfl
        refine EvalWiresFromInAlg.cons (R := R) rfl
          (EvalWiresFromInAlg.cons (R := R) (v := -(acc.getD u 0)) ?_ ?_)
        · simp only [NCDivGate.EvalStep, List.getD_eq_getElem?_getD, ← hacc,
            List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, map_neg, map_one, neg_mul, one_mul]
          have hu_acc : u < acc.length := hacc ▸ hu
          rw [List.getElem?_append_left hu_acc]
        · simpa [List.append_assoc] using EvalWiresFromInAlg.nil (x := x)
            (acc ++ [algebraMap R S (-1), -(acc.getD u 0)])

/-- Helper: `invHeightWires` preserves earlier gate inversion heights when appending any extension `ext`. -/
private lemma invHeightWires_append_getD_left {R : Type*} {n : Nat}
    (gs ext : List (NCDivGate R n)) {i : Nat} (hi : i < gs.length) :
    (invHeightWires (gs ++ ext)).getD i 0 = (invHeightWires gs).getD i 0 := by
  induction ext using List.reverseRecOn with
  | nil => simp
  | append_singleton ext g ih =>
    rw [← List.append_assoc, invHeightWires_snoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [invHeightWires_length, List.length_append]; omega),
      ← List.getD_eq_getElem?_getD]
    exact ih

/-- Helper: appending a gate list `gs₁` from a prefix `gs` splits into `EvalWiresFromInAlg` steps cleanly. -/
private lemma evalWiresFrom_snoc_step_eval {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : Nat}
    {x : Fin n → S} {acc mid : List S} {gs : List (NCDivGate R n)} {g : NCDivGate R n} {v : S}
    (h : EvalWiresFromInAlg x acc gs mid) (hg : NCDivGate.EvalStep x mid v g) :
    EvalWiresFromInAlg x acc (gs ++ [g]) (mid ++ [v]) :=
  h.snoc_step hg

/-- Computable matrix-inversion DAG emitter on a `k × k` wire matrix `W : Fin k → Fin k → Nat`,
returning `(gs', WInv)` where `gs'` extends `gs` and `WInv` holds the wire indices of `X⁻¹`. -/
def emitMatInv {R : Type*} [CommRing R] {n : Nat} :
    (k : Nat) → List (NCDivGate R n) → (Fin k → Fin k → Nat) →
      List (NCDivGate R n) × (Fin k → Fin k → Nat)
  | 0, gs, _ => (gs, fun i => i.elim0)
  | k + 1, gs, W =>
    let a := W 0 0
    let gs₁ := gs ++ [.inv a]
    let aInv := gs.length
    -- p j = a⁻¹ * u_j for j : Fin k
    let pStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        (st.1 ++ [.mul aInv (W 0 j.succ)], fun t => if t = j then st.1.length else st.2 t))
      (gs₁, fun _ => 0)
    let gs₂ := pStep.1
    let p := pStep.2
    -- w i = v_i * a⁻¹ for i : Fin k
    let wStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) i =>
        (st.1 ++ [.mul (W i.succ 0) aInv], fun t => if t = i then st.1.length else st.2 t))
      (gs₂, fun _ => 0)
    let gs₃ := wStep.1
    let w := wStep.2
    -- S i j = D i j - v_i * p_j for i, j : Fin k
    let sStep := ((List.finRange k).flatMap fun i => (List.finRange k).map fun j => (i, j)).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Fin k → Nat)) (ij : Fin k × Fin k) =>
        let (gsCur, prod) := (st.1 ++ [.mul (W ij.1.succ 0) (p ij.2)], st.1.length)
        let (gsCur', diff) := emitSub (W ij.1.succ ij.2.succ) prod gsCur
        (gsCur', fun r c => if r = ij.1 ∧ c = ij.2 then diff else st.2 r c))
      (gs₃, fun _ _ => 0)
    let gs₄ := sStep.1
    let S := sStep.2
    -- Recursive inverse SInv of S (k × k)
    let res₅ := emitMatInv k gs₄ S
    let gs₅ := res₅.1
    let SInv := res₅.2
    -- topRight j = -(∑ r, p r * SInv r j)
    let trStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        let (gsA, dotIdx) := emitDot k p (fun r => SInv r j) st.1
        let (gsB, negIdx) := emitNeg dotIdx gsA
        (gsB, fun t => if t = j then negIdx else st.2 t))
      (gs₅, fun _ => 0)
    let gs₆ := trStep.1
    let topRight := trStep.2
    -- sv i = ∑ r, SInv i r * w r, botLeft i = -(sv i)
    let blStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat × Nat)) i =>
        let (gsA, svIdx) := emitDot k (fun r => SInv i r) w st.1
        let (gsB, negIdx) := emitNeg svIdx gsA
        (gsB, fun t => if t = i then (svIdx, negIdx) else st.2 t))
      (gs₆, fun _ => (0, 0))
    let gs₇ := blStep.1
    let sv := fun i => (blStep.2 i).1
    let botLeft := fun i => (blStep.2 i).2
    -- topLeft = a⁻¹ + ∑ r, p r * sv r
    let res₈ := emitDot k p sv gs₇
    let gs₈ := res₈.1
    let quadIdx := res₈.2
    let gs₉ := gs₈ ++ [.add aInv quadIdx]
    let topLeft := gs₈.length
    let WInv : Fin (k + 1) → Fin (k + 1) → Nat := fun r c =>
      Fin.cases (Fin.cases topLeft topRight c) (fun i => Fin.cases (botLeft i) (SInv i) c) r
    (gs₉, WInv)

/-- Full multi-output `n × n` matrix inversion circuit `INV_n : MultiOutNCDivCircuit R (n * n) (n * n)`
taking flattened matrix entries via `finProdFinEquiv` and emitting `≤ 8 * n^3 + n^2 + 2` gates of
inversion height `≤ n`. -/
def matrixInverseMultiCircuit (R : Type*) [CommRing R] (n : Nat) :
    MultiOutNCDivCircuit R (n * n) (n * n) :=
  let initGates : List (NCDivGate R (n * n)) := (List.finRange (n * n)).map .var
  let W0 : Fin n → Fin n → Nat := fun i j => (finProdFinEquiv (i, j)).val
  let (allGates, WInv) := emitMatInv n initGates W0
  { gates := allGates
    outputs := fun idx =>
      let ij := finProdFinEquiv.symm idx
      WInv ij.1 ij.2 }

private lemma emitSub_spec {R : Type*} [CommRing R] {n : Nat} (u v : Nat)
    (gs : List (NCDivGate R n)) (hgs : gatesValidFrom 0 gs = true)
    (hu : u < gs.length) (hv : v < gs.length) :
    let res := emitSub u v gs
    res.1.length = gs.length + 3 ∧
    gatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length ∧
    res.2 = gs.length + 2 ∧
    (∀ i < gs.length, (invHeightWires res.1).getD i 0 = (invHeightWires gs).getD i 0) ∧
    (invHeightWires res.1).getD res.2 0 =
      max ((invHeightWires gs).getD u 0) ((invHeightWires gs).getD v 0) ∧
    (∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
      acc.length = gs.length →
      ∃ ext : List S, ext.length = 3 ∧
        (acc ++ ext).getD res.2 0 = acc.getD u 0 - acc.getD v 0 ∧
        EvalWiresFromInAlg x acc (res.1.drop gs.length) (acc ++ ext)) := by
  have hneg := emitNeg_spec v gs hgs hv
  dsimp only [emitSub]
  set rNeg := emitNeg v gs
  have hr1 : rNeg.1.length = gs.length + 2 := hneg.1
  have hu' : u < rNeg.1.length := by omega
  have hg : NCDivGate.valid rNeg.1.length (NCDivGate.add (R := R) (n := n) u rNeg.2) = true := by
    have hlt : rNeg.2 < rNeg.1.length := hneg.2.2.1
    simp [NCDivGate.valid, hu', hlt]
  have hval : gatesValidFrom 0 (rNeg.1 ++ [NCDivGate.add u rNeg.2]) = true :=
    gatesValidFrom_snoc_valid rNeg.1 (NCDivGate.add u rNeg.2) hneg.2.1 hg
  refine ⟨by simp [hr1], hval, by simp [hr1], by simp [hr1], ?_, ?_, ?_⟩
  · intro i hi
    rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [invHeightWires_length]; omega),
      ← List.getD_eq_getElem?_getD]
    exact hneg.2.2.2.2.1 i hi
  · rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [invHeightWires_length, hr1]),
      invHeightWires_length, hr1]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      NCDivGate.invHeightStep]
    have hinvU : (invHeightWires rNeg.1).getD u 0 = (invHeightWires gs).getD u 0 :=
      hneg.2.2.2.2.1 u hu
    have hinvV : (invHeightWires rNeg.1).getD rNeg.2 0 = (invHeightWires gs).getD v 0 :=
      hneg.2.2.2.2.2.1
    rw [hinvU, hinvV]
  · intro S _ _ x acc hacc
    obtain ⟨ext₁, hext₁_len, hnv, hEvalNeg⟩ := hneg.2.2.2.2.2.2 x acc hacc
    have hev₁ : EvalWiresFromInAlg x acc (rNeg.1.drop gs.length) (acc ++ ext₁) :=
      (hEvalNeg (acc ++ ext₁)).mpr rfl
    have hpref : rNeg.1 = gs ++ rNeg.1.drop gs.length := by
      -- `emitNeg` only appends 2 gates to `gs`.
      dsimp [rNeg, emitNeg, emitNegOne]
      simp [List.append_assoc]
    have hdrop : (rNeg.1 ++ [NCDivGate.add (R := R) (n := n) u rNeg.2]).drop gs.length =
        rNeg.1.drop gs.length ++ [NCDivGate.add u rNeg.2] := by
      have hlen : gs.length ≤ rNeg.1.length := by omega
      rw [List.drop_append_of_le_length hlen]
    have hu_acc : (acc ++ ext₁).getD u 0 = acc.getD u 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    have hstep : NCDivGate.EvalStep (R := R) x (acc ++ ext₁) (acc.getD u 0 - acc.getD v 0)
        (NCDivGate.add u rNeg.2) := by
      dsimp only [NCDivGate.EvalStep]
      rw [hu_acc, hnv, sub_eq_add_neg]
    refine ⟨ext₁ ++ [acc.getD u 0 - acc.getD v 0], by simp [hext₁_len], ?_, ?_⟩
    · rw [← List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_append, hacc, hext₁_len, hr1]),
        List.length_append, hacc, hext₁_len, hr1, Nat.sub_self, List.getElem?_cons_zero]
      rfl
    · rw [hdrop, ← List.append_assoc]
      exact evalWiresFrom_snoc_step_eval hev₁ hstep

private lemma emitDotAux_spec {R : Type*} [CommRing R] {n : Nat} :
    ∀ (k : Nat) (a b : Fin k → Nat) (gs : List (NCDivGate R n)),
      gatesValidFrom 0 gs = true →
      (∀ i : Fin k, a i < gs.length ∧ b i < gs.length) →
      let res := emitDotAux k a b gs
      res.1.length = gs.length + (2 * k + 1) ∧
      (∃ ext : List (NCDivGate R n), res.1 = gs ++ ext) ∧
      gatesValidFrom 0 res.1 = true ∧
      res.2 < res.1.length ∧
      res.2 = gs.length + 2 * k ∧
      (∀ idx < gs.length, (invHeightWires res.1).getD idx 0 = (invHeightWires gs).getD idx 0) ∧
      (invHeightWires res.1).getD res.2 0 ≤
        Finset.univ.sup (fun i : Fin k => max ((invHeightWires gs).getD (a i) 0)
          ((invHeightWires gs).getD (b i) 0)) ∧
      (∀ {S : Type*} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
        acc.length = gs.length →
        ∃ ext : List S, ext.length = 2 * k + 1 ∧
          (acc ++ ext).getD res.2 0 = ∑ i : Fin k, acc.getD (a i) 0 * acc.getD (b i) 0 ∧
          EvalWiresFromInAlg x acc (res.1.drop gs.length) (acc ++ ext))
  | 0, a, b, gs, hgs, _ => by
    dsimp [emitDotAux]
    refine ⟨by simp, ⟨[.const 0], rfl⟩,
      gatesValidFrom_snoc_valid gs (.const 0) hgs rfl, by simp, by simp, ?_, ?_, ?_⟩
    · intro idx hidx
      rw [invHeightWires_append_getD_left gs [.const 0] hidx]
    · rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [invHeightWires_length]),
        invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
      simp [NCDivGate.invHeightStep]
    · intro S _ _ x acc hacc
      refine ⟨[0], rfl, ?_, ?_⟩
      · simp [← hacc, List.getD_eq_getElem?_getD]
      · rw [List.drop_left]
        exact EvalWiresFromInAlg.cons (R := R) (by simp [NCDivGate.EvalStep])
          (EvalWiresFromInAlg.nil _)
  | k + 1, a, b, gs, hgs, hab => by
    dsimp only [emitDotAux]
    have hab' : ∀ i : Fin k, a i.castSucc < gs.length ∧ b i.castSucc < gs.length :=
      fun i => hab i.castSucc
    obtain ⟨hlen₁, ⟨ext₁, heq₁⟩, hval₁, hrest_lt, hrest_eq, hih_left, hih_max, hEval₁⟩ :=
      emitDotAux_spec k (fun i => a i.castSucc) (fun i => b i.castSucc) gs hgs hab'
    set res₁ := emitDotAux k (fun i => a i.castSucc) (fun i => b i.castSucc) gs
    have ha_k : a ⟨k, Nat.lt_succ_self _⟩ < res₁.1.length := by
      have := (hab ⟨k, Nat.lt_succ_self k⟩).1; omega
    have hb_k : b ⟨k, Nat.lt_succ_self _⟩ < res₁.1.length := by
      have := (hab ⟨k, Nat.lt_succ_self k⟩).2; omega
    have hg_mul : NCDivGate.valid res₁.1.length
        (NCDivGate.mul (R := R) (n := n) (a ⟨k, Nat.lt_succ_self _⟩)
          (b ⟨k, Nat.lt_succ_self _⟩)) = true := by
      simp [NCDivGate.valid, ha_k, hb_k]
    have hval₂ : gatesValidFrom 0
        (res₁.1 ++ [(NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩)
          (b ⟨k, Nat.lt_succ_self _⟩) : NCDivGate R n)]) = true :=
      gatesValidFrom_snoc_valid _ _ hval₁ hg_mul
    have hrest_lt₂ : res₁.2 <
        (res₁.1 ++ [(NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩)
          (b ⟨k, Nat.lt_succ_self _⟩) : NCDivGate R n)]).length := by
      simp; omega
    have hg_add : NCDivGate.valid
        (res₁.1 ++ [(NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩)
          (b ⟨k, Nat.lt_succ_self _⟩) : NCDivGate R n)]).length
        (NCDivGate.add (R := R) (n := n) res₁.2 res₁.1.length) = true := by
      simp [NCDivGate.valid, Nat.le_of_lt hrest_lt]
    have hval₃ := gatesValidFrom_snoc_valid _ _ hval₂ hg_add
    refine ⟨by simp [hlen₁]; omega,
      ⟨ext₁ ++ [(NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩)
          (b ⟨k, Nat.lt_succ_self _⟩) : NCDivGate R n),
        NCDivGate.add res₁.2 res₁.1.length],
        by rw [heq₁]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩,
      hval₃, by simp [hlen₁], by simp [hlen₁]; omega, ?_, ?_, ?_⟩
    · intro idx hidx
      rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [invHeightWires_length, List.length_append]; omega),
        ← List.getD_eq_getElem?_getD, invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [invHeightWires_length]; omega),
        ← List.getD_eq_getElem?_getD]
      exact hih_left idx hidx
    · let S_sup := Finset.univ.sup (fun i : Fin (k + 1) =>
        max ((invHeightWires gs).getD (a i) 0) ((invHeightWires gs).getD (b i) 0))
      have ha_le : (invHeightWires gs).getD (a ⟨k, Nat.lt_succ_self _⟩) 0 ≤ S_sup :=
        le_trans (le_max_left _ _)
          (Finset.le_sup (f := fun i : Fin (k + 1) =>
            max ((invHeightWires gs).getD (a i) 0) ((invHeightWires gs).getD (b i) 0))
            (Finset.mem_univ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))))
      have hb_le : (invHeightWires gs).getD (b ⟨k, Nat.lt_succ_self _⟩) 0 ≤ S_sup :=
        le_trans (le_max_right _ _)
          (Finset.le_sup (f := fun i : Fin (k + 1) =>
            max ((invHeightWires gs).getD (a i) 0) ((invHeightWires gs).getD (b i) 0))
            (Finset.mem_univ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))))
      have hsub_sup : Finset.univ.sup (fun i : Fin k =>
          max ((invHeightWires gs).getD (a i.castSucc) 0)
              ((invHeightWires gs).getD (b i.castSucc) 0)) ≤ S_sup := by
        refine Finset.sup_le fun i _ => ?_
        exact Finset.le_sup (f := fun t : Fin (k + 1) =>
          max ((invHeightWires gs).getD (a t) 0) ((invHeightWires gs).getD (b t) 0))
          (Finset.mem_univ i.castSucc)
      have hrest_le : (invHeightWires res₁.1).getD res₁.2 0 ≤ S_sup := hih_max.trans hsub_sup
      set gMul := NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩) (b ⟨k, Nat.lt_succ_self _⟩)
      set gs₂ := res₁.1 ++ [gMul]
      have hmul_inv : (invHeightWires gs₂).getD res₁.1.length 0 ≤ S_sup := by
        rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [invHeightWires_length]),
          invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
        simp only [Option.getD_some, NCDivGate.invHeightStep]
        have ha' : (invHeightWires res₁.1).getD (a ⟨k, Nat.lt_succ_self _⟩) 0 =
            (invHeightWires gs).getD (a ⟨k, Nat.lt_succ_self _⟩) 0 :=
          hih_left _ (hab ⟨k, Nat.lt_succ_self _⟩).1
        have hb' : (invHeightWires res₁.1).getD (b ⟨k, Nat.lt_succ_self _⟩) 0 =
            (invHeightWires gs).getD (b ⟨k, Nat.lt_succ_self _⟩) 0 :=
          hih_left _ (hab ⟨k, Nat.lt_succ_self _⟩).2
        dsimp only [gMul]
        rw [ha', hb']
        exact max_le ha_le hb_le
      have hrest₂ : (invHeightWires gs₂).getD res₁.2 0 = (invHeightWires res₁.1).getD res₁.2 0 :=
        invHeightWires_append_getD_left res₁.1 [gMul] hrest_lt
      rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [invHeightWires_length]),
        invHeightWires_length]
      simp only [gs₂, List.length_append, List.length_singleton, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, NCDivGate.invHeightStep]
      rw [hrest₂]
      exact max_le hrest_le hmul_inv
    · intro S _ _ x acc hacc
      obtain ⟨ext_s, hext_len, hdot, hEval_s⟩ := hEval₁ x acc hacc
      have hlen_acc₁ : (acc ++ ext_s).length = res₁.1.length := by
        rw [List.length_append, hacc, hext_len, hlen₁]
      have hdrop_all :
          ((res₁.1 ++ [(NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩)
              (b ⟨k, Nat.lt_succ_self _⟩) : NCDivGate R n)]) ++
            [NCDivGate.add (R := R) (n := n) res₁.2 res₁.1.length]).drop gs.length =
            res₁.1.drop gs.length ++
              [NCDivGate.mul (a ⟨k, Nat.lt_succ_self _⟩) (b ⟨k, Nat.lt_succ_self _⟩),
               NCDivGate.add res₁.2 res₁.1.length] := by
        rw [heq₁, List.append_assoc, List.append_assoc, List.drop_left]
        simp
      let pVal := acc.getD (a ⟨k, Nat.lt_succ_self _⟩) 0 *
        acc.getD (b ⟨k, Nat.lt_succ_self _⟩) 0
      let sumVal := (∑ i : Fin k, acc.getD (a i.castSucc) 0 * acc.getD (b i.castSucc) 0) + pVal
      have hstep₁ : NCDivGate.EvalStep (R := R) x (acc ++ ext_s) pVal
          (NCDivGate.mul (a ⟨k, Nat.lt_succ_self k⟩) (b ⟨k, Nat.lt_succ_self k⟩)) := by
        simp only [NCDivGate.EvalStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by have := (hab ⟨k, Nat.lt_succ_self k⟩).1; omega),
          List.getElem?_append_left (by have := (hab ⟨k, Nat.lt_succ_self k⟩).2; omega)]
        rfl
      have hstep₂ : NCDivGate.EvalStep (R := R) x ((acc ++ ext_s) ++ [pVal]) sumVal
          (.add res₁.2 res₁.1.length) := by
        simp only [NCDivGate.EvalStep]
        have hL : ((acc ++ ext_s) ++ [pVal]).getD res₁.2 0 =
            ∑ i : Fin k, acc.getD (a i.castSucc) 0 * acc.getD (b i.castSucc) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hdot
        have hR : ((acc ++ ext_s) ++ [pVal]).getD res₁.1.length 0 = pVal := by
          rw [List.getD_eq_getElem?_getD, ← hlen_acc₁, List.getElem?_append_right (le_refl _),
            Nat.sub_self]
          rfl
        rw [hL, hR]
      refine ⟨ext_s ++ [pVal, sumVal], by simp [hext_len]; omega, ?_, ?_⟩
      · have hout_eq : gs.length + (2 * k + 1) + 1 = gs.length + 2 * (k + 1) := by omega
        have hext_eq : acc ++ (ext_s ++ [pVal, sumVal]) =
            ((acc ++ ext_s) ++ [pVal]) ++ [sumVal] := by simp [List.append_assoc]
        rw [hext_eq, List.getD_eq_getElem?_getD]
        have hidx_eq : gs.length + (2 * k + 1) + 1 = ((acc ++ ext_s) ++ [pVal]).length := by
          simp [hacc, hext_len]; omega
        have hout_idx : ((acc ++ ext_s) ++ [pVal] ++ [sumVal])[gs.length + (2 * k + 1) + 1]?.getD 0 =
            sumVal := by
          rw [hidx_eq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        rw [List.length_append, List.length_singleton, hlen₁, hout_idx]
        simp only [sumVal, pVal, Fin.sum_univ_castSucc]
        rfl
      · rw [hdrop_all, show acc ++ (ext_s ++ [pVal, sumVal]) = ((acc ++ ext_s) ++ [pVal]) ++ [sumVal]
          by simp [List.append_assoc]]
        have hStep := evalWiresFrom_snoc_step_eval (evalWiresFrom_snoc_step_eval hEval_s hstep₁) hstep₂
        simpa [List.append_assoc] using hStep

/-- Arithmetic step bounding the gate overhead of `emitMatInv (k + 1)` by `8 * (k + 1)^3`. -/
private lemma matInv_gate_bound (k e₅ : Nat) (h5 : e₅ ≤ 8 * k ^ 3) :
    1 + k + k + 4 * (k * k) + e₅ + (2 * k + 3) * k + (2 * k + 3) * k + (2 * k + 1) + 1 ≤
      8 * (k + 1) ^ 3 := by
  have heq1 :
      1 + k + k + 4 * (k * k) + e₅ + (2 * k + 3) * k + (2 * k + 3) * k + (2 * k + 1) + 1 =
        e₅ + (8 * k ^ 2 + 10 * k + 3) := by ring
  have heq2 : 8 * (k + 1) ^ 3 = 8 * k ^ 3 + (24 * k ^ 2 + 24 * k + 8) := by ring
  have h1 : 8 * k ^ 2 ≤ 24 * k ^ 2 := Nat.mul_le_mul_right _ (by decide)
  rw [heq1, heq2]
  omega

section

universe uS

private lemma fold_negDot_aux {R : Type*} [CommRing R] {n k B : Nat} :
    ∀ (idxList : List (Fin k)) (g0 : List (NCDivGate R n))
      (f0 : Fin k → Nat) (vecL : Fin k → Nat) (matR : Fin k → Fin k → Nat),
      idxList.Nodup →
      gatesValidFrom 0 g0 = true →
      (∀ r : Fin k, vecL r < g0.length ∧ (invHeightWires g0).getD (vecL r) 0 ≤ B) →
      (∀ r j : Fin k, matR r j < g0.length ∧ (invHeightWires g0).getD (matR r j) 0 ≤ B) →
      (∀ t, t ∉ idxList → f0 t < g0.length ∧ (invHeightWires g0).getD (f0 t) 0 ≤ B) →
      let res := idxList.foldl
        (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
          let (gsA, dotIdx) := emitDot k vecL (fun r => matR r j) st.1
          let (gsB, negIdx) := emitNeg dotIdx gsA
          (gsB, fun t => if t = j then negIdx else st.2 t))
        (g0, f0)
      (∃ ext : List (NCDivGate R n), res.1 = g0 ++ ext ∧
        ext.length = (2 * k + 3) * idxList.length) ∧
      gatesValidFrom 0 res.1 = true ∧
      (∀ t : Fin k, res.2 t < res.1.length ∧ (invHeightWires res.1).getD (res.2 t) 0 ≤ B) ∧
      (∀ q < g0.length, (invHeightWires res.1).getD q 0 = (invHeightWires g0).getD q 0) ∧
      (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc0 : List S),
        acc0.length = g0.length →
        ∃ ext : List S, ext.length = (2 * k + 3) * idxList.length ∧
          EvalWiresFromInAlg x acc0 (res.1.drop g0.length) (acc0 ++ ext) ∧
          (∀ j ∈ idxList, (acc0 ++ ext).getD (res.2 j) 0 =
            -(∑ r : Fin k, acc0.getD (vecL r) 0 * acc0.getD (matR r j) 0)) ∧
          (∀ t ∉ idxList, (acc0 ++ ext).getD (res.2 t) 0 = acc0.getD (f0 t) 0)) := by
  intro idxList
  induction idxList with
  | nil =>
    intro g0 f0 vecL matR _ hg0 _ _ hf0
    refine ⟨⟨[], by simp⟩, hg0, fun t => hf0 t (by simp), fun _ _ => by simp, ?_⟩
    intro S _ _ x acc0 _
    refine ⟨[], rfl, ?_, fun _ h => absurd h (by simp), fun _ _ => by simp⟩
    simp only [List.foldl_nil, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
    exact EvalWiresFromInAlg.nil _
  | cons hd tl ih_d =>
    intro g0 f0 vecL matR hnd hg0 hvecL hmatR hf0
    rw [List.nodup_cons] at hnd
    obtain ⟨hlenA, ⟨extA, heqA⟩, hvalA, hdot_lt, _, hprefA, hsupA, hEvalA⟩ :=
      emitDotAux_spec k vecL (fun r => matR r hd) g0 hg0
        (fun r => ⟨(hvecL r).1, (hmatR r hd).1⟩)
    set rA := emitDot k vecL (fun r => matR r hd) g0
    change rA.1.length = g0.length + (2 * k + 1) at hlenA
    change rA.1 = g0 ++ extA at heqA
    change gatesValidFrom 0 rA.1 = true at hvalA
    change rA.2 < rA.1.length at hdot_lt
    change ∀ idx < g0.length, (invHeightWires rA.1).getD idx 0 = (invHeightWires g0).getD idx 0 at hprefA
    change (invHeightWires rA.1).getD rA.2 0 ≤ _ at hsupA
    change ∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
      acc.length = g0.length →
      ∃ ext : List S, ext.length = 2 * k + 1 ∧
        (acc ++ ext).getD rA.2 0 = ∑ i : Fin k, acc.getD (vecL i) 0 * acc.getD (matR i hd) 0 ∧
        EvalWiresFromInAlg x acc (rA.1.drop g0.length) (acc ++ ext) at hEvalA
    have hdot_H : (invHeightWires rA.1).getD rA.2 0 ≤ B := by
      refine hsupA.trans (Finset.sup_le fun r _ => ?_)
      exact max_le (hvecL r).2 (hmatR r hd).2
    set rB := emitNeg rA.2 rA.1
    have hnegB := emitNeg_spec rA.2 rA.1 hvalA hdot_lt
    have hprefB : ∀ q < g0.length, (invHeightWires rB.1).getD q 0 = (invHeightWires g0).getD q 0 :=
      fun q hq => by
        rw [hnegB.2.2.2.2.1 q (by rw [hlenA]; omega), hprefA q hq]
    have heqB : ∃ extB : List (NCDivGate R n), rB.1 = g0 ++ extB ∧ extB.length = 2 * k + 3 := by
      dsimp [rB, emitNeg, emitNegOne]
      refine ⟨extA ++ [(NCDivGate.const (-1) : NCDivGate R n),
          NCDivGate.mul rA.1.length rA.2],
        by rw [heqA]; simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
      have := congrArg List.length heqA
      rw [hlenA, List.length_append] at this
      simp; omega
    rcases heqB with ⟨extB, heq_B, hlen_B⟩
    have hneg_H : (invHeightWires rB.1).getD rB.2 0 ≤ B := by
      rw [hnegB.2.2.2.2.2.1]; exact hdot_H
    obtain ⟨⟨ext_tl, heq_tl, hlen_tl⟩, hval_tl, hres_tl, hpref_tl, hEval_tl⟩ :=
      ih_d rB.1 (fun t => if t = hd then rB.2 else f0 t) vecL matR hnd.2 hnegB.2.1
        (fun r => ⟨by rw [heq_B, List.length_append]; have := (hvecL r).1; omega,
          by rw [hprefB _ (hvecL r).1]; exact (hvecL r).2⟩)
        (fun r j => ⟨by rw [heq_B, List.length_append]; have := (hmatR r j).1; omega,
          by rw [hprefB _ (hmatR r j).1]; exact (hmatR r j).2⟩)
        (fun t ht => by
          by_cases hth : t = hd
          · simp only [hth, ↓reduceIte]
            exact ⟨hnegB.2.2.1, hneg_H⟩
          · have hf0t := hf0 t (by simp [hth, ht])
            simp only [hth, ↓reduceIte]
            exact ⟨by rw [heq_B, List.length_append]; omega,
              by rw [hprefB _ hf0t.1]; exact hf0t.2⟩)
    refine ⟨⟨extB ++ ext_tl,
        by dsimp only [List.foldl_cons]; rw [heq_tl, heq_B, List.append_assoc],
        by simp [hlen_B, hlen_tl]; ring⟩,
      hval_tl, hres_tl, ?_, ?_⟩
    · intro q hq
      dsimp only [List.foldl_cons]
      rw [hpref_tl q (by rw [heq_B, List.length_append]; omega), hprefB q hq]
    · intro S _ _ x acc0 hacc0
      obtain ⟨extA_v, hextA_len, hdot_v, hEvalA_v⟩ := hEvalA x acc0 hacc0
      obtain ⟨extNeg_v, hextNeg_len, hneg_v, hEvalNeg_v⟩ :=
        hnegB.2.2.2.2.2.2 x (acc0 ++ extA_v) (by rw [List.length_append, hacc0, hextA_len, hlenA])
      obtain ⟨ext_tl_v, hext_tl_len, hEval_tl_v, hmem_tl_v, hnmem_tl_v⟩ :=
        hEval_tl x ((acc0 ++ extA_v) ++ extNeg_v)
          (by simp [hacc0, hextA_len, hextNeg_len, heq_B, hlen_B])
      refine ⟨(extA_v ++ extNeg_v) ++ ext_tl_v,
        by simp [hextA_len, hextNeg_len, hext_tl_len]; ring, ?_, ?_, ?_⟩
      · dsimp only [List.foldl_cons]
        let stepFn : List (NCDivGate R n) × (Fin k → Nat) → Fin k →
            List (NCDivGate R n) × (Fin k → Nat) :=
          fun st j =>
            let (gsA, dotIdx) := emitDot k vecL (fun r => matR r j) st.1
            let (gsB, negIdx) := emitNeg dotIdx gsA
            (gsB, fun t => if t = j then negIdx else st.2 t)
        have hdrop_split : (tl.foldl stepFn (rB.1, fun t => if t = hd then rB.2 else f0 t)).1.drop
              g0.length =
            rA.1.drop g0.length ++ (rB.1.drop rA.1.length ++
              (tl.foldl stepFn (rB.1, fun t => if t = hd then rB.2 else f0 t)).1.drop
                rB.1.length) := by
          have hrA_drop : rA.1.drop g0.length = extA := by rw [heqA, List.drop_left]
          have hrB_eq : rB.1 = rA.1 ++
              [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            dsimp [rB, emitNeg, emitNegOne]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hrB_drop : rB.1.drop rA.1.length =
              [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            rw [hrB_eq, List.drop_left]
          have heq_ext : extB =
              extA ++ [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            have h2 : g0 ++ extB = g0 ++
                (extA ++ [(NCDivGate.const (-1) : NCDivGate R n),
                  NCDivGate.mul rA.1.length rA.2]) := by
              rw [← heq_B, hrB_eq, heqA, List.append_assoc]
            exact List.append_cancel_left h2
          change (tl.foldl stepFn (rB.1, fun t => if t = hd then rB.2 else f0 t)).1 =
              rB.1 ++ ext_tl at heq_tl
          rw [heq_tl, List.drop_left, hrB_drop, heq_B, List.append_assoc, List.drop_left,
            heq_ext, hrA_drop, List.append_assoc]
        rw [show (tl.foldl stepFn (rB.1, fun t => if t = hd then rB.2 else f0 t)).1.drop
              g0.length = _ from hdrop_split,
          show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        exact hEvalA_v.append (((hEvalNeg_v ((acc0 ++ extA_v) ++ extNeg_v)).mpr rfl).append hEval_tl_v)
      · intro j hj
        dsimp only [List.foldl_cons]
        rw [show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        rcases List.mem_cons.mp hj with rfl | hj_tl
        · rw [hnmem_tl_v j hnd.1]
          simp only [↓reduceIte]
          rw [hneg_v, hdot_v]
        · rw [hmem_tl_v j hj_tl]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hacc0, hextA_len]; have := (hvecL r).1; omega),
            List.getElem?_append_left (by have := (hvecL r).1; omega),
            List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hacc0, hextA_len]; have := (hmatR r j).1; omega),
            List.getElem?_append_left (by have := (hmatR r j).1; omega)]
          rfl
      · intro t htn
        have hne : t ≠ hd := fun h => htn (h ▸ List.mem_cons_self)
        have hntl : t ∉ tl := fun h => htn (List.mem_cons_of_mem _ h)
        dsimp only [List.foldl_cons]
        rw [show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        rw [hnmem_tl_v t hntl]
        simp only [hne, ↓reduceIte]
        have hf0t := hf0 t htn
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hacc0, hextA_len]; omega),
          List.getElem?_append_left (by simp [hacc0]; omega),
          ← List.getD_eq_getElem?_getD]

private lemma fold_dotPair_aux {R : Type*} [CommRing R] {n k B : Nat} :
    ∀ (idxList : List (Fin k)) (g0 : List (NCDivGate R n))
      (f0 : Fin k → Nat × Nat) (matL : Fin k → Fin k → Nat) (vecR : Fin k → Nat),
      idxList.Nodup →
      gatesValidFrom 0 g0 = true →
      (∀ i r : Fin k, matL i r < g0.length ∧ (invHeightWires g0).getD (matL i r) 0 ≤ B) →
      (∀ r : Fin k, vecR r < g0.length ∧ (invHeightWires g0).getD (vecR r) 0 ≤ B) →
      (∀ t, t ∉ idxList → (f0 t).1 < g0.length ∧ (f0 t).2 < g0.length ∧
        (invHeightWires g0).getD (f0 t).1 0 ≤ B ∧ (invHeightWires g0).getD (f0 t).2 0 ≤ B) →
      let res := idxList.foldl
        (fun (st : List (NCDivGate R n) × (Fin k → Nat × Nat)) i =>
          let (gsA, svIdx) := emitDot k (fun r => matL i r) vecR st.1
          let (gsB, negIdx) := emitNeg svIdx gsA
          (gsB, fun t => if t = i then (svIdx, negIdx) else st.2 t))
        (g0, f0)
      (∃ ext : List (NCDivGate R n), res.1 = g0 ++ ext ∧
        ext.length = (2 * k + 3) * idxList.length) ∧
      gatesValidFrom 0 res.1 = true ∧
      (∀ t : Fin k, (res.2 t).1 < res.1.length ∧ (res.2 t).2 < res.1.length ∧
        (invHeightWires res.1).getD (res.2 t).1 0 ≤ B ∧
        (invHeightWires res.1).getD (res.2 t).2 0 ≤ B) ∧
      (∀ q < g0.length, (invHeightWires res.1).getD q 0 = (invHeightWires g0).getD q 0) ∧
      (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc0 : List S),
        acc0.length = g0.length →
        ∃ ext : List S, ext.length = (2 * k + 3) * idxList.length ∧
          EvalWiresFromInAlg x acc0 (res.1.drop g0.length) (acc0 ++ ext) ∧
          (∀ i ∈ idxList,
            (acc0 ++ ext).getD (res.2 i).1 0 =
              (∑ r : Fin k, acc0.getD (matL i r) 0 * acc0.getD (vecR r) 0) ∧
            (acc0 ++ ext).getD (res.2 i).2 0 =
              -(∑ r : Fin k, acc0.getD (matL i r) 0 * acc0.getD (vecR r) 0)) ∧
          (∀ t ∉ idxList,
            (acc0 ++ ext).getD (res.2 t).1 0 = acc0.getD (f0 t).1 0 ∧
            (acc0 ++ ext).getD (res.2 t).2 0 = acc0.getD (f0 t).2 0)) := by
  intro idxList
  induction idxList with
  | nil =>
    intro g0 f0 matL vecR _ hg0 _ _ hf0
    refine ⟨⟨[], by simp⟩, hg0, fun t => hf0 t (by simp), fun _ _ => by simp, ?_⟩
    intro S _ _ x acc0 _
    refine ⟨[], rfl, ?_, fun _ h => absurd h (by simp), fun _ _ => ⟨by simp, by simp⟩⟩
    simp only [List.foldl_nil, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
    exact EvalWiresFromInAlg.nil _
  | cons hd tl ih_d =>
    intro g0 f0 matL vecR hnd hg0 hmatL hvecR hf0
    rw [List.nodup_cons] at hnd
    obtain ⟨hlenA, ⟨extA, heqA⟩, hvalA, hdot_lt, _, hprefA, hsupA, hEvalA⟩ :=
      emitDotAux_spec k (fun r => matL hd r) vecR g0 hg0
        (fun r => ⟨(hmatL hd r).1, (hvecR r).1⟩)
    set rA := emitDot k (fun r => matL hd r) vecR g0
    change rA.1.length = g0.length + (2 * k + 1) at hlenA
    change rA.1 = g0 ++ extA at heqA
    change gatesValidFrom 0 rA.1 = true at hvalA
    change rA.2 < rA.1.length at hdot_lt
    change ∀ idx < g0.length, (invHeightWires rA.1).getD idx 0 = (invHeightWires g0).getD idx 0 at hprefA
    change (invHeightWires rA.1).getD rA.2 0 ≤ _ at hsupA
    change ∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
      acc.length = g0.length →
      ∃ ext : List S, ext.length = 2 * k + 1 ∧
        (acc ++ ext).getD rA.2 0 = ∑ i : Fin k, acc.getD (matL hd i) 0 * acc.getD (vecR i) 0 ∧
        EvalWiresFromInAlg x acc (rA.1.drop g0.length) (acc ++ ext) at hEvalA
    have hdot_H : (invHeightWires rA.1).getD rA.2 0 ≤ B := by
      refine hsupA.trans (Finset.sup_le fun r _ => ?_)
      exact max_le (hmatL hd r).2 (hvecR r).2
    set rB := emitNeg rA.2 rA.1
    have hnegB := emitNeg_spec rA.2 rA.1 hvalA hdot_lt
    have hprefB : ∀ q < g0.length, (invHeightWires rB.1).getD q 0 = (invHeightWires g0).getD q 0 :=
      fun q hq => by rw [hnegB.2.2.2.2.1 q (by rw [hlenA]; omega), hprefA q hq]
    have heqB : ∃ extB : List (NCDivGate R n), rB.1 = g0 ++ extB ∧ extB.length = 2 * k + 3 := by
      dsimp [rB, emitNeg, emitNegOne]
      refine ⟨extA ++ [(NCDivGate.const (-1) : NCDivGate R n),
          NCDivGate.mul rA.1.length rA.2],
        by rw [heqA]; simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
      have := congrArg List.length heqA
      rw [hlenA, List.length_append] at this
      simp; omega
    rcases heqB with ⟨extB, heq_B, hlen_B⟩
    have hdot_B_lt : rA.2 < rB.1.length := by
      have hB_len : rB.1.length = rA.1.length + 2 := hnegB.1
      omega
    have hdot_B_H : (invHeightWires rB.1).getD rA.2 0 ≤ B := by
      rw [hnegB.2.2.2.2.1 rA.2 hdot_lt]; exact hdot_H
    have hneg_H : (invHeightWires rB.1).getD rB.2 0 ≤ B := by
      rw [hnegB.2.2.2.2.2.1]; exact hdot_H
    obtain ⟨⟨ext_tl, heq_tl, hlen_tl⟩, hval_tl, hres_tl, hpref_tl, hEval_tl⟩ :=
      ih_d rB.1 (fun t => if t = hd then (rA.2, rB.2) else f0 t) matL vecR hnd.2 hnegB.2.1
        (fun i r => ⟨by rw [heq_B, List.length_append]; have := (hmatL i r).1; omega,
          by rw [hprefB _ (hmatL i r).1]; exact (hmatL i r).2⟩)
        (fun r => ⟨by rw [heq_B, List.length_append]; have := (hvecR r).1; omega,
          by rw [hprefB _ (hvecR r).1]; exact (hvecR r).2⟩)
        (fun t ht => by
          by_cases hth : t = hd
          · simp only [hth, ↓reduceIte]
            exact ⟨hdot_B_lt, hnegB.2.2.1, hdot_B_H, hneg_H⟩
          · have hf0t := hf0 t (by simp [hth, ht])
            simp only [hth, ↓reduceIte]
            exact ⟨by rw [heq_B, List.length_append]; have := hf0t.1; omega,
              by rw [heq_B, List.length_append]; have := hf0t.2.1; omega,
              by rw [hprefB _ hf0t.1]; exact hf0t.2.2.1,
              by rw [hprefB _ hf0t.2.1]; exact hf0t.2.2.2⟩)
    refine ⟨⟨extB ++ ext_tl,
        by dsimp only [List.foldl_cons]; rw [heq_tl, heq_B, List.append_assoc],
        by simp [hlen_B, hlen_tl]; ring⟩,
      hval_tl, hres_tl, ?_, ?_⟩
    · intro q hq
      dsimp only [List.foldl_cons]
      rw [hpref_tl q (by rw [heq_B, List.length_append]; omega), hprefB q hq]
    · intro S _ _ x acc0 hacc0
      obtain ⟨extA_v, hextA_len, hdot_v, hEvalA_v⟩ := hEvalA x acc0 hacc0
      obtain ⟨extNeg_v, hextNeg_len, hneg_v, hEvalNeg_v⟩ :=
        hnegB.2.2.2.2.2.2 x (acc0 ++ extA_v) (by rw [List.length_append, hacc0, hextA_len, hlenA])
      obtain ⟨ext_tl_v, hext_tl_len, hEval_tl_v, hmem_tl_v, hnmem_tl_v⟩ :=
        hEval_tl x ((acc0 ++ extA_v) ++ extNeg_v)
          (by simp [hacc0, hextA_len, hextNeg_len, heq_B, hlen_B])
      refine ⟨(extA_v ++ extNeg_v) ++ ext_tl_v,
        by simp [hextA_len, hextNeg_len, hext_tl_len]; ring, ?_, ?_, ?_⟩
      · dsimp only [List.foldl_cons]
        let stepFn : List (NCDivGate R n) × (Fin k → Nat × Nat) → Fin k →
            List (NCDivGate R n) × (Fin k → Nat × Nat) :=
          fun st i =>
            let (gsA, svIdx) := emitDot k (fun r => matL i r) vecR st.1
            let (gsB, negIdx) := emitNeg svIdx gsA
            (gsB, fun t => if t = i then (svIdx, negIdx) else st.2 t)
        have hdrop_split : (tl.foldl stepFn (rB.1, fun t => if t = hd then (rA.2, rB.2) else f0 t)).1.drop
              g0.length =
            rA.1.drop g0.length ++ (rB.1.drop rA.1.length ++
              (tl.foldl stepFn (rB.1, fun t => if t = hd then (rA.2, rB.2) else f0 t)).1.drop
                rB.1.length) := by
          have hrA_drop : rA.1.drop g0.length = extA := by rw [heqA, List.drop_left]
          have hrB_eq : rB.1 = rA.1 ++
              [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            dsimp [rB, emitNeg, emitNegOne]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hrB_drop : rB.1.drop rA.1.length =
              [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            rw [hrB_eq, List.drop_left]
          have heq_ext : extB =
              extA ++ [(NCDivGate.const (-1) : NCDivGate R n), NCDivGate.mul rA.1.length rA.2] := by
            have h2 : g0 ++ extB = g0 ++
                (extA ++ [(NCDivGate.const (-1) : NCDivGate R n),
                  NCDivGate.mul rA.1.length rA.2]) := by
              rw [← heq_B, hrB_eq, heqA, List.append_assoc]
            exact List.append_cancel_left h2
          change (tl.foldl stepFn (rB.1, fun t => if t = hd then (rA.2, rB.2) else f0 t)).1 =
              rB.1 ++ ext_tl at heq_tl
          rw [heq_tl, List.drop_left, hrB_drop, heq_B, List.append_assoc, List.drop_left,
            heq_ext, hrA_drop, List.append_assoc]
        rw [show (tl.foldl stepFn (rB.1, fun t => if t = hd then (rA.2, rB.2) else f0 t)).1.drop
              g0.length = _ from hdrop_split,
          show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        exact hEvalA_v.append (((hEvalNeg_v ((acc0 ++ extA_v) ++ extNeg_v)).mpr rfl).append hEval_tl_v)
      · intro j hj
        dsimp only [List.foldl_cons]
        rw [show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        rcases List.mem_cons.mp hj with rfl | hj_tl
        · obtain ⟨h1, h2⟩ := hnmem_tl_v j hnd.1
          rw [h1, h2]
          simp only [↓reduceIte]
          constructor
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left
                (by rw [List.length_append, hacc0, hextA_len, ← hlenA]; exact hdot_lt),
              ← List.getD_eq_getElem?_getD]
            exact hdot_v
          · rw [hneg_v, hdot_v]
        · obtain ⟨h1, h2⟩ := hmem_tl_v j hj_tl
          rw [h1, h2]
          have heq_sum :
              (∑ r : Fin k, ((acc0 ++ extA_v) ++ extNeg_v).getD (matL j r) 0 *
                  ((acc0 ++ extA_v) ++ extNeg_v).getD (vecR r) 0) =
                ∑ r : Fin k, acc0.getD (matL j r) 0 * acc0.getD (vecR r) 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hacc0, hextA_len]; have := (hmatL j r).1; omega),
              List.getElem?_append_left (by have := (hmatL j r).1; omega),
              List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hacc0, hextA_len]; have := (hvecR r).1; omega),
              List.getElem?_append_left (by have := (hvecR r).1; omega)]
            rfl
          exact ⟨heq_sum, congrArg Neg.neg heq_sum⟩
      · intro t htn
        have hne : t ≠ hd := fun h => htn (h ▸ List.mem_cons_self)
        have hntl : t ∉ tl := fun h => htn (List.mem_cons_of_mem _ h)
        dsimp only [List.foldl_cons]
        rw [show acc0 ++ ((extA_v ++ extNeg_v) ++ ext_tl_v) =
            ((acc0 ++ extA_v) ++ extNeg_v) ++ ext_tl_v by simp [List.append_assoc]]
        obtain ⟨h1, h2⟩ := hnmem_tl_v t hntl
        rw [h1, h2]
        simp only [hne, ↓reduceIte]
        have hf0t := hf0 t htn
        exact ⟨by rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hacc0, hextA_len]; omega),
            List.getElem?_append_left (by simp [hacc0]; omega), ← List.getD_eq_getElem?_getD],
          by rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hacc0, hextA_len]; omega),
            List.getElem?_append_left (by simp [hacc0]; omega), ← List.getD_eq_getElem?_getD]⟩

/-- Recursive correctness, wire bounds, gate-count bound (`≤ 8 * k^3`), and inversion-height
bound (`≤ H + k`) for `emitMatInv`. -/
private theorem emitMatInv_spec {R : Type*} [CommRing R] {n : Nat} :
    ∀ (k : Nat) (gs : List (NCDivGate R n)) (W : Fin k → Fin k → Nat) (H : Nat),
      gatesValidFrom 0 gs = true →
      (∀ i j : Fin k, W i j < gs.length ∧ (invHeightWires gs).getD (W i j) 0 ≤ H) →
      let res := emitMatInv k gs W
      (∃ ext : List (NCDivGate R n), res.1 = gs ++ ext ∧ ext.length ≤ 8 * k ^ 3) ∧
      gatesValidFrom 0 res.1 = true ∧
      (∀ i j : Fin k, res.2 i j < res.1.length ∧
        (invHeightWires res.1).getD (res.2 i j) 0 ≤ H + k) ∧
      (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc : List S),
          acc.length = gs.length →
        let M : Matrix (Fin k) (Fin k) S := fun i j => acc.getD (W i j) 0
        SchurInvertible M →
        ∃ ext : List S,
          EvalWiresFromInAlg x acc (res.1.drop gs.length) (acc ++ ext) ∧
          let MInv : Matrix (Fin k) (Fin k) S := fun i j => (acc ++ ext).getD (res.2 i j) 0
          M * MInv = 1 ∧ MInv * M = 1) := by
  intro k
  induction k with
  | zero =>
    intro gs W H hgs _
    refine ⟨⟨[], by simp [emitMatInv]⟩, hgs, fun i => i.elim0, ?_⟩
    intro S _ _ x acc _ _ _
    refine ⟨[], ?_, ?_, ?_⟩
    · simp only [emitMatInv, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
      exact EvalWiresFromInAlg.nil _
    · ext i; exact i.elim0
    · ext i; exact i.elim0
  | succ k ih =>
    intro gs W H hgs hW
    -- Step 1: `aInv := .inv (W 0 0)`
    set a := W 0 0
    have ha_lt : a < gs.length := (hW 0 0).1
    have ha_H : (invHeightWires gs).getD a 0 ≤ H := (hW 0 0).2
    set gs₁ := gs ++ [.inv a]
    set aInv := gs.length
    have hval₁ : gatesValidFrom 0 gs₁ = true :=
      gatesValidFrom_snoc_valid gs (.inv a) hgs (by simp [NCDivGate.valid, aInv, ha_lt])
    have haInv_lt : aInv < gs₁.length := by simp [gs₁, aInv]
    have haInv_H : (invHeightWires gs₁).getD aInv 0 ≤ H + 1 := by
      rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [invHeightWires_length]),
        invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
      simp only [Option.getD_some, NCDivGate.invHeightStep]
      omega
    have hW_gs₁ : ∀ i j : Fin (k + 1), W i j < gs₁.length ∧
        (invHeightWires gs₁).getD (W i j) 0 ≤ H := by
      intro i j
      refine ⟨by have := (hW i j).1; simp [gs₁]; omega, ?_⟩
      rw [invHeightWires_append_getD_left gs [.inv a] (hW i j).1]
      exact (hW i j).2
    -- We establish a clean general fold helper for `Fin k` vectors of single `.mul` gates.
    have fold_mul_left : ∀ (idxList : List (Fin k)) (g0 : List (NCDivGate R n))
        (f0 : Fin k → Nat) (rhs : Fin k → Nat),
        idxList.Nodup →
        gatesValidFrom 0 g0 = true →
        aInv < g0.length →
        (invHeightWires g0).getD aInv 0 ≤ H + 1 →
        (∀ t, t ∈ idxList → rhs t < g0.length ∧ (invHeightWires g0).getD (rhs t) 0 ≤ H) →
        (∀ t, t ∉ idxList → f0 t < g0.length ∧ (invHeightWires g0).getD (f0 t) 0 ≤ H + 1) →
        let res := idxList.foldl
          (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
            (st.1 ++ [.mul aInv (rhs j)], fun t => if t = j then st.1.length else st.2 t))
          (g0, f0)
        (∃ ext : List (NCDivGate R n), res.1 = g0 ++ ext ∧ ext.length = idxList.length) ∧
        gatesValidFrom 0 res.1 = true ∧
        aInv < res.1.length ∧
        (invHeightWires res.1).getD aInv 0 ≤ H + 1 ∧
        (∀ t : Fin k, res.2 t < res.1.length ∧ (invHeightWires res.1).getD (res.2 t) 0 ≤ H + 1) ∧
        (∀ i < g0.length, (invHeightWires res.1).getD i 0 = (invHeightWires g0).getD i 0) ∧
        (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc0 : List S),
          acc0.length = g0.length →
          ∃ ext : List S, ext.length = idxList.length ∧
            EvalWiresFromInAlg x acc0 (res.1.drop g0.length) (acc0 ++ ext) ∧
            (∀ j ∈ idxList, (acc0 ++ ext).getD (res.2 j) 0 =
              acc0.getD aInv 0 * acc0.getD (rhs j) 0) ∧
            (∀ t ∉ idxList, (acc0 ++ ext).getD (res.2 t) 0 = acc0.getD (f0 t) 0)) := by
      intro idxList
      induction idxList with
      | nil =>
        intro g0 f0 rhs _ hg0 ha_g0 ha_H' _ hf0
        refine ⟨⟨[], by simp⟩, hg0, ha_g0, ha_H', fun t => hf0 t (by simp),
          fun i _ => by simp, ?_⟩
        intro S _ _ x acc0 _
        refine ⟨[], rfl, ?_, fun j hj => absurd hj (by simp), fun t _ => by simp⟩
        simp only [List.foldl_nil, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
        exact EvalWiresFromInAlg.nil _
      | cons hd tl ih_l =>
        intro g0 f0 rhs hnd hg0 ha_g0 ha_H' hrhs hf0
        rw [List.nodup_cons] at hnd
        have hhd_mem : hd ∈ hd :: tl := List.mem_cons_self
        have hval_hd : gatesValidFrom 0 (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)]) = true :=
          gatesValidFrom_snoc_valid g0 _ hg0
            (by simp [NCDivGate.valid, ha_g0, (hrhs hd hhd_mem).1])
        have hinv_new : (invHeightWires (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)])).getD
            g0.length 0 ≤ H + 1 := by
          rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [invHeightWires_length]),
            invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
          simp only [Option.getD_some, NCDivGate.invHeightStep]
          have := (hrhs hd hhd_mem).2
          exact max_le ha_H' (by omega)
        have hf1 : ∀ t, t ∉ tl →
            (fun t => if t = hd then g0.length else f0 t) t <
              (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)]).length ∧
            (invHeightWires (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)])).getD
              (if t = hd then g0.length else f0 t) 0 ≤ H + 1 := by
          intro t ht
          by_cases hth : t = hd
          · simp only [hth, ↓reduceIte, List.length_append, List.length_singleton]
            exact ⟨by omega, hinv_new⟩
          · have htn : t ∉ hd :: tl := by simp [hth, ht]
            have hf0t := hf0 t htn
            simp only [hth, ↓reduceIte, List.length_append, List.length_singleton]
            refine ⟨by omega, ?_⟩
            rw [invHeightWires_append_getD_left g0 _ hf0t.1]
            exact hf0t.2
        have hrhs1 : ∀ t, t ∈ tl →
            rhs t < (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)]).length ∧
            (invHeightWires (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)])).getD (rhs t) 0 ≤ H := by
          intro t ht
          have hrt := hrhs t (List.mem_cons_of_mem hd ht)
          refine ⟨by simp; omega, ?_⟩
          rw [invHeightWires_append_getD_left g0 _ hrt.1]
          exact hrt.2
        have ha_g1 : aInv < (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)]).length := by
          simp; omega
        have ha_H1 : (invHeightWires (g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)])).getD
            aInv 0 ≤ H + 1 := by
          rw [invHeightWires_append_getD_left g0 _ ha_g0]; exact ha_H'
        obtain ⟨⟨ext_tl, heq_tl, hlen_tl⟩, hval_tl, ha_tl, haH_tl, hres_tl, hpref_tl, hEval_tl⟩ :=
          ih_l (g0 ++ [.mul aInv (rhs hd)]) (fun t => if t = hd then g0.length else f0 t)
            rhs hnd.2 hval_hd ha_g1 ha_H1 hrhs1 hf1
        refine ⟨⟨[.mul aInv (rhs hd)] ++ ext_tl,
            by rw [List.foldl_cons, heq_tl, List.append_assoc], by simp [hlen_tl]⟩,
          hval_tl, ha_tl, haH_tl, hres_tl, ?_, ?_⟩
        · intro i hi
          rw [List.foldl_cons, hpref_tl i (by simp; omega),
            invHeightWires_append_getD_left g0 _ hi]
        · intro S _ _ x acc0 hacc0
          set g1 := g0 ++ [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)]
          let vHd := acc0.getD aInv 0 * acc0.getD (rhs hd) 0
          obtain ⟨ext_s, hext_len, hEval_s, hmem_s, hnmem_s⟩ :=
            hEval_tl x (acc0 ++ [vHd]) (by dsimp [g1]; simp [hacc0])
          refine ⟨[vHd] ++ ext_s, by simp [hext_len], ?_, ?_, ?_⟩
          · dsimp only [List.foldl_cons]
            let stepFn : List (NCDivGate R n) × (Fin k → Nat) → Fin k →
                List (NCDivGate R n) × (Fin k → Nat) :=
              fun st j => (st.1 ++ [NCDivGate.mul aInv (rhs j)],
                fun t => if t = j then st.1.length else st.2 t)
            have hdrop_eq : (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                  g0.length =
                [(NCDivGate.mul aInv (rhs hd) : NCDivGate R n)] ++
                  (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                    g1.length := by
              change (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1 =
                  g1 ++ ext_tl at heq_tl
              rw [heq_tl, List.drop_left]
              dsimp only [g1]
              rw [List.append_assoc, List.drop_left]
            rw [show (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                g0.length = _ from hdrop_eq, ← List.append_assoc]
            refine EvalWiresFromInAlg.cons (R := R) ?_ hEval_s
            rfl
          · intro j hj
            dsimp only [List.foldl_cons]
            rcases List.mem_cons.mp hj with rfl | hjtl
            · rw [← List.append_assoc, hnmem_s j hnd.1]
              simp only [↓reduceIte, List.getD_eq_getElem?_getD, ← hacc0,
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
              rfl
            · rw [← List.append_assoc, hmem_s j hjtl, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by have := (hrhs j hj).1; omega),
                ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
          · intro t htn
            have hth : t ≠ hd := fun h => htn (h ▸ hhd_mem)
            have hntl : t ∉ tl := fun h => htn (List.mem_cons_of_mem hd h)
            dsimp only [List.foldl_cons]
            rw [← List.append_assoc, hnmem_s t hntl]
            simp only [hth, ↓reduceIte]
            have hf0t := hf0 t htn
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
    -- Apply analogous helper for `w` (`lhs * aInv`), `S`, recursive call, `topRight`, `botLeft`, `topLeft`.
    -- Assemble all stages modularly:
    have fold_mul_right : ∀ (idxList : List (Fin k)) (g0 : List (NCDivGate R n))
        (f0 : Fin k → Nat) (lhs : Fin k → Nat),
        idxList.Nodup →
        gatesValidFrom 0 g0 = true →
        aInv < g0.length →
        (invHeightWires g0).getD aInv 0 ≤ H + 1 →
        (∀ t, t ∈ idxList → lhs t < g0.length ∧ (invHeightWires g0).getD (lhs t) 0 ≤ H) →
        (∀ t, t ∉ idxList → f0 t < g0.length ∧ (invHeightWires g0).getD (f0 t) 0 ≤ H + 1) →
        let res := idxList.foldl
          (fun (st : List (NCDivGate R n) × (Fin k → Nat)) i =>
            (st.1 ++ [.mul (lhs i) aInv], fun t => if t = i then st.1.length else st.2 t))
          (g0, f0)
        (∃ ext : List (NCDivGate R n), res.1 = g0 ++ ext ∧ ext.length = idxList.length) ∧
        gatesValidFrom 0 res.1 = true ∧
        aInv < res.1.length ∧
        (invHeightWires res.1).getD aInv 0 ≤ H + 1 ∧
        (∀ t : Fin k, res.2 t < res.1.length ∧ (invHeightWires res.1).getD (res.2 t) 0 ≤ H + 1) ∧
        (∀ i < g0.length, (invHeightWires res.1).getD i 0 = (invHeightWires g0).getD i 0) ∧
        (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc0 : List S),
          acc0.length = g0.length →
          ∃ ext : List S, ext.length = idxList.length ∧
            EvalWiresFromInAlg x acc0 (res.1.drop g0.length) (acc0 ++ ext) ∧
            (∀ i ∈ idxList, (acc0 ++ ext).getD (res.2 i) 0 =
              acc0.getD (lhs i) 0 * acc0.getD aInv 0) ∧
            (∀ t ∉ idxList, (acc0 ++ ext).getD (res.2 t) 0 = acc0.getD (f0 t) 0)) := by
      intro idxList
      induction idxList with
      | nil =>
        intro g0 f0 lhs _ hg0 ha_g0 ha_H' _ hf0
        refine ⟨⟨[], by simp⟩, hg0, ha_g0, ha_H', fun t => hf0 t (by simp),
          fun i _ => by simp, ?_⟩
        intro S _ _ x acc0 _
        refine ⟨[], rfl, ?_, fun j hj => absurd hj (by simp), fun t _ => by simp⟩
        simp only [List.foldl_nil, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
        exact EvalWiresFromInAlg.nil _
      | cons hd tl ih_l =>
        intro g0 f0 lhs hnd hg0 ha_g0 ha_H' hlhs hf0
        rw [List.nodup_cons] at hnd
        have hhd_mem : hd ∈ hd :: tl := List.mem_cons_self
        have hval_hd : gatesValidFrom 0 (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)]) = true :=
          gatesValidFrom_snoc_valid g0 _ hg0
            (by simp [NCDivGate.valid, ha_g0, (hlhs hd hhd_mem).1])
        have hinv_new : (invHeightWires (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)])).getD
            g0.length 0 ≤ H + 1 := by
          rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [invHeightWires_length]),
            invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
          simp only [Option.getD_some, NCDivGate.invHeightStep]
          have := (hlhs hd hhd_mem).2
          exact max_le (by omega) ha_H'
        have hf1 : ∀ t, t ∉ tl →
            (fun t => if t = hd then g0.length else f0 t) t <
              (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)]).length ∧
            (invHeightWires (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)])).getD
              (if t = hd then g0.length else f0 t) 0 ≤ H + 1 := by
          intro t ht
          by_cases hth : t = hd
          · simp only [hth, ↓reduceIte, List.length_append, List.length_singleton]
            exact ⟨by omega, hinv_new⟩
          · have htn : t ∉ hd :: tl := by simp [hth, ht]
            have hf0t := hf0 t htn
            simp only [hth, ↓reduceIte, List.length_append, List.length_singleton]
            refine ⟨by omega, ?_⟩
            rw [invHeightWires_append_getD_left g0 _ hf0t.1]
            exact hf0t.2
        have hlhs1 : ∀ t, t ∈ tl →
            lhs t < (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)]).length ∧
            (invHeightWires (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)])).getD (lhs t) 0 ≤ H := by
          intro t ht
          have hlt := hlhs t (List.mem_cons_of_mem hd ht)
          refine ⟨by simp; omega, ?_⟩
          rw [invHeightWires_append_getD_left g0 _ hlt.1]
          exact hlt.2
        have ha_g1 : aInv < (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)]).length := by
          simp; omega
        have ha_H1 : (invHeightWires (g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)])).getD
            aInv 0 ≤ H + 1 := by
          rw [invHeightWires_append_getD_left g0 _ ha_g0]; exact ha_H'
        obtain ⟨⟨ext_tl, heq_tl, hlen_tl⟩, hval_tl, ha_tl, haH_tl, hres_tl, hpref_tl, hEval_tl⟩ :=
          ih_l (g0 ++ [.mul (lhs hd) aInv]) (fun t => if t = hd then g0.length else f0 t)
            lhs hnd.2 hval_hd ha_g1 ha_H1 hlhs1 hf1
        refine ⟨⟨[.mul (lhs hd) aInv] ++ ext_tl,
            by rw [List.foldl_cons, heq_tl, List.append_assoc], by simp [hlen_tl]⟩,
          hval_tl, ha_tl, haH_tl, hres_tl, ?_, ?_⟩
        · intro i hi
          rw [List.foldl_cons, hpref_tl i (by simp; omega),
            invHeightWires_append_getD_left g0 _ hi]
        · intro S _ _ x acc0 hacc0
          set g1 := g0 ++ [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)]
          let vHd := acc0.getD (lhs hd) 0 * acc0.getD aInv 0
          obtain ⟨ext_s, hext_len, hEval_s, hmem_s, hnmem_s⟩ :=
            hEval_tl x (acc0 ++ [vHd]) (by dsimp [g1]; simp [hacc0])
          refine ⟨[vHd] ++ ext_s, by simp [hext_len], ?_, ?_, ?_⟩
          · dsimp only [List.foldl_cons]
            let stepFn : List (NCDivGate R n) × (Fin k → Nat) → Fin k →
                List (NCDivGate R n) × (Fin k → Nat) :=
              fun st i => (st.1 ++ [NCDivGate.mul (lhs i) aInv],
                fun t => if t = i then st.1.length else st.2 t)
            have hdrop_eq : (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                  g0.length =
                [(NCDivGate.mul (lhs hd) aInv : NCDivGate R n)] ++
                  (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                    g1.length := by
              change (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1 =
                  g1 ++ ext_tl at heq_tl
              rw [heq_tl, List.drop_left]
              dsimp only [g1]
              rw [List.append_assoc, List.drop_left]
            rw [show (tl.foldl stepFn (g1, fun t => if t = hd then g0.length else f0 t)).1.drop
                g0.length = _ from hdrop_eq, ← List.append_assoc]
            refine EvalWiresFromInAlg.cons (R := R) ?_ hEval_s
            rfl
          · intro j hj
            dsimp only [List.foldl_cons]
            rcases List.mem_cons.mp hj with rfl | hjtl
            · rw [← List.append_assoc, hnmem_s j hnd.1]
              simp only [↓reduceIte, List.getD_eq_getElem?_getD, ← hacc0,
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
              rfl
            · rw [← List.append_assoc, hmem_s j hjtl, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by have := (hlhs j (List.mem_cons_of_mem hd hjtl)).1; omega),
                List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by have := (hlhs j hj).1; omega),
                ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
          · intro t htn
            have hth : t ≠ hd := fun h => htn (h ▸ hhd_mem)
            have hntl : t ∉ tl := fun h => htn (List.mem_cons_of_mem hd h)
            dsimp only [List.foldl_cons]
            rw [← List.append_assoc, hnmem_s t hntl]
            simp only [hth, ↓reduceIte]
            have hf0t := hf0 t htn
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
    -- `pStep` and `wStep`:
    obtain ⟨⟨ext₂, heq₂, hlen₂⟩, hval₂, ha_₂, haH_₂, hp_spec, hpref₂, hEval₂⟩ :=
      fold_mul_left (List.finRange k) gs₁ (fun _ => 0) (fun j => W 0 j.succ)
        (List.nodup_finRange k) hval₁ haInv_lt haInv_H
        (fun j _ => hW_gs₁ 0 j.succ) (fun t hnt => absurd (List.mem_finRange t) hnt)
    set pStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        (st.1 ++ [.mul aInv (W 0 j.succ)], fun t => if t = j then st.1.length else st.2 t))
      (gs₁, fun _ => 0)
    have hW_gs₂ : ∀ i j : Fin (k + 1), W i j < pStep.1.length ∧
        (invHeightWires pStep.1).getD (W i j) 0 ≤ H := by
      intro i j
      refine ⟨by have := (hW_gs₁ i j).1; rw [heq₂, List.length_append]; omega, ?_⟩
      rw [hpref₂ _ (hW_gs₁ i j).1]
      exact (hW_gs₁ i j).2
    obtain ⟨⟨ext₃, heq₃, hlen₃⟩, hval₃, ha_₃, haH_₃, hw_spec, hpref₃, hEval₃⟩ :=
      fold_mul_right (List.finRange k) pStep.1 (fun _ => 0) (fun i => W i.succ 0)
        (List.nodup_finRange k) hval₂ ha_₂ haH_₂
        (fun i _ => hW_gs₂ i.succ 0) (fun t hnt => absurd (List.mem_finRange t) hnt)
    set wStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) i =>
        (st.1 ++ [.mul (W i.succ 0) aInv], fun t => if t = i then st.1.length else st.2 t))
      (pStep.1, fun _ => 0)
    have hW_gs₃ : ∀ i j : Fin (k + 1), W i j < wStep.1.length ∧
        (invHeightWires wStep.1).getD (W i j) 0 ≤ H := by
      intro i j
      refine ⟨by have := (hW_gs₂ i j).1; rw [heq₃, List.length_append]; omega, ?_⟩
      rw [hpref₃ _ (hW_gs₂ i j).1]
      exact (hW_gs₂ i j).2
    have hp_gs₃ : ∀ j : Fin k, pStep.2 j < wStep.1.length ∧
        (invHeightWires wStep.1).getD (pStep.2 j) 0 ≤ H + 1 := by
      intro j
      refine ⟨by have := (hp_spec j).1; rw [heq₃, List.length_append]; omega, ?_⟩
      rw [hpref₃ _ (hp_spec j).1]
      exact (hp_spec j).2
    -- `sStep` helper over pair list `pairList : List (Fin k × Fin k)`:
    have fold_sub_pairs : ∀ (pairList : List (Fin k × Fin k)) (g0 : List (NCDivGate R n))
        (f0 : Fin k → Fin k → Nat),
        pairList.Nodup →
        gatesValidFrom 0 g0 = true →
        (∀ i j : Fin k, (i, j) ∈ pairList →
          W i.succ j.succ < g0.length ∧ (invHeightWires g0).getD (W i.succ j.succ) 0 ≤ H ∧
          W i.succ 0 < g0.length ∧ (invHeightWires g0).getD (W i.succ 0) 0 ≤ H ∧
          pStep.2 j < g0.length ∧ (invHeightWires g0).getD (pStep.2 j) 0 ≤ H + 1) →
        (∀ i j : Fin k, (i, j) ∉ pairList →
          f0 i j < g0.length ∧ (invHeightWires g0).getD (f0 i j) 0 ≤ H + 1) →
        let res := pairList.foldl
          (fun (st : List (NCDivGate R n) × (Fin k → Fin k → Nat)) (ij : Fin k × Fin k) =>
            let (gsCur, prod) := (st.1 ++ [.mul (W ij.1.succ 0) (pStep.2 ij.2)], st.1.length)
            let (gsCur', diff) := emitSub (W ij.1.succ ij.2.succ) prod gsCur
            (gsCur', fun r c => if r = ij.1 ∧ c = ij.2 then diff else st.2 r c))
          (g0, f0)
        (∃ ext : List (NCDivGate R n), res.1 = g0 ++ ext ∧ ext.length = 4 * pairList.length) ∧
        gatesValidFrom 0 res.1 = true ∧
        (∀ i j : Fin k, res.2 i j < res.1.length ∧
          (invHeightWires res.1).getD (res.2 i j) 0 ≤ H + 1) ∧
        (∀ q < g0.length, (invHeightWires res.1).getD q 0 = (invHeightWires g0).getD q 0) ∧
        (∀ {S : Type uS} [Ring S] [Algebra R S] (x : Fin n → S) (acc0 : List S),
          acc0.length = g0.length →
          ∃ ext : List S, ext.length = 4 * pairList.length ∧
            EvalWiresFromInAlg x acc0 (res.1.drop g0.length) (acc0 ++ ext) ∧
            (∀ i j : Fin k, (i, j) ∈ pairList →
              (acc0 ++ ext).getD (res.2 i j) 0 =
                acc0.getD (W i.succ j.succ) 0 - acc0.getD (W i.succ 0) 0 * acc0.getD (pStep.2 j) 0) ∧
            (∀ i j : Fin k, (i, j) ∉ pairList →
              (acc0 ++ ext).getD (res.2 i j) 0 = acc0.getD (f0 i j) 0)) := by
      intro pairList
      induction pairList with
      | nil =>
        intro g0 f0 _ hg0 _ hf0
        refine ⟨⟨[], by simp⟩, hg0, fun i j => hf0 i j (by simp), fun _ _ => by simp, ?_⟩
        intro S _ _ x acc0 _
        refine ⟨[], rfl, ?_, fun _ _ h => absurd h (by simp), fun _ _ _ => by simp⟩
        simp only [List.foldl_nil, List.drop_eq_nil_of_le (le_refl _), List.append_nil]
        exact EvalWiresFromInAlg.nil _
      | cons hd tl ih_p =>
        intro g0 f0 hnd hg0 hMem hf0
        rcases hd with ⟨ri, rj⟩
        rw [List.nodup_cons] at hnd
        have hhd_mem := hMem ri rj List.mem_cons_self
        set gProd := g0 ++ [.mul (W ri.succ 0) (pStep.2 rj)]
        have hval_prod : gatesValidFrom 0 gProd = true :=
          gatesValidFrom_snoc_valid g0 _ hg0
            (by simp [NCDivGate.valid, hhd_mem.2.2.1, hhd_mem.2.2.2.2.1])
        have hsub := emitSub_spec (W ri.succ rj.succ) g0.length gProd hval_prod
          (by simp [gProd]; have := hhd_mem.1; omega) (by simp [gProd])
        set rSub := emitSub (W ri.succ rj.succ) g0.length gProd
        have hinv_prod : (invHeightWires gProd).getD g0.length 0 ≤ H + 1 := by
          rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [invHeightWires_length]),
            invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
          simp only [Option.getD_some, NCDivGate.invHeightStep]
          exact max_le (by have := hhd_mem.2.2.2.1; omega) hhd_mem.2.2.2.2.2
        have hinv_sub : (invHeightWires rSub.1).getD rSub.2 0 ≤ H + 1 := by
          rw [hsub.2.2.2.2.2.1]
          rw [invHeightWires_append_getD_left g0 [.mul (W ri.succ 0) (pStep.2 rj)] hhd_mem.1]
          exact max_le (by have := hhd_mem.2.1; omega) hinv_prod
        have hpref_sub : ∀ q < g0.length,
            (invHeightWires rSub.1).getD q 0 = (invHeightWires g0).getD q 0 := by
          intro q hq
          rw [hsub.2.2.2.2.1 q (by simp [gProd]; omega),
            invHeightWires_append_getD_left g0 _ hq]
        have hMem1 : ∀ i j : Fin k, (i, j) ∈ tl →
            W i.succ j.succ < rSub.1.length ∧
            (invHeightWires rSub.1).getD (W i.succ j.succ) 0 ≤ H ∧
            W i.succ 0 < rSub.1.length ∧
            (invHeightWires rSub.1).getD (W i.succ 0) 0 ≤ H ∧
            pStep.2 j < rSub.1.length ∧
            (invHeightWires rSub.1).getD (pStep.2 j) 0 ≤ H + 1 := by
          intro i j hij
          have hm := hMem i j (List.mem_cons_of_mem _ hij)
          refine ⟨by rw [hsub.1]; simp [gProd]; omega,
            by rw [hpref_sub _ hm.1]; exact hm.2.1,
            by rw [hsub.1]; simp [gProd]; omega,
            by rw [hpref_sub _ hm.2.2.1]; exact hm.2.2.2.1,
            by rw [hsub.1]; simp [gProd]; omega,
            by rw [hpref_sub _ hm.2.2.2.2.1]; exact hm.2.2.2.2.2⟩
        have hf1 : ∀ i j : Fin k, (i, j) ∉ tl →
            (if i = ri ∧ j = rj then rSub.2 else f0 i j) < rSub.1.length ∧
            (invHeightWires rSub.1).getD
              (if i = ri ∧ j = rj then rSub.2 else f0 i j) 0 ≤ H + 1 := by
          intro i j hij
          by_cases heq : i = ri ∧ j = rj
          · simp only [heq]
            exact ⟨hsub.2.2.1, hinv_sub⟩
          · have hij' : (i, j) ∉ (ri, rj) :: tl := by simp [heq, hij, Prod.ext_iff]
            have hf0ij := hf0 i j hij'
            simp only [heq, ↓reduceIte]
            refine ⟨by rw [hsub.1]; simp [gProd]; omega,
              by rw [hpref_sub _ hf0ij.1]; exact hf0ij.2⟩
        obtain ⟨⟨ext_tl, heq_tl, hlen_tl⟩, hval_tl, hres_tl, hpref_tl, hEval_tl⟩ :=
          ih_p rSub.1 (fun r c => if r = ri ∧ c = rj then rSub.2 else f0 r c)
            hnd.2 hsub.2.1 hMem1 hf1
        have hdrop_sub : ∃ ext_sub : List (NCDivGate R n), rSub.1 = g0 ++ ext_sub := by
          dsimp [rSub, emitSub, emitNeg, emitNegOne, gProd]
          exact ⟨[.mul (W ri.succ 0) (pStep.2 rj), .const (-1),
            .mul (g0.length + 1) g0.length, .add (W ri.succ rj.succ) (g0.length + 2)],
            by simp [List.append_assoc]⟩
        rcases hdrop_sub with ⟨ext_sub, heq_sub⟩
        have hext_sub_len : ext_sub.length = 4 := by
          have := congrArg List.length heq_sub
          simp only [List.length_append] at this
          have := hsub.1
          simp only [gProd, List.length_append, List.length_singleton] at this
          omega
        refine ⟨⟨ext_sub ++ ext_tl,
            by dsimp only [List.foldl_cons]; rw [heq_tl, heq_sub, List.append_assoc],
            by simp [hext_sub_len, hlen_tl]; omega⟩,
          hval_tl, hres_tl, ?_, ?_⟩
        · intro q hq
          dsimp only [List.foldl_cons]
          rw [hpref_tl q (by rw [hsub.1]; simp [gProd]; omega), hpref_sub q hq]
        · intro S _ _ x acc0 hacc0
          let pVal := acc0.getD (W ri.succ 0) 0 * acc0.getD (pStep.2 rj) 0
          have hstep_prod : NCDivGate.EvalStep (R := R) x acc0 pVal
              (.mul (W ri.succ 0) (pStep.2 rj)) := rfl
          obtain ⟨ext_sub_v, hext_sub_v_len, hdiff_v, hEval_sub_v⟩ :=
            hsub.2.2.2.2.2.2 x (acc0 ++ [pVal]) (by simp [hacc0, gProd])
          obtain ⟨ext_tl_v, hext_tl_v_len, hEval_tl_v, hmem_tl_v, hnmem_tl_v⟩ :=
            hEval_tl x ((acc0 ++ [pVal]) ++ ext_sub_v) (by simp [hsub.1, gProd, hacc0, hext_sub_v_len])
          refine ⟨([pVal] ++ ext_sub_v) ++ ext_tl_v,
            by simp [hext_sub_v_len, hext_tl_v_len]; omega, ?_, ?_, ?_⟩
          · dsimp only [List.foldl_cons]
            let stepFn : List (NCDivGate R n) × (Fin k → Fin k → Nat) → Fin k × Fin k →
                List (NCDivGate R n) × (Fin k → Fin k → Nat) :=
              fun st ij =>
                let (gsCur, prod) :=
                  (st.1 ++ [.mul (W ij.1.succ 0) (pStep.2 ij.2)], st.1.length)
                let (gsCur', diff) := emitSub (W ij.1.succ ij.2.succ) prod gsCur
                (gsCur', fun r c => if r = ij.1 ∧ c = ij.2 then diff else st.2 r c)
            let f1 : Fin k → Fin k → Nat := fun r c => if r = ri ∧ c = rj then rSub.2 else f0 r c
            have hdrop_split : (tl.foldl stepFn (rSub.1, f1)).1.drop g0.length =
                [.mul (W ri.succ 0) (pStep.2 rj)] ++
                  (rSub.1.drop gProd.length ++
                    (tl.foldl stepFn (rSub.1, f1)).1.drop rSub.1.length) := by
              change (tl.foldl stepFn (rSub.1, f1)).1 = rSub.1 ++ ext_tl at heq_tl
              have hrsub_drop : rSub.1.drop gProd.length =
                  [.const (-1), .mul (g0.length + 1) g0.length,
                   .add (W ri.succ rj.succ) (g0.length + 2)] := by
                have h1 : rSub.1 = gProd ++ [.const (-1), .mul (g0.length + 1) g0.length,
                    .add (W ri.succ rj.succ) (g0.length + 2)] := by
                  dsimp [rSub, emitSub, emitNeg, emitNegOne, gProd]
                  simp [List.append_assoc]
                rw [h1, List.drop_left]
              have hextsub : ext_sub =
                  [.mul (W ri.succ 0) (pStep.2 rj), .const (-1),
                   .mul (g0.length + 1) g0.length, .add (W ri.succ rj.succ) (g0.length + 2)] := by
                have := congrArg (List.drop g0.length) heq_sub
                rw [List.drop_left] at this
                dsimp [rSub, emitSub, emitNeg, emitNegOne, gProd] at this
                simp only [List.append_assoc, List.drop_left, List.cons_append, List.nil_append,
                  List.length_append, List.length_singleton] at this
                exact this.symm
              rw [heq_tl, List.drop_left, hrsub_drop, heq_sub, List.append_assoc, List.drop_left,
                hextsub]
              simp
            change EvalWiresFromInAlg x acc0 ((tl.foldl stepFn (rSub.1, f1)).1.drop g0.length)
              (acc0 ++ ([pVal] ++ ext_sub_v ++ ext_tl_v))
            rw [hdrop_split, show acc0 ++ ([pVal] ++ ext_sub_v ++ ext_tl_v) =
                ((acc0 ++ [pVal]) ++ ext_sub_v) ++ ext_tl_v by simp [List.append_assoc]]
            exact EvalWiresFromInAlg.cons hstep_prod (hEval_sub_v.append hEval_tl_v)
          · intro i j hij
            dsimp only [List.foldl_cons]
            rw [show acc0 ++ (([pVal] ++ ext_sub_v) ++ ext_tl_v) =
                ((acc0 ++ [pVal]) ++ ext_sub_v) ++ ext_tl_v by simp [List.append_assoc]]
            rcases List.mem_cons.mp hij with heq_ij | hij_tl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_ij
              rw [hnmem_tl_v i j hnd.1]
              simp only [and_self, ite_true]
              have hW_acc : W i.succ j.succ < acc0.length := by
                rw [hacc0]; exact hhd_mem.1
              rw [hdiff_v]
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left hW_acc, ← hacc0,
                List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some, ← List.getD_eq_getElem?_getD]
              rfl
            · rw [hmem_tl_v i j hij_tl]
              have hmem := hMem i j hij
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp [hacc0]; have := hmem.1; omega),
                List.getElem?_append_left (by simp [hacc0]; have := hmem.1; omega),
                List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp [hacc0]; have := hmem.2.2.1; omega),
                List.getElem?_append_left (by simp [hacc0]; have := hmem.2.2.1; omega),
                List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp [hacc0]; have := hmem.2.2.2.2.1; omega),
                List.getElem?_append_left (by simp [hacc0]; have := hmem.2.2.2.2.1; omega)]
              rfl
          · intro i j hij
            have hne : ¬ (i = ri ∧ j = rj) := fun h => hij (h.1 ▸ h.2 ▸ List.mem_cons_self)
            have hntl : (i, j) ∉ tl := fun h => hij (List.mem_cons_of_mem _ h)
            dsimp only [List.foldl_cons]
            rw [show acc0 ++ (([pVal] ++ ext_sub_v) ++ ext_tl_v) =
                ((acc0 ++ [pVal]) ++ ext_sub_v) ++ ext_tl_v by simp [List.append_assoc]]
            rw [hnmem_tl_v i j hntl]
            simp only [hne, ↓reduceIte]
            have hf0ij := hf0 i j hij
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hacc0]; omega),
              List.getElem?_append_left (by simp [hacc0]; omega),
              ← List.getD_eq_getElem?_getD]
    let pairList := (List.finRange k).flatMap fun i => (List.finRange k).map fun j => (i, j)
    have hpair_nodup : pairList.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_finRange k).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange k).pairwise_of_forall_ne fun a _ b _ hab => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, hm⟩ := List.mem_map.mp hx₂
      exact hab (Prod.mk.inj hm).1.symm
    have hpair_len : pairList.length = k * k := by
      simp [pairList, List.length_flatMap]
    obtain ⟨⟨ext₄, heq₄, hlen₄⟩, hval₄, hS_spec, hpref₄, hEval₄⟩ :=
      fold_sub_pairs pairList wStep.1 (fun _ _ => 0) hpair_nodup hval₃
        (fun i j _ => ⟨(hW_gs₃ i.succ j.succ).1, (hW_gs₃ i.succ j.succ).2,
          (hW_gs₃ i.succ 0).1, (hW_gs₃ i.succ 0).2, (hp_gs₃ j).1, (hp_gs₃ j).2⟩)
        (fun i j hnot => absurd (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩) hnot)
    set sStep := pairList.foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Fin k → Nat)) (ij : Fin k × Fin k) =>
        let (gsCur, prod) := (st.1 ++ [.mul (W ij.1.succ 0) (pStep.2 ij.2)], st.1.length)
        let (gsCur', diff) := emitSub (W ij.1.succ ij.2.succ) prod gsCur
        (gsCur', fun r c => if r = ij.1 ∧ c = ij.2 then diff else st.2 r c))
      (wStep.1, fun _ _ => 0)
    -- Recursive call `ih k sStep.1 sStep.2 (H + 1)`:
    obtain ⟨⟨ext₅, heq₅, hlen₅⟩, hval₅, hSInv_spec, hEval₅⟩ := ih sStep.1 sStep.2 (H + 1) hval₄ hS_spec
    -- Lift wire bounds & heights into `gs₅ := (emitMatInv k sStep.1 sStep.2).1`:
    set res₅ := emitMatInv k sStep.1 sStep.2
    have hlen_prefix₅ : sStep.1.length ≤ res₅.1.length := by rw [heq₅, List.length_append]; omega
    have hpref₅ : ∀ q < sStep.1.length,
        (invHeightWires res₅.1).getD q 0 = (invHeightWires sStep.1).getD q 0 :=
      fun q hq => by rw [heq₅]; exact invHeightWires_append_getD_left sStep.1 ext₅ hq
    have haInv_gs₅ : aInv < res₅.1.length ∧ (invHeightWires res₅.1).getD aInv 0 ≤ H + 1 := by
      have ha_4 : aInv < sStep.1.length := by
        rw [heq₄, heq₃, heq₂]; simp [gs₁, aInv]
      refine ⟨by omega, ?_⟩
      rw [hpref₅ aInv ha_4, hpref₄ aInv (by rw [heq₃, heq₂]; simp [gs₁, aInv]),
        hpref₃ aInv (by rw [heq₂]; simp [gs₁, aInv]), hpref₂ aInv haInv_lt]
      exact haInv_H
    have hp_gs₅ : ∀ j : Fin k, pStep.2 j < res₅.1.length ∧
        (invHeightWires res₅.1).getD (pStep.2 j) 0 ≤ H + 1 := by
      intro j
      have hp_4 : pStep.2 j < sStep.1.length := by
        rw [heq₄, List.length_append]; have := (hp_gs₃ j).1; omega
      refine ⟨by omega, ?_⟩
      rw [hpref₅ _ hp_4, hpref₄ _ (hp_gs₃ j).1]
      exact (hp_gs₃ j).2
    have hw_gs₅ : ∀ i : Fin k, wStep.2 i < res₅.1.length ∧
        (invHeightWires res₅.1).getD (wStep.2 i) 0 ≤ H + 1 := by
      intro i
      have hw_4 : wStep.2 i < sStep.1.length := by
        rw [heq₄, List.length_append]; have := (hw_spec i).1; omega
      refine ⟨by omega, ?_⟩
      rw [hpref₅ _ hw_4, hpref₄ _ (hw_spec i).1]
      exact (hw_spec i).2
    -- Apply `fold_negDot_aux` for `trStep`:
    obtain ⟨⟨ext₆, heq₆, hlen₆⟩, hval₆, htr_spec, hpref₆, hEval₆⟩ :=
      fold_negDot_aux (B := H + (k + 1)) (List.finRange k) res₅.1 (fun _ => 0) pStep.2 res₅.2
        (List.nodup_finRange k) hval₅
        (fun r => ⟨(hp_gs₅ r).1, by have := (hp_gs₅ r).2; omega⟩)
        (fun r j => ⟨(hSInv_spec r j).1, by have := (hSInv_spec r j).2; omega⟩)
        (fun t ht => absurd (List.mem_finRange t) ht)
    -- Apply `fold_dotPair_aux` for `blStep`:
    set trStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        let (gsA, dotIdx) := emitDot k pStep.2 (fun r => res₅.2 r j) st.1
        let (gsB, negIdx) := emitNeg dotIdx gsA
        (gsB, fun t => if t = j then negIdx else st.2 t))
      (res₅.1, fun _ => 0)
    have hSInv_gs₆ : ∀ i r : Fin k, res₅.2 i r < trStep.1.length ∧
        (invHeightWires trStep.1).getD (res₅.2 i r) 0 ≤ H + (k + 1) := by
      intro i r
      refine ⟨by rw [heq₆, List.length_append]; have := (hSInv_spec i r).1; omega, ?_⟩
      rw [hpref₆ _ (hSInv_spec i r).1]
      have := (hSInv_spec i r).2; omega
    have hw_gs₆ : ∀ r : Fin k, wStep.2 r < trStep.1.length ∧
        (invHeightWires trStep.1).getD (wStep.2 r) 0 ≤ H + (k + 1) := by
      intro r
      refine ⟨by rw [heq₆, List.length_append]; have := (hw_gs₅ r).1; omega, ?_⟩
      rw [hpref₆ _ (hw_gs₅ r).1]
      have := (hw_gs₅ r).2; omega
    obtain ⟨⟨ext₇, heq₇, hlen₇⟩, hval₇, hbl_spec, hpref₇, hEval₇⟩ :=
      fold_dotPair_aux (B := H + (k + 1)) (List.finRange k) trStep.1 (fun _ => (0, 0)) res₅.2
        wStep.2 (List.nodup_finRange k) hval₆ hSInv_gs₆ hw_gs₆
        (fun t ht => absurd (List.mem_finRange t) ht)
    set blStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat × Nat)) i =>
        let (gsA, svIdx) := emitDot k (fun r => res₅.2 i r) wStep.2 st.1
        let (gsB, negIdx) := emitNeg svIdx gsA
        (gsB, fun t => if t = i then (svIdx, negIdx) else st.2 t))
      (trStep.1, fun _ => (0, 0))
    -- Final `topLeft` dot product + `.add`:
    have hp_gs₇ : ∀ r : Fin k, pStep.2 r < blStep.1.length ∧
        (invHeightWires blStep.1).getD (pStep.2 r) 0 ≤ H + (k + 1) := by
      intro r
      have hp₆ : pStep.2 r < trStep.1.length := by
        rw [heq₆, List.length_append]; have := (hp_gs₅ r).1; omega
      refine ⟨by rw [heq₇, List.length_append]; omega, ?_⟩
      rw [hpref₇ _ hp₆, hpref₆ _ (hp_gs₅ r).1]
      have := (hp_gs₅ r).2; omega
    have hsv_gs₇ : ∀ r : Fin k, (blStep.2 r).1 < blStep.1.length ∧
        (invHeightWires blStep.1).getD (blStep.2 r).1 0 ≤ H + (k + 1) :=
      fun r => ⟨(hbl_spec r).1, (hbl_spec r).2.2.1⟩
    obtain ⟨hlen₈, ⟨ext₈, heq₈⟩, hval₈, hquad_lt, _, hpref₈, hsup₈, hEval₈⟩ :=
      emitDotAux_spec k pStep.2 (fun r => (blStep.2 r).1) blStep.1 hval₇
        (fun r => ⟨(hp_gs₇ r).1, (hsv_gs₇ r).1⟩)
    set res₈ := emitDotAux k pStep.2 (fun r => (blStep.2 r).1) blStep.1
    have hquad_H : (invHeightWires res₈.1).getD res₈.2 0 ≤ H + (k + 1) := by
      refine hsup₈.trans (Finset.sup_le fun r _ => ?_)
      exact max_le (hp_gs₇ r).2 (hsv_gs₇ r).2
    have haInv_gs₈ : aInv < res₈.1.length ∧ (invHeightWires res₈.1).getD aInv 0 ≤ H + (k + 1) := by
      have ha₆ : aInv < trStep.1.length := by
        rw [heq₆, List.length_append]; have := haInv_gs₅.1; omega
      have ha₇ : aInv < blStep.1.length := by
        rw [heq₇, List.length_append]; omega
      refine ⟨by rw [hlen₈]; omega, ?_⟩
      rw [hpref₈ aInv ha₇, hpref₇ aInv ha₆, hpref₆ aInv haInv_gs₅.1]
      have := haInv_gs₅.2; omega
    set gs₉ := res₈.1 ++ [(NCDivGate.add aInv res₈.2 : NCDivGate R n)]
    have hval₉ : gatesValidFrom 0 gs₉ = true :=
      gatesValidFrom_snoc_valid res₈.1 (NCDivGate.add aInv res₈.2) hval₈
        (by simp [NCDivGate.valid, haInv_gs₈.1, hquad_lt])
    have htopLeft_H : (invHeightWires gs₉).getD res₈.1.length 0 ≤ H + (k + 1) := by
      rw [invHeightWires_snoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [invHeightWires_length]),
        invHeightWires_length, Nat.sub_self, List.getElem?_cons_zero]
      simp only [Option.getD_some, NCDivGate.invHeightStep]
      exact max_le haInv_gs₈.2 hquad_H
    have hpref₉ : ∀ q < res₈.1.length, (invHeightWires gs₉).getD q 0 = (invHeightWires res₈.1).getD q 0 :=
      fun q hq => invHeightWires_append_getD_left res₈.1 [.add aInv res₈.2] hq
    -- Package all 4 claims for `emitMatInv (k + 1) gs W`:
    refine ⟨⟨[.inv a] ++ ext₂ ++ ext₃ ++ ext₄ ++ ext₅ ++ ext₆ ++ ext₇ ++ ext₈ ++ [.add aInv res₈.2],
        ?_, ?_⟩, hval₉, ?_, ?_⟩
    · change gs₉ = _
      dsimp only [gs₉, res₈, emitDot]
      rw [heq₈, heq₇, heq₆, heq₅, heq₄, heq₃, heq₂]
      simp [gs₁, List.append_assoc]
    · simp only [List.length_append, List.length_singleton, hlen₂, hlen₃, hlen₄, hlen₆, hlen₇,
        List.length_finRange]
      have hext₈_len : ext₈.length = 2 * k + 1 := by
        have := congrArg List.length heq₈
        rw [hlen₈, List.length_append] at this
        omega
      rw [hext₈_len, hpair_len]
      exact matInv_gate_bound k ext₅.length hlen₅
    · intro i j
      have hgs₉_len : gs₉.length = res₈.1.length + 1 := by
        dsimp only [gs₉]
        rw [List.length_append, List.length_singleton]
      have hres_fst : (emitMatInv (k + 1) gs W).1 = gs₉ := rfl
      rw [hres_fst, hgs₉_len]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp only [emitMatInv, Fin.cases_zero]
          exact ⟨Nat.lt_succ_self _, htopLeft_H⟩
        | succ j =>
          simp only [emitMatInv, Fin.cases_zero, Fin.cases_succ]
          have htr := htr_spec j
          have hlt₆ : trStep.2 j < blStep.1.length := by rw [heq₇, List.length_append]; omega
          have hlt₈ : trStep.2 j < res₈.1.length := by rw [hlen₈]; omega
          refine ⟨Nat.lt_succ_of_lt hlt₈, ?_⟩
          rw [hpref₉ _ hlt₈, hpref₈ _ hlt₆, hpref₇ _ htr.1]
          exact htr.2
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [emitMatInv, Fin.cases_succ, Fin.cases_zero]
          have hbl := hbl_spec i
          have hlt₈ : (blStep.2 i).2 < res₈.1.length := by rw [hlen₈]; omega
          refine ⟨Nat.lt_succ_of_lt hlt₈, ?_⟩
          rw [hpref₉ _ hlt₈, hpref₈ _ hbl.2.1]
          exact hbl.2.2.2
        | succ j =>
          simp only [emitMatInv, Fin.cases_succ]
          have hs := hSInv_spec i j
          have hlt₆ : res₅.2 i j < trStep.1.length := by rw [heq₆, List.length_append]; omega
          have hlt₇ : res₅.2 i j < blStep.1.length := by rw [heq₇, List.length_append]; omega
          have hlt₈ : res₅.2 i j < res₈.1.length := by rw [hlen₈]; omega
          refine ⟨Nat.lt_succ_of_lt hlt₈, ?_⟩
          rw [hpref₉ _ hlt₈, hpref₈ _ hlt₇, hpref₇ _ hlt₆, hpref₆ _ hs.1]
          have hadd : H + 1 + k = H + (k + 1) := by omega
          exact hs.2.trans_eq hadd
    · intro S _ _ x acc hacc M hSchur
      cases hSchur with
      | @succ _ _ aInvVal hAA_R hAA_L hSchurS =>
        have hstep₁ : NCDivGate.EvalStep (R := R) x acc aInvVal (.inv a) :=
          ⟨hAA_R, hAA_L⟩
        set acc₁ := acc ++ [aInvVal]
        have hacc₁ : acc₁.length = gs₁.length := by simp [acc₁, gs₁, hacc, aInv]
        obtain ⟨ev₂, hev₂_len, hEval_v₂, hp_val, _⟩ := hEval₂ x acc₁ hacc₁
        set acc₂ := acc₁ ++ ev₂
        have hacc₂ : acc₂.length = pStep.1.length := by
          have hA : acc₂.length = acc₁.length + ev₂.length := List.length_append
          have hB : pStep.1.length = gs₁.length + ext₂.length := by rw [heq₂, List.length_append]
          omega
        obtain ⟨ev₃, hev₃_len, hEval_v₃, hw_val, _⟩ := hEval₃ x acc₂ hacc₂
        set acc₃ := acc₂ ++ ev₃
        have hacc₃ : acc₃.length = wStep.1.length := by
          have hA : acc₃.length = acc₂.length + ev₃.length := List.length_append
          have hB : wStep.1.length = pStep.1.length + ext₃.length := by rw [heq₃, List.length_append]
          omega
        obtain ⟨ev₄, hev₄_len, hEval_v₄, hS_val, _⟩ := hEval₄ x acc₃ hacc₃
        set acc₄ := acc₃ ++ ev₄
        have hacc₄ : acc₄.length = sStep.1.length := by
          have hA : acc₄.length = acc₃.length + ev₄.length := List.length_append
          have hB : sStep.1.length = wStep.1.length + ext₄.length := by rw [heq₄, List.length_append]
          omega
        -- Helper: every wire `< gs.length` preserves its value from `acc` to `acc₄` and beyond!
        have haInv_acc₁ : acc₁.getD aInv 0 = aInvVal := by
          rw [List.getD_eq_getElem?_getD, ← hacc, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero]; rfl
        have hp_acc₂ : ∀ j : Fin k, acc₂.getD (pStep.2 j) 0 = aInvVal * M 0 j.succ := by
          intro j
          rw [hp_val j (List.mem_finRange j), haInv_acc₁]
          congr 1
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hacc]; exact (hW 0 j.succ).1)]
          rfl
        -- Actually clean prefix helper for `acc` inside any extension `acc ++ ex`:
        have getD_acc_ext : ∀ (ex : List S) {q : Nat}, q < gs.length →
            (acc ++ ex).getD q 0 = acc.getD q 0 := fun ex q hq => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        have hM_schur_match : (fun i j : Fin k => acc₄.getD (sStep.2 i j) 0) =
            (fun i j : Fin k => M i.succ j.succ - M i.succ 0 * (aInvVal * M 0 j.succ)) := by
          ext i j
          have hij_mem : (i, j) ∈ pairList := List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
          rw [hS_val i j hij_mem]
          have hW1 : acc₃.getD (W i.succ j.succ) 0 = M i.succ j.succ := by
            simp only [acc₃, acc₂, acc₁, List.append_assoc]
            exact getD_acc_ext _ (hW i.succ j.succ).1
          have hW2 : acc₃.getD (W i.succ 0) 0 = M i.succ 0 := by
            simp only [acc₃, acc₂, acc₁, List.append_assoc]
            exact getD_acc_ext _ (hW i.succ 0).1
          have hp_3 : acc₃.getD (pStep.2 j) 0 = aInvVal * M 0 j.succ := by
            dsimp only [acc₃]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hacc₂]; exact (hp_spec j).1),
              ← List.getD_eq_getElem?_getD, hp_val j (List.mem_finRange j), haInv_acc₁]
            congr 1
            simp only [acc₁]
            exact getD_acc_ext _ (hW 0 j.succ).1
          rw [hW1, hW2, hp_3]
        have hSchur₄ : SchurInvertible (fun i j : Fin k => acc₄.getD (sStep.2 i j) 0) := by
          rw [hM_schur_match]; exact hSchurS
        obtain ⟨ev₅, hEval_v₅, hSInv_R, hSInv_L⟩ := hEval₅ x acc₄ hacc₄ hSchur₄
        set acc₅ := acc₄ ++ ev₅
        have hacc₅ : acc₅.length = res₅.1.length := by
          have hEvalLen := hEval_v₅.length
          have hdrop5 : (res₅.1.drop sStep.1.length).length = ext₅.length := by
            rw [heq₅, List.drop_left]
          rw [hdrop5] at hEvalLen
          have hA : acc₅.length = acc₄.length + ev₅.length := List.length_append
          have hB : (acc₄ ++ ev₅).length = acc₄.length + ev₅.length := List.length_append
          have hC : res₅.1.length = sStep.1.length + ext₅.length := by rw [heq₅, List.length_append]
          omega
        obtain ⟨ev₆, hev₆_len, hEval_v₆, htr_val, _⟩ := hEval₆ x acc₅ hacc₅
        set acc₆ := acc₅ ++ ev₆
        have hacc₆ : acc₆.length = trStep.1.length := by
          have hA : acc₆.length = acc₅.length + ev₆.length := List.length_append
          have hB : trStep.1.length = res₅.1.length + ext₆.length := by rw [heq₆, List.length_append]
          omega
        obtain ⟨ev₇, hev₇_len, hEval_v₇, hbl_val, _⟩ := hEval₇ x acc₆ hacc₆
        set acc₇ := acc₆ ++ ev₇
        have hacc₇ : acc₇.length = blStep.1.length := by
          have hA : acc₇.length = acc₆.length + ev₇.length := List.length_append
          have hB : blStep.1.length = trStep.1.length + ext₇.length := by rw [heq₇, List.length_append]
          omega
        obtain ⟨ev₈, hev₈_len, hquad_val, hEval_v₈⟩ := hEval₈ x acc₇ hacc₇
        set acc₈ := acc₇ ++ ev₈
        have hacc₈ : acc₈.length = res₈.1.length := by
          rw [List.length_append, hacc₇, hev₈_len, hlen₈]
        set topLeftVal := acc₈.getD aInv 0 + acc₈.getD res₈.2 0
        have hstep_topLeft : NCDivGate.EvalStep (R := R) x acc₈ topLeftVal (.add aInv res₈.2) := rfl
        set acc₉ := acc₈ ++ [topLeftVal]
        -- Concatenate wire-evaluation witnesses from `gs` to `gs₉`:
        let allExt : List S := [aInvVal] ++ ev₂ ++ ev₃ ++ ev₄ ++ ev₅ ++ ev₆ ++ ev₇ ++ ev₈ ++ [topLeftVal]
        have hacc₉_eq : acc₉ = acc ++ allExt := by
          simp [acc₉, acc₈, acc₇, acc₆, acc₅, acc₄, acc₃, acc₂, acc₁, allExt, List.append_assoc]
        have hdrop_all : (emitMatInv (k + 1) gs W).1.drop gs.length =
            [.inv a] ++ (pStep.1.drop gs₁.length ++ (wStep.1.drop pStep.1.length ++
              (sStep.1.drop wStep.1.length ++ (res₅.1.drop sStep.1.length ++
                (trStep.1.drop res₅.1.length ++ (blStep.1.drop trStep.1.length ++
                  (res₈.1.drop blStep.1.length ++ [.add aInv res₈.2]))))))) := by
          change gs₉.drop gs.length = _
          dsimp only [gs₉, res₈]
          rw [heq₈, heq₇, heq₆, heq₅, heq₄, heq₃, heq₂]
          simp [gs₁, List.append_assoc]
        have hEval_all : EvalWiresFromInAlg x acc ((emitMatInv (k + 1) gs W).1.drop gs.length)
            (acc ++ allExt) := by
          rw [← hacc₉_eq, hdrop_all]
          refine EvalWiresFromInAlg.cons hstep₁ ?_
          exact hEval_v₂.append (hEval_v₃.append (hEval_v₄.append (hEval_v₅.append
            (hEval_v₆.append (hEval_v₇.append (evalWiresFrom_snoc_step_eval hEval_v₈ hstep_topLeft))))))
        -- Identify every entry of `acc₉` with the corresponding block of `schurInvBlock`!
        let SInvMat : Matrix (Fin k) (Fin k) S := fun i j => acc₄.getD (sStep.2 i j) 0
        -- Note `hSInv_R, hSInv_L` use `(acc₄ ++ ev₅).getD (res₅.2 i j) 0 = acc₅.getD (res₅.2 i j) 0`
        let M_SInv : Matrix (Fin k) (Fin k) S := fun i j => acc₅.getD (res₅.2 i j) 0
        let S_mat : Matrix (Fin k) (Fin k) S := fun i j =>
          M i.succ j.succ - M i.succ 0 * (aInvVal * M 0 j.succ)
        have hS_eq : S_mat = SInvMat := hM_schur_match.symm
        have hSInvR' : S_mat * M_SInv = 1 := by rw [hS_eq]; exact hSInv_R
        have hSInvL' : M_SInv * S_mat = 1 := by rw [hS_eq]; exact hSInv_L
        -- Helper for reading earlier wires out of later `acc_m`:
        have getD_acc₅_of_lt4 : ∀ {q : Nat}, q < sStep.1.length → acc₅.getD q 0 = acc₄.getD q 0 :=
          fun hq => by simp only [acc₅]; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        have getD_acc₆_of_lt5 : ∀ {q : Nat}, q < res₅.1.length → acc₆.getD q 0 = acc₅.getD q 0 :=
          fun hq => by simp only [acc₆]; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        have getD_acc₇_of_lt6 : ∀ {q : Nat}, q < trStep.1.length → acc₇.getD q 0 = acc₆.getD q 0 :=
          fun hq => by simp only [acc₇]; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        have getD_acc₈_of_lt7 : ∀ {q : Nat}, q < blStep.1.length → acc₈.getD q 0 = acc₇.getD q 0 :=
          fun hq => by simp only [acc₈]; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        have getD_acc₉_of_lt8 : ∀ {q : Nat}, q < res₈.1.length → acc₉.getD q 0 = acc₈.getD q 0 :=
          fun hq => by simp only [acc₉]; rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        -- Values of `aInv`, `pStep.2 j`, `wStep.2 i`, `M_SInv` inside `acc₅..acc₉`:
        have haInv_5 : acc₅.getD aInv 0 = aInvVal := by
          have ha2 : aInv < pStep.1.length := by rw [heq₂, List.length_append]; omega
          have ha3 : aInv < wStep.1.length := by rw [heq₃, List.length_append]; omega
          have ha4 : aInv < sStep.1.length := by rw [heq₄, List.length_append]; omega
          rw [getD_acc₅_of_lt4 ha4]
          have : acc₄.getD aInv 0 = acc₃.getD aInv 0 := by
            dsimp only [acc₄]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          rw [this]
          have : acc₃.getD aInv 0 = acc₂.getD aInv 0 := by
            dsimp only [acc₃]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          rw [this]
          have : acc₂.getD aInv 0 = acc₁.getD aInv 0 := by
            dsimp only [acc₂]; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          rw [this, haInv_acc₁]
        have hp_5 : ∀ j : Fin k, acc₅.getD (pStep.2 j) 0 = aInvVal * M 0 j.succ := by
          intro j
          have hp4 : pStep.2 j < sStep.1.length := by
            rw [heq₄, List.length_append]; exact Nat.lt_add_right _ (hp_gs₃ j).1
          rw [getD_acc₅_of_lt4 hp4]
          have : acc₄.getD (pStep.2 j) 0 = acc₃.getD (pStep.2 j) 0 := by
            dsimp only [acc₄]; rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hacc₃]; exact (hp_gs₃ j).1), ← List.getD_eq_getElem?_getD]
          rw [this]
          have : acc₃.getD (pStep.2 j) 0 = acc₂.getD (pStep.2 j) 0 := by
            dsimp only [acc₃]; rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hacc₂]; exact (hp_spec j).1), ← List.getD_eq_getElem?_getD]
          rw [this, hp_acc₂]
        have hw_5 : ∀ i : Fin k, acc₅.getD (wStep.2 i) 0 = M i.succ 0 * aInvVal := by
          intro i
          have hw4 : wStep.2 i < sStep.1.length := by
            rw [heq₄, List.length_append]; exact Nat.lt_add_right _ (hw_spec i).1
          rw [getD_acc₅_of_lt4 hw4]
          have : acc₄.getD (wStep.2 i) 0 = acc₃.getD (wStep.2 i) 0 := by
            dsimp only [acc₄]; rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hacc₃]; exact (hw_spec i).1), ← List.getD_eq_getElem?_getD]
          rw [this, hw_val i (List.mem_finRange i)]
          have hWa : acc₂.getD (W i.succ 0) 0 = M i.succ 0 := by
            simp only [acc₂, acc₁, List.append_assoc]; exact getD_acc_ext _ (hW i.succ 0).1
          have haInv₂ : acc₂.getD aInv 0 = aInvVal := by
            dsimp only [acc₂]; rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hacc₁]; exact haInv_lt), ← List.getD_eq_getElem?_getD,
              haInv_acc₁]
          rw [hWa, haInv₂]
        have hM_blocks := eq_reindex_headTail_fromBlocks M
        let A : Matrix (Fin 1) (Fin 1) S := fun _ _ => M 0 0
        let B : Matrix (Fin 1) (Fin k) S := fun _ j => M 0 j.succ
        let C : Matrix (Fin k) (Fin 1) S := fun i _ => M i.succ 0
        let D : Matrix (Fin k) (Fin k) S := fun i j => M i.succ j.succ
        let AInvMat : Matrix (Fin 1) (Fin 1) S := fun _ _ => aInvVal
        have hA_R : A * AInvMat = 1 := by
          ext r c; fin_cases r; fin_cases c; rw [Matrix.mul_apply]; simp [A, AInvMat]; exact hAA_R
        have hA_L : AInvMat * A = 1 := by
          ext r c; fin_cases r; fin_cases c; rw [Matrix.mul_apply]; simp [A, AInvMat]; exact hAA_L
        have hSC_eq : schurComplement AInvMat B C D = S_mat := by
          ext i j
          simp only [schurComplement, Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique,
            Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
          dsimp only [AInvMat, B, C, D, S_mat]
          rw [mul_assoc]
        let schurMat : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
          Matrix.reindex (headTailEquiv k) (headTailEquiv k)
            (schurInvBlock AInvMat B C M_SInv)
        have hSchur_inv₁ : M * schurMat = 1 := by
          rw [hM_blocks, reindex_mul, fromBlocks_mul_schurInvBlock B C D hA_R (by rw [hSC_eq]; exact hSInvR'),
            reindex_one]
        have hSchur_inv₂ : schurMat * M = 1 := by
          rw [hM_blocks, reindex_mul, schurInvBlock_mul_fromBlocks B C D hA_L (by rw [hSC_eq]; exact hSInvL'),
            reindex_one]
        have hWInv_eq : (fun i j : Fin (k + 1) => (acc ++ allExt).getD ((emitMatInv (k + 1) gs W).2 i j) 0) =
            schurMat := by
          rw [← hacc₉_eq]
          ext r c
          have hht0 : (headTailEquiv k).symm 0 = Sum.inl 0 := rfl
          have hhtS : ∀ t : Fin k, (headTailEquiv k).symm t.succ = Sum.inr t := fun _ => rfl
          cases r using Fin.cases with
          | zero =>
            cases c using Fin.cases with
            | zero =>
              have hidx : (emitMatInv (k + 1) gs W).2 0 0 = res₈.1.length := rfl
              rw [hidx]
              dsimp only [schurMat]
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, hht0, schurInvBlock,
                Matrix.fromBlocks_apply₁₁]
              simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
                Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
              dsimp only [AInvMat, B, C]
              change acc₉.getD res₈.1.length 0 = _
              rw [show acc₉ = acc₈ ++ [topLeftVal] from rfl, List.getD_eq_getElem?_getD,
                ← hacc₈, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
              dsimp only [Option.getD_some, topLeftVal]
              have ha₈ : acc₈.getD aInv 0 = aInvVal := by
                have ha6 : aInv < trStep.1.length := by
                  rw [heq₆, List.length_append]; exact Nat.lt_add_right _ haInv_gs₅.1
                have ha7 : aInv < blStep.1.length := by
                  rw [heq₇, List.length_append]; exact Nat.lt_add_right _ ha6
                rw [getD_acc₈_of_lt7 ha7, getD_acc₇_of_lt6 ha6, getD_acc₆_of_lt5 haInv_gs₅.1, haInv_5]
              rw [ha₈, hquad_val]
              apply congrArg (aInvVal + ·)
              have hp₇ : ∀ r : Fin k, acc₇.getD (pStep.2 r) 0 = aInvVal * M 0 r.succ := by
                intro r
                have hp6 : pStep.2 r < trStep.1.length := by
                  rw [heq₆, List.length_append]; exact Nat.lt_add_right _ (hp_gs₅ r).1
                rw [getD_acc₇_of_lt6 hp6, getD_acc₆_of_lt5 (hp_gs₅ r).1, hp_5 r]
              have hsv₇ : ∀ r : Fin k, acc₇.getD (blStep.2 r).1 0 =
                  ∑ s : Fin k, M_SInv r s * (M s.succ 0 * aInvVal) := by
                intro r
                rw [(hbl_val r (List.mem_finRange r)).1]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [getD_acc₆_of_lt5 (hSInv_spec r s).1, getD_acc₆_of_lt5 (hw_gs₅ s).1, hw_5 s]
              simp_rw [hp₇, hsv₇, Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
              simp only [mul_assoc]
            | succ j =>
              have hidx : (emitMatInv (k + 1) gs W).2 0 j.succ = trStep.2 j := rfl
              rw [hidx]
              dsimp only [schurMat]
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, hht0, hhtS j, schurInvBlock,
                Matrix.fromBlocks_apply₁₂]
              simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.univ_unique,
                Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
              dsimp only [AInvMat, B]
              have hlt₆ : trStep.2 j < blStep.1.length := by
                rw [heq₇, List.length_append]; exact Nat.lt_add_right _ (htr_spec j).1
              have hlt₈ : trStep.2 j < res₈.1.length := by rw [hlen₈]; omega
              rw [getD_acc₉_of_lt8 hlt₈, getD_acc₈_of_lt7 hlt₆,
                getD_acc₇_of_lt6 (htr_spec j).1, htr_val j (List.mem_finRange j)]
              apply congrArg Neg.neg
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hp_5 r]
          | succ i =>
            cases c using Fin.cases with
            | zero =>
              have hidx : (emitMatInv (k + 1) gs W).2 i.succ 0 = (blStep.2 i).2 := rfl
              rw [hidx]
              dsimp only [schurMat]
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, hhtS i, hht0, schurInvBlock,
                Matrix.fromBlocks_apply₂₁]
              simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.univ_unique,
                Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
              dsimp only [C, AInvMat]
              have hlt₈ : (blStep.2 i).2 < res₈.1.length := by
                rw [hlen₈]; exact Nat.lt_add_right _ (hbl_spec i).2.1
              rw [getD_acc₉_of_lt8 hlt₈, getD_acc₈_of_lt7 (hbl_spec i).2.1,
                (hbl_val i (List.mem_finRange i)).2]
              apply congrArg Neg.neg
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [getD_acc₆_of_lt5 (hSInv_spec i r).1, getD_acc₆_of_lt5 (hw_gs₅ r).1, hw_5 r,
                ← mul_assoc]
            | succ j =>
              have hidx : (emitMatInv (k + 1) gs W).2 i.succ j.succ = res₅.2 i j := rfl
              rw [hidx]
              dsimp only [schurMat]
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, hhtS i, hhtS j, schurInvBlock,
                Matrix.fromBlocks_apply₂₂]
              have hlt₆ : res₅.2 i j < trStep.1.length := by
                rw [heq₆, List.length_append]; exact Nat.lt_add_right _ (hSInv_spec i j).1
              have hlt₇ : res₅.2 i j < blStep.1.length := by
                rw [heq₇, List.length_append]; exact Nat.lt_add_right _ hlt₆
              have hlt₈ : res₅.2 i j < res₈.1.length := by
                rw [hlen₈]; exact Nat.lt_add_right _ hlt₇
              rw [getD_acc₉_of_lt8 hlt₈, getD_acc₈_of_lt7 hlt₇, getD_acc₇_of_lt6 hlt₆,
                getD_acc₆_of_lt5 (hSInv_spec i j).1]
        refine ⟨allExt, hEval_all, ?_, ?_⟩ <;> rw [hWInv_eq] <;> assumption

end

private lemma foldl_max_append_le (l : List Nat) (x M b : Nat) (hb : b ≤ M)
    (hl : ∀ y ∈ l, y ≤ M) (hx : x ≤ M) : (l ++ [x]).foldl max b ≤ M := by
  rw [List.foldl_append]
  have h1 : l.foldl max b ≤ M := by
    induction l generalizing b with
    | nil => exact hb
    | cons a tl ih =>
      exact ih (max b a) (max_le hb (hl a List.mem_cons_self))
        fun y hy => hl y (List.mem_cons_of_mem a hy)
  exact max_le h1 hx

private lemma list_getD_le_foldl_max (l : List Nat) (b q : Nat) :
    l.getD q 0 ≤ l.foldl max b := by
  have hmono : ∀ (xs : List Nat) (x y : Nat), x ≤ y → xs.foldl max x ≤ xs.foldl max y := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact h
    | cons z zs ihz => intro x y h; exact ihz _ _ (max_le_max h (le_refl z))
  have hge : ∀ (xs : List Nat) (x : Nat), x ≤ xs.foldl max x := by
    intro xs
    induction xs with
    | nil => intro x; exact le_refl x
    | cons z zs ihz => intro x; exact le_trans (le_max_left x z) (ihz _)
  induction l generalizing b q with
  | nil => simp
  | cons a tl ih =>
    cases q with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.foldl_cons]
      exact le_trans (le_max_right b a) (hge tl (max b a))
    | succ q' =>
      simpa [List.getD_eq_getElem?_getD, List.foldl_cons] using ih (max b a) q'

/-- The maximum inversion height across any gate list never exceeds its total count of `.inv` gates. -/
theorem invHeightMax_le_invGateCount {R : Type*} {n : Nat} (gs : List (NCDivGate R n)) :
    (invHeightWires gs).foldl max 0 ≤ gs.countP (fun g => !g.isDivFree) := by
  induction gs using List.reverseRecOn with
  | nil => simp [invHeightWires]
  | append_singleton gs g ih =>
    rw [invHeightWires_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    cases g with
    | const _ | var _ =>
      simp only [NCDivGate.invHeightStep, NCDivGate.isDivFree, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      exact max_le ih (Nat.zero_le _)
    | add u v | mul u v =>
      simp only [NCDivGate.invHeightStep, NCDivGate.isDivFree, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      exact max_le ih (max_le (le_trans (list_getD_le_foldl_max _ 0 u) ih)
        (le_trans (list_getD_le_foldl_max _ 0 v) ih))
    | inv u =>
      have hdiv : (!NCDivGate.isDivFree (NCDivGate.inv u : NCDivGate R n)) = true := rfl
      simp only [NCDivGate.invHeightStep, hdiv, ↓reduceIte]
      exact max_le (Nat.le_succ_of_le ih)
        (Nat.succ_le_succ (le_trans (list_getD_le_foldl_max _ 0 u) ih))

private lemma emitNeg_invCount {R : Type*} [CommRing R] {n : Nat} (u : Nat)
    (gs : List (NCDivGate R n)) :
    (emitNeg u gs).1.countP (fun g => !g.isDivFree) = gs.countP (fun g => !g.isDivFree) := by
  dsimp only [emitNeg, emitNegOne]
  rw [List.countP_append, List.countP_append]
  simp [NCDivGate.isDivFree]

private lemma emitSub_invCount {R : Type*} [CommRing R] {n : Nat} (u v : Nat)
    (gs : List (NCDivGate R n)) :
    (emitSub u v gs).1.countP (fun g => !g.isDivFree) = gs.countP (fun g => !g.isDivFree) := by
  dsimp only [emitSub]
  rw [List.countP_append, emitNeg_invCount]
  simp [NCDivGate.isDivFree]

private lemma emitDotAux_invCount {R : Type*} [CommRing R] {n : Nat} :
    ∀ (k : Nat) (a b : Fin k → Nat) (gs : List (NCDivGate R n)),
      (emitDotAux k a b gs).1.countP (fun g => !g.isDivFree) =
        gs.countP (fun g => !g.isDivFree)
  | 0, _, _, gs => by
    dsimp only [emitDotAux]
    rw [List.countP_append]
    simp [NCDivGate.isDivFree]
  | k + 1, a, b, gs => by
    dsimp only [emitDotAux]
    rw [List.countP_append, List.countP_append, emitDotAux_invCount k]
    simp [NCDivGate.isDivFree]

private lemma foldl_invCount_pres {R α β : Type*} {n : Nat} (xs : List α)
    (f : List (NCDivGate R n) × β → α → List (NCDivGate R n) × β)
    (hf : ∀ st a, (f st a).1.countP (fun g => !g.isDivFree) =
      st.1.countP (fun g => !g.isDivFree))
    (init : List (NCDivGate R n) × β) :
    (xs.foldl f init).1.countP (fun g => !g.isDivFree) =
      init.1.countP (fun g => !g.isDivFree) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a tl ih_f => rw [List.foldl_cons, ih_f, hf]

private lemma emitMatInv_invCount_le {R : Type*} [CommRing R] {n : Nat} :
    ∀ (k : Nat) (gs : List (NCDivGate R n)) (W : Fin k → Fin k → Nat),
      (emitMatInv k gs W).1.countP (fun g => !g.isDivFree) ≤
        gs.countP (fun g => !g.isDivFree) + k
  | 0, gs, _ => by simp [emitMatInv]
  | k + 1, gs, W => by
    dsimp only [emitMatInv]
    set gs₁ := gs ++ [.inv (W 0 0)]
    have h1 : gs₁.countP (fun g => !g.isDivFree) = gs.countP (fun g => !g.isDivFree) + 1 := by
      dsimp only [gs₁]
      rw [List.countP_append]
      simp [NCDivGate.isDivFree]
    set pStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        (st.1 ++ [.mul gs.length (W 0 j.succ)], fun t => if t = j then st.1.length else st.2 t))
      (gs₁, fun _ => 0)
    have h2 : pStep.1.countP (fun g => !g.isDivFree) = gs₁.countP (fun g => !g.isDivFree) :=
      foldl_invCount_pres _ _ (fun st j => by rw [List.countP_append]; simp [NCDivGate.isDivFree]) _
    set wStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) i =>
        (st.1 ++ [.mul (W i.succ 0) gs.length], fun t => if t = i then st.1.length else st.2 t))
      (pStep.1, fun _ => 0)
    have h3 : wStep.1.countP (fun g => !g.isDivFree) = pStep.1.countP (fun g => !g.isDivFree) :=
      foldl_invCount_pres _ _ (fun st i => by rw [List.countP_append]; simp [NCDivGate.isDivFree]) _
    set sStep := ((List.finRange k).flatMap fun i => (List.finRange k).map fun j => (i, j)).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Fin k → Nat)) (ij : Fin k × Fin k) =>
        let (gsCur, prod) := (st.1 ++ [.mul (W ij.1.succ 0) (pStep.2 ij.2)], st.1.length)
        let (gsCur', diff) := emitSub (W ij.1.succ ij.2.succ) prod gsCur
        (gsCur', fun r c => if r = ij.1 ∧ c = ij.2 then diff else st.2 r c))
      (wStep.1, fun _ _ => 0)
    have h4 : sStep.1.countP (fun g => !g.isDivFree) = wStep.1.countP (fun g => !g.isDivFree) :=
      foldl_invCount_pres _ _ (fun st ij => by
        dsimp only
        rw [emitSub_invCount, List.countP_append]
        simp [NCDivGate.isDivFree]) _
    set res₅ := emitMatInv k sStep.1 sStep.2
    have h5 := emitMatInv_invCount_le k sStep.1 sStep.2
    set trStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat)) j =>
        let (gsA, dotIdx) := emitDot k pStep.2 (fun r => res₅.2 r j) st.1
        let (gsB, negIdx) := emitNeg dotIdx gsA
        (gsB, fun t => if t = j then negIdx else st.2 t))
      (res₅.1, fun _ => 0)
    have h6 : trStep.1.countP (fun g => !g.isDivFree) = res₅.1.countP (fun g => !g.isDivFree) :=
      foldl_invCount_pres _ _ (fun st j => by
        dsimp only [emitDot]
        rw [emitNeg_invCount, emitDotAux_invCount]) _
    set blStep := (List.finRange k).foldl
      (fun (st : List (NCDivGate R n) × (Fin k → Nat × Nat)) i =>
        let (gsA, svIdx) := emitDot k (fun r => res₅.2 i r) wStep.2 st.1
        let (gsB, negIdx) := emitNeg svIdx gsA
        (gsB, fun t => if t = i then (svIdx, negIdx) else st.2 t))
      (trStep.1, fun _ => (0, 0))
    have h7 : blStep.1.countP (fun g => !g.isDivFree) = trStep.1.countP (fun g => !g.isDivFree) :=
      foldl_invCount_pres _ _ (fun st i => by
        dsimp only [emitDot]
        rw [emitNeg_invCount, emitDotAux_invCount]) _
    set res₈ := emitDot k pStep.2 (fun r => (blStep.2 r).1) blStep.1
    have h8 : res₈.1.countP (fun g => !g.isDivFree) = blStep.1.countP (fun g => !g.isDivFree) :=
      emitDotAux_invCount k _ _ _
    have h9 : (res₈.1 ++ [NCDivGate.add (R := R) (n := n) gs.length res₈.2]).countP
          (fun g => !g.isDivFree) =
        res₈.1.countP (fun g => !g.isDivFree) := by
      rw [List.countP_append]
      simp [NCDivGate.isDivFree]
    have hc : (res₈.1 ++ [NCDivGate.add (R := R) (n := n) gs.length res₈.2]).countP
          (fun g => !g.isDivFree) ≤
        gs.countP (fun g => !g.isDivFree) + (k + 1) := by
      rw [h9, h8, h7, h6]
      refine h5.trans ?_
      rw [h4, h3, h2, h1, Nat.add_assoc, Nat.add_comm 1 k]
    exact hc

/-- Well-formedness, size bound (`numGates ≤ 8 * n^3 + n^2`, `size ≤ 8 * n^3 + n^2 + 2`),
inversion-height bound (`≤ n`), and universal `SchurInvertible` correctness of
`matrixInverseMultiCircuit`. -/
theorem matrixInverseMultiCircuit_spec {R : Type*} [CommRing R] (n : Nat) :
    let C := matrixInverseMultiCircuit R n
    C.WellFormed = true ∧
    C.numGates ≤ 8 * n ^ 3 + n ^ 2 ∧
    C.size ≤ 8 * n ^ 3 + n ^ 2 + 2 ∧
    (invHeightWires C.gates).foldl max 0 ≤ n ∧
    (∀ {S : Type*} [Ring S] [Algebra R S] (X : Fin n → Fin n → S),
      SchurInvertible X →
      ∃ XInv : Fin n → Fin n → S,
        C.EvalInAlgVec (fun idx => let ij := finProdFinEquiv.symm idx; X ij.1 ij.2)
          (fun idx => let ij := finProdFinEquiv.symm idx; XInv ij.1 ij.2) ∧
        Matrix.of X * Matrix.of XInv = 1 ∧ Matrix.of XInv * Matrix.of X = 1) := by
  dsimp only [matrixInverseMultiCircuit]
  set initGates : List (NCDivGate R (n * n)) := (List.finRange (n * n)).map .var
  let W0 : Fin n → Fin n → Nat := fun i j => (finProdFinEquiv (i, j)).val
  have hinit_len : initGates.length = n * n := by simp [initGates]
  have hinit_val : gatesValidFrom 0 initGates = true := by
    have hgen : ∀ (k : Nat) (xs : List (Fin (n * n))),
        gatesValidFrom k (xs.map (NCDivGate.var (R := R) (n := n * n))) = true := by
      intro k xs
      induction xs generalizing k with
      | nil => rfl
      | cons a tl ih => simp [gatesValidFrom, NCDivGate.valid, ih]
    exact hgen 0 _
  have hinit_count : initGates.countP (fun g => !g.isDivFree) = 0 := by
    simp [initGates, List.countP_map, NCDivGate.isDivFree]
  have hinit_inv : ∀ i j : Fin n,
      W0 i j < initGates.length ∧ (invHeightWires initGates).getD (W0 i j) 0 ≤ 0 := by
    intro i j
    refine ⟨by rw [hinit_len]; exact (finProdFinEquiv (i, j)).isLt, ?_⟩
    have h0 := le_trans (list_getD_le_foldl_max (invHeightWires initGates) 0 (W0 i j))
      (invHeightMax_le_invGateCount initGates)
    omega
  obtain ⟨⟨ext, heq, hlen_ext⟩, hval, hWInv_spec, hEval⟩ :=
    emitMatInv_spec n initGates W0 0 hinit_val hinit_inv
  have hmax_inv : (invHeightWires (emitMatInv n initGates W0).1).foldl max 0 ≤ n := by
    refine le_trans (invHeightMax_le_invGateCount _) ?_
    have hc := emitMatInv_invCount_le n initGates W0
    omega
  refine ⟨?_, ?_, ?_, hmax_inv, ?_⟩
  · simp only [MultiOutNCDivCircuit.WellFormed, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, decide_eq_true_eq, true_implies]
    exact ⟨hval, fun idx => (hWInv_spec (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).1⟩
  · simp only [MultiOutNCDivCircuit.numGates]
    rw [heq, List.length_append, hinit_len, sq]
    omega
  · simp only [MultiOutNCDivCircuit.size]
    rw [heq, List.length_append, hinit_len, sq]
    omega
  · intro S _ _ X hSchur
    let x : Fin (n * n) → S := fun idx =>
      let ij := finProdFinEquiv.symm idx
      X ij.1 ij.2
    let acc0 : List S := (List.finRange (n * n)).map x
    have hacc0_len : acc0.length = initGates.length := by simp [acc0, initGates]
    have hEval0 : EvalWiresFromInAlg x [] initGates acc0 := by
      have hgen : ∀ (xs : List (Fin (n * n))) (pref : List S),
          EvalWiresFromInAlg x pref (xs.map (NCDivGate.var (R := R) (n := n * n)))
            (pref ++ xs.map x) := by
        intro xs
        induction xs with
        | nil => intro pref; simpa using EvalWiresFromInAlg.nil pref
        | cons a tl ih_x =>
          intro pref
          rw [List.map_cons, List.map_cons, show pref ++ x a :: tl.map x =
              (pref ++ [x a]) ++ tl.map x by simp [List.append_assoc]]
          exact EvalWiresFromInAlg.cons (R := R) rfl (ih_x (pref ++ [x a]))
      simpa [acc0, initGates] using hgen (List.finRange (n * n)) []
    have hMat0 : (fun i j : Fin n => acc0.getD (W0 i j) 0) = X := by
      ext i j
      have hIdx : (List.finRange (n * n))[(finProdFinEquiv (i, j)).val]? =
          some (finProdFinEquiv (i, j)) := by
        rw [List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact (finProdFinEquiv (i, j)).isLt),
          List.getElem_finRange]
        rfl
      simp only [acc0, W0, List.getD_eq_getElem?_getD, List.getElem?_map, hIdx,
        Option.map_some, Option.getD_some, x, Equiv.symm_apply_apply]
    have hSchur0 : SchurInvertible (fun i j : Fin n => acc0.getD (W0 i j) 0) := by
      rw [hMat0]; exact hSchur
    obtain ⟨extS, hEvalExt, hR, hL⟩ := hEval x acc0 hacc0_len hSchur0
    have hdrop : (emitMatInv n initGates W0).1.drop initGates.length = ext := by
      rw [heq, List.drop_left]
    have hEvalAll : EvalWiresFromInAlg x [] (emitMatInv n initGates W0).1 (acc0 ++ extS) := by
      rw [heq]
      rw [hdrop] at hEvalExt
      exact hEval0.append hEvalExt
    let XInv : Fin n → Fin n → S := fun i j => (acc0 ++ extS).getD ((emitMatInv n initGates W0).2 i j) 0
    refine ⟨XInv, ⟨acc0 ++ extS, hEvalAll, fun idx => rfl⟩, ?_, ?_⟩
    · rw [← hMat0]; exact hR
    · rw [← hMat0]; exact hL

/-- Specialization of `matrixInverseMultiCircuit` to `1 - Y` in `TruncNCSeries F (n * n) D`,
establishing unconditionally that `(1 - Y)⁻¹` is computed by a polynomial-size (`≤ 8 n^3 + n^2 + 2`)
multi-output division circuit over truncated non-commutative formal power series of any degree `D`. -/
theorem matrixInverseMultiCircuit_oneSubTrunc {F : Type*} [Field F] [DecidableEq F]
    (n D : Nat) :
    let Y : Fin n → Fin n → TruncNCSeries F (n * n) D :=
      fun i j => TruncNCSeries.var (finProdFinEquiv (i, j))
    let oneSubY : Fin n → Fin n → TruncNCSeries F (n * n) D :=
      fun i j => (if i = j then 1 else 0) - Y i j
    ∃ YInv : Fin n → Fin n → TruncNCSeries F (n * n) D,
      (matrixInverseMultiCircuit F n).EvalInAlgVec
        (fun idx => let ij := finProdFinEquiv.symm idx; oneSubY ij.1 ij.2)
        (fun idx => let ij := finProdFinEquiv.symm idx; YInv ij.1 ij.2) ∧
      Matrix.of oneSubY * Matrix.of YInv = 1 ∧ Matrix.of YInv * Matrix.of oneSubY = 1 := by
  intro Y oneSubY
  have hconst : ∀ i j : Fin n, (oneSubY i j).coeff [] = if i = j then 1 else 0 := by
    intro i j
    simp only [oneSubY, Y, TruncNCSeries.coeff_sub, TruncNCSeries.coeff_var,
      List.length_nil, Nat.zero_le, reduceCtorEq, and_false, ↓reduceIte, sub_zero]
    split_ifs <;> simp
  have hSchur := schurInvertible_of_const_eq_one (fun i j => oneSubY i j) hconst
  exact (matrixInverseMultiCircuit_spec (R := F) n).2.2.2.2 oneSubY hSchur

/-- Specialization of `matrixInverseMultiCircuit` to `(1 - N)⁻¹` on any `D`-nilpotent matrix tuple
`N : Fin n → Fin n → Matrix (Fin d) (Fin d) F` via `evalNilpotentTrunc` and `EvalInAlgVec.map_algHom`. -/
theorem matrixInverseMultiCircuit_oneSubNilpotent {F : Type*} [Field F] [DecidableEq F]
    {n d D : Nat} (N : Fin (n * n) → Matrix (Fin d) (Fin d) F)
    (hN : TruncNCSeries.IsNilpotentTuple D N) :
    let M : Fin (n * n) → Matrix (Fin d) (Fin d) F := fun idx =>
      let ij := finProdFinEquiv.symm idx
      (if ij.1 = ij.2 then 1 else 0) - N idx
    ∃ MInv : Fin (n * n) → Matrix (Fin d) (Fin d) F,
      (matrixInverseMultiCircuit F n).EvalInAlgVec M MInv ∧
      Matrix.of (fun i j => M (finProdFinEquiv (i, j))) *
        Matrix.of (fun i j => MInv (finProdFinEquiv (i, j))) = 1 ∧
      Matrix.of (fun i j => MInv (finProdFinEquiv (i, j))) *
        Matrix.of (fun i j => M (finProdFinEquiv (i, j))) = 1 := by
  intro M
  obtain ⟨YInv, hEv, hR, hL⟩ := matrixInverseMultiCircuit_oneSubTrunc (F := F) n D
  let ψ := TruncNCSeries.evalNilpotentTrunc (R := F) N hN
  have hMap := MultiOutNCDivCircuit.EvalInAlgVec.map_algHom ψ hEv
  have hIn : (fun idx => ψ (let ij := finProdFinEquiv.symm idx;
      (if ij.1 = ij.2 then (1 : TruncNCSeries F (n * n) D) else 0) -
        TruncNCSeries.var (finProdFinEquiv (ij.1, ij.2)))) = M := by
    funext idx
    dsimp only [M]
    rw [map_sub, Equiv.apply_symm_apply, TruncNCSeries.evalNilpotentTrunc_var]
    split_ifs <;> simp
  rw [hIn] at hMap
  have hone : ∀ a b : Fin n,
      (if a = b then (1 : Matrix (Fin d) (Fin d) F) else 0) - N (finProdFinEquiv (a, b)) =
      ψ ((if a = b then (1 : TruncNCSeries F (n * n) D) else 0) -
        TruncNCSeries.var (finProdFinEquiv (a, b))) := fun a b => by
    rw [map_sub, TruncNCSeries.evalNilpotentTrunc_var]
    split_ifs <;> simp
  refine ⟨fun idx => let ij := finProdFinEquiv.symm idx; ψ (YInv ij.1 ij.2), hMap, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    have hψ := congrArg ψ (congrFun₂ hR i j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at hψ
    simp only [Matrix.of_apply] at hψ
    have hRHS : ψ (if i = j then (1 : TruncNCSeries F (n * n) D) else 0) =
        if i = j then (1 : Matrix (Fin d) (Fin d) F) else 0 := by
      split_ifs <;> simp
    rw [hRHS] at hψ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hψ]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    simp only [Matrix.of_apply, map_mul, Equiv.symm_apply_apply, M]
    rw [hone i k]
  · apply Matrix.ext
    intro i j
    have hψ := congrArg ψ (congrFun₂ hL i j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at hψ
    simp only [Matrix.of_apply] at hψ
    have hRHS : ψ (if i = j then (1 : TruncNCSeries F (n * n) D) else 0) =
        if i = j then (1 : Matrix (Fin d) (Fin d) F) else 0 := by
      split_ifs <;> simp
    rw [hRHS] at hψ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hψ]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    simp only [Matrix.of_apply, map_mul, Equiv.symm_apply_apply, M]
    rw [hone k j]

end MatrixInversionCircuit

end PNP.HigmanLinearizationAndMatrixInvUB
