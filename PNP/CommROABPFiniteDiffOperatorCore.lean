/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.ROABPAndEvalDimensionCore
import PNP.NW97PartialDerivativeDimCore
import PNP.DGIJL24GADLinearIndepAndSplitCore

/-!
# Commutative ROABPs via Direct Partial-Derivative Operators (`BT24` §§1–3)

This module formalizes the commutative `ROABP` hierarchy, direct partial-derivative operator
construction, apolarity bridges, and positive-characteristic sharpness from Vishwas Bhargava and
Anamay Tengse (*Explicit Commutative ROABPs from Partial Derivatives*, `arXiv:2407.10143`,
`doi:10.48550/arXiv.2407.10143`; *FSTTCS 2024*, LIPIcs Vol. 323, pp. 10:1–10:19,
`doi:10.4230/lipics.fsttcs.2024.10`), upgrading Theorem 1.6 via direct operator synthesis:

1. **Commutative & Diagonal `ROABP`s, Layer Shuffling, & Nisan Rank (`Section 1`):**
   - Defines `IsCommutativeROABP` (all coefficient matrices across all layers commute pairwise),
     `IsDiagonalROABP`, `HasCommROABPWidth`, `HasDiagROABPWidth`, and `HasAnyOrderROABPWidth`.
   - Proves `reorderROABP`: permuting the layer ordering of any `IsCommutativeROABP` to any
     `σ : VarOrder n` preserves width, commutativity, and `toMvPoly` identically.
   - Deduces `commRO_evalMatrix_rank_le` and the unconditional `2 ^ m` commutative-`ROABP` width
     lower bound for `pairEqPoly m F` in any variable order (`pairEqPoly_commRO_width_ge`).
2. **All-Orders Derivative Span, Differential Action `diffAct`, & Apolarity (`Section 2`):**
   - Proves `pdSpaceAll_eq_span_iterPDeriv` identifying `NW97PartialDerivativeDimCore.pdSpaceAll`
     with `span_F { ∂^e f : e ∈ ℕ^n }` (`Definition 1.5`).
   - Bridges `DGIJL24GADLinearIndepAndSplitCore.diffAct` to `iterPDeriv`, proves `Observation 2.13`
     (`diffAct_eval_zero_symm`), `Lemma 3.3` (`apolarIdeal_eq_idealOfDiffSpace`), and
     `Observation 3.5` (`eval_zero_diffAct_taylorTemplate`).
3. **Direct Taylor-Shift Operators & Generalized Theorem 1.6 (`Section 3`):**
   - Defines the direct operator `commROOperator F f d : ROABP F n (pdDimAll F f)` using
     `V = pdSpaceAll F f` and layer matrices `A_{i,k} = (1 / k!) ∂_i^k|_V`, proving
     `commROOperator_isCommutative` and `commROOperator_toMvPoly`: for **every** polynomial `f`
     (homogeneous or **non-homogeneous**) with `∀ i, ((f.degreeOf i).factorial : F) ≠ 0`,
     `commRO(f) ≤ pdDimAll F f`, bypassing quotient-ring `[MMM93, MS95]` machinery and
     eliminating the `(d + 1)²` homogeneity loss of Corollary 1.7.
   - Also formalizes `Lemma 2.4` (`homogComponent_pdDimAll_le`) via Vandermonde scaling
     interpolation and `Corollary 1.7` for direct comparison.
4. **Characteristic Sharpness in Positive Characteristic (`Section 4`):**
   - Proves for every prime `p` (`Fact p.Prime`) that `X₀^p + X₁^p` over `ZMod p` satisfies
     `pdDimAll (ZMod p) = 1 < 2 = rank(evalMatrix) ≤ commRO`, and specializes to `GF(2)`
     (`X₀² + X₁²` over `ZMod 2`), establishing sharpness of the `char > max d_i` requirement.
-/

set_option autoImplicit false

namespace PNP.CommROABPFiniteDiffOperatorCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NW97PartialDerivativeDimCore
open PNP.ROABPAndEvalDimension
open PNP.DGIJL24GADLinearIndepAndSplitCore

/-! ## Section 1: Commutative & Diagonal `ROABP`s, Reordering, & Nisan Rank -/

section CommROABPHierarchy

/-- A `ROABP R n w` is **commutative** (`commRO`, Definition 2.2) when all coefficient matrices
across all layers commute with each other pairwise. -/
def IsCommutativeROABP {R : Type} [AddCommMonoid R] [Mul R] {n w : Nat} (B : ROABP R n w) : Prop :=
  ∀ (k₁ k₂ : Fin n) (A₁ : Matrix (Fin w) (Fin w) R) (A₂ : Matrix (Fin w) (Fin w) R),
    A₁ ∈ B.layers k₁ → A₂ ∈ B.layers k₂ → A₁ * A₂ = A₂ * A₁

/-- A `ROABP R n w` is **diagonal** (`diagRO`, Definition 2.3) when every coefficient matrix
is diagonal (`i ≠ j → A i j = 0`). -/
def IsDiagonalROABP {R : Type} [Zero R] {n w : Nat} (B : ROABP R n w) : Prop :=
  ∀ (k : Fin n) (A : Matrix (Fin w) (Fin w) R), A ∈ B.layers k →
    ∀ i j : Fin w, i ≠ j → A i j = 0

/-- Every diagonal `ROABP` is commutative. -/
theorem IsDiagonalROABP.isCommutative {R : Type} [CommRing R] {n w : Nat}
    {B : ROABP R n w} (hdiag : IsDiagonalROABP B) : IsCommutativeROABP B := by
  intro k₁ k₂ A₁ A₂ h₁ h₂
  ext i j
  simp only [Matrix.mul_apply]
  have h1 : ∀ t : Fin w, A₁ i t * A₂ t j = if i = t ∧ t = j then A₁ i i * A₂ i i else 0 := by
    intro t
    by_cases hit : i = t
    · subst hit
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hdiag k₂ A₂ h₂ i j hij]
    · simp [hit, hdiag k₁ A₁ h₁ i t hit]
  have h2 : ∀ t : Fin w, A₂ i t * A₁ t j = if i = t ∧ t = j then A₁ i i * A₂ i i else 0 := by
    intro t
    by_cases hit : i = t
    · subst hit
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij, hdiag k₁ A₁ h₁ i j hij]
    · simp [hit, hdiag k₂ A₂ h₂ i t hit]
  simp_rw [h1, h2]

/-- Existence of a commutative `ROABP` of width `w` computing `f : MvPolynomial (Fin n) R`. -/
def HasCommROABPWidth (R : Type) [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∃ B : ROABP R n w, IsCommutativeROABP B ∧ B.toMvPoly = f

/-- Existence of a diagonal `ROABP` of width `w` computing `f : MvPolynomial (Fin n) R`. -/
def HasDiagROABPWidth (R : Type) [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∃ B : ROABP R n w, IsDiagonalROABP B ∧ B.toMvPoly = f

/-- Any-order `ROABP` (`ARO`) width predicate: for every variable order `σ`, `f` has a width-`w`
`ROABP` in order `σ`. -/
def HasAnyOrderROABPWidth (R : Type) [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) (w : Nat) : Prop :=
  ∀ σ : VarOrder n, ∃ B : ROABP R n w, B.order = σ ∧ B.toMvPoly = f

/-- Reorder the layers of an `ROABP R n w` to a target variable ordering `σ : VarOrder n`. -/
def reorderROABP {R : Type} {n w : Nat} (B : ROABP R n w) (σ : VarOrder n) : ROABP R n w where
  order := σ
  init := B.init
  layers := fun k => B.layers (B.order.varToPos (σ.posToVar k))
  final := B.final

/-- `reorderROABP` preserves width. -/
@[simp] theorem reorderROABP_width {R : Type} {n w : Nat} (B : ROABP R n w) (σ : VarOrder n) :
    (reorderROABP B σ).width = B.width := rfl

/-- `reorderROABP` preserves `IsCommutativeROABP`. -/
theorem reorderROABP_isCommutative {R : Type} [AddCommMonoid R] [Mul R] {n w : Nat}
    {B : ROABP R n w} (hcomm : IsCommutativeROABP B) (σ : VarOrder n) :
    IsCommutativeROABP (reorderROABP B σ) :=
  fun _ _ A₁ A₂ h₁ h₂ => hcomm _ _ A₁ A₂ h₁ h₂

/-- `reorderROABP` preserves `IsDiagonalROABP`. -/
theorem reorderROABP_isDiagonal {R : Type} [Zero R] {n w : Nat}
    {B : ROABP R n w} (hdiag : IsDiagonalROABP B) (σ : VarOrder n) :
    IsDiagonalROABP (reorderROABP B σ) :=
  fun _ A hA => hdiag _ A hA

private theorem matrix_map_mul_ringHom {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (A B : Matrix (Fin w) (Fin w) R) :
    (A * B).map ι = A.map ι * B.map ι := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- If every coefficient matrix in `ms₁` commutes with every coefficient matrix in `ms₂`, then
their Horner evaluations `evalMatPoly` commute over any `R`-algebra `S`. -/
theorem evalMatPoly_comm_of_pairwise {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s₁ s₂ : S) :
    ∀ (ms₁ ms₂ : MatPoly R w),
      (∀ A ∈ ms₁, ∀ B ∈ ms₂, A * B = B * A) →
      evalMatPoly ι s₁ ms₁ * evalMatPoly ι s₂ ms₂ = evalMatPoly ι s₂ ms₂ * evalMatPoly ι s₁ ms₁
  | [], _, _ => by simp [evalMatPoly]
  | A :: ms₁, ms₂, hcomm => by
      have htail := evalMatPoly_comm_of_pairwise ι s₁ s₂ ms₁ ms₂
        (fun X hX Y hY => hcomm X (List.mem_cons_of_mem A hX) Y hY)
      have hhead : ∀ ms : MatPoly R w, (∀ B ∈ ms, A * B = B * A) →
          A.map ι * evalMatPoly ι s₂ ms = evalMatPoly ι s₂ ms * A.map ι := by
        intro ms hms
        induction ms with
        | nil => simp [evalMatPoly]
        | cons B bs ih =>
            have hAB : A.map ι * B.map ι = B.map ι * A.map ι := by
              rw [← matrix_map_mul_ringHom, ← matrix_map_mul_ringHom, hms B List.mem_cons_self]
            have ih' := ih (fun Y hY => hms Y (List.mem_cons_of_mem B hY))
            simp only [evalMatPoly, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
              Matrix.smul_mul, hAB, ih']
      have hA := hhead ms₂ (fun B hB => hcomm A List.mem_cons_self B hB)
      simp only [evalMatPoly, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hA, htail]

/-- Matrix list products are invariant under list permutation whenever all matrices in the list
commute pairwise. -/
theorem prodMatList_perm_of_comm {S : Type} [CommRing S] {w : Nat} :
    ∀ {l₁ l₂ : List (Matrix (Fin w) (Fin w) S)}, l₁.Perm l₂ →
      (∀ M ∈ l₁, ∀ N ∈ l₁, M * N = N * M) →
      prodMatList l₁ = prodMatList l₂
  | _, _, .nil, _ => rfl
  | a :: l₁, _ :: l₂, .cons _ hp, hc => by
      simp only [prodMatList]
      congr 1
      exact prodMatList_perm_of_comm hp
        (fun M hM N hN => hc M (List.mem_cons_of_mem a hM) N (List.mem_cons_of_mem a hN))
  | a :: b :: l, _ :: _ :: _, .swap _ _ _, hc => by
      simp only [prodMatList, ← Matrix.mul_assoc]
      have hba : b * a = a * b :=
        hc b (List.mem_cons_of_mem a List.mem_cons_self) a List.mem_cons_self
      rw [hba]
  | _, _, .trans h₁₂ h₂₃, hc => by
      have hc₂ : ∀ M ∈ _, ∀ N ∈ _, M * N = N * M := fun M hM N hN =>
        hc M (h₁₂.mem_iff.mpr hM) N (h₁₂.mem_iff.mpr hN)
      exact (prodMatList_perm_of_comm h₁₂ hc).trans (prodMatList_perm_of_comm h₂₃ hc₂)

/-- Reordering the layers of a commutative `ROABP` preserves `evalHom` identically. -/
theorem reorderROABP_evalHom_eq {R S : Type} [CommRing R] [CommRing S] {n w : Nat}
    {B : ROABP R n w} (hcomm : IsCommutativeROABP B) (σ : VarOrder n)
    (ι : R →+* S) (x : Fin n → S) :
    (reorderROABP B σ).evalHom ι x = B.evalHom ι x := by
  unfold ROABP.evalHom ROABP.evalLayerList
  let layerMat : Fin n → Matrix (Fin w) (Fin w) S :=
    fun v => evalMatPoly ι (x v) (B.layers (B.order.varToPos v))
  let l₁ : List (Matrix (Fin w) (Fin w) S) :=
    (List.finRange n).map fun k =>
      evalMatPoly ι (x ((reorderROABP B σ).order.posToVar k)) ((reorderROABP B σ).layers k)
  let l₂ : List (Matrix (Fin w) (Fin w) S) :=
    (List.finRange n).map fun k => evalMatPoly ι (x (B.order.posToVar k)) (B.layers k)
  have hl₁ : l₁ = (List.finRange n).map (fun k => layerMat (σ.posToVar k)) := by
    apply List.map_congr_left
    intro k _
    rfl
  have hl₂ : l₂ = (List.finRange n).map (fun k => layerMat (B.order.posToVar k)) := by
    apply List.map_congr_left
    intro k _
    simp only [layerMat, B.order.left_inv]
  have hperm_idx :
      ((List.finRange n).map σ.posToVar).Perm ((List.finRange n).map B.order.posToVar) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
    · exact (List.nodup_finRange n).map σ.posToVar_injective
    · exact (List.nodup_finRange n).map B.order.posToVar_injective
    · intro v
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun _ => ⟨B.order.varToPos v, B.order.right_inv v⟩,
        fun _ => ⟨σ.varToPos v, σ.right_inv v⟩⟩
  have hperm : l₁.Perm l₂ := by
    rw [hl₁, hl₂]
    change ((List.finRange n).map (layerMat ∘ σ.posToVar)).Perm
      ((List.finRange n).map (layerMat ∘ B.order.posToVar))
    rw [← List.map_map, ← List.map_map]
    exact hperm_idx.map layerMat
  have hc : ∀ M ∈ l₁, ∀ N ∈ l₁, M * N = N * M := by
    intro M hM N hN
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hM
    obtain ⟨k₂, _, rfl⟩ := List.mem_map.mp hN
    exact evalMatPoly_comm_of_pairwise ι _ _ _ _ fun A hA C hC => hcomm _ _ A C hA hC
  have hprod : prodMatList l₁ = prodMatList l₂ := prodMatList_perm_of_comm hperm hc
  dsimp only [l₁, l₂] at hprod
  rw [hprod]
  rfl

/-- Reordering the layers of a commutative `ROABP` preserves `toMvPoly` identically. -/
theorem reorderROABP_toMvPoly_eq {R : Type} [CommRing R] {n w : Nat}
    {B : ROABP R n w} (hcomm : IsCommutativeROABP B) (σ : VarOrder n) :
    (reorderROABP B σ).toMvPoly = B.toMvPoly :=
  reorderROABP_evalHom_eq hcomm σ MvPolynomial.C MvPolynomial.X

/-- Every diagonal `ROABP` implies a commutative `ROABP` of the same width. -/
theorem HasDiagROABPWidth.asCommROABPWidth {R : Type} [CommRing R] {n w : Nat}
    {f : MvPolynomial (Fin n) R} (h : HasDiagROABPWidth R f w) :
    HasCommROABPWidth R f w :=
  let ⟨B, hdiag, hB⟩ := h
  ⟨B, hdiag.isCommutative, hB⟩

/-- Every commutative `ROABP` computes `f` in **every** variable ordering (`commRO → ARO`). -/
theorem HasCommROABPWidth.toAnyOrder {R : Type} [CommRing R] {n w : Nat}
    {f : MvPolynomial (Fin n) R} (h : HasCommROABPWidth R f w) :
    HasAnyOrderROABPWidth R f w := by
  intro σ
  obtain ⟨B, hcomm, hB⟩ := h
  exact ⟨reorderROABP B σ, rfl, (reorderROABP_toMvPoly_eq hcomm σ).trans hB⟩

/-- For any commutative `ROABP F n w` agreeing with `P` on `{0, 1}^n`, the Nisan evaluation matrix
at **every** variable ordering `σ` and **every** cut `t` has rank at most `B.width`. -/
theorem commRO_evalMatrix_rank_le {F : Type} [Field F] {n w : Nat}
    {B : ROABP F n w} (hcomm : IsCommutativeROABP B) (σ : VarOrder n) (t : Nat)
    {P : MvPolynomial (Fin n) F}
    (hagree : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) P = MvPolynomial.eval (boolVec a) B.toMvPoly) :
    (evalMatrix σ (t := t) P).rank ≤ B.width := by
  have hagree' : ∀ a : Fin n → Bool,
      MvPolynomial.eval (boolVec a) P = MvPolynomial.eval (boolVec a) (reorderROABP B σ).toMvPoly := by
    intro a
    rw [reorderROABP_toMvPoly_eq hcomm σ]
    exact hagree a
  exact nisan_roabp_width_ge_evalMatrix_rank (reorderROABP B σ) t hagree'

/-- Every commutative `ROABP` (in any order) computing `pairEqPoly m F` over `[Field F]`
must have width and size at least `2 ^ m`. -/
theorem pairEqPoly_commRO_width_ge {F : Type} [Field F] {m w : Nat}
    (B : ROABP F (2 * m) w) (hcomm : IsCommutativeROABP B)
    (hB : B.toMvPoly = pairEqPoly m F) :
    2 ^ m ≤ B.width ∧ 2 ^ m ≤ B.size := by
  have hrank := commRO_evalMatrix_rank_le hcomm (VarOrder.id (2 * m)) m fun a => by
    rw [hB]
  rw [evalMatrix_pairEqPoly_rank_eq] at hrank
  exact ⟨hrank, le_trans hrank B.width_le_size.2⟩

end CommROABPHierarchy

/-! ## Section 2: `pdSpaceAll` ↔ `iterPDeriv`, `diffAct` Symmetry, & Apolarity Bridges -/

section DerivativeSpacesAndApolarity

private theorem pderiv_iter_comm {n : Nat} {F : Type} [CommSemiring F] (i j : Fin n) :
    ∀ (k : Nat) (f : MvPolynomial (Fin n) F),
      MvPolynomial.pderiv i ((MvPolynomial.pderiv j)^[k] f) =
        (MvPolynomial.pderiv j)^[k] (MvPolynomial.pderiv i f)
  | 0, _ => rfl
  | k + 1, f => by
      simp only [Function.iterate_succ_apply']
      rw [pderiv_comm, pderiv_iter_comm i j k]

/-- Unfolding one coordinate of `iterPDeriv` by incrementing exponent `e i` by `1`. -/
theorem iterPDeriv_add_single {n : Nat} {F : Type} [CommSemiring F]
    (e : Fin n → Nat) (i : Fin n) (f : MvPolynomial (Fin n) F) :
    iterPDeriv (fun j => if j = i then e i + 1 else e j) f =
      MvPolynomial.pderiv i (iterPDeriv e f) := by
  have hcomm_tl : ∀ (a : Fin n) (l' : List (Fin n)) (R : MvPolynomial (Fin n) F),
      a ∉ l' →
      l'.foldl (fun S j => (MvPolynomial.pderiv j)^[e j] S) (MvPolynomial.pderiv a R) =
        MvPolynomial.pderiv a (l'.foldl (fun S j => (MvPolynomial.pderiv j)^[e j] S) R) := by
    intro a l'
    induction l' with
    | nil => intro _ _; rfl
    | cons b bs ihb =>
        intro R hb
        have ha_bs : a ∉ bs := fun h => hb (List.mem_cons_of_mem b h)
        simp only [List.foldl_cons]
        rw [← pderiv_iter_comm a b (e b) R, ihb _ ha_bs]
  have hfold : ∀ (l : List (Fin n)) (hl : l.Nodup) (Q : MvPolynomial (Fin n) F),
      l.foldl (fun R j => (MvPolynomial.pderiv j)^[if j = i then e i + 1 else e j] R) Q =
        if i ∈ l then
          MvPolynomial.pderiv i (l.foldl (fun R j => (MvPolynomial.pderiv j)^[e j] R) Q)
        else l.foldl (fun R j => (MvPolynomial.pderiv j)^[e j] R) Q := by
    intro l hl Q
    induction l generalizing Q with
    | nil => simp
    | cons a tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hai : a = i
        · subst hai
          have ha_not : a ∉ tl := hl.1
          simp only [↓reduceIte, true_or]
          have hstep : (MvPolynomial.pderiv a)^[e a + 1] Q =
              MvPolynomial.pderiv a ((MvPolynomial.pderiv a)^[e a] Q) := by
            simp [Function.iterate_succ_apply']
          rw [hstep]
          have ih1 := ih hl.2 (MvPolynomial.pderiv a ((MvPolynomial.pderiv a)^[e a] Q))
          simp only [ha_not, ↓reduceIte] at ih1
          rw [ih1]
          exact hcomm_tl a tl ((MvPolynomial.pderiv a)^[e a] Q) hl.1
        · have hne : i ≠ a := Ne.symm hai
          simp only [hai, hne, ↓reduceIte, false_or]
          exact ih hl.2 ((MvPolynomial.pderiv a)^[e a] Q)
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  have hmain := hfold (List.finRange n) (List.nodup_finRange n) f
  simp only [hmem, ↓reduceIte] at hmain
  exact hmain

/-- `iterPDeriv` of the zero exponent tuple is the identity. -/
@[simp] theorem iterPDeriv_zero {n : Nat} {F : Type} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) :
    iterPDeriv (fun _ : Fin n => 0) f = f := by
  unfold iterPDeriv
  have hgen : ∀ (l : List (Fin n)) (Q : MvPolynomial (Fin n) F),
      l.foldl (fun R (i : Fin n) => (MvPolynomial.pderiv i)^[0] R) Q = Q := by
    intro l Q
    induction l generalizing Q with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.foldl_cons, Function.iterate_zero, id_eq]
        exact ih Q
  exact hgen (List.finRange n) f

/-- Every `tuplePDeriv w f` coincides with `iterPDeriv` at the variable-count tuple of `w`. -/
theorem tuplePDeriv_eq_iterPDeriv {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → (f : MvPolynomial (Fin n) F) →
      tuplePDeriv w f = iterPDeriv (fun i => (Finset.univ.filter fun j : Fin k => w j = i).card) f
  | 0, w, f => by simp [tuplePDeriv_zero]
  | k + 1, w, f => by
      rw [tuplePDeriv_succ, tuplePDeriv_eq_iterPDeriv (fun j => w j.succ) f, ← iterPDeriv_add_single]
      congr 1
      funext i
      simp_rw [Finset.card_filter, Fin.sum_univ_succ]
      by_cases h0 : i = w 0
      · subst h0
        simp only [ite_true]
        exact Nat.add_comm _ 1
      · have h0' : w 0 ≠ i := Ne.symm h0
        simp only [h0, h0', ite_false, zero_add]

/-- Every `iterPDeriv e f` belongs to `pdSpaceAll F f`. -/
theorem iterPDeriv_mem_pdSpaceAll {F : Type} [Field F] {n : Nat}
    (e : Fin n → Nat) (f : MvPolynomial (Fin n) F) :
    iterPDeriv e f ∈ pdSpaceAll F f := by
  have hgen : ∀ (l : List (Fin n)) (Q : MvPolynomial (Fin n) F),
      Q ∈ pdSpaceAll F f → l.foldl (fun R j => (MvPolynomial.pderiv j)^[e j] R) Q ∈ pdSpaceAll F f := by
    intro l
    induction l with
    | nil => intro Q hQ; exact hQ
    | cons a tl ih =>
        intro Q hQ
        rw [List.foldl_cons]
        refine ih _ ?_
        have hiter : ∀ (m : Nat) (R : MvPolynomial (Fin n) F),
            R ∈ pdSpaceAll F f → (MvPolynomial.pderiv a)^[m] R ∈ pdSpaceAll F f := by
          intro m
          induction m with
          | zero => intro R hR; exact hR
          | succ m ihm =>
              intro R hR
              rw [Function.iterate_succ_apply']
              exact pderiv_mem_pdSpaceAll a (ihm R hR)
        exact hiter (e a) Q hQ
  exact hgen (List.finRange n) f (self_mem_pdSpaceAll f)

/-- **Partial-Derivative Span Equivalence (Definition 1.5):**
`pdSpaceAll F f` equals `Submodule.span F (Set.range fun e : Fin n → Nat => iterPDeriv e f)`. -/
theorem pdSpaceAll_eq_span_iterPDeriv (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    pdSpaceAll F f = Submodule.span F (Set.range fun e : Fin n → Nat => iterPDeriv e f) := by
  apply le_antisymm
  · refine iSup_le fun k => Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    rw [tuplePDeriv_eq_iterPDeriv]
    exact Submodule.subset_span ⟨_, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    exact iterPDeriv_mem_pdSpaceAll e f

/-- `monomialDiffAct (expToFinsupp e) f` equals `iterPDeriv e f` over every `[CommSemiring F]`. -/
theorem monomialDiffAct_expToFinsupp_eq_iterPDeriv {n : Nat} {F : Type} [CommSemiring F]
    (e : Fin n → Nat) (f : MvPolynomial (Fin n) F) :
    monomialDiffAct (expToFinsupp e) f = iterPDeriv e f := by
  have hstep : ∀ (a : Fin n) (m : Nat) (Q : MvPolynomial (Fin n) F),
      monomialDiffAct (Finsupp.single a m) Q = (MvPolynomial.pderiv a)^[m] Q := by
    intro a m Q
    induction m generalizing Q with
    | zero =>
        ext γ
        rw [coeff_monomialDiffAct]
        simp
    | succ m ih =>
        rw [Function.iterate_succ_apply', ← ih]
        ext γ
        rw [coeff_monomialDiffAct, MvPolynomial.coeff_pderiv, coeff_monomialDiffAct]
        have hadd : γ + Finsupp.single a (1 : Nat) + Finsupp.single a m =
            γ + Finsupp.single a (m + 1) := by
          rw [add_assoc, ← Finsupp.single_add, Nat.add_comm 1 m]
        rw [hadd]
        have hp1 : (∏ i : Fin n, ((γ + Finsupp.single a (1 : Nat)) i + Finsupp.single a m i).descFactorial
            (Finsupp.single a m i)) = ((γ a + 1 + m).descFactorial m) := by
          rw [Finset.prod_eq_single a]
          · simp
          · intro j _ hja; simp [hja]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hp2 : (∏ i : Fin n, (γ i + Finsupp.single a (m + 1) i).descFactorial
            (Finsupp.single a (m + 1) i)) = ((γ a + (m + 1)).descFactorial (m + 1)) := by
          rw [Finset.prod_eq_single a]
          · simp
          · intro j _ hja; simp [hja]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hp1, hp2, mul_right_comm _ (Q.coeff (γ + Finsupp.single a (m + 1)))]
        congr 1
        have hnat : (γ a + (m + 1)).descFactorial (m + 1) =
            (γ a + 1 + m).descFactorial m * (γ a + 1) := by
          rw [Nat.descFactorial_succ]
          have hsub : γ a + (m + 1) - m = γ a + 1 := by omega
          have hsum : γ a + (m + 1) = γ a + 1 + m := by omega
          rw [hsub, hsum, Nat.mul_comm]
        have hcast := congrArg (Nat.cast : Nat → F) hnat
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  have hfold : ∀ (l : List (Fin n)) (hl : l.Nodup) (Q : MvPolynomial (Fin n) F),
      l.foldl (fun R i => (MvPolynomial.pderiv i)^[e i] R) Q =
        monomialDiffAct (∑ i ∈ l.toFinset, Finsupp.single i (e i)) Q := by
    intro l hl Q
    induction l generalizing Q with
    | nil =>
        ext γ
        simp [coeff_monomialDiffAct]
    | cons a tl ih =>
        rw [List.nodup_cons] at hl
        have ha_fin : a ∉ tl.toFinset := by simpa using hl.1
        rw [List.foldl_cons, ih hl.2, ← hstep a (e a) Q, monomialDiffAct_comp,
          List.toFinset_cons, Finset.sum_insert ha_fin, add_comm]
  have heq : expToFinsupp e = ∑ i ∈ (List.finRange n).toFinset, Finsupp.single i (e i) := by
    ext i
    have hto : (List.finRange n).toFinset = Finset.univ := by ext j; simp
    rw [hto, expToFinsupp_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [iterPDeriv, hfold (List.finRange n) (List.nodup_finRange n) f, ← heq]

/-- **Observation 2.13 (`diffAct_eval_zero_symm`):**
`D_f(g)(0) = ∑_μ coeff_μ(f) · μ! · coeff_μ(g) = D_g(f)(0)` over every `[CommSemiring R]`. -/
theorem diffAct_eval_zero_symm {n : Nat} {R : Type} [CommSemiring R]
    (f g : MvPolynomial (Fin n) R) :
    MvPolynomial.eval 0 (diffAct f g) = MvPolynomial.eval 0 (diffAct g f) := by
  classical
  have hformula : ∀ (p q : MvPolynomial (Fin n) R),
      MvPolynomial.eval 0 (diffAct p q) =
        ∑ μ ∈ p.support ∩ q.support,
          p.coeff μ * (((∏ i : Fin n, (μ i).factorial : ℕ) : R)) * q.coeff μ := by
    intro p q
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_diffAct]
    have hsub : p.support ∩ q.support ⊆ p.support := Finset.inter_subset_left
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp [zero_add, Nat.descFactorial_self]
    · intro μ hμ hpq
      have hnot : μ ∉ q.support := fun hq => hpq (Finset.mem_inter.mpr ⟨hμ, hq⟩)
      have h0 : q.coeff (0 + μ) = 0 := by
        simpa using MvPolynomial.notMem_support_iff.mp hnot
      rw [h0, mul_zero]
  rw [hformula f g, hformula g f, Finset.inter_comm]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- A submodule `Δ` of `MvPolynomial (Fin n) F` is closed under partial differentiation
(`Definition 2.12`) when `g ∈ Δ → ∀ i, pderiv i g ∈ Δ`. -/
def IsClosedDiffSpace {F : Type} [Field F] {n : Nat}
    (Δ : Submodule F (MvPolynomial (Fin n) F)) : Prop :=
  ∀ g ∈ Δ, ∀ i : Fin n, MvPolynomial.pderiv i g ∈ Δ

/-- `pdSpaceAll F f` is always a closed space of derivative operators (`Definition 2.12`). -/
theorem pdSpaceAll_isClosedDiffSpace (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    IsClosedDiffSpace (pdSpaceAll F f) :=
  fun _ hg i => pderiv_mem_pdSpaceAll i hg

/-- Any closed differential space `Δ` is invariant under `diffAct c` for every operator `c`. -/
theorem diffAct_mem_of_isClosedDiffSpace {F : Type} [Field F] {n : Nat}
    {Δ : Submodule F (MvPolynomial (Fin n) F)} (hclosed : IsClosedDiffSpace Δ)
    (c : MvPolynomial (Fin n) F) : ∀ {g : MvPolynomial (Fin n) F}, g ∈ Δ → diffAct c g ∈ Δ := by
  induction c using MvPolynomial.induction_on with
  | C a =>
      intro g hg
      have hC : diffAct (MvPolynomial.C a) g = diffAct (MvPolynomial.C a * 1) g := by
        rw [mul_one]
      rw [hC, diffAct_C_mul_left, diffAct_one, ← MvPolynomial.smul_eq_C_mul]
      exact Δ.smul_mem a hg
  | add p q hp hq =>
      intro g hg
      rw [diffAct_add_left]
      exact Δ.add_mem (hp hg) (hq hg)
  | mul_X p i hp =>
      intro g hg
      rw [diffAct_mul, diffAct_X]
      exact hp (hclosed g hg i)

/-- Annihilating ideal at `0` (`I₀(Δ)`, Definition 2.16) of a closed derivative operator space `Δ`. -/
noncomputable def idealOfDiffSpace {F : Type} [Field F] {n : Nat}
    (Δ : Submodule F (MvPolynomial (Fin n) F)) (hclosed : IsClosedDiffSpace Δ) :
    Ideal (MvPolynomial (Fin n) F) where
  carrier := {h | ∀ g ∈ Δ, MvPolynomial.eval 0 (diffAct g h) = 0}
  add_mem' {a b} ha hb g hg := by
    rw [diffAct_add_right, map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := by simp
  smul_mem' c h hh g hg := by
    change MvPolynomial.eval 0 (diffAct g (c * h)) = 0
    rw [diffAct_eval_zero_symm, mul_comm c h, diffAct_mul, diffAct_eval_zero_symm]
    exact hh (diffAct c g) (diffAct_mem_of_isClosedDiffSpace hclosed c hg)

private theorem factorial_ne_zero_of_le {F : Type} [Field F] {k d : Nat}
    (hkd : k ≤ d) (hd : (d.factorial : F) ≠ 0) : (k.factorial : F) ≠ 0 := by
  intro hk0
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hkd
  have hcast : (d.factorial : F) = (k.factorial : F) * (m : F) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) hm
  rw [hk0, zero_mul] at hcast
  exact hd hcast

/-- **Lemma 3.3 (`apolarIdeal_eq_idealOfDiffSpace`):**
Whenever `∀ i, f.degreeOf i ≤ d i` and `∀ i, ((d i).factorial : F) ≠ 0`, the annihilating ideal
`I₀(pdSpaceAll F f)` coincides identically with `apolarIdeal f`. -/
theorem apolarIdeal_eq_idealOfDiffSpace {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat)
    (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d i)
    (hfac : ∀ i : Fin n, ((d i).factorial : F) ≠ 0) :
    idealOfDiffSpace (pdSpaceAll F f) (pdSpaceAll_isClosedDiffSpace F f) = apolarIdeal f := by
  ext h
  constructor
  · intro hh
    change diffAct h f = 0
    ext γ
    have hzero : (0 : MvPolynomial (Fin n) F).coeff γ = 0 := by simp
    rw [hzero]
    by_cases hbound : ∀ i : Fin n, γ i ≤ f.degreeOf i
    · have hmem : diffAct (MvPolynomial.monomial γ (1 : F)) f ∈ pdSpaceAll F f := by
        rw [diffAct_monomial, map_one, one_mul]
        have hγ : γ = expToFinsupp (fun i => γ i) := by
          ext i; simp [expToFinsupp_apply]
        rw [hγ, monomialDiffAct_expToFinsupp_eq_iterPDeriv]
        exact iterPDeriv_mem_pdSpaceAll _ f
      have hev := hh _ hmem
      have hlhs : MvPolynomial.eval 0 (diffAct (diffAct (MvPolynomial.monomial γ (1 : F)) f) h) =
          (((∏ i : Fin n, (γ i).factorial : ℕ) : F)) * (diffAct h f).coeff γ := by
        rw [diffAct_eval_zero_symm, ← diffAct_mul, mul_comm h, diffAct_mul, diffAct_monomial,
          map_one, one_mul, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
          coeff_monomialDiffAct]
        simp [Nat.descFactorial_self]
      rw [hlhs] at hev
      have hprod_ne : (((∏ i : Fin n, (γ i).factorial : ℕ) : F)) ≠ 0 := by
        rw [Nat.cast_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ =>
          factorial_ne_zero_of_le (le_trans (hbound i) (hdeg i)) (hfac i)
      exact (mul_eq_zero.mp hev).resolve_left hprod_ne
    · push Not at hbound
      obtain ⟨i, hi⟩ := hbound
      rw [coeff_diffAct]
      refine Finset.sum_eq_zero fun β _ => ?_
      have h0 : f.coeff (γ + β) = 0 := by
        by_contra hne
        have hle := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)
        simp only [Finsupp.add_apply] at hle
        omega
      rw [h0, mul_zero]
  · intro hh g hg
    change diffAct h f = 0 at hh
    have hmem : g ∈ Submodule.span F (Set.range fun e : Fin n → Nat => iterPDeriv e f) := by
      rwa [← pdSpaceAll_eq_span_iterPDeriv]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨e, rfl⟩
      dsimp only
      rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv, diffAct_eval_zero_symm,
        show monomialDiffAct (expToFinsupp e) f = diffAct (MvPolynomial.monomial (expToFinsupp e) 1) f by
          simp [diffAct_monomial],
        ← diffAct_mul, mul_comm h, diffAct_mul, hh, diffAct_zero_right, map_zero]
    · simp
    · intro x y _ _ hx hy
      rw [diffAct_add_left, map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [MvPolynomial.smul_eq_C_mul, diffAct_C_mul_left, map_mul, hx, mul_zero]

private theorem X_pow_eq_monomial {S : Type} [CommSemiring S] {n : Nat} (j : Fin n) (k : Nat) :
    (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ k =
      MvPolynomial.monomial (Finsupp.single j k) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
  ext a; by_cases ha : a = j <;> simp [ha]

private theorem sum_single_fin {n : Nat} (ν : Fin n →₀ Nat) :
    (∑ j : Fin n, Finsupp.single j (ν j)) = ν := by
  ext a
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [hja]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem prod_monomial_finset {R : Type} [CommSemiring R] {n : Nat} {ι : Type*}
    (s : Finset ι) (e : ι → (Fin n →₀ Nat)) (c : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (c i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        Finset.sum_insert ha, Finset.prod_insert ha]

/-- Truncated Taylor template polynomial (`(3.4)` in `BT24`):
`G(x, t) = ∏ i, ∑ k ≤ d i, (1 / k!) x_i^k t_i^k` in `MvPolynomial (Fin n) (MvPolynomial (Fin n) F)`. -/
noncomputable def taylorTemplate (F : Type) [Field F] {n : Nat} (d : Fin n → Nat) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) F) :=
  ∏ i : Fin n, ∑ k ∈ Finset.range (d i + 1),
    MvPolynomial.C (((k.factorial : F)⁻¹) • (MvPolynomial.X i ^ k)) * (MvPolynomial.X i) ^ k

private theorem taylorTemplate_coeff {F : Type} [Field F] {n : Nat} (d : Fin n → Nat)
    (μ : Fin n →₀ Nat) :
    (taylorTemplate F d).coeff μ =
      if ∀ i : Fin n, μ i ≤ d i then
        ∏ i : Fin n, (((μ i).factorial : F)⁻¹) • (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i)
      else 0 := by
  classical
  let τ : Type := (i : Fin n) → Fin (d i + 1)
  have hsum : taylorTemplate F d = ∑ e : τ,
      MvPolynomial.monomial (expToFinsupp (fun i => (e i).val))
        (∏ i : Fin n, ((((e i).val.factorial : F)⁻¹) •
          (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ ((e i).val))) := by
    unfold taylorTemplate
    have hfin : ∀ i : Fin n,
        (∑ k ∈ Finset.range (d i + 1),
          MvPolynomial.C (((k.factorial : F)⁻¹) • (MvPolynomial.X i ^ k)) *
            (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)) ^ k) =
        ∑ k : Fin (d i + 1),
          MvPolynomial.C (((k.val.factorial : F)⁻¹) • (MvPolynomial.X i ^ k.val)) *
            (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)) ^ k.val := fun i =>
      (Fin.sum_univ_eq_sum_range _ (d i + 1)).symm
    simp_rw [hfin]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hprod : (∏ i : Fin n, MvPolynomial.C ((((e i).val.factorial : F)⁻¹) •
          (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ ((e i).val)) *
          (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)) ^ ((e i).val)) =
        (∏ i : Fin n, MvPolynomial.C ((((e i).val.factorial : F)⁻¹) •
          (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ ((e i).val))) *
        (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)) ^ ((e i).val)) :=
      Finset.prod_mul_distrib
    rw [hprod, ← map_prod]
    have hmono : (∏ i : Fin n,
          (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) F)) ^ ((e i).val)) =
        MvPolynomial.monomial (expToFinsupp (fun i => (e i).val)) 1 := by
      simp_rw [X_pow_eq_monomial, prod_monomial_finset, Finset.prod_const_one]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : MvPolynomial (Fin n) F))
      exact sum_single_fin (expToFinsupp (fun i => (e i).val))
    rw [hmono, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsum, MvPolynomial.coeff_sum]
  split_ifs with hbound
  · let e0 : τ := fun i => ⟨μ i, Nat.lt_succ_of_le (hbound i)⟩
    rw [Finset.sum_eq_single e0]
    · have hexp : expToFinsupp (fun i => (e0 i).val) = μ := by
        ext i; simp [e0, expToFinsupp_apply]
      rw [hexp, MvPolynomial.coeff_monomial]
      split_ifs <;> first | rfl | contradiction
    · intro e _ he
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso; apply he; funext i
        have hi := DFunLike.congr_fun heq i
        apply Fin.ext
        simpa [e0, expToFinsupp_apply] using hi
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ e0) hnot
  · refine Finset.sum_eq_zero fun e _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; apply hbound; intro i
      have hi := DFunLike.congr_fun heq i
      simp only [expToFinsupp_apply] at hi
      have hle : (e i).val ≤ d i := Nat.lt_succ_iff.mp (e i).isLt
      omega
    · rfl

/-- **Observation 3.5 (`eval_zero_diffAct_taylorTemplate`):**
Whenever `∀ i, f.degreeOf i ≤ d i` and `∀ i, ((d i).factorial : F) ≠ 0`, applying `f(∂_t)` to
`taylorTemplate F d` and evaluating `t = 0` recovers `f(x)` identically. -/
theorem eval_zero_diffAct_taylorTemplate {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat)
    (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d i)
    (hfac : ∀ i : Fin n, ((d i).factorial : F) ≠ 0) :
    MvPolynomial.eval 0
      (diffAct (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) f)
        (taylorTemplate F d)) = f := by
  classical
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, coeff_diffAct]
  conv_rhs => rw [MvPolynomial.as_sum f]
  have hsub : (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) f).support ⊆ f.support := by
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hμ
    exact MvPolynomial.mem_support_iff.mpr fun h0 => hμ (by simp [h0])
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμf : μ ∈ f.support := hsub hμ
    have hbound : ∀ i : Fin n, μ i ≤ d i := fun i =>
      le_trans (MvPolynomial.monomial_le_degreeOf i hμf) (hdeg i)
    have hite :
        (if ∀ i : Fin n, μ i ≤ d i then
          ∏ i : Fin n, (((μ i).factorial : F)⁻¹) • (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i)
        else 0) =
          ∏ i : Fin n, (((μ i).factorial : F)⁻¹) • (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i) := by
      split_ifs
      rfl
    rw [MvPolynomial.coeff_map, zero_add, taylorTemplate_coeff d μ, hite]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have hprod_mul :
        (((∏ i : Fin n, (0 + μ i).descFactorial (μ i) : ℕ) : MvPolynomial (Fin n) F)) *
          (∏ i : Fin n, (((μ i).factorial : F)⁻¹) •
            (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i)) =
        ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i) := by
      have hdesc : (∏ i : Fin n, (0 + μ i).descFactorial (μ i)) =
          ∏ i : Fin n, (μ i).factorial :=
        Finset.prod_congr rfl fun i _ => by simp [Nat.descFactorial_self]
      rw [hdesc, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : ((μ i).factorial : F) ≠ 0 := factorial_ne_zero_of_le (hbound i) (hfac i)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
        ← map_natCast (MvPolynomial.C : F →+* MvPolynomial (Fin n) F), ← map_mul,
        mul_inv_cancel₀ hne, map_one, one_mul]
    rw [mul_assoc, hprod_mul]
    have hmon : MvPolynomial.monomial μ (f.coeff μ) =
        MvPolynomial.C (f.coeff μ) * ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (μ i) := by
      simp_rw [X_pow_eq_monomial, prod_monomial_finset, Finset.prod_const_one, sum_single_fin,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon]
  · intro μ _ hnot
    have h0 : (MvPolynomial.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) f).coeff μ = 0 :=
      MvPolynomial.notMem_support_iff.mp hnot
    rw [MvPolynomial.coeff_map, MvPolynomial.C_eq_zero] at h0
    simp [h0]

end DerivativeSpacesAndApolarity

/-! ## Section 3: Direct Taylor-Shift Operators & Generalized Theorem 1.6 -/

section DirectTaylorShiftROABP

private theorem evalMatPoly_ofFn {R S : Type} [CommRing R] [CommRing S] {w : Nat}
    (ι : R →+* S) (s : S) :
    ∀ {m : Nat} (A : Fin m → Matrix (Fin w) (Fin w) R),
      evalMatPoly ι s (List.ofFn A) = ∑ k : Fin m, (s ^ k.val) • (A k).map ι
  | 0, _ => by simp [evalMatPoly]
  | m + 1, A => by
      rw [List.ofFn_succ, evalMatPoly, evalMatPoly_ofFn ι s (fun k => A k.succ), Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, pow_succ']

private theorem pderiv_iter_C_mul {S : Type} [CommRing S] {n : Nat}
    (i : Fin n) (c : S) : ∀ (k : Nat) (g : MvPolynomial (Fin n) S),
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.C c * g) =
      MvPolynomial.C c * (MvPolynomial.pderiv i)^[k] g
  | 0, _ => rfl
  | k + 1, g => by
      simp only [Function.iterate_succ_apply']
      rw [pderiv_iter_C_mul i c k g, Derivation.leibniz, MvPolynomial.pderiv_C,
        smul_zero, add_zero, smul_eq_mul]

private theorem pderiv_iter_add {S : Type} [CommRing S] {n : Nat}
    (i : Fin n) : ∀ (k : Nat) (f g : MvPolynomial (Fin n) S),
    (MvPolynomial.pderiv i)^[k] (f + g) =
      (MvPolynomial.pderiv i)^[k] f + (MvPolynomial.pderiv i)^[k] g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [Function.iterate_succ_apply', map_add, pderiv_iter_add i k]

private theorem pderiv_iter_zero {S : Type} [CommRing S] {n : Nat} (i : Fin n) :
    ∀ k : Nat, (MvPolynomial.pderiv i)^[k] (0 : MvPolynomial (Fin n) S) = 0
  | 0 => rfl
  | k + 1 => by simp [Function.iterate_succ_apply', pderiv_iter_zero i k]

private theorem pderiv_iter_sum {S : Type} [CommRing S] {n : Nat} {ι : Type*}
    (i : Fin n) (k : Nat) (s : Finset ι) (g : ι → MvPolynomial (Fin n) S) :
    (MvPolynomial.pderiv i)^[k] (∑ a ∈ s, g a) =
      ∑ a ∈ s, (MvPolynomial.pderiv i)^[k] (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pderiv_iter_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pderiv_iter_add, ih]

private theorem pderiv_X_pow_eq {S : Type} [CommRing S] {n : Nat} (i : Fin n) :
    ∀ m : Nat,
      MvPolynomial.pderiv i ((MvPolynomial.X i : MvPolynomial (Fin n) S) ^ m) =
        (m : S) • (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (m - 1)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, Derivation.leibniz, pderiv_X_pow_eq i m, MvPolynomial.pderiv_X_self]
      cases m with
      | zero => simp
      | succ m =>
          have hcast : ((m + 1 + 1 : Nat) : S) = 1 + ((m + 1 : Nat) : S) := by
            push_cast; ring
          simp only [Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def,
            MvPolynomial.algebraMap_eq, hcast, map_add, map_one]
          rw [pow_succ]
          ring

private theorem pderiv_X_pow_general {S : Type} [CommRing S] {n : Nat} (i j : Fin n) :
    ∀ m : Nat,
      MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin n) S) ^ m) =
        if j = i then (m : S) • (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ (m - 1) else 0
  | 0 => by simp
  | m + 1 => by
      split_ifs with hji
      · subst hji
        exact pderiv_X_pow_eq j (m + 1)
      · rw [pow_succ, Derivation.leibniz, pderiv_X_pow_general i j m]
        simp [hji, MvPolynomial.pderiv_X_of_ne hji]

private theorem pderiv_iter_X_pow {S : Type} [CommRing S] {n : Nat} (i : Fin n) :
    ∀ (m k : Nat),
      (MvPolynomial.pderiv i)^[k] ((MvPolynomial.X i : MvPolynomial (Fin n) S) ^ m) =
        ((m.descFactorial k : ℕ) : S) •
          (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (m - k)
  | m, 0 => by simp
  | m, k + 1 => by
      rw [Function.iterate_succ_apply', pderiv_iter_X_pow i m k, pderiv_smul]
      cases hmk : m - k with
      | zero =>
          have hle : m ≤ k := by omega
          have h0 : m.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have hsub0 : m - (k + 1) = 0 := by omega
          rw [h0, hsub0]
          simp
      | succ t =>
          have hsub : m - (k + 1) = t := by omega
          rw [hsub, pderiv_X_pow_eq, Nat.add_sub_cancel, smul_smul, ← Nat.cast_mul]
          congr 1
          rw [Nat.descFactorial_succ]
          have ht : m - k = t + 1 := hmk
          rw [ht, Nat.mul_comm]

private theorem pderiv_iter_monomial_split {S : Type} [CommRing S] {n : Nat}
    (i : Fin n) (μ : Fin n →₀ Nat) (k : Nat) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)) =
      ((μ i).descFactorial k : S) •
        (MvPolynomial.monomial (μ - Finsupp.single i (min k (μ i))) (1 : S)) := by
  have hsplit : MvPolynomial.monomial μ (1 : S) =
      (MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S)) *
        (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
      one_mul]
    apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hconst : MvPolynomial.pderiv i
      (MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S)) = 0 := by
    ext γ
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have hi := DFunLike.congr_fun h i
      simp at hi
    · simp
  have hmul : ∀ (r : Nat) (Q : MvPolynomial (Fin n) S),
      (MvPolynomial.pderiv i)^[r] (MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S) * Q) =
        MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S) * (MvPolynomial.pderiv i)^[r] Q := by
    intro r Q
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
          hconst, smul_zero, add_zero, smul_eq_mul]
  rw [hsplit, hmul, pderiv_iter_X_pow, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [mul_left_comm, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
    MvPolynomial.monomial_mul_monomial, one_mul]
  congr 1
  apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
  ext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

/-- Polynomial algebra endomorphism `shiftStep i s` substituting `X_i ↦ X_i + C s` and fixing
all `X_j` for `j ≠ i`. -/
noncomputable def shiftStep {S : Type} [CommRing S] {n : Nat} (i : Fin n) (s : S) :
    MvPolynomial (Fin n) S →ₐ[S] MvPolynomial (Fin n) S :=
  MvPolynomial.aeval fun j => if j = i then MvPolynomial.X i + MvPolynomial.C s else MvPolynomial.X j

/-- **Direct Taylor-Shift Operator Identity (`taylor_shift_pderiv_eq_shiftStep`):**
For any `[Field F]`, `R`-algebra `ι : F →+* S`, `g : MvPolynomial (Fin n) S` with `g.degreeOf i ≤ d`,
and `((d.factorial : F)) ≠ 0`, applying `∑_{k ≤ d} (ι (k!⁻¹) * s^k) ∂_i^k` equals `shiftStep i s g`. -/
theorem taylor_shift_pderiv_eq_shiftStep {F S : Type} [Field F] [CommRing S] {n : Nat}
    (ι : F →+* S) (i : Fin n) (s : S) (d : Nat)
    (hfac : ((d.factorial : F)) ≠ 0) (g : MvPolynomial (Fin n) S) (hg : g.degreeOf i ≤ d) :
    ∑ k ∈ Finset.range (d + 1),
      (ι ((k.factorial : F)⁻¹) * s ^ k) • (MvPolynomial.pderiv i)^[k] g = shiftStep i s g := by
  classical
  have hmono : ∀ (μ : Fin n →₀ Nat), μ i ≤ d →
      ∑ k ∈ Finset.range (d + 1),
        (ι ((k.factorial : F)⁻¹) * s ^ k) •
          (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)) =
        shiftStep i s (MvPolynomial.monomial μ (1 : S)) := by
    intro μ hμ
    have hterm : ∀ k ∈ Finset.range (d + 1),
        (ι ((k.factorial : F)⁻¹) * s ^ k) •
          (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)) =
        if k ≤ μ i then
          ((Nat.choose (μ i) k : ℕ) : S) • (s ^ k •
            MvPolynomial.monomial (μ - Finsupp.single i k) (1 : S))
        else 0 := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [pderiv_iter_monomial_split]
      by_cases hkμ : k ≤ μ i
      · simp only [hkμ, ↓reduceIte, min_eq_left hkμ, smul_smul]
        have hk_ne : (k.factorial : F) ≠ 0 := factorial_ne_zero_of_le hkd hfac
        have hnat : Nat.choose (μ i) k * k.factorial = (μ i).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
        have hchF : (((μ i).descFactorial k : ℕ) : F) * (k.factorial : F)⁻¹ =
            (Nat.choose (μ i) k : F) := by
          have hcast : (Nat.choose (μ i) k : F) * (k.factorial : F) =
              ((μ i).descFactorial k : F) := by
            simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) hnat
          rw [← hcast, mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
        have hchS : ι ((k.factorial : F)⁻¹) * (((μ i).descFactorial k : ℕ) : S) =
            ((Nat.choose (μ i) k : ℕ) : S) := by
          have h1 := congrArg ι hchF
          rw [map_mul, map_natCast, map_natCast, mul_comm] at h1
          exact h1
        congr 1
        calc (ι ((k.factorial : F)⁻¹) * s ^ k) * ((μ i).descFactorial k : S)
            = (ι ((k.factorial : F)⁻¹) * ((μ i).descFactorial k : S)) * s ^ k := by ring
          _ = ((Nat.choose (μ i) k : ℕ) : S) * s ^ k := by rw [hchS]
      · simp only [hkμ, ↓reduceIte]
        have h0 : (μ i).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range (d + 1)).filter (· ≤ μ i) = Finset.range (μ i + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    have hbase : MvPolynomial.monomial μ (1 : S) =
        MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S) *
          (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
        one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hrhs1 : shiftStep i s (MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S)) =
        MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S) := by
      unfold shiftStep
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      have hprod1 : (∏ j ∈ (μ - Finsupp.single i (μ i)).support,
          (if j = i then MvPolynomial.X i + MvPolynomial.C s else MvPolynomial.X j) ^
            ((μ - Finsupp.single i (μ i)) j)) =
          ∏ j ∈ (μ - Finsupp.single i (μ i)).support,
            (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ ((μ - Finsupp.single i (μ i)) j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := by
          intro heq; subst heq
          have h0 : (μ - Finsupp.single j (μ j)) j = 0 := by simp
          exact (Finsupp.mem_support_iff.mp hj) h0
        simp [hji]
      rw [hprod1]
      have hsub_supp : (μ - Finsupp.single i (μ i)).support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub_supp (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])]
      simp_rw [X_pow_eq_monomial, prod_monomial_finset, Finset.prod_const_one, sum_single_fin]
    have hrhs2 : shiftStep i s ((MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i)) =
        (MvPolynomial.X i + MvPolynomial.C s) ^ (μ i) := by
      simp [shiftStep]
    have hpow : (MvPolynomial.X i + MvPolynomial.C s : MvPolynomial (Fin n) S) ^ (μ i) =
        ∑ k ∈ Finset.range (μ i + 1),
          MvPolynomial.C (((Nat.choose (μ i) k : ℕ) : S) * s ^ k) *
            (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i - k) := by
      rw [add_pow]
      rw [← Finset.sum_range_reflect (fun k =>
        MvPolynomial.C (((Nat.choose (μ i) k : ℕ) : S) * s ^ k) *
          (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i - k)) (μ i + 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkμ : k ≤ μ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub1 : μ i + 1 - 1 - k = μ i - k := by omega
      have hsub2 : μ i - (μ i - k) = k := by omega
      rw [hsub1, Nat.choose_symm hkμ, hsub2, map_mul, map_natCast, map_pow]
      ring
    rw [hbase, map_mul, hrhs1, hrhs2, hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkμ : k ≤ μ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
    have hmon_mul :
        MvPolynomial.monomial (μ - Finsupp.single i (μ i)) (1 : S) *
          (MvPolynomial.X i : MvPolynomial (Fin n) S) ^ (μ i - k) =
        MvPolynomial.monomial (μ - Finsupp.single i k) (1 : S) := by
      rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [← hmon_mul]
    ring
  conv_lhs =>
    arg 2; ext k
    rw [MvPolynomial.as_sum g]
  have hsum_comm : ∀ k : Nat,
      (MvPolynomial.pderiv i)^[k] (∑ μ ∈ g.support, MvPolynomial.monomial μ (g.coeff μ)) =
      ∑ μ ∈ g.support, g.coeff μ • (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)) := by
    intro k
    rw [pderiv_iter_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_one (g.coeff μ), ← MvPolynomial.C_mul_monomial, mul_one, pderiv_iter_C_mul,
      ← MvPolynomial.smul_eq_C_mul]
  simp_rw [hsum_comm, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsum_lhs : (∑ μ ∈ g.support, ∑ k ∈ Finset.range (d + 1),
      (ι ((k.factorial : F)⁻¹) * s ^ k) •
        (g.coeff μ • (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)))) =
      ∑ μ ∈ g.support, g.coeff μ • shiftStep i s (MvPolynomial.monomial μ (1 : S)) := by
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hsm : (∑ k ∈ Finset.range (d + 1),
        (ι ((k.factorial : F)⁻¹) * s ^ k) •
          (g.coeff μ • (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)))) =
        g.coeff μ • ∑ k ∈ Finset.range (d + 1),
          (ι ((k.factorial : F)⁻¹) * s ^ k) •
            (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial μ (1 : S)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    rw [hsm, hmono μ (le_trans (MvPolynomial.monomial_le_degreeOf i hμ) hg)]
  rw [hsum_lhs]
  conv_rhs => rw [MvPolynomial.as_sum g, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_one (g.coeff μ), ← MvPolynomial.C_mul_monomial, mul_one, ← MvPolynomial.smul_eq_C_mul,
    map_smul]

private theorem degreeOf_shiftStep_le {S : Type} [CommRing S] {n : Nat}
    {i j : Fin n} (hij : j ≠ i) (s : S) (g : MvPolynomial (Fin n) S) :
    (shiftStep j s g).degreeOf i ≤ g.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro γ hγ
  have has : g = ∑ μ ∈ g.support, MvPolynomial.C (g.coeff μ) * MvPolynomial.monomial μ (1 : S) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [has, map_sum] at hγ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hγ
  obtain ⟨μ, hμ, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  have hμ_le : μ i ≤ g.degreeOf i := MvPolynomial.monomial_le_degreeOf i hμ
  have hmul : shiftStep j s (MvPolynomial.C (g.coeff μ) * MvPolynomial.monomial μ (1 : S)) =
      MvPolynomial.C (g.coeff μ) *
        (MvPolynomial.monomial (μ - Finsupp.single j (μ j)) (1 : S) *
          (MvPolynomial.X j + MvPolynomial.C s) ^ (μ j)) := by
    have hsc : shiftStep j s (MvPolynomial.C (g.coeff μ)) = MvPolynomial.C (g.coeff μ) := by
      simp [shiftStep]
    rw [map_mul, hsc]
    have hsplit : MvPolynomial.monomial μ (1 : S) =
        MvPolynomial.monomial (μ - Finsupp.single j (μ j)) (1 : S) *
          (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ (μ j) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial,
        one_mul]
      apply congrArg (fun d => MvPolynomial.monomial d (1 : S))
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hsplit, map_mul]
    congr 2
    · unfold shiftStep
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      have hprod1 : (∏ k ∈ (μ - Finsupp.single j (μ j)).support,
          (if k = j then MvPolynomial.X j + MvPolynomial.C s else MvPolynomial.X k) ^
            ((μ - Finsupp.single j (μ j)) k)) =
          ∏ k ∈ (μ - Finsupp.single j (μ j)).support,
            (MvPolynomial.X k : MvPolynomial (Fin n) S) ^ ((μ - Finsupp.single j (μ j)) k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkj : k ≠ j := by
          intro heq; subst heq
          have h0 : (μ - Finsupp.single k (μ k)) k = 0 := by simp
          exact (Finsupp.mem_support_iff.mp hk) h0
        simp [hkj]
      rw [hprod1]
      have hsub_supp : (μ - Finsupp.single j (μ j)).support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub_supp (fun k _ hk => by simp [Finsupp.notMem_support_iff.mp hk])]
      simp_rw [X_pow_eq_monomial, prod_monomial_finset, Finset.prod_const_one, sum_single_fin]
    · simp [shiftStep]
  rw [hmul, MvPolynomial.coeff_C_mul] at hterm
  have hpow : (MvPolynomial.X j + MvPolynomial.C s : MvPolynomial (Fin n) S) ^ (μ j) =
      ∑ k ∈ Finset.range (μ j + 1),
        MvPolynomial.C (((Nat.choose (μ j) k : ℕ) : S) * s ^ k) *
          (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ (μ j - k) := by
    rw [add_pow]
    rw [← Finset.sum_range_reflect (fun k =>
      MvPolynomial.C (((Nat.choose (μ j) k : ℕ) : S) * s ^ k) *
        (MvPolynomial.X j : MvPolynomial (Fin n) S) ^ (μ j - k)) (μ j + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ μ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : μ j + 1 - 1 - k = μ j - k := by omega
    have hsub2 : μ j - (μ j - k) = k := by omega
    rw [hsub1, Nat.choose_symm hkj, hsub2, map_mul, map_natCast, map_pow]
    ring
  rw [hpow, Finset.mul_sum, MvPolynomial.coeff_sum] at hterm
  obtain ⟨k, _, hkt⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hterm)
  rw [mul_left_comm, MvPolynomial.coeff_C_mul] at hkt
  have hnz := right_ne_zero_of_mul hkt
  rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, MvPolynomial.coeff_monomial] at hnz
  split_ifs at hnz with heq
  · have hi := DFunLike.congr_fun heq i
    have hi_le : γ i = μ i := by
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hij,
        ite_false, Nat.sub_zero, add_zero] at hi
      exact hi.symm
    omega
  · exact absurd rfl hnz

/-- Restricted first-order partial derivative `∂_{X_i}|_{pdSpaceAll F f}` as a linear endomorphism
of `pdSpaceAll F f`. -/
noncomputable def pderivRestrict {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (i : Fin n) : Module.End F (pdSpaceAll F f) where
  toFun g := ⟨MvPolynomial.pderiv i g.1, pderiv_mem_pdSpaceAll i g.2⟩
  map_add' x y := Subtype.ext (map_add (MvPolynomial.pderiv i) x.1 y.1)
  map_smul' c x := Subtype.ext (pderiv_smul i c x.1)

/-- Restricted partial derivatives commute pairwise on `pdSpaceAll F f`. -/
theorem pderivRestrict_comm {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (i j : Fin n) :
    pderivRestrict f i * pderivRestrict f j = pderivRestrict f j * pderivRestrict f i := by
  exact LinearMap.ext fun g => Subtype.ext (pderiv_comm i j g.1)

/-- Canonical chosen `F`-basis of `pdSpaceAll F f` indexed by `Fin (pdDimAll F f)`. -/
noncomputable def pdSpaceAllBasis (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    Module.Basis (Fin (pdDimAll F f)) F (pdSpaceAll F f) :=
  letI : Module.Finite F (pdSpaceAll F f) := pdSpaceAll_finite F f
  Module.finBasisOfFinrankEq F (pdSpaceAll F f) rfl

/-- Transition matrix `(1 / k!) ∂_i^k` in `pdSpaceAllBasis F f`. -/
noncomputable def commROLayerMat (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (i : Fin n) (k : Nat) :
    Matrix (Fin (pdDimAll F f)) (Fin (pdDimAll F f)) F :=
  LinearMap.toMatrix (pdSpaceAllBasis F f) (pdSpaceAllBasis F f)
    (((k.factorial : F)⁻¹) • (pderivRestrict f i) ^ k)

/-- All transition matrices `commROLayerMat F f i k` commute pairwise across all variables and orders. -/
theorem commROLayerMat_comm (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (i₁ i₂ : Fin n) (k₁ k₂ : Nat) :
    commROLayerMat F f i₁ k₁ * commROLayerMat F f i₂ k₂ =
      commROLayerMat F f i₂ k₂ * commROLayerMat F f i₁ k₁ := by
  unfold commROLayerMat
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  congr 1
  have hpow : (pderivRestrict f i₁) ^ k₁ * (pderivRestrict f i₂) ^ k₂ =
      (pderivRestrict f i₂) ^ k₂ * (pderivRestrict f i₁) ^ k₁ :=
    Commute.pow_pow (pderivRestrict_comm f i₁ i₂) k₁ k₂
  change (((k₁.factorial : F)⁻¹) • (pderivRestrict f i₁) ^ k₁) *
      (((k₂.factorial : F)⁻¹) • (pderivRestrict f i₂) ^ k₂) =
    (((k₂.factorial : F)⁻¹) • (pderivRestrict f i₂) ^ k₂) *
      (((k₁.factorial : F)⁻¹) • (pderivRestrict f i₁) ^ k₁)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((k₁.factorial : F)⁻¹), hpow]

/-- **Direct Operator Commutative `ROABP` (`commROOperator F f d`):**
Constructs a width-`pdDimAll F f` commutative `ROABP` directly from `V = pdSpaceAll F f` and
`M_i(x_i) = ∑_{k ≤ d i} (1/k!) x_i^k ∂_i^k|_V`, bypassing quotient-ring `[MMM93, MS95]` machinery
and working for arbitrary (possibly non-homogeneous) polynomials. -/
noncomputable def commROOperator (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat) :
    ROABP F n (pdDimAll F f) where
  order := VarOrder.id n
  init := fun j => MvPolynomial.eval 0 ((pdSpaceAllBasis F f j).1)
  layers := fun i => List.ofFn fun k : Fin (d i + 1) => commROLayerMat F f i k.val
  final := (pdSpaceAllBasis F f).repr ⟨f, self_mem_pdSpaceAll f⟩

/-- `commROOperator F f d` is a commutative `ROABP`. -/
theorem commROOperator_isCommutative (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat) :
    IsCommutativeROABP (commROOperator F f d) := by
  intro i₁ i₂ A₁ A₂ h₁ h₂
  dsimp only [commROOperator] at h₁ h₂
  obtain ⟨k₁, rfl⟩ := List.mem_ofFn.mp h₁
  obtain ⟨k₂, rfl⟩ := List.mem_ofFn.mp h₂
  exact commROLayerMat_comm F f i₁ i₂ k₁.val k₂.val

private theorem pderivRestrict_pow_val {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (i : Fin n) :
    ∀ (k : Nat) (g : pdSpaceAll F f),
      (((pderivRestrict f i) ^ k) g).1 = (MvPolynomial.pderiv i)^[k] g.1
  | 0, _ => rfl
  | k + 1, g => by
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
      exact congrArg (MvPolynomial.pderiv i) (pderivRestrict_pow_val f i k g)

private theorem pderiv_map_ringHom {F S : Type} [CommSemiring F] [CommSemiring S] {n : Nat}
    (ι : F →+* S) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv i (MvPolynomial.map ι p) = MvPolynomial.map ι (MvPolynomial.pderiv i p) := by
  ext μ
  simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, map_mul, map_natCast]

private theorem pderiv_iter_map_ringHom {F S : Type} [CommSemiring F] [CommSemiring S] {n : Nat}
    (ι : F →+* S) (i : Fin n) (k : Nat) (p : MvPolynomial (Fin n) F) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.map ι p) =
      MvPolynomial.map ι ((MvPolynomial.pderiv i)^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, pderiv_map_ringHom]

/-- Exact evaluation of `commROOperator F f d` over any `F`-algebra `ι : F →+* S`
(`Theorem 1.6 Generalized`). -/
theorem commROOperator_evalHom (F : Type) [Field F] {S : Type} [CommRing S] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat)
    (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d i)
    (hfac : ∀ i : Fin n, ((d i).factorial : F) ≠ 0)
    (ι : F →+* S) (x : Fin n → S) :
    (commROOperator F f d).evalHom ι x = MvPolynomial.eval₂ ι x f := by
  let b := pdSpaceAllBasis F f
  let liftVec (c : Fin (pdDimAll F f) → S) : MvPolynomial (Fin n) S :=
    ∑ j : Fin (pdDimAll F f), MvPolynomial.C (c j) * MvPolynomial.map ι (b j).1
  have hinit_lift : ∀ c : Fin (pdDimAll F f) → S,
      (fun j => ι ((commROOperator F f d).init j)) ⬝ᵥ c = MvPolynomial.eval 0 (liftVec c) := by
    intro c
    simp only [dotProduct, commROOperator, liftVec, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconst : MvPolynomial.eval 0 (MvPolynomial.map ι (b j).1) =
        ι (MvPolynomial.eval 0 (b j).1) := by
      simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_map]
    rw [MvPolynomial.eval_C, hconst, mul_comm]
  have hfinal_lift : liftVec (fun j => ι ((commROOperator F f d).final j)) = MvPolynomial.map ι f := by
    have hrepr := congrArg (fun (v : pdSpaceAll F f) => MvPolynomial.map ι v.1)
      (b.sum_repr ⟨f, self_mem_pdSpaceAll f⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.map_C] at hrepr
    exact hrepr
  have hmat_step : ∀ (i : Fin n) (k : Nat) (c : Fin (pdDimAll F f) → S),
      liftVec ((commROLayerMat F f i k).map ι *ᵥ c) =
        MvPolynomial.C (ι ((k.factorial : F)⁻¹)) * (MvPolynomial.pderiv i)^[k] (liftVec c) := by
    intro i k c
    let L := (((k.factorial : F)⁻¹) • (pderivRestrict f i) ^ k)
    have hLval : ∀ q : Fin (pdDimAll F f),
        MvPolynomial.map ι (L (b q)).1 =
          MvPolynomial.C (ι ((k.factorial : F)⁻¹)) *
            (MvPolynomial.pderiv i)^[k] (MvPolynomial.map ι (b q).1) := by
      intro q
      have h1 : (L (b q)).1 = ((k.factorial : F)⁻¹) • (MvPolynomial.pderiv i)^[k] (b q).1 := by
        change (((k.factorial : F)⁻¹) • ((pderivRestrict f i) ^ k) (b q)).1 = _
        rw [SetLike.val_smul, pderivRestrict_pow_val]
      rw [h1, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, pderiv_iter_map_ringHom]
    have hleft : liftVec ((commROLayerMat F f i k).map ι *ᵥ c) =
        ∑ q : Fin (pdDimAll F f), MvPolynomial.C (c q) * MvPolynomial.map ι (L (b q)).1 := by
      unfold liftVec
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hrepr := congrArg (fun (v : pdSpaceAll F f) => MvPolynomial.map ι v.1)
        (b.sum_repr (L (b q)))
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, MvPolynomial.smul_eq_C_mul,
        map_mul, MvPolynomial.map_C] at hrepr
      calc ∑ j : Fin (pdDimAll F f),
            MvPolynomial.C (ι (commROLayerMat F f i k j q) * c q) * MvPolynomial.map ι (b j).1
          = ∑ j : Fin (pdDimAll F f),
              MvPolynomial.C (c q) * (MvPolynomial.C (ι (commROLayerMat F f i k j q)) *
                MvPolynomial.map ι (b j).1) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]; ring
        _ = MvPolynomial.C (c q) * ∑ j : Fin (pdDimAll F f),
              MvPolynomial.C (ι (commROLayerMat F f i k j q)) * MvPolynomial.map ι (b j).1 := by
            rw [← Finset.mul_sum]
        _ = MvPolynomial.C (c q) * MvPolynomial.map ι (L (b q)).1 := by
            congr 1
            convert hrepr using 2 with j
            simp only [commROLayerMat, LinearMap.toMatrix_apply]
            rfl
    rw [hleft]
    simp_rw [hLval, liftVec, pderiv_iter_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_iter_C_mul]
    ring
  have hlayer_step : ∀ (i : Fin n) (c : Fin (pdDimAll F f) → S) (g : MvPolynomial (Fin n) S),
      liftVec c = g → g.degreeOf i ≤ d i →
      liftVec (evalMatPoly ι (x i) ((commROOperator F f d).layers i) *ᵥ c) =
        shiftStep i (x i) g := by
    intro i c g hcg hgdeg
    dsimp only [commROOperator]
    rw [evalMatPoly_ofFn]
    have hsum_vec_gen : ∀ s : Finset (Fin (d i + 1)),
        (∑ k ∈ s, (x i ^ k.val) • (commROLayerMat F f i k.val).map ι) *ᵥ c =
          ∑ k ∈ s, (x i ^ k.val) • ((commROLayerMat F f i k.val).map ι *ᵥ c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext r; simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
          congr 1
          ext r
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hsum_vec := hsum_vec_gen Finset.univ
    have hlift_sum : ∀ (s : Finset (Fin (d i + 1))) (v : Fin (d i + 1) → Fin (pdDimAll F f) → S),
        liftVec (∑ k ∈ s, v k) = ∑ k ∈ s, liftVec (v k) := by
      intro s v
      induction s using Finset.induction_on with
      | empty => simp [liftVec]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          simp [liftVec, ← Finset.sum_add_distrib, map_add, add_mul]
    have hlift_smul : ∀ (a : S) (v : Fin (pdDimAll F f) → S),
        liftVec (a • v) = a • liftVec v := by
      intro a v
      simp [liftVec, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc, map_mul]
    rw [hsum_vec, hlift_sum]
    have hterm : (∑ k : Fin (d i + 1),
          liftVec ((x i ^ k.val) • ((commROLayerMat F f i k.val).map ι *ᵥ c))) =
        ∑ k ∈ Finset.range (d i + 1),
          (ι ((k.factorial : F)⁻¹) * x i ^ k) • (MvPolynomial.pderiv i)^[k] g := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlift_smul, hmat_step, hcg, ← MvPolynomial.smul_eq_C_mul, smul_smul, mul_comm (x i ^ k.val)]
    rw [hterm]
    exact taylor_shift_pderiv_eq_shiftStep ι i (x i) (d i) (hfac i) g hgdeg
  have hprod_eval : ∀ (ks : List (Fin n)), ks.Nodup →
      ∃ g : MvPolynomial (Fin n) S,
        liftVec (((commROOperator F f d).evalLayerList ι x ks) *ᵥ
          (fun j => ι ((commROOperator F f d).final j))) = g ∧
        (∀ i : Fin n, i ∉ ks → g.degreeOf i ≤ d i) ∧
        g = ks.foldr (fun k acc => shiftStep k (x k) acc) (MvPolynomial.map ι f) := by
    intro ks hnd
    induction ks with
    | nil =>
        refine ⟨MvPolynomial.map ι f, ?_, ?_, rfl⟩
        · simp [ROABP.evalLayerList, prodMatList, hfinal_lift]
        · intro i _
          have hle : (MvPolynomial.map ι f).degreeOf i ≤ f.degreeOf i := by
            rw [MvPolynomial.degreeOf_le_iff]
            intro μ hμ
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hμ
            have hfμ : f.coeff μ ≠ 0 := fun h0 => hμ (by simp [h0])
            exact MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hfμ)
          exact le_trans hle (hdeg i)
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨g, hg_lift, hg_deg, hg_fold⟩ := ih hnd.2
        have hstep := hlayer_step k _ g hg_lift (hg_deg k hnd.1)
        refine ⟨shiftStep k (x k) g, ?_, ?_, ?_⟩
        · have hord : (commROOperator F f d).order.posToVar k = k := rfl
          simpa [ROABP.evalLayerList, prodMatList, Matrix.mulVec_mulVec, hord] using hstep
        · intro i hi
          have hik : i ≠ k := fun heq => hi (heq ▸ List.mem_cons_self)
          have hitl : i ∉ tl := fun hmem => hi (List.mem_cons_of_mem k hmem)
          exact le_trans (degreeOf_shiftStep_le hik.symm (x k) g) (hg_deg i hitl)
        · rw [List.foldr_cons, hg_fold]
  obtain ⟨g, hg_lift, _, hg_fold⟩ := hprod_eval (List.finRange n) (List.nodup_finRange n)
  have heval_eq : (commROOperator F f d).evalHom ι x =
      (fun j => ι ((commROOperator F f d).init j)) ⬝ᵥ
        (((commROOperator F f d).evalLayerList ι x (List.finRange n)) *ᵥ
          (fun j => ι ((commROOperator F f d).final j))) := by
    unfold ROABP.evalHom
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  rw [heval_eq, hinit_lift, hg_lift, hg_fold]
  have heval_shift : ∀ (k : Fin n) (s : S) (u : Fin n → S) (p : MvPolynomial (Fin n) S),
      MvPolynomial.eval u (shiftStep k s p) =
        MvPolynomial.eval (fun v => if v = k then u k + s else u v) p := by
    intro k s u p
    induction p using MvPolynomial.induction_on with
    | C a => simp [shiftStep]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
        simp only [map_mul, hp]
        by_cases hi : i = k
        · subst hi; simp [shiftStep]
        · simp [shiftStep, hi]
  have heval_fold : ∀ (ks : List (Fin n)), ks.Nodup →
      ∀ (u : Fin n → S) (p : MvPolynomial (Fin n) S),
        MvPolynomial.eval u (ks.foldr (fun k acc => shiftStep k (x k) acc) p) =
          MvPolynomial.eval (fun v => if v ∈ ks then u v + x v else u v) p := by
    intro ks hnd
    induction ks with
    | nil => intro u p; simp
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        intro u p
        rw [List.foldr_cons, heval_shift, ih hnd.2]
        refine congrArg (fun fn => MvPolynomial.eval fn p) (funext fun v => ?_)
        by_cases hvk : v = k
        · subst hvk
          simp [hnd.1]
        · have hvmem : (v ∈ k :: tl) ↔ v ∈ tl := by simp [hvk]
          simp [hvk, hvmem]
  rw [heval_fold (List.finRange n) (List.nodup_finRange n) 0 (MvPolynomial.map ι f)]
  have hxall : (fun v : Fin n => if v ∈ List.finRange n then (0 : Fin n → S) v + x v else (0 : Fin n → S) v) = x := by
    funext v; simp [List.mem_finRange]
  rw [hxall, MvPolynomial.eval_map]

/-- `commROOperator F f d` computes `f` identically as a formal polynomial (`toMvPoly = f`)
over **any** field `F` with `∀ i, ((d i).factorial : F) ≠ 0`, **without** assuming `f` is
homogeneous (`Theorem 1.6 Generalized`). -/
theorem commROOperator_toMvPoly (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (d : Fin n → Nat)
    (hdeg : ∀ i : Fin n, f.degreeOf i ≤ d i)
    (hfac : ∀ i : Fin n, ((d i).factorial : F) ≠ 0) :
    (commROOperator F f d).toMvPoly = f := by
  unfold ROABP.toMvPoly
  rw [commROOperator_evalHom F f d hdeg hfac]
  clear hdeg hfac
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X]

/-- **Theorem 1.6 Generalized (`commRO_width_le_pdDimAll_general`):**
For **every** (possibly non-homogeneous) polynomial `f : MvPolynomial (Fin n) F` over any field `F`
whose characteristic satisfies `∀ i, ((f.degreeOf i).factorial : F) ≠ 0`, `f` admits a commutative
`ROABP` of width `pdDimAll F f`, eliminating the `(d + 1)²` homogeneity loss of Corollary 1.7. -/
theorem commRO_width_le_pdDimAll_general (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F)
    (hfac : ∀ i : Fin n, (((f.degreeOf i).factorial : F)) ≠ 0) :
    HasCommROABPWidth F f (pdDimAll F f) :=
  ⟨commROOperator F f (fun i => f.degreeOf i),
   commROOperator_isCommutative F f (fun i => f.degreeOf i),
   commROOperator_toMvPoly F f (fun i => f.degreeOf i) (fun _ => le_refl _) hfac⟩

/-- **Characteristic-Zero Corollary (`commRO_width_le_pdDimAll_charZero`):**
Over every `[Field F] [CharZero F]`, **every** polynomial `f : MvPolynomial (Fin n) F` has a
commutative `ROABP` of width `pdDimAll F f` (covering homogeneous Theorem 1.6 as a special case). -/
theorem commRO_width_le_pdDimAll_charZero (F : Type) [Field F] [CharZero F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    HasCommROABPWidth F f (pdDimAll F f) :=
  commRO_width_le_pdDimAll_general F f fun i =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (f.degreeOf i))

/-- **Theorem 1.6 (Homogeneous Statement, Large Characteristic):**
For every homogeneous polynomial `f` of degree `d` over a field `F` with `(d! : F) ≠ 0`,
`f` admits a commutative `ROABP` of width `pdDimAll F f`. -/
theorem commRO_width_le_pdDimAll_of_isHomogeneous (F : Type) [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hfac : (d.factorial : F) ≠ 0) :
    HasCommROABPWidth F f (pdDimAll F f) :=
  commRO_width_le_pdDimAll_general F f fun i => by
    have hle : f.degreeOf i ≤ d := by
      rw [MvPolynomial.degreeOf_le_iff]
      intro μ hμ
      have hdeg := hf (MvPolynomial.mem_support_iff.mp hμ)
      have hsingle : μ i ≤ Finsupp.weight (1 : Fin n → Nat) μ := by
        rw [Finsupp.weight_apply]
        change μ i ≤ ∑ j ∈ μ.support, μ j * 1
        by_cases hi : μ i = 0
        · rw [hi]; exact Nat.zero_le _
        · have hmem : i ∈ μ.support := Finsupp.mem_support_iff.mpr hi
          simpa using Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    exact factorial_ne_zero_of_le hle hfac

/-- Scaling `x ↦ α • x` as an `F`-algebra endomorphism on `MvPolynomial (Fin n) F`. -/
noncomputable def scaleVarsAlg {F : Type} [CommRing F] {n : Nat} (α : F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun i => MvPolynomial.C α * MvPolynomial.X i

/-- Action of `scaleVarsAlg α` on a homogeneous component `r`: scales by `α ^ r`. -/
theorem scaleVarsAlg_homogeneousComponent {F : Type} [CommRing F] {n : Nat}
    (α : F) (r : Nat) (f : MvPolynomial (Fin n) F) :
    scaleVarsAlg α (MvPolynomial.homogeneousComponent r f) =
      (α ^ r) • MvPolynomial.homogeneousComponent r f := by
  classical
  have hhom : ∀ (p : MvPolynomial (Fin n) F), p.IsHomogeneous r →
      scaleVarsAlg α p = (α ^ r) • p := by
    intro p hp
    conv_lhs => rw [MvPolynomial.as_sum p]
    conv_rhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hw := hp (MvPolynomial.mem_support_iff.mp hμ)
    have hdeg_r : (∑ i ∈ μ.support, μ i) = r := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have hsc : scaleVarsAlg (n := n) α (MvPolynomial.C (p.coeff μ)) =
        MvPolynomial.C (p.coeff μ) := by
      simp [scaleVarsAlg]
    rw [← mul_one (p.coeff μ), ← MvPolynomial.C_mul_monomial, map_mul, hsc]
    unfold scaleVarsAlg
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    have hprod : (∏ i ∈ μ.support, (MvPolynomial.C α * MvPolynomial.X i) ^ μ i) =
        MvPolynomial.C (α ^ r) * MvPolynomial.monomial μ 1 := by
      have hmul : ∀ i : Fin n,
          (MvPolynomial.C α * (MvPolynomial.X i : MvPolynomial (Fin n) F)) ^ μ i =
            MvPolynomial.C (α ^ μ i) * MvPolynomial.monomial (Finsupp.single i (μ i)) 1 := fun i => by
        rw [mul_pow, ← map_pow, X_pow_eq_monomial]
      have hsub_supp : μ.support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub_supp (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
      simp_rw [hmul, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      have hsum_deg : ∑ i : Fin n, μ i = r := by
        rw [← hdeg_r]
        exact (Finset.sum_subset hsub_supp fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm
      rw [hsum_deg, prod_monomial_finset, Finset.prod_const_one, sum_single_fin]
    rw [hprod, MvPolynomial.smul_eq_C_mul]
    ring
  exact hhom _ (MvPolynomial.homogeneousComponent_isHomogeneous r f)

/-- Scaling variables `x ↦ α • x` cannot increase `pdDimAll F f` (even at `α = 0`). -/
theorem pdDimAll_scaleVarsAlg_le {F : Type} [Field F] {n : Nat}
    (α : F) (f : MvPolynomial (Fin n) F) :
    pdDimAll F (scaleVarsAlg α f) ≤ pdDimAll F f := by
  by_cases hα : α = 0
  · subst hα
    let cf : MvPolynomial (Fin n) F := MvPolynomial.C (MvPolynomial.eval 0 f)
    have hc : scaleVarsAlg (0 : F) f = cf := by
      change scaleVarsAlg (0 : F) f = MvPolynomial.C (MvPolynomial.eval 0 f)
      induction f using MvPolynomial.induction_on with
      | C a => simp [scaleVarsAlg]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i _ => simp [scaleVarsAlg]
    rw [hc]
    have hle1 : pdDimAll F cf ≤ 1 := by
      have hbot : pdSpaceAll F cf = pdSpaceEq F 0 cf := by
        rw [pdSpaceAll_eq_pdSpaceLe_of_totalDegree_le F (d := 0) (by simp [cf])]
        simp [pdSpaceLe]
      rw [pdDimAll, hbot, pdSpaceEq]
      have hsub : Submodule.span F (Set.range fun w : Fin 0 → Fin n =>
          tuplePDeriv w cf) ≤
          Submodule.span F {cf} := by
        rw [Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        simp [tuplePDeriv_zero]
      have hfin : Module.Finite F (Submodule.span F ({cf} : Set (MvPolynomial (Fin n) F))) :=
        Module.Finite.span_of_finite F (Set.finite_singleton _)
      exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card (R := F) _ |>.trans (by simp))
    by_cases hf0 : f = 0
    · subst hf0; simp [cf]
    · have h1le : 1 ≤ pdDimAll F f := by
        have : Module.Finite F (pdSpaceAll F f) := pdSpaceAll_finite F f
        have hnt : Nontrivial (pdSpaceAll F f) :=
          ⟨⟨⟨f, self_mem_pdSpaceAll f⟩, 0, fun h => hf0 (congrArg Subtype.val h)⟩⟩
        rw [pdDimAll]
        exact Module.finrank_pos_iff.mpr hnt
      exact hle1.trans h1le
  · have hinv : ∀ k : Nat, ∀ g ∈ pdSpaceEq F k (scaleVarsAlg α f),
        ∃ q ∈ pdSpaceEq F k f, g = scaleVarsAlg α q := by
      intro k g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨w, rfl⟩
        dsimp only
        have hcomm : ∀ (m : Nat) (u : Fin m → Fin n) (p : MvPolynomial (Fin n) F),
            tuplePDeriv u (scaleVarsAlg α p) =
              (α ^ m) • scaleVarsAlg α (tuplePDeriv u p) := by
          intro m u p
          induction m with
          | zero => simp [tuplePDeriv_zero]
          | succ m ihm =>
              rw [tuplePDeriv_succ, tuplePDeriv_succ, ihm]
              have hpderiv_scale : ∀ (j : Fin n) (q : MvPolynomial (Fin n) F),
                  MvPolynomial.pderiv j (scaleVarsAlg α q) =
                    α • scaleVarsAlg α (MvPolynomial.pderiv j q) := by
                intro j q
                induction q using MvPolynomial.induction_on with
                | C a => simp [scaleVarsAlg]
                | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂, smul_add]
                | mul_X p₁ i hp₁ =>
                    have hXi : scaleVarsAlg α (MvPolynomial.X i) =
                        MvPolynomial.C α * MvPolynomial.X i := by
                      simp [scaleVarsAlg]
                    have hL : MvPolynomial.pderiv j (scaleVarsAlg α (p₁ * MvPolynomial.X i)) =
                        scaleVarsAlg α p₁ * (MvPolynomial.C α * MvPolynomial.pderiv j (MvPolynomial.X i)) +
                          (MvPolynomial.C α * MvPolynomial.X i) *
                            (MvPolynomial.C α * scaleVarsAlg α (MvPolynomial.pderiv j p₁)) := by
                      rw [map_mul, hXi, Derivation.leibniz, hp₁, Derivation.leibniz,
                        MvPolynomial.pderiv_C]
                      simp only [smul_eq_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
                      ring
                    have hR : α • scaleVarsAlg α (MvPolynomial.pderiv j (p₁ * MvPolynomial.X i)) =
                        MvPolynomial.C α *
                          (scaleVarsAlg α p₁ * scaleVarsAlg α (MvPolynomial.pderiv j (MvPolynomial.X i)) +
                            (MvPolynomial.C α * MvPolynomial.X i) * scaleVarsAlg α (MvPolynomial.pderiv j p₁)) := by
                      rw [Derivation.leibniz]
                      simp only [smul_eq_mul, map_add, map_mul, hXi, Algebra.smul_def,
                        MvPolynomial.algebraMap_eq]
                    rw [hL, hR]
                    by_cases hij : i = j
                    · subst hij
                      simp only [MvPolynomial.pderiv_X_self, map_one, mul_one]
                      ring
                    · simp only [MvPolynomial.pderiv_X_of_ne hij, map_zero, mul_zero]
                      ring
              rw [pderiv_smul, hpderiv_scale, smul_smul, ← pow_succ]
        rw [hcomm]
        exact ⟨(α ^ k) • tuplePDeriv w f, Submodule.smul_mem _ _ (tuplePDeriv_mem_pdSpaceEq w f),
          by rw [map_smul]⟩
      · exact ⟨0, Submodule.zero_mem _, by simp⟩
      · intro x y _ _ ⟨qx, hqx, hxq⟩ ⟨qy, hqy, hyq⟩
        exact ⟨qx + qy, Submodule.add_mem _ hqx hqy, by rw [map_add, hxq, hyq]⟩
      · intro c x _ ⟨qx, hqx, hxq⟩
        exact ⟨c • qx, Submodule.smul_mem _ _ hqx, by rw [map_smul, hxq]⟩
    have hmap : pdSpaceAll F (scaleVarsAlg α f) ≤
        Submodule.map (scaleVarsAlg α).toLinearMap (pdSpaceAll F f) := by
      refine iSup_le fun k => ?_
      intro g hg
      obtain ⟨q, hq, rfl⟩ := hinv k g hg
      exact ⟨q, pdSpaceEq_le_pdSpaceAll F k f hq, rfl⟩
    have := pdSpaceAll_finite F f
    exact (Submodule.finrank_mono hmap).trans (Submodule.finrank_map_le _ _)

/-- **BT24 Lemma 2.4 (`homogComponent_pdDimAll_le`):**
For any polynomial `f` of total degree `≤ d` over a field `F` having `d + 1` distinct scalars
`α : Fin (d + 1) → F`, every homogeneous component `h = MvPolynomial.homogeneousComponent r f`
(`r ≤ d`) satisfies `pdDimAll F h ≤ (d + 1) * pdDimAll F f`. -/
theorem homogComponent_pdDimAll_le {F : Type} [Field F] {n d : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ d)
    (α : Fin (d + 1) → F) (hα : Function.Injective α) (r : Fin (d + 1)) :
    pdDimAll F (MvPolynomial.homogeneousComponent r.val f) ≤ (d + 1) * pdDimAll F f := by
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) F := Matrix.vandermonde α
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hij : i < j := Finset.mem_Ioi.mp hj
        exact sub_ne_zero.mpr (fun heq => (ne_of_lt hij).symm (hα heq))
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hVinv : ∃ Vinv : Matrix (Fin (d + 1)) (Fin (d + 1)) F, Vinv * V = 1 :=
    ⟨V⁻¹, Matrix.nonsing_inv_mul V hunit⟩
  obtain ⟨Vinv, hinv_mul⟩ := hVinv
  have hf_sum : f = ∑ k : Fin (d + 1), MvPolynomial.homogeneousComponent k.val f := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.homogeneousComponent i f) (d + 1)]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hf)) fun k _ hk => ?_
    have hk_gt : f.totalDegree < k := by
      simp only [Finset.mem_range] at hk
      omega
    exact MvPolynomial.homogeneousComponent_eq_zero k f hk_gt
  have hscale : ∀ j : Fin (d + 1),
      scaleVarsAlg (α j) f =
        ∑ k : Fin (d + 1), (V j k) • MvPolynomial.homogeneousComponent k.val f := by
    intro j
    conv_lhs => rw [hf_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [scaleVarsAlg_homogeneousComponent]
    rfl
  have hcomb : MvPolynomial.homogeneousComponent r.val f =
      ∑ j : Fin (d + 1), (Vinv r j) • scaleVarsAlg (α j) f := by
    simp_rw [hscale, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ k : Fin (d + 1),
        (∑ j : Fin (d + 1), (Vinv r j) • (V j k • MvPolynomial.homogeneousComponent k.val f)) =
          (if k = r then MvPolynomial.homogeneousComponent r.val f else 0) := by
      intro k
      have hsum_eq : (∑ j : Fin (d + 1),
            (Vinv r j) • (V j k • MvPolynomial.homogeneousComponent k.val f)) =
          (∑ j : Fin (d + 1), Vinv r j * V j k) • MvPolynomial.homogeneousComponent k.val f := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      rw [hsum_eq]
      have hentry : (∑ j : Fin (d + 1), Vinv r j * V j k) = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) r k := by
        rw [← hinv_mul, Matrix.mul_apply]
      rw [hentry, Matrix.one_apply]
      by_cases hkr : k = r
      · subst hkr; simp
      · have hrk : r ≠ k := Ne.symm hkr
        simp [hkr, hrk]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  rw [hcomb]
  calc
    pdDimAll F (∑ j : Fin (d + 1), (Vinv r j) • scaleVarsAlg (α j) f)
      ≤ ∑ j : Fin (d + 1), pdDimAll F ((Vinv r j) • scaleVarsAlg (α j) f) :=
          pdDimAll_finset_sum_le F Finset.univ _
    _ ≤ ∑ j : Fin (d + 1), pdDimAll F (scaleVarsAlg (α j) f) :=
          Finset.sum_le_sum fun j _ => pdDimAll_smul_le F (Vinv r j) _
    _ ≤ ∑ _j : Fin (d + 1), pdDimAll F f :=
          Finset.sum_le_sum fun j _ => pdDimAll_scaleVarsAlg_le (α j) f
    _ = (d + 1) * pdDimAll F f := by simp

/-- **BT24 Corollary 1.7 (Homogeneous-Component Bound Comparison):**
Combining `homogComponent_pdDimAll_le` across `r ≤ d` recovers the classic `(d + 1)² · dim ∂(f)`
bound (whereas `commRO_width_le_pdDimAll_general` already achieves `dim ∂(f)` directly). -/
theorem commRO_width_le_sq_pdDimAll_via_homog {F : Type} [Field F] [CharZero F] {n d : Nat}
    (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ d) :
    HasCommROABPWidth F f (pdDimAll F f) ∧
      (∀ r : Fin (d + 1), pdDimAll F (MvPolynomial.homogeneousComponent r.val f) ≤
        (d + 1) * pdDimAll F f) ∧
      (∑ r : Fin (d + 1), pdDimAll F (MvPolynomial.homogeneousComponent r.val f) ≤
        (d + 1) ^ 2 * pdDimAll F f) := by
  refine ⟨commRO_width_le_pdDimAll_charZero F f, ?_, ?_⟩
  · intro r
    exact homogComponent_pdDimAll_le f hf (fun k : Fin (d + 1) => (k.val : F))
      (fun a b h => Fin.ext (Nat.cast_injective h)) r
  · calc
      ∑ r : Fin (d + 1), pdDimAll F (MvPolynomial.homogeneousComponent r.val f)
        ≤ ∑ _r : Fin (d + 1), (d + 1) * pdDimAll F f :=
            Finset.sum_le_sum fun r _ =>
              homogComponent_pdDimAll_le f hf (fun k : Fin (d + 1) => (k.val : F))
                (fun a b h => Fin.ext (Nat.cast_injective h)) r
      _ = (d + 1) ^ 2 * pdDimAll F f := by simp [sq, mul_assoc]

end DirectTaylorShiftROABP

/-! ## Section 4: Positive-Characteristic Sharpness (`GF(2)` and Prime `p`) -/

section CharacteristicSharpness

/-- Sharpness witness polynomial `X₀^p + X₁^p` in `MvPolynomial (Fin 2) (ZMod p)`. -/
noncomputable def charSharpnessPoly (p : Nat) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ p

/-- Every first-order partial derivative of `charSharpnessPoly p` vanishes over `ZMod p`. -/
theorem pderiv_charSharpnessPoly_eq_zero (p : Nat) (i : Fin 2) :
    MvPolynomial.pderiv i (charSharpnessPoly p) = 0 := by
  unfold charSharpnessPoly
  rw [map_add, pderiv_X_pow_general, pderiv_X_pow_general]
  fin_cases i <;> simp

/-- For every prime `p`, `pdDimAll (ZMod p) (charSharpnessPoly p) = 1`. -/
theorem charSharpnessPoly_pdDimAll_eq_one (p : Nat) [Fact (Nat.Prime p)] :
    pdDimAll (ZMod p) (charSharpnessPoly p) = 1 := by
  have h1 : pdSpaceAll (ZMod p) (charSharpnessPoly p) =
      Submodule.span (ZMod p) {charSharpnessPoly p} := by
    apply le_antisymm
    · rw [pdSpaceAll_eq_span_iterPDeriv, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      by_cases he : ∀ i : Fin 2, e i = 0
      · have he0 : e = fun _ => 0 := funext he
        dsimp only
        rw [he0, iterPDeriv_zero]
        exact Submodule.subset_span rfl
      · push Not at he
        obtain ⟨i, hi⟩ := he
        have hz : iterPDeriv e (charSharpnessPoly p) = 0 := by
          let e' : Fin 2 → Nat := fun j => if j = i then e i - 1 else e j
          have hadd : e = fun j => if j = i then e' i + 1 else e' j := by
            funext j
            by_cases hj : j = i
            · subst hj; simp only [e', ite_true]; omega
            · simp [e', hj]
          rw [hadd, iterPDeriv_add_single]
          have hcomm_pderiv : ∀ (e'' : Fin 2 → Nat) (q : MvPolynomial (Fin 2) (ZMod p)),
              MvPolynomial.pderiv i (iterPDeriv e'' q) = iterPDeriv e'' (MvPolynomial.pderiv i q) := by
            intro e'' q
            have hp_x : ∀ g : MvPolynomial (Fin 2) (ZMod p),
                MvPolynomial.pderiv i g = diffAct (MvPolynomial.X i) g :=
              fun g => (diffAct_X i g).symm
            have hm_d : ∀ g : MvPolynomial (Fin 2) (ZMod p),
                monomialDiffAct (expToFinsupp e'') g =
                  diffAct (MvPolynomial.monomial (expToFinsupp e'') 1) g :=
              fun g => by rw [diffAct_monomial, map_one, one_mul]
            rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv,
              ← monomialDiffAct_expToFinsupp_eq_iterPDeriv,
              hp_x (monomialDiffAct (expToFinsupp e'') q), hm_d q, hp_x q,
              hm_d (diffAct (MvPolynomial.X i) q), ← diffAct_mul, ← diffAct_mul,
              mul_comm (MvPolynomial.X i)]
          rw [hcomm_pderiv, pderiv_charSharpnessPoly_eq_zero p i]
          have hit0 : ∀ (e'' : Fin 2 → Nat), iterPDeriv e'' (0 : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
            intro e''
            rw [← monomialDiffAct_expToFinsupp_eq_iterPDeriv]
            simp [monomialDiffAct]
          exact hit0 _
        dsimp only
        rw [hz]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact self_mem_pdSpaceAll _
  rw [pdDimAll, h1]
  have hnz : charSharpnessPoly p ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ZMod p) else 0)) h0
    have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
    simp [charSharpnessPoly, hp_pos.ne'] at hev
  exact finrank_span_singleton hnz

/-- Over `ZMod p` (`Fact p.Prime`), `evalMatrix (VarOrder.id 2) (t := 1) (charSharpnessPoly p)`
has exact rank `2` (since its `2 × 2` determinant equals `-1 ≠ 0`). -/
theorem charSharpnessPoly_evalMatrix_rank_eq_two (p : Nat) [Fact (Nat.Prime p)] :
    (evalMatrix (VarOrder.id 2) (t := 1) (charSharpnessPoly p)).rank = 2 := by
  let M := evalMatrix (VarOrder.id 2) (t := 1) (charSharpnessPoly p)
  have hdet_ne : M.det ≠ 0 := by
    have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
    have h00 : M 0 0 = 0 := by
      simp [M, evalMatrix, charSharpnessPoly, combineSplitAssign, VarOrder.id, hp_pos.ne']
    have h01 : M 0 1 = 1 := by
      simp [M, evalMatrix, charSharpnessPoly, combineSplitAssign, VarOrder.id, hp_pos.ne']
    have h10 : M 1 0 = 1 := by
      simp [M, evalMatrix, charSharpnessPoly, combineSplitAssign, VarOrder.id, hp_pos.ne']
    have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
    rw [hdet, h00, h01, h10]
    simp
  have hfull := Matrix.rank_of_det_ne_zero hdet_ne
  have hcard : Fintype.card (Fin (2 ^ 1)) = 2 := by decide
  rw [hfull, hcard]

/-- **Positive-Characteristic Sharpness (`charSharpnessPoly_pdDimAll_lt_commRO`):**
For every prime `p`, `charSharpnessPoly p = X₀^p + X₁^p` over `ZMod p` has `pdDimAll = 1`, yet
every `ROABP` (and every commutative `ROABP`) computing `charSharpnessPoly p` has width `≥ 2`. -/
theorem charSharpnessPoly_pdDimAll_lt_commRO (p : Nat) [Fact (Nat.Prime p)] {w : Nat}
    (B : ROABP (ZMod p) 2 w) (hcomm : IsCommutativeROABP B)
    (hB : B.toMvPoly = charSharpnessPoly p) :
    pdDimAll (ZMod p) (charSharpnessPoly p) = 1 ∧
      (evalMatrix (VarOrder.id 2) (t := 1) (charSharpnessPoly p)).rank = 2 ∧
      2 ≤ B.width ∧
      pdDimAll (ZMod p) (charSharpnessPoly p) < B.width := by
  have hpd := charSharpnessPoly_pdDimAll_eq_one p
  have hrk := charSharpnessPoly_evalMatrix_rank_eq_two p
  have hle := commRO_evalMatrix_rank_le hcomm (VarOrder.id 2) 1 fun a => by rw [hB]
  rw [hrk] at hle
  exact ⟨hpd, hrk, hle, by omega⟩

/-- **`GF(2)` Sharpness Witness (`gf2_sq_sum_pdDimAll_lt_commRO`):**
Over `GF(2) = ZMod 2`, `f(x₀, x₁) = x₀² + x₁²` has `dim ∂^{<∞}(f) = 1 < 2 = rank(evalMatrix) ≤ commRO`,
witnessing sharpness of `char > max d_i` in Theorem 1.6. -/
theorem gf2_sq_sum_pdDimAll_lt_commRO {w : Nat}
    (B : ROABP (ZMod 2) 2 w) (hcomm : IsCommutativeROABP B)
    (hB : B.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + MvPolynomial.X 1 ^ 2) :
    pdDimAll (ZMod 2) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + MvPolynomial.X 1 ^ 2) = 1 ∧
      (evalMatrix (VarOrder.id 2) (t := 1)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + MvPolynomial.X 1 ^ 2)).rank = 2 ∧
      2 ≤ B.width ∧
      pdDimAll (ZMod 2) ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 + MvPolynomial.X 1 ^ 2) < B.width := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charSharpnessPoly_pdDimAll_lt_commRO 2 B hcomm hB

end CharacteristicSharpness

end PNP.CommROABPFiniteDiffOperatorCore
