/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeaklySkewAndABPEquivCore
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Regular Determinantal Normal Form, Zero-Denominator Elimination, & Width `s - 1` (`CKV24` Thm 3.1)

This module formalizes the determinantal-normal-form and algebraic block-elimination foundations of
Pranjal Chatterjee, Mrinal Kumar, and Ben Lee Volk, *Determinants vs. Algebraic Branching Programs*,
ITCS 2024 (`https://doi.org/10.4230/LIPIcs.ITCS.2024.27`, ECCC
`https://eccc.weizmann.ac.il/report/2023/115/`):

1. **Layered Homogeneous Linear-Form ABPs (`LinearABP`) & `VBP` Bridge:**
   - Defines `LinearABPEdge`, `LinearABP` (acyclic layered branching programs whose edges carry
     homogeneous linear forms `Fin n → F`), `LinearABP.IsHomog`, and internal layer width
     `LinearABP.width`.
   - Proves exact compilation `LinearABP.toABP` into `PNP.WeaklySkewAndABPEquivCore.ABP`, preserving
     well-formedness and ring evaluation `evalRing` across all `[CommRing R]`.
2. **`r`-Regular Determinantal Normal Form (`rRegularDetNormalForm`):**
   - Formalizes affine-linear determinantal representations `DetMatrix F n s` (`M₀ + M₁(x)`) and
     `DetCompLe F f s` (`dc(f) ≤ s`).
   - Over every field `[Field F]` (without requiring infinite or algebraically closed fields),
     transforms any `M` satisfying `eval 0 M.detPoly = 0` (in particular any positive-degree
     homogeneous form) via `P, Q` with `det P * det Q = 1` into `r`-regular form
     `diag(0_r, I_{s - r}) + M₁'(x)` with `1 ≤ r ≤ s`.
3. **Pure `[CommRing F]` Zero-Denominator Schur Block-Elimination Identity:**
   - Replaces formal power series `(I - D)⁻¹ = ∑_{i ≥ 0} D^i` over `F(x)` with a unitriangular
     polynomial matrix identity `E_d M` (`det E_d = 1`) over any `[CommRing F]`, proving:
     `homLe d (det M) = homLe d (det (A - ∑ i < t, B * D ^ i * C) * det (1 - D))`
     for every truncation `t ≥ d - r`, and deducing `homogeneousComponent d (det W) = f` and
     `homogeneousComponent k (det W) = 0` for `k < d`.
4. **Width `s - 1` Homogeneous ABP for `r = 1` (`Theorem 3.1`):**
   - Proves `ckv24_thm3_1_rdc1_width_s_sub_1`: every degree-`d` (`1 ≤ d`) homogeneous polynomial
     admitting a `1`-regular size-`s` determinantal representation is computed by a homogeneous
     `LinearABP` of depth `d`, width `≤ s - 1`, and at most `(d - 1) * (s - 1) + 2` vertices.
-/

set_option autoImplicit false

namespace PNP.CKV24RegularDetNormalFormAndWidthCore

open scoped BigOperators Matrix
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Homogeneous Linear-Form ABPs & `WeaklySkewAndABPEquivCore.ABP` Bridge -/

/-- A directed edge `u → v` in a `LinearABP`, labeled by the homogeneous linear form
`∑ i, weights i * X_i`. -/
structure LinearABPEdge (F : Type) (n : Nat) where
  u : Nat
  v : Nat
  weights : Fin n → F

/-- Evaluate a `LinearABPEdge F n` in any commutative ring `R` along `φ : F →+* R`. -/
def LinearABPEdge.eval {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin n → R) (e : LinearABPEdge F n) : R :=
  ∑ i : Fin n, φ (e.weights i) * x i

/-- The formal homogeneous linear polynomial in `MvPolynomial (Fin n) F` given by weights `w`. -/
noncomputable def linFormPoly {F : Type} [CommRing F] {n : Nat} (w : Fin n → F) :
    MvPolynomial (Fin n) F :=
  ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i

/-- `LinearABPEdge.eval MvPolynomial.C MvPolynomial.X e` equals `linFormPoly e.weights`. -/
@[simp] theorem LinearABPEdge.eval_mvPoly {F : Type} [CommRing F] {n : Nat}
    (e : LinearABPEdge F n) :
    e.eval MvPolynomial.C MvPolynomial.X = linFormPoly e.weights := rfl

/-- Topological DAG-ordered Algebraic Branching Program with homogeneous linear-form edge weights
and vertex layer indices. -/
structure LinearABP (F : Type) (n : Nat) where
  numVerts : Nat
  src : Nat
  snk : Nat
  edges : List (LinearABPEdge F n)
  layer : Nat → Nat

/-- Acyclicity and vertex-bounds well-formedness check for a `LinearABP F n`. -/
def LinearABP.WellFormed {F : Type} {n : Nat} (A : LinearABP F n) : Bool :=
  decide (A.src < A.numVerts) &&
  decide (A.snk < A.numVerts) &&
  A.edges.all fun e => decide (e.u < e.v) && decide (e.v < A.numVerts)

/-- Strict layered homogeneity predicate of depth `d` for a `LinearABP F n`. -/
def LinearABP.IsHomog {F : Type} {n : Nat} (A : LinearABP F n) (d : Nat) : Prop :=
  A.WellFormed = true ∧
  A.layer A.src = 0 ∧
  A.layer A.snk = d ∧
  (∀ v < A.numVerts, A.layer v ≤ d ∧ (A.layer v = 0 ↔ v = A.src) ∧ (A.layer v = d ↔ v = A.snk)) ∧
  (∀ e ∈ A.edges, A.layer e.v = A.layer e.u + 1)

/-- Number of vertices of `A` lying on layer `ℓ`. -/
def LinearABP.layerCount {F : Type} {n : Nat} (A : LinearABP F n) (ℓ : Nat) : Nat :=
  ((List.range A.numVerts).filter fun v => decide (A.layer v = ℓ)).length

/-- Maximum internal-layer width (`1 ≤ ℓ < d`) of a `LinearABP F n` at depth `d`. -/
def LinearABP.width {F : Type} {n : Nat} (A : LinearABP F n) (d : Nat) : Nat :=
  (((List.range (d - 1)).map (· + 1)).map A.layerCount).foldl max 0

/-- Maximum layer width across all layers `0 ≤ ℓ ≤ d` of a `LinearABP F n`. -/
def LinearABP.allLayersWidth {F : Type} {n : Nat} (A : LinearABP F n) (d : Nat) : Nat :=
  ((List.range (d + 1)).map A.layerCount).foldl max 0

/-- Step computing the value at vertex `v = vals.length` of a `LinearABP`. -/
def stepLinearABPVal {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (LinearABPEdge F n)) (φ : F →+* R) (x : Fin n → R)
    (vals : List R) : R :=
  let v := vals.length
  let base : R := if v = src then 1 else 0
  let inc := (edges.filter fun e => e.v == v).map fun e => vals.getD e.u 0 * e.eval φ x
  base + inc.sum

/-- Sequentially compute the first `k` vertex values of a `LinearABP`. -/
def evalLinearABPVerts {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (LinearABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    Nat → List R
  | 0 => []
  | k + 1 =>
      let prev := evalLinearABPVerts src edges φ x k
      prev ++ [stepLinearABPVal src edges φ x prev]

/-- Evaluate a `LinearABP F n` in any commutative ring `R` via `φ : F →+* R` and `x`. -/
def LinearABP.evalRing {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : LinearABP F n) (φ : F →+* R) (x : Fin n → R) : R :=
  (evalLinearABPVerts A.src A.edges φ x A.numVerts).getD A.snk 0

/-- Formal multivariate polynomial denoted by `A : LinearABP F n`. -/
noncomputable def LinearABP.toMvPoly {F : Type} [CommRing F] {n : Nat} (A : LinearABP F n) :
    MvPolynomial (Fin n) F :=
  A.evalRing MvPolynomial.C MvPolynomial.X

private theorem getD_append_left_c {α : Type} (xs ys : List α) (d : α) {u : Nat}
    (hu : u < xs.length) : (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_snoc_self_c {α : Type} (xs : List α) (v d : α) (k : Nat)
    (hk : k = xs.length) : (xs ++ [v]).getD k d = v := by
  subst hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Length invariant for `evalLinearABPVerts`. -/
@[simp] theorem evalLinearABPVerts_length {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (LinearABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalLinearABPVerts src edges φ x k).length = k
  | 0 => rfl
  | k + 1 => by
      simp only [evalLinearABPVerts, List.length_append, List.length_singleton,
        evalLinearABPVerts_length src edges φ x k]

private theorem evalLinearABPVerts_getD_lt {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (LinearABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ {k m : Nat}, k < m →
      (evalLinearABPVerts src edges φ x m).getD k 0 =
        (evalLinearABPVerts src edges φ x (k + 1)).getD k 0
  | k, 0, h => absurd h (Nat.not_lt_zero _)
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalLinearABPVerts]
        rw [getD_append_left_c _ _ _ (by rw [evalLinearABPVerts_length]; exact hlt)]
        exact evalLinearABPVerts_getD_lt src edges φ x hlt
      · rfl

/-- Local recurrence satisfied by every vertex value `k < m` in a well-formed `LinearABP`. -/
theorem evalLinearABPVerts_getD_step_of_wf {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (LinearABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) {k m : Nat} (hkm : k < m) :
    (evalLinearABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalLinearABPVerts src edges φ x m).getD e.u 0 * e.eval φ x).sum := by
  rw [evalLinearABPVerts_getD_lt src edges φ x hkm]
  have hstep :
      (evalLinearABPVerts src edges φ x (k + 1)).getD k 0 =
        (if k = src then 1 else 0) +
          ((edges.filter fun e => e.v == k).map fun e =>
            (evalLinearABPVerts src edges φ x k).getD e.u 0 * e.eval φ x).sum := by
    dsimp only [evalLinearABPVerts]
    rw [getD_snoc_self_c _ _ _ k (evalLinearABPVerts_length src edges φ x k).symm]
    simp only [stepLinearABPVal, evalLinearABPVerts_length]
  rw [hstep]
  congr 1
  congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [evalLinearABPVerts_getD_lt src edges φ x hlt,
    evalLinearABPVerts_getD_lt src edges φ x (Nat.lt_trans hlt hkm)]

/-- `LinearABP.evalRing` is functorial under ring homomorphisms `ψ : R →+* S`. -/
theorem LinearABP.map_evalRing {F R S : Type} [CommRing F] [CommRing R] [CommRing S] {n : Nat}
    (A : LinearABP F n) (φ : F →+* R) (ψ : R →+* S) (x : Fin n → R) :
    ψ (A.evalRing φ x) = A.evalRing (ψ.comp φ) (fun i => ψ (x i)) := by
  have hlist : ∀ m : Nat,
      (evalLinearABPVerts A.src A.edges φ x m).map ψ =
        evalLinearABPVerts A.src A.edges (ψ.comp φ) (fun i => ψ (x i)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        dsimp only [evalLinearABPVerts]
        rw [List.map_append, ih, List.map_singleton]
        congr 2
        dsimp only [stepLinearABPVal]
        have hlen1 : (evalLinearABPVerts A.src A.edges φ x m).length = m :=
          evalLinearABPVerts_length A.src A.edges φ x m
        have hlen2 :
            (evalLinearABPVerts A.src A.edges (ψ.comp φ) (fun i => ψ (x i)) m).length = m :=
          evalLinearABPVerts_length A.src A.edges (ψ.comp φ) (fun i => ψ (x i)) m
        rw [hlen1, hlen2, map_add]
        congr 1
        · split_ifs <;> simp
        · rw [map_list_sum, List.map_map]
          congr 1
          refine List.map_congr_left fun e _ => ?_
          dsimp only [Function.comp_def]
          rw [map_mul]
          congr 1
          · have heu_eq :
                ψ ((evalLinearABPVerts A.src A.edges φ x m).getD e.u 0) =
                  ((evalLinearABPVerts A.src A.edges φ x m).map ψ).getD e.u 0 := by
              by_cases hu : e.u < (evalLinearABPVerts A.src A.edges φ x m).length
              · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
                  List.getElem?_map, Option.map_some]
              · have hu' : (evalLinearABPVerts A.src A.edges φ x m).length ≤ e.u := Nat.le_of_not_lt hu
                have hu'' : ((evalLinearABPVerts A.src A.edges φ x m).map ψ).length ≤ e.u := by
                  simpa [List.length_map] using hu'
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hu',
                  List.getElem?_eq_none hu'']
            rw [heu_eq, ih]
          · simp only [LinearABPEdge.eval, map_sum, map_mul, RingHom.coe_comp, Function.comp_def]
  unfold LinearABP.evalRing
  by_cases hsnk : A.snk < (evalLinearABPVerts A.src A.edges φ x A.numVerts).length
  · have h1 : ψ ((evalLinearABPVerts A.src A.edges φ x A.numVerts).getD A.snk 0) =
        ((evalLinearABPVerts A.src A.edges φ x A.numVerts).map ψ).getD A.snk 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsnk, List.getElem?_map]
    rw [h1, hlist]
  · have hge : (evalLinearABPVerts A.src A.edges φ x A.numVerts).length ≤ A.snk :=
      Nat.le_of_not_lt hsnk
    have hge' : (evalLinearABPVerts A.src A.edges (ψ.comp φ) (fun i => ψ (x i)) A.numVerts).length ≤
        A.snk := by
      simpa [evalLinearABPVerts_length] using hge
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge']

/-- `LinearABP.evalRing` factors through `LinearABP.toMvPoly` via `MvPolynomial.eval₂Hom`. -/
theorem LinearABP.evalRing_eq_eval₂_toMvPoly {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : LinearABP F n) (φ : F →+* R) (x : Fin n → R) :
    A.evalRing φ x = MvPolynomial.eval₂Hom φ x A.toMvPoly := by
  have hm := A.map_evalRing MvPolynomial.C (MvPolynomial.eval₂Hom φ x) MvPolynomial.X
  have hc : (MvPolynomial.eval₂Hom φ x).comp MvPolynomial.C = φ := by
    ext r
    simp
  have hx : (fun i => MvPolynomial.eval₂Hom φ x (MvPolynomial.X i)) = x := by
    funext i
    simp
  rw [LinearABP.toMvPoly, hm, hc, hx]

/-- Compile a `LinearABP F n` into a `WeaklySkewAndABPEquivCore.ABP F n` by expanding each
homogeneous linear-form edge into `n` parallel `scaleVar` edges. -/
def LinearABP.toABP {F : Type} {n : Nat} (A : LinearABP F n) : ABP F n where
  numVerts := A.numVerts
  src := A.src
  snk := A.snk
  edges := A.edges.flatMap fun e =>
    (List.finRange n).map fun i =>
      { u := e.u, v := e.v, label := .scaleVar (e.weights i) i }

/-- `LinearABP.toABP` preserves well-formedness (`WellFormed = true`). -/
theorem LinearABP.toABP_wellFormed {F : Type} {n : Nat} (A : LinearABP F n)
    (hwf : A.WellFormed = true) : A.toABP.WellFormed = true := by
  simp only [LinearABP.WellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
  simp only [LinearABP.toABP, ABP.WellFormed, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hwf.1, fun e' he' => ?_⟩
  rcases List.mem_flatMap.mp he' with ⟨e, he, he''⟩
  rcases List.mem_map.mp he'' with ⟨i, _, rfl⟩
  exact hwf.2 e he

/-- Syntactic `ABP.size` bound for `A.toABP`: at most `A.numVerts + n * A.edges.length + 1`. -/
theorem LinearABP.toABP_size {F : Type} {n : Nat} (A : LinearABP F n) :
    A.toABP.size = A.numVerts + n * A.edges.length + 1 := by
  dsimp only [ABP.size, LinearABP.toABP]
  have hlen :
      (A.edges.flatMap fun e =>
        (List.finRange n).map fun i =>
          ({ u := e.u, v := e.v, label := ABPLabel.scaleVar (e.weights i) i } :
            ABPEdge F n)).length = n * A.edges.length := by
    induction A.edges with
    | nil => simp
    | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
          List.length_cons]
        ring
  rw [hlen]

private theorem sum_filter_toABP_edges {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (es : List (LinearABPEdge F n)) (k : Nat) (vals : List R) (φ : F →+* R) (x : Fin n → R) :
    ((((es.flatMap fun e =>
        (List.finRange n).map fun i =>
          ({ u := e.u, v := e.v, label := ABPLabel.scaleVar (e.weights i) i } :
            ABPEdge F n)).filter fun e => e.v == k).map fun e =>
      vals.getD e.u 0 * e.label.eval φ x)).sum =
    ((es.filter fun e => e.v == k).map fun e => vals.getD e.u 0 * e.eval φ x).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, List.filter_cons]
      by_cases hv : (e.v == k) = true
      · have hfil :
            ((List.finRange n).map fun i =>
              ({ u := e.u, v := e.v, label := ABPLabel.scaleVar (e.weights i) i } :
                ABPEdge F n)).filter (fun e' => e'.v == k) =
              (List.finRange n).map fun i =>
                { u := e.u, v := e.v, label := ABPLabel.scaleVar (e.weights i) i } := by
          rw [List.filter_eq_self]
          intro e' he'
          rcases List.mem_map.mp he' with ⟨i, _, rfl⟩
          exact hv
        rw [hfil, List.map_map, ih]
        simp only [hv, ↓reduceIte, List.map_cons, List.sum_cons]
        congr 1
        simp only [Function.comp_def, ABPLabel.eval, LinearABPEdge.eval, Fin.sum_univ_def]
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def, Finset.mul_sum]
      · have hv_f : (e.v == k) = false := Bool.eq_false_iff.mpr hv
        have hfil :
            ((List.finRange n).map fun i =>
              ({ u := e.u, v := e.v, label := ABPLabel.scaleVar (e.weights i) i } :
                ABPEdge F n)).filter (fun e' => e'.v == k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e' he'
          rcases List.mem_map.mp he' with ⟨i, _, rfl⟩
          simp [hv_f]
        rw [hfil, hv_f]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, zero_add, ih]

/-- **Exact Evaluation Bridge (`LinearABP.toABP_evalRing`):**
`A.toABP` evaluates identically to `A` in every commutative ring `R`. -/
theorem LinearABP.toABP_evalRing {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : LinearABP F n) (φ : F →+* R) (x : Fin n → R) :
    A.toABP.evalRing φ x = A.evalRing φ x := by
  have hverts : ∀ m : Nat,
      evalABPVerts A.src A.toABP.edges φ x m = evalLinearABPVerts A.src A.edges φ x m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        dsimp only [evalABPVerts, evalLinearABPVerts]
        rw [ih]
        congr 2
        dsimp only [stepABPVal, stepLinearABPVal]
        congr 1
        exact sum_filter_toABP_edges A.edges (evalLinearABPVerts A.src A.edges φ x m).length
          (evalLinearABPVerts A.src A.edges φ x m) φ x
  unfold ABP.evalRing LinearABP.evalRing LinearABP.toABP
  dsimp only
  change (evalABPVerts A.src A.toABP.edges φ x A.numVerts).getD A.snk 0 = _
  rw [hverts A.numVerts]

/-- Helper bounding `(xs.map f).foldl max a ≤ M` when `a ≤ M` and every `f x ≤ M`. -/
theorem foldl_max_le_of_forall {α : Type} (xs : List α) (f : α → Nat) (a M : Nat)
    (ha : a ≤ M) (hf : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (max a (f x)) (max_le ha (hf x List.mem_cons_self))
        fun y hy => hf y (List.mem_cons_of_mem x hy)

/-- Every `LinearABP.IsHomog d` computes a polynomial homogeneous of degree `d`. -/
theorem isHomogeneous_toMvPoly_of_isHomog {F : Type} [CommRing F] {n d : Nat}
    (A : LinearABP F n) (hh : A.IsHomog d) :
    A.toMvPoly.IsHomogeneous d := by
  rcases hh with ⟨hwf, hsrc, hsnk, hlay, hed⟩
  have hwf_parsed : (A.src < A.numVerts ∧ A.snk < A.numVerts) ∧
      ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
    simpa [LinearABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hwf
  obtain ⟨⟨_, hsnk_lt⟩, hedges⟩ := hwf_parsed
  have hvert : ∀ k < A.numVerts,
      ((evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD k 0).IsHomogeneous
        (A.layer k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [evalLinearABPVerts_getD_step_of_wf A.src A.edges (fun e he => (hedges e he).1)
        MvPolynomial.C MvPolynomial.X hk]
      have hinc : ∀ e ∈ A.edges.filter fun e => e.v == k,
          ((evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD e.u 0 *
            e.eval MvPolynomial.C MvPolynomial.X).IsHomogeneous (A.layer k) := by
        intro e he
        simp only [List.mem_filter, beq_iff_eq] at he
        have heu : e.u < k := he.2 ▸ (hedges e he.1).1
        have hih := ih e.u heu (Nat.lt_trans heu hk)
        have hlin : (e.eval MvPolynomial.C MvPolynomial.X).IsHomogeneous 1 := by
          simp only [LinearABPEdge.eval]
          refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ => ?_
          simpa using (MvPolynomial.isHomogeneous_C (Fin n) (e.weights i)).mul
            (MvPolynomial.isHomogeneous_X F i)
        have hmul := hih.mul hlin
        have hstep : A.layer e.u + 1 = A.layer k := by rw [← he.2]; exact (hed e he.1).symm
        rwa [hstep] at hmul
      have hsum :
          (((A.edges.filter fun e => e.v == k).map fun e =>
            (evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD e.u 0 *
              e.eval MvPolynomial.C MvPolynomial.X).sum).IsHomogeneous (A.layer k) := by
        have hgen : ∀ (es : List (LinearABPEdge F n)),
            (∀ e ∈ es,
              ((evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD
                e.u 0 * e.eval MvPolynomial.C MvPolynomial.X).IsHomogeneous (A.layer k)) →
            ((es.map fun e =>
              (evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD
                e.u 0 * e.eval MvPolynomial.C MvPolynomial.X).sum).IsHomogeneous (A.layer k) := by
          intro es hes
          induction es with
          | nil => simpa using MvPolynomial.isHomogeneous_zero (Fin n) F (A.layer k)
          | cons e es' ih_es =>
              rw [List.map_cons, List.sum_cons]
              exact (hes e List.mem_cons_self).add
                (ih_es fun e' he' => hes e' (List.mem_cons_of_mem e he'))
        exact hgen _ hinc
      by_cases hk_src : k = A.src
      · subst hk_src
        simp only [↓reduceIte, hsrc]
        have hnil : A.edges.filter (fun e => e.v == A.src) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hbeq
          simp only [beq_iff_eq] at hbeq
          have hl := hed e he
          rw [hbeq, hsrc] at hl
          omega
        rw [hnil]
        simpa using MvPolynomial.isHomogeneous_one (Fin n) F
      · simp only [hk_src, ↓reduceIte, zero_add]
        exact hsum
  simpa [LinearABP.toMvPoly, LinearABP.evalRing, hsnk] using hvert A.snk hsnk_lt

/-! ## Section 2: `DetMatrix` & Field-Universal `r`-Regular Normal Form (`Lemma 2.5`) -/

/-- An affine-linear `s × s` matrix `M(x) = constPart + ∑ k, linPart · · k * X_k` over `F`. -/
structure DetMatrix (F : Type) (n s : Nat) where
  constPart : Matrix (Fin s) (Fin s) F
  linPart : Matrix (Fin s) (Fin s) (Fin n → F)

/-- Entry `(i, j)` of `M : DetMatrix F n s` as a polynomial in `MvPolynomial (Fin n) F`. -/
noncomputable def DetMatrix.entryPoly {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (i j : Fin s) : MvPolynomial (Fin n) F :=
  MvPolynomial.C (M.constPart i j) + linFormPoly (M.linPart i j)

/-- Polynomial matrix `M(X)` associated to `M : DetMatrix F n s`. -/
noncomputable def DetMatrix.polyMatrix {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) :=
  Matrix.of M.entryPoly

/-- Determinant polynomial `det(M(X))` of `M : DetMatrix F n s`. -/
noncomputable def DetMatrix.detPoly {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) : MvPolynomial (Fin n) F :=
  M.polyMatrix.det

/-- Determinantal complexity upper bound `dc_F(f) ≤ s`. -/
def DetCompLe (F : Type) [CommRing F] {n : Nat} (f : MvPolynomial (Fin n) F) (s : Nat) : Prop :=
  ∃ M : DetMatrix F n s, M.detPoly = f

/-- Left-right constant matrix multiplication `P * M(X) * Q` preserving affine-linear form. -/
def DetMatrix.mulConst {F : Type} [CommRing F] {n s : Nat}
    (P : Matrix (Fin s) (Fin s) F) (M : DetMatrix F n s) (Q : Matrix (Fin s) (Fin s) F) :
    DetMatrix F n s where
  constPart := P * M.constPart * Q
  linPart := Matrix.of fun i j k => ∑ a : Fin s, ∑ b : Fin s, P i a * M.linPart a b k * Q b j

/-- Constant matrix multiplication satisfies `(M.mulConst P Q).detPoly = M.detPoly` whenever
`P.det * Q.det = 1`. -/
theorem DetMatrix.detPoly_mulConst {F : Type} [CommRing F] {n s : Nat}
    (P : Matrix (Fin s) (Fin s) F) (M : DetMatrix F n s) (Q : Matrix (Fin s) (Fin s) F)
    (hPQ : P.det * Q.det = 1) :
    (M.mulConst P Q).detPoly = M.detPoly := by
  let MP : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) := P.map MvPolynomial.C
  let MQ : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) := Q.map MvPolynomial.C
  have hmat : (M.mulConst P Q).polyMatrix = MP * M.polyMatrix * MQ := by
    refine Matrix.ext fun i j => ?_
    simp only [DetMatrix.polyMatrix, DetMatrix.entryPoly, DetMatrix.mulConst, Matrix.of_apply,
      Matrix.mul_apply, MP, MQ, Matrix.map_apply, linFormPoly, map_sum, map_mul, Finset.sum_mul,
      Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    conv_lhs =>
      rw [Finset.sum_comm]
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun k _ => by ring
  unfold DetMatrix.detPoly
  rw [hmat, Matrix.det_mul, Matrix.det_mul]
  have hP : MP.det = MvPolynomial.C P.det := by
    simpa [MP] using (RingHom.map_det MvPolynomial.C P).symm
  have hQ : MQ.det = MvPolynomial.C Q.det := by
    simpa [MQ] using (RingHom.map_det MvPolynomial.C Q).symm
  rw [hP, hQ]
  calc MvPolynomial.C P.det * M.polyMatrix.det * MvPolynomial.C Q.det
      = MvPolynomial.C (P.det * Q.det) * M.polyMatrix.det := by rw [map_mul]; ring
    _ = M.polyMatrix.det := by rw [hPQ, map_one, one_mul]

/-- Canonical `s × s` normal-form constant matrix `diag(0_r, I_{s - r})`. -/
def diagZeroOne (F : Type) [Zero F] [One F] (s r : Nat) : Matrix (Fin s) (Fin s) F :=
  Matrix.of fun i j => if i = j ∧ r ≤ i.val then 1 else 0

/-- Predicate asserting that `M` is in `r`-regular normal form `M₀ = diag(0_r, I_{s - r})`. -/
def DetMatrix.IsRRegular {F : Type} [Zero F] [One F] {n s : Nat}
    (M : DetMatrix F n s) (r : Nat) : Prop :=
  M.constPart = diagZeroOne F s r

/-- Evaluating `M.detPoly` at `0` equals `M.constPart.det`. -/
theorem DetMatrix.eval_zero_detPoly {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) :
    MvPolynomial.eval 0 M.detPoly = M.constPart.det := by
  have hev : (M.polyMatrix.map (MvPolynomial.eval (0 : Fin n → F))) = M.constPart := by
    ext i j
    simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, linFormPoly]
  rw [DetMatrix.detPoly, ← hev]
  exact RingHom.map_det (MvPolynomial.eval (0 : Fin n → F)) M.polyMatrix

/-- Every homogeneous polynomial of positive degree vanishes at `0`. -/
theorem eval_zero_of_isHomogeneous {F : Type} [CommRing F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hhom : f.IsHomogeneous d) (hd : 1 ≤ d) :
    MvPolynomial.eval 0 f = 0 := by
  have hz : MvPolynomial.eval (0 : Fin n → F) f = f.coeff 0 := by rw [MvPolynomial.eval_zero]; rfl
  rw [hz]
  by_contra hne
  have h0 := hhom hne
  simp at h0
  omega

/-- Over any field `F`, any `s × s` matrix `Y` of rank `s - r` is left-right equivalent
`C * Y * D = diagZeroOne F s r` for invertible matrices `C, D`. -/
theorem exists_invertible_mul_eq_diagZeroOne {F : Type} [Field F] {s : Nat}
    (Y : Matrix (Fin s) (Fin s) F) :
    ∃ (C D : Matrix (Fin s) (Fin s) F), IsUnit C.det ∧ IsUnit D.det ∧
      C * Y * D = diagZeroOne F s (s - Y.rank) := by
  classical
  let r := s - Y.rank
  let f : (Fin s → F) →ₗ[F] (Fin s → F) := Y.mulVecLin
  have hrk : Module.finrank F (LinearMap.range f) = Y.rank := rfl
  have hrank_le : Y.rank ≤ s := by
    calc Y.rank = Module.finrank F (LinearMap.range f) := rfl
      _ ≤ Module.finrank F (Fin s → F) := Submodule.finrank_le _
      _ = s := Module.finrank_fin_fun F
  have hnul : Module.finrank F (LinearMap.ker f) = r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrk, Module.finrank_fin_fun F] at hrn
    omega
  let bKer : Module.Basis (Fin r) F (LinearMap.ker f) :=
    (Module.finBasis F (LinearMap.ker f)).reindex (finCongr hnul)
  let bRan : Module.Basis (Fin Y.rank) F (LinearMap.range f) :=
    (Module.finBasis F (LinearMap.range f)).reindex (finCongr hrk)
  have hex_pre : ∀ j : Fin Y.rank, ∃ u : Fin s → F, f u = (bRan j : Fin s → F) :=
    fun j => (bRan j).2
  choose uPre huPre using hex_pre
  let dVec : Fin s → (Fin s → F) := fun j =>
    if hj : j.val < r then (bKer ⟨j.val, hj⟩ : Fin s → F)
    else uPre ⟨j.val - r, by omega⟩
  have hd_li : LinearIndependent F dVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hfg : f (∑ j : Fin s, g j • dVec j) = 0 := by rw [hg, map_zero]
    rw [map_sum] at hfg
    have hran_sum : ∑ a : Fin Y.rank, g ⟨r + a.val, by omega⟩ • (bRan a : Fin s → F) = 0 := by
      have hsplit : (∑ j : Fin s, g j • f (dVec j)) =
          ∑ a : Fin Y.rank, g ⟨r + a.val, by omega⟩ • (bRan a : Fin s → F) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun a : Fin Y.rank => (⟨r + a.val, by omega⟩ : Fin s))))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            have hnotlt : ¬ (r + a.val < r) := by omega
            have hfin : (⟨r + a.val - r, by omega⟩ : Fin Y.rank) = a :=
              Fin.ext (by dsimp; omega)
            simp only [dVec, hnotlt, ↓reduceDIte, hfin, huPre]
          · intro a _ b _ hab
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · intro j _ hj
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          have hlt : j.val < r := by
            by_contra hge
            exact hj ⟨j.val - r, by omega⟩ (Fin.ext (by dsimp; omega))
          have hker : f (dVec j) = 0 := by
            simp only [dVec, hlt, ↓reduceDIte]
            exact (bKer ⟨j.val, hlt⟩).2
          rw [hker, smul_zero]
      rw [← hsplit]
      simpa [map_smul] using hfg
    have hg_hi : ∀ a : Fin Y.rank, g ⟨r + a.val, by omega⟩ = 0 := by
      have hli := Fintype.linearIndependent_iff.mp
        (bRan.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _))
      exact hli (fun a => g ⟨r + a.val, by omega⟩) hran_sum
    have hker_sum : ∑ a : Fin r, g ⟨a.val, by omega⟩ • (bKer a : Fin s → F) = 0 := by
      have hsplit : (∑ j : Fin s, g j • dVec j) =
          ∑ a : Fin r, g ⟨a.val, by omega⟩ • (bKer a : Fin s → F) := by
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun a : Fin r => (⟨a.val, by omega⟩ : Fin s))))]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [dVec, a.isLt, ↓reduceDIte]
          · intro a _ b _ hab
            exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j _ hj
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
          have hge : r ≤ j.val := by
            by_contra hlt
            exact hj ⟨j.val, Nat.lt_of_not_ge hlt⟩ (Fin.ext rfl)
          have hzero : g j = 0 := by
            have := hg_hi ⟨j.val - r, by omega⟩
            have hjeq : (⟨r + (j.val - r), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
            rwa [hjeq] at this
          rw [hzero, zero_smul]
      rwa [← hsplit]
    have hg_lo : ∀ a : Fin r, g ⟨a.val, by omega⟩ = 0 := by
      have hli := Fintype.linearIndependent_iff.mp
        (bKer.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _))
      exact hli (fun a => g ⟨a.val, by omega⟩) hker_sum
    intro j
    by_cases hj : j.val < r
    · exact hg_lo ⟨j.val, hj⟩
    · have := hg_hi ⟨j.val - r, by omega⟩
      have hjeq : (⟨r + (j.val - r), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
      rwa [hjeq] at this
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hdim_S : Module.finrank F S = r := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hS
    rw [Module.finrank_fin_fun, hrk] at hadd
    omega
  let bS : Module.Basis (Fin r) F S := (Module.finBasis F S).reindex (finCongr hdim_S)
  let cVec : Fin s → (Fin s → F) := fun j =>
    if hj : j.val < r then (bS ⟨j.val, hj⟩ : Fin s → F)
    else (bRan ⟨j.val - r, by omega⟩ : Fin s → F)
  have hc_li : LinearIndependent F cVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let uS : S := ∑ a : Fin r, g ⟨a.val, by omega⟩ • bS a
    let uR : LinearMap.range f := ∑ a : Fin Y.rank, g ⟨r + a.val, by omega⟩ • bRan a
    have hsum : (uS : Fin s → F) + (uR : Fin s → F) = 0 := by
      have hsplit : ∑ j : Fin s, g j • cVec j = (uS : Fin s → F) + (uR : Fin s → F) := by
        let S1 : Finset (Fin s) :=
          Finset.univ.image (fun a : Fin r => (⟨a.val, by omega⟩ : Fin s))
        let S2 : Finset (Fin s) :=
          Finset.univ.image (fun a : Fin Y.rank => (⟨r + a.val, by omega⟩ : Fin s))
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
          obtain ⟨a, rfl⟩ := hx1
          obtain ⟨b, hb⟩ := hx2
          have := congrArg Fin.val hb; dsimp at this; omega
        have hunion : S1 ∪ S2 = Finset.univ := by
          ext j
          simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            iff_true]
          by_cases hj : j.val < r
          · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · exact Or.inr ⟨⟨j.val - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · simp only [uS, S1, Submodule.coe_sum, Submodule.coe_smul_of_tower]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            simp only [cVec, a.isLt, ↓reduceDIte]
          · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · simp only [uR, S2, Submodule.coe_sum, Submodule.coe_smul_of_tower]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun a _ => ?_
            have hnotlt : ¬ (r + a.val < r) := by omega
            have hfin : (⟨r + a.val - r, by omega⟩ : Fin Y.rank) = a :=
              Fin.ext (by dsimp; omega)
            simp only [cVec, hnotlt, ↓reduceDIte, hfin]
          · intro a _ b _ hab
            exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      rwa [← hsplit]
    have huR_mem : (uR : Fin s → F) ∈ LinearMap.range f ⊓ S := by
      refine ⟨uR.2, ?_⟩
      have heq : (uR : Fin s → F) = -(uS : Fin s → F) := eq_neg_of_add_eq_zero_right hsum
      rw [heq]
      exact S.neg_mem uS.2
    rw [hS.inf_eq_bot, Submodule.mem_bot] at huR_mem
    have huR_zero : uR = 0 := Subtype.ext huR_mem
    have huS_zero : uS = 0 := Subtype.ext (by rw [huR_mem, add_zero] at hsum; exact hsum)
    have hg_hi : ∀ a : Fin Y.rank, g ⟨r + a.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bRan.linearIndependent _ huR_zero
    have hg_lo : ∀ a : Fin r, g ⟨a.val, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bS.linearIndependent _ huS_zero
    intro j
    by_cases hj : j.val < r
    · exact hg_lo ⟨j.val, hj⟩
    · have := hg_hi ⟨j.val - r, by omega⟩
      have hjeq : (⟨r + (j.val - r), by omega⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
      rwa [hjeq] at this
  have hunit_of_li : ∀ (v : Fin s → (Fin s → F)), LinearIndependent F v →
      IsUnit ((Matrix.of v)ᵀ).det := by
    intro v hv
    let M : Matrix (Fin s) (Fin s) F := (Matrix.of v)ᵀ
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hsum : ∑ j : Fin s, w j • v j = 0 := by
        ext i
        have hi : (w ᵥ* Matrix.of v) i = 0 := by
          simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using congrFun hw i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.of_apply] using hi
      exact funext (Fintype.linearIndependent_iff.mp hv w hsum)
    have hsurj : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
    choose nCol hnCol using fun j : Fin s => hsurj (Pi.single j (1 : F))
    let N : Matrix (Fin s) (Fin s) F := (Matrix.of nCol)ᵀ
    have hMN : M * N = 1 := by
      ext i j
      have hcol := congrFun (hnCol j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        using hcol
    exact IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
  let D : Matrix (Fin s) (Fin s) F := (Matrix.of dVec)ᵀ
  let Cinv : Matrix (Fin s) (Fin s) F := (Matrix.of cVec)ᵀ
  have hD_unit : IsUnit D.det := hunit_of_li dVec hd_li
  have hCinv_unit : IsUnit Cinv.det := hunit_of_li cVec hc_li
  let C : Matrix (Fin s) (Fin s) F := Cinv⁻¹
  have hC_unit : IsUnit C.det := by
    have hmul : C.det * Cinv.det = 1 := by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hCinv_unit, Matrix.det_one]
    exact IsUnit.of_mul_eq_one Cinv.det hmul
  refine ⟨C, D, hC_unit, hD_unit, ?_⟩
  have hYD : Y * D = Cinv * diagZeroOne F s r := by
    ext i j
    have hLHS : (Y * D) i j = f (dVec j) i := by
      simp [f, Matrix.mulVec, dotProduct, Matrix.mul_apply, D,
        Matrix.transpose_apply, Matrix.of_apply]
    have hRHS : (Cinv * diagZeroOne F s r) i j =
        if r ≤ j.val then cVec j i else 0 := by
      simp only [Matrix.mul_apply, Cinv, Matrix.transpose_apply, Matrix.of_apply, diagZeroOne]
      by_cases hj : r ≤ j.val
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hkj; simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · simp [hkj]
    rw [hLHS, hRHS]
    by_cases hj : j.val < r
    · have hnotge : ¬ (r ≤ j.val) := by omega
      simp only [hnotge, ↓reduceIte]
      have hker : f (dVec j) = 0 := by
        simp only [dVec, hj, ↓reduceDIte]
        exact (bKer ⟨j.val, hj⟩).2
      rw [hker]
      rfl
    · have hge : r ≤ j.val := by omega
      simp only [hge, ↓reduceIte, dVec, cVec, hj, ↓reduceDIte, huPre]
  calc C * Y * D = C * (Y * D) := Matrix.mul_assoc C Y D
    _ = C * (Cinv * diagZeroOne F s r) := by rw [hYD]
    _ = (C * Cinv) * diagZeroOne F s r := (Matrix.mul_assoc C Cinv _).symm
    _ = diagZeroOne F s r := by
        rw [Matrix.nonsing_inv_mul _ hCinv_unit, Matrix.one_mul]

/-- **Field-Universal `r`-Regular Normal Form (`rRegularDetNormalForm`, `Lemma 2.5`):**
Over any `[Field F]`, if `M : DetMatrix F n s` satisfies `MvPolynomial.eval 0 M.detPoly = 0`,
then setting `r = s - M.constPart.rank` gives `1 ≤ r ≤ s` and invertible `P, Q` with
`P.det * Q.det = 1` such that `M.mulConst P Q` is `r`-regular with the same determinant. -/
theorem rRegularDetNormalForm {F : Type} [Field F] {n s : Nat}
    (M : DetMatrix F n s) (hf0 : MvPolynomial.eval 0 M.detPoly = 0) :
    let r := s - M.constPart.rank
    1 ≤ r ∧ r ≤ s ∧
      ∃ P Q : Matrix (Fin s) (Fin s) F, P.det * Q.det = 1 ∧
        (M.mulConst P Q).IsRRegular r ∧ (M.mulConst P Q).detPoly = M.detPoly := by
  have hdet0 : M.constPart.det = 0 := by rw [← M.eval_zero_detPoly]; exact hf0
  have hrk_lt : M.constPart.rank < s := by
    by_contra hge
    have hle : M.constPart.rank ≤ s := by
      calc M.constPart.rank = Module.finrank F (LinearMap.range M.constPart.mulVecLin) := rfl
        _ ≤ Module.finrank F (Fin s → F) := Submodule.finrank_le _
        _ = s := Module.finrank_fin_fun F
    have heq : M.constPart.rank = s := by omega
    have htop : LinearMap.range M.constPart.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
    have hsurj : Function.Surjective M.constPart.mulVecLin := LinearMap.range_eq_top.mp htop
    choose nCol hnCol using fun j : Fin s => hsurj (Pi.single j (1 : F))
    let N : Matrix (Fin s) (Fin s) F := (Matrix.of nCol)ᵀ
    have hMN : M.constPart * N = 1 := by
      ext i j
      have hc := congrFun (hnCol j) i
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        using hc
    have h1 : M.constPart.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hdet0, zero_mul] at h1
    exact zero_ne_one h1
  let r := s - M.constPart.rank
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ s := Nat.sub_le s M.constPart.rank
  obtain ⟨C, D, hC, hD, hCD⟩ := exists_invertible_mul_eq_diagZeroOne M.constPart
  let i0 : Fin s := ⟨0, by omega⟩
  let S : Matrix (Fin s) (Fin s) F :=
    Matrix.diagonal fun i => if i = i0 then (C.det * D.det)⁻¹ else 1
  have hS_det : S.det = (C.det * D.det)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hCD_ne : C.det * D.det ≠ 0 := mul_ne_zero hC.ne_zero hD.ne_zero
  have hdet1 : (S * C).det * D.det = 1 := by
    rw [Matrix.det_mul, hS_det, mul_assoc, inv_mul_cancel₀ hCD_ne]
  have hS_fix : S * diagZeroOne F s r = diagZeroOne F s r := by
    ext i j
    simp only [S, Matrix.diagonal_mul, diagZeroOne, Matrix.of_apply]
    by_cases hi : i = i0
    · have hnot : ¬ (i = j ∧ r ≤ i.val) := fun h => by
        rw [hi] at h
        dsimp [i0] at h
        omega
      simp only [hnot, ↓reduceIte, mul_zero]
    · simp [hi]
  refine ⟨hr_pos, hr_le, S * C, D, hdet1, ?_, M.detPoly_mulConst (S * C) D hdet1⟩
  change (S * C) * M.constPart * D = diagZeroOne F s r
  rw [Matrix.mul_assoc S C M.constPart, Matrix.mul_assoc S (C * M.constPart) D, hCD, hS_fix]

/-! ## Section 3: Pure `[CommRing F]` Zero-Denominator Schur Block Elimination -/

/-- Minimum monomial degree predicate: every monomial in `p`'s support has total degree `≥ k`. -/
def HasMinDeg {F : Type} [CommRing F] {n : Nat} (k : Nat) (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ μ : Fin n →₀ Nat, p.coeff μ ≠ 0 → k ≤ μ.sum fun _ c => c

/-- Every polynomial has minimum degree `0`. -/
theorem hasMinDeg_zero {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    HasMinDeg 0 p := fun _ _ => Nat.zero_le _

/-- Every polynomial homogeneous of degree `d` has minimum degree `d`. -/
theorem hasMinDeg_of_isHomogeneous {F : Type} [CommRing F] {n d : Nat}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous d) : HasMinDeg d p := fun μ hne => by
  have h := hp hne
  have hdeg : (μ.sum fun _ c => c) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  omega

/-- Minimum degree is monotone downward. -/
theorem hasMinDeg_mono {F : Type} [CommRing F] {n k₁ k₂ : Nat} {p : MvPolynomial (Fin n) F}
    (hle : k₁ ≤ k₂) (hp : HasMinDeg k₂ p) : HasMinDeg k₁ p :=
  fun μ hne => le_trans hle (hp μ hne)

private theorem finsupp_degree_eq_sum {n : Nat} (μ : Fin n →₀ Nat) :
    Finsupp.degree μ = μ.sum fun _ c => c := rfl

private theorem finsupp_weight_one_eq_sum {n : Nat} (μ : Fin n →₀ Nat) :
    Finsupp.weight (fun _ : Fin n => (1 : Nat)) μ = μ.sum fun _ c => c := by
  simp [Finsupp.weight_apply, Finsupp.sum]

/-- Negation preserves minimum degree. -/
theorem hasMinDeg_neg {F : Type} [CommRing F] {n k : Nat} {p : MvPolynomial (Fin n) F}
    (hp : HasMinDeg k p) : HasMinDeg k (-p) := fun μ hne => by
  have hne' : -(p.coeff μ) ≠ 0 := by simpa using hne
  exact hp μ (neg_ne_zero.mp hne')

/-- Addition preserves minimum degree `min k₁ k₂`. -/
theorem hasMinDeg_add {F : Type} [CommRing F] {n k : Nat} {p q : MvPolynomial (Fin n) F}
    (hp : HasMinDeg k p) (hq : HasMinDeg k q) : HasMinDeg k (p + q) := fun μ hne => by
  have hne' : p.coeff μ + q.coeff μ ≠ 0 := by
    simpa [AddMonoidAlgebra.coeff_add] using hne
  by_cases hp0 : p.coeff μ = 0
  · rw [hp0, zero_add] at hne'
    exact hq μ hne'
  · exact hp μ hp0

/-- Subtraction preserves minimum degree `k`. -/
theorem hasMinDeg_sub {F : Type} [CommRing F] {n k : Nat} {p q : MvPolynomial (Fin n) F}
    (hp : HasMinDeg k p) (hq : HasMinDeg k q) : HasMinDeg k (p - q) := by
  rw [sub_eq_add_neg]
  exact hasMinDeg_add hp (hasMinDeg_neg hq)

/-- Multiplication adds minimum degrees (`k₁ + k₂`). -/
theorem hasMinDeg_mul {F : Type} [CommRing F] {n k₁ k₂ : Nat} {p q : MvPolynomial (Fin n) F}
    (hp : HasMinDeg k₁ p) (hq : HasMinDeg k₂ q) : HasMinDeg (k₁ + k₂) (p * q) := by
  intro μ hne
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hx1 : p.coeff x.1 ≠ 0 := fun h => hterm (by simp [h])
  have hx2 : q.coeff x.2 ≠ 0 := fun h => hterm (by simp [h])
  have h1 := hp x.1 hx1
  have h2 := hq x.2 hx2
  have hadd : x.1 + x.2 = μ := Finset.mem_antidiagonal.mp hx
  have hlin : (x.1 + x.2).sum (fun _ c => c) =
      (x.1.sum fun _ c => c) + (x.2.sum fun _ c => c) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hadd, hlin]
  omega

/-- Scalar multiple `z • p` (`Int` or `F`) preserves minimum degree. -/
theorem hasMinDeg_zsmul {F : Type} [CommRing F] {n k : Nat} (z : Int)
    {p : MvPolynomial (Fin n) F} (hp : HasMinDeg k p) : HasMinDeg k (z • p) := by
  intro μ hne
  rw [MvPolynomial.coeff_smul] at hne
  exact hp μ fun h => hne (by simp [h])

/-- Finite sum preserves minimum degree `k`. -/
theorem hasMinDeg_sum {F : Type} [CommRing F] {n k : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, HasMinDeg k (f i)) :
    HasMinDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasMinDeg]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hasMinDeg_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite product of polynomials with `HasMinDeg (k i)` has `HasMinDeg (∑ i, k i)`. -/
theorem hasMinDeg_prod {F : Type} [CommRing F] {n : Nat} {ι : Type*} (s : Finset ι)
    (k : ι → Nat) (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, HasMinDeg (k i) (f i)) :
    HasMinDeg (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasMinDeg]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact hasMinDeg_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Homogeneous component of degree `j < k` vanishes when `HasMinDeg k p`. -/
theorem homogeneousComponent_eq_zero_of_hasMinDeg {F : Type} [CommRing F] {n k j : Nat}
    {p : MvPolynomial (Fin n) F} (hp : HasMinDeg k p) (hjk : j < k) :
    MvPolynomial.homogeneousComponent j p = 0 := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
  change (if (μ.sum fun _ c => c) = j then p.coeff μ else 0) = 0
  split_ifs with hdeg
  · by_contra hne
    have hle := hp μ hne
    omega
  · rfl

/-- Homogeneous component `k ≠ d` of a degree-`d` homogeneous polynomial is `0`. -/
theorem homogeneousComponent_eq_zero_of_isHomogeneous_ne {F : Type} [CommRing F] {n d k : Nat}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous d) (hne : k ≠ d) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
  change (if (μ.sum fun _ c => c) = k then p.coeff μ else 0) = 0
  split_ifs with hdeg
  · by_contra h0
    have h := hp h0
    have hsum : (μ.sum fun _ c => c) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    omega
  · rfl

/-- Homogeneous component `d` of a degree-`d` homogeneous polynomial is `p` itself. -/
theorem homogeneousComponent_self_of_isHomogeneous {F : Type} [CommRing F] {n d : Nat}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d p = p := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
  split_ifs with hdeg
  · rfl
  · symm
    by_contra h0
    have h := hp h0
    have hsum : (μ.sum fun _ c => c) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    exact hdeg hsum

/-- Polynomial truncation to total degree `≤ d`. -/
noncomputable def homLe {F : Type} [CommRing F] {n : Nat} (d : Nat)
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p

/-- `homLe d` vanishes when `HasMinDeg (d + 1) p`. -/
theorem homLe_eq_zero_of_hasMinDeg {F : Type} [CommRing F] {n d : Nat}
    {p : MvPolynomial (Fin n) F} (hp : HasMinDeg (d + 1) p) :
    homLe d p = 0 := by
  unfold homLe
  refine Finset.sum_eq_zero fun k hk => ?_
  exact homogeneousComponent_eq_zero_of_hasMinDeg hp (Finset.mem_range.mp hk)

/-- If `HasMinDeg (d + 1) (p - q)`, then `p` and `q` share every homogeneous component `k ≤ d`. -/
theorem homogeneousComponent_eq_of_hasMinDeg_sub {F : Type} [CommRing F] {n d : Nat}
    {p q : MvPolynomial (Fin n) F} (hdiff : HasMinDeg (d + 1) (p - q)) :
    ∀ k ≤ d, MvPolynomial.homogeneousComponent k p = MvPolynomial.homogeneousComponent k q := by
  intro k hk
  have h0 := homogeneousComponent_eq_zero_of_hasMinDeg hdiff (Nat.lt_succ_of_le hk)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- If `HasMinDeg (d + 1) (p - q)`, then `homLe d p = homLe d q`. -/
theorem homLe_eq_of_hasMinDeg_sub {F : Type} [CommRing F] {n d : Nat}
    {p q : MvPolynomial (Fin n) F} (hdiff : HasMinDeg (d + 1) (p - q)) :
    homLe d p = homLe d q :=
  Finset.sum_congr rfl fun k hk =>
    homogeneousComponent_eq_of_hasMinDeg_sub hdiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Linear-form polynomial `linFormPoly w` is homogeneous of degree `1`. -/
theorem isHomogeneous_linFormPoly {F : Type} [CommRing F] {n : Nat} (w : Fin n → F) :
    (linFormPoly w).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ => by
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (w i)).mul
      (MvPolynomial.isHomogeneous_X F i)

/-- Index equivalence `(Fin r ⊕ Fin m) ≃ Fin s` given `r + m = s`. -/
def blockEquiv {r m s : Nat} (hrm : r + m = s) : Fin r ⊕ Fin m ≃ Fin s :=
  finSumFinEquiv.trans (Fin.castOrderIso hrm).toEquiv

/-- Top-left `r × r` linear block `A` of an `r`-regular `DetMatrix`. -/
noncomputable def detBlockA {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
  Matrix.of fun i j => linFormPoly (M.linPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inl j)))

/-- Top-right `r × m` linear block `B` of an `r`-regular `DetMatrix`. -/
noncomputable def detBlockB {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) : Matrix (Fin r) (Fin m) (MvPolynomial (Fin n) F) :=
  Matrix.of fun i j => linFormPoly (M.linPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inr j)))

/-- Bottom-left `m × r` linear block `C` of an `r`-regular `DetMatrix`. -/
noncomputable def detBlockC {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) : Matrix (Fin m) (Fin r) (MvPolynomial (Fin n) F) :=
  Matrix.of fun i j => linFormPoly (M.linPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inl j)))

/-- Bottom-right `m × m` negated linear block `D` (so bottom-right block of `M` is `1 - D`). -/
noncomputable def detBlockD {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) :=
  Matrix.of fun i j => -linFormPoly (M.linPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inr j)))

/-- Linear coefficient table for `detBlockA`. -/
def detBlockALin {F : Type} {n s : Nat} (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s)
    (i j : Fin r) : Fin n → F :=
  M.linPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inl j))

/-- Linear coefficient table for `detBlockB`. -/
def detBlockBLin {F : Type} {n s : Nat} (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s)
    (i : Fin r) (j : Fin m) : Fin n → F :=
  M.linPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inr j))

/-- Linear coefficient table for `detBlockC`. -/
def detBlockCLin {F : Type} {n s : Nat} (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s)
    (i : Fin m) (j : Fin r) : Fin n → F :=
  M.linPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inl j))

/-- Linear coefficient table for `detBlockD` (negated bottom-right linear forms). -/
def detBlockDLin {F : Type} [Neg F] {n s : Nat} (M : DetMatrix F n s) (r m : Nat)
    (hrm : r + m = s) (i j : Fin m) (k : Fin n) : F :=
  -(M.linPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inr j)) k)

/-- `detBlockD` entry equals `linFormPoly` of `detBlockDLin`. -/
theorem detBlockD_eq_linFormPoly {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) (i j : Fin m) :
    detBlockD M r m hrm i j = linFormPoly (detBlockDLin M r m hrm i j) := by
  simp only [detBlockD, Matrix.of_apply, linFormPoly, detBlockDLin, map_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- Truncated Schur-complement matrix `W_t = A - ∑ i < t, B * D ^ i * C`. -/
noncomputable def detBlockW {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s)
    (r m : Nat) (hrm : r + m = s) (t : Nat) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) :=
  detBlockA M r m hrm -
    ∑ i ∈ Finset.range t, detBlockB M r m hrm * (detBlockD M r m hrm) ^ i * detBlockC M r m hrm

/-- Block decomposition of `M.polyMatrix` when `M.IsRRegular r`. -/
theorem detMatrix_polyMatrix_submatrix_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (hreg : M.IsRRegular r) :
    M.polyMatrix.submatrix (blockEquiv hrm) (blockEquiv hrm) =
      Matrix.fromBlocks (detBlockA M r m hrm) (detBlockB M r m hrm)
        (detBlockC M r m hrm) (1 - detBlockD M r m hrm) := by
  ext x y
  simp only [Matrix.submatrix_apply, DetMatrix.polyMatrix, DetMatrix.entryPoly, Matrix.of_apply]
  cases x with
  | inl i =>
      cases y with
      | inl j =>
          have h0 : M.constPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inl j)) = 0 := by
            rw [hreg]
            have hval : (blockEquiv hrm (.inl i)).val = i.val := by
              simp [blockEquiv, finSumFinEquiv_apply_left]
            simp only [diagZeroOne, Matrix.of_apply, hval]
            exact ite_eq_right_iff.mpr fun h => by omega
          simp [h0, detBlockA]
      | inr j =>
          have h0 : M.constPart (blockEquiv hrm (.inl i)) (blockEquiv hrm (.inr j)) = 0 := by
            rw [hreg]
            have hval : (blockEquiv hrm (.inl i)).val = i.val := by
              simp [blockEquiv, finSumFinEquiv_apply_left]
            simp only [diagZeroOne, Matrix.of_apply, hval]
            exact ite_eq_right_iff.mpr fun h => by omega
          simp [h0, detBlockB]
  | inr i =>
      cases y with
      | inl j =>
          have h0 : M.constPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inl j)) = 0 := by
            rw [hreg]
            have hval1 : (blockEquiv hrm (.inr i)).val = r + i.val := by
              simp [blockEquiv, finSumFinEquiv_apply_right]
            have hval2 : (blockEquiv hrm (.inl j)).val = j.val := by
              simp [blockEquiv, finSumFinEquiv_apply_left]
            simp only [diagZeroOne, Matrix.of_apply]
            refine ite_eq_right_iff.mpr fun h => ?_
            have hv := congrArg Fin.val h.1
            omega
          simp [h0, detBlockC]
      | inr j =>
          have h0 : M.constPart (blockEquiv hrm (.inr i)) (blockEquiv hrm (.inr j)) =
              if i = j then 1 else 0 := by
            rw [hreg]
            have hval1 : (blockEquiv hrm (.inr i)).val = r + i.val := by
              simp [blockEquiv, finSumFinEquiv_apply_right]
            have hval2 : (blockEquiv hrm (.inr j)).val = r + j.val := by
              simp [blockEquiv, finSumFinEquiv_apply_right]
            simp only [diagZeroOne, Matrix.of_apply]
            by_cases hij : i = j
            · subst hij; simp [hval1]
            · have hne : blockEquiv hrm (.inr i) ≠ blockEquiv hrm (.inr j) := fun h =>
                hij (Fin.ext (by have hv := congrArg Fin.val h; omega))
              simp [hij, hne]
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, detBlockD,
            Matrix.of_apply]
          rw [h0]
          split_ifs <;> simp [sub_eq_add_neg]

/-- Every entry of `detBlockA`, `detBlockB`, `detBlockC`, `detBlockD` is homogeneous of degree `1`. -/
theorem detBlocks_isHomogeneous_one {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) :
    (∀ i j, (detBlockA M r m hrm i j).IsHomogeneous 1) ∧
    (∀ i j, (detBlockB M r m hrm i j).IsHomogeneous 1) ∧
    (∀ i j, (detBlockC M r m hrm i j).IsHomogeneous 1) ∧
    (∀ i j, (detBlockD M r m hrm i j).IsHomogeneous 1) :=
  ⟨fun _ _ => isHomogeneous_linFormPoly _,
   fun _ _ => isHomogeneous_linFormPoly _,
   fun _ _ => isHomogeneous_linFormPoly _,
   fun _ _ => (isHomogeneous_linFormPoly _).neg⟩

/-- Matrix power `(detBlockD) ^ t` has every entry homogeneous of degree `t`. -/
theorem detBlockD_pow_isHomogeneous {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) :
    ∀ (t : Nat) (i j : Fin m), ((detBlockD M r m hrm ^ t) i j).IsHomogeneous t
  | 0, i, j => by
      simp only [pow_zero, Matrix.one_apply]
      split_ifs
      · simpa using MvPolynomial.isHomogeneous_one (Fin n) F
      · exact MvPolynomial.isHomogeneous_zero (Fin n) F 0
  | t + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact MvPolynomial.IsHomogeneous.sum Finset.univ _ (t + 1) fun k _ =>
        (detBlockD_pow_isHomogeneous M r m hrm t i k).mul
          ((detBlocks_isHomogeneous_one M r m hrm).2.2.2 k j)

/-- Product `B * D^i * C` has every entry homogeneous of degree `i + 2`. -/
theorem detBlockBDC_isHomogeneous {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (t : Nat) (i j : Fin r) :
    ((detBlockB M r m hrm * (detBlockD M r m hrm) ^ t * detBlockC M r m hrm) i j).IsHomogeneous
      (t + 2) := by
  have hBD : ∀ b : Fin m,
      ((detBlockB M r m hrm * (detBlockD M r m hrm) ^ t) i b).IsHomogeneous (1 + t) := by
    intro b
    rw [Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ (1 + t) fun a _ =>
      ((detBlocks_isHomogeneous_one M r m hrm).2.1 i a).mul
        (detBlockD_pow_isHomogeneous M r m hrm t a b)
  rw [Matrix.mul_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ (t + 2) fun b _ => ?_
  have hmul := (hBD b).mul ((detBlocks_isHomogeneous_one M r m hrm).2.2.1 b j)
  simpa [show 1 + t + 1 = t + 2 by omega] using hmul

/-- Every entry of `detBlockB * (detBlockD ^ d)` is homogeneous of degree `d + 1`. -/
theorem detBlockBD_pow_isHomogeneous {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (d : Nat) (i : Fin r) (j : Fin m) :
    ((detBlockB M r m hrm * (detBlockD M r m hrm) ^ d) i j).IsHomogeneous (d + 1) := by
  rw [Matrix.mul_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ (d + 1) fun a _ => ?_
  have h := ((detBlocks_isHomogeneous_one M r m hrm).2.1 i a).mul
    (detBlockD_pow_isHomogeneous M r m hrm d a j)
  simpa [Nat.add_comm] using h

/-- Telescoping matrix identity `(∑ i < d, D^i) * (1 - D) = 1 - D^d` over any ring. -/
private theorem geom_sum_mul_one_sub {R : Type*} [Ring R] (D : R) (d : Nat) :
    (∑ i ∈ Finset.range d, D ^ i) * (1 - D) = 1 - D ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ, mul_sub, mul_one]
      abel

/-- Replacing the top-right block of `fromBlocks W X C Q` by `0` changes `det` only in degrees
at least `k`, provided every entry of `X` satisfies `HasMinDeg k`. -/
private theorem hasMinDeg_det_fromBlocks_topRight_diff {F : Type} [CommRing F] {n r m k : Nat}
    (W : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F))
    (X : Matrix (Fin r) (Fin m) (MvPolynomial (Fin n) F))
    (C : Matrix (Fin m) (Fin r) (MvPolynomial (Fin n) F))
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F))
    (hX : ∀ i j, HasMinDeg k (X i j)) :
    HasMinDeg k ((Matrix.fromBlocks W X C Q).det - (Matrix.fromBlocks W 0 C Q).det) := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine hasMinDeg_sum Finset.univ _ fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, ← zsmul_sub]
  refine hasMinDeg_zsmul _ ?_
  by_cases htop : ∃ j : Fin r ⊕ Fin m, ∃ i : Fin r, ∃ i' : Fin m, j = .inr i' ∧ σ j = .inl i
  · obtain ⟨j₀, i₀, i₀', hj₀, hσj₀⟩ := htop
    have hσ_eq : σ (.inr i₀') = .inl i₀ := hj₀ ▸ hσj₀
    have h1 : HasMinDeg k (∏ j : Fin r ⊕ Fin m, Matrix.fromBlocks W X C Q (σ j) j) := by
      have hdeg : ∀ j ∈ (Finset.univ : Finset (Fin r ⊕ Fin m)),
          HasMinDeg (if j = j₀ then k else 0) (Matrix.fromBlocks W X C Q (σ j) j) := by
        intro j _
        by_cases hjj : j = j₀
        · subst hjj
          rw [hj₀, hσ_eq]
          simp only [↓reduceIte, Matrix.fromBlocks_apply₁₂]
          exact hX i₀ i₀'
        · simp only [hjj, ↓reduceIte]; exact hasMinDeg_zero _
      have hsum : ∑ j : Fin r ⊕ Fin m, (if j = j₀ then k else 0) = k := by
        simp [Finset.sum_ite_eq']
      simpa [hsum] using hasMinDeg_prod Finset.univ (fun j => if j = j₀ then k else 0)
        (fun j => Matrix.fromBlocks W X C Q (σ j) j) hdeg
    have h2 : (∏ j : Fin r ⊕ Fin m, Matrix.fromBlocks W 0 C Q (σ j) j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [hj₀, hσ_eq]
      simp
    rw [h2, sub_zero]
    exact h1
  · push Not at htop
    have heq : (∏ j : Fin r ⊕ Fin m, Matrix.fromBlocks W X C Q (σ j) j) =
        (∏ j : Fin r ⊕ Fin m, Matrix.fromBlocks W 0 C Q (σ j) j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      cases j with
      | inl i =>
          cases hσ : σ (.inl i) <;> simp [Matrix.fromBlocks]
      | inr i' =>
          cases hσ : σ (.inr i') with
          | inl i => exact absurd hσ (htop (.inr i') i i' rfl)
          | inr j' => simp [Matrix.fromBlocks]
    rw [heq, sub_self]
    intro μ hne
    simp at hne

/-- Truncation difference on `r × r` matrices whose entries have `HasMinDeg 1`:
if `W₁ - W₂` has `HasMinDeg dcut`, then `W₁.det - W₂.det` has `HasMinDeg (dcut + (r - 1))`. -/
private theorem hasMinDeg_det_sub_of_entry_sub {F : Type} [CommRing F] {n r dcut : Nat}
    (W₁ W₂ : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F))
    (h1 : ∀ i j, HasMinDeg 1 (W₁ i j))
    (h2 : ∀ i j, HasMinDeg 1 (W₂ i j))
    (hdiff : ∀ i j, HasMinDeg dcut (W₁ i j - W₂ i j)) :
    HasMinDeg (dcut + (r - 1)) (W₁.det - W₂.det) := by
  classical
  have hprod_diff : ∀ σ : Equiv.Perm (Fin r),
      HasMinDeg (dcut + (r - 1)) ((∏ i : Fin r, W₁ (σ i) i) - (∏ i : Fin r, W₂ (σ i) i)) := by
    intro σ
    have htel : ∀ k : Nat, k ≤ r →
        HasMinDeg (dcut + (r - 1))
          ((∏ i : Fin r, if i.val < k then W₁ (σ i) i else W₂ (σ i) i) -
            ∏ i : Fin r, W₂ (σ i) i) := by
      intro k hk
      induction k with
      | zero =>
          simp only [Nat.not_lt_zero, ↓reduceIte, sub_self]
          intro μ hne; simp at hne
      | succ k ih =>
          have ih' := ih (Nat.le_of_succ_le hk)
          let kFin : Fin r := ⟨k, hk⟩
          have hstep :
              (∏ i : Fin r, if i.val < k + 1 then W₁ (σ i) i else W₂ (σ i) i) -
                (∏ i : Fin r, if i.val < k then W₁ (σ i) i else W₂ (σ i) i) =
              (W₁ (σ kFin) kFin - W₂ (σ kFin) kFin) *
                ∏ i ∈ Finset.univ.erase kFin,
                  if i.val < k then W₁ (σ i) i else W₂ (σ i) i := by
            rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin r => if i.val < k + 1 then W₁ (σ i) i else W₂ (σ i) i)
                (Finset.mem_univ kFin)]
            rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin r => if i.val < k then W₁ (σ i) i else W₂ (σ i) i)
                (Finset.mem_univ kFin)]
            have hk_lt : kFin.val < k + 1 := by dsimp [kFin]; omega
            have hk_nlt : ¬ kFin.val < k := by dsimp [kFin]; omega
            simp only [hk_lt, hk_nlt, ↓reduceIte]
            have hrest :
                (∏ i ∈ Finset.univ.erase kFin,
                  if i.val < k + 1 then W₁ (σ i) i else W₂ (σ i) i) =
                (∏ i ∈ Finset.univ.erase kFin,
                  if i.val < k then W₁ (σ i) i else W₂ (σ i) i) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ kFin := (Finset.mem_erase.mp hi).1
              have hval : i.val ≠ k := fun hv => hne (Fin.ext hv)
              by_cases hlt : i.val < k
              · have hlt1 : i.val < k + 1 := Nat.lt_succ_of_lt hlt
                simp only [hlt1, hlt, ↓reduceIte]
              · have hnot : ¬ i.val < k + 1 := by omega
                simp only [hnot, hlt, ↓reduceIte]
            rw [hrest, ← sub_mul]
          have hprod_rest :
              HasMinDeg (r - 1)
                (∏ i ∈ Finset.univ.erase kFin,
                  if i.val < k then W₁ (σ i) i else W₂ (σ i) i) := by
            have hcard : (Finset.univ.erase kFin).card = r - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ kFin), Finset.card_univ, Fintype.card_fin]
            have hsum_one : ∑ _i ∈ Finset.univ.erase kFin, 1 = r - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
            rw [← hsum_one]
            refine hasMinDeg_prod (Finset.univ.erase kFin) (fun _ => 1) _ fun i _ => ?_
            split_ifs
            · exact h1 (σ i) i
            · exact h2 (σ i) i
          have hstep_deg := hasMinDeg_mul (hdiff (σ kFin) kFin) hprod_rest
          rw [← hstep] at hstep_deg
          have hcomb := hasMinDeg_add hstep_deg ih'
          rwa [sub_add_sub_cancel] at hcomb
    simpa [Fin.isLt] using htel r (le_refl r)
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine hasMinDeg_sum Finset.univ _ fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, ← zsmul_sub]
  exact hasMinDeg_zsmul _ (hprod_diff σ)

/-- Every entry of `detBlockW M r m hrm t` has `HasMinDeg 1`. -/
theorem hasMinDeg_one_detBlockW {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (t : Nat) (i j : Fin r) :
    HasMinDeg 1 (detBlockW M r m hrm t i j) := by
  unfold detBlockW
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  refine hasMinDeg_sub
    (hasMinDeg_of_isHomogeneous ((detBlocks_isHomogeneous_one M r m hrm).1 i j)) ?_
  refine hasMinDeg_sum (Finset.range t) _ fun k _ => ?_
  exact hasMinDeg_mono (by omega : 1 ≤ k + 2)
    (hasMinDeg_of_isHomogeneous (detBlockBDC_isHomogeneous M r m hrm k i j))

/-- Every entry of `detBlockW M r m hrm t` has zero constant term. -/
theorem eval_zero_detBlockW {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (t : Nat) (i j : Fin r) :
    MvPolynomial.eval 0 (detBlockW M r m hrm t i j) = 0 := by
  have hz : MvPolynomial.eval (0 : Fin n → F) (detBlockW M r m hrm t i j) =
      (detBlockW M r m hrm t i j).coeff 0 := by
    rw [MvPolynomial.eval_zero]; rfl
  rw [hz]
  by_contra hne
  have h1 := hasMinDeg_one_detBlockW M r m hrm t i j 0 hne
  simp at h1

/-- **Pure `[CommRing F]` Zero-Denominator Block-Elimination Identity (`ckv24_block_elim_det_trunc_eq`):**
For any `r`-regular `DetMatrix M` (`1 ≤ r`, `r + m = s`) and any truncation `t ≥ d - r`,
the homogeneous components up to degree `d` of `M.detPoly` coincide identically over `[CommRing F]`
with those of `det (A - ∑_{i < t} B D^i C) * det (1 - D)` — using zero inversions of `1 - D`. -/
theorem ckv24_block_elim_det_trunc_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d t : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    (ht : d - r ≤ t) (hreg : M.IsRRegular r) :
    (∀ k ≤ d,
      MvPolynomial.homogeneousComponent k M.detPoly =
        MvPolynomial.homogeneousComponent k
          ((detBlockW M r m hrm t).det * (1 - detBlockD M r m hrm).det)) ∧
    homLe d M.detPoly =
      homLe d ((detBlockW M r m hrm t).det * (1 - detBlockD M r m hrm).det) := by
  let A := detBlockA M r m hrm
  let B := detBlockB M r m hrm
  let C := detBlockC M r m hrm
  let D := detBlockD M r m hrm
  let N := d + t
  have hN_ge_d : d ≤ N := by omega
  have hN_ge_t : t ≤ N := by omega
  let S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) := ∑ i ∈ Finset.range N, D ^ i
  let I_r : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F) := 1
  let I_m : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) F) := 1
  let E : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) (MvPolynomial (Fin n) F) :=
    Matrix.fromBlocks I_r (-B * S) 0 I_m
  have hdetE : E.det = 1 := by
    simp [E, I_r, I_m, Matrix.det_fromBlocks_zero₂₁]
  have hE_mul :
      E * Matrix.fromBlocks A B C (1 - D) =
        Matrix.fromBlocks (detBlockW M r m hrm N) (B * D ^ N) C (1 - D) := by
    have hmul := Matrix.fromBlocks_multiply I_r (-B * S)
      (0 : Matrix (Fin m) (Fin r) (MvPolynomial (Fin n) F)) I_m A B C (1 - D)
    rw [hmul]
    congr 1
    · have hW : detBlockW M r m hrm N = I_r * A + (-B * S) * C := by
        have hBS : B * S = ∑ i ∈ Finset.range N, B * D ^ i := by
          refine Matrix.ext fun i j => ?_
          simp only [S, Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm
        have hBSC : (∑ i ∈ Finset.range N, B * D ^ i) * C =
            ∑ i ∈ Finset.range N, B * D ^ i * C := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        dsimp only [detBlockW, A, B, C, I_r]
        rw [Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, hBS, hBSC, sub_eq_add_neg]
      exact hW.symm
    · have hBR : I_r * B + (-B * S) * (1 - D) = B * D ^ N := by
        dsimp only [I_r]
        rw [Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc B S (1 - D),
          geom_sum_mul_one_sub D N, Matrix.mul_sub, Matrix.mul_one, neg_sub, add_sub_cancel]
      exact hBR
    · simp [I_m]
    · simp [I_m]
  have hdet_eq : M.detPoly = (Matrix.fromBlocks (detBlockW M r m hrm N) (B * D ^ N) C (1 - D)).det := by
    have hsub := Matrix.det_submatrix_equiv_self (blockEquiv hrm) M.polyMatrix
    rw [detMatrix_polyMatrix_submatrix_eq M r m hrm hreg] at hsub
    have hmul_det :
        (E * Matrix.fromBlocks A B C (1 - D)).det = (Matrix.fromBlocks A B C (1 - D)).det := by
      rw [Matrix.det_mul, hdetE, one_mul]
    rw [← hE_mul]
    exact (show M.detPoly = (Matrix.fromBlocks A B C (1 - D)).det from hsub.symm).trans hmul_det.symm
  have hdrop_topRight :
      HasMinDeg (d + 1)
        (M.detPoly - (detBlockW M r m hrm N).det * (1 - D).det) := by
    rw [hdet_eq, ← Matrix.det_fromBlocks_zero₁₂ (detBlockW M r m hrm N) C (1 - D)]
    exact hasMinDeg_mono (by omega : d + 1 ≤ N + 1)
      (hasMinDeg_det_fromBlocks_topRight_diff (detBlockW M r m hrm N) (B * D ^ N) C (1 - D)
        fun i j => hasMinDeg_of_isHomogeneous (detBlockBD_pow_isHomogeneous M r m hrm N i j))
  have htrunc_W :
      HasMinDeg (d + 1) ((detBlockW M r m hrm N).det - (detBlockW M r m hrm t).det) := by
    by_cases hdr : r ≤ d
    · have hdcut : t + 2 + (r - 1) ≥ d + 1 := by omega
      refine hasMinDeg_mono hdcut ?_
      refine hasMinDeg_det_sub_of_entry_sub (detBlockW M r m hrm N) (detBlockW M r m hrm t)
        (hasMinDeg_one_detBlockW M r m hrm N) (hasMinDeg_one_detBlockW M r m hrm t)
        fun i j => ?_
      dsimp only [detBlockW, Matrix.sub_apply]
      rw [sub_sub_sub_cancel_left]
      have hsub_sum :
          (∑ k ∈ Finset.range t, (B * D ^ k * C) i j) -
            (∑ k ∈ Finset.range N, (B * D ^ k * C) i j) =
          -(∑ k ∈ Finset.Ico t N, (B * D ^ k * C) i j) := by
        have hsplit := (Finset.sum_range_add_sum_Ico (fun k => (B * D ^ k * C) i j) hN_ge_t).symm
        rw [hsplit]
        abel
      simp only [Matrix.sum_apply]
      rw [hsub_sum]
      refine hasMinDeg_neg (hasMinDeg_sum (Finset.Ico t N) _ fun k hk => ?_)
      have htk : t + 2 ≤ k + 2 := by have := (Finset.mem_Ico.mp hk).1; omega
      exact hasMinDeg_mono htk (hasMinDeg_of_isHomogeneous (detBlockBDC_isHomogeneous M r m hrm k i j))
    · have hgt : d + 1 ≤ r := by omega
      have hdet1 : HasMinDeg r (detBlockW M r m hrm N).det := by
        rw [Matrix.det_apply]
        refine hasMinDeg_sum Finset.univ _ fun σ _ => hasMinDeg_zsmul _ ?_
        have hprod := hasMinDeg_prod (Finset.univ : Finset (Fin r)) (fun _ => 1)
          (fun i => detBlockW M r m hrm N (σ i) i) fun i _ =>
            hasMinDeg_one_detBlockW M r m hrm N (σ i) i
        simpa using hprod
      have hdet2 : HasMinDeg r (detBlockW M r m hrm t).det := by
        rw [Matrix.det_apply]
        refine hasMinDeg_sum Finset.univ _ fun σ _ => hasMinDeg_zsmul _ ?_
        have hprod := hasMinDeg_prod (Finset.univ : Finset (Fin r)) (fun _ => 1)
          (fun i => detBlockW M r m hrm t (σ i) i) fun i _ =>
            hasMinDeg_one_detBlockW M r m hrm t (σ i) i
        simpa using hprod
      exact hasMinDeg_mono hgt (hasMinDeg_sub hdet1 hdet2)
  have htrunc_prod :
      HasMinDeg (d + 1)
        ((detBlockW M r m hrm N).det * (1 - D).det - (detBlockW M r m hrm t).det * (1 - D).det) := by
    rw [← sub_mul]
    simpa [Nat.add_zero] using hasMinDeg_mul htrunc_W (hasMinDeg_zero (1 - D).det)
  have hcomb :
      HasMinDeg (d + 1) (M.detPoly - (detBlockW M r m hrm t).det * (1 - D).det) := by
    have heq :
        M.detPoly - (detBlockW M r m hrm t).det * (1 - D).det =
          (M.detPoly - (detBlockW M r m hrm N).det * (1 - D).det) +
          ((detBlockW M r m hrm N).det * (1 - D).det - (detBlockW M r m hrm t).det * (1 - D).det) := by
      abel
    rw [heq]
    exact hasMinDeg_add hdrop_topRight htrunc_prod
  exact ⟨homogeneousComponent_eq_of_hasMinDeg_sub hcomb, homLe_eq_of_hasMinDeg_sub hcomb⟩

/-- Cauchy product formula for `MvPolynomial.homogeneousComponent`. -/
theorem homogeneousComponent_mul_eq {F : Type} [CommRing F] {n : Nat}
    (k : Nat) (p q : MvPolynomial (Fin n) F) :
    MvPolynomial.homogeneousComponent k (p * q) =
      ∑ j ∈ Finset.range (k + 1),
        MvPolynomial.homogeneousComponent j p * MvPolynomial.homogeneousComponent (k - j) q := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum, MvPolynomial.coeff_sum]
  by_cases hd : μ.sum (fun _ e => e) = k
  · simp only [hd, ↓reduceIte]
    rw [MvPolynomial.coeff_mul]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (MvPolynomial.homogeneousComponent j p * MvPolynomial.homogeneousComponent (k - j) q).coeff μ =
          ∑ x ∈ Finset.antidiagonal μ,
            if x.1.sum (fun _ e => e) = j then p.coeff x.1 * q.coeff x.2 else 0 := by
      intro j _
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = k := by
        have hadd := Finset.mem_antidiagonal.mp hx
        have hlin : (x.1 + x.2).sum (fun _ e => e) =
            (x.1.sum fun _ e => e) + (x.2.sum fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hlin, hadd, hd]
      by_cases h1 : x.1.sum (fun _ e => e) = j
      · have h2 : x.2.sum (fun _ e => e) = k - j := by omega
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1.sum (fun _ e => e) + x.2.sum (fun _ e => e) = k := by
      have hadd := Finset.mem_antidiagonal.mp hx
      have hlin : (x.1 + x.2).sum (fun _ e => e) =
          (x.1.sum fun _ e => e) + (x.2.sum fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hlin, hadd, hd]
    rw [Finset.sum_eq_single (x.1.sum fun _ e => e)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
      finsupp_degree_eq_sum, finsupp_degree_eq_sum]
    have hadd := Finset.mem_antidiagonal.mp hx
    have hlin : (x.1 + x.2).sum (fun _ e => e) =
        (x.1.sum fun _ e => e) + (x.2.sum fun _ e => e) :=
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    by_cases h1 : x.1.sum (fun _ e => e) = j
    · by_cases h2 : x.2.sum (fun _ e => e) = k - j
      · have : μ.sum (fun _ e => e) = k := by
          have hj_lt := Finset.mem_range.mp hj
          rw [← hadd, hlin, h1, h2]
          omega
        exact absurd this hd
      · simp [h1, h2]
    · simp [h1]

/-- Constant-degree component of `det (1 - detBlockD)` is `1`. -/
theorem homogeneousComponent_zero_det_one_sub_D {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) :
    MvPolynomial.homogeneousComponent 0 (1 - detBlockD M r m hrm).det = 1 := by
  have hzero_coeff : ((1 - detBlockD M r m hrm).det).coeff 0 = 1 := by
    change MvPolynomial.constantCoeff (1 - detBlockD M r m hrm).det = 1
    rw [← MvPolynomial.eval_zero]
    have hdet :
        MvPolynomial.eval (0 : Fin n → F) (1 - detBlockD M r m hrm).det =
          ((1 - detBlockD M r m hrm).map (MvPolynomial.eval (0 : Fin n → F))).det :=
      RingHom.map_det (MvPolynomial.eval (0 : Fin n → F)) _
    have hmap :
        ((1 - detBlockD M r m hrm).map (MvPolynomial.eval (0 : Fin n → F))) = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub,
        detBlockD, Matrix.of_apply, map_neg, linFormPoly, map_sum, map_mul,
        MvPolynomial.eval_X, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero]
      split_ifs <;> simp
    rw [hdet, hmap, Matrix.det_one]
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, finsupp_degree_eq_sum]
  have hdeg_eq : (μ.sum fun _ c => c) = 0 ↔ μ = 0 := by
    simp only [Finsupp.sum, Finset.sum_eq_zero_iff, Finsupp.mem_support_iff, ne_eq]
    constructor
    · intro h
      ext i
      by_contra hi
      exact hi (h i hi)
    · intro h; subst h; simp
  by_cases hμ : μ = 0
  · subst hμ
    simp [hzero_coeff]
  · have hne0 : (μ.sum fun _ c => c) ≠ 0 := fun h => hμ (hdeg_eq.mp h)
    simp [hne0, MvPolynomial.coeff_one, Ne.symm hμ]

/-- **Degree-Exact Elimination of `det(1 - D)` (`ckv24_homog_det_W_eq_f`):**
When `M.detPoly = f` is homogeneous of degree `d` and `M.IsRRegular r` (`1 ≤ r`, `t ≥ d - r`),
the truncated matrix `W = detBlockW M r m hrm t` satisfies `homogeneousComponent k W.det = 0` for
all `k < d` and `homogeneousComponent d W.det = f`. -/
theorem ckv24_homog_det_W_eq_f {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d t : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    (ht : d - r ≤ t) (hreg : M.IsRRegular r) {f : MvPolynomial (Fin n) F}
    (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    (∀ k < d, MvPolynomial.homogeneousComponent k (detBlockW M r m hrm t).det = 0) ∧
    MvPolynomial.homogeneousComponent d (detBlockW M r m hrm t).det = f := by
  have hcomp := (ckv24_block_elim_det_trunc_eq M r m d t hrm hr ht hreg).1
  have hc0 := homogeneousComponent_zero_det_one_sub_D M r m hrm
  have hlt : ∀ k < d, MvPolynomial.homogeneousComponent k (detBlockW M r m hrm t).det = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkd
      have hk := hcomp k (le_of_lt hkd)
      rw [hf, homogeneousComponent_eq_zero_of_isHomogeneous_ne hhom (ne_of_lt hkd)] at hk
      have hcau := homogeneousComponent_mul_eq k (detBlockW M r m hrm t).det
        (1 - detBlockD M r m hrm).det
      rw [hcau, Finset.sum_range_succ, Nat.sub_self, hc0, mul_one] at hk
      have hzero_rest :
          ∑ j ∈ Finset.range k,
            MvPolynomial.homogeneousComponent j (detBlockW M r m hrm t).det *
              MvPolynomial.homogeneousComponent (k - j) (1 - detBlockD M r m hrm).det = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [ih j hjk (lt_trans hjk hkd), zero_mul]
      rw [hzero_rest, zero_add] at hk
      exact hk.symm
  refine ⟨hlt, ?_⟩
  have hd_eq := hcomp d (le_refl d)
  rw [hf, homogeneousComponent_self_of_isHomogeneous hhom] at hd_eq
  rw [homogeneousComponent_mul_eq d (detBlockW M r m hrm t).det (1 - detBlockD M r m hrm).det,
    Finset.sum_range_succ, Nat.sub_self, hc0, mul_one] at hd_eq
  have hzero_rest :
      ∑ j ∈ Finset.range d,
        MvPolynomial.homogeneousComponent j (detBlockW M r m hrm t).det *
          MvPolynomial.homogeneousComponent (d - j) (1 - detBlockD M r m hrm).det = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [hlt j (Finset.mem_range.mp hj), zero_mul]
  rw [hzero_rest, zero_add] at hd_eq
  exact hd_eq.symm

/-! ## Section 4: `Theorem 3.1` — `1`-Regular Determinantal Complexity to Width `s - 1` ABP -/

private def rdc1BEdges {F : Type} {n s : Nat} (M : DetMatrix F n s)
    (hrm : 1 + (s - 1) = s) : List (LinearABPEdge F n) :=
  (List.finRange (s - 1)).map fun a =>
    { u := 0, v := 1 + a.val, weights := detBlockBLin M 1 (s - 1) hrm 0 a }

private def rdc1DEdges {F : Type} [Neg F] {n s : Nat} (M : DetMatrix F n s)
    (hrm : 1 + (s - 1) = s) (numLayers : Nat) : List (LinearABPEdge F n) :=
  let m := s - 1
  (List.finRange (numLayers - 1)).flatMap fun ℓ =>
    (List.finRange m).flatMap fun a =>
      (List.finRange m).map fun b =>
        { u := 1 + ℓ.val * m + a.val
          v := 1 + (ℓ.val + 1) * m + b.val
          weights := detBlockDLin M 1 m hrm a b }

private def rdc1CEdges {F : Type} [Neg F] {n s : Nat} (M : DetMatrix F n s)
    (hrm : 1 + (s - 1) = s) (numLayers : Nat) : List (LinearABPEdge F n) :=
  let m := s - 1
  let snkIdx := 1 + numLayers * m
  (List.finRange m).map fun b =>
    { u := 1 + (numLayers - 1) * m + b.val
      v := snkIdx
      weights := fun k => -(detBlockCLin M 1 m hrm b 0 k) }

/-- Layered `LinearABP` construction for `Theorem 3.1` (`r = 1`). -/
private def rdc1ABP {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (hrm : 1 + (s - 1) = s) (d : Nat) : LinearABP F n :=
  let m := s - 1
  if d ≤ 1 then
    { numVerts := 2
      src := 0
      snk := 1
      edges := [{ u := 0, v := 1, weights := detBlockALin M 1 m hrm 0 0 }]
      layer := fun v => if v = 0 then 0 else 1 }
  else if m = 0 then
    { numVerts := 2
      src := 0
      snk := 1
      edges := []
      layer := fun v => if v = 0 then 0 else d }
  else
    let numLayers := d - 1
    let snkIdx := 1 + numLayers * m
    { numVerts := snkIdx + 1
      src := 0
      snk := snkIdx
      edges := rdc1BEdges M hrm ++ rdc1DEdges M hrm numLayers ++ rdc1CEdges M hrm numLayers
      layer := fun v =>
        if v = 0 then 0
        else if v < snkIdx then (v - 1) / m + 1
        else d }

private theorem rdc1ABP_spec_d1 {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (hrm : 1 + (s - 1) = s) :
    (rdc1ABP M hrm 1).IsHomog 1 ∧
    (rdc1ABP M hrm 1).width 1 ≤ s - 1 ∧
    (rdc1ABP M hrm 1).numVerts ≤ (1 - 1) * (s - 1) + 2 ∧
    (rdc1ABP M hrm 1).toMvPoly = detBlockA M 1 (s - 1) hrm 0 0 := by
  have hwf : (rdc1ABP M hrm 1).WellFormed = true := by
    simp [rdc1ABP, LinearABP.WellFormed]
  refine ⟨⟨hwf, by simp [rdc1ABP], by simp [rdc1ABP], fun v hv => ?_, fun e he => ?_⟩, ?_, ?_, ?_⟩
  · simp only [rdc1ABP, Nat.le_refl, ↓reduceIte] at hv ⊢
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
  · simp only [rdc1ABP, Nat.le_refl, ↓reduceIte, List.mem_singleton] at he
    subst he
    simp [rdc1ABP]
  · simp [LinearABP.width]
  · simp [rdc1ABP]
  · simp only [rdc1ABP, Nat.le_refl, ↓reduceIte, LinearABP.toMvPoly, LinearABP.evalRing,
      evalLinearABPVerts, stepLinearABPVal, List.length_nil, List.filter_nil, List.map_nil,
      List.sum_nil, add_zero, ↓reduceIte, List.length_singleton, Nat.one_ne_zero, beq_self_eq_true,
      List.filter_cons, List.map_cons, List.sum_cons, zero_add,
      List.getD_eq_getElem?_getD, List.nil_append, List.getElem?_cons_zero, Option.getD_some]
    simp [LinearABPEdge.eval, detBlockA, detBlockALin, linFormPoly]

private theorem rdc1ABP_spec_m0 {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (hrm : 1 + (s - 1) = s) (d : Nat) (hd : 2 ≤ d) (hm0 : s - 1 = 0) :
    (rdc1ABP M hrm d).IsHomog d ∧
    (rdc1ABP M hrm d).width d ≤ s - 1 ∧
    (rdc1ABP M hrm d).numVerts ≤ (d - 1) * (s - 1) + 2 ∧
    (rdc1ABP M hrm d).toMvPoly = 0 := by
  have hnd1 : ¬ d ≤ 1 := by omega
  have hwf : (rdc1ABP M hrm d).WellFormed = true := by
    simp [rdc1ABP, hnd1, hm0, LinearABP.WellFormed]
  refine ⟨⟨hwf, by simp [rdc1ABP, hnd1, hm0], by simp [rdc1ABP, hnd1, hm0],
      fun v hv => ?_, fun e he => ?_⟩, ?_, ?_, ?_⟩
  · simp only [rdc1ABP, hnd1, hm0, ↓reduceIte] at hv ⊢
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simp; omega
    · simp; omega
  · simp [rdc1ABP, hnd1, hm0] at he
  · simp only [LinearABP.width, rdc1ABP, hnd1, hm0, ↓reduceIte]
    refine foldl_max_le_of_forall _ _ 0 0 (le_refl 0) fun ℓ hℓ => ?_
    rw [List.mem_map] at hℓ
    obtain ⟨k, hk, rfl⟩ := hℓ
    have hlt : k < d - 1 := List.mem_range.mp hk
    have hfil : ((List.range 2).filter fun v =>
        decide ((if v = 0 then 0 else d) = k + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v hv
      simp only [List.mem_range] at hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simp
      · simp; omega
    simpa [LinearABP.layerCount] using hfil
  · simp [rdc1ABP, hnd1, hm0]
  · simp [rdc1ABP, hnd1, hm0, LinearABP.toMvPoly, LinearABP.evalRing, evalLinearABPVerts,
      stepLinearABPVal]

private theorem list_filter_eq_singleton_c {α : Type} (xs : List α) (p : α → Bool) (b : α)
    (hnd : xs.Nodup) (hmem : b ∈ xs) (hiff : ∀ x ∈ xs, p x = true ↔ x = b) :
    xs.filter p = [b] := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      rw [List.filter_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hp : p b = true := (hiff b (List.mem_cons.mpr (.inl rfl))).mpr rfl
        have hnil : xs.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hpy
          exact hnd'.1 (((hiff y (List.mem_cons.mpr (.inr hy))).mp hpy) ▸ hy)
        simp [hp, hnil]
      · have hpx : p x = false := Bool.eq_false_iff.mpr fun h =>
          hnd'.1 (((hiff x (List.mem_cons.mpr (.inl rfl))).mp h) ▸ hmem')
        simp only [hpx, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd'.2 hmem' fun y hy => hiff y (List.mem_cons.mpr (.inr hy))

/-- **Theorem 3.1 (`ckv24_thm3_1_rdc1_width_s_sub_1`, ITCS '24 / TR23-115):**
Every degree-`d` (`1 ≤ d`) homogeneous polynomial admitting a `1`-regular determinantal
representation `M` of size `s` (`1 ≤ s`) is computed by a layered homogeneous `LinearABP` of
depth `d`, internal width `≤ s - 1`, and at most `(d - 1) * (s - 1) + 2` vertices. -/
theorem ckv24_thm3_1_rdc1_width_s_sub_1 {F : Type} [CommRing F] {n s d : Nat}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (M : DetMatrix F n s) (hreg : M.IsRRegular 1)
    {f : MvPolynomial (Fin n) F} (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    ∃ P : LinearABP F n,
      P.IsHomog d ∧ P.width d ≤ s - 1 ∧ P.numVerts ≤ (d - 1) * (s - 1) + 2 ∧ P.toMvPoly = f := by
  have hrm : 1 + (s - 1) = s := by omega
  have hW_eq := (ckv24_homog_det_W_eq_f M 1 (s - 1) d (d - 1) hrm (le_refl 1) (le_refl _) hreg
    hf hhom).2
  have hdet1 : (detBlockW M 1 (s - 1) hrm (d - 1)).det = detBlockW M 1 (s - 1) hrm (d - 1) 0 0 :=
    Matrix.det_fin_one _
  rw [hdet1] at hW_eq
  by_cases hd1 : d ≤ 1
  · have hd_eq1 : d = 1 := by omega
    subst hd_eq1
    have hcomp : detBlockW M 1 (s - 1) hrm 0 0 0 = detBlockA M 1 (s - 1) hrm 0 0 := by
      simp [detBlockW]
    rw [hcomp, homogeneousComponent_self_of_isHomogeneous
      ((detBlocks_isHomogeneous_one M 1 (s - 1) hrm).1 0 0)] at hW_eq
    obtain ⟨hh, hw, hv, hp⟩ := rdc1ABP_spec_d1 M hrm
    exact ⟨rdc1ABP M hrm 1, hh, hw, hv, hp.trans hW_eq⟩
  · have hd2 : 2 ≤ d := by omega
    have hA0 : MvPolynomial.homogeneousComponent d (detBlockA M 1 (s - 1) hrm 0 0) = 0 :=
      homogeneousComponent_eq_zero_of_isHomogeneous_ne
        ((detBlocks_isHomogeneous_one M 1 (s - 1) hrm).1 0 0) (by omega)
    have hsum_eq :
        MvPolynomial.homogeneousComponent d
          ((∑ i ∈ Finset.range (d - 1),
            detBlockB M 1 (s - 1) hrm * (detBlockD M 1 (s - 1) hrm) ^ i *
              detBlockC M 1 (s - 1) hrm) 0 0) =
        (detBlockB M 1 (s - 1) hrm * (detBlockD M 1 (s - 1) hrm) ^ (d - 2) *
          detBlockC M 1 (s - 1) hrm) 0 0 := by
      rw [Matrix.sum_apply, map_sum, show d - 1 = (d - 2) + 1 by omega, Finset.sum_range_succ]
      have hlt0 :
          ∑ i ∈ Finset.range (d - 2),
            MvPolynomial.homogeneousComponent d
              ((detBlockB M 1 (s - 1) hrm * (detBlockD M 1 (s - 1) hrm) ^ i *
                detBlockC M 1 (s - 1) hrm) 0 0) = 0 :=
        Finset.sum_eq_zero fun i hi =>
          homogeneousComponent_eq_zero_of_isHomogeneous_ne
            (detBlockBDC_isHomogeneous M 1 (s - 1) hrm i 0 0)
            (by have := Finset.mem_range.mp hi; omega)
      rw [hlt0, zero_add]
      exact homogeneousComponent_self_of_isHomogeneous
        (by simpa [show d - 2 + 2 = d by omega] using
          detBlockBDC_isHomogeneous M 1 (s - 1) hrm (d - 2) 0 0)
    have hf_eq : f = -(detBlockB M 1 (s - 1) hrm * (detBlockD M 1 (s - 1) hrm) ^ (d - 2) *
        detBlockC M 1 (s - 1) hrm) 0 0 := by
      rw [← hW_eq]
      change MvPolynomial.homogeneousComponent d
        (detBlockA M 1 (s - 1) hrm 0 0 - (∑ i ∈ Finset.range (d - 1),
          detBlockB M 1 (s - 1) hrm * (detBlockD M 1 (s - 1) hrm) ^ i *
            detBlockC M 1 (s - 1) hrm) 0 0) = _
      rw [map_sub, hA0, hsum_eq, zero_sub]
    let m := s - 1
    by_cases hm0 : m = 0
    · have hf0 : f = 0 := by
        rw [hf_eq, Matrix.mul_apply]
        have hfin0 : ∀ x : Fin m, False := fun x => by have hx := x.isLt; omega
        simp [Finset.eq_empty_of_forall_notMem (fun x _ => hfin0 x)]
      obtain ⟨hh, hw, hv, hp⟩ := rdc1ABP_spec_m0 M hrm d hd2 hm0
      exact ⟨rdc1ABP M hrm d, hh, hw, hv, hp.trans hf0.symm⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let numLayers := d - 1
      let snkIdx := 1 + numLayers * m
      let edgesP := rdc1BEdges M hrm ++ rdc1DEdges M hrm numLayers ++ rdc1CEdges M hrm numLayers
      let P := rdc1ABP M hrm d
      have hP_def : P =
          { numVerts := snkIdx + 1
            src := 0
            snk := snkIdx
            edges := edgesP
            layer := fun v =>
              if v = 0 then 0
              else if v < snkIdx then (v - 1) / m + 1
              else d } := by
        simp [P, rdc1ABP, hd1, hm0, m, numLayers, snkIdx, edgesP]
      have hB_lt : ∀ a : Fin m, 1 + a.val < snkIdx := fun a => by
        have h1 : 1 * (s - 1) ≤ numLayers * (s - 1) :=
          Nat.mul_le_mul_right (s - 1) (by dsimp only [numLayers]; omega)
        rw [Nat.one_mul] at h1
        have h2 : a.val < s - 1 := a.isLt
        dsimp only [snkIdx, m]
        omega
      have hD_u_lt : ∀ (ℓ : Fin (numLayers - 1)) (a : Fin m),
          1 + ℓ.val * (s - 1) + a.val < snkIdx := fun ℓ a => by
        have h1 : ℓ.val * (s - 1) + a.val < (ℓ.val + 1) * (s - 1) :=
          calc ℓ.val * (s - 1) + a.val
              < ℓ.val * (s - 1) + (s - 1) := Nat.add_lt_add_left a.isLt _
            _ = (ℓ.val + 1) * (s - 1) := by ring
        have h2 : (ℓ.val + 1) * (s - 1) ≤ numLayers * (s - 1) :=
          Nat.mul_le_mul_right (s - 1) (by have := ℓ.isLt; omega)
        dsimp only [snkIdx, m]
        omega
      have hD_v_lt : ∀ (ℓ : Fin (numLayers - 1)) (b : Fin m),
          1 + (ℓ.val + 1) * (s - 1) + b.val < snkIdx := fun ℓ b => by
        have h1 : (ℓ.val + 1) * (s - 1) + b.val < (ℓ.val + 2) * (s - 1) :=
          calc (ℓ.val + 1) * (s - 1) + b.val
              < (ℓ.val + 1) * (s - 1) + (s - 1) := Nat.add_lt_add_left b.isLt _
            _ = (ℓ.val + 2) * (s - 1) := by ring
        have h2 : (ℓ.val + 2) * (s - 1) ≤ numLayers * (s - 1) :=
          Nat.mul_le_mul_right (s - 1) (by have := ℓ.isLt; omega)
        dsimp only [snkIdx, m]
        omega
      have hC_u_lt : ∀ b : Fin m, 1 + (numLayers - 1) * (s - 1) + b.val < snkIdx := fun b => by
        have h1 : (numLayers - 1) * (s - 1) + b.val < numLayers * (s - 1) :=
          calc (numLayers - 1) * (s - 1) + b.val
              < (numLayers - 1) * (s - 1) + (s - 1) := Nat.add_lt_add_left b.isLt _
            _ = numLayers * (s - 1) := by
                have hnum : (numLayers - 1 + 1) * (s - 1) = numLayers * (s - 1) := by
                  congr 1; dsimp only [numLayers]; omega
                rw [← hnum]; ring
        dsimp only [snkIdx, m]
        omega
      have hwf_edges_P : ∀ e ∈ edgesP, e.u < e.v ∧ e.v < snkIdx + 1 := by
        intro e he
        dsimp only [edgesP] at he
        rw [List.mem_append, List.mem_append] at he
        rcases he with (hb | hd_m) | hc
        · simp only [rdc1BEdges, List.mem_map, List.mem_finRange] at hb
          rcases hb with ⟨a, _, rfl⟩
          have h1 := hB_lt a
          exact ⟨by dsimp; omega, by dsimp; omega⟩
        · simp only [rdc1DEdges, List.mem_flatMap, List.mem_map, List.mem_finRange] at hd_m
          rcases hd_m with ⟨ℓ, _, a, _, b, _, rfl⟩
          have hlt : 1 + ℓ.val * (s - 1) + a.val < 1 + (ℓ.val + 1) * (s - 1) + b.val := by
            have h1 : ℓ.val * (s - 1) + a.val < (ℓ.val + 1) * (s - 1) :=
              calc ℓ.val * (s - 1) + a.val
                  < ℓ.val * (s - 1) + (s - 1) := Nat.add_lt_add_left a.isLt _
                _ = (ℓ.val + 1) * (s - 1) := by ring
            omega
          have hlt_snk := hD_v_lt ℓ b
          exact ⟨hlt, by dsimp; omega⟩
        · simp only [rdc1CEdges, List.mem_map, List.mem_finRange] at hc
          rcases hc with ⟨b, _, rfl⟩
          have hlt := hC_u_lt b
          dsimp only [snkIdx, m] at hlt ⊢
          exact ⟨hlt, by omega⟩
      have hwf_edges : ∀ e ∈ P.edges, e.u < e.v ∧ e.v < P.numVerts := by
        intro e he
        rw [hP_def] at he ⊢
        exact hwf_edges_P e he
      have hwf : P.WellFormed = true := by
        rw [LinearABP.WellFormed, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          decide_eq_true_eq, List.all_eq_true]
        refine ⟨⟨by rw [hP_def]; dsimp; omega, by rw [hP_def]; dsimp; omega⟩, fun e he => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact hwf_edges e he
      have hsnk_ne0 : snkIdx ≠ 0 := by omega
      have hhomP : P.IsHomog d := by
        refine ⟨hwf, by rw [hP_def]; simp, by rw [hP_def]; dsimp only [snkIdx]; simp,
            fun v hv => ?_, fun e he => ?_⟩
        · rw [hP_def] at hv ⊢
          dsimp only at hv ⊢
          by_cases hv0 : v = 0
          · subst hv0; simp; omega
          · by_cases hvs : v < snkIdx
            · have hq : (v - 1) / m < numLayers := by
                rw [Nat.div_lt_iff_lt_mul hm_pos]
                have hvs' := hvs
                dsimp only [snkIdx] at hvs'
                omega
              have hle_d : (v - 1) / m + 1 ≤ d := by dsimp only [numLayers] at hq; omega
              simp only [hv0, hvs, ↓reduceIte]
              refine ⟨hle_d, ⟨fun h => False.elim (Nat.succ_ne_zero _ h), fun h => False.elim h⟩,
                ⟨fun h => ?_, fun h => False.elim (Nat.lt_irrefl v (h ▸ hvs))⟩⟩
              dsimp only [numLayers] at hq
              omega
            · have hveq : v = snkIdx := by omega
              subst hveq
              simp only [hsnk_ne0, lt_self_iff_false, ↓reduceIte]
              exact ⟨le_refl d, ⟨fun h => absurd h (by omega), fun h => False.elim h⟩,
                trivial⟩
        · rw [hP_def] at he ⊢
          dsimp only at he ⊢
          dsimp only [edgesP] at he
          rw [List.mem_append, List.mem_append] at he
          rcases he with (hb | hd_m) | hc
          · simp only [rdc1BEdges, List.mem_map, List.mem_finRange] at hb
            rcases hb with ⟨a, _, rfl⟩
            have h1 := hB_lt a
            have hdiv : (1 + a.val - 1) / m = 0 := by
              rw [Nat.add_sub_cancel_left]; exact Nat.div_eq_of_lt a.isLt
            dsimp only [m] at hdiv ⊢
            simp only [h1, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, hdiv]
          · simp only [rdc1DEdges, List.mem_flatMap, List.mem_map, List.mem_finRange] at hd_m
            rcases hd_m with ⟨ℓ, _, a, _, b, _, rfl⟩
            have hu_lt := hD_u_lt ℓ a
            have hv_lt := hD_v_lt ℓ b
            have hdiv1 : (1 + ℓ.val * (s - 1) + a.val - 1) / (s - 1) = ℓ.val := by
              have hsub : 1 + ℓ.val * (s - 1) + a.val - 1 = a.val + (s - 1) * ℓ.val := by
                calc 1 + ℓ.val * (s - 1) + a.val - 1 = ℓ.val * (s - 1) + a.val := by omega
                  _ = a.val + (s - 1) * ℓ.val := by ring
              rw [hsub, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
            have hdiv2 : (1 + (ℓ.val + 1) * (s - 1) + b.val - 1) / (s - 1) = ℓ.val + 1 := by
              have hsub : 1 + (ℓ.val + 1) * (s - 1) + b.val - 1 = b.val + (s - 1) * (ℓ.val + 1) := by
                calc 1 + (ℓ.val + 1) * (s - 1) + b.val - 1 =
                      (ℓ.val + 1) * (s - 1) + b.val := by omega
                  _ = b.val + (s - 1) * (ℓ.val + 1) := by ring
              rw [hsub, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
            dsimp only [m]
            simp [hv_lt, hu_lt, hdiv1, hdiv2]
          · simp only [rdc1CEdges, List.mem_map, List.mem_finRange] at hc
            rcases hc with ⟨b, _, rfl⟩
            have hu_lt := hC_u_lt b
            have hdiv : (1 + (numLayers - 1) * (s - 1) + b.val - 1) / (s - 1) = numLayers - 1 := by
              have hsub :
                  1 + (numLayers - 1) * (s - 1) + b.val - 1 =
                    b.val + (s - 1) * (numLayers - 1) := by
                calc 1 + (numLayers - 1) * (s - 1) + b.val - 1 =
                      (numLayers - 1) * (s - 1) + b.val := by omega
                  _ = b.val + (s - 1) * (numLayers - 1) := by ring
              rw [hsub, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
            dsimp only [snkIdx, m] at hu_lt ⊢
            simp only [hu_lt, hdiv, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
              lt_self_iff_false]
            dsimp only [numLayers]
            omega
      have hwidthP : P.width d ≤ m := by
        unfold LinearABP.width
        refine foldl_max_le_of_forall _ _ 0 m (Nat.zero_le m) fun ℓ hℓ => ?_
        rw [List.mem_map] at hℓ
        obtain ⟨kℓ, hkℓ, rfl⟩ := hℓ
        have hkℓ_lt : kℓ < d - 1 := List.mem_range.mp hkℓ
        unfold LinearABP.layerCount
        rw [hP_def]
        dsimp only
        have hsub :
            (List.range (snkIdx + 1)).filter (fun v =>
              decide ((if v = 0 then 0 else if v < snkIdx then (v - 1) / m + 1 else d) = kℓ + 1)) ⊆
              (List.finRange m).map (fun b : Fin m => 1 + kℓ * m + b.val) := by
          intro v hv
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
          have hv0 : v ≠ 0 := by intro h; subst h; simp at hv
          have hvs : v < snkIdx := by
            by_contra hnot
            simp only [hv0, hnot, ↓reduceIte] at hv
            omega
          simp only [hv0, hvs, ↓reduceIte] at hv
          have hdiv : (v - 1) / m = kℓ := by omega
          have hrem : (v - 1) % m < m := Nat.mod_lt _ hm_pos
          refine List.mem_map.mpr ⟨⟨(v - 1) % m, hrem⟩, List.mem_finRange _, ?_⟩
          have hdm := Nat.div_add_mod (v - 1) m
          dsimp
          rw [hdiv, Nat.mul_comm m kℓ] at hdm
          omega
        calc ((List.range (snkIdx + 1)).filter _).length
            = (((List.range (snkIdx + 1)).filter _).toFinset).card :=
              (List.toFinset_card_of_nodup ((List.nodup_range).filter _)).symm
          _ ≤ (((List.finRange m).map (fun b : Fin m => 1 + kℓ * m + b.val)).toFinset).card := by
              refine Finset.card_le_card fun x hx => ?_
              rw [List.mem_toFinset] at hx ⊢
              exact hsub hx
          _ ≤ ((List.finRange m).map (fun b : Fin m => 1 + kℓ * m + b.val)).length :=
              List.toFinset_card_le _
          _ = m := by simp [List.length_finRange]
      have hvertsP : P.numVerts ≤ (d - 1) * m + 2 := by
        rw [hP_def]; dsimp only [snkIdx, numLayers]; omega
      let valAt := fun v =>
        (evalLinearABPVerts 0 edgesP MvPolynomial.C MvPolynomial.X (snkIdx + 1)).getD v 0
      have hwf_edges_u : ∀ e ∈ edgesP, e.u < e.v := fun e he => (hwf_edges_P e he).1
      have hsrc_val : valAt 0 = 1 := by
        dsimp only [valAt]
        rw [evalLinearABPVerts_getD_step_of_wf 0 edgesP hwf_edges_u MvPolynomial.C MvPolynomial.X
          (Nat.zero_lt_succ snkIdx)]
        have hnil : edgesP.filter (fun e => e.v == 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hbeq
          simp only [beq_iff_eq] at hbeq
          have hlt := hwf_edges_u e he
          rw [hbeq] at hlt
          omega
        rw [hnil]
        simp
      have hlayer_val : ∀ (ℓ : Nat) (hℓ : ℓ < numLayers) (b : Fin m),
          valAt (1 + ℓ * m + b.val) =
            (detBlockB M 1 m hrm * (detBlockD M 1 m hrm) ^ ℓ) 0 b := by
        intro ℓ
        induction ℓ with
        | zero =>
            intro _ b
            have h1_lt : 1 + 0 * m + b.val < snkIdx + 1 := by
              have hlt := hB_lt b
              dsimp only [m] at hlt ⊢
              omega
            dsimp only [valAt]
            rw [evalLinearABPVerts_getD_step_of_wf 0 edgesP hwf_edges_u MvPolynomial.C MvPolynomial.X
              h1_lt]
            have hne0 : 1 + 0 * m + b.val ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, zero_add]
            have hd_nil : (rdc1DEdges M hrm numLayers).filter
                (fun e => e.v == 1 + 0 * m + b.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he hbeq
              simp only [rdc1DEdges, List.mem_flatMap, List.mem_map, List.mem_finRange] at he
              rcases he with ⟨ℓ', _, a, _, b', _, rfl⟩
              simp only [beq_iff_eq] at hbeq
              have hm_le : s - 1 ≤ (ℓ'.val + 1) * (s - 1) :=
                Nat.le_mul_of_pos_left (s - 1) (Nat.succ_pos _)
              have hb_lt : b.val < s - 1 := b.isLt
              dsimp only [m] at hbeq
              omega
            have hc_nil : (rdc1CEdges M hrm numLayers).filter
                (fun e => e.v == 1 + 0 * m + b.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he hbeq
              simp only [rdc1CEdges, List.mem_map, List.mem_finRange] at he
              rcases he with ⟨b', _, rfl⟩
              simp only [beq_iff_eq] at hbeq
              have hm_le : s - 1 ≤ numLayers * (s - 1) := by
                have := Nat.mul_le_mul_right (s - 1)
                  (by dsimp only [numLayers]; omega : 1 ≤ numLayers)
                simpa [Nat.one_mul] using this
              have hb_lt : b.val < s - 1 := b.isLt
              dsimp only [m] at hbeq
              omega
            dsimp only [edgesP]
            rw [List.filter_append, List.filter_append, hd_nil, hc_nil, List.append_nil,
              List.append_nil]
            have hb_fil : (rdc1BEdges M hrm).filter (fun e => e.v == 1 + 0 * m + b.val) =
                [{ u := 0, v := 1 + b.val, weights := detBlockBLin M 1 m hrm 0 b }] := by
              rw [rdc1BEdges, List.filter_map]
              have hfb :
                  (List.finRange m).filter (fun a => decide (1 + a.val = 1 + 0 * m + b.val)) =
                  [b] :=
                list_filter_eq_singleton_c (List.finRange m) _ b (List.nodup_finRange m)
                  (List.mem_finRange b) fun a _ => by
                    simp only [decide_eq_true_eq]
                    exact ⟨fun h => Fin.ext (by omega), fun h => by subst h; simp⟩
              have hcongr :
                  (List.finRange m).filter ((fun e : LinearABPEdge F n =>
                    e.v == 1 + 0 * m + b.val) ∘ fun a =>
                      { u := 0, v := 1 + a.val, weights := detBlockBLin M 1 m hrm 0 a }) =
                  (List.finRange m).filter (fun a => decide (1 + a.val = 1 + 0 * m + b.val)) :=
                List.filter_congr fun a _ => by
                  dsimp only [Function.comp_def]
                  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
              rw [hcongr, hfb, List.map_singleton]
            rw [hb_fil, List.map_singleton, List.sum_singleton]
            have h0v :
                (evalLinearABPVerts 0 edgesP MvPolynomial.C MvPolynomial.X (snkIdx + 1)).getD 0 0 =
                  1 := hsrc_val
            rw [h0v, one_mul, pow_zero, Matrix.mul_one]
            simp [LinearABPEdge.eval, detBlockB, detBlockBLin, linFormPoly]
        | succ ℓ ih =>
            intro hℓ b
            have hlt_num : 1 + (ℓ + 1) * m + b.val < snkIdx + 1 := by
              have hℓ_fin : ℓ < numLayers - 1 := by omega
              have hlt := hD_v_lt ⟨ℓ, hℓ_fin⟩ b
              dsimp at hlt
              dsimp only [m]
              omega
            dsimp only [valAt]
            rw [evalLinearABPVerts_getD_step_of_wf 0 edgesP hwf_edges_u MvPolynomial.C MvPolynomial.X
              hlt_num]
            have hne0 : 1 + (ℓ + 1) * m + b.val ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, zero_add]
            have hb_nil : (rdc1BEdges M hrm).filter
                (fun e => e.v == 1 + (ℓ + 1) * m + b.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he hbeq
              simp only [rdc1BEdges, List.mem_map, List.mem_finRange] at he
              rcases he with ⟨a, _, rfl⟩
              simp only [beq_iff_eq] at hbeq
              have hm_le : m ≤ (ℓ + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
              have ha_lt : a.val < m := a.isLt
              omega
            have hc_nil : (rdc1CEdges M hrm numLayers).filter
                (fun e => e.v == 1 + (ℓ + 1) * m + b.val) = [] := by
              rw [List.filter_eq_nil_iff]
              intro e he hbeq
              simp only [rdc1CEdges, List.mem_map, List.mem_finRange] at he
              rcases he with ⟨b', _, rfl⟩
              simp only [beq_iff_eq] at hbeq
              have h1 : (ℓ + 1) * (s - 1) + b.val < (ℓ + 2) * (s - 1) :=
                calc (ℓ + 1) * (s - 1) + b.val
                    < (ℓ + 1) * (s - 1) + (s - 1) := Nat.add_lt_add_left b.isLt _
                  _ = (ℓ + 2) * (s - 1) := by ring
              have h2 : (ℓ + 2) * (s - 1) ≤ numLayers * (s - 1) :=
                Nat.mul_le_mul_right (s - 1) (by omega)
              dsimp only [m] at hbeq
              omega
            dsimp only [edgesP]
            rw [List.filter_append, List.filter_append, hb_nil, hc_nil, List.nil_append,
              List.append_nil]
            have hℓ_fin : ℓ < numLayers - 1 := by omega
            have hd_fil : (rdc1DEdges M hrm numLayers).filter
                  (fun e => e.v == 1 + (ℓ + 1) * m + b.val) =
                (List.finRange m).map fun a =>
                  { u := 1 + ℓ * m + a.val
                    v := 1 + (ℓ + 1) * m + b.val
                    weights := detBlockDLin M 1 m hrm a b } := by
              rw [rdc1DEdges, List.filter_flatMap]
              have hinner : ∀ ℓ' : Fin (numLayers - 1),
                  (((List.finRange m).flatMap fun a =>
                    (List.finRange m).map fun b' =>
                      ({ u := 1 + ℓ'.val * m + a.val
                         v := 1 + (ℓ'.val + 1) * m + b'.val
                         weights := detBlockDLin M 1 m hrm a b' } : LinearABPEdge F n)).filter
                    (fun e => e.v == 1 + (ℓ + 1) * m + b.val)) =
                  if ℓ'.val = ℓ then
                    (List.finRange m).map fun a =>
                      { u := 1 + ℓ * m + a.val
                        v := 1 + (ℓ + 1) * m + b.val
                        weights := detBlockDLin M 1 m hrm a b }
                  else [] := by
                intro ℓ'
                by_cases hℓ' : ℓ'.val = ℓ
                · simp only [hℓ', ↓reduceIte, List.filter_flatMap]
                  have ha_eq : ∀ a : Fin m,
                      ((List.finRange m).map fun b' =>
                        ({ u := 1 + ℓ * m + a.val
                           v := 1 + (ℓ + 1) * m + b'.val
                           weights := detBlockDLin M 1 m hrm a b' } :
                          LinearABPEdge F n)).filter
                        (fun e => e.v == 1 + (ℓ + 1) * m + b.val) =
                      [{ u := 1 + ℓ * m + a.val
                         v := 1 + (ℓ + 1) * m + b.val
                         weights := detBlockDLin M 1 m hrm a b }] := by
                    intro a
                    rw [List.filter_map]
                    have hfb :
                        (List.finRange m).filter (fun b' =>
                          decide (1 + (ℓ + 1) * m + b'.val = 1 + (ℓ + 1) * m + b.val)) =
                        [b] :=
                      list_filter_eq_singleton_c (List.finRange m) _ b (List.nodup_finRange m)
                        (List.mem_finRange b) fun b' _ => by
                          simp only [decide_eq_true_eq]
                          exact ⟨fun h => Fin.ext (by omega), fun h => by subst h; rfl⟩
                    have hfil_congr :
                        (List.finRange m).filter ((fun e => e.v == 1 + (ℓ + 1) * m + b.val) ∘
                          fun b' => ({ u := 1 + ℓ * m + a.val
                                       v := 1 + (ℓ + 1) * m + b'.val
                                       weights := detBlockDLin M 1 m hrm a b' } :
                            LinearABPEdge F n)) =
                        (List.finRange m).filter (fun b' =>
                          decide (1 + (ℓ + 1) * m + b'.val = 1 + (ℓ + 1) * m + b.val)) :=
                      List.filter_congr fun b' _ => by
                        dsimp only [Function.comp_def]
                        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
                    rw [hfil_congr, hfb, List.map_singleton]
                  rw [List.flatMap_congr (fun a _ => ha_eq a)]
                  clear ha_eq
                  induction (List.finRange m) with
                  | nil => simp
                  | cons x xs ih_x => simp [List.flatMap_cons, ih_x]
                · simp only [hℓ', ↓reduceIte, List.filter_eq_nil_iff]
                  intro e he hbeq
                  rcases List.mem_flatMap.mp he with ⟨a, _, h2⟩
                  rcases List.mem_map.mp h2 with ⟨b', _, rfl⟩
                  simp only [beq_iff_eq] at hbeq
                  have hmod : (1 + (ℓ'.val + 1) * m + b'.val - 1) / m =
                      (1 + (ℓ + 1) * m + b.val - 1) / m :=
                    congrArg (· / m) (congrArg (· - 1) hbeq)
                  have hs1 : 1 + (ℓ'.val + 1) * m + b'.val - 1 = b'.val + m * (ℓ'.val + 1) := by
                    calc 1 + (ℓ'.val + 1) * m + b'.val - 1 =
                          (ℓ'.val + 1) * m + b'.val := by omega
                      _ = b'.val + m * (ℓ'.val + 1) := by ring
                  have hs2 : 1 + (ℓ + 1) * m + b.val - 1 = b.val + m * (ℓ + 1) := by
                    calc 1 + (ℓ + 1) * m + b.val - 1 = (ℓ + 1) * m + b.val := by omega
                      _ = b.val + m * (ℓ + 1) := by ring
                  rw [hs1, hs2, Nat.add_mul_div_left _ _ hm_pos, Nat.add_mul_div_left _ _ hm_pos,
                    Nat.div_eq_of_lt b'.isLt, Nat.div_eq_of_lt b.isLt] at hmod
                  omega
              rw [List.flatMap_congr (fun ℓ' _ => hinner ℓ')]
              let target : Fin (numLayers - 1) := ⟨ℓ, hℓ_fin⟩
              have hsum_single : ∀ (xs : List (Fin (numLayers - 1))),
                  xs.Nodup → target ∈ xs →
                  (xs.flatMap fun ℓ' =>
                    if ℓ'.val = ℓ then
                      (List.finRange m).map fun a =>
                        ({ u := 1 + ℓ * m + a.val
                           v := 1 + (ℓ + 1) * m + b.val
                           weights := detBlockDLin M 1 m hrm a b } : LinearABPEdge F n)
                    else []) =
                  (List.finRange m).map fun a =>
                    ({ u := 1 + ℓ * m + a.val
                       v := 1 + (ℓ + 1) * m + b.val
                       weights := detBlockDLin M 1 m hrm a b } : LinearABPEdge F n) := by
                intro xs hnd hmem
                induction xs with
                | nil => cases hmem
                | cons x xs' ih_xs =>
                    rw [List.flatMap_cons]
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · have hrest : xs'.flatMap (fun ℓ' =>
                          if ℓ'.val = target.val then
                            (List.finRange m).map fun a =>
                              ({ u := 1 + target.val * m + a.val
                                 v := 1 + (target.val + 1) * m + b.val
                                 weights := detBlockDLin M 1 m hrm a b } :
                                LinearABPEdge F n)
                          else []) = [] := by
                        rw [List.flatMap_eq_nil_iff]
                        intro ℓ' hℓ'm
                        have hne : ℓ' ≠ target := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hℓ'm)
                        have hvne : ℓ'.val ≠ target.val := fun hv => hne (Fin.ext hv)
                        simp [hvne]
                      simp [target, hrest]
                    · have hne : x.val ≠ ℓ := fun hv =>
                        (List.nodup_cons.mp hnd).1 ((Fin.ext hv : x = target) ▸ hmem')
                      simp only [hne, ↓reduceIte, List.nil_append]
                      exact ih_xs (List.nodup_cons.mp hnd).2 hmem'
              exact hsum_single (List.finRange (numLayers - 1)) (List.nodup_finRange _)
                (List.mem_finRange target)
            rw [hd_fil, List.map_map]
            dsimp only [Function.comp_def]
            have hsum_m :
                ((List.finRange m).map (fun a =>
                  (evalLinearABPVerts 0 edgesP MvPolynomial.C MvPolynomial.X (snkIdx + 1)).getD
                    (1 + ℓ * m + a.val) 0 *
                    ({ u := 1 + ℓ * m + a.val
                       v := 1 + (ℓ + 1) * m + b.val
                       weights := detBlockDLin M 1 m hrm a b } : LinearABPEdge F n).eval
                      MvPolynomial.C MvPolynomial.X)).sum =
                ∑ a : Fin m,
                  (detBlockB M 1 m hrm * (detBlockD M 1 m hrm) ^ ℓ) 0 a *
                    detBlockD M 1 m hrm a b := by
              rw [← Fin.sum_univ_def]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hiha := ih (Nat.lt_of_succ_lt hℓ) a
              dsimp only [valAt] at hiha
              rw [hiha, LinearABPEdge.eval_mvPoly, detBlockD_eq_linFormPoly]
            rw [hsum_m, pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      have hsnk_val : valAt snkIdx = f := by
        dsimp only [valAt]
        rw [evalLinearABPVerts_getD_step_of_wf 0 edgesP hwf_edges_u MvPolynomial.C MvPolynomial.X
          (Nat.lt_succ_self snkIdx)]
        have hne0 : snkIdx ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, zero_add]
        have hb_nil : (rdc1BEdges M hrm).filter (fun e => e.v == snkIdx) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hbeq
          simp only [rdc1BEdges, List.mem_map, List.mem_finRange] at he
          rcases he with ⟨a, _, rfl⟩
          simp only [beq_iff_eq] at hbeq
          have hlt := hB_lt a
          dsimp only [m] at hlt
          omega
        have hd_nil : (rdc1DEdges M hrm numLayers).filter (fun e => e.v == snkIdx) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hbeq
          simp only [rdc1DEdges, List.mem_flatMap, List.mem_map, List.mem_finRange] at he
          rcases he with ⟨ℓ, _, a, _, b, _, rfl⟩
          simp only [beq_iff_eq] at hbeq
          have hlt := hD_v_lt ℓ b
          dsimp only [m] at hlt
          omega
        dsimp only [edgesP]
        rw [List.filter_append, List.filter_append, hb_nil, hd_nil, List.nil_append, List.nil_append]
        have hc_fil : (rdc1CEdges M hrm numLayers).filter (fun e => e.v == snkIdx) =
            rdc1CEdges M hrm numLayers := by
          rw [List.filter_eq_self]
          intro e he
          simp only [rdc1CEdges, List.mem_map, List.mem_finRange] at he
          rcases he with ⟨b, _, rfl⟩
          dsimp only [snkIdx, m]
          simp
        rw [hc_fil]
        have hsum_c :
            ((rdc1CEdges M hrm numLayers).map (fun e =>
              (evalLinearABPVerts 0 edgesP MvPolynomial.C MvPolynomial.X (snkIdx + 1)).getD e.u 0 *
                e.eval MvPolynomial.C MvPolynomial.X)).sum =
            ∑ b : Fin m,
              (detBlockB M 1 m hrm * (detBlockD M 1 m hrm) ^ (d - 2)) 0 b *
                (-(detBlockC M 1 m hrm b 0)) := by
          rw [rdc1CEdges, List.map_map]
          dsimp only [Function.comp_def]
          rw [← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hihb := hlayer_val (numLayers - 1) (by dsimp [numLayers]; omega) b
          dsimp only [valAt] at hihb
          rw [show 1 + (numLayers - 1) * (s - 1) + b.val = 1 + (numLayers - 1) * m + b.val from
            rfl, hihb, show numLayers - 1 = d - 2 by dsimp [numLayers]; omega]
          congr 1
          simp only [LinearABPEdge.eval, detBlockC, Matrix.of_apply, detBlockCLin, linFormPoly,
            map_neg, neg_mul, Finset.sum_neg_distrib]
        rw [Nat.succ_eq_add_one] at *
        have hsum_c' :
            (List.map (fun e =>
              (evalLinearABPVerts 0 edgesP MvPolynomial.C MvPolynomial.X (snkIdx + 1)).getD e.u 0 *
                e.eval MvPolynomial.C MvPolynomial.X) (rdc1CEdges M hrm numLayers)).sum = _ :=
          hsum_c
        rw [hsum_c']
        have hneg_sum :
            (∑ b : Fin m,
              (detBlockB M 1 m hrm * (detBlockD M 1 m hrm) ^ (d - 2)) 0 b *
                -(detBlockC M 1 m hrm b 0)) =
            -(detBlockB M 1 m hrm * (detBlockD M 1 m hrm) ^ (d - 2) *
              detBlockC M 1 m hrm) 0 0 := by
          rw [Matrix.mul_apply]
          simp only [mul_neg, Finset.sum_neg_distrib]
        rw [hneg_sum, ← hf_eq]
      have hsnk_val_P : P.toMvPoly = f := by
        unfold LinearABP.toMvPoly LinearABP.evalRing
        rw [hP_def]
        exact hsnk_val
      exact ⟨P, hhomP, hwidthP, hvertsP, hsnk_val_P⟩

/-- **Field-Universal `Theorem 3.1` from Rank `s - 1` Constant Matrix (`ckv24_thm3_1_of_rank_sub_one`):**
Over any `[Field F]`, any `s × s` determinantal representation `M` of degree-`d` homogeneous `f`
with `M.constPart.rank = s - 1` (`1 ≤ d`, `1 ≤ s`) yields a homogeneous `LinearABP` of depth `d`,
width `≤ s - 1`, and at most `(d - 1) * (s - 1) + 2` vertices. -/
theorem ckv24_thm3_1_of_rank_sub_one {F : Type} [Field F] {n s d : Nat}
    (hs : 1 ≤ s) (hd : 1 ≤ d) (M : DetMatrix F n s) (hrk : M.constPart.rank = s - 1)
    {f : MvPolynomial (Fin n) F} (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    ∃ P : LinearABP F n,
      P.IsHomog d ∧ P.width d ≤ s - 1 ∧ P.numVerts ≤ (d - 1) * (s - 1) + 2 ∧ P.toMvPoly = f := by
  have hf0 : MvPolynomial.eval 0 M.detPoly = 0 := by
    rw [hf]; exact eval_zero_of_isHomogeneous hhom hd
  have hnf := rRegularDetNormalForm M hf0
  obtain ⟨_, _, P_c, Q_c, _, hreg, hdet⟩ := hnf
  have hr1 : s - M.constPart.rank = 1 := by omega
  rw [hr1] at hreg
  exact ckv24_thm3_1_rdc1_width_s_sub_1 hs hd (M.mulConst P_c Q_c) hreg (hdet.trans hf) hhom

end PNP.CKV24RegularDetNormalFormAndWidthCore
