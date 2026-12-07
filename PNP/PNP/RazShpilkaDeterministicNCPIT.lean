/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import PNP.NonCommutativeFormulaAndABPCore

/-!
# Deterministic Non-Commutative PIT via Raz–Shpilka Layer-by-Layer Elimination

This module formalizes the deterministic white-box polynomial identity testing (PIT) algorithm of
Raz and Shpilka (*Comput. Complex.* 2005) for homogeneous non-commutative algebraic branching
programs (`HomogNCABP`) and non-commutative arithmetic formulas (`NCFormula`) over any field `F`:

* **Row-Space Linear Algebra**: Vector operations (`vecZero`, `vecAdd`, `vecScale`,
  `vecSubScaled`), matrix multiplication (`matMul`, `vecMatMul`, `matVecMul`), and explicit
  finite linear spans (`vecLinComb`, `InVecSpan`) linked to `Submodule.span F`.
* **Pivot-Normalized Echelon Basis (`PivotBasis`)**: Incremental Gaussian elimination maintaining
  strictly increasing pivot coordinates with leading zeros and unit pivots (`ValidBasis`),
  proving `ValidBasis.length_le` (`B.length ≤ W`), linear independence
  (`ValidBasis.linearIndependent`), and `reduceVec_eq_zero_iff_inVecSpan`.
* **Raz–Shpilka Layer-by-Layer Propagation**: `razShpilkaBasisStep`, `razShpilkaLayerBases`,
  and `razShpilkaZeroTest`, with exact reachable-span invariant `raz_shpilka_basis_invariant` and
  completeness/soundness theorem `raz_shpilka_ncabp_zero_iff` over arbitrary `[Field F]`.
* **Exact Field-Operation Complexity**: Instrumented `razShpilkaZeroTestCounted` matching
  `razShpilkaZeroTest` identically while bounding exact arithmetic operations by
  `O(d * n * W^3)` (`raz_shpilka_opCount_bound` and `raz_shpilka_opCount_cubic_le`).
* **Matrix-Checkable Certificate (`RazShpilkaZeroCert`)**: Polynomial-size certificate verified
  purely by `W × W` matrix multiplication (`RazShpilkaZeroCert.Valid`,
  `RazShpilkaZeroCert.check`), plus deterministic construction `razShpilkaBuildCert`.
* **Deterministic `NCFormula` PIT**: `ncFormulaZeroTest` and `ncFormulaEquivTest` via
  `ncFormulaToHomogNCABP`, running in polynomial time `O((n + 1) * size^7)`.

## Prior art and references

* Ran Raz and Amir Shpilka (2005), *Deterministic polynomial identity testing in non-commutative
  models*, Computational Complexity 14(1):1–19.
* Pavel Hrubeš and Iddo Tzameret (2015), *Short proofs for determinant identities*,
  SIAM J. Comput. 44(2):340–383.
* Fu Li, Iddo Tzameret, and Zhengyu Wang (2018), *Non-commutative formulas and their
  applications in propositional proof complexity*, SIAM J. Comput. 47(3):1164–1200.
-/

namespace PNP.RazShpilkaDeterministicNCPIT

open PNP.NonCommutativeFormulaAndABP
open scoped BigOperators

/-! ## Section 1: Row-Space Vector and Matrix Operations -/

/-- The zero vector of length `W`. -/
def vecZero {R : Type*} [Zero R] {W : Nat} : Fin W → R :=
  fun _ => 0

/-- Componentwise addition of length-`W` vectors. -/
def vecAdd {R : Type*} [Add R] {W : Nat} (u v : Fin W → R) : Fin W → R :=
  fun j => u j + v j

/-- Scalar multiplication of a length-`W` vector. -/
def vecScale {R : Type*} [Mul R] {W : Nat} (c : R) (u : Fin W → R) : Fin W → R :=
  fun j => c * u j

/-- Single Gaussian elimination step `v - c • u`. -/
def vecSubScaled {R : Type*} [Ring R] {W : Nat} (v : Fin W → R) (c : R) (u : Fin W → R) :
    Fin W → R :=
  fun j => v j - c * u j

/-- Matrix multiplication of an `a × b` matrix by a `b × c` matrix. -/
def matMul {R : Type*} [Semiring R] {a b c : Nat}
    (X : Fin a → Fin b → R) (Y : Fin b → Fin c → R) : Fin a → Fin c → R :=
  fun i k => ∑ j : Fin b, X i j * Y j k

/-- Left multiplication of a row vector by an `a × b` matrix (`v ᵥ* X`). -/
def vecMatMul {R : Type*} [Semiring R] {a b : Nat}
    (v : Fin a → R) (X : Fin a → Fin b → R) : Fin b → R :=
  fun j => ∑ i : Fin a, v i * X i j

/-- Right multiplication of an `a × b` matrix by a column vector (`X *ᵥ v`). -/
def matVecMul {R : Type*} [Semiring R] {a b : Nat}
    (X : Fin a → Fin b → R) (v : Fin b → R) : Fin a → R :=
  fun i => ∑ j : Fin b, X i j * v j

/-- Coordinate access on `vecZero` yields `0`. -/
@[simp]
lemma vecZero_apply {R : Type*} [Zero R] {W : Nat} (j : Fin W) :
    (vecZero (R := R) (W := W)) j = 0 :=
  rfl

/-- Coordinatewise expansion of `vecAdd`. -/
@[simp]
lemma vecAdd_apply {R : Type*} [Add R] {W : Nat} (u v : Fin W → R) (j : Fin W) :
    vecAdd u v j = u j + v j :=
  rfl

/-- Coordinatewise expansion of `vecScale`. -/
@[simp]
lemma vecScale_apply {R : Type*} [Mul R] {W : Nat} (c : R) (u : Fin W → R) (j : Fin W) :
    vecScale c u j = c * u j :=
  rfl

/-- Coordinatewise expansion of `vecSubScaled`. -/
@[simp]
lemma vecSubScaled_apply {R : Type*} [Ring R] {W : Nat} (v : Fin W → R) (c : R)
    (u : Fin W → R) (j : Fin W) :
    vecSubScaled v c u j = v j - c * u j :=
  rfl

/-- Left identity law for `vecAdd` with `vecZero`. -/
@[simp]
lemma vecZero_add {R : Type*} [AddMonoid R] {W : Nat} (v : Fin W → R) :
    vecAdd vecZero v = v := by
  ext j
  simp

/-- Right identity law for `vecAdd` with `vecZero`. -/
@[simp]
lemma vecAdd_vecZero {R : Type*} [AddMonoid R] {W : Nat} (v : Fin W → R) :
    vecAdd v vecZero = v := by
  ext j
  simp

/-- Associativity of `vecAdd`. -/
lemma vecAdd_assoc {R : Type*} [AddSemigroup R] {W : Nat} (u v w : Fin W → R) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  ext j
  simp [add_assoc]

/-- Recombination identity `c • u + (v - c • u) = v`. -/
@[simp]
lemma vecScale_vecSubScaled_add {R : Type*} [Ring R] {W : Nat}
    (v u : Fin W → R) (c : R) :
    vecAdd (vecScale c u) (vecSubScaled v c u) = v := by
  ext j
  simp [add_sub_cancel]

/-- `HomogNCABP.stepRow M v` coincides definitionally with row-matrix multiplication `vecMatMul v M`. -/
lemma stepRow_eq_vecMatMul {R : Type*} [Semiring R] {W : Nat}
    (M : Fin W → Fin W → R) (v : Fin W → R) :
    HomogNCABP.stepRow M v = vecMatMul v M :=
  rfl

/-- `stepRow` maps `vecZero` to `vecZero`. -/
@[simp]
lemma stepRow_vecZero {R : Type*} [Semiring R] {W : Nat} (M : Fin W → Fin W → R) :
    HomogNCABP.stepRow M (vecZero (R := R) (W := W)) = vecZero := by
  ext v
  simp [HomogNCABP.stepRow]

/-- Additivity of `stepRow`. -/
lemma stepRow_vecAdd {R : Type*} [Semiring R] {W : Nat}
    (M : Fin W → Fin W → R) (u v : Fin W → R) :
    HomogNCABP.stepRow M (vecAdd u v) =
      vecAdd (HomogNCABP.stepRow M u) (HomogNCABP.stepRow M v) := by
  ext w
  simp [HomogNCABP.stepRow, add_mul, Finset.sum_add_distrib]

/-- Left-scaling linearity of `stepRow`. -/
lemma stepRow_vecScale {R : Type*} [Semiring R] {W : Nat}
    (M : Fin W → Fin W → R) (c : R) (u : Fin W → R) :
    HomogNCABP.stepRow M (vecScale c u) = vecScale c (HomogNCABP.stepRow M u) := by
  ext w
  simp [HomogNCABP.stepRow, mul_assoc, Finset.mul_sum]

/-- Dot product with `vecZero` on the left vanishes. -/
@[simp]
lemma dotVec_vecZero {R : Type*} [Semiring R] {W : Nat} (a : Fin W → R) :
    HomogNCABP.dotVec (vecZero (R := R) (W := W)) a = 0 := by
  simp [HomogNCABP.dotVec]

/-- Dot product with `vecZero` on the right vanishes. -/
@[simp]
lemma dotVec_vecZero_right {R : Type*} [Semiring R] {W : Nat} (v : Fin W → R) :
    HomogNCABP.dotVec v (vecZero (R := R) (W := W)) = 0 := by
  simp [HomogNCABP.dotVec]

/-- Left additivity of `dotVec`. -/
lemma dotVec_vecAdd {R : Type*} [Semiring R] {W : Nat} (u v a : Fin W → R) :
    HomogNCABP.dotVec (vecAdd u v) a = HomogNCABP.dotVec u a + HomogNCABP.dotVec v a := by
  simp [HomogNCABP.dotVec, add_mul, Finset.sum_add_distrib]

/-- Left scalar linearity of `dotVec`. -/
lemma dotVec_vecScale {R : Type*} [Semiring R] {W : Nat} (c : R) (u a : Fin W → R) :
    HomogNCABP.dotVec (vecScale c u) a = c * HomogNCABP.dotVec u a := by
  simp [HomogNCABP.dotVec, mul_assoc, Finset.mul_sum]

/-- Associativity of vector-matrix-matrix multiplication. -/
lemma vecMatMul_vecMatMul {R : Type*} [Semiring R] {a b c : Nat}
    (v : Fin a → R) (X : Fin a → Fin b → R) (Y : Fin b → Fin c → R) :
    vecMatMul (vecMatMul v X) Y = vecMatMul v (matMul X Y) := by
  ext k
  simp only [vecMatMul, matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_assoc _ _ _

/-- Adjointness of `vecMatMul` and `matVecMul` under `dotVec`. -/
lemma dotVec_vecMatMul {R : Type*} [Semiring R] {a b : Nat}
    (v : Fin a → R) (X : Fin a → Fin b → R) (y : Fin b → R) :
    HomogNCABP.dotVec (vecMatMul v X) y = HomogNCABP.dotVec v (matVecMul X y) := by
  simp only [HomogNCABP.dotVec, vecMatMul, matVecMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_assoc _ _ _

/-! ## Section 2: Explicit Finite Spans and Equivalence with `Submodule.span` -/

/-- Explicit finite linear combination of `(coeff, vector)` pairs in `Fin W → R`. -/
def vecLinComb {R : Type*} [Semiring R] {W : Nat} :
    List (R × (Fin W → R)) → (Fin W → R)
  | [] => vecZero
  | (c, u) :: rest => vecAdd (vecScale c u) (vecLinComb rest)

/-- Evaluation of an empty linear combination list yields `vecZero`. -/
@[simp]
lemma vecLinComb_nil {R : Type*} [Semiring R] {W : Nat} :
    vecLinComb ([] : List (R × (Fin W → R))) = vecZero :=
  rfl

/-- Unfolding rule for `vecLinComb` on a cons list. -/
@[simp]
lemma vecLinComb_cons {R : Type*} [Semiring R] {W : Nat}
    (p : R × (Fin W → R)) (rest : List (R × (Fin W → R))) :
    vecLinComb (p :: rest) = vecAdd (vecScale p.1 p.2) (vecLinComb rest) :=
  rfl

/-- Concatenating two linear combination lists adds their sums. -/
lemma vecLinComb_append {R : Type*} [Semiring R] {W : Nat}
    (t₁ t₂ : List (R × (Fin W → R))) :
    vecLinComb (t₁ ++ t₂) = vecAdd (vecLinComb t₁) (vecLinComb t₂) := by
  induction t₁ with
  | nil => simp
  | cons p rest ih =>
    simp [ih, vecAdd_assoc]

/-- Left-scaling all coefficients scales the linear combination sum. -/
lemma vecLinComb_map_scale {R : Type*} [Semiring R] {W : Nat}
    (c : R) (terms : List (R × (Fin W → R))) :
    vecLinComb (terms.map fun p => (c * p.1, p.2)) = vecScale c (vecLinComb terms) := by
  induction terms with
  | nil =>
    ext j
    simp
  | cons p rest ih =>
    ext j
    simp [ih, mul_add, mul_assoc]

/-- Applying `stepRow M` commutes with `vecLinComb`. -/
lemma vecLinComb_map_stepRow {R : Type*} [Semiring R] {W : Nat}
    (M : Fin W → Fin W → R) (terms : List (R × (Fin W → R))) :
    vecLinComb (terms.map fun p => (p.1, HomogNCABP.stepRow M p.2)) =
      HomogNCABP.stepRow M (vecLinComb terms) := by
  induction terms with
  | nil => simp
  | cons p rest ih =>
    simp [ih, stepRow_vecAdd, stepRow_vecScale]

/-- A linear combination of vectors orthogonal to `a` remains orthogonal to `a`. -/
lemma dotVec_vecLinComb_eq_zero {R : Type*} [Semiring R] {W : Nat}
    (terms : List (R × (Fin W → R))) (a : Fin W → R)
    (h : ∀ p ∈ terms, HomogNCABP.dotVec p.2 a = 0) :
    HomogNCABP.dotVec (vecLinComb terms) a = 0 := by
  induction terms with
  | nil => simp
  | cons p rest ih =>
    have hp : HomogNCABP.dotVec p.2 a = 0 := h p List.mem_cons_self
    have hrest : HomogNCABP.dotVec (vecLinComb rest) a = 0 :=
      ih fun q hq => h q (List.mem_cons_of_mem p hq)
    simp [dotVec_vecAdd, dotVec_vecScale, hp, hrest]

/-- Membership of `v` in the explicit `R`-linear span of a generator list `S : List (Fin W → R)`. -/
def InVecSpan {R : Type*} [Semiring R] {W : Nat}
    (S : List (Fin W → R)) (v : Fin W → R) : Prop :=
  ∃ terms : List (R × (Fin W → R)), (∀ p ∈ terms, p.2 ∈ S) ∧ vecLinComb terms = v

/-- Every generator in `S` belongs to `InVecSpan S`. -/
lemma inVecSpan_mem {R : Type*} [Semiring R] {W : Nat}
    {S : List (Fin W → R)} {u : Fin W → R} (hu : u ∈ S) : InVecSpan S u :=
  ⟨[(1, u)], by simp [hu], by ext j; simp⟩

/-- `vecZero` belongs to `InVecSpan S` for any list `S`. -/
lemma inVecSpan_zero {R : Type*} [Semiring R] {W : Nat} (S : List (Fin W → R)) :
    InVecSpan S (vecZero (R := R) (W := W)) :=
  ⟨[], by simp, rfl⟩

/-- `InVecSpan S` is closed under vector addition. -/
lemma inVecSpan_add {R : Type*} [Semiring R] {W : Nat}
    {S : List (Fin W → R)} {u v : Fin W → R}
    (hu : InVecSpan S u) (hv : InVecSpan S v) :
    InVecSpan S (vecAdd u v) := by
  rcases hu with ⟨t₁, ht₁, rfl⟩
  rcases hv with ⟨t₂, ht₂, rfl⟩
  refine ⟨t₁ ++ t₂, ?_, vecLinComb_append t₁ t₂⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact ht₁ p hp
  · exact ht₂ p hp

/-- `InVecSpan S` is closed under left scalar multiplication. -/
lemma inVecSpan_scale {R : Type*} [Semiring R] {W : Nat}
    {S : List (Fin W → R)} {u : Fin W → R} (c : R) (hu : InVecSpan S u) :
    InVecSpan S (vecScale c u) := by
  rcases hu with ⟨terms, hmem, rfl⟩
  refine ⟨terms.map fun p => (c * p.1, p.2), ?_, vecLinComb_map_scale c terms⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact hmem q hq

/-- `InVecSpan S` is closed under vector subtraction. -/
lemma inVecSpan_sub {R : Type*} [Ring R] {W : Nat}
    {S : List (Fin W → R)} {u v : Fin W → R}
    (hu : InVecSpan S u) (hv : InVecSpan S v) :
    InVecSpan S (fun j => u j - v j) := by
  have hneg : InVecSpan S (vecScale (-1) v) := inVecSpan_scale (-1) hv
  have hsum := inVecSpan_add hu hneg
  convert hsum using 1
  ext j
  simp [vecAdd, vecScale, sub_eq_add_neg]

/-- Monotonicity of `InVecSpan` under list inclusion. -/
lemma inVecSpan_of_subset {R : Type*} [Semiring R] {W : Nat}
    {S₁ S₂ : List (Fin W → R)} (hsub : ∀ u ∈ S₁, u ∈ S₂) {v : Fin W → R}
    (hv : InVecSpan S₁ v) : InVecSpan S₂ v := by
  rcases hv with ⟨terms, hmem, hcomb⟩
  exact ⟨terms, fun p hp => hsub p.2 (hmem p hp), hcomb⟩

/-- Transitivity of `InVecSpan`: if every vector of `S₁` lies in `InVecSpan S₂`, then
`InVecSpan S₁ ⊆ InVecSpan S₂`. -/
lemma inVecSpan_of_all_inSpan {R : Type*} [Semiring R] {W : Nat}
    {S₁ S₂ : List (Fin W → R)} (h : ∀ x ∈ S₁, InVecSpan S₂ x) {u : Fin W → R}
    (hu : InVecSpan S₁ u) : InVecSpan S₂ u := by
  rcases hu with ⟨terms, hmem, rfl⟩
  induction terms with
  | nil => exact inVecSpan_zero S₂
  | cons p rest ih =>
    exact inVecSpan_add (inVecSpan_scale p.1 (h p.2 (hmem p List.mem_cons_self)))
      (ih fun q hq => hmem q (List.mem_cons_of_mem p hq))

/-- Mapping `stepRow M` over generators preserves `InVecSpan`. -/
lemma inVecSpan_stepRow {R : Type*} [Semiring R] {W : Nat}
    (M : Fin W → Fin W → R) {S : List (Fin W → R)} {v : Fin W → R}
    (hv : InVecSpan S v) :
    InVecSpan (S.map (HomogNCABP.stepRow M)) (HomogNCABP.stepRow M v) := by
  rcases hv with ⟨terms, hmem, rfl⟩
  refine ⟨terms.map fun p => (p.1, HomogNCABP.stepRow M p.2), ?_, vecLinComb_map_stepRow M terms⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  exact List.mem_map_of_mem (hmem q hq)

/-- If every generator in `S` is orthogonal to `a`, then every vector in `InVecSpan S` is
orthogonal to `a`. -/
lemma dotVec_eq_zero_of_inVecSpan {R : Type*} [Semiring R] {W : Nat}
    {S : List (Fin W → R)} {a v : Fin W → R}
    (ha : ∀ u ∈ S, HomogNCABP.dotVec u a = 0) (hv : InVecSpan S v) :
    HomogNCABP.dotVec v a = 0 := by
  rcases hv with ⟨terms, hmem, rfl⟩
  exact dotVec_vecLinComb_eq_zero terms a fun p hp => ha p.2 (hmem p hp)

/-- `InVecSpan S v` agrees exactly with membership in Mathlib's `Submodule.span R {u | u ∈ S}`. -/
theorem inVecSpan_iff_mem_submodule_span {R : Type*} [Ring R] {W : Nat}
    (S : List (Fin W → R)) (v : Fin W → R) :
    InVecSpan S v ↔ v ∈ Submodule.span R {u : Fin W → R | u ∈ S} := by
  constructor
  · rintro ⟨terms, hmem, rfl⟩
    induction terms with
    | nil =>
      change vecZero ∈ Submodule.span R _
      have hz : (vecZero (R := R) (W := W)) = 0 := rfl
      rw [hz]
      exact Submodule.zero_mem _
    | cons p rest ih =>
      have hrest : vecLinComb rest ∈ Submodule.span R _ :=
        ih fun q hq => hmem q (List.mem_cons_of_mem p hq)
      have hp : p.2 ∈ Submodule.span R {u : Fin W → R | u ∈ S} :=
        Submodule.subset_span (hmem p List.mem_cons_self)
      have hadd : vecAdd (vecScale p.1 p.2) (vecLinComb rest) = p.1 • p.2 + vecLinComb rest := rfl
      rw [vecLinComb_cons, hadd]
      exact Submodule.add_mem _ (Submodule.smul_mem _ p.1 hp) hrest
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro u hu
      exact inVecSpan_mem hu
    · exact inVecSpan_zero S
    · intro x y _ _ hx hy
      exact inVecSpan_add hx hy
    · intro c x _ hx
      exact inVecSpan_scale c hx

/-- Indexed linear combination form of `InVecSpan`. -/
lemma inVecSpan_iff_exists_fin_coeffs {R : Type*} [Semiring R] {W : Nat}
    (S : List (Fin W → R)) (v : Fin W → R) :
    InVecSpan S v ↔ ∃ α : Fin S.length → R,
      v = fun j => ∑ k : Fin S.length, α k * S[k] j := by
  constructor
  · rintro ⟨terms, hmem, rfl⟩
    induction terms with
    | nil =>
      refine ⟨fun _ => 0, by ext j; simp⟩
    | cons p rest ih =>
      obtain ⟨α, hα⟩ := ih fun q hq => hmem q (List.mem_cons_of_mem p hq)
      have hp : p.2 ∈ S := hmem p List.mem_cons_self
      rw [List.mem_iff_getElem] at hp
      rcases hp with ⟨idx, hidx, hidxeq⟩
      let k₀ : Fin S.length := ⟨idx, hidx⟩
      refine ⟨fun k => (if k = k₀ then p.1 else 0) + α k, ?_⟩
      ext j
      simp only [vecLinComb_cons, vecAdd_apply, vecScale_apply, hα, add_mul,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · simp [k₀, hidxeq]
      · intro k _ hk
        simp [hk]
      · intro h
        exact (h (Finset.mem_univ k₀)).elim
  · rintro ⟨α, rfl⟩
    induction S with
    | nil =>
      refine ⟨[], by simp, ?_⟩
      ext j
      simp
    | cons s rest ih =>
      obtain ⟨terms, hmem, hcomb⟩ := ih (fun m => α m.succ)
      refine ⟨(α 0, s) :: terms, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem s (hmem p hp)
      · ext j
        simp only [vecLinComb_cons, vecAdd_apply, vecScale_apply, hcomb, List.length_cons,
          Fin.sum_univ_succ]
        rfl

/-! ## Section 3: Pivot-Normalized Echelon Bases -/

/-- A pivot row consists of a pivot column index `p : Fin W` and a row vector `Fin W → F`. -/
abbrev PivotRow (F : Type*) (W : Nat) := Fin W × (Fin W → F)

/-- A pivot-normalized echelon basis stored as a list of `(pivot, row)` pairs. -/
abbrev PivotBasis (F : Type*) (W : Nat) := List (PivotRow F W)

/-- Extract the underlying list of row vectors from a `PivotBasis`. -/
def basisVecs {F : Type*} {W : Nat} (B : PivotBasis F W) : List (Fin W → F) :=
  B.map Prod.snd

/-- Row-echelon invariant for a single pivot row `(p, b)`: `b p = 1` and `b j = 0` for `j < p`. -/
def ValidPivotRow {F : Type*} [Zero F] [One F] {W : Nat} (r : PivotRow F W) : Prop :=
  r.2 r.1 = 1 ∧ ∀ j : Fin W, j < r.1 → r.2 j = 0

/-- Echelon basis invariant: pivot indices are strictly increasing and every row is normalized. -/
def ValidBasis {F : Type*} [Zero F] [One F] {W : Nat} (B : PivotBasis F W) : Prop :=
  (B.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ B, ValidPivotRow r

/-- Find the first nonzero coordinate of `v : Fin W → F`, if any. -/
def findPivot? {F : Type*} [Zero F] [DecidableEq F] {W : Nat} (v : Fin W → F) :
    Option (Fin W) :=
  (List.finRange W).find? fun j => decide (v j ≠ 0)

/-- `findPivot? v = none` iff `v` is the zero vector. -/
lemma findPivot?_eq_none_iff {F : Type*} [Zero F] [DecidableEq F] {W : Nat}
    (v : Fin W → F) : findPivot? v = none ↔ v = vecZero := by
  simp only [findPivot?, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_not, funext_iff, vecZero_apply]

/-- When `findPivot? v = some p`, coordinate `p` is nonzero and all earlier coordinates vanish. -/
lemma findPivot?_eq_some {F : Type*} [Zero F] [DecidableEq F] {W : Nat}
    {v : Fin W → F} {p : Fin W} (h : findPivot? v = some p) :
    v p ≠ 0 ∧ ∀ j : Fin W, j < p → v j = 0 := by
  simp only [findPivot?, List.find?_eq_some_iff_getElem] at h
  rcases h with ⟨hpred, idx, hidx, hp, hbefore⟩
  have hpi : p.val = idx := by
    have : (List.finRange W)[idx].val = p.val := congrArg Fin.val hp
    have h1 : idx = p.val := by simpa [List.getElem_finRange] using this
    exact h1.symm
  constructor
  · simpa [decide_eq_true_eq] using hpred
  · intro j hj
    have hj_lt : j.val < idx := by omega
    have hj_zero := hbefore j.val hj_lt
    simp only [List.getElem_finRange] at hj_zero
    simpa [Fin.eta] using hj_zero

/-- The empty `PivotBasis` satisfies `ValidBasis`. -/
lemma validBasis_nil {F : Type*} [Zero F] [One F] {W : Nat} :
    ValidBasis ([] : PivotBasis F W) :=
  ⟨List.Pairwise.nil, by simp⟩

/-- The tail of a valid `PivotBasis` is a valid `PivotBasis`. -/
lemma validBasis_tail {F : Type*} [Zero F] [One F] {W : Nat}
    {r : PivotRow F W} {bs : PivotBasis F W} (h : ValidBasis (r :: bs)) :
    ValidBasis bs := by
  rcases h with ⟨hpw, hrows⟩
  exact ⟨(List.pairwise_cons.mp hpw).2, fun s hs => hrows s (List.mem_cons_of_mem r hs)⟩

/-- Any valid pivot basis has at most `W` rows, because its pivot columns are strictly increasing
elements of `Fin W`. -/
theorem ValidBasis.length_le {F : Type*} [Zero F] [One F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) : B.length ≤ W := by
  have hnodup : (B.map Prod.fst).Nodup := hB.1.imp ne_of_lt
  have hcard : (B.map Prod.fst).length = (B.map Prod.fst).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  calc
    B.length = (B.map Prod.fst).length := (List.length_map Prod.fst).symm
    _ = (B.map Prod.fst).toFinset.card := hcard
    _ ≤ (Finset.univ : Finset (Fin W)).card := Finset.card_le_univ _
    _ = W := Finset.card_fin W

/-- Later rows in a valid `PivotBasis` have zero entry at any earlier row's pivot coordinate. -/
lemma basis_coeff_eq_zero_of_lt {F : Type*} [Zero F] [One F] {W : Nat}
    {r : PivotRow F W} {bs : PivotBasis F W} (hB : ValidBasis (r :: bs))
    {s : PivotRow F W} (hs : s ∈ bs) : s.2 r.1 = 0 := by
  have hrlt : r.1 < s.1 := (List.pairwise_cons.mp hB.1).1 s.1 (List.mem_map_of_mem hs)
  have hsvalid : ValidPivotRow s := hB.2 s (List.mem_cons_of_mem r hs)
  exact hsvalid.2 r.1 hrlt

/-- Any vector in `InVecSpan (basisVecs B)` that vanishes at every pivot coordinate of `B`
must be identically zero. -/
theorem eq_zero_of_inVecSpan_of_pivots_zero {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) {r : Fin W → F}
    (hr_span : InVecSpan (basisVecs B) r) (hr_piv : ∀ row ∈ B, r row.1 = 0) :
    r = vecZero := by
  rw [inVecSpan_iff_exists_fin_coeffs] at hr_span
  rcases hr_span with ⟨α, hα⟩
  have hcoeffs : ∀ (B' : PivotBasis F W) (hB' : ValidBasis B')
      (β : Fin B'.length → F)
      (hvanish : ∀ row ∈ B', (∑ k : Fin B'.length, β k * (B'[k]).2 row.1) = 0),
      ∀ k : Fin B'.length, β k = 0 := by
    intro B'
    induction B' with
    | nil =>
      intro _ _ _ k
      exact Fin.elim0 k
    | cons hd tl ih =>
      intro hB' β hvanish
      have h0eq := hvanish hd List.mem_cons_self
      simp only [List.length_cons] at h0eq
      rw [Fin.sum_univ_succ] at h0eq
      change β 0 * hd.2 hd.1 + ∑ k : Fin tl.length, β k.succ * (tl[k.val]).2 hd.1 = 0 at h0eq
      have htail0 : (∑ k : Fin tl.length, β k.succ * (tl[k.val]).2 hd.1) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk : (tl[k.val]).2 hd.1 = 0 :=
          basis_coeff_eq_zero_of_lt hB' (List.getElem_mem k.isLt)
        rw [hk, mul_zero]
      have hhd1 : hd.2 hd.1 = 1 := (hB'.2 hd List.mem_cons_self).1
      have hβ0 : β 0 = 0 := by
        have hzero : β 0 * hd.2 hd.1 = 0 := by
          rw [htail0, add_zero] at h0eq
          exact h0eq
        simpa [hhd1] using hzero
      have htl : ∀ k : Fin tl.length, β k.succ = 0 := by
        apply ih (validBasis_tail hB') (fun k => β k.succ)
        intro row hrow
        have hroweq := hvanish row (List.mem_cons_of_mem hd hrow)
        simp only [List.length_cons] at hroweq
        rw [Fin.sum_univ_succ, hβ0, zero_mul, zero_add] at hroweq
        exact hroweq
      intro k
      exact Fin.cases hβ0 htl k
  have hlen : (basisVecs B).length = B.length := by simp [basisVecs]
  let β : Fin B.length → F := fun k => α (k.cast hlen.symm)
  have hvanish : ∀ row ∈ B, (∑ k : Fin B.length, β k * (B[k]).2 row.1) = 0 := by
    intro row hrow
    have hr0 := hr_piv row hrow
    rw [hα] at hr0
    rw [← Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv]
    · exact hr0
    · intro k; simp only [Finset.mem_univ]
    · intro k _
      congr 1
      refine congrFun ?_ row.1
      change (List.map Prod.snd B)[k.val] = (B[(k.cast hlen).val]).2
      rw [List.getElem_map]
      rfl
  have hβzero := hcoeffs B hB β hvanish
  ext j
  rw [hα]
  apply Finset.sum_eq_zero
  intro k _
  have hk : α k = β (k.cast hlen) := rfl
  rw [hk, hβzero (k.cast hlen), zero_mul]

/-- Any valid pivot basis is `F`-linearly independent. -/
theorem ValidBasis.linearIndependent {F : Type*} [Ring F] [Nontrivial F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) :
    LinearIndependent F (fun i : Fin B.length => (B[i]).2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∀ (B' : PivotBasis F W) (hB' : ValidBasis B') (c : Fin B'.length → F),
      (∑ i : Fin B'.length, c i • (B'[i]).2) = 0 → ∀ i : Fin B'.length, c i = 0 := by
    intro B'
    induction B' with
    | nil =>
      intro _ _ _ i
      exact Fin.elim0 i
    | cons hd tl ih =>
      intro hB' c hsum
      have heval := congrFun hsum hd.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        List.length_cons] at heval
      rw [Fin.sum_univ_succ] at heval
      change c 0 * hd.2 hd.1 + ∑ j : Fin tl.length, c j.succ * (tl[j.val]).2 hd.1 = 0 at heval
      have htl0 : (∑ j : Fin tl.length, c j.succ * (tl[j.val]).2 hd.1) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : (tl[j.val]).2 hd.1 = 0 :=
          basis_coeff_eq_zero_of_lt hB' (List.getElem_mem j.isLt)
        rw [hj, mul_zero]
      have hc0 : c 0 = 0 := by
        have hhd1 : hd.2 hd.1 = 1 := (hB'.2 hd List.mem_cons_self).1
        have : c 0 * hd.2 hd.1 = 0 := by
          rw [htl0, add_zero] at heval
          exact heval
        simpa [hhd1] using this
      have hsum_tl : (∑ j : Fin tl.length, c j.succ • (tl[j]).2) = 0 := by
        ext k
        have hk := congrFun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          List.length_cons] at hk ⊢
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hk
        exact hk
      have htl := ih (validBasis_tail hB') (fun j => c j.succ) hsum_tl
      intro i
      exact Fin.cases hc0 htl i
  exact hzero B hB g hg

/-- Reduce a vector `v : Fin W → F` sequentially against every row in a `PivotBasis`. -/
def reduceVec {F : Type*} [Ring F] {W : Nat} : PivotBasis F W → (Fin W → F) → (Fin W → F)
  | [], v => v
  | (p, b) :: bs, v => reduceVec bs (vecSubScaled v (v p) b)

/-- Record the pivot reduction coefficients alongside `reduceVec`. -/
def reduceCoeffs {F : Type*} [Ring F] {W : Nat} : PivotBasis F W → (Fin W → F) → List F
  | [], _ => []
  | (p, b) :: bs, v => v p :: reduceCoeffs bs (vecSubScaled v (v p) b)

/-- Pair scalar coefficients with basis rows to form an explicit linear combination list. -/
def zipCoeffs {F : Type*} {W : Nat} : List F → PivotBasis F W → List (F × (Fin W → F))
  | c :: cs, (_, b) :: bs => (c, b) :: zipCoeffs cs bs
  | _, _ => []

/-- `reduceCoeffs B v` records exactly one scalar coefficient per basis row in `B`. -/
@[simp]
lemma reduceCoeffs_length {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) :
    (reduceCoeffs B v).length = B.length := by
  induction B generalizing v with
  | nil => simp [reduceCoeffs]
  | cons r bs ih =>
    rcases r with ⟨p, b⟩
    simp [reduceCoeffs, ih]

/-- Every vector referenced in `zipCoeffs (reduceCoeffs B v) B` comes from `basisVecs B`. -/
lemma zipCoeffs_mem_basisVecs {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) :
    ∀ pair ∈ zipCoeffs (reduceCoeffs B v) B, pair.2 ∈ basisVecs B := by
  induction B generalizing v with
  | nil => simp [reduceCoeffs, zipCoeffs]
  | cons r bs ih =>
    rcases r with ⟨p, b⟩
    intro pair hp
    simp only [reduceCoeffs, zipCoeffs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [basisVecs]
    · exact List.mem_cons_of_mem b (ih (vecSubScaled v (v p) b) pair hp)

/-- Exact reconstruction identity `vecLinComb (zipCoeffs (reduceCoeffs B v) B) + reduceVec B v = v`. -/
theorem vecAdd_linComb_reduceCoeffs {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) :
    vecAdd (vecLinComb (zipCoeffs (reduceCoeffs B v) B)) (reduceVec B v) = v := by
  induction B generalizing v with
  | nil => simp [reduceCoeffs, zipCoeffs, reduceVec]
  | cons r bs ih =>
    rcases r with ⟨p, b⟩
    simp only [reduceCoeffs, zipCoeffs, reduceVec, vecLinComb_cons]
    rw [vecAdd_assoc, ih (vecSubScaled v (v p) b), vecScale_vecSubScaled_add]

/-- Reduction preserves membership in `InVecSpan (basisVecs B)`. -/
lemma inVecSpan_basisVecs_reduceVec_iff {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) :
    InVecSpan (basisVecs B) (reduceVec B v) ↔ InVecSpan (basisVecs B) v := by
  have hlin : InVecSpan (basisVecs B) (vecLinComb (zipCoeffs (reduceCoeffs B v) B)) :=
    ⟨zipCoeffs (reduceCoeffs B v) B, zipCoeffs_mem_basisVecs B v, rfl⟩
  have hsub : reduceVec B v =
      fun j => v j - (vecLinComb (zipCoeffs (reduceCoeffs B v) B)) j := by
    ext j
    have heq := congrFun (vecAdd_linComb_reduceCoeffs B v) j
    simp only [vecAdd_apply] at heq
    exact eq_sub_of_add_eq' heq
  constructor
  · intro hr
    rw [← vecAdd_linComb_reduceCoeffs B v]
    exact inVecSpan_add hlin hr
  · intro hv
    rw [hsub]
    exact inVecSpan_sub hv hlin

/-- Reducing a vector whose coordinate `q` precedes all pivots in `B` preserves the zero at `q`. -/
lemma reduceVec_preserves_zero {F : Type*} [Ring F] {W : Nat}
    (B : PivotBasis F W) (hB : ValidBasis B) (q : Fin W)
    (hq : ∀ row ∈ B, q < row.1) (w : Fin W → F) (hw : w q = 0) :
    reduceVec B w q = 0 := by
  induction B generalizing w with
  | nil => simpa [reduceVec] using hw
  | cons r bs ih =>
    rcases r with ⟨p, b⟩
    have hqp : q < p := hq (p, b) List.mem_cons_self
    have hbp : b q = 0 := (hB.2 (p, b) List.mem_cons_self).2 q hqp
    have hw' : vecSubScaled w (w p) b q = 0 := by
      simp [vecSubScaled, hw, hbp]
    exact ih (validBasis_tail hB) (fun s hs => hq s (List.mem_cons_of_mem (p, b) hs))
      (vecSubScaled w (w p) b) hw'

/-- Reducing `v` by a valid `PivotBasis B` zeros out every pivot coordinate of `B`. -/
theorem reduceVec_eq_zero_at_pivots {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) (v : Fin W → F) :
    ∀ row ∈ B, reduceVec B v row.1 = 0 := by
  induction B generalizing v with
  | nil => simp
  | cons r bs ih =>
    rcases r with ⟨p, b⟩
    intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · have hbp : b p = 1 := (hB.2 (p, b) List.mem_cons_self).1
      have hzero_step : vecSubScaled v (v p) b p = 0 := by
        simp [vecSubScaled, hbp]
      exact reduceVec_preserves_zero bs (validBasis_tail hB) p
        (fun s hs => (List.pairwise_cons.mp hB.1).1 s.1 (List.mem_map_of_mem hs))
        (vecSubScaled v (v p) b) hzero_step
    · exact ih (validBasis_tail hB) (vecSubScaled v (v p) b) row hrow

/-- Exact membership characterization: `reduceVec B v = 0` iff `v` lies in the span of `B`. -/
theorem reduceVec_eq_zero_iff_inVecSpan {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) (v : Fin W → F) :
    reduceVec B v = vecZero ↔ InVecSpan (basisVecs B) v := by
  constructor
  · intro hr
    rw [← inVecSpan_basisVecs_reduceVec_iff B v, hr]
    exact inVecSpan_zero (basisVecs B)
  · intro hv
    rw [← inVecSpan_basisVecs_reduceVec_iff B v] at hv
    exact eq_zero_of_inVecSpan_of_pivots_zero hB hv (reduceVec_eq_zero_at_pivots hB v)

/-- `findPivot? (reduceVec B v) = none` iff `v` lies in the span of `basisVecs B`. -/
lemma findPivot?_reduceVec_eq_none_iff_inVecSpan {F : Type*} [Ring F] [DecidableEq F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) (v : Fin W → F) :
    findPivot? (reduceVec B v) = none ↔ InVecSpan (basisVecs B) v := by
  rw [findPivot?_eq_none_iff, reduceVec_eq_zero_iff_inVecSpan hB v]

/-- Insert a normalized pivot row in strictly ascending pivot order. -/
def insertPivotRow {F : Type*} {W : Nat} (row : PivotRow F W) :
    PivotBasis F W → PivotBasis F W
  | [] => [row]
  | (q, b') :: bs =>
    if row.1 < q then row :: (q, b') :: bs
    else (q, b') :: insertPivotRow row bs

/-- Membership characterization for `insertPivotRow`. -/
lemma mem_insertPivotRow {F : Type*} {W : Nat} (row : PivotRow F W)
    (B : PivotBasis F W) (x : PivotRow F W) :
    x ∈ insertPivotRow row B ↔ x = row ∨ x ∈ B := by
  induction B with
  | nil => simp [insertPivotRow]
  | cons r bs ih =>
    rcases r with ⟨q, b'⟩
    simp only [insertPivotRow]
    split_ifs with hlt
    · simp
    · simp only [List.mem_cons, ih]
      tauto

/-- Inserting a valid pivot row at a fresh pivot index preserves `ValidBasis`. -/
lemma validBasis_insertPivotRow {F : Type*} [Zero F] [One F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) {row : PivotRow F W}
    (hrow : ValidPivotRow row) (huniq : ∀ r ∈ B, r.1 ≠ row.1) :
    ValidBasis (insertPivotRow row B) := by
  constructor
  · induction B with
    | nil => simp [insertPivotRow]
    | cons r bs ih =>
      rcases r with ⟨q, b'⟩
      have hpw := List.pairwise_cons.mp (by simpa using hB.1 :
        (q :: bs.map Prod.fst).Pairwise (· < ·))
      simp only [insertPivotRow]
      split_ifs with hlt
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ?_, hpw.2⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hlt
          · exact lt_trans hlt (hpw.1 p hp)
        · exact hpw.1
      · have hne : q ≠ row.1 := huniq (q, b') List.mem_cons_self
        have hqlt_row : q < row.1 := lt_of_le_of_ne (not_lt.mp hlt) hne
        have ih' := ih (validBasis_tail hB) fun s hs => huniq s (List.mem_cons_of_mem (q, b') hs)
        simp only [List.map_cons, List.pairwise_cons] at ih' ⊢
        refine ⟨?_, ih'⟩
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨s, hs, rfl⟩
        rw [mem_insertPivotRow] at hs
        rcases hs with rfl | hs
        · exact hqlt_row
        · exact hpw.1 s.1 (List.mem_map_of_mem hs)
  · intro s hs
    rw [mem_insertPivotRow] at hs
    rcases hs with rfl | hs
    · exact hrow
    · exact hB.2 s hs

/-- Reduce `v` against `B` and insert its normalized pivot row if the residual is nonzero. -/
def insertVec {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) : PivotBasis F W :=
  let r := reduceVec B v
  match findPivot? r with
  | none => B
  | some p => insertPivotRow (p, vecScale (r p)⁻¹ r) B

/-- Incremental basis update preserves `ValidBasis`. -/
theorem validBasis_insertVec {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) (v : Fin W → F) :
    ValidBasis (insertVec B v) := by
  simp only [insertVec]
  cases hp : findPivot? (reduceVec B v) with
  | none => exact hB
  | some p =>
    obtain ⟨hne, hbefore⟩ := findPivot?_eq_some hp
    refine validBasis_insertPivotRow hB ?_ ?_
    · constructor
      · simp [vecScale, inv_mul_cancel₀ hne]
      · intro j hj
        simp [vecScale, hbefore j hj]
    · intro row hrow heq
      have hzero := reduceVec_eq_zero_at_pivots hB v row hrow
      rw [heq] at hzero
      exact hne hzero

/-- Inserting `v` into `B` spans `v :: basisVecs B`. -/
lemma inVecSpan_insertVec_iff {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) (v u : Fin W → F) :
    InVecSpan (basisVecs (insertVec B v)) u ↔ InVecSpan (v :: basisVecs B) u := by
  simp only [insertVec]
  cases hp : findPivot? (reduceVec B v) with
  | none =>
    have hv : InVecSpan (basisVecs B) v :=
      (findPivot?_reduceVec_eq_none_iff_inVecSpan hB v).mp hp
    constructor
    · intro hu
      exact inVecSpan_of_subset (fun x hx => List.mem_cons_of_mem v hx) hu
    · intro hu
      refine inVecSpan_of_all_inSpan ?_ hu
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact inVecSpan_mem hx
  | some p =>
    obtain ⟨hne, _⟩ := findPivot?_eq_some hp
    let r := reduceVec B v
    let b := vecScale (r p)⁻¹ r
    have hbasis_mem : ∀ x, x ∈ basisVecs (insertPivotRow (p, b) B) ↔ x = b ∨ x ∈ basisVecs B := by
      intro x
      simp only [basisVecs, List.mem_map, mem_insertPivotRow]
      constructor
      · rintro ⟨row, rfl | hrow, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨row, hrow, rfl⟩
      · rintro (rfl | ⟨row, hrow, rfl⟩)
        · exact ⟨(p, b), Or.inl rfl, rfl⟩
        · exact ⟨row, Or.inr hrow, rfl⟩
    have hr_in_vB : InVecSpan (v :: basisVecs B) r := by
      have hsub : ∀ x ∈ basisVecs B, x ∈ v :: basisVecs B :=
        fun x hx => List.mem_cons_of_mem v hx
      have hlin := inVecSpan_of_subset hsub
        (⟨zipCoeffs (reduceCoeffs B v) B, zipCoeffs_mem_basisVecs B v, rfl⟩ :
          InVecSpan (basisVecs B) (vecLinComb (zipCoeffs (reduceCoeffs B v) B)))
      have heq_r : r = fun j => v j - (vecLinComb (zipCoeffs (reduceCoeffs B v) B)) j := by
        ext j
        have hrec := congrFun (vecAdd_linComb_reduceCoeffs B v) j
        simp only [vecAdd_apply] at hrec
        exact eq_sub_of_add_eq' hrec
      rw [heq_r]
      exact inVecSpan_sub (inVecSpan_mem List.mem_cons_self) hlin
    have hb_in_vB : InVecSpan (v :: basisVecs B) b := inVecSpan_scale (r p)⁻¹ hr_in_vB
    have hv_in_new : InVecSpan (basisVecs (insertPivotRow (p, b) B)) v := by
      have hlin_new : InVecSpan (basisVecs (insertPivotRow (p, b) B))
          (vecLinComb (zipCoeffs (reduceCoeffs B v) B)) :=
        inVecSpan_of_subset (fun x hx => (hbasis_mem x).mpr (Or.inr hx))
          ⟨zipCoeffs (reduceCoeffs B v) B, zipCoeffs_mem_basisVecs B v, rfl⟩
      have hb_in_new : InVecSpan (basisVecs (insertPivotRow (p, b) B)) b :=
        inVecSpan_mem ((hbasis_mem b).mpr (Or.inl rfl))
      have hr_eq : r = vecScale (r p) b := by
        ext j
        simp only [b, vecScale_apply]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      have hr_in_new : InVecSpan (basisVecs (insertPivotRow (p, b) B)) r := by
        rw [hr_eq]
        exact inVecSpan_scale (r p) hb_in_new
      rw [← vecAdd_linComb_reduceCoeffs B v]
      exact inVecSpan_add hlin_new hr_in_new
    constructor
    · intro hu
      refine inVecSpan_of_all_inSpan ?_ hu
      intro x hx
      rcases (hbasis_mem x).mp hx with rfl | hxB
      · exact hb_in_vB
      · exact inVecSpan_mem (List.mem_cons_of_mem v hxB)
    · intro hu
      refine inVecSpan_of_all_inSpan ?_ hu
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxB
      · exact hv_in_new
      · exact inVecSpan_mem ((hbasis_mem x).mpr (Or.inr hxB))

/-- Folding `insertVec` over a list preserves `ValidBasis`. -/
lemma validBasis_foldl_insertVec {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (cands : List (Fin W → F)) {B₀ : PivotBasis F W} (hB₀ : ValidBasis B₀) :
    ValidBasis (cands.foldl insertVec B₀) := by
  induction cands generalizing B₀ with
  | nil => exact hB₀
  | cons v rest ih =>
    exact ih (validBasis_insertVec hB₀ v)

/-- Folding `insertVec` preserves the exact linear span `cands ++ basisVecs B₀`. -/
lemma inVecSpan_foldl_insertVec_iff {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (cands : List (Fin W → F)) {B₀ : PivotBasis F W} (hB₀ : ValidBasis B₀) (u : Fin W → F) :
    InVecSpan (basisVecs (cands.foldl insertVec B₀)) u ↔
      InVecSpan (cands ++ basisVecs B₀) u := by
  induction cands generalizing B₀ with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons]
    rw [ih (validBasis_insertVec hB₀ v)]
    constructor
    · intro hu
      refine inVecSpan_of_all_inSpan ?_ hu
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact inVecSpan_mem (List.mem_append_left _ (List.mem_cons_of_mem v hx))
      · have hx' : InVecSpan (v :: basisVecs B₀) x :=
          (inVecSpan_insertVec_iff hB₀ v x).mp (inVecSpan_mem hx)
        refine inVecSpan_of_subset ?_ hx'
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_right _ hy
    · intro hu
      refine inVecSpan_of_all_inSpan ?_ hu
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with hxv | hx
        · have hv : InVecSpan (basisVecs (insertVec B₀ v)) x := by
            rw [hxv]
            exact (inVecSpan_insertVec_iff hB₀ v v).mpr (inVecSpan_mem List.mem_cons_self)
          exact inVecSpan_of_subset (fun y hy => List.mem_append_right _ hy) hv
        · exact inVecSpan_mem (List.mem_append_left _ hx)
      · have hxb : InVecSpan (basisVecs (insertVec B₀ v)) x :=
          (inVecSpan_insertVec_iff hB₀ v x).mpr (inVecSpan_mem (List.mem_cons_of_mem v hx))
        exact inVecSpan_of_subset (fun y hy => List.mem_append_right _ hy) hxb

/-! ## Section 4: Raz–Shpilka Basis Propagation & Deterministic Zero-Test -/

/-- Advance a layer echelon basis across transition matrices `M : Fin n → Fin W → Fin W → F`
by collecting `stepRow (M i) row.2` for all `i : Fin n` and `row ∈ prev` and reducing into a
fresh `ValidBasis`. -/
def razShpilkaBasisStep {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) (prev : PivotBasis F W) : PivotBasis F W :=
  let cands : List (Fin W → F) :=
    (List.finRange n).flatMap fun i =>
      prev.map fun row => HomogNCABP.stepRow (M i) row.2
  cands.foldl insertVec []

/-- `razShpilkaBasisStep` always produces a valid pivot basis. -/
lemma validBasis_razShpilkaBasisStep {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) (prev : PivotBasis F W) :
    ValidBasis (razShpilkaBasisStep M prev) :=
  validBasis_foldl_insertVec _ validBasis_nil

/-- `razShpilkaBasisStep` produces at most `W` basis rows. -/
lemma razShpilkaBasisStep_length_le {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) (prev : PivotBasis F W) :
    (razShpilkaBasisStep M prev).length ≤ W :=
  (validBasis_razShpilkaBasisStep M prev).length_le

/-- The span of `razShpilkaBasisStep M prev` equals the span of all `stepRow (M i)` images of
rows in `prev`. -/
lemma inVecSpan_razShpilkaBasisStep_iff {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) (prev : PivotBasis F W) (u : Fin W → F) :
    InVecSpan (basisVecs (razShpilkaBasisStep M prev)) u ↔
      InVecSpan ((List.finRange n).flatMap fun i =>
        (basisVecs prev).map (HomogNCABP.stepRow (M i))) u := by
  simp only [razShpilkaBasisStep]
  rw [inVecSpan_foldl_insertVec_iff _ validBasis_nil u]
  simp only [basisVecs, List.map_nil, List.append_nil]
  have heq :
      ((List.finRange n).flatMap fun i => prev.map fun row => HomogNCABP.stepRow (M i) row.2) =
        ((List.finRange n).flatMap fun i => (prev.map Prod.snd).map (HomogNCABP.stepRow (M i))) := by
    congr 1
    ext i
    simp [List.map_map, Function.comp_def]
  rw [heq]

/-- Compute the Raz–Shpilka echelon basis at every layer `t ≤ d` of a homogeneous ABP. -/
def razShpilkaLayerBases {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) : (t : Nat) → t ≤ d → PivotBasis F W
  | 0, _ => insertVec [] A.startVec
  | t + 1, ht =>
    razShpilkaBasisStep (A.layerWeight ⟨t, ht⟩) (razShpilkaLayerBases A t (Nat.le_of_succ_le ht))

/-- Deterministic Raz–Shpilka white-box zero test for `HomogNCABP`: propagate echelon bases
to layer `d` and check orthogonality with `A.acceptVec`. -/
def razShpilkaZeroTest {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) : Bool :=
  (razShpilkaLayerBases A d le_rfl).all fun row =>
    decide (HomogNCABP.dotVec row.2 A.acceptVec = 0)

/-- The formal coefficient vector at layer `t ≤ d` corresponding to monomial `w : NCMonomial n`. -/
noncomputable def layerStateVec {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (t : Nat) (ht : t ≤ d) (w : NCMonomial n) : Fin W → R :=
  fun v => (A.stateFormal t ht v).coeff w

/-- Every layer basis produced by `razShpilkaLayerBases` satisfies `ValidBasis`. -/
lemma validBasis_razShpilkaLayerBases {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (t : Nat) (ht : t ≤ d) :
    ValidBasis (razShpilkaLayerBases A t ht) := by
  cases t with
  | zero =>
    simp only [razShpilkaLayerBases]
    exact validBasis_insertVec validBasis_nil A.startVec
  | succ t =>
    simp only [razShpilkaLayerBases]
    exact validBasis_razShpilkaBasisStep _ _

/-- Every layer basis produced by `razShpilkaLayerBases` has at most `W` rows. -/
lemma razShpilkaLayerBases_length_le {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (t : Nat) (ht : t ≤ d) :
    (razShpilkaLayerBases A t ht).length ≤ W :=
  (validBasis_razShpilkaLayerBases A t ht).length_le

private def listToWord {n : Nat} : List (Fin n) → NCMonomial n
  | [] => 1
  | i :: is => FreeMonoid.of i * listToWord is

private lemma listToWord_toList {n : Nat} (l : List (Fin n)) :
    (listToWord l).toList = l := by
  induction l with
  | nil => simp [listToWord]
  | cons i is ih =>
    simp [listToWord, ih]

private lemma listToWord_length {n : Nat} (l : List (Fin n)) :
    (listToWord l).length = l.length := by
  induction l with
  | nil => simp [listToWord]
  | cons i is ih =>
    simp [listToWord, ih, Nat.add_comm]

private lemma freeMonoid_length_eq_toList_length {n : Nat} (m : NCMonomial n) :
    m.length = m.toList.length := by
  induction m using FreeMonoid.recOn with
  | one => simp
  | of_mul a x ih =>
    simp [ih, Nat.add_comm]

private lemma freeMonoid_eq_one_of_toList_nil {n : Nat} {w : NCMonomial n}
    (h : w.toList = []) : w = 1 := by
  apply FreeMonoid.toList.injective
  simpa using h

private lemma freeMonoid_eq_mul_of_of_length_succ {n t : Nat} (m : NCMonomial n)
    (hm : m.length = t + 1) :
    ∃ (w : NCMonomial n) (i : Fin n), w.length = t ∧ m = w * FreeMonoid.of i := by
  have hne : m.toList ≠ [] := by
    intro h
    have hl : m.length = 0 := by rw [freeMonoid_length_eq_toList_length, h]; simp
    omega
  let w : NCMonomial n := listToWord m.toList.dropLast
  let i : Fin n := m.toList.getLast hne
  refine ⟨w, i, ?_, ?_⟩
  · have : m.toList.length = t + 1 := by
      rw [← freeMonoid_length_eq_toList_length]
      exact hm
    simp [w, listToWord_length, List.length_dropLast, this]
  · apply FreeMonoid.toList.injective
    simp only [w, i, FreeMonoid.toList_mul, listToWord_toList, FreeMonoid.toList_of]
    exact (List.dropLast_append_getLast hne).symm

/-- Layer invariant (elementary form): at every layer `t ≤ d`, every length-`t` monomial state
vector lies in the span of `razShpilkaLayerBases A t ht`, and every basis row is an explicit
finite linear combination of length-`t` monomial state vectors. -/
theorem raz_shpilka_basis_invariant_elem {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) :
    ∀ (t : Nat) (ht : t ≤ d),
      (∀ w : NCMonomial n, w.length = t →
        InVecSpan (basisVecs (razShpilkaLayerBases A t ht)) (layerStateVec A t ht w)) ∧
      (∀ u ∈ basisVecs (razShpilkaLayerBases A t ht),
        ∃ (ws : List (NCMonomial n)), (∀ w ∈ ws, w.length = t) ∧
          InVecSpan (ws.map (layerStateVec A t ht)) u) := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hstate1 : layerStateVec A 0 ht 1 = A.startVec := by
      ext v
      simp [layerStateVec]
    constructor
    · intro w hw
      have hw1 : w = 1 := by
        apply freeMonoid_eq_one_of_toList_nil
        apply List.eq_nil_of_length_eq_zero
        rw [← freeMonoid_length_eq_toList_length]
        exact hw
      subst hw1
      rw [hstate1]
      simp only [razShpilkaLayerBases]
      exact (inVecSpan_insertVec_iff validBasis_nil A.startVec A.startVec).mpr
        (inVecSpan_mem List.mem_cons_self)
    · intro u hu
      refine ⟨[1], by simp, ?_⟩
      simp only [List.map_cons, List.map_nil, hstate1]
      simp only [razShpilkaLayerBases] at hu
      have hspan := (inVecSpan_insertVec_iff validBasis_nil A.startVec u).mp (inVecSpan_mem hu)
      simpa [basisVecs] using hspan
  | succ t ih =>
    intro ht
    have ht_le : t ≤ d := Nat.le_of_succ_le ht
    obtain ⟨ih_to, ih_from⟩ := ih ht_le
    let prev := razShpilkaLayerBases A t ht_le
    let cur := razShpilkaLayerBases A (t + 1) ht
    have hcur_span : ∀ v, InVecSpan (basisVecs cur) v ↔
        InVecSpan ((List.finRange n).flatMap fun i =>
          (basisVecs prev).map (HomogNCABP.stepRow (A.layerWeight ⟨t, ht⟩ i))) v :=
      fun v => inVecSpan_razShpilkaBasisStep_iff (A.layerWeight ⟨t, ht⟩) prev v
    constructor
    · intro m hm
      rcases freeMonoid_eq_mul_of_of_length_succ m hm with ⟨w, i, hw, rfl⟩
      have hstep : layerStateVec A (t + 1) ht (w * FreeMonoid.of i) =
          HomogNCABP.stepRow (A.layerWeight ⟨t, ht⟩ i) (layerStateVec A t ht_le w) := by
        ext v
        simp only [layerStateVec, HomogNCABP.coeff_stateFormal_mul_of A t ht w i v]
        rfl
      rw [hstep, hcur_span]
      have hw_span := ih_to w hw
      have hmap_span := inVecSpan_stepRow (A.layerWeight ⟨t, ht⟩ i) hw_span
      refine inVecSpan_of_subset ?_ hmap_span
      intro x hx
      rw [List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, hx⟩
    · intro u hu
      have hu_cands : InVecSpan ((List.finRange n).flatMap fun i =>
          (basisVecs prev).map (HomogNCABP.stepRow (A.layerWeight ⟨t, ht⟩ i))) u :=
        (hcur_span u).mp (inVecSpan_mem hu)
      clear hu
      rcases hu_cands with ⟨terms, hmem, rfl⟩
      induction terms with
      | nil =>
        exact ⟨[], by simp, inVecSpan_zero _⟩
      | cons p rest ih_terms =>
        obtain ⟨ws_rest, hlen_rest, hspan_rest⟩ :=
          ih_terms fun q hq => hmem q (List.mem_cons_of_mem p hq)
        have hp_mem := hmem p List.mem_cons_self
        rw [List.mem_flatMap] at hp_mem
        rcases hp_mem with ⟨i, _, hp_map⟩
        rw [List.mem_map] at hp_map
        rcases hp_map with ⟨b, hb_prev, hb_eq⟩
        obtain ⟨ws_b, hlen_b, hspan_b⟩ := ih_from b hb_prev
        let ws_p := ws_b.map fun w => w * FreeMonoid.of i
        have hlen_p : ∀ w' ∈ ws_p, w'.length = t + 1 := by
          intro w' hw'
          rw [List.mem_map] at hw'
          rcases hw' with ⟨w, hw, rfl⟩
          simp [hlen_b w hw]
        have hmap_eq : ws_p.map (layerStateVec A (t + 1) ht) =
            (ws_b.map (layerStateVec A t ht_le)).map
              (HomogNCABP.stepRow (A.layerWeight ⟨t, ht⟩ i)) := by
          simp only [ws_p, List.map_map]
          refine List.map_congr_left fun w _ => ?_
          ext v
          simp only [Function.comp_apply, layerStateVec, HomogNCABP.coeff_stateFormal_mul_of A t ht w i v]
          rfl
        have hp_span : InVecSpan (ws_p.map (layerStateVec A (t + 1) ht)) p.2 := by
          rw [hmap_eq, ← hb_eq]
          exact inVecSpan_stepRow (A.layerWeight ⟨t, ht⟩ i) hspan_b
        refine ⟨ws_p ++ ws_rest, ?_, ?_⟩
        · intro w' hw'
          rcases List.mem_append.mp hw' with hw' | hw'
          · exact hlen_p w' hw'
          · exact hlen_rest w' hw'
        · rw [List.map_append, vecLinComb_cons]
          refine inVecSpan_add (inVecSpan_scale p.1 ?_) ?_
          · exact inVecSpan_of_subset (fun x hx => List.mem_append_left _ hx) hp_span
          · exact inVecSpan_of_subset (fun x hx => List.mem_append_right _ hx) hspan_rest

/-- Raz–Shpilka layer subspace invariant in terms of Mathlib `Submodule.span F`: at every layer
`t ≤ d`, `razShpilkaLayerBases A t ht` is a valid linearly independent echelon basis of width
`≤ W` whose span equals the `F`-linear span of all reachable length-`t` state vectors of `A`. -/
theorem raz_shpilka_basis_invariant {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (t : Nat) (ht : t ≤ d) :
    ValidBasis (razShpilkaLayerBases A t ht) ∧
      (razShpilkaLayerBases A t ht).length ≤ W ∧
      (∀ v : Fin W → F,
        InVecSpan (basisVecs (razShpilkaLayerBases A t ht)) v ↔
          v ∈ Submodule.span F
            {u : Fin W → F | ∃ w : NCMonomial n, w.length = t ∧ u = layerStateVec A t ht w}) := by
  refine ⟨validBasis_razShpilkaLayerBases A t ht, razShpilkaLayerBases_length_le A t ht, ?_⟩
  obtain ⟨h_to, h_from⟩ := raz_shpilka_basis_invariant_elem A t ht
  intro v
  rw [inVecSpan_iff_mem_submodule_span]
  constructor
  · intro hv
    refine Submodule.span_le.mpr ?_ hv
    intro b hb
    obtain ⟨ws, hws_len, hspan_b⟩ := h_from b hb
    rw [inVecSpan_iff_mem_submodule_span] at hspan_b
    refine Submodule.span_le.mpr ?_ hspan_b
    intro u hu
    change u ∈ ws.map (layerStateVec A t ht) at hu
    rw [List.mem_map] at hu
    rcases hu with ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨w, hws_len w hw, rfl⟩
  · intro hv
    refine Submodule.span_le.mpr ?_ hv
    rintro u ⟨w, hw, rfl⟩
    exact (inVecSpan_iff_mem_submodule_span _ _).mp (h_to w hw)

/-- Soundness and completeness of Raz–Shpilka deterministic PIT for homogeneous non-commutative
ABPs over an arbitrary field `F`: `razShpilkaZeroTest A = true ↔ A.evalFormal = 0`. -/
theorem raz_shpilka_ncabp_zero_iff {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) :
    razShpilkaZeroTest A = true ↔ A.evalFormal = 0 := by
  rw [HomogNCABP.evalFormal_eq_zero_iff_state_dot]
  obtain ⟨h_to, h_from⟩ := raz_shpilka_basis_invariant_elem A d le_rfl
  simp only [razShpilkaZeroTest, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall w hw
    have hbasis_zero : ∀ u ∈ basisVecs (razShpilkaLayerBases A d le_rfl),
        HomogNCABP.dotVec u A.acceptVec = 0 := by
      intro u hu
      simp only [basisVecs, List.mem_map] at hu
      rcases hu with ⟨row, hrow, rfl⟩
      exact hall row hrow
    exact dotVec_eq_zero_of_inVecSpan hbasis_zero (h_to w hw)
  · intro hdots row hrow
    have hu : row.2 ∈ basisVecs (razShpilkaLayerBases A d le_rfl) := by
      simp only [basisVecs, List.mem_map]
      exact ⟨row, hrow, rfl⟩
    obtain ⟨ws, hws_len, hspan⟩ := h_from row.2 hu
    refine dotVec_eq_zero_of_inVecSpan ?_ hspan
    intro u hu'
    rw [List.mem_map] at hu'
    rcases hu' with ⟨w, hw, rfl⟩
    exact hdots w (hws_len w hw)

/-- If `razShpilkaZeroTest A = true`, then `A` evaluates to `0` at every point `x : Fin n → F`. -/
theorem raz_shpilka_evalPoint_zero_of_zeroTest {F : Type*} [Field F] [DecidableEq F]
    {n d W : Nat} (A : HomogNCABP F n d W) (h : razShpilkaZeroTest A = true)
    (x : Fin n → F) : A.evalPoint x = 0 := by
  rw [← HomogNCABP.evalNCPolyAlg_evalFormal, (raz_shpilka_ncabp_zero_iff A).mp h, map_zero]

/-! ## Section 5: Exact Field-Operation Complexity `O(d * n * W^3)` -/

/-- A computed value paired with an explicit count of field arithmetic operations executed. -/
structure OpCounted (α : Type*) where
  -- Output value of the computation.
  val : α
  -- Number of field arithmetic operations (`+`, `-`, `*`, `inv`) performed.
  ops : Nat
  deriving DecidableEq, Repr

/-- Exact field-operation cost of one `stepRow` call over `Fin W`: `W` multiplications and `W`
additions per output coordinate (`2 * W * W` operations). -/
def stepRowOpCost (W : Nat) : Nat :=
  2 * W * W

/-- Exact field-operation cost of `reduceVec B v` against a basis `B` of length `B.length`:
each row performs `W` multiplications and `W` subtractions (`B.length * (2 * W)` operations). -/
def reduceVecOpCost {F : Type*} {W : Nat} (B : PivotBasis F W) : Nat :=
  B.length * (2 * W)

/-- Exact field-operation cost of `insertVec B v`: reduction cost plus `1 + W` operations (`1`
inversion and `W` scalar multiplications) when a new pivot is normalized and inserted. -/
def insertVecOpCost {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (B : PivotBasis F W) (v : Fin W → F) : Nat :=
  reduceVecOpCost B + if (findPivot? (reduceVec B v)).isSome then W + 1 else 0

/-- Instrumented `foldl insertVec` accumulating exact field-operation counts alongside the
resulting `PivotBasis`. -/
def foldlInsertVecCounted {F : Type*} [Field F] [DecidableEq F] {W : Nat} :
    List (Fin W → F) → PivotBasis F W → OpCounted (PivotBasis F W)
  | [], B => ⟨B, 0⟩
  | v :: rest, B =>
    let cost := insertVecOpCost B v
    let res := foldlInsertVecCounted rest (insertVec B v)
    ⟨res.val, cost + res.ops⟩

/-- Instrumented `razShpilkaBasisStep` counting `stepRow` matrix-vector products and incremental
basis reductions. -/
def razShpilkaBasisStepCounted {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) (prev : PivotBasis F W) : OpCounted (PivotBasis F W) :=
  let cands : List (Fin W → F) :=
    (List.finRange n).flatMap fun i =>
      prev.map fun row => HomogNCABP.stepRow (M i) row.2
  let stepCost := cands.length * stepRowOpCost W
  let ins := foldlInsertVecCounted cands []
  ⟨ins.val, stepCost + ins.ops⟩

/-- Instrumented `razShpilkaLayerBases` accumulating exact field-operation counts across layers
`0 .. t`. -/
def razShpilkaLayerBasesCounted {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) : (t : Nat) → t ≤ d → OpCounted (PivotBasis F W)
  | 0, _ => ⟨insertVec [] A.startVec, insertVecOpCost ([] : PivotBasis F W) A.startVec⟩
  | t + 1, ht =>
    let prev := razShpilkaLayerBasesCounted A t (Nat.le_of_succ_le ht)
    let step := razShpilkaBasisStepCounted (A.layerWeight ⟨t, ht⟩) prev.val
    ⟨step.val, prev.ops + step.ops⟩

/-- Instrumented `razShpilkaZeroTest` returning the exact same `Bool` while accounting for all
field operations through layer `d` and the final `dotVec` orthogonality checks. -/
def razShpilkaZeroTestCounted {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) : OpCounted Bool :=
  let finalLayer := razShpilkaLayerBasesCounted A d le_rfl
  let ok := finalLayer.val.all fun row => decide (HomogNCABP.dotVec row.2 A.acceptVec = 0)
  let dotCost := finalLayer.val.length * (2 * W)
  ⟨ok, finalLayer.ops + dotCost⟩

/-- The value returned by `foldlInsertVecCounted` equals `cands.foldl insertVec B`. -/
lemma foldlInsertVecCounted_val {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (cands : List (Fin W → F)) (B : PivotBasis F W) :
    (foldlInsertVecCounted cands B).val = cands.foldl insertVec B := by
  induction cands generalizing B with
  | nil => rfl
  | cons v rest ih =>
    simpa [foldlInsertVecCounted, List.foldl_cons] using ih (insertVec B v)

/-- The basis returned by `razShpilkaLayerBasesCounted` matches `razShpilkaLayerBases`. -/
lemma razShpilkaLayerBasesCounted_val {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (t : Nat) (ht : t ≤ d) :
    (razShpilkaLayerBasesCounted A t ht).val = razShpilkaLayerBases A t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [razShpilkaLayerBasesCounted, razShpilkaBasisStepCounted,
      razShpilkaLayerBases, razShpilkaBasisStep, foldlInsertVecCounted_val]
    rw [ih (Nat.le_of_succ_le ht)]

/-- The instrumented algorithm computes the exact same Boolean answer as `razShpilkaZeroTest A`. -/
@[simp]
theorem razShpilkaZeroTestCounted_val {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) :
    (razShpilkaZeroTestCounted A).val = razShpilkaZeroTest A := by
  simp [razShpilkaZeroTestCounted, razShpilkaZeroTest, razShpilkaLayerBasesCounted_val]

/-- Exact operation-count bound for a single `insertVec` call. -/
lemma insertVecOpCost_le {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    {B : PivotBasis F W} (hB : B.length ≤ W) (v : Fin W → F) :
    insertVecOpCost B v ≤ 2 * W * W + W + 1 := by
  simp only [insertVecOpCost, reduceVecOpCost]
  have h1 : B.length * (2 * W) ≤ W * (2 * W) := Nat.mul_le_mul_right (2 * W) hB
  have h2 : W * (2 * W) = 2 * W * W := by ring
  split_ifs <;> omega

/-- Exact operation-count bound for `foldlInsertVecCounted`. -/
lemma foldlInsertVecCounted_ops_le {F : Type*} [Field F] [DecidableEq F] {W : Nat}
    (cands : List (Fin W → F)) {B : PivotBasis F W} (hB : ValidBasis B) :
    (foldlInsertVecCounted cands B).ops ≤ cands.length * (2 * W * W + W + 1) := by
  induction cands generalizing B with
  | nil => simp [foldlInsertVecCounted]
  | cons v rest ih =>
    simp only [foldlInsertVecCounted, List.length_cons]
    have hstep : insertVecOpCost B v ≤ 2 * W * W + W + 1 := insertVecOpCost_le hB.length_le v
    have hrest : (foldlInsertVecCounted rest (insertVec B v)).ops ≤
        rest.length * (2 * W * W + W + 1) := ih (validBasis_insertVec hB v)
    calc
      insertVecOpCost B v + (foldlInsertVecCounted rest (insertVec B v)).ops ≤
          (2 * W * W + W + 1) + rest.length * (2 * W * W + W + 1) :=
        Nat.add_le_add hstep hrest
      _ = (rest.length + 1) * (2 * W * W + W + 1) := by ring

private lemma list_sum_map_const {α : Type*} (xs : List α) (k : Nat) :
    (xs.map fun _ => k).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- Cubic `O(n * W^3)` operation-count bound for a single `razShpilkaBasisStepCounted` step. -/
lemma razShpilkaBasisStepCounted_ops_le {F : Type*} [Field F] [DecidableEq F] {n W : Nat}
    (M : Fin n → Fin W → Fin W → F) {prev : PivotBasis F W} (hprev : prev.length ≤ W) :
    (razShpilkaBasisStepCounted M prev).ops ≤ 6 * n * W ^ 3 := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · have hp0 : prev = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hprev)
    have hflat : ((List.finRange n).flatMap fun i =>
        prev.map fun row => HomogNCABP.stepRow (M i) row.2) = [] := by
      simp [hp0]
    simp [razShpilkaBasisStepCounted, hflat, foldlInsertVecCounted, stepRowOpCost]
  · simp only [razShpilkaBasisStepCounted]
    have hclen : ((List.finRange n).flatMap fun i =>
        prev.map fun row => HomogNCABP.stepRow (M i) row.2).length = n * prev.length := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange n).map fun i =>
          (prev.map fun row => HomogNCABP.stepRow (M i) row.2).length) =
          (List.finRange n).map fun _ => prev.length := by
        refine List.map_congr_left fun i _ => List.length_map _
      rw [hmap, list_sum_map_const, List.length_finRange]
    have hcle : n * prev.length ≤ n * W := Nat.mul_le_mul_left n hprev
    have hins := foldlInsertVecCounted_ops_le
      ((List.finRange n).flatMap fun i => prev.map fun row => HomogNCABP.stepRow (M i) row.2)
      (validBasis_nil (F := F) (W := W))
    rw [hclen] at hins ⊢
    have h1 : n * prev.length * stepRowOpCost W ≤ n * W * (2 * W * W) := by
      simpa [stepRowOpCost] using Nat.mul_le_mul_right (2 * W * W) hcle
    have h2 : n * prev.length * (2 * W * W + W + 1) ≤ n * W * (2 * W * W + W + 1) :=
      Nat.mul_le_mul_right _ hcle
    have hW1 : W + 1 ≤ 2 * W * W := by
      have hWW : W ≤ W * W := Nat.le_mul_self W
      have h1W : 1 ≤ W * W := Nat.mul_pos hW hW
      have h2WW : 2 * W * W = W * W + W * W := by ring
      rw [h2WW]
      exact Nat.add_le_add hWW h1W
    calc
      n * prev.length * stepRowOpCost W + (foldlInsertVecCounted _ []).ops ≤
          n * W * (2 * W * W) + n * W * (2 * W * W + W + 1) := Nat.add_le_add h1 (le_trans hins h2)
      _ = n * W * (4 * W * W + (W + 1)) := by ring
      _ ≤ n * W * (4 * W * W + 2 * W * W) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hW1 _)
      _ = 6 * n * W ^ 3 := by ring

/-- Exact field-operation complexity upper bound for `razShpilkaZeroTest A`:
`6 * d * n * W^3 + 2 * W^2 + W + 1` arithmetic field operations. -/
theorem raz_shpilka_opCount_bound {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) :
    (razShpilkaZeroTestCounted A).ops ≤ 6 * d * n * W ^ 3 + 2 * W ^ 2 + W + 1 := by
  have hlayer : ∀ (t : Nat) (ht : t ≤ d),
      (razShpilkaLayerBasesCounted A t ht).ops ≤ 6 * t * n * W ^ 3 + W + 1 := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp only [razShpilkaLayerBasesCounted, insertVecOpCost, reduceVecOpCost,
        List.length_nil, Nat.zero_mul, Nat.zero_add]
      split_ifs <;> omega
    | succ t ih =>
      intro ht
      simp only [razShpilkaLayerBasesCounted]
      have ht_le : t ≤ d := Nat.le_of_succ_le ht
      have hprev_ops := ih ht_le
      have hprev_len : (razShpilkaLayerBasesCounted A t ht_le).val.length ≤ W := by
        rw [razShpilkaLayerBasesCounted_val]
        exact razShpilkaLayerBases_length_le A t ht_le
      have hstep_ops := razShpilkaBasisStepCounted_ops_le (A.layerWeight ⟨t, ht⟩) hprev_len
      calc
        (razShpilkaLayerBasesCounted A t ht_le).ops +
            (razShpilkaBasisStepCounted (A.layerWeight ⟨t, ht⟩)
              (razShpilkaLayerBasesCounted A t ht_le).val).ops ≤
            (6 * t * n * W ^ 3 + W + 1) + 6 * n * W ^ 3 :=
          Nat.add_le_add hprev_ops hstep_ops
        _ = 6 * (t + 1) * n * W ^ 3 + W + 1 := by ring
  simp only [razShpilkaZeroTestCounted]
  have hfinal_ops := hlayer d le_rfl
  have hfinal_len : (razShpilkaLayerBasesCounted A d le_rfl).val.length ≤ W := by
    rw [razShpilkaLayerBasesCounted_val]
    exact razShpilkaLayerBases_length_le A d le_rfl
  have hdot : (razShpilkaLayerBasesCounted A d le_rfl).val.length * (2 * W) ≤ 2 * W ^ 2 := by
    calc
      (razShpilkaLayerBasesCounted A d le_rfl).val.length * (2 * W) ≤ W * (2 * W) :=
        Nat.mul_le_mul_right _ hfinal_len
      _ = 2 * W ^ 2 := by ring
  calc
    (razShpilkaLayerBasesCounted A d le_rfl).ops +
        (razShpilkaLayerBasesCounted A d le_rfl).val.length * (2 * W) ≤
        (6 * d * n * W ^ 3 + W + 1) + 2 * W ^ 2 := Nat.add_le_add hfinal_ops hdot
    _ = 6 * d * n * W ^ 3 + 2 * W ^ 2 + W + 1 := by ring

/-- Pure `O(d * n * W^3)` bound whenever `d, n, W ≥ 1`. -/
theorem raz_shpilka_opCount_cubic_le {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (hd : 1 ≤ d) (hn : 1 ≤ n) (hW : 1 ≤ W) :
    (razShpilkaZeroTestCounted A).ops ≤ 10 * d * n * W ^ 3 := by
  have hbound := raz_shpilka_opCount_bound A
  have hdn : 1 ≤ d * n := Nat.mul_le_mul hd hn
  have hW2 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW (by omega)
  have hW1 : W ≤ W ^ 3 := by simpa using Nat.pow_le_pow_right hW (by omega : 1 ≤ 3)
  have h1 : 1 ≤ W ^ 3 := Nat.one_le_pow 3 W hW
  have htail : 2 * W ^ 2 + W + 1 ≤ 4 * d * n * W ^ 3 := by
    calc
      2 * W ^ 2 + W + 1 ≤ 2 * W ^ 3 + W ^ 3 + W ^ 3 := by omega
      _ = 4 * 1 * W ^ 3 := by ring
      _ ≤ 4 * (d * n) * W ^ 3 := by
        exact Nat.mul_le_mul_right (W ^ 3) (Nat.mul_le_mul_left 4 hdn)
      _ = 4 * d * n * W ^ 3 := by ring
  calc
    (razShpilkaZeroTestCounted A).ops ≤ 6 * d * n * W ^ 3 + (2 * W ^ 2 + W + 1) := by
      simpa [add_assoc] using hbound
    _ ≤ 6 * d * n * W ^ 3 + 4 * d * n * W ^ 3 := Nat.add_le_add_left htail _
    _ = 10 * d * n * W ^ 3 := by ring

/-! ## Section 6: Matrix-Checkable Raz–Shpilka Zero Certificate -/

/-- Matrix-checkable Raz–Shpilka certificate witnessing `A.evalFormal = 0`.
At each layer `t : Fin (d + 1)`, `basis t` is a `W × W` row-basis matrix whose rows span all
reachable length-`t` state vectors of `A`, witnessed by `startCoeffs` and `transCoeffs`. -/
structure RazShpilkaZeroCert {R : Type*} {n d W : Nat} (A : HomogNCABP R n d W) : Type _ where
  -- Layer row-basis matrix `B_t` (`W × W`) for `t : Fin (d + 1)`.
  basis : Fin (d + 1) → Fin W → Fin W → R
  -- Row vector expressing `A.startVec` in `B_0`: `startCoeffs ᵥ* B_0 = A.startVec`.
  startCoeffs : Fin W → R
  -- Transition coefficient matrices `C_{t,i}` satisfying `B_t * M_{t,i} = C_{t,i} * B_{t+1}`.
  transCoeffs : Fin d → Fin n → Fin W → Fin W → R

namespace RazShpilkaZeroCert

/-- Algebraic validity conditions for `RazShpilkaZeroCert`, expressed purely via matrix and
vector multiplication:
1. `startCoeffs ᵥ* basis 0 = A.startVec`
2. For every layer `t` and variable `i`, `basis t * M_{t,i} = transCoeffs t i * basis (t + 1)`
3. `basis d *ᵥ A.acceptVec = 0`. -/
def Valid {R : Type*} [Semiring R] {n d W : Nat} {A : HomogNCABP R n d W}
    (cert : RazShpilkaZeroCert A) : Prop :=
  vecMatMul cert.startCoeffs (cert.basis 0) = A.startVec ∧
    (∀ (t : Fin d) (i : Fin n),
      matMul (cert.basis t.castSucc) (A.layerWeight t i) =
        matMul (cert.transCoeffs t i) (cert.basis t.succ)) ∧
    matVecMul (cert.basis (Fin.last d)) A.acceptVec = 0

/-- Computable `Bool` matrix-multiplication verifier for `RazShpilkaZeroCert`. -/
def check {R : Type*} [Semiring R] [DecidableEq R] {n d W : Nat} {A : HomogNCABP R n d W}
    (cert : RazShpilkaZeroCert A) : Bool :=
  let vecEq := fun u v : Fin W → R => (List.finRange W).all fun j => decide (u j = v j)
  let matEq := fun X Y : Fin W → Fin W → R =>
    (List.finRange W).all fun r => vecEq (X r) (Y r)
  vecEq (vecMatMul cert.startCoeffs (cert.basis 0)) A.startVec &&
    ((List.finRange d).all fun t =>
      (List.finRange n).all fun i =>
        matEq (matMul (cert.basis t.castSucc) (A.layerWeight t i))
          (matMul (cert.transCoeffs t i) (cert.basis t.succ))) &&
    vecEq (matVecMul (cert.basis (Fin.last d)) A.acceptVec) 0

/-- Decidable Boolean check `cert.check = true` is equivalent to `cert.Valid`. -/
@[simp]
lemma check_eq_true_iff {R : Type*} [Semiring R] [DecidableEq R] {n d W : Nat}
    {A : HomogNCABP R n d W} (cert : RazShpilkaZeroCert A) :
    cert.check = true ↔ cert.Valid := by
  simp only [check, Valid, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies]
  constructor
  · rintro ⟨⟨h0, htrans⟩, hlast⟩
    refine ⟨funext h0, fun t i => funext fun r => funext fun c => htrans t i r c, funext hlast⟩
  · rintro ⟨h0, htrans, hlast⟩
    refine ⟨⟨fun j => congrFun h0 j, fun t i r c => congrFun (congrFun (htrans t i) r) c⟩,
      fun j => congrFun hlast j⟩

/-- Soundness of `RazShpilkaZeroCert` over any commutative ring `R`: any valid matrix
certificate implies `A.evalFormal = 0`. -/
theorem evalFormal_eq_zero {R : Type*} [CommRing R] {n d W : Nat}
    {A : HomogNCABP R n d W} {cert : RazShpilkaZeroCert A} (hcert : cert.Valid) :
    A.evalFormal = 0 := by
  rcases hcert with ⟨hstart, htrans, hacc⟩
  have hlayer : ∀ (t : Nat) (ht : t ≤ d) (w : NCMonomial n), w.length = t →
      ∃ α : Fin W → R, layerStateVec A t ht w = vecMatMul α (cert.basis ⟨t, Nat.lt_succ_of_le ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht w hw
      have hw1 : w = 1 := by
        apply freeMonoid_eq_one_of_toList_nil
        apply List.eq_nil_of_length_eq_zero
        rw [← freeMonoid_length_eq_toList_length]
        exact hw
      subst hw1
      refine ⟨cert.startCoeffs, ?_⟩
      ext v
      have h0 : (⟨0, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, hstart]
      simp [layerStateVec]
    | succ t ih =>
      intro ht m hm
      rcases freeMonoid_eq_mul_of_of_length_succ m hm with ⟨w, i, hw, rfl⟩
      obtain ⟨α, hα⟩ := ih (Nat.le_of_succ_le ht) w hw
      refine ⟨vecMatMul α (cert.transCoeffs ⟨t, ht⟩ i), ?_⟩
      have hstep : layerStateVec A (t + 1) ht (w * FreeMonoid.of i) =
          vecMatMul (layerStateVec A t (Nat.le_of_succ_le ht) w) (A.layerWeight ⟨t, ht⟩ i) := by
        ext v
        simp only [layerStateVec, vecMatMul, HomogNCABP.coeff_stateFormal_mul_of A t ht w i v,
          HomogNCABP.stepRow]
      rw [hstep, hα, vecMatMul_vecMatMul, vecMatMul_vecMatMul]
      have hcast : (⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ : Fin (d + 1)) =
          (⟨t, ht⟩ : Fin d).castSucc := rfl
      have hsucc : (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (d + 1)) =
          (⟨t, ht⟩ : Fin d).succ := rfl
      rw [hcast, hsucc, htrans ⟨t, ht⟩ i]
  rw [HomogNCABP.evalFormal_eq_zero_iff_state_dot]
  intro w hw
  obtain ⟨α, hα⟩ := hlayer d le_rfl w hw
  have hst : (fun v => (A.stateFormal d le_rfl v).coeff w) =
      vecMatMul α (cert.basis (Fin.last d)) := by
    ext v
    exact congrFun hα v
  rw [hst, dotVec_vecMatMul, hacc]
  simp [HomogNCABP.dotVec]

end RazShpilkaZeroCert

/-- Embed a `PivotBasis F W` into a `W × W` row matrix by padding unused rows with zero vectors. -/
def basisToMatrix {F : Type*} [Zero F] {W : Nat} (B : PivotBasis F W) : Fin W → Fin W → F :=
  fun k => if h : k.val < B.length then (B[k.val]).2 else vecZero

/-- Pad a reduction coefficient list `cs : List F` to `Fin W → F` with trailing zeros. -/
def coeffsToVec {F : Type*} [Zero F] {W : Nat} (cs : List F) : Fin W → F :=
  fun k => cs.getD k.val 0

private lemma vecLinComb_zipCoeffs_eq_sum {F : Type*} [Ring F] {W : Nat}
    (cs : List F) (B : PivotBasis F W) (hcs : cs.length = B.length) (j : Fin W) :
    vecLinComb (zipCoeffs cs B) j = ∑ k : Fin B.length, cs[k.val] * (B[k.val]).2 j := by
  induction B generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [zipCoeffs]
    | cons _ _ => simp at hcs
  | cons r bs ih =>
    cases cs with
    | nil => simp at hcs
    | cons c cs' =>
      rcases r with ⟨p, b⟩
      simp only [zipCoeffs, vecLinComb_cons, vecAdd_apply, vecScale_apply, List.length_cons] at hcs ⊢
      rw [Fin.sum_univ_succ]
      congr 1
      simpa using ih cs' (Nat.succ.inj hcs)

private lemma list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma list_getD_eq_default {α : Type*} (xs : List α) (d : α) {i : Nat}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- Matrix-vector multiplication of `coeffsToVec (reduceCoeffs B v)` against `basisToMatrix B`
recovers `vecLinComb (zipCoeffs (reduceCoeffs B v) B)`. -/
lemma vecMatMul_coeffsToVec_basisToMatrix {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : B.length ≤ W) (v : Fin W → F) :
    vecMatMul (coeffsToVec (reduceCoeffs B v)) (basisToMatrix B) =
      vecLinComb (zipCoeffs (reduceCoeffs B v) B) := by
  ext j
  rw [vecLinComb_zipCoeffs_eq_sum (reduceCoeffs B v) B (reduceCoeffs_length B v) j]
  simp only [vecMatMul, coeffsToVec, basisToMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (reduceCoeffs B v).getD i 0 *
      (if h : i < B.length then (B[i]).2 else vecZero) j)]
  have hW : Finset.range W = Finset.range (B.length + (W - B.length)) :=
    congrArg Finset.range (Nat.add_sub_cancel' hB).symm
  rw [hW, Finset.sum_range_add]
  have htail : ∑ k ∈ Finset.range (W - B.length),
      (reduceCoeffs B v).getD (B.length + k) 0 *
        (if h : B.length + k < B.length then (B[B.length + k]).2 else vecZero) j = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hge : (reduceCoeffs B v).length ≤ B.length + k := by
      rw [reduceCoeffs_length]
      exact Nat.le_add_right _ _
    rw [list_getD_eq_default _ _ hge, zero_mul]
  rw [htail, add_zero]
  have hrhs : (∑ k : Fin B.length, (reduceCoeffs B v)[k.val] * (B[k.val]).2 j) =
      ∑ x ∈ Finset.range B.length,
        (reduceCoeffs B v).getD x 0 * (if h : x < B.length then (B[x]).2 else vecZero) j := by
    trans (∑ k : Fin B.length,
        (reduceCoeffs B v).getD k.val 0 *
          (if h : k.val < B.length then (B[k.val]).2 else vecZero) j)
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hkc : k.val < (reduceCoeffs B v).length := by
        simp [reduceCoeffs_length]
      rw [list_getD_eq_getElem _ _ hkc]
      simp [k.isLt]
    · exact Fin.sum_univ_eq_sum_range (fun x =>
        (reduceCoeffs B v).getD x 0 * (if h : x < B.length then (B[x]).2 else vecZero) j) B.length
  exact hrhs.symm

/-- When `v ∈ InVecSpan (basisVecs B)`, its padded reduction vector reconstructs `v` via
`basisToMatrix B`. -/
lemma vecMatMul_coeffsToVec_basisToMatrix_of_inSpan {F : Type*} [Ring F] {W : Nat}
    {B : PivotBasis F W} (hB : ValidBasis B) {v : Fin W → F} (hv : InVecSpan (basisVecs B) v) :
    vecMatMul (coeffsToVec (reduceCoeffs B v)) (basisToMatrix B) = v := by
  rw [vecMatMul_coeffsToVec_basisToMatrix hB.length_le v]
  have hr : reduceVec B v = vecZero := (reduceVec_eq_zero_iff_inVecSpan hB v).mpr hv
  have hrec := vecAdd_linComb_reduceCoeffs B v
  rwa [hr, vecAdd_vecZero] at hrec

/-- Construct a `RazShpilkaZeroCert A` deterministically whenever `razShpilkaZeroTest A = true`. -/
def razShpilkaBuildCert {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) : RazShpilkaZeroCert A where
  basis t := basisToMatrix (razShpilkaLayerBases A t.val (Nat.lt_succ_iff.mp t.isLt))
  startCoeffs := coeffsToVec (reduceCoeffs (razShpilkaLayerBases A 0 (Nat.zero_le d)) A.startVec)
  transCoeffs t i u :=
    let prev := razShpilkaLayerBases A t.val (Nat.le_of_lt t.isLt)
    let next := razShpilkaLayerBases A (t.val + 1) t.isLt
    if _hu : u.val < prev.length then
      coeffsToVec (reduceCoeffs next (HomogNCABP.stepRow (A.layerWeight t i) (prev[u.val]).2))
    else
      0

/-- When `razShpilkaZeroTest A = true`, `razShpilkaBuildCert A` is a valid matrix-checkable
certificate. -/
theorem razShpilkaBuildCert_valid {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) (h : razShpilkaZeroTest A = true) :
    (razShpilkaBuildCert A).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · have hB0 : ValidBasis (razShpilkaLayerBases A 0 (Nat.zero_le d)) :=
      validBasis_razShpilkaLayerBases A 0 (Nat.zero_le d)
    have hstart : InVecSpan (basisVecs (razShpilkaLayerBases A 0 (Nat.zero_le d))) A.startVec := by
      simp only [razShpilkaLayerBases]
      exact (inVecSpan_insertVec_iff validBasis_nil A.startVec A.startVec).mpr
        (inVecSpan_mem List.mem_cons_self)
    exact vecMatMul_coeffsToVec_basisToMatrix_of_inSpan hB0 hstart
  · intro t i
    ext u c
    let prev := razShpilkaLayerBases A t.val (Nat.le_of_lt t.isLt)
    let next := razShpilkaLayerBases A (t.val + 1) t.isLt
    have hnext : ValidBasis next := validBasis_razShpilkaLayerBases A (t.val + 1) t.isLt
    have hmat_lhs : matMul ((razShpilkaBuildCert A).basis t.castSucc) (A.layerWeight t i) u c =
        HomogNCABP.stepRow (A.layerWeight t i) (basisToMatrix prev u) c := by
      simp [matMul, HomogNCABP.stepRow, razShpilkaBuildCert, prev]
    have hmat_rhs : matMul ((razShpilkaBuildCert A).transCoeffs t i)
          ((razShpilkaBuildCert A).basis t.succ) u c =
        vecMatMul ((razShpilkaBuildCert A).transCoeffs t i u) (basisToMatrix next) c := by
      simp [matMul, vecMatMul, razShpilkaBuildCert, Fin.val_succ, next]
    rw [hmat_lhs, hmat_rhs]
    by_cases hu : u.val < prev.length
    · have hu_row : (prev[u.val]).2 ∈ basisVecs prev := by
        simp only [basisVecs, List.mem_map]
        exact ⟨prev[u.val], List.getElem_mem hu, rfl⟩
      have hspan_next : InVecSpan (basisVecs next)
          (HomogNCABP.stepRow (A.layerWeight t i) (prev[u.val]).2) := by
        change InVecSpan (basisVecs (razShpilkaBasisStep (A.layerWeight t) prev)) _
        rw [inVecSpan_razShpilkaBasisStep_iff]
        refine inVecSpan_mem ?_
        rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_map_of_mem hu_row⟩
      have htrans_eq : (razShpilkaBuildCert A).transCoeffs t i u =
          coeffsToVec (reduceCoeffs next (HomogNCABP.stepRow (A.layerWeight t i) (prev[u.val]).2)) := by
        dsimp only [razShpilkaBuildCert]
        split_ifs with hu'
        · rfl
        · exact absurd hu hu'
      rw [htrans_eq, vecMatMul_coeffsToVec_basisToMatrix_of_inSpan hnext hspan_next]
      simp [basisToMatrix, hu]
    · have hbasis0 : basisToMatrix prev u = vecZero := by
        ext k
        simp [basisToMatrix, hu]
      have htrans0 : (razShpilkaBuildCert A).transCoeffs t i u = 0 := by
        dsimp only [razShpilkaBuildCert]
        split_ifs with hu'
        · exact absurd hu' hu
        · rfl
      rw [hbasis0, stepRow_vecZero, htrans0]
      simp [vecMatMul]
  · ext u
    simp only [matVecMul, razShpilkaBuildCert, basisToMatrix, Pi.zero_apply]
    let B := razShpilkaLayerBases A d le_rfl
    change (∑ j : Fin W, (if h : u.val < B.length then (B[u.val]).2 else vecZero) j *
      A.acceptVec j) = 0
    by_cases hu : u.val < B.length
    · simp only [hu, ↓reduceDIte]
      have hall := of_decide_eq_true (List.all_eq_true.mp h (B[u.val]) (List.getElem_mem hu))
      exact hall
    · simp [hu]

/-- Equivalence between `razShpilkaZeroTest A = true`, `A.evalFormal = 0`, and existence of a
matrix-checkable `RazShpilkaZeroCert A`. -/
theorem raz_shpilka_zero_iff_exists_cert {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (A : HomogNCABP F n d W) :
    razShpilkaZeroTest A = true ↔
      ∃ cert : RazShpilkaZeroCert A, cert.check = true := by
  constructor
  · intro h
    refine ⟨razShpilkaBuildCert A, ?_⟩
    rw [RazShpilkaZeroCert.check_eq_true_iff]
    exact razShpilkaBuildCert_valid A h
  · rintro ⟨cert, hcert⟩
    rw [RazShpilkaZeroCert.check_eq_true_iff] at hcert
    exact (raz_shpilka_ncabp_zero_iff A).mpr (RazShpilkaZeroCert.evalFormal_eq_zero hcert)

/-! ## Section 7: Deterministic PIT for Non-Commutative Formulas (`NCFormula`) -/

/-- Deterministic polynomial-time white-box identity test for `NCFormula F n`:
compile `F` into `ncFormulaToHomogNCABP F` and run `razShpilkaZeroTest`. -/
def ncFormulaZeroTest {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) : Bool :=
  razShpilkaZeroTest (ncFormulaToHomogNCABP Fform)

/-- Deterministic equivalence test for two non-commutative formulas `F₁, F₂ : NCFormula F n`. -/
def ncFormulaEquivTest {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (F₁ F₂ : NCFormula F n) : Bool :=
  ncFormulaZeroTest (F₁.sub F₂)

/-- Instrumented `NCFormula` zero test tracking exact field operations on `ncFormulaToHomogNCABP F`. -/
def ncFormulaZeroTestCounted {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) : OpCounted Bool :=
  razShpilkaZeroTestCounted (ncFormulaToHomogNCABP Fform)

/-- The instrumented `NCFormula` zero test returns the same Boolean as `ncFormulaZeroTest`. -/
@[simp]
theorem ncFormulaZeroTestCounted_val {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) :
    (ncFormulaZeroTestCounted Fform).val = ncFormulaZeroTest Fform :=
  razShpilkaZeroTestCounted_val (ncFormulaToHomogNCABP Fform)

/-- Soundness and completeness of deterministic `NCFormula` PIT over any field `F`:
`ncFormulaZeroTest Fform = true ↔ Fform.evalFormal = 0`. -/
theorem ncFormulaZeroTest_iff_evalFormal_eq_zero {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) :
    ncFormulaZeroTest Fform = true ↔ Fform.evalFormal = 0 := by
  rw [ncFormulaZeroTest, raz_shpilka_ncabp_zero_iff, evalFormal_ncFormulaToHomogNCABP_eq_zero_iff]

/-- Soundness and completeness of deterministic `NCFormula` equivalence testing over any field `F`. -/
theorem ncFormulaEquivTest_iff_evalFormal_eq {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (F₁ F₂ : NCFormula F n) :
    ncFormulaEquivTest F₁ F₂ = true ↔ F₁.evalFormal = F₂.evalFormal := by
  rw [ncFormulaEquivTest, ncFormulaZeroTest_iff_evalFormal_eq_zero, NCFormula.evalFormal_sub,
    sub_eq_zero]

/-- If `ncFormulaZeroTest Fform = true`, then `Fform.evalPoint x = 0` for all `x : Fin n → F`. -/
theorem ncFormula_evalPoint_zero_of_zeroTest {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) (h : ncFormulaZeroTest Fform = true) (x : Fin n → F) :
    Fform.evalPoint x = 0 := by
  rw [← NCFormula.evalNCPolyAlg_evalFormal,
    (ncFormulaZeroTest_iff_evalFormal_eq_zero Fform).mp h, map_zero]

/-- Explicit polynomial upper bound `O((n + 1) * F.size^7)` on field operations executed by
`ncFormulaZeroTestCounted F`. -/
theorem ncFormulaZeroTest_opCount_bound {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (Fform : NCFormula F n) :
    (ncFormulaZeroTestCounted Fform).ops ≤ 421 * (n + 1) * Fform.size ^ 7 := by
  let A := ncFormulaToHomogNCABP Fform
  have hbase := raz_shpilka_opCount_bound A
  change (razShpilkaZeroTestCounted A).ops ≤ _
  have hS : 1 ≤ Fform.size := Fform.size_pos
  have hd : Fform.synDeg ≤ Fform.size := Fform.synDeg_le_size
  have hW : (Fform.synDeg + 1) * ncFormulaVerts Fform ≤ 2 * (Fform.size + 1) * Fform.size :=
    ncFormulaToHomogNCABP_width_le Fform
  have hW4 : 2 * (Fform.size + 1) * Fform.size ≤ 4 * Fform.size ^ 2 := by
    have h1 : Fform.size + 1 ≤ 2 * Fform.size := by omega
    calc
      2 * (Fform.size + 1) * Fform.size ≤ 2 * (2 * Fform.size) * Fform.size :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
      _ = 4 * Fform.size ^ 2 := by ring
  have hWle : (Fform.synDeg + 1) * ncFormulaVerts Fform ≤ 4 * Fform.size ^ 2 := le_trans hW hW4
  have hW3 : ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 3 ≤ 64 * Fform.size ^ 6 := by
    calc
      ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 3 ≤ (4 * Fform.size ^ 2) ^ 3 :=
        Nat.pow_le_pow_left hWle 3
      _ = 64 * Fform.size ^ 6 := by ring
  have hW2 : ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 2 ≤ 16 * Fform.size ^ 4 := by
    calc
      ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 2 ≤ (4 * Fform.size ^ 2) ^ 2 :=
        Nat.pow_le_pow_left hWle 2
      _ = 16 * Fform.size ^ 4 := by ring
  have h1 : 6 * Fform.synDeg * (n + 1) *
      ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 3 ≤ 384 * (n + 1) * Fform.size ^ 7 := by
    calc
      6 * Fform.synDeg * (n + 1) * ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 3 ≤
          6 * Fform.size * (n + 1) * (64 * Fform.size ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 6 hd)) hW3
      _ = 384 * (n + 1) * Fform.size ^ 7 := by ring
  have hS_pow : ∀ a b : Nat, a ≤ b → Fform.size ^ a ≤ Fform.size ^ b := fun a b hab =>
    Nat.pow_le_pow_right hS hab
  have hS7_ge_1 : 1 ≤ Fform.size ^ 7 := Nat.one_le_pow 7 _ hS
  have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hS7_le : Fform.size ^ 7 ≤ (n + 1) * Fform.size ^ 7 := Nat.le_mul_of_pos_left _ hn1
  have htail : 2 * ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 2 +
      (Fform.synDeg + 1) * ncFormulaVerts Fform + 1 ≤ 37 * (n + 1) * Fform.size ^ 7 := by
    have h4 : Fform.size ^ 4 ≤ Fform.size ^ 7 := hS_pow 4 7 (by omega)
    have h2 : Fform.size ^ 2 ≤ Fform.size ^ 7 := hS_pow 2 7 (by omega)
    calc
      2 * ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 2 +
          (Fform.synDeg + 1) * ncFormulaVerts Fform + 1 ≤
          2 * (16 * Fform.size ^ 4) + 4 * Fform.size ^ 2 + 1 := by omega
      _ ≤ 32 * Fform.size ^ 7 + 4 * Fform.size ^ 7 + Fform.size ^ 7 := by omega
      _ = 37 * Fform.size ^ 7 := by ring
      _ ≤ 37 * ((n + 1) * Fform.size ^ 7) := Nat.mul_le_mul_left 37 hS7_le
      _ = 37 * (n + 1) * Fform.size ^ 7 := by ring
  calc
    (razShpilkaZeroTestCounted A).ops ≤
        6 * Fform.synDeg * (n + 1) * ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 3 +
          (2 * ((Fform.synDeg + 1) * ncFormulaVerts Fform) ^ 2 +
            (Fform.synDeg + 1) * ncFormulaVerts Fform + 1) := by
      simpa [add_assoc] using hbase
    _ ≤ 384 * (n + 1) * Fform.size ^ 7 + 37 * (n + 1) * Fform.size ^ 7 :=
      Nat.add_le_add h1 htail
    _ = 421 * (n + 1) * Fform.size ^ 7 := by ring

end PNP.RazShpilkaDeterministicNCPIT
