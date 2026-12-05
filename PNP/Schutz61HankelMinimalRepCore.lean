/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import PNP.Schutz61WeightedAutomataCore

/-!
# Hankel Matrices, Finite-Rank Characterization, and Minimal Realization (Schützenberger 1961)

This module formalizes the Hankel-matrix characterization of recognizable formal power series over
a field `K` — originating in M. P. Schützenberger (1961), *"On the definition of a family of
automata"*, *Information and Control* **4**(2–3):245–270, `doi:10.1016/s0019-9958(61)80020-x`,
and formulated in explicit Hankel-rank form by Carlyle–Paz (1971) and Fliess (1974).

## Main Definitions and Results

1. **Infinite Hankel Matrix and Row Space:**
   - `hankel S u v := S (u ++ v)`, left-quotient series `leftQuot S u`, right-quotient series
     `rightQuot S v`, row span `HankelRowSpace S`, `HasFiniteHankelRank S`, and `hankelDim S`.
2. **Flagship Theorem 1 (`exists_wfa_le_iff_hankel_dim_le`):**
   - A formal power series `S : List α → K` over a field `K` is realized by a `WFA` of dimension
     `≤ k` if and only if `HankelRowSpace S` is finite-dimensional with `hankelDim S ≤ k`.
   - **Constructive Minimal Realization (`minimalWFAOfBasis`, `minimalWFA`):** Given any finite
     basis of `HankelRowSpace S`, builds an explicit `WFA` of exact dimension `hankelDim S`
     realizing `S`.
   - **Similarity Uniqueness (`minimal_wfa_unique_up_to_similarity`):** Any two minimal
     realizations of `S` (dimension `= hankelDim S`) are conjugate by an invertible matrix `P`
     (`B.init = A.init ᵥ* P⁻¹`, `B.trans a = P * A.trans a * P⁻¹`, `B.final = P *ᵥ A.final`).
3. **Hankel Submatrix Rank Lower Bound & Myhill–Nerode Specialization:**
   - `hankelDim_ge_of_submatrix_unit` and `not_hasFiniteHankelRank_of_unbounded_unit_submatrix`.
   - `dfa_states_ge_hankel_rank`: every finite `DFA` has at least `hankelDim` states.
4. **Exponential `WFA`-vs.-`DFA` Separation & Non-Boolean Counting Series:**
   - Exact `{0, 1}` indicator series of `kthFromEndLang k` (`k ≥ 1`) realized by a `(k + 1)`-state
     `WFA` over any field `K`, while every `DFA` requires at least `2 ^ k` states
     (`wfa_vs_dfa_exponential_separation`).
   - Exact `2`-state `ℚ`-`WFA`s computing binary integer value (`binValWFA`) and Fibonacci numbers
     (`fibWFA`).
-/

namespace PNP.Schutz61HankelMinimalRepCore

open scoped Matrix BigOperators
open PNP.Schutz61WeightedAutomataCore

/-! ## Section 1: Hankel Matrix, Quotients, and Row Space -/

/-- The infinite Hankel matrix `H_S(u, v) = S (u ++ v)` associated to a formal power series `S`. -/
def hankel {α K : Type*} (S : WordSeries α K) (u v : List α) : K :=
  S (u ++ v)

/-- The left quotient (Hankel row) `u⁻¹ S : v ↦ S (u ++ v)` of a formal power series `S`. -/
def leftQuot {α K : Type*} (S : WordSeries α K) (u : List α) : WordSeries α K :=
  fun v => S (u ++ v)

/-- The right quotient (Hankel column) `S v⁻¹ : u ↦ S (u ++ v)` of a formal power series `S`. -/
def rightQuot {α K : Type*} (S : WordSeries α K) (v : List α) : WordSeries α K :=
  fun u => S (u ++ v)

/-- Left quotient by the empty word is the original series `S`. -/
@[simp] theorem leftQuot_nil {α K : Type*} (S : WordSeries α K) :
    leftQuot S [] = S := rfl

/-- Left quotient composes with word concatenation. -/
theorem leftQuot_append {α K : Type*} (S : WordSeries α K) (u v : List α) :
    leftQuot (leftQuot S u) v = leftQuot S (u ++ v) := by
  funext w
  simp [leftQuot, List.append_assoc]

/-- The row span of the Hankel matrix of `S`, i.e., the `K`-linear span of all left quotients
`{ leftQuot S u | u : List α }` inside `WordSeries α K`. -/
def HankelRowSpace {α K : Type*} [Field K] (S : WordSeries α K) :
    Submodule K (WordSeries α K) :=
  Submodule.span K (Set.range (leftQuot S))

/-- Predicate asserting that the Hankel row space of `S` is finite-dimensional over `K`. -/
def HasFiniteHankelRank {α K : Type*} [Field K] (S : WordSeries α K) : Prop :=
  Module.Finite K (HankelRowSpace S)

/-- The Hankel rank (vector-space dimension over `K`) of `HankelRowSpace S`. -/
noncomputable def hankelDim {α K : Type*} [Field K] (S : WordSeries α K) : ℕ :=
  Module.finrank K (HankelRowSpace S)

/-- Every left quotient `leftQuot S u` lies in `HankelRowSpace S`. -/
theorem leftQuot_mem_hankelRowSpace {α K : Type*} [Field K] (S : WordSeries α K) (u : List α) :
    leftQuot S u ∈ HankelRowSpace S :=
  Submodule.subset_span ⟨u, rfl⟩

/-- `S` itself lies in `HankelRowSpace S`. -/
theorem self_mem_hankelRowSpace {α K : Type*} [Field K] (S : WordSeries α K) :
    S ∈ HankelRowSpace S := by
  simpa using leftQuot_mem_hankelRowSpace S []

/-- The `K`-linear left-shift operator `(leftShift a f) v = f (a :: v)` on `WordSeries α K`. -/
def leftShift {α K : Type*} [Field K] (a : α) : WordSeries α K →ₗ[K] WordSeries α K where
  toFun f v := f (a :: v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `leftShift a` to `leftQuot S u` yields `leftQuot S (u ++ [a])`. -/
@[simp] theorem leftShift_leftQuot {α K : Type*} [Field K] (S : WordSeries α K)
    (a : α) (u : List α) :
    leftShift a (leftQuot S u) = leftQuot S (u ++ [a]) := by
  funext v
  simp [leftShift, leftQuot, List.append_assoc]

/-- `HankelRowSpace S` is invariant under `leftShift a` for every symbol `a`. -/
theorem leftShift_mem_hankelRowSpace {α K : Type*} [Field K] (S : WordSeries α K) (a : α)
    {f : WordSeries α K} (hf : f ∈ HankelRowSpace S) :
    leftShift a f ∈ HankelRowSpace S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨u, rfl⟩
    rw [leftShift_leftQuot]
    exact leftQuot_mem_hankelRowSpace S (u ++ [a])
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- The restricted linear endomorphism `hankelShift S a` of `HankelRowSpace S`. -/
def hankelShift {α K : Type*} [Field K] (S : WordSeries α K) (a : α) :
    HankelRowSpace S →ₗ[K] HankelRowSpace S where
  toFun x := ⟨leftShift a x.1, leftShift_mem_hankelRowSpace S a x.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-! ## Section 2: Observability Map and Hankel Rank Upper Bound -/

/-- The observability linear map sending a state vector `x : Fin n → K` to the suffix series
`v ↦ dotProduct x (A.finalVec v)`. -/
def obsMap {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) :
    (Fin n → K) →ₗ[K] WordSeries α K where
  toFun x v := dotProduct x (A.finalVec v)
  map_add' x y := by
    funext v
    simp [add_dotProduct]
  map_smul' c x := by
    funext v
    simp [smul_dotProduct]

/-- The observability map sends `A.stateVec u` to the left quotient `leftQuot (wfaSeries A) u`. -/
theorem obsMap_stateVec {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) (u : List α) :
    obsMap A (A.stateVec u) = leftQuot (wfaSeries A) u := by
  funext v
  simp [obsMap, leftQuot, wfaSeries_append]

/-- The observability map intertwines right-multiplication by `A.trans a` with `leftShift a`. -/
theorem obsMap_vecMul_trans {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n)
    (x : Fin n → K) (a : α) :
    obsMap A (x ᵥ* A.trans a) = leftShift a (obsMap A x) := by
  funext v
  simp [obsMap, leftShift, WFA.finalVec_cons, Matrix.dotProduct_mulVec]

/-- `HankelRowSpace (wfaSeries A)` is contained in the range of `obsMap A`. -/
theorem hankelRowSpace_le_range_obsMap {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) :
    HankelRowSpace (wfaSeries A) ≤ LinearMap.range (obsMap A) := by
  rw [HankelRowSpace, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact ⟨A.stateVec u, obsMap_stateVec A u⟩

/-- Any series realized by an `n`-state `WFA` has finite Hankel rank. -/
theorem hasFiniteHankelRank_of_wfa {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) :
    HasFiniteHankelRank (wfaSeries A) := by
  have hrange : Module.Finite K (LinearMap.range (obsMap A)) :=
    Module.Finite.range (obsMap A)
  exact Submodule.finiteDimensional_of_le (hankelRowSpace_le_range_obsMap A)

/-- Any series realized by an `n`-state `WFA` has `hankelDim (wfaSeries A) ≤ n`. -/
theorem hankelDim_le_of_wfa {α K : Type*} [Field K] {n : ℕ} (A : WFA α K n) :
    hankelDim (wfaSeries A) ≤ n := by
  have hrange : Module.Finite K (LinearMap.range (obsMap A)) :=
    Module.Finite.range (obsMap A)
  calc
    hankelDim (wfaSeries A)
        ≤ Module.finrank K (LinearMap.range (obsMap A)) :=
          Submodule.finrank_mono (hankelRowSpace_le_range_obsMap A)
    _ ≤ Module.finrank K (Fin n → K) :=
          LinearMap.finrank_range_le (obsMap A)
    _ = n := Module.finrank_fin_fun K

/-! ## Section 3: Constructive Minimal WFA Realization and Flagship Theorem 1 -/

/-- Constructs a minimal `d`-state `WFA` realizing `S` from any `Fin d`-indexed basis `b` of
`HankelRowSpace S`. -/
noncomputable def minimalWFAOfBasis {α K : Type*} [Field K] (S : WordSeries α K) {d : ℕ}
    (b : Module.Basis (Fin d) K (HankelRowSpace S)) : WFA α K d where
  init := b.repr ⟨S, self_mem_hankelRowSpace S⟩
  trans := fun a i j => b.repr (hankelShift S a (b i)) j
  final := fun i => (b i).1 []

private theorem minimalWFAOfBasis_repr_shift {α K : Type*} [Field K] (S : WordSeries α K) {d : ℕ}
    (b : Module.Basis (Fin d) K (HankelRowSpace S)) (a : α) (x : HankelRowSpace S) :
    b.repr x ᵥ* (minimalWFAOfBasis S b).trans a = b.repr (hankelShift S a x) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, minimalWFAOfBasis]
  have hsum :
      (∑ i : Fin d, b.repr x i * b.repr (hankelShift S a (b i)) j) =
        b.repr (∑ i : Fin d, b.repr x i • hankelShift S a (b i)) j := by
    rw [map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  congr 1
  simp_rw [← map_smul]
  rw [← map_sum, b.sum_repr]

/-- On any prefix `u`, the state vector of `minimalWFAOfBasis S b` is the basis coordinate vector
of `leftQuot S u`. -/
theorem minimalWFAOfBasis_stateVec {α K : Type*} [Field K] (S : WordSeries α K) {d : ℕ}
    (b : Module.Basis (Fin d) K (HankelRowSpace S)) (u : List α) :
    (minimalWFAOfBasis S b).stateVec u =
      b.repr ⟨leftQuot S u, leftQuot_mem_hankelRowSpace S u⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
      simp [minimalWFAOfBasis]
  | append_singleton u a ih =>
      rw [WFA.stateVec_concat, ih, minimalWFAOfBasis_repr_shift]
      exact congrArg (fun y => (b.repr y : Fin d → K)) (Subtype.ext (leftShift_leftQuot S a u))

/-- `minimalWFAOfBasis S b` realizes `S` identically. -/
theorem minimalWFAOfBasis_series {α K : Type*} [Field K] (S : WordSeries α K) {d : ℕ}
    (b : Module.Basis (Fin d) K (HankelRowSpace S)) :
    wfaSeries (minimalWFAOfBasis S b) = S := by
  funext u
  rw [wfaSeries, minimalWFAOfBasis_stateVec]
  simp only [dotProduct, minimalWFAOfBasis]
  have hval :
      (∑ i : Fin d, b.repr ⟨leftQuot S u, leftQuot_mem_hankelRowSpace S u⟩ i * (b i).1 []) =
        (∑ i : Fin d, b.repr ⟨leftQuot S u, leftQuot_mem_hankelRowSpace S u⟩ i • b i).1 [] := by
    rw [Submodule.coe_sum]
    simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [hval, b.sum_repr]
  simp [leftQuot]

/-- Canonical minimal `WFA` of exact dimension `hankelDim S` realizing any finite-Hankel-rank
series `S`. -/
noncomputable def minimalWFA {α K : Type*} [Field K] (S : WordSeries α K)
    (hfin : HasFiniteHankelRank S) : WFA α K (hankelDim S) :=
  letI : Module.Finite K (HankelRowSpace S) := hfin
  minimalWFAOfBasis S (Module.finBasis K (HankelRowSpace S))

/-- `minimalWFA S hfin` realizes `S`. -/
theorem minimalWFA_series {α K : Type*} [Field K] (S : WordSeries α K)
    (hfin : HasFiniteHankelRank S) :
    wfaSeries (minimalWFA S hfin) = S := by
  have : Module.Finite K (HankelRowSpace S) := hfin
  exact minimalWFAOfBasis_series S (Module.finBasis K (HankelRowSpace S))

/-- Minimality: every `WFA` realizing `S` has at least `hankelDim S` states. -/
theorem minimalWFA_minimal {α K : Type*} [Field K] {S : WordSeries α K} {m : ℕ}
    (B : WFA α K m) (hB : wfaSeries B = S) :
    hankelDim S ≤ m := by
  rw [← hB]
  exact hankelDim_le_of_wfa B

/-- **Flagship Theorem 1 (Schützenberger–Fliess–Carlyle–Paz Finite-Rank Hankel Theorem):**
A formal power series `S : List α → K` over a field `K` is recognizable by a `WFA` of state
dimension `≤ k` if and only if its Hankel row space is finite-dimensional of dimension `≤ k`. -/
theorem exists_wfa_le_iff_hankel_dim_le {α K : Type*} [Field K] (S : WordSeries α K) (k : ℕ) :
    (∃ (m : ℕ) (_ : m ≤ k) (A : WFA α K m), wfaSeries A = S) ↔
      (HasFiniteHankelRank S ∧ hankelDim S ≤ k) := by
  constructor
  · rintro ⟨m, hmk, A, rfl⟩
    exact ⟨hasFiniteHankelRank_of_wfa A, (hankelDim_le_of_wfa A).trans hmk⟩
  · rintro ⟨hfin, hdk⟩
    exact ⟨hankelDim S, hdk, minimalWFA S hfin, minimalWFA_series S hfin⟩

/-- Unbounded-dimension corollary: `S` is recognizable by some finite `WFA` iff `HankelRowSpace S`
is finite-dimensional over `K`. -/
theorem exists_wfa_iff_hasFiniteHankelRank {α K : Type*} [Field K] (S : WordSeries α K) :
    (∃ (n : ℕ) (A : WFA α K n), wfaSeries A = S) ↔ HasFiniteHankelRank S := by
  constructor
  · rintro ⟨n, A, rfl⟩
    exact hasFiniteHankelRank_of_wfa A
  · intro hfin
    exact ⟨hankelDim S, minimalWFA S hfin, minimalWFA_series S hfin⟩

/-! ## Section 4: Uniqueness of Minimal Realizations up to Invertible Similarity -/

private noncomputable def obsEquivOfMinimal {α K : Type*} [Field K] {S : WordSeries α K} {d : ℕ}
    (A : WFA α K d) (hA : wfaSeries A = S) (hd : d = hankelDim S) :
    (Fin d → K) ≃ₗ[K] HankelRowSpace S := by
  have hle : HankelRowSpace S ≤ LinearMap.range (obsMap A) := by
    rw [← hA]
    exact hankelRowSpace_le_range_obsMap A
  have hfin_range : Module.Finite K (LinearMap.range (obsMap A)) :=
    Module.Finite.range (obsMap A)
  have hdim_range_ge : d ≤ Module.finrank K (LinearMap.range (obsMap A)) :=
    hd.le.trans (Submodule.finrank_mono hle)
  have hdim_range_le : Module.finrank K (LinearMap.range (obsMap A)) ≤ d := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (obsMap A)
  have hdim_range_eq : Module.finrank K (LinearMap.range (obsMap A)) = d :=
    le_antisymm hdim_range_le hdim_range_ge
  have hrange_eq : HankelRowSpace S = LinearMap.range (obsMap A) := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    change hankelDim S = Module.finrank K (LinearMap.range (obsMap A))
    rw [hdim_range_eq, hd]
  have hker_zero : Module.finrank K (LinearMap.ker (obsMap A)) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (obsMap A)
    rw [hdim_range_eq, Module.finrank_fin_fun] at hrn
    omega
  have hinj : Function.Injective (obsMap A) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hker_zero
  exact (LinearEquiv.ofInjective (obsMap A) hinj).trans (LinearEquiv.ofEq _ _ hrange_eq.symm)

private theorem obsEquivOfMinimal_val {α K : Type*} [Field K] {S : WordSeries α K} {d : ℕ}
    (A : WFA α K d) (hA : wfaSeries A = S) (hd : d = hankelDim S) (x : Fin d → K) :
    (obsEquivOfMinimal A hA hd x).1 = obsMap A x := rfl

private theorem vecMul_eq_of_linearEquiv {K : Type*} [Field K] {d : ℕ}
    (e : (Fin d → K) →ₗ[K] (Fin d → K)) (x : Fin d → K) :
    x ᵥ* (fun i j => e (Pi.single i 1) j) = e x := by
  funext j
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : K) := by
    funext k
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct]

/-- **Uniqueness up to Invertible Similarity (`minimal_wfa_unique_up_to_similarity`):**
Any two minimal `WFA` realizations `A, B` of `S` (both of state dimension `d = hankelDim S`) are
related by an invertible matrix `P` (`P * Q = 1 ∧ Q * P = 1`, hence `IsUnit P` and `Q = P⁻¹`)
such that `B = A.conjugate P Q`, i.e., `B.init = A.init ᵥ* P⁻¹`,
`B.trans a = P * A.trans a * P⁻¹`, and `B.final = P *ᵥ A.final`. -/
theorem minimal_wfa_unique_up_to_similarity {α K : Type*} [Field K] {S : WordSeries α K} {d : ℕ}
    (A B : WFA α K d) (hA : wfaSeries A = S) (hB : wfaSeries B = S) (hd : d = hankelDim S) :
    ∃ (P Q : Matrix (Fin d) (Fin d) K),
      P * Q = 1 ∧ Q * P = 1 ∧ IsUnit P ∧ Q = P⁻¹ ∧ B = A.conjugate P Q := by
  let eA := obsEquivOfMinimal A hA hd
  let eB := obsEquivOfMinimal B hB hd
  let e : (Fin d → K) ≃ₗ[K] (Fin d → K) := eA.trans eB.symm
  let Q : Matrix (Fin d) (Fin d) K := fun i j => e (Pi.single i 1) j
  let P : Matrix (Fin d) (Fin d) K := fun i j => e.symm (Pi.single i 1) j
  have heQ : ∀ x, x ᵥ* Q = e x := vecMul_eq_of_linearEquiv e.toLinearMap
  have heP : ∀ y, y ᵥ* P = e.symm y := vecMul_eq_of_linearEquiv e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    ext i j
    have h : ((Pi.single i (1 : K) : Fin d → K) ᵥ* (P * Q)) j = (Pi.single i (1 : K) : Fin d → K) j := by
      rw [← Matrix.vecMul_vecMul, heP, heQ, LinearEquiv.apply_symm_apply]
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  have hQP : Q * P = 1 := by
    ext i j
    have h : ((Pi.single i (1 : K) : Fin d → K) ᵥ* (Q * P)) j = (Pi.single i (1 : K) : Fin d → K) j := by
      rw [← Matrix.vecMul_vecMul, heQ, heP, LinearEquiv.symm_apply_apply]
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
  have hobs_e : ∀ x, obsMap B (e x) = obsMap A x := by
    intro x
    have h1 : eB (e x) = eA x := by
      simp [e]
    have h2 := congrArg Subtype.val h1
    simpa [eA, eB, obsEquivOfMinimal_val] using h2
  have hobs_esymm : ∀ y, obsMap A (e.symm y) = obsMap B y := by
    intro y
    have h1 := hobs_e (e.symm y)
    simpa using h1.symm
  have hinit : B.init = A.init ᵥ* Q := by
    rw [heQ]
    apply eB.injective
    apply Subtype.ext
    rw [obsEquivOfMinimal_val, obsEquivOfMinimal_val, hobs_e]
    have h1 := obsMap_stateVec A []
    have h2 := obsMap_stateVec B []
    simp only [WFA.stateVec_nil, leftQuot_nil, hA, hB] at h1 h2
    rw [h1, h2]
  have htrans : ∀ a, B.trans a = P * A.trans a * Q := by
    intro a
    ext i j
    have hvec : ∀ y : Fin d → K, y ᵥ* B.trans a = y ᵥ* (P * A.trans a * Q) := by
      intro y
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, heP, heQ]
      apply eB.injective
      apply Subtype.ext
      rw [obsEquivOfMinimal_val, obsEquivOfMinimal_val, hobs_e, obsMap_vecMul_trans,
        obsMap_vecMul_trans, hobs_esymm]
    have h := congrFun (hvec (Pi.single i 1)) j
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using h
  have hfinal : B.final = P *ᵥ A.final := by
    funext i
    have hdot : ∀ y : Fin d → K, dotProduct y B.final = dotProduct y (P *ᵥ A.final) := by
      intro y
      rw [Matrix.dotProduct_mulVec, heP]
      have h := congrFun (hobs_esymm y) []
      simpa [obsMap, WFA.finalVec_nil] using h.symm
    have h := hdot (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using h
  have hunitP : IsUnit P := isUnit_iff_exists.mpr ⟨Q, hPQ, hQP⟩
  have hQinv : Q = P⁻¹ := (Matrix.inv_eq_right_inv hPQ).symm
  refine ⟨P, Q, hPQ, hQP, hunitP, hQinv, ?_⟩
  cases B
  simp only [WFA.conjugate] at hinit htrans hfinal ⊢
  congr 1
  funext a
  exact htrans a

/-! ## Section 5: Hankel Submatrix Rank Lower Bound and Myhill–Nerode Specialization -/

/-- The finite `k × k` Hankel submatrix `H(i, j) = S (u i ++ v j)` determined by prefix family `u`
and suffix family `v`. -/
def hankelSubmatrix {α K : Type*} (S : WordSeries α K) {k : ℕ}
    (u v : Fin k → List α) : Matrix (Fin k) (Fin k) K :=
  fun i j => S (u i ++ v j)

/-- If a `k × k` Hankel submatrix `hankelSubmatrix S u v` admits a right inverse over `K`, then
the left quotients `leftQuot S (u i)` are `K`-linearly independent in `HankelRowSpace S`. -/
theorem linearIndependent_leftQuot_of_submatrix_right_inv {α K : Type*} [Field K]
    (S : WordSeries α K) {k : ℕ} (u v : Fin k → List α)
    (Hinv : Matrix (Fin k) (Fin k) K) (hinv : hankelSubmatrix S u v * Hinv = 1) :
    LinearIndependent K
      (fun i : Fin k => (⟨leftQuot S (u i), leftQuot_mem_hankelRowSpace S (u i)⟩ :
        HankelRowSpace S)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : c ᵥ* hankelSubmatrix S u v = 0 := by
    funext j
    have hval := congrFun (congrArg Subtype.val hc) (v j)
    rw [Submodule.coe_sum] at hval
    simpa [Matrix.vecMul, dotProduct, hankelSubmatrix, leftQuot, Finset.sum_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul] using hval
  have hc0 : c = 0 := by
    calc
      c = c ᵥ* (1 : Matrix (Fin k) (Fin k) K) := (Matrix.vecMul_one c).symm
      _ = c ᵥ* (hankelSubmatrix S u v * Hinv) := by rw [hinv]
      _ = (c ᵥ* hankelSubmatrix S u v) ᵥ* Hinv := (Matrix.vecMul_vecMul _ _ _).symm
      _ = 0 ᵥ* Hinv := by rw [hmul]
      _ = 0 := Matrix.zero_vecMul Hinv
  intro i
  exact congrFun hc0 i

/-- **Hankel Submatrix Rank Lower Bound:** Any right-invertible `k × k` Hankel submatrix forces
`k ≤ hankelDim S` whenever `S` has finite Hankel rank. -/
theorem hankelDim_ge_of_submatrix_right_inv {α K : Type*} [Field K]
    (S : WordSeries α K) (hfin : HasFiniteHankelRank S) {k : ℕ} (u v : Fin k → List α)
    (Hinv : Matrix (Fin k) (Fin k) K) (hinv : hankelSubmatrix S u v * Hinv = 1) :
    k ≤ hankelDim S := by
  have : Module.Finite K (HankelRowSpace S) := hfin
  have hli := linearIndependent_leftQuot_of_submatrix_right_inv S u v Hinv hinv
  simpa [hankelDim] using hli.fintype_card_le_finrank

/-- Unbounded invertible Hankel submatrices rule out finite Hankel rank (and hence all finite
`WFA`s over `K`). -/
theorem not_hasFiniteHankelRank_of_unbounded_submatrix {α K : Type*} [Field K]
    (S : WordSeries α K)
    (hunb : ∀ k : ℕ, ∃ (u v : Fin k → List α) (Hinv : Matrix (Fin k) (Fin k) K),
      hankelSubmatrix S u v * Hinv = 1) :
    ¬ HasFiniteHankelRank S := by
  intro hfin
  obtain ⟨u, v, Hinv, hinv⟩ := hunb (hankelDim S + 1)
  have hle := hankelDim_ge_of_submatrix_right_inv S hfin u v Hinv hinv
  omega

/-- **Myhill–Nerode Hankel Rank Lower Bound (`dfa_states_ge_hankel_rank`):**
Every finite `DFA α Q` has at least as many states as the Hankel rank of its indicator series over
any field `K`. -/
theorem dfa_states_ge_hankel_rank {α Q K : Type*} [Fintype Q] [Field K] (D : DFA α Q) :
    hankelDim (dfaIndicatorSeries (K := K) D) ≤ Fintype.card Q := by
  rw [← dfaToWFAEquiv_series (K := K) D]
  exact hankelDim_le_of_wfa (dfaToWFAEquiv (K := K) D)

/-- Any right-invertible `k × k` Hankel submatrix of a `DFA`'s indicator series forces
`k ≤ Fintype.card Q`. -/
theorem dfa_states_ge_of_hankel_submatrix_right_inv {α Q K : Type*} [Fintype Q] [Field K]
    (D : DFA α Q) {k : ℕ} (u v : Fin k → List α)
    (Hinv : Matrix (Fin k) (Fin k) K)
    (hinv : hankelSubmatrix (dfaIndicatorSeries (K := K) D) u v * Hinv = 1) :
    k ≤ Fintype.card Q := by
  have hfin : HasFiniteHankelRank (dfaIndicatorSeries (K := K) D) := by
    rw [← dfaToWFAEquiv_series (K := K) D]
    exact hasFiniteHankelRank_of_wfa (dfaToWFAEquiv (K := K) D)
  exact (hankelDim_ge_of_submatrix_right_inv _ hfin u v Hinv hinv).trans
    (dfa_states_ge_hankel_rank (K := K) D)

/-! ## Section 6: Exponential `WFA`-vs.-`DFA` Separation and Non-Boolean Counting `ℚ`-WFAs -/

/-- The classic regular language of binary words whose `k`-th symbol from the end is `true`
(`k ≥ 1`). -/
def kthFromEndLang (k : ℕ) : Language Bool :=
  { w : List Bool | k ≤ w.length ∧ w[w.length - k]? = some true }

/-- The exact `{0, 1}` indicator series of `kthFromEndLang k` over `K`. -/
def kthFromEndSeries (K : Type*) [Zero K] [One K] (k : ℕ) : WordSeries Bool K :=
  fun w => if k ≤ w.length ∧ w[w.length - k]? = some true then 1 else 0

/-- An explicit `(k + 1)`-state unambiguous `WFA` over any field/semiring `K` computing the exact
`{0, 1}` indicator series of `kthFromEndLang k` (for `k ≥ 1`). -/
def kthFromEndWFA {K : Type*} [Zero K] [One K] (k : ℕ) : WFA Bool K (k + 1) where
  init := fun i => if i.1 = 0 then 1 else 0
  trans := fun b i j =>
    if i.1 = 0 ∧ j.1 = 0 then 1
    else if i.1 = 0 ∧ j.1 = 1 then (if b then 1 else 0)
    else if 1 ≤ i.1 ∧ j.1 = i.1 + 1 then 1
    else 0
  final := fun i => if i.1 = k then 1 else 0

private theorem kthFromEndWFA_stateVec {K : Type*} [Semiring K] (k : ℕ) (w : List Bool)
    (j : Fin (k + 1)) :
    (kthFromEndWFA (K := K) k).stateVec w j =
      if j.1 = 0 then 1
      else if j.1 ≤ w.length ∧ w[w.length - j.1]? = some true then 1
      else 0 := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
      rw [WFA.stateVec_nil]
      change (if j.1 = 0 then (1 : K) else 0) = _
      by_cases hj : j.1 = 0
      · simp [hj]
      · have hnotle : ¬ (j.1 ≤ 0) := by omega
        simp [hj, hnotle]
  | append_singleton u b ih =>
      rw [WFA.stateVec_concat]
      simp only [Matrix.vecMul, dotProduct]
      by_cases hj0 : j.1 = 0
      · have hj_eq0 : j = 0 := Fin.ext hj0
        have hsum :
            (∑ i : Fin (k + 1),
              (kthFromEndWFA (K := K) k).stateVec u i *
                (kthFromEndWFA (K := K) k).trans b i j) =
              (kthFromEndWFA (K := K) k).stateVec u 0 *
                (kthFromEndWFA (K := K) k).trans b 0 j := by
          refine Finset.sum_eq_single (0 : Fin (k + 1)) ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro i _ hi0
          have hj_ne : j.1 ≠ i.1 + 1 := by omega
          have ht : (kthFromEndWFA (K := K) k).trans b i j = 0 := by
            simp [kthFromEndWFA, hi0, hj_ne]
          rw [ht, mul_zero]
        rw [hsum, ih 0]
        have ht : (kthFromEndWFA (K := K) k).trans b 0 j = 1 := by
          simp [kthFromEndWFA, hj_eq0]
        simp [ht, hj0]
      · have hj_ne0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
        by_cases hj1 : j.1 = 1
        · have hsum :
              (∑ i : Fin (k + 1),
                (kthFromEndWFA (K := K) k).stateVec u i *
                  (kthFromEndWFA (K := K) k).trans b i j) =
                (kthFromEndWFA (K := K) k).stateVec u 0 *
                  (kthFromEndWFA (K := K) k).trans b 0 j := by
            refine Finset.sum_eq_single (0 : Fin (k + 1)) ?_ (fun h => absurd (Finset.mem_univ _) h)
            intro i _ hi0
            have hi_val : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            have hnot : ¬ (1 ≤ i.1 ∧ j.1 = i.1 + 1) := by omega
            have ht : (kthFromEndWFA (K := K) k).trans b i j = 0 := by
              simp [kthFromEndWFA, hi0, hnot]
            rw [ht, mul_zero]
          rw [hsum, ih 0]
          have ht : (kthFromEndWFA (K := K) k).trans b 0 j = if b then 1 else 0 := by
            simp [kthFromEndWFA, hj_ne0, hj1]
          have hlen : (u ++ [b]).length = u.length + 1 := by simp
          have hget : (u ++ [b])[(u ++ [b]).length - j.1]? = some b := by
            rw [hlen, hj1, Nat.add_sub_cancel, List.getElem?_append_right (le_refl _)]
            simp
          have hle1 : j.1 ≤ u.length + 1 := by omega
          rw [ht, hget]
          cases b
          · simp [hj0]
          · simp [hj0, hle1]
        · have hj2 : 2 ≤ j.1 := by omega
          let p : Fin (k + 1) := ⟨j.1 - 1, by omega⟩
          have hp_ge1 : 1 ≤ p.1 := by simp only [p]; omega
          have hp_succ : j.1 = p.1 + 1 := by simp only [p]; omega
          have hsum :
              (∑ i : Fin (k + 1),
                (kthFromEndWFA (K := K) k).stateVec u i *
                  (kthFromEndWFA (K := K) k).trans b i j) =
                (kthFromEndWFA (K := K) k).stateVec u p *
                  (kthFromEndWFA (K := K) k).trans b p j := by
            refine Finset.sum_eq_single p ?_ (fun h => absurd (Finset.mem_univ _) h)
            intro i _ hip
            have hi_ne : j.1 ≠ i.1 + 1 := by
              intro heq
              apply hip
              apply Fin.ext
              simp only [p]
              omega
            have ht : (kthFromEndWFA (K := K) k).trans b i j = 0 := by
              simp [kthFromEndWFA, hj_ne0, hj1, hi_ne]
            rw [ht, mul_zero]
          rw [hsum, ih p]
          have hp_ne0 : p.1 ≠ 0 := by omega
          have htrans_p : (kthFromEndWFA (K := K) k).trans b p j = 1 := by
            simp [kthFromEndWFA, hp_ne0, hp_ge1, hp_succ]
          rw [htrans_p, mul_one]
          simp only [hp_ne0, hj0, ite_false]
          have hiff :
              (p.1 ≤ u.length ∧ u[u.length - p.1]? = some true) ↔
                (j.1 ≤ (u ++ [b]).length ∧ (u ++ [b])[(u ++ [b]).length - j.1]? = some true) := by
            have hlen : (u ++ [b]).length = u.length + 1 := by simp
            constructor
            · rintro ⟨hle, hget⟩
              have hlt : u.length - p.1 < u.length := by omega
              refine ⟨by omega, ?_⟩
              have hidx : (u ++ [b]).length - j.1 = u.length - p.1 := by omega
              rw [hidx, List.getElem?_append_left hlt]
              exact hget
            · rintro ⟨hle, hget⟩
              have hle' : p.1 ≤ u.length := by omega
              have hlt : u.length - p.1 < u.length := by omega
              refine ⟨hle', ?_⟩
              have hidx : (u ++ [b]).length - j.1 = u.length - p.1 := by omega
              rw [hidx, List.getElem?_append_left hlt] at hget
              exact hget
          by_cases hc : p.1 ≤ u.length ∧ u[u.length - p.1]? = some true
          · simp only [hc, hiff.mp hc]
          · simp only [hc, show ¬ (j.1 ≤ (u ++ [b]).length ∧
              (u ++ [b])[(u ++ [b]).length - j.1]? = some true) from fun h => hc (hiff.mpr h),
              ite_false]

/-- For every `k ≥ 1`, `kthFromEndWFA k` has `k + 1` states and realizes the exact `{0, 1}`
indicator series of `kthFromEndLang k`. -/
theorem kthFromEndWFA_series {K : Type*} [Semiring K] {k : ℕ} (hk : 1 ≤ k) :
    wfaSeries (kthFromEndWFA (K := K) k) = kthFromEndSeries K k := by
  funext w
  rw [wfaSeries]
  simp only [dotProduct]
  let lastK : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hsum :
      (∑ i : Fin (k + 1),
        (kthFromEndWFA (K := K) k).stateVec w i * (kthFromEndWFA (K := K) k).final i) =
        (kthFromEndWFA (K := K) k).stateVec w lastK * 1 := by
    rw [Finset.sum_eq_single lastK]
    · have hf : (kthFromEndWFA (K := K) k).final lastK = 1 := by simp [kthFromEndWFA, lastK]
      rw [hf]
    · intro i _ hik
      have hne : i.1 ≠ k := fun h => hik (Fin.ext h)
      have hf : (kthFromEndWFA (K := K) k).final i = 0 := by simp [kthFromEndWFA, hne]
      rw [hf, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one, kthFromEndWFA_stateVec]
  have hk0 : k ≠ 0 := by omega
  simp [kthFromEndSeries, lastK, hk0]

/-- Every `DFA` recognizing `kthFromEndLang k` requires at least `2 ^ k` states. -/
theorem kthFromEnd_dfa_lower_bound {k : ℕ} {Q : Type*} [Fintype Q]
    (D : DFA Bool Q) (hacc : D.accepts = kthFromEndLang k) :
    2 ^ k ≤ Fintype.card Q := by
  have hinj : Function.Injective (fun f : Fin k → Bool => D.eval (List.ofFn f)) := by
    intro f g hfg
    by_contra hne
    have hex : ∃ j : Fin k, f j ≠ g j := by
      by_contra hall
      apply hne
      funext j
      by_contra hj
      exact hall ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    let v : List Bool := List.replicate j.1 false
    have heval : D.eval (List.ofFn f ++ v) = D.eval (List.ofFn g ++ v) := by
      simp only [DFA.eval, DFA.evalFrom_of_append]
      exact congrArg (fun q => D.evalFrom q v) hfg
    have hmem : (List.ofFn f ++ v ∈ D.accepts) ↔ (List.ofFn g ++ v ∈ D.accepts) := by
      simp [DFA.mem_accepts, heval]
    rw [hacc] at hmem
    have hcheck : ∀ h : Fin k → Bool,
        (List.ofFn h ++ v ∈ kthFromEndLang k) ↔ h j = true := by
      intro h
      have hlen : (List.ofFn h ++ v).length = k + j.1 := by simp [v]
      have hsub : (List.ofFn h ++ v).length - k = j.1 := by omega
      have hget : (List.ofFn h ++ v)[(List.ofFn h ++ v).length - k]? = some (h j) := by
        rw [hsub, List.getElem?_append_left (by simp [j.2]), List.getElem?_ofFn]
        simp [j.2]
      change (k ≤ (List.ofFn h ++ v).length ∧
        (List.ofFn h ++ v)[(List.ofFn h ++ v).length - k]? = some true) ↔ h j = true
      rw [hget, hlen, Option.some.injEq]
      exact ⟨fun hp => hp.2, fun ht => ⟨by omega, ht⟩⟩
    rw [hcheck f, hcheck g] at hmem
    cases hf : f j <;> cases hg : g j
    · exact hj (by rw [hf, hg])
    · simp [hf, hg] at hmem
    · simp [hf, hg] at hmem
    · exact hj (by rw [hf, hg])
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_pi, Fintype.card_bool] using hcard

/-- **Exponential `WFA`-vs.-`DFA` State-Complexity Separation:**
For every `k ≥ 1` and every field `K`, the exact `{0, 1}` indicator series of `kthFromEndLang k`
is realized by a `(k + 1)`-state `WFA` (so its Hankel rank is `≤ k + 1`), whereas every `DFA`
recognizing `kthFromEndLang k` requires at least `2 ^ k` states. -/
theorem wfa_vs_dfa_exponential_separation (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    wfaSeries (kthFromEndWFA (K := K) k) = kthFromEndSeries K k ∧
    hankelDim (kthFromEndSeries K k) ≤ k + 1 ∧
    ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q),
      D.accepts = kthFromEndLang k → 2 ^ k ≤ Fintype.card Q := by
  refine ⟨kthFromEndWFA_series hk, ?_, fun D hacc => kthFromEnd_dfa_lower_bound D hacc⟩
  rw [← kthFromEndWFA_series (K := K) hk]
  exact hankelDim_le_of_wfa (kthFromEndWFA (K := K) k)

/-- Standard big-endian binary value of a `List Bool` as a natural number. -/
def binValNat : List Bool → ℕ
  | [] => 0
  | b :: w => binValNatAux (if b then 1 else 0) w
where
  -- Tail-recursive accumulator for big-endian binary evaluation.
  binValNatAux (acc : ℕ) : List Bool → ℕ
    | [] => acc
    | b :: w => binValNatAux (2 * acc + if b then 1 else 0) w

private theorem binValNatAux_append (acc : ℕ) (u v : List Bool) :
    binValNat.binValNatAux acc (u ++ v) =
      binValNat.binValNatAux (binValNat.binValNatAux acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons b u ih => exact ih (2 * acc + if b then 1 else 0)

/-- Appending one bit `b` shifts the binary value left and adds `b`. -/
theorem binValNat_concat (u : List Bool) (b : Bool) :
    binValNat (u ++ [b]) = 2 * binValNat u + if b then 1 else 0 := by
  cases u with
  | nil => simp [binValNat, binValNat.binValNatAux]
  | cons c u =>
      simp only [List.cons_append, binValNat]
      rw [binValNatAux_append]
      rfl

/-- Concrete `2`-state `ℚ`-`WFA` computing the exact big-endian binary value of every bitstring. -/
def binValWFA : WFA Bool ℚ 2 where
  init := ![1, 0]
  trans := fun b => !![1, (if b then 1 else 0); 0, 2]
  final := ![0, 1]

private theorem binValWFA_stateVec (w : List Bool) :
    binValWFA.stateVec w = ![1, (binValNat w : ℚ)] := by
  induction w using List.reverseRecOn with
  | nil =>
      ext i
      fin_cases i <;> simp [binValWFA, binValNat]
  | append_singleton u b ih =>
      rw [WFA.stateVec_concat, ih, binValNat_concat]
      ext i
      fin_cases i <;> cases b <;>
        simp [binValWFA, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- `binValWFA` computes the exact binary value `(binValNat w : ℚ)` in `2` states. -/
theorem binValWFA_series (w : List Bool) :
    wfaSeries binValWFA w = (binValNat w : ℚ) := by
  rw [wfaSeries, binValWFA_stateVec]
  simp [binValWFA, dotProduct, Fin.sum_univ_two]

/-- Standard Fibonacci sequence (`fibNat 0 = 0`, `fibNat 1 = 1`, `fibNat (n + 2) = fibNat n + fibNat (n + 1)`). -/
def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat n + fibNat (n + 1)

/-- Concrete `2`-state unary `ℚ`-`WFA` computing the Fibonacci sequence `fibNat w.length`. -/
def fibWFA : WFA Unit ℚ 2 where
  init := ![0, 1]
  trans := fun () => !![0, 1; 1, 1]
  final := ![1, 0]

private theorem fibWFA_stateVec (w : List Unit) :
    fibWFA.stateVec w = ![(fibNat w.length : ℚ), (fibNat (w.length + 1) : ℚ)] := by
  induction w using List.reverseRecOn with
  | nil =>
      ext i
      fin_cases i <;> simp [fibWFA, fibNat]
  | append_singleton u a ih =>
      cases a
      rw [WFA.stateVec_concat, ih]
      ext i
      fin_cases i
      · simp [fibWFA, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · simp only [fibWFA, Matrix.vecMul, dotProduct, Fin.sum_univ_two, List.length_append,
          List.length_singleton, fibNat, Nat.cast_add]
        simp

/-- `fibWFA` computes the exact Fibonacci sequence `(fibNat w.length : ℚ)` in `2` states. -/
theorem fibWFA_series (w : List Unit) :
    wfaSeries fibWFA w = (fibNat w.length : ℚ) := by
  rw [wfaSeries, fibWFA_stateVec]
  simp [fibWFA, dotProduct, Fin.sum_univ_two]

end PNP.Schutz61HankelMinimalRepCore
