/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore

/-!
# Measured Continuous Greedy, BFNS Subsampling, & Non-Monotone `k`-Matroid Local Search

This module formalizes non-monotone submodular maximization over down-closed polytopes and
`k`-matroid intersections, establishing the exact preconditions and separations:

1. **Multilinear Extension, Submodular Antitonicity, & the `f ≥ 0` Lower Bound (`Section 1`):**
   - Defines `IsNonnegSubmod` (`f ≥ 0` and `f(S ∪ T) + f(S ∩ T) ≤ f S + f T`), `IsMonotoneFn`,
     and the multilinear extension `multilinearExt f x`.
   - Proves the exact coordinate-wise partial derivative identity `hasDerivAt_multilinearExt`,
     antitonicity of marginal gains `partialF_antitone`, the telescoping bound
     `sum_one_sub_mul_partialF_ge`, and the non-negative submodular expectation lemma
     `multilinearExt_nonneg_submod_ge` (`F(x) ≥ (1 - p) f(∅)` for `0 ≤ x_i ≤ p ≤ 1`).
2. **Feldman–Naor–Schwartz `'11` Measured Continuous Greedy & `BFNS '14` Subsampling (`Section 2`):**
   - Formalizes `DownClosedPolytope` and `MeasuredCGTrajectory` (`dx_i/dt = (1 - x_i) · 1_{i ∈ I_t}`),
     proves `x_i(t) ≤ 1 - exp(-t)` (`fns11_coord_upper_bound`), and proves the **`1/e` approximation
     theorem** `fns11_measured_greedy_one_div_exp` explicitly guarded by both `DownClosedPolytope P`
     and `IsNonnegSubmod f` (`f ≥ 0`).
   - Proves the `BFNS '14` recurrence analysis (`bfns14_discrete_subsampling_rec`,
     `bfns14_discrete_subsampling_one_div_exp`): a sequence satisfying the per-step recurrence
     reaches `exp(-1) · OPT` after `N` steps. The random greedy algorithm itself is not modelled.
3. **Critical `U_{2,2}` & Negative-`f` Counterexamples (`Section 3`):**
   - Exhibits the concrete `U_{2,2}` cut function `u22SetFn` (`decide`-verified nonnegative and
     submodular), proving:
     - On the non-down-closed base polytope `B(U_{2,2})`, `OPT_base = 0 < 1 = OPT_down`;
     - Standard continuous greedy over `B(U_{2,2})` obtains `0 << 1/e ≤ 1/2 = MeasCG`;
     - Dropping `f ≥ 0` (`u22NegFn`) invalidates the `1/e` bound (`F(1/2, 1/2) = -1 < exp(-1)`).
4. **Lee–Sviridenko–Vondrák `'10` `k`-Matroid Intersection Local Search (`Section 4`):**
   - Proves the single-matroid swap inequality `single_matroid_swap_local_opt_ineq`
     (`2 f(S) ≥ f(S ∪ OPT) + f(S ∩ OPT)`, given an exchange map), the `(k + 1)`-way
     disjoint-union submodular bound `lsv10_disjoint_union_submod_lb`, the monotone `1/(k + ε)`
     and non-monotone `1/(k + 2 + 1/k + ε)` ratios for local optima satisfying the LSV exchange
     inequalities (`lsv10_monotone_k_matroid_approx`, `lsv10_nonmonotone_k_matroid_approx`), and
     the strict ratio gap `lsv10_monotone_vs_nonmonotone_gap`.

**Scope boundary.** `MeasuredCGTrajectory` and the `k`-matroid exchange inequalities are hypotheses
of the theorems that use them: this module neither constructs a trajectory nor derives the
exchange inequalities from matroid properties. Discretized continuous greedy algorithms with
explicit error terms are formalized in the projects credited below.

## References & Prior Art

- Moran Feldman, Joseph (Seffi) Naor, and Roy Schwartz (`FNS '11`), *"A Unified Continuous Greedy
  Algorithm for Submodular Maximization"*, *FOCS 2011*, `doi:10.1109/FOCS.2011.46`.
- Niv Buchbinder, Moran Feldman, Joseph (Seffi) Naor, and Roy Schwartz (`BFNS '14`), *"Submodular
  Maximization with Cardinality Constraints"*, *SODA 2014*,
  `doi:10.1137/1.9781611973402.106`.
- Jon Lee, Maxim Sviridenko, and Jan Vondrák (`LSV '10`), *"Submodular Maximization Over
  Multiple Matroids via Generalized Exchange Properties"*, *Math. Oper. Res.* 35(4):795–806 (2010),
  `doi:10.1287/moor.1100.0463`.
- Builds alongside `https://github.com/cslib-community/cslib-frontier` (`ContinuousGreedy.lean`,
  `DoubleGreedy.lean`, `PipageRounding.lean`, `KnapsackGreedy.lean`) and
  `https://github.com/google-deepmind/formal-papers` (`ContinuousGreedy.lean`). Related open
  target, not proved here: `https://github.com/facebookresearch/atlas-lean`
  `WantedExt/Complexity/NPComplete/MaximumCoverageWanted.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MeasuredContinuousGreedyMatroidCore

open scoped BigOperators
open Finset
open PNP.BrandenHuhLorentzianCore (FinMatroid)

/-! ## Section 1: Nonnegative Submodular Functions & Multilinear Extension -/

section MultilinearExt

/-- Nonnegativity predicate `∀ S, 0 ≤ f S`. -/
def IsNonnegFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 ≤ f S

/-- Submodularity predicate `f (S ∪ T) + f (S ∩ T) ≤ f S + f T`. -/
def IsSubmodFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- Joint nonnegativity and submodularity predicate (`f ≥ 0` and submodular). -/
def IsNonnegSubmod {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  IsNonnegFn f ∧ IsSubmodFn f

/-- Monotonicity predicate `S ⊆ T → f S ≤ f T`. -/
def IsMonotoneFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → f S ≤ f T

/-- Diminishing marginal returns characterization of submodularity: if `S ⊆ T` and `i ∉ T`,
then `f (insert i T) - f T ≤ f (insert i S) - f S`. -/
theorem submod_diminishing_returns {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {S T : Finset (Fin n)} (hST : S ⊆ T) {i : Fin n} (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have hu : insert i S ∪ T = insert i T := by
    ext x; simp only [mem_union, mem_insert]; tauto
  have hint : insert i S ∩ T = S := by
    ext x; simp only [mem_inter, mem_insert]; constructor
    · rintro ⟨rfl | hx, hxT⟩; exact absurd hxT hi; exact hx
    · intro hx; exact ⟨Or.inr hx, hST hx⟩
  have h := hf (insert i S) T
  rw [hu, hint] at h
  linarith

/-- Binary product weight of subset `S` under fractional vector `x : Fin n → ℝ`. -/
def prodWeight {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, x i) * ∏ i ∈ Finset.univ \ S, (1 - x i)

/-- Multilinear extension `F(x) = ∑_{S ⊆ [n]} f(S) ∏_{i ∈ S} x_i ∏_{i ∉ S} (1 - x_i)`. -/
def multilinearExt {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), f S * prodWeight x S

/-- Indicator vector `1_A : Fin n → ℝ` of a finite subset `A`. -/
def setIndVec {n : ℕ} (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ A then 1 else 0

/-- Join-with-indicator vector `(x ∨* 1_A)_i = 1` for `i ∈ A` and `x_i` otherwise. -/
def joinInd {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ A then 1 else x i

/-- Product weight on `[0, 1]^n` is nonnegative. -/
theorem prodWeight_nonneg {n : ℕ} {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (S : Finset (Fin n)) : 0 ≤ prodWeight x S := by
  unfold prodWeight
  refine mul_nonneg (Finset.prod_nonneg fun i _ => hx0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hx1 i))

/-- Sum of `prodWeight x S` over all subsets `S ⊆ Fin n` equals `1`. -/
theorem sum_prodWeight_eq_one {n : ℕ} (x : Fin n → ℝ) :
    ∑ S : Finset (Fin n), prodWeight x S = 1 := by
  have h : (∏ i : Fin n, (x i + (1 - x i))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i ∈ S, x i) * ∏ i ∈ Finset.univ \ S, (1 - x i) :=
    Finset.prod_add x (fun i => 1 - x i) Finset.univ
  have h1 : (∏ i : Fin n, (x i + (1 - x i))) = 1 := by
    simp [add_sub_cancel, Finset.prod_const_one]
  rw [h1] at h
  simpa [prodWeight] using h.symm

/-- `prodWeight (setIndVec A) S` equals `1` if `S = A` and `0` otherwise. -/
theorem prodWeight_setIndVec {n : ℕ} (A S : Finset (Fin n)) :
    prodWeight (setIndVec A) S = if S = A then 1 else 0 := by
  unfold prodWeight setIndVec
  by_cases hSA : S = A
  · subst hSA
    simp only [↓reduceIte]
    have h1 : (∏ i ∈ S, if i ∈ S then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : (∏ i ∈ Finset.univ \ S, (1 - if i ∈ S then (1 : ℝ) else 0)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hns : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [hns]
    rw [h1, h2, mul_one]
  · simp only [hSA, ↓reduceIte]
    have hdiff : (∃ i ∈ S, i ∉ A) ∨ (∃ i ∈ A, i ∉ S) := by
      by_contra hno
      push Not at hno
      exact hSA (Finset.Subset.antisymm hno.1 hno.2)
    rcases hdiff with ⟨i, hiS, hiA⟩ | ⟨i, hiA, hiS⟩
    · have h0 : (∏ j ∈ S, if j ∈ A then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hiS (by simp [hiA])
      rw [h0, zero_mul]
    · have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
      have h0 : (∏ j ∈ Finset.univ \ S, (1 - if j ∈ A then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp [hiA])
      rw [h0, mul_zero]

/-- `multilinearExt f` agrees with `f` on every set indicator vector `setIndVec A`. -/
@[simp] theorem multilinearExt_setIndVec {n : ℕ} (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    multilinearExt f (setIndVec A) = f A := by
  unfold multilinearExt
  simp [prodWeight_setIndVec]

/-- On the zero vector `0`, `multilinearExt f 0 = f ∅`. -/
@[simp] theorem multilinearExt_zero {n : ℕ} (f : Finset (Fin n) → ℝ) :
    multilinearExt f (fun _ => 0) = f ∅ := by
  have h0 : (fun _ : Fin n => (0 : ℝ)) = setIndVec ∅ := by
    ext i; simp [setIndVec]
  rw [h0, multilinearExt_setIndVec]

/-- If `f ≥ 0` and `x ∈ [0, 1]^n`, then `multilinearExt f x ≥ 0`. -/
theorem multilinearExt_nonneg {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegFn f)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    0 ≤ multilinearExt f x :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hf S) (prodWeight_nonneg hx0 hx1 S)

/-- Coordinate marginal expectation `∂_i F(x) = ∑_{S ⊆ [n]\{i}} (f(S ∪ {i}) - f(S)) · w_{S, -i}`. -/
def partialF {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    (f (insert i S) - f S) *
      ((∏ j ∈ S, x j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x j))

-- Product weight splitting along coordinate `i` when `i ∈ S` vs `i ∉ S`.
private lemma prodWeight_split {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    prodWeight x S =
      if i ∈ S then
        x i * ((∏ j ∈ S.erase i, x j) * ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x j))
      else
        (1 - x i) * ((∏ j ∈ S, x j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x j)) := by
  unfold prodWeight
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have h1 : (∏ j ∈ S, x j) = x i * ∏ j ∈ S.erase i, x j :=
      (Finset.mul_prod_erase S x hi).symm
    have h2 : Finset.univ \ S = (Finset.univ.erase i) \ (S.erase i) := by
      ext j; by_cases hj : j = i <;> simp [hj, hi]
    rw [h1, h2, mul_assoc]
  · simp only [hi, ↓reduceIte]
    have himem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have h2 : (∏ j ∈ Finset.univ \ S, (1 - x j)) =
        (1 - x i) * ∏ j ∈ (Finset.univ \ S).erase i, (1 - x j) :=
      (Finset.mul_prod_erase (Finset.univ \ S) (fun j => 1 - x j) himem).symm
    have h3 : (Finset.univ \ S).erase i = (Finset.univ.erase i) \ S := by
      ext j; simp only [mem_erase, mem_sdiff, mem_univ, true_and]; tauto
    rw [h2, h3]
    ring

-- Auxiliary decomposition of `multilinearExt f y` isolating coordinate `i`.
private lemma multilinearExt_decomp_coord {n : ℕ} (f : Finset (Fin n) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    multilinearExt f y =
      (∑ S ∈ (Finset.univ.erase i).powerset,
        f S * ((∏ j ∈ S, y j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - y j))) +
      y i * partialF f y i := by
  unfold multilinearExt partialF
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ.erase i).powerset ∪
        ((Finset.univ.erase i).powerset.image (insert i)) := by
    ext S; simp only [mem_univ, mem_union, mem_powerset, mem_image, true_iff]
    by_cases hi : i ∈ S
    · refine Or.inr ⟨S.erase i, ?_, Finset.insert_erase hi⟩
      intro j hj; exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩
    · exact Or.inl fun j hj => mem_erase.mpr ⟨fun hij => hi (hij ▸ hj), mem_univ j⟩
  have hdisj : Disjoint (Finset.univ.erase i).powerset
      ((Finset.univ.erase i).powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    rintro S hS1 hS2
    rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
    have hiS : i ∈ insert i T := mem_insert_self i T
    have hsub := mem_powerset.mp hS1 hiS
    exact (mem_erase.mp hsub).1 rfl
  have hinj : ∀ T₁ ∈ (Finset.univ.erase i).powerset, ∀ T₂ ∈ (Finset.univ.erase i).powerset,
      insert i T₁ = insert i T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hi1 : i ∉ T₁ := fun h => (mem_erase.mp (mem_powerset.mp hT₁ h)).1 rfl
    have hi2 : i ∉ T₂ := fun h => (mem_erase.mp (mem_powerset.mp hT₂ h)).1 rfl
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi1, hi2]
    · have := Finset.ext_iff.mp heq j
      simpa [mem_insert, hj] using this
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hsum1 : (∑ S ∈ (Finset.univ.erase i).powerset, f S * prodWeight y S) =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        (1 - y i) * (f S * ((∏ j ∈ S, y j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - y j))) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
    rw [prodWeight_split y i S]; simp [hiS]; ring
  have hsum2 : (∑ S ∈ (Finset.univ.erase i).powerset, f (insert i S) * prodWeight y (insert i S)) =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        y i * (f (insert i S) *
          ((∏ j ∈ S, y j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - y j))) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
    rw [prodWeight_split y i (insert i S)]
    simp [mem_insert_self i S, Finset.erase_insert hiS]
    ring
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Affine decomposition of `multilinearExt f` along coordinate `i`:
`F(Function.update x i t) = F(Function.update x i 0) + t * partialF f x i`. -/
theorem multilinearExt_affine_coord {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    multilinearExt f (Function.update x i t) =
      multilinearExt f (Function.update x i 0) + t * partialF f x i := by
  let x0 := Function.update x i 0
  let xt := Function.update x i t
  have hwt_const : ∀ (y : Fin n → ℝ), (∀ j ≠ i, y j = x j) →
      ∀ S ∈ (Finset.univ.erase i).powerset,
        (∏ j ∈ S, y j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - y j) =
          (∏ j ∈ S, x j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x j) := by
    intro y hy S hS
    have h1 : (∏ j ∈ S, y j) = ∏ j ∈ S, x j :=
      Finset.prod_congr rfl fun j hj => hy j (mem_erase.mp (mem_powerset.mp hS hj)).1
    have h2 : (∏ j ∈ (Finset.univ.erase i) \ S, (1 - y j)) =
        ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [hy j (mem_erase.mp (mem_sdiff.mp hj).1).1]
    rw [h1, h2]
  have hxt_eq := multilinearExt_decomp_coord f xt i
  have hx0_eq := multilinearExt_decomp_coord f x0 i
  have hne_xt : ∀ j ≠ i, xt j = x j := fun j hj => Function.update_of_ne hj t x
  have hne_x0 : ∀ j ≠ i, x0 j = x j := fun j hj => Function.update_of_ne hj 0 x
  have hA1 : (∑ S ∈ (Finset.univ.erase i).powerset,
      f S * ((∏ j ∈ S, xt j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - xt j))) =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        f S * ((∏ j ∈ S, x0 j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x0 j)) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hwt_const xt hne_xt S hS, hwt_const x0 hne_x0 S hS]
  have hA2 : partialF f xt i = partialF f x i := by
    unfold partialF
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [hwt_const xt hne_xt S hS]
  have hx0i : x0 i = 0 := Function.update_self i 0 x
  have hxti : xt i = t := Function.update_self i t x
  rw [hxt_eq, hx0_eq, hA1, hA2, hx0i, hxti]
  ring

/-- `multilinearExt` at `x` equals `F(update x i 0) + x i * partialF f x i`. -/
theorem multilinearExt_eq_update_zero {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    multilinearExt f x = multilinearExt f (Function.update x i 0) + x i * partialF f x i := by
  have h := multilinearExt_affine_coord f x i (x i)
  simpa [Function.update_eq_self] using h

/-- `partialF` depends only on coordinates `j ≠ i`. -/
theorem partialF_update_self {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (t : ℝ) : partialF f (Function.update x i t) i = partialF f x i := by
  unfold partialF
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 : (∏ j ∈ S, Function.update x i t j) = ∏ j ∈ S, x j :=
    Finset.prod_congr rfl fun j hj =>
      Function.update_of_ne (mem_erase.mp (mem_powerset.mp hS hj)).1 t x
  have h2 : (∏ j ∈ (Finset.univ.erase i) \ S, (1 - Function.update x i t j)) =
      ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (mem_erase.mp (mem_sdiff.mp hj).1).1 t x]
  rw [h1, h2]

-- Product derivative over a finite set via `Finset.induction_on`.
private lemma hasDerivAt_finset_prod_erase {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → ℝ → ℝ) (dg : ι → ℝ) (t : ℝ) (hg : ∀ i ∈ S, HasDerivAt (g i) (dg i) t) :
    HasDerivAt (fun s => ∏ i ∈ S, g i s)
      (∑ i ∈ S, dg i * ∏ j ∈ S.erase i, g j t) t := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a S ha ih =>
      have ha_d := hg a (mem_insert_self a S)
      have hS_d := ih fun i hi => hg i (mem_insert_of_mem hi)
      have hmul := ha_d.mul hS_d
      have hfun : ((fun s => g a s) * (fun s => ∏ i ∈ S, g i s)) =
          (fun s => ∏ i ∈ insert a S, g i s) := by
        ext s; simp only [Pi.mul_apply, Finset.prod_insert ha]
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hrest : (∑ i ∈ S, dg i * ∏ j ∈ (insert a S).erase i, g j t) =
          g a t * ∑ i ∈ S, dg i * ∏ j ∈ S.erase i, g j t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        have ha_mem : a ∈ (insert a S).erase i := mem_erase.mpr ⟨hne, mem_insert_self a S⟩
        have h_er : ((insert a S).erase i).erase a = S.erase i := by
          ext j; simp only [mem_erase, mem_insert]; constructor
          · rintro ⟨hja, hji, rfl | hj⟩; exact absurd rfl hja; exact ⟨hji, hj⟩
          · rintro ⟨hji, hj⟩; exact ⟨fun h => ha (h ▸ hj), hji, Or.inr hj⟩
        rw [← Finset.mul_prod_erase ((insert a S).erase i) (fun j => g j t) ha_mem, h_er]
        ring
      rw [hrest, add_comm]

/-- **Chain Rule for Multilinear Extension (`hasDerivAt_multilinearExt`):**
If `x : ℝ → Fin n → ℝ` has coordinate derivatives `dx i` at `t`, then
`d/dt F(x(t)) = ∑ i : Fin n, dx i * partialF f (x t) i`. -/
theorem hasDerivAt_multilinearExt {n : ℕ} (f : Finset (Fin n) → ℝ)
    {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => multilinearExt f (x s))
      (∑ i : Fin n, dx i * partialF f (x t) i) t := by
  have hS : ∀ S : Finset (Fin n),
      HasDerivAt (fun s => f S * prodWeight (x s) S)
        (f S *
          ((∑ i ∈ S, dx i * ((∏ j ∈ S.erase i, x t j) *
              ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j))) -
            ∑ i ∈ Finset.univ \ S, dx i * ((∏ j ∈ S, x t j) *
              ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j)))) t := by
    intro S
    have h1 := hasDerivAt_finset_prod_erase S (fun i s => x s i) dx t (fun i _ => hx i)
    have h2 := hasDerivAt_finset_prod_erase (Finset.univ \ S) (fun i s => 1 - x s i)
      (fun i => -dx i) t (fun i _ => by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hx i) using 1
        simp only [zero_sub])
    have hmul := (hasDerivAt_const t (f S)).mul (h1.mul h2)
    have hfun : ((fun _ : ℝ => f S) * ((fun s => ∏ i ∈ S, x s i) *
        fun s => ∏ i ∈ Finset.univ \ S, (1 - x s i))) =
        (fun s => f S * prodWeight (x s) S) := rfl
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    simp only [zero_mul, zero_add]
    have h_a : (∑ i ∈ S, dx i * ∏ j ∈ S.erase i, x t j) *
        ∏ j ∈ Finset.univ \ S, (1 - x t j) =
        ∑ i ∈ S, dx i * ((∏ j ∈ S.erase i, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq : Finset.univ \ S = (Finset.univ.erase i) \ (S.erase i) := by
        ext j; by_cases hj : j = i <;> simp [hj, hi]
      rw [heq, mul_assoc]
    have h_b : (∏ j ∈ S, x t j) *
        ∑ i ∈ Finset.univ \ S, -dx i * ∏ j ∈ (Finset.univ \ S).erase i, (1 - x t j) =
        -(∑ i ∈ Finset.univ \ S, dx i * ((∏ j ∈ S, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (Finset.univ \ S).erase i = (Finset.univ.erase i) \ S := by
        ext j; by_cases hj : j = i <;> simp [hj]
      rw [heq]
      ring
    rw [h_a, h_b]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun S _ => hS S)
  refine hsum.congr_deriv ?_
  have h1_swap : (∑ S : Finset (Fin n),
      ∑ i ∈ S, f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
        ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j)))) =
      ∑ i : Fin n, dx i * ∑ T ∈ (Finset.univ.erase i).powerset,
        f (insert i T) * ((∏ j ∈ T, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ T, (1 - x t j)) := by
    have hl : (∑ S : Finset (Fin n), ∑ i ∈ S, f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
        ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j)))) =
        ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∈ S then f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j))) else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hfilt : (∑ S : Finset (Fin n), if i ∈ S then f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
        ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j))) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
            ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j))) :=
      (Finset.sum_filter _ _).symm
    rw [hfilt]
    refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
    · intro S hS; rw [mem_powerset]; intro j hj
      exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 := (mem_filter.mp hS₁).2
      have hi2 := (mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro T hT
      have hiT : i ∉ T := fun h => (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
      exact ⟨insert i T, mem_filter.mpr ⟨mem_univ _, mem_insert_self i T⟩,
        Finset.erase_insert hiT⟩
    · intro S hS
      have hiS := (mem_filter.mp hS).2
      rw [Finset.insert_erase hiS]
      ring
  have h2_swap : (∑ S : Finset (Fin n),
      ∑ i ∈ Finset.univ \ S, f S * (dx i * ((∏ j ∈ S, x t j) *
        ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j)))) =
      ∑ i : Fin n, dx i * ∑ T ∈ (Finset.univ.erase i).powerset,
        f T * ((∏ j ∈ T, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ T, (1 - x t j)) := by
    have hl : (∑ S : Finset (Fin n), ∑ i ∈ Finset.univ \ S, f S * (dx i * ((∏ j ∈ S, x t j) *
        ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j)))) =
        ∑ S : Finset (Fin n), ∑ i : Fin n, if i ∉ S then f S * (dx i * ((∏ j ∈ S, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j))) else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext i; simp [mem_sdiff, mem_filter]
    rw [hl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) =
        (Finset.univ.erase i).powerset := by
      ext S; simp only [mem_filter, mem_univ, mem_powerset, true_and]
      constructor
      · intro hiS j hj; exact mem_erase.mpr ⟨fun h => hiS (h ▸ hj), mem_univ j⟩
      · intro hsub hiS; exact (mem_erase.mp (hsub hiS)).1 rfl
    rw [hpow]
    refine Finset.sum_congr rfl fun T _ => by ring
  have hgoal : (∑ S : Finset (Fin n), f S *
      ((∑ i ∈ S, dx i * ((∏ j ∈ S.erase i, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j))) -
        ∑ i ∈ Finset.univ \ S, dx i * ((∏ j ∈ S, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j)))) =
      (∑ S : Finset (Fin n), ∑ i ∈ S, f S * (dx i * ((∏ j ∈ S.erase i, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - x t j)))) -
      (∑ S : Finset (Fin n), ∑ i ∈ Finset.univ \ S, f S * (dx i * ((∏ j ∈ S, x t j) *
          ∏ j ∈ (Finset.univ.erase i) \ S, (1 - x t j)))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hgoal, h1_swap, h2_swap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold partialF
  rw [← mul_sub]
  refine congrArg (dx i * ·) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => by ring

-- Single-coordinate antitonicity of `partialF` when increasing coordinate `k ≠ i` inside `[0, 1]`.
private lemma partialF_antitone_single {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    {i k : Fin n} (hik : k ≠ i) {t : ℝ} (ht0 : x k ≤ t) (_ht1 : t ≤ 1) :
    partialF f (Function.update x k t) i ≤ partialF f x i := by
  let y := Function.update x k t
  have hk_mem : k ∈ Finset.univ.erase i := mem_erase.mpr ⟨hik, mem_univ k⟩
  have hsplit : ∀ (z : Fin n → ℝ),
      partialF f z i =
        ∑ S ∈ ((Finset.univ.erase i).erase k).powerset,
          ((f (insert i S) - f S) +
            z k * ((f (insert i (insert k S)) - f (insert k S)) -
              (f (insert i S) - f S))) *
          ((∏ j ∈ S, z j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - z j)) := by
    intro z
    unfold partialF
    have hpow : (Finset.univ.erase i).powerset =
        ((Finset.univ.erase i).erase k).powerset ∪
          (((Finset.univ.erase i).erase k).powerset.image (insert k)) := by
      ext S; simp only [mem_union, mem_powerset, mem_image]; constructor
      · intro hS
        by_cases hkS : k ∈ S
        · refine Or.inr ⟨S.erase k, ?_, Finset.insert_erase hkS⟩
          intro j hj; exact mem_erase.mpr ⟨(mem_erase.mp hj).1, hS (Finset.mem_of_mem_erase hj)⟩
        · exact Or.inl fun j hj => mem_erase.mpr ⟨fun h => hkS (h ▸ hj), hS hj⟩
      · rintro (hS | ⟨T, hT, rfl⟩) j hj
        · exact Finset.mem_of_mem_erase (hS hj)
        · rcases mem_insert.mp hj with rfl | hjT
          · exact hk_mem
          · exact Finset.mem_of_mem_erase (hT hjT)
    have hdisj : Disjoint ((Finset.univ.erase i).erase k).powerset
        (((Finset.univ.erase i).erase k).powerset.image (insert k)) := by
      rw [Finset.disjoint_left]; rintro S hS1 hS2
      rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact (mem_erase.mp (mem_powerset.mp hS1 (mem_insert_self k T))).1 rfl
    have hinj : ∀ T₁ ∈ ((Finset.univ.erase i).erase k).powerset,
        ∀ T₂ ∈ ((Finset.univ.erase i).erase k).powerset,
        insert k T₁ = insert k T₂ → T₁ = T₂ := by
      intro T₁ hT₁ T₂ hT₂ heq
      have hk1 : k ∉ T₁ := fun h => (mem_erase.mp (mem_powerset.mp hT₁ h)).1 rfl
      have hk2 : k ∉ T₂ := fun h => (mem_erase.mp (mem_powerset.mp hT₂ h)).1 rfl
      ext j; by_cases hj : j = k
      · subst hj; simp [hk1, hk2]
      · simpa [mem_insert, hj] using Finset.ext_iff.mp heq j
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    have ha : (∑ S ∈ ((Finset.univ.erase i).erase k).powerset,
        (f (insert i S) - f S) *
          ((∏ j ∈ S, z j) * ∏ j ∈ (Finset.univ.erase i) \ S, (1 - z j))) =
        ∑ S ∈ ((Finset.univ.erase i).erase k).powerset,
          (1 - z k) * (f (insert i S) - f S) *
            ((∏ j ∈ S, z j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - z j)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hkS : k ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
      have hk_sd : k ∈ (Finset.univ.erase i) \ S := mem_sdiff.mpr ⟨hk_mem, hkS⟩
      have her : ((Finset.univ.erase i) \ S).erase k = ((Finset.univ.erase i).erase k) \ S := by
        ext j; simp only [mem_erase, mem_sdiff]; tauto
      rw [← Finset.mul_prod_erase ((Finset.univ.erase i) \ S) (fun j => 1 - z j) hk_sd, her]
      ring
    have hb : (∑ S ∈ ((Finset.univ.erase i).erase k).powerset,
        (f (insert i (insert k S)) - f (insert k S)) *
          ((∏ j ∈ insert k S, z j) *
            ∏ j ∈ (Finset.univ.erase i) \ insert k S, (1 - z j))) =
        ∑ S ∈ ((Finset.univ.erase i).erase k).powerset,
          z k * (f (insert i (insert k S)) - f (insert k S)) *
            ((∏ j ∈ S, z j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - z j)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hkS : k ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
      have heq_sd : (Finset.univ.erase i) \ insert k S = ((Finset.univ.erase i).erase k) \ S := by
        ext j; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
      rw [Finset.prod_insert hkS, heq_sd]
      ring
    rw [ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hsplit y, hsplit x]
  refine Finset.sum_le_sum fun S hS => ?_
  have hkS : k ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hS h)).1 rfl
  have hiS : i ∉ S := fun h =>
    (mem_erase.mp (mem_erase.mp (mem_powerset.mp hS h)).2).1 rfl
  have hi_ins : i ∉ insert k S := by simp [hik.symm, hiS]
  have hwt_eq : (∏ j ∈ S, y j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - y j) =
      (∏ j ∈ S, x j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - x j) := by
    have h1 : (∏ j ∈ S, y j) = ∏ j ∈ S, x j :=
      Finset.prod_congr rfl fun j hj =>
        Function.update_of_ne (mem_erase.mp (mem_powerset.mp hS hj)).1 t x
    have h2 : (∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - y j)) =
        ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - x j) :=
      Finset.prod_congr rfl fun j hj => by
        have hjk : j ≠ k := (mem_erase.mp (mem_sdiff.mp hj).1).1
        exact congrArg (1 - ·) (Function.update_of_ne hjk t x)
    rw [h1, h2]
  rw [hwt_eq]
  have hwt_nn : 0 ≤ (∏ j ∈ S, x j) * ∏ j ∈ ((Finset.univ.erase i).erase k) \ S, (1 - x j) :=
    mul_nonneg (Finset.prod_nonneg fun j _ => hx0 j)
      (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hx1 j))
  refine mul_le_mul_of_nonneg_right ?_ hwt_nn
  have hdim : f (insert i (insert k S)) - f (insert k S) ≤ f (insert i S) - f S :=
    submod_diminishing_returns hf (Finset.subset_insert k S) hi_ins
  have hyk : y k = t := Function.update_self k t x
  rw [hyk]
  nlinarith

/-- **Submodular Marginal Antitonicity (`partialF_antitone`):**
If `f` is submodular and `0 ≤ x_j ≤ y_j ≤ 1` for all `j`, then `∂_i F(y) ≤ ∂_i F(x)`. -/
theorem partialF_antitone {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {x y : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hy1 : ∀ j, y j ≤ 1) (hxy : ∀ j, x j ≤ y j)
    (i : Fin n) : partialF f y i ≤ partialF f x i := by
  suffices h : ∀ (T : Finset (Fin n)),
      (∀ j, 0 ≤ if j ∈ T then y j else x j) →
      (∀ j, (if j ∈ T then y j else x j) ≤ 1) →
      partialF f (fun j => if j ∈ T then y j else x j) i ≤ partialF f x i by
    have hz_eq : partialF f (fun j => if j ∈ Finset.univ.erase i then y j else x j) i =
        partialF f y i := by
      have hupd : (fun j => if j ∈ Finset.univ.erase i then y j else x j) =
          Function.update y i (x i) := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      rw [hupd, partialF_update_self]
    rw [← hz_eq]
    refine h (Finset.univ.erase i) ?_ ?_
    · intro j; split_ifs <;> linarith [hx0 j, hxy j]
    · intro j; split_ifs <;> linarith [hy1 j, hxy j]
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert k T hk ih =>
      intro hz0 hz1
      let zPrev : Fin n → ℝ := fun j => if j ∈ T then y j else x j
      have hzP0 : ∀ j, 0 ≤ zPrev j := fun j => by
        dsimp [zPrev]; split_ifs <;> linarith [hx0 j, hxy j]
      have hzP1 : ∀ j, zPrev j ≤ 1 := fun j => by
        dsimp [zPrev]; split_ifs <;> linarith [hy1 j, hxy j]
      have hz_eq : (fun j => if j ∈ insert k T then y j else x j) =
          Function.update zPrev k (y k) := by
        ext j; by_cases hj : j = k
        · subst hj; simp
        · simp [zPrev, Function.update_of_ne hj, hj]
      by_cases hki : k = i
      · subst hki
        rw [hz_eq, partialF_update_self]
        exact ih hzP0 hzP1
      · rw [hz_eq]
        have hstep := partialF_antitone_single hf hzP0 hzP1 hki
          (by simp [zPrev, hk, hxy k]) (hy1 k)
        exact le_trans hstep (ih hzP0 hzP1)

/-- **Submodular Telescoping Bound (`sum_one_sub_mul_partialF_ge`):**
For any submodular `f`, `x ∈ [0, 1]^n`, and subset `OPT`,
`∑ i ∈ OPT, (1 - x i) * partialF f x i ≥ multilinearExt f (joinInd x OPT) - multilinearExt f x`. -/
theorem sum_one_sub_mul_partialF_ge {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (OPT : Finset (Fin n)) :
    multilinearExt f (joinInd x OPT) - multilinearExt f x ≤
      ∑ i ∈ OPT, (1 - x i) * partialF f x i := by
  induction OPT using Finset.induction_on with
  | empty =>
      have h0 : joinInd x ∅ = x := by ext i; simp [joinInd]
      rw [h0, sub_self, Finset.sum_empty]
  | @insert i S hi ih =>
      have hjoin : joinInd x (insert i S) = Function.update (joinInd x S) i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp [joinInd]
        · simp [joinInd, Function.update_of_ne hj, hj]
      have hstep : multilinearExt f (joinInd x (insert i S)) - multilinearExt f (joinInd x S) =
          (1 - x i) * partialF f (joinInd x S) i := by
        rw [hjoin, multilinearExt_affine_coord f (joinInd x S) i 1,
          multilinearExt_eq_update_zero f (joinInd x S) i]
        have hjS : joinInd x S i = x i := by simp [joinInd, hi]
        rw [hjS]
        ring
      have hle_j : ∀ j, x j ≤ joinInd x S j := fun j => by
        dsimp [joinInd]; split_ifs; exact hx1 j; exact le_rfl
      have hj1 : ∀ j, joinInd x S j ≤ 1 := fun j => by
        dsimp [joinInd]; split_ifs; exact le_rfl; exact hx1 j
      have hp_le := partialF_antitone hf hx0 hj1 hle_j i
      have hmul_le : (1 - x i) * partialF f (joinInd x S) i ≤ (1 - x i) * partialF f x i :=
        mul_le_mul_of_nonneg_left hp_le (sub_nonneg.mpr (hx1 i))
      rw [Finset.sum_insert hi]
      linarith

-- Directional line derivative of `t ↦ multilinearExt f (t • z)` is antitone on `[0, 1]`.
private lemma line_multilinear_antitone_deriv {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {z : Fin n → ℝ} (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) :
    let φ : ℝ → ℝ := fun t => multilinearExt f (fun i => t * z i)
    let φ' : ℝ → ℝ := fun t => ∑ i : Fin n, z i * partialF f (fun j => t * z j) i
    (∀ t, HasDerivAt φ (φ' t) t) ∧ AntitoneOn φ' (Set.Icc 0 1) := by
  intro φ φ'
  refine ⟨fun t => ?_, fun s hs t ht hst => ?_⟩
  · have hcoord : ∀ i : Fin n, HasDerivAt (fun u => u * z i) (z i) t := fun i => by
      simpa using (hasDerivAt_id t).mul_const (z i)
    exact hasDerivAt_multilinearExt f hcoord
  · refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hz0 i)
    refine partialF_antitone hf (fun j => mul_nonneg hs.1 (hz0 j))
      (fun j => le_trans (mul_le_of_le_one_left (hz0 j) ht.2) (hz1 j))
      (fun j => mul_le_mul_of_nonneg_right hst (hz0 j)) i

/-- **FMV '11 / FNS '11 Non-Negative Submodular Expectation Lemma (`multilinearExt_nonneg_submod_ge`):**
If `f ≥ 0` is submodular and `0 ≤ x_i ≤ p ≤ 1` for all `i` (with `0 ≤ p`), then
`F(x) ≥ (1 - p) * f(∅)`. (Crucially requires `f ≥ 0`!) -/
theorem multilinearExt_nonneg_submod_ge {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmod f)
    {x : Fin n → ℝ} {p : ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxp : ∀ i, x i ≤ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * f ∅ ≤ multilinearExt f x := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hx_zero : x = fun _ => 0 := by ext i; linarith [hx0 i, hxp i]
    rw [hx_zero, multilinearExt_zero]
    ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · simp only [sub_self, zero_mul]
      exact multilinearExt_nonneg hf.1 hx0 (fun i => le_trans (hxp i) le_rfl)
    · let z : Fin n → ℝ := fun i => x i / p
      have hz0 : ∀ i, 0 ≤ z i := fun i => div_nonneg (hx0 i) hp_pos.le
      have hz1 : ∀ i, z i ≤ 1 := fun i => (div_le_one hp_pos).mpr (hxp i)
      let φ : ℝ → ℝ := fun t => multilinearExt f (fun i => t * z i)
      let φ' : ℝ → ℝ := fun t => ∑ i : Fin n, z i * partialF f (fun j => t * z j) i
      obtain ⟨hderiv, hanti⟩ := line_multilinear_antitone_deriv hf.2 hz0 hz1
      have hcont1 : ContinuousOn φ (Set.Icc 0 p) :=
        fun t _ => (hderiv t).continuousAt.continuousWithinAt
      have hcont2 : ContinuousOn φ (Set.Icc p 1) :=
        fun t _ => (hderiv t).continuousAt.continuousWithinAt
      obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope φ φ' hp_pos hcont1
        (fun t _ => hderiv t)
      simp only [sub_zero] at hslope1
      have h1subp : p < 1 := hp_lt1
      obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope φ φ' h1subp hcont2
        (fun t _ => hderiv t)
      have hξ₁_icc : ξ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ₁.1.le, le_trans hξ₁.2.le hp1⟩
      have hξ₂_icc : ξ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hp0 hξ₂.1.le, hξ₂.2.le⟩
      have hanti_step : φ' ξ₂ ≤ φ' ξ₁ := hanti hξ₁_icc hξ₂_icc (le_trans hξ₁.2.le hξ₂.1.le)
      rw [hslope1, hslope2] at hanti_step
      have hmul := mul_le_mul_of_nonneg_right hanti_step (mul_pos hp_pos (sub_pos.mpr hp_lt1)).le
      have h1 : (φ 1 - φ p) / (1 - p) * (p * (1 - p)) = p * (φ 1 - φ p) := by
        field_simp
      have h2 : (φ p - φ 0) / p * (p * (1 - p)) = (1 - p) * (φ p - φ 0) := by
        field_simp
      rw [h1, h2] at hmul
      have hφ0 : φ 0 = f ∅ := by simp [φ]
      have hφp : φ p = multilinearExt f x := by
        dsimp [φ, z]; congr 1; ext i; field_simp
      have hφ1 : 0 ≤ φ 1 := by
        dsimp [φ]
        exact multilinearExt_nonneg hf.1 (fun i => by simpa using hz0 i)
          (fun i => by simpa using hz1 i)
      rw [hφ0, hφp] at hmul
      nlinarith

/-- **Joined Non-Negative Submodular Bound (`multilinearExt_joinInd_nonneg_submod_ge`):**
If `f ≥ 0` is submodular and `0 ≤ x_i ≤ p ≤ 1` (`0 ≤ p`), then
`multilinearExt f (joinInd x OPT) ≥ (1 - p) * f OPT`. -/
theorem multilinearExt_joinInd_nonneg_submod_ge {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsNonnegSubmod f) {x : Fin n → ℝ} {p : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hxp : ∀ i, x i ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (OPT : Finset (Fin n)) :
    (1 - p) * f OPT ≤ multilinearExt f (joinInd x OPT) := by
  let g : Finset (Fin n) → ℝ := fun T => f (T ∪ OPT)
  have hg : IsNonnegSubmod g := by
    refine ⟨fun T => hf.1 (T ∪ OPT), fun S T => ?_⟩
    dsimp [g]
    have hu : (S ∪ T) ∪ OPT = (S ∪ OPT) ∪ (T ∪ OPT) := by ext a; simp [mem_union]; tauto
    have hi : (S ∩ T) ∪ OPT = (S ∪ OPT) ∩ (T ∪ OPT) := by ext a; simp [mem_union, mem_inter]; tauto
    rw [hu, hi]
    exact hf.2 (S ∪ OPT) (T ∪ OPT)
  let x' : Fin n → ℝ := fun i => if i ∈ OPT then 0 else x i
  have hx'0 : ∀ i, 0 ≤ x' i := fun i => by dsimp [x']; split_ifs; exact le_rfl; exact hx0 i
  have hx'p : ∀ i, x' i ≤ p := fun i => by dsimp [x']; split_ifs; exact hp0; exact hxp i
  have hmain := multilinearExt_nonneg_submod_ge hg hx'0 hx'p hp0 hp1
  have hg0 : g ∅ = f OPT := by simp [g]
  rw [hg0] at hmain
  have heq : multilinearExt f (joinInd x OPT) = multilinearExt g x' := by
    unfold multilinearExt
    have hsplit_join : (∑ S : Finset (Fin n), f S * prodWeight (joinInd x OPT) S) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => OPT ⊆ S),
          f S * prodWeight (joinInd x OPT) S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with hsub
      · rfl
      · obtain ⟨i, hiO, hiS⟩ := Finset.not_subset.mp hsub
        have himem : i ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ i, hiS⟩
        have h0 : prodWeight (joinInd x OPT) S = 0 := by
          unfold prodWeight
          have hp0' : (∏ j ∈ Finset.univ \ S, (1 - joinInd x OPT j)) = 0 :=
            Finset.prod_eq_zero himem (by simp [joinInd, hiO])
          rw [hp0', mul_zero]
        rw [h0, mul_zero]
    have hsplit_x' : (∑ T : Finset (Fin n), g T * prodWeight x' T) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => Disjoint T OPT),
          g T * prodWeight x' T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs with hdisj
      · rfl
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨i, hiT, hiO⟩ := hdisj
        have h0 : prodWeight x' T = 0 := by
          unfold prodWeight
          have hp0' : (∏ j ∈ T, x' j) = 0 := Finset.prod_eq_zero hiT (by simp [x', hiO])
          rw [hp0', zero_mul]
        rw [h0, mul_zero]
    rw [hsplit_join, hsplit_x']
    refine Finset.sum_bij (fun S _ => S \ OPT) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter]
      exact ⟨mem_univ _, Finset.sdiff_disjoint⟩
    · intro S₁ hS₁ S₂ hS₂ heq_sd
      have h1 := (mem_filter.mp hS₁).2
      have h2 := (mem_filter.mp hS₂).2
      calc S₁ = (S₁ \ OPT) ∪ OPT := (Finset.sdiff_union_of_subset h1).symm
        _ = (S₂ \ OPT) ∪ OPT := by rw [heq_sd]
        _ = S₂ := Finset.sdiff_union_of_subset h2
    · intro T hT
      have hdisj := (mem_filter.mp hT).2
      refine ⟨T ∪ OPT, mem_filter.mpr ⟨mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      have hsub := (mem_filter.mp hS).2
      have hg_eq : g (S \ OPT) = f S := by
        dsimp [g]; rw [Finset.sdiff_union_of_subset hsub]
      rw [hg_eq]
      congr 1
      unfold prodWeight
      have hp1_eq : (∏ j ∈ S, joinInd x OPT j) = ∏ j ∈ S \ OPT, x' j := by
        have hpart : S = (S \ OPT) ∪ OPT := (Finset.sdiff_union_of_subset hsub).symm
        conv_lhs => rw [hpart, Finset.prod_union Finset.sdiff_disjoint]
        have hO : (∏ j ∈ OPT, joinInd x OPT j) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [joinInd, hj]
        rw [hO, mul_one]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjO : j ∉ OPT := (mem_sdiff.mp hj).2
        simp [joinInd, x', hjO]
      have hp2_eq : (∏ j ∈ Finset.univ \ S, (1 - joinInd x OPT j)) =
          ∏ j ∈ Finset.univ \ (S \ OPT), (1 - x' j) := by
        have hpart : Finset.univ \ (S \ OPT) = (Finset.univ \ S) ∪ OPT := by
          ext j; simp only [mem_sdiff, mem_univ, mem_union, true_and]
          by_cases hjO : j ∈ OPT
          · simp [hjO, hsub hjO]
          · simp [hjO]
        have hdisj_u : Disjoint (Finset.univ \ S) OPT := by
          rw [Finset.disjoint_left]
          intro j hj hjO
          exact (mem_sdiff.mp hj).2 (hsub hjO)
        rw [hpart, Finset.prod_union hdisj_u]
        have hO : (∏ j ∈ OPT, (1 - x' j)) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [x', hj]
        rw [hO, mul_one]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjO : j ∉ OPT := fun h => (mem_sdiff.mp hj).2 (hsub h)
        simp [joinInd, x', hjO]
      rw [hp1_eq, hp2_eq]
  rwa [← heq] at hmain

end MultilinearExt

/-! ## Section 2: Feldman–Naor–Schwartz `'11` Measured Continuous Greedy & `BFNS '14` Subsampling -/

section MeasuredContinuousGreedy

/-- A down-closed convex polytope `P ⊆ [0, 1]^n` (requiring `0 ∈ P`, convexity, and
down-closure `0 ≤ x ≤ y ∈ P → x ∈ P`). -/
structure DownClosedPolytope (n : ℕ) where
  -- Membership predicate in `[0, 1]^n`.
  mem : (Fin n → ℝ) → Prop
  -- Origin `0` belongs to `P`.
  zero_mem : mem (fun _ => 0)
  -- Every point of `P` lies in `[0, 1]^n`.
  unit_box : ∀ x, mem x → ∀ i, 0 ≤ x i ∧ x i ≤ 1
  -- Down-closure: `0 ≤ x ≤ y ∈ P` implies `x ∈ P`.
  down_closed : ∀ x y, mem y → (∀ i, 0 ≤ x i ∧ x i ≤ y i) → mem x
  -- Convexity: `P` is closed under convex combinations.
  convex : ∀ x y t, mem x → mem y → 0 ≤ t → t ≤ 1 →
    mem (fun i => (1 - t) * x i + t * y i)

/-- Independent set indicator predicate `P.IsIndep S := P.mem (setIndVec S)`. -/
def DownClosedPolytope.IsIndep {n : ℕ} (P : DownClosedPolytope n) (S : Finset (Fin n)) : Prop :=
  P.mem (setIndVec S)

/-- Empty set is always independent in a `DownClosedPolytope`. -/
theorem DownClosedPolytope.empty_indep {n : ℕ} (P : DownClosedPolytope n) : P.IsIndep ∅ := by
  unfold DownClosedPolytope.IsIndep
  have h0 : setIndVec (∅ : Finset (Fin n)) = fun _ => 0 := by ext i; simp [setIndVec]
  rw [h0]
  exact P.zero_mem

/-- Down-closure of `P.IsIndep`: any subset of an independent set is independent. -/
theorem DownClosedPolytope.indep_subset {n : ℕ} (P : DownClosedPolytope n)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (hT : P.IsIndep T) : P.IsIndep S := by
  refine P.down_closed (setIndVec S) (setIndVec T) hT fun i => ?_
  dsimp [setIndVec]
  split_ifs with h1 h2 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact absurd (hST h1) h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- A `MeasuredCGTrajectory` solving the Feldman–Naor–Schwartz `'11` ODE
`dx_i / dt = (1 - x_i(t)) · 1_{i ∈ I_t}` on `t ∈ [0, 1]` over a `DownClosedPolytope P`. -/
structure MeasuredCGTrajectory {n : ℕ} (f : Finset (Fin n) → ℝ) (P : DownClosedPolytope n)
    (x : ℝ → Fin n → ℝ) (I : ℝ → Finset (Fin n)) : Prop where
  -- Initial condition `x(0) = 0`.
  x_zero : x 0 = fun _ => 0
  -- Trajectory remains inside `[0, 1]^n` on `[0, 1]`.
  x_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1
  -- Active direction `I(t)` is independent in `P`.
  indep : ∀ t ∈ Set.Icc (0 : ℝ) 1, P.IsIndep (I t)
  -- Coordinate-wise ODE `dx_i/dt = (1 - x_i(t)) · 1_{i ∈ I(t)}`.
  ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
    HasDerivAt (fun s => x s i) ((1 - x t i) * if i ∈ I t then 1 else 0) t
  -- Greedy choice maximizing weighted marginal gain over `P.IsIndep`.
  greedy_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ S, P.IsIndep S →
    ∑ i ∈ S, (1 - x t i) * partialF f (x t) i ≤
      ∑ i ∈ I t, (1 - x t i) * partialF f (x t) i

/-- **Coordinate Upper Bound (`fns11_coord_upper_bound`):**
Along any `MeasuredCGTrajectory`, `x_i(t) ≤ 1 - exp(-t)` for all `t ∈ [0, 1]`. -/
theorem fns11_coord_upper_bound {n : ℕ} {f : Finset (Fin n) → ℝ} {P : DownClosedPolytope n}
    {x : ℝ → Fin n → ℝ} {I : ℝ → Finset (Fin n)}
    (htraj : MeasuredCGTrajectory f P x I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    x t i ≤ 1 - Real.exp (-t) := by
  let h : ℝ → ℝ := fun s => (1 - x s i) * Real.exp s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((1 - x s i) * (1 - if i ∈ I s then 1 else 0) * Real.exp s) s := by
    intro s hs
    have h1 : HasDerivAt (fun u => 1 - x u i) (-((1 - x s i) * if i ∈ I s then 1 else 0)) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub (htraj.ode s hs i) using 1
      simp only [zero_sub]
    have h2 : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have hm := h1.mul h2
    refine hm.congr_deriv ?_
    ring
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs_icc := Set.Ioo_subset_Icc_self hs
      rw [(hderiv s hs_icc).deriv]
      have hx_le1 : 0 ≤ 1 - x s i := sub_nonneg.mpr (htraj.x_box s hs_icc i).2
      have h_ind : 0 ≤ 1 - (if i ∈ I s then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg hx_le1 h_ind) (Real.exp_pos s).le
  have h0_le := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  have h0_val : h 0 = 1 := by
    dsimp [h]
    rw [htraj.x_zero, Real.exp_zero]
    ring
  rw [h0_val] at h0_le
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have h1 : Real.exp (-t) ≤ 1 - x t i := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ hexp_pos).mpr (by linarith [h0_le])
  linarith

/-- **FNS '11 Measured Continuous Greedy `1/e` Theorem (`fns11_measured_greedy_one_div_exp`):**
Explicitly guarded by **both** `IsNonnegSubmod f` (`f ≥ 0` and submodular) and
`DownClosedPolytope P`, any `MeasuredCGTrajectory` achieves `F(x(1)) ≥ e^{-1} · f(OPT)` for every
independent set `OPT` of `P`. -/
theorem fns11_measured_greedy_one_div_exp {n : ℕ} {f : Finset (Fin n) → ℝ}
    {P : DownClosedPolytope n} {x : ℝ → Fin n → ℝ} {I : ℝ → Finset (Fin n)}
    (hf : IsNonnegSubmod f) (htraj : MeasuredCGTrajectory f P x I)
    {OPT : Finset (Fin n)} (hOPT : P.IsIndep OPT) :
    Real.exp (-1) * f OPT ≤ multilinearExt f (x 1) := by
  let g : ℝ → ℝ := fun t => multilinearExt f (x t)
  let H : ℝ → ℝ := fun t => Real.exp t * g t - t * f OPT
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt H (Real.exp t *
        ((∑ i ∈ I t, (1 - x t i) * partialF f (x t) i) + g t) - f OPT) t := by
    intro t ht
    have hg_d := hasDerivAt_multilinearExt f (htraj.ode t ht)
    have hg_eq : (∑ i : Fin n, ((1 - x t i) * (if i ∈ I t then 1 else 0)) *
        partialF f (x t) i) = ∑ i ∈ I t, (1 - x t i) * partialF f (x t) i := by
      have hl : (∑ i : Fin n, ((1 - x t i) * (if i ∈ I t then 1 else 0)) *
          partialF f (x t) i) =
          ∑ i : Fin n, if i ∈ I t then (1 - x t i) * partialF f (x t) i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hl, Finset.sum_ite_mem Finset.univ (I t), Finset.univ_inter]
    rw [hg_eq] at hg_d
    have hexp_d : HasDerivAt (fun s => Real.exp s * g s)
        (Real.exp t * g t + Real.exp t * ∑ i ∈ I t, (1 - x t i) * partialF f (x t) i) t :=
      (Real.hasDerivAt_exp t).mul hg_d
    have hlin_d : HasDerivAt (fun s => s * f OPT) (f OPT) t := by
      simpa using (hasDerivAt_id t).mul_const (f OPT)
    refine (hexp_d.sub hlin_d).congr_deriv ?_
    ring
  have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
    fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt
  have hH_mono : MonotoneOn H (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hH_cont
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hH_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht_icc := Set.Ioo_subset_Icc_self ht
      rw [(hH_deriv t ht_icc).deriv]
      have h1 : ∑ i ∈ OPT, (1 - x t i) * partialF f (x t) i ≤
          ∑ i ∈ I t, (1 - x t i) * partialF f (x t) i :=
        htraj.greedy_opt t ht_icc OPT hOPT
      have hx0 : ∀ i, 0 ≤ x t i := fun i => (htraj.x_box t ht_icc i).1
      have hx1 : ∀ i, x t i ≤ 1 := fun i => (htraj.x_box t ht_icc i).2
      have h2 : multilinearExt f (joinInd (x t) OPT) - g t ≤
          ∑ i ∈ OPT, (1 - x t i) * partialF f (x t) i :=
        sum_one_sub_mul_partialF_ge hf.2 hx0 hx1 OPT
      have hp_le : ∀ i, x t i ≤ 1 - Real.exp (-t) := fun i => fns11_coord_upper_bound htraj ht_icc i
      have hp0 : 0 ≤ 1 - Real.exp (-t) := by
        have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_icc.1)
        linarith
      have hp1 : 1 - Real.exp (-t) ≤ 1 := by
        have hpos := Real.exp_pos (-t)
        linarith
      have h3 : Real.exp (-t) * f OPT ≤ multilinearExt f (joinInd (x t) OPT) := by
        have hjoin := multilinearExt_joinInd_nonneg_submod_ge hf hx0 hp_le hp0 hp1 OPT
        simpa [sub_sub_cancel] using hjoin
      have h4 : Real.exp (-t) * f OPT ≤ (∑ i ∈ I t, (1 - x t i) * partialF f (x t) i) + g t := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h4 (Real.exp_pos t).le
      have hexp_cancel : Real.exp t * (Real.exp (-t) * f OPT) = f OPT := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hexp_cancel] at hmul
      linarith
  have h01 := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH0 : H 0 = f ∅ := by
    dsimp [H, g]
    rw [htraj.x_zero, multilinearExt_zero, Real.exp_zero]
    ring
  have hH1 : H 1 = Real.exp 1 * multilinearExt f (x 1) - f OPT := by
    dsimp [H, g]; ring
  rw [hH0, hH1] at h01
  have hf0 : 0 ≤ f ∅ := hf.1 ∅
  have hexp_ge : f OPT ≤ Real.exp 1 * multilinearExt f (x 1) := by linarith
  have hres := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-1)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hres

/-- **BFNS '14 Discrete Subsampling Recurrence (`bfns14_discrete_subsampling_rec`):**
For step size `δ ∈ [0, 1]` and `OPT ≥ 0`, any nonnegative sequence `g : ℕ → ℝ` with
`g (t + 1) ≥ (1 - δ) * g t + δ * (1 - δ)^t * OPT` satisfies
`g t ≥ t * δ * (1 - δ)^(t - 1) * OPT` for all `t ≥ 1`. -/
theorem bfns14_discrete_subsampling_rec {δ OPT : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (g : ℕ → ℝ) (hg0 : 0 ≤ g 0)
    (hstep : ∀ t : ℕ, (1 - δ) * g t + δ * (1 - δ) ^ t * OPT ≤ g (t + 1)) :
    ∀ t : ℕ, 1 ≤ t → (t : ℝ) * δ * (1 - δ) ^ (t - 1) * OPT ≤ g t := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
      rcases m with _ | k
      · have h0 := hstep 0
        simp only [Nat.cast_one, tsub_self, pow_zero, one_mul, mul_one] at h0 ⊢
        have hnn : 0 ≤ (1 - δ) * g 0 := mul_nonneg (sub_nonneg.mpr hδ1) hg0
        push_cast
        nlinarith
      · have hk1 : 1 ≤ k + 1 := by omega
        have hprev := ih hk1
        have hs := hstep (k + 1)
        have h1d : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
        have hmul := mul_le_mul_of_nonneg_left hprev h1d
        have heq1 : (1 - δ) * ((↑(k + 1) : ℝ) * δ * (1 - δ) ^ (k + 1 - 1) * OPT) +
            δ * (1 - δ) ^ (k + 1) * OPT =
            (↑(k + 1 + 1) : ℝ) * δ * (1 - δ) ^ (k + 1 + 1 - 1) * OPT := by
          have hksub : k + 1 - 1 = k := rfl
          have hksub2 : k + 1 + 1 - 1 = k + 1 := rfl
          rw [hksub, hksub2, pow_succ']
          push_cast; ring
        linarith

/-- **BFNS '14 `1/e` Discrete Subsampling Approximation (`bfns14_discrete_subsampling_one_div_exp`):**
At `δ = 1 / N` (`N ≥ 2`), `g N ≥ (1 - 1 / N)^(N - 1) * OPT ≥ exp(-1) * OPT`. -/
theorem bfns14_discrete_subsampling_one_div_exp {N : ℕ} (hN : 2 ≤ N) {OPT : ℝ} (hOPT : 0 ≤ OPT)
    (g : ℕ → ℝ) (hg0 : 0 ≤ g 0)
    (hstep : ∀ t : ℕ, (1 - 1 / (N : ℝ)) * g t + (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ^ t * OPT ≤
      g (t + 1)) :
    Real.exp (-1) * OPT ≤ g N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hδ1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (by omega : 1 ≤ N)
  have hrec := bfns14_discrete_subsampling_rec hδ0 hδ1 g hg0 hstep N (by omega)
  have hcoeff : (N : ℝ) * (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ^ (N - 1) * OPT =
      (1 - 1 / (N : ℝ)) ^ (N - 1) * OPT := by
    field_simp
  rw [hcoeff] at hrec
  have hexp_le : Real.exp (-1) ≤ (1 - 1 / (N : ℝ)) ^ (N - 1) := by
    have h1 := Real.add_one_le_exp (1 / ((N : ℝ) - 1))
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hrec_eq : 1 / ((N : ℝ) - 1) + 1 = (N : ℝ) / ((N : ℝ) - 1) := by field_simp; ring
    rw [hrec_eq] at h1
    have hstep_exp : Real.exp (-(1 / ((N : ℝ) - 1))) ≤ 1 - 1 / (N : ℝ) := by
      rw [Real.exp_neg]
      have hexp_p : 0 < Real.exp (1 / ((N : ℝ) - 1)) := Real.exp_pos _
      have hinv : (Real.exp (1 / ((N : ℝ) - 1)))⁻¹ ≤ ((N : ℝ) - 1) / (N : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hexp_p hNpos]
        have hm := mul_le_mul_of_nonneg_right h1 hN1_pos.le
        have hcalc : (N : ℝ) / ((N : ℝ) - 1) * ((N : ℝ) - 1) = (N : ℝ) := by field_simp
        rw [hcalc] at hm
        linarith
      have hsub : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by field_simp
      rwa [hsub]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep_exp (N - 1)
    rw [← Real.exp_nat_mul] at hpow
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hcast] at hpow
    have hmul_eq : ((N : ℝ) - 1) * -(1 / ((N : ℝ) - 1)) = -1 := by field_simp
    rwa [hmul_eq] at hpow
  exact le_trans (mul_le_mul_of_nonneg_right hexp_le hOPT) hrec

end MeasuredContinuousGreedy

/-! ## Section 3: Critical `U_{2,2}` & Negative-`f` Counterexamples -/

section Counterexamples

/-- Concrete rational `U_{2,2}` cut objective `f(S) = 1` if `|S| = 1`, else `0`. -/
def u22SetFnQ (S : Finset (Fin 2)) : ℚ :=
  if S.card = 1 then 1 else 0

/-- Real-valued lift of `u22SetFnQ`. -/
def u22SetFn (S : Finset (Fin 2)) : ℝ :=
  (u22SetFnQ S : ℝ)

-- Exhaustive 4-subset decomposition for `Finset (Fin 2)`.
private lemma finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · left; ext x; fin_cases x <;> simp [h0, h1]

-- Bitmask `Bool × Bool` representation of `u22SetFnQ` over `ℤ` for fast kernel `decide`.
private def u22MaskVal (a : Bool × Bool) : ℤ :=
  if a.1 ≠ a.2 then 1 else 0

-- Correspondence between `u22SetFnQ S` and `u22MaskVal`.
private lemma u22SetFnQ_eq_mask (S : Finset (Fin 2)) :
    u22SetFnQ S = (u22MaskVal (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S)) : ℚ) := by
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;>
    simp [u22SetFnQ, u22MaskVal]

/-- Choice-free `decide` verification that `u22SetFnQ` is nonnegative and submodular on `Fin 2`. -/
theorem u22SetFnQ_nonneg_submod_decide :
    (∀ S : Finset (Fin 2), 0 ≤ u22SetFnQ S) ∧
    (∀ S T : Finset (Fin 2), u22SetFnQ (S ∪ T) + u22SetFnQ (S ∩ T) ≤
      u22SetFnQ S + u22SetFnQ T) := by
  have h_mask :
      (∀ a : Bool × Bool, 0 ≤ u22MaskVal a) ∧
      (∀ a b : Bool × Bool,
        u22MaskVal (a.1 || b.1, a.2 || b.2) + u22MaskVal (a.1 && b.1, a.2 && b.2) ≤
          u22MaskVal a + u22MaskVal b) := by
    decide
  refine ⟨fun S => ?_, fun S T => ?_⟩
  · rw [u22SetFnQ_eq_mask]; exact_mod_cast h_mask.1 _
  · rw [u22SetFnQ_eq_mask, u22SetFnQ_eq_mask, u22SetFnQ_eq_mask, u22SetFnQ_eq_mask]
    have hm := h_mask.2 (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S))
      (decide ((0 : Fin 2) ∈ T), decide ((1 : Fin 2) ∈ T))
    simp only [Finset.mem_union, Finset.mem_inter, Bool.decide_or, Bool.decide_and]
    exact_mod_cast hm

/-- Real-valued `IsNonnegSubmod u22SetFn` deduced directly from `u22SetFnQ_nonneg_submod_decide`. -/
theorem u22SetFn_isNonnegSubmod : IsNonnegSubmod u22SetFn := by
  refine ⟨fun S => ?_, fun S T => ?_⟩
  · have h := u22SetFnQ_nonneg_submod_decide.1 S
    dsimp [u22SetFn]
    exact_mod_cast h
  · have h := u22SetFnQ_nonneg_submod_decide.2 S T
    dsimp [u22SetFn]
    exact_mod_cast h

/-- The uniform rank-2 matroid `U_{2,2}` on `Fin 2` (unique basis `{0, 1}`). -/
def u22Matroid : FinMatroid 2 where
  rank := 2
  bases := {Finset.univ}
  nonempty := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  homog := fun B hB => by
    rw [Finset.mem_singleton] at hB
    subst hB; simp
  mconvex := fun X hX Y hY i hiX hiY => by
    rw [Finset.mem_singleton] at hX hY
    subst hX hY
    exact absurd hiX hiY

/-- **Down-Closure Guard (`u22_base_polytope_opt_zero`):**
On `U_{2,2}`, the non-down-closed base polytope contains only `setIndVec {0, 1}` with
`OPT_base = f({0, 1}) = 0`, whereas the down-closed independent-set polytope achieves
`OPT_down = f({0}) = 1`. -/
theorem u22_base_polytope_opt_zero :
    (∀ B ∈ u22Matroid.bases, u22SetFn B = 0) ∧
    (u22Matroid.IsIndep {0} ∧ u22SetFn {0} = 1) ∧
    multilinearExt u22SetFn (setIndVec (Finset.univ : Finset (Fin 2))) = 0 := by
  refine ⟨fun B hB => ?_, ⟨⟨Finset.univ, Finset.mem_singleton_self _, Finset.subset_univ _⟩, ?_⟩, ?_⟩
  · dsimp [u22Matroid] at hB
    rw [Finset.mem_singleton] at hB; subst hB
    simp [u22SetFn, u22SetFnQ]
  · simp [u22SetFn, u22SetFnQ]
  · rw [multilinearExt_setIndVec]
    simp [u22SetFn, u22SetFnQ]

/-- Exact multilinear evaluation of `u22SetFn` at `(p, p)` equals `2 * p * (1 - p)`. -/
theorem u22_multilinear_diag (p : ℝ) :
    multilinearExt u22SetFn (fun _ => p) = 2 * p * (1 - p) := by
  unfold multilinearExt prodWeight
  have heq : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext S; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact finset_fin2_cases S
  rw [heq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [u22SetFn, u22SetFnQ,
    show (Finset.univ : Finset (Fin 2)) \ ∅ = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide,
    show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide,
    show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
  norm_num; ring

/-- **Standard vs. Measured Continuous Greedy Separation (`u22_standard_cg_zero_vs_measured_half`):**
On `U_{2,2}`:
1. Standard continuous greedy constrained to bases picks `I_t = {0, 1}` and ends at `(1, 1)`
   with value `0 << 1/e`;
2. Measured continuous greedy over the down-closed polytope `P(U_{2,2})` sees vanishing partials
   at `x = (1/2, 1/2)` (`partialF u22SetFn (1/2) = 0`), stops via `I_t = ∅`, and achieves
   `F(1/2, 1/2) = 1/2 ≥ 1/e`. -/
theorem u22_standard_cg_zero_vs_measured_half :
    multilinearExt u22SetFn (fun _ => 1) = 0 ∧
    (∀ i : Fin 2, partialF u22SetFn (fun _ => 1 / 2) i = 0) ∧
    multilinearExt u22SetFn (fun _ => 1 / 2) = 1 / 2 ∧
    (0 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) ≤ 1 / 2 := by
  refine ⟨?_, fun i => ?_, ?_, Real.exp_pos (-1), ?_⟩
  · rw [u22_multilinear_diag]; ring
  · unfold partialF
    fin_cases i <;> dsimp
    · have hpow : ((Finset.univ : Finset (Fin 2)).erase 0).powerset = {∅, {1}} := by decide
      rw [hpow, Finset.sum_pair (by decide)]
      have hsd1 : (Finset.univ.erase (0 : Fin 2)) \ ∅ = {1} := by decide
      have hsd2 : (Finset.univ.erase (0 : Fin 2)) \ {1} = ∅ := by decide
      rw [hsd1, hsd2]
      simp [u22SetFn, u22SetFnQ]
      norm_num
    · have hpow : ((Finset.univ : Finset (Fin 2)).erase 1).powerset = {∅, {0}} := by decide
      rw [hpow, Finset.sum_pair (by decide)]
      have hsd1 : (Finset.univ.erase (1 : Fin 2)) \ ∅ = {0} := by decide
      have hsd2 : (Finset.univ.erase (1 : Fin 2)) \ {0} = ∅ := by decide
      rw [hsd1, hsd2]
      simp [u22SetFn, u22SetFnQ]
      norm_num
  · rw [u22_multilinear_diag]; norm_num
  · have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith

/-- Rational negative-valued submodular counterexample `f_neg`: `∅ ↦ 0, {0} ↦ 1, {1} ↦ 1, {0,1} ↦ -6`. -/
def u22NegFnQ (S : Finset (Fin 2)) : ℚ :=
  if S.card = 1 then 1 else if S.card = 2 then -6 else 0

/-- Real lift of `u22NegFnQ`. -/
def u22NegFn (S : Finset (Fin 2)) : ℝ :=
  (u22NegFnQ S : ℝ)

-- Bitmask `Bool × Bool` representation of `u22NegFnQ` over `ℤ` for fast kernel `decide`.
private def u22NegMaskVal (a : Bool × Bool) : ℤ :=
  if a.1 && a.2 then -6 else if a.1 || a.2 then 1 else 0

private lemma u22NegFnQ_eq_mask (S : Finset (Fin 2)) :
    u22NegFnQ S = (u22NegMaskVal (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S)) : ℚ) := by
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;>
    simp [u22NegFnQ, u22NegMaskVal]

/-- Choice-free `decide` verification that `u22NegFnQ` is submodular yet negative at `{0, 1}`. -/
theorem u22NegFnQ_submod_and_neg_decide :
    (∀ S T : Finset (Fin 2), u22NegFnQ (S ∪ T) + u22NegFnQ (S ∩ T) ≤
      u22NegFnQ S + u22NegFnQ T) ∧
    u22NegFnQ {0, 1} = -6 := by
  have h_mask :
      (∀ a b : Bool × Bool,
        u22NegMaskVal (a.1 || b.1, a.2 || b.2) + u22NegMaskVal (a.1 && b.1, a.2 && b.2) ≤
          u22NegMaskVal a + u22NegMaskVal b) ∧
      u22NegMaskVal (true, true) = -6 := by
    decide
  refine ⟨fun S T => ?_, ?_⟩
  · rw [u22NegFnQ_eq_mask, u22NegFnQ_eq_mask, u22NegFnQ_eq_mask, u22NegFnQ_eq_mask]
    have hm := h_mask.1 (decide ((0 : Fin 2) ∈ S), decide ((1 : Fin 2) ∈ S))
      (decide ((0 : Fin 2) ∈ T), decide ((1 : Fin 2) ∈ T))
    simp only [Finset.mem_union, Finset.mem_inter, Bool.decide_or, Bool.decide_and]
    exact_mod_cast hm
  · rw [u22NegFnQ_eq_mask]; simp; exact_mod_cast h_mask.2

/-- **`f ≥ 0` Guard (`neg_f_breaks_one_div_exp_witness`):**
Dropping `f ≥ 0` breaks the `1/e` guarantee: `u22NegFn` is submodular (`IsSubmodFn`), has
`u22NegFn {0} = 1`, yet `multilinearExt u22NegFn (fun _ => 1/2) = -1 < exp(-1) * u22NegFn {0}`. -/
theorem neg_f_breaks_one_div_exp_witness :
    IsSubmodFn u22NegFn ∧
    ¬ IsNonnegFn u22NegFn ∧
    u22NegFn {0} = 1 ∧
    multilinearExt u22NegFn (fun _ => 1 / 2) = -1 ∧
    multilinearExt u22NegFn (fun _ => 1 / 2) < Real.exp (-1) * u22NegFn {0} := by
  have hsub : IsSubmodFn u22NegFn := fun S T => by
    have h := u22NegFnQ_submod_and_neg_decide.1 S T
    dsimp [u22NegFn]
    exact_mod_cast h
  have hneg : ¬ IsNonnegFn u22NegFn := by
    intro h
    have h01 := h {0, 1}
    have hq := u22NegFnQ_submod_and_neg_decide.2
    have hv : u22NegFn {0, 1} = -6 := by
      dsimp [u22NegFn]; exact_mod_cast hq
    linarith
  have hv0 : u22NegFn {0} = 1 := by simp [u22NegFn, u22NegFnQ]
  have hF : multilinearExt u22NegFn (fun _ => 1 / 2) = -1 := by
    unfold multilinearExt prodWeight
    have heq : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
      ext S; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      exact finset_fin2_cases S
    rw [heq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [u22NegFn, u22NegFnQ,
      show (Finset.univ : Finset (Fin 2)) \ ∅ = {0, 1} by decide,
      show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide,
      show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide,
      show (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ by decide,
      show ({0, 1} : Finset (Fin 2)).card = 2 by decide]
    norm_num
  refine ⟨hsub, hneg, hv0, hF, ?_⟩
  have hpos := Real.exp_pos (-1)
  rw [hv0, hF]
  linarith

end Counterexamples

/-! ## Section 4: Lee–Sviridenko–Vondrák `'10` `k`-Matroid Intersection Local Search -/

section LeeSviridenkoVondrak10

/-- Common independence predicate across `k` finite matroids `M : Fin k → FinMatroid n`. -/
def IsCommonIndep {n k : ℕ} (M : Fin k → FinMatroid n) (S : Finset (Fin n)) : Prop :=
  ∀ m : Fin k, (M m).IsIndep S

-- Telescoping submodular upper bound `f(S ∪ A) - f(S) ≤ ∑_{e ∈ A \ S} (f(insert e S) - f S)`.
private lemma submod_union_sub_le_sum_insert {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsSubmodFn f) (S A : Finset (Fin n)) :
    f (S ∪ A) - f S ≤ ∑ e ∈ A \ S, (f (insert e S) - f S) := by
  have hsplit : S ∪ A = S ∪ (A \ S) := by ext x; simp [mem_union, mem_sdiff]
  rw [hsplit]
  have hdisj : Disjoint S (A \ S) := disjoint_sdiff_self_right
  generalize A \ S = D at hdisj ⊢
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
      have haS : a ∉ S := fun h => Finset.disjoint_left.mp hdisj h (mem_insert_self a D)
      have hdisjD : Disjoint S D := Finset.disjoint_of_subset_right (Finset.subset_insert a D) hdisj
      have haSD : a ∉ S ∪ D := by simp [haS, ha]
      have hdim := submod_diminishing_returns hf Finset.subset_union_left haSD
      have hu : S ∪ insert a D = insert a (S ∪ D) := by ext x; simp [mem_union, mem_insert]
      rw [hu, Finset.sum_insert ha]
      linarith [ih hdisjD]

-- Telescoping submodular lower bound `∑_{u ∈ D} (f S - f (S.erase u)) ≤ f S - f (S \ D)` for `D ⊆ S`.
private lemma sum_erase_le_sub_sdiff {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsSubmodFn f) (S D : Finset (Fin n)) (hDS : D ⊆ S) :
    ∑ u ∈ D, (f S - f (S.erase u)) ≤ f S - f (S \ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
      have haS : a ∈ S := hDS (mem_insert_self a D)
      have hD_sub : D ⊆ S := Finset.Subset.trans (Finset.subset_insert a D) hDS
      have hsub : S \ insert a D ⊆ S.erase a := by
        intro x hx
        rw [mem_sdiff, mem_insert] at hx
        exact mem_erase.mpr ⟨fun h => hx.2 (Or.inl h), hx.1⟩
      have ha_nmem : a ∉ S.erase a := Finset.notMem_erase a S
      have hdim := submod_diminishing_returns hf hsub ha_nmem
      have hins1 : insert a (S \ insert a D) = S \ D := by
        ext x; simp only [mem_insert, mem_sdiff]
        constructor
        · rintro (rfl | ⟨hxS, hxn⟩); exact ⟨haS, ha⟩; exact ⟨hxS, fun h => hxn (Or.inr h)⟩
        · rintro ⟨hxS, hxD⟩; by_cases hxa : x = a; exact Or.inl hxa; exact Or.inr ⟨hxS, by simp [hxa, hxD]⟩
      have hins2 : insert a (S.erase a) = S := Finset.insert_erase haS
      rw [hins1, hins2] at hdim
      rw [Finset.sum_insert ha]
      linarith [ih hD_sub]

/-- **Single-Matroid Swap Inequality (`single_matroid_swap_local_opt_ineq`):**
If `S` is locally optimal against single-element deletions `S \ {u}` and a single-matroid
exchange matching `π` mapping `OPT \ S` injectively into `S \ OPT` with
`f (insert e (S.erase (π e))) ≤ f S`, then `f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S`. -/
theorem single_matroid_swap_local_opt_ineq {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    (S OPT : Finset (Fin n)) (π : Fin n → Fin n)
    (hπ_mem : ∀ e ∈ OPT \ S, π e ∈ S \ OPT)
    (hπ_inj : Set.InjOn π (OPT \ S))
    (hloc : ∀ e ∈ OPT \ S, f (insert e (S.erase (π e))) ≤ f S)
    (hdel : ∀ u ∈ S \ OPT, f (S.erase u) ≤ f S) :
    f (S ∪ OPT) + f (S ∩ OPT) ≤ 2 * f S := by
  have h1 := submod_union_sub_le_sum_insert hf S OPT
  have hstep : ∀ e ∈ OPT \ S, f (insert e S) - f S ≤ f S - f (S.erase (π e)) := by
    intro e he
    have heS : e ∉ S := (mem_sdiff.mp he).2
    have hsub : S.erase (π e) ⊆ S := Finset.erase_subset _ _
    have hdim := submod_diminishing_returns hf hsub heS
    have hloc_e := hloc e he
    linarith
  have hsum_step : ∑ e ∈ OPT \ S, (f (insert e S) - f S) ≤
      ∑ e ∈ OPT \ S, (f S - f (S.erase (π e))) :=
    Finset.sum_le_sum hstep
  have hsum_img : ∑ e ∈ OPT \ S, (f S - f (S.erase (π e))) =
      ∑ u ∈ (OPT \ S).image π, (f S - f (S.erase u)) := by
    symm; exact Finset.sum_image (fun a ha b hb hab => hπ_inj (by simpa using ha) (by simpa using hb) hab)
  have himg_sub : (OPT \ S).image π ⊆ S \ OPT := by
    intro u hu
    rcases mem_image.mp hu with ⟨e, he, rfl⟩
    exact hπ_mem e he
  have hsum_sdiff : ∑ u ∈ (OPT \ S).image π, (f S - f (S.erase u)) ≤
      ∑ u ∈ S \ OPT, (f S - f (S.erase u)) :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun u hu _ => sub_nonneg.mpr (hdel u hu)
  have h2 := sum_erase_le_sub_sdiff hf S (S \ OPT) Finset.sdiff_subset
  have hsdiff_eq : S \ (S \ OPT) = S ∩ OPT := by
    ext x; simp [mem_sdiff, mem_inter]
  rw [hsdiff_eq] at h2
  linarith

/-- **LSV '10 Monotone `k`-Matroid Intersection Local Search (`lsv10_monotone_k_matroid_approx`):**
For monotone `f` (`f ∅ ≥ 0`) over `k ≥ 1` matroids, any `(L)`-exchange local optimum `S`
satisfying `(k - 1 + ε) * (f S - f (S ∩ OPT)) ≥ f (S ∪ OPT) - f S` satisfies
`f OPT ≤ (k + ε) * f S` (`1 / (k + ε)` approximation). -/
theorem lsv10_monotone_k_matroid_approx {n k : ℕ} {f : Finset (Fin n) → ℝ}
    (hf_mono : IsMonotoneFn f) (hf0 : 0 ≤ f ∅) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {M : Fin k → FinMatroid n} {S OPT : Finset (Fin n)}
    (_hS : IsCommonIndep M S) (_hOPT : IsCommonIndep M OPT)
    (hexch : f (S ∪ OPT) - f S ≤ ((k : ℝ) - 1 + ε) * (f S - f (S ∩ OPT))) :
    f OPT ≤ ((k : ℝ) + ε) * f S := by
  have hO_le : f OPT ≤ f (S ∪ OPT) := hf_mono Finset.subset_union_right
  have hI_nn : 0 ≤ f (S ∩ OPT) := le_trans hf0 (hf_mono (Finset.empty_subset _))
  have hk_ge : 0 ≤ (k : ℝ) - 1 + ε := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hmul : ((k : ℝ) - 1 + ε) * (f S - f (S ∩ OPT)) ≤ ((k : ℝ) - 1 + ε) * f S := by
    refine mul_le_mul_of_nonneg_left ?_ hk_ge
    linarith
  linarith

/-- **LSV '10 Disjoint-Union Submodular Lower Bound (`lsv10_disjoint_union_submod_lb`):**
For any `k + 1` pairwise disjoint sets `S_0, ..., S_k` and any nonnegative submodular `f ≥ 0`,
`k * f OPT ≤ ∑ j : Fin (k + 1), f (S j ∪ OPT)`. -/
theorem lsv10_disjoint_union_submod_lb {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmod f)
    (k : ℕ) (S : Fin (k + 1) → Finset (Fin n))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) (OPT : Finset (Fin n)) :
    (k : ℝ) * f OPT ≤ ∑ j : Fin (k + 1), f (S j ∪ OPT) := by
  have haux : ∀ (T : Finset (Fin (k + 1))) (hT : T.Nonempty),
      ((T.card - 1 : ℕ) : ℝ) * f OPT + f ((T.biUnion S) ∪ OPT) ≤
        ∑ j ∈ T, f (S j ∪ OPT) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact absurd hT Finset.not_nonempty_empty
    | @insert a T ha ih =>
        by_cases hTe : T.Nonempty
        · have ih' := ih hTe
          have hdisj_a : Disjoint (S a) (T.biUnion S) := by
            rw [Finset.disjoint_biUnion_right]
            exact fun j hj => hdisj (fun h => ha (h ▸ hj))
          have hsub := hf.2 (S a ∪ OPT) ((T.biUnion S) ∪ OPT)
          have hu : (S a ∪ OPT) ∪ ((T.biUnion S) ∪ OPT) =
              ((insert a T).biUnion S) ∪ OPT := by
            ext x; simp only [mem_union, mem_biUnion, mem_insert]; constructor
            · rintro ((hx | hx) | ⟨b, hb, hx⟩ | hx)
              · exact Or.inl ⟨a, Or.inl rfl, hx⟩
              · exact Or.inr hx
              · exact Or.inl ⟨b, Or.inr hb, hx⟩
              · exact Or.inr hx
            · rintro (⟨b, rfl | hb, hx⟩ | hx)
              · exact Or.inl (Or.inl hx)
              · exact Or.inr (Or.inl ⟨b, hb, hx⟩)
              · exact Or.inl (Or.inr hx)
          have hi : (S a ∪ OPT) ∩ ((T.biUnion S) ∪ OPT) = OPT := by
            ext x; simp only [mem_inter, mem_union]; constructor
            · rintro ⟨hx1 | hx1, hx2 | hx2⟩
              · exact absurd hx2 (Finset.disjoint_left.mp hdisj_a hx1)
              · exact hx2
              · exact hx1
              · exact hx1
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          rw [hu, hi] at hsub
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTe
          have hcast : ((T.card + 1 - 1 : ℕ) : ℝ) = ((T.card - 1 : ℕ) : ℝ) + 1 := by
            have omega_cast_eq : ((T.card + 1 - 1 : ℕ) : ℝ) = ((T.card - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.add_sub_cancel, Nat.cast_sub hcard_pos, Nat.cast_one]
              ring
            exact omega_cast_eq
          rw [hcast]
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hTe
          subst hTe
          simp
  have hfull := haux Finset.univ Finset.univ_nonempty
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card - 1 = k := by simp
  rw [hcard] at hfull
  have hnn : 0 ≤ f ((Finset.univ.biUnion S) ∪ OPT) := hf.1 _
  linarith

-- Helper: subadditivity `f (⋃ i ∈ T, A i) ≤ ∑ i ∈ T, f (A i)` for nonempty `T` and `f ≥ 0`.
private lemma submod_biUnion_le_sum {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmod f)
    (T : Finset ℕ) (hT : T.Nonempty) (A : ℕ → Finset (Fin n)) :
    f (T.biUnion A) ≤ ∑ i ∈ T, f (A i) := by
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a T ha ih =>
      by_cases hTe : T.Nonempty
      · have hsub := hf.2 (A a) (T.biUnion A)
        have hnn := hf.1 (A a ∩ T.biUnion A)
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        linarith [ih hTe]
      · rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        simp

-- Helper: bounding `f(S_j ∪ OPT) - f(S_j ∪ O_j)` by `∑_{i < j} f(S_i ∩ O_i)`.
private lemma lsv10_shift_bound {n k : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsNonnegSubmod f)
    (S : Fin (k + 1) → Finset (Fin n))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (OPT : Finset (Fin n)) (j : Fin (k + 1)) :
    let O : ℕ → Finset (Fin n) := fun m =>
      OPT \ ((Finset.range m).biUnion fun i => if h : i < k + 1 then S ⟨i, h⟩ else ∅)
    f (S j ∪ OPT) ≤
      f (S j ∪ O j.1) +
        ∑ i ∈ Finset.range j.1,
          f ((if h : i < k + 1 then S ⟨i, h⟩ else ∅) ∩ O i) := by
  intro O
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · dsimp [O]; simp [hj0]
  · let pref := (Finset.range j.1).biUnion fun i => if h : i < k + 1 then S ⟨i, h⟩ else ∅
    have hS_disj : Disjoint (S j) pref := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      have hij : i < j.1 := Finset.mem_range.mp hi
      have hik : i < k + 1 := Nat.lt_trans hij j.2
      simp only [hik, ↓reduceDIte]
      exact hdisj (fun h => Nat.ne_of_lt hij (congrArg Fin.val h).symm)
    have hsub := hf.2 (S j ∪ O j.1) (OPT ∩ pref)
    have hu : (S j ∪ O j.1) ∪ (OPT ∩ pref) = S j ∪ OPT := by
      ext x; dsimp [O]; simp only [mem_union, mem_inter, mem_sdiff]; constructor
      · rintro ((hx | ⟨hxO, _⟩) | ⟨hxO, _⟩); exact Or.inl hx; exact Or.inr hxO; exact Or.inr hxO
      · rintro (hx | hxO)
        · exact Or.inl (Or.inl hx)
        · by_cases hxp : x ∈ pref
          · exact Or.inr ⟨hxO, hxp⟩
          · exact Or.inl (Or.inr ⟨hxO, hxp⟩)
    have hi : (S j ∪ O j.1) ∩ (OPT ∩ pref) = ∅ := by
      ext x; dsimp [O]; simp only [mem_inter, mem_union, mem_sdiff, notMem_empty, iff_false, not_and]
      rintro (hxS | ⟨_, hxnp⟩) _ hxp
      · exact Finset.disjoint_left.mp hS_disj hxS hxp
      · exact hxnp hxp
    rw [hu, hi] at hsub
    have hf0 : 0 ≤ f ∅ := hf.1 ∅
    have hcov : OPT ∩ pref ⊆ (Finset.range j.1).biUnion
        (fun i => (if h : i < k + 1 then S ⟨i, h⟩ else ∅) ∩ O i) := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxO, hxp⟩
      have hex : ∃ i ∈ Finset.range j.1, x ∈ if h : i < k + 1 then S ⟨i, h⟩ else ∅ := by
        simpa [pref] using hxp
      classical
      let P : ℕ → Prop := fun i => i < j.1 ∧ ∃ h : i < k + 1, x ∈ S ⟨i, h⟩
      have hP : ∃ i, P i := by
        obtain ⟨i, hi_r, hi_m⟩ := hex
        have hij := Finset.mem_range.mp hi_r
        have hik := Nat.lt_trans hij j.2
        simp only [hik, ↓reduceDIte] at hi_m
        exact ⟨i, hij, hik, hi_m⟩
      let i₀ := Nat.find hP
      have hi₀ := Nat.find_spec hP
      refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_range.mpr hi₀.1, mem_inter.mpr ⟨?_, ?_⟩⟩
      · obtain ⟨hik, hmem⟩ := hi₀.2
        rw [dite_eq_left_of_eq_true (eq_true hik)]
        exact hmem
      · refine mem_sdiff.mpr ⟨hxO, ?_⟩
        intro hmem_pref
        rcases Finset.mem_biUnion.mp hmem_pref with ⟨m, hm_r, hm_m⟩
        have hmi₀ : m < i₀ := Finset.mem_range.mp hm_r
        have hmk : m < k + 1 := Nat.lt_trans (Nat.lt_trans hmi₀ hi₀.1) j.2
        simp only [hmk, ↓reduceDIte] at hm_m
        exact Nat.find_min hP hmi₀ ⟨Nat.lt_trans hmi₀ hi₀.1, hmk, hm_m⟩
    have hcov_eq : OPT ∩ pref = (Finset.range j.1).biUnion
        (fun i => (if h : i < k + 1 then S ⟨i, h⟩ else ∅) ∩ O i) := by
      refine Finset.Subset.antisymm hcov ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi_r, hx_i⟩
      rcases mem_inter.mp hx_i with ⟨hxS, hxO⟩
      refine mem_inter.mpr ⟨(mem_sdiff.mp hxO).1, Finset.mem_biUnion.mpr ⟨i, hi_r, hxS⟩⟩
    have hle_sum := submod_biUnion_le_sum hf (Finset.range j.1)
      (Finset.nonempty_range_iff.mpr hj_pos.ne')
      (fun i => (if h : i < k + 1 then S ⟨i, h⟩ else ∅) ∩ O i)
    rw [← hcov_eq] at hle_sum
    linarith

/-- **LSV '10 Non-Monotone `k`-Matroid Intersection `1 / (k + 2 + 1/k + ε)` Local Search
(`lsv10_nonmonotone_k_matroid_approx`):**
Given `k ≥ 1`, `ε ≥ 0`, a nonnegative submodular function `f ≥ 0`, and `k + 1` pairwise disjoint
common independent sets `S_0, ..., S_k` (each locally optimal in `N \ ⋃_{i < j} S_i` against
`O_j := OPT \ ⋃_{i < j} S_i`, satisfying `((k + 1) + ε') * f(S_j) ≥ f(S_j ∪ O_j) + k * f(S_j ∩ O_j)`
with `ε' = (k / (k + 1)) * ε`), at least one `S_j` satisfies
`f(OPT) ≤ (k + 2 + 1/k + ε) * f(S_j)`. -/
theorem lsv10_nonmonotone_k_matroid_approx {n k : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsNonnegSubmod f) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {M : Fin k → FinMatroid n} (S : Fin (k + 1) → Finset (Fin n))
    (_hS : ∀ j : Fin (k + 1), IsCommonIndep M (S j))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (OPT : Finset (Fin n)) (_hOPT : IsCommonIndep M OPT)
    (hloc : ∀ j : Fin (k + 1),
      let O_j : Finset (Fin n) :=
        OPT \ ((Finset.range j.1).biUnion fun i => if h : i < k + 1 then S ⟨i, h⟩ else ∅)
      f (S j ∪ O_j) + (k : ℝ) * f (S j ∩ O_j) ≤
        ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j)) :
    ∃ j : Fin (k + 1),
      f OPT ≤ ((k : ℝ) + 2 + 1 / (k : ℝ) + ε) * f (S j) := by
  let O : ℕ → Finset (Fin n) := fun m =>
    OPT \ ((Finset.range m).biUnion fun i => if h : i < k + 1 then S ⟨i, h⟩ else ∅)
  let c : ℕ → ℝ := fun i => f ((if h : i < k + 1 then S ⟨i, h⟩ else ∅) ∩ O i)
  have hc_nn : ∀ i, 0 ≤ c i := fun i => hf.1 _
  have hshift_all : ∀ j : Fin (k + 1),
      f (S j ∪ OPT) + (k : ℝ) * c j.1 ≤
        ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j) +
          ∑ i ∈ Finset.range j.1, c i := by
    intro j
    have hs := lsv10_shift_bound hf S hdisj OPT j
    have hl := hloc j
    have hcj : c j.1 = f (S j ∩ O j.1) := by
      dsimp [c, O]; split_ifs with h_ok; rfl; exact absurd j.2 h_ok
    rw [hcj]
    linarith
  have hsum_all : ∑ j : Fin (k + 1), (f (S j ∪ OPT) + (k : ℝ) * c j.1) ≤
      ∑ j : Fin (k + 1),
        (((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j) +
          ∑ i ∈ Finset.range j.1, c i) :=
    Finset.sum_le_sum fun j _ => hshift_all j
  have htri : ∑ j : Fin (k + 1), ∑ i ∈ Finset.range j.1, c i ≤
      ∑ i : Fin (k + 1), (k : ℝ) * c i.1 := by
    have hsplit : ∀ j : Fin (k + 1),
        ∑ i ∈ Finset.range j.1, c i =
          ∑ i : Fin (k + 1), if i.1 < j.1 then c i.1 else 0 := by
      intro j
      have hfin : ∑ i : Fin (k + 1), (if i.1 < j.1 then c i.1 else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i.1 < j.1), c i.1 :=
        (Finset.sum_filter _ _).symm
      rw [hfin]
      symm
      refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range]; exact (mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨m, Nat.lt_trans hm' j.2⟩, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩
      · intro i _; rfl
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard_le : (Finset.univ.filter (fun j : Fin (k + 1) => i.1 < j.1)).card ≤ k := by
      have hsub : Finset.univ.filter (fun j : Fin (k + 1) => i.1 < j.1) ⊆
          Finset.univ.erase ⟨i.1, i.2⟩ := by
        intro j hj
        rw [mem_filter] at hj
        exact mem_erase.mpr ⟨fun h => Nat.ne_of_lt hj.2 (congrArg Fin.val h).symm, mem_univ _⟩
      have hc := Finset.card_le_card hsub
      simpa using hc
    have hsum_ite : (∑ j : Fin (k + 1), if i.1 < j.1 then c i.1 else 0) =
        ((Finset.univ.filter (fun j : Fin (k + 1) => i.1 < j.1)).card : ℝ) * c i.1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ite]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hc_nn i.1)
  have hdisj_lb := lsv10_disjoint_union_submod_lb hf k S hdisj OPT
  simp only [Finset.sum_add_distrib] at hsum_all
  have hcomb : (k : ℝ) * f OPT ≤
      ∑ j : Fin (k + 1), ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j) := by
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => f (S j)) Finset.univ_nonempty
  have hj₀' : ∀ j : Fin (k + 1), f (S j) ≤ f (S j₀) := fun j => hj₀ j (Finset.mem_univ j)
  have hcoeff_nn : 0 ≤ (k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε := by positivity
  have hsum_le_max : ∑ j : Fin (k + 1),
      ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j) ≤
      ((k : ℝ) + 1) * (((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j₀)) := by
    calc ∑ j : Fin (k + 1), ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j)
        ≤ ∑ _j : Fin (k + 1), ((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j₀) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj₀' j) hcoeff_nn
      _ = ((k : ℝ) + 1) * (((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j₀)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hfin : (k : ℝ) * f OPT ≤
      (k : ℝ) * (((k : ℝ) + 2 + 1 / (k : ℝ) + ε) * f (S j₀)) := by
    have halg : ((k : ℝ) + 1) * (((k : ℝ) + 1 + ((k : ℝ) / ((k : ℝ) + 1)) * ε) * f (S j₀)) =
        (k : ℝ) * (((k : ℝ) + 2 + 1 / (k : ℝ) + ε) * f (S j₀)) := by
      field_simp; ring
    linarith
  exact ⟨j₀, le_of_mul_le_mul_left hfin hk_pos⟩

/-- **Strict Separation Between Monotone and Non-Monotone `k`-Matroid Local Search
(`lsv10_monotone_vs_nonmonotone_gap`):**
For every `k ≥ 1` and `ε ≥ 0`, the non-monotone ratio `1 / (k + 2 + 1/k + ε)` is strictly
smaller than the monotone ratio `1 / (k + ε)`. -/
theorem lsv10_monotone_vs_nonmonotone_gap {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε) :
    1 / ((k : ℝ) + 2 + 1 / (k : ℝ) + ε) < 1 / ((k : ℝ) + ε) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden1 : 0 < (k : ℝ) + ε := by linarith
  have hgap : (k : ℝ) + ε < (k : ℝ) + 2 + 1 / (k : ℝ) + ε := by
    have hinv : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
    linarith
  exact one_div_lt_one_div_of_lt hden1 hgap

end LeeSviridenkoVondrak10

end PNP.MeasuredContinuousGreedyMatroidCore

