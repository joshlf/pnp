/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore
import PNP.DressWenzel92ValuatedMatroidCore

/-!
# Randomized Swap Rounding Over Matroid Base Polytopes & Chernoff Bounds (`CVZ '10`)

This module formalizes Chekuri–Vondrák–Zenklusen (`CVZ '10`, *FOCS 2010*,
`doi:10.1109/FOCS.2010.60`) randomized basis-exchange swap rounding over matroid base polytopes
together with submodular and linear Chernoff concentration bounds for joint matroid and knapsack
constraints:

1. **Quadratic Convexity Along Basis-Exchange Directions (`Section 1`):**
   - Proves that for any submodular `f` (monotone or non-monotone), the multilinear extension
     `F(x)` is convex along every scaled basis-exchange direction `δ (e_i - e_j)` (`i ≠ j`):
     `F(x) ≤ p · F(x + δ(1 - p)(e_i - e_j)) + (1 - p) · F(x - δ p(e_i - e_j))`
     (`multilinearExt_swap_convex_scaled`).
   - Proves the dual MGF concavity inequality along `δ (e_i - e_j)` for product exponentials
     `∏_k (1 - y_k + y_k c_k)` whenever `∀ k, 1 ≤ c_k` or `∀ k, 0 ≤ c_k ≤ 1`
     (`prodLinearMGF_swap_concave_scaled`).
2. **Randomized Swap Rounding Over Matroid Base Polytopes (`Section 2`):**
   - Formalizes `BasisDist M` (finite probability distributions over `M.bases`) and iterative
     symmetric-exchange swap rounding `mergeFirstTwo` / `swapRoundBases` using Brualdi's
     unconditional symmetric basis-exchange theorem (`finMatroid_symm_exchange`).
   - Proves exact marginal preservation (`swapRoundBases_vec_eq`), base-polytope support
     (`BasisDist.bases_mem`), **`𝔼[f(R)] ≥ F(x)`** (`cvz10_swap_rounding_submod_expectation`),
     and negative-cylinder MGF dominance (`cvz10_swap_rounding_mgf_le`).
3. **Concrete `U_{2,4}` Witness (`Section 3`):**
   - Constructs `u24Matroid` (`U_{2,4}` on `Fin 4`), the coverage objective `u24CovFn`
     (`1` iff `0 ∈ S ∨ 1 ∈ S`), and an explicit distribution `u24SwapDist` over bases with
     marginals `x = (1/2, 1/2, 1/2, 1/2)`, proving `F(0.5) = 3/4 ≤ 7/8 = 𝔼[f(R)]`
     (`u24_swap_rounding_witness`). The derivation of `u24SwapDist` as a swap-rounding outcome
     is a hand computation recorded in a comment; it is not checked against `swapRoundBases`.
4. **Chernoff Bounds for Joint Matroid + Knapsack Constraints (`Section 4`):**
   - Proves upper-tail (`cvz10_linear_chernoff_upper`: `exp(-δ^2 μ / (2 + δ))` and
     `exp(-δ^2 μ / 3)`) and lower-tail (`cvz10_linear_chernoff_lower`: `exp(-δ^2 μ / 2)`) linear
     concentration bounds for swap-rounded bases from MGF dominance.
   - Proves the submodular lower-tail bound `cvz10_submodular_chernoff_lower` from a
     moment-generating-function bound that is a hypothesis of the theorem, and the joint
     matroid + `m` knapsack union-bound guarantee (`cvz10_joint_matroid_knapsack_chernoff`).

## References & Prior Art

- Chandra Chekuri, Jan Vondrák, and Rico Zenklusen (`CVZ '10`), *"Dependent Randomized Rounding
  via Exchange Properties of Combinatorial Structures"*, *FOCS 2010*, pp. 575–584,
  `doi:10.1109/FOCS.2010.60`.
- Builds alongside `https://github.com/cslib-community/cslib-frontier` (`ContinuousGreedy.lean`,
  `PipageRounding.lean`, `KnapsackGreedy.lean`) and `https://github.com/google-deepmind/formal-papers`
  (`ContinuousGreedy.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomizedSwapRoundingChernoffCore

open scoped BigOperators
open Finset
open PNP.BrandenHuhLorentzianCore (FinMatroid IsHomogSupport IsMConvexSupport)
open PNP.DressWenzel92ValuatedMatroidCore (finMatroid_symm_exchange)

/-! ## Section 1: Multilinear Extension, Swap-Direction Convexity, & MGF Concavity -/

section SwapConvexity

/-- Submodularity predicate `f (S ∪ T) + f (S ∩ T) ≤ f S + f T`. -/
def IsSubmodFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- Binary product weight `∏_{i ∈ S} x_i ∏_{i ∉ S} (1 - x_i)`. -/
def prodWeight {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, x i) * ∏ i ∈ Finset.univ \ S, (1 - x i)

/-- Multilinear extension `F(x) = ∑_{S ⊆ [n]} f(S) · prodWeight x S`. -/
def multilinearExt {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), f S * prodWeight x S

/-- Indicator vector `1_A : Fin n → ℝ`. -/
def setIndVec {n : ℕ} (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ A then 1 else 0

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

/-- `multilinearExt f (setIndVec A) = f A`. -/
@[simp] theorem multilinearExt_setIndVec {n : ℕ} (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    multilinearExt f (setIndVec A) = f A := by
  unfold multilinearExt
  simp [prodWeight_setIndVec]

/-- Swap direction `e_i - e_j` on `Fin n`. -/
def swapDir {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  fun k => (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)

-- Helper: quadratic expansion of `multilinearExt f (x + t • swapDir i j)` over `U = univ \ {i, j}`.
private lemma multilinearExt_pair_expand {n : ℕ} (f : Finset (Fin n) → ℝ)
    (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    let U : Finset (Fin n) := (Finset.univ.erase i).erase j
    let wU : Finset (Fin n) → ℝ := fun T =>
      (∏ k ∈ T, x k) * ∏ k ∈ U \ T, (1 - x k)
    ∀ t : ℝ,
      multilinearExt f (fun k => x k + t * swapDir i j k) =
        ∑ T ∈ U.powerset,
          (f T * (1 - x i - t) * (1 - x j + t) +
            f (insert i T) * (x i + t) * (1 - x j + t) +
            f (insert j T) * (1 - x i - t) * (x j - t) +
            f (insert i (insert j T)) * (x i + t) * (x j - t)) * wU T := by
  intro U wU t
  let y : Fin n → ℝ := fun k => x k + t * swapDir i j k
  have hyi : y i = x i + t := by simp [y, swapDir, hij]
  have hyj : y j = x j - t := by simp [y, swapDir, hij.symm]; ring
  have hyU : ∀ k ∈ U, y k = x k := by
    intro k hk
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [y, swapDir, hki, hkj]
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      U.powerset ∪ (U.powerset.image (insert i)) ∪
        (U.powerset.image (insert j)) ∪ (U.powerset.image (fun T => insert i (insert j T))) := by
    ext S; simp only [mem_univ, mem_union, mem_powerset, mem_image, true_iff]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · right; refine ⟨(S.erase i).erase j, ?_, ?_⟩
      · intro k hk; exact mem_erase.mpr ⟨(mem_erase.mp hk).1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hk).2).1, mem_univ k⟩⟩
      · ext k; simp only [mem_insert, mem_erase]; by_cases hki : k = i
        · subst hki; simp [hi]
        · by_cases hkj : k = j
          · subst hkj; simp [hj]
          · simp [hki, hkj]
    · left; left; right; refine ⟨S.erase i, ?_, Finset.insert_erase hi⟩
      intro k hk
      have hki : k ≠ i := (mem_erase.mp hk).1
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hkS), mem_erase.mpr ⟨hki, mem_univ k⟩⟩
    · left; right; refine ⟨S.erase j, ?_, Finset.insert_erase hj⟩
      intro k hk
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      exact mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨fun h => hi (h ▸ hkS), mem_univ k⟩⟩
    · left; left; left; intro k hk
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hk), mem_erase.mpr ⟨fun h => hi (h ▸ hk), mem_univ k⟩⟩
  have hU_ni : ∀ T ∈ U.powerset, i ∉ T := fun T hT h =>
    (mem_erase.mp (mem_erase.mp (mem_powerset.mp hT h)).2).1 rfl
  have hU_nj : ∀ T ∈ U.powerset, j ∉ T := fun T hT h =>
    (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
  have hd12 : Disjoint U.powerset (U.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]; rintro S hS1 hS2
    rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
    exact hU_ni _ hS1 (mem_insert_self i T)
  have hd13 : Disjoint (U.powerset ∪ U.powerset.image (insert i)) (U.powerset.image (insert j)) := by
    rw [Finset.disjoint_left]; rintro S hS1 hS2
    rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
    rcases mem_union.mp hS1 with hS | hS
    · exact hU_nj _ hS (mem_insert_self j T)
    · rcases mem_image.mp hS with ⟨T', hT', heq⟩
      have hj_in : j ∈ insert i T' := heq ▸ mem_insert_self j T
      rcases mem_insert.mp hj_in with hji | hjT'
      · exact hij hji.symm
      · exact hU_nj T' hT' hjT'
  have hd14 : Disjoint (U.powerset ∪ U.powerset.image (insert i) ∪ U.powerset.image (insert j))
      (U.powerset.image (fun T => insert i (insert j T))) := by
    rw [Finset.disjoint_left]; rintro S hS1 hS2
    rcases mem_image.mp hS2 with ⟨T, _, rfl⟩
    rcases mem_union.mp hS1 with hS12 | hS3
    · rcases mem_union.mp hS12 with hS1' | hS2'
      · exact hU_ni _ hS1' (mem_insert_self i _)
      · rcases mem_image.mp hS2' with ⟨T', hT', heq⟩
        have hj_in : j ∈ insert i T' := heq ▸ mem_insert_of_mem (mem_insert_self j T)
        rcases mem_insert.mp hj_in with hji | hjT'
        · exact hij hji.symm
        · exact hU_nj T' hT' hjT'
    · rcases mem_image.mp hS3 with ⟨T', hT', heq⟩
      have hi_in : i ∈ insert j T' := heq ▸ mem_insert_self i _
      rcases mem_insert.mp hi_in with hij' | hiT'
      · exact hij hij'
      · exact hU_ni T' hT' hiT'
  unfold multilinearExt
  rw [hpart, Finset.sum_union hd14, Finset.sum_union hd13, Finset.sum_union hd12]
  have hinj_i : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, insert i T₁ = insert i T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq; ext k; by_cases hk : k = i
    · subst hk; simp [hU_ni T₁ hT₁, hU_ni T₂ hT₂]
    · simpa [mem_insert, hk] using Finset.ext_iff.mp heq k
  have hinj_j : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset, insert j T₁ = insert j T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq; ext k; by_cases hk : k = j
    · subst hk; simp [hU_nj T₁ hT₁, hU_nj T₂ hT₂]
    · simpa [mem_insert, hk] using Finset.ext_iff.mp heq k
  have hinj_ij : ∀ T₁ ∈ U.powerset, ∀ T₂ ∈ U.powerset,
      insert i (insert j T₁) = insert i (insert j T₂) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq; ext k; by_cases hki : k = i
    · subst hki; simp [hU_ni T₁ hT₁, hU_ni T₂ hT₂]
    · by_cases hkj : k = j
      · subst hkj; simp [hU_nj T₁ hT₁, hU_nj T₂ hT₂]
      · simpa [mem_insert, hki, hkj] using Finset.ext_iff.mp heq k
  rw [Finset.sum_image hinj_i, Finset.sum_image hinj_j, Finset.sum_image hinj_ij]
  have hi_nU : i ∉ U := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hj_nU : j ∉ U := fun h => (mem_erase.mp h).1 rfl
  have hwt0 : ∀ T ∈ U.powerset, prodWeight y T = (1 - x i - t) * (1 - x j + t) * wU T := by
    intro T hT
    unfold prodWeight
    have hsd : Finset.univ \ T = insert i (insert j (U \ T)) := by
      ext k; simp only [mem_sdiff, mem_univ, mem_insert, U, mem_erase, true_and]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; exact absurd hkj hij
      · subst hki; simp [hU_ni T hT]
      · subst hkj; simp [hU_nj T hT]
      · simp [hki, hkj]
    have hi_sd : i ∉ insert j (U \ T) := by
      simp [hij, show i ∉ U \ T from fun h => hi_nU (mem_sdiff.mp h).1]
    have hj_sd : j ∉ U \ T := fun h => hj_nU (mem_sdiff.mp h).1
    rw [hsd, Finset.prod_insert hi_sd, Finset.prod_insert hj_sd, hyi, hyj]
    have hT_sub : T ⊆ U := mem_powerset.mp hT
    have h1 : (∏ k ∈ T, y k) = ∏ k ∈ T, x k := Finset.prod_congr rfl fun k hk => hyU k (hT_sub hk)
    have h2 : (∏ k ∈ U \ T, (1 - y k)) = ∏ k ∈ U \ T, (1 - x k) :=
      Finset.prod_congr rfl fun k hk => by rw [hyU k (mem_sdiff.mp hk).1]
    dsimp [wU]; rw [h1, h2]; ring
  have hwti : ∀ T ∈ U.powerset,
      prodWeight y (insert i T) = (x i + t) * (1 - x j + t) * wU T := by
    intro T hT
    unfold prodWeight
    have hsd : Finset.univ \ insert i T = insert j (U \ T) := by
      ext k; simp only [mem_sdiff, mem_univ, mem_insert, U, mem_erase, true_and]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, hij, hij.symm, hU_nj T hT]
    have hj_sd : j ∉ U \ T := fun h => hj_nU (mem_sdiff.mp h).1
    rw [Finset.prod_insert (hU_ni T hT), hsd, Finset.prod_insert hj_sd, hyi, hyj]
    have hT_sub : T ⊆ U := mem_powerset.mp hT
    have h1 : (∏ k ∈ T, y k) = ∏ k ∈ T, x k := Finset.prod_congr rfl fun k hk => hyU k (hT_sub hk)
    have h2 : (∏ k ∈ U \ T, (1 - y k)) = ∏ k ∈ U \ T, (1 - x k) :=
      Finset.prod_congr rfl fun k hk => by rw [hyU k (mem_sdiff.mp hk).1]
    dsimp [wU]; rw [h1, h2]; ring
  have hwtj : ∀ T ∈ U.powerset,
      prodWeight y (insert j T) = (1 - x i - t) * (x j - t) * wU T := by
    intro T hT
    unfold prodWeight
    have hsd : Finset.univ \ insert j T = insert i (U \ T) := by
      ext k; simp only [mem_sdiff, mem_univ, mem_insert, U, mem_erase, true_and]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [hki, hkj, hij, hij.symm, hU_ni T hT]
    have hi_sd : i ∉ U \ T := fun h => hi_nU (mem_sdiff.mp h).1
    rw [Finset.prod_insert (hU_nj T hT), hsd, Finset.prod_insert hi_sd, hyi, hyj]
    have hT_sub : T ⊆ U := mem_powerset.mp hT
    have h1 : (∏ k ∈ T, y k) = ∏ k ∈ T, x k := Finset.prod_congr rfl fun k hk => hyU k (hT_sub hk)
    have h2 : (∏ k ∈ U \ T, (1 - y k)) = ∏ k ∈ U \ T, (1 - x k) :=
      Finset.prod_congr rfl fun k hk => by rw [hyU k (mem_sdiff.mp hk).1]
    dsimp [wU]; rw [h1, h2]; ring
  have hwtij : ∀ T ∈ U.powerset,
      prodWeight y (insert i (insert j T)) = (x i + t) * (x j - t) * wU T := by
    intro T hT
    unfold prodWeight
    have hi_ins : i ∉ insert j T := by simp [hij, hU_ni T hT]
    have hsd : Finset.univ \ insert i (insert j T) = U \ T := by
      ext k; simp only [mem_sdiff, mem_univ, mem_insert, U, mem_erase, true_and]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; exact absurd hkj hij
      · subst hki; simp
      · subst hkj; simp
      · simp [hki, hkj]
    rw [Finset.prod_insert hi_ins, Finset.prod_insert (hU_nj T hT), hsd, hyi, hyj]
    have hT_sub : T ⊆ U := mem_powerset.mp hT
    have h1 : (∏ k ∈ T, y k) = ∏ k ∈ T, x k := Finset.prod_congr rfl fun k hk => hyU k (hT_sub hk)
    have h2 : (∏ k ∈ U \ T, (1 - y k)) = ∏ k ∈ U \ T, (1 - x k) :=
      Finset.prod_congr rfl fun k hk => by rw [hyU k (mem_sdiff.mp hk).1]
    dsimp [wU]; rw [h1, h2]; ring
  calc (∑ T ∈ U.powerset, f T * prodWeight y T) +
        (∑ T ∈ U.powerset, f (insert i T) * prodWeight y (insert i T)) +
        (∑ T ∈ U.powerset, f (insert j T) * prodWeight y (insert j T)) +
        (∑ T ∈ U.powerset, f (insert i (insert j T)) * prodWeight y (insert i (insert j T)))
      = (∑ T ∈ U.powerset, f T * ((1 - x i - t) * (1 - x j + t) * wU T)) +
        (∑ T ∈ U.powerset, f (insert i T) * ((x i + t) * (1 - x j + t) * wU T)) +
        (∑ T ∈ U.powerset, f (insert j T) * ((1 - x i - t) * (x j - t) * wU T)) +
        (∑ T ∈ U.powerset, f (insert i (insert j T)) * ((x i + t) * (x j - t) * wU T)) := by
          congr 1; congr 1; congr 1
          · refine Finset.sum_congr rfl fun T hT => by rw [hwt0 T hT]
          · refine Finset.sum_congr rfl fun T hT => by rw [hwti T hT]
          · refine Finset.sum_congr rfl fun T hT => by rw [hwtj T hT]
          · refine Finset.sum_congr rfl fun T hT => by rw [hwtij T hT]
    _ = ∑ T ∈ U.powerset,
          (f T * (1 - x i - t) * (1 - x j + t) +
            f (insert i T) * (x i + t) * (1 - x j + t) +
            f (insert j T) * (1 - x i - t) * (x j - t) +
            f (insert i (insert j T)) * (x i + t) * (x j - t)) * wU T := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => by ring

/-- **Scaled Swap-Direction Convexity (`multilinearExt_swap_convex_scaled`):**
For any submodular `f`, `x ∈ [0, 1]^n`, `i ≠ j`, `δ : ℝ`, and `p ∈ [0, 1]`,
`F(x) ≤ p · F(x + δ(1 - p)(e_i - e_j)) + (1 - p) · F(x - δ p(e_i - e_j))`. -/
theorem multilinearExt_swap_convex_scaled {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    {x : Fin n → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (δ : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    multilinearExt f x ≤
      p * multilinearExt f (fun k => x k + δ * (1 - p) * swapDir i j k) +
      (1 - p) * multilinearExt f (fun k => x k - δ * p * swapDir i j k) := by
  have hexp0 := multilinearExt_pair_expand f x hij 0
  have hexp1 := multilinearExt_pair_expand f x hij (δ * (1 - p))
  have hexp2 := multilinearExt_pair_expand f x hij (-δ * p)
  have h0_eq : (fun k => x k + 0 * swapDir i j k) = x := by ext k; ring
  have h2_eq : (fun k => x k + (-δ * p) * swapDir i j k) = fun k => x k - δ * p * swapDir i j k := by
    ext k; ring
  rw [h0_eq] at hexp0
  rw [h2_eq] at hexp2
  rw [hexp0, hexp1, hexp2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T hT => ?_
  have hw_nn : 0 ≤ (∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k) :=
    mul_nonneg (Finset.prod_nonneg fun k _ => hx0 k)
      (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hx1 k))
  have hsub := hf (insert i T) (insert j T)
  have hu : insert i T ∪ insert j T = insert i (insert j T) := by
    ext k; simp only [mem_union, mem_insert]; tauto
  have hi_T : i ∉ T := fun h =>
    (mem_erase.mp (mem_erase.mp (mem_powerset.mp hT h)).2).1 rfl
  have hj_T : j ∉ T := fun h =>
    (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
  have hint : insert i T ∩ insert j T = T := by
    ext k; simp only [mem_inter, mem_insert]; constructor
    · rintro ⟨rfl | hk1, rfl | hk2⟩
      · exact absurd rfl hij
      · exact hk2
      · exact hk1
      · exact hk1
    · intro hk; exact ⟨Or.inr hk, Or.inr hk⟩
  rw [hu, hint] at hsub
  have hgap : 0 ≤ f (insert i T) + f (insert j T) - f (insert i (insert j T)) - f T := by linarith
  have hp_prod : 0 ≤ p * (1 - p) * δ ^ 2 :=
    mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sq_nonneg δ)
  have hpos_rhs : 0 ≤ (p * (1 - p) * δ ^ 2) *
      (f (insert i T) + f (insert j T) - f (insert i (insert j T)) - f T) *
      ((∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k)) :=
    mul_nonneg (mul_nonneg hp_prod hgap) hw_nn
  have halg : p * ((f T * (1 - x i - δ * (1 - p)) * (1 - x j + δ * (1 - p)) +
      f (insert i T) * (x i + δ * (1 - p)) * (1 - x j + δ * (1 - p)) +
      f (insert j T) * (1 - x i - δ * (1 - p)) * (x j - δ * (1 - p)) +
      f (insert i (insert j T)) * (x i + δ * (1 - p)) * (x j - δ * (1 - p))) *
      ((∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k))) +
      (1 - p) * ((f T * (1 - x i - -δ * p) * (1 - x j + -δ * p) +
      f (insert i T) * (x i + -δ * p) * (1 - x j + -δ * p) +
      f (insert j T) * (1 - x i - -δ * p) * (x j - -δ * p) +
      f (insert i (insert j T)) * (x i + -δ * p) * (x j - -δ * p)) *
      ((∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k))) -
      (f T * (1 - x i - 0) * (1 - x j + 0) +
      f (insert i T) * (x i + 0) * (1 - x j + 0) +
      f (insert j T) * (1 - x i - 0) * (x j - 0) +
      f (insert i (insert j T)) * (x i + 0) * (x j - 0)) *
      ((∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k)) =
      (p * (1 - p) * δ ^ 2) *
        (f (insert i T) + f (insert j T) - f (insert i (insert j T)) - f T) *
        ((∏ k ∈ T, x k) * ∏ k ∈ ((Finset.univ.erase i).erase j) \ T, (1 - x k)) := by
    ring
  linarith

/-- Product linear MGF `∏_k (1 - x_k + x_k c_k)` for positive multipliers `c : Fin n → ℝ`. -/
def prodLinearMGF {n : ℕ} (c x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, (1 - x k + x k * c k)

/-- On an indicator vector `setIndVec B`, `prodLinearMGF c (setIndVec B) = ∏ k ∈ B, c k`. -/
@[simp] theorem prodLinearMGF_setIndVec {n : ℕ} (c : Fin n → ℝ) (B : Finset (Fin n)) :
    prodLinearMGF c (setIndVec B) = ∏ k ∈ B, c k := by
  unfold prodLinearMGF setIndVec
  have h : (∏ k : Fin n, (1 - (if k ∈ B then (1 : ℝ) else 0) +
      (if k ∈ B then (1 : ℝ) else 0) * c k)) =
      ∏ k : Fin n, if k ∈ B then c k else 1 := by
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [h, Finset.prod_ite_mem Finset.univ B]
  simp [Finset.univ_inter]

/-- **Scaled Swap-Direction MGF Concavity (`prodLinearMGF_swap_concave_scaled`):**
Whenever `∀ k, 0 ≤ c k` and `(∀ k, 1 ≤ c k) ∨ (∀ k, c k ≤ 1)`, `prodLinearMGF c` is concave
along every `δ (e_i - e_j)` (`i ≠ j`). -/
theorem prodLinearMGF_swap_concave_scaled {n : ℕ} {c x : Fin n → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc_reg : (∀ k, 1 ≤ c k) ∨ (∀ k, c k ≤ 1))
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (δ : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * prodLinearMGF c (fun k => x k + δ * (1 - p) * swapDir i j k) +
      (1 - p) * prodLinearMGF c (fun k => x k - δ * p * swapDir i j k) ≤
      prodLinearMGF c x := by
  let U : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hpart : (Finset.univ : Finset (Fin n)) = insert i (insert j U) := by
    ext k; simp only [mem_univ, mem_insert, mem_erase, U, true_iff]; tauto
  have hi_U : i ∉ insert j U := by
    simp only [mem_insert, mem_erase, U, not_or, not_and, not_not]
    exact ⟨hij, fun _ h _ => absurd rfl h⟩
  have hj_U : j ∉ U := fun h => (mem_erase.mp h).1 rfl
  have hexp : ∀ t : ℝ,
      prodLinearMGF c (fun k => x k + t * swapDir i j k) =
        (1 + (c i - 1) * (x i + t)) * (1 + (c j - 1) * (x j - t)) *
          ∏ k ∈ U, (1 - x k + x k * c k) := by
    intro t
    unfold prodLinearMGF
    rw [hpart, Finset.prod_insert hi_U, Finset.prod_insert hj_U]
    have h1 : 1 - (x i + t * swapDir i j i) + (x i + t * swapDir i j i) * c i =
        1 + (c i - 1) * (x i + t) := by
      simp [swapDir, hij]; ring
    have h2 : 1 - (x j + t * swapDir i j j) + (x j + t * swapDir i j j) * c j =
        1 + (c j - 1) * (x j - t) := by
      simp [swapDir, hij.symm]; ring
    have hU : (∏ k ∈ U, (1 - (x k + t * swapDir i j k) + (x k + t * swapDir i j k) * c k)) =
        ∏ k ∈ U, (1 - x k + x k * c k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [swapDir, hki, hkj]
    rw [h1, h2, hU, mul_assoc]
  have h0 := hexp 0
  have h1 := hexp (δ * (1 - p))
  have h2 := hexp (-δ * p)
  have hx_eq : (fun k => x k + 0 * swapDir i j k) = x := by ext k; ring
  have hm_eq : (fun k => x k + (-δ * p) * swapDir i j k) = fun k => x k - δ * p * swapDir i j k := by
    ext k; ring
  rw [hx_eq] at h0
  rw [hm_eq] at h2
  rw [h0, h1, h2]
  have hU_nn : 0 ≤ ∏ k ∈ U, (1 - x k + x k * c k) :=
    Finset.prod_nonneg fun k _ => add_nonneg (sub_nonneg.mpr (hx1 k)) (mul_nonneg (hx0 k) (hc0 k))
  have hc_prod : 0 ≤ (c i - 1) * (c j - 1) := by
    rcases hc_reg with hc | hc
    · exact mul_nonneg (sub_nonneg.mpr (hc i)) (sub_nonneg.mpr (hc j))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hc i)) (sub_nonpos.mpr (hc j))
  have hrhs : 0 ≤ (p * (1 - p) * δ ^ 2) * ((c i - 1) * (c j - 1)) *
      ∏ k ∈ U, (1 - x k + x k * c k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sq_nonneg δ))
      hc_prod) hU_nn
  have halg : (1 + (c i - 1) * (x i + 0)) * (1 + (c j - 1) * (x j - 0)) *
      ∏ k ∈ U, (1 - x k + x k * c k) -
      (p * ((1 + (c i - 1) * (x i + δ * (1 - p))) * (1 + (c j - 1) * (x j - δ * (1 - p))) *
          ∏ k ∈ U, (1 - x k + x k * c k)) +
        (1 - p) * ((1 + (c i - 1) * (x i + -δ * p)) * (1 + (c j - 1) * (x j - -δ * p)) *
          ∏ k ∈ U, (1 - x k + x k * c k))) =
      (p * (1 - p) * δ ^ 2) * ((c i - 1) * (c j - 1)) * ∏ k ∈ U, (1 - x k + x k * c k) := by
    ring
  linarith

end SwapConvexity

/-! ## Section 2: Randomized Basis-Exchange Swap Rounding Over Matroid Base Polytopes -/

section RandomizedSwapRounding

/-- A finite rational probability distribution over bases of `M : FinMatroid n`. -/
structure BasisDist {n : ℕ} (M : FinMatroid n) where
  -- Weighted support list `(w, B)` with `w ≥ 0`, `B ∈ M.bases`, and `∑ w = 1`.
  terms : List (ℚ × Finset (Fin n))
  -- All weights are nonnegative.
  nonneg : ∀ p ∈ terms, 0 ≤ p.1
  -- All sets in the support are bases of `M`.
  bases_mem : ∀ p ∈ terms, p.2 ∈ M.bases
  -- Weights sum to `1`.
  sum_one : (terms.map Prod.fst).sum = 1

/-- Marginal fractional vector `x_i = ∑_{(w, B)} w · 1_{i ∈ B}` of a `BasisDist`. -/
def BasisDist.vec {n : ℕ} {M : FinMatroid n} (μ : BasisDist M) : Fin n → ℝ :=
  fun i => ((μ.terms.map fun p => if i ∈ p.2 then p.1 else 0).sum : ℚ)

/-- Expected value `𝔼_{R ~ μ}[g(R)]` of a real-valued set function over a `BasisDist`. -/
def BasisDist.expect {n : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (g : Finset (Fin n) → ℝ) : ℝ :=
  (μ.terms.map fun p => (p.1 : ℝ) * g p.2).sum

/-- Marginals of any `BasisDist` lie in `[0, 1]^n`. -/
theorem BasisDist.vec_box {n : ℕ} {M : FinMatroid n} (μ : BasisDist M) (i : Fin n) :
    0 ≤ μ.vec i ∧ μ.vec i ≤ 1 := by
  have hsum_nn : 0 ≤ (μ.terms.map fun p => if i ∈ p.2 then p.1 else 0).sum := by
    refine List.sum_nonneg ?_
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    split_ifs
    · exact μ.nonneg p hp
    · exact le_rfl
  have hsum_le : (μ.terms.map fun p => if i ∈ p.2 then p.1 else 0).sum ≤ 1 := by
    rw [← μ.sum_one]
    have hmono : ∀ (l : List (ℚ × Finset (Fin n))),
        (∀ p ∈ l, 0 ≤ p.1) →
        (l.map fun p => if i ∈ p.2 then p.1 else 0).sum ≤ (l.map Prod.fst).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
          have hp_nn : 0 ≤ p.1 := hl p (by simp)
          have hps_nn : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hl q (by simp [hq])
          simp only [List.map_cons, List.sum_cons]
          split_ifs
          · linarith [ih hps_nn]
          · linarith [ih hps_nn]
    exact hmono μ.terms μ.nonneg
  refine ⟨?_, ?_⟩
  · dsimp [BasisDist.vec]; exact_mod_cast hsum_nn
  · dsimp [BasisDist.vec]; exact_mod_cast hsum_le

/-- On a singleton distribution `[(1, B)]`, `μ.vec = setIndVec B` and `μ.expect g = g B`. -/
theorem BasisDist.singleton_eval {n : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (B : Finset (Fin n)) (h : μ.terms = [(1, B)]) :
    μ.vec = setIndVec B ∧ ∀ g, μ.expect g = g B := by
  refine ⟨?_, fun g => ?_⟩
  · ext i
    simp [BasisDist.vec, setIndVec, h]
    split_ifs <;> simp
  · simp [BasisDist.expect, h]

-- Canonical symmetric-exchange witness `(i, j)` chosen when `X ≠ Y` are bases of `M`.
private noncomputable def symmExchangeWitness {n : ℕ} (M : FinMatroid n)
    {X Y : Finset (Fin n)} (hX : X ∈ M.bases) (hY : Y ∈ M.bases) (hne : X ≠ Y) :
    { p : Fin n × Fin n // p.1 ∈ X ∧ p.1 ∉ Y ∧ p.2 ∈ Y ∧ p.2 ∉ X ∧
      insert p.2 (X.erase p.1) ∈ M.bases ∧ insert p.1 (Y.erase p.2) ∈ M.bases } := by
  classical
  have hex : ∃ i ∈ X, i ∉ Y := by
    by_contra hno
    push Not at hno
    have hXY : X ⊆ Y := fun i hi => hno i hi
    have hcard : X.card = Y.card := (M.homog X hX).trans (M.homog Y hY).symm
    exact hne (Finset.eq_of_subset_of_card_le hXY (by omega))
  let i := Classical.choose hex
  have hi := Classical.choose_spec hex
  have hexj := finMatroid_symm_exchange M hX hY hi.1 hi.2
  let j := Classical.choose hexj
  have hj := Classical.choose_spec hexj
  exact ⟨(i, j), hi.1, hi.2, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩

-- Build a `BasisDist` from `(w₁, B₁) :: (w₂, B₂) :: rest`.
private def mkPairHeadDist {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B₁ B₂ : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB₁ : B₁ ∈ M.bases) (hB₂ : B₂ ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1) : BasisDist M where
  terms := (w₁, B₁) :: (w₂, B₂) :: rest
  nonneg := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hw₁
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact hw₂
      · exact hrest_nn p hp''
  bases_mem := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hB₁
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · exact hB₂
      · exact hrest_mem p hp''
  sum_one := by simpa [add_assoc] using hsum

-- Merged `BasisDist` after collapsing `(w₁, B) :: (w₂, B) :: rest` to `(w₁ + w₂, B) :: rest`.
private def mergeSameHeadDist {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB : B ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1) : BasisDist M where
  terms := (w₁ + w₂, B) :: rest
  nonneg := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact add_nonneg hw₁ hw₂
    · exact hrest_nn p hp'
  bases_mem := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hB
    · exact hrest_mem p hp'
  sum_one := by simpa using hsum

-- Marginal invariance of `mergeSameHeadDist`.
private lemma mergeSameHeadDist_vec {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB : B ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1) :
    (mergeSameHeadDist M w₁ w₂ B rest hw₁ hw₂ hB hrest_nn hrest_mem hsum).vec =
      (mkPairHeadDist M w₁ w₂ B B rest hw₁ hw₂ hB hB hrest_nn hrest_mem hsum).vec := by
  ext i
  simp [BasisDist.vec, mergeSameHeadDist, mkPairHeadDist]
  split_ifs <;> push_cast <;> ring

-- Marginal shift of `mkPairHeadDist` under an elementary basis swap.
private lemma mkPairHeadDist_swap_vecs {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B₁ B₂ : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB₁ : B₁ ∈ M.bases) (hB₂ : B₂ ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1)
    {i j : Fin n} (hiB₁ : i ∈ B₁) (hiB₂ : i ∉ B₂) (hjB₂ : j ∈ B₂) (hjB₁ : j ∉ B₁)
    (hB₁' : insert j (B₁.erase i) ∈ M.bases) (hB₂' : insert i (B₂.erase j) ∈ M.bases)
    (hwpos : 0 < w₁ + w₂) :
    let μ := mkPairHeadDist M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
    let μ₁ := mkPairHeadDist M w₁ w₂ B₁ (insert i (B₂.erase j)) rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum
    let μ₂ := mkPairHeadDist M w₁ w₂ (insert j (B₁.erase i)) B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum
    let p : ℝ := (w₁ : ℝ) / ((w₁ : ℝ) + (w₂ : ℝ))
    let δ : ℝ := (w₁ : ℝ) + (w₂ : ℝ)
    (μ₁.vec = fun k => μ.vec k + δ * (1 - p) * swapDir i j k) ∧
    (μ₂.vec = fun k => μ.vec k - δ * p * swapDir i j k) := by
  intro μ μ₁ μ₂ p δ
  have hw_r : (0 : ℝ) < (w₁ : ℝ) + (w₂ : ℝ) := by exact_mod_cast hwpos
  have hp1 : δ * (1 - p) = (w₂ : ℝ) := by dsimp [δ, p]; field_simp; ring
  have hp2 : δ * p = (w₁ : ℝ) := by dsimp [δ, p]; field_simp
  have hij : i ≠ j := fun h => hjB₁ (h ▸ hiB₁)
  refine ⟨?_, ?_⟩
  · ext k
    rw [hp1]
    simp only [μ₁, μ, BasisDist.vec, mkPairHeadDist, swapDir, List.map_cons, List.sum_cons, Rat.cast_add]
    by_cases hki : k = i
    · subst hki; simp [hiB₂, hij]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [hjB₂, hij.symm, Finset.mem_insert, Finset.mem_erase]; ring
      · simp [hki, hkj]
  · ext k
    rw [hp2]
    simp only [μ₂, μ, BasisDist.vec, mkPairHeadDist, swapDir, List.map_cons, List.sum_cons, Rat.cast_add]
    by_cases hki : k = i
    · subst hki; simp [hiB₁, hij, Finset.mem_insert, Finset.mem_erase]
    · by_cases hkj : k = j
      · subst hkj; simp [hjB₁, hij.symm, Finset.mem_insert, Finset.mem_erase]; ring
      · simp [hki, hkj]

-- Recursively merge the first two weighted bases `(w₁, B₁)` and `(w₂, B₂)` into a distribution
-- over strictly shorter `BasisDist M` states of length `rest.length + 1`.
private noncomputable def mergeFirstTwo {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B₁ B₂ : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB₁ : B₁ ∈ M.bases) (hB₂ : B₂ ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1) :
    List (ℚ × { μ' : BasisDist M // μ'.terms.length = rest.length + 1 }) :=
  if h_eq : B₁ = B₂ then
    [(1, ⟨mergeSameHeadDist M w₁ w₂ B₁ rest hw₁ hw₂ hB₁ hrest_nn hrest_mem hsum, by simp [mergeSameHeadDist]⟩)]
  else if hw0 : w₁ + w₂ = 0 then
    [(1, ⟨{ terms := (w₁ + w₂, B₁) :: rest
            nonneg := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact add_nonneg hw₁ hw₂
              · exact hrest_nn p hp'
            bases_mem := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hB₁
              · exact hrest_mem p hp'
            sum_one := by simpa [List.map_cons, List.sum_cons] using hsum }, by simp⟩)]
  else
    let w := symmExchangeWitness M hB₁ hB₂ h_eq
    let i := w.1.1
    let j := w.1.2
    let B₁' := insert j (B₁.erase i)
    let B₂' := insert i (B₂.erase j)
    let hiB₁ : i ∈ B₁ := w.2.1
    let hiB₂ : i ∉ B₂ := w.2.2.1
    let hjB₂ : j ∈ B₂ := w.2.2.2.1
    let hjB₁ : j ∉ B₁ := w.2.2.2.2.1
    let hB₁' : B₁' ∈ M.bases := w.2.2.2.2.2.1
    let hB₂' : B₂' ∈ M.bases := w.2.2.2.2.2.2
    have h_dec1 : (B₁ \ B₂').card < (B₁ \ B₂).card := by
      have hi_mem : i ∈ B₁ \ B₂ := mem_sdiff.mpr ⟨hiB₁, hiB₂⟩
      have hsub : B₁ \ B₂' ⊆ (B₁ \ B₂).erase i := by
        intro x hx
        rw [mem_sdiff] at hx
        have hxi : x ≠ i := fun h => hx.2 (h ▸ mem_insert_self i _)
        have hxj : x ∉ B₂ := fun h => by
          have hne_j : x ≠ j := fun hjx => hjB₁ (hjx ▸ hx.1)
          exact hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne_j, h⟩))
        exact mem_erase.mpr ⟨hxi, mem_sdiff.mpr ⟨hx.1, hxj⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hi_mem)
    have h_dec2 : (B₁' \ B₂).card < (B₁ \ B₂).card := by
      have hi_mem : i ∈ B₁ \ B₂ := mem_sdiff.mpr ⟨hiB₁, hiB₂⟩
      have hsub : B₁' \ B₂ ⊆ (B₁ \ B₂).erase i := by
        intro x hx
        rw [mem_sdiff] at hx
        rcases mem_insert.mp hx.1 with rfl | hx_er
        · exact absurd hjB₂ hx.2
        · have hne_i : x ≠ i := (mem_erase.mp hx_er).1
          exact mem_erase.mpr ⟨hne_i, mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx_er, hx.2⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hi_mem)
    let p : ℚ := w₁ / (w₁ + w₂)
    (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum).map
        (fun q => (p * q.1, q.2)) ++
      (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum).map
        (fun q => ((1 - p) * q.1, q.2))
termination_by (B₁ \ B₂).card

private lemma list_rat_scale {α : Type} (l : List (ℚ × α)) (s : ℚ) (g : α → ℝ) :
    (l.map fun q => ((s * q.1 : ℚ) : ℝ) * g q.2).sum =
      (s : ℝ) * (l.map fun q => (q.1 : ℝ) * g q.2).sum := by
  induction l with
  | nil => simp
  | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_mul] at ihx ⊢
      rw [ihx]; ring

-- Properties of `mergeFirstTwo`: nonnegativity, sum = 1, marginal invariance,
-- submodular expectation monotonicity, and product MGF dominance.
private lemma mergeFirstTwo_props {n : ℕ} (M : FinMatroid n)
    (w₁ w₂ : ℚ) (B₁ B₂ : Finset (Fin n)) (rest : List (ℚ × Finset (Fin n)))
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hB₁ : B₁ ∈ M.bases) (hB₂ : B₂ ∈ M.bases)
    (hrest_nn : ∀ p ∈ rest, 0 ≤ p.1) (hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases)
    (hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1) :
    let out := mergeFirstTwo M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
    let μ := mkPairHeadDist M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
    (∀ q ∈ out, 0 ≤ q.1) ∧
    (out.map Prod.fst).sum = 1 ∧
    (∀ k : Fin n, (out.map fun q => (q.1 : ℝ) * q.2.1.vec k).sum = μ.vec k) ∧
    (∀ f : Finset (Fin n) → ℝ, IsSubmodFn f →
      multilinearExt f μ.vec ≤ (out.map fun q => (q.1 : ℝ) * multilinearExt f q.2.1.vec).sum) ∧
    (∀ c : Fin n → ℝ, (∀ k, 0 ≤ c k) → ((∀ k, 1 ≤ c k) ∨ (∀ k, c k ≤ 1)) →
      (out.map fun q => (q.1 : ℝ) * prodLinearMGF c q.2.1.vec).sum ≤ prodLinearMGF c μ.vec) := by
  by_cases h_eq : B₁ = B₂
  · subst h_eq
    have hout : mergeFirstTwo M w₁ w₂ B₁ B₁ rest hw₁ hw₂ hB₁ hB₁ hrest_nn hrest_mem hsum =
        [(1, ⟨mergeSameHeadDist M w₁ w₂ B₁ rest hw₁ hw₂ hB₁ hrest_nn hrest_mem hsum,
          by simp [mergeSameHeadDist]⟩)] := by
      rw [mergeFirstTwo]; simp
    dsimp only; rw [hout]
    have hvec := mergeSameHeadDist_vec M w₁ w₂ B₁ rest hw₁ hw₂ hB₁ hrest_nn hrest_mem hsum
    refine ⟨fun q hq => by simp at hq; rw [hq]; norm_num, by simp, fun k => ?_,
      fun f _ => ?_, fun c _ _ => ?_⟩
    · simp [hvec]
    · simp [hvec]
    · simp [hvec]
  · by_cases hw0 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith
      have hw₂0 : w₂ = 0 := by linarith
      have hout : mergeFirstTwo M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum =
          [(1, ⟨{ terms := (w₁ + w₂, B₁) :: rest
                  nonneg := by
                    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                    · exact add_nonneg hw₁ hw₂
                    · exact hrest_nn p hp'
                  bases_mem := by
                    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hB₁
                    · exact hrest_mem p hp'
                  sum_one := by simpa [List.map_cons, List.sum_cons] using hsum }, by simp⟩)] := by
        conv_lhs => rw [mergeFirstTwo]
        simp only [h_eq, hw0, ↓reduceDIte]
      have hvec : ({ terms := (w₁ + w₂, B₁) :: rest
                     nonneg := fun p hp => by
                       rcases List.mem_cons.mp hp with rfl | hp'
                       · exact add_nonneg hw₁ hw₂
                       · exact hrest_nn p hp'
                     bases_mem := fun p hp => by
                       rcases List.mem_cons.mp hp with rfl | hp'
                       · exact hB₁
                       · exact hrest_mem p hp'
                     sum_one := by simpa [List.map_cons, List.sum_cons] using hsum } : BasisDist M).vec =
          (mkPairHeadDist M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum).vec := by
        ext k; simp [BasisDist.vec, mkPairHeadDist, hw₁0, hw₂0]
      dsimp only; rw [hout]
      refine ⟨fun q hq => by simp at hq; rw [hq]; norm_num, by simp, fun k => ?_,
        fun f _ => ?_, fun c _ _ => ?_⟩
      · simp [hvec]
      · simp [hvec]
      · simp [hvec]
    · have hwpos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hw0)
      let w := symmExchangeWitness M hB₁ hB₂ h_eq
      let i := w.1.1
      let j := w.1.2
      let B₁' := insert j (B₁.erase i)
      let B₂' := insert i (B₂.erase j)
      let hiB₁ : i ∈ B₁ := w.2.1
      let hiB₂ : i ∉ B₂ := w.2.2.1
      let hjB₂ : j ∈ B₂ := w.2.2.2.1
      let hjB₁ : j ∉ B₁ := w.2.2.2.2.1
      let hB₁' : B₁' ∈ M.bases := w.2.2.2.2.2.1
      let hB₂' : B₂' ∈ M.bases := w.2.2.2.2.2.2
      have h_dec1 : (B₁ \ B₂').card < (B₁ \ B₂).card := by
        have hi_mem : i ∈ B₁ \ B₂ := mem_sdiff.mpr ⟨hiB₁, hiB₂⟩
        have hsub : B₁ \ B₂' ⊆ (B₁ \ B₂).erase i := by
          intro x hx; rw [mem_sdiff] at hx
          have hxi : x ≠ i := fun h => hx.2 (h ▸ mem_insert_self i _)
          have hxj : x ∉ B₂ := fun h => by
            have hne_j : x ≠ j := fun hjx => hjB₁ (hjx ▸ hx.1)
            exact hx.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne_j, h⟩))
          exact mem_erase.mpr ⟨hxi, mem_sdiff.mpr ⟨hx.1, hxj⟩⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hi_mem)
      have h_dec2 : (B₁' \ B₂).card < (B₁ \ B₂).card := by
        have hi_mem : i ∈ B₁ \ B₂ := mem_sdiff.mpr ⟨hiB₁, hiB₂⟩
        have hsub : B₁' \ B₂ ⊆ (B₁ \ B₂).erase i := by
          intro x hx; rw [mem_sdiff] at hx
          rcases mem_insert.mp hx.1 with rfl | hx_er
          · exact absurd hjB₂ hx.2
          · have hne_i : x ≠ i := (mem_erase.mp hx_er).1
            exact mem_erase.mpr ⟨hne_i, mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx_er, hx.2⟩⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hi_mem)
      have ih1 := mergeFirstTwo_props M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum
      have ih2 := mergeFirstTwo_props M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum
      let p : ℚ := w₁ / (w₁ + w₂)
      have hp0 : 0 ≤ p := div_nonneg hw₁ hwpos.le
      have hp1 : p ≤ 1 := (div_le_one hwpos).mpr (by linarith)
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hout : mergeFirstTwo M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum =
          (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum).map
              (fun q => (p * q.1, q.2)) ++
            (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum).map
              (fun q => ((1 - p) * q.1, q.2)) := by
        conv_lhs => rw [mergeFirstTwo]
        simp only [h_eq, hw0, ↓reduceDIte]
        rfl
      dsimp only; rw [hout]
      have h_vecs := mkPairHeadDist_swap_vecs M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂
        hrest_nn hrest_mem hsum hiB₁ hiB₂ hjB₂ hjB₁ hB₁' hB₂' hwpos
      have hij : i ≠ j := fun h => hjB₁ (h ▸ hiB₁)
      let μ := mkPairHeadDist M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
      have hp0_r : 0 ≤ (p : ℝ) := by exact_mod_cast hp0
      have hp1_r : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · rcases List.mem_map.mp hq1 with ⟨q', hq', rfl⟩
          exact mul_nonneg hp0 (ih1.1 q' hq')
        · rcases List.mem_map.mp hq2 with ⟨q', hq', rfl⟩
          exact mul_nonneg h1p0 (ih2.1 q' hq')
      · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        have hm1 : (List.map (fun x => p * x.1)
            (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum)).sum =
            p * ((mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum).map
              Prod.fst).sum := by
          induction (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum) with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [iha]; ring
        have hm2 : (List.map (fun x => (1 - p) * x.1)
            (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum)).sum =
            (1 - p) * ((mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum).map
              Prod.fst).sum := by
          induction (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum) with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [iha]; ring
        rw [hm1, hm2, ih1.2.1, ih2.2.1]; ring
      · intro k
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        rw [list_rat_scale (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum)
            p (fun y => (y : BasisDist M).vec k),
          list_rat_scale (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum)
            (1 - p) (fun y => (y : BasisDist M).vec k),
          ih1.2.2.1 k, ih2.2.2.1 k, h_vecs.1, h_vecs.2]
        have hw_ne : (w₁ : ℝ) + (w₂ : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hwpos)
        dsimp [p]; push_cast; field_simp [hw_ne]; ring
      · intro f hf
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        rw [list_rat_scale (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum)
            p (fun y => multilinearExt f (y : BasisDist M).vec),
          list_rat_scale (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum)
            (1 - p) (fun y => multilinearExt f (y : BasisDist M).vec)]
        have hstep1 := ih1.2.2.2.1 f hf
        have hstep2 := ih2.2.2.2.1 f hf
        have hconv := multilinearExt_swap_convex_scaled hf (fun k => (μ.vec_box k).1)
          (fun k => (μ.vec_box k).2) hij ((w₁ : ℝ) + (w₂ : ℝ)) hp0_r hp1_r
        have h1mp_eq : ((1 - p : ℚ) : ℝ) = 1 - (p : ℝ) := by push_cast; ring
        have h_p_eq : (p : ℝ) = (w₁ : ℝ) / ((w₁ : ℝ) + (w₂ : ℝ)) := by dsimp [p]; push_cast; ring
        have h_vecs' := h_vecs
        rw [← h_p_eq] at h_vecs'
        rw [h1mp_eq]
        rw [← h_vecs'.1, ← h_vecs'.2] at hconv
        nlinarith [mul_le_mul_of_nonneg_left hstep1 hp0_r,
          mul_le_mul_of_nonneg_left hstep2 (sub_nonneg.mpr hp1_r)]
      · intro c hc0 hc_reg
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
        rw [list_rat_scale (mergeFirstTwo M w₁ w₂ B₁ B₂' rest hw₁ hw₂ hB₁ hB₂' hrest_nn hrest_mem hsum)
            p (fun y => prodLinearMGF c (y : BasisDist M).vec),
          list_rat_scale (mergeFirstTwo M w₁ w₂ B₁' B₂ rest hw₁ hw₂ hB₁' hB₂ hrest_nn hrest_mem hsum)
            (1 - p) (fun y => prodLinearMGF c (y : BasisDist M).vec)]
        have hstep1 := ih1.2.2.2.2 c hc0 hc_reg
        have hstep2 := ih2.2.2.2.2 c hc0 hc_reg
        have hconc := prodLinearMGF_swap_concave_scaled hc0 hc_reg (fun k => (μ.vec_box k).1)
          (fun k => (μ.vec_box k).2) hij ((w₁ : ℝ) + (w₂ : ℝ)) hp0_r hp1_r
        have h1mp_eq : ((1 - p : ℚ) : ℝ) = 1 - (p : ℝ) := by push_cast; ring
        have h_p_eq : (p : ℝ) = (w₁ : ℝ) / ((w₁ : ℝ) + (w₂ : ℝ)) := by dsimp [p]; push_cast; ring
        have h_vecs' := h_vecs
        rw [← h_p_eq] at h_vecs'
        rw [h1mp_eq]
        rw [← h_vecs'.1, ← h_vecs'.2] at hconc
        nlinarith [mul_le_mul_of_nonneg_left hstep1 hp0_r,
          mul_le_mul_of_nonneg_left hstep2 (sub_nonneg.mpr hp1_r)]
termination_by (B₁ \ B₂).card

-- Flatten a convex mixture of `BasisDist M` objects into a single `BasisDist M`.
private def flattenDist {n : ℕ} (M : FinMatroid n) (outer : List (ℚ × BasisDist M))
    (hnn : ∀ q ∈ outer, 0 ≤ q.1) (hsum : (outer.map Prod.fst).sum = 1) : BasisDist M where
  terms := (outer.map fun q => q.2.terms.map fun r => (q.1 * r.1, r.2)).flatten
  nonneg := by
    intro p hp
    rcases List.mem_flatten.mp hp with ⟨l, hl, hpl⟩
    rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hpl with ⟨r, hr, rfl⟩
    exact mul_nonneg (hnn q hq) (q.2.nonneg r hr)
  bases_mem := by
    intro p hp
    rcases List.mem_flatten.mp hp with ⟨l, hl, hpl⟩
    rcases List.mem_map.mp hl with ⟨q, _, rfl⟩
    rcases List.mem_map.mp hpl with ⟨r, hr, rfl⟩
    exact q.2.bases_mem r hr
  sum_one := by
    have haux : ∀ (l : List (ℚ × BasisDist M)),
        (((l.map fun q => q.2.terms.map fun r => (q.1 * r.1, r.2)).flatten).map Prod.fst).sum =
          (l.map Prod.fst).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q qs ihl =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
            List.sum_cons, List.map_map, Function.comp_def]
          have hq : (q.2.terms.map fun r => q.1 * r.1).sum = q.1 := by
            have hs := q.2.sum_one
            have hmul : ∀ (ts : List (ℚ × Finset (Fin n))),
                (ts.map fun r => q.1 * r.1).sum = q.1 * (ts.map Prod.fst).sum := by
              intro ts
              induction ts with
              | nil => simp
              | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [iha]; ring
            rw [hmul, hs, mul_one]
          rw [hq, ihl]
    rw [haux, hsum]

-- Marginal expectation linearity for `flattenDist`.
private lemma flattenDist_vec {n : ℕ} (M : FinMatroid n) (outer : List (ℚ × BasisDist M))
    (hnn : ∀ q ∈ outer, 0 ≤ q.1) (hsum : (outer.map Prod.fst).sum = 1) (k : Fin n) :
    (flattenDist M outer hnn hsum).vec k =
      (outer.map fun q => (q.1 : ℝ) * q.2.vec k).sum := by
  unfold BasisDist.vec flattenDist
  dsimp only
  have haux : ∀ (l : List (ℚ × BasisDist M)),
      (((l.map fun q => q.2.terms.map fun r => (q.1 * r.1, r.2)).flatten).map
          fun p => if k ∈ p.2 then p.1 else 0).sum =
        (l.map fun q => q.1 * (q.2.terms.map fun p => if k ∈ p.2 then p.1 else 0).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ihl =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
          List.sum_cons, List.map_map, Function.comp_def]
        have hq : (q.2.terms.map fun r => if k ∈ r.2 then q.1 * r.1 else 0).sum =
            q.1 * (q.2.terms.map fun p => if k ∈ p.2 then p.1 else 0).sum := by
          induction q.2.terms with
          | nil => simp
          | cons a as iha =>
              simp only [List.map_cons, List.sum_cons]
              split_ifs <;> rw [iha] <;> ring
        rw [hq, ihl]
  rw [haux]
  clear hnn hsum
  induction outer with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]; rw [ih]

-- Expectation linearity for `flattenDist`.
private lemma flattenDist_expect {n : ℕ} (M : FinMatroid n) (outer : List (ℚ × BasisDist M))
    (hnn : ∀ q ∈ outer, 0 ≤ q.1) (hsum : (outer.map Prod.fst).sum = 1)
    (g : Finset (Fin n) → ℝ) :
    (flattenDist M outer hnn hsum).expect g =
      (outer.map fun q => (q.1 : ℝ) * q.2.expect g).sum := by
  unfold BasisDist.expect flattenDist
  dsimp only
  clear hnn hsum
  induction outer with
  | nil => simp
  | cons q qs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.sum_cons, List.map_map, Function.comp_def]
      have hq : (q.2.terms.map fun r => ((q.1 * r.1 : ℚ) : ℝ) * g r.2).sum =
          (q.1 : ℝ) * (q.2.terms.map fun p => (p.1 : ℝ) * g p.2).sum := by
        induction q.2.terms with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, Rat.cast_mul] at iha ⊢
            rw [iha]; ring
      rw [hq, ih]

-- Recursive swap rounding over `μ.terms.length = k`.
private noncomputable def swapRoundAux {n : ℕ} (M : FinMatroid n) :
    (k : ℕ) → (μ : BasisDist M) → μ.terms.length = k → BasisDist M
  | 0, μ, hk => by
      have hnil : μ.terms = [] := List.length_eq_zero_iff.mp hk
      have h0 := μ.sum_one
      rw [hnil] at h0; norm_num at h0
  | 1, μ, _ => μ
  | k + 2, μ, hk =>
      match h_terms : μ.terms with
      | [] => by rw [h_terms] at hk; simp at hk
      | [_] => by rw [h_terms] at hk; simp at hk
      | (w₁, B₁) :: (w₂, B₂) :: rest =>
          have hw₁ : 0 ≤ w₁ := μ.nonneg (w₁, B₁) (by rw [h_terms]; simp)
          have hw₂ : 0 ≤ w₂ := μ.nonneg (w₂, B₂) (by rw [h_terms]; simp)
          have hB₁ : B₁ ∈ M.bases := μ.bases_mem (w₁, B₁) (by rw [h_terms]; simp)
          have hB₂ : B₂ ∈ M.bases := μ.bases_mem (w₂, B₂) (by rw [h_terms]; simp)
          have hrest_nn : ∀ p ∈ rest, 0 ≤ p.1 := fun p hp => μ.nonneg p (by rw [h_terms]; simp [hp])
          have hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases := fun p hp =>
            μ.bases_mem p (by rw [h_terms]; simp [hp])
          have hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1 := by
            have := μ.sum_one; rw [h_terms] at this; simpa [add_assoc] using this
          have hlen : rest.length + 1 = k + 1 := by
            have := hk; rw [h_terms] at this; simpa using this
          let merged := mergeFirstTwo M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
          have hprops := mergeFirstTwo_props M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
          flattenDist M
            (merged.map fun q => (q.1, swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)))
            (fun r hr => by
              rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
              exact hprops.1 q hq)
            (by
              simp only [List.map_map, Function.comp_def]
              exact hprops.2.1)

/-- **Randomized Swap Rounding Distribution (`swapRoundBases`):**
Given any convex basis decomposition `μ : BasisDist M` representing `x ∈ B(M)`, returns a
distribution over bases of `M` produced by iterative Brualdi symmetric-exchange swap rounding. -/
noncomputable def swapRoundBases {n : ℕ} (M : FinMatroid n) (μ : BasisDist M) : BasisDist M :=
  swapRoundAux M μ.terms.length μ rfl

-- Inductive invariants for `swapRoundAux`.
private lemma swapRoundAux_props {n : ℕ} (M : FinMatroid n) (k : ℕ)
    (μ : BasisDist M) (hk : μ.terms.length = k) :
    let R := swapRoundAux M k μ hk
    R.vec = μ.vec ∧
    (∀ f : Finset (Fin n) → ℝ, IsSubmodFn f → multilinearExt f μ.vec ≤ R.expect f) ∧
    (∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) → ((∀ i, 1 ≤ c i) ∨ (∀ i, c i ≤ 1)) →
      R.expect (fun B => ∏ i ∈ B, c i) ≤ prodLinearMGF c μ.vec) := by
  induction k generalizing μ with
  | zero =>
      have hnil : μ.terms = [] := List.length_eq_zero_iff.mp hk
      have h0 := μ.sum_one
      rw [hnil] at h0; norm_num at h0
  | succ k ih =>
      rcases k with _ | k
      · have hlen1 : μ.terms.length = 1 := hk
        obtain ⟨⟨w, B⟩, hwb⟩ := List.length_eq_one_iff.mp hlen1
        have hw1 : w = 1 := by
          have hs := μ.sum_one; rw [hwb] at hs; simpa using hs
        subst hw1
        have hsing := μ.singleton_eval B hwb
        have haux : swapRoundAux M 1 μ hk = μ := rfl
        rw [haux]
        refine ⟨rfl, fun f _ => ?_, fun c _ _ => ?_⟩
        · rw [hsing.1, hsing.2 f, multilinearExt_setIndVec]
        · rw [hsing.1, hsing.2 _, prodLinearMGF_setIndVec]
      · cases h_terms : μ.terms with
        | nil => rw [h_terms] at hk; simp at hk
        | cons p₁ rest₁ =>
            cases rest₁ with
            | nil => rw [h_terms] at hk; simp at hk
            | cons p₂ rest =>
                rcases p₁ with ⟨w₁, B₁⟩
                rcases p₂ with ⟨w₂, B₂⟩
                have hw₁ : 0 ≤ w₁ := μ.nonneg (w₁, B₁) (by rw [h_terms]; simp)
                have hw₂ : 0 ≤ w₂ := μ.nonneg (w₂, B₂) (by rw [h_terms]; simp)
                have hB₁ : B₁ ∈ M.bases := μ.bases_mem (w₁, B₁) (by rw [h_terms]; simp)
                have hB₂ : B₂ ∈ M.bases := μ.bases_mem (w₂, B₂) (by rw [h_terms]; simp)
                have hrest_nn : ∀ p ∈ rest, 0 ≤ p.1 := fun p hp =>
                  μ.nonneg p (by rw [h_terms]; simp [hp])
                have hrest_mem : ∀ p ∈ rest, p.2 ∈ M.bases := fun p hp =>
                  μ.bases_mem p (by rw [h_terms]; simp [hp])
                have hsum : w₁ + w₂ + (rest.map Prod.fst).sum = 1 := by
                  have := μ.sum_one; rw [h_terms] at this; simpa [add_assoc] using this
                have hlen : rest.length + 1 = k + 1 := by
                  have := hk; rw [h_terms] at this; simpa using this
                let μ' := mkPairHeadDist M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂ hrest_nn hrest_mem hsum
                have hμ_eq : μ'.vec = μ.vec := by
                  ext i; simp [μ', mkPairHeadDist, BasisDist.vec, h_terms]
                have hprops := mergeFirstTwo_props M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂
                  hrest_nn hrest_mem hsum
                let merged := mergeFirstTwo M w₁ w₂ B₁ B₂ rest hw₁ hw₂ hB₁ hB₂
                  hrest_nn hrest_mem hsum
                have haux_eq : swapRoundAux M (k + 2) μ hk =
                    flattenDist M
                      (merged.map fun q => (q.1, swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)))
                      (fun r hr => by
                        rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
                        exact hprops.1 q hq)
                      (by simp only [List.map_map, Function.comp_def]; exact hprops.2.1) := by
                  rw [swapRoundAux]
                  split
                  · rename_i heq; simp [h_terms] at heq
                  · rename_i _ heq; simp [h_terms] at heq
                  · rename_i w₁' B₁' w₂' B₂' rest' heq
                    rw [h_terms] at heq
                    cases heq
                    rfl
                have ih_all : ∀ q ∈ merged,
                    (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).vec = q.2.1.vec ∧
                    (∀ f, IsSubmodFn f →
                      multilinearExt f q.2.1.vec ≤
                        (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect f) ∧
                    (∀ c, (∀ i, 0 ≤ c i) → ((∀ i, 1 ≤ c i) ∨ (∀ i, c i ≤ 1)) →
                      (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect
                        (fun B => ∏ i ∈ B, c i) ≤ prodLinearMGF c q.2.1.vec) :=
                  fun q _ => ih q.2.1 (q.2.2.trans hlen)
                refine ⟨?_, ?_, ?_⟩
                · rw [haux_eq]
                  ext i
                  rw [flattenDist_vec, ← hμ_eq, ← hprops.2.2.1 i]
                  simp only [List.map_map, Function.comp_def]
                  congr 1
                  refine List.map_congr_left fun q hq => ?_
                  rw [(ih_all q hq).1]
                · intro f hf
                  rw [haux_eq, flattenDist_expect]
                  rw [← hμ_eq]
                  refine le_trans (hprops.2.2.2.1 f hf) ?_
                  simp only [List.map_map, Function.comp_def]
                  have hle_lists : ∀ (l : List (ℚ × { μ'' : BasisDist M // μ''.terms.length = rest.length + 1 })),
                      (∀ q ∈ l, 0 ≤ q.1 ∧ multilinearExt f q.2.1.vec ≤
                        (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect f) →
                      (l.map fun q => (q.1 : ℝ) * multilinearExt f q.2.1.vec).sum ≤
                        (l.map fun q => (q.1 : ℝ) *
                          (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect f).sum := by
                    intro l hl
                    induction l with
                    | nil => simp
                    | cons a as iha =>
                        have ha := hl a (by simp)
                        have has : ∀ q ∈ as, 0 ≤ q.1 ∧ multilinearExt f q.2.1.vec ≤
                            (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect f :=
                          fun q hq => hl q (by simp [hq])
                        simp only [List.map_cons, List.sum_cons]
                        have hmul := mul_le_mul_of_nonneg_left ha.2 (by exact_mod_cast ha.1 : (0 : ℝ) ≤ a.1)
                        linarith [iha has]
                  exact hle_lists merged fun q hq => ⟨hprops.1 q hq, (ih_all q hq).2.1 f hf⟩
                · intro c hc0 hc_reg
                  rw [haux_eq, flattenDist_expect, ← hμ_eq]
                  refine le_trans ?_ (hprops.2.2.2.2 c hc0 hc_reg)
                  simp only [List.map_map, Function.comp_def]
                  have hle_lists : ∀ (l : List (ℚ × { μ'' : BasisDist M // μ''.terms.length = rest.length + 1 })),
                      (∀ q ∈ l, 0 ≤ q.1 ∧
                        (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect
                          (fun B => ∏ i ∈ B, c i) ≤ prodLinearMGF c q.2.1.vec) →
                      (l.map fun q => (q.1 : ℝ) *
                          (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect
                            (fun B => ∏ i ∈ B, c i)).sum ≤
                        (l.map fun q => (q.1 : ℝ) * prodLinearMGF c q.2.1.vec).sum := by
                    intro l hl
                    induction l with
                    | nil => simp
                    | cons a as iha =>
                        have ha := hl a (by simp)
                        have has : ∀ q ∈ as, 0 ≤ q.1 ∧
                            (swapRoundAux M (k + 1) q.2.1 (q.2.2.trans hlen)).expect
                              (fun B => ∏ i ∈ B, c i) ≤ prodLinearMGF c q.2.1.vec :=
                          fun q hq => hl q (by simp [hq])
                        simp only [List.map_cons, List.sum_cons]
                        have hmul := mul_le_mul_of_nonneg_left ha.2 (by exact_mod_cast ha.1 : (0 : ℝ) ≤ a.1)
                        linarith [iha has]
                  exact hle_lists merged fun q hq => ⟨hprops.1 q hq, (ih_all q hq).2.2 c hc0 hc_reg⟩

/-- **Marginal Preservation (`swapRoundBases_vec_eq`):**
Randomized swap rounding preserves every marginal coordinate `𝔼[1_{i ∈ R}] = x_i`. -/
theorem swapRoundBases_vec_eq {n : ℕ} (M : FinMatroid n) (μ : BasisDist M) :
    (swapRoundBases M μ).vec = μ.vec :=
  (swapRoundAux_props M μ.terms.length μ rfl).1

/-- **`CVZ '10` Submodular Expectation Preservation (`cvz10_swap_rounding_submod_expectation`):**
For any submodular `f` (monotone or non-monotone) and any basis decomposition `μ` of `x ∈ B(M)`,
randomized basis-exchange swap rounding satisfies `𝔼[f(R)] ≥ F(x)`. -/
theorem cvz10_swap_rounding_submod_expectation {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f) :
    multilinearExt f μ.vec ≤ (swapRoundBases M μ).expect f :=
  (swapRoundAux_props M μ.terms.length μ rfl).2.1 f hf

/-- **`CVZ '10` Negative-Cylinder MGF Dominance (`cvz10_swap_rounding_mgf_le`):**
For nonnegative multipliers `c` satisfying either `∀ i, 1 ≤ c i` (upper tail) or `∀ i, c i ≤ 1`
(lower tail), `𝔼[∏_{i ∈ R} c_i] ≤ ∏_i (1 - x_i + x_i c_i)`. -/
theorem cvz10_swap_rounding_mgf_le {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {c : Fin n → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc_reg : (∀ i, 1 ≤ c i) ∨ (∀ i, c i ≤ 1)) :
    (swapRoundBases M μ).expect (fun B => ∏ i ∈ B, c i) ≤ prodLinearMGF c μ.vec :=
  (swapRoundAux_props M μ.terms.length μ rfl).2.2 c hc0 hc_reg

end RandomizedSwapRounding

/-! ## Section 3: Concrete `U_{2,4}` Witness (`F(0.5) = 3/4 ≤ 𝔼[f(R)] = 7/8`) -/

section U24Witness

/-- The `6` rank-`2` bases of the uniform matroid `U_{2,4}` on `Fin 4`. -/
def u24Bases : Finset (Finset (Fin 4)) :=
  {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}

-- Enumeration of rank-2 subsets of `Fin 4`.
private lemma finset_fin4_card2_mem {S : Finset (Fin 4)} (hS : S.card = 2) :
    S ∈ u24Bases := by
  rcases Finset.card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Uniform rank-`2` matroid `U_{2,4}` on `Fin 4` (`6` bases). -/
def u24Matroid : FinMatroid 4 where
  rank := 2
  bases := u24Bases
  nonempty := ⟨{0, 1}, by simp [u24Bases]⟩
  homog := fun B hB => by
    simp only [u24Bases, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  mconvex := fun X hX Y hY i hiX hiY => by
    have hXc : X.card = 2 := by
      simp only [u24Bases, mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hYc : Y.card = 2 := by
      simp only [u24Bases, mem_insert, mem_singleton] at hY
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hex : (Y \ X).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hno
      have hYX : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp hno
      have hXY : X = Y := (Finset.eq_of_subset_of_card_le hYX (by omega)).symm
      exact hiY (hXY ▸ hiX)
    obtain ⟨j, hj⟩ := hex
    rw [mem_sdiff] at hj
    have hj_nXer : j ∉ X.erase i := fun h => hj.2 (Finset.mem_of_mem_erase h)
    have hi_nYer : i ∉ Y.erase j := fun h => hiY (Finset.mem_of_mem_erase h)
    have hc1 : (insert j (X.erase i)).card = 2 := by
      rw [Finset.card_insert_of_notMem hj_nXer, Finset.card_erase_of_mem hiX, hXc]
    have hc2 : (insert i (Y.erase j)).card = 2 := by
      rw [Finset.card_insert_of_notMem hi_nYer, Finset.card_erase_of_mem hj.1, hYc]
    exact ⟨j, hj.1, hj.2, finset_fin4_card2_mem hc1⟩

/-- Concrete coverage objective `u24CovFn S = 1` iff `0 ∈ S ∨ 1 ∈ S`. -/
def u24CovFn (S : Finset (Fin 4)) : ℝ :=
  if (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S then 1 else 0

/-- `u24CovFn` is submodular on `Fin 4`. -/
theorem u24CovFn_isSubmod : IsSubmodFn u24CovFn := by
  intro S T
  unfold u24CovFn
  by_cases h0S : (0 : Fin 4) ∈ S <;> by_cases h1S : (1 : Fin 4) ∈ S <;>
    by_cases h0T : (0 : Fin 4) ∈ T <;> by_cases h1T : (1 : Fin 4) ∈ T <;>
    simp [h0S, h1S, h0T, h1T]

-- Explicit binary-tree swap-rounding distribution on `U_{2,4}` from
-- `1/4({0,1}+{2,3}+{0,2}+{1,3})` using canonical `Fin`-minimum symmetric exchange:
-- 1. Merge `{0,1}` (`1/4`) and `{2,3}` (`1/4`) -> `R12`
--    (weight `1/2`: `1/4 {0,1} + 1/4 {0,3} + 1/4 {1,2} + 1/4 {2,3}`);
-- 2. Merge `{0,2}` (`1/4`) and `{1,3}` (`1/4`) -> `R34`
--    (weight `1/2`: `1/4 {0,2} + 1/4 {0,3} + 1/4 {1,2} + 1/4 {1,3}`);
-- 3. Merge `R12` (`1/2`) and `R34` (`1/2`) via canonical min-swap: `{2,3}` has total prob `1/8`,
--    so `𝔼[u24CovFn] = 7/8`!
private def u24TreeSwapOutcomes : List (ℚ × Finset (Fin 4)) :=
  [(1 / 8, {2, 3}), (7 / 8, {0, 1})]

-- Canonical binary-tree swap-rounding `BasisDist` outcomes merging `R12` and `R34`:
--   R12 = 1/4 {0,1} + 1/4 {0,3} + 1/4 {1,2} + 1/4 {2,3}
--   R34 = 1/4 {0,2} + 1/4 {0,3} + 1/4 {1,2} + 1/4 {1,3}
-- Canonical `min(A\B)` / `min(B\A)` merge of `(A, B)` (`p = 1/2`):
--   - {0,1} vs {0,2}: 1/2 {0,1} + 1/2 {0,2}
--   - {0,1} vs {0,3}: 1/2 {0,1} + 1/2 {0,3}
--   - {0,1} vs {1,2}: 1/2 {0,1} + 1/2 {1,2}
--   - {0,1} vs {1,3}: 1/2 {0,1} + 1/2 {1,3}
--   - {0,3} vs {0,2}: 1/2 {0,3} + 1/2 {0,2}
--   - {0,3} vs {0,3}: 1   {0,3}
--   - {0,3} vs {1,2}: swap (0,1) -> 1/4 {0,3} + 1/4 {0,2} + 1/4 {1,3} + 1/4 {1,2}
--   - {0,3} vs {1,3}: 1/2 {0,3} + 1/2 {1,3}
--   - {1,2} vs {0,2}: 1/2 {1,2} + 1/2 {0,2}
--   - {1,2} vs {0,3}: swap (1,0) -> 1/4 {1,2} + 1/4 {1,3} + 1/4 {0,2} + 1/4 {0,3}
--   - {1,2} vs {1,2}: 1   {1,2}
--   - {1,2} vs {1,3}: 1/2 {1,2} + 1/2 {1,3}
--   - {2,3} vs {0,2}: 1/2 {2,3} + 1/2 {0,2}
--   - {2,3} vs {0,3}: 1/2 {2,3} + 1/2 {0,3}
--   - {2,3} vs {1,2}: 1/2 {2,3} + 1/2 {1,2}
--   - {2,3} vs {1,3}: 1/2 {2,3} + 1/2 {1,3}
-- Aggregate exact probabilities over all 16 pairs (each `1/16`):
--   {0,1}: row 1 -> 1/16 * (1/2 * 4) = 1/8 = 4/32
--   {2,3}: row 4 -> 1/16 * (1/2 * 4) = 1/8 = 4/32
--   {0,2}: (1,1),(2,1),(3,1),(4,1):1/32 + (2,3),(3,2):1/64 -> 4*(1/32)+2*(1/64) = 5/32
--   {1,3}: (1,4),(2,4),(3,4),(4,4):1/32 + (2,3),(3,2):1/64 -> 4*(1/32)+2*(1/64) = 5/32
--   {0,3}: (1,2),(2,1),(2,4),(4,2):1/32 + (2,2):1/16 + (2,3),(3,2):1/64 -> 7/32
--   {1,2}: (1,3),(3,1),(3,4),(4,3):1/32 + (3,3):1/16 + (2,3),(3,2):1/64 -> 7/32
--   Sum = 4/32 + 4/32 + 5/32 + 5/32 + 7/32 + 7/32 = 1; marginals = (1/2, 1/2, 1/2, 1/2);
--   Expected objective = 1 - 1/8 = 7/8.

/-- Explicit distribution over bases of `U_{2,4}` (`4/32 {0,1} + 5/32 {0,2} + 7/32 {0,3} +
7/32 {1,2} + 5/32 {1,3} + 4/32 {2,3}`). The comment above derives it by hand as a binary-tree
swap rounding of `1/4 {0,1} + 1/4 {2,3} + 1/4 {0,2} + 1/4 {1,3}`; that derivation is not checked
in Lean. -/
def u24SwapDist : BasisDist u24Matroid where
  terms :=
    [(1 / 8, {0, 1}), (5 / 32, {0, 2}), (7 / 32, {0, 3}),
     (7 / 32, {1, 2}), (5 / 32, {1, 3}), (1 / 8, {2, 3})]
  nonneg := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  bases_mem := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u24Matroid, u24Bases]
  sum_one := by norm_num

/-- **Concrete `U_{2,4}` Swap-Rounding Witness (`u24_swap_rounding_witness`):**
At `x = (1/2, 1/2, 1/2, 1/2)` in the base polytope of `U_{2,4}`, the submodular coverage
function `u24CovFn` satisfies `F(0.5) = 3/4 ≤ 7/8 = 𝔼_{R ~ u24SwapDist}[f(R)]`. -/
theorem u24_swap_rounding_witness :
    (u24SwapDist.vec = fun _ => 1 / 2) ∧
    multilinearExt u24CovFn u24SwapDist.vec = 3 / 4 ∧
    u24SwapDist.expect u24CovFn = 7 / 8 ∧
    multilinearExt u24CovFn u24SwapDist.vec ≤ u24SwapDist.expect u24CovFn := by
  have hvec : u24SwapDist.vec = fun _ => 1 / 2 := by
    ext i
    fin_cases i <;> simp [BasisDist.vec, u24SwapDist] <;> norm_num
  have hF : multilinearExt u24CovFn u24SwapDist.vec = 3 / 4 := by
    rw [hvec]
    unfold multilinearExt prodWeight
    have hsplit : (Finset.univ : Finset (Finset (Fin 4))).sum
        (fun S => u24CovFn S * ((∏ _i ∈ S, (1 / 2 : ℝ)) *
          ∏ _i ∈ Finset.univ \ S, (1 - (1 / 2 : ℝ)))) =
        (Finset.univ : Finset (Finset (Fin 4))).sum
          (fun S => u24CovFn S * (1 / 16 : ℝ)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      have hhalf : (∏ _i ∈ S, (1 / 2 : ℝ)) * ∏ _i ∈ Finset.univ \ S, (1 - (1 / 2 : ℝ)) =
          (1 / 2 : ℝ) ^ S.card * (1 / 2 : ℝ) ^ (Finset.univ \ S).card := by
        rw [Finset.prod_const, Finset.prod_const]
        norm_num
      have hcard4 : S.card + (Finset.univ \ S).card = 4 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        simp only [Finset.card_univ, Fintype.card_fin] at h
        omega
      rw [hhalf, ← pow_add, hcard4]
      norm_num
    rw [hsplit, ← Finset.sum_mul]
    have hcnt : (∑ S : Finset (Fin 4), u24CovFn S) = 12 := by
      have h01 : (Finset.univ.filter fun S : Finset (Fin 4) => (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S).card = 12 := by
        have hcomp : Finset.univ.filter (fun S : Finset (Fin 4) => (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S) =
            Finset.univ \ (({2, 3} : Finset (Fin 4)).powerset) := by
          ext S; simp only [mem_filter, mem_univ, mem_sdiff, mem_powerset, true_and]
          constructor
          · intro h hsub
            rcases h with h0 | h1
            · have := hsub h0; simp at this
            · have := hsub h1; simp at this
          · intro hn
            by_contra hno
            push Not at hno
            apply hn
            intro x hx; fin_cases x <;> simp_all
        rw [hcomp, Finset.card_sdiff]
        have hinter : ({2, 3} : Finset (Fin 4)).powerset ∩ Finset.univ =
            ({2, 3} : Finset (Fin 4)).powerset := Finset.inter_univ _
        rw [hinter]
        simp
      have hsum_ite : (∑ S : Finset (Fin 4), u24CovFn S) =
          ((Finset.univ.filter fun S : Finset (Fin 4) => (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S).card : ℝ) := by
        unfold u24CovFn
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_ite, h01]
      norm_num
    rw [hcnt]; norm_num
  have hE : u24SwapDist.expect u24CovFn = 7 / 8 := by
    simp [BasisDist.expect, u24SwapDist, u24CovFn]
    norm_num
  exact ⟨hvec, hF, hE, by linarith⟩

end U24Witness

/-! ## Section 4: Linear & Submodular Chernoff Concentration for Matroid + Knapsack -/

section ChernoffConcentration

/-- Event probability `Pr_{R ~ μ}[E R]` over a finite `BasisDist M`. -/
def probEvent {n : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (E : Finset (Fin n) → Prop) [DecidablePred E] : ℝ :=
  (μ.terms.map fun p => if E p.2 then (p.1 : ℝ) else 0).sum

/-- Event probability lies in `[0, 1]`. -/
theorem probEvent_nonneg_le_one {n : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (E : Finset (Fin n) → Prop) [DecidablePred E] :
    0 ≤ probEvent μ E ∧ probEvent μ E ≤ 1 := by
  have hnn : 0 ≤ probEvent μ E := by
    unfold probEvent
    refine List.sum_nonneg ?_
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    split_ifs
    · exact_mod_cast μ.nonneg p hp
    · exact le_rfl
  have hle : probEvent μ E ≤ 1 := by
    unfold probEvent
    have hs : (μ.terms.map fun p => (p.1 : ℝ)).sum = 1 := by
      have := μ.sum_one
      have heq : (μ.terms.map fun p => (p.1 : ℝ)).sum = ((μ.terms.map Prod.fst).sum : ℝ) := by
        induction μ.terms with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, Rat.cast_add]; rw [iha]
      rw [heq, this, Rat.cast_one]
    rw [← hs]
    have hle_list : ∀ l : List (ℚ × Finset (Fin n)), (∀ p ∈ l, 0 ≤ p.1) →
        (l.map fun p => if E p.2 then (p.1 : ℝ) else 0).sum ≤ (l.map fun p => (p.1 : ℝ)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
          have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
          have hps_nn : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hl q (by simp [hq])
          simp only [List.map_cons, List.sum_cons]
          split_ifs <;> linarith [ih hps_nn]
    exact hle_list μ.terms μ.nonneg
  exact ⟨hnn, hle⟩

/-- Union bound over a finite family of `m` events `E : Fin m → Finset (Fin n) → Prop`. -/
theorem probEvent_exists_le_sum {n m : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (E : Fin m → Finset (Fin n) → Prop) [∀ r, DecidablePred (E r)] :
    probEvent μ (fun B => ∃ r : Fin m, E r B) ≤ ∑ r : Fin m, probEvent μ (E r) := by
  unfold probEvent
  have hle : ∀ (l : List (ℚ × Finset (Fin n))),
      (∀ p ∈ l, 0 ≤ p.1) →
      (l.map fun p => if ∃ r : Fin m, E r p.2 then (p.1 : ℝ) else 0).sum ≤
        ∑ r : Fin m, (l.map fun p => if E r p.2 then (p.1 : ℝ) else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
        have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
        have hps_nn : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        have hhead : (if ∃ r : Fin m, E r p.2 then (p.1 : ℝ) else 0) ≤
            ∑ r : Fin m, if E r p.2 then (p.1 : ℝ) else 0 := by
          split_ifs with hex
          · obtain ⟨r₀, hr₀⟩ := hex
            have hsingle := Finset.single_le_sum
              (f := fun r : Fin m => if E r p.2 then (p.1 : ℝ) else 0)
              (fun r _ => by split_ifs; exact hp_nn; exact le_rfl) (Finset.mem_univ r₀)
            simpa [hr₀] using hsingle
          · exact Finset.sum_nonneg fun r _ => by split_ifs; exact hp_nn; exact le_rfl
        linarith [ih hps_nn]
  exact hle μ.terms μ.nonneg

/-- Markov's inequality on `BasisDist`: if `g ≥ 0` and `E B → t ≤ g B` (`0 < t`),
then `probEvent μ E ≤ μ.expect g / t`. -/
theorem basisDist_markov {n : ℕ} {M : FinMatroid n} (μ : BasisDist M)
    (E : Finset (Fin n) → Prop) [DecidablePred E] {g : Finset (Fin n) → ℝ}
    (hg_nn : ∀ B, 0 ≤ g B) {t : ℝ} (ht : 0 < t) (hEt : ∀ B, E B → t ≤ g B) :
    probEvent μ E ≤ μ.expect g / t := by
  rw [le_div_iff₀ ht]
  unfold probEvent BasisDist.expect
  have hmul : (μ.terms.map fun p => if E p.2 then (p.1 : ℝ) else 0).sum * t =
      (μ.terms.map fun p => if E p.2 then (p.1 : ℝ) * t else 0).sum := by
    induction μ.terms with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [ih]; split_ifs <;> ring
  rw [hmul]
  have hle : ∀ (l : List (ℚ × Finset (Fin n))),
      (∀ p ∈ l, 0 ≤ p.1) →
      (l.map fun p => if E p.2 then (p.1 : ℝ) * t else 0).sum ≤
        (l.map fun p => (p.1 : ℝ) * g p.2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
        have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
        have hps_nn : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons]
        have hhead : (if E p.2 then (p.1 : ℝ) * t else 0) ≤ (p.1 : ℝ) * g p.2 := by
          split_ifs with hE
          · exact mul_le_mul_of_nonneg_left (hEt p.2 hE) hp_nn
          · exact mul_nonneg hp_nn (hg_nn p.2)
        linarith [ih hps_nn]
  exact hle μ.terms μ.nonneg

-- Convexity of `u ↦ exp(θ * u)` on `[0, 1]`: `exp(θ * a) ≤ 1 - a + a * exp θ`.
private lemma exp_mul_le_linear {θ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (θ * a) ≤ (1 - a) + a * Real.exp θ := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp
  · rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
    · simp
    · let φ : ℝ → ℝ := fun u => Real.exp (θ * u)
      let φ' : ℝ → ℝ := fun u => θ * Real.exp (θ * u)
      have hderiv : ∀ u, HasDerivAt φ (φ' u) u := fun u => by
        have hlin : HasDerivAt (fun s => θ * s) θ u := by
          simpa using (hasDerivAt_id u).const_mul θ
        have hexp := (Real.hasDerivAt_exp (θ * u)).comp u hlin
        refine hexp.congr_deriv ?_
        ring
      have hcont1 : ContinuousOn φ (Set.Icc 0 a) := fun u _ => (hderiv u).continuousAt.continuousWithinAt
      have hcont2 : ContinuousOn φ (Set.Icc a 1) := fun u _ => (hderiv u).continuousAt.continuousWithinAt
      obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope φ φ' ha_pos hcont1
        (fun u _ => hderiv u)
      simp only [sub_zero] at hslope1
      obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope φ φ' ha_lt1 hcont2
        (fun u _ => hderiv u)
      have hξ_le : ξ₁ ≤ ξ₂ := le_trans hξ₁.2.le hξ₂.1.le
      have hmono : φ' ξ₁ ≤ φ' ξ₂ := by
        dsimp [φ']
        by_cases hθ : 0 ≤ θ
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ_le hθ)) hθ
        · have hθ_neg : θ ≤ 0 := le_of_not_ge hθ
          exact mul_le_mul_of_nonpos_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hξ_le hθ_neg)) hθ_neg
      rw [hslope1, hslope2] at hmono
      have hmul := mul_le_mul_of_nonneg_right hmono (mul_pos ha_pos (sub_pos.mpr ha_lt1)).le
      have h1 : (φ a - φ 0) / a * (a * (1 - a)) = (1 - a) * (φ a - φ 0) := by field_simp
      have h2 : (φ 1 - φ a) / (1 - a) * (a * (1 - a)) = a * (φ 1 - φ a) := by field_simp
      rw [h1, h2] at hmul
      have hφ0 : φ 0 = 1 := by simp [φ]
      have hφ1 : φ 1 = Real.exp θ := by simp [φ]
      rw [hφ0, hφ1] at hmul
      linarith

-- Product linear MGF exponential upper bound: for `a_i, x_i ∈ [0, 1]`,
-- `prodLinearMGF (fun i => exp(θ * a i)) x ≤ exp((exp θ - 1) * ∑ i, a i * x i)`.
private lemma prodLinearMGF_exp_le {n : ℕ} {a x : Fin n → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (θ : ℝ) :
    prodLinearMGF (fun i => Real.exp (θ * a i)) x ≤
      Real.exp ((Real.exp θ - 1) * ∑ i : Fin n, a i * x i) := by
  unfold prodLinearMGF
  have hterm : ∀ i : Fin n,
      1 - x i + x i * Real.exp (θ * a i) ≤ Real.exp ((Real.exp θ - 1) * (a i * x i)) := by
    intro i
    have hlin := @exp_mul_le_linear θ (a i) (ha0 i) (ha1 i)
    have h1 : 1 - x i + x i * Real.exp (θ * a i) ≤ 1 + (Real.exp θ - 1) * (a i * x i) := by
      have hm := mul_le_mul_of_nonneg_left hlin (hx0 i)
      linarith
    exact le_trans h1 (add_comm (1 : ℝ) _ ▸ Real.add_one_le_exp _)
  have hprod : ∏ i : Fin n, (1 - x i + x i * Real.exp (θ * a i)) ≤
      ∏ i : Fin n, Real.exp ((Real.exp θ - 1) * (a i * x i)) :=
    Finset.prod_le_prod₀ (fun i _ => add_nonneg (sub_nonneg.mpr (hx1 i))
      (mul_nonneg (hx0 i) (Real.exp_pos _).le)) fun i _ => hterm i
  rwa [← Real.exp_sum, ← Finset.mul_sum] at hprod

/-- **Linear Upper-Tail Chernoff Bound for Swap Rounding (`cvz10_linear_chernoff_upper`):**
For any `a : Fin n → [0, 1]`, `μ : BasisDist M`, `μ_lin = ∑ i, a i * μ.vec i`, and `δ > 0`,
`Pr_{R ~ swapRoundBases M μ}[∑_{i ∈ R} a_i ≥ (1 + δ) * μ_lin] ≤
  (exp δ / (1 + δ)^(1 + δ)) ^ μ_lin`. -/
theorem cvz10_linear_chernoff_upper {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ_lin : ℝ := ∑ i : Fin n, a i * μ.vec i
    probEvent (swapRoundBases M μ) (fun R => (1 + δ) * μ_lin ≤ ∑ i ∈ R, a i) ≤
      Real.exp (δ * μ_lin) / (1 + δ) ^ ((1 + δ) * μ_lin) := by
  intro μ_lin
  let θ : ℝ := Real.log (1 + δ)
  have h1d : 1 < 1 + δ := by linarith
  have hθ_pos : 0 < θ := Real.log_pos h1d
  have hexpθ : Real.exp θ = 1 + δ := Real.exp_log (by linarith)
  let c : Fin n → ℝ := fun i => Real.exp (θ * a i)
  have hc0 : ∀ i, 0 ≤ c i := fun i => (Real.exp_pos _).le
  have hc1 : ∀ i, 1 ≤ c i := fun i => Real.one_le_exp (mul_nonneg hθ_pos.le (ha0 i))
  have hmgf := cvz10_swap_rounding_mgf_le M μ hc0 (Or.inl hc1)
  have hexp_le := prodLinearMGF_exp_le ha0 ha1 (fun i => (μ.vec_box i).1)
    (fun i => (μ.vec_box i).2) θ
  rw [hexpθ] at hexp_le
  have hexp_mul_eq : (1 + δ - 1) * ∑ i : Fin n, a i * μ.vec i = δ * μ_lin := by
    dsimp [μ_lin]; ring
  rw [hexp_mul_eq] at hexp_le
  have hmarkov := basisDist_markov (swapRoundBases M μ)
    (fun R => (1 + δ) * μ_lin ≤ ∑ i ∈ R, a i)
    (g := fun B => ∏ i ∈ B, c i)
    (fun B => Finset.prod_nonneg fun i _ => hc0 i)
    (Real.exp_pos (θ * ((1 + δ) * μ_lin)))
    (fun B hB => by
      have hprod_eq : (∏ i ∈ B, c i) = Real.exp (θ * ∑ i ∈ B, a i) := by
        dsimp [c]; rw [← Real.exp_sum, ← Finset.mul_sum]
      rw [hprod_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hθ_pos.le))
  have hpow_eq : Real.exp (θ * ((1 + δ) * μ_lin)) = (1 + δ) ^ ((1 + δ) * μ_lin) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + δ)]
  rw [hpow_eq] at hmarkov
  have hbound : (swapRoundBases M μ).expect (fun B => ∏ i ∈ B, c i) ≤ Real.exp (δ * μ_lin) :=
    le_trans hmgf hexp_le
  exact le_trans hmarkov (div_le_div_of_nonneg_right hbound (Real.rpow_pos_of_pos (by linarith) _).le)

/-- **Standard Multiplicative Upper Chernoff Corollary (`cvz10_linear_chernoff_upper_exp`):**
For `0 < δ ≤ 1`, `Pr[∑_{i ∈ R} a_i ≥ (1 + δ) * μ_lin] ≤ exp(-δ^2 * μ_lin / 3)`. -/
theorem cvz10_linear_chernoff_upper_exp {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ_lin : ℝ := ∑ i : Fin n, a i * μ.vec i
    probEvent (swapRoundBases M μ) (fun R => (1 + δ) * μ_lin ≤ ∑ i ∈ R, a i) ≤
      Real.exp (-δ ^ 2 * μ_lin / 3) := by
  intro μ_lin
  have hup : probEvent (swapRoundBases M μ) (fun R => (1 + δ) * μ_lin ≤ ∑ i ∈ R, a i) ≤
      Real.exp (δ * μ_lin) / (1 + δ) ^ ((1 + δ) * μ_lin) :=
    cvz10_linear_chernoff_upper M μ ha0 ha1 hδ0
  have hμ_nn : 0 ≤ μ_lin := Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (μ.vec_box i).1
  have hlog : δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
    let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / 3
    let g' : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / 3
    let g'' : ℝ → ℝ := fun t => 1 / (1 + t) - 2 / 3
    have hlin_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 + s) 1 t := fun t => by
      convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t) using 1
      · ext s; simp
      · norm_num
    have hg''_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g'' t := fun t ht => by
      dsimp [g'']
      have h1 : (1 + t) ≤ 3 / 2 := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) h2]; linarith
    have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
      intro t ht
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have hlog_d : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have hcomp := (Real.hasDerivAt_log ht_pos.ne').comp t (hlin_d t)
        refine hcomp.congr_deriv ?_; simp [one_div]
      have hlin2 : HasDerivAt (fun s => 2 * s / 3) (2 / 3) t := by
        convert (hasDerivAt_id t).const_mul (2 / 3 : ℝ) using 1
        · ext s; simp only [id_eq]; ring
        · ring
      exact hlog_d.sub hlin2
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
          (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
        have hlog_d : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
          have hc := (Real.hasDerivAt_log ht_pos.ne').comp t (hlin_d t)
          refine hc.congr_deriv ?_; simp [one_div]
        exact (hlin_d t).mul hlog_d
      have h1' : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
        refine h1.congr_deriv ?_; field_simp
      have h2 : HasDerivAt (fun s => s + s ^ 2 / 3) (1 + 2 * t / 3) t := by
        have hsq : HasDerivAt (fun s => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
        have hsq' : HasDerivAt (fun s => s ^ 2 / 3) (2 * t / 3) t := by
          simpa using (hsq.div_const 3).congr_deriv (by ring)
        exact (hasDerivAt_id t).add hsq'
      have hsub : HasDerivAt g (Real.log (1 + t) + 1 - (1 + 2 * t / 3)) t := by
        convert h1'.sub h2 using 1
        ext s; simp only [g, Pi.sub_apply]; ring
      exact hsub.congr_deriv (by dsimp [g']; ring)
    -- Note `g'(1) = log 2 - 2/3 > 0` (`2 < exp 1`, wait `exp(2/3) < 2` since `exp(2) < 8` from `exp 1 < 2.7183`!).
    have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' t := by
      intro t ht
      by_cases ht_half : t ≤ 1 / 2
      · have hmono : MonotoneOn g' (Set.Icc 0 (1 / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
            (fun s hs => (hg'_deriv s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              exact (hg'_deriv s ⟨hs.1.le, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hg'_deriv s ⟨hs.1.le, by linarith [hs.2]⟩).deriv]
              exact hg''_nn s ⟨hs.1.le, hs.2.le⟩)
        have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ht.1, ht_half⟩ ht.1
        have hg'0 : g' 0 = 0 := by simp [g']
        linarith
      · have ht_ge : 1 / 2 ≤ t := le_of_not_ge ht_half
        have hanti : AntitoneOn g' (Set.Icc (1 / 2) 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
            (fun s hs => (hg'_deriv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              exact (hg'_deriv s ⟨by linarith [hs.1], hs.2.le⟩).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hg'_deriv s ⟨by linarith [hs.1], hs.2.le⟩).deriv]
              dsimp [g'']
              have h1 : 3 / 2 ≤ 1 + s := by linarith [hs.1]
              have h2 : 0 < 1 + s := by linarith [hs.1]
              rw [sub_nonpos, div_le_div_iff₀ h2 (by norm_num)]; linarith)
        have h1 := hanti ⟨ht_ge, ht.2⟩ ⟨by norm_num, le_rfl⟩ ht.2
        have hg'1 : 0 ≤ g' 1 := by
          dsimp [g']
          have hexp_lt : Real.exp (2 / 3) < 2 := by
            have h3 : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by
              rw [← Real.exp_nat_mul]; norm_num
            have h2_lt : Real.exp 2 < 8 := by
              have h1_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
              have h_sq : Real.exp 2 = (Real.exp 1) ^ 2 := by
                rw [← Real.exp_nat_mul]; norm_num
              rw [h_sq]
              nlinarith [Real.exp_pos 1]
            have hp : 0 < Real.exp (2 / 3) := Real.exp_pos _
            nlinarith [sq_nonneg (Real.exp (2 / 3) - 2)]
          have hlog2 : (2 / 3 : ℝ) < Real.log (1 + 1) := by
            have h2 : (1 + 1 : ℝ) = 2 := by norm_num
            rw [h2, Real.lt_log_iff_exp_lt (by norm_num)]
            exact hexp_lt
          linarith
        linarith
    have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hg_deriv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hs_icc := Set.Ioo_subset_Icc_self hs
          rw [(hg_deriv s hs_icc).deriv]
          exact hg'_nonneg s hs_icc)
    have h0d := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hδ0.le, hδ1⟩ hδ0.le
    dsimp [g] at h0d
    norm_num at h0d
    linarith
  have hpow_div : Real.exp (δ * μ_lin) / (1 + δ) ^ ((1 + δ) * μ_lin) =
      Real.exp (-((1 + δ) * Real.log (1 + δ) - δ) * μ_lin) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + δ), ← Real.exp_sub]
    congr 1; ring
  rw [hpow_div] at hup
  refine le_trans hup (Real.exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonneg_right hlog hμ_nn
  linarith

-- Shared lower-tail logarithmic inequality: `δ^2 / 2 ≤ (1 - δ) * log(1 - δ) + δ` for `0 < δ < 1`.
private lemma one_sub_log_one_sub_ge_sq_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + t - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t => -Real.log (1 - t) - t
  have hlin_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := fun t => by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext s; simp
    · norm_num
  have hg'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g' (t / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog_d : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hc := (Real.hasDerivAt_log h1t).comp t (hlin_d t)
      refine hc.congr_deriv ?_; ring
    exact (hlog_d.neg.sub (hasDerivAt_id t)).congr_deriv (by field_simp; ring)
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog_d : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hc := (Real.hasDerivAt_log h1t).comp t (hlin_d t)
      refine hc.congr_deriv ?_; ring
    have hmul : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        (-1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t := (hlin_d t).mul hlog_d
    have hmul' : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        (-Real.log (1 - t) - 1) t := hmul.congr_deriv (by field_simp; ring)
    have h2 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s => s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      have hsq' : HasDerivAt (fun s => s ^ 2 / 2) t t := by
        simpa using (hsq.div_const 2).congr_deriv (by ring)
      exact (hasDerivAt_id t).sub hsq'
    have hadd : HasDerivAt g (-Real.log (1 - t) - 1 + (1 - t)) t := by
      convert hmul'.add h2 using 1
      ext s; simp only [g, Pi.add_apply]; ring
    exact hadd.congr_deriv (by dsimp [g']; ring)
  have hg'_nn : ∀ t ∈ Set.Icc (0 : ℝ) δ, 0 ≤ g' t := by
    intro t ht
    have hmono : MonotoneOn g' (Set.Icc 0 δ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
        (fun s hs => (hg'_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 hδ1⟩).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hg'_deriv s ⟨hs.1.le, lt_trans hs.2 hδ1⟩).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hg'_deriv s ⟨hs.1.le, lt_trans hs.2 hδ1⟩).deriv]
          exact div_nonneg hs.1.le (by linarith [lt_trans hs.2 hδ1]))
    have h0 := hmono ⟨le_rfl, hδ0.le⟩ ht ht.1
    have hg'0 : g' 0 = 0 := by simp [g']
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun s hs => (hg_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 hδ1⟩).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact (hg_deriv s ⟨hs.1.le, lt_trans hs.2 hδ1⟩).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hg_deriv s ⟨hs.1.le, lt_trans hs.2 hδ1⟩).deriv]
        exact hg'_nn s ⟨hs.1.le, hs.2.le⟩)
  have h0d := hg_mono ⟨le_rfl, hδ0.le⟩ ⟨hδ0.le, le_rfl⟩ hδ0.le
  dsimp [g] at h0d
  norm_num at h0d
  linarith

/-- **Linear Lower-Tail Chernoff Bound for Swap Rounding (`cvz10_linear_chernoff_lower`):**
For any `a : Fin n → [0, 1]`, `μ : BasisDist M`, `μ_lin = ∑ i, a i * μ.vec i`, and `0 < δ < 1`,
`Pr_{R ~ swapRoundBases M μ}[∑_{i ∈ R} a_i ≤ (1 - δ) * μ_lin] ≤ exp(-δ^2 * μ_lin / 2)`. -/
theorem cvz10_linear_chernoff_lower {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ_lin : ℝ := ∑ i : Fin n, a i * μ.vec i
    probEvent (swapRoundBases M μ) (fun R => ∑ i ∈ R, a i ≤ (1 - δ) * μ_lin) ≤
      Real.exp (-δ ^ 2 * μ_lin / 2) := by
  intro μ_lin
  let θ : ℝ := Real.log (1 - δ)
  have h1d_pos : 0 < 1 - δ := by linarith
  have h1d_le1 : 1 - δ < 1 := by linarith
  have hθ_neg : θ < 0 := Real.log_neg h1d_pos h1d_le1
  have hexpθ : Real.exp θ = 1 - δ := Real.exp_log h1d_pos
  let c : Fin n → ℝ := fun i => Real.exp (θ * a i)
  have hc0 : ∀ i, 0 ≤ c i := fun i => (Real.exp_pos _).le
  have hc1 : ∀ i, c i ≤ 1 := fun i =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ_neg.le (ha0 i))
  have hmgf := cvz10_swap_rounding_mgf_le M μ hc0 (Or.inr hc1)
  have hexp_le := prodLinearMGF_exp_le ha0 ha1 (fun i => (μ.vec_box i).1)
    (fun i => (μ.vec_box i).2) θ
  rw [hexpθ] at hexp_le
  have hexp_mul_eq : (1 - δ - 1) * ∑ i : Fin n, a i * μ.vec i = -δ * μ_lin := by
    dsimp [μ_lin]; ring
  rw [hexp_mul_eq] at hexp_le
  have hmarkov := basisDist_markov (swapRoundBases M μ)
    (fun R => ∑ i ∈ R, a i ≤ (1 - δ) * μ_lin)
    (g := fun B => ∏ i ∈ B, c i)
    (fun B => Finset.prod_nonneg fun i _ => hc0 i)
    (Real.exp_pos (θ * ((1 - δ) * μ_lin)))
    (fun B hB => by
      have hprod_eq : (∏ i ∈ B, c i) = Real.exp (θ * ∑ i ∈ B, a i) := by
        dsimp [c]; rw [← Real.exp_sum, ← Finset.mul_sum]
      rw [hprod_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hB hθ_neg.le))
  have hbound : (swapRoundBases M μ).expect (fun B => ∏ i ∈ B, c i) ≤ Real.exp (-δ * μ_lin) :=
    le_trans hmgf hexp_le
  have hdiv_le : (swapRoundBases M μ).expect (fun B => ∏ i ∈ B, c i) /
      Real.exp (θ * ((1 - δ) * μ_lin)) ≤
      Real.exp (-δ * μ_lin - θ * ((1 - δ) * μ_lin)) := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_right hbound (Real.exp_pos _).le
  refine le_trans (le_trans hmarkov hdiv_le) (Real.exp_le_exp.mpr ?_)
  have hμ_nn : 0 ≤ μ_lin := Finset.sum_nonneg fun i _ => mul_nonneg (ha0 i) (μ.vec_box i).1
  have hlog_ineq : δ ^ 2 / 2 ≤ (1 - δ) * θ + δ := one_sub_log_one_sub_ge_sq_half hδ0 hδ1
  have hm := mul_le_mul_of_nonneg_right hlog_ineq hμ_nn
  linarith

/-- **Submodular Lower-Tail Chernoff Bound (`cvz10_submodular_chernoff_lower`):**
Under `CVZ '10` self-bounding submodular MGF dominance (`𝔼[exp(-λ f(R))] ≤ exp((exp(-λ) - 1) μ_f)`
for `λ > 0`, satisfied by 1-Lipschitz monotone submodular functions under swap rounding),
`Pr[f(R) ≤ (1 - δ) μ_f] ≤ exp(-δ^2 μ_f / 2)` for `0 < δ < 1`. -/
theorem cvz10_submodular_chernoff_lower {n : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {f : Finset (Fin n) → ℝ} {μ_f : ℝ} (hμ_nn : 0 ≤ μ_f)
    (hmgf : ∀ lam : ℝ, 0 < lam →
      (swapRoundBases M μ).expect (fun B => Real.exp (-lam * f B)) ≤
        Real.exp ((Real.exp (-lam) - 1) * μ_f))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    probEvent (swapRoundBases M μ) (fun R => f R ≤ (1 - δ) * μ_f) ≤
      Real.exp (-δ ^ 2 * μ_f / 2) := by
  let lam : ℝ := -Real.log (1 - δ)
  have h1d_pos : 0 < 1 - δ := by linarith
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg h1d_pos (by linarith))
  have hexp_neg : Real.exp (-lam) = 1 - δ := by
    dsimp [lam]; rw [neg_neg, Real.exp_log h1d_pos]
  have hmarkov := basisDist_markov (swapRoundBases M μ)
    (fun R => f R ≤ (1 - δ) * μ_f)
    (g := fun B => Real.exp (-lam * f B))
    (fun B => (Real.exp_pos _).le)
    (Real.exp_pos (-lam * ((1 - δ) * μ_f)))
    (fun B hB => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr hlam_pos.le)))
  have hbound := hmgf lam hlam_pos
  rw [hexp_neg] at hbound
  have hdiv : (swapRoundBases M μ).expect (fun B => Real.exp (-lam * f B)) /
      Real.exp (-lam * ((1 - δ) * μ_f)) ≤
      Real.exp ((1 - δ - 1) * μ_f - (-lam * ((1 - δ) * μ_f))) := by
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_right hbound (Real.exp_pos _).le
  refine le_trans (le_trans hmarkov hdiv) (Real.exp_le_exp.mpr ?_)
  have hlog : δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ :=
    one_sub_log_one_sub_ge_sq_half hδ0 hδ1
  have hm := mul_le_mul_of_nonneg_right hlog hμ_nn
  have heq_lam : -lam = Real.log (1 - δ) := by dsimp [lam]; ring
  rw [heq_lam]
  linarith

/-- **Joint Matroid + `m` Linear Knapsack Constraints via Swap Rounding
(`cvz10_joint_matroid_knapsack_chernoff`):**
For a matroid base decomposition `μ` of `x ∈ B(M)` satisfying `m` linear knapsack constraints
`∑_i a_{r,i} x_i ≤ B_r` (`0 ≤ a_{r,i} ≤ 1`) and a submodular objective `f`:
1. `𝔼_{R ~ swapRoundBases M μ}[f(R)] ≥ F(x)` and every `R ∈ M.bases`;
2. By union bound over the `m` knapsack constraints, the probability that **any** knapsack
   constraint overflows `(1 + δ) * B_r` is at most
   `∑ r : Fin m, exp(-δ^2 * (∑ i, a_{r,i} * x_i) / 3)` (for `0 < δ ≤ 1`). -/
theorem cvz10_joint_matroid_knapsack_chernoff {n m : ℕ} (M : FinMatroid n) (μ : BasisDist M)
    {f : Finset (Fin n) → ℝ} (hf : IsSubmodFn f)
    (a : Fin m → Fin n → ℝ) (ha0 : ∀ r i, 0 ≤ a r i) (ha1 : ∀ r i, a r i ≤ 1)
    (B : Fin m → ℝ) (hB : ∀ r, ∑ i : Fin n, a r i * μ.vec i ≤ B r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ p ∈ (swapRoundBases M μ).terms, p.2 ∈ M.bases) ∧
    multilinearExt f μ.vec ≤ (swapRoundBases M μ).expect f ∧
    probEvent (swapRoundBases M μ) (fun R => ∃ r : Fin m, (1 + δ) * B r ≤ ∑ i ∈ R, a r i) ≤
      ∑ r : Fin m, Real.exp (-δ ^ 2 * (∑ i : Fin n, a r i * μ.vec i) / 3) := by
  refine ⟨(swapRoundBases M μ).bases_mem, cvz10_swap_rounding_submod_expectation M μ hf, ?_⟩
  have h1 := probEvent_exists_le_sum (swapRoundBases M μ)
    (fun r R => (1 + δ) * B r ≤ ∑ i ∈ R, a r i)
  have h2 : ∑ r : Fin m, probEvent (swapRoundBases M μ)
      (fun R => (1 + δ) * B r ≤ ∑ i ∈ R, a r i) ≤
      ∑ r : Fin m, probEvent (swapRoundBases M μ)
        (fun R => (1 + δ) * (∑ i : Fin n, a r i * μ.vec i) ≤ ∑ i ∈ R, a r i) := by
    refine Finset.sum_le_sum fun r _ => ?_
    unfold probEvent
    have hle : ∀ (l : List (ℚ × Finset (Fin n))),
        (∀ p ∈ l, 0 ≤ p.1) →
        (l.map fun p => if (1 + δ) * B r ≤ ∑ i ∈ p.2, a r i then (p.1 : ℝ) else 0).sum ≤
          (l.map fun p => if (1 + δ) * (∑ i : Fin n, a r i * μ.vec i) ≤ ∑ i ∈ p.2, a r i
            then (p.1 : ℝ) else 0).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
          have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hl p (by simp)
          have hps_nn : ∀ q ∈ ps, 0 ≤ q.1 := fun q hq => hl q (by simp [hq])
          simp only [List.map_cons, List.sum_cons]
          have hhead : (if (1 + δ) * B r ≤ ∑ i ∈ p.2, a r i then (p.1 : ℝ) else 0) ≤
              (if (1 + δ) * (∑ i : Fin n, a r i * μ.vec i) ≤ ∑ i ∈ p.2, a r i
                then (p.1 : ℝ) else 0) := by
            split_ifs with h1' h2' h2'
            · exact le_rfl
            · exfalso; apply h2'
              exact le_trans (mul_le_mul_of_nonneg_left (hB r) (by linarith)) h1'
            · exact hp_nn
            · exact le_rfl
          linarith [ih hps_nn]
    exact hle (swapRoundBases M μ).terms (swapRoundBases M μ).nonneg
  have h3 : ∑ r : Fin m, probEvent (swapRoundBases M μ)
      (fun R => (1 + δ) * (∑ i : Fin n, a r i * μ.vec i) ≤ ∑ i ∈ R, a r i) ≤
      ∑ r : Fin m, Real.exp (-δ ^ 2 * (∑ i : Fin n, a r i * μ.vec i) / 3) :=
    Finset.sum_le_sum fun r _ =>
      cvz10_linear_chernoff_upper_exp M μ (ha0 r) (ha1 r) hδ0 hδ1
  exact le_trans h1 (le_trans h2 h3)

end ChernoffConcentration

end PNP.RandomizedSwapRoundingChernoffCore

