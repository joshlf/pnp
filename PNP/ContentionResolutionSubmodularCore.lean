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
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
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
import PNP.DughmiVondrakSubmodularTruthfulLB

/-!
# `(b, c)`-Contention Resolution Schemes, Matroid Intersection, & Submodular Welfare

This module formalizes Chekuri–Vondrák–Zenklusen `'14` Contention Resolution Schemes (`CRSs`),
their matroid and `k`-matroid intersection instantiations, and Vondrák `'08` `(1 - 1/e)`
submodular welfare maximization:

1. **Product Bernoulli Sampling, Multilinear Extension, & Harris–FKG (`Section 1`):**
   - Defines product weights `prodWeightOn U x S` and `prodWeight x S`, the multilinear
     extension `multilinearExt f x`, and proves the exact Harris–FKG positive-correlation
     inequality for antitone functions (`harris_fkg_antitone`) and its `k`-fold product extension
     (`harris_fkg_antitone_prod`).
2. **`(b, c)`-Contention Resolution Schemes (`CVZ '14`, `doi:10.1137/110839655`) (`Section 2`):**
   - Defines `IsDownClosedFamily`, `CRScheme`, conditional acceptance `acceptCond`, marginal
     acceptance `marginalAccept`, active conditional acceptance `condAcceptProb`, `IsMonotoneCRS`,
     and `IsBCContentionResolutionScheme`.
   - Proves the main `CVZ '14` monotone CRS submodular rounding theorem
     (`cvz14_monotone_crs_submod_rounding`): for any nonnegative monotone submodular `f` and
     monotone `(b, c)`-CRS `π`, `c * F(b · x) ≤ 𝔼_{R ~ b·x}[𝔼_{I ~ π(R)}[f(I)]]`.
3. **Monotone `(b, (1 - e^{-b})/b)` Matroid CRS & Concrete `U_{1,3}` Witness (`Section 3`):**
   - Defines `FinMatroid.rankOf`, `FinMatroid.spanOf`, and `matroidGreedy`, proving exact
     antitonicity (`matroidGreedy_antitone`), Edmonds's greedy Abel-summation identity, the
     integrating-factor expected-rank bound `𝔼_{R ~ b·x}[rank(R ∩ S)] ≥ (1 - e^{-b}) ∑_{i ∈ S} x_i`,
     and—via finite-dimensional Hahn–Banach separation (`geometric_hahn_banach_compact_closed`)—the
     existence of a monotone `(b, (1 - e^{-b})/b)`-CRS for every `FinMatroid n`
     (`cvz14_matroid_monotone_crs_exists`).
   - Exhibits the concrete `U_{1,3}` uniform-matroid witness at `b = 1/2` (`u13UniformCRS_witness`),
     proving `condAcceptProb = 91/108 ≥ 2(1 - exp (-1/2))`.
4. **`k`-Matroid Intersection CRS Composition (`Section 4`):**
   - Defines `composeCRS` (independent intersection across `k` monotone `(b, c_m)`-CRSes),
     proving `composeCRS_isMonotone`, `composeCRS_isBC`, `cvz14_k_matroid_crs_approx`, and
     `cvz14_k_matroid_exp_approx` (`((1 - e^{-b})/b)^k`).
5. **Vondrák `'08` `(1 - 1/e)` Submodular Welfare Approximation (`Section 5`):**
   - Proves the continuous greedy bound along any trajectory satisfying `VondrakCGTrajectory`
     (`vondrak08_monotone_cg_one_sub_inv_exp`) and exact independent per-item rounding
     (`welfarePerItemDist`, `welfarePerItemDist_expect_eq`), yielding
     `vondrak08_submodular_welfare_approx` over `Alloc m n` and `socialWelfare` from
     `DughmiVondrakSubmodularTruthfulLB` / `DobzinskiTaxationCommunicationEquivCore`.
   - Scope: `VondrakCGTrajectory` is a hypothesis; this module does not construct a trajectory.
     Discretized continuous greedy algorithms with explicit error terms are formalized in the
     projects credited below.

## References & Prior Art

- Chandra Chekuri, Jan Vondrák, and Rico Zenklusen (`CVZ '14`), *"Submodular Function
  Maximization via the Multilinear Relaxation and Contention Resolution Schemes"*,
  *SIAM J. Comput.* 43(6):1831–1879, 2014, `doi:10.1137/110839655`.
- Jan Vondrák (`Vondrák '08`), *"Optimal approximation for the submodular welfare problem in
  the value oracle model"*, *STOC 2008*, pp. 67–74, `doi:10.1145/1374376.1374389`.
- Acknowledgments to related formalization efforts: `https://github.com/cslib-community/cslib-frontier`
  (`ContinuousGreedy.lean`, `DoubleGreedy.lean`, `PipageRounding.lean`, `KnapsackGreedy.lean`,
  `Query/Submodular/LowerBound.lean`), `https://github.com/google-deepmind/formal-papers`
  (`ContinuousGreedy.lean`, `FeigeThreshold.lean`), and `https://github.com/facebookresearch/atlas-lean`
  (`WantedExt/Complexity/NPComplete/MaximumCoverageWanted.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ContentionResolutionSubmodularCore

open scoped BigOperators
open Finset
open PNP.BrandenHuhLorentzianCore (FinMatroid)
open PNP.DressWenzel92ValuatedMatroidCore (finMatroid_indep_augment)
open PNP.DobzinskiTaxationCommunicationEquivCore (Valuation Alloc socialWelfare)

/-! ## Section 1: Product Bernoulli Sampling, Multilinear Extension, & Harris–FKG -/

section ProductBernoulliAndFKG

/-- Product Bernoulli probability weight on an active coordinate subset `U : Finset (Fin n)`. -/
def prodWeightOn {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, x i) * (∏ i ∈ U \ S, (1 - x i))

/-- Full-universe product Bernoulli probability weight `∏_{i ∈ S} x_i ∏_{i ∉ S} (1 - x_i)`. -/
def prodWeight {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  prodWeightOn Finset.univ x S

/-- Expectation of `g : Finset (Fin n) → ℝ` under product Bernoulli sampling restricted to `U`. -/
def expectProdOn {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ) (g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, g S * prodWeightOn U x S

/-- Expectation of `g : Finset (Fin n) → ℝ` under full product Bernoulli `R ~ x`. -/
def expectProd {n : ℕ} (x : Fin n → ℝ) (g : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), g S * prodWeight x S

/-- Multilinear extension `F(x) = 𝔼_{R ~ x}[f(R)]`. -/
def multilinearExt {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  expectProd x f

/-- Nonnegativity predicate for set functions `f : Finset (Fin n) → ℝ`. -/
def IsNonnegFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 ≤ f S

/-- Monotonicity predicate `S ⊆ T → f S ≤ f T`. -/
def IsMonotoneFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → f S ≤ f T

/-- Antitonicity predicate `S ⊆ T → g T ≤ g S`. -/
def IsAntitoneFn {n : ℕ} (g : Finset (Fin n) → ℝ) : Prop :=
  ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → g T ≤ g S

/-- Submodularity predicate `f(S ∪ T) + f(S ∩ T) ≤ f S + f T`. -/
def IsSubmodFn {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- Bundled nonnegativity, monotonicity, and submodularity predicate. -/
def IsNonnegMonotoneSubmod {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  IsNonnegFn f ∧ IsMonotoneFn f ∧ IsSubmodFn f

/-- Marginal gain `f(insert i S) - f S` of adding `i` to `S`. -/
def marginalGain {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  f (insert i S) - f S

/-- Every `prodWeightOn U x S` is nonnegative when `x_i ∈ [0, 1]` on `U`. -/
lemma prodWeightOn_nonneg {n : ℕ} {U : Finset (Fin n)} {x : Fin n → ℝ}
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    {S : Finset (Fin n)} (hS : S ⊆ U) :
    0 ≤ prodWeightOn U x S := by
  unfold prodWeightOn
  refine mul_nonneg (Finset.prod_nonneg fun i hi => hx0 i (hS hi))
    (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hx1 i (Finset.mem_sdiff.mp hi).1))

/-- Full-universe product weights are nonnegative when `x ∈ [0, 1]^n`. -/
lemma prodWeight_nonneg {n : ℕ} {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (S : Finset (Fin n)) : 0 ≤ prodWeight x S :=
  prodWeightOn_nonneg (fun i _ => hx0 i) (fun i _ => hx1 i) (Finset.subset_univ S)

/-- `expectProdOn Finset.univ` coincides with `expectProd`. -/
lemma expectProdOn_univ {n : ℕ} (x : Fin n → ℝ) (g : Finset (Fin n) → ℝ) :
    expectProdOn Finset.univ x g = expectProd x g := by
  unfold expectProdOn expectProd prodWeight
  rw [Finset.powerset_univ]

/-- Conditioning split for `expectProdOn (insert e U)` (`e ∉ U`). -/
lemma expectProdOn_insert {n : ℕ} {U : Finset (Fin n)} {e : Fin n} (he : e ∉ U)
    (x : Fin n → ℝ) (g : Finset (Fin n) → ℝ) :
    expectProdOn (insert e U) x g =
      x e * expectProdOn U x (fun S => g (insert e S)) +
        (1 - x e) * expectProdOn U x g := by
  unfold expectProdOn
  rw [Finset.powerset_insert, Finset.sum_union]
  · have himg : (U.powerset.image (insert e)).sum (fun S => g S * prodWeightOn (insert e U) x S) =
        x e * (U.powerset.sum fun S => g (insert e S) * prodWeightOn U x S) := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have heS : e ∉ S := fun h => he (Finset.mem_powerset.mp hS h)
        have hsdiff : insert e U \ insert e S = U \ S := by
          ext k; by_cases hke : k = e <;> simp [hke, he, heS]
        unfold prodWeightOn
        rw [Finset.prod_insert heS, hsdiff]
        ring
      · intro S₁ hS₁ S₂ hS₂ hEq
        have he₁ : e ∉ S₁ := fun h => he (Finset.mem_powerset.mp hS₁ h)
        have he₂ : e ∉ S₂ := fun h => he (Finset.mem_powerset.mp hS₂ h)
        simpa [Finset.erase_insert he₁, Finset.erase_insert he₂] using congrArg (fun T => T.erase e) hEq
    have hrest : (U.powerset.sum fun S => g S * prodWeightOn (insert e U) x S) =
        (1 - x e) * (U.powerset.sum fun S => g S * prodWeightOn U x S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have heUS : e ∈ insert e U \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self e U, fun h => he (Finset.mem_powerset.mp hS h)⟩
      have hsdiff : (insert e U \ S).erase e = U \ S := by
        ext k; by_cases hke : k = e <;> simp [hke, he]
      unfold prodWeightOn
      rw [← Finset.mul_prod_erase (insert e U \ S) (fun i => 1 - x i) heUS, hsdiff]
      ring
    rw [himg, hrest, add_comm]
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
    exact he (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self e T))

/-- Sum of product weights over `U.powerset` equals `1`. -/
lemma expectProdOn_one {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ) :
    expectProdOn U x (fun _ => 1) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [expectProdOn, prodWeightOn]
  | @insert e U he ih =>
      rw [expectProdOn_insert he]
      simp only [ih]
      ring

/-- Full-universe product weights sum to `1`. -/
lemma prodWeight_sum_one {n : ℕ} (x : Fin n → ℝ) :
    ∑ S : Finset (Fin n), prodWeight x S = 1 := by
  have h := expectProdOn_one (Finset.univ : Finset (Fin n)) x
  simpa [expectProdOn_univ, expectProd] using h

/-- Linearity of `expectProdOn`. -/
lemma expectProdOn_add {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ)
    (g₁ g₂ : Finset (Fin n) → ℝ) :
    expectProdOn U x (fun S => g₁ S + g₂ S) =
      expectProdOn U x g₁ + expectProdOn U x g₂ := by
  unfold expectProdOn
  simp only [add_mul, Finset.sum_add_distrib]

/-- Scalar linearity of `expectProdOn`. -/
lemma expectProdOn_const_mul {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ) (c : ℝ)
    (g : Finset (Fin n) → ℝ) :
    expectProdOn U x (fun S => c * g S) = c * expectProdOn U x g := by
  unfold expectProdOn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

/-- Pointwise monotonicity of `expectProdOn`. -/
lemma expectProdOn_mono {n : ℕ} {U : Finset (Fin n)} {x : Fin n → ℝ}
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    {g₁ g₂ : Finset (Fin n) → ℝ} (hle : ∀ S ⊆ U, g₁ S ≤ g₂ S) :
    expectProdOn U x g₁ ≤ expectProdOn U x g₂ := by
  unfold expectProdOn
  refine Finset.sum_le_sum fun S hS => ?_
  have hSsub := Finset.mem_powerset.mp hS
  exact mul_le_mul_of_nonneg_right (hle S hSsub) (prodWeightOn_nonneg hx0 hx1 hSsub)

/-- Pointwise monotonicity of `expectProd`. -/
lemma expectProd_mono {n : ℕ} {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {g₁ g₂ : Finset (Fin n) → ℝ} (hle : ∀ S, g₁ S ≤ g₂ S) :
    expectProd x g₁ ≤ expectProd x g₂ := by
  rw [← expectProdOn_univ, ← expectProdOn_univ]
  exact expectProdOn_mono (fun i _ => hx0 i) (fun i _ => hx1 i) (fun S _ => hle S)

/-- Antitonicity is preserved by inserting a fixed element `e`. -/
private lemma isAntitone_insert {n : ℕ} (e : Fin n) {g : Finset (Fin n) → ℝ}
    (hg : IsAntitoneFn g) : IsAntitoneFn (fun S => g (insert e S)) :=
  fun _ _ hST => hg (Finset.insert_subset_insert e hST)

/-- Antitonicity is preserved under product expectation over `U` when `e ∉ U`. -/
private lemma expectProdOn_insert_le_self {n : ℕ} {U : Finset (Fin n)} {e : Fin n}
    {x : Fin n → ℝ} (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    {g : Finset (Fin n) → ℝ} (hg : IsAntitoneFn g) :
    expectProdOn U x (fun S => g (insert e S)) ≤ expectProdOn U x g :=
  expectProdOn_mono hx0 hx1 fun S _ => hg (Finset.subset_insert e S)

/-- **Harris–FKG Inequality for Product Bernoulli Distributions (`harris_fkg_antitoneOn`):**
For any finite coordinate set `U` and antitone functions `φ, ψ : Finset (Fin n) → ℝ`,
`𝔼_{R ~ x|_U}[φ(R)] * 𝔼_{R ~ x|_U}[ψ(R)] ≤ 𝔼_{R ~ x|_U}[φ(R) * ψ(R)]`. -/
theorem harris_fkg_antitoneOn {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ)
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    {φ ψ : Finset (Fin n) → ℝ} (hφ : IsAntitoneFn φ) (hψ : IsAntitoneFn ψ) :
    expectProdOn U x φ * expectProdOn U x ψ ≤ expectProdOn U x (fun S => φ S * ψ S) := by
  induction U using Finset.induction_on generalizing φ ψ with
  | empty =>
      simp [expectProdOn, prodWeightOn]
  | @insert e U he ih =>
      have hx0U : ∀ i ∈ U, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
      have hx1U : ∀ i ∈ U, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
      have hxe0 : 0 ≤ x e := hx0 e (Finset.mem_insert_self e U)
      have hxe1 : 0 ≤ 1 - x e := sub_nonneg.mpr (hx1 e (Finset.mem_insert_self e U))
      rw [expectProdOn_insert he, expectProdOn_insert he, expectProdOn_insert he]
      have ih1 := ih hx0U hx1U (isAntitone_insert e hφ) (isAntitone_insert e hψ)
      have ih0 := ih hx0U hx1U hφ hψ
      have hA : expectProdOn U x (fun S => φ (insert e S)) ≤ expectProdOn U x φ :=
        expectProdOn_insert_le_self hx0U hx1U hφ
      have hB : expectProdOn U x (fun S => ψ (insert e S)) ≤ expectProdOn U x ψ :=
        expectProdOn_insert_le_self hx0U hx1U hψ
      have hquad : 0 ≤ x e * (1 - x e) *
          (expectProdOn U x φ - expectProdOn U x (fun S => φ (insert e S))) *
          (expectProdOn U x ψ - expectProdOn U x (fun S => ψ (insert e S))) :=
        mul_nonneg (mul_nonneg (mul_nonneg hxe0 hxe1) (sub_nonneg.mpr hA)) (sub_nonneg.mpr hB)
      nlinarith

/-- **Full-Universe Harris–FKG Inequality for Antitone Functions (`harris_fkg_antitone`):** -/
theorem harris_fkg_antitone {n : ℕ} (x : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {φ ψ : Finset (Fin n) → ℝ} (hφ : IsAntitoneFn φ) (hψ : IsAntitoneFn ψ) :
    expectProd x φ * expectProd x ψ ≤ expectProd x (fun S => φ S * ψ S) := by
  rw [← expectProdOn_univ]
  exact harris_fkg_antitoneOn Finset.univ x (fun i _ => hx0 i) (fun i _ => hx1 i) hφ hψ

/-- **Harris–FKG for `k`-Fold Nonnegative Antitone Products (`harris_fkg_antitone_prod`):**
If `φ_m` (`m : Fin k`) are nonnegative antitone functions on `U`, then
`∏ m : Fin k, 𝔼_{R ~ x|_U}[φ_m(R)] ≤ 𝔼_{R ~ x|_U}[∏ m : Fin k, φ_m(R)]`. -/
theorem harris_fkg_antitone_prod {n : ℕ} (U : Finset (Fin n)) (x : Fin n → ℝ)
    (hx0 : ∀ i ∈ U, 0 ≤ x i) (hx1 : ∀ i ∈ U, x i ≤ 1)
    (k : ℕ) (φ : Fin k → Finset (Fin n) → ℝ)
    (hnn : ∀ m S, 0 ≤ φ m S) (hanti : ∀ m, IsAntitoneFn (φ m)) :
    (∏ m : Fin k, expectProdOn U x (φ m)) ≤
      expectProdOn U x (fun S => ∏ m : Fin k, φ m S) := by
  induction k with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [expectProdOn_one]
  | succ k ih =>
      simp only [Fin.prod_univ_succ]
      have ih' := ih (fun m => φ m.succ) (fun m => hnn m.succ) (fun m => hanti m.succ)
      have hprod_anti : IsAntitoneFn (fun S => ∏ m : Fin k, φ m.succ S) := by
        intro S T hST
        exact Finset.prod_le_prod₀ (fun m _ => hnn m.succ T) fun m _ => hanti m.succ hST
      have hfkg := harris_fkg_antitoneOn U x hx0 hx1 (hanti 0) hprod_anti
      have h0_nn : 0 ≤ expectProdOn U x (φ 0) :=
        expectProdOn_mono hx0 hx1 (fun S _ => hnn 0 S) |>.trans_eq' (by simp [expectProdOn])
      exact le_trans (mul_le_mul_of_nonneg_left ih' h0_nn) hfkg

/-- Conditioning on a fixed coordinate `e ∈ U`:
`𝔼[1_{e ∈ R} · g(R)] = x_e · 𝔼_{R' ~ U \ {e}}[g(insert e R')]`. -/
lemma expectProdOn_mul_ind {n : ℕ} {U : Finset (Fin n)} {e : Fin n} (he : e ∈ U)
    (x : Fin n → ℝ) (h_g : Finset (Fin n) → ℝ) :
    expectProdOn U x (fun R => (if e ∈ R then (1 : ℝ) else 0) * h_g R) =
      x e * expectProdOn (U.erase e) x (fun R' => h_g (insert e R')) := by
  have hins : insert e (U.erase e) = U := Finset.insert_erase he
  have hnot : e ∉ U.erase e := Finset.notMem_erase e U
  conv_lhs => rw [← hins, expectProdOn_insert hnot]
  have h1 : expectProdOn (U.erase e) x
      (fun S => (if e ∈ insert e S then (1 : ℝ) else 0) * h_g (insert e S)) =
      expectProdOn (U.erase e) x (fun S => h_g (insert e S)) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.mem_insert_self]
  have h2 : expectProdOn (U.erase e) x
      (fun S => (if e ∈ S then (1 : ℝ) else 0) * h_g S) = 0 := by
    unfold expectProdOn
    refine Finset.sum_eq_zero fun S hS => ?_
    have heS : e ∉ S := fun h => hnot (Finset.mem_powerset.mp hS h)
    simp [heS]
  rw [h1, h2]
  ring

/-- Monotonicity implies nonnegativity of `marginalGain f i S`. -/
lemma marginalGain_nonneg {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsMonotoneFn f)
    (i : Fin n) (S : Finset (Fin n)) : 0 ≤ marginalGain f i S :=
  sub_nonneg.mpr (hf (Finset.subset_insert i S))

/-- Monotonicity and submodularity imply antitonicity of discrete marginal gains
`f(insert i S) - f S`. -/
lemma marginalGain_antitone {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hm : IsMonotoneFn f) (hf : IsSubmodFn f) (i : Fin n) :
    IsAntitoneFn (marginalGain f i) := by
  intro S T hST
  unfold marginalGain
  by_cases hiT : i ∈ T
  · rw [Finset.insert_eq_of_mem hiT, sub_self]
    exact sub_nonneg.mpr (hm (Finset.subset_insert i S))
  · have hsub := hf (insert i S) T
    have hunion : insert i S ∪ T = insert i T := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨by rintro ((rfl | hk) | hk); exact Or.inl rfl; exact Or.inr (hST hk); exact Or.inr hk,
        by rintro (rfl | hk); exact Or.inl (Or.inl rfl); exact Or.inr hk⟩
    have hinter : insert i S ∩ T = S := by
      ext k; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hk, hkT⟩; exact absurd hkT hiT; exact hk,
        fun hk => ⟨Or.inr hk, hST hk⟩⟩
    rw [hunion, hinter] at hsub
    linarith

/-- Exact directional derivative identity of the multilinear extension along `t ↦ t • x`:
`HasDerivAt (fun t => multilinearExt f (t • x))`
`(∑ i, x i * expectProdOn (univ.erase i) (t • x) (marginalGain f i)) t`. -/
lemma multilinearExt_scale_hasDerivAt {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => multilinearExt f (fun i => s * x i))
      (∑ i : Fin n, x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j)
        (fun S => marginalGain f i S)) t := by
  have hterm : ∀ S : Finset (Fin n),
      HasDerivAt (fun s => f S * prodWeight (fun j => s * x j) S)
        (f S * ∑ i : Fin n,
          (if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
           else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) t := by
    intro S
    have hprod1 : HasDerivAt (fun s => ∏ i ∈ S, s * x i)
        (∑ i ∈ S, x i * ∏ j ∈ S.erase i, t * x j) t := by
      have hp := HasDerivAt.finsetProd (u := S) (f := fun i s => s * x i)
        (f' := fun i => x i) (x := t) fun i _ => by
        simpa using (hasDerivAt_id t).mul_const (x i)
      convert hp using 1
      · ext s; simp [Finset.prod_apply]
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hprod2 : HasDerivAt (fun s => ∏ i ∈ Finset.univ \ S, (1 - s * x i))
        (∑ i ∈ Finset.univ \ S, (-x i) * ∏ j ∈ (Finset.univ \ S).erase i, (1 - t * x j)) t := by
      have hp := HasDerivAt.finsetProd (u := Finset.univ \ S)
        (f := fun i s => 1 - s * x i) (f' := fun i => -x i) (x := t) fun i _ => by
        have hlin : HasDerivAt (fun s => s * x i) (x i) t := by
          simpa using (hasDerivAt_id t).mul_const (x i)
        exact ((hasDerivAt_const t (1 : ℝ)).sub hlin).congr_deriv (by ring)
      convert hp using 1
      · ext s; simp [Finset.prod_apply]
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hmul := (hprod1.mul hprod2).const_mul (f S)
    convert hmul using 1
    · ext s; simp [prodWeight, prodWeightOn]
    · congr 1
      have hsplit1 : (∑ i : Fin n,
          if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
          else 0) =
          (∑ i ∈ S, x i * ∏ j ∈ S.erase i, t * x j) *
            ∏ i ∈ Finset.univ \ S, (1 - t * x i) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hsdiff : Finset.univ.erase i \ S.erase i = Finset.univ \ S := by
          ext k; by_cases hki : k = i <;> simp [hki, hi]
        unfold prodWeightOn
        rw [hsdiff]; ring
      have hsplit2 : (∑ i : Fin n,
          if i ∈ S then 0
          else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S) =
          (∏ i ∈ S, t * x i) *
            ∑ i ∈ Finset.univ \ S, (-x i) * ∏ j ∈ (Finset.univ \ S).erase i, (1 - t * x j) := by
        have hf : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by
          ext k; simp [Finset.mem_sdiff]
        have hif : (∑ i : Fin n,
            if i ∈ S then (0 : ℝ)
            else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S) =
            ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
              (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
        rw [hif, hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hsdiff : Finset.univ.erase i \ S = (Finset.univ \ S).erase i := by
          ext k; by_cases hki : k = i <;> simp [hki, hiS]
        unfold prodWeightOn
        rw [hsdiff]; ring
      have hcomb : (∑ i : Fin n,
          if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
          else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S) =
          (∑ i : Fin n,
            if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
            else 0) +
          (∑ i : Fin n,
            if i ∈ S then 0
            else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hcomb, hsplit1, hsplit2]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun S s => f S * prodWeight (fun j => s * x j) S)
    (A' := fun S => f S * ∑ i : Fin n,
      (if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
       else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S))
    (x := t) fun S _ => hterm S
  refine hsum.congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcond : (∑ S : Finset (Fin n),
      f S * (if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
             else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) =
      x i * ((Finset.univ.erase i).powerset.sum fun T =>
        (f (insert i T) - f T) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) T) := by
    have hpart : (∑ S : Finset (Fin n),
        if i ∈ S then f S * (x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i))
        else f S * ((-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) =
        ((Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)).sum fun S =>
          f S * (x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i))) +
        ((Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).sum fun S =>
          f S * ((-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) := by
      have hs := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) => i ∈ S)
        (fun S => if i ∈ S then
            f S * (x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i))
          else f S * ((-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S))).symm
      rw [hs]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [(Finset.mem_filter.mp hS).2, ↓reduceIte]
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [(Finset.mem_filter.mp hS).2, ↓reduceIte]
    have hL : (∑ S : Finset (Fin n),
        if i ∈ S then f S * (x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i))
        else f S * ((-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) =
        (∑ S : Finset (Fin n),
          f S * (if i ∈ S then x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i)
                 else (-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) := by
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> rfl
    rw [← hL, hpart]
    have hbij1 : (Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)).sum
        (fun S => f S * (x i * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) (S.erase i))) =
        x i * ((Finset.univ.erase i).powerset.sum fun T =>
          f (insert i T) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) T) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase i (Finset.subset_univ S)
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hi1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have hi2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hEq]
      · intro T hT
        have hiT : i ∉ T := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.mp hT h)
        refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
      · intro S hS
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        rw [Finset.insert_erase hiS]
        ring
    have hbij2 : (Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).sum
        (fun S => f S * ((-x i) * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) S)) =
        -(x i * ((Finset.univ.erase i).powerset.sum fun T =>
          f T * prodWeightOn (Finset.univ.erase i) (fun j => t * x j) T)) := by
      have hf_eq : Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) =
          (Finset.univ.erase i).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_erase]
        exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
      rw [hf_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hbij1, hbij2, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hcond]
  rfl

/-- Prefix restriction `S ∩ {j | j.val < i.val}` for ordered submodular telescoping. -/
def prefixBefore {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun j : Fin n => j.val < i.val)

/-- Step-wise prefix identity for `multilinearExt f x - f ∅`. -/
lemma prefix_telescope_expect {n : ℕ} (f : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    multilinearExt f x - f ∅ =
      ∑ i : Fin n, x i * expectProdOn (Finset.univ.erase i) x
        (fun R' => marginalGain f i (prefixBefore i R')) := by
  have hpoint : ∀ S : Finset (Fin n),
      f S - f ∅ = ∑ i : Fin n, if i ∈ S then marginalGain f i (prefixBefore i S) else 0 := by
    intro S
    have hstep : ∀ k : ℕ, k ≤ n →
        f (S.filter (fun j : Fin n => j.val < k)) - f ∅ =
          ∑ i : Fin n, if i.val < k ∧ i ∈ S then
            marginalGain f i (prefixBefore i S) else 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have ih' := ih (Nat.le_of_lt hk)
          let i₀ : Fin n := ⟨k, hk⟩
          have hf_eq : S.filter (fun j : Fin n => j.val < k + 1) =
              if i₀ ∈ S then insert i₀ (S.filter (fun j : Fin n => j.val < k))
              else S.filter (fun j : Fin n => j.val < k) := by
            split_ifs with hi₀
            · ext j; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hjS, hjk⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
                · exact Or.inr ⟨hjS, hlt⟩
                · exact Or.inl (Fin.ext heq)
              · rintro (rfl | ⟨hjS, hlt⟩)
                · exact ⟨hi₀, Nat.lt_succ_self k⟩
                · exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
            · ext j; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hjS, hjk⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
                · exact ⟨hjS, hlt⟩
                · exact absurd ((Fin.ext heq : j = i₀) ▸ hjS) hi₀
              · rintro ⟨hjS, hlt⟩
                exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
          have hsum_eq : (∑ i : Fin n,
              if i.val < k + 1 ∧ i ∈ S then marginalGain f i (prefixBefore i S) else 0) =
              (∑ i : Fin n,
                if i.val < k ∧ i ∈ S then marginalGain f i (prefixBefore i S) else 0) +
                (if i₀ ∈ S then marginalGain f i₀ (prefixBefore i₀ S) else 0) := by
            have hadd : ∀ i : Fin n,
                (if i.val < k + 1 ∧ i ∈ S then marginalGain f i (prefixBefore i S) else 0) =
                  (if i.val < k ∧ i ∈ S then marginalGain f i (prefixBefore i S) else 0) +
                    (if i = i₀ ∧ i₀ ∈ S then marginalGain f i₀ (prefixBefore i₀ S) else 0) := by
              intro i
              by_cases hi : i = i₀
              · subst hi; simp [i₀, Nat.lt_succ_self]
              · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
                have hlt_iff : i.val < k + 1 ↔ i.val < k := by omega
                simp [hi, hlt_iff]
            simp_rw [hadd, Finset.sum_add_distrib]
            congr 1
            by_cases hi₀ : i₀ ∈ S <;> simp [hi₀]
          rw [hsum_eq, ← ih', hf_eq]
          unfold prefixBefore marginalGain
          dsimp only [i₀]
          split_ifs <;> ring
    have hfull := hstep n le_rfl
    have hSn : S.filter (fun j : Fin n => j.val < n) = S := by
      ext j; simp [j.isLt]
    rw [hSn] at hfull
    rw [hfull]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have havg : multilinearExt f x - f ∅ =
      expectProd x (fun S => f S - f ∅) := by
    unfold multilinearExt expectProd
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prodWeight_sum_one, mul_one]
  rw [havg]
  simp_rw [hpoint]
  have hswap : expectProd x (fun S => ∑ i : Fin n,
      if i ∈ S then marginalGain f i (prefixBefore i S) else 0) =
      ∑ i : Fin n, expectProd x (fun S =>
        if i ∈ S then marginalGain f i (prefixBefore i S) else 0) := by
    unfold expectProd
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← expectProdOn_univ]
  have hrew : expectProdOn Finset.univ x
      (fun S => if i ∈ S then marginalGain f i (prefixBefore i S) else 0) =
      expectProdOn Finset.univ x
        (fun S => (if i ∈ S then (1 : ℝ) else 0) * marginalGain f i (prefixBefore i S)) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun S _ => by dsimp only; split_ifs <;> ring
  rw [hrew, expectProdOn_mul_ind (Finset.mem_univ i) x]
  congr 1
  unfold expectProdOn
  refine Finset.sum_congr rfl fun R' _ => ?_
  dsimp only
  have hpref : prefixBefore i (insert i R') = prefixBefore i R' := by
    ext j; simp only [prefixBefore, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj, hlt⟩
      · exact absurd hlt (Nat.lt_irrefl _)
      · exact ⟨hj, hlt⟩
    · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
  rw [hpref]

end ProductBernoulliAndFKG

/-! ## Section 2: `(b, c)`-Contention Resolution Schemes (`CVZ '14`) -/

section ContentionResolutionSchemes

/-- Down-closed feasibility family `ℱ : Finset (Fin n) → Prop` containing `∅`. -/
structure IsDownClosedFamily {n : ℕ} (ℱ : Finset (Fin n) → Prop) : Prop where
  empty_mem : ℱ ∅
  down_closed : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → ℱ T → ℱ S

/-- Convex feasibility polytope membership on `[0, 1]^n` (abstract `Set (Fin n → ℝ)`
satisfying `[0, 1]^n` bounds and down-closure). -/
structure DownClosedPolytope (n : ℕ) where
  mem : (Fin n → ℝ) → Prop
  box : ∀ ⦃x⦄, mem x → ∀ i, 0 ≤ x i ∧ x i ≤ 1
  down_closed : ∀ ⦃x y⦄, mem y → (∀ i, 0 ≤ x i ∧ x i ≤ y i) → mem x

/-- A randomized Contention Resolution Scheme (`CRScheme`) over feasibility predicate `ℱ`:
maps each active set `R` to a finite probability distribution over feasible subsets `I ⊆ R`. -/
structure CRScheme {n : ℕ} (ℱ : Finset (Fin n) → Prop) where
  dist : Finset (Fin n) → List (ℝ × Finset (Fin n))
  nonneg : ∀ R q, q ∈ dist R → 0 ≤ q.1
  sum_one : ∀ R, ((dist R).map Prod.fst).sum = 1
  subset_active : ∀ R q, q ∈ dist R → q.2 ⊆ R
  feasible : ∀ R q, q ∈ dist R → ℱ q.2

/-- Expectation of `g : Finset (Fin n) → ℝ` over `π(R)` conditioned on active set `R`. -/
def CRScheme.expectOn {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (R : Finset (Fin n)) (g : Finset (Fin n) → ℝ) : ℝ :=
  ((π.dist R).map fun q => q.1 * g q.2).sum

/-- Total expectation `𝔼_{R ~ x}[𝔼_{I ~ π(R)}[g(I)]]`. -/
def CRScheme.expect {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (x : Fin n → ℝ) (g : Finset (Fin n) → ℝ) : ℝ :=
  expectProd x (fun R => π.expectOn R g)

/-- Conditional probability `Pr[i ∈ π(R) | R]` given active set `R`. -/
def CRScheme.acceptCond {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (R : Finset (Fin n)) (i : Fin n) : ℝ :=
  ((π.dist R).map fun q => if i ∈ q.2 then q.1 else 0).sum

/-- Marginal acceptance probability `Pr_{R ~ x, π}[i ∈ π(R)]`. -/
def CRScheme.marginalAccept {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  expectProd x (fun R => π.acceptCond R i)

/-- Active-conditioned acceptance probability `Pr_{R ~ x, π}[i ∈ π(R) | i ∈ R]`, computed
directly on `R = insert i R'` with `R' ~ x_{-i}`. -/
def CRScheme.condAcceptProb {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  expectProdOn (Finset.univ.erase i) x (fun R' => π.acceptCond (insert i R') i)

/-- `CRScheme.acceptCond R i ∈ [0, 1]` and equals `0` whenever `i ∉ R`. -/
lemma CRScheme.acceptCond_bounds {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (R : Finset (Fin n)) (i : Fin n) :
    0 ≤ π.acceptCond R i ∧ π.acceptCond R i ≤ 1 ∧ (i ∉ R → π.acceptCond R i = 0) := by
  have hle_aux : ∀ l : List (ℝ × Finset (Fin n)), (∀ q ∈ l, 0 ≤ q.1) →
      0 ≤ (l.map fun q => if i ∈ q.2 then q.1 else 0).sum ∧
      (l.map fun q => if i ∈ q.2 then q.1 else 0).sum ≤ (l.map Prod.fst).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
        have ha : 0 ≤ a.1 := hl a (by simp)
        have has := ih fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons]
        split_ifs
        · exact ⟨add_nonneg ha has.1, add_le_add le_rfl has.2⟩
        · exact ⟨add_nonneg le_rfl has.1, add_le_add ha has.2⟩
  have hb := hle_aux (π.dist R) (π.nonneg R)
  rw [π.sum_one R] at hb
  refine ⟨hb.1, hb.2, fun hiR => ?_⟩
  unfold acceptCond
  have hzero : ∀ l : List (ℝ × Finset (Fin n)), (∀ q ∈ l, q.2 ⊆ R) →
      (l.map fun q => if i ∈ q.2 then q.1 else 0).sum = 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
        have ha : i ∉ a.2 := fun h => hiR (hl a (by simp) h)
        simp [ha, ih fun q hq => hl q (by simp [hq])]
  exact hzero (π.dist R) (π.subset_active R)

/-- Exact identity `marginalAccept x i = x i * condAcceptProb x i`. -/
lemma CRScheme.marginalAccept_eq {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (x : Fin n → ℝ) (i : Fin n) :
    π.marginalAccept x i = x i * π.condAcceptProb x i := by
  unfold marginalAccept condAcceptProb
  rw [← expectProdOn_univ]
  have hrew : expectProdOn Finset.univ x (fun R => π.acceptCond R i) =
      expectProdOn Finset.univ x (fun R => (if i ∈ R then (1 : ℝ) else 0) * π.acceptCond R i) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hiR : i ∈ R
    · simp [hiR]
    · simp [hiR, (π.acceptCond_bounds R i).2.2 hiR]
  rw [hrew, expectProdOn_mul_ind (Finset.mem_univ i) x (fun R => π.acceptCond R i)]

/-- Monotonicity of a Contention Resolution Scheme (`CVZ '14` Def. 1.2):
for every active `R₁ ⊆ R₂` containing `i`, `Pr[i ∈ π(R₂) | R₂] ≤ Pr[i ∈ π(R₁) | R₁]`. -/
def IsMonotoneCRS {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ) : Prop :=
  ∀ ⦃R₁ R₂ : Finset (Fin n)⦄, R₁ ⊆ R₂ → ∀ i ∈ R₁, π.acceptCond R₂ i ≤ π.acceptCond R₁ i

/-- Monotone CRS implies `R' ↦ acceptCond (insert i R') i` is antitone on subsets of `univ.erase i`. -/
lemma IsMonotoneCRS.acceptCond_antitone {n : ℕ} {ℱ : Finset (Fin n) → Prop} {π : CRScheme ℱ}
    (hmono : IsMonotoneCRS π) (i : Fin n) :
    IsAntitoneFn (fun R' => π.acceptCond (insert i R') i) :=
  fun _ _ hST => hmono (Finset.insert_subset_insert i hST) i (Finset.mem_insert_self i _)

/-- `(b, c)`-Contention Resolution Scheme relative to polytope `P`:
every `x ∈ P` satisfies `c ≤ Pr_{R ~ b·x, π}[i ∈ π(R) | i ∈ R]` for all `i` with `0 < x i`. -/
def IsBCContentionResolutionScheme {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    (P : DownClosedPolytope n) (b c : ℝ) : Prop :=
  0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
  ∀ ⦃x : Fin n → ℝ⦄, P.mem x → ∀ i : Fin n, 0 < x i →
    c ≤ π.condAcceptProb (fun j => b * x j) i

/-- Conditional acceptance lower bound for `CRScheme.expectOn`:
for any nonnegative monotone submodular `f` and `I ⊆ R` weighted by `π(R)`,
`f ∅ + ∑ i : Fin n, π.acceptCond R i * marginalGain f i (prefixBefore i R) ≤ π.expectOn R f`. -/
lemma CRScheme.expectOn_submod_lb {n : ℕ} {ℱ : Finset (Fin n) → Prop} (π : CRScheme ℱ)
    {f : Finset (Fin n) → ℝ} (hf : IsNonnegMonotoneSubmod f) (R : Finset (Fin n)) :
    f ∅ + ∑ i : Fin n, π.acceptCond R i * marginalGain f i (prefixBefore i R) ≤
      π.expectOn R f := by
  have hpt : ∀ I ⊆ R,
      f ∅ + ∑ i : Fin n,
        (if i ∈ I then (1 : ℝ) else 0) * marginalGain f i (prefixBefore i R) ≤ f I := by
    intro I hIR
    have htel := prefix_telescope_expect f (fun j => if j ∈ I then 1 else 0)
    -- Direct pointwise telescoping identity on `I`:
    have hI : f I - f ∅ = ∑ i : Fin n, if i ∈ I then marginalGain f i (prefixBefore i I) else 0 := by
      have hstep : ∀ k : ℕ, k ≤ n →
          f (I.filter (fun j : Fin n => j.val < k)) - f ∅ =
            ∑ i : Fin n, if i.val < k ∧ i ∈ I then
              marginalGain f i (prefixBefore i I) else 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have ih' := ih (Nat.le_of_lt hk)
            let i₀ : Fin n := ⟨k, hk⟩
            have hf_eq : I.filter (fun j : Fin n => j.val < k + 1) =
                if i₀ ∈ I then insert i₀ (I.filter (fun j : Fin n => j.val < k))
                else I.filter (fun j : Fin n => j.val < k) := by
              split_ifs with hi₀
              · ext j; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hjS, hjk⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
                  · exact Or.inr ⟨hjS, hlt⟩
                  · exact Or.inl (Fin.ext heq)
                · rintro (rfl | ⟨hjS, hlt⟩)
                  · exact ⟨hi₀, Nat.lt_succ_self k⟩
                  · exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
              · ext j; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hjS, hjk⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
                  · exact ⟨hjS, hlt⟩
                  · exact absurd ((Fin.ext heq : j = i₀) ▸ hjS) hi₀
                · rintro ⟨hjS, hlt⟩
                  exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
            have hsum_eq : (∑ i : Fin n,
                if i.val < k + 1 ∧ i ∈ I then marginalGain f i (prefixBefore i I) else 0) =
                (∑ i : Fin n,
                  if i.val < k ∧ i ∈ I then marginalGain f i (prefixBefore i I) else 0) +
                  (if i₀ ∈ I then marginalGain f i₀ (prefixBefore i₀ I) else 0) := by
              have hadd : ∀ i : Fin n,
                  (if i.val < k + 1 ∧ i ∈ I then marginalGain f i (prefixBefore i I) else 0) =
                    (if i.val < k ∧ i ∈ I then marginalGain f i (prefixBefore i I) else 0) +
                      (if i = i₀ ∧ i₀ ∈ I then marginalGain f i₀ (prefixBefore i₀ I) else 0) := by
                intro i
                by_cases hi : i = i₀
                · subst hi; simp [i₀, Nat.lt_succ_self]
                · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
                  have hlt_iff : i.val < k + 1 ↔ i.val < k := by omega
                  simp [hi, hlt_iff]
              simp_rw [hadd, Finset.sum_add_distrib]
              congr 1
              by_cases hi₀ : i₀ ∈ I <;> simp [hi₀]
            rw [hsum_eq, ← ih', hf_eq]
            unfold prefixBefore marginalGain
            dsimp only [i₀]
            split_ifs <;> ring
      have hn := hstep n le_rfl
      have hIn : I.filter (fun j : Fin n => j.val < n) = I := by ext j; simp [j.isLt]
      rw [hIn] at hn
      rw [hn]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hterm_le : ∀ i : Fin n,
        (if i ∈ I then (1 : ℝ) else 0) * marginalGain f i (prefixBefore i R) ≤
          (if i ∈ I then marginalGain f i (prefixBefore i I) else 0) := by
      intro i
      split_ifs with hiI
      · rw [one_mul]
        exact marginalGain_antitone hf.2.1 hf.2.2 i (Finset.filter_subset_filter _ hIR)
      · rw [zero_mul]
    have hsum_le : (∑ i : Fin n,
        (if i ∈ I then (1 : ℝ) else 0) * marginalGain f i (prefixBefore i R)) ≤
        ∑ i : Fin n, (if i ∈ I then marginalGain f i (prefixBefore i I) else 0) :=
      Finset.sum_le_sum fun i _ => hterm_le i
    linarith
  have hlist : ∀ l : List (ℝ × Finset (Fin n)),
      (∀ q ∈ l, 0 ≤ q.1 ∧ q.2 ⊆ R) →
      (l.map Prod.fst).sum * f ∅ +
        ∑ i : Fin n, (l.map fun q => if i ∈ q.2 then q.1 else 0).sum *
          marginalGain f i (prefixBefore i R) ≤
        (l.map fun q => q.1 * f q.2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
        have ha := hl a (by simp)
        have has := ih fun q hq => hl q (by simp [hq])
        have ha_pt := mul_le_mul_of_nonneg_left (hpt a.2 ha.2) ha.1
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] at has ⊢
        have hsum_eq : (∑ i : Fin n, (if i ∈ a.2 then a.1 else 0) *
            marginalGain f i (prefixBefore i R)) =
            a.1 * ∑ i : Fin n, (if i ∈ a.2 then (1 : ℝ) else 0) *
              marginalGain f i (prefixBefore i R) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        linarith
  have hres := hlist (π.dist R) fun q hq => ⟨π.nonneg R q hq, π.subset_active R q hq⟩
  rw [π.sum_one R, one_mul] at hres
  exact hres

/-- **CVZ '14 Main Monotone CRS Submodular Rounding Theorem (`cvz14_monotone_crs_submod_rounding`):**
For any `CRScheme ℱ`, nonnegative monotone submodular `f`, `b, c ∈ [0, 1]`, and monotone
`(b, c)`-CRS `π` for `x ∈ P`:
`c * multilinearExt f (fun i => b * x i) ≤ π.expect (fun i => b * x i) f`. -/
theorem cvz14_monotone_crs_submod_rounding {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    (π : CRScheme ℱ) {P : DownClosedPolytope n} {b c : ℝ}
    (hmono : IsMonotoneCRS π) (hbc : IsBCContentionResolutionScheme π P b c)
    {f : Finset (Fin n) → ℝ} (hf : IsNonnegMonotoneSubmod f)
    {x : Fin n → ℝ} (hx : P.mem x) :
    c * multilinearExt f (fun i => b * x i) ≤ π.expect (fun i => b * x i) f := by
  let y : Fin n → ℝ := fun i => b * x i
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg hbc.1 (P.box hx i).1
  have hy1 : ∀ i, y i ≤ 1 := fun i =>
    mul_le_of_le_one_left (P.box hx i).1 hbc.2.1 |>.trans (P.box hx i).2
  have hpt : ∀ R : Finset (Fin n),
      f ∅ + ∑ i : Fin n, π.acceptCond R i * marginalGain f i (prefixBefore i R) ≤
        π.expectOn R f :=
    fun R => π.expectOn_submod_lb hf R
  have hexp_ge : f ∅ + ∑ i : Fin n,
      expectProd y (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) ≤
      π.expect y f := by
    have hm := expectProd_mono hy0 hy1 hpt
    refine le_trans ?_ hm
    have hsplit1 : expectProd y (fun R =>
        f ∅ + ∑ i : Fin n, π.acceptCond R i * marginalGain f i (prefixBefore i R)) =
        f ∅ + expectProd y (fun R => ∑ i : Fin n,
          π.acceptCond R i * marginalGain f i (prefixBefore i R)) := by
      unfold expectProd
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, prodWeight_sum_one, mul_one]
    have hsplit2 : expectProd y (fun R =>
        ∑ i : Fin n, π.acceptCond R i * marginalGain f i (prefixBefore i R)) =
        ∑ i : Fin n, expectProd y (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) := by
      unfold expectProd
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsplit1, hsplit2]
  have hterm : ∀ i : Fin n,
      c * (y i * expectProdOn (Finset.univ.erase i) y
        (fun R' => marginalGain f i (prefixBefore i R'))) ≤
        expectProd y (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) := by
    intro i
    have hcond_eq : expectProd y (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) =
        y i * expectProdOn (Finset.univ.erase i) y
          (fun R' => π.acceptCond (insert i R') i * marginalGain f i (prefixBefore i R')) := by
      rw [← expectProdOn_univ]
      have hrew : expectProdOn Finset.univ y
          (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) =
          expectProdOn Finset.univ y
            (fun R => (if i ∈ R then (1 : ℝ) else 0) *
              (π.acceptCond R i * marginalGain f i (prefixBefore i R))) := by
        unfold expectProdOn
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hiR : i ∈ R
        · simp [hiR]
        · simp [hiR, (π.acceptCond_bounds R i).2.2 hiR]
      rw [hrew, expectProdOn_mul_ind (Finset.mem_univ i) y]
      congr 1
      unfold expectProdOn
      refine Finset.sum_congr rfl fun R' _ => ?_
      dsimp only
      have hpref : prefixBefore i (insert i R') = prefixBefore i R' := by
        ext j; simp only [prefixBefore, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hj, hlt⟩
          · exact absurd hlt (Nat.lt_irrefl _)
          · exact ⟨hj, hlt⟩
        · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
      rw [hpref]
    rw [hcond_eq]
    by_cases hxi : 0 < x i
    · have hfkg := harris_fkg_antitoneOn (Finset.univ.erase i) y
        (fun j _ => hy0 j) (fun j _ => hy1 j)
        (hmono.acceptCond_antitone i)
        (fun R₁ R₂ hR => marginalGain_antitone hf.2.1 hf.2.2 i
          (Finset.filter_subset_filter (fun j : Fin n => j.val < i.val) hR))
      have hacc : c ≤ π.condAcceptProb y i := hbc.2.2.2.2 hx i hxi
      have hmg_nn : 0 ≤ expectProdOn (Finset.univ.erase i) y
          (fun R' => marginalGain f i (prefixBefore i R')) := by
        unfold expectProdOn
        refine Finset.sum_nonneg fun R' hR' => mul_nonneg
          (marginalGain_nonneg hf.2.1 i _)
          (prodWeightOn_nonneg (fun j _ => hy0 j) (fun j _ => hy1 j)
            (Finset.mem_powerset.mp hR'))
      have hc_le : c * expectProdOn (Finset.univ.erase i) y
          (fun R' => marginalGain f i (prefixBefore i R')) ≤
          expectProdOn (Finset.univ.erase i) y
            (fun R' => π.acceptCond (insert i R') i * marginalGain f i (prefixBefore i R')) :=
        le_trans (mul_le_mul_of_nonneg_right hacc hmg_nn) hfkg
      calc c * (y i * expectProdOn (Finset.univ.erase i) y
              (fun R' => marginalGain f i (prefixBefore i R')))
          = y i * (c * expectProdOn (Finset.univ.erase i) y
              (fun R' => marginalGain f i (prefixBefore i R'))) := by ring
        _ ≤ y i * expectProdOn (Finset.univ.erase i) y
              (fun R' => π.acceptCond (insert i R') i * marginalGain f i (prefixBefore i R')) :=
            mul_le_mul_of_nonneg_left hc_le (hy0 i)
    · have hxi0 : x i = 0 := le_antisymm (le_of_not_gt hxi) (P.box hx i).1
      have hyi0 : y i = 0 := by simp [y, hxi0]
      simp [hyi0]
  have hsum_ge : (∑ i : Fin n, c * (y i * expectProdOn (Finset.univ.erase i) y
      (fun R' => marginalGain f i (prefixBefore i R')))) ≤
      ∑ i : Fin n, expectProd y (fun R => π.acceptCond R i * marginalGain f i (prefixBefore i R)) :=
    Finset.sum_le_sum fun i _ => hterm i
  rw [← Finset.mul_sum, ← prefix_telescope_expect f y] at hsum_ge
  have hf0 : 0 ≤ f ∅ := hf.1 ∅
  have hc1 : c ≤ 1 := hbc.2.2.2.1
  have hcf0 : c * f ∅ ≤ f ∅ := by nlinarith
  linarith

end ContentionResolutionSchemes

/-! ## Section 3: Monotone `(b, (1 - e^{-b})/b)` Matroid CRS & `U_{1,3}` Witness -/

section MatroidCRSandWitness

/-- Rank `r_M(S)` of a subset `S : Finset (Fin n)` in `M : FinMatroid n`, defined as the
maximum cardinality of an independent subset `I ⊆ S`. -/
def matroidRankOf {n : ℕ} (M : FinMatroid n) (S : Finset (Fin n)) : ℕ :=
  ((S.powerset.filter M.IsIndep).image Finset.card).sup id

/-- The empty set is always independent in any `FinMatroid n`. -/
lemma matroidIndepEmpty {n : ℕ} (M : FinMatroid n) : M.IsIndep ∅ := by
  obtain ⟨B, hB⟩ := M.nonempty
  exact ⟨B, hB, Finset.empty_subset B⟩

/-- Subset of an independent set is independent. -/
lemma matroidIndepSubset {n : ℕ} (M : FinMatroid n) {I J : Finset (Fin n)}
    (hIJ : I ⊆ J) (hJ : M.IsIndep J) : M.IsIndep I := by
  obtain ⟨B, hB, hJB⟩ := hJ
  exact ⟨B, hB, hIJ.trans hJB⟩

/-- `matroidRankOf M ∅ = 0`. -/
lemma matroidRankOf_empty {n : ℕ} (M : FinMatroid n) : matroidRankOf M ∅ = 0 := by
  unfold matroidRankOf
  apply Nat.le_zero.mp
  refine Finset.sup_le fun c hc => ?_
  rcases Finset.mem_image.mp hc with ⟨I, hI, rfl⟩
  have hI0 := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
  subst hI0; exact le_rfl

/-- Every independent subset `I ⊆ S` has `I.card ≤ matroidRankOf M S`. -/
lemma card_le_matroidRankOf {n : ℕ} (M : FinMatroid n) {I S : Finset (Fin n)}
    (hIS : I ⊆ S) (hI : M.IsIndep I) : I.card ≤ matroidRankOf M S := by
  unfold matroidRankOf
  exact Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIS, hI⟩, rfl⟩)

/-- Every subset `S` contains a maximal independent subset `B ⊆ S` of cardinality
`matroidRankOf M S`. -/
lemma exists_indep_eq_matroidRankOf {n : ℕ} (M : FinMatroid n) (S : Finset (Fin n)) :
    ∃ B ⊆ S, M.IsIndep B ∧ B.card = matroidRankOf M S := by
  have hne : ((S.powerset.filter M.IsIndep).image Finset.card).Nonempty :=
    ⟨0, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), matroidIndepEmpty M⟩, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hc_mem
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  exact ⟨B, hB.1, hB.2, hc_eq.symm⟩

/-- Rank is monotone under inclusion: `S ⊆ T → matroidRankOf M S ≤ matroidRankOf M T`. -/
lemma matroidRankOf_mono {n : ℕ} (M : FinMatroid n) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    matroidRankOf M S ≤ matroidRankOf M T := by
  obtain ⟨B, hBS, hB, hBc⟩ := exists_indep_eq_matroidRankOf M S
  rw [← hBc]
  exact card_le_matroidRankOf M (hBS.trans hST) hB

/-- Rank of `insert i S` increases by at most `1`. -/
lemma matroidRankOf_insert_le {n : ℕ} (M : FinMatroid n) (i : Fin n) (S : Finset (Fin n)) :
    matroidRankOf M (insert i S) ≤ matroidRankOf M S + 1 := by
  obtain ⟨B, hBS, hB, hBc⟩ := exists_indep_eq_matroidRankOf M (insert i S)
  have hBe : B.erase i ⊆ S := fun x hx => by
    have hxB := Finset.mem_of_mem_erase hx
    have hxi := (Finset.mem_erase.mp hx).1
    rcases Finset.mem_insert.mp (hBS hxB) with rfl | hxS
    · exact absurd rfl hxi
    · exact hxS
  have hBe_ind : M.IsIndep (B.erase i) := matroidIndepSubset M (Finset.erase_subset i B) hB
  have hle := card_le_matroidRankOf M hBe hBe_ind
  have hcard : B.card ≤ (B.erase i).card + 1 := by
    by_cases hiB : i ∈ B
    · rw [Finset.card_erase_of_mem hiB]; omega
    · rw [Finset.erase_eq_of_notMem hiB]; omega
  omega

/-- Matroid span `matroidSpanOf M R = { i | matroidRankOf M (insert i R) = matroidRankOf M R }`. -/
def matroidSpanOf {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => matroidRankOf M (insert i R) = matroidRankOf M R)

/-- `R ⊆ matroidSpanOf M R`. -/
lemma subset_matroidSpanOf {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    R ⊆ matroidSpanOf M R := by
  intro i hiR
  simp [matroidSpanOf, Finset.insert_eq_of_mem hiR]

/-- The rank of `matroidSpanOf M R` equals `matroidRankOf M R`. -/
lemma matroidRankOf_spanOf {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    matroidRankOf M (matroidSpanOf M R) = matroidRankOf M R := by
  apply le_antisymm
  · obtain ⟨B, hBR, hB, hBc⟩ := exists_indep_eq_matroidRankOf M R
    obtain ⟨J, hJS, hJ, hJc⟩ := exists_indep_eq_matroidRankOf M (matroidSpanOf M R)
    by_contra hlt
    have hlt' : B.card < J.card := by omega
    obtain ⟨e, heJ, heB, he_ind⟩ := finMatroid_indep_augment M hB hJ hlt'
    have he_span := (Finset.mem_filter.mp (hJS heJ)).2
    have hsub : insert e B ⊆ insert e R := Finset.insert_subset_insert e hBR
    have hle := card_le_matroidRankOf M hsub he_ind
    rw [Finset.card_insert_of_notMem heB, hBc, he_span] at hle
    omega
  · exact matroidRankOf_mono M (subset_matroidSpanOf M R)

/-- Matroid polytope membership `InMatroidPolytope M x`: `0 ≤ x_i ≤ 1` and
`∀ S, ∑_{i ∈ S} x_i ≤ matroidRankOf M S`. -/
def InMatroidPolytope {n : ℕ} (M : FinMatroid n) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ (matroidRankOf M S : ℝ)

/-- `matroidPolytope M` as a `DownClosedPolytope n`. -/
def matroidPolytope {n : ℕ} (M : FinMatroid n) : DownClosedPolytope n where
  mem := InMatroidPolytope M
  box _ hx := hx.1
  down_closed x y hy hxy := by
    refine ⟨fun i => ⟨(hxy i).1, le_trans (hxy i).2 (hy.1 i).2⟩, fun S => ?_⟩
    exact le_trans (Finset.sum_le_sum fun i _ => (hxy i).2) (hy.2 S)

/-- Auxiliary list-ordered greedy algorithm accumulating independent elements of `R`. -/
def matroidGreedyAux {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | acc, [] => acc
  | acc, i :: rest =>
      let acc' := if i ∈ R ∧ M.IsIndep (insert i acc) then insert i acc else acc
      matroidGreedyAux M R acc' rest

/-- Ordered matroid greedy algorithm over `order : List (Fin n)` starting from `∅`. -/
def matroidGreedy {n : ℕ} (M : FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) : Finset (Fin n) :=
  matroidGreedyAux M R ∅ order

-- Structural invariants for `matroidGreedyAux`.
private lemma matroidGreedyAux_props {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    ∀ (order : List (Fin n)) (U acc : Finset (Fin n)),
      acc ⊆ U → M.IsIndep acc →
      (∀ x ∈ R ∩ U, x ∉ acc → ¬ M.IsIndep (insert x acc)) →
      let out := matroidGreedyAux M R acc order
      acc ⊆ out ∧ out ⊆ acc ∪ (R ∩ order.toFinset) ∧ M.IsIndep out ∧
      (∀ x ∈ R ∩ (U ∪ order.toFinset), x ∉ out → ¬ M.IsIndep (insert x out)) := by
  intro order
  induction order with
  | nil =>
      intro U acc _ hacc_ind hmax
      simp only [matroidGreedyAux, List.toFinset_nil, Finset.inter_empty, Finset.union_empty]
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, hacc_ind, hmax⟩
  | @cons i rest ih =>
      intro U acc haccU hacc_ind hmax
      dsimp only [matroidGreedyAux]
      let acc' := if i ∈ R ∧ M.IsIndep (insert i acc) then insert i acc else acc
      have hsub_acc : acc ⊆ acc' := by
        dsimp [acc']; split_ifs
        · exact Finset.subset_insert i acc
        · exact Finset.Subset.rfl
      have hacc'_sub : acc' ⊆ insert i U := by
        dsimp [acc']; split_ifs
        · exact Finset.insert_subset_insert i haccU
        · exact haccU.trans (Finset.subset_insert i U)
      have hacc'_range : acc' ⊆ acc ∪ (R ∩ ({i} : Finset (Fin n))) := by
        dsimp [acc']; split_ifs with hc
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxa
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hc.1, Finset.mem_singleton_self x⟩)
          · exact Finset.mem_union_left _ hxa
        · exact Finset.subset_union_left
      have hacc'_ind : M.IsIndep acc' := by
        dsimp [acc']; split_ifs with hc
        · exact hc.2
        · exact hacc_ind
      have hmax' : ∀ x ∈ R ∩ insert i U, x ∉ acc' → ¬ M.IsIndep (insert x acc') := by
        intro x hx hx_not hins
        have hxR : x ∈ R := (Finset.mem_inter.mp hx).1
        have hxU : x ∈ insert i U := (Finset.mem_inter.mp hx).2
        by_cases hxi : x = i
        · subst hxi
          dsimp [acc'] at hx_not hins
          split_ifs at hx_not hins with hc
          · exact hx_not (Finset.mem_insert_self x acc)
          · exact hc ⟨hxR, hins⟩
        · have hxU' : x ∈ U := by
            rcases Finset.mem_insert.mp hxU with rfl | hxu
            · exact absurd rfl hxi
            · exact hxu
          have hx_not_acc : x ∉ acc := fun h => hx_not (hsub_acc h)
          exact hmax x (Finset.mem_inter.mpr ⟨hxR, hxU'⟩) hx_not_acc
            (matroidIndepSubset M (Finset.insert_subset_insert x hsub_acc) hins)
      have ih' := ih (insert i U) acc' hacc'_sub hacc'_ind hmax'
      have hunion_eq : U ∪ (i :: rest).toFinset = insert i U ∪ rest.toFinset := by
        ext x; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
      refine ⟨hsub_acc.trans ih'.1, ?_, ih'.2.2.1, ?_⟩
      · refine ih'.2.1.trans ?_
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_union.mp (hacc'_range hx1) with hxa | hxi
          · exact Finset.mem_union_left _ hxa
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxi).1,
                List.mem_toFinset.mpr (by
                  have := Finset.mem_singleton.mp (Finset.mem_inter.mp hxi).2
                  subst this; exact List.mem_cons_self)⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1,
              List.mem_toFinset.mpr (List.mem_cons_of_mem i
                (List.mem_toFinset.mp (Finset.mem_inter.mp hx2).2))⟩)
      · rw [hunion_eq]
        exact ih'.2.2.2

/-- Properties of `matroidGreedy M order R`: subset of `R ∩ order.toFinset`, independent in `M`,
and maximal independent in `R ∩ order.toFinset`. -/
lemma matroidGreedy_props {n : ℕ} (M : FinMatroid n) (order : List (Fin n)) (R : Finset (Fin n)) :
    matroidGreedy M order R ⊆ R ∩ order.toFinset ∧
    M.IsIndep (matroidGreedy M order R) ∧
    (∀ x ∈ R ∩ order.toFinset, x ∉ matroidGreedy M order R →
      ¬ M.IsIndep (insert x (matroidGreedy M order R))) := by
  have h := matroidGreedyAux_props M R order ∅ ∅ (Finset.Subset.rfl) (matroidIndepEmpty M) (by simp)
  simp only [Finset.empty_union] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- `matroidGreedy M order R` has cardinality `matroidRankOf M (R ∩ order.toFinset)`. -/
lemma matroidGreedy_card_eq_rankOf {n : ℕ} (M : FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) :
    (matroidGreedy M order R).card = matroidRankOf M (R ∩ order.toFinset) := by
  have hp := matroidGreedy_props M order R
  apply le_antisymm (card_le_matroidRankOf M hp.1 hp.2.1)
  obtain ⟨J, hJU, hJ_ind, hJc⟩ := exists_indep_eq_matroidRankOf M (R ∩ order.toFinset)
  by_contra hlt
  have hlt' : (matroidGreedy M order R).card < J.card := by omega
  obtain ⟨e, heJ, he_not, he_ind⟩ := finMatroid_indep_augment M hp.2.1 hJ_ind hlt'
  exact hp.2.2 e (hJU heJ) he_not he_ind

-- Maximal independent set extension helper.
private lemma maximal_indep_spans_subset {n : ℕ} (M : FinMatroid n)
    {pool I S : Finset (Fin n)} {i : Fin n}
    (hIpool : I ⊆ pool) (hI : M.IsIndep I)
    (hSpool : S ⊆ pool) (hS : M.IsIndep S)
    (hSmax : ∀ x ∈ pool, x ∉ S → ¬ M.IsIndep (insert x S))
    (hiS : i ∉ S) (hiI : i ∉ I) (hiS_ind : M.IsIndep (insert i S)) :
    M.IsIndep (insert i I) := by
  let cands := (I ∪ S).powerset.filter (fun T => I ⊆ T ∧ M.IsIndep T)
  have hne : (cands.image Finset.card).Nonempty :=
    ⟨I.card, Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.subset_union_left, Finset.Subset.rfl, hI⟩, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨T, hT_mem, hTc⟩ := Finset.mem_image.mp hc_mem
  subst hTc
  rw [Finset.mem_filter, Finset.mem_powerset] at hT_mem
  rcases hT_mem with ⟨hTIUS, hIT, hT_ind⟩
  have hTpool : T ⊆ pool := hTIUS.trans (Finset.union_subset hIpool hSpool)
  have hT_le_S : T.card ≤ S.card := by
    by_contra hlt
    have hlt' : S.card < T.card := Nat.lt_of_not_ge hlt
    obtain ⟨e, heT, heS, he_ind⟩ := finMatroid_indep_augment M hS hT_ind hlt'
    exact absurd he_ind (hSmax e (hTpool heT) heS)
  have hS_le_T : S.card ≤ T.card := by
    by_contra hlt
    have hlt' : T.card < S.card := Nat.lt_of_not_ge hlt
    obtain ⟨e, heS, heT, he_ind⟩ := finMatroid_indep_augment M hT_ind hS hlt'
    have he_mem : insert e T ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ heS, hTIUS⟩),
        hIT.trans (Finset.subset_insert e T), he_ind⟩
    have hle : (insert e T).card ≤ (cands.image Finset.card).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨insert e T, he_mem, rfl⟩)
    change (cands.image Finset.card).sup id = T.card at hc_eq
    rw [hc_eq, Finset.card_insert_of_notMem heT] at hle
    exact Nat.not_succ_le_self T.card hle
  have hiT : i ∉ T := fun h => by
    rcases Finset.mem_union.mp (hTIUS h) with hiI' | hiS'
    · exact hiI hiI'
    · exact hiS hiS'
  have hT_lt : T.card < (insert i S).card := by
    rw [Finset.card_insert_of_notMem hiS]; omega
  obtain ⟨e, he_in, heT, he_ind⟩ := finMatroid_indep_augment M hT_ind hiS_ind hT_lt
  rcases Finset.mem_insert.mp he_in with rfl | heS
  · exact matroidIndepSubset M (Finset.insert_subset_insert e hIT) he_ind
  · have hT_lt_ext : S.card < (insert e T).card := by
      rw [Finset.card_insert_of_notMem heT]; omega
    obtain ⟨x, hx_ext, hxS, hx_ind⟩ := finMatroid_indep_augment M hS he_ind hT_lt_ext
    have hx_pool : x ∈ pool := by
      rcases Finset.mem_insert.mp hx_ext with rfl | hxT
      · exact hSpool heS
      · exact hTpool hxT
    exact absurd hx_ind (hSmax x hx_pool hxS)

/-- **Matroid Greedy Antitonicity (`matroidGreedy_antitone`):**
For any list `order : List (Fin n)` and `R₁ ⊆ R₂`, if `i ∈ R₁` is accepted by
`matroidGreedy M order R₂`, then `i` is also accepted by `matroidGreedy M order R₁`. -/
theorem matroidGreedy_antitone {n : ℕ} (M : FinMatroid n) (order : List (Fin n))
    {R₁ R₂ : Finset (Fin n)} (hR : R₁ ⊆ R₂) {i : Fin n} (hiR₁ : i ∈ R₁)
    (hi₂ : i ∈ matroidGreedy M order R₂) : i ∈ matroidGreedy M order R₁ := by
  have hgen : ∀ (L : List (Fin n)) (U acc₁ acc₂ : Finset (Fin n)),
      acc₁ ⊆ R₁ ∩ U → acc₂ ⊆ R₂ ∩ U → M.IsIndep acc₁ → M.IsIndep acc₂ →
      (∀ x ∈ R₁ ∩ U, x ∉ acc₁ → ¬ M.IsIndep (insert x acc₁)) →
      (∀ x ∈ R₂ ∩ U, x ∉ acc₂ → ¬ M.IsIndep (insert x acc₂)) →
      (i ∈ acc₂ → i ∈ acc₁) →
      i ∈ matroidGreedyAux M R₂ acc₂ L → i ∈ matroidGreedyAux M R₁ acc₁ L := by
    intro L
    induction L with
    | nil =>
        intro U acc₁ acc₂ _ _ _ _ _ _ himp hi2
        exact himp hi2
    | @cons j rest ih =>
        intro U acc₁ acc₂ h1 h2 h1_ind h2_ind h1_max h2_max himp hi2
        dsimp only [matroidGreedyAux] at hi2 ⊢
        let acc₁' := if j ∈ R₁ ∧ M.IsIndep (insert j acc₁) then insert j acc₁ else acc₁
        let acc₂' := if j ∈ R₂ ∧ M.IsIndep (insert j acc₂) then insert j acc₂ else acc₂
        have hstep_props : ∀ (R : Finset (Fin n)) (acc : Finset (Fin n)),
            acc ⊆ R ∩ U → M.IsIndep acc →
            (∀ x ∈ R ∩ U, x ∉ acc → ¬ M.IsIndep (insert x acc)) →
            let acc' := if j ∈ R ∧ M.IsIndep (insert j acc) then insert j acc else acc
            acc' ⊆ R ∩ insert j U ∧ M.IsIndep acc' ∧
            (∀ x ∈ R ∩ insert j U, x ∉ acc' → ¬ M.IsIndep (insert x acc')) := by
          intro R acc hacc hacc_ind hacc_max acc'
          have hsub : acc ⊆ acc' := by
            dsimp [acc']; split_ifs
            · exact Finset.subset_insert j acc
            · exact Finset.Subset.rfl
          refine ⟨?_, ?_, ?_⟩
          · dsimp [acc']; split_ifs with hc
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxa
              · exact Finset.mem_inter.mpr ⟨hc.1, Finset.mem_insert_self x U⟩
              · have := hacc hxa
                rw [Finset.mem_inter] at this ⊢
                exact ⟨this.1, Finset.mem_insert_of_mem this.2⟩
            · intro x hx
              have := hacc hx
              rw [Finset.mem_inter] at this ⊢
              exact ⟨this.1, Finset.mem_insert_of_mem this.2⟩
          · dsimp [acc']; split_ifs with hc
            · exact hc.2
            · exact hacc_ind
          · intro x hx hx_not hins
            have hxR := (Finset.mem_inter.mp hx).1
            have hxU := (Finset.mem_inter.mp hx).2
            by_cases hxj : x = j
            · subst hxj
              dsimp [acc'] at hx_not hins
              split_ifs at hx_not hins with hc
              · exact hx_not (Finset.mem_insert_self x acc)
              · exact hc ⟨hxR, hins⟩
            · have hxU' : x ∈ U := by
                rcases Finset.mem_insert.mp hxU with rfl | hxu
                · exact absurd rfl hxj
                · exact hxu
              have hx_not_acc : x ∉ acc := fun h => hx_not (hsub h)
              exact hacc_max x (Finset.mem_inter.mpr ⟨hxR, hxU'⟩) hx_not_acc
                (matroidIndepSubset M (Finset.insert_subset_insert x hsub) hins)
        have hp1 := hstep_props R₁ acc₁ h1 h1_ind h1_max
        have hp2 := hstep_props R₂ acc₂ h2 h2_ind h2_max
        have himp' : i ∈ acc₂' → i ∈ acc₁' := by
          intro hi2'
          by_cases hi1 : i ∈ acc₁
          · dsimp [acc₁']; split_ifs
            · exact Finset.mem_insert_of_mem hi1
            · exact hi1
          · have hi_not2 : i ∉ acc₂ := fun h => hi1 (himp h)
            have hij : j = i := by
              dsimp [acc₂'] at hi2'
              split_ifs at hi2' with hc2
              · rcases Finset.mem_insert.mp hi2' with hji | hi2''
                · exact hji.symm
                · exact absurd hi2'' hi_not2
              · exact absurd hi2' hi_not2
            subst hij
            have hc2 : j ∈ R₂ ∧ M.IsIndep (insert j acc₂) := by
              dsimp [acc₂'] at hi2'
              split_ifs at hi2' with hc
              · exact hc
              · exact absurd hi2' hi_not2
            have h1_in_R2 : acc₁ ⊆ R₂ ∩ U := h1.trans (Finset.inter_subset_inter_right hR)
            have hj_ind1 : M.IsIndep (insert j acc₁) :=
              maximal_indep_spans_subset M h1_in_R2 h1_ind h2 h2_ind h2_max hi_not2 hi1 hc2.2
            have hcond1 : j ∈ R₁ ∧ M.IsIndep (insert j acc₁) := ⟨hiR₁, hj_ind1⟩
            dsimp [acc₁']
            simp only [hcond1, ↓reduceIte]
            exact Finset.mem_insert_self j acc₁
        exact ih (insert j U) acc₁' acc₂' hp1.1 hp2.1 hp1.2.1 hp2.2.1 hp1.2.2 hp2.2.2 himp' hi2
  exact hgen order ∅ ∅ ∅ (by simp) (by simp) (matroidIndepEmpty M) (matroidIndepEmpty M)
    (by simp) (by simp) (fun h => False.elim (Finset.notMem_empty i h)) hi₂

/-- Deterministic monotone CRS induced by `matroidGreedy M order`. -/
def matroidGreedyCRS {n : ℕ} (M : FinMatroid n) (order : List (Fin n)) :
    CRScheme M.IsIndep where
  dist R := [(1, matroidGreedy M order R)]
  nonneg _ q hq := by simp at hq; rw [hq]; norm_num
  sum_one _ := by simp
  subset_active R q hq := by
    simp only [List.mem_singleton] at hq; rw [hq]
    exact (matroidGreedy_props M order R).1.trans Finset.inter_subset_left
  feasible R q hq := by
    simp only [List.mem_singleton] at hq; rw [hq]
    exact (matroidGreedy_props M order R).2.1

/-- `matroidGreedyCRS M order` is a monotone CRS. -/
lemma matroidGreedyCRS_isMonotone {n : ℕ} (M : FinMatroid n) (order : List (Fin n)) :
    IsMonotoneCRS (matroidGreedyCRS M order) := by
  intro R₁ R₂ hR i hiR₁
  unfold CRScheme.acceptCond matroidGreedyCRS
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (matroidGreedy_antitone M order hR hiR₁ h2) h1
  · exact zero_le_one
  · exact le_rfl

/-- `acceptCond` of `matroidGreedyCRS` is `1` iff `i ∈ matroidGreedy M order R`, else `0`. -/
lemma matroidGreedyCRS_acceptCond_eq {n : ℕ} (M : FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) (i : Fin n) :
    (matroidGreedyCRS M order).acceptCond R i =
      if i ∈ matroidGreedy M order R then 1 else 0 := by
  simp [CRScheme.acceptCond, matroidGreedyCRS]

/-- Expected rank lower bound (`CVZ '14` Theorem 4.1 integrating-factor core):
For any `x ∈ P(M)`, `S : Finset (Fin n)`, and `0 ≤ b ≤ 1`,
`(1 - Real.exp (-b)) * ∑ i ∈ S, x i ≤`
`expectProd (fun j => b * x j) (fun R => (matroidRankOf M (R ∩ S) : ℝ))`. -/
theorem matroid_expected_rank_ge_one_sub_exp {n : ℕ} (M : FinMatroid n)
    {x : Fin n → ℝ} (hx : InMatroidPolytope M x) (S : Finset (Fin n))
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - Real.exp (-b)) * ∑ i ∈ S, x i ≤
      expectProd (fun j => b * x j) (fun R => (matroidRankOf M (R ∩ S) : ℝ)) := by
  let rFn : Finset (Fin n) → ℝ := fun R => (matroidRankOf M (R ∩ S) : ℝ)
  let g : ℝ → ℝ := fun t => multilinearExt rFn (fun j => t * x j)
  let g' : ℝ → ℝ := fun t => ∑ i : Fin n,
    x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j) (fun R' => marginalGain rFn i R')
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt g (g' t) t :=
    fun t _ => multilinearExt_scale_hasDerivAt rFn x t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) b, (∑ i ∈ S, x i) - g t ≤ g' t := by
    intro t ht
    have htx0 : ∀ j, 0 ≤ t * x j := fun j => mul_nonneg ht.1 (hx.1 j).1
    have htx1 : ∀ j, t * x j ≤ 1 := fun j =>
      mul_le_of_le_one_left (hx.1 j).1 (le_trans ht.2 hb1) |>.trans (hx.1 j).2
    have hge_term : ∀ i ∈ S,
        x i * expectProd (fun j => t * x j) (fun R => marginalGain rFn i R) ≤
          x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j)
            (fun R' => marginalGain rFn i R') := by
      intro i _
      refine mul_le_mul_of_nonneg_left ?_ (hx.1 i).1
      rw [← expectProdOn_univ]
      have hins : insert i (Finset.univ.erase i) = Finset.univ :=
        Finset.insert_erase (Finset.mem_univ i)
      have hnot : i ∉ Finset.univ.erase i := Finset.notMem_erase i Finset.univ
      conv_lhs => rw [← hins, expectProdOn_insert hnot]
      have h1 : expectProdOn (Finset.univ.erase i) (fun j => t * x j)
          (fun R' => marginalGain rFn i (insert i R')) = 0 := by
        unfold expectProdOn
        refine Finset.sum_eq_zero fun R' _ => ?_
        simp [marginalGain]
      rw [h1, mul_zero, zero_add]
      have hnn : 0 ≤ expectProdOn (Finset.univ.erase i) (fun j => t * x j)
          (fun R' => marginalGain rFn i R') := by
        unfold expectProdOn
        refine Finset.sum_nonneg fun R' hR' => mul_nonneg ?_
          (prodWeightOn_nonneg (fun j _ => htx0 j) (fun j _ => htx1 j) (Finset.mem_powerset.mp hR'))
        unfold marginalGain rFn
        have hle : matroidRankOf M (R' ∩ S) ≤ matroidRankOf M (insert i R' ∩ S) :=
          matroidRankOf_mono M (Finset.inter_subset_inter_right (Finset.subset_insert i R'))
        exact sub_nonneg.mpr (Nat.cast_le.mpr hle)
      exact mul_le_of_le_one_left hnn (sub_le_self 1 (htx0 i))
    have hnonneg_out : ∀ i : Fin n, i ∉ S →
        0 ≤ x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j)
          (fun R' => marginalGain rFn i R') := by
      intro i _
      refine mul_nonneg (hx.1 i).1 ?_
      unfold expectProdOn
      refine Finset.sum_nonneg fun R' hR' => mul_nonneg ?_
        (prodWeightOn_nonneg (fun j _ => htx0 j) (fun j _ => htx1 j) (Finset.mem_powerset.mp hR'))
      unfold marginalGain rFn
      exact sub_nonneg.mpr (Nat.cast_le.mpr
        (matroidRankOf_mono M (Finset.inter_subset_inter_right (Finset.subset_insert i R'))))
    have hsum_ge : ∑ i ∈ S, x i * expectProd (fun j => t * x j) (fun R => marginalGain rFn i R) ≤
        g' t := by
      have hs1 : ∑ i ∈ S, x i * expectProd (fun j => t * x j) (fun R => marginalGain rFn i R) ≤
          ∑ i ∈ S, x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j)
            (fun R' => marginalGain rFn i R') := Finset.sum_le_sum hge_term
      have hs2 : ∑ i ∈ S, x i * expectProdOn (Finset.univ.erase i) (fun j => t * x j)
            (fun R' => marginalGain rFn i R') ≤ g' t := by
        dsimp [g']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ hiS => hnonneg_out i hiS)
      exact le_trans hs1 hs2
    have hpt_R : ∀ R : Finset (Fin n),
        (∑ i ∈ S, x i) - rFn R ≤ ∑ i ∈ S, x i * marginalGain rFn i R := by
      intro R
      let sp := matroidSpanOf M (R ∩ S)
      have hterm_R : ∀ i ∈ S, x i * marginalGain rFn i R =
          if i ∈ sp then 0 else x i := by
        intro i hiS
        unfold marginalGain rFn
        have hinter_eq : insert i R ∩ S = insert i (R ∩ S) := by
          ext k; by_cases hki : k = i <;> simp [hki, hiS]
        rw [hinter_eq]
        by_cases hisp : i ∈ sp
        · have heq : matroidRankOf M (insert i (R ∩ S)) = matroidRankOf M (R ∩ S) :=
            (Finset.mem_filter.mp hisp).2
          simp [hisp, heq]
        · have hne : matroidRankOf M (insert i (R ∩ S)) ≠ matroidRankOf M (R ∩ S) :=
            fun heq => hisp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
          have hge : matroidRankOf M (R ∩ S) ≤ matroidRankOf M (insert i (R ∩ S)) :=
            matroidRankOf_mono M (Finset.subset_insert i (R ∩ S))
          have hle : matroidRankOf M (insert i (R ∩ S)) ≤ matroidRankOf M (R ∩ S) + 1 :=
            matroidRankOf_insert_le M i (R ∩ S)
          have heq1 : matroidRankOf M (insert i (R ∩ S)) = matroidRankOf M (R ∩ S) + 1 := by omega
          simp [hisp, heq1]
      have hsplit_S : ∑ i ∈ S, x i * marginalGain rFn i R =
          (∑ i ∈ S, x i) - ∑ i ∈ S ∩ sp, x i := by
        rw [Finset.sum_congr rfl hterm_R]
        have hite_eq : ∀ i ∈ S, (if i ∈ sp then (0 : ℝ) else x i) =
            x i - (if i ∈ sp then x i else 0) := fun i _ => by split_ifs <;> ring
        have hflt : S.filter (fun i => i ∈ sp) = S ∩ sp := by
          ext i; simp [Finset.mem_inter]
        rw [Finset.sum_congr rfl hite_eq, Finset.sum_sub_distrib, ← Finset.sum_filter, hflt]
      rw [hsplit_S]
      have hpoly_sp : ∑ i ∈ S ∩ sp, x i ≤ rFn R := by
        have h1 := hx.2 (S ∩ sp)
        have h2 : matroidRankOf M (S ∩ sp) ≤ matroidRankOf M sp :=
          matroidRankOf_mono M Finset.inter_subset_right
        have h3 : matroidRankOf M sp = matroidRankOf M (R ∩ S) := matroidRankOf_spanOf M (R ∩ S)
        have h23 : (matroidRankOf M (S ∩ sp) : ℝ) ≤ (matroidRankOf M (R ∩ S) : ℝ) := by
          exact_mod_cast (h2.trans_eq h3)
        exact le_trans h1 h23
      linarith
    have havg : (∑ i ∈ S, x i) - g t ≤
        ∑ i ∈ S, x i * expectProd (fun j => t * x j) (fun R => marginalGain rFn i R) := by
      have hm := expectProd_mono htx0 htx1 (fun R => hpt_R R)
      have hL : expectProd (fun j => t * x j) (fun R => (∑ i ∈ S, x i) - rFn R) =
          (∑ i ∈ S, x i) - g t := by
        unfold g multilinearExt expectProd
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prodWeight_sum_one, mul_one]
      have hR : expectProd (fun j => t * x j) (fun R => ∑ i ∈ S, x i * marginalGain rFn i R) =
          ∑ i ∈ S, x i * expectProd (fun j => t * x j) (fun R => marginalGain rFn i R) := by
        unfold expectProd
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => by ring
      rw [hL, hR] at hm
      exact hm
    exact le_trans havg hsum_ge
  let h : ℝ → ℝ := fun t => Real.exp t * g t - (Real.exp t - 1) * ∑ i ∈ S, x i
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b,
      HasDerivAt h (Real.exp t * (g' t + g t - ∑ i ∈ S, x i)) t := by
    intro t ht
    have h1 := (Real.hasDerivAt_exp t).mul (hg_deriv t ht)
    have h2 : HasDerivAt (fun s => (Real.exp s - 1) * ∑ i ∈ S, x i)
        (Real.exp t * ∑ i ∈ S, x i) t := by
      have he := (Real.hasDerivAt_exp t).sub_const 1
      exact he.mul_const (∑ i ∈ S, x i)
    have hsub := h1.sub h2
    convert hsub using 1
    ring
  have hh_mono : MonotoneOn h (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hh_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht_icc := Set.Ioo_subset_Icc_self ht
        rw [(hh_deriv t ht_icc).deriv]
        exact mul_nonneg (Real.exp_pos t).le (by linarith [hbound t ht_icc]))
  have h0b := hh_mono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  have hg0 : g 0 = 0 := by
    dsimp [g, multilinearExt, expectProd, prodWeight, prodWeightOn]
    have hterm0 : ∀ R : Finset (Fin n),
        rFn R * ((∏ i ∈ R, (0 : ℝ) * x i) * ∏ i ∈ Finset.univ \ R, (1 - 0 * x i)) = 0 := by
      intro R
      by_cases hR : R = ∅
      · subst hR
        simp [rFn, matroidRankOf_empty M]
      · obtain ⟨i, hiR⟩ := Finset.nonempty_iff_ne_empty.mpr hR
        have hp : (∏ j ∈ R, (0 : ℝ) * x j) = 0 := Finset.prod_eq_zero hiR (by ring)
        rw [hp, zero_mul, mul_zero]
    exact Finset.sum_eq_zero fun R _ => hterm0 R
  dsimp [h] at h0b
  simp only [Real.exp_zero, hg0, mul_zero, sub_self, zero_mul, sub_zero] at h0b
  have hdiv : (Real.exp b - 1) * (∑ i ∈ S, x i) / Real.exp b ≤ g b := by
    rw [div_le_iff₀ (Real.exp_pos b)]
    linarith
  have heq_lhs : (Real.exp b - 1) * (∑ i ∈ S, x i) / Real.exp b =
      (1 - Real.exp (-b)) * ∑ i ∈ S, x i := by
    rw [Real.exp_neg]
    have hene : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    field_simp [hene]
  rw [heq_lhs] at hdiv
  simpa [g, multilinearExt] using hdiv

-- Helper lemmas for `List.idxOf` round-trip under `Nodup`.
private lemma list_getElem_idxOf_aux {α : Type} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → ∀ (i : ℕ) (hi : i < L.length),
      L.idxOf (L[i]'hi) = i := by
  intro L
  induction L with
  | nil => intro _ i hi; simp at hi
  | cons a as ih =>
      intro hnd i hi
      have hnd' := List.nodup_cons.mp hnd
      cases i with
      | zero => simp [List.idxOf_cons_self]
      | succ k =>
          have hlt : k < as.length := by simp at hi; omega
          have hne : a ≠ as[k]'hlt := fun h => hnd'.1 (h ▸ List.getElem_mem hlt)
          rw [List.getElem_cons_succ, List.idxOf_cons]
          simp [hne, ih hnd'.2 k hlt]

private lemma list_getElem_idxOf_mem {α : Type} [DecidableEq α] :
    ∀ (L : List α) {x : α} (hx : x ∈ L),
      L[L.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x := by
  intro L
  induction L with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
      intro x hx
      by_cases hxa : x = a
      · subst hxa; simp [List.idxOf_cons_self]
      · have hmem : x ∈ as := by
          rcases List.mem_cons.mp hx with rfl | hmem'
          · exact absurd rfl hxa
          · exact hmem'
        have hidx : (a :: as).idxOf x = as.idxOf x + 1 := by
          simp [List.idxOf_cons, Ne.symm hxa]
        simp_rw [hidx, List.getElem_cons_succ]
        exact ih hmem

-- Recursive insertion sort of `List.finRange n` in nonincreasing order of `w : Fin n → ℝ`.
private def insertDesc {n : ℕ} (w : Fin n → ℝ) [DecidableRel (fun a b : Fin n => w b ≤ w a)]
    (x : Fin n) : List (Fin n) → List (Fin n)
  | [] => [x]
  | y :: ys => if w y ≤ w x then x :: y :: ys else y :: insertDesc w x ys

private def sortDescList {n : ℕ} (w : Fin n → ℝ)
    [DecidableRel (fun a b : Fin n => w b ≤ w a)] : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => insertDesc w x (sortDescList w xs)

private lemma insertDesc_perm {n : ℕ} (w : Fin n → ℝ)
    [DecidableRel (fun a b : Fin n => w b ≤ w a)] (x : Fin n) (xs : List (Fin n)) :
    (insertDesc w x xs).Perm (x :: xs) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      dsimp [insertDesc]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma sortDescList_perm {n : ℕ} (w : Fin n → ℝ)
    [DecidableRel (fun a b : Fin n => w b ≤ w a)] (xs : List (Fin n)) :
    (sortDescList w xs).Perm xs := by
  induction xs with
  | nil => simp [sortDescList]
  | cons x xs ih =>
      dsimp [sortDescList]
      exact (insertDesc_perm w x _).trans (List.Perm.cons x ih)

private lemma insertDesc_sorted {n : ℕ} (w : Fin n → ℝ)
    [DecidableRel (fun a b : Fin n => w b ≤ w a)] (x : Fin n) (xs : List (Fin n))
    (hxs : xs.Pairwise (fun a b => w b ≤ w a)) :
    (insertDesc w x xs).Pairwise (fun a b => w b ≤ w a) := by
  induction xs with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      dsimp [insertDesc]
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hxs⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy
        · exact le_trans ((List.pairwise_cons.mp hxs).1 z hzy) hxy
      · have hyx : w x ≤ w y := le_of_not_ge hxy
        have ih' := ih (List.pairwise_cons.mp hxs).2
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih'⟩
        have hz' : z ∈ x :: ys := (insertDesc_perm w x ys).mem_iff.mp hz
        rcases List.mem_cons.mp hz' with rfl | hzy
        · exact hyx
        · exact (List.pairwise_cons.mp hxs).1 z hzy

private lemma sortDescList_sorted {n : ℕ} (w : Fin n → ℝ)
    [DecidableRel (fun a b : Fin n => w b ≤ w a)] (xs : List (Fin n)) :
    (sortDescList w xs).Pairwise (fun a b => w b ≤ w a) := by
  induction xs with
  | nil => simp [sortDescList]
  | cons x xs ih =>
      dsimp [sortDescList]
      exact insertDesc_sorted w x _ ih

private lemma exists_perm_sorted_desc {n : ℕ} (w : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (List.ofFn σ).Pairwise (fun a b => w b ≤ w a) := by
  classical
  let L := sortDescList w (List.finRange n)
  have hperm : L.Perm (List.finRange n) := sortDescList_perm w (List.finRange n)
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnd : L.Nodup := hperm.symm.nodup (List.nodup_finRange n)
  have hmem : ∀ x : Fin n, x ∈ L := fun x => hperm.mem_iff.mpr (List.mem_finRange x)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => L[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      invFun := fun x => ⟨L.idxOf x, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (hmem x)) hlen⟩
      left_inv := fun i => by
        ext; exact list_getElem_idxOf_aux L hnd i.val (Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      right_inv := fun x => list_getElem_idxOf_mem L (hmem x) }
  refine ⟨σ, ?_⟩
  have hL_eq : List.ofFn σ = L := List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => by
    simp [σ]
  rw [hL_eq]
  exact sortDescList_sorted w (List.finRange n)

private lemma fin_sum_split_last {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) :
    (∑ k : Fin m, g k.val) = g (m - 1) + ∑ k : Fin (m - 1), g k.val := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, add_comm]
  rfl

/-- Weighted matroid greedy expectation bound (`matroid_weighted_greedy_one_sub_exp`):
For any `x ∈ P(M)`, `0 ≤ b ≤ 1`, and nonnegative weights `w : Fin n → ℝ`, choosing an ordering
nonincreasing in `w` guarantees `(1 - Real.exp (-b)) * ∑ i, w i * x i ≤`
`expectProd (b • x) (fun R => ∑ i ∈ matroidGreedy M order R, w i)`. -/
theorem matroid_weighted_greedy_one_sub_exp {n : ℕ} (M : FinMatroid n)
    {x : Fin n → ℝ} (hx : InMatroidPolytope M x) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ σ : Equiv.Perm (Fin n),
      (1 - Real.exp (-b)) * ∑ i : Fin n, w i * x i ≤
        expectProd (fun j => b * x j) (fun R => ∑ i ∈ matroidGreedy M (List.ofFn σ) R, w i) := by
  obtain ⟨σ, hsorted⟩ := exists_perm_sorted_desc w
  refine ⟨σ, ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    unfold expectProd
    refine Finset.sum_nonneg fun R _ => ?_
    have hR0 : R = ∅ := by ext i; exact Fin.elim0 i
    subst hR0
    have hemp : matroidGreedy M [] ∅ = ∅ := rfl
    simp [hemp, prodWeight, prodWeightOn]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let order := List.ofFn σ
  have hsnoc : ∀ (R acc : Finset (Fin n)) (L : List (Fin n)) (e : Fin n),
      matroidGreedyAux M R acc (L ++ [e]) =
        let S := matroidGreedyAux M R acc L
        if e ∈ R ∧ M.IsIndep (insert e S) then insert e S else S := by
    intro R acc L e
    induction L generalizing acc with
    | nil => rfl
    | cons a as ih => dsimp [matroidGreedyAux]; exact ih _
  let pref : ℕ → Finset (Fin n) := fun k => (order.take k).toFinset
  have hstep_diff : ∀ (R : Finset (Fin n)) (k : ℕ) (hk : k < n),
      (∑ i ∈ matroidGreedy M (order.take (k + 1)) R, w i) -
        (∑ i ∈ matroidGreedy M (order.take k) R, w i) =
        w (order[k]'(by simpa [order] using hk)) *
          ((matroidRankOf M (R ∩ pref (k + 1)) : ℝ) -
            (matroidRankOf M (R ∩ pref k) : ℝ)) := by
    intro R k hk
    have htake : order.take (k + 1) = order.take k ++ [order[k]'(by simpa [order] using hk)] :=
      List.take_succ_eq_append_getElem (by simpa [order] using hk)
    have hnd : order.Nodup := by
      have hf : (List.finRange n).map σ = order := by
        refine List.ext_getElem (by simp [order]) fun i hi1 hi2 => by simp [order]
      rw [← hf]
      exact (List.nodup_finRange n).map σ.injective
    have hnot_in : order[k]'(by simpa [order] using hk) ∉ order.take k := by
      have hnd_take : (order.take (k + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
      rw [htake, List.nodup_append] at hnd_take
      intro hmem
      exact hnd_take.2.2 _ hmem _ (by simp) rfl
    let ek := order[k]'(by simpa [order] using hk)
    let Sk := matroidGreedy M (order.take k) R
    have hek_not_Sk : ek ∉ Sk := fun h =>
      hnot_in (List.mem_toFinset.mp (Finset.mem_inter.mp ((matroidGreedy_props M _ R).1 h)).2)
    have hcard_k := matroidGreedy_card_eq_rankOf M (order.take k) R
    have hcard_k1 := matroidGreedy_card_eq_rankOf M (order.take (k + 1)) R
    have hSk_def : matroidGreedy M (order.take k) R = Sk := rfl
    by_cases hc : ek ∈ R ∧ M.IsIndep (insert ek Sk)
    · have hc' : order[k]'(by simpa [order] using hk) ∈ R ∧
          M.IsIndep (insert (order[k]'(by simpa [order] using hk))
            (matroidGreedyAux M R ∅ (order.take k))) := hc
      have hSk1 : matroidGreedy M (order.take (k + 1)) R = insert ek Sk := by
        dsimp [matroidGreedy]; rw [htake, hsnoc]; dsimp only
        simp only [hc', ↓reduceIte]; rfl
      rw [hSk1, Finset.sum_insert hek_not_Sk, hSk_def]
      have hdiff_r : (matroidRankOf M (R ∩ pref (k + 1)) : ℝ) -
          (matroidRankOf M (R ∩ pref k) : ℝ) = 1 := by
        rw [← hcard_k, ← hcard_k1, hSk1, Finset.card_insert_of_notMem hek_not_Sk]
        push_cast; ring
      rw [hdiff_r]; ring
    · have hc' : ¬(order[k]'(by simpa [order] using hk) ∈ R ∧
          M.IsIndep (insert (order[k]'(by simpa [order] using hk))
            (matroidGreedyAux M R ∅ (order.take k)))) := hc
      have hSk1 : matroidGreedy M (order.take (k + 1)) R = Sk := by
        dsimp [matroidGreedy]; rw [htake, hsnoc]; dsimp only
        simp only [hc', ↓reduceIte]; rfl
      rw [hSk1, hSk_def, sub_self, ← hcard_k1, hSk1, ← hcard_k, sub_self, mul_zero]
  have habel_R : ∀ R : Finset (Fin n),
      (∑ i ∈ matroidGreedy M order R, w i) =
        w (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) * (matroidRankOf M (R ∩ pref n) : ℝ) +
          ∑ k : Fin (n - 1),
            (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
              (matroidRankOf M (R ∩ pref (k.val + 1)) : ℝ) := by
    intro R
    let termR : ℕ → ℝ := fun k =>
      if hk : k + 1 < n then
        (w (σ ⟨k, by omega⟩) - w (σ ⟨k + 1, hk⟩)) * (matroidRankOf M (R ∩ pref (k + 1)) : ℝ)
      else 0
    have hsum_step : ∀ (m : ℕ) (hm : m ≤ n),
        (∑ i ∈ matroidGreedy M (order.take m) R, w i) =
          if hm0 : m = 0 then 0 else
            w (σ ⟨m - 1, by omega⟩) * (matroidRankOf M (R ∩ pref m) : ℝ) +
              ∑ k ∈ Finset.range (m - 1), termR k := by
      intro m hm
      induction m with
      | zero => simp [matroidGreedy, matroidGreedyAux]
      | succ m ih =>
          have ih' := ih (Nat.le_of_lt hm)
          have hd := hstep_diff R m hm
          have hord_m : order[m]'(by simpa [order] using hm) = σ ⟨m, hm⟩ := by
            simp [order]
          rw [hord_m] at hd
          by_cases hm0 : m = 0
          · subst hm0
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Finset.range_zero,
              Finset.sum_empty, add_zero]
            have h0 : matroidGreedy M (order.take 0) R = ∅ := rfl
            have hp0 : pref 0 = ∅ := by simp [pref]
            rw [h0, hp0, Finset.inter_empty, Finset.sum_empty, sub_zero,
              matroidRankOf_empty M, Nat.cast_zero, sub_zero] at hd
            exact hd
          · simp only [hm0, ↓reduceDIte] at ih'
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Finset.range_add_one]
            have hnot_mem : m - 1 ∉ Finset.range (m - 1) := Finset.notMem_range_self
            have hterm_last : termR (m - 1) =
                (w (σ ⟨m - 1, by omega⟩) - w (σ ⟨m, hm⟩)) * (matroidRankOf M (R ∩ pref m) : ℝ) := by
              dsimp [termR]
              have hlt : m - 1 + 1 < n := by omega
              simp only [hlt, ↓reduceDIte]
              have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
              simp_rw [hm1]
            rw [hrange, Finset.sum_insert hnot_mem, hterm_last]
            linarith
    have hfull := hsum_step n le_rfl
    simp only [hn, ↓reduceDIte] at hfull
    have htake_full : order.take n = order := List.take_of_length_le (by simp [order])
    rw [htake_full] at hfull
    rw [hfull]
    congr 1
    have hsum_rng : (∑ k ∈ Finset.range (n - 1), termR k) = ∑ k : Fin (n - 1), termR k.val :=
      (Fin.sum_univ_eq_sum_range termR (n - 1)).symm
    rw [hsum_rng]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [termR]
    simp only [show k.val + 1 < n by omega, ↓reduceDIte]
  have habel_x : (∑ i : Fin n, w i * x i) =
      w (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) * (∑ i ∈ pref n, x i) +
        ∑ k : Fin (n - 1),
          (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
            (∑ i ∈ pref (k.val + 1), x i) := by
    let termX : ℕ → ℝ := fun k =>
      if hk : k + 1 < n then
        (w (σ ⟨k, by omega⟩) - w (σ ⟨k + 1, hk⟩)) * (∑ i ∈ pref (k + 1), x i)
      else 0
    have hsum_x : ∀ (m : ℕ) (hm : m ≤ n),
        (∑ i ∈ pref m, w i * x i) =
          if hm0 : m = 0 then 0 else
            w (σ ⟨m - 1, by omega⟩) * (∑ i ∈ pref m, x i) +
              ∑ k ∈ Finset.range (m - 1), termX k := by
      intro m hm
      induction m with
      | zero => simp [pref]
      | succ m ih =>
          have ih' := ih (Nat.le_of_lt hm)
          have htake : order.take (m + 1) = order.take m ++ [order[m]'(by simpa [order] using hm)] :=
            List.take_succ_eq_append_getElem (by simpa [order] using hm)
          have hnd : order.Nodup := by
            have hf : (List.finRange n).map σ = order := by
              refine List.ext_getElem (by simp [order]) fun i hi1 hi2 => by simp [order]
            rw [← hf]
            exact (List.nodup_finRange n).map σ.injective
          have hnot_in : order[m]'(by simpa [order] using hm) ∉ pref m := by
            have hnd_take : (order.take (m + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
            rw [htake, List.nodup_append] at hnd_take
            intro hmem
            exact hnd_take.2.2 _ (List.mem_toFinset.mp hmem) _ (by simp) rfl
          have hpref_succ : pref (m + 1) = insert (σ ⟨m, hm⟩) (pref m) := by
            have hord_m : order[m]'(by simpa [order] using hm) = σ ⟨m, hm⟩ := by simp [order]
            dsimp [pref]
            rw [htake, hord_m, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
            ext z; by_cases hzm : z = σ ⟨m, hm⟩ <;> simp [hzm]
          have hnot_in' : σ ⟨m, hm⟩ ∉ pref m := by
            have hord_m : order[m]'(by simpa [order] using hm) = σ ⟨m, hm⟩ := by simp [order]
            rwa [← hord_m]
          by_cases hm0 : m = 0
          · subst hm0
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Finset.range_zero,
              Finset.sum_empty, add_zero]
            have hp0 : pref 0 = ∅ := by simp [pref]
            rw [hpref_succ, hp0, Finset.sum_insert (by simp), Finset.sum_empty, add_zero,
              Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
          · simp only [hm0, ↓reduceDIte] at ih'
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm_pos, Finset.range_add_one]
            have hnot_mem : m - 1 ∉ Finset.range (m - 1) := Finset.notMem_range_self
            have hterm_last : termX (m - 1) =
                (w (σ ⟨m - 1, by omega⟩) - w (σ ⟨m, hm⟩)) * (∑ i ∈ pref m, x i) := by
              dsimp [termX]
              have hlt : m - 1 + 1 < n := by omega
              simp only [hlt, ↓reduceDIte]
              have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
              simp_rw [hm1]
            rw [hpref_succ, Finset.sum_insert hnot_in', Finset.sum_insert hnot_in',
              hrange, Finset.sum_insert hnot_mem, hterm_last]
            linarith
    have hfull := hsum_x n le_rfl
    simp only [hn, ↓reduceDIte] at hfull
    have hpref_n : pref n = Finset.univ := by
      ext i; simp only [pref, Finset.mem_univ, iff_true, List.mem_toFinset]
      have htake_full : order.take n = order := List.take_of_length_le (by simp [order])
      rw [htake_full]
      exact List.mem_ofFn.mpr ⟨σ.symm i, by simp⟩
    rw [hpref_n] at hfull ⊢
    rw [hfull]
    congr 1
    have hsum_rng : (∑ k ∈ Finset.range (n - 1), termX k) = ∑ k : Fin (n - 1), termX k.val :=
      (Fin.sum_univ_eq_sum_range termX (n - 1)).symm
    rw [hsum_rng]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [termX]
    simp only [show k.val + 1 < n by omega, ↓reduceDIte]
  have hexp_eq : expectProd (fun j => b * x j) (fun R => ∑ i ∈ matroidGreedy M order R, w i) =
      w (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) *
        expectProd (fun j => b * x j) (fun R => (matroidRankOf M (R ∩ pref n) : ℝ)) +
        ∑ k : Fin (n - 1),
          (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
            expectProd (fun j => b * x j)
              (fun R => (matroidRankOf M (R ∩ pref (k.val + 1)) : ℝ)) := by
    unfold expectProd
    simp_rw [habel_R, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun R _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun R _ => by ring
  have hdiff_nn : ∀ k : Fin (n - 1),
      0 ≤ w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩) := by
    intro k
    have hpw := List.pairwise_iff_getElem.mp hsorted
    have hle := hpw k.val (k.val + 1) (by simp [order]; omega) (by simp [order]; omega)
      (Nat.lt_succ_self k.val)
    simp only [order, List.getElem_ofFn] at hle
    exact sub_nonneg.mpr hle
  have h1 := mul_le_mul_of_nonneg_left
    (matroid_expected_rank_ge_one_sub_exp M hx (pref n) hb0 hb1)
    (hw (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩))
  have h2 : ∑ k : Fin (n - 1),
      (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
        ((1 - Real.exp (-b)) * ∑ i ∈ pref (k.val + 1), x i) ≤
      ∑ k : Fin (n - 1),
        (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
          expectProd (fun j => b * x j)
            (fun R => (matroidRankOf M (R ∩ pref (k.val + 1)) : ℝ)) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (matroid_expected_rank_ge_one_sub_exp M hx (pref (k.val + 1)) hb0 hb1) (hdiff_nn k)
  rw [hexp_eq, habel_x, mul_add]
  conv_lhs => rhs; rw [Finset.mul_sum]
  have hrw1 : (1 - Real.exp (-b)) *
      (w (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) * ∑ i ∈ pref n, x i) =
      w (σ ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) * ((1 - Real.exp (-b)) * ∑ i ∈ pref n, x i) := by
    ring
  have hrw2 : (∑ k : Fin (n - 1),
      (1 - Real.exp (-b)) *
        ((w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
          ∑ i ∈ pref (k.val + 1), x i)) =
      ∑ k : Fin (n - 1),
        (w (σ ⟨k.val, by omega⟩) - w (σ ⟨k.val + 1, by omega⟩)) *
          ((1 - Real.exp (-b)) * ∑ i ∈ pref (k.val + 1), x i) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hrw1, hrw2]
  exact add_le_add h1 h2

/-- Finite convex combination of Contention Resolution Schemes `w_k` (`0 ≤ w_k`, `∑ w_k = 1`). -/
def mixCRS {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    (entries : List (ℝ × CRScheme ℱ))
    (hnn : ∀ e ∈ entries, 0 ≤ e.1)
    (hsum : (entries.map Prod.fst).sum = 1) : CRScheme ℱ where
  dist R := (entries.map fun e => (e.2.dist R).map fun q => (e.1 * q.1, q.2)).flatten
  nonneg R q hq := by
    rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
    rcases List.mem_map.mp hl with ⟨e, he, rfl⟩
    rcases List.mem_map.mp hql with ⟨q', hq', rfl⟩
    exact mul_nonneg (hnn e he) (e.2.nonneg R q' hq')
  sum_one R := by
    have haux : ∀ l : List (ℝ × CRScheme ℱ),
        (((l.map fun e => (e.2.dist R).map fun q => (e.1 * q.1, q.2)).flatten).map Prod.fst).sum =
          (l.map Prod.fst).sum := by
      intro l
      induction l with
      | nil => simp
      | cons e es ihl =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
            List.sum_cons, List.map_map, Function.comp_def]
          have he : ((e.2.dist R).map fun q => e.1 * q.1).sum = e.1 := by
            have hmul : ∀ ts : List (ℝ × Finset (Fin n)),
                (ts.map fun q => e.1 * q.1).sum = e.1 * (ts.map Prod.fst).sum := by
              intro ts
              induction ts with
              | nil => simp
              | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [iha]; ring
            rw [hmul, e.2.sum_one R, mul_one]
          rw [he, ihl]
    rw [haux, hsum]
  subset_active R q hq := by
    rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
    rcases List.mem_map.mp hl with ⟨e, _, rfl⟩
    rcases List.mem_map.mp hql with ⟨q', hq', rfl⟩
    exact e.2.subset_active R q' hq'
  feasible R q hq := by
    rcases List.mem_flatten.mp hq with ⟨l, hl, hql⟩
    rcases List.mem_map.mp hl with ⟨e, _, rfl⟩
    rcases List.mem_map.mp hql with ⟨q', hq', rfl⟩
    exact e.2.feasible R q' hq'

/-- `acceptCond` of `mixCRS` is the convex combination of component `acceptCond`s. -/
lemma mixCRS_acceptCond {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    (entries : List (ℝ × CRScheme ℱ)) (hnn : ∀ e ∈ entries, 0 ≤ e.1)
    (hsum : (entries.map Prod.fst).sum = 1) (R : Finset (Fin n)) (i : Fin n) :
    (mixCRS entries hnn hsum).acceptCond R i =
      (entries.map fun e => e.1 * e.2.acceptCond R i).sum := by
  unfold CRScheme.acceptCond mixCRS
  dsimp only
  clear hnn hsum
  induction entries with
  | nil => simp
  | cons e es ihe =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
        List.sum_cons, List.map_map, Function.comp_def]
      have hhead : ((e.2.dist R).map fun q => if i ∈ q.2 then e.1 * q.1 else 0).sum =
          e.1 * ((e.2.dist R).map fun q => if i ∈ q.2 then q.1 else 0).sum := by
        induction e.2.dist R with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            split_ifs <;> rw [iha] <;> ring
      rw [hhead, ihe]

/-- `marginalAccept` of `mixCRS` is the convex combination of component `marginalAccept`s. -/
lemma mixCRS_marginalAccept {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    (entries : List (ℝ × CRScheme ℱ)) (hnn : ∀ e ∈ entries, 0 ≤ e.1)
    (hsum : (entries.map Prod.fst).sum = 1) (x : Fin n → ℝ) (i : Fin n) :
    (mixCRS entries hnn hsum).marginalAccept x i =
      (entries.map fun e => e.1 * e.2.marginalAccept x i).sum := by
  unfold CRScheme.marginalAccept
  simp_rw [mixCRS_acceptCond]
  unfold expectProd
  clear hnn hsum
  induction entries with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [← ih]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ => by ring

/-- Convex mixtures preserve `IsMonotoneCRS`. -/
lemma mixCRS_isMonotone {n : ℕ} {ℱ : Finset (Fin n) → Prop}
    (entries : List (ℝ × CRScheme ℱ)) (hnn : ∀ e ∈ entries, 0 ≤ e.1)
    (hsum : (entries.map Prod.fst).sum = 1)
    (hmono : ∀ e ∈ entries, IsMonotoneCRS e.2) :
    IsMonotoneCRS (mixCRS entries hnn hsum) := by
  intro R₁ R₂ hR i hiR₁
  rw [mixCRS_acceptCond, mixCRS_acceptCond]
  have hle : ∀ l : List (ℝ × CRScheme ℱ), (∀ e ∈ l, 0 ≤ e.1 ∧ IsMonotoneCRS e.2) →
      (l.map fun e => e.1 * e.2.acceptCond R₂ i).sum ≤
        (l.map fun e => e.1 * e.2.acceptCond R₁ i).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons e es ih =>
        have he := hl e (by simp)
        have hes := ih fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons]
        have hm := mul_le_mul_of_nonneg_left (he.2 hR i hiR₁) he.1
        linarith
  exact hle entries fun e he => ⟨hnn e he, hmono e he⟩

/-- Analytical bounds on `c(b) = (1 - exp (-b)) / b` for `0 < b ≤ 1`. -/
lemma one_sub_exp_div_bounds {b : ℝ} (hb0 : 0 < b) :
    0 < (1 - Real.exp (-b)) / b ∧ (1 - Real.exp (-b)) / b ≤ 1 := by
  have h1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)
  have h2 : 1 - b ≤ Real.exp (-b) := by
    have := Real.add_one_le_exp (-b)
    linarith
  refine ⟨div_pos (sub_pos.mpr h1) hb0, (div_le_one hb0).mpr (by linarith)⟩

private lemma list_sum_eq_finset_sum_toList {β : Type*} (t : Finset β) (f : β → ℝ) :
    (t.toList.map f).sum = ∑ i ∈ t, f i := by
  have h1 : ∑ i ∈ t, f i = (t.val.map f).sum := rfl
  have h2 : (t.toList.map f).sum = (Multiset.ofList (t.toList.map f)).sum := by simp
  rw [h1, h2]
  congr 1
  rw [← Multiset.map_coe, Finset.coe_toList]

/-- **Main CVZ '14 Monotone Matroid CRS Existence Theorem (`cvz14_matroid_monotone_crs_exists`):**
For every `FinMatroid n`, `0 < b ≤ 1`, and fractional vector `x ∈ P(M)` (`InMatroidPolytope M x`),
there exists a monotone Contention Resolution Scheme `π : CRScheme M.IsIndep` (constructed as a
finite convex mixture of deterministic greedy orders) satisfying for all `i` with `0 < x i`:
`(1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * x j) i`. -/
theorem cvz14_matroid_monotone_crs_exists {n : ℕ} (M : FinMatroid n)
    {x : Fin n → ℝ} (hx : InMatroidPolytope M x) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ π : CRScheme M.IsIndep,
      IsMonotoneCRS π ∧
      ∀ i : Fin n, 0 < x i →
        (1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * x j) i := by
  let costVec : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i =>
    (matroidGreedyCRS M (List.ofFn σ)).marginalAccept (fun j => b * x j) i
  let K : Set (Fin n → ℝ) := convexHull ℝ (Set.range costVec)
  let target : Fin n → ℝ := fun i => (1 - Real.exp (-b)) * x i
  let C : Set (Fin n → ℝ) := { v : Fin n → ℝ | ∀ i : Fin n, target i ≤ v i }
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range costVec)
  have hK_comp : IsCompact K := (Set.finite_range costVec).isCompact_convexHull ℝ
  have hC_conv : Convex ℝ C := fun u hu v hv a c ha hc hac i => by
    have h1 := mul_le_mul_of_nonneg_left (hu i) ha
    have h2 := mul_le_mul_of_nonneg_left (hv i) hc
    change target i ≤ a * u i + c * v i
    calc target i = (a + c) * target i := by rw [hac, one_mul]
      _ = a * target i + c * target i := add_mul _ _ _
      _ ≤ a * u i + c * v i := add_le_add h1 h2
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : Fin n, { v : Fin n → ℝ | target i ≤ v i } := by
      ext v; simp [C]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hnot_disj : ¬ Disjoint K C := by
    intro hdisj
    obtain ⟨L, u, v, hKL, huv, hCL⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
    let w : Fin n → ℝ := fun i => L (Pi.single i 1)
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hneg : L (Pi.single i 1) < 0 := hlt
      let t : ℝ := max 0 ((v - 1 - L target) / L (Pi.single i 1))
      have ht_nn : 0 ≤ t := le_max_left _ _
      let cVec : Fin n → ℝ := target + t • Pi.single i 1
      have hcMem : cVec ∈ C := fun j => by
        dsimp only [cVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, mul_one]; linarith
        · simp only [Pi.single_eq_of_ne hji, mul_zero, add_zero, le_refl]
      have hLc := hCL cVec hcMem
      have hLcalc : L cVec = L target + t * L (Pi.single i 1) := by
        dsimp only [cVec]; rw [map_add, map_smul, smul_eq_mul]
      have htle : (v - 1 - L target) / L (Pi.single i 1) ≤ t := le_max_right _ _
      have hmul : t * L (Pi.single i 1) ≤ v - 1 - L target :=
        (div_le_iff_of_neg hneg).mp htle
      linarith
    have hL_decomp : ∀ z : Fin n → ℝ, L z = ∑ i : Fin n, w i * z i := by
      intro z
      have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [w]; ring
    obtain ⟨σ, hσ⟩ := matroid_weighted_greedy_one_sub_exp M hx hb0.le hb1 hw_nn
    have h1 : L (costVec σ) < u := hKL (costVec σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
    have h2 : v < L target := hCL target (fun _ => le_rfl)
    rw [hL_decomp] at h1 h2
    have hL_cost : ∑ i : Fin n, w i * costVec σ i =
        expectProd (fun j => b * x j)
          (fun R => ∑ i ∈ matroidGreedy M (List.ofFn σ) R, w i) := by
      dsimp [costVec, CRScheme.marginalAccept, expectProd]
      simp_rw [matroidGreedyCRS_acceptCond_eq]
      have hcomm : (∑ i : Fin n, w i *
          ∑ R : Finset (Fin n),
            (if i ∈ matroidGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
              prodWeight (fun j => b * x j) R) =
          ∑ R : Finset (Fin n),
            (∑ i : Fin n, w i * if i ∈ matroidGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
              prodWeight (fun j => b * x j) R := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun R _ => ?_
      congr 1
      have hite : ∀ i : Fin n,
          w i * (if i ∈ matroidGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) =
            if i ∈ matroidGreedy M (List.ofFn σ) R then w i else 0 := fun i => by
        split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hL_target : ∑ i : Fin n, w i * target i = (1 - Real.exp (-b)) * ∑ i : Fin n, w i * x i := by
      dsimp [target]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  obtain ⟨z, hzK, hzC⟩ := Set.not_disjoint_iff.mp hnot_disj
  dsimp only [K] at hzK
  rw [_root_.convexHull_eq] at hzK
  obtain ⟨κ, t, wt, pts, hwt_nn, hwt_sum, hpts_mem, hcm⟩ := hzK
  have hpick : ∀ m : κ, ∃ σ : Equiv.Perm (Fin n), m ∈ t → costVec σ = pts m := fun m => by
    by_cases hm : m ∈ t
    · obtain ⟨σ, hσ⟩ := hpts_mem m hm
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨Equiv.refl _, fun h => absurd h hm⟩
  choose pick hpick_eq using hpick
  let entries : List (ℝ × CRScheme M.IsIndep) :=
    t.toList.map fun m => (wt m, matroidGreedyCRS M (List.ofFn (pick m)))
  have h_nn : ∀ e ∈ entries, 0 ≤ e.1 := fun e he => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
    exact hwt_nn m ((Finset.mem_toList).mp hm)
  have h_sum : (entries.map Prod.fst).sum = 1 := by
    rw [List.map_map]
    change (t.toList.map wt).sum = 1
    rw [list_sum_eq_finset_sum_toList, hwt_sum]
  let π := mixCRS entries h_nn h_sum
  refine ⟨π, mixCRS_isMonotone entries h_nn h_sum fun e he => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp he
    exact matroidGreedyCRS_isMonotone M _, fun i hi => ?_⟩
  have hmarg : π.marginalAccept (fun j => b * x j) i = z i := by
    dsimp [π]
    rw [mixCRS_marginalAccept]
    dsimp [entries]
    rw [List.map_map]
    change (t.toList.map fun m => wt m * costVec (pick m) i).sum = z i
    rw [list_sum_eq_finset_sum_toList, ← hcm, Finset.centerMass_eq_of_sum_1 t pts hwt_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hpick_eq m hm]
  have hge_target : (1 - Real.exp (-b)) * x i ≤ (b * x i) * π.condAcceptProb (fun j => b * x j) i := by
    rw [← π.marginalAccept_eq (fun j => b * x j) i, hmarg]
    exact hzC i
  have hbx_pos : 0 < b * x i := mul_pos hb0 hi
  have hmul_le : (1 - Real.exp (-b)) / b * (b * x i) ≤
      π.condAcceptProb (fun j => b * x j) i * (b * x i) := by
    calc (1 - Real.exp (-b)) / b * (b * x i)
        = (1 - Real.exp (-b)) * x i := by field_simp [hb0.ne']
      _ ≤ (b * x i) * π.condAcceptProb (fun j => b * x j) i := hge_target
      _ = π.condAcceptProb (fun j => b * x j) i * (b * x i) := mul_comm _ _
  exact le_of_mul_le_mul_right hmul_le hbx_pos

/-- Bases of the uniform rank-`1` matroid `U_{1,3}` on `Fin 3`: `{{0}, {1}, {2}}`. -/
def u13Bases : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}}

/-- Uniform rank-`1` matroid `U_{1,3}` on `Fin 3`. -/
def u13Matroid : FinMatroid 3 where
  rank := 1
  bases := u13Bases
  nonempty := ⟨{0}, by simp [u13Bases]⟩
  homog B hB := by
    simp only [u13Bases, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> decide
  mconvex X hX Y hY i hiX hiY := by
    simp only [u13Bases, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      fin_cases i <;> simp [u13Bases] at hiX hiY ⊢

/-- Concrete uniform random-selection CRS on `U_{1,3}`: selects uniformly from non-empty `R`. -/
noncomputable def u13UniformCRS : CRScheme u13Matroid.IsIndep where
  dist R :=
    if hR : R = ∅ then [(1, ∅)]
    else (R.toList.map fun j => ((1 : ℝ) / (R.card : ℝ), {j}))
  nonneg R q hq := by
    by_cases hR : R = ∅
    · simp only [hR, ↓reduceDIte, List.mem_singleton] at hq
      rw [hq]; norm_num
    · simp only [hR, ↓reduceDIte, List.mem_map] at hq
      rcases hq with ⟨j, _, rfl⟩
      positivity
  sum_one R := by
    by_cases hR : R = ∅
    · simp [hR]
    · simp only [hR, ↓reduceDIte, List.map_map, Function.comp_def]
      rw [List.map_const', List.sum_replicate, Finset.length_toList, nsmul_eq_mul]
      have hpos : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
        (Finset.nonempty_iff_ne_empty.mpr hR))
      field_simp [hpos]
  subset_active R q hq := by
    by_cases hR : R = ∅
    · simp only [hR, ↓reduceDIte, List.mem_singleton] at hq
      rw [hq]; exact Finset.empty_subset R
    · simp only [hR, ↓reduceDIte, List.mem_map, Finset.mem_toList] at hq
      rcases hq with ⟨j, hjR, rfl⟩
      exact Finset.singleton_subset_iff.mpr hjR
  feasible R q hq := by
    by_cases hR : R = ∅
    · simp only [hR, ↓reduceDIte, List.mem_singleton] at hq
      rw [hq]; exact matroidIndepEmpty u13Matroid
    · simp only [hR, ↓reduceDIte, List.mem_map] at hq
      rcases hq with ⟨j, _, rfl⟩
      refine ⟨{j}, ?_, Finset.Subset.rfl⟩
      fin_cases j <;> simp [u13Matroid, u13Bases]

/-- **Concrete `U_{1,3}` Witness at `b = 1/2` (`u13UniformCRS_witness`):**
At `x = (1/3, 1/3, 1/3)` in `P(U_{1,3})` and `b = 1/2`, `u13UniformCRS` is a monotone CRS with
exact acceptance probability `91 / 108` on every coordinate, strictly exceeding the CVZ `'14`
guarantee `2 * (1 - exp (-1 / 2))`. -/
theorem u13UniformCRS_witness :
    let x : Fin 3 → ℝ := fun _ => 1 / 3
    let b : ℝ := 1 / 2
    IsMonotoneCRS u13UniformCRS ∧
    InMatroidPolytope u13Matroid x ∧
    (∀ i : Fin 3, u13UniformCRS.condAcceptProb (fun j => b * x j) i = 91 / 108) ∧
    (1 - Real.exp (-b)) / b ≤ 91 / 108 := by
  intro x b
  have hacc : ∀ R : Finset (Fin 3), ∀ i : Fin 3,
      u13UniformCRS.acceptCond R i = if i ∈ R then 1 / (R.card : ℝ) else 0 := by
    intro R i
    unfold CRScheme.acceptCond u13UniformCRS
    by_cases hR : R = ∅
    · subst hR; simp
    · simp only [hR, ↓reduceDIte, List.map_map, Function.comp_def]
      by_cases hiR : i ∈ R
      · simp only [hiR, ↓reduceIte]
        have hcount : ∀ (L : List (Fin 3)), L.Nodup → i ∈ L →
            (L.map fun j => if i = j then (1 : ℝ) / (R.card : ℝ) else 0).sum =
              (1 : ℝ) / (R.card : ℝ) := by
          intro L hnd him
          induction L with
          | nil => simp at him
          | cons a as ih =>
              have hnd' := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons]
              by_cases hia : i = a
              · subst hia
                have hni : i ∉ as := hnd'.1
                have hzero : ∀ (ts : List (Fin 3)), i ∉ ts →
                    (ts.map fun j => if i = j then (1 : ℝ) / (R.card : ℝ) else 0).sum = 0 := by
                  intro ts hnts
                  induction ts with
                  | nil => simp
                  | cons y ys ihy =>
                      simp only [List.map_cons, List.sum_cons]
                      have hne : i ≠ y := fun h => hnts (h ▸ List.mem_cons_self)
                      simp only [hne, ↓reduceIte, zero_add]
                      exact ihy (fun h => hnts (List.mem_cons_of_mem _ h))
                simp only [↓reduceIte, hzero as hni, add_zero]
              · have him' : i ∈ as := by
                  rcases List.mem_cons.mp him with rfl | h
                  · exact absurd rfl hia
                  · exact h
                simp only [hia, ↓reduceIte, zero_add]
                exact ih hnd'.2 him'
        simpa only [Finset.mem_singleton] using
          hcount R.toList (Finset.nodup_toList R) (Finset.mem_toList.mpr hiR)
      · simp only [hiR, ↓reduceIte]
        have hzero : ∀ (L : List (Fin 3)), i ∉ L →
            (L.map fun j => if i = j then (1 : ℝ) / (R.card : ℝ) else 0).sum = 0 := by
          intro L hni
          induction L with
          | nil => simp
          | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              have hne : i ≠ a := fun h => hni (h ▸ List.mem_cons_self)
              simp only [hne, ↓reduceIte, zero_add]
              exact ih (fun h => hni (List.mem_cons_of_mem _ h))
        simpa only [Finset.mem_singleton] using
          hzero R.toList fun h => hiR (Finset.mem_toList.mp h)
  have hmono : IsMonotoneCRS u13UniformCRS := by
    intro R₁ R₂ hR i hiR₁
    have hiR₂ : i ∈ R₂ := hR hiR₁
    rw [hacc R₁ i, hacc R₂ i]
    simp only [hiR₁, hiR₂, ↓reduceIte]
    have hc1 : (0 : ℝ) < (R₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiR₁⟩)
    exact one_div_le_one_div_of_le hc1 (Nat.cast_le.mpr (Finset.card_le_card hR))
  have hpoly : InMatroidPolytope u13Matroid x := by
    refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun S => ?_⟩
    by_cases hS : S = ∅
    · subst hS; simp [matroidRankOf_empty]
    · obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have h1 : 1 ≤ matroidRankOf u13Matroid S := by
        have hind : u13Matroid.IsIndep {i} := ⟨{i}, by fin_cases i <;> simp [u13Matroid, u13Bases],
          Finset.Subset.rfl⟩
        simpa using card_le_matroidRankOf u13Matroid (Finset.singleton_subset_iff.mpr hiS) hind
      have hSc : S.card ≤ 3 := (Finset.card_le_univ S).trans (by simp)
      have hsum : (∑ _i ∈ S, x _i) = (S.card : ℝ) * (1 / 3) := by
        simp [x, Finset.sum_const, nsmul_eq_mul]
      have hr1 : (1 : ℝ) ≤ (matroidRankOf u13Matroid S : ℝ) := by exact_mod_cast h1
      have hScR : (S.card : ℝ) ≤ 3 := by exact_mod_cast hSc
      linarith
  have hcond : ∀ i : Fin 3, u13UniformCRS.condAcceptProb (fun j => b * x j) i = 91 / 108 := by
    have hsub_eval : ∀ (i : Fin 3),
        (Finset.univ.erase i).powerset.sum
          (fun R' => u13UniformCRS.acceptCond (insert i R') i *
            prodWeightOn (Finset.univ.erase i) (fun j => b * x j) R') =
        ∑ R' ∈ (Finset.univ.erase i).powerset,
          (if i ∈ insert i R' then 1 / ((insert i R').card : ℝ) else 0) *
            ((∏ _j ∈ R', ((1 : ℝ) / 6)) *
              (∏ _j ∈ Finset.univ.erase i \ R', ((5 : ℝ) / 6))) := by
      intro i
      refine Finset.sum_congr rfl fun R' _ => ?_
      rw [hacc]
      have hbx : ∀ j : Fin 3, b * x j = 1 / 6 := fun _ => by norm_num [b, x]
      unfold prodWeightOn
      simp only [hbx]
      congr 2
      norm_num
    have hpow0 : (Finset.univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
    have hpow1 : (Finset.univ.erase (1 : Fin 3)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
    have hpow2 : (Finset.univ.erase (2 : Fin 3)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
    have hsum4 : ∀ (T : Finset (Finset (Fin 3))) (a₁ a₂ a₃ a₄ : Finset (Fin 3))
        (f : Finset (Fin 3) → ℝ),
        T = {a₁, a₂, a₃, a₄} → a₁ ∉ ({a₂, a₃, a₄} : Finset _) →
        a₂ ∉ ({a₃, a₄} : Finset _) → a₃ ≠ a₄ →
        T.sum f = f a₁ + f a₂ + f a₃ + f a₄ := by
      intro T a₁ a₂ a₃ a₄ f hT h1 h2 h3
      rw [hT, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
      ring
    intro i
    unfold CRScheme.condAcceptProb expectProdOn
    fin_cases i
    · change (Finset.univ.erase (0 : Fin 3)).powerset.sum
          (fun R' => u13UniformCRS.acceptCond (insert 0 R') 0 *
            prodWeightOn (Finset.univ.erase 0) (fun j => b * x j) R') = 91 / 108
      rw [hsub_eval 0]
      rw [hsum4 _ ∅ {1} {2} {1, 2} _ hpow0 (by decide) (by decide) (by decide)]
      have hc0 : (insert (0 : Fin 3) (∅ : Finset (Fin 3))).card = 1 := by decide
      have hc1 : (insert (0 : Fin 3) ({1} : Finset (Fin 3))).card = 2 := by decide
      have hc2 : (insert (0 : Fin 3) ({2} : Finset (Fin 3))).card = 2 := by decide
      have hc3 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))).card = 3 := by decide
      have hs0 : (Finset.univ.erase (0 : Fin 3) \ (∅ : Finset (Fin 3))).card = 2 := by decide
      have hs1 : (Finset.univ.erase (0 : Fin 3) \ ({1} : Finset (Fin 3))).card = 1 := by decide
      have hs2 : (Finset.univ.erase (0 : Fin 3) \ ({2} : Finset (Fin 3))).card = 1 := by decide
      have hs3 : (Finset.univ.erase (0 : Fin 3) \ ({1, 2} : Finset (Fin 3))).card = 0 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte,
        Finset.prod_const, Finset.card_empty, Finset.card_singleton,
        show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
        hc0, hc1, hc2, hc3, hs0, hs1, hs2, hs3]
      norm_num
    · change (Finset.univ.erase (1 : Fin 3)).powerset.sum
          (fun R' => u13UniformCRS.acceptCond (insert 1 R') 1 *
            prodWeightOn (Finset.univ.erase 1) (fun j => b * x j) R') = 91 / 108
      rw [hsub_eval 1]
      rw [hsum4 _ ∅ {0} {2} {0, 2} _ hpow1 (by decide) (by decide) (by decide)]
      have hc0 : (insert (1 : Fin 3) (∅ : Finset (Fin 3))).card = 1 := by decide
      have hc1 : (insert (1 : Fin 3) ({0} : Finset (Fin 3))).card = 2 := by decide
      have hc2 : (insert (1 : Fin 3) ({2} : Finset (Fin 3))).card = 2 := by decide
      have hc3 : (insert (1 : Fin 3) ({0, 2} : Finset (Fin 3))).card = 3 := by decide
      have hs0 : (Finset.univ.erase (1 : Fin 3) \ (∅ : Finset (Fin 3))).card = 2 := by decide
      have hs1 : (Finset.univ.erase (1 : Fin 3) \ ({0} : Finset (Fin 3))).card = 1 := by decide
      have hs2 : (Finset.univ.erase (1 : Fin 3) \ ({2} : Finset (Fin 3))).card = 1 := by decide
      have hs3 : (Finset.univ.erase (1 : Fin 3) \ ({0, 2} : Finset (Fin 3))).card = 0 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte,
        Finset.prod_const, Finset.card_empty, Finset.card_singleton,
        show ({0, 2} : Finset (Fin 3)).card = 2 by decide,
        hc0, hc1, hc2, hc3, hs0, hs1, hs2, hs3]
      norm_num
    · change (Finset.univ.erase (2 : Fin 3)).powerset.sum
          (fun R' => u13UniformCRS.acceptCond (insert 2 R') 2 *
            prodWeightOn (Finset.univ.erase 2) (fun j => b * x j) R') = 91 / 108
      rw [hsub_eval 2]
      rw [hsum4 _ ∅ {0} {1} {0, 1} _ hpow2 (by decide) (by decide) (by decide)]
      have hc0 : (insert (2 : Fin 3) (∅ : Finset (Fin 3))).card = 1 := by decide
      have hc1 : (insert (2 : Fin 3) ({0} : Finset (Fin 3))).card = 2 := by decide
      have hc2 : (insert (2 : Fin 3) ({1} : Finset (Fin 3))).card = 2 := by decide
      have hc3 : (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).card = 3 := by decide
      have hs0 : (Finset.univ.erase (2 : Fin 3) \ (∅ : Finset (Fin 3))).card = 2 := by decide
      have hs1 : (Finset.univ.erase (2 : Fin 3) \ ({0} : Finset (Fin 3))).card = 1 := by decide
      have hs2 : (Finset.univ.erase (2 : Fin 3) \ ({1} : Finset (Fin 3))).card = 1 := by decide
      have hs3 : (Finset.univ.erase (2 : Fin 3) \ ({0, 1} : Finset (Fin 3))).card = 0 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte,
        Finset.prod_const, Finset.card_empty, Finset.card_singleton,
        show ({0, 1} : Finset (Fin 3)).card = 2 by decide,
        hc0, hc1, hc2, hc3, hs0, hs1, hs2, hs3]
      norm_num
  have hexp : (1 - Real.exp (-b)) / b ≤ 91 / 108 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he_half_lt : Real.exp (1 / 2) < 5 / 3 := by
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hp : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith [sq_nonneg (Real.exp (1 / 2) - 5 / 3)]
    have he_neg_gt : 3 / 5 < Real.exp (-b) := by
      have hb_eq : -b = -(1 / 2) := rfl
      rw [hb_eq, Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
      linarith
    dsimp [b]
    linarith
  exact ⟨hmono, hpoly, hcond, hexp⟩

end MatroidCRSandWitness

/-! ## Section 4: `k`-Matroid Intersection CRS Composition (`CVZ '14`) -/

section KMatroidIntersectionCRS

/-- **Intersection CRS Composition (`composeCRS`):**
Takes `k` schemes `π m` over down-closed families `ℱ m` and composes them by independent
intersection. -/
def composeCRS : (k : ℕ) → {n : ℕ} → {ℱ : Fin k → Finset (Fin n) → Prop} →
    (hdown : ∀ m, IsDownClosedFamily (ℱ m)) →
    ((m : Fin k) → CRScheme (ℱ m)) → CRScheme (fun I => ∀ m : Fin k, ℱ m I)
  | 0, _, _, _, _ =>
      { dist := fun R => [(1, R)]
        nonneg := fun _ q hq => by simp at hq; rw [hq]; norm_num
        sum_one := fun _ => by simp
        subset_active := fun _ q hq => by simp at hq; rw [hq]
        feasible := fun _ _ _ m => Fin.elim0 m }
  | k + 1, n, ℱ, hdown, π =>
      let π_rest := composeCRS k (fun m => hdown m.succ) (fun m => π m.succ)
      { dist := fun R =>
          ((π 0).dist R).flatMap fun q0 =>
            (π_rest.dist R).map fun qr => (q0.1 * qr.1, q0.2 ∩ qr.2)
        nonneg := fun R q hq => by
          rcases List.mem_flatMap.mp hq with ⟨q0, hq0, hqr⟩
          rcases List.mem_map.mp hqr with ⟨qr, hqr', rfl⟩
          exact mul_nonneg ((π 0).nonneg R q0 hq0) (π_rest.nonneg R qr hqr')
        sum_one := fun R => by
          have haux : ∀ (l0 : List (ℝ × Finset (Fin n))) (lr : List (ℝ × Finset (Fin n))),
              ((l0.flatMap fun q0 => lr.map fun qr => (q0.1 * qr.1, q0.2 ∩ qr.2)).map
                Prod.fst).sum =
                (l0.map Prod.fst).sum * (lr.map Prod.fst).sum := by
            intro l0 lr
            induction l0 with
            | nil => simp
            | cons a as ih =>
                simp only [List.flatMap_cons, List.map_append, List.sum_append,
                  List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
                have hinner : (lr.map fun qr => a.1 * qr.1).sum = a.1 * (lr.map Prod.fst).sum := by
                  clear ih
                  induction lr with
                  | nil => simp
                  | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; rw [ihb]; ring
                rw [hinner, ih]; ring
          rw [haux, (π 0).sum_one R, π_rest.sum_one R, mul_one]
        subset_active := fun R q hq => by
          rcases List.mem_flatMap.mp hq with ⟨q0, hq0, hqr⟩
          rcases List.mem_map.mp hqr with ⟨qr, _, rfl⟩
          exact Finset.inter_subset_left.trans ((π 0).subset_active R q0 hq0)
        feasible := fun R q hq m => by
          rcases List.mem_flatMap.mp hq with ⟨q0, hq0, hqr⟩
          rcases List.mem_map.mp hqr with ⟨qr, hqr', rfl⟩
          refine Fin.cases ?_ ?_ m
          · exact (hdown 0).down_closed Finset.inter_subset_left ((π 0).feasible R q0 hq0)
          · intro m'
            exact (hdown m'.succ).down_closed Finset.inter_subset_right
              (π_rest.feasible R qr hqr' m') }

/-- Product factorization of conditional acceptance under `composeCRS`:
`(composeCRS k hdown π).acceptCond R i = ∏ m : Fin k, (π m).acceptCond R i` for `i ∈ R`. -/
lemma composeCRS_acceptCond : ∀ (k : ℕ) {n : ℕ} {ℱ : Fin k → Finset (Fin n) → Prop}
    (hdown : ∀ m, IsDownClosedFamily (ℱ m)) (π : (m : Fin k) → CRScheme (ℱ m))
    (R : Finset (Fin n)) (i : Fin n),
    (composeCRS k hdown π).acceptCond R i =
      if i ∈ R then ∏ m : Fin k, (π m).acceptCond R i else 0 := by
  intro k
  induction k with
  | zero =>
      intro n ℱ hdown π R i
      simp [composeCRS, CRScheme.acceptCond]
  | succ k ih =>
      intro n ℱ hdown π R i
      let π_rest := composeCRS k (fun m => hdown m.succ) (fun m => π m.succ)
      have haux : ∀ (l0 : List (ℝ × Finset (Fin n))) (lr : List (ℝ × Finset (Fin n))),
          ((l0.flatMap fun q0 => lr.map fun qr => (q0.1 * qr.1, q0.2 ∩ qr.2)).map
            fun q => if i ∈ q.2 then q.1 else 0).sum =
            (l0.map fun q0 => if i ∈ q0.2 then q0.1 else 0).sum *
              (lr.map fun qr => if i ∈ qr.2 then qr.1 else 0).sum := by
        intro l0 lr
        induction l0 with
        | nil => simp
        | cons a as iha =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append,
              List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
            have hinner : (lr.map fun qr => if i ∈ a.2 ∩ qr.2 then a.1 * qr.1 else 0).sum =
                (if i ∈ a.2 then a.1 else 0) *
                  (lr.map fun qr => if i ∈ qr.2 then qr.1 else 0).sum := by
              clear iha
              induction lr with
              | nil => simp
              | cons b bs ihb =>
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hia : i ∈ a.2
                  · simp only [Finset.mem_inter, hia, true_and, ↓reduceIte] at ihb ⊢
                    by_cases hib : i ∈ b.2
                    · simp only [hib, ↓reduceIte, ihb]; ring
                    · simp only [hib, ↓reduceIte, zero_add, ihb]
                  · simp only [Finset.mem_inter, hia, false_and, ↓reduceIte, zero_add,
                      zero_mul] at ihb ⊢
                    exact ihb
            rw [hinner, iha]; ring
      have heq : (composeCRS (k + 1) hdown π).acceptCond R i =
          (π 0).acceptCond R i * π_rest.acceptCond R i :=
        haux ((π 0).dist R) (π_rest.dist R)
      rw [heq, ih]
      by_cases hiR : i ∈ R
      · simp [hiR, Fin.prod_univ_succ, π_rest]
      · simp [hiR, ((π 0).acceptCond_bounds R i).2.2 hiR]

/-- Intersection composition preserves CRS monotonicity (`composeCRS_isMonotone`). -/
theorem composeCRS_isMonotone {k n : ℕ} {ℱ : Fin k → Finset (Fin n) → Prop}
    (hdown : ∀ m, IsDownClosedFamily (ℱ m)) (π : (m : Fin k) → CRScheme (ℱ m))
    (hmono : ∀ m, IsMonotoneCRS (π m)) :
    IsMonotoneCRS (composeCRS k hdown π) := by
  intro R₁ R₂ hR i hiR₁
  have hiR₂ : i ∈ R₂ := hR hiR₁
  rw [composeCRS_acceptCond k hdown π R₁ i, composeCRS_acceptCond k hdown π R₂ i]
  simp only [hiR₁, hiR₂, ↓reduceIte]
  exact Finset.prod_le_prod₀ (fun m _ => ((π m).acceptCond_bounds R₂ i).1)
    fun m _ => hmono m hR i hiR₁

private lemma fin_prod_le_one_of_le_one : ∀ (k : ℕ) (c : Fin k → ℝ),
    (∀ m, 0 ≤ c m) → (∀ m, c m ≤ 1) → ∏ m : Fin k, c m ≤ 1
  | 0, _, _, _ => by simp
  | k + 1, c, hc0, hc1 => by
      rw [Fin.prod_univ_succ]
      have hrest_nn : 0 ≤ ∏ m : Fin k, c m.succ := Finset.prod_nonneg fun m _ => hc0 m.succ
      have hrest_le : ∏ m : Fin k, c m.succ ≤ 1 :=
        fin_prod_le_one_of_le_one k (fun m => c m.succ) (fun m => hc0 m.succ) (fun m => hc1 m.succ)
      calc c 0 * ∏ m : Fin k, c m.succ
          ≤ c 0 * 1 := mul_le_mul_of_nonneg_left hrest_le (hc0 0)
        _ = c 0 := mul_one _
        _ ≤ 1 := hc1 0

/-- Intersection composition multiplies acceptance guarantees via `k`-fold Harris–FKG
(`composeCRS_isBC`). -/
theorem composeCRS_isBC {k n : ℕ} {ℱ : Fin k → Finset (Fin n) → Prop}
    (hdown : ∀ m, IsDownClosedFamily (ℱ m)) (π : (m : Fin k) → CRScheme (ℱ m))
    {P : DownClosedPolytope n} {b : ℝ} {c : Fin k → ℝ}
    (hmono : ∀ m, IsMonotoneCRS (π m))
    (hbc : ∀ m, IsBCContentionResolutionScheme (π m) P b (c m))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1) :
    IsBCContentionResolutionScheme (composeCRS k hdown π) P b (∏ m : Fin k, c m) := by
  refine ⟨hb0, hb1, Finset.prod_nonneg fun m _ => hc0 m,
    fin_prod_le_one_of_le_one k c hc0 hc1, fun x hx i hxi => ?_⟩
  let y : Fin n → ℝ := fun j => b * x j
  have hy0 : ∀ j ∈ Finset.univ.erase i, 0 ≤ y j := fun j _ => mul_nonneg hb0 (P.box hx j).1
  have hy1 : ∀ j ∈ Finset.univ.erase i, y j ≤ 1 := fun j _ =>
    mul_le_of_le_one_left (P.box hx j).1 hb1 |>.trans (P.box hx j).2
  unfold CRScheme.condAcceptProb
  have hrew : expectProdOn (Finset.univ.erase i) y
      (fun R' => (composeCRS k hdown π).acceptCond (insert i R') i) =
      expectProdOn (Finset.univ.erase i) y
        (fun R' => ∏ m : Fin k, (π m).acceptCond (insert i R') i) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun R' _ => ?_
    dsimp only
    rw [composeCRS_acceptCond k hdown π (insert i R') i]
    simp only [Finset.mem_insert_self, ↓reduceIte]
  rw [hrew]
  have hfkg := harris_fkg_antitone_prod (Finset.univ.erase i) y hy0 hy1 k
    (fun m R' => (π m).acceptCond (insert i R') i)
    (fun m R' => ((π m).acceptCond_bounds (insert i R') i).1)
    (fun m => (hmono m).acceptCond_antitone i)
  have hprod_ge : (∏ m : Fin k, c m) ≤
      ∏ m : Fin k, expectProdOn (Finset.univ.erase i) y (fun R' => (π m).acceptCond (insert i R') i) :=
    Finset.prod_le_prod₀ (fun m _ => hc0 m) fun m _ => (hbc m).2.2.2.2 hx i hxi
  exact le_trans hprod_ge hfkg

/-- **`k`-Matroid Intersection CRS Approximation (`cvz14_k_matroid_crs_approx`):**
For `k` monotone `(b, c_m)`-CRSes `π m` over down-closed families `ℱ m`, their composition
guarantees `(∏ m, c m) * F(b · x) ≤ 𝔼_{R ~ b·x, I ~ composeCRS}[f(I)]` with every sampled `I`
satisfying `∀ m, ℱ m I`. -/
theorem cvz14_k_matroid_crs_approx {k n : ℕ} {ℱ : Fin k → Finset (Fin n) → Prop}
    (hdown : ∀ m, IsDownClosedFamily (ℱ m)) (π : (m : Fin k) → CRScheme (ℱ m))
    {P : DownClosedPolytope n} {b : ℝ} {c : Fin k → ℝ}
    (hmono : ∀ m, IsMonotoneCRS (π m))
    (hbc : ∀ m, IsBCContentionResolutionScheme (π m) P b (c m))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1)
    {f : Finset (Fin n) → ℝ} (hf : IsNonnegMonotoneSubmod f)
    {x : Fin n → ℝ} (hx : P.mem x) :
    (∏ m : Fin k, c m) * multilinearExt f (fun i => b * x i) ≤
      (composeCRS k hdown π).expect (fun i => b * x i) f :=
  cvz14_monotone_crs_submod_rounding (composeCRS k hdown π)
    (composeCRS_isMonotone hdown π hmono)
    (composeCRS_isBC hdown π hmono hbc hb0 hb1 hc0 hc1) hf hx

/-- Decreasing product-Bernoulli marginals (`0 ≤ z ≤ y ≤ 1`) can only increase the expectation
of an antitone function `g`. -/
lemma expectProdOn_antitone_vec {n : ℕ} (U : Finset (Fin n)) {y z : Fin n → ℝ}
    (hz0 : ∀ i ∈ U, 0 ≤ z i) (hzy : ∀ i ∈ U, z i ≤ y i) (hy1 : ∀ i ∈ U, y i ≤ 1)
    {g : Finset (Fin n) → ℝ} (hg : IsAntitoneFn g) :
    expectProdOn U y g ≤ expectProdOn U z g := by
  induction U using Finset.induction_on generalizing g with
  | empty => simp [expectProdOn, prodWeightOn]
  | @insert e U he ih =>
      have hz0U : ∀ i ∈ U, 0 ≤ z i := fun i hi => hz0 i (Finset.mem_insert_of_mem hi)
      have hzyU : ∀ i ∈ U, z i ≤ y i := fun i hi => hzy i (Finset.mem_insert_of_mem hi)
      have hy1U : ∀ i ∈ U, y i ≤ 1 := fun i hi => hy1 i (Finset.mem_insert_of_mem hi)
      rw [expectProdOn_insert he, expectProdOn_insert he]
      have ih1 := ih hz0U hzyU hy1U (isAntitone_insert e hg)
      have ih0 := ih hz0U hzyU hy1U hg
      have hgap : expectProdOn U z (fun S => g (insert e S)) ≤ expectProdOn U z g :=
        expectProdOn_insert_le_self hz0U (fun i hi => le_trans (hzyU i hi) (hy1U i hi)) hg
      have hye0 : 0 ≤ y e := le_trans (hz0 e (Finset.mem_insert_self e U))
        (hzy e (Finset.mem_insert_self e U))
      have hye1 : 0 ≤ 1 - y e := sub_nonneg.mpr (hy1 e (Finset.mem_insert_self e U))
      have hdiff : 0 ≤ y e - z e := sub_nonneg.mpr (hzy e (Finset.mem_insert_self e U))
      have hs1 : y e * expectProdOn U y (fun S => g (insert e S)) +
          (1 - y e) * expectProdOn U y g ≤
          y e * expectProdOn U z (fun S => g (insert e S)) +
            (1 - y e) * expectProdOn U z g :=
        add_le_add (mul_le_mul_of_nonneg_left ih1 hye0) (mul_le_mul_of_nonneg_left ih0 hye1)
      have hs2 : y e * expectProdOn U z (fun S => g (insert e S)) +
          (1 - y e) * expectProdOn U z g ≤
          z e * expectProdOn U z (fun S => g (insert e S)) +
            (1 - z e) * expectProdOn U z g := by nlinarith
      exact le_trans hs1 hs2

/-- **`k`-Matroid Intersection `((1 - e^{-b})/b)^k` CRS Approximation (`cvz14_k_matroid_exp_approx`):**
Given `k` matroids `M : Fin k → FinMatroid n`, `0 < b ≤ 1`, and `x` in their common matroid
polytope `∀ m, InMatroidPolytope (M m) x`, there exists a monotone CRS over the `k`-matroid
intersection `fun I => ∀ m, (M m).IsIndep I` achieving expected value at least
`((1 - Real.exp (-b)) / b) ^ k * multilinearExt f (fun i => b * x i)` on any nonnegative
monotone submodular `f`. -/
theorem cvz14_k_matroid_exp_approx {k n : ℕ} (hk : 0 < k) (M : Fin k → FinMatroid n)
    {x : Fin n → ℝ} (hx : ∀ m : Fin k, InMatroidPolytope (M m) x)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    {f : Finset (Fin n) → ℝ} (hf : IsNonnegMonotoneSubmod f) :
    ∃ π : CRScheme (fun I => ∀ m : Fin k, (M m).IsIndep I),
      IsMonotoneCRS π ∧
      ((1 - Real.exp (-b)) / b) ^ k * multilinearExt f (fun i => b * x i) ≤
        π.expect (fun i => b * x i) f := by
  have hex : ∀ m : Fin k, ∃ πm : CRScheme (M m).IsIndep,
      IsMonotoneCRS πm ∧
      ∀ i : Fin n, 0 < x i →
        (1 - Real.exp (-b)) / b ≤ πm.condAcceptProb (fun j => b * x j) i :=
    fun m => cvz14_matroid_monotone_crs_exists (M m) (hx m) hb0 hb1
  choose π hmono hacc using hex
  let hdown : ∀ m : Fin k, IsDownClosedFamily (M m).IsIndep := fun m =>
    { empty_mem := matroidIndepEmpty (M m)
      down_closed := fun _ _ hST hT => matroidIndepSubset (M m) hST hT }
  let P : DownClosedPolytope n :=
    { mem := fun z => ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ x i
      box := fun _ hz i => ⟨(hz i).1, le_trans (hz i).2 ((hx ⟨0, hk⟩).1 i).2⟩
      down_closed := fun _ y hy hzy i => ⟨(hzy i).1, le_trans (hzy i).2 (hy i).2⟩ }
  have hcb := one_sub_exp_div_bounds hb0
  have hbc : ∀ m : Fin k,
      IsBCContentionResolutionScheme (π m) P b ((1 - Real.exp (-b)) / b) := by
    intro m
    refine ⟨hb0.le, hb1, hcb.1.le, hcb.2, fun z hz i hzi => ?_⟩
    have hxi : 0 < x i := lt_of_lt_of_le hzi (hz i).2
    have h1 := hacc m i hxi
    have h2 : (π m).condAcceptProb (fun j => b * x j) i ≤
        (π m).condAcceptProb (fun j => b * z j) i := by
      unfold CRScheme.condAcceptProb
      refine expectProdOn_antitone_vec (Finset.univ.erase i)
        (fun j _ => mul_nonneg hb0.le (hz j).1)
        (fun j _ => mul_le_mul_of_nonneg_left (hz j).2 hb0.le)
        (fun j _ => mul_le_of_le_one_left ((hx ⟨0, hk⟩).1 j).1 hb1 |>.trans
          ((hx ⟨0, hk⟩).1 j).2)
        ((hmono m).acceptCond_antitone i)
    exact le_trans h1 h2
  have hxP : P.mem x := fun i => ⟨((hx ⟨0, hk⟩).1 i).1, le_rfl⟩
  have happrox := cvz14_k_matroid_crs_approx hdown π hmono hbc hb0.le hb1
    (fun _ => hcb.1.le) (fun _ => hcb.2) hf hxP
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at happrox
  exact ⟨composeCRS k hdown π, composeCRS_isMonotone hdown π hmono, happrox⟩

end KMatroidIntersectionCRS

/-! ## Section 5: Vondrák `'08` `(1 - 1/e)` Submodular Welfare Approximation -/

section VondrakWelfare

open PNP.DughmiVondrakSubmodularTruthfulLB (IsSubmodularVal isSubmodularUnionInter_of_marginal)

/-- Lift a rational `Valuation n` to a real-valued set function `Finset (Fin n) → ℝ`. -/
def valuationToReal {n : ℕ} (v : Valuation n) (S : Finset (Fin n)) : ℝ :=
  (v.val S : ℝ)

/-- Real lift of a `Valuation n` satisfying `IsSubmodularVal` is nonnegative, monotone, and
submodular (`IsNonnegMonotoneSubmod`). -/
lemma valuationToReal_props {n : ℕ} (v : Valuation n) (hsub : IsSubmodularVal v.val) :
    IsNonnegMonotoneSubmod (valuationToReal v) := by
  refine ⟨fun S => ?_, fun S T hST => ?_, fun S T => ?_⟩
  · dsimp [valuationToReal]; exact_mod_cast v.nonneg S
  · dsimp [valuationToReal]; exact_mod_cast v.mono hST
  · have hui := isSubmodularUnionInter_of_marginal hsub S T
    dsimp [valuationToReal]
    exact_mod_cast hui

/-- Social multilinear extension `∑ i, F_i(x_i)` over fractional allocation `x : Fin m → Fin n → ℝ`. -/
def socialMultilinearExt {m n : ℕ} (v : Fin m → Valuation n) (x : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, multilinearExt (valuationToReal (v i)) (x i)

/-- At `x = 0`, `socialMultilinearExt v 0 = 0`. -/
lemma socialMultilinearExt_zero {m n : ℕ} (v : Fin m → Valuation n) :
    socialMultilinearExt v (fun _ _ => 0) = 0 := by
  unfold socialMultilinearExt
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold multilinearExt expectProd prodWeight prodWeightOn
  have hterm : ∀ S : Finset (Fin n),
      valuationToReal (v i) S * ((∏ _j ∈ S, (0 : ℝ)) * ∏ _j ∈ Finset.univ \ S, (1 : ℝ)) = 0 := by
    intro S
    by_cases hS : S = ∅
    · subst hS; simp [valuationToReal, (v i).norm_empty]
    · obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hp : (∏ _k ∈ S, (0 : ℝ)) = 0 := Finset.prod_eq_zero hjS rfl
      rw [hp, zero_mul, mul_zero]
  exact Finset.sum_eq_zero fun S _ => by simpa using hterm S

/-- General coordinate-wise chain rule for `multilinearExt`:
if `∀ j, HasDerivAt (fun s => x s j) (dx j) t`, then
`HasDerivAt (fun s => multilinearExt f (x s)) (∑ j, dx j * expectProdOn (univ.erase j) (x t) (marginalGain f j)) t`. -/
lemma multilinearExt_hasDerivAt_coord {n : ℕ} (f : Finset (Fin n) → ℝ)
    {x : ℝ → Fin n → ℝ} {dx : Fin n → ℝ} {t : ℝ}
    (hx : ∀ j : Fin n, HasDerivAt (fun s => x s j) (dx j) t) :
    HasDerivAt (fun s => multilinearExt f (x s))
      (∑ j : Fin n, dx j * expectProdOn (Finset.univ.erase j) (x t) (marginalGain f j)) t := by
  have hterm : ∀ S : Finset (Fin n),
      HasDerivAt (fun s => f S * prodWeight (x s) S)
        (f S * ∑ j : Fin n,
          (if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j)
           else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) t := by
    intro S
    have hprod1 : HasDerivAt (fun s => ∏ j ∈ S, x s j)
        (∑ j ∈ S, dx j * ∏ k ∈ S.erase j, x t k) t := by
      have hp := HasDerivAt.finsetProd (u := S) (f := fun j s => x s j)
        (f' := fun j => dx j) (x := t) fun j _ => hx j
      convert hp using 1
      · ext s; exact (Finset.prod_apply s S (fun j s => x s j)).symm
      · refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm]
    have hprod2 : HasDerivAt (fun s => ∏ j ∈ Finset.univ \ S, (1 - x s j))
        (∑ j ∈ Finset.univ \ S, (-dx j) * ∏ k ∈ (Finset.univ \ S).erase j, (1 - x t k)) t := by
      have hp := HasDerivAt.finsetProd (u := Finset.univ \ S)
        (f := fun j s => 1 - x s j) (f' := fun j => -dx j) (x := t) fun j _ =>
        ((hasDerivAt_const t (1 : ℝ)).sub (hx j)).congr_deriv (by ring)
      convert hp using 1
      · ext s; exact (Finset.prod_apply s (Finset.univ \ S) (fun j s => 1 - x s j)).symm
      · refine Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul, mul_comm]
    have hmul := (hprod1.mul hprod2).const_mul (f S)
    convert hmul using 1
    · ext s; simp [prodWeight, prodWeightOn]
    · congr 1
      have hsplit1 : (∑ j : Fin n,
          if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j) else 0) =
          (∑ j ∈ S, dx j * ∏ k ∈ S.erase j, x t k) *
            ∏ j ∈ Finset.univ \ S, (1 - x t j) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsdiff : Finset.univ.erase j \ S.erase j = Finset.univ \ S := by
          ext k; by_cases hkj : k = j <;> simp [hkj, hj]
        unfold prodWeightOn
        rw [hsdiff]; ring
      have hsplit2 : (∑ j : Fin n,
          if j ∈ S then 0 else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S) =
          (∏ j ∈ S, x t j) *
            ∑ j ∈ Finset.univ \ S, (-dx j) * ∏ k ∈ (Finset.univ \ S).erase j, (1 - x t k) := by
        have hf : Finset.univ.filter (fun j => j ∉ S) = Finset.univ \ S := by
          ext k; simp [Finset.mem_sdiff]
        have hif : (∑ j : Fin n,
            if j ∈ S then (0 : ℝ) else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S) =
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
              (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
        rw [hif, hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
        have hsdiff : Finset.univ.erase j \ S = (Finset.univ \ S).erase j := by
          ext k; by_cases hkj : k = j <;> simp [hkj, hjS]
        unfold prodWeightOn
        rw [hsdiff]; ring
      have hcomb : (∑ j : Fin n,
          if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j)
          else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S) =
          (∑ j : Fin n,
            if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j) else 0) +
          (∑ j : Fin n,
            if j ∈ S then 0 else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hcomb, hsplit1, hsplit2]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun S s => f S * prodWeight (x s) S)
    (A' := fun S => f S * ∑ j : Fin n,
      (if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j)
       else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S))
    (x := t) fun S _ => hterm S
  refine hsum.congr_deriv ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcond : (∑ S : Finset (Fin n),
      f S * (if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j)
             else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) =
      dx j * ((Finset.univ.erase j).powerset.sum fun T =>
        (f (insert j T) - f T) * prodWeightOn (Finset.univ.erase j) (x t) T) := by
    have hpart : (∑ S : Finset (Fin n),
        if j ∈ S then f S * (dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j))
        else f S * ((-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) =
        ((Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)).sum fun S =>
          f S * (dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j))) +
        ((Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)).sum fun S =>
          f S * ((-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) := by
      have hs := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) => j ∈ S)
        (fun S => if j ∈ S then
            f S * (dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j))
          else f S * ((-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S))).symm
      rw [hs]
      congr 1
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [(Finset.mem_filter.mp hS).2, ↓reduceIte]
      · refine Finset.sum_congr rfl fun S hS => ?_
        simp only [(Finset.mem_filter.mp hS).2, ↓reduceIte]
    have hL : (∑ S : Finset (Fin n),
        if j ∈ S then f S * (dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j))
        else f S * ((-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) =
        (∑ S : Finset (Fin n),
          f S * (if j ∈ S then dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j)
                 else (-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) := by
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> rfl
    rw [← hL, hpart]
    have hbij1 : (Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)).sum
        (fun S => f S * (dx j * prodWeightOn (Finset.univ.erase j) (x t) (S.erase j))) =
        dx j * ((Finset.univ.erase j).powerset.sum fun T =>
          f (insert j T) * prodWeightOn (Finset.univ.erase j) (x t) T) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase j (Finset.subset_univ S)
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hj1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have hj2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, hEq]
      · intro T hT
        have hjT : j ∉ T := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp hT h)
        refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩,
          Finset.erase_insert hjT⟩
      · intro S hS
        have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
        rw [Finset.insert_erase hjS]
        ring
    have hbij2 : (Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S)).sum
        (fun S => f S * ((-dx j) * prodWeightOn (Finset.univ.erase j) (x t) S)) =
        -(dx j * ((Finset.univ.erase j).powerset.sum fun T =>
          f T * prodWeightOn (Finset.univ.erase j) (x t) T)) := by
      have hf_eq : Finset.univ.filter (fun S : Finset (Fin n) => j ∉ S) =
          (Finset.univ.erase j).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_erase]
        exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
      rw [hf_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => by ring
    rw [hbij1, hbij2, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun T _ => by ring
  rw [hcond]
  rfl

/-- Elementary monotone submodular telescoping bound: for any nonnegative monotone submodular `f`,
`x ∈ [0, 1]^n`, and `S : Finset (Fin n)`:
`f S - multilinearExt f x ≤ ∑ j ∈ S, expectProdOn (Finset.univ.erase j) x (marginalGain f j)`. -/
lemma multilinearExt_monotone_telescoping {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : IsNonnegMonotoneSubmod f) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (S : Finset (Fin n)) :
    f S - multilinearExt f x ≤
      ∑ j ∈ S, expectProdOn (Finset.univ.erase j) x (marginalGain f j) := by
  have hpt : ∀ R : Finset (Fin n),
      f (R ∪ S) - f R ≤ ∑ j ∈ S, marginalGain f j R := by
    intro R
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S' hjS ih =>
        have hsub : f (R ∪ insert j S') - f (R ∪ S') ≤ marginalGain f j R := by
          have hu : R ∪ insert j S' = insert j (R ∪ S') := by
            ext k; simp [Finset.mem_union, Finset.mem_insert]
          rw [hu]
          exact marginalGain_antitone hf.2.1 hf.2.2 j Finset.subset_union_left
        rw [Finset.sum_insert hjS]
        linarith
  have hmono_pt : ∀ R : Finset (Fin n), f S - f R ≤ ∑ j ∈ S, marginalGain f j R := fun R =>
    le_trans (sub_le_sub_right (hf.2.1 Finset.subset_union_right) (f R)) (hpt R)
  have hexp := expectProd_mono hx0 hx1 hmono_pt
  have hL : expectProd x (fun R => f S - f R) = f S - multilinearExt f x := by
    unfold multilinearExt expectProd
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, prodWeight_sum_one, mul_one]
  have hR : expectProd x (fun R => ∑ j ∈ S, marginalGain f j R) =
      ∑ j ∈ S, expectProd x (marginalGain f j) := by
    unfold expectProd
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hL, hR] at hexp
  have hterm : ∀ j ∈ S,
      expectProd x (marginalGain f j) ≤ expectProdOn (Finset.univ.erase j) x (marginalGain f j) := by
    intro j _
    rw [← expectProdOn_univ]
    have hins : insert j (Finset.univ.erase j) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ j)
    have hnot : j ∉ Finset.univ.erase j := Finset.notMem_erase j Finset.univ
    conv_lhs => rw [← hins, expectProdOn_insert hnot]
    have h1 : expectProdOn (Finset.univ.erase j) x (fun R' => marginalGain f j (insert j R')) = 0 := by
      unfold expectProdOn
      refine Finset.sum_eq_zero fun R' _ => ?_
      simp [marginalGain]
    rw [h1, mul_zero, zero_add]
    have hnn : 0 ≤ expectProdOn (Finset.univ.erase j) x (marginalGain f j) := by
      unfold expectProdOn
      refine Finset.sum_nonneg fun R' hR' => mul_nonneg (marginalGain_nonneg hf.2.1 j R')
        (prodWeightOn_nonneg (fun k _ => hx0 k) (fun k _ => hx1 k) (Finset.mem_powerset.mp hR'))
    exact mul_le_of_le_one_left hnn (sub_le_self 1 (hx0 j))
  exact le_trans hexp (Finset.sum_le_sum hterm)

/-- Vondrák `'08` monotone continuous greedy trajectory over the welfare partition polytope
`∑ i, x_{i, j} ≤ 1` (`t ∈ [0, 1]`). -/
structure VondrakCGTrajectory (m n : ℕ) (v : Fin m → Valuation n)
    (x dir : ℝ → Fin m → Fin n → ℝ) : Prop where
  -- Initial point `x(0) = 0`.
  x_zero : x 0 = fun _ _ => 0
  -- Feasibility inside the welfare partition polytope on `t ∈ [0, 1]`.
  x_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, 0 ≤ x t i j ∧ x t i j ≤ 1
  -- Nonnegativity of velocity `dir(t) ≥ 0`.
  dir_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, 0 ≤ dir t i j
  -- Partition-polytope capacity `∑ i, dir(t, i, j) ≤ 1` per item `j`.
  dir_sum_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j, (∑ i : Fin m, dir t i j) ≤ 1
  -- Coordinate-wise ODE `dx_{i, j}/dt = dir(t, i, j)`.
  ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun s => x s i j) (dir t i j) t
  -- Greedy marginal-welfare optimality over every disjoint allocation `a : Alloc m n`.
  greedy_opt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : Alloc m n,
    (∑ i : Fin m, ∑ j ∈ a.bundle i,
      expectProdOn (Finset.univ.erase j) (x t i) (marginalGain (valuationToReal (v i)) j)) ≤
    ∑ i : Fin m, ∑ j : Fin n,
      dir t i j * expectProdOn (Finset.univ.erase j) (x t i)
        (marginalGain (valuationToReal (v i)) j)

/-- **Vondrák `'08` Fractional Continuous Greedy `(1 - 1/e)` Bound
(`vondrak08_monotone_cg_one_sub_inv_exp`):**
Along any `VondrakCGTrajectory` with submodular valuations `∀ i, IsSubmodularVal (v i).val`,
`socialMultilinearExt v (x 1) ≥ (1 - Real.exp (-1)) * (socialWelfare v a_opt : ℝ)` for every
integral allocation `a_opt : Alloc m n`. -/
theorem vondrak08_monotone_cg_one_sub_inv_exp {m n : ℕ} {v : Fin m → Valuation n}
    (hv : ∀ i : Fin m, IsSubmodularVal (v i).val)
    {x dir : ℝ → Fin m → Fin n → ℝ} (htraj : VondrakCGTrajectory m n v x dir)
    (a_opt : Alloc m n) :
    (1 - Real.exp (-1)) * (socialWelfare v a_opt : ℝ) ≤ socialMultilinearExt v (x 1) := by
  let g : ℝ → ℝ := fun t => socialMultilinearExt v (x t)
  let g' : ℝ → ℝ := fun t => ∑ i : Fin m, ∑ j : Fin n,
    dir t i j * expectProdOn (Finset.univ.erase j) (x t i)
      (marginalGain (valuationToReal (v i)) j)
  let OPT : ℝ := (socialWelfare v a_opt : ℝ)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hcomp : ∀ i : Fin m,
        HasDerivAt (fun s => multilinearExt (valuationToReal (v i)) (x s i))
          (∑ j : Fin n, dir t i j * expectProdOn (Finset.univ.erase j) (x t i)
            (marginalGain (valuationToReal (v i)) j)) t := fun i =>
      multilinearExt_hasDerivAt_coord (valuationToReal (v i)) (fun j => htraj.ode t ht i j)
    exact HasDerivAt.fun_sum fun i _ => hcomp i
  let H : ℝ → ℝ := fun t => Real.exp t * (g t - OPT)
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt H (Real.exp t * (g' t + g t - OPT)) t := by
    intro t ht
    have hm := (Real.hasDerivAt_exp t).mul ((hg_deriv t ht).sub (hasDerivAt_const t OPT))
    refine hm.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hH_mono : MonotoneOn H (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hH_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht_icc := Set.Ioo_subset_Icc_self ht
        rw [(hH_deriv t ht_icc).deriv]
        have hopt_le : OPT - g t ≤ g' t := by
          have hsum_tel : OPT - g t ≤
              ∑ i : Fin m, ∑ j ∈ a_opt.bundle i,
                expectProdOn (Finset.univ.erase j) (x t i)
                  (marginalGain (valuationToReal (v i)) j) := by
            have hOPT_eq : OPT = ∑ i : Fin m, valuationToReal (v i) (a_opt.bundle i) := by
              dsimp [OPT, socialWelfare, valuationToReal]
              push_cast; rfl
            rw [hOPT_eq]
            dsimp [g, socialMultilinearExt]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            exact multilinearExt_monotone_telescoping (valuationToReal_props (v i) (hv i))
              (fun j => (htraj.x_box t ht_icc i j).1)
              (fun j => (htraj.x_box t ht_icc i j).2) (a_opt.bundle i)
          exact le_trans hsum_tel (htraj.greedy_opt t ht_icc a_opt)
        exact mul_nonneg (Real.exp_pos t).le (by linarith))
  have h01 := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hH0 : H 0 = -OPT := by
    dsimp [H, g]
    rw [htraj.x_zero, socialMultilinearExt_zero, Real.exp_zero]
    ring
  have hH1 : H 1 = Real.exp 1 * (socialMultilinearExt v (x 1) - OPT) := by
    dsimp [H, g]
  rw [hH0, hH1] at h01
  have hdiv : -OPT / Real.exp 1 ≤ socialMultilinearExt v (x 1) - OPT := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith
  have heq : OPT + -OPT / Real.exp 1 = (1 - Real.exp (-1)) * OPT := by
    rw [Real.exp_neg]
    have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hene]
    ring
  linarith

/-- Finite probability distribution over disjoint item allocations `Alloc m n`. -/
structure AllocDist (m n : ℕ) where
  entries : List (ℝ × Alloc m n)
  nonneg : ∀ q ∈ entries, 0 ≤ q.1
  sum_one : (entries.map Prod.fst).sum = 1

/-- Expectation of `g : Alloc m n → ℝ` under `D : AllocDist m n`. -/
def AllocDist.expect {m n : ℕ} (D : AllocDist m n) (g : Alloc m n → ℝ) : ℝ :=
  (D.entries.map fun q => q.1 * g q.2).sum

-- Lift a sub-allocation `A : Alloc m n` across item `0` (`none` = unallocated, `some i` = item `0`
-- assigned to bidder `i`), shifting existing items by `Fin.succ`.
private def liftAlloc {m n : ℕ} (choice : Option (Fin m)) (A : Alloc m n) : Alloc m (n + 1) where
  bundle i :=
    let rest := (A.bundle i).image Fin.succ
    match choice with
    | some i0 => if i = i0 then insert 0 rest else rest
    | none => rest
  disjoint {i j} hij := by
    have hrest_disj : Disjoint ((A.bundle i).image Fin.succ) ((A.bundle j).image Fin.succ) := by
      rw [Finset.disjoint_left]
      intro y hyi hyj
      rcases Finset.mem_image.mp hyi with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hyj with ⟨x₂, hx₂, heq⟩
      have hx_eq : x₂ = x₁ := Fin.succ_injective _ heq
      subst hx_eq
      exact Finset.disjoint_left.mp (A.disjoint hij) hx₁ hx₂
    have h0_not : ∀ k : Fin m, (0 : Fin (n + 1)) ∉ (A.bundle k).image Fin.succ := by
      intro k hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact Fin.succ_ne_zero x hx
    cases choice with
    | none => exact hrest_disj
    | some i0 =>
        by_cases hi : i = i0
        · have hj : j ≠ i0 := fun hji => hij (hi.trans hji.symm)
          simp only [eq_true hi, eq_false hj, ↓reduceIte]
          exact Finset.disjoint_insert_left.mpr ⟨h0_not j, hrest_disj⟩
        · by_cases hj : j = i0
          · simp only [eq_false hi, eq_true hj, ↓reduceIte]
            exact Finset.disjoint_insert_right.mpr ⟨h0_not i, hrest_disj⟩
          · simp only [eq_false hi, eq_false hj, ↓reduceIte]
            exact hrest_disj

private lemma list_sum_finRange {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  exact (Fin.sum_univ_def f).symm

private lemma list_flatMap_expect {α β γ : Type*}
    (L₁ : List (ℝ × α)) (L₂ : List (ℝ × β)) (combine : α → β → γ) (g : γ → ℝ) :
    ((L₁.flatMap fun a => L₂.map fun b => (a.1 * b.1, combine a.2 b.2)).map
        fun q => q.1 * g q.2).sum =
      (L₁.map fun a => a.1 * (L₂.map fun b => b.1 * g (combine a.2 b.2)).sum).sum := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def]
      rw [ih]
      congr 1
      clear ih L₁
      induction L₂ with
      | nil => simp
      | cons b L₂ ih2 =>
          simp only [List.map_cons, List.sum_cons] at ih2 ⊢
          linarith

private lemma list_flatMap_sum_one {α β γ : Type*}
    (L₁ : List (ℝ × α)) (L₂ : List (ℝ × β)) (combine : α → β → γ)
    (h1 : (L₁.map Prod.fst).sum = 1) (h2 : (L₂.map Prod.fst).sum = 1) :
    ((L₁.flatMap fun a => L₂.map fun b => (a.1 * b.1, combine a.2 b.2)).map Prod.fst).sum = 1 := by
  have heq := list_flatMap_expect L₁ L₂ combine (fun _ => (1 : ℝ))
  simp only [mul_one] at heq ⊢
  rw [heq]
  have h2' : (L₂.map fun b => b.1).sum = 1 := h2
  simp only [h2', mul_one]
  exact h1

/-- Per-item independent randomized rounding distribution of a fractional allocation `x` satisfying
`0 ≤ x i j` and `∑ i, x i j ≤ 1` for every item `j`. -/
def welfarePerItemDist (m n : ℕ) (x : Fin m → Fin n → ℝ)
    (hx0 : ∀ i j, 0 ≤ x i j) (hxsum : ∀ j, (∑ i : Fin m, x i j) ≤ 1) : AllocDist m n :=
  match n with
  | 0 =>
      { entries := [(1, ⟨fun _ => ∅, fun _ => Finset.disjoint_empty_left _⟩)]
        nonneg := fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact zero_le_one
        sum_one := by simp }
  | n + 1 =>
      let D' := welfarePerItemDist m n (fun i k => x i k.succ)
        (fun i k => hx0 i k.succ) (fun k => hxsum k.succ)
      let headEntries : List (ℝ × Option (Fin m)) :=
        (1 - ∑ i : Fin m, x i 0, none) :: (List.finRange m).map fun i => (x i 0, some i)
      { entries := headEntries.flatMap fun c => D'.entries.map fun q =>
          (c.1 * q.1, liftAlloc c.2 q.2)
        nonneg := by
          intro p hp
          rcases List.mem_flatMap.mp hp with ⟨c, hc, hq'⟩
          rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
          have hc0 : 0 ≤ c.1 := by
            simp only [headEntries, List.mem_cons, List.mem_map, List.mem_finRange] at hc
            rcases hc with rfl | ⟨i, _, rfl⟩
            · exact sub_nonneg.mpr (hxsum 0)
            · exact hx0 i 0
          exact mul_nonneg hc0 (D'.nonneg q hq)
        sum_one := by
          refine list_flatMap_sum_one headEntries D'.entries liftAlloc ?_ D'.sum_one
          simp only [headEntries, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
          rw [list_sum_finRange (fun i => x i 0)]
          ring }

private lemma prodWeight_succ_zero_not_mem {n : ℕ} (y : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    prodWeight y (S'.image Fin.succ) =
      (1 - y 0) * prodWeight (fun k => y k.succ) S' := by
  unfold prodWeight prodWeightOn
  have h1 : (∏ j ∈ S'.image Fin.succ, y j) = ∏ k ∈ S', y k.succ :=
    Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)
  have h2 : (∏ j ∈ Finset.univ \ S'.image Fin.succ, (1 - y j)) =
      (1 - y 0) * ∏ k ∈ Finset.univ \ S', (1 - y k.succ) := by
    have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ \ S'.image Fin.succ := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      exact Fin.succ_ne_zero k hk
    rw [← Finset.mul_prod_erase (Finset.univ \ S'.image Fin.succ) (fun j => 1 - y j) h0_mem]
    congr 1
    have hsdiff : (Finset.univ \ S'.image Fin.succ).erase 0 =
        (Finset.univ \ S').image Fin.succ := by
      ext j
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
          simp only [Finset.mem_erase, Fin.succ_ne_zero, ne_eq, not_false_eq_true, Finset.mem_sdiff,
            Finset.mem_univ, Finset.mem_image, Fin.succ_inj, exists_eq_right, true_and]
    rw [hsdiff]
    exact Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)
  rw [h1, h2]
  ring

private lemma prodWeight_succ_zero_mem {n : ℕ} (y : Fin (n + 1) → ℝ) (S' : Finset (Fin n)) :
    prodWeight y (insert 0 (S'.image Fin.succ)) =
      y 0 * prodWeight (fun k => y k.succ) S' := by
  unfold prodWeight prodWeightOn
  have h0_not : (0 : Fin (n + 1)) ∉ S'.image Fin.succ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    exact Fin.succ_ne_zero k hk
  have h1 : (∏ j ∈ insert 0 (S'.image Fin.succ), y j) = y 0 * ∏ k ∈ S', y k.succ := by
    rw [Finset.prod_insert h0_not, Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)]
  have h2 : (∏ j ∈ Finset.univ \ insert 0 (S'.image Fin.succ), (1 - y j)) =
      ∏ k ∈ Finset.univ \ S', (1 - y k.succ) := by
    have hsdiff : Finset.univ \ insert 0 (S'.image Fin.succ) =
        (Finset.univ \ S').image Fin.succ := by
      ext j
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Fin.succ_ne_zero,
            Finset.mem_image, Fin.succ_inj, exists_eq_right, false_or, true_and]
    rw [hsdiff]
    exact Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ h)
  rw [h1, h2]
  ring

private lemma expectProd_succ_split {n : ℕ} (y : Fin (n + 1) → ℝ) (g : Finset (Fin (n + 1)) → ℝ) :
    expectProd y g =
      y 0 * expectProd (fun k => y k.succ) (fun S' => g (insert 0 (S'.image Fin.succ))) +
      (1 - y 0) * expectProd (fun k => y k.succ) (fun S' => g (S'.image Fin.succ)) := by
  unfold expectProd
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (n + 1))))
    (fun S => (0 : Fin (n + 1)) ∈ S) (fun S => g S * prodWeight y S)).symm
  rw [hpart]
  have h1 : (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S).sum
      (fun S => g S * prodWeight y S) =
      y 0 * ∑ S' : Finset (Fin n),
        g (insert 0 (S'.image Fin.succ)) * prodWeight (fun k => y k.succ) S' := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S' _ => insert 0 (S'.image Fin.succ)) ?_ ?_ ?_ ?_
    · intro S' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩
    · intro S₁ _ S₂ _ hEq
      ext k
      have hk := Finset.ext_iff.mp hEq k.succ
      simpa only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
        Fin.succ_inj, exists_eq_right] using hk
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun k : Fin n => k.succ ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      cases j using Fin.cases with
      | zero => simp [h0]
      | succ k =>
          simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image,
            Fin.succ_inj, exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro S' _
      rw [prodWeight_succ_zero_mem]
      ring
  have h2 : (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S).sum
      (fun S => g S * prodWeight y S) =
      (1 - y 0) * ∑ S' : Finset (Fin n),
        g (S'.image Fin.succ) * prodWeight (fun k => y k.succ) S' := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S' _ => S'.image Fin.succ) ?_ ?_ ?_ ?_
    · intro S' _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      exact Fin.succ_ne_zero k hk
    · intro S₁ _ S₂ _ hEq
      ext k
      have hk := Finset.ext_iff.mp hEq k.succ
      simpa only [Finset.mem_image, Fin.succ_inj, exists_eq_right] using hk
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨Finset.univ.filter (fun k : Fin n => k.succ ∈ S), Finset.mem_univ _, ?_⟩
      ext j
      cases j using Fin.cases with
      | zero => simp [h0]
      | succ k =>
          simp only [Finset.mem_image, Fin.succ_inj, exists_eq_right, Finset.mem_filter,
            Finset.mem_univ, true_and]
    · intro S' _
      rw [prodWeight_succ_zero_not_mem]
      ring
  rw [h1, h2]

/-- Each bidder `i`'s bundle under `welfarePerItemDist` has the exact product distribution
`x i`: `𝔼[g (A.bundle i)] = expectProd (x i) g` for all `g : Finset (Fin n) → ℝ`. -/
theorem welfarePerItemDist_expect_bundle {m n : ℕ} (x : Fin m → Fin n → ℝ)
    (hx0 : ∀ i j, 0 ≤ x i j) (hxsum : ∀ j, (∑ i : Fin m, x i j) ≤ 1)
    (i : Fin m) (g : Finset (Fin n) → ℝ) :
    (welfarePerItemDist m n x hx0 hxsum).expect (fun A => g (A.bundle i)) =
      expectProd (x i) g := by
  induction n with
  | zero =>
      simp only [welfarePerItemDist, AllocDist.expect, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, one_mul]
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_forall_notMem fun j => Fin.elim0 j
      unfold expectProd prodWeight prodWeightOn
      rw [huniv, Finset.sum_singleton]
      simp
  | succ n ih =>
      let x' : Fin m → Fin n → ℝ := fun a k => x a k.succ
      let hx0' : ∀ a k, 0 ≤ x' a k := fun a k => hx0 a k.succ
      let hxsum' : ∀ k, (∑ a : Fin m, x' a k) ≤ 1 := fun k => hxsum k.succ
      let D' := welfarePerItemDist m n x' hx0' hxsum'
      let headEntries : List (ℝ × Option (Fin m)) :=
        (1 - ∑ a : Fin m, x a 0, none) :: (List.finRange m).map fun a => (x a 0, some a)
      have hflat :
          (welfarePerItemDist m (n + 1) x hx0 hxsum).expect (fun A => g (A.bundle i)) =
            (headEntries.map fun c =>
              c.1 * D'.expect (fun A' => g ((liftAlloc c.2 A').bundle i))).sum := by
        unfold welfarePerItemDist AllocDist.expect
        exact list_flatMap_expect headEntries D'.entries liftAlloc (fun A => g (A.bundle i))
      rw [hflat]
      have hnone : D'.expect (fun A' => g ((liftAlloc none A').bundle i)) =
          expectProd (x' i) (fun S' => g (S'.image Fin.succ)) := by
        simpa [liftAlloc] using ih x' hx0' hxsum' (fun S' => g (S'.image Fin.succ))
      have hsome : ∀ a : Fin m, D'.expect (fun A' => g ((liftAlloc (some a) A').bundle i)) =
          if i = a then expectProd (x' i) (fun S' => g (insert 0 (S'.image Fin.succ)))
          else expectProd (x' i) (fun S' => g (S'.image Fin.succ)) := by
        intro a
        by_cases hia : i = a
        · simp only [eq_true hia, ↓reduceIte, liftAlloc]
          exact ih x' hx0' hxsum' (fun S' => g (insert 0 (S'.image Fin.succ)))
        · simp only [eq_false hia, ↓reduceIte, liftAlloc]
          exact ih x' hx0' hxsum' (fun S' => g (S'.image Fin.succ))
      simp only [headEntries, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, hnone]
      have hmap : ((List.finRange m).map fun a =>
          x a 0 * D'.expect (fun A' => g ((liftAlloc (some a) A').bundle i))).sum =
          ∑ a : Fin m, x a 0 *
            (if i = a then expectProd (x' i) (fun S' => g (insert 0 (S'.image Fin.succ)))
             else expectProd (x' i) (fun S' => g (S'.image Fin.succ))) := by
        rw [list_sum_finRange]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsome a]
      rw [hmap]
      let E₁ : ℝ := expectProd (x' i) (fun S' => g (insert 0 (S'.image Fin.succ)))
      let E₀ : ℝ := expectProd (x' i) (fun S' => g (S'.image Fin.succ))
      have hsplit : (∑ a : Fin m, x a 0 * (if i = a then E₁ else E₀)) =
          x i 0 * E₁ + ((∑ a : Fin m, x a 0) - x i 0) * E₀ := by
        have hi_split : (∑ a : Fin m, x a 0 * (if i = a then E₁ else E₀)) =
            x i 0 * E₁ + ∑ a ∈ Finset.univ.erase i, x a 0 * E₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun a ha => ?_
            have hne : i ≠ a := (Finset.ne_of_mem_erase ha).symm
            simp only [eq_false hne, ↓reduceIte]
        have hsum_erase : (∑ a ∈ Finset.univ.erase i, x a 0 * E₀) =
            ((∑ a : Fin m, x a 0) - x i 0) * E₀ := by
          rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
        rw [hi_split, hsum_erase]
      change (1 - ∑ a : Fin m, x a 0) * E₀ +
          (∑ a : Fin m, x a 0 * (if i = a then E₁ else E₀)) = expectProd (x i) g
      rw [hsplit, expectProd_succ_split (x i) g]
      change (1 - ∑ a : Fin m, x a 0) * E₀ + (x i 0 * E₁ + ((∑ a : Fin m, x a 0) - x i 0) * E₀) =
        x i 0 * E₁ + (1 - x i 0) * E₀
      ring

/-- Exact equality between expected rounded social welfare under `welfarePerItemDist` and the
social multilinear extension `socialMultilinearExt v x`. -/
theorem welfarePerItemDist_expect_eq {m n : ℕ} (v : Fin m → Valuation n)
    (x : Fin m → Fin n → ℝ) (hx0 : ∀ i j, 0 ≤ x i j) (hxsum : ∀ j, (∑ i : Fin m, x i j) ≤ 1) :
    (welfarePerItemDist m n x hx0 hxsum).expect (fun A => (socialWelfare v A : ℝ)) =
      socialMultilinearExt v x := by
  let D := welfarePerItemDist m n x hx0 hxsum
  have hlin : D.expect (fun A => (socialWelfare v A : ℝ)) =
      ∑ i : Fin m, D.expect (fun A => valuationToReal (v i) (A.bundle i)) := by
    unfold AllocDist.expect
    have hsum_entries : (D.entries.map fun q => q.1 * (socialWelfare v q.2 : ℝ)).sum =
        (D.entries.map fun q => ∑ i : Fin m, q.1 * valuationToReal (v i) (q.2.bundle i)).sum := by
      congr 1
      refine List.map_congr_left fun q _ => ?_
      dsimp [socialWelfare, valuationToReal]
      push_cast
      rw [Finset.mul_sum]
    rw [hsum_entries]
    clear hsum_entries
    induction D.entries with
    | nil => simp
    | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, ← Finset.sum_add_distrib]
  rw [hlin]
  unfold socialMultilinearExt multilinearExt
  refine Finset.sum_congr rfl fun i _ => ?_
  exact welfarePerItemDist_expect_bundle x hx0 hxsum i (valuationToReal (v i))

private lemma list_weighted_le_const {α : Type*} (L : List (ℝ × α)) (g : α → ℝ) (E : ℝ)
    (hle : ∀ q ∈ L, q.1 * g q.2 ≤ q.1 * E) :
    (L.map fun p => p.1 * g p.2).sum ≤ (L.map Prod.fst).sum * E := by
  induction L with
  | nil => simp
  | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle q (by simp)
      have h2 := ih (fun p hp => hle p (by simp [hp]))
      linarith

private lemma list_weighted_lt_const {α : Type*} (L : List (ℝ × α)) (g : α → ℝ) (E : ℝ)
    (q₀ : ℝ × α) (hq₀ : q₀ ∈ L) (hpos : 0 < q₀.1) (hlt : g q₀.2 < E)
    (hle : ∀ q ∈ L, q.1 * g q.2 ≤ q.1 * E) :
    (L.map fun p => p.1 * g p.2).sum < (L.map Prod.fst).sum * E := by
  induction L with
  | nil => simp at hq₀
  | cons q qs ih =>
      simp only [List.mem_cons] at hq₀
      simp only [List.map_cons, List.sum_cons]
      rcases hq₀ with rfl | hq₀_qs
      · have hs : q₀.1 * g q₀.2 < q₀.1 * E := mul_lt_mul_of_pos_left hlt hpos
        have ht := list_weighted_le_const qs g E (fun p hp => hle p (by simp [hp]))
        linarith
      · have hh := hle q (by simp)
        have ht := ih hq₀_qs (fun p hp => hle p (by simp [hp]))
        linarith

private lemma list_sum_nonpos_of_nonpos {α : Type*} (L : List (ℝ × α))
    (hnp : ∀ q ∈ L, q.1 ≤ 0) : (L.map Prod.fst).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonpos (hnp q (by simp)) (ih (fun p hp => hnp p (by simp [hp])))

private lemma exists_mem_ge_expect {α : Type*} (L : List (ℝ × α)) (g : α → ℝ)
    (hnn : ∀ q ∈ L, 0 ≤ q.1) (hsum : (L.map Prod.fst).sum = 1) :
    ∃ q ∈ L, (L.map fun p => p.1 * g p.2).sum ≤ g q.2 := by
  by_contra hnone
  push Not at hnone
  let E : ℝ := (L.map fun p => p.1 * g p.2).sum
  have hle : ∀ q ∈ L, q.1 * g q.2 ≤ q.1 * E := fun q hq =>
    mul_le_mul_of_nonneg_left (hnone q hq).le (hnn q hq)
  have hex : ∃ q ∈ L, 0 < q.1 := by
    by_contra hzero
    push Not at hzero
    have hsz := list_sum_nonpos_of_nonpos L hzero
    linarith
  rcases hex with ⟨q₀, hq₀, hpos⟩
  have hlt_sum := list_weighted_lt_const L g E q₀ hq₀ hpos (hnone q₀ hq₀) hle
  rw [hsum, one_mul] at hlt_sum
  exact (lt_irrefl E) hlt_sum

/-- **Vondrák `'08` Integral Submodular Welfare `(1 - 1/e)` Approximation
(`vondrak08_submodular_welfare_approx`):**
Combining the `VondrakCGTrajectory` continuous greedy bound with per-item independent rounding
(`welfarePerItemDist`) yields an explicit disjoint integral allocation `a_alg : Alloc m n` with
`(socialWelfare v a_alg : ℝ) ≥ (1 - Real.exp (-1)) * (socialWelfare v a_opt : ℝ)` for every
allocation `a_opt : Alloc m n`. -/
theorem vondrak08_submodular_welfare_approx {m n : ℕ} {v : Fin m → Valuation n}
    (hv : ∀ i : Fin m, IsSubmodularVal (v i).val)
    {x dir : ℝ → Fin m → Fin n → ℝ} (htraj : VondrakCGTrajectory m n v x dir)
    (hxsum : ∀ j, (∑ i : Fin m, x 1 i j) ≤ 1) (a_opt : Alloc m n) :
    ∃ a_alg : Alloc m n,
      (1 - Real.exp (-1)) * (socialWelfare v a_opt : ℝ) ≤ (socialWelfare v a_alg : ℝ) := by
  have hfrac := vondrak08_monotone_cg_one_sub_inv_exp hv htraj a_opt
  let hx0 : ∀ i j, 0 ≤ x 1 i j := fun i j => (htraj.x_box 1 ⟨zero_le_one, le_rfl⟩ i j).1
  let D := welfarePerItemDist m n (x 1) hx0 hxsum
  have hexp := welfarePerItemDist_expect_eq v (x 1) hx0 hxsum
  obtain ⟨q, _, hq⟩ := exists_mem_ge_expect D.entries (fun A => (socialWelfare v A : ℝ)) D.nonneg D.sum_one
  refine ⟨q.2, le_trans hfrac ?_⟩
  rw [← hexp]
  exact hq

end VondrakWelfare

end PNP.ContentionResolutionSubmodularCore
