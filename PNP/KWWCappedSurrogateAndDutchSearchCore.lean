/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capped-Surrogate Bernoulli Decomposition & Descending-Price Dutch Search Coordination

This module formalizes the non-exposure capped-surrogate framework and descending-price Dutch
auction search coordination equivalence of **Robert Kleinberg, Bo Waggoner, and E. Glen Weyl**
(*Proceedings of the 2016 ACM Conference on Economics and Computation*, EC 2016,
`doi:10.1145/2940716.2940760`).

## Main Components

1. **Finite Probability Distributions & Independent Product Conditioning (`Section 1`):**
   - Defines finite-support discrete probability distributions `ProbDist Ω`, expectations,
     point-mass and Bernoulli distributions, independent product distributions `prodDist`, and
     slice-based conditional expectation `condExpect` with exact single-coordinate peeling
     `condExpect_insert`.
2. **Pandora Boxes, Reservation Values, & Bernoulli Capped Decomposition (`Section 2`):**
   - Defines `PandoraBox Ω`, positive excess `surplus B τ = 𝔼[max(X - τ, 0)]`, capped surrogate
     `κ = min(X, σ)`, and excess `max(X - σ, 0)`.
   - Proves continuity and antitonicity of `surplus`, constructive Intermediate-Value-Theorem
     existence of reservation prices (`exists_reservationValue`), the general indicator-weighted
     Bernoulli decomposition (`kww_bernoulli_decomposition`), and the closed-form two-point
     Bernoulli formula `σ = v - c / p` (`bernoulliBox_reservationValue`).
3. **Adaptive Search Policies, Amortization Identity, & Free-Info Upper Bound (`Section 3`):**
   - Models general adaptive sequential inspection policies as inductive decision trees
     `SearchPolicy n Ω ℱ` enforcing obligatory inspection (`A ⊆ I`) and no repeated probing.
   - Proves the exact arbitrary-cap amortization identity (`kww_general_cap_amortization`),
     specializing at reservation prices `σ` to the KWW utility-surrogate-exposure identity
     (`kww_utility_eq_surrogate_sub_exposure`), exact non-exposure equality
     (`kww_non_exposure_eq`), and the free-information surrogate upper bound
     `𝔼[∑_{i ∈ A} X_i - ∑_{i ∈ I} c_i] ≤ 𝔼[max_{S ∈ ℱ} ∑_{i ∈ S} κ_i]`
     (`kww_free_info_surrogate_upper_bound`).
   - Proves an unconditional finite-horizon Bellman DP upper bound (`bellmanVal_ge_policy_utility`)
     over all valid adaptive search policies.
4. **Descending-Price Dutch Search Coordination Equivalence & Witness (`Section 4`):**
   - Proves single-box best-response optimality in a descending-price clock against any competing
     threshold `t` (`kww_dutch_single_box_best_response`).
   - Constructs the `n`-box descending-price Dutch search policy `dutchSearchPolicy` and proves
     its validity, zero exposure, exact pointwise equivalence to `max(0, max_i κ_i)`, and exact
     global optimality (`kww_dutch_search_exact_optimality`).
   - Verifies an exact rational 2-box witness separating optimal non-exposed Dutch search (`4`)
     from an exposed policy (`3`).
-/

set_option autoImplicit false

namespace PNP.KWWCappedSurrogateAndDutchSearchCore

open scoped BigOperators

/-! ## Section 1: Finite Probability Distributions & Independent Product Conditioning -/

section FiniteProbDist

/-- A finite-support discrete probability distribution on a `Fintype` sample space `Ω`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  -- Probability mass function assigning a nonnegative weight to each outcome.
  pmf : Ω → ℝ
  -- Nonnegativity of every probability mass.
  nonneg : ∀ ω, 0 ≤ pmf ω
  -- Normalization: total probability mass equals `1`.
  sum_one : ∑ ω : Ω, pmf ω = 1

/-- Expectation `𝔼_{ω ~ D}[f ω]` of a real-valued random variable `f` under `D`. -/
def ProbDist.expect {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, D.pmf ω * f ω

/-- Expectation of a constant function equals that constant. -/
theorem ProbDist.expect_const {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (c : ℝ) :
    D.expect (fun _ => c) = c := by
  unfold ProbDist.expect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Expectation is additive. -/
theorem ProbDist.expect_add {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f g : Ω → ℝ) :
    D.expect (fun ω => f ω + g ω) = D.expect f + D.expect g := by
  unfold ProbDist.expect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Expectation preserves subtraction. -/
theorem ProbDist.expect_sub {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f g : Ω → ℝ) :
    D.expect (fun ω => f ω - g ω) = D.expect f - D.expect g := by
  unfold ProbDist.expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Expectation pulls out a left constant scalar factor. -/
theorem ProbDist.expect_const_mul {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (c : ℝ) (f : Ω → ℝ) :
    D.expect (fun ω => c * f ω) = c * D.expect f := by
  unfold ProbDist.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- Expectation commutes with finite sums. -/
theorem ProbDist.expect_sum {Ω ι : Type*} [Fintype Ω] (D : ProbDist Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    D.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, D.expect (f i) := by
  unfold ProbDist.expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation is monotone with respect to pointwise inequalities. -/
theorem ProbDist.expect_mono {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : D.expect f ≤ D.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (D.nonneg ω)

/-- Expectation of a nonnegative random variable is nonnegative. -/
theorem ProbDist.expect_nonneg {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {f : Ω → ℝ}
    (h : ∀ ω, 0 ≤ f ω) : 0 ≤ D.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (D.nonneg ω) (h ω)

/-- Expectation respects pointwise equality. -/
theorem ProbDist.expect_congr {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω = g ω) : D.expect f = D.expect g := by
  unfold ProbDist.expect
  exact Finset.sum_congr rfl fun ω _ => by rw [h ω]

/-- Point-mass (deterministic) distribution concentrated on `ω₀ : Ω`. -/
def ProbDist.pointMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) : ProbDist Ω where
  pmf ω := if ω = ω₀ then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_one := by simp

/-- Expectation under a point-mass distribution evaluates at the support point. -/
theorem ProbDist.expect_pointMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) (f : Ω → ℝ) :
    (ProbDist.pointMass ω₀).expect f = f ω₀ := by
  unfold ProbDist.expect ProbDist.pointMass
  simp

/-- Two-point Bernoulli distribution on `Bool` assigning probability `p` to `true` and `1 - p` to
`false`. -/
def ProbDist.bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool where
  pmf b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Closed-form expectation under a `Bool` Bernoulli distribution. -/
theorem ProbDist.expect_bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    (ProbDist.bernoulli p hp0 hp1).expect f = p * f true + (1 - p) * f false := by
  unfold ProbDist.expect ProbDist.bernoulli
  simp

/-- Independent product distribution over `n` finite spaces `Ω : Fin n → Type*`. -/
def prodDist {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (D : ∀ i : Fin n, ProbDist (Ω i)) : ProbDist (∀ i : Fin n, Ω i) where
  pmf ω := ∏ i : Fin n, (D i).pmf (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (D i).nonneg (ω i)
  sum_one := by
    rw [← Fintype.prod_sum fun i x => (D i).pmf x]
    exact Finset.prod_eq_one fun i _ => (D i).sum_one

/-- Coordinate slice of `∀ i, Ω i` fixing all coordinates outside `U` to `base`. -/
def coordSlice {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) : Finset (∀ i : Fin n, Ω i) :=
  Finset.univ.filter fun ω => ∀ j : Fin n, j ∉ U → ω j = base j

/-- Conditional expectation over the independent coordinates `U`, holding coordinates outside `U`
fixed at `base`. -/
def condExpect {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (D : ∀ i : Fin n, ProbDist (Ω i)) (U : Finset (Fin n))
    (base : ∀ i : Fin n, Ω i) (f : (∀ i : Fin n, Ω i) → ℝ) : ℝ :=
  ∑ ω ∈ coordSlice U base, (∏ i ∈ U, (D i).pmf (ω i)) * f ω

/-- Conditional expectation over `∅` evaluates directly at `base`. -/
theorem condExpect_empty {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (D : ∀ i : Fin n, ProbDist (Ω i)) (base : ∀ i : Fin n, Ω i)
    (f : (∀ i : Fin n, Ω i) → ℝ) :
    condExpect D ∅ base f = f base := by
  unfold condExpect coordSlice
  have hslice : (Finset.univ.filter fun ω : ∀ i, Ω i => ∀ j, j ∉ (∅ : Finset (Fin n)) →
      ω j = base j) = {base} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
      forall_true_left, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  rw [hslice]
  simp

/-- Conditional expectation over all coordinates `Finset.univ` equals total product expectation. -/
theorem condExpect_univ {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (D : ∀ i : Fin n, ProbDist (Ω i)) (base : ∀ i : Fin n, Ω i)
    (f : (∀ i : Fin n, Ω i) → ℝ) :
    condExpect D Finset.univ base f = (prodDist D).expect f := by
  unfold condExpect coordSlice prodDist ProbDist.expect
  have hslice : (Finset.univ.filter fun ω : ∀ i, Ω i =>
      ∀ j, j ∉ (Finset.univ : Finset (Fin n)) → ω j = base j) = Finset.univ := by
    ext ω
    simp
  rw [hslice]

/-- Exact single-coordinate peeling for independent product conditional expectations: averaging over
`insert i U` (`i ∉ U`) equals taking expectation over `x ~ D i` of averaging over `U` with
coordinate `i` updated to `x`. -/
theorem condExpect_insert {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    {i : Fin n} {U : Finset (Fin n)} (hi : i ∉ U)
    (base : ∀ j : Fin n, Ω j) (f : (∀ j : Fin n, Ω j) → ℝ) :
    condExpect D (insert i U) base f =
      (D i).expect (fun x => condExpect D U (Function.update base i x) f) := by
  unfold condExpect ProbDist.expect
  have hpart : coordSlice (insert i U) base =
      Finset.univ.biUnion (fun x : Ω i => coordSlice U (Function.update base i x)) := by
    ext ω
    simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, not_or]
    constructor
    · intro h
      refine ⟨ω i, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact h j ⟨hji, hj⟩
    · rintro ⟨x, hx⟩ j ⟨hji, hj⟩
      have := hx j hj
      rwa [Function.update_of_ne hji] at this
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Ω i)))
      (fun x : Ω i => coordSlice U (Function.update base i x)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have e1 := h1 i hi
    have e2 := h2 i hi
    simp only [Function.update_self] at e1 e2
    exact hne (e1.symm.trans e2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
  have hωi : ω i = x := by
    have := hω i hi
    simpa using this
  rw [Finset.prod_insert hi, hωi, mul_assoc]

/-- Conditional expectation of a constant equals that constant. -/
theorem condExpect_const {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) (c : ℝ) :
    condExpect D U base (fun _ => c) = c := by
  induction U using Finset.induction_on generalizing base with
  | empty => exact condExpect_empty D base (fun _ => c)
  | @insert i U hi ih =>
      rw [condExpect_insert D hi base]
      have hcongr : (fun x => condExpect D U (Function.update base i x) (fun _ => c)) =
          (fun _ => c) := funext fun x => ih (Function.update base i x)
      rw [hcongr, (D i).expect_const]

/-- Conditional expectation is additive. -/
theorem condExpect_add {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) (f g : (∀ i : Fin n, Ω i) → ℝ) :
    condExpect D U base (fun ω => f ω + g ω) = condExpect D U base f + condExpect D U base g := by
  unfold condExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Conditional expectation preserves subtraction. -/
theorem condExpect_sub {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) (f g : (∀ i : Fin n, Ω i) → ℝ) :
    condExpect D U base (fun ω => f ω - g ω) = condExpect D U base f - condExpect D U base g := by
  unfold condExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Conditional expectation is monotone on the slice `coordSlice U base`. -/
theorem condExpect_mono {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) {f g : (∀ i : Fin n, Ω i) → ℝ}
    (h : ∀ ω ∈ coordSlice U base, f ω ≤ g ω) :
    condExpect D U base f ≤ condExpect D U base g :=
  Finset.sum_le_sum fun ω hω =>
    mul_le_mul_of_nonneg_left (h ω hω) (Finset.prod_nonneg fun i _ => (D i).nonneg (ω i))

/-- Conditional expectation depends only on values inside `coordSlice U base`. -/
theorem condExpect_congr {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) {f g : (∀ i : Fin n, Ω i) → ℝ}
    (h : ∀ ω ∈ coordSlice U base, f ω = g ω) :
    condExpect D U base f = condExpect D U base g :=
  Finset.sum_congr rfl fun ω hω => by rw [h ω hω]

/-- Conditional expectation commutes with finite sums. -/
theorem condExpect_sum {n : ℕ} {Ω : Fin n → Type*} {ι : Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i) (s : Finset ι)
    (f : ι → (∀ i : Fin n, Ω i) → ℝ) :
    condExpect D U base (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, condExpect D U base (f j) := by
  unfold condExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Conditional expectation of a function that depends only on coordinate `i ∈ U` equals its
marginal expectation under `D i`. -/
theorem condExpect_single_coord {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    {i : Fin n} {U : Finset (Fin n)} (hi : i ∈ U) (base : ∀ j : Fin n, Ω j)
    (g : Ω i → ℝ) :
    condExpect D U base (fun ω => g (ω i)) = (D i).expect g := by
  have hins : U = insert i (U.erase i) := (Finset.insert_erase hi).symm
  rw [hins, condExpect_insert D (Finset.notMem_erase i U) base]
  refine (D i).expect_congr fun x => ?_
  have hconst : condExpect D (U.erase i) (Function.update base i x) (fun ω => g (ω i)) =
      condExpect D (U.erase i) (Function.update base i x) (fun _ => g x) := by
    refine condExpect_congr D (U.erase i) (Function.update base i x) fun ω hω => ?_
    simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hωi := hω i (Finset.notMem_erase i U)
    simp only [Function.update_self] at hωi
    rw [hωi]
  rw [hconst, condExpect_const]

/-- Marginal expectation of a single coordinate under `prodDist` equals its individual expectation. -/
theorem prodDist_expect_coord {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (D : ∀ i : Fin n, ProbDist (Ω i))
    (i : Fin n) (base : ∀ j : Fin n, Ω j) (g : Ω i → ℝ) :
    (prodDist D).expect (fun ω => g (ω i)) = (D i).expect g := by
  rw [← condExpect_univ D base]
  exact condExpect_single_coord D (Finset.mem_univ i) base g

end FiniteProbDist

/-! ## Section 2: Pandora Boxes, Reservation Values, & KWW '16 Bernoulli Decomposition -/

section PandoraBoxAndSurrogate

/-- A finite-support Pandora's box: probability distribution `dist`, reward `val`, and nonnegative
inspection cost `cost`. -/
structure PandoraBox (Ω : Type*) [Fintype Ω] where
  -- Probability distribution over box outcomes.
  dist : ProbDist Ω
  -- Realized reward for each outcome.
  val : Ω → ℝ
  -- Nonnegative inspection cost paid to open the box.
  cost : ℝ
  -- Proof that the inspection cost is nonnegative.
  cost_nonneg : 0 ≤ cost

/-- Positive excess (option value) `surplus B τ = 𝔼[max(X - τ, 0)]` above threshold `τ`. -/
def PandoraBox.surplus {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (τ : ℝ) : ℝ :=
  B.dist.expect (fun ω => max (B.val ω - τ) 0)

/-- Capped surrogate value `κ(ω) = min(X(ω), σ)` at cap `σ`. -/
def PandoraBox.cappedVal {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (σ : ℝ) (ω : Ω) : ℝ :=
  min (B.val ω) σ

/-- Above-cap excess `max(X(ω) - σ, 0)` at cap `σ`. -/
def PandoraBox.excessVal {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (σ : ℝ) (ω : Ω) : ℝ :=
  max (B.val ω - σ) 0

/-- Bernoulli indicator `1_{X(ω) > σ}` of the above-cap event. -/
noncomputable def PandoraBox.aboveCapInd {Ω : Type*} [Fintype Ω]
    (B : PandoraBox Ω) (σ : ℝ) (ω : Ω) : ℝ :=
  if B.val ω > σ then 1 else 0

/-- Weitzman / KWW reservation-price predicate: `σ` is a reservation value for `B` iff
`𝔼[max(X - σ, 0)] = c`. -/
def PandoraBox.IsReservationValue {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (σ : ℝ) : Prop :=
  B.surplus σ = B.cost

/-- Pointwise fundamental identity `x = min x σ + max (x - σ) 0` for all reals `x, σ`. -/
theorem real_eq_min_add_max_sub (x σ : ℝ) : x = min x σ + max (x - σ) 0 := by
  by_cases h : x ≤ σ
  · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
  · push Not at h
    rw [min_eq_right h.le, max_eq_left (by linarith)]
    ring

/-- Pointwise capped-plus-excess decomposition `val ω = cappedVal σ ω + excessVal σ ω`. -/
theorem PandoraBox.val_eq_capped_add_excess {Ω : Type*} [Fintype Ω]
    (B : PandoraBox Ω) (σ : ℝ) (ω : Ω) :
    B.val ω = B.cappedVal σ ω + B.excessVal σ ω :=
  real_eq_min_add_max_sub (B.val ω) σ

/-- **KWW '16 Bernoulli Decomposition (`kww_bernoulli_decomposition`):**
For every box `B` and cap `σ`, the realized value decomposes as
`X = κ + 1_{X > σ} · (X - σ)` where `κ = min(X, σ)`; moreover, when `σ` is a reservation value,
the expected Bernoulli above-cap excess equals the inspection cost `c`. -/
theorem kww_bernoulli_decomposition {Ω : Type*} [Fintype Ω]
    (B : PandoraBox Ω) (σ : ℝ) :
    (∀ ω, B.val ω = B.cappedVal σ ω + B.aboveCapInd σ ω * (B.val ω - σ)) ∧
    (B.IsReservationValue σ →
      B.dist.expect (fun ω => B.aboveCapInd σ ω * (B.val ω - σ)) = B.cost) := by
  have hind : ∀ ω, B.aboveCapInd σ ω * (B.val ω - σ) = B.excessVal σ ω := by
    intro ω
    unfold PandoraBox.aboveCapInd PandoraBox.excessVal
    split_ifs with h
    · rw [one_mul, max_eq_left (by linarith)]
    · push Not at h
      rw [zero_mul, max_eq_right (by linarith)]
  refine ⟨fun ω => by rw [hind ω]; exact B.val_eq_capped_add_excess σ ω, fun hσ => ?_⟩
  rw [B.dist.expect_congr hind]
  exact hσ

/-- Excess `B.surplus τ` is nonnegative for every threshold `τ`. -/
theorem PandoraBox.surplus_nonneg {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (τ : ℝ) :
    0 ≤ B.surplus τ :=
  B.dist.expect_nonneg fun _ => le_max_right _ _

/-- Excess `B.surplus τ` is antitone (nonincreasing) in `τ`. -/
theorem PandoraBox.surplus_antitone {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) :
    Antitone B.surplus := by
  intro τ₁ τ₂ hle
  exact B.dist.expect_mono fun ω => max_le_max_right 0 (by linarith)

/-- Excess `B.surplus τ` is continuous in `τ`. -/
theorem PandoraBox.surplus_continuous {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) :
    Continuous B.surplus := by
  unfold PandoraBox.surplus ProbDist.expect
  refine continuous_finsetSum Finset.univ fun ω _ => ?_
  exact continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)

/-- Excess vanishes whenever `τ` dominates every outcome in the support. -/
theorem PandoraBox.surplus_eq_zero_of_ge {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) {τ : ℝ}
    (hτ : ∀ ω, B.val ω ≤ τ) : B.surplus τ = 0 := by
  unfold PandoraBox.surplus
  have hz : ∀ ω, max (B.val ω - τ) 0 = 0 := fun ω => max_eq_right (by linarith [hτ ω])
  rw [B.dist.expect_congr hz, B.dist.expect_const]

/-- Lower bound `𝔼[X] - τ ≤ surplus B τ` for every `τ`. -/
theorem PandoraBox.surplus_ge_expect_sub {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (τ : ℝ) :
    B.dist.expect B.val - τ ≤ B.surplus τ := by
  have h1 : B.dist.expect (fun ω => B.val ω - τ) ≤ B.surplus τ :=
    B.dist.expect_mono fun ω => le_max_left _ _
  rw [B.dist.expect_sub, B.dist.expect_const] at h1
  exact h1

/-- **Existence of Weitzman / KWW Reservation Values (`exists_reservationValue`):**
Every finite-support Pandora box on a nonempty sample space admits a reservation price `σ : ℝ`
solving `𝔼[max(X - σ, 0)] = c`. -/
theorem exists_reservationValue {Ω : Type*} [Fintype Ω] [Nonempty Ω] (B : PandoraBox Ω) :
    ∃ σ : ℝ, B.IsReservationValue σ := by
  let hi : ℝ := Finset.univ.sup' Finset.univ_nonempty B.val
  have hhi : ∀ ω, B.val ω ≤ hi := fun ω => Finset.le_sup' B.val (Finset.mem_univ ω)
  let lo : ℝ := min hi (B.dist.expect B.val - B.cost)
  have hle : lo ≤ hi := min_le_left _ _
  have hsurp_hi : B.surplus hi = 0 := B.surplus_eq_zero_of_ge hhi
  have hsurp_lo : B.cost ≤ B.surplus lo := by
    have h1 := B.surplus_ge_expect_sub lo
    have h2 : lo ≤ B.dist.expect B.val - B.cost := min_le_right _ _
    linarith
  have hmem : B.cost ∈ Set.Icc (B.surplus hi) (B.surplus lo) := ⟨by rw [hsurp_hi]; exact B.cost_nonneg, hsurp_lo⟩
  obtain ⟨σ, _, hσ⟩ := intermediate_value_Icc' hle B.surplus_continuous.continuousOn hmem
  exact ⟨σ, hσ⟩

/-- Two-point Bernoulli Pandora box taking value `v` with probability `p` and `0` with probability
`1 - p`, with inspection cost `c`. -/
def bernoulliBox (p v c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) : PandoraBox Bool where
  dist := ProbDist.bernoulli p hp0 hp1
  val b := if b then v else 0
  cost := c
  cost_nonneg := hc0

/-- Exact closed-form reservation value `σ = v - c / p` for a two-point Bernoulli box
(`0 < p ≤ 1`, `0 ≤ c ≤ p * v`). -/
theorem bernoulliBox_reservationValue (p v c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc0 : 0 ≤ c) (hcv : c ≤ p * v) :
    (bernoulliBox p v c hp0.le hp1 hc0).IsReservationValue (v - c / p) := by
  unfold PandoraBox.IsReservationValue PandoraBox.surplus bernoulliBox
  rw [ProbDist.expect_bernoulli]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 : 0 ≤ c / p := div_nonneg hc0 hp0.le
  have h2 : 0 ≤ v - c / p := by
    rw [sub_nonneg, div_le_iff₀ hp0]
    linarith
  have hmax1 : max (v - (v - c / p)) 0 = c / p := by
    rw [show v - (v - c / p) = c / p by ring, max_eq_left h1]
  have hmax2 : max (0 - (v - c / p)) 0 = 0 := max_eq_right (by linarith)
  rw [hmax1, hmax2]
  field_simp [hp0.ne']
  ring

/-- Exact expected capped value `𝔼[κ] = p * v - c` for a two-point Bernoulli box at `σ = v - c / p`. -/
theorem bernoulliBox_expect_capped (p v c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc0 : 0 ≤ c) (hcv : c ≤ p * v) :
    (bernoulliBox p v c hp0.le hp1 hc0).dist.expect
      ((bernoulliBox p v c hp0.le hp1 hc0).cappedVal (v - c / p)) = p * v - c := by
  unfold PandoraBox.cappedVal bernoulliBox
  rw [ProbDist.expect_bernoulli]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 : 0 ≤ c / p := div_nonneg hc0 hp0.le
  have h2 : 0 ≤ v - c / p := by
    rw [sub_nonneg, div_le_iff₀ hp0]
    linarith
  rw [min_eq_right (by linarith), min_eq_left h2]
  field_simp [hp0.ne']
  ring

/-- Deterministic Pandora box with constant value `v` and zero inspection cost. -/
def detBox (v : ℝ) : PandoraBox Unit where
  dist := ProbDist.pointMass ()
  val _ := v
  cost := 0
  cost_nonneg := le_refl 0

/-- Exact reservation value `σ = v` for a zero-cost deterministic box. -/
theorem detBox_reservationValue (v : ℝ) : (detBox v).IsReservationValue v := by
  unfold PandoraBox.IsReservationValue PandoraBox.surplus detBox
  rw [ProbDist.expect_pointMass]
  simp

end PandoraBoxAndSurrogate

/-! ## Section 3: Adaptive Search Policies, Amortization Identity, & Free-Info Upper Bound -/

section AdaptiveSearchPolicies

/-- An adaptive sequential inspection decision tree over `n` boxes with outcome types `Ω` and
feasibility family `ℱ : Finset (Fin n) → Prop`. -/
inductive SearchPolicy (n : ℕ) (Ω : Fin n → Type*) (ℱ : Finset (Fin n) → Prop) where
  -- Stop inspecting and accept the feasible subset `S`.
  | stop (S : Finset (Fin n)) (hfeas : ℱ S)
  -- Inspect box `i`, observe outcome `x : Ω i`, and follow subtree `next x`.
  | probe (i : Fin n) (next : Ω i → SearchPolicy n Ω ℱ)

/-- Validity of a search subtree given the already-inspected set `P`: no box in `P` is re-probed,
and every accepted terminal set satisfies obligatory inspection `S ⊆ P`. -/
def SearchPolicy.ValidFrom {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop} :
    Finset (Fin n) → SearchPolicy n Ω ℱ → Prop
  | P, .stop S _ => S ⊆ P
  | P, .probe i next => i ∉ P ∧ ∀ x : Ω i, ValidFrom (insert i P) (next x)

/-- Top-level validity of a search policy starting with no boxes inspected (`P = ∅`). -/
def SearchPolicy.Valid {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    (π : SearchPolicy n Ω ℱ) : Prop :=
  π.ValidFrom ∅

/-- Set of boxes inspected along the execution path of subtree `π` on outcome vector `ω`. -/
def SearchPolicy.inspected {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop} :
    SearchPolicy n Ω ℱ → (∀ i : Fin n, Ω i) → Finset (Fin n)
  | .stop _ _, _ => ∅
  | .probe i next, ω => insert i ((next (ω i)).inspected ω)

/-- Terminal feasible set accepted by `π` on outcome vector `ω`. -/
def SearchPolicy.accepted {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop} :
    SearchPolicy n Ω ℱ → (∀ i : Fin n, Ω i) → Finset (Fin n)
  | .stop S _, _ => S
  | .probe i next, ω => (next (ω i)).accepted ω

/-- Every accepted set produced by `π` belongs to the feasibility family `ℱ`. -/
theorem SearchPolicy.accepted_feasible {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    (π : SearchPolicy n Ω ℱ) (ω : ∀ i : Fin n, Ω i) : ℱ (π.accepted ω) := by
  induction π with
  | stop S hfeas => exact hfeas
  | probe i next ih => exact ih (ω i)

/-- Every box inspected in a subtree valid from `P` is disjoint from `P`. -/
theorem SearchPolicy.inspected_disjoint {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    {P : Finset (Fin n)} {π : SearchPolicy n Ω ℱ} (hvalid : π.ValidFrom P)
    (ω : ∀ i : Fin n, Ω i) : Disjoint (π.inspected ω) P := by
  induction π generalizing P with
  | stop S _ => simp [SearchPolicy.inspected]
  | probe i next ih =>
      rcases hvalid with ⟨hi, hnext⟩
      rw [SearchPolicy.inspected, Finset.disjoint_insert_left]
      refine ⟨hi, Finset.disjoint_of_subset_right (Finset.subset_insert i P)
        (ih (ω i) (hnext (ω i)))⟩

/-- Every accepted box of a subtree valid from `P` belongs to `P ∪ π.inspected ω`. -/
theorem SearchPolicy.accepted_subset_union_inspected {n : ℕ} {Ω : Fin n → Type*}
    {ℱ : Finset (Fin n) → Prop} {P : Finset (Fin n)} {π : SearchPolicy n Ω ℱ}
    (hvalid : π.ValidFrom P) (ω : ∀ i : Fin n, Ω i) :
    π.accepted ω ⊆ P ∪ π.inspected ω := by
  induction π generalizing P with
  | stop S _ =>
      simpa [SearchPolicy.accepted, SearchPolicy.inspected, SearchPolicy.ValidFrom] using hvalid
  | probe i next ih =>
      rcases hvalid with ⟨_, hnext⟩
      have hsub := ih (ω i) (hnext (ω i))
      simp only [SearchPolicy.accepted, SearchPolicy.inspected]
      refine hsub.trans fun j hj => ?_
      simp only [Finset.mem_union, Finset.mem_insert] at hj ⊢
      tauto

/-- Obligatory inspection: for any valid policy `π`, `π.accepted ω ⊆ π.inspected ω`. -/
theorem SearchPolicy.accepted_subset_inspected {n : ℕ} {Ω : Fin n → Type*}
    {ℱ : Finset (Fin n) → Prop} {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid)
    (ω : ∀ i : Fin n, Ω i) : π.accepted ω ⊆ π.inspected ω := by
  have h := π.accepted_subset_union_inspected hvalid ω
  simpa using h

/-- Realized net utility `∑_{i ∈ A} X_i - ∑_{i ∈ I} c_i` of policy `π` on outcome `ω`. -/
def SearchPolicy.utility {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (π : SearchPolicy n Ω ℱ) (ω : ∀ i : Fin n, Ω i) : ℝ :=
  (∑ i ∈ π.accepted ω, (B i).val (ω i)) - (∑ i ∈ π.inspected ω, (B i).cost)

/-- Expected net utility of policy `π` under the independent product distribution of `B`. -/
def SearchPolicy.expectUtility {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (π : SearchPolicy n Ω ℱ) : ℝ :=
  (prodDist fun i => (B i).dist).expect (π.utility B)

/-- Realized capped-surrogate payoff `∑_{i ∈ A} κ_i` at caps `τ`. -/
def SearchPolicy.surrogatePayoff {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (τ : Fin n → ℝ) (π : SearchPolicy n Ω ℱ) (ω : ∀ i : Fin n, Ω i) : ℝ :=
  ∑ i ∈ π.accepted ω, (B i).cappedVal (τ i) (ω i)

/-- Realized exposure loss `∑_{i ∈ I \ A} max(X_i - τ_i, 0)` for opened-but-unaccepted boxes. -/
def SearchPolicy.exposureLoss {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (τ : Fin n → ℝ) (π : SearchPolicy n Ω ℱ) (ω : ∀ i : Fin n, Ω i) : ℝ :=
  ∑ i ∈ π.inspected ω \ π.accepted ω, (B i).excessVal (τ i) (ω i)

/-- Indicator `1_{i ∈ I(π, ω)}` of whether box `i` is inspected by `π` on outcome `ω`. -/
def SearchPolicy.probeInd {n : ℕ} {Ω : Fin n → Type*} {ℱ : Finset (Fin n) → Prop}
    (π : SearchPolicy n Ω ℱ) (i : Fin n) (ω : ∀ j : Fin n, Ω j) : ℝ :=
  if i ∈ π.inspected ω then 1 else 0

/-- Inspection probability `Pr[i ∈ I(π)]` of box `i` under policy `π`. -/
def SearchPolicy.probeProb {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (π : SearchPolicy n Ω ℱ) (i : Fin n) : ℝ :=
  (prodDist fun j => (B j).dist).expect (π.probeInd i)

/-- Non-exposure condition at caps `τ`: every inspected-but-unaccepted box has zero excess above
`τ_i` (`X_i ≤ τ_i`). -/
def SearchPolicy.NonExposed {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    {ℱ : Finset (Fin n) → Prop} (B : ∀ i : Fin n, PandoraBox (Ω i))
    (τ : Fin n → ℝ) (π : SearchPolicy n Ω ℱ) : Prop :=
  ∀ ω, ∀ i ∈ π.inspected ω \ π.accepted ω, (B i).val (ω i) ≤ τ i

/-- Non-exposure implies zero exposure loss on every outcome. -/
theorem SearchPolicy.exposureLoss_eq_zero_of_nonExposed {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (τ : Fin n → ℝ) {π : SearchPolicy n Ω ℱ}
    (hne : π.NonExposed B τ) (ω : ∀ i : Fin n, Ω i) :
    π.exposureLoss B τ ω = 0 := by
  unfold SearchPolicy.exposureLoss PandoraBox.excessVal
  refine Finset.sum_eq_zero fun i hi => ?_
  exact max_eq_right (by linarith [hne ω i hi])

/-- Exposure loss is always nonnegative. -/
theorem SearchPolicy.exposureLoss_nonneg {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (τ : Fin n → ℝ) (π : SearchPolicy n Ω ℱ)
    (ω : ∀ i : Fin n, Ω i) : 0 ≤ π.exposureLoss B τ ω :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- **Conditional Excess-Minus-Cost Martingale Identity (`kww_cond_excess_minus_cost`):**
For any arbitrary caps `τ : Fin n → ℝ` and any subtree `π` valid from `Uᶜ`, the conditional
expectation over the unprobed coordinates `U` of `∑_{j ∈ I(π)} (max(X_j - τ_j, 0) - c_j)` equals
`∑_{j : Fin n} Pr_U[j ∈ I(π)] · (surplus (B j) (τ j) - c_j)`. -/
theorem kww_cond_excess_minus_cost {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (τ : Fin n → ℝ) :
    ∀ (π : SearchPolicy n Ω ℱ) (U : Finset (Fin n)) (base : ∀ i : Fin n, Ω i),
      π.ValidFrom Uᶜ →
      condExpect (fun i => (B i).dist) U base
        (fun ω => ∑ j ∈ π.inspected ω, ((B j).excessVal (τ j) (ω j) - (B j).cost)) =
      ∑ j : Fin n, condExpect (fun i => (B i).dist) U base (π.probeInd j) *
        ((B j).surplus (τ j) - (B j).cost)
  | .stop S hfeas, U, base, _ => by
      have hz : ∀ j : Fin n,
          condExpect (fun i => (B i).dist) U base
            ((SearchPolicy.stop (Ω := Ω) S hfeas).probeInd j) = 0 := by
        intro j
        have hfn : (SearchPolicy.stop (Ω := Ω) S hfeas).probeInd j = fun _ => 0 := by
          funext ω; simp [SearchPolicy.probeInd, SearchPolicy.inspected]
        rw [hfn, condExpect_const]
      simp only [SearchPolicy.inspected, Finset.sum_empty, condExpect_const]
      symm
      exact Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]
  | .probe i next, U, base, hvalid => by
      rcases hvalid with ⟨hi_not_compl, hnext⟩
      have hiU : i ∈ U := by simpa using hi_not_compl
      have hU_eq : U = insert i (U.erase i) := (Finset.insert_erase hiU).symm
      have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase, not_and]
        by_cases hji : j = i
        · simp [hji]
        · simp [hji]
      have hnext' : ∀ x, (next x).ValidFrom (U.erase i)ᶜ := fun x => hcompl ▸ hnext x
      have hnot_mem : ∀ ω, i ∉ (next (ω i)).inspected ω := fun ω hi_mem =>
        Finset.disjoint_left.mp ((next (ω i)).inspected_disjoint (hnext' (ω i)) ω) hi_mem
          (by simp)
      -- Split LHS sum over `insert i ((next (ω i)).inspected ω)`
      have hlhs_split :
          condExpect (fun k => (B k).dist) U base
            (fun ω => ∑ j ∈ (SearchPolicy.probe i next).inspected ω,
              ((B j).excessVal (τ j) (ω j) - (B j).cost)) =
          condExpect (fun k => (B k).dist) U base
            (fun ω => ((B i).excessVal (τ i) (ω i) - (B i).cost) +
              ∑ j ∈ (next (ω i)).inspected ω, ((B j).excessVal (τ j) (ω j) - (B j).cost)) := by
        refine condExpect_congr _ U base fun ω _ => ?_
        simp only [SearchPolicy.inspected]
        rw [Finset.sum_insert (hnot_mem ω)]
      rw [hlhs_split, condExpect_add]
      -- First term of LHS: single coordinate `i ∈ U`
      have hterm1 :
          condExpect (fun k => (B k).dist) U base
            (fun ω => (B i).excessVal (τ i) (ω i) - (B i).cost) =
          (B i).surplus (τ i) - (B i).cost := by
        rw [condExpect_single_coord (fun k => (B k).dist) hiU base
          (fun x => (B i).excessVal (τ i) x - (B i).cost)]
        rw [(B i).dist.expect_sub, (B i).dist.expect_const]
        rfl
      -- Second term of LHS: peel coordinate `i` and apply induction hypothesis
      have hterm2 :
          condExpect (fun k => (B k).dist) U base
            (fun ω => ∑ j ∈ (next (ω i)).inspected ω,
              ((B j).excessVal (τ j) (ω j) - (B j).cost)) =
          ∑ j : Fin n,
            ((B i).dist.expect fun x =>
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
                ((next x).probeInd j)) * ((B j).surplus (τ j) - (B j).cost) := by
        conv_lhs => rw [hU_eq]
        rw [condExpect_insert (fun k => (B k).dist) (Finset.notMem_erase i U) base]
        have hstep : ∀ x : Ω i,
            condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
              (fun ω => ∑ j ∈ (next (ω i)).inspected ω,
                ((B j).excessVal (τ j) (ω j) - (B j).cost)) =
            ∑ j : Fin n,
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
                ((next x).probeInd j) * ((B j).surplus (τ j) - (B j).cost) := by
          intro x
          have hcon : condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
              (fun ω => ∑ j ∈ (next (ω i)).inspected ω,
                ((B j).excessVal (τ j) (ω j) - (B j).cost)) =
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
              (fun ω => ∑ j ∈ (next x).inspected ω,
                ((B j).excessVal (τ j) (ω j) - (B j).cost)) := by
            refine condExpect_congr _ _ _ fun ω hω => ?_
            simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            have hωi : ω i = x := by simpa using hω i (Finset.notMem_erase i U)
            rw [hωi]
          rw [hcon]
          exact kww_cond_excess_minus_cost B τ (next x) (U.erase i)
            (Function.update base i x) (hnext' x)
        rw [(B i).dist.expect_congr hstep, (B i).dist.expect_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpull : (B i).dist.expect (fun x =>
            condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
              ((next x).probeInd j) * ((B j).surplus (τ j) - (B j).cost)) =
            ((B j).surplus (τ j) - (B j).cost) * (B i).dist.expect (fun x =>
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
                ((next x).probeInd j)) := by
          rw [← (B i).dist.expect_const_mul]
          exact (B i).dist.expect_congr fun x => mul_comm _ _
        rw [hpull, mul_comm]
      rw [hterm1, hterm2]
      -- Match each `j : Fin n` on the RHS
      have hrhs : ∀ j : Fin n,
          condExpect (fun k => (B k).dist) U base ((SearchPolicy.probe i next).probeInd j) =
          (if j = i then (1 : ℝ) else
            (B i).dist.expect fun x =>
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
                ((next x).probeInd j)) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [ite_true]
          have h1 : ∀ ω ∈ coordSlice U base,
              (SearchPolicy.probe j next).probeInd j ω = 1 := fun ω _ => by
            simp [SearchPolicy.probeInd, SearchPolicy.inspected]
          rw [condExpect_congr _ U base h1, condExpect_const]
        · simp only [hji, ite_false]
          conv_lhs => rw [hU_eq]
          rw [condExpect_insert (fun k => (B k).dist) (Finset.notMem_erase i U) base]
          refine (B i).dist.expect_congr fun x => ?_
          refine condExpect_congr _ _ _ fun ω hω => ?_
          simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          have hωi : ω i = x := by simpa using hω i (Finset.notMem_erase i U)
          simp [SearchPolicy.probeInd, SearchPolicy.inspected, hji, hωi]
      have hzero_i : ((B i).dist.expect fun x =>
          condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
            ((next x).probeInd i)) = 0 := by
        have hz : ∀ x : Ω i,
            condExpect (fun k => (B k).dist) (U.erase i) (Function.update base i x)
              ((next x).probeInd i) = 0 := by
          intro x
          have h0 : ∀ ω ∈ coordSlice (U.erase i) (Function.update base i x),
              (next x).probeInd i ω = 0 := fun ω hω => by
            simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            have hωi : ω i = x := by simpa using hω i (Finset.notMem_erase i U)
            have hni : i ∉ (next x).inspected ω := by
              rw [← hωi]; exact hnot_mem ω
            simp [SearchPolicy.probeInd, hni]
          rw [condExpect_congr _ _ _ h0, condExpect_const]
        rw [(B i).dist.expect_congr hz, (B i).dist.expect_const]
      -- Combine the `j = i` term and `j ≠ i` terms
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [hrhs i, ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul, hzero_i, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [hrhs j, ite_eq_right_iff.mpr (fun h => absurd h hji)]

/-- **General Arbitrary-Cap KWW Amortization Identity (`kww_general_cap_amortization`):**
For ANY caps `τ : Fin n → ℝ` and ANY valid adaptive policy `π`:
`𝔼[utility π] = 𝔼[∑_{i ∈ A} min(X_i, τ_i)] - 𝔼[∑_{i ∈ I \ A} max(X_i - τ_i, 0)]`
`+ ∑_i Pr[i ∈ I] · (surplus (B i) (τ i) - c_i)`. -/
theorem kww_general_cap_amortization {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (τ : Fin n → ℝ)
    {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid) :
    π.expectUtility B =
      (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B τ) -
      (prodDist fun i => (B i).dist).expect (π.exposureLoss B τ) +
      ∑ i : Fin n, π.probeProb B i * ((B i).surplus (τ i) - (B i).cost) := by
  have base : ∀ i : Fin n, Ω i := fun i => Classical.arbitrary (Ω i)
  have hpt : ∀ ω, π.utility B ω =
      π.surrogatePayoff B τ ω - π.exposureLoss B τ ω +
      ∑ j ∈ π.inspected ω, ((B j).excessVal (τ j) (ω j) - (B j).cost) := by
    intro ω
    unfold SearchPolicy.utility SearchPolicy.surrogatePayoff SearchPolicy.exposureLoss
    have hsub : π.accepted ω ⊆ π.inspected ω := π.accepted_subset_inspected hvalid ω
    have hval_split : ∑ i ∈ π.accepted ω, (B i).val (ω i) =
        (∑ i ∈ π.accepted ω, (B i).cappedVal (τ i) (ω i)) +
        (∑ i ∈ π.accepted ω, (B i).excessVal (τ i) (ω i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (B i).val_eq_capped_add_excess (τ i) (ω i)
    have hexcess_split :
        ∑ i ∈ π.inspected ω, (B i).excessVal (τ i) (ω i) =
        (∑ i ∈ π.accepted ω, (B i).excessVal (τ i) (ω i)) +
        (∑ i ∈ π.inspected ω \ π.accepted ω, (B i).excessVal (τ i) (ω i)) := by
      rw [← Finset.sum_sdiff hsub, add_comm]
    rw [hval_split, Finset.sum_sub_distrib, hexcess_split]
    ring
  unfold SearchPolicy.expectUtility
  rw [(prodDist fun i => (B i).dist).expect_congr hpt,
    (prodDist fun i => (B i).dist).expect_add,
    (prodDist fun i => (B i).dist).expect_sub]
  congr 1
  rw [← condExpect_univ (fun i => (B i).dist) base]
  have hvalid' : π.ValidFrom (Finset.univ : Finset (Fin n))ᶜ := by
    simpa [SearchPolicy.Valid] using hvalid
  rw [kww_cond_excess_minus_cost B τ π Finset.univ base hvalid']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [condExpect_univ]
  rfl

/-- **Exact KWW '16 Utility–Surrogate–Exposure Identity (`kww_utility_eq_surrogate_sub_exposure`):**
At reservation prices `σ` (`∀ i, (B i).IsReservationValue (σ i)`), every valid adaptive policy `π`
satisfies `𝔼[utility π] = 𝔼[∑_{i ∈ A} κ_i] - 𝔼[∑_{i ∈ I \ A} max(X_i - σ_i, 0)]`. -/
theorem kww_utility_eq_surrogate_sub_exposure {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i))
    {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid) :
    π.expectUtility B =
      (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σ) -
      (prodDist fun i => (B i).dist).expect (π.exposureLoss B σ) := by
  rw [kww_general_cap_amortization B σ hvalid]
  have hz : ∑ i : Fin n, π.probeProb B i * ((B i).surplus (σ i) - (B i).cost) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hσ i, sub_self, mul_zero]
  rw [hz, add_zero]

/-- **KWW '16 Non-Exposure Exact Equality (`kww_non_exposure_eq`):**
Any valid non-exposed adaptive policy achieves expected utility identically equal to its expected
capped-surrogate payoff `𝔼[∑_{i ∈ A} κ_i]`. -/
theorem kww_non_exposure_eq {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop}
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i))
    {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid) (hne : π.NonExposed B σ) :
    π.expectUtility B = (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σ) := by
  rw [kww_utility_eq_surrogate_sub_exposure B hσ hvalid]
  have hz : (prodDist fun i => (B i).dist).expect (π.exposureLoss B σ) = 0 := by
    rw [(prodDist fun i => (B i).dist).expect_congr (π.exposureLoss_eq_zero_of_nonExposed B σ hne),
      (prodDist fun i => (B i).dist).expect_const]
  rw [hz, sub_zero]

/-- Maximum weight `max_{S ∈ ℱ} ∑_{i ∈ S} w i` over a finite feasibility family `ℱ` containing `∅`. -/
noncomputable def maxFeasibleSum {n : ℕ} (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (w : Fin n → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter ℱ).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, hEmpty⟩⟩
    (fun S => ∑ i ∈ S, w i)

/-- Every feasible set's weight sum is bounded above by `maxFeasibleSum`. -/
theorem sum_le_maxFeasibleSum {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (w : Fin n → ℝ) {S : Finset (Fin n)} (hS : ℱ S) :
    (∑ i ∈ S, w i) ≤ maxFeasibleSum ℱ hEmpty w :=
  Finset.le_sup' (fun T : Finset (Fin n) => ∑ i ∈ T, w i)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- `maxFeasibleSum` is bounded above by `B` whenever every feasible set has weight sum `≤ B`. -/
theorem maxFeasibleSum_le {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (w : Fin n → ℝ) {B : ℝ} (hB : ∀ S, ℱ S → (∑ i ∈ S, w i) ≤ B) :
    maxFeasibleSum ℱ hEmpty w ≤ B :=
  Finset.sup'_le _ _ fun S hS => hB S (Finset.mem_filter.mp hS).2

/-- `maxFeasibleSum` is monotone in the weight vector `w`. -/
theorem maxFeasibleSum_mono {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) {w₁ w₂ : Fin n → ℝ} (hw : ∀ i, w₁ i ≤ w₂ i) :
    maxFeasibleSum ℱ hEmpty w₁ ≤ maxFeasibleSum ℱ hEmpty w₂ :=
  maxFeasibleSum_le hEmpty w₁ fun _ hS =>
    le_trans (Finset.sum_le_sum fun i _ => hw i) (sum_le_maxFeasibleSum hEmpty w₂ hS)

/-- `maxFeasibleSum` is nonnegative because `∅ ∈ ℱ` has weight sum `0`. -/
theorem maxFeasibleSum_nonneg {n : ℕ} {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (w : Fin n → ℝ) : 0 ≤ maxFeasibleSum ℱ hEmpty w := by
  simpa using sum_le_maxFeasibleSum hEmpty w hEmpty

/-- The KWW / Singla free-information capped-surrogate benchmark `𝔼[max_{S ∈ ℱ} ∑_{i ∈ S} κ_i]`. -/
noncomputable def freeInfoSurrogateOpt {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ] (hEmpty : ℱ ∅) : ℝ :=
  (prodDist fun i => (B i).dist).expect
    (fun ω => maxFeasibleSum ℱ hEmpty fun i => (B i).cappedVal (σ i) (ω i))

/-- **KWW '16 Free-Information Surrogate Upper Bound (`kww_free_info_surrogate_upper_bound`):**
For every finite feasibility family `ℱ` (`∅ ∈ ℱ`) and every valid adaptive policy `π`:
`𝔼[∑_{i ∈ A} X_i - ∑_{i ∈ I} c_i] ≤ 𝔼[max_{S ∈ ℱ} ∑_{i ∈ S} κ_i]`. -/
theorem kww_free_info_surrogate_upper_bound {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i))
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ] (hEmpty : ℱ ∅)
    {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid) :
    π.expectUtility B ≤ freeInfoSurrogateOpt B σ ℱ hEmpty := by
  rw [kww_utility_eq_surrogate_sub_exposure B hσ hvalid]
  have hexp_nn : 0 ≤ (prodDist fun i => (B i).dist).expect (π.exposureLoss B σ) :=
    (prodDist fun i => (B i).dist).expect_nonneg (π.exposureLoss_nonneg B σ)
  have hsur_le : (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σ) ≤
      freeInfoSurrogateOpt B σ ℱ hEmpty :=
    (prodDist fun i => (B i).dist).expect_mono fun ω =>
      sum_le_maxFeasibleSum hEmpty (fun i => (B i).cappedVal (σ i) (ω i)) (π.accepted_feasible ω)
  linarith

/-- Exact finite-horizon Bellman value function `bellmanVal B ℱ hEmpty U obs` over remaining unopened
boxes `U`, with already-opened boxes `Uᶜ` observed according to `obs`. -/
noncomputable def bellmanVal {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i) : ℝ :=
  let stopVal : ℝ :=
    maxFeasibleSum (fun S => ℱ S ∧ S ⊆ Uᶜ) ⟨hEmpty, Finset.empty_subset _⟩
      (fun i => (B i).val (obs i))
  if hU : U.Nonempty then
    max stopVal
      (U.attach.sup' (Finset.attach_nonempty_iff.mpr hU) fun ⟨i, hi⟩ =>
        have _ : (U.erase i).card < U.card := Finset.card_erase_lt_of_mem hi
        (B i).dist.expect (fun x =>
          bellmanVal B ℱ hEmpty (U.erase i) (Function.update obs i x)) - (B i).cost)
  else
    stopVal
termination_by U.card

/-- Stopping value is always bounded above by `bellmanVal`. -/
theorem stopVal_le_bellmanVal {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i)
    {S : Finset (Fin n)} (hS : ℱ S) (hsub : S ⊆ Uᶜ) :
    (∑ i ∈ S, (B i).val (obs i)) ≤ bellmanVal B ℱ hEmpty U obs := by
  rw [bellmanVal.eq_def]
  have hle : (∑ i ∈ S, (B i).val (obs i)) ≤
      maxFeasibleSum (fun T => ℱ T ∧ T ⊆ Uᶜ) ⟨hEmpty, Finset.empty_subset _⟩
        (fun i => (B i).val (obs i)) :=
    sum_le_maxFeasibleSum ⟨hEmpty, Finset.empty_subset _⟩ (fun i => (B i).val (obs i)) ⟨hS, hsub⟩
  split_ifs
  · exact le_trans hle (le_max_left _ _)
  · exact hle

/-- Probing any unopened box `i ∈ U` and acting optimally thereafter is bounded by `bellmanVal`. -/
theorem probeVal_le_bellmanVal {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ]
    (hEmpty : ℱ ∅) {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (obs : ∀ j : Fin n, Ω j) :
    (B i).dist.expect (fun x =>
      bellmanVal B ℱ hEmpty (U.erase i) (Function.update obs i x)) - (B i).cost ≤
    bellmanVal B ℱ hEmpty U obs := by
  rw [bellmanVal.eq_def]
  have hne : U.Nonempty := ⟨i, hi⟩
  simp only [hne, ↓reduceDIte]
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup' (f := fun j : {x // x ∈ U} =>
    (B j.1).dist.expect (fun x =>
      bellmanVal B ℱ hEmpty (U.erase j.1) (Function.update obs j.1 x)) - (B j.1).cost)
    (Finset.mem_attach U ⟨i, hi⟩)

/-- Subtree conditional Bellman optimality upper bound: every valid subtree `π` starting from
opened set `Uᶜ` earns conditional expected utility at most `bellmanVal B ℱ hEmpty U obs`. -/
theorem condExpect_utility_le_bellmanVal {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) :
    ∀ (π : SearchPolicy n Ω ℱ) (U : Finset (Fin n)) (obs : ∀ i : Fin n, Ω i),
      π.ValidFrom Uᶜ →
      condExpect (fun i => (B i).dist) U obs (π.utility B) ≤ bellmanVal B ℱ hEmpty U obs
  | .stop S hfeas, U, obs, hvalid => by
      have hconst : condExpect (fun i => (B i).dist) U obs
          ((SearchPolicy.stop S hfeas).utility B) = ∑ i ∈ S, (B i).val (obs i) := by
        have hcon : ∀ ω ∈ coordSlice U obs,
            (SearchPolicy.stop S hfeas).utility B ω = ∑ i ∈ S, (B i).val (obs i) := by
          intro ω hω
          simp only [SearchPolicy.utility, SearchPolicy.accepted, SearchPolicy.inspected,
            Finset.sum_empty, sub_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hiU : i ∉ U := by
            have := hvalid hi
            simpa using this
          simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          rw [hω i hiU]
        rw [condExpect_congr _ U obs hcon, condExpect_const]
      rw [hconst]
      exact stopVal_le_bellmanVal B ℱ hEmpty U obs hfeas hvalid
  | .probe i next, U, obs, hvalid => by
      rcases hvalid with ⟨hi_not_compl, hnext⟩
      have hiU : i ∈ U := by simpa using hi_not_compl
      have hU_eq : U = insert i (U.erase i) := (Finset.insert_erase hiU).symm
      have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase, not_and]
        by_cases hji : j = i
        · simp [hji]
        · simp [hji]
      have hnext' : ∀ x, (next x).ValidFrom (U.erase i)ᶜ := fun x => hcompl ▸ hnext x
      have hnot_mem : ∀ ω, i ∉ (next (ω i)).inspected ω := fun ω hi_mem =>
        Finset.disjoint_left.mp ((next (ω i)).inspected_disjoint (hnext' (ω i)) ω) hi_mem
          (by simp)
      conv_lhs => rw [hU_eq]
      rw [condExpect_insert (fun k => (B k).dist) (Finset.notMem_erase i U) obs]
      have hstep : ∀ x : Ω i,
          condExpect (fun k => (B k).dist) (U.erase i) (Function.update obs i x)
            ((SearchPolicy.probe i next).utility B) ≤
          bellmanVal B ℱ hEmpty (U.erase i) (Function.update obs i x) - (B i).cost := by
        intro x
        have hrew : condExpect (fun k => (B k).dist) (U.erase i) (Function.update obs i x)
            ((SearchPolicy.probe i next).utility B) =
            condExpect (fun k => (B k).dist) (U.erase i) (Function.update obs i x)
              (fun ω => (next x).utility B ω - (B i).cost) := by
          refine condExpect_congr _ _ _ fun ω hω => ?_
          simp only [coordSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          have hωi : ω i = x := by simpa using hω i (Finset.notMem_erase i U)
          unfold SearchPolicy.utility
          simp only [SearchPolicy.accepted, SearchPolicy.inspected]
          rw [Finset.sum_insert (hnot_mem ω), hωi]
          ring
        rw [hrew, condExpect_sub, condExpect_const]
        exact sub_le_sub_right
          (condExpect_utility_le_bellmanVal B hEmpty (next x) (U.erase i)
            (Function.update obs i x) (hnext' x)) _
      calc (B i).dist.expect (fun x =>
              condExpect (fun k => (B k).dist) (U.erase i) (Function.update obs i x)
                ((SearchPolicy.probe i next).utility B))
          ≤ (B i).dist.expect (fun x =>
              bellmanVal B ℱ hEmpty (U.erase i) (Function.update obs i x) - (B i).cost) :=
            (B i).dist.expect_mono hstep
        _ = (B i).dist.expect (fun x =>
              bellmanVal B ℱ hEmpty (U.erase i) (Function.update obs i x)) - (B i).cost := by
            rw [(B i).dist.expect_sub, (B i).dist.expect_const]
        _ ≤ bellmanVal B ℱ hEmpty U obs := probeVal_le_bellmanVal B ℱ hEmpty hiU obs

/-- **Global Bellman Optimality Upper Bound (`bellmanVal_ge_policy_utility`):**
Every valid adaptive policy `π` over `(B, ℱ)` earns expected utility at most
`bellmanVal B ℱ hEmpty Finset.univ obs₀`. -/
theorem bellmanVal_ge_policy_utility {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (hEmpty : ℱ ∅) (obs₀ : ∀ i : Fin n, Ω i)
    {π : SearchPolicy n Ω ℱ} (hvalid : π.Valid) :
    π.expectUtility B ≤ bellmanVal B ℱ hEmpty Finset.univ obs₀ := by
  unfold SearchPolicy.expectUtility
  rw [← condExpect_univ (fun i => (B i).dist) obs₀]
  have hvalid' : π.ValidFrom (Finset.univ : Finset (Fin n))ᶜ := by
    simpa [SearchPolicy.Valid] using hvalid
  exact condExpect_utility_le_bellmanVal B hEmpty π Finset.univ obs₀ hvalid'

end AdaptiveSearchPolicies

/-! ## Section 4: Descending-Price Dutch-Auction Search Coordination Equivalence -/

section DutchAuctionCoordination

/-- Single-item feasibility predicate: at most one box may be accepted. -/
def AtMostOne {n : ℕ} (S : Finset (Fin n)) : Prop := S.card ≤ 1

/-- Decidability of single-item feasibility `AtMostOne`. -/
instance instDecidablePredAtMostOne {n : ℕ} : DecidablePred (@AtMostOne n) := fun S =>
  inferInstanceAs (Decidable (S.card ≤ 1))

/-- The empty set satisfies `AtMostOne`. -/
theorem atMostOne_empty {n : ℕ} : @AtMostOne n ∅ := by simp [AtMostOne]

/-- Every singleton `{i}` satisfies `AtMostOne`. -/
theorem atMostOne_singleton {n : ℕ} (i : Fin n) : @AtMostOne n {i} := by simp [AtMostOne]

/-- In a descending-price Dutch auction against fixed competing threshold `t`, the expected buyer
payoff of inspecting box `B` and claiming iff `X ≥ t` equals `B.surplus t - B.cost`. -/
def dutchInspectPayoff {Ω : Type*} [Fintype Ω] (B : PandoraBox Ω) (t : ℝ) : ℝ :=
  B.dist.expect (fun ω => max (B.val ω - t) 0) - B.cost

/-- **KWW '16 Single-Box Descending-Price Best Response (`kww_dutch_single_box_best_response`):**
In a descending-price Dutch auction against any independent competing price `t`:
1. Inspecting yields `B.surplus t - B.cost`.
2. If `t ≤ σ`, inspecting beats not inspecting (`0 ≤ dutchInspectPayoff B t`).
3. If `σ ≤ t`, not inspecting beats inspecting (`dutchInspectPayoff B t ≤ 0`).
Thus a myopic bidder triggers inspection at the exact reservation price `p = σ` and claims at
effective bid `κ = min(X, σ)`. -/
theorem kww_dutch_single_box_best_response {Ω : Type*} [Fintype Ω]
    (B : PandoraBox Ω) {σ : ℝ} (hσ : B.IsReservationValue σ) (t : ℝ) :
    dutchInspectPayoff B t = B.surplus t - B.cost ∧
    (t ≤ σ → 0 ≤ dutchInspectPayoff B t) ∧
    (σ ≤ t → dutchInspectPayoff B t ≤ 0) := by
  refine ⟨rfl, fun hle => ?_, fun hge => ?_⟩
  · unfold dutchInspectPayoff
    have h1 := B.surplus_antitone hle
    rw [hσ] at h1
    change 0 ≤ B.surplus t - B.cost
    linarith
  · unfold dutchInspectPayoff
    have h1 := B.surplus_antitone hge
    rw [hσ] at h1
    change B.surplus t - B.cost ≤ 0
    linarith

/-- Choose the element of a nonempty finset `U : Finset (Fin n)` maximizing `key : Fin n → ℝ`
(breaking ties deterministically by smallest index). -/
noncomputable def argmaxFin {n : ℕ} (key : Fin n → ℝ) (U : Finset (Fin n)) (hU : U.Nonempty) :
    Fin n :=
  let m : ℝ := U.sup' hU key
  (U.filter fun i => key i = m).min' (by
    obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hU key
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩)

/-- `argmaxFin key U hU` belongs to `U`. -/
theorem argmaxFin_mem {n : ℕ} (key : Fin n → ℝ) (U : Finset (Fin n)) (hU : U.Nonempty) :
    argmaxFin key U hU ∈ U := by
  unfold argmaxFin
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- `argmaxFin key U hU` attains the maximum of `key` over `U`. -/
theorem argmaxFin_ge {n : ℕ} (key : Fin n → ℝ) (U : Finset (Fin n)) (hU : U.Nonempty)
    {j : Fin n} (hj : j ∈ U) : key j ≤ key (argmaxFin key U hU) := by
  unfold argmaxFin
  have hmem := Finset.min'_mem (U.filter fun i => key i = U.sup' hU key) (by
    obtain ⟨i, hi, him⟩ := Finset.exists_mem_eq_sup' hU key
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩)
  have heq : key ((U.filter fun i => key i = U.sup' hU key).min' _) = U.sup' hU key :=
    (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' key hj

/-- Recursive descending-price Dutch-auction search policy over remaining unopened boxes `U`,
tracking the current best already-opened box `best : Option (Fin n)` and its value `bestVal`. -/
noncomputable def dutchSearchAux {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ)
    (U : Finset (Fin n)) (best : Option (Fin n)) (bestVal : ℝ) :
    SearchPolicy n Ω AtMostOne :=
  if hU : U.Nonempty then
    let i := argmaxFin σ U hU
    if σ i ≤ max bestVal 0 then
      match best with
      | some b => if 0 < bestVal then .stop {b} (atMostOne_singleton b) else .stop ∅ atMostOne_empty
      | none => .stop ∅ atMostOne_empty
    else
      .probe i fun x =>
        let v := (B i).val x
        if σ i ≤ v then
          .stop {i} (atMostOne_singleton i)
        else
          have _ : (U.erase i).card < U.card := Finset.card_erase_lt_of_mem (argmaxFin_mem σ U hU)
          if bestVal < v then
            dutchSearchAux B σ (U.erase i) (some i) v
          else
            dutchSearchAux B σ (U.erase i) best bestVal
  else
    match best with
    | some b => if 0 < bestVal then .stop {b} (atMostOne_singleton b) else .stop ∅ atMostOne_empty
    | none => .stop ∅ atMostOne_empty
termination_by U.card

/-- **Descending-Price Dutch-Auction Search Policy (`dutchSearchPolicy`):**
Sweeps a descending price clock, probing unopened boxes in nonincreasing order of reservation
price `σ_i`, accepting immediately when `X_i ≥ σ_i`, and stopping as soon as the highest opened
value beats every remaining unopened `σ_j` (and `0`). -/
noncomputable def dutchSearchPolicy {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    SearchPolicy n Ω AtMostOne :=
  dutchSearchAux B σ Finset.univ none 0

private theorem dutchSearchAux_valid {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    ∀ (U : Finset (Fin n)) (best : Option (Fin n)) (bestVal : ℝ),
      (∀ b, best = some b → b ∈ Uᶜ) →
      (dutchSearchAux B σ U best bestVal).ValidFrom Uᶜ := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
      intro best bestVal hbest
      rw [dutchSearchAux.eq_def]
      by_cases hU : U.Nonempty
      · simp only [hU, ↓reduceDIte]
        set i := argmaxFin σ U hU
        by_cases hstop : σ i ≤ max bestVal 0
        · simp only [hstop, ↓reduceIte]
          cases best with
          | none => exact Finset.empty_subset _
          | some b =>
              dsimp only
              split_ifs
              · exact Finset.singleton_subset_iff.mpr (hbest b rfl)
              · exact Finset.empty_subset _
        · simp only [hstop, ↓reduceIte]
          have hiU : i ∈ U := argmaxFin_mem σ U hU
          have hi_not_compl : i ∉ Uᶜ := by simpa using hiU
          have hcompl : insert i Uᶜ = (U.erase i)ᶜ := by
            ext j; simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_erase, not_and]
            by_cases hji : j = i
            · simp [hji]
            · simp [hji]
          refine ⟨hi_not_compl, fun x => ?_⟩
          dsimp only
          split_ifs with hacc hgt
          · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i Uᶜ)
          · rw [hcompl]
            refine ih (U.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hiU)
              (U.erase i) rfl (some i) ((B i).val x) (fun b hb => ?_)
            injection hb with hbi
            subst hbi
            simp
          · rw [hcompl]
            refine ih (U.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hiU)
              (U.erase i) rfl best bestVal (fun b hb => ?_)
            have hb_compl := hbest b hb
            rw [← hcompl]
            exact Finset.mem_insert_of_mem hb_compl
      · simp only [hU, ↓reduceDIte]
        cases best with
        | none => exact Finset.empty_subset _
        | some b =>
            dsimp only
            split_ifs
            · exact Finset.singleton_subset_iff.mpr (hbest b rfl)
            · exact Finset.empty_subset _

/-- `dutchSearchPolicy` is a valid adaptive search policy. -/
theorem dutchSearchPolicy_valid {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    (dutchSearchPolicy B σ).Valid := by
  unfold SearchPolicy.Valid dutchSearchPolicy
  have h := dutchSearchAux_valid B σ Finset.univ none 0 (fun _ h => by cases h)
  simpa using h

private theorem dutchSearchAux_nonExposed_and_opt {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    ∀ (U : Finset (Fin n)) (best : Option (Fin n)) (bestVal : ℝ) (ω : ∀ i, Ω i),
      (∀ b, best = some b → b ∈ Uᶜ ∧ (B b).val (ω b) = bestVal ∧ bestVal < σ b) →
      (best = none → bestVal = 0) →
      (∀ j ∈ Uᶜ, (B j).val (ω j) ≤ bestVal ∧ (B j).val (ω j) < σ j) →
      (∀ j ∈ (dutchSearchAux B σ U best bestVal).inspected ω \
          (dutchSearchAux B σ U best bestVal).accepted ω,
          (B j).val (ω j) ≤ σ j) ∧
      (dutchSearchAux B σ U best bestVal).surrogatePayoff B σ ω =
        maxFeasibleSum AtMostOne atMostOne_empty (fun j => (B j).cappedVal (σ j) (ω j)) := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
      intro best bestVal ω hbest hnone hopened
      have hmax_char : ∀ v : ℝ,
          (∀ j : Fin n, (B j).cappedVal (σ j) (ω j) ≤ v) →
          0 ≤ v →
          (v = 0 ∨ ∃ j : Fin n, (B j).cappedVal (σ j) (ω j) = v) →
          v = maxFeasibleSum AtMostOne atMostOne_empty (fun j => (B j).cappedVal (σ j) (ω j)) := by
        intro v hv_ub hv0 hatt
        apply le_antisymm
        · rcases hatt with rfl | ⟨j, rfl⟩
          · exact maxFeasibleSum_nonneg atMostOne_empty _
          · simpa using sum_le_maxFeasibleSum atMostOne_empty
              (fun j => (B j).cappedVal (σ j) (ω j)) (atMostOne_singleton j)
        · refine maxFeasibleSum_le atMostOne_empty _ fun S hS => ?_
          have hcardS : S.card = 0 ∨ S.card = 1 := by
            unfold AtMostOne at hS; omega
          rcases hcardS with h0 | h1
          · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact hv0
          · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
            simpa using hv_ub j
      rw [dutchSearchAux.eq_def]
      by_cases hU : U.Nonempty
      · simp only [hU, ↓reduceDIte]
        set i := argmaxFin σ U hU
        by_cases hstop : σ i ≤ max bestVal 0
        · simp only [hstop, ↓reduceIte]
          have hall_U : ∀ j ∈ U, (B j).cappedVal (σ j) (ω j) ≤ max bestVal 0 := fun j hj => by
            calc (B j).cappedVal (σ j) (ω j) ≤ σ j := min_le_right _ _
              _ ≤ σ i := argmaxFin_ge σ U hU hj
              _ ≤ max bestVal 0 := hstop
          have hall_Uc : ∀ j ∈ Uᶜ, (B j).cappedVal (σ j) (ω j) ≤ max bestVal 0 := fun j hj => by
            calc (B j).cappedVal (σ j) (ω j) ≤ (B j).val (ω j) := min_le_left _ _
              _ ≤ bestVal := (hopened j hj).1
              _ ≤ max bestVal 0 := le_max_left _ _
          have hall : ∀ j : Fin n, (B j).cappedVal (σ j) (ω j) ≤ max bestVal 0 := fun j => by
            by_cases hj : j ∈ U
            · exact hall_U j hj
            · exact hall_Uc j (Finset.mem_compl.mpr hj)
          cases best with
          | none =>
              have hbv0 := hnone rfl
              refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
              simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_empty]
              rw [hbv0, max_self] at hall
              exact hmax_char 0 hall (le_refl 0) (Or.inl rfl)
          | some b =>
              obtain ⟨_, hvalb, hltb⟩ := hbest b rfl
              dsimp only
              split_ifs with hpos
              · refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
                simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_singleton]
                have hkb : (B b).cappedVal (σ b) (ω b) = bestVal := by
                  unfold PandoraBox.cappedVal
                  rw [hvalb, min_eq_left hltb.le]
                rw [hkb]
                rw [max_eq_left hpos.le] at hall
                exact hmax_char bestVal hall hpos.le (Or.inr ⟨b, hkb⟩)
              · push Not at hpos
                refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
                simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_empty]
                rw [max_eq_right hpos] at hall
                exact hmax_char 0 hall (le_refl 0) (Or.inl rfl)
        · simp only [hstop, ↓reduceIte]
          push Not at hstop
          have hiU : i ∈ U := argmaxFin_mem σ U hU
          simp only [SearchPolicy.inspected, SearchPolicy.accepted, SearchPolicy.surrogatePayoff]
          split_ifs with hacc hgt
          · -- Immediate acceptance of `i` (`σ i ≤ (B i).val (ω i)`)
            refine ⟨fun j hj => ?_, ?_⟩
            · simp [SearchPolicy.inspected, SearchPolicy.accepted] at hj
            · simp only [SearchPolicy.accepted, Finset.sum_singleton]
              have hki : (B i).cappedVal (σ i) (ω i) = σ i := by
                unfold PandoraBox.cappedVal; exact min_eq_right hacc
              rw [hki]
              have hall : ∀ j : Fin n, (B j).cappedVal (σ j) (ω j) ≤ σ i := fun j => by
                by_cases hj : j ∈ U
                · exact le_trans (min_le_right _ _) (argmaxFin_ge σ U hU hj)
                · have h1 := (hopened j (Finset.mem_compl.mpr hj)).1
                  have h2 : bestVal ≤ max bestVal 0 := le_max_left _ _
                  exact le_trans (min_le_left _ _) (le_trans h1 (le_trans h2 hstop.le))
              exact hmax_char (σ i) hall (le_trans (le_max_right bestVal 0) hstop.le)
                (Or.inr ⟨i, hki⟩)
          · -- `v < σ i` and `bestVal < v`: recurse with `some i`, `v`
            push Not at hacc
            have hstep := ih (U.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hiU)
              (U.erase i) rfl (some i) ((B i).val (ω i)) ω
              (fun b hb => by
                injection hb with hbi; subst hbi
                exact ⟨by simp, rfl, hacc⟩)
              (fun h => by cases h)
              (fun j hj => by
                by_cases hji : j = i
                · subst hji; exact ⟨le_refl _, hacc⟩
                · have hjc : j ∈ Uᶜ := by
                    simp only [Finset.mem_compl, Finset.mem_erase, not_and] at hj ⊢
                    intro hjU; exact hj hji hjU
                  exact ⟨le_trans (hopened j hjc).1 hgt.le, (hopened j hjc).2⟩)
            refine ⟨fun j hj => ?_, hstep.2⟩
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hj
            rcases hj with ⟨rfl | hj_rest, hj_nacc⟩
            · exact hacc.le
            · exact hstep.1 j (Finset.mem_sdiff.mpr ⟨hj_rest, hj_nacc⟩)
          · -- `v < σ i` and `v ≤ bestVal`: recurse with `best`, `bestVal`
            push Not at hacc hgt
            have hstep := ih (U.erase i).card (hcard ▸ Finset.card_erase_lt_of_mem hiU)
              (U.erase i) rfl best bestVal ω
              (fun b hb => by
                obtain ⟨hbc, hv, hl⟩ := hbest b hb
                refine ⟨?_, hv, hl⟩
                simp only [Finset.mem_compl, Finset.mem_erase, not_and] at hbc ⊢
                intro _ hbU; exact hbc hbU)
              hnone
              (fun j hj => by
                by_cases hji : j = i
                · subst hji; exact ⟨hgt, hacc⟩
                · have hjc : j ∈ Uᶜ := by
                    simp only [Finset.mem_compl, Finset.mem_erase, not_and] at hj ⊢
                    intro hjU; exact hj hji hjU
                  exact hopened j hjc)
            refine ⟨fun j hj => ?_, hstep.2⟩
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hj
            rcases hj with ⟨rfl | hj_rest, hj_nacc⟩
            · exact hacc.le
            · exact hstep.1 j (Finset.mem_sdiff.mpr ⟨hj_rest, hj_nacc⟩)
      · simp only [hU, ↓reduceDIte]
        have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
        have hall : ∀ j : Fin n, (B j).cappedVal (σ j) (ω j) ≤ max bestVal 0 := fun j => by
          have hjc : j ∈ Uᶜ := by rw [hUempty]; simp
          exact le_trans (min_le_left _ _) (le_trans (hopened j hjc).1 (le_max_left _ _))
        cases best with
        | none =>
            have hbv0 := hnone rfl
            refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
            simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_empty]
            rw [hbv0, max_self] at hall
            exact hmax_char 0 hall (le_refl 0) (Or.inl rfl)
        | some b =>
            obtain ⟨_, hvalb, hltb⟩ := hbest b rfl
            dsimp only
            split_ifs with hpos
            · refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
              simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_singleton]
              have hkb : (B b).cappedVal (σ b) (ω b) = bestVal := by
                unfold PandoraBox.cappedVal; rw [hvalb, min_eq_left hltb.le]
              rw [hkb]
              rw [max_eq_left hpos.le] at hall
              exact hmax_char bestVal hall hpos.le (Or.inr ⟨b, hkb⟩)
            · push Not at hpos
              refine ⟨fun j hj => by simp [SearchPolicy.inspected] at hj, ?_⟩
              simp only [SearchPolicy.surrogatePayoff, SearchPolicy.accepted, Finset.sum_empty]
              rw [max_eq_right hpos] at hall
              exact hmax_char 0 hall (le_refl 0) (Or.inl rfl)

/-- `dutchSearchPolicy` is non-exposed on every outcome. -/
theorem dutchSearchPolicy_nonExposed {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) :
    (dutchSearchPolicy B σ).NonExposed B σ := fun ω =>
  (dutchSearchAux_nonExposed_and_opt B σ Finset.univ none 0 ω
    (fun _ h => by cases h) (fun _ => rfl) (fun j hj => by simp at hj)).1

/-- Pointwise equivalence: on every realization `ω`, `dutchSearchPolicy` obtains capped surrogate
payoff identically equal to `max(0, max_i κ_i)`. -/
theorem dutchSearchPolicy_surrogate_eq_max {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) (σ : Fin n → ℝ) (ω : ∀ i, Ω i) :
    (dutchSearchPolicy B σ).surrogatePayoff B σ ω =
      maxFeasibleSum AtMostOne atMostOne_empty (fun j => (B j).cappedVal (σ j) (ω j)) :=
  (dutchSearchAux_nonExposed_and_opt B σ Finset.univ none 0 ω
    (fun _ h => by cases h) (fun _ => rfl) (fun j hj => by simp at hj)).2

/-- **KWW '16 Descending-Price Dutch Search Optimality Theorem (`kww_dutch_search_exact_optimality`):**
For any `n` independent Pandora boxes with reservation prices `σ`, the descending-price Dutch
search policy achieves expected utility identically equal to the free-information surrogate bound
`𝔼[max(0, max_i κ_i)]` and dominates every valid adaptive search policy. -/
theorem kww_dutch_search_exact_optimality {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ : Fin n → ℝ}
    (hσ : ∀ i, (B i).IsReservationValue (σ i)) :
    (dutchSearchPolicy B σ).expectUtility B = freeInfoSurrogateOpt B σ AtMostOne atMostOne_empty ∧
    ∀ π : SearchPolicy n Ω AtMostOne, π.Valid →
      π.expectUtility B ≤ (dutchSearchPolicy B σ).expectUtility B := by
  have heq : (dutchSearchPolicy B σ).expectUtility B =
      freeInfoSurrogateOpt B σ AtMostOne atMostOne_empty := by
    rw [kww_non_exposure_eq B hσ (dutchSearchPolicy_valid B σ) (dutchSearchPolicy_nonExposed B σ)]
    exact (prodDist fun i => (B i).dist).expect_congr (dutchSearchPolicy_surrogate_eq_max B σ)
  refine ⟨heq, fun π hvalid => ?_⟩
  rw [heq]
  exact kww_free_info_surrogate_upper_bound B hσ atMostOne_empty hvalid

/-! ### Exact 2-Box Witness: Non-Exposed Dutch Search (`4`) vs. Exposed Policy (`3`) -/

/-- Two-box witness instance: Box `0` yields `10` w.p. `1/2` (`c₀ = 2`, `σ₀ = 6`); Box `1` yields
`8` w.p. `1/2` (`c₁ = 2`, `σ₁ = 4`). -/
noncomputable def kwwWitnessBoxes : ∀ _i : Fin 2, PandoraBox Bool
  | ⟨0, _⟩ => bernoulliBox (1 / 2) 10 2 (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => bernoulliBox (1 / 2) 8 2 (by norm_num) (by norm_num) (by norm_num)

/-- Reservation prices `(6, 4)` for `kwwWitnessBoxes`. -/
def kwwWitnessSigma : Fin 2 → ℝ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 4

/-- Verification that `(6, 4)` are exact reservation prices for `kwwWitnessBoxes`. -/
theorem kwwWitness_isReservation :
    ∀ i : Fin 2, (kwwWitnessBoxes i).IsReservationValue (kwwWitnessSigma i) := by
  intro i
  fin_cases i
  · change (bernoulliBox (1 / 2) 10 2 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 6
    rw [show (6 : ℝ) = 10 - 2 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 10 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · change (bernoulliBox (1 / 2) 8 2 (by norm_num) (by norm_num) (by norm_num)).IsReservationValue 4
    rw [show (4 : ℝ) = 8 - 2 / (1 / 2) by norm_num]
    exact bernoulliBox_reservationValue (1 / 2) 8 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Exposed policy that unconditionally probes both boxes `0` and `1` and then selects the larger
realized value, exposing box `1` whenever `(X₀, X₁) = (10, 8)`. -/
def kwwExposedBothPolicy : SearchPolicy 2 (fun _ => Bool) AtMostOne :=
  .probe 0 fun b0 =>
    .probe 1 fun b1 =>
      if b0 then .stop {0} (atMostOne_singleton 0)
      else if b1 then .stop {1} (atMostOne_singleton 1)
      else .stop ∅ atMostOne_empty

/-- `kwwExposedBothPolicy` is valid. -/
theorem kwwExposedBothPolicy_valid : kwwExposedBothPolicy.Valid := by
  refine ⟨by simp, fun b0 => ⟨by simp, fun b1 => ?_⟩⟩
  cases b0 <;> cases b1 <;> simp [SearchPolicy.ValidFrom]

/-- **Exact 2-Box KWW Witness (`kww_two_box_dutch_vs_exposed_witness`):**
On `kwwWitnessBoxes`:
1. `freeInfoSurrogateOpt = 4`,
2. Optimal descending-price Dutch search achieves `4` (zero exposure),
3. Opening both boxes incurs exact exposure loss `1` (`(1/4) · (8 - 4)`) and achieves only `3 < 4`. -/
theorem kww_two_box_dutch_vs_exposed_witness :
    freeInfoSurrogateOpt kwwWitnessBoxes kwwWitnessSigma AtMostOne atMostOne_empty = 4 ∧
    (dutchSearchPolicy kwwWitnessBoxes kwwWitnessSigma).expectUtility kwwWitnessBoxes = 4 ∧
    kwwExposedBothPolicy.expectUtility kwwWitnessBoxes = 3 ∧
    (prodDist fun i => (kwwWitnessBoxes i).dist).expect
      (kwwExposedBothPolicy.exposureLoss kwwWitnessBoxes kwwWitnessSigma) = 1 := by
  have hexp_eval : ∀ f : (Fin 2 → Bool) → ℝ,
      (prodDist fun i => (kwwWitnessBoxes i).dist).expect f =
      (1 / 4) * f ![true, true] + (1 / 4) * f ![true, false] +
      (1 / 4) * f ![false, true] + (1 / 4) * f ![false, false] := by
    intro f
    rw [← condExpect_univ _ (fun _ => false)]
    have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
    rw [huniv, condExpect_insert _ (by decide) _, show (kwwWitnessBoxes 0).dist =
      ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl, ProbDist.expect_bernoulli]
    have h1 : ∀ b : Bool,
        condExpect (fun i => (kwwWitnessBoxes i).dist) {1}
          (Function.update (fun _ : Fin 2 => false) 0 b) f =
        (1 / 2) * f ![b, true] + (1 / 2) * f ![b, false] := by
      intro b
      have hsing : ({1} : Finset (Fin 2)) = insert 1 ∅ := rfl
      rw [hsing, condExpect_insert _ (by decide) _, show (kwwWitnessBoxes 1).dist =
        ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl, ProbDist.expect_bernoulli]
      simp only [condExpect_empty]
      have ht : Function.update (Function.update (fun _ : Fin 2 => false) 0 b) 1 true =
          ![b, true] := by ext i; fin_cases i <;> simp
      have hf : Function.update (Function.update (fun _ : Fin 2 => false) 0 b) 1 false =
          ![b, false] := by ext i; fin_cases i <;> simp
      rw [ht, hf]
      ring
    rw [h1 true, h1 false]
    ring
  have hfree : freeInfoSurrogateOpt kwwWitnessBoxes kwwWitnessSigma AtMostOne atMostOne_empty = 4 := by
    unfold freeInfoSurrogateOpt
    rw [hexp_eval]
    have hval : ∀ b0 b1 : Bool,
        maxFeasibleSum AtMostOne atMostOne_empty
          (fun i => (kwwWitnessBoxes i).cappedVal (kwwWitnessSigma i) (![b0, b1] i)) =
        max (if b0 then (6 : ℝ) else 0) (if b1 then (4 : ℝ) else 0) := by
      intro b0 b1
      apply le_antisymm
      · refine maxFeasibleSum_le atMostOne_empty _ fun S hS => ?_
        have hcard : S.card = 0 ∨ S.card = 1 := by unfold AtMostOne at hS; omega
        rcases hcard with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
          cases b0 <;> cases b1 <;> norm_num
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          rw [Finset.sum_singleton]
          fin_cases j
          · cases b0 <;> cases b1 <;> norm_num [kwwWitnessBoxes, kwwWitnessSigma, bernoulliBox,
              PandoraBox.cappedVal]
          · cases b0 <;> cases b1 <;> norm_num [kwwWitnessBoxes, kwwWitnessSigma, bernoulliBox,
              PandoraBox.cappedVal]
      · refine max_le ?_ ?_
        · cases b0
          · simpa using maxFeasibleSum_nonneg atMostOne_empty
              (fun i => (kwwWitnessBoxes i).cappedVal (kwwWitnessSigma i) (![false, b1] i))
          · have h := sum_le_maxFeasibleSum atMostOne_empty
              (fun i => (kwwWitnessBoxes i).cappedVal (kwwWitnessSigma i) (![true, b1] i))
              (atMostOne_singleton 0)
            rw [Finset.sum_singleton] at h
            have hcap : (kwwWitnessBoxes 0).cappedVal (kwwWitnessSigma 0) (![true, b1] 0) = 6 := by
              norm_num [kwwWitnessBoxes, kwwWitnessSigma, bernoulliBox, PandoraBox.cappedVal]
            rw [hcap] at h
            exact h
        · cases b1
          · simpa using maxFeasibleSum_nonneg atMostOne_empty
              (fun i => (kwwWitnessBoxes i).cappedVal (kwwWitnessSigma i) (![b0, false] i))
          · have h := sum_le_maxFeasibleSum atMostOne_empty
              (fun i => (kwwWitnessBoxes i).cappedVal (kwwWitnessSigma i) (![b0, true] i))
              (atMostOne_singleton 1)
            rw [Finset.sum_singleton] at h
            have hcap : (kwwWitnessBoxes 1).cappedVal (kwwWitnessSigma 1) (![b0, true] 1) = 4 := by
              norm_num [kwwWitnessBoxes, kwwWitnessSigma, bernoulliBox, PandoraBox.cappedVal]
            rw [hcap] at h
            exact h
    rw [hval true true, hval true false, hval false true, hval false false]
    norm_num
  have hdutch : (dutchSearchPolicy kwwWitnessBoxes kwwWitnessSigma).expectUtility kwwWitnessBoxes = 4 := by
    rw [(kww_dutch_search_exact_optimality kwwWitnessBoxes kwwWitness_isReservation).1, hfree]
  have h0vt : (kwwWitnessBoxes 0).val true = 10 := rfl
  have h1vt : (kwwWitnessBoxes 1).val true = 8 := rfl
  have h0c : (kwwWitnessBoxes 0).cost = 2 := rfl
  have h1c : (kwwWitnessBoxes 1).cost = 2 := rfl
  have hexp_u : kwwExposedBothPolicy.expectUtility kwwWitnessBoxes = 3 := by
    unfold SearchPolicy.expectUtility
    rw [hexp_eval]
    simp only [kwwExposedBothPolicy, SearchPolicy.utility, SearchPolicy.accepted,
      SearchPolicy.inspected, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      Bool.false_eq_true, ite_false, Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_insert (by decide : (0 : Fin 2) ∉ insert (1 : Fin 2) ∅),
      Finset.sum_insert (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)))]
    rw [h0vt, h1vt, h0c, h1c]
    norm_num
  have hexp_loss : (prodDist fun i => (kwwWitnessBoxes i).dist).expect
      (kwwExposedBothPolicy.exposureLoss kwwWitnessBoxes kwwWitnessSigma) = 1 := by
    rw [hexp_eval]
    have hs1 : (insert (0 : Fin 2) (insert 1 (∅ : Finset (Fin 2)))) \ {0} = {1} := by decide
    have hs2 : (insert (0 : Fin 2) (insert 1 (∅ : Finset (Fin 2)))) \ {1} = {0} := by decide
    have hs3 : (insert (0 : Fin 2) (insert 1 (∅ : Finset (Fin 2)))) \ ∅ =
        insert 0 (insert 1 (∅ : Finset (Fin 2))) := by decide
    simp only [SearchPolicy.exposureLoss, kwwExposedBothPolicy, SearchPolicy.accepted,
      SearchPolicy.inspected, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      Bool.false_eq_true, ite_false]
    rw [hs1, hs2, hs3]
    simp only [Finset.sum_singleton,
      Finset.sum_insert (by decide : (0 : Fin 2) ∉ insert (1 : Fin 2) ∅),
      Finset.sum_insert (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2))),
      Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
      PandoraBox.excessVal]
    have h0vf : (kwwWitnessBoxes 0).val false = 0 := rfl
    have h1vf : (kwwWitnessBoxes 1).val false = 0 := rfl
    have hs0 : kwwWitnessSigma 0 = 6 := rfl
    have hs1' : kwwWitnessSigma 1 = 4 := rfl
    rw [h1vt, h0vf, h1vf, hs0, hs1']
    norm_num
  exact ⟨hfree, hdutch, hexp_u, hexp_loss⟩

end DutchAuctionCoordination

end PNP.KWWCappedSurrogateAndDutchSearchCore
