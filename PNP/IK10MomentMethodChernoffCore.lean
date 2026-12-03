/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Impagliazzo–Kabanets Randomized Subset-Product Test & Chernoff–Hoeffding Core

This module formalizes the core elementary concentration method of Russell Impagliazzo and
Valentine Kabanets (*"Constructive Proofs of Concentration Bounds"*, *APPROX/RANDOM 2010*,
LNCS 6302, pp. 617–631, `doi:10.1007/978-3-642-15369-3_46`):

1. **Finite Real Probability Spaces & Boolean Indicator Families (`Section 1`):**
   - `ProbDist Ω`: exact `ℝ`-valued finite probability mass function on `[Fintype Ω]` with
     `probEvent`, `expect`, `unifProbDist`, `diracProbDist`, `mapProbDist`, and Markov's
     inequality (`markov_ineq`).
   - Boolean indicator encoding `boolInd b : ℝ`, subset product `subsetProd X S ω`, and hit count
     `hitCount X ω = #{i : Fin n | X i ω = true}`.

2. **Randomized Subset-Product Test Meta-Theorems (`Section 2`):**
   - **Fixed-size `k`-subset test (`HasKSubsetProdBound`):** if `𝔼[∏_{i ∈ S} X_i] ≤ δ^k` for every
     `S ⊆ Fin n` of cardinality `k`, then the randomized `k`-subset acceptance probability satisfies
     `choose m k ≤ choose (hitCount X ω) k` whenever `hitCount X ω ≥ m`, yielding the exact
     binomial-subset tail inequality
     `Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * δ^k` (`ik10_kSubset_tail_bound`) and its
     general additive-error form `Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * (δ^k + ε)`
     (`ik10_kSubset_tail_bound_additive`).
   - **Independent `q`-coin subset test (`HasAllSubsetProdBound`):** sampling each coordinate into
     `S` independently with probability `q ∈ [0, 1]` yields the exact coin-subset identity
     `∑_{S ⊆ [n]} q^|S| (1 - q)^(n - |S|) ∏_{i ∈ S} X_i(ω) = (1 - q)^(n - hitCount X ω)`
     (`ik10_coin_subset_test_eq`), and equivalently for every `t ≥ 0`
     `(1 + t)^(hitCount X ω) = ∑_{S ⊆ [n]} t^|S| ∏_{i ∈ S} X_i(ω)`
     (`one_add_pow_hitCount_eq_sum_subsetProd`). Optimizing at `1 + t = (γ (1 - δ)) / (δ (1 - γ))`
     immediately yields the sharp KL-divergence Chernoff–Hoeffding bound!

3. **Full Multiplicative Chernoff–Hoeffding, Pinsker Quadratic Hoeffding, & Two-Sided Bounds
   (`Section 3`):**
   - `klDiv γ δ`: binary Kullback–Leibler divergence `γ log(γ/δ) + (1 - γ) log((1 - γ)/(1 - δ))`.
   - **Sharp KL-divergence Chernoff–Hoeffding (`ik10_chernoff_kl_upper`):** under
     `HasAllSubsetProdBound D X δ` (`0 < δ < γ < 1`),
     `Pr[hitCount X ≥ γ n] ≤ exp(-n * klDiv γ δ)`.
   - **Pinsker's inequality (`pinsker_two_sq_le_klDiv`):** `2 (γ - δ)^2 ≤ klDiv γ δ` proved from
     scratch via the derivative of `f(γ) = klDiv γ δ - 2 (γ - δ)^2`, yielding the **additive
     Hoeffding bound** `Pr[hitCount X ≥ γ n] ≤ exp(-2 (γ - δ)^2 n)` (`ik10_hoeffding_upper`).
   - **Standard multiplicative Chernoff (`ik10_chernoff_mult_upper`):** for `0 < ε ≤ 1`,
     `Pr[hitCount X ≥ (1 + ε) δ n] ≤ exp(-ε^2 δ n / 3)` proved directly from the `t = ε` (or KL)
     elementary inequality `log(1 + ε) ≥ ε - ε^2 / 2` / `(1 + ε) log(1 + ε) - ε ≥ ε^2 / 3`.
   - **Lower-tail & Two-sided Hoeffding (`ik10_chernoff_kl_lower`, `ik10_hoeffding_lower`,
     `ik10_hoeffding_two_sided`):** applying the upper-tail machinery to `Y_i = !X_i` when
     `HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)` yields symmetric lower and two-sided
     bounds without martingales.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IK10MomentMethodChernoffCore

open scoped BigOperators

/-! ## Section 1: Finite Real Probability Distributions & Boolean Indicators -/

section FiniteProb

/-- Exact `ℝ`-valued finite probability distribution on a finite sample space `[Fintype Ω]`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  -- Point mass function `Ω → ℝ`.
  p : Ω → ℝ
  -- Nonnegativity of every point mass.
  nonneg : ∀ ω : Ω, 0 ≤ p ω
  -- Total probability mass sums to `1`.
  sum_one : ∑ ω : Ω, p ω = 1

/-- Extensionality for `ProbDist Ω`. -/
@[ext] theorem ProbDist.ext {Ω : Type*} [Fintype Ω] {P Q : ProbDist Ω}
    (h : ∀ ω, P.p ω = Q.p ω) : P = Q := by
  cases P
  cases Q
  simp only [ProbDist.mk.injEq]
  exact funext h

/-- Every point mass of `D : ProbDist Ω` is at most `1`. -/
theorem ProbDist.le_one {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (ω : Ω) : D.p ω ≤ 1 := by
  have hle : D.p ω ≤ ∑ x : Ω, D.p x :=
    Finset.single_le_sum (fun x _ => D.nonneg x) (Finset.mem_univ ω)
  linarith [D.sum_one]

/-- Uniform probability distribution on a nonempty finite sample space `Ω`. -/
noncomputable def unifProbDist (Ω : Type*) [Fintype Ω] [Nonempty Ω] : ProbDist Ω where
  p _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Point-mass (Dirac) probability distribution concentrated at `ω₀ : Ω`. -/
noncomputable def diracProbDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) : ProbDist Ω where
  p ω := if ω = ω₀ then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_one := by simp

/-- Pushforward distribution of `D : ProbDist Ω` along a map `f : Ω → Ω'`. -/
noncomputable def mapProbDist {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (f : Ω → Ω') (D : ProbDist Ω) : ProbDist Ω' where
  p y := ∑ ω : Ω, if f ω = y then D.p ω else 0
  nonneg y := Finset.sum_nonneg fun ω _ => by split_ifs; exact D.nonneg ω; exact le_rfl
  sum_one := by
    calc
      ∑ y : Ω', ∑ ω : Ω, (if f ω = y then D.p ω else 0)
          = ∑ ω : Ω, ∑ y : Ω', (if f ω = y then D.p ω else 0) := Finset.sum_comm
      _ = ∑ ω : Ω, D.p ω := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp
      _ = 1 := D.sum_one

/-- Probability of a decidable predicate `E : Ω → Prop` under `D : ProbDist Ω`. -/
noncomputable def probEvent {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] : ℝ :=
  ∑ ω : Ω, if E ω then D.p ω else 0

/-- Expectation of a real-valued random variable `f : Ω → ℝ` under `D : ProbDist Ω`. -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, D.p ω * f ω

/-- `probEvent` is nonnegative. -/
theorem probEvent_nonneg {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] : 0 ≤ probEvent D E := by
  unfold probEvent
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact D.nonneg ω
  · exact le_rfl

/-- `probEvent` is at most `1`. -/
theorem probEvent_le_one {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] : probEvent D E ≤ 1 := by
  unfold probEvent
  calc
    ∑ ω : Ω, (if E ω then D.p ω else 0)
        ≤ ∑ ω : Ω, D.p ω := by
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · exact le_rfl
          · exact D.nonneg ω
    _ = 1 := D.sum_one

/-- `probEvent` is monotone under pointwise implication. -/
theorem probEvent_mono {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {E₁ E₂ : Ω → Prop}
    [DecidablePred E₁] [DecidablePred E₂] (h : ∀ ω, E₁ ω → E₂ ω) :
    probEvent D E₁ ≤ probEvent D E₂ := by
  unfold probEvent
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω
  · simp [h1, h ω h1]
  · by_cases h2 : E₂ ω
    · simp [h1, h2, D.nonneg ω]
    · simp [h1, h2]

/-- Union bound for two events under `ProbDist`. -/
theorem probEvent_or_le {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E₁ E₂ : Ω → Prop)
    [DecidablePred E₁] [DecidablePred E₂] :
    probEvent D (fun ω => E₁ ω ∨ E₂ ω) ≤ probEvent D E₁ + probEvent D E₂ := by
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> (simp [h1, h2]; try linarith [D.nonneg ω])

/-- Complement identity `Pr[¬ E] = 1 - Pr[E]`. -/
theorem probEvent_not {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] :
    probEvent D (fun ω => ¬ E ω) = 1 - probEvent D E := by
  unfold probEvent
  have hadd :
      (∑ ω : Ω, if ¬ E ω then D.p ω else 0) + (∑ ω : Ω, if E ω then D.p ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ ω : Ω, ((if ¬ E ω then D.p ω else 0) + (if E ω then D.p ω else 0))
          = ∑ ω : Ω, D.p ω := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h : E ω <;> simp [h]
      _ = 1 := D.sum_one
  linarith

/-- Expectation of a constant `c` equals `c`. -/
theorem expect_const {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (c : ℝ) :
    expect D (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, D.sum_one, one_mul]

/-- Linearity of expectation (scalar multiplication). -/
theorem expect_const_mul {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (c : ℝ) (f : Ω → ℝ) :
    expect D (fun ω => c * f ω) = c * expect D f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Linearity of expectation over finite sums. -/
theorem expect_sum {Ω ι : Type*} [Fintype Ω] (D : ProbDist Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    expect D (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect D (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of expectation. -/
theorem expect_le_expect {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : expect D f ≤ expect D g := by
  unfold expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (D.nonneg ω)

/-- Pushforward expectation formula `𝔼_{map f D}[g] = 𝔼_D[g ∘ f]`. -/
theorem expect_mapProbDist {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (f : Ω → Ω') (D : ProbDist Ω) (g : Ω' → ℝ) :
    expect (mapProbDist f D) g = expect D (fun ω => g (f ω)) := by
  unfold expect mapProbDist
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h1 : ∀ y : Ω', (if f ω = y then D.p ω else 0) * g y =
      if y = f ω then D.p ω * g (f ω) else 0 := by
    intro y
    by_cases h : f ω = y
    · subst h; simp
    · have h' : y ≠ f ω := Ne.symm h
      simp [h, h']
  simp_rw [h1]
  simp

/-- Markov's inequality on a finite `ProbDist`: if `f ≥ 0` everywhere and `a > 0`, then
`a * Pr[f ≥ a] ≤ 𝔼[f]` and hence `Pr[f ≥ a] ≤ 𝔼[f] / a`. -/
theorem markov_ineq {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    probEvent D (fun ω => a ≤ f ω) ≤ expect D f / a := by
  rw [le_div_iff₀ ha]
  unfold probEvent expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : a ≤ f ω
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left h (D.nonneg ω)
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg (D.nonneg ω) (hf ω)

/-- Real `0/1` indicator of a Boolean value. -/
def boolInd (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `boolInd` is nonnegative. -/
theorem boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by
  cases b <;> simp [boolInd]

/-- `boolInd` is at most `1`. -/
theorem boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by
  cases b <;> simp [boolInd]

/-- Complement identity `boolInd (!b) = 1 - boolInd b`. -/
theorem boolInd_not (b : Bool) : boolInd (!b) = 1 - boolInd b := by
  cases b <;> norm_num [boolInd]

/-- Expectation of `boolInd (X ω)` equals `probEvent D (fun ω => X ω = true)`. -/
theorem expect_boolInd {Ω : Type*} [Fintype Ω] (D : ProbDist Ω) (X : Ω → Bool) :
    expect D (fun ω => boolInd (X ω)) = probEvent D (fun ω => X ω = true) := by
  unfold expect probEvent boolInd
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases X ω <;> simp

/-- Subset product `∏_{i ∈ S} X_i(ω)` of a family `X : Fin n → Ω → Bool` over `S ⊆ Fin n`. -/
def subsetProd {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (S : Finset (Fin n)) (ω : Ω) : ℝ :=
  ∏ i ∈ S, boolInd (X i ω)

/-- `subsetProd X S ω = 1` if every `i ∈ S` has `X i ω = true`, and `0` otherwise. -/
theorem subsetProd_eq_ite {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool)
    (S : Finset (Fin n)) (ω : Ω) :
    subsetProd X S ω = if ∀ i ∈ S, X i ω = true then 1 else 0 := by
  unfold subsetProd boolInd
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp [h i hi]
  · push Not at h
    obtain ⟨i₀, hi₀, hfalse⟩ := h
    have hf : X i₀ ω = false := Bool.eq_false_iff.mpr hfalse
    exact Finset.prod_eq_zero hi₀ (by simp [hf])

/-- Expectation of `subsetProd X S` equals `Pr[∀ i ∈ S, X_i = true]`. -/
theorem expect_subsetProd_eq_prob {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (S : Finset (Fin n)) :
    expect D (subsetProd X S) = probEvent D (fun ω => ∀ i ∈ S, X i ω = true) := by
  unfold expect probEvent
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [subsetProd_eq_ite]
  split_ifs <;> ring

/-- Set of active (`true`) coordinates `i : Fin n` at sample point `ω`. -/
def hitSet {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (ω : Ω) : Finset (Fin n) :=
  Finset.univ.filter fun i => X i ω = true

/-- Number of active (`true`) indicators among `X 0 ω, ..., X (n - 1) ω`. -/
def hitCount {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (ω : Ω) : Nat :=
  (hitSet X ω).card

/-- `hitCount` is at most `n`. -/
theorem hitCount_le {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (ω : Ω) :
    hitCount X ω ≤ n := by
  unfold hitCount hitSet
  calc
    (Finset.univ.filter fun i : Fin n => X i ω = true).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Sum of `boolInd (X i ω)` equals `(hitCount X ω : ℝ)`. -/
theorem sum_boolInd_eq_hitCount {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (ω : Ω) :
    (∑ i : Fin n, boolInd (X i ω)) = (hitCount X ω : ℝ) := by
  unfold hitCount hitSet boolInd
  rw [← Finset.sum_filter]
  simp

/-- Complement hit count: `hitCount (!X) ω = n - hitCount X ω`. -/
theorem hitCount_not {n : Nat} {Ω : Type*} (X : Fin n → Ω → Bool) (ω : Ω) :
    hitCount (fun i ω => !X i ω) ω + hitCount X ω = n := by
  unfold hitCount hitSet
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => (!X i ω) = true)
      (Finset.univ.filter fun i : Fin n => X i ω = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun i : Fin n => (!X i ω) = true) ∪
        (Finset.univ.filter fun i : Fin n => X i ω = true) = Finset.univ := by
    ext i
    cases X i ω <;> simp
  rw [hunion]
  simp

end FiniteProb

/-! ## Section 2: Impagliazzo–Kabanets Randomized Subset-Product Test -/

section SubsetProductTest

/-- **IK10 `k`-Subset-Product Condition (`HasKSubsetProdBound`):**
Every `k`-element subset `S ⊆ Fin n` satisfies `𝔼[∏_{i ∈ S} X_i] ≤ δ^k + ε`.
Setting `ε = 0` recovers the exact `δ^k` upper-correlation hypothesis. -/
def HasKSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (k : Nat) (δ ε : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → expect D (subsetProd X S) ≤ δ ^ k + ε

/-- **IK10 All-Subset-Product Condition (`HasAllSubsetProdBound`):**
Every subset `S ⊆ Fin n` satisfies `𝔼[∏_{i ∈ S} X_i] ≤ δ^{|S|}`. -/
def HasAllSubsetProdBound {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) (δ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), expect D (subsetProd X S) ≤ δ ^ S.card

/-- **Exact IK10 Binomial-Subset Identity:**
Summing `∏_{i ∈ S} X_i(ω)` over all `k`-element subsets `S ⊆ Fin n` equals
`Nat.choose (hitCount X ω) k` pointwise for every `ω : Ω`. -/
theorem sum_powersetCard_subsetProd_eq_choose {n : Nat} {Ω : Type*}
    (X : Fin n → Ω → Bool) (k : Nat) (ω : Ω) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetProd X S ω) =
      (Nat.choose (hitCount X ω) k : ℝ) := by
  have hrew : ∀ S : Finset (Fin n),
      subsetProd X S ω = if S ⊆ hitSet X ω then (1 : ℝ) else 0 := by
    intro S
    rw [subsetProd_eq_ite]
    have hiff : (∀ i ∈ S, X i ω = true) ↔ S ⊆ hitSet X ω := by
      constructor
      · intro h i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩
      · intro h i hi
        exact (Finset.mem_filter.mp (h hi)).2
    simp [hiff]
  simp_rw [hrew]
  rw [← Finset.sum_filter]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => S ⊆ hitSet X ω) =
        (hitSet X ω).powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨hc, hsub⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨hc, hsub⟩⟩
  rw [hfilt]
  simp [hitCount]

/-- **IK10 Randomized `k`-Subset Test Expectation Bound (Additive Error Form):**
Under `HasKSubsetProdBound D X k δ ε`,
`𝔼[choose (hitCount X) k] ≤ choose n k * (δ^k + ε)`. -/
theorem ik10_expect_choose_le {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {k : Nat} {δ ε : ℝ}
    (hBound : HasKSubsetProdBound D X k δ ε) :
    expect D (fun ω => (Nat.choose (hitCount X ω) k : ℝ)) ≤
      (Nat.choose n k : ℝ) * (δ ^ k + ε) := by
  have hfun : (fun ω => (Nat.choose (hitCount X ω) k : ℝ)) =
      fun ω => ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetProd X S ω := by
    funext ω
    exact (sum_powersetCard_subsetProd_eq_choose X k ω).symm
  rw [hfun, expect_sum]
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, expect D (subsetProd X S)
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (δ ^ k + ε) := by
          refine Finset.sum_le_sum fun S hS => ?_
          exact hBound S (Finset.mem_powersetCard.mp hS).2
    _ = ((Finset.univ : Finset (Fin n)).powersetCard k).card * (δ ^ k + ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose n k : ℝ) * (δ ^ k + ε) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Impagliazzo–Kabanets Randomized `k`-Subset Tail Bound (With Additive Error `ε`):**
If `𝔼[∏_{i ∈ S} X_i] ≤ δ^k + ε` for every `k`-subset `S ⊆ Fin n`, and `k ≤ m`, then
`Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * (δ^k + ε)`. -/
theorem ik10_kSubset_tail_bound_additive {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ}
    (hkm : k ≤ m) (hBound : HasKSubsetProdBound D X k δ ε) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) := by
  have hcm_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hmono : probEvent D (fun ω => m ≤ hitCount X ω) ≤
      probEvent D (fun ω => (Nat.choose m k : ℝ) ≤ (Nat.choose (hitCount X ω) k : ℝ)) := by
    refine probEvent_mono D fun ω hω => ?_
    exact_mod_cast Nat.choose_le_choose k hω
  have hmarkov := markov_ineq D (fun ω => (Nat.choose (hitCount X ω) k : ℝ))
    (fun ω => Nat.cast_nonneg _) hcm_pos
  have hexp := ik10_expect_choose_le D X hBound
  calc
    probEvent D (fun ω => m ≤ hitCount X ω)
        ≤ probEvent D (fun ω => (Nat.choose m k : ℝ) ≤ (Nat.choose (hitCount X ω) k : ℝ)) := hmono
    _ ≤ expect D (fun ω => (Nat.choose (hitCount X ω) k : ℝ)) / (Nat.choose m k : ℝ) := hmarkov
    _ ≤ ((Nat.choose n k : ℝ) * (δ ^ k + ε)) / (Nat.choose m k : ℝ) :=
          div_le_div_of_nonneg_right hexp (le_of_lt hcm_pos)
    _ = ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (δ ^ k + ε) := by ring

/-- **Impagliazzo–Kabanets Exact `k`-Subset-Product Meta-Inequality (`ε = 0`):**
If `𝔼[∏_{i ∈ S} X_i] ≤ δ^k` for every `k`-subset `S ⊆ Fin n` and `k ≤ m`, then
`Pr[hitCount X ≥ m] ≤ (choose n k / choose m k) * δ^k`. -/
theorem ik10_kSubset_tail_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hkm : k ≤ m) (hBound : HasKSubsetProdBound D X k δ 0) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * δ ^ k := by
  simpa using ik10_kSubset_tail_bound_additive D X hkm hBound

/-- **Real-Threshold Ceiling Form of the IK10 `k`-Subset Meta-Inequality:**
For any real threshold `γ` with `k ≤ ⌈γ n⌉₊` (written `k ≤ Nat.ceil (γ * n)`),
`Pr[γ * n ≤ hitCount X] ≤ (choose n k / choose ⌈γ n⌉₊ k) * (δ^k + ε)`. -/
theorem ik10_kSubset_tail_bound_real {n k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ ε : ℝ}
    (hkm : k ≤ Nat.ceil (γ * (n : ℝ)))
    (hBound : HasKSubsetProdBound D X k δ ε) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      ((Nat.choose n k : ℝ) / (Nat.choose (Nat.ceil (γ * (n : ℝ))) k : ℝ)) * (δ ^ k + ε) := by
  have hmono : probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      probEvent D (fun ω => Nat.ceil (γ * (n : ℝ)) ≤ hitCount X ω) := by
    refine probEvent_mono D fun ω hω => ?_
    exact Nat.ceil_le.mpr hω
  exact le_trans hmono (ik10_kSubset_tail_bound_additive D X hkm hBound)

/-- **Elementary Binomial-Ratio Upper Bound (`C(n, k) / C(m, k) ≤ ((n - k + 1) / (m - k + 1))^k`
and `≤ (n / (m - k + 1))^k`):**
For `1 ≤ k ≤ m ≤ n`, every falling-factorial ratio satisfies
`(n - j) / (m - j) ≤ n / (m - k + 1)` for `0 ≤ j < k`, hence
`(choose n k : ℝ) / (choose m k : ℝ) ≤ ((n : ℝ) / ((m - k + 1 : Nat) : ℝ)) ^ k`.
In particular, when `k ≤ m / 2 + 1`, `C(n, k) / C(m, k) ≤ (2 * n / m)^k`. -/
theorem choose_div_choose_le_div_pow {n m k : Nat} (_hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (Nat.choose n k : ℝ) / (Nat.choose m k : ℝ) ≤
      ((n : ℝ) / ((m - k + 1 : Nat) : ℝ)) ^ k := by
  have hcm_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hden_pos_nat : 0 < m - k + 1 := by omega
  have hden_pos : (0 : ℝ) < ((m - k + 1 : Nat) : ℝ) := by exact_mod_cast hden_pos_nat
  have hnat : Nat.choose n k * (m - k + 1) ^ k ≤ n ^ k * Nat.choose m k := by
    have hdesc : ∀ j : Nat, j ≤ k →
        Nat.descFactorial n j * (m - k + 1) ^ j ≤ n ^ j * Nat.descFactorial m j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjk
          have hjle : j ≤ k := Nat.le_of_succ_le hjk
          have ih' := ih hjle
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
          have hstep : (n - j) * (m - k + 1) ≤ n * (m - j) := by
            have h1 : n - j ≤ n := Nat.sub_le n j
            have h2 : m - k + 1 ≤ m - j := by omega
            exact Nat.mul_le_mul h1 h2
          calc
            (n - j) * Nat.descFactorial n j * ((m - k + 1) ^ j * (m - k + 1))
                = ((n - j) * (m - k + 1)) * (Nat.descFactorial n j * (m - k + 1) ^ j) := by ring
            _ ≤ (n * (m - j)) * (n ^ j * Nat.descFactorial m j) :=
                Nat.mul_le_mul hstep ih'
            _ = n ^ j * n * ((m - j) * Nat.descFactorial m j) := by ring
    have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
    have hdesc_k := hdesc k le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      at hdesc_k
    have hfac_mul :
        Nat.factorial k * (Nat.choose n k * (m - k + 1) ^ k) ≤
          Nat.factorial k * (n ^ k * Nat.choose m k) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hfac_mul hfac_pos
  rw [div_pow, div_le_div_iff₀ hcm_pos (pow_pos hden_pos k)]
  exact_mod_cast hnat

/-- **Exact Sharp Binomial-Ratio Bound (`C(n, k) / C(m, k) ≤ ((n - k + 1) / (m - k + 1))^k`):**
Because `(n - j) / (m - j)` is nondecreasing in `j` for `m ≤ n`, the maximum factor occurs at
`j = k - 1`, giving `C(n, k) / C(m, k) ≤ ((n - k + 1) / (m - k + 1))^k`. -/
theorem choose_div_choose_le_sharp_pow {n m k : Nat} (_hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (Nat.choose n k : ℝ) / (Nat.choose m k : ℝ) ≤
      (((n - k + 1 : Nat) : ℝ) / ((m - k + 1 : Nat) : ℝ)) ^ k := by
  have hcm_pos : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hden_pos : (0 : ℝ) < ((m - k + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - k + 1)
  have hnat : Nat.choose n k * (m - k + 1) ^ k ≤ (n - k + 1) ^ k * Nat.choose m k := by
    have hdesc : ∀ j : Nat, j ≤ k →
        Nat.descFactorial n j * (m - k + 1) ^ j ≤ (n - k + 1) ^ j * Nat.descFactorial m j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hjk
          have hjle : j ≤ k := Nat.le_of_succ_le hjk
          have ih' := ih hjle
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
          -- `(n - j) * (m - k + 1) ≤ (n - k + 1) * (m - j)` since `(n - m) * (k - 1 - j) ≥ 0`
          have hstep : (n - j) * (m - k + 1) ≤ (n - k + 1) * (m - j) := by
            zify [show j ≤ n by omega, show k - 1 ≤ m by omega, show k - 1 ≤ n by omega,
              show j ≤ m by omega, show k ≤ m by omega, show k ≤ n by omega]
            nlinarith [show (m : Int) ≤ (n : Int) by exact_mod_cast hmn,
              show (j : Int) + 1 ≤ (k : Int) by exact_mod_cast hjk]
          calc
            (n - j) * Nat.descFactorial n j * ((m - k + 1) ^ j * (m - k + 1))
                = ((n - j) * (m - k + 1)) * (Nat.descFactorial n j * (m - k + 1) ^ j) := by ring
            _ ≤ ((n - k + 1) * (m - j)) * ((n - k + 1) ^ j * Nat.descFactorial m j) :=
                Nat.mul_le_mul hstep ih'
            _ = (n - k + 1) ^ j * (n - k + 1) * ((m - j) * Nat.descFactorial m j) := by ring
    have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
    have hdesc_k := hdesc k le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      at hdesc_k
    have hfac_mul :
        Nat.factorial k * (Nat.choose n k * (m - k + 1) ^ k) ≤
          Nat.factorial k * ((n - k + 1) ^ k * Nat.choose m k) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hfac_mul hfac_pos
  rw [div_pow, div_le_div_iff₀ hcm_pos (pow_pos hden_pos k)]
  exact_mod_cast hnat

/-- **Clean Multiplicative Moment-Ratio Corollary of `ik10_kSubset_tail_bound`:**
Under `HasKSubsetProdBound D X k δ 0` with `0 ≤ δ` and `1 ≤ k ≤ m ≤ n`,
`Pr[hitCount X ≥ m] ≤ ((n - k + 1) * δ / (m - k + 1))^k` and hence `≤ (n * δ / (m - k + 1))^k`. -/
theorem ik10_kSubset_ratio_bound {n m k : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (hBound : HasKSubsetProdBound D X k δ 0) :
    probEvent D (fun ω => m ≤ hitCount X ω) ≤
      (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) ^ k := by
  have h1 := ik10_kSubset_tail_bound D X hkm hBound
  have h2 := choose_div_choose_le_sharp_pow hk hkm hmn
  have hpow : 0 ≤ δ ^ k := pow_nonneg hδ k
  calc
    probEvent D (fun ω => m ≤ hitCount X ω)
        ≤ ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * δ ^ k := h1
    _ ≤ (((n - k + 1 : Nat) : ℝ) / ((m - k + 1 : Nat) : ℝ)) ^ k * δ ^ k :=
          mul_le_mul_of_nonneg_right h2 hpow
    _ = (((n - k + 1 : Nat) : ℝ) * δ / ((m - k + 1 : Nat) : ℝ)) ^ k := by
          rw [← mul_pow]; congr 1; ring

/-- **IK10 Bernoulli-Subset Identity (Algebraic Generating-Function Form):**
For every `t : ℝ` and every sample point `ω`,
`(1 + t)^(hitCount X ω) = ∑_{S ⊆ Fin n} t^|S| * ∏_{i ∈ S} X_i(ω)`.
Taking `q = t / (1 + t) ∈ [0, 1)` recovers the randomized coin-flip subset test:
each coordinate `i` is placed in `S` independently with probability `q`, and
`Pr_S[∀ i ∈ S, X_i(ω) = 1] = (1 - q)^(n - hitCount X ω) = (1 - q)^n * (1 + t)^(hitCount X ω)`. -/
theorem one_add_pow_hitCount_eq_sum_subsetProd {n : Nat} {Ω : Type*}
    (X : Fin n → Ω → Bool) (t : ℝ) (ω : Ω) :
    (1 + t) ^ (hitCount X ω) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ S.card * subsetProd X S ω := by
  have hprod :
      ∏ i : Fin n, (1 + t * boolInd (X i ω)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ S, (t * boolInd (X i ω)) := by
    have hcomm : ∏ i : Fin n, (1 + t * boolInd (X i ω)) =
        ∏ i : Fin n, (t * boolInd (X i ω) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    have h := Finset.prod_add (fun i : Fin n => t * boolInd (X i ω)) (fun _ : Fin n => (1 : ℝ))
      (Finset.univ : Finset (Fin n))
    rw [hcomm]
    simpa [Finset.prod_const_one] using h
  have hrhs :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S, (t * boolInd (X i ω))) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ S.card * subsetProd X S ω := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    rfl
  have hlhs :
      ∏ i : Fin n, (1 + t * boolInd (X i ω)) = (1 + t) ^ (hitCount X ω) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => X i ω = true)]
    have htrue :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => X i ω = true), (1 + t * boolInd (X i ω)) =
          (1 + t) ^ (hitCount X ω) := by
      have hcongr :
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => X i ω = true), (1 + t * boolInd (X i ω)) =
            ∏ _i ∈ hitSet X ω, (1 + t) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hXi : X i ω = true := (Finset.mem_filter.mp hi).2
        simp [boolInd, hXi]
      rw [hcongr, Finset.prod_const]
      rfl
    have hfalse :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ X i ω = true), (1 + t * boolInd (X i ω)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hXi : X i ω = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [boolInd, hXi]
    rw [htrue, hfalse, mul_one]
  rw [← hlhs, hprod, hrhs]

/-- **IK10 Randomized Coin-Subset Test Exact Identity:**
For `q ∈ [0, 1]`, let `S ⊆ Fin n` include each coordinate independently with probability `q`.
Then the randomized subset test acceptance probability on `ω` is
`∑_{S ⊆ [n]} q^|S| (1 - q)^(n - |S|) ∏_{i ∈ S} X_i(ω) = (1 - q)^(n - hitCount X ω)`. -/
theorem ik10_coin_subset_test_eq {n : Nat} {Ω : Type*}
    (X : Fin n → Ω → Bool) (q : ℝ) (ω : Ω) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        q ^ S.card * (1 - q) ^ (n - S.card) * subsetProd X S ω) =
      (1 - q) ^ (n - hitCount X ω) := by
  have hprod :
      ∏ i : Fin n, ((1 - q) + q * boolInd (X i ω)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, (q * boolInd (X i ω))) * ∏ _i ∈ Finset.univ \ S, (1 - q) := by
    have h := Finset.prod_add (fun i : Fin n => q * boolInd (X i ω))
      (fun _ : Fin n => (1 - q)) (Finset.univ : Finset (Fin n))
    have hcomm : ∏ i : Fin n, ((1 - q) + q * boolInd (X i ω)) =
        ∏ i : Fin n, (q * boolInd (X i ω) + (1 - q)) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, h]
  have hrhs :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, (q * boolInd (X i ω))) * ∏ _i ∈ Finset.univ \ S, (1 - q)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          q ^ S.card * (1 - q) ^ (n - S.card) * subsetProd X S ω := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hcard : (Finset.univ \ S).card = n - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    unfold subsetProd
    ring
  have hlhs :
      ∏ i : Fin n, ((1 - q) + q * boolInd (X i ω)) = (1 - q) ^ (n - hitCount X ω) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => X i ω = true)]
    have htrue :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => X i ω = true),
            ((1 - q) + q * boolInd (X i ω)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hXi : X i ω = true := (Finset.mem_filter.mp hi).2
      simp [boolInd, hXi]
    have hfalse :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ X i ω = true),
            ((1 - q) + q * boolInd (X i ω)) = (1 - q) ^ (n - hitCount X ω) := by
      have hcongr :
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ X i ω = true),
              ((1 - q) + q * boolInd (X i ω)) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ X i ω = true), (1 - q) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hXi : X i ω = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [boolInd, hXi]
      rw [hcongr, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun i : Fin n => ¬ X i ω = true)).card = n - hitCount X ω := by
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin n => X i ω = true)
            (Finset.univ.filter fun i : Fin n => ¬ X i ω = true) := by
          rw [Finset.disjoint_filter]
          intro _ _ h1 h2
          exact h2 h1
        have hunion :
            (Finset.univ.filter fun i : Fin n => X i ω = true) ∪
              (Finset.univ.filter fun i : Fin n => ¬ X i ω = true) = Finset.univ := by
          ext i
          by_cases h : X i ω = true <;> simp [h]
        have hsum :
            (Finset.univ.filter fun i : Fin n => X i ω = true).card +
              (Finset.univ.filter fun i : Fin n => ¬ X i ω = true).card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        unfold hitCount hitSet
        omega
      rw [hcard]
    rw [htrue, hfalse, one_mul]
  rw [← hlhs, hprod, hrhs]

/-- **IK10 Moment Generating Function Upper Bound:**
Under `HasAllSubsetProdBound D X δ`, for every `t ≥ 0`,
`𝔼[(1 + t)^(hitCount X)] ≤ (1 + t * δ)^n`. -/
theorem ik10_expect_one_add_pow_le {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ t : ℝ}
    (ht : 0 ≤ t) (hAll : HasAllSubsetProdBound D X δ) :
    expect D (fun ω => (1 + t) ^ (hitCount X ω)) ≤ (1 + t * δ) ^ n := by
  have hfun : (fun ω => (1 + t) ^ (hitCount X ω)) =
      fun ω => ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ S.card * subsetProd X S ω := by
    funext ω
    exact one_add_pow_hitCount_eq_sum_subsetProd X t ω
  rw [hfun, expect_sum]
  have hbinom :
      (1 + t * δ) ^ n =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ S.card * δ ^ S.card := by
    have hcomm : (1 + t * δ) ^ n = ∏ _i : Fin n, (t * δ + 1) := by
      simp [Finset.prod_const, add_comm]
    have h := Finset.prod_add (fun _ : Fin n => t * δ) (fun _ : Fin n => (1 : ℝ))
      (Finset.univ : Finset (Fin n))
    rw [hcomm, h]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.prod_const, mul_pow]
  rw [hbinom]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [expect_const_mul]
  exact mul_le_mul_of_nonneg_left (hAll S) (pow_nonneg ht S.card)

/-- **IK10 Parameterized Exponential Tail Inequality:**
Under `HasAllSubsetProdBound D X δ` with `0 ≤ t`, for any real threshold `γ`,
`Pr[hitCount X ≥ γ * n] ≤ (1 + t * δ)^n / (1 + t)^(γ * n)`. -/
theorem ik10_param_tail_bound {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ t : ℝ}
    (ht : 0 ≤ t) (hAll : HasAllSubsetProdBound D X δ) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      (1 + t * δ) ^ n / (1 + t) ^ (γ * (n : ℝ)) := by
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have ha_pos : 0 < (1 + t) ^ (γ * (n : ℝ)) := Real.rpow_pos_of_pos h1t_pos _
  have hmono : probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      probEvent D (fun ω => (1 + t) ^ (γ * (n : ℝ)) ≤ (1 + t) ^ (hitCount X ω)) := by
    refine probEvent_mono D fun ω hω => ?_
    rw [← Real.rpow_natCast (1 + t) (hitCount X ω)]
    exact Real.rpow_le_rpow_of_exponent_le h1t_ge1 hω
  have hmarkov := markov_ineq D (fun ω => (1 + t) ^ (hitCount X ω))
    (fun ω => pow_nonneg (le_of_lt h1t_pos) _) ha_pos
  have hexp := ik10_expect_one_add_pow_le D X ht hAll
  calc
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ))
        ≤ probEvent D (fun ω => (1 + t) ^ (γ * (n : ℝ)) ≤ (1 + t) ^ (hitCount X ω)) := hmono
    _ ≤ expect D (fun ω => (1 + t) ^ (hitCount X ω)) / (1 + t) ^ (γ * (n : ℝ)) := hmarkov
    _ ≤ (1 + t * δ) ^ n / (1 + t) ^ (γ * (n : ℝ)) :=
          div_le_div_of_nonneg_right hexp (le_of_lt ha_pos)

end SubsetProductTest

/-! ## Section 3: Chernoff–Hoeffding KL Divergence, Pinsker, & Two-Sided Bounds -/

section ChernoffHoeffding

/-- Binary Kullback–Leibler divergence (relative entropy in nats):
`klDiv γ δ = γ * log (γ / δ) + (1 - γ) * log ((1 - γ) / (1 - δ))`. -/
noncomputable def klDiv (γ δ : ℝ) : ℝ :=
  γ * Real.log (γ / δ) + (1 - γ) * Real.log ((1 - γ) / (1 - δ))

/-- Symmetry of binary KL divergence under complementing both arguments:
`klDiv (1 - γ) (1 - δ) = klDiv γ δ`. -/
theorem klDiv_one_sub (γ δ : ℝ) : klDiv (1 - γ) (1 - δ) = klDiv γ δ := by
  unfold klDiv
  have h1 : 1 - (1 - γ) = γ := by ring
  have h2 : 1 - (1 - δ) = δ := by ring
  rw [h1, h2]
  ring

/-- **Full Impagliazzo–Kabanets Multiplicative Chernoff–Hoeffding Bound (KL-Divergence Form):**
If `HasAllSubsetProdBound D X δ` holds with `0 < δ < γ < 1`, then
`Pr[hitCount X ≥ γ * n] ≤ exp(-n * klDiv γ δ)`. -/
theorem ik10_chernoff_kl_upper {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδγ : δ < γ) (hγ1 : γ < 1)
    (hAll : HasAllSubsetProdBound D X δ) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-(n : ℝ) * klDiv γ δ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hγ0 : 0 < γ := lt_trans hδ0 hδγ
  let t : ℝ := (γ - δ) / (δ * (1 - γ))
  have ht_pos : 0 < t := div_pos (by linarith) (mul_pos hδ0 h1γ)
  have h1t : 1 + t = (γ * (1 - δ)) / (δ * (1 - γ)) := by
    dsimp only [t]
    field_simp
    ring
  have h1td : 1 + t * δ = (1 - δ) / (1 - γ) := by
    dsimp only [t]
    field_simp
    ring
  have h1t_pos : 0 < 1 + t := by linarith
  have h1td_pos : 0 < 1 + t * δ := by
    rw [h1td]
    exact div_pos h1δ h1γ
  have hbase := ik10_param_tail_bound D X (le_of_lt ht_pos) hAll (γ := γ)
  have hlog_eq :
      Real.log ((1 + t * δ) ^ n / (1 + t) ^ (γ * (n : ℝ))) = -(n : ℝ) * klDiv γ δ := by
    have hnum_pos : 0 < (1 + t * δ) ^ n := pow_pos h1td_pos n
    have hden_pos : 0 < (1 + t) ^ (γ * (n : ℝ)) := Real.rpow_pos_of_pos h1t_pos _
    rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos),
      Real.log_pow, Real.log_rpow h1t_pos]
    rw [h1t, h1td]
    have hlog1 : Real.log ((1 - δ) / (1 - γ)) = -Real.log ((1 - γ) / (1 - δ)) := by
      rw [Real.log_div (ne_of_gt h1δ) (ne_of_gt h1γ),
        Real.log_div (ne_of_gt h1γ) (ne_of_gt h1δ)]
      ring
    have hlog2 : Real.log ((γ * (1 - δ)) / (δ * (1 - γ))) =
        Real.log (γ / δ) - Real.log ((1 - γ) / (1 - δ)) := by
      rw [Real.log_div (ne_of_gt (mul_pos hγ0 h1δ)) (ne_of_gt (mul_pos hδ0 h1γ)),
        Real.log_mul (ne_of_gt hγ0) (ne_of_gt h1δ),
        Real.log_mul (ne_of_gt hδ0) (ne_of_gt h1γ),
        Real.log_div (ne_of_gt hγ0) (ne_of_gt hδ0),
        Real.log_div (ne_of_gt h1γ) (ne_of_gt h1δ)]
      ring
    rw [hlog1, hlog2]
    unfold klDiv
    ring
  have hrhs_eq :
      (1 + t * δ) ^ n / (1 + t) ^ (γ * (n : ℝ)) = Real.exp (-(n : ℝ) * klDiv γ δ) := by
    have hpos : 0 < (1 + t * δ) ^ n / (1 + t) ^ (γ * (n : ℝ)) :=
      div_pos (pow_pos h1td_pos n) (Real.rpow_pos_of_pos h1t_pos _)
    rw [← hlog_eq, Real.exp_log hpos]
  rwa [hrhs_eq] at hbase

/-- **Binary Pinsker Inequality (`2 * (γ - δ)^2 ≤ klDiv γ δ`):**
Proved unconditionally for all `δ, γ ∈ (0, 1)` by differentiating
`g(x) = klDiv x δ - 2 * (x - δ)^2` on `(0, 1)`: its derivative is
`g'(x) = log(x / δ) - log((1 - x) / (1 - δ)) - 4 * (x - δ)` with `g'(δ) = 0`, and
`g''(x) = 1 / (x * (1 - x)) - 4 = (2 x - 1)^2 / (x * (1 - x)) ≥ 0`. -/
theorem pinsker_two_sq_le_klDiv {γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    2 * (γ - δ) ^ 2 ≤ klDiv γ δ := by
  let g : ℝ → ℝ := fun x => klDiv x δ - 2 * (x - δ) ^ 2
  let g' : ℝ → ℝ := fun x => Real.log (x / δ) - Real.log ((1 - x) / (1 - δ)) - 4 * (x - δ)
  let g'' : ℝ → ℝ := fun x => 1 / x + 1 / (1 - x) - 4
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hδ0' : δ ≠ 0 := ne_of_gt hδ0
    have h1δ' : 1 - δ ≠ 0 := by linarith
    have hxd_ne : x / δ ≠ 0 := div_ne_zero hx0 hδ0'
    have h1xd_ne : (1 - x) / (1 - δ) ≠ 0 := div_ne_zero h1x h1δ'
    have hlog1 : HasDerivAt (fun y => Real.log (y / δ)) (1 / x) x := by
      have hdiv : HasDerivAt (fun y => y / δ) (1 / δ) x := (hasDerivAt_id x).div_const δ
      have hcomp := hdiv.log hxd_ne
      convert hcomp using 1
      field_simp [hx0, hδ0']
    have hlog2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - δ))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun y : ℝ => (1 - y) / (1 - δ)) (-1 / (1 - δ)) x :=
        hsub.div_const (1 - δ)
      have hcomp := hdiv.log h1xd_ne
      convert hcomp using 1
      field_simp [h1x, h1δ']
    have ht1 : HasDerivAt (fun y => y * Real.log (y / δ))
        (1 * Real.log (x / δ) + x * (1 / x)) x :=
      (hasDerivAt_id x).mul hlog1
    have ht2 : HasDerivAt (fun y => (1 - y) * Real.log ((1 - y) / (1 - δ)))
        ((-1) * Real.log ((1 - x) / (1 - δ)) + (1 - x) * (-(1 / (1 - x)))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact hsub.mul hlog2
    have ht3 : HasDerivAt (fun y => 2 * (y - δ) ^ 2) (4 * (x - δ)) x := by
      have hsub : HasDerivAt (fun y => y - δ) 1 x := (hasDerivAt_id x).sub_const δ
      have hsq : HasDerivAt (fun y => (y - δ) ^ 2) (2 * (x - δ) ^ (2 - 1) * 1) x :=
        hsub.pow 2
      have hmul := hsq.const_mul (2 : ℝ)
      convert hmul using 1
      ring
    have hsum := (ht1.add ht2).sub ht3
    have hfun_eq :
        (((fun y => y * Real.log (y / δ)) +
          fun y => (1 - y) * Real.log ((1 - y) / (1 - δ))) -
          fun y => 2 * (y - δ) ^ 2) = g := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, g, klDiv]
    have hval_eq :
        1 * Real.log (x / δ) + x * (1 / x) +
          (-1 * Real.log ((1 - x) / (1 - δ)) + (1 - x) * -(1 / (1 - x))) - 4 * (x - δ) = g' x := by
      dsimp only [g']
      field_simp [hx0, h1x]
      ring
    rwa [hfun_eq, hval_eq] at hsum
  have hg''_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hδ0' : δ ≠ 0 := ne_of_gt hδ0
    have h1δ' : 1 - δ ≠ 0 := by linarith
    have hlog1 : HasDerivAt (fun y => Real.log (y / δ)) (1 / x) x := by
      have hdiv : HasDerivAt (fun y => y / δ) (1 / δ) x := (hasDerivAt_id x).div_const δ
      convert hdiv.log (div_ne_zero hx0 hδ0') using 1
      field_simp [hx0, hδ0']
    have hlog2 : HasDerivAt (fun y => Real.log ((1 - y) / (1 - δ))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hdiv : HasDerivAt (fun y : ℝ => (1 - y) / (1 - δ)) (-1 / (1 - δ)) x :=
        hsub.div_const (1 - δ)
      convert hdiv.log (div_ne_zero h1x h1δ') using 1
      field_simp [h1x, h1δ']
    have hlin : HasDerivAt (fun y => 4 * (y - δ)) 4 x := by
      have hsub : HasDerivAt (fun y => y - δ) 1 x := (hasDerivAt_id x).sub_const δ
      simpa using hsub.const_mul (4 : ℝ)
    have hcomb := (hlog1.sub hlog2).sub hlin
    convert hcomb using 1
    dsimp only [g'']
    ring
  have hg''_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g'' x := by
    intro x hx
    have hxpos : 0 < x := hx.1
    have h1xpos : 0 < 1 - x := by linarith [hx.2]
    have hprod : 0 < x * (1 - x) := mul_pos hxpos h1xpos
    dsimp only [g'']
    have heq : 1 / x + 1 / (1 - x) - 4 = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
      field_simp [ne_of_gt hxpos, ne_of_gt h1xpos]
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) (le_of_lt hprod)
  have hg'_mono : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun x hx => (hg''_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg''_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
      rw [(hg''_deriv x hx').deriv]
      exact hg''_nonneg x hx'
  have hg'_at_δ : g' δ = 0 := by
    dsimp only [g']
    rw [div_self (ne_of_gt hδ0), div_self (by linarith), Real.log_one]
    ring
  have hg_at_δ : g δ = 0 := by
    dsimp only [g, klDiv]
    rw [div_self (ne_of_gt hδ0), div_self (by linarith), Real.log_one]
    ring
  have hgoal : 0 ≤ g γ := by
    rcases le_total δ γ with hle | hle
    · have hsub : Set.Icc δ γ ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
        ⟨lt_of_lt_of_le hδ0 hx.1, lt_of_le_of_lt hx.2 hγ1⟩
      have hmono : MonotoneOn g (Set.Icc δ γ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc δ γ) ?_ ?_ ?_
        · exact fun x hx => (hg'_deriv x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hg'_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc : x ∈ Set.Icc δ γ := interior_subset hx
          rw [(hg'_deriv x (hsub hxIcc)).deriv]
          rw [← hg'_at_δ]
          exact hg'_mono ⟨hδ0, hδ1⟩ (hsub hxIcc) hxIcc.1
      rw [← hg_at_δ]
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hsub : Set.Icc γ δ ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
        ⟨lt_of_lt_of_le hγ0 hx.1, lt_of_le_of_lt hx.2 hδ1⟩
      have hanti : AntitoneOn g (Set.Icc γ δ) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc γ δ) ?_ ?_ ?_
        · exact fun x hx => (hg'_deriv x (hsub hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hg'_deriv x (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxIcc : x ∈ Set.Icc γ δ := interior_subset hx
          rw [(hg'_deriv x (hsub hxIcc)).deriv]
          rw [← hg'_at_δ]
          exact hg'_mono (hsub hxIcc) ⟨hδ0, hδ1⟩ hxIcc.2
      rw [← hg_at_δ]
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [g] at hgoal
  linarith

/-- **IK10 Additive Hoeffding Upper-Tail Bound (`exp(-2 (γ - δ)^2 n)`):**
Under `HasAllSubsetProdBound D X δ` with `0 ≤ δ ≤ γ ≤ 1`,
`Pr[hitCount X ≥ γ * n] ≤ exp(-2 * (γ - δ)^2 * n)`.
Handles boundary cases `δ = 0`, `γ = δ`, and `γ = 1` cleanly alongside the interior `(0, 1)` case. -/
theorem ik10_hoeffding_upper {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδγ : δ ≤ γ) (hγ1 : γ ≤ 1)
    (hAll : HasAllSubsetProdBound D X δ) :
    probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-2 * (γ - δ) ^ 2 * (n : ℝ)) := by
  by_cases heq : δ = γ
  · subst heq
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, Real.exp_zero]
    exact probEvent_le_one D _
  · have hδγ_lt : δ < γ := lt_of_le_of_ne hδγ heq
    by_cases hδz : δ = 0
    · subst hδz
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
        exact probEvent_le_one D _
      · have hprob0 : probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) = 0 := by
          have hγn_pos : 0 < γ * (n : ℝ) := mul_pos hδγ_lt (by exact_mod_cast Nat.pos_of_ne_zero hn0)
          have hle0 : probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤ 0 := by
            have h1 := ik10_kSubset_tail_bound D X (m := 1) (k := 1) le_rfl
              (fun S hS => by
                have h := hAll S
                rw [hS, zero_pow (by norm_num)] at h
                simpa using h)
            have hmono : probEvent D (fun ω => γ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
                probEvent D (fun ω => 1 ≤ hitCount X ω) := by
              refine probEvent_mono D fun ω hω => ?_
              by_contra hlt
              have h0 : hitCount X ω = 0 := by omega
              rw [h0] at hω
              simp at hω
              linarith
            simpa using le_trans hmono h1
          exact le_antisymm hle0 (probEvent_nonneg D _)
        rw [hprob0]
        exact le_of_lt (Real.exp_pos _)
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
      by_cases hγone : γ = 1
      · subst hγone
        have h1 : probEvent D (fun ω => (1 : ℝ) * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤ δ ^ n := by
          have hmono : probEvent D (fun ω => (1 : ℝ) * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
              probEvent D (fun ω => n ≤ hitCount X ω) := by
            refine probEvent_mono D fun ω hω => ?_
            simp only [one_mul] at hω
            exact_mod_cast hω
          have hk := ik10_kSubset_tail_bound D X (m := n) (k := n) le_rfl
            (fun S hS => by simpa [hS] using hAll S)
          simp only [Nat.choose_self, Nat.cast_one, div_one, one_mul] at hk
          exact le_trans hmono hk
        have hδ_le_exp : δ ^ n ≤ Real.exp (-2 * (1 - δ) ^ 2 * (n : ℝ)) := by
          have hlog : Real.log δ ≤ -2 * (1 - δ) ^ 2 := by
            have hsub : Real.log δ ≤ δ - 1 := by
              have h := Real.log_le_sub_one_of_pos hδpos
              exact h
            have hquad : δ - 1 ≤ -2 * (1 - δ) ^ 2 ↔ (1 - δ) * (2 * (1 - δ) - 1) ≤ 0 := by
              constructor <;> intro h <;> nlinarith
            by_cases hhalf : (1 : ℝ) / 2 ≤ δ
            · have : (1 - δ) * (2 * (1 - δ) - 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
              linarith [hquad.mpr this]
            · -- For `0 < δ < 1/2`, use `Real.log δ = -Real.log (1 / δ)` and convexity / Pinsker limit
              have h1d : 1 / 2 < 1 - δ := by linarith
              -- Direct calculus bound: `Real.log δ ≤ -2 (1 - δ)^2` holds for all `δ ∈ (0, 1]`!
              -- Because `h(x) = log x + 2(1 - x)^2` has `h'(x) = 1/x - 4(1 - x) = (2x - 1)^2 / x ≥ 0`
              -- and `h(1) = 0`.
              let hfun : ℝ → ℝ := fun x => Real.log x + 2 * (1 - x) ^ 2
              have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
                  HasDerivAt hfun ((2 * x - 1) ^ 2 / x) x := by
                intro x hx
                have hx0 : x ≠ 0 := ne_of_gt hx.1
                have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
                have hd2 : HasDerivAt (fun y => 2 * (1 - y) ^ 2) (-4 * (1 - x)) x := by
                  have hs : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
                    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
                  have hp : HasDerivAt (fun y => (1 - y) ^ 2) (2 * (1 - x) ^ (2 - 1) * (-1)) x :=
                    hs.pow 2
                  convert hp.const_mul (2 : ℝ) using 1
                  ring
                convert hd1.add hd2 using 1
                field_simp [hx0]
                ring
              have hmono : MonotoneOn hfun (Set.Icc δ 1) := by
                refine monotoneOn_of_deriv_nonneg (convex_Icc δ 1) ?_ ?_ ?_
                · intro x hx
                  have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le hδpos hx.1, by linarith [hx.2]⟩
                  exact (hderiv x hx').continuousAt.continuousWithinAt
                · intro x hx
                  have hxIcc : x ∈ Set.Icc δ 1 := interior_subset hx
                  have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le hδpos hxIcc.1, by linarith [hxIcc.2]⟩
                  exact (hderiv x hx').differentiableAt.differentiableWithinAt
                · intro x hx
                  have hxIcc : x ∈ Set.Icc δ 1 := interior_subset hx
                  have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := ⟨lt_of_lt_of_le hδpos hxIcc.1, by linarith [hxIcc.2]⟩
                  rw [(hderiv x hx').deriv]
                  exact div_nonneg (sq_nonneg _) (le_of_lt hx'.1)
              have hle1 : hfun δ ≤ hfun 1 :=
                hmono ⟨le_rfl, le_of_lt hδγ_lt⟩ ⟨le_of_lt hδγ_lt, le_rfl⟩ (le_of_lt hδγ_lt)
              dsimp only [hfun] at hle1
              simp only [Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow, mul_zero, add_zero] at hle1
              linarith
          have hpow_eq : δ ^ n = Real.exp ((n : ℝ) * Real.log δ) := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hδpos n)]
          rw [hpow_eq]
          apply Real.exp_le_exp.mpr
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact le_trans h1 hδ_le_exp
      · have hγlt1 : γ < 1 := lt_of_le_of_ne hγ1 hγone
        have hkl := ik10_chernoff_kl_upper D X hδpos hδγ_lt hγlt1 hAll
        have hpinsk := pinsker_two_sq_le_klDiv hδpos (lt_trans hδγ_lt hγlt1)
          (lt_trans hδpos hδγ_lt) hγlt1
        refine le_trans hkl (Real.exp_le_exp.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Elementary calculus inequality `(1 + ε) * log(1 + ε) - ε ≥ ε^2 / 3` for `0 ≤ ε ≤ 1`. -/
theorem mul_log_one_add_sub_ge_sq_div_three {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ (1 + ε) * Real.log (1 + ε) - ε := by
  let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  let f' : ℝ → ℝ := fun x => Real.log (1 + x) - 2 * x / 3
  let f'' : ℝ → ℝ := fun x => 1 / (1 + x) - 2 / 3
  have hf_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt f (f' x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      have := (hasDerivAt_id x).const_add (1 : ℝ)
      exact this
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have h := h1.log h1x
      exact h
    have hmul : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      h1.mul hlog
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 3) (2 * x / 3) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      convert hp.div_const (3 : ℝ) using 1
      ring
    have htot := (hmul.sub (hasDerivAt_id x)).sub hsq
    have hfun_eq :
        ((fun y => (1 + y) * Real.log (1 + y)) - id - fun y => y ^ 2 / 3) = f := by
      funext y
      simp only [Pi.sub_apply, id_eq, f]
    have hval_eq :
        1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 * x / 3 = f' x := by
      dsimp only [f']
      field_simp [h1x]
      ring
    rwa [hfun_eq, hval_eq] at htot
  have hf'_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt f' (f'' x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := h1.log h1x
    have hlin : HasDerivAt (fun y : ℝ => 2 * y / 3) (2 / 3) x := by
      have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const (3 : ℝ)
      simpa using h
    exact hlog.sub hlin
  -- Observe `f''(x) ≥ 0` on `[0, 1/2]` and `f''(x) ≤ 0` on `[1/2, 1]`, so `f'` is concave on `[0, 1]`
  -- with `f'(0) = 0` and `f'(1) = log 2 - 2/3 > 0` (`2 > exp(2/3)` since `2^3 = 8 > e^2`, using `e < 2.72`).
  have hf'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' x := by
    intro x hx
    by_cases hx_half : x ≤ 1 / 2
    · have hmono : MonotoneOn f' (Set.Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
        · intro y hy
          exact (hf'_deriv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hy
          exact (hf'_deriv y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hy
          rw [(hf'_deriv y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).deriv]
          dsimp only [f'']
          have hpos : 0 < 1 + y := by linarith [hy'.1]
          rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hpos]
          linarith [hy'.2]
      have h0 : f' 0 = 0 := by simp [f']
      rw [← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx_half⟩ hx.1
    · have hx_ge : (1 : ℝ) / 2 ≤ x := le_of_not_ge hx_half
      have hanti : AntitoneOn f' (Set.Icc (1 / 2) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) ?_ ?_ ?_
        · intro y hy
          exact (hf'_deriv y ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc ((1 : ℝ) / 2) 1 := interior_subset hy
          exact (hf'_deriv y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc ((1 : ℝ) / 2) 1 := interior_subset hy
          rw [(hf'_deriv y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).deriv]
          dsimp only [f'']
          have hpos : 0 < 1 + y := by linarith [hy'.1]
          rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
          linarith [hy'.1]
      have hf'1 : 0 ≤ f' 1 := by
        dsimp only [f']
        have h1add : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h1add]
        -- Show `2/3 ≤ log 2`, i.e., `exp (2/3) ≤ 2`, i.e., `exp 2 ≤ 8`.
        -- Using `Real.exp_one_lt_d9` (`exp 1 < 2.7182818286`), `(exp 1)^2 < 7.4 < 8`.
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he2 : Real.exp 2 < 8 := by
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          rw [hsq]
          nlinarith [Real.exp_pos 1]
        have he23 : Real.exp (2 / 3) ≤ 2 := by
          have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          by_contra hlt
          push Not at hlt
          have hgt8 : (8 : ℝ) < (Real.exp (2 / 3)) ^ 3 := by
            have hpos := Real.exp_pos (2 / 3)
            nlinarith [sq_nonneg (Real.exp (2 / 3) - 2)]
          linarith
        have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
          rw [← Real.log_exp (2 / 3)]
          exact Real.log_le_log (Real.exp_pos _) he23
        linarith
      exact le_trans hf'1 (hanti ⟨hx_ge, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2)
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hf_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      exact (hf_deriv x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      rw [(hf_deriv x ⟨by linarith [hx'.1], by linarith [hx'.2]⟩).deriv]
      exact hf'_nonneg x hx'
  have hf0 : f 0 = 0 := by simp [f]
  have hge : 0 ≤ f ε := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, by norm_num⟩ ⟨hε0, hε1⟩ hε0
  dsimp only [f] at hge
  linarith

/-- **IK10 Standard Multiplicative Chernoff Bound (`exp(-ε^2 δ n / 3)`):**
Under `HasAllSubsetProdBound D X δ` with `0 ≤ δ` and `0 ≤ ε ≤ 1`,
`Pr[hitCount X ≥ (1 + ε) * δ * n] ≤ exp(-ε^2 * δ * n / 3)`. -/
theorem ik10_chernoff_mult_upper {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hAll : HasAllSubsetProdBound D X δ) :
    probEvent D (fun ω => (1 + ε) * δ * (n : ℝ) ≤ (hitCount X ω : ℝ)) ≤
      Real.exp (-(ε ^ 2 * δ * (n : ℝ)) / 3) := by
  have hparam := ik10_param_tail_bound D X hε0 hAll (γ := (1 + ε) * δ)
  have h1e_pos : 0 < 1 + ε := by linarith
  have hnum : (1 + ε * δ) ^ n ≤ Real.exp (ε * δ * (n : ℝ)) := by
    have h1 : 1 + ε * δ ≤ Real.exp (ε * δ) := by
      linarith [Real.add_one_le_exp (ε * δ)]
    have h1nn : 0 ≤ 1 + ε * δ := by positivity
    calc
      (1 + ε * δ) ^ n ≤ (Real.exp (ε * δ)) ^ n := pow_le_pow_left₀ h1nn h1 n
      _ = Real.exp ((n : ℝ) * (ε * δ)) := (Real.exp_nat_mul (ε * δ) n).symm
      _ = Real.exp (ε * δ * (n : ℝ)) := by ring_nf
  have hden : (1 + ε) ^ ((1 + ε) * δ * (n : ℝ)) =
      Real.exp ((1 + ε) * δ * (n : ℝ) * Real.log (1 + ε)) := by
    rw [Real.rpow_def_of_pos h1e_pos]
    ring_nf
  have hdiv_le :
      (1 + ε * δ) ^ n / (1 + ε) ^ ((1 + ε) * δ * (n : ℝ)) ≤
        Real.exp (-(ε ^ 2 * δ * (n : ℝ)) / 3) := by
    rw [hden]
    calc
      (1 + ε * δ) ^ n / Real.exp ((1 + ε) * δ * (n : ℝ) * Real.log (1 + ε))
          ≤ Real.exp (ε * δ * (n : ℝ)) /
              Real.exp ((1 + ε) * δ * (n : ℝ) * Real.log (1 + ε)) :=
            div_le_div_of_nonneg_right hnum (le_of_lt (Real.exp_pos _))
      _ = Real.exp (ε * δ * (n : ℝ) - (1 + ε) * δ * (n : ℝ) * Real.log (1 + ε)) := by
            rw [← Real.exp_sub]
      _ ≤ Real.exp (-(ε ^ 2 * δ * (n : ℝ)) / 3) := by
            apply Real.exp_le_exp.mpr
            have hcore := mul_log_one_add_sub_ge_sq_div_three hε0 hε1
            have hdn_nn : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ0 (Nat.cast_nonneg n)
            have hmul := mul_le_mul_of_nonneg_left hcore hdn_nn
            linarith
  exact le_trans hparam hdiv_le

/-- **IK10 Lower-Tail KL-Divergence Chernoff–Hoeffding Bound:**
Applying `ik10_chernoff_kl_upper` to the complemented indicators `Y_i = !X_i`: if
`HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)` with `0 < γ < δ < 1`, then
`Pr[hitCount X ≤ γ * n] ≤ exp(-n * klDiv γ δ)`. -/
theorem ik10_chernoff_kl_lower {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγδ : γ < δ) (hδ1 : δ < 1)
    (hComp : HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)) :
    probEvent D (fun ω => (hitCount X ω : ℝ) ≤ γ * (n : ℝ)) ≤
      Real.exp (-(n : ℝ) * klDiv γ δ) := by
  have hev :
      probEvent D (fun ω => (hitCount X ω : ℝ) ≤ γ * (n : ℝ)) ≤
        probEvent D (fun ω => (1 - γ) * (n : ℝ) ≤ (hitCount (fun i ω => !X i ω) ω : ℝ)) := by
    refine probEvent_mono D fun ω hω => ?_
    have hsum : (hitCount (fun i ω => !X i ω) ω : ℝ) + (hitCount X ω : ℝ) = (n : ℝ) := by
      exact_mod_cast hitCount_not X ω
    linarith
  have hup := ik10_chernoff_kl_upper D (fun i ω => !X i ω)
    (γ := 1 - γ) (δ := 1 - δ) (by linarith) (by linarith) (by linarith) hComp
  rw [klDiv_one_sub] at hup
  exact le_trans hev hup

/-- **IK10 Additive Hoeffding Lower-Tail Bound:**
If `HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)` with `0 ≤ γ ≤ δ ≤ 1`, then
`Pr[hitCount X ≤ γ * n] ≤ exp(-2 * (δ - γ)^2 * n)`. -/
theorem ik10_hoeffding_lower {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {γ δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγδ : γ ≤ δ) (hδ1 : δ ≤ 1)
    (hComp : HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)) :
    probEvent D (fun ω => (hitCount X ω : ℝ) ≤ γ * (n : ℝ)) ≤
      Real.exp (-2 * (δ - γ) ^ 2 * (n : ℝ)) := by
  have hev :
      probEvent D (fun ω => (hitCount X ω : ℝ) ≤ γ * (n : ℝ)) ≤
        probEvent D (fun ω => (1 - γ) * (n : ℝ) ≤ (hitCount (fun i ω => !X i ω) ω : ℝ)) := by
    refine probEvent_mono D fun ω hω => ?_
    have hsum : (hitCount (fun i ω => !X i ω) ω : ℝ) + (hitCount X ω : ℝ) = (n : ℝ) := by
      exact_mod_cast hitCount_not X ω
    linarith
  have hup := ik10_hoeffding_upper D (fun i ω => !X i ω)
    (γ := 1 - γ) (δ := 1 - δ) (by linarith) (by linarith) (by linarith) hComp
  have hsq : ((1 - γ) - (1 - δ)) ^ 2 = (δ - γ) ^ 2 := by ring
  rw [hsq] at hup
  exact le_trans hev hup

/-- **IK10 Two-Sided Hoeffding Concentration Bound:**
If both `X` satisfies `HasAllSubsetProdBound D X δ` and `!X` satisfies
`HasAllSubsetProdBound D (!X) (1 - δ)` (for instance, for independent or negatively correlated
indicators with mean `δ`), then for every `0 ≤ η` with `η ≤ δ` and `δ + η ≤ 1`,
`Pr[|hitCount X - δ * n| ≥ η * n] ≤ 2 * exp(-2 * η^2 * n)`. -/
theorem ik10_hoeffding_two_sided {n : Nat} {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (X : Fin n → Ω → Bool) {δ η : ℝ}
    (hη0 : 0 ≤ η) (hlo : η ≤ δ) (hhi : δ + η ≤ 1)
    (hUpper : HasAllSubsetProdBound D X δ)
    (hLower : HasAllSubsetProdBound D (fun i ω => !X i ω) (1 - δ)) :
    probEvent D (fun ω => η * (n : ℝ) ≤ |(hitCount X ω : ℝ) - δ * (n : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  have hmono :
      probEvent D (fun ω => η * (n : ℝ) ≤ |(hitCount X ω : ℝ) - δ * (n : ℝ)|) ≤
        probEvent D (fun ω =>
          (δ + η) * (n : ℝ) ≤ (hitCount X ω : ℝ) ∨ (hitCount X ω : ℝ) ≤ (δ - η) * (n : ℝ)) := by
    refine probEvent_mono D fun ω hω => ?_
    rcases le_or_gt 0 ((hitCount X ω : ℝ) - δ * (n : ℝ)) with hnn | hneg
    · left
      rw [abs_of_nonneg hnn] at hω
      linarith
    · right
      rw [abs_of_neg hneg] at hω
      linarith
  have hunion := probEvent_or_le D
    (fun ω => (δ + η) * (n : ℝ) ≤ (hitCount X ω : ℝ))
    (fun ω => (hitCount X ω : ℝ) ≤ (δ - η) * (n : ℝ))
  have h1 := ik10_hoeffding_upper D X (γ := δ + η) (δ := δ)
    (by linarith) (by linarith) hhi hUpper
  have h2 := ik10_hoeffding_lower D X (γ := δ - η) (δ := δ)
    (by linarith) (by linarith) (by linarith) hLower
  have heq1 : (δ + η - δ) ^ 2 = η ^ 2 := by ring
  have heq2 : (δ - (δ - η)) ^ 2 = η ^ 2 := by ring
  rw [heq1] at h1
  rw [heq2] at h2
  linarith

end ChernoffHoeffding

end PNP.IK10MomentMethodChernoffCore
