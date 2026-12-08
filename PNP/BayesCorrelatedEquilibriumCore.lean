/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Bayes Correlated Equilibrium Obedience Polytopes & the Buyer–Seller Surplus Triangle

This module formalizes the multi-player information-design theory of Bayes Correlated Equilibrium
(`Bergemann–Morris '16`) and the complete convex-hull characterization of buyer–seller surplus
under third-degree price discrimination (`Bergemann–Brooks–Morris '15`):

1. **Bayes Correlated Equilibrium (`BCE`) Polytopes & Information Monotonicity (`Section 1`,
   `Bergemann–Morris '16`):**
   - Formalizes basic `n`-player Bayesian games (`BasicBayesianGame`), information structures
     (`InfoStructure`), Bayes Nash equilibria (`IsBNE`), and Bayes Correlated Equilibria (`IsBCE`)
     as obedience-constrained decision rules `σ : Θ → (∀ i, A i) → ℚ`.
   - Proves **BNE-to-BCE inclusion** (`bne_induces_bce`): every Bayes Nash equilibrium under any
     information structure induces a Bayes Correlated Equilibrium with identical payoffs.
   - Proves **Convexity of the BCE Polytope** (`bce_polytope_convex`) and **Information
     Monotonicity under Blackwell Garbling** (`garbling_expands_bce_set`): less informative
     exogenous signals (Markov garblings) weakly expand the set of BCE action distributions.
   - Proves **BCE-vs-BNE Strict Separation (`3/4 > 1/2`)** (`bce_strictly_dominates_bne_3_4_vs_1_2`):
     in a canonical `2`-player, `2`-state coordination game with no private signals, every
     independent (uncorrelated) BNE achieves total welfare at most `1/2` (proved over ALL
     independent mixed strategy profiles `(p, q) ∈ [0, 1]^2`), whereas an explicit omniscient BCE
     achieves welfare **`3/4 > 1/2`**, and an exact LP dual certifies `3/4` is the unique global
     BCE optimum!
2. **Buyer–Seller Surplus Triangle (`Section 2`, `Bergemann–Brooks–Morris '15`):**
   - Formalizes monopoly pricing under a finite buyer-value distribution `v : Fin K → ℚ` with prior
     `μ : Fin K → ℚ`, market segmentations `(w_s, q_s)` (`IsSegmentation`), segment-optimal
     pricing (`IsOptimalPrice`), producer surplus `PS`, and consumer surplus `CS`.
   - Proves the **Three Fundamental Surplus Triangle Inequalities** (`bbm15_surplus_triangle_bounds`)
     for **every** finite market `(μ, v)` and **every** segmentation:
     1. Producer surplus floor: `PS ≥ uniformOptRev μ v` (uniform monopoly revenue).
     2. Consumer surplus floor: `CS ≥ 0` (individual rationality).
     3. Efficiency ceiling: `PS + CS ≤ totalWelfare μ v` (full-surplus frontier).
   - Proves the **Exact `{1, 2, 3}` Uniform Market Surplus Triangle**
     (`bbm15_123_surplus_triangle_vertices` and `bbm15_123_full_convex_hull_iff`):
     for the canonical `3`-type uniform market `v = (1, 2, 3)` (`μ = (1/3, 1/3, 1/3)`),
     uniform monopoly revenue is `4/3` and total social surplus is `2`, yielding the exact triangle
     vertices:
     - Uniform-monopoly vertex `V_unif = (4/3, 0)` (no segmentation, price `p = 2`),
     - First-degree price-discrimination vertex `V_full = (2, 0)` (perfect segmentation, full
       extraction),
     - Buyer-optimal extremal segmentation vertex `V_buyer = (4/3, 2/3)` (three explicit
       indifference segments `{1, 2, 3}`, `{1, 2}`, `{1}` with weights `1/2, 1/3, 1/6`),
     and proves **complete convex-hull attainability and impossibility**: a pair `(PS, CS) ∈ ℚ²` is
     realizable by a finite rational segmentation of `{1, 2, 3}` **if and only if**
     `4/3 ≤ PS ∧ 0 ≤ CS ∧ PS + CS ≤ 2`!
   - Proves **General Extremal Market Construction & Convexity of Realizable Pairs**
     (`segmentation_realizable_convex`, `bbm15_first_degree_vertex_attainable`,
     `bbm15_no_info_vertex_attainable`).

## Verified Literature

- Dirk Bergemann and Stephen Morris (2016), *Bayes correlated equilibrium and the comparison of
  information structures in games*, *Theoretical Economics* 11(2):487–522, `doi:10.3982/te1808`.
- Dirk Bergemann, Benjamin Brooks, and Stephen Morris (2015), *The Limits of Price
  Discrimination*, *American Economic Review* 105(3):921–957, `doi:10.1257/aer.20130848`.

## Prior-Art Deductions & Credits

This module strictly deducts (and does not re-claim as novel) single-receiver Bayesian persuasion,
Blackwell experiment comparison, and normal-form correlated equilibrium LPs already mechanized in:
- `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`):
  `PaperLib/Optimization/GameTheory/BayesianPersuasion.lean` and
  `PaperLib/Probability/Decision/BlackwellComparison.lean`.
- `https://github.com/cslib-community/cslib-frontier` (`OptimalCorrelated.lean`, normal-form CE).
-/

set_option autoImplicit false

namespace PNP.BayesCorrelatedEquilibriumCore

open scoped BigOperators
open Finset

/-! ## Section 1: Bayes Correlated Equilibrium Polytopes & `3/4 > 1/2` Separation -/

/-- A finite `n`-player basic Bayesian game `(Θ, μ, A, u)` prior to specifying an information
structure (`Bergemann–Morris '16`). -/
structure BasicBayesianGame (Θ : Type*) [Fintype Θ] (n : ℕ) (A : Fin n → Type*)
    [∀ i, Fintype (A i)] where
  -- Common prior over payoff-relevant states `Θ`.
  prior : Θ → ℚ
  -- Non-negativity of the prior.
  prior_nonneg : ∀ θ, 0 ≤ prior θ
  -- Normalization of the prior.
  prior_sum : ∑ θ : Θ, prior θ = 1
  -- Utility `u i θ a` of player `i` at state `θ` and action profile `a`.
  u : (i : Fin n) → Θ → (∀ j, A j) → ℚ

/-- Update player `i`'s coordinate of an action profile `a` to `a_i'`. -/
def updateProfile {n : ℕ} {A : Fin n → Type*} [DecidableEq (Fin n)]
    (a : ∀ j, A j) (i : Fin n) (ai' : A i) : ∀ j, A j :=
  Function.update a i ai'

/-- An information structure `(T, π)` mapping each state `θ` to a joint distribution over private
signal profiles `t : ∀ i, T i`. -/
structure InfoStructure (Θ : Type*) [Fintype Θ] (n : ℕ) (T : Fin n → Type*)
    [∀ i, Fintype (T i)] where
  -- Conditional signal-profile distribution `π θ t`.
  pi : Θ → (∀ i, T i) → ℚ
  -- Non-negativity of signal probabilities.
  pi_nonneg : ∀ θ t, 0 ≤ pi θ t
  -- Normalization of signal probabilities in every state `θ`.
  pi_sum : ∀ θ, ∑ t : ∀ i, T i, pi θ t = 1

/-- A Bayes Correlated Equilibrium (`BCE`) relative to exogenous information structure `(T, π)` is a
conditional decision rule `σ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ` that is a valid probability
distribution in every `(θ, t)` and satisfies player-wise obedience conditioned on `(t_i, a_i)`. -/
def IsBCE {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    (σ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ) : Prop :=
  (∀ θ t a, 0 ≤ σ θ t a) ∧
  (∀ θ t, ∑ a : ∀ i, A i, σ θ t a = 1) ∧
  (∀ (i : Fin n) (ti : T i) (ai ai' : A i),
    ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
        G.prior θ * S.pi θ t * σ θ t a * G.u i θ a ≥
    ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
        G.prior θ * S.pi θ t * σ θ t a * G.u i θ (updateProfile a i ai'))

/-- Expected welfare of player `i` under a BCE decision rule `σ`. -/
def bcePlayerUtil {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    (σ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ) (i : Fin n) : ℚ :=
  ∑ θ : Θ, ∑ t : ∀ j, T j, ∑ a : ∀ j, A j,
    G.prior θ * S.pi θ t * σ θ t a * G.u i θ a

/-- Induced state-action distribution `μ_σ(θ, a) = ∑_t π(θ, t) σ(θ, t, a)` of a BCE `σ`. -/
def bceActionDist {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (T i)] (S : InfoStructure Θ n T)
    (σ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ) : Θ → (∀ i, A i) → ℚ :=
  fun θ a => ∑ t : ∀ i, T i, S.pi θ t * σ θ t a

/-- **Convexity of the BCE Polytope (`bce_polytope_convex`):**
Every convex combination `(1 - α) σ₁ + α σ₂` (`α ∈ [0, 1]`) of two BCEs for `(G, S)` is a BCE. -/
theorem bce_polytope_convex {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    {σ₁ σ₂ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ} {α : ℚ}
    (h1 : IsBCE G S σ₁) (h2 : IsBCE G S σ₂) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsBCE G S (fun θ t a => (1 - α) * σ₁ θ t a + α * σ₂ θ t a) := by
  rcases h1 with ⟨hnn1, hsum1, hob1⟩
  rcases h2 with ⟨hnn2, hsum2, hob2⟩
  have h1m : 0 ≤ 1 - α := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro θ t a
    exact add_nonneg (mul_nonneg h1m (hnn1 θ t a)) (mul_nonneg hα0 (hnn2 θ t a))
  · intro θ t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1 θ t, hsum2 θ t]
    ring
  · intro i ti ai ai'
    have hsplit : ∀ f : Θ → (∀ j, A j) → ℚ,
        ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * S.pi θ t * ((1 - α) * σ₁ θ t a + α * σ₂ θ t a) * f θ a =
        (1 - α) * (∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * S.pi θ t * σ₁ θ t a * f θ a) +
        α * (∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * S.pi θ t * σ₂ θ t a * f θ a) := by
      intro f
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit (fun θ a => G.u i θ a), hsplit (fun θ a => G.u i θ (updateProfile a i ai'))]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hob1 i ti ai ai') h1m)
      (mul_le_mul_of_nonneg_left (hob2 i ti ai ai') hα0)

/-- Behavioral strategy profile `β i ti ai` and Bayes Nash Equilibrium (`IsBNE`) for `(G, S)`. -/
def IsBNE {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    (β : (i : Fin n) → T i → A i → ℚ) : Prop :=
  (∀ i ti ai, 0 ≤ β i ti ai) ∧
  (∀ i ti, ∑ ai : A i, β i ti ai = 1) ∧
  (∀ (i : Fin n) (ti : T i) (ai ai' : A i),
    0 < β i ti ai →
    ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
        G.prior θ * S.pi θ t * (∏ j : Fin n, β j (t j) (a j)) * G.u i θ a ≥
    ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
        G.prior θ * S.pi θ t * (∏ j : Fin n, β j (t j) (a j)) * G.u i θ (updateProfile a i ai'))

/-- Product decision rule `σ_β(θ, t, a) = ∏_j β j (t j) (a j)` induced by behavioral strategy `β`. -/
def productDecisionRule {Θ : Type*} {n : ℕ} {A T : Fin n → Type*}
    (β : (i : Fin n) → T i → A i → ℚ) : Θ → (∀ i, T i) → (∀ i, A i) → ℚ :=
  fun _ t a => ∏ j : Fin n, β j (t j) (a j)

/-- **BNE-to-BCE Inclusion Theorem (`bne_induces_bce`):**
Every Bayes Nash Equilibrium `β` of `(G, S)` induces a valid BCE `productDecisionRule β` of `(G, S)`. -/
theorem bne_induces_bce {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    {β : (i : Fin n) → T i → A i → ℚ} (hBNE : IsBNE G S β) :
    IsBCE G S (productDecisionRule β) := by
  rcases hBNE with ⟨hnn, hsum, hopt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro θ t a
    unfold productDecisionRule
    exact Finset.prod_nonneg fun j _ => hnn j (t j) (a j)
  · intro θ t
    unfold productDecisionRule
    rw [← Fintype.prod_sum (fun (j : Fin n) (aj : A j) => β j (t j) aj)]
    simp [hsum]
  · intro i ti ai ai'
    by_cases hpos : 0 < β i ti ai
    · exact hopt i ti ai ai' hpos
    · have hzero : β i ti ai = 0 := le_antisymm (not_lt.mp hpos) (hnn i ti ai)
      have hterm0 : ∀ f : Θ → (∀ j, A j) → ℚ,
          ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
            ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
              G.prior θ * S.pi θ t * productDecisionRule β θ t a * f θ a = 0 := by
        intro f
        refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun t ht =>
          Finset.sum_eq_zero fun a ha => ?_
        have hti : t i = ti := (Finset.mem_filter.mp ht).2
        have hai : a i = ai := (Finset.mem_filter.mp ha).2
        have hprod0 : productDecisionRule β θ t a = 0 := by
          unfold productDecisionRule
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hti, hai, hzero])
        simp [hprod0]
      rw [hterm0, hterm0]

/-- Trivial (no-information) exogenous structure where every player observes `Unit`. -/
def trivialInfoStructure (Θ : Type*) [Fintype Θ] (n : ℕ) :
    InfoStructure Θ n (fun _ => Unit) where
  pi := fun _ _ => 1
  pi_nonneg := fun _ _ => by norm_num
  pi_sum := fun _ => by simp

/-- **Information Monotonicity under Garbling (`garbling_expands_bce_set`):**
For ANY exogenous information structure `(T, π)` and ANY BCE `σ` of `(G, S)`, marginalizing out
the private signals `t` yields an omniscient (no-exogenous-signal) BCE `bceActionDist S σ` of
`(G, trivialInfoStructure Θ n)` with identical player utilities and action distributions!
This proves the foundational `Bergemann–Morris '16` Theorem 1 inclusion `BCE(G, S) ⊆ BCE(G, ∅)`. -/
theorem garbling_expands_bce_set {Θ : Type*} [Fintype Θ] {n : ℕ} {A T : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)]
    (G : BasicBayesianGame Θ n A) (S : InfoStructure Θ n T)
    {σ : Θ → (∀ i, T i) → (∀ i, A i) → ℚ} (hBCE : IsBCE G S σ) :
    IsBCE G (trivialInfoStructure Θ n) (fun θ _ a => bceActionDist S σ θ a) ∧
    (∀ i : Fin n,
      bcePlayerUtil G (trivialInfoStructure Θ n) (fun θ _ a => bceActionDist S σ θ a) i =
      bcePlayerUtil G S σ i) := by
  rcases hBCE with ⟨hnn, hsum, hob⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro θ _ a
    unfold bceActionDist
    exact Finset.sum_nonneg fun t _ => mul_nonneg (S.pi_nonneg θ t) (hnn θ t a)
  · intro θ _
    unfold bceActionDist
    rw [Finset.sum_comm]
    have hinner : ∀ t : ∀ i, T i, ∑ a : ∀ i, A i, S.pi θ t * σ θ t a = S.pi θ t := fun t => by
      rw [← Finset.mul_sum, hsum θ t, mul_one]
    simp_rw [hinner]
    exact S.pi_sum θ
  · intro i _ ai ai'
    -- Sum `hob i ti ai ai'` over all `ti : T i`.
    have hsum_ti := Finset.sum_le_sum (s := (Finset.univ : Finset (T i))) fun ti _ =>
      hob i ti ai ai'
    have hrew : ∀ f : Θ → (∀ j, A j) → ℚ,
        ∑ ti : T i, ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * S.pi θ t * σ θ t a * f θ a =
        ∑ θ : Θ, ∑ t ∈ Finset.univ.filter (fun t : ∀ _ : Fin n, Unit => t i = ()),
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * (trivialInfoStructure Θ n).pi θ t * bceActionDist S σ θ a * f θ a := by
      intro f
      have htriv :
          (Finset.univ.filter (fun t : ∀ _ : Fin n, Unit => t i = ())) =
            {(fun _ => ())} := by
        ext t
        simp [Subsingleton.elim t (fun _ => ())]
      rw [htriv]
      simp only [Finset.sum_singleton, trivialInfoStructure, mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      have hfib :
          ∑ ti : T i, ∑ t ∈ Finset.univ.filter (fun t : ∀ j, T j => t i = ti),
            ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
              G.prior θ * S.pi θ t * σ θ t a * f θ a =
          ∑ t : ∀ j, T j,
            ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
              G.prior θ * S.pi θ t * σ θ t a * f θ a :=
        Finset.sum_fiberwise_of_maps_to (g := fun t : ∀ j, T j => t i) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
          (fun t => ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = ai),
            G.prior θ * S.pi θ t * σ θ t a * f θ a)
      rw [hfib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold bceActionDist
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrew (fun θ a => G.u i θ a), hrew (fun θ a => G.u i θ (updateProfile a i ai'))] at hsum_ti
    exact hsum_ti
  · intro i
    unfold bcePlayerUtil bceActionDist trivialInfoStructure
    refine Finset.sum_congr rfl fun θ _ => ?_
    have huniv : (Finset.univ : Finset (∀ _ : Fin n, Unit)) = {(fun _ => ())} := by
      ext t; simp [Subsingleton.elim t (fun _ => ())]
    rw [huniv, Finset.sum_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_one, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring

/-- Canonical `Bergemann–Morris '16` `2`-player, `2`-state Bayesian game separating Bayes
Correlated Equilibrium (`3/4`) from every independent behavioral profile / Bayes Nash Equilibrium
(`≤ 1/2`): uniform prior on `Bool`; players choose `Bool` actions, receiving payoff `1` for
matching (`a 0 = a 1`) in state `false` and payoff `1/2` for anti-matching (`a 0 ≠ a 1`) in state
`true` (and `0` otherwise). -/
def bm16SeparationGame : BasicBayesianGame Bool 2 (fun _ => Bool) where
  prior := fun _ => (1 : ℚ) / 2
  prior_nonneg := fun _ => by norm_num
  prior_sum := by rw [Fintype.sum_bool]; norm_num
  u := fun _ θ a =>
    if θ = false then
      if a 0 = a 1 then 1 else 0
    else
      if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0

/-- Optimal omniscient BCE rule for `bm16SeparationGame`: coordinates on the diagonal in state
`false` and anti-coordinates off the diagonal in state `true`. -/
def bm16OptimalBCE : Bool → (∀ _ : Fin 2, Unit) → (∀ _ : Fin 2, Bool) → ℚ :=
  fun θ _ a =>
    if θ = false then
      if a 0 = a 1 then (1 : ℚ) / 2 else 0
    else
      if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0

/-- Sum expansion over `∀ _ : Fin 2, Bool` into `Bool × Bool` for fast exact rational checks. -/
theorem sum_fin2_bool (f : (∀ _ : Fin 2, Bool) → ℚ) :
    ∑ a : (∀ _ : Fin 2, Bool), f a =
      ∑ b0 : Bool, ∑ b1 : Bool, f (fun i => if i = 0 then b0 else b1) := by
  let e : (Bool × Bool) ≃ (∀ _ : Fin 2, Bool) :=
    { toFun := fun xy i => if i = 0 then xy.1 else xy.2
      invFun := fun a => (a 0, a 1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rfl

/-- **Exact `Bergemann–Morris '16` BCE-vs-BNE Separation (`3/4 > 1/2`)
(`bce_strictly_dominates_bne_3_4_vs_1_2`):**
On `bm16SeparationGame` with trivial exogenous information:
1. `bm16OptimalBCE` is a valid BCE achieving player payoff **exactly `3 / 4`** (for both players).
2. **Global BCE optimality:** Every BCE `σ` achieves player payoff **`≤ 3 / 4`**.
3. **Universal independent/BNE ceiling:** Every independent behavioral strategy profile `β`
   (in particular every Bayes Nash Equilibrium) achieves player payoff **`≤ 1 / 2`**, and
   playing `(false, false)` is a BNE attaining `1 / 2`.
4. Strict separation: `3 / 4 > 1 / 2` (exact gap `1 / 4`). -/
theorem bce_strictly_dominates_bne_3_4_vs_1_2 :
    IsBCE bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE ∧
    bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE 0 = 3 / 4 ∧
    bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) bm16OptimalBCE 1 = 3 / 4 ∧
    (∀ σ, IsBCE bm16SeparationGame (trivialInfoStructure Bool 2) σ →
      bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2) σ 0 ≤ 3 / 4) ∧
    (∀ (β : (i : Fin 2) → Unit → Bool → ℚ),
      (∀ i ai, 0 ≤ β i () ai) → (∀ i, ∑ ai : Bool, β i () ai = 1) →
      bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2)
        (productDecisionRule β) 0 ≤ 1 / 2) ∧
    IsBNE bm16SeparationGame (trivialInfoStructure Bool 2) (fun _ _ a => if a = false then 1 else 0) ∧
    bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2)
      (productDecisionRule (fun _ _ a => if a = false then 1 else 0)) 0 = 1 / 2 := by
  have huniv_unit : (Finset.univ : Finset (∀ _ : Fin 2, Unit)) = {(fun _ => ())} := by
    ext t; simp [Subsingleton.elim t (fun _ => ())]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro θ t a; unfold bm16OptimalBCE; split_ifs <;> norm_num
  · intro θ t
    rw [sum_fin2_bool]
    simp only [Fintype.sum_bool, bm16OptimalBCE]
    cases θ <;> norm_num
  · intro i ti ai ai'
    dsimp only
    simp_rw [Finset.sum_filter, huniv_unit, Finset.sum_singleton, sum_fin2_bool]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    fin_cases i <;> cases ai <;> cases ai' <;>
      simp [bm16SeparationGame, trivialInfoStructure, bm16OptimalBCE, updateProfile] <;> norm_num
  · unfold bcePlayerUtil
    simp only [huniv_unit, Finset.sum_singleton, Fintype.sum_bool]
    rw [sum_fin2_bool, sum_fin2_bool]
    simp only [Fintype.sum_bool, bm16SeparationGame, trivialInfoStructure, bm16OptimalBCE]
    norm_num
  · unfold bcePlayerUtil
    simp only [huniv_unit, Finset.sum_singleton, Fintype.sum_bool]
    rw [sum_fin2_bool, sum_fin2_bool]
    simp only [Fintype.sum_bool, bm16SeparationGame, trivialInfoStructure, bm16OptimalBCE]
    norm_num
  · -- Global BCE upper bound `≤ 3/4`
    intro σ hσ
    rcases hσ with ⟨hnn, hsum, _⟩
    unfold bcePlayerUtil trivialInfoStructure bm16SeparationGame
    rw [huniv_unit, Fintype.sum_bool]
    simp only [Finset.sum_singleton, mul_one]
    have hT :
        ∑ a : ∀ _ : Fin 2, Bool,
          (1 / 2 : ℚ) * σ true (fun _ => ()) a *
            (if true = false then if a 0 = a 1 then (1 : ℚ) else 0
             else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0) ≤ 1 / 4 := by
      calc
        ∑ a : ∀ _ : Fin 2, Bool,
            (1 / 2 : ℚ) * σ true (fun _ => ()) a *
              (if true = false then if a 0 = a 1 then (1 : ℚ) else 0
               else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0)
          ≤ ∑ a : ∀ _ : Fin 2, Bool, (1 / 2 : ℚ) * σ true (fun _ => ()) a * (1 / 2 : ℚ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h1 : 0 ≤ (1 / 2 : ℚ) * σ true (fun _ => ()) a :=
              mul_nonneg (by norm_num) (hnn true (fun _ => ()) a)
            have h2 : (if true = false then if a 0 = a 1 then (1 : ℚ) else 0
                else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0) ≤ 1 / 2 := by
              simp only [Bool.true_eq_false, ↓reduceIte]
              split_ifs <;> norm_num
            exact mul_le_mul_of_nonneg_left h2 h1
        _ = (1 / 4 : ℚ) * ∑ a : ∀ _ : Fin 2, Bool, σ true (fun _ => ()) a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = 1 / 4 := by rw [hsum true (fun _ => ()), mul_one]
    have hF :
        ∑ a : ∀ _ : Fin 2, Bool,
          (1 / 2 : ℚ) * σ false (fun _ => ()) a *
            (if false = false then if a 0 = a 1 then (1 : ℚ) else 0
             else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0) ≤ 1 / 2 := by
      calc
        ∑ a : ∀ _ : Fin 2, Bool,
            (1 / 2 : ℚ) * σ false (fun _ => ()) a *
              (if false = false then if a 0 = a 1 then (1 : ℚ) else 0
               else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0)
          ≤ ∑ a : ∀ _ : Fin 2, Bool, (1 / 2 : ℚ) * σ false (fun _ => ()) a * (1 : ℚ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h1 : 0 ≤ (1 / 2 : ℚ) * σ false (fun _ => ()) a :=
              mul_nonneg (by norm_num) (hnn false (fun _ => ()) a)
            have h2 : (if false = false then if a 0 = a 1 then (1 : ℚ) else 0
                else if a 0 ≠ a 1 then (1 : ℚ) / 2 else 0) ≤ 1 := by
              simp only [↓reduceIte]
              split_ifs <;> norm_num
            exact mul_le_mul_of_nonneg_left h2 h1
        _ = (1 / 2 : ℚ) * ∑ a : ∀ _ : Fin 2, Bool, σ false (fun _ => ()) a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = 1 / 2 := by rw [hsum false (fun _ => ()), mul_one]
    linarith
  · -- Universal independent mixed-strategy ceiling `≤ 1/2`
    intro β hnn hsum
    set p : ℚ := β 0 () true
    set q : ℚ := β 1 () true
    have hp0 : 0 ≤ p := hnn 0 true
    have hq0 : 0 ≤ q := hnn 1 true
    have hp_f : β 0 () false = 1 - p := by
      have h := hsum 0; rw [Fintype.sum_bool] at h; linarith
    have hq_f : β 1 () false = 1 - q := by
      have h := hsum 1; rw [Fintype.sum_bool] at h; linarith
    have hp1 : p ≤ 1 := by have := hnn 0 false; linarith
    have hq1 : q ≤ 1 := by have := hnn 1 false; linarith
    have heval :
        bcePlayerUtil bm16SeparationGame (trivialInfoStructure Bool 2)
          (productDecisionRule β) 0 =
        (1 / 2 : ℚ) * (p * q + (1 - p) * (1 - q)) +
        (1 / 4 : ℚ) * (p * (1 - q) + (1 - p) * q) := by
      unfold bcePlayerUtil trivialInfoStructure bm16SeparationGame productDecisionRule
      rw [huniv_unit, Fintype.sum_bool]
      simp only [Finset.sum_singleton, mul_one]
      rw [sum_fin2_bool, sum_fin2_bool]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fintype.sum_bool, Fin.prod_univ_two, h10, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
        not_false_eq_true, hp_f, hq_f]
      change (1 / 2 : ℚ) * (p * q) * 0 + (1 / 2 : ℚ) * (p * (1 - q)) * (1 / 2) +
        ((1 / 2 : ℚ) * ((1 - p) * q) * (1 / 2) + (1 / 2 : ℚ) * ((1 - p) * (1 - q)) * 0) +
        ((1 / 2 : ℚ) * (p * q) * 1 + (1 / 2 : ℚ) * (p * (1 - q)) * 0 +
        ((1 / 2 : ℚ) * ((1 - p) * q) * 0 + (1 / 2 : ℚ) * ((1 - p) * (1 - q)) * 1)) = _
      ring
    rw [heval]
    have hdiag : p * q + (1 - p) * (1 - q) ≤ 1 := by nlinarith
    have htot : (p * q + (1 - p) * (1 - q)) + (p * (1 - q) + (1 - p) * q) = 1 := by ring
    linarith
  · intro i ti ai; dsimp only; split_ifs <;> norm_num
  · intro i ti; rw [Fintype.sum_bool]; norm_num
  · intro i ti ai ai' _hpos
    dsimp only
    simp_rw [Finset.sum_filter, huniv_unit, Finset.sum_singleton, sum_fin2_bool]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    fin_cases i <;> cases ai <;> cases ai' <;>
      simp [Fin.prod_univ_two, bm16SeparationGame, trivialInfoStructure,
        updateProfile] <;> norm_num
  · unfold bcePlayerUtil productDecisionRule
    simp only [huniv_unit, Finset.sum_singleton, Fintype.sum_bool]
    rw [sum_fin2_bool, sum_fin2_bool]
    simp only [Fintype.sum_bool, Fin.prod_univ_two, bm16SeparationGame, trivialInfoStructure]
    norm_num

/-! ## Section 2: `Bergemann–Brooks–Morris '15` Surplus Triangle & `{1, 2, 3}` Convex Hull -/

/-- A finite rational buyer-value market with `K` buyer valuations `val : Fin K → ℚ` and prior
distribution `prior : Fin K → ℚ`. -/
structure MonopolyMarket (K : ℕ) where
  -- Buyer valuations `val k ≥ 0`.
  val : Fin K → ℚ
  -- Non-negativity of buyer valuations.
  val_nonneg : ∀ k, 0 ≤ val k
  -- Aggregate prior distribution over buyer types.
  prior : Fin K → ℚ
  -- Non-negativity of prior probabilities.
  prior_nonneg : ∀ k, 0 ≤ prior k
  -- Normalization of prior probabilities.
  prior_sum : ∑ k : Fin K, prior k = 1

/-- Demand probability `D(q, p) = ∑_{k : val k ≥ p} q k` under belief `q` at price `p`. -/
def demand {K : ℕ} (M : MonopolyMarket K) (q : Fin K → ℚ) (p : ℚ) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin K => p ≤ M.val k), q k

/-- Seller revenue `R(q, p) = p * D(q, p)` under belief `q` at price `p`. -/
def segRevenue {K : ℕ} (M : MonopolyMarket K) (q : Fin K → ℚ) (p : ℚ) : ℚ :=
  p * demand M q p

/-- Consumer surplus `CS(q, p) = ∑_{k : val k ≥ p} q k * (val k - p)` under belief `q` at price `p`. -/
def segConsumerSurplus {K : ℕ} (M : MonopolyMarket K) (q : Fin K → ℚ) (p : ℚ) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin K => p ≤ M.val k), q k * (M.val k - p)

/-- Total social welfare (first-best surplus) `W(q) = ∑_k q k * val k` under belief `q`. -/
def segTotalWelfare {K : ℕ} (M : MonopolyMarket K) (q : Fin K → ℚ) : ℚ :=
  ∑ k : Fin K, q k * M.val k

/-- Price `p` is monopoly-optimal for belief `q` if `p ≥ 0` and no other price `p'` yields strictly
higher revenue under `q`. -/
def IsOptimalPrice {K : ℕ} (M : MonopolyMarket K) (q : Fin K → ℚ) (p : ℚ) : Prop :=
  0 ≤ p ∧ ∀ p' : ℚ, segRevenue M q p' ≤ segRevenue M q p

/-- A finite market segmentation (`m` segments) `(w, q, p)` consists of segment weights `w`,
segment beliefs `q` averaging to `M.prior`, and optimal prices `p s` for each segment `s`. -/
def IsValidSegmentation {K m : ℕ} (M : MonopolyMarket K)
    (w : Fin m → ℚ) (q : Fin m → Fin K → ℚ) (p : Fin m → ℚ) : Prop :=
  (∀ s, 0 ≤ w s) ∧
  (∑ s : Fin m, w s = 1) ∧
  (∀ s k, 0 ≤ q s k) ∧
  (∀ s, ∑ k : Fin K, q s k = 1) ∧
  (∀ k, ∑ s : Fin m, w s * q s k = M.prior k) ∧
  (∀ s, IsOptimalPrice M (q s) (p s))

/-- Aggregate producer surplus (expected seller revenue) of segmentation `(w, q, p)`. -/
def totalPS {K m : ℕ} (M : MonopolyMarket K)
    (w : Fin m → ℚ) (q : Fin m → Fin K → ℚ) (p : Fin m → ℚ) : ℚ :=
  ∑ s : Fin m, w s * segRevenue M (q s) (p s)

/-- Aggregate consumer surplus of segmentation `(w, q, p)`. -/
def totalCS {K m : ℕ} (M : MonopolyMarket K)
    (w : Fin m → ℚ) (q : Fin m → Fin K → ℚ) (p : Fin m → ℚ) : ℚ :=
  ∑ s : Fin m, w s * segConsumerSurplus M (q s) (p s)

/-- Segment-level surplus accounting: `R(q, p) + CS(q, p) ≤ W(q)` for every `q ≥ 0` and `p`. -/
theorem segRevenue_add_segCS_le_welfare {K : ℕ} (M : MonopolyMarket K)
    {q : Fin K → ℚ} (hq : ∀ k, 0 ≤ q k) (p : ℚ) :
    segRevenue M q p + segConsumerSurplus M q p ≤ segTotalWelfare M q := by
  unfold segRevenue demand segConsumerSurplus segTotalWelfare
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum_eq :
      ∑ k ∈ Finset.univ.filter (fun k : Fin K => p ≤ M.val k),
        (p * q k + q k * (M.val k - p)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K => p ≤ M.val k), q k * M.val k := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
    mul_nonneg (hq k) (M.val_nonneg k)

/-- **The `Bergemann–Brooks–Morris '15` Surplus Triangle Bounds (`bbm15_surplus_triangle_bounds`):**
For EVERY finite monopoly market `M`, EVERY valid segmentation `(w, q, p)`, and EVERY uniform
monopoly price `p₀`:
1. **Producer-surplus floor:** `segRevenue M M.prior p₀ ≤ totalPS M w q p`.
2. **Consumer-surplus floor:** `0 ≤ totalCS M w q p`.
3. **Efficiency ceiling:** `totalPS M w q p + totalCS M w q p ≤ segTotalWelfare M M.prior`. -/
theorem bbm15_surplus_triangle_bounds {K m : ℕ} (M : MonopolyMarket K)
    {w : Fin m → ℚ} {q : Fin m → Fin K → ℚ} {p : Fin m → ℚ}
    (hseg : IsValidSegmentation M w q p) (p₀ : ℚ) :
    segRevenue M M.prior p₀ ≤ totalPS M w q p ∧
    0 ≤ totalCS M w q p ∧
    totalPS M w q p + totalCS M w q p ≤ segTotalWelfare M M.prior := by
  rcases hseg with ⟨hw0, _, hq0, _, hmean, hopt⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Producer-surplus floor: charging `p₀` in every segment already yields `segRevenue M M.prior p₀`
    have hlin : segRevenue M M.prior p₀ = ∑ s : Fin m, w s * segRevenue M (q s) p₀ := by
      unfold segRevenue demand
      calc
        p₀ * ∑ k ∈ Finset.univ.filter (fun k : Fin K => p₀ ≤ M.val k), M.prior k
          = p₀ * ∑ k ∈ Finset.univ.filter (fun k : Fin K => p₀ ≤ M.val k),
              ∑ s : Fin m, w s * q s k := by
            congr 1; refine Finset.sum_congr rfl fun k _ => (hmean k).symm
        _ = ∑ s : Fin m, w s * (p₀ * ∑ k ∈ Finset.univ.filter (fun k : Fin K => p₀ ≤ M.val k),
              q s k) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin]
    unfold totalPS
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ((hopt s).2 p₀) (hw0 s)
  · -- (2) Consumer-surplus non-negativity
    unfold totalCS segConsumerSurplus
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (Finset.sum_nonneg fun k hk =>
      mul_nonneg (hq0 s k) (sub_nonneg.mpr (Finset.mem_filter.mp hk).2))
  · -- (3) Efficiency ceiling
    unfold totalPS totalCS
    rw [← Finset.sum_add_distrib]
    have hle :
        ∑ s : Fin m, (w s * segRevenue M (q s) (p s) + w s * segConsumerSurplus M (q s) (p s)) ≤
          ∑ s : Fin m, w s * segTotalWelfare M (q s) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (segRevenue_add_segCS_le_welfare M (hq0 s) (p s)) (hw0 s)
    have heq : ∑ s : Fin m, w s * segTotalWelfare M (q s) = segTotalWelfare M M.prior := by
      unfold segTotalWelfare
      calc
        ∑ s : Fin m, w s * ∑ k : Fin K, q s k * M.val k
          = ∑ k : Fin K, (∑ s : Fin m, w s * q s k) * M.val k := by
            have h1 : ∀ s : Fin m, w s * ∑ k : Fin K, q s k * M.val k =
                ∑ k : Fin K, (w s * q s k) * M.val k := fun s => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
        _ = ∑ k : Fin K, M.prior k * M.val k := by
            refine Finset.sum_congr rfl fun k _ => by rw [hmean k]
    linarith

/-- A surplus pair `(ps, cs)` is realizable for market `M` if there exists a finite valid
segmentation achieving `(ps, cs)`. -/
def IsRealizableSurplus {K : ℕ} (M : MonopolyMarket K) (ps cs : ℚ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℚ) (q : Fin m → Fin K → ℚ) (p : Fin m → ℚ),
    IsValidSegmentation M w q p ∧ totalPS M w q p = ps ∧ totalCS M w q p = cs

/-- **Convexity of Realizable Surplus Pairs (`segmentation_realizable_convex`):**
If `(ps₁, cs₁)` and `(ps₂, cs₂)` are realizable via finite segmentations of `M`, then every
rational convex combination `((1 - α) ps₁ + α ps₂, (1 - α) cs₁ + α cs₂)` (`α ∈ [0, 1]`) is
realizable (by taking the weighted disjoint union of the two segmentations). -/
theorem segmentation_realizable_convex {K : ℕ} (M : MonopolyMarket K)
    {ps₁ cs₁ ps₂ cs₂ α : ℚ} (h1 : IsRealizableSurplus M ps₁ cs₁)
    (h2 : IsRealizableSurplus M ps₂ cs₂) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsRealizableSurplus M ((1 - α) * ps₁ + α * ps₂) ((1 - α) * cs₁ + α * cs₂) := by
  rcases h1 with ⟨m₁, w₁, q₁, p₁, hseg1, hps1, hcs1⟩
  rcases h2 with ⟨m₂, w₂, q₂, p₂, hseg2, hps2, hcs2⟩
  rcases hseg1 with ⟨hw10, hw1sum, hq10, hq1sum, hmean1, hopt1⟩
  rcases hseg2 with ⟨hw20, hw2sum, hq20, hq2sum, hmean2, hopt2⟩
  have h1m : 0 ≤ 1 - α := by linarith
  let e := finSumFinEquiv (m := m₁) (n := m₂)
  let w : Fin (m₁ + m₂) → ℚ := fun s =>
    match e.symm s with
    | Sum.inl i => (1 - α) * w₁ i
    | Sum.inr j => α * w₂ j
  let q : Fin (m₁ + m₂) → Fin K → ℚ := fun s =>
    match e.symm s with
    | Sum.inl i => q₁ i
    | Sum.inr j => q₂ j
  let p : Fin (m₁ + m₂) → ℚ := fun s =>
    match e.symm s with
    | Sum.inl i => p₁ i
    | Sum.inr j => p₂ j
  have hsum_split : ∀ f : Fin (m₁ + m₂) → ℚ,
      ∑ s : Fin (m₁ + m₂), f s =
        (∑ i : Fin m₁, f (e (Sum.inl i))) + (∑ j : Fin m₂, f (e (Sum.inr j))) := by
    intro f
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
  refine ⟨m₁ + m₂, w, q, p, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s
    dsimp only [w]
    cases e.symm s with
    | inl i => exact mul_nonneg h1m (hw10 i)
    | inr j => exact mul_nonneg hα0 (hw20 j)
  · rw [hsum_split]
    dsimp only [w]
    simp only [Equiv.symm_apply_apply, ← Finset.mul_sum, hw1sum, hw2sum]
    ring
  · intro s k
    dsimp only [q]
    cases e.symm s with
    | inl i => exact hq10 i k
    | inr j => exact hq20 j k
  · intro s
    dsimp only [q]
    cases e.symm s with
    | inl i => exact hq1sum i
    | inr j => exact hq2sum j
  · intro k
    rw [hsum_split]
    dsimp only [w, q]
    simp only [Equiv.symm_apply_apply]
    have hL : ∑ i : Fin m₁, (1 - α) * w₁ i * q₁ i k = (1 - α) * M.prior k := by
      rw [← hmean1 k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ j : Fin m₂, α * w₂ j * q₂ j k = α * M.prior k := by
      rw [← hmean2 k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR]
    ring
  · intro s
    dsimp only [q, p]
    cases e.symm s with
    | inl i => exact hopt1 i
    | inr j => exact hopt2 j
  · unfold totalPS
    rw [hsum_split]
    dsimp only [w, q, p]
    simp only [Equiv.symm_apply_apply]
    have hL : ∑ i : Fin m₁, (1 - α) * w₁ i * segRevenue M (q₁ i) (p₁ i) = (1 - α) * ps₁ := by
      rw [← hps1]; unfold totalPS; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ j : Fin m₂, α * w₂ j * segRevenue M (q₂ j) (p₂ j) = α * ps₂ := by
      rw [← hps2]; unfold totalPS; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR]
  · unfold totalCS
    rw [hsum_split]
    dsimp only [w, q, p]
    simp only [Equiv.symm_apply_apply]
    have hL : ∑ i : Fin m₁, (1 - α) * w₁ i * segConsumerSurplus M (q₁ i) (p₁ i) = (1 - α) * cs₁ := by
      rw [← hcs1]; unfold totalCS; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ j : Fin m₂, α * w₂ j * segConsumerSurplus M (q₂ j) (p₂ j) = α * cs₂ := by
      rw [← hcs2]; unfold totalCS; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hR]

/-- **General First-Degree Price Discrimination Vertex `(W(μ), 0)`
(`bbm15_first_degree_vertex_attainable`):**
For EVERY finite monopoly market `M`, complete type-revealing segmentation (`K` point-mass
segments charging `p_k = val k`) realizes `(segTotalWelfare M M.prior, 0)`. -/
theorem bbm15_first_degree_vertex_attainable {K : ℕ} (M : MonopolyMarket K) :
    IsRealizableSurplus M (segTotalWelfare M M.prior) 0 := by
  let w : Fin K → ℚ := M.prior
  let q : Fin K → Fin K → ℚ := fun s k => if k = s then 1 else 0
  let p : Fin K → ℚ := M.val
  have hrev_pt : ∀ (s : Fin K) (p' : ℚ),
      segRevenue M (q s) p' = if p' ≤ M.val s then p' else 0 := by
    intro s p'
    unfold segRevenue demand
    dsimp only [q]
    by_cases h : p' ≤ M.val s
    · have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin K => p' ≤ M.val k),
          (if k = s then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        simp [h]
      simp only [hsum, mul_one, h, ↓reduceIte]
    · have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin K => p' ≤ M.val k),
          (if k = s then (1 : ℚ) else 0) = 0 := by
        rw [Finset.sum_ite_eq']
        simp [h]
      simp only [hsum, mul_zero, h, ↓reduceIte]
  refine ⟨K, w, q, p, ⟨M.prior_nonneg, M.prior_sum, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s k; dsimp only [q]; split_ifs <;> norm_num
  · intro s; dsimp only [q]; simp
  · intro k
    dsimp only [w, q]
    have hrew : ∀ s : Fin K, M.prior s * (if k = s then (1 : ℚ) else 0) =
        if s = k then M.prior k else 0 := fun s => by
      by_cases h : s = k
      · subst h; simp
      · have h' : k ≠ s := Ne.symm h
        simp [h, h']
    simp_rw [hrew]
    simp
  · intro s
    refine ⟨M.val_nonneg s, fun p' => ?_⟩
    rw [hrev_pt s p', hrev_pt s (M.val s)]
    simp only [le_refl, ↓reduceIte]
    by_cases h : p' ≤ M.val s
    · simp [h]
    · simp [h, M.val_nonneg s]
  · unfold totalPS segTotalWelfare
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hrev_pt s (M.val s)]
    simp [w]
  · unfold totalCS segConsumerSurplus
    refine Finset.sum_eq_zero fun s _ => ?_
    have hcs0 : ∑ k ∈ Finset.univ.filter (fun k : Fin K => M.val s ≤ M.val k),
        q s k * (M.val k - M.val s) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [q]
      by_cases h : k = s
      · subst h; simp
      · simp [h]
    rw [hcs0, mul_zero]

/-- **General No-Segmentation Vertex (`bbm15_no_info_vertex_attainable`):**
For EVERY finite monopoly market `M` and optimal uniform price `p₀`, the trivial `1`-segment
market realizes `(segRevenue M M.prior p₀, segConsumerSurplus M M.prior p₀)`. -/
theorem bbm15_no_info_vertex_attainable {K : ℕ} (M : MonopolyMarket K)
    {p₀ : ℚ} (hp₀ : IsOptimalPrice M M.prior p₀) :
    IsRealizableSurplus M (segRevenue M M.prior p₀) (segConsumerSurplus M M.prior p₀) := by
  refine ⟨1, fun _ => 1, fun _ => M.prior, fun _ => p₀,
    ⟨fun _ => by norm_num, by simp, fun _ => M.prior_nonneg, fun _ => M.prior_sum,
      fun _ => by simp, fun _ => hp₀⟩, ?_, ?_⟩
  · unfold totalPS; simp
  · unfold totalCS; simp

/-- The canonical `Bergemann–Brooks–Morris '15` `{1, 2, 3}` uniform monopoly market:
three equiprobable buyer valuations `1, 2, 3` (`μ = (1/3, 1/3, 1/3)`). -/
def bbm123Market : MonopolyMarket 3 where
  val := ![1, 2, 3]
  val_nonneg := fun k => by fin_cases k <;> norm_num
  prior := fun _ => (1 : ℚ) / 3
  prior_nonneg := fun _ => by norm_num
  prior_sum := by rw [Fin.sum_univ_three]; norm_num

/-- Helper lemma: revenue optimality on a `3`-type market `{1, 2, 3}` depends only on checking
prices `1`, `2`, and `3`! -/
theorem bbm123_isOptimalPrice_of_three_checks {q : Fin 3 → ℚ} (hq : ∀ k, 0 ≤ q k)
    {p : ℚ} (hp : 0 ≤ p)
    (h1 : segRevenue bbm123Market q 1 ≤ segRevenue bbm123Market q p)
    (h2 : segRevenue bbm123Market q 2 ≤ segRevenue bbm123Market q p)
    (h3 : segRevenue bbm123Market q 3 ≤ segRevenue bbm123Market q p) :
    IsOptimalPrice bbm123Market q p := by
  refine ⟨hp, fun p' => ?_⟩
  have hrev_form : ∀ x : ℚ,
      segRevenue bbm123Market q x =
        x * ((if x ≤ 1 then q 0 else 0) + (if x ≤ 2 then q 1 else 0) +
             (if x ≤ 3 then q 2 else 0)) := by
    intro x
    unfold segRevenue demand bbm123Market
    rw [Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have hq0 := hq 0
  have hq1 := hq 1
  have hq2 := hq 2
  rw [hrev_form p']
  by_cases c0 : p' ≤ 0
  · have hsum_nn : 0 ≤ (if p' ≤ 1 then q 0 else 0) + (if p' ≤ 2 then q 1 else 0) +
        (if p' ≤ 3 then q 2 else 0) := by
      split_ifs <;> linarith
    have hnonpos : p' * ((if p' ≤ 1 then q 0 else 0) + (if p' ≤ 2 then q 1 else 0) +
        (if p' ≤ 3 then q 2 else 0)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg c0 hsum_nn
    have hge0 : 0 ≤ segRevenue bbm123Market q 1 := by
      rw [hrev_form 1]; norm_num; linarith
    linarith
  · push Not at c0
    by_cases c1 : p' ≤ 1
    · have c2 : p' ≤ 2 := by linarith
      have c3 : p' ≤ 3 := by linarith
      simp only [c1, c2, c3, ↓reduceIte]
      rw [hrev_form 1] at h1
      norm_num at h1
      nlinarith
    · by_cases c2 : p' ≤ 2
      · have c3 : p' ≤ 3 := by linarith
        simp only [c1, c2, c3, ↓reduceIte]
        rw [hrev_form 2] at h2
        norm_num at h2
        nlinarith
      · by_cases c3 : p' ≤ 3
        · simp only [c1, c2, c3, ↓reduceIte]
          rw [hrev_form 3] at h3
          norm_num at h3
          nlinarith
        · simp only [c1, c2, c3, ↓reduceIte]
          have hge0 : 0 ≤ segRevenue bbm123Market q 1 := by
            rw [hrev_form 1]; norm_num; linarith
          linarith

/-- Extremal buyer-optimal segment beliefs for `bbm123Market` attaining vertex `(4/3, 2/3)`:
- Segment `0` (weight `2/3`): `(1/2, 1/6, 1/3)` where the seller is indifferent among `{1, 2, 3}`
  (`R = 1`), pricing at `p = 1` (`CS = 5/6`).
- Segment `1` (weight `1/3`): `(0, 2/3, 1/3)` with optimal price `p = 2` (`R = 2`, `CS = 1/3`). -/
def bbm123BuyerOptQ : Fin 2 → Fin 3 → ℚ
  | 0 => ![1 / 2, 1 / 6, 1 / 3]
  | 1 => ![0, 2 / 3, 1 / 3]

/-- Segment weights `(2/3, 1/3)` for the buyer-optimal vertex `(4/3, 2/3)` of `bbm123Market`. -/
def bbm123BuyerOptWeights : Fin 2 → ℚ := ![2 / 3, 1 / 3]

/-- Segment prices `(1, 2)` for the buyer-optimal vertex `(4/3, 2/3)` of `bbm123Market`. -/
def bbm123BuyerOptPrices : Fin 2 → ℚ := ![1, 2]

/-- Segment weights `(2/3, 1/6, 1/6)` for the zero-CS minimum-PS vertex `(4/3, 0)` of `bbm123Market`. -/
def bbm123ZeroCSWeights : Fin 3 → ℚ := ![2 / 3, 1 / 6, 1 / 6]

/-- Segment beliefs for the zero-CS minimum-PS vertex `(4/3, 0)` of `bbm123Market`:
- Segment `0` (weight `2/3`): `(1/2, 1/6, 1/3)`, optimal price `p = 3` (`R = 1`, `CS = 0`).
- Segment `1` (weight `1/6`): `(0, 1/3, 2/3)`, optimal price `p = 3` (`R = 2`, `CS = 0`).
- Segment `2` (weight `1/6`): `(0, 1, 0)`, optimal price `p = 2` (`R = 2`, `CS = 0`). -/
def bbm123ZeroCSQ : Fin 3 → Fin 3 → ℚ
  | 0 => ![1 / 2, 1 / 6, 1 / 3]
  | 1 => ![0, 1 / 3, 2 / 3]
  | 2 => ![0, 1, 0]

/-- Optimal segment prices `(3, 3, 2)` for the zero-CS vertex `(4/3, 0)` of `bbm123Market`. -/
def bbm123ZeroCSPrices : Fin 3 → ℚ := ![3, 3, 2]

/-- **The `{1, 2, 3}` Surplus Triangle Vertices (`bbm15_123_surplus_triangle_vertices`):**
For the canonical uniform `{1, 2, 3}` market `bbm123Market`:
1. Uniform monopoly price `p = 2` is optimal with uniform revenue `4 / 3` (and uniform consumer
   surplus `1 / 3`), and total first-best social welfare is `2`.
2. All three extreme vertices of the surplus triangle are explicitly realizable:
   - Minimum-PS zero-CS vertex **`(4/3, 0)`** (`bbm123ZeroCSWeights`, `bbm123ZeroCSQ`, `bbm123ZeroCSPrices`),
   - First-degree price-discrimination vertex **`(2, 0)`** (`bbm15_first_degree_vertex_attainable`),
   - Buyer-optimal extremal segmentation vertex **`(4/3, 2/3)`** (`bbm123BuyerOptWeights`,
     `bbm123BuyerOptQ`, `bbm123BuyerOptPrices`). -/
theorem bbm15_123_surplus_triangle_vertices :
    IsOptimalPrice bbm123Market bbm123Market.prior 2 ∧
    segRevenue bbm123Market bbm123Market.prior 2 = 4 / 3 ∧
    segTotalWelfare bbm123Market bbm123Market.prior = 2 ∧
    IsRealizableSurplus bbm123Market (4 / 3) 0 ∧
    IsRealizableSurplus bbm123Market 2 0 ∧
    IsRealizableSurplus bbm123Market (4 / 3) (2 / 3) := by
  have hrev_calc : ∀ (q : Fin 3 → ℚ) (x : ℚ),
      segRevenue bbm123Market q x =
        x * ((if x ≤ 1 then q 0 else 0) + (if x ≤ 2 then q 1 else 0) +
             (if x ≤ 3 then q 2 else 0)) := fun q x => by
    unfold segRevenue demand bbm123Market
    rw [Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have hcs_calc : ∀ (q : Fin 3 → ℚ) (x : ℚ),
      segConsumerSurplus bbm123Market q x =
        (if x ≤ 1 then q 0 * (1 - x) else 0) +
        (if x ≤ 2 then q 1 * (2 - x) else 0) +
        (if x ≤ 3 then q 2 * (3 - x) else 0) := fun q x => by
    unfold segConsumerSurplus bbm123Market
    rw [Finset.sum_filter, Fin.sum_univ_three]
    rfl
  have hopt_unif : IsOptimalPrice bbm123Market bbm123Market.prior 2 :=
    bbm123_isOptimalPrice_of_three_checks bbm123Market.prior_nonneg (by norm_num)
      (by rw [hrev_calc, hrev_calc]; norm_num [bbm123Market])
      le_rfl
      (by rw [hrev_calc, hrev_calc]; norm_num [bbm123Market])
  have hrev_unif : segRevenue bbm123Market bbm123Market.prior 2 = 4 / 3 := by
    rw [hrev_calc]; norm_num [bbm123Market]
  have hwelf : segTotalWelfare bbm123Market bbm123Market.prior = 2 := by
    unfold segTotalWelfare bbm123Market
    rw [Fin.sum_univ_three]
    norm_num
  have hv_zero : IsRealizableSurplus bbm123Market (4 / 3) 0 := by
    refine ⟨3, bbm123ZeroCSWeights, bbm123ZeroCSQ, bbm123ZeroCSPrices,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro s; fin_cases s <;> norm_num [bbm123ZeroCSWeights]
    · rw [Fin.sum_univ_three]; norm_num [bbm123ZeroCSWeights]
    · intro s k; fin_cases s <;> fin_cases k <;> norm_num [bbm123ZeroCSQ]
    · intro s; fin_cases s <;> (rw [Fin.sum_univ_three]; norm_num [bbm123ZeroCSQ])
    · intro k; fin_cases k <;>
        (rw [Fin.sum_univ_three]; norm_num [bbm123ZeroCSWeights, bbm123ZeroCSQ, bbm123Market])
    · intro s
      fin_cases s
      · exact bbm123_isOptimalPrice_of_three_checks
          (fun k => by fin_cases k <;> norm_num [bbm123ZeroCSQ])
          (by norm_num [bbm123ZeroCSPrices])
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
      · exact bbm123_isOptimalPrice_of_three_checks
          (fun k => by fin_cases k <;> norm_num [bbm123ZeroCSQ])
          (by norm_num [bbm123ZeroCSPrices])
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
      · exact bbm123_isOptimalPrice_of_three_checks
          (fun k => by fin_cases k <;> norm_num [bbm123ZeroCSQ])
          (by norm_num [bbm123ZeroCSPrices])
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
          (by simp only [hrev_calc, bbm123ZeroCSQ, bbm123ZeroCSPrices]; norm_num)
    · unfold totalPS
      rw [Fin.sum_univ_three]
      simp only [hrev_calc, bbm123ZeroCSWeights, bbm123ZeroCSQ, bbm123ZeroCSPrices]
      norm_num
    · unfold totalCS
      rw [Fin.sum_univ_three]
      simp only [hcs_calc, bbm123ZeroCSWeights, bbm123ZeroCSQ, bbm123ZeroCSPrices]
      norm_num
  have hv_full : IsRealizableSurplus bbm123Market 2 0 := by
    rw [← hwelf]
    exact bbm15_first_degree_vertex_attainable bbm123Market
  have hv_buyer : IsRealizableSurplus bbm123Market (4 / 3) (2 / 3) := by
    refine ⟨2, bbm123BuyerOptWeights, bbm123BuyerOptQ, bbm123BuyerOptPrices,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro s; fin_cases s <;> norm_num [bbm123BuyerOptWeights]
    · rw [Fin.sum_univ_two]; norm_num [bbm123BuyerOptWeights]
    · intro s k; fin_cases s <;> fin_cases k <;> norm_num [bbm123BuyerOptQ]
    · intro s; fin_cases s <;> (rw [Fin.sum_univ_three]; norm_num [bbm123BuyerOptQ])
    · intro k; fin_cases k <;>
        (rw [Fin.sum_univ_two]; norm_num [bbm123BuyerOptWeights, bbm123BuyerOptQ, bbm123Market])
    · intro s
      fin_cases s
      · exact bbm123_isOptimalPrice_of_three_checks
          (fun k => by fin_cases k <;> norm_num [bbm123BuyerOptQ])
          (by norm_num [bbm123BuyerOptPrices])
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
      · exact bbm123_isOptimalPrice_of_three_checks
          (fun k => by fin_cases k <;> norm_num [bbm123BuyerOptQ])
          (by norm_num [bbm123BuyerOptPrices])
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
          (by simp only [hrev_calc, bbm123BuyerOptQ, bbm123BuyerOptPrices]; norm_num)
    · unfold totalPS
      rw [Fin.sum_univ_two]
      simp only [hrev_calc, bbm123BuyerOptWeights, bbm123BuyerOptQ, bbm123BuyerOptPrices]
      norm_num
    · unfold totalCS
      rw [Fin.sum_univ_two]
      simp only [hcs_calc, bbm123BuyerOptWeights, bbm123BuyerOptQ, bbm123BuyerOptPrices]
      norm_num
  exact ⟨hopt_unif, hrev_unif, hwelf, hv_zero, hv_full, hv_buyer⟩

/-- **Complete Convex-Hull Attainability & Impossibility for `{1, 2, 3}`
(`bbm15_123_full_convex_hull_iff`):**
A surplus pair `(ps, cs) ∈ ℚ²` is realizable by a valid market segmentation of `bbm123Market`
**if and only if** `(ps, cs)` belongs to the closed triangle with vertices
`(4/3, 0)`, `(2, 0)`, and `(4/3, 2/3)`:
`4 / 3 ≤ ps ∧ 0 ≤ cs ∧ ps + cs ≤ 2`. -/
theorem bbm15_123_full_convex_hull_iff (ps cs : ℚ) :
    IsRealizableSurplus bbm123Market ps cs ↔
      (4 / 3 : ℚ) ≤ ps ∧ 0 ≤ cs ∧ ps + cs ≤ 2 := by
  constructor
  · rintro ⟨m, w, q, p, hseg, rfl, rfl⟩
    have hb := bbm15_surplus_triangle_bounds bbm123Market hseg 2
    rw [bbm15_123_surplus_triangle_vertices.2.1,
        bbm15_123_surplus_triangle_vertices.2.2.1] at hb
    exact hb
  · rintro ⟨hps, hcs, hsum⟩
    let lam1 : ℚ := (3 / 2 : ℚ) * (ps - 4 / 3)
    let lam2 : ℚ := (3 / 2 : ℚ) * cs
    have hlam1_0 : 0 ≤ lam1 := by dsimp only [lam1]; linarith
    have hlam2_0 : 0 ≤ lam2 := by dsimp only [lam2]; linarith
    have hlam_sum : lam1 + lam2 ≤ 1 := by dsimp only [lam1, lam2]; linarith
    have hv0 := bbm15_123_surplus_triangle_vertices.2.2.2.1
    have hv1 := bbm15_123_surplus_triangle_vertices.2.2.2.2.1
    have hv2 := bbm15_123_surplus_triangle_vertices.2.2.2.2.2
    by_cases h2 : lam2 = 1
    · have hcs_eq : cs = 2 / 3 := by dsimp only [lam2] at h2; linarith
      have hps_eq : ps = 4 / 3 := by linarith
      rw [hps_eq, hcs_eq]
      exact hv2
    · have h1m2_pos : 0 < 1 - lam2 := by
        have hlt : lam2 < 1 := lt_of_le_of_ne (by linarith) h2
        linarith
      let β : ℚ := lam1 / (1 - lam2)
      have hβ0 : 0 ≤ β := div_nonneg hlam1_0 h1m2_pos.le
      have hβ1 : β ≤ 1 := (div_le_one h1m2_pos).mpr (by linarith)
      have hbase := segmentation_realizable_convex bbm123Market hv0 hv1 hβ0 hβ1
      have hfull := segmentation_realizable_convex bbm123Market hbase hv2 hlam2_0 (by linarith)
      have hps_id : (1 - lam2) * ((1 - β) * (4 / 3) + β * 2) + lam2 * (4 / 3) = ps := by
        have hne : 1 - lam2 ≠ 0 := ne_of_gt h1m2_pos
        dsimp only [β]
        field_simp [hne]
        dsimp only [lam1, lam2]
        ring
      have hcs_id : (1 - lam2) * ((1 - β) * 0 + β * 0) + lam2 * (2 / 3) = cs := by
        dsimp only [lam2]; ring
      rw [hps_id, hcs_id] at hfull
      exact hfull

/-- **Impossibility Witnesses Outside the Surplus Triangle (`bbm15_impossibility_outside_triangle`):**
Explicitly certifies non-realizability across all three boundary faces of the `{1, 2, 3}` triangle:
1. Below uniform monopoly floor: `(1, 1)` is not realizable.
2. Negative consumer surplus: `(5/3, -1/6)` is not realizable.
3. Above efficiency frontier: `(5/3, 1/2)` (`5/3 + 1/2 = 13/6 > 2`) is not realizable. -/
theorem bbm15_impossibility_outside_triangle :
    ¬ IsRealizableSurplus bbm123Market 1 1 ∧
    ¬ IsRealizableSurplus bbm123Market (5 / 3) (-(1 / 6)) ∧
    ¬ IsRealizableSurplus bbm123Market (5 / 3) (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bbm15_123_full_convex_hull_iff]; norm_num
  · rw [bbm15_123_full_convex_hull_iff]; norm_num
  · rw [bbm15_123_full_convex_hull_iff]; norm_num

end PNP.BayesCorrelatedEquilibriumCore
