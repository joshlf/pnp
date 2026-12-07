/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore
import PNP.KWWCappedSurrogateAndDutchSearchCore
import PNP.SinglaPriceOfInformationFrugalCore

/-!
# Markovian Price of Information (`GJSS '19`) & Online Pandora-Bandits Regret (`EHLM '19`)

This module formalizes two foundational extensions of the Price-of-Information (`PoI`) paradigm:

1. **Undiscounted Terminating Multi-Stage Markovian `PoI` (`GJSS '19`):**
   **Anupam Gupta, Haotian Jiang, Ziv Scully, and Sahil Singla**
   (*Integer Programming and Combinatorial Optimization*, IPCO 2019,
   *Lecture Notes in Computer Science*, `doi:10.1007/978-3-030-17953-3_18`), *"The Markovian Price
   of Information"*.
2. **Online Pandora-Bandits Regret Decomposition (`EHLM '19`):**
   **Hossein Esfandiari, MohammadTaghi HajiAghayi, Brendan Lucier, and Michael Mitzenmacher**
   (*Proceedings of the AAAI Conference on Artificial Intelligence*, AAAI 2019,
   `doi:10.1609/aaai.v33i01.33011885`), *"Online Pandora’s Boxes and Bandits"*.

## Related Formalizations & Scope Distinction

- Single-arm discounted infinite-horizon Markov Gittins indices are formalized in
  https://github.com/facebookresearch/atlas-lean
  (`CSLibExt/Algorithms/Lean/MDP/GittinsIndex.lean`, commit `8f0192d6`). That setting treats a
  single discounted infinite-horizon MDP arm (`0 < β < 1`), which is strictly distinct from
  **undiscounted terminating multi-stage combinatorial Markovian `PoI`** (`GJSS '19`), where
  `n` independent acyclic terminating Markov arms incur stage costs `c_i(s)` toward terminal
  absorbing rewards and are coordinated across a combinatorial feasibility family `ℱ` (matroids,
  `k`-systems, and general `α`-frugal algorithms).

## Main Components

1. **Terminating Markov Arms, Undiscounted Gittins Grades, & Multi-Arm Amortization (`Section 1`):**
   - Defines acyclic ranked terminating Markov chains `MarkovArm S`, recursive surplus potential
     `MarkovArm.armVal`, and forced-advance surplus `MarkovArm.advSurplus`.
   - Proves continuity, antitonicity, and IVT existence of undiscounted Gittins / grade-of-service
     indices (`exists_markovGrade`).
   - Proves the exact single-step potential martingale identity (`gjss19_potential_step_martingale`),
     the multi-arm adaptive Markov amortization theorem (`gjss19_markov_amortization_eq`), the
     Markovian free-information upper bound (`gjss19_markov_free_info_ub`), and the multi-stage
     frugal `PoI ≤ α` reduction (`gjss19_markov_frugal_poi`), yielding `PoI = 1` on every matroid
     (`gjss19_markov_matroid_poi_eq_one`) and `PoI ≤ k` on every `k`-system.
   - Verifies an exact rational 2-stage Markov arm witness (`gjss19_two_stage_witness`:
     `grade(0) = 6`, `grade(1) = 10`, `armVal(1, 6) = 2`, `expectUtil = 3 / 2 = freeInfo`,
     strict loss `-1` upon abandoning exposed state `1`).
2. **Online Pandora-Bandits UCB Regret Decomposition (`Section 2`):**
   - Proves the per-round optimistic UCB regret theorem (`ehlm19_optimistic_per_round_regret`) for
     general `α`-frugal policies and `α = 1` matroid/single-box search: unprobed arms contribute
     zero regret, and probed arms contribute at most `Pr[i ∈ I] · (c_i - surplus_i(σ̂_i))`.
   - Proves clean-event UCB surplus-error calibration (`ehlm19_ucb_calibration_gap`: `≤ 2ε`),
     the harmonic square-root bound `∑_{k < N} 1 / √(k + 1) ≤ 2 √N` (`sum_inv_sqrt_le_two_sqrt`),
     Cauchy–Schwarz over arms (`sum_sqrt_le_sqrt_mul_sum`), and the full `T`-round cumulative
     regret bound `≤ 4 B_rad √(n · ∑ N_i) + M_max ∑ δ_t` (`ehlm19_cumulative_bandit_regret_bound`).
   - Verifies an exact rational witness (`ehlm19_optimistic_vs_underestimate_witness`) demonstrating
     tightness of the optimistic per-round bound (`3 / 4 = 1 · (1/2) + (1/2) · (1/2)`) vs. linear
     regret from under-estimating a superior box.
-/

set_option autoImplicit false

namespace PNP.MarkovianAndOnlinePandoraPoITheorem

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore (FinMatroid)
open PNP.KWWCappedSurrogateAndDutchSearchCore
  (ProbDist prodDist PandoraBox bernoulliBox SearchPolicy
   kww_general_cap_amortization kww_free_info_surrogate_upper_bound
   maxFeasibleSum sum_le_maxFeasibleSum maxFeasibleSum_le maxFeasibleSum_mono
   freeInfoSurrogateOpt AtMostOne atMostOne_empty atMostOne_singleton
   dutchSearchPolicy dutchSearchPolicy_valid dutchSearchPolicy_nonExposed
   dutchSearchPolicy_surrogate_eq_max kwwWitnessBoxes kwwWitnessSigma kwwWitness_isReservation
   kww_two_box_dutch_vs_exposed_witness argmaxFin argmaxFin_mem argmaxFin_ge)
open PNP.SinglaPriceOfInformationFrugalCore
  (argmaxFin_le_of_eq argmaxFin_eq_of_le_and_eq FrugalAlg card_compl_insert_lt
   frugalPandoraPolicy frugalPandoraPolicy_valid frugalPandoraPolicy_nonExposed
   frugalPandoraPolicy_accepted_eq_run IsKSystem greedyFrugalAlg greedyFrugalAlg_ksystem_approx
   finMatroid_isDownClosed finMatroid_isOneSystem)

/-! ## Section 1: `GJSS '19` Undiscounted Terminating Multi-Stage Markovian `PoI` -/

section GJSSMarkovianPoI

/-- An acyclic finite-state terminating Markov arm (`GJSS '19`):
states with `rank s = 0` are terminal absorbing states with reward `termVal s`; non-terminal
states (`0 < rank s`) pay nonnegative advancement cost `stepCost s` and transition according to
`trans s` strictly to states of smaller rank. -/
structure MarkovArm (S : Type*) [Fintype S] [DecidableEq S] where
  -- Acyclic topological rank (`rank s = 0` iff `s` is terminal).
  rank : S → ℕ
  -- Initial state of the Markov arm.
  start : S
  -- Transition probability distribution from each state.
  trans : S → ProbDist S
  -- Nonnegative cost paid to advance one step from state `s`.
  stepCost : S → ℝ
  -- Proof that every step cost is nonnegative.
  stepCost_nonneg : ∀ s, 0 ≤ stepCost s
  -- Terminal reward realized at absorbing states (`rank s = 0`).
  termVal : S → ℝ
  -- Every positive-probability transition from a non-terminal state strictly decreases `rank`.
  trans_decreases : ∀ s s', 0 < rank s → 0 < (trans s).pmf s' → rank s' < rank s

/-- Optimal single-arm surplus-above-`τ` value function `armVal A s τ` for an undiscounted
terminating Markov arm, computed by well-founded recursion on `A.rank s`. -/
noncomputable def MarkovArm.armVal {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) (τ : ℝ) : ℝ :=
  if 0 < A.rank s then
    let nextSet := Finset.univ.filter fun u : S => A.rank u < A.rank s
    max 0 ((∑ u ∈ nextSet.attach,
      have _ : A.rank u.1 < A.rank s := (Finset.mem_filter.mp u.2).2
      (A.trans s).pmf u.1 * A.armVal u.1 τ) - A.stepCost s)
  else
    max (A.termVal s - τ) 0
termination_by A.rank s

/-- Forced-advance surplus `advSurplus A s τ = 𝔼_{s' ~ trans s}[armVal A s' τ] - stepCost s`. -/
noncomputable def MarkovArm.advSurplus {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) (τ : ℝ) : ℝ :=
  (A.trans s).expect (fun s' => A.armVal s' τ) - A.stepCost s

/-- Terminal-state equation for `armVal`. -/
theorem MarkovArm.armVal_term {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {s : S} (ht : A.rank s = 0) (τ : ℝ) :
    A.armVal s τ = max (A.termVal s - τ) 0 := by
  rw [MarkovArm.armVal.eq_def]
  have hnot : ¬ 0 < A.rank s := by omega
  simp only [hnot, ↓reduceIte]

/-- Non-terminal Bellman equation `armVal A s τ = max 0 (advSurplus A s τ)`. -/
theorem MarkovArm.armVal_nonterm {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {s : S} (hnt : 0 < A.rank s) (τ : ℝ) :
    A.armVal s τ = max 0 (A.advSurplus s τ) := by
  rw [MarkovArm.armVal.eq_def]
  simp only [hnt, ↓reduceIte]
  congr 1
  unfold MarkovArm.advSurplus ProbDist.expect
  congr 1
  set nextSet := Finset.univ.filter fun u : S => A.rank u < A.rank s
  have hsum_eq : (∑ u ∈ nextSet.attach, (A.trans s).pmf u.1 * A.armVal u.1 τ) =
      ∑ u ∈ nextSet, (A.trans s).pmf u * A.armVal u τ :=
    Finset.sum_attach nextSet (fun u => (A.trans s).pmf u * A.armVal u τ)
  rw [hsum_eq]
  refine Finset.sum_subset (Finset.subset_univ nextSet) fun u _ hu => ?_
  have hge : ¬ A.rank u < A.rank s := fun hlt => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
  have hpmf0 : (A.trans s).pmf u = 0 := by
    have hnn := (A.trans s).nonneg u
    by_contra hne
    have hpos : 0 < (A.trans s).pmf u := lt_of_le_of_ne hnn (Ne.symm hne)
    exact hge (A.trans_decreases s u hnt hpos)
  rw [hpmf0, zero_mul]

/-- `armVal A s τ` is always nonnegative. -/
theorem MarkovArm.armVal_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) (τ : ℝ) : 0 ≤ A.armVal s τ := by
  by_cases h : 0 < A.rank s
  · rw [A.armVal_nonterm h]; exact le_max_left _ _
  · rw [A.armVal_term (by omega)]; exact le_max_right _ _

/-- `armVal A s τ` is antitone (nonincreasing) in `τ`. -/
theorem MarkovArm.armVal_antitone {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) : ∀ s : S, Antitone (A.armVal s) := by
  intro s
  induction hr : A.rank s using Nat.strong_induction_on generalizing s with
  | h r ih =>
      intro τ₁ τ₂ hle
      by_cases h : 0 < A.rank s
      · rw [A.armVal_nonterm h, A.armVal_nonterm h]
        refine max_le_max_left 0 (sub_le_sub_right ?_ _)
        unfold ProbDist.expect
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hpos : 0 < (A.trans s).pmf u
        · exact mul_le_mul_of_nonneg_left
            (ih (A.rank u) (hr ▸ A.trans_decreases s u h hpos) u rfl hle)
            ((A.trans s).nonneg u)
        · have hz : (A.trans s).pmf u = 0 := le_antisymm (le_of_not_gt hpos) ((A.trans s).nonneg u)
          rw [hz, zero_mul, zero_mul]
      · rw [A.armVal_term (by omega), A.armVal_term (by omega)]
        exact max_le_max_right 0 (by linarith)

/-- `advSurplus A s τ` is antitone in `τ`. -/
theorem MarkovArm.advSurplus_antitone {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) : Antitone (A.advSurplus s) := fun _ _ hle =>
  sub_le_sub_right ((A.trans s).expect_mono fun u => A.armVal_antitone u hle) _

/-- `armVal A s τ` is continuous in `τ`. -/
theorem MarkovArm.armVal_continuous {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) : ∀ s : S, Continuous (A.armVal s) := by
  intro s
  induction hr : A.rank s using Nat.strong_induction_on generalizing s with
  | h r ih =>
      by_cases h : 0 < A.rank s
      · have heq : A.armVal s = fun τ => max 0 (A.advSurplus s τ) :=
          funext fun τ => A.armVal_nonterm h τ
        rw [heq]
        refine continuous_const.max ?_
        unfold MarkovArm.advSurplus ProbDist.expect
        refine (continuous_finsetSum Finset.univ fun u _ => ?_).sub continuous_const
        by_cases hpos : 0 < (A.trans s).pmf u
        · exact continuous_const.mul
            (ih (A.rank u) (hr ▸ A.trans_decreases s u h hpos) u rfl)
        · have hz : (A.trans s).pmf u = 0 := le_antisymm (le_of_not_gt hpos) ((A.trans s).nonneg u)
          simp only [hz, zero_mul]
          exact continuous_const
      · have heq : A.armVal s = fun τ => max (A.termVal s - τ) 0 :=
          funext fun τ => A.armVal_term (by omega) τ
        rw [heq]
        exact (continuous_const.sub continuous_id).max continuous_const

/-- `advSurplus A s τ` is continuous in `τ`. -/
theorem MarkovArm.advSurplus_continuous {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) : Continuous (A.advSurplus s) := by
  unfold MarkovArm.advSurplus ProbDist.expect
  exact (continuous_finsetSum Finset.univ fun u _ =>
    continuous_const.mul (A.armVal_continuous u)).sub continuous_const

/-- `armVal A s τ` vanishes whenever `τ` dominates every terminal reward. -/
theorem MarkovArm.armVal_eq_zero_of_ge {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {τ : ℝ} (hτ : ∀ u : S, A.termVal u ≤ τ) :
    ∀ s : S, A.armVal s τ = 0 := by
  intro s
  induction hr : A.rank s using Nat.strong_induction_on generalizing s with
  | h r ih =>
      by_cases h : 0 < A.rank s
      · rw [A.armVal_nonterm h]
        have hexp : (A.trans s).expect (fun u => A.armVal u τ) = 0 := by
          unfold ProbDist.expect
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hpos : 0 < (A.trans s).pmf u
          · dsimp only
            rw [ih (A.rank u) (hr ▸ A.trans_decreases s u h hpos) u rfl, mul_zero]
          · have hz : (A.trans s).pmf u = 0 := le_antisymm (le_of_not_gt hpos) ((A.trans s).nonneg u)
            rw [hz, zero_mul]
        unfold MarkovArm.advSurplus
        rw [hexp, zero_sub, max_eq_left (neg_nonpos.mpr (A.stepCost_nonneg s))]
      · rw [A.armVal_term (by omega), max_eq_right (by linarith [hτ s])]

/-- Linear lower bound on `armVal A s τ` as `τ → -∞`:
if `m ≤ A.termVal u` and `A.stepCost u ≤ C` for all `u`, then
`m - C * (A.rank s : ℝ) - τ ≤ A.armVal s τ`. -/
theorem MarkovArm.armVal_ge_linear {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {m C : ℝ} (hm : ∀ u, m ≤ A.termVal u) (hC : ∀ u, A.stepCost u ≤ C)
    (hC0 : 0 ≤ C) (τ : ℝ) :
    ∀ s : S, m - C * (A.rank s : ℝ) - τ ≤ A.armVal s τ := by
  intro s
  induction hr : A.rank s using Nat.strong_induction_on generalizing s with
  | h r ih =>
      by_cases h : 0 < A.rank s
      · rw [A.armVal_nonterm h]
        refine le_trans ?_ (le_max_right 0 _)
        unfold MarkovArm.advSurplus
        have hstep : ∀ u : S, (A.trans s).pmf u * (m - C * ((A.rank s : ℝ) - 1) - τ) ≤
            (A.trans s).pmf u * A.armVal u τ := by
          intro u
          by_cases hpos : 0 < (A.trans s).pmf u
          · have hlt : A.rank u < A.rank s := A.trans_decreases s u h hpos
            have hle_nat : A.rank u + 1 ≤ A.rank s := hlt
            have hle_real : (A.rank u : ℝ) ≤ (A.rank s : ℝ) - 1 := by
              have hcast : (A.rank u : ℝ) + 1 ≤ (A.rank s : ℝ) := by exact_mod_cast hle_nat
              linarith
            have hih := ih (A.rank u) (hr ▸ hlt) u rfl
            refine mul_le_mul_of_nonneg_left ?_ ((A.trans s).nonneg u)
            have hmul : C * (A.rank u : ℝ) ≤ C * ((A.rank s : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hle_real hC0
            linarith
          · have hz : (A.trans s).pmf u = 0 := le_antisymm (le_of_not_gt hpos) ((A.trans s).nonneg u)
            rw [hz, zero_mul, zero_mul]
        have hsum : m - C * ((A.rank s : ℝ) - 1) - τ ≤ (A.trans s).expect (fun u => A.armVal u τ) := by
          calc m - C * ((A.rank s : ℝ) - 1) - τ
              = (A.trans s).expect (fun _ => m - C * ((A.rank s : ℝ) - 1) - τ) :=
                ((A.trans s).expect_const _).symm
            _ ≤ (A.trans s).expect (fun u => A.armVal u τ) := Finset.sum_le_sum fun u _ => hstep u
        have hcs := hC s
        have hring : C * ((A.rank s : ℝ) - 1) = C * (A.rank s : ℝ) - C := by ring
        have hr_eq : (A.rank s : ℝ) = (r : ℝ) := by exact_mod_cast hr
        rw [← hr_eq]
        linarith
      · have hr0 : A.rank s = 0 := by omega
        have hr0' : r = 0 := by omega
        rw [A.armVal_term hr0, hr0', Nat.cast_zero, mul_zero, sub_zero]
        exact le_trans (by linarith [hm s]) (le_max_left _ _)

/-- **GJSS '19 Undiscounted Gittins / Grade-of-Service Index Predicate (`MarkovArm.IsGrade`):**
For a non-terminal state `s` (`0 < A.rank s`), `g` is a grade-of-service index iff
`advSurplus A s g = 0`; for a terminal state `s` (`A.rank s = 0`), `g = A.termVal s`. -/
def MarkovArm.IsGrade {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) (g : ℝ) : Prop :=
  if 0 < A.rank s then A.advSurplus s g = 0 else g = A.termVal s

/-- **Existence of Undiscounted Terminating Gittins / Grade-of-Service Indices
(`exists_markovGrade`):** Every state of every finite-state terminating Markov arm admits an
exact grade-of-service index `g` satisfying `A.IsGrade s g`. -/
theorem exists_markovGrade {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) (s : S) : ∃ g : ℝ, A.IsGrade s g := by
  unfold MarkovArm.IsGrade
  by_cases h : 0 < A.rank s
  · simp only [h, ↓reduceIte]
    have hne : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
    let hi : ℝ := Finset.univ.sup' hne A.termVal
    let m : ℝ := Finset.univ.inf' hne A.termVal
    let C : ℝ := Finset.univ.sup' hne A.stepCost
    have hhi : ∀ u, A.termVal u ≤ hi := fun u => Finset.le_sup' A.termVal (Finset.mem_univ u)
    have hm : ∀ u, m ≤ A.termVal u := fun u => Finset.inf'_le A.termVal (Finset.mem_univ u)
    have hC : ∀ u, A.stepCost u ≤ C := fun u => Finset.le_sup' A.stepCost (Finset.mem_univ u)
    have hC0 : 0 ≤ C := le_trans (A.stepCost_nonneg s) (hC s)
    let lo : ℝ := min hi (m - C * (A.rank s : ℝ) - A.stepCost s)
    have hle : lo ≤ hi := min_le_left _ _
    have hadv_hi : A.advSurplus s hi ≤ 0 := by
      unfold MarkovArm.advSurplus
      have hz : (A.trans s).expect (fun u => A.armVal u hi) = 0 := by
        rw [(A.trans s).expect_congr (A.armVal_eq_zero_of_ge hhi), (A.trans s).expect_const]
      rw [hz, zero_sub]
      exact neg_nonpos.mpr (A.stepCost_nonneg s)
    have hadv_lo : 0 ≤ A.advSurplus s lo := by
      unfold MarkovArm.advSurplus
      have hge : ∀ u : S, (A.trans s).pmf u * (m - C * (A.rank s : ℝ) - lo) ≤
          (A.trans s).pmf u * A.armVal u lo := fun u => by
        by_cases hpos : 0 < (A.trans s).pmf u
        · have hlt : A.rank u < A.rank s := A.trans_decreases s u h hpos
          have hcast : (A.rank u : ℝ) ≤ (A.rank s : ℝ) := by exact_mod_cast hlt.le
          have h1 := A.armVal_ge_linear hm hC hC0 lo u
          have h2 : C * (A.rank u : ℝ) ≤ C * (A.rank s : ℝ) := mul_le_mul_of_nonneg_left hcast hC0
          exact mul_le_mul_of_nonneg_left (by linarith) ((A.trans s).nonneg u)
        · have hz : (A.trans s).pmf u = 0 := le_antisymm (le_of_not_gt hpos) ((A.trans s).nonneg u)
          rw [hz, zero_mul, zero_mul]
      have hsum : m - C * (A.rank s : ℝ) - lo ≤ (A.trans s).expect (fun u => A.armVal u lo) := by
        calc m - C * (A.rank s : ℝ) - lo
            = (A.trans s).expect (fun _ => m - C * (A.rank s : ℝ) - lo) :=
              ((A.trans s).expect_const _).symm
          _ ≤ (A.trans s).expect (fun u => A.armVal u lo) := Finset.sum_le_sum fun u _ => hge u
      have hlo_le : lo ≤ m - C * (A.rank s : ℝ) - A.stepCost s := min_le_right _ _
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (A.advSurplus s hi) (A.advSurplus s lo) := ⟨hadv_hi, hadv_lo⟩
    obtain ⟨g, _, hg⟩ := intermediate_value_Icc' hle (A.advSurplus_continuous s).continuousOn hmem
    exact ⟨g, hg⟩
  · simp only [h, ↓reduceIte]
    exact ⟨A.termVal s, rfl⟩

/-- When `grade s ≤ b`, the potential `armVal A s b` vanishes identically (zero exposure!). -/
theorem MarkovArm.armVal_eq_zero_of_grade_le {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {s : S} {g b : ℝ} (hg : A.IsGrade s g) (hgb : g ≤ b) :
    A.armVal s b = 0 := by
  unfold MarkovArm.IsGrade at hg
  by_cases h : 0 < A.rank s
  · simp only [h, ↓reduceIte] at hg
    rw [A.armVal_nonterm h]
    have hle : A.advSurplus s b ≤ 0 := by
      calc A.advSurplus s b ≤ A.advSurplus s g := A.advSurplus_antitone s hgb
        _ = 0 := hg
    exact max_eq_left hle
  · simp only [h, ↓reduceIte] at hg
    rw [A.armVal_term (by omega), ← hg]
    exact max_eq_right (by linarith)

/-- **GJSS '19 Exact Single-Step Potential Martingale Identity
(`gjss19_potential_step_martingale`):**
For every non-terminal state `s` (`0 < A.rank s`), exact grade `g` (`A.IsGrade s g`), and
arbitrary prevailing running cap `b : ℝ`:
`𝔼_{s' ~ trans s}[armVal A s' (min b g)] - armVal A s b = stepCost s`. -/
theorem gjss19_potential_step_martingale {S : Type*} [Fintype S] [DecidableEq S]
    (A : MarkovArm S) {s : S} (hnt : 0 < A.rank s) {g : ℝ} (hg : A.IsGrade s g) (b : ℝ) :
    (A.trans s).expect (fun s' => A.armVal s' (min b g)) - A.armVal s b = A.stepCost s := by
  unfold MarkovArm.IsGrade at hg
  simp only [hnt, ↓reduceIte] at hg
  by_cases hgb : g ≤ b
  · rw [min_eq_right hgb]
    have hv0 : A.armVal s b = 0 := by
      rw [A.armVal_nonterm hnt]
      exact max_eq_left ((A.advSurplus_antitone s hgb).trans (le_of_eq hg))
    rw [hv0, sub_zero]
    unfold MarkovArm.advSurplus at hg
    linarith
  · push Not at hgb
    rw [min_eq_left hgb.le]
    have hv : A.armVal s b = A.advSurplus s b := by
      rw [A.armVal_nonterm hnt]
      have hge : 0 ≤ A.advSurplus s b := by
        calc (0 : ℝ) = A.advSurplus s g := hg.symm
          _ ≤ A.advSurplus s b := A.advSurplus_antitone s hgb.le
      exact max_eq_right hge
    rw [hv]
    unfold MarkovArm.advSurplus
    ring

/-- Multi-arm adaptive sequential policy over `n` independent terminating Markov arms with
feasibility family `ℱ : Finset (Fin n) → Prop`. -/
inductive MarkovPolicy (n : ℕ) (S : Fin n → Type*) (ℱ : Finset (Fin n) → Prop) where
  -- Stop advancing arms and accept feasible terminal subset `acc`.
  | stop (acc : Finset (Fin n)) (hfeas : ℱ acc)
  -- Advance arm `i` by one step, observe next state `s' : S i`, and follow `next s'`.
  | advance (i : Fin n) (next : S i → MarkovPolicy n S ℱ)

/-- Validity of a multi-arm Markov policy from state profile `st`: only non-terminal arms are
advanced, and every accepted arm must have reached a terminal state (`rank = 0`). -/
def MarkovPolicy.ValidFrom {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) : (∀ i, S i) → MarkovPolicy n S ℱ → Prop
  | st, .stop acc _ => ∀ i ∈ acc, (A i).rank (st i) = 0
  | st, .advance i next =>
      0 < (A i).rank (st i) ∧ ∀ s' : S i, ValidFrom A (Function.update st i s') (next s')

/-- Top-level validity starting from `fun i => (A i).start`. -/
def MarkovPolicy.Valid {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) (π : MarkovPolicy n S ℱ) : Prop :=
  π.ValidFrom A (fun i => (A i).start)

/-- Exact expected net utility of multi-arm Markov policy `π` starting from state profile `st`. -/
def MarkovPolicy.expectUtilFrom {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) : (∀ i, S i) → MarkovPolicy n S ℱ → ℝ
  | st, .stop acc _ => ∑ i ∈ acc, (A i).termVal (st i)
  | st, .advance i next =>
      ((A i).trans (st i)).expect
        (fun s' => expectUtilFrom A (Function.update st i s') (next s')) - (A i).stepCost (st i)

/-- Expected net utility starting from initial states `(A i).start`. -/
def MarkovPolicy.expectUtil {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) (π : MarkovPolicy n S ℱ) : ℝ :=
  π.expectUtilFrom A (fun i => (A i).start)

/-- Expected capped-surrogate payoff `𝔼[∑_{i ∈ acc} min(termVal_i, cap_i)]` from `(st, cap)`. -/
def MarkovPolicy.expectSurrogateFrom {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    (∀ i, S i) → (Fin n → ℝ) → MarkovPolicy n S ℱ → ℝ
  | st, cap, .stop acc _ => ∑ i ∈ acc, min ((A i).termVal (st i)) (cap i)
  | st, cap, .advance i next =>
      ((A i).trans (st i)).expect fun s' =>
        expectSurrogateFrom A grade (Function.update st i s')
          (Function.update cap i (min (cap i) (grade i (st i)))) (next s')

/-- Expected Markov exposure loss `𝔼[∑_{i ∉ acc} armVal (A i) (st_final i) (cap_final i)]`. -/
noncomputable def MarkovPolicy.expectExposureFrom {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    (∀ i, S i) → (Fin n → ℝ) → MarkovPolicy n S ℱ → ℝ
  | st, cap, .stop acc _ => ∑ i ∈ Finset.univ \ acc, (A i).armVal (st i) (cap i)
  | st, cap, .advance i next =>
      ((A i).trans (st i)).expect fun s' =>
        expectExposureFrom A grade (Function.update st i s')
          (Function.update cap i (min (cap i) (grade i (st i)))) (next s')

/-- Expected Markov exposure loss is always nonnegative. -/
theorem MarkovPolicy.expectExposureFrom_nonneg {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    ∀ (π : MarkovPolicy n S ℱ) (st : ∀ i, S i) (cap : Fin n → ℝ),
      0 ≤ π.expectExposureFrom A grade st cap
  | .stop _ _, st, cap => Finset.sum_nonneg fun i _ => (A i).armVal_nonneg (st i) (cap i)
  | .advance i next, st, _cap =>
      ((A i).trans (st i)).expect_nonneg fun s' =>
        (next s').expectExposureFrom_nonneg A grade _ _

/-- **GJSS '19 Multi-Arm Markov Amortization Identity (General State/Cap Form):**
For every valid multi-arm Markov policy `π` from `(st, cap)`:
`expectUtilFrom = expectSurrogateFrom - expectExposureFrom + ∑ j, armVal (A j) (st j) (cap j)`. -/
theorem gjss19_markov_amortization_from {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s)) :
    ∀ (π : MarkovPolicy n S ℱ) (st : ∀ i, S i) (cap : Fin n → ℝ),
      π.ValidFrom A st →
      π.expectUtilFrom A st =
        π.expectSurrogateFrom A grade st cap -
        π.expectExposureFrom A grade st cap +
        ∑ j : Fin n, (A j).armVal (st j) (cap j)
  | .stop acc _, st, cap, hvalid => by
      simp only [MarkovPolicy.expectUtilFrom, MarkovPolicy.expectSurrogateFrom,
        MarkovPolicy.expectExposureFrom]
      have hsplit : ∑ j : Fin n, (A j).armVal (st j) (cap j) =
          (∑ j ∈ acc, (A j).armVal (st j) (cap j)) +
          (∑ j ∈ Finset.univ \ acc, (A j).armVal (st j) (cap j)) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ acc), add_comm]
      rw [hsplit]
      have hacc : (∑ j ∈ acc, min ((A j).termVal (st j)) (cap j)) +
          (∑ j ∈ acc, (A j).armVal (st j) (cap j)) = ∑ j ∈ acc, (A j).termVal (st j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(A j).armVal_term (hvalid j hj)]
        exact (PNP.KWWCappedSurrogateAndDutchSearchCore.real_eq_min_add_max_sub _ _).symm
      linarith
  | .advance i next, st, cap, hvalid => by
      rcases hvalid with ⟨hnt, hnext⟩
      simp only [MarkovPolicy.expectUtilFrom, MarkovPolicy.expectSurrogateFrom,
        MarkovPolicy.expectExposureFrom]
      have hih : ∀ s' : S i,
          (next s').expectUtilFrom A (Function.update st i s') =
          (next s').expectSurrogateFrom A grade (Function.update st i s')
            (Function.update cap i (min (cap i) (grade i (st i)))) -
          (next s').expectExposureFrom A grade (Function.update st i s')
            (Function.update cap i (min (cap i) (grade i (st i)))) +
          ∑ j : Fin n, (A j).armVal (Function.update st i s' j)
            (Function.update cap i (min (cap i) (grade i (st i))) j) := fun s' =>
        gjss19_markov_amortization_from A hgrade (next s') _ _ (hnext s')
      rw [((A i).trans (st i)).expect_congr hih,
        ((A i).trans (st i)).expect_add,
        ((A i).trans (st i)).expect_sub,
        ((A i).trans (st i)).expect_sum]
      have hsum_eq : (∑ j : Fin n, ((A i).trans (st i)).expect fun s' =>
          (A j).armVal (Function.update st i s' j)
            (Function.update cap i (min (cap i) (grade i (st i))) j)) - (A i).stepCost (st i) =
          ∑ j : Fin n, (A j).armVal (st j) (cap j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi_term : (((A i).trans (st i)).expect fun s' =>
            (A i).armVal (Function.update st i s' i)
              (Function.update cap i (min (cap i) (grade i (st i))) i)) - (A i).stepCost (st i) =
            (A i).armVal (st i) (cap i) := by
          simp only [Function.update_self]
          have hm := gjss19_potential_step_martingale (A i) hnt (hgrade i (st i)) (cap i)
          linarith
        have hrest : ∑ j ∈ Finset.univ.erase i,
            ((A i).trans (st i)).expect (fun s' =>
              (A j).armVal (Function.update st i s' j)
                (Function.update cap i (min (cap i) (grade i (st i))) j)) =
            ∑ j ∈ Finset.univ.erase i, (A j).armVal (st j) (cap j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [Function.update_of_ne hji]
          exact ((A i).trans (st i)).expect_const _
        linarith
      linarith

/-- **GJSS '19 Exact Multi-Arm Markov Amortization Theorem (`gjss19_markov_amortization_eq`):**
Starting from initial states `(A i).start` and initial caps `grade i ((A i).start)`, every valid
multi-arm Markov policy `π` satisfies:
`expectUtil A π = expectSurrogateFrom A grade st₀ cap₀ π - expectExposureFrom A grade st₀ cap₀ π`. -/
theorem gjss19_markov_amortization_eq {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {ℱ : Finset (Fin n) → Prop}
    (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s))
    {π : MarkovPolicy n S ℱ} (hvalid : π.Valid A) :
    π.expectUtil A =
      π.expectSurrogateFrom A grade (fun i => (A i).start) (fun i => grade i (A i).start) -
      π.expectExposureFrom A grade (fun i => (A i).start) (fun i => grade i (A i).start) := by
  unfold MarkovPolicy.expectUtil
  rw [gjss19_markov_amortization_from A hgrade π _ _ hvalid]
  have hz : ∑ j : Fin n, (A j).armVal (A j).start (grade j (A j).start) = 0 :=
    Finset.sum_eq_zero fun j _ => (A j).armVal_eq_zero_of_grade_le (hgrade j (A j).start) (le_refl _)
  rw [hz, add_zero]

/-- Expected outcome of any real-valued function `f : (Fin n → ℝ) → ℝ` evaluated on the full-path
capped surrogate vector `κ` (running all `n` Markov arms independently to termination from
`(st, cap)`). -/
noncomputable def markovFullRunExpect {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    (f : (Fin n → ℝ) → ℝ) (st : ∀ i, S i) (cap : Fin n → ℝ) : ℝ :=
  if h : ∃ i : Fin n, 0 < (A i).rank (st i) then
    let active := Finset.univ.filter fun j : Fin n => 0 < (A j).rank (st j)
    have hactive : active.Nonempty := by
      obtain ⟨j, hj⟩ := h; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i := active.min' hactive
    have hi : 0 < (A i).rank (st i) := (Finset.mem_filter.mp (Finset.min'_mem active hactive)).2
    let nextSet := Finset.univ.filter fun u : S i => (A i).rank u < (A i).rank (st i)
    ∑ u ∈ nextSet.attach,
      have _ : (∑ j : Fin n, (A j).rank (Function.update st i u.1 j)) <
          ∑ j : Fin n, (A j).rank (st j) := by
        have hlt : (A i).rank u.1 < (A i).rank (st i) := (Finset.mem_filter.mp u.2).2
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hlt⟩
        by_cases hji : j = i
        · subst hji; simpa using hlt.le
        · simp [Function.update_of_ne hji]
      ((A i).trans (st i)).pmf u.1 *
        markovFullRunExpect A grade f (Function.update st i u.1)
          (Function.update cap i (min (cap i) (grade i (st i))))
  else
    f (fun i => min ((A i).termVal (st i)) (cap i))
termination_by ∑ j : Fin n, (A j).rank (st j)

/-- Terminal equation for `markovFullRunExpect`. -/
theorem markovFullRunExpect_all_term {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    (f : (Fin n → ℝ) → ℝ) (st : ∀ i, S i) (cap : Fin n → ℝ)
    (hterm : ∀ i, (A i).rank (st i) = 0) :
    markovFullRunExpect A grade f st cap = f (fun i => min ((A i).termVal (st i)) (cap i)) := by
  rw [markovFullRunExpect.eq_def]
  have hnot : ¬ ∃ i : Fin n, 0 < (A i).rank (st i) := by
    rintro ⟨i, hi⟩; have := hterm i; omega
  simp only [hnot, ↓reduceDIte]

/-- Commutativity of advancing any non-terminal arm `i` with `markovFullRunExpect` (Fubini
theorem for independent Markov arms). -/
theorem markovFullRunExpect_advance {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ (st : ∀ i, S i) (cap : Fin n → ℝ) (i : Fin n),
      0 < (A i).rank (st i) →
      markovFullRunExpect A grade f st cap =
        ((A i).trans (st i)).expect fun s' =>
          markovFullRunExpect A grade f (Function.update st i s')
            (Function.update cap i (min (cap i) (grade i (st i)))) := by
  intro st
  induction htot : ∑ j : Fin n, (A j).rank (st j) using Nat.strong_induction_on generalizing st with
  | h tot ih =>
      intro cap i hi
      have hrec_step : ∀ (k : Fin n) (hk : 0 < (A k).rank (st k)),
          ∑ u ∈ (Finset.univ.filter fun u : S k => (A k).rank u < (A k).rank (st k)).attach,
            ((A k).trans (st k)).pmf u.1 *
              markovFullRunExpect A grade f (Function.update st k u.1)
                (Function.update cap k (min (cap k) (grade k (st k)))) =
          ((A k).trans (st k)).expect fun s' =>
            markovFullRunExpect A grade f (Function.update st k s')
              (Function.update cap k (min (cap k) (grade k (st k)))) := by
        intro k hk
        set nextSet := Finset.univ.filter fun u : S k => (A k).rank u < (A k).rank (st k)
        rw [Finset.sum_attach nextSet (fun u => ((A k).trans (st k)).pmf u *
          markovFullRunExpect A grade f (Function.update st k u)
            (Function.update cap k (min (cap k) (grade k (st k)))))]
        unfold ProbDist.expect
        refine Finset.sum_subset (Finset.subset_univ nextSet) fun u _ hu => ?_
        have hge : ¬ (A k).rank u < (A k).rank (st k) := fun hlt =>
          hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
        have hpmf0 : ((A k).trans (st k)).pmf u = 0 := by
          by_contra hne
          exact hge ((A k).trans_decreases (st k) u hk
            (lt_of_le_of_ne (((A k).trans (st k)).nonneg u) (Ne.symm hne)))
        rw [hpmf0, zero_mul]
      have hex : ∃ j : Fin n, 0 < (A j).rank (st j) := ⟨i, hi⟩
      rw [markovFullRunExpect.eq_def]
      simp only [hex, ↓reduceDIte]
      set active := Finset.univ.filter fun j : Fin n => 0 < (A j).rank (st j)
      have hactive : active.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      set k := active.min' hactive
      have hk : 0 < (A k).rank (st k) := (Finset.mem_filter.mp (Finset.min'_mem active hactive)).2
      rw [hrec_step k hk]
      by_cases hki : k = i
      · subst hki; rfl
      · -- Commute independent steps `k` and `i` (`k ≠ i`) via IH!
        have hlt_k : ∀ s' : S k, 0 < ((A k).trans (st k)).pmf s' →
            (∑ j : Fin n, (A j).rank (Function.update st k s' j)) < tot := fun s' hs' => by
          rw [← htot]
          have hlt := (A k).trans_decreases (st k) s' hk hs'
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, by simpa using hlt⟩
          by_cases hjk : j = k
          · subst hjk; simpa using hlt.le
          · simp [Function.update_of_ne hjk]
        have hlt_i : ∀ s' : S i, 0 < ((A i).trans (st i)).pmf s' →
            (∑ j : Fin n, (A j).rank (Function.update st i s' j)) < tot := fun s' hs' => by
          rw [← htot]
          have hlt := (A i).trans_decreases (st i) s' hi hs'
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hlt⟩
          by_cases hji : j = i
          · subst hji; simpa using hlt.le
          · simp [Function.update_of_ne hji]
        have hlhs : ((A k).trans (st k)).expect (fun sk =>
            markovFullRunExpect A grade f (Function.update st k sk)
              (Function.update cap k (min (cap k) (grade k (st k))))) =
            ((A k).trans (st k)).expect fun sk =>
              ((A i).trans (st i)).expect fun si =>
                markovFullRunExpect A grade f
                  (Function.update (Function.update st k sk) i si)
                  (Function.update (Function.update cap k (min (cap k) (grade k (st k)))) i
                    (min (cap i) (grade i (st i)))) := by
          unfold ProbDist.expect
          refine Finset.sum_congr rfl fun sk _ => ?_
          by_cases hpos : 0 < ((A k).trans (st k)).pmf sk
          · have hik : 0 < (A i).rank (Function.update st k sk i) := by
              rwa [Function.update_of_ne (Ne.symm hki)]
            have hstep := ih _ (hlt_k sk hpos) (Function.update st k sk) rfl
              (Function.update cap k (min (cap k) (grade k (st k)))) i hik
            simp only [Function.update_of_ne (Ne.symm hki)] at hstep
            dsimp only
            rw [hstep]
            rfl
          · have hz : ((A k).trans (st k)).pmf sk = 0 :=
              le_antisymm (le_of_not_gt hpos) (((A k).trans (st k)).nonneg sk)
            rw [hz, zero_mul, zero_mul]
        have hrhs : ((A i).trans (st i)).expect (fun si =>
            markovFullRunExpect A grade f (Function.update st i si)
              (Function.update cap i (min (cap i) (grade i (st i))))) =
            ((A i).trans (st i)).expect fun si =>
              ((A k).trans (st k)).expect fun sk =>
                markovFullRunExpect A grade f
                  (Function.update (Function.update st i si) k sk)
                  (Function.update (Function.update cap i (min (cap i) (grade i (st i)))) k
                    (min (cap k) (grade k (st k)))) := by
          unfold ProbDist.expect
          refine Finset.sum_congr rfl fun si _ => ?_
          by_cases hpos : 0 < ((A i).trans (st i)).pmf si
          · have hki' : 0 < (A k).rank (Function.update st i si k) := by
              rwa [Function.update_of_ne hki]
            have hstep := ih _ (hlt_i si hpos) (Function.update st i si) rfl
              (Function.update cap i (min (cap i) (grade i (st i)))) k hki'
            simp only [Function.update_of_ne hki] at hstep
            dsimp only
            rw [hstep]
            rfl
          · have hz : ((A i).trans (st i)).pmf si = 0 :=
              le_antisymm (le_of_not_gt hpos) (((A i).trans (st i)).nonneg si)
            rw [hz, zero_mul, zero_mul]
        rw [hlhs, hrhs]
        unfold ProbDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun si _ => Finset.sum_congr rfl fun sk _ => ?_
        have hst_comm : Function.update (Function.update st k sk) i si =
            Function.update (Function.update st i si) k sk :=
          Function.update_comm hki sk si st
        have hcap_comm :
            Function.update (Function.update cap k (min (cap k) (grade k (st k)))) i
              (min (cap i) (grade i (st i))) =
            Function.update (Function.update cap i (min (cap i) (grade i (st i)))) k
              (min (cap k) (grade k (st k))) :=
          Function.update_comm hki _ _ cap
        rw [hst_comm, hcap_comm]
        ring

/-- Monotonicity of `markovFullRunExpect` in `f`. -/
theorem markovFullRunExpect_mono {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ κ, f κ ≤ g κ) :
    ∀ (st : ∀ i, S i) (cap : Fin n → ℝ),
      markovFullRunExpect A grade f st cap ≤ markovFullRunExpect A grade g st cap := by
  intro st
  induction htot : ∑ j : Fin n, (A j).rank (st j) using Nat.strong_induction_on generalizing st with
  | h tot ih =>
      intro cap
      by_cases hex : ∃ i : Fin n, 0 < (A i).rank (st i)
      · obtain ⟨i, hi⟩ := hex
        rw [markovFullRunExpect_advance A grade f st cap i hi,
          markovFullRunExpect_advance A grade g st cap i hi]
        unfold ProbDist.expect
        refine Finset.sum_le_sum fun s' _ => ?_
        by_cases hpos : 0 < ((A i).trans (st i)).pmf s'
        · have hlt : (∑ j : Fin n, (A j).rank (Function.update st i s' j)) < tot := by
            rw [← htot]
            have hdec := (A i).trans_decreases (st i) s' hi hpos
            refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hdec⟩
            by_cases hji : j = i
            · subst hji; simpa using hdec.le
            · simp [Function.update_of_ne hji]
          exact mul_le_mul_of_nonneg_left (ih _ hlt _ rfl _) (((A i).trans (st i)).nonneg s')
        · have hz : ((A i).trans (st i)).pmf s' = 0 :=
            le_antisymm (le_of_not_gt hpos) (((A i).trans (st i)).nonneg s')
          rw [hz, zero_mul, zero_mul]
      · push Not at hex
        have hterm : ∀ i, (A i).rank (st i) = 0 := fun i => Nat.eq_zero_of_le_zero (hex i)
        rw [markovFullRunExpect_all_term A grade f st cap hterm,
          markovFullRunExpect_all_term A grade g st cap hterm]
        exact hfg _

/-- Constant scaling pulls out of `markovFullRunExpect`. -/
theorem markovFullRunExpect_const_mul {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∀ (st : ∀ i, S i) (cap : Fin n → ℝ),
      markovFullRunExpect A grade (fun κ => c * f κ) st cap =
        c * markovFullRunExpect A grade f st cap := by
  intro st
  induction htot : ∑ j : Fin n, (A j).rank (st j) using Nat.strong_induction_on generalizing st with
  | h tot ih =>
      intro cap
      by_cases hex : ∃ i : Fin n, 0 < (A i).rank (st i)
      · obtain ⟨i, hi⟩ := hex
        rw [markovFullRunExpect_advance A grade _ st cap i hi,
          markovFullRunExpect_advance A grade f st cap i hi,
          ← ((A i).trans (st i)).expect_const_mul]
        unfold ProbDist.expect
        refine Finset.sum_congr rfl fun s' _ => ?_
        by_cases hpos : 0 < ((A i).trans (st i)).pmf s'
        · have hlt : (∑ j : Fin n, (A j).rank (Function.update st i s' j)) < tot := by
            rw [← htot]
            have hdec := (A i).trans_decreases (st i) s' hi hpos
            refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hdec⟩
            by_cases hji : j = i
            · subst hji; simpa using hdec.le
            · simp [Function.update_of_ne hji]
          dsimp only
          rw [ih _ hlt _ rfl _]
        · have hz : ((A i).trans (st i)).pmf s' = 0 :=
            le_antisymm (le_of_not_gt hpos) (((A i).trans (st i)).nonneg s')
          rw [hz, zero_mul, zero_mul]
      · push Not at hex
        have hterm : ∀ i, (A i).rank (st i) = 0 := fun i => Nat.eq_zero_of_le_zero (hex i)
        rw [markovFullRunExpect_all_term A grade _ st cap hterm,
          markovFullRunExpect_all_term A grade f st cap hterm]

/-- The **Markovian Free-Information Surrogate Benchmark (`markovFreeInfoOpt`)**:
`𝔼[max_{S ∈ ℱ} ∑_{i ∈ S} κ_i]` over the full-path capped values `κ_i` of the `n` Markov arms. -/
noncomputable def markovFreeInfoOpt {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    (ℱ : Finset (Fin n) → Prop) [DecidablePred ℱ] (hEmpty : ℱ ∅) : ℝ :=
  markovFullRunExpect A grade (maxFeasibleSum ℱ hEmpty)
    (fun i => (A i).start) (fun i => grade i (A i).start)

private theorem markov_surrogate_le_fullRun_max {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ] (hEmpty : ℱ ∅) :
    ∀ (π : MarkovPolicy n S ℱ) (st : ∀ i, S i) (cap : Fin n → ℝ),
      π.ValidFrom A st →
      π.expectSurrogateFrom A grade st cap ≤
        markovFullRunExpect A grade (maxFeasibleSum ℱ hEmpty) st cap
  | .stop acc hfeas, st, cap, hvalid => by
      simp only [MarkovPolicy.expectSurrogateFrom]
      -- Constant expectation of `∑ i ∈ acc, min ((A i).termVal (st i)) (cap i)` equals full-run
      -- expectation of `∑ i ∈ acc, κ_i` because every `i ∈ acc` is already terminal (`rank = 0`).
      have hconst : ∀ (st' : ∀ i, S i) (cap' : Fin n → ℝ),
          (∀ i ∈ acc, (A i).rank (st' i) = 0) →
          (∑ i ∈ acc, min ((A i).termVal (st' i)) (cap' i)) ≤
            markovFullRunExpect A grade (maxFeasibleSum ℱ hEmpty) st' cap' := by
        intro st'
        induction htot : ∑ j : Fin n, (A j).rank (st' j) using Nat.strong_induction_on
            generalizing st' with
        | h tot ih =>
            intro cap' hacc_term
            by_cases hex : ∃ i : Fin n, 0 < (A i).rank (st' i)
            · obtain ⟨i, hi⟩ := hex
              have hi_nacc : i ∉ acc := fun hmem => by linarith [hacc_term i hmem]
              rw [markovFullRunExpect_advance A grade _ st' cap' i hi]
              calc ∑ j ∈ acc, min ((A j).termVal (st' j)) (cap' j)
                  = ((A i).trans (st' i)).expect
                      (fun _ => ∑ j ∈ acc, min ((A j).termVal (st' j)) (cap' j)) :=
                    (((A i).trans (st' i)).expect_const _).symm
                _ ≤ ((A i).trans (st' i)).expect fun s' =>
                      markovFullRunExpect A grade (maxFeasibleSum ℱ hEmpty)
                        (Function.update st' i s')
                        (Function.update cap' i (min (cap' i) (grade i (st' i)))) := by
                    unfold ProbDist.expect
                    refine Finset.sum_le_sum fun s' _ => ?_
                    by_cases hpos : 0 < ((A i).trans (st' i)).pmf s'
                    · have hlt : (∑ j : Fin n, (A j).rank (Function.update st' i s' j)) < tot := by
                        rw [← htot]
                        have hdec := (A i).trans_decreases (st' i) s' hi hpos
                        refine Finset.sum_lt_sum (fun j _ => ?_)
                          ⟨i, Finset.mem_univ i, by simpa using hdec⟩
                        by_cases hji : j = i
                        · subst hji; simpa using hdec.le
                        · simp [Function.update_of_ne hji]
                      have heq_acc :
                          (∑ j ∈ acc, min ((A j).termVal (st' j)) (cap' j)) =
                          ∑ j ∈ acc, min ((A j).termVal (Function.update st' i s' j))
                            (Function.update cap' i (min (cap' i) (grade i (st' i))) j) := by
                        refine Finset.sum_congr rfl fun j hj => ?_
                        have hji : j ≠ i := fun h => hi_nacc (h ▸ hj)
                        simp [Function.update_of_ne hji]
                      have hterm' : ∀ j ∈ acc, (A j).rank (Function.update st' i s' j) = 0 := by
                        intro j hj
                        have hji : j ≠ i := fun h => hi_nacc (h ▸ hj)
                        rw [Function.update_of_ne hji]
                        exact hacc_term j hj
                      rw [heq_acc]
                      exact mul_le_mul_of_nonneg_left (ih _ hlt _ rfl _ hterm')
                        (((A i).trans (st' i)).nonneg s')
                    · have hz : ((A i).trans (st' i)).pmf s' = 0 :=
                        le_antisymm (le_of_not_gt hpos) (((A i).trans (st' i)).nonneg s')
                      rw [hz, zero_mul, zero_mul]
            · push Not at hex
              have hterm : ∀ i, (A i).rank (st' i) = 0 := fun i => Nat.eq_zero_of_le_zero (hex i)
              rw [markovFullRunExpect_all_term A grade _ st' cap' hterm]
              exact sum_le_maxFeasibleSum hEmpty _ hfeas
      exact hconst st cap hvalid
  | .advance i next, st, cap, hvalid => by
      rcases hvalid with ⟨hnt, hnext⟩
      simp only [MarkovPolicy.expectSurrogateFrom]
      rw [markovFullRunExpect_advance A grade _ st cap i hnt]
      exact ((A i).trans (st i)).expect_mono fun s' =>
        markov_surrogate_le_fullRun_max A grade hEmpty (next s') _ _ (hnext s')

/-- **GJSS '19 Markovian Free-Information Upper Bound (`gjss19_markov_free_info_ub`):**
Every valid adaptive multi-arm Markov policy `π` over `ℱ` earns expected net utility at most
`markovFreeInfoOpt A grade ℱ hEmpty`. -/
theorem gjss19_markov_free_info_ub {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s))
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ] (hEmpty : ℱ ∅)
    {π : MarkovPolicy n S ℱ} (hvalid : π.Valid A) :
    π.expectUtil A ≤ markovFreeInfoOpt A grade ℱ hEmpty := by
  rw [gjss19_markov_amortization_eq A hgrade hvalid]
  have hexp_nn := π.expectExposureFrom_nonneg A grade
    (fun i => (A i).start) (fun i => grade i (A i).start)
  have hsur_le := markov_surrogate_le_fullRun_max A grade hEmpty π
    (fun i => (A i).start) (fun i => grade i (A i).start) hvalid
  unfold markovFreeInfoOpt
  linarith

/-- Recursive online multi-stage Markovian frugal policy (`GJSS '19`):
scores every candidate arm `j ∈ alg.cands M` at its current grade `grade j (st j)`, advancing the
top-scoring arm if non-terminal and accepting it immediately once terminal. -/
noncomputable def markovFrugalAux {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ)
    (M : Finset (Fin n)) (hM : ℱ M) (st : ∀ i, S i) : MarkovPolicy n S ℱ :=
  if hC : (alg.cands M).Nonempty then
    let i := argmaxFin (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC
    if alg.score M i (grade i (st i)) ≤ 0 then
      .stop M hM
    else if hnt : 0 < (A i).rank (st i) then
      .advance i fun s' =>
        if hdec : (A i).rank s' < (A i).rank (st i) then
          have _ : (n - M.card) + ∑ j : Fin n, (A j).rank (Function.update st i s' j) <
              (n - M.card) + ∑ j : Fin n, (A j).rank (st j) := by
            have hsum : ∑ j : Fin n, (A j).rank (Function.update st i s' j) <
                ∑ j : Fin n, (A j).rank (st j) := by
              refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa using hdec⟩
              by_cases hji : j = i
              · subst hji; simpa using hdec.le
              · simp [Function.update_of_ne hji]
            omega
          markovFrugalAux alg A grade M hM (Function.update st i s')
        else
          .stop M hM
    else
      have hiC : i ∈ alg.cands M := argmaxFin_mem _ (alg.cands M) hC
      have hi_not_M : i ∉ M := (Finset.mem_filter.mp hiC).2.1
      have hi_feas : ℱ (insert i M) := (Finset.mem_filter.mp hiC).2.2
      have _ : (n - (insert i M).card) + ∑ j : Fin n, (A j).rank (st j) <
          (n - M.card) + ∑ j : Fin n, (A j).rank (st j) := by
        have h1 := card_compl_insert_lt hi_not_M
        omega
      markovFrugalAux alg A grade (insert i M) hi_feas st
  else
    .stop M hM
termination_by (n - M.card) + ∑ j : Fin n, (A j).rank (st j)
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add_left (Finset.sum_lt_sum (fun j _ => by
        by_cases hji : j = argmaxFin (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC
        · rw [hji, Function.update_self]; exact hdec.le
        · rw [Function.update_of_ne hji])
        ⟨argmaxFin (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC,
          Finset.mem_univ _, by rw [Function.update_self]; exact hdec⟩) _
    | exact Nat.add_lt_add_right (card_compl_insert_lt
        (Finset.mem_filter.mp (argmaxFin_mem
          (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC)).2.1) _

/-- **GJSS '19 Online Markovian Frugal Policy (`markovFrugalPolicy`):**
Starts `markovFrugalAux` from `M = ∅` and initial states `(A i).start`. -/
noncomputable def markovFrugalPolicy {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    MarkovPolicy n S ℱ :=
  markovFrugalAux alg A grade ∅ alg.empty_feas (fun i => (A i).start)

private theorem markovFrugalAux_valid {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    ∀ (M : Finset (Fin n)) (hM : ℱ M) (st : ∀ i, S i),
      (∀ j ∈ M, (A j).rank (st j) = 0) →
      (markovFrugalAux alg A grade M hM st).ValidFrom A st := by
  intro M hM st
  induction hmeas : (n - M.card) + ∑ j : Fin n, (A j).rank (st j) using Nat.strong_induction_on
      generalizing M st with
  | h k ih =>
      intro hMterm
      rw [markovFrugalAux.eq_def]
      by_cases hC : (alg.cands M).Nonempty
      · simp only [hC, ↓reduceDIte]
        set i := argmaxFin (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC
        by_cases hstop : alg.score M i (grade i (st i)) ≤ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]; exact hMterm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
          have hiC := Finset.mem_filter.mp
            (argmaxFin_mem (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC)
          by_cases hnt : 0 < (A i).rank (st i)
          · rw [dite_eq_left_of_eq_true (eq_true hnt)]
            refine ⟨hnt, fun s' => ?_⟩
            dsimp only
            by_cases hdec : (A i).rank s' < (A i).rank (st i)
            · have hdec' := hdec
              dsimp only [i] at hdec' ⊢
              rw [dite_eq_left_of_eq_true (eq_true hdec')]
              have hlt : (n - M.card) + ∑ j : Fin n, (A j).rank (Function.update st i s' j) < k := by
                rw [← hmeas]
                refine Nat.add_lt_add_left (Finset.sum_lt_sum (fun j _ => ?_)
                  ⟨i, Finset.mem_univ i, by simpa using hdec⟩) _
                by_cases hji : j = i
                · subst hji; simpa using hdec.le
                · simp [Function.update_of_ne hji]
              refine ih _ hlt M hM (Function.update st i s') rfl fun j hj => ?_
              have hji : j ≠ i := fun h => by subst h; exact hiC.2.1 hj
              rw [Function.update_of_ne hji]
              exact hMterm j hj
            · have hdec' := hdec
              dsimp only [i] at hdec' ⊢
              rw [dite_eq_right_of_eq_false (eq_false hdec')]
              intro j hj
              have hji : j ≠ i := fun h => by subst h; exact hiC.2.1 hj
              rw [Function.update_of_ne hji]
              exact hMterm j hj
          · rw [dite_eq_right_of_eq_false (eq_false hnt)]
            have hlt : (n - (insert i M).card) + ∑ j : Fin n, (A j).rank (st j) < k := by
              rw [← hmeas]
              exact Nat.add_lt_add_right (card_compl_insert_lt hiC.2.1) _
            refine ih _ hlt (insert i M) hiC.2.2 st rfl fun j hj => ?_
            rw [Finset.mem_insert] at hj
            rcases hj with rfl | hjM
            · omega
            · exact hMterm j hjM
      · simp only [hC, ↓reduceDIte]; exact hMterm

/-- `markovFrugalPolicy` is a valid multi-arm Markov policy. -/
theorem markovFrugalPolicy_valid {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (A : ∀ i, MarkovArm (S i)) (grade : ∀ i, S i → ℝ) :
    (markovFrugalPolicy alg A grade).Valid A :=
  markovFrugalAux_valid alg A grade ∅ alg.empty_feas (fun i => (A i).start)
    (fun _ h => by simp at h)

/-- Single-active-arm dominance invariant for `markovFrugalAux`:
either every arm `j ∉ M` satisfies `grade j (st j) ≤ cap j` (no active arm), or there is a unique
active arm `a ∈ alg.cands M` whose prevailing cap `cap a` still beats every candidate in `C` with
positive score and deterministic smallest-index tie-breaking. -/
private def MarkovFrugalInv {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (grade : ∀ i, S i → ℝ)
    (M : Finset (Fin n)) (st : ∀ i, S i) (cap : Fin n → ℝ) : Prop :=
  (∀ j, j ∉ M → grade j (st j) ≤ cap j) ∨
  ∃ a ∈ alg.cands M,
    cap a < grade a (st a) ∧
    0 < alg.score M a (cap a) ∧
    (∀ j, j ∉ M → j ≠ a → grade j (st j) ≤ cap j) ∧
    (∀ j ∈ alg.cands M, j ≠ a →
      alg.score M j (grade j (st j)) ≤ alg.score M a (cap a) ∧
      (alg.score M j (grade j (st j)) = alg.score M a (cap a) → a ≤ j))

private theorem markovFrugalAux_spec {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s)) :
    ∀ (M : Finset (Fin n)) (hM : ℱ M) (st : ∀ i, S i) (cap : Fin n → ℝ),
      (∀ j ∈ M, (A j).rank (st j) = 0) →
      MarkovFrugalInv alg grade M st cap →
      (markovFrugalAux alg A grade M hM st).expectExposureFrom A grade st cap = 0 ∧
      (markovFrugalAux alg A grade M hM st).expectSurrogateFrom A grade st cap =
        markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ M, κ j) st cap := by
  intro M hM st
  induction hmeas : (n - M.card) + ∑ j : Fin n, (A j).rank (st j) using Nat.strong_induction_on
      generalizing M st with
  | h k ih =>
      intro cap hMterm hinv
      -- Helper: for any `st', cap'`, running all remaining arms to termination yields
      -- `κ j ≤ min (cap' j) (grade j (st' j))` and preserves `κ j = min (termVal (st' j)) (cap' j)`
      -- on terminal arms.
      have hstop_fullRun : ∀ (M' : Finset (Fin n)) (st' : ∀ i, S i) (cap' : Fin n → ℝ),
          (∀ j ∈ M', (A j).rank (st' j) = 0) →
          (∀ j ∈ alg.cands M', alg.score M' j (min (cap' j) (grade j (st' j))) ≤ 0) →
          (∑ j ∈ M', min ((A j).termVal (st' j)) (cap' j)) =
            markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ M', κ j) st' cap' := by
        intro M' st'
        induction htot : ∑ j : Fin n, (A j).rank (st' j) using Nat.strong_induction_on
            generalizing st' with
        | h tot ih' =>
            intro cap' hMt hle0
            by_cases hex : ∃ i : Fin n, 0 < (A i).rank (st' i)
            · obtain ⟨i, hi⟩ := hex
              have hi_nM : i ∉ M' := fun hm => by linarith [hMt i hm]
              rw [markovFullRunExpect_advance A grade _ st' cap' i hi]
              rw [← ((A i).trans (st' i)).expect_const (∑ j ∈ M', min ((A j).termVal (st' j)) (cap' j))]
              unfold ProbDist.expect
              refine Finset.sum_congr rfl fun s' _ => ?_
              by_cases hpos : 0 < ((A i).trans (st' i)).pmf s'
              · have hdec := (A i).trans_decreases (st' i) s' hi hpos
                have hlt : (∑ j : Fin n, (A j).rank (Function.update st' i s' j)) < tot := by
                  rw [← htot]
                  refine Finset.sum_lt_sum (fun j _ => ?_)
                    ⟨i, Finset.mem_univ i, by simpa using hdec⟩
                  by_cases hji : j = i
                  · subst hji; simpa using hdec.le
                  · simp [Function.update_of_ne hji]
                have heqM : (∑ j ∈ M', min ((A j).termVal (st' j)) (cap' j)) =
                    ∑ j ∈ M', min ((A j).termVal (Function.update st' i s' j))
                      (Function.update cap' i (min (cap' i) (grade i (st' i))) j) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hji : j ≠ i := fun h => hi_nM (h ▸ hj)
                  simp [Function.update_of_ne hji]
                have hMt' : ∀ j ∈ M', (A j).rank (Function.update st' i s' j) = 0 := by
                  intro j hj
                  have hji : j ≠ i := fun h => hi_nM (h ▸ hj)
                  rw [Function.update_of_ne hji]; exact hMt j hj
                have hle0' : ∀ j ∈ alg.cands M',
                    alg.score M' j (min (Function.update cap' i (min (cap' i) (grade i (st' i))) j)
                      (grade j (Function.update st' i s' j))) ≤ 0 := by
                  intro j hj
                  by_cases hji : j = i
                  · subst hji
                    simp only [Function.update_self]
                    refine le_trans (alg.score_mono M' j (min_le_left _ _)) (hle0 j hj)
                  · simp only [Function.update_of_ne hji]; exact hle0 j hj
                rw [heqM, ih' _ hlt _ rfl _ hMt' hle0']
              · have hz : ((A i).trans (st' i)).pmf s' = 0 :=
                  le_antisymm (le_of_not_gt hpos) (((A i).trans (st' i)).nonneg s')
                rw [hz, zero_mul, zero_mul]
            · push Not at hex
              have hterm : ∀ i, (A i).rank (st' i) = 0 := fun i => Nat.eq_zero_of_le_zero (hex i)
              rw [markovFullRunExpect_all_term A grade _ st' cap' hterm]
              set κ : Fin n → ℝ := fun j => min ((A j).termVal (st' j)) (cap' j)
              have hrun_eq : alg.runFrom κ M' = M' := by
                rw [FrugalAlg.runFrom.eq_def]
                by_cases hC' : (alg.cands M').Nonempty
                · simp only [hC', ↓reduceDIte]
                  set j₀ := argmaxFin (fun j => alg.score M' j (κ j)) (alg.cands M') hC'
                  have hj₀ : j₀ ∈ alg.cands M' := argmaxFin_mem _ _ hC'
                  have hgr : grade j₀ (st' j₀) = (A j₀).termVal (st' j₀) := by
                    have hg := hgrade j₀ (st' j₀)
                    unfold MarkovArm.IsGrade at hg
                    have hnt0 : ¬ 0 < (A j₀).rank (st' j₀) := by have := hterm j₀; omega
                    simp only [hnt0, ↓reduceIte] at hg
                    exact hg
                  have hκj₀ : κ j₀ = min (cap' j₀) (grade j₀ (st' j₀)) := by
                    dsimp only [κ]; rw [hgr, min_comm]
                  have hle : alg.score M' j₀ (κ j₀) ≤ 0 := by rw [hκj₀]; exact hle0 j₀ hj₀
                  rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
                · simp only [hC', ↓reduceDIte]
              rw [hrun_eq]
      -- Helper: if terminal `i* ∈ alg.cands M` dominates `min (cap j) (grade j (st j))` for all `j ∈ C`
      -- (with smallest-index tie-breaking) and has positive score at `κ_{i*} = min (termVal (st i*)) (cap i*)`,
      -- then `alg.runFrom κ M = alg.runFrom κ (insert i* M)` across ALL full-run trajectories!
      have haccept_fullRun : ∀ (i₀ : Fin n) (hC' : (alg.cands M).Nonempty)
          (hi₀C : i₀ ∈ alg.cands M) (hi₀_term : (A i₀).rank (st i₀) = 0),
          0 < alg.score M i₀ (min ((A i₀).termVal (st i₀)) (cap i₀)) →
          (∀ j ∈ alg.cands M, j ≠ i₀ →
            alg.score M j (min (cap j) (grade j (st j))) ≤
              alg.score M i₀ (min ((A i₀).termVal (st i₀)) (cap i₀)) ∧
            (alg.score M j (min (cap j) (grade j (st j))) =
              alg.score M i₀ (min ((A i₀).termVal (st i₀)) (cap i₀)) → i₀ ≤ j)) →
          markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ (insert i₀ M), κ j) st cap =
            markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ M, κ j) st cap := by
        intro i₀ hC' hi₀C hi₀_term hpos_i₀ hdom_i₀
        have hstep_run : ∀ (st' : ∀ i, S i) (cap' : Fin n → ℝ),
            (A i₀).rank (st' i₀) = 0 →
            0 < alg.score M i₀ (min ((A i₀).termVal (st' i₀)) (cap' i₀)) →
            (∀ j ∈ alg.cands M, j ≠ i₀ →
              alg.score M j (min (cap' j) (grade j (st' j))) ≤
                alg.score M i₀ (min ((A i₀).termVal (st' i₀)) (cap' i₀)) ∧
              (alg.score M j (min (cap' j) (grade j (st' j))) =
                alg.score M i₀ (min ((A i₀).termVal (st' i₀)) (cap' i₀)) → i₀ ≤ j)) →
            markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ (insert i₀ M), κ j) st' cap' =
              markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ M, κ j) st' cap' := by
          intro st'
          induction htot : ∑ j : Fin n, (A j).rank (st' j) using Nat.strong_induction_on
              generalizing st' with
          | h tot ih' =>
              intro cap' ht0 hp0 hd0
              by_cases hex : ∃ r : Fin n, 0 < (A r).rank (st' r)
              · obtain ⟨r, hr⟩ := hex
                have hri₀ : r ≠ i₀ := fun h => by subst h; omega
                rw [markovFullRunExpect_advance A grade _ st' cap' r hr,
                  markovFullRunExpect_advance A grade _ st' cap' r hr]
                unfold ProbDist.expect
                refine Finset.sum_congr rfl fun s' _ => ?_
                by_cases hpos : 0 < ((A r).trans (st' r)).pmf s'
                · have hdec := (A r).trans_decreases (st' r) s' hr hpos
                  have hlt : (∑ j : Fin n, (A j).rank (Function.update st' r s' j)) < tot := by
                    rw [← htot]
                    refine Finset.sum_lt_sum (fun j _ => ?_)
                      ⟨r, Finset.mem_univ r, by simpa using hdec⟩
                    by_cases hjr : j = r
                    · subst hjr; simpa using hdec.le
                    · simp [Function.update_of_ne hjr]
                  have ht0' : (A i₀).rank (Function.update st' r s' i₀) = 0 := by
                    rw [Function.update_of_ne (Ne.symm hri₀)]; exact ht0
                  have hp0' : 0 < alg.score M i₀
                      (min ((A i₀).termVal (Function.update st' r s' i₀))
                        (Function.update cap' r (min (cap' r) (grade r (st' r))) i₀)) := by
                    simpa [Function.update_of_ne (Ne.symm hri₀)] using hp0
                  have hd0' : ∀ j ∈ alg.cands M, j ≠ i₀ →
                      alg.score M j (min (Function.update cap' r (min (cap' r) (grade r (st' r))) j)
                        (grade j (Function.update st' r s' j))) ≤
                        alg.score M i₀ (min ((A i₀).termVal (Function.update st' r s' i₀))
                          (Function.update cap' r (min (cap' r) (grade r (st' r))) i₀)) ∧
                      (alg.score M j (min (Function.update cap' r (min (cap' r) (grade r (st' r))) j)
                        (grade j (Function.update st' r s' j))) =
                        alg.score M i₀ (min ((A i₀).termVal (Function.update st' r s' i₀))
                          (Function.update cap' r (min (cap' r) (grade r (st' r))) i₀)) → i₀ ≤ j) := by
                    intro j hj hjne
                    simp only [Function.update_of_ne (Ne.symm hri₀)]
                    by_cases hjr : j = r
                    · subst hjr
                      simp only [Function.update_self]
                      have hmon : alg.score M j (min (min (cap' j) (grade j (st' j))) (grade j s')) ≤
                          alg.score M j (min (cap' j) (grade j (st' j))) :=
                        alg.score_mono M j (min_le_left _ _)
                      refine ⟨le_trans hmon (hd0 j hj hjne).1, fun heq => ?_⟩
                      have heq' : alg.score M j (min (cap' j) (grade j (st' j))) =
                          alg.score M i₀ (min ((A i₀).termVal (st' i₀)) (cap' i₀)) :=
                        le_antisymm (hd0 j hj hjne).1 (heq ▸ hmon)
                      exact (hd0 j hj hjne).2 heq'
                    · simp only [Function.update_of_ne hjr]
                      exact hd0 j hj hjne
                  dsimp only
                  rw [ih' _ hlt _ rfl _ ht0' hp0' hd0']
                · have hz : ((A r).trans (st' r)).pmf s' = 0 :=
                    le_antisymm (le_of_not_gt hpos) (((A r).trans (st' r)).nonneg s')
                  rw [hz, zero_mul, zero_mul]
              · push Not at hex
                have hterm : ∀ j, (A j).rank (st' j) = 0 := fun j => Nat.eq_zero_of_le_zero (hex j)
                rw [markovFullRunExpect_all_term A grade _ st' cap' hterm,
                  markovFullRunExpect_all_term A grade _ st' cap' hterm]
                set κ : Fin n → ℝ := fun j => min ((A j).termVal (st' j)) (cap' j)
                have hκ_eq : ∀ j, κ j = min (cap' j) (grade j (st' j)) := fun j => by
                  have hg := hgrade j (st' j)
                  unfold MarkovArm.IsGrade at hg
                  have hnt0 : ¬ 0 < (A j).rank (st' j) := by have := hterm j; omega
                  simp only [hnt0, ↓reduceIte] at hg
                  dsimp only [κ]; rw [hg, min_comm]
                have harg : argmaxFin (fun j => alg.score M j (κ j)) (alg.cands M) hC' = i₀ := by
                  set j₀ := argmaxFin (fun j => alg.score M j (κ j)) (alg.cands M) hC'
                  have hj₀C : j₀ ∈ alg.cands M := argmaxFin_mem _ _ hC'
                  by_cases hji : j₀ = i₀
                  · exact hji
                  · have hge := argmaxFin_ge (fun j => alg.score M j (κ j)) (alg.cands M) hC' hi₀C
                    have hle := (hd0 j₀ hj₀C hji).1
                    rw [← hκ_eq j₀] at hle
                    have heq_sc : alg.score M j₀ (κ j₀) = alg.score M i₀ (κ i₀) :=
                      le_antisymm hle hge
                    have hle1 : j₀ ≤ i₀ := argmaxFin_le_of_eq _ _ hC' hi₀C heq_sc.symm
                    have hle2 : i₀ ≤ j₀ := (hd0 j₀ hj₀C hji).2 (by rw [← hκ_eq j₀]; exact heq_sc)
                    exact le_antisymm hle1 hle2
                have hrun_step : alg.runFrom κ M = alg.runFrom κ (insert i₀ M) := by
                  rw [FrugalAlg.runFrom.eq_def]
                  simp only [hC', ↓reduceDIte, harg]
                  have hnotle : ¬ alg.score M i₀ (κ i₀) ≤ 0 := not_le.mpr hp0
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hnotle)]
                rw [hrun_step]
        exact hstep_run st cap hi₀_term hpos_i₀ hdom_i₀
      -- Main case split on `markovFrugalAux.eq_def`
      rw [markovFrugalAux.eq_def]
      by_cases hC : (alg.cands M).Nonempty
      · simp only [hC, ↓reduceDIte]
        set i := argmaxFin (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC
        have hiC : i ∈ alg.cands M := argmaxFin_mem _ (alg.cands M) hC
        have hi_not_M : i ∉ M := (Finset.mem_filter.mp hiC).2.1
        have hi_feas : ℱ (insert i M) := (Finset.mem_filter.mp hiC).2.2
        -- Analyze `hinv`: if an active arm `a` exists, it MUST equal `i` and have positive score!
        have hactive_forces : ∀ a ∈ alg.cands M,
            cap a < grade a (st a) →
            0 < alg.score M a (cap a) →
            (∀ j ∈ alg.cands M, j ≠ a →
              alg.score M j (grade j (st j)) ≤ alg.score M a (cap a) ∧
              (alg.score M j (grade j (st j)) = alg.score M a (cap a) → a ≤ j)) →
            i = a ∧ 0 < alg.score M a (grade a (st a)) := by
          intro a haC hlt_a hpos_a hdom_a
          have hmon_a : alg.score M a (cap a) ≤ alg.score M a (grade a (st a)) :=
            alg.score_mono M a hlt_a.le
          have hpos_gr : 0 < alg.score M a (grade a (st a)) := lt_of_lt_of_le hpos_a hmon_a
          refine ⟨?_, hpos_gr⟩
          by_cases hia : i = a
          · exact hia
          · have hge := argmaxFin_ge (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC haC
            have hle_a := (hdom_a i hiC hia).1
            have heq1 : alg.score M i (grade i (st i)) = alg.score M a (cap a) :=
              le_antisymm hle_a (le_trans hmon_a hge)
            have heq2 : alg.score M i (grade i (st i)) = alg.score M a (grade a (st a)) :=
              le_antisymm (le_trans hle_a hmon_a) hge
            have hle1 : i ≤ a := argmaxFin_le_of_eq _ _ hC haC heq2.symm
            have hle2 : a ≤ i := (hdom_a i hiC hia).2 heq1
            exact le_antisymm hle1 hle2
        by_cases hstop : alg.score M i (grade i (st i)) ≤ 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hstop h)]
          -- Since `score ≤ 0`, there cannot be an active arm!
          have hall_le : ∀ j, j ∉ M → grade j (st j) ≤ cap j := by
            rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, _, hdom_a⟩
            · exact hall
            · obtain ⟨hia, hpos_gr⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
              subst hia
              linarith
          refine ⟨?_, ?_⟩
          · simp only [MarkovPolicy.expectExposureFrom]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjM : j ∉ M := (Finset.mem_sdiff.mp hj).2
            exact (A j).armVal_eq_zero_of_grade_le (hgrade j (st j)) (hall_le j hjM)
          · simp only [MarkovPolicy.expectSurrogateFrom]
            refine hstop_fullRun M st cap hMterm fun j hjC => ?_
            have hle_j : alg.score M j (min (cap j) (grade j (st j))) ≤
                alg.score M j (grade j (st j)) := alg.score_mono M j (min_le_right _ _)
            exact le_trans hle_j (le_trans
              (argmaxFin_ge (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC hjC) hstop)
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hstop)]
          push Not at hstop
          by_cases hnt : 0 < (A i).rank (st i)
          · rw [dite_eq_left_of_eq_true (eq_true hnt)]
            simp only [MarkovPolicy.expectExposureFrom, MarkovPolicy.expectSurrogateFrom]
            rw [markovFullRunExpect_advance A grade _ st cap i hnt]
            -- Check each `s'` with positive transition probability!
            have hstep_both : ∀ s' : S i, 0 < ((A i).trans (st i)).pmf s' →
                (if hdec : (A i).rank s' < (A i).rank (st i) then
                    markovFrugalAux alg A grade M hM (Function.update st i s')
                  else .stop M hM).expectExposureFrom A grade (Function.update st i s')
                  (Function.update cap i (min (cap i) (grade i (st i)))) = 0 ∧
                (if hdec : (A i).rank s' < (A i).rank (st i) then
                    markovFrugalAux alg A grade M hM (Function.update st i s')
                  else .stop M hM).expectSurrogateFrom A grade (Function.update st i s')
                  (Function.update cap i (min (cap i) (grade i (st i)))) =
                  markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.runFrom κ M, κ j)
                    (Function.update st i s')
                    (Function.update cap i (min (cap i) (grade i (st i)))) := by
              intro s' hs'
              have hdec : (A i).rank s' < (A i).rank (st i) := (A i).trans_decreases (st i) s' hnt hs'
              simp only [hdec, ↓reduceDIte]
              have hlt : (n - M.card) + ∑ j : Fin n, (A j).rank (Function.update st i s' j) < k := by
                rw [← hmeas]
                refine Nat.add_lt_add_left (Finset.sum_lt_sum (fun j _ => ?_)
                  ⟨i, Finset.mem_univ i, by simpa using hdec⟩) _
                by_cases hji : j = i
                · subst hji; simpa using hdec.le
                · simp [Function.update_of_ne hji]
              have hMterm' : ∀ j ∈ M, (A j).rank (Function.update st i s' j) = 0 := by
                intro j hj
                have hji : j ≠ i := fun h => hi_not_M (h ▸ hj)
                rw [Function.update_of_ne hji]; exact hMterm j hj
              -- Verify `MarkovFrugalInv` is preserved after advancing `i`!
              set cap' : Fin n → ℝ := Function.update cap i (min (cap i) (grade i (st i)))
              set st' : ∀ j, S j := Function.update st i s'
              have hother_le : ∀ j, j ∉ M → j ≠ i → grade j (st' j) ≤ cap' j := by
                intro j hjM hji
                simp only [st', cap', Function.update_of_ne hji]
                rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, hoth_a, hdom_a⟩
                · exact hall j hjM
                · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                  subst hia; exact hoth_a j hjM hji
              have hinv' : MarkovFrugalInv alg grade M st' cap' := by
                by_cases hnew_le : grade i s' ≤ min (cap i) (grade i (st i))
                · refine Or.inl fun j hjM => ?_
                  by_cases hji : j = i
                  · subst hji; simp only [st', cap', Function.update_self]; exact hnew_le
                  · exact hother_le j hjM hji
                · push Not at hnew_le
                  refine Or.inr ⟨i, hiC, ?_, ?_, hother_le, ?_⟩
                  · simp only [st', cap', Function.update_self]; exact hnew_le
                  · simp only [cap', Function.update_self]
                    rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, _, hdom_a⟩
                    · rw [min_eq_right (hall i hi_not_M)]; exact hstop
                    · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                      subst hia; rw [min_eq_left hlt_a.le]; exact hpos_a
                  · intro j hjC hji
                    simp only [st', cap', Function.update_of_ne hji, Function.update_self]
                    rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, _, hdom_a⟩
                    · rw [min_eq_right (hall i hi_not_M)]
                      exact ⟨argmaxFin_ge (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC hjC,
                        fun heq => argmaxFin_le_of_eq (fun j => alg.score M j (grade j (st j)))
                          (alg.cands M) hC hjC heq⟩
                    · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                      subst hia; rw [min_eq_left hlt_a.le]; exact hdom_a j hjC hji
              exact ih _ hlt M hM st' rfl cap' hMterm' hinv'
            refine ⟨?_, ?_⟩
            · unfold ProbDist.expect
              refine Finset.sum_eq_zero fun s' _ => ?_
              by_cases hpos : 0 < ((A i).trans (st i)).pmf s'
              · have h1 := (hstep_both s' hpos).1
                dsimp only [i] at h1 ⊢
                rw [h1, mul_zero]
              · have hz : ((A i).trans (st i)).pmf s' = 0 :=
                  le_antisymm (le_of_not_gt hpos) (((A i).trans (st i)).nonneg s')
                rw [hz, zero_mul]
            · unfold ProbDist.expect
              refine Finset.sum_congr rfl fun s' _ => ?_
              by_cases hpos : 0 < ((A i).trans (st i)).pmf s'
              · have h2 := (hstep_both s' hpos).2
                dsimp only [i] at h2 ⊢
                rw [h2]
              · have hz : ((A i).trans (st i)).pmf s' = 0 :=
                  le_antisymm (le_of_not_gt hpos) (((A i).trans (st i)).nonneg s')
                rw [hz, zero_mul, zero_mul]
          · -- `i` is TERMINAL (`rank (st i) = 0`): immediately accept `i` into `M`!
            rw [dite_eq_right_of_eq_false (eq_false hnt)]
            have hi_term : (A i).rank (st i) = 0 := by omega
            have hgr_i : grade i (st i) = (A i).termVal (st i) := by
              have hg := hgrade i (st i)
              unfold MarkovArm.IsGrade at hg
              simp only [hnt, ↓reduceIte] at hg
              exact hg
            have hlt : (n - (insert i M).card) + ∑ j : Fin n, (A j).rank (st j) < k := by
              rw [← hmeas]
              exact Nat.add_lt_add_right (card_compl_insert_lt hi_not_M) _
            have hMterm' : ∀ j ∈ insert i M, (A j).rank (st j) = 0 := by
              intro j hj
              rw [Finset.mem_insert] at hj
              rcases hj with rfl | hjM
              · exact hi_term
              · exact hMterm j hjM
            -- After accepting `i`, NO arm outside `insert i M` is active!
            have hinv' : MarkovFrugalInv alg grade (insert i M) st cap := by
              refine Or.inl fun j hj => ?_
              have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i M)
              have hjM : j ∉ M := fun h => hj (Finset.mem_insert_of_mem h)
              rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, hoth_a, hdom_a⟩
              · exact hall j hjM
              · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                subst hia; exact hoth_a j hjM hji
            have hih_step := ih _ hlt (insert i M) hi_feas st rfl cap hMterm' hinv'
            refine ⟨hih_step.1, hih_step.2.trans ?_⟩
            -- Connect `runFrom κ (insert i M)` back to `runFrom κ M` via `haccept_fullRun`!
            refine haccept_fullRun i hC hiC hi_term ?_ ?_
            · rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, _, hdom_a⟩
              · rw [← hgr_i, min_eq_left (hall i hi_not_M)]; exact hstop
              · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                subst hia; rw [← hgr_i, min_eq_right hlt_a.le]; exact hpos_a
            · intro j hjC hji
              have hjM : j ∉ M := (Finset.mem_filter.mp hjC).2.1
              rcases hinv with hall | ⟨a, haC, hlt_a, hpos_a, hoth_a, hdom_a⟩
              · rw [← hgr_i, min_eq_left (hall i hi_not_M), min_eq_right (hall j hjM)]
                exact ⟨argmaxFin_ge (fun j => alg.score M j (grade j (st j))) (alg.cands M) hC hjC,
                  fun heq => argmaxFin_le_of_eq (fun j => alg.score M j (grade j (st j)))
                    (alg.cands M) hC hjC heq⟩
              · obtain ⟨hia, _⟩ := hactive_forces a haC hlt_a hpos_a hdom_a
                subst hia
                rw [← hgr_i, min_eq_right hlt_a.le, min_eq_right (hoth_a j hjM hji)]
                exact hdom_a j hjC hji
      · -- `C = ∅`: stop! No active arm can exist because `a ∈ C` would witness `C.Nonempty`.
        simp only [hC, ↓reduceDIte]
        have hall_le : ∀ j, j ∉ M → grade j (st j) ≤ cap j := by
          rcases hinv with hall | ⟨a, haC, _⟩
          · exact hall
          · exact absurd ⟨a, haC⟩ hC
        refine ⟨?_, ?_⟩
        · simp only [MarkovPolicy.expectExposureFrom]
          refine Finset.sum_eq_zero fun j hj =>
            (A j).armVal_eq_zero_of_grade_le (hgrade j (st j)) (hall_le j (Finset.mem_sdiff.mp hj).2)
        · simp only [MarkovPolicy.expectSurrogateFrom]
          exact hstop_fullRun M st cap hMterm fun j hjC => absurd ⟨j, hjC⟩ hC

/-- **GJSS '19 Markovian Frugal `PoI ≤ α` Theorem (`gjss19_markov_frugal_poi`):**
For any `α`-approximate monotone frugal algorithm `alg` over `ℱ` and any `n` independent
undiscounted terminating Markov arms `A` with grades `grade`, `markovFrugalPolicy alg A grade` is
valid, zero-exposure, and satisfies `markovFreeInfoOpt ≤ α * expectUtil`, hence `PoI ≤ α`. -/
theorem gjss19_markov_frugal_poi {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) {α : ℝ} (happrox : alg.IsApprox α)
    (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s)) :
    (markovFrugalPolicy alg A grade).Valid A ∧
    markovFreeInfoOpt A grade ℱ alg.empty_feas ≤
      α * (markovFrugalPolicy alg A grade).expectUtil A ∧
    ∀ π : MarkovPolicy n S ℱ, π.Valid A →
      π.expectUtil A ≤ α * (markovFrugalPolicy alg A grade).expectUtil A := by
  have hvalid := markovFrugalPolicy_valid alg A grade
  have hspec := markovFrugalAux_spec alg A hgrade ∅ alg.empty_feas
    (fun i => (A i).start) (fun i => grade i (A i).start)
    (fun _ h => by simp at h) (Or.inl fun j _ => le_refl _)
  have hutil : (markovFrugalPolicy alg A grade).expectUtil A =
      markovFullRunExpect A grade (fun κ => ∑ j ∈ alg.run κ, κ j)
        (fun i => (A i).start) (fun i => grade i (A i).start) := by
    rw [gjss19_markov_amortization_eq A hgrade hvalid]
    unfold markovFrugalPolicy
    rw [hspec.1, hspec.2, sub_zero]
    rfl
  have hpoi : markovFreeInfoOpt A grade ℱ alg.empty_feas ≤
      α * (markovFrugalPolicy alg A grade).expectUtil A := by
    rw [hutil, ← markovFullRunExpect_const_mul]
    unfold markovFreeInfoOpt
    exact markovFullRunExpect_mono A grade (fun κ => happrox κ) _ _
  refine ⟨hvalid, hpoi, fun π hv => le_trans (gjss19_markov_free_info_ub A hgrade alg.empty_feas hv) hpoi⟩

/-- **GJSS '19 Markovian Matroid Exact Optimality (`PoI(M) = 1`, `gjss19_markov_matroid_poi_eq_one`):**
On every finite matroid `M : FinMatroid n`, greedy multi-stage Gittins-grade search achieves
expected utility identically equal to `markovFreeInfoOpt` (`PoI = 1`). -/
theorem gjss19_markov_matroid_poi_eq_one {n : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : FinMatroid n) (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s)) :
    let hEmpty := (finMatroid_isDownClosed M).1
    let π := markovFrugalPolicy (greedyFrugalAlg n M.IsIndep hEmpty) A grade
    π.Valid A ∧
    π.expectUtil A = markovFreeInfoOpt A grade M.IsIndep hEmpty ∧
    ∀ π' : MarkovPolicy n S M.IsIndep, π'.Valid A → π'.expectUtil A ≤ π.expectUtil A := by
  set hEmpty := (finMatroid_isDownClosed M).1
  set alg := greedyFrugalAlg n M.IsIndep hEmpty
  have happrox : alg.IsApprox 1 := by
    simpa using greedyFrugalAlg_ksystem_approx (finMatroid_isOneSystem M)
  have hpoi := gjss19_markov_frugal_poi alg happrox A hgrade
  have hub := gjss19_markov_free_info_ub A hgrade hEmpty hpoi.1
  have heq : (markovFrugalPolicy alg A grade).expectUtil A =
      markovFreeInfoOpt A grade M.IsIndep hEmpty :=
    le_antisymm hub (by simpa using hpoi.2.1)
  refine ⟨hpoi.1, heq, fun π' hv => by simpa using hpoi.2.2 π' hv⟩

/-- **GJSS '19 Markovian `k`-System Bound (`PoI ≤ k`, `gjss19_markov_ksystem_poi_le_k`):**
On every `k`-system `ℱ`, greedy multi-stage Gittins-grade search achieves `PoI ≤ k`. -/
theorem gjss19_markov_ksystem_poi_le_k {n k : ℕ} {S : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ] (hks : IsKSystem k ℱ)
    (A : ∀ i, MarkovArm (S i)) {grade : ∀ i, S i → ℝ}
    (hgrade : ∀ i s, (A i).IsGrade s (grade i s)) :
    let π := markovFrugalPolicy (greedyFrugalAlg n ℱ hks.1.1) A grade
    π.Valid A ∧
    markovFreeInfoOpt A grade ℱ hks.1.1 ≤ (k : ℝ) * π.expectUtil A ∧
    ∀ π' : MarkovPolicy n S ℱ, π'.Valid A → π'.expectUtil A ≤ (k : ℝ) * π.expectUtil A :=
  gjss19_markov_frugal_poi (greedyFrugalAlg n ℱ hks.1.1) (greedyFrugalAlg_ksystem_approx hks)
    A hgrade

/-! ### Exact 2-Stage Terminating Markov Arm Witness (`GJSS '19`) -/

/-- Transition distribution for the 2-stage Markov arm witness on `Fin 5`:
- state `0` (rank 2, cost 1) → `1` (w.p. `1/2`), `2` (w.p. `1/2`);
- state `1` (rank 1, cost 1) → `3` (w.p. `1/2`), `4` (w.p. `1/2`);
- terminal states `2, 3, 4` (rank 0) stay fixed with terminal values `0, 12, 0`. -/
noncomputable def gjssWitnessTrans (s : Fin 5) : ProbDist (Fin 5) :=
  match s.1 with
  | 0 => {
      pmf u := if u = 1 ∨ u = 2 then 1 / 2 else 0
      nonneg u := by split_ifs <;> norm_num
      sum_one := by simp [Fin.sum_univ_five]; norm_num }
  | 1 => {
      pmf u := if u = 3 ∨ u = 4 then 1 / 2 else 0
      nonneg u := by split_ifs <;> norm_num
      sum_one := by simp [Fin.sum_univ_five]; norm_num }
  | _ => ProbDist.pointMass s

/-- Concrete 2-stage undiscounted terminating Markov arm on `Fin 5`. -/
noncomputable def gjssWitnessArm : MarkovArm (Fin 5) where
  rank s := match s.1 with
    | 0 => 2
    | 1 => 1
    | _ => 0
  start := 0
  trans := gjssWitnessTrans
  stepCost s := match s.1 with
    | 0 => 1
    | 1 => 1
    | _ => 0
  stepCost_nonneg s := by fin_cases s <;> dsimp only <;> norm_num
  termVal s := match s.1 with
    | 3 => 12
    | _ => 0
  trans_decreases s s' hnt hpos := by
    fin_cases s <;> fin_cases s' <;>
      dsimp only [gjssWitnessTrans, ProbDist.pointMass] at hnt hpos ⊢ <;>
      simp at hnt hpos ⊢

/-- Exact grade-of-service indices `(6, 10, 0, 12, 0)` for `gjssWitnessArm`. -/
def gjssWitnessGrade (s : Fin 5) : ℝ :=
  match s.1 with
  | 0 => 6
  | 1 => 10
  | 2 => 0
  | 3 => 12
  | _ => 0

/-- Exposed 1-stage policy that advances state `0` (cost `1`) and abandons state `1` despite
`grade(1) = 10 > 6 = cap`, suffering exposure loss `armVal(1, 6) = 2` w.p. `1/2`. -/
def gjssExposedPolicy : MarkovPolicy 1 (fun _ => Fin 5) AtMostOne :=
  .advance 0 fun _ => .stop ∅ atMostOne_empty

/-- Optimal 2-stage policy advancing state `0`, then advancing state `1` if reached, accepting
terminal state `3` (`termVal = 12`). -/
def gjssOptPolicy : MarkovPolicy 1 (fun _ => Fin 5) AtMostOne :=
  .advance 0 fun s =>
    if s = 1 then
      .advance 0 fun s' =>
        if s' = 3 then .stop {0} (atMostOne_singleton 0) else .stop ∅ atMostOne_empty
    else .stop ∅ atMostOne_empty

/-- **Exact 2-Stage Terminating Markov Arm Witness (`gjss19_two_stage_witness`):**
On `gjssWitnessArm`:
1. `gjssWitnessGrade = (6, 10, 0, 12, 0)` satisfies `IsGrade` at every state (`grade(0) = 6`,
   `grade(1) = 10`),
2. At prevailing cap `b = 6`, state `1` has exact exposure potential `armVal(1, 6) = 2`,
3. Optimal 2-stage policy achieves exact expected utility `3 / 2` matching
   `markovFreeInfoOpt = 3 / 2` (`PoI = 1`),
4. Abandoning exposed state `1` achieves only `-1 < 3 / 2` (exact exposure loss `1 = (1/2) · 2`). -/
theorem gjss19_two_stage_witness :
    (∀ s : Fin 5, gjssWitnessArm.IsGrade s (gjssWitnessGrade s)) ∧
    gjssWitnessArm.armVal 1 6 = 2 ∧
    gjssOptPolicy.expectUtil (fun _ => gjssWitnessArm) = 3 / 2 ∧
    markovFreeInfoOpt (fun _ : Fin 1 => gjssWitnessArm) (fun _ : Fin 1 => gjssWitnessGrade)
      (@AtMostOne 1) (@atMostOne_empty 1) = 3 / 2 ∧
    gjssExposedPolicy.expectUtil (fun _ => gjssWitnessArm) = -1 := by
  have hv2 : ∀ τ, gjssWitnessArm.armVal 2 τ = max (0 - τ) 0 := fun τ =>
    gjssWitnessArm.armVal_term (s := 2) rfl τ
  have hv3 : ∀ τ, gjssWitnessArm.armVal 3 τ = max (12 - τ) 0 := fun τ =>
    gjssWitnessArm.armVal_term (s := 3) rfl τ
  have hv4 : ∀ τ, gjssWitnessArm.armVal 4 τ = max (0 - τ) 0 := fun τ =>
    gjssWitnessArm.armVal_term (s := 4) rfl τ
  have htr0 : gjssWitnessArm.trans 0 = gjssWitnessTrans 0 := rfl
  have htr1 : gjssWitnessArm.trans 1 = gjssWitnessTrans 1 := rfl
  have hc0 : gjssWitnessArm.stepCost 0 = 1 := rfl
  have hc1 : gjssWitnessArm.stepCost 1 = 1 := rfl
  have hst0 : gjssWitnessArm.start = 0 := rfl
  have hgr0 : gjssWitnessGrade 0 = 6 := rfl
  have hadv1 : ∀ τ, gjssWitnessArm.advSurplus 1 τ =
      (1 / 2) * max (12 - τ) 0 + (1 / 2) * max (0 - τ) 0 - 1 := by
    intro τ
    unfold MarkovArm.advSurplus ProbDist.expect
    rw [htr1, hc1, Fin.sum_univ_five]
    simp only [gjssWitnessTrans, Fin.val_one]
    rw [hv3 τ, hv4 τ]
    norm_num
  have hv1 : ∀ τ, gjssWitnessArm.armVal 1 τ =
      max 0 ((1 / 2) * max (12 - τ) 0 + (1 / 2) * max (0 - τ) 0 - 1) := fun τ => by
    rw [gjssWitnessArm.armVal_nonterm (s := 1) (by decide), hadv1 τ]
  have hadv0 : ∀ τ, gjssWitnessArm.advSurplus 0 τ =
      (1 / 2) * gjssWitnessArm.armVal 1 τ + (1 / 2) * max (0 - τ) 0 - 1 := by
    intro τ
    unfold MarkovArm.advSurplus ProbDist.expect
    rw [htr0, hc0, Fin.sum_univ_five]
    simp only [gjssWitnessTrans, Fin.val_zero]
    rw [hv2 τ]
    norm_num
  have hgrade : ∀ s : Fin 5, gjssWitnessArm.IsGrade s (gjssWitnessGrade s) := by
    intro s
    fin_cases s
    · unfold MarkovArm.IsGrade
      change if 0 < 2 then gjssWitnessArm.advSurplus 0 6 = 0 else _
      simp only [Nat.zero_lt_two, ↓reduceIte, hadv0, hv1]
      norm_num
    · unfold MarkovArm.IsGrade
      change if 0 < 1 then gjssWitnessArm.advSurplus 1 10 = 0 else _
      simp only [Nat.zero_lt_one, ↓reduceIte, hadv1]
      norm_num
    · rfl
    · rfl
    · rfl
  have hv16 : gjssWitnessArm.armVal 1 6 = 2 := by rw [hv1]; norm_num
  have hopt_u : gjssOptPolicy.expectUtil (fun _ => gjssWitnessArm) = 3 / 2 := by
    unfold MarkovPolicy.expectUtil gjssOptPolicy
    simp [MarkovPolicy.expectUtilFrom, ProbDist.expect, Fin.sum_univ_five,
      gjssWitnessArm, gjssWitnessTrans]
    norm_num
  have hexp_u : gjssExposedPolicy.expectUtil (fun _ => gjssWitnessArm) = -1 := by
    unfold MarkovPolicy.expectUtil gjssExposedPolicy
    simp only [MarkovPolicy.expectUtilFrom, ProbDist.expect, Fin.sum_univ_five,
      gjssWitnessArm, gjssWitnessTrans, Finset.sum_empty]
    norm_num
  have hfree : markovFreeInfoOpt (fun _ : Fin 1 => gjssWitnessArm)
      (fun _ : Fin 1 => gjssWitnessGrade) (@AtMostOne 1) (@atMostOne_empty 1) = 3 / 2 := by
    unfold markovFreeInfoOpt
    rw [markovFullRunExpect_advance _ _ _ _ _ 0 (by decide)]
    have hmax1 : ∀ x : ℝ, maxFeasibleSum AtMostOne atMostOne_empty (fun _ : Fin 1 => x) = max x 0 := by
      intro x
      apply le_antisymm
      · refine maxFeasibleSum_le atMostOne_empty _ fun S _ => ?_
        have hS : S = ∅ ∨ S = {0} := by
          by_cases h0 : (0 : Fin 1) ∈ S
          · right; ext j; fin_cases j; simp [h0]
          · left; ext j; fin_cases j; simp [h0]
        rcases hS with rfl | rfl
        · simp
        · simp
      · refine max_le ?_ ?_
        · simpa using sum_le_maxFeasibleSum atMostOne_empty (fun _ : Fin 1 => x)
            (atMostOne_singleton 0)
        · simpa using sum_le_maxFeasibleSum atMostOne_empty (fun _ : Fin 1 => x) atMostOne_empty
    have hst1 : markovFullRunExpect (fun _ : Fin 1 => gjssWitnessArm) (fun _ => gjssWitnessGrade)
        (maxFeasibleSum AtMostOne atMostOne_empty)
        (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 1)
        (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) = 3 := by
      rw [markovFullRunExpect_advance _ _ _ _ _ 0 (by decide)]
      unfold ProbDist.expect
      simp only [Function.update_self, htr1, Fin.sum_univ_five]
      have ht3 : markovFullRunExpect (fun _ : Fin 1 => gjssWitnessArm) (fun _ => gjssWitnessGrade)
          (maxFeasibleSum AtMostOne atMostOne_empty)
          (Function.update (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 1) 0 3)
          (Function.update (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) 0
            (min (min 6 6) (gjssWitnessGrade 1))) = 6 := by
        rw [markovFullRunExpect_all_term _ _ _ _ _ (fun i => by fin_cases i; decide)]
        have hfn : (fun i : Fin 1 => min (gjssWitnessArm.termVal
            (Function.update (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 1) 0 3 i))
            (Function.update (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) 0
              (min (min 6 6) (gjssWitnessGrade 1)) i)) = fun _ => 6 := by
          ext i; cases Subsingleton.elim i 0
          simp only [Function.update_self]; norm_num [gjssWitnessArm, gjssWitnessGrade]
        rw [hfn, hmax1]; norm_num
      have ht4 : markovFullRunExpect (fun _ : Fin 1 => gjssWitnessArm) (fun _ => gjssWitnessGrade)
          (maxFeasibleSum AtMostOne atMostOne_empty)
          (Function.update (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 1) 0 4)
          (Function.update (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) 0
            (min (min 6 6) (gjssWitnessGrade 1))) = 0 := by
        rw [markovFullRunExpect_all_term _ _ _ _ _ (fun i => by fin_cases i; decide)]
        have hfn : (fun i : Fin 1 => min (gjssWitnessArm.termVal
            (Function.update (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 1) 0 4 i))
            (Function.update (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) 0
              (min (min 6 6) (gjssWitnessGrade 1)) i)) = fun _ => 0 := by
          ext i; cases Subsingleton.elim i 0
          simp only [Function.update_self]; norm_num [gjssWitnessArm, gjssWitnessGrade]
        rw [hfn, hmax1]; norm_num
      simp only [gjssWitnessTrans, Fin.val_one]
      rw [ht3, ht4]
      norm_num
    have hst2 : markovFullRunExpect (fun _ : Fin 1 => gjssWitnessArm) (fun _ => gjssWitnessGrade)
        (maxFeasibleSum AtMostOne atMostOne_empty)
        (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 2)
        (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6)) = 0 := by
      rw [markovFullRunExpect_all_term _ _ _ _ _ (fun i => by fin_cases i; decide)]
      have hfn : (fun i : Fin 1 => min (gjssWitnessArm.termVal
          (Function.update (fun _ : Fin 1 => (0 : Fin 5)) 0 2 i))
          (Function.update (fun _ : Fin 1 => (6 : ℝ)) 0 (min 6 6) i)) = fun _ => 0 := by
        ext i; cases Subsingleton.elim i 0
        simp only [Function.update_self]; norm_num [gjssWitnessArm]
      rw [hfn, hmax1]; norm_num
    unfold ProbDist.expect
    simp only [hst0, htr0, hgr0, Fin.sum_univ_five]
    simp only [gjssWitnessTrans, Fin.val_zero]
    rw [hst1, hst2]
    norm_num
  exact ⟨hgrade, hv16, hopt_u, hfree, hexp_u⟩

end GJSSMarkovianPoI

/-! ## Section 2: `EHLM '19` Online Pandora-Bandits Regret Decomposition -/

section EHLMOnlineBandits

/-- **EHLM '19 Per-Round Optimistic UCB Regret Decomposition
(`ehlm19_optimistic_per_round_regret`):**
Given true Pandora boxes `B` with reservation values `σ` and ANY optimistic UCB estimates `σ̂`
(`∀ i, σ i ≤ σ̂ i`), running `frugalPandoraPolicy alg B σ̂` for an `α`-approximate frugal algorithm
`alg` (`0 ≤ α`) satisfies:
`freeInfoSurrogateOpt B σ ℱ alg.empty_feas - α * expectUtility (π(σ̂))`
`≤ α * ∑ i, probeProb (π(σ̂)) i * (cost i - surplus (B i) (σ̂ i))`.
Unprobed arms (`probeProb = 0`) contribute **zero** regret regardless of how loose their UCB is. -/
theorem ehlm19_optimistic_per_round_regret {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    {ℱ : Finset (Fin n) → Prop} [DecidablePred ℱ]
    (alg : FrugalAlg n ℱ) {α : ℝ} (hα : 0 ≤ α) (happrox : alg.IsApprox α)
    (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ σhat : Fin n → ℝ}
    (hopt : ∀ i, σ i ≤ σhat i) :
    let π := frugalPandoraPolicy alg B σhat
    freeInfoSurrogateOpt B σ ℱ alg.empty_feas - α * π.expectUtility B ≤
      α * ∑ i : Fin n, π.probeProb B i * ((B i).cost - (B i).surplus (σhat i)) := by
  set π := frugalPandoraPolicy alg B σhat
  have hvalid := frugalPandoraPolicy_valid alg B σhat
  have hne := frugalPandoraPolicy_nonExposed alg B σhat
  -- Apply Module 1's arbitrary-cap amortization identity at `τ = σhat`!
  have hamort := kww_general_cap_amortization B σhat hvalid
  have hexp0 : (prodDist fun i => (B i).dist).expect (π.exposureLoss B σhat) = 0 := by
    rw [(prodDist fun i => (B i).dist).expect_congr (π.exposureLoss_eq_zero_of_nonExposed B σhat hne),
      (prodDist fun i => (B i).dist).expect_const]
  rw [hexp0, sub_zero] at hamort
  -- Optimism `σ ≤ σhat` implies pointwise `κ_σ ≤ κ_σhat`, so `freeInfo(σ) ≤ freeInfo(σhat) ≤ α * surrogate(σhat)`.
  have hfree_mono : freeInfoSurrogateOpt B σ ℱ alg.empty_feas ≤
      freeInfoSurrogateOpt B σhat ℱ alg.empty_feas :=
    (prodDist fun i => (B i).dist).expect_mono fun ω =>
      maxFeasibleSum_mono alg.empty_feas fun i => min_le_min_left _ (hopt i)
  have hsur_ge : freeInfoSurrogateOpt B σhat ℱ alg.empty_feas ≤
      α * (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σhat) := by
    rw [← (prodDist fun i => (B i).dist).expect_const_mul]
    unfold freeInfoSurrogateOpt
    refine (prodDist fun i => (B i).dist).expect_mono fun ω => ?_
    unfold SearchPolicy.surrogatePayoff
    rw [frugalPandoraPolicy_accepted_eq_run alg B σhat ω]
    exact happrox (fun j => (B j).cappedVal (σhat j) (ω j))
  have hneg : ∑ i : Fin n, π.probeProb B i * ((B i).surplus (σhat i) - (B i).cost) =
      -(∑ i : Fin n, π.probeProb B i * ((B i).cost - (B i).surplus (σhat i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg] at hamort
  have hmul : α * π.expectUtility B =
      α * (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σhat) -
      α * ∑ i : Fin n, π.probeProb B i * ((B i).cost - (B i).surplus (σhat i)) := by
    rw [hamort]; ring
  have hcomb : freeInfoSurrogateOpt B σ ℱ alg.empty_feas ≤
      α * (prodDist fun i => (B i).dist).expect (π.surrogatePayoff B σhat) :=
    le_trans hfree_mono hsur_ge
  have _ := hα
  linarith

/-- **EHLM '19 Matroid / Single-Box `α = 1` Optimistic Regret Corollary
(`ehlm19_matroid_optimistic_per_round_regret`):**
On any finite matroid `M : FinMatroid n`, optimistic UCB greedy search `π(σ̂)` (`σ ≤ σ̂`) incurs
per-round regret at most `∑ i, Pr[i ∈ I(π(σ̂))] · (c_i - surplus (B i) (σ̂ i))`. -/
theorem ehlm19_matroid_optimistic_per_round_regret {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Nonempty (Ω i)]
    (M : FinMatroid n) (B : ∀ i : Fin n, PandoraBox (Ω i)) {σ σhat : Fin n → ℝ}
    (hopt : ∀ i, σ i ≤ σhat i) :
    let hEmpty := (finMatroid_isDownClosed M).1
    let π := frugalPandoraPolicy (greedyFrugalAlg n M.IsIndep hEmpty) B σhat
    freeInfoSurrogateOpt B σ M.IsIndep hEmpty - π.expectUtility B ≤
      ∑ i : Fin n, π.probeProb B i * ((B i).cost - (B i).surplus (σhat i)) := by
  have h := ehlm19_optimistic_per_round_regret
    (greedyFrugalAlg n M.IsIndep (finMatroid_isDownClosed M).1)
    (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa using greedyFrugalAlg_ksystem_approx (finMatroid_isOneSystem M))
    B hopt
  simpa using h

/-- **EHLM '19 Clean-Event UCB Surplus Calibration (`ehlm19_ucb_calibration_gap`):**
If empirical surplus `estSurplus` approximates `B.surplus` uniformly within `ε ≥ 0`
(`∀ τ, |B.surplus τ - estSurplus τ| ≤ ε`) and the UCB index `σhat` solves
`estSurplus σhat + ε = B.cost`, then:
1. `B.surplus σhat ≤ B.cost` (optimistic side of the surplus curve),
2. `B.cost - B.surplus σhat ≤ 2 * ε` (per-probe surplus error bound), and
3. if `∀ τ < σ, B.cost < B.surplus τ` (strict surplus decrease left of `σ`), then `σ ≤ σhat`. -/
theorem ehlm19_ucb_calibration_gap {Ω : Type*} [Fintype Ω]
    (B : PandoraBox Ω) (estSurplus : ℝ → ℝ) {ε σ σhat : ℝ}
    (hclean : ∀ τ : ℝ, |B.surplus τ - estSurplus τ| ≤ ε)
    (hucb : estSurplus σhat + ε = B.cost) :
    B.surplus σhat ≤ B.cost ∧
    B.cost - B.surplus σhat ≤ 2 * ε ∧
    ((∀ τ, τ < σ → B.cost < B.surplus τ) → σ ≤ σhat) := by
  have hbd := abs_le.mp (hclean σhat)
  have h1 : B.surplus σhat ≤ B.cost := by linarith
  have h2 : B.cost - B.surplus σhat ≤ 2 * ε := by linarith
  refine ⟨h1, h2, fun hstrict => ?_⟩
  by_contra hlt
  push Not at hlt
  have hgt := hstrict σhat hlt
  linarith

/-- Elementary harmonic-square-root bound:
`∑_{k < N} 1 / √(k + 1) ≤ 2 √N` for every `N : ℕ`. -/
theorem sum_inv_sqrt_le_two_sqrt :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, 1 / Real.sqrt ((k : ℝ) + 1)) ≤ 2 * Real.sqrt (N : ℝ)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ]
      have hih := sum_inv_sqrt_le_two_sqrt N
      have hstep : 1 / Real.sqrt ((N : ℝ) + 1) ≤
          2 * Real.sqrt ((N : ℝ) + 1) - 2 * Real.sqrt (N : ℝ) := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
        have hs1_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hN1_pos
        have hs0_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        rw [div_le_iff₀ hs1_pos]
        have hsq1 : Real.sqrt ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) = (N : ℝ) + 1 :=
          Real.mul_self_sqrt hN1_pos.le
        have hsq0 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hN0
        have hdiff : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) = 1 := by
          nlinarith [hsq1, hsq0]
        have hsum_le : Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ) ≤
            2 * Real.sqrt ((N : ℝ) + 1) := by linarith
        have hdiff_nn : 0 ≤ Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_le hdiff_nn
        nlinarith [hdiff, hmul]
      push_cast
      linarith

/-- Elementary Cauchy–Schwarz inequality for square roots:
`∑_{i : Fin n} √(a i) ≤ √(n · ∑_{i : Fin n} a i)` for nonnegative `a`. -/
theorem sum_sqrt_le_sqrt_mul_sum {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin n, Real.sqrt (a i)) ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, a i) := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, Real.sqrt (a i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg (a i)
  have hsq : (∑ i : Fin n, Real.sqrt (a i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, a i := by
    have hcs : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexpand :
        (∑ i : Fin n, ∑ j : Fin n, (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2) =
        2 * ((n : ℝ) * ∑ i : Fin n, a i) - 2 * (∑ i : Fin n, Real.sqrt (a i)) ^ 2 := by
      have hterm : ∀ i j : Fin n, (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2 =
          a i + a j - 2 * (Real.sqrt (a i) * Real.sqrt (a j)) := fun i j => by
        have hi := Real.sq_sqrt (ha i)
        have hj := Real.sq_sqrt (ha j)
        nlinarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, ∑ _j : Fin n, a i) = (n : ℝ) * ∑ i : Fin n, a i := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have h2 : (∑ _i : Fin n, ∑ j : Fin n, a j) = (n : ℝ) * ∑ j : Fin n, a j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (∑ i : Fin n, ∑ j : Fin n, 2 * (Real.sqrt (a i) * Real.sqrt (a j))) =
          2 * (∑ i : Fin n, Real.sqrt (a i)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [h1, h2, h3]
      ring
    linarith
  calc ∑ i : Fin n, Real.sqrt (a i)
      = Real.sqrt ((∑ i : Fin n, Real.sqrt (a i)) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((n : ℝ) * ∑ i : Fin n, a i) := Real.sqrt_le_sqrt hsq

/-- Counting helper: summing `f (prior count)` over the `T` rounds where `probe t = true` equals
summing `f k` over `k ∈ Finset.range (total count)`. -/
private theorem sum_prior_count_eq_range (T : ℕ) (probe : Fin T → Bool) (f : ℕ → ℝ) :
    (∑ t : Fin T, if probe t then
      f ((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ probe s = true).card) else 0) =
    ∑ k ∈ Finset.range ((Finset.univ.filter fun s : Fin T => probe s = true).card), f k := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Fin.sum_univ_castSucc]
      let p' : Fin T → Bool := fun s => probe s.castSucc
      have hfilt_prev : ∀ t : Fin T,
          (Finset.univ.filter fun s : Fin (T + 1) => s.1 < t.castSucc.1 ∧ probe s = true).card =
          (Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ p' s = true).card := by
        intro t
        refine Finset.card_bij (fun s hs => ⟨s.1, lt_trans (Finset.mem_filter.mp hs).2.1 t.2⟩)
          ?_ ?_ ?_
        · intro s hs
          have h := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩
        · intro s₁ _ s₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro s hs
          have h := (Finset.mem_filter.mp hs).2
          exact ⟨s.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩
      have hprev_eq : (∑ t : Fin T, if probe t.castSucc then
          f ((Finset.univ.filter fun s : Fin (T + 1) =>
            s.1 < t.castSucc.1 ∧ probe s = true).card) else 0) =
          ∑ k ∈ Finset.range ((Finset.univ.filter fun s : Fin T => p' s = true).card), f k := by
        have hcon : (∑ t : Fin T, if probe t.castSucc then
            f ((Finset.univ.filter fun s : Fin (T + 1) =>
              s.1 < t.castSucc.1 ∧ probe s = true).card) else 0) =
            ∑ t : Fin T, if p' t then
              f ((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ p' s = true).card) else 0 :=
          Finset.sum_congr rfl fun t _ => by simp only [p', hfilt_prev t]
        rw [hcon]
        exact ih p'
      have hlast_cnt :
          (Finset.univ.filter fun s : Fin (T + 1) =>
            s.1 < (Fin.last T).1 ∧ probe s = true).card =
          (Finset.univ.filter fun s : Fin T => p' s = true).card := by
        refine Finset.card_bij (fun s hs => ⟨s.1, (Finset.mem_filter.mp hs).2.1⟩) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2⟩
        · intro s₁ _ s₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro s hs
          exact ⟨s.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2,
            (Finset.mem_filter.mp hs).2⟩, rfl⟩
      have htot_cnt :
          (Finset.univ.filter fun s : Fin (T + 1) => probe s = true).card =
          (Finset.univ.filter fun s : Fin T => p' s = true).card +
            (if probe (Fin.last T) then 1 else 0) := by
        have hsplit : (Finset.univ.filter fun s : Fin (T + 1) => probe s = true) =
            (Finset.univ.filter fun s : Fin (T + 1) => s.1 < (Fin.last T).1 ∧ probe s = true) ∪
            (Finset.univ.filter fun s : Fin (T + 1) => s = Fin.last T ∧ probe s = true) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hp
            by_cases hlt : s.1 < T
            · exact Or.inl ⟨hlt, hp⟩
            · have hs_lt : s.1 < T + 1 := s.2
              have hlast_val : (Fin.last T).1 = T := rfl
              exact Or.inr ⟨Fin.ext (by omega), hp⟩
          · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
        have hdisj : Disjoint
            (Finset.univ.filter fun s : Fin (T + 1) => s.1 < (Fin.last T).1 ∧ probe s = true)
            (Finset.univ.filter fun s : Fin (T + 1) => s = Fin.last T ∧ probe s = true) := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          have hlt := (Finset.mem_filter.mp h1).2.1
          have heq := (Finset.mem_filter.mp h2).2.1
          rw [heq] at hlt
          exact Nat.lt_irrefl _ hlt
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hlast_cnt]
        congr 1
        by_cases hp : probe (Fin.last T) = true
        · simp only [hp, ↓reduceIte]
          have hsing : (Finset.univ.filter fun s : Fin (T + 1) => s = Fin.last T ∧ probe s = true) =
              {Fin.last T} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          rw [hsing, Finset.card_singleton]
        · have hpf : probe (Fin.last T) = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte]
          have hemp : (Finset.univ.filter fun s : Fin (T + 1) => s = Fin.last T ∧ probe s = true) =
              ∅ := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h; subst h; exact hp
          rw [hemp, Finset.card_empty]
      rw [hprev_eq, hlast_cnt, htot_cnt]
      by_cases hp : probe (Fin.last T) = true
      · simp only [hp, ↓reduceIte, Finset.sum_range_succ]
      · have hpf : probe (Fin.last T) = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, add_zero]

/-- **EHLM '19 Cumulative `T`-Round Online Pandora-Bandits Regret Bound
(`ehlm19_cumulative_bandit_regret_bound`):**
Given `T` online rounds over `n` boxes where each round `t` inspects `probe t i` and satisfies the
per-round optimistic regret inequality
`regret t ≤ ∑ i, (if probe t i then 2 * B_rad / √(N_before t i + 1) else 0) + M_max * δ t`
(with `0 ≤ B_rad`), cumulative `T`-round regret is bounded by
`4 * B_rad * √(n * ∑ i, N_total i) + M_max * ∑ t, δ t`, and whenever at most `m_max` boxes are
inspected per round (`∑ i, N_total i ≤ m_max * T`), by `4 * B_rad * √(n * m_max * T) + M_max * ∑ t, δ t`. -/
theorem ehlm19_cumulative_bandit_regret_bound {n T : ℕ}
    (probe : Fin T → Fin n → Bool) (regret δ : Fin T → ℝ)
    {B_rad M_max : ℝ} (hBrad : 0 ≤ B_rad)
    (hround : ∀ t : Fin T,
      regret t ≤
        (∑ i : Fin n, if probe t i then
          2 * B_rad / Real.sqrt
            (((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ probe s i = true).card : ℝ) + 1)
          else 0) + M_max * δ t) :
    let N_total : Fin n → ℕ := fun i => (Finset.univ.filter fun s : Fin T => probe s i = true).card
    (∑ t : Fin T, regret t) ≤
      4 * B_rad * Real.sqrt ((n : ℝ) * ∑ i : Fin n, (N_total i : ℝ)) +
      M_max * ∑ t : Fin T, δ t ∧
    ∀ m_max : ℕ, (∀ t : Fin T, (Finset.univ.filter fun i : Fin n => probe t i = true).card ≤ m_max) →
      (∑ t : Fin T, regret t) ≤
        4 * B_rad * Real.sqrt ((n : ℝ) * (m_max : ℝ) * (T : ℝ)) +
        M_max * ∑ t : Fin T, δ t := by
  set N_total : Fin n → ℕ := fun i => (Finset.univ.filter fun s : Fin T => probe s i = true).card
  have hmain : (∑ t : Fin T, regret t) ≤
      4 * B_rad * Real.sqrt ((n : ℝ) * ∑ i : Fin n, (N_total i : ℝ)) +
      M_max * ∑ t : Fin T, δ t := by
    have h1 : (∑ t : Fin T, regret t) ≤
        (∑ t : Fin T, ∑ i : Fin n, if probe t i then
          2 * B_rad / Real.sqrt
            (((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ probe s i = true).card : ℝ) + 1)
          else 0) + M_max * ∑ t : Fin T, δ t := by
      calc ∑ t : Fin T, regret t
          ≤ ∑ t : Fin T, ((∑ i : Fin n, if probe t i then
              2 * B_rad / Real.sqrt
                (((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ probe s i = true).card : ℝ) + 1)
              else 0) + M_max * δ t) := Finset.sum_le_sum fun t _ => hround t
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        (∑ t : Fin T, ∑ i : Fin n, if probe t i then
          2 * B_rad / Real.sqrt
            (((Finset.univ.filter fun s : Fin T => s.1 < t.1 ∧ probe s i = true).card : ℝ) + 1)
          else 0) =
        ∑ i : Fin n, ∑ k ∈ Finset.range (N_total i),
          2 * B_rad / Real.sqrt ((k : ℝ) + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_prior_count_eq_range T (fun t => probe t i)
        (fun k => 2 * B_rad / Real.sqrt ((k : ℝ) + 1))
    have harm_le : ∀ i : Fin n,
        (∑ k ∈ Finset.range (N_total i), 2 * B_rad / Real.sqrt ((k : ℝ) + 1)) ≤
        4 * B_rad * Real.sqrt (N_total i : ℝ) := by
      intro i
      have hpull : (∑ k ∈ Finset.range (N_total i), 2 * B_rad / Real.sqrt ((k : ℝ) + 1)) =
          (2 * B_rad) * ∑ k ∈ Finset.range (N_total i), 1 / Real.sqrt ((k : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hbd := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt (N_total i))
        (by linarith : 0 ≤ 2 * B_rad)
      linarith
    have hcs : (∑ i : Fin n, 4 * B_rad * Real.sqrt (N_total i : ℝ)) ≤
        4 * B_rad * Real.sqrt ((n : ℝ) * ∑ i : Fin n, (N_total i : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_sqrt_le_sqrt_mul_sum (fun i => (N_total i : ℝ)) (fun i => Nat.cast_nonneg _))
        (by linarith)
    calc ∑ t : Fin T, regret t
        ≤ (∑ i : Fin n, ∑ k ∈ Finset.range (N_total i), 2 * B_rad / Real.sqrt ((k : ℝ) + 1)) +
            M_max * ∑ t : Fin T, δ t := by rw [← hswap]; exact h1
      _ ≤ (∑ i : Fin n, 4 * B_rad * Real.sqrt (N_total i : ℝ)) + M_max * ∑ t : Fin T, δ t :=
          add_le_add (Finset.sum_le_sum fun i _ => harm_le i) le_rfl
      _ ≤ 4 * B_rad * Real.sqrt ((n : ℝ) * ∑ i : Fin n, (N_total i : ℝ)) +
            M_max * ∑ t : Fin T, δ t := add_le_add hcs le_rfl
  refine ⟨hmain, fun m_max hm => ?_⟩
  have hsum_nat : (∑ i : Fin n, N_total i) ≤ m_max * T := by
    have hcount : (∑ i : Fin n, N_total i) =
        ∑ t : Fin T, (Finset.univ.filter fun i : Fin n => probe t i = true).card := by
      simp only [N_total, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcount]
    calc ∑ t : Fin T, (Finset.univ.filter fun i : Fin n => probe t i = true).card
        ≤ ∑ _t : Fin T, m_max := Finset.sum_le_sum fun t _ => hm t
      _ = T * m_max := by simp
      _ = m_max * T := Nat.mul_comm T m_max
  have hsum_real : (∑ i : Fin n, (N_total i : ℝ)) ≤ (m_max : ℝ) * (T : ℝ) := by
    exact_mod_cast hsum_nat
  have hsqrt_le : Real.sqrt ((n : ℝ) * ∑ i : Fin n, (N_total i : ℝ)) ≤
      Real.sqrt ((n : ℝ) * (m_max : ℝ) * (T : ℝ)) := by
    rw [mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_real (Nat.cast_nonneg n))
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : 0 ≤ 4 * B_rad)
  linarith

/-! ### Exact Finite-Sample Witness: Optimistic UCB vs. Under-Estimation Regret -/

/-- Optimistic UCB indices `(6, 7)` dominating true reservation values `(6, 4)` on `kwwWitnessBoxes`. -/
def ehlmOptimisticSigma : Fin 2 → ℝ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 7

/-- Under-estimated indices `(3, 4)` inverting the true order `(6, 4)` on `kwwWitnessBoxes`. -/
def ehlmUnderSigma : Fin 2 → ℝ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4

/-- **Exact `EHLM '19` Witness (`ehlm19_optimistic_vs_underestimate_witness`):**
On `kwwWitnessBoxes` (`σ = (6, 4)`, `OPT = 4`):
1. Under optimistic UCB `σ̂ = (6, 7)` (`σ ≤ σ̂`), `dutchSearchPolicy` opens box `1` first, earning
   `7 / 2` (positive per-round regret `4 - 7 / 2 = 1 / 2`), safely bounded by the EHLM optimistic
   calibration sum `∑_i Pr[i ∈ I] · (c_i - surplus_i(σ̂_i)) = (1/2) · 0 + 1 · (3/2) = 3 / 2 ≥ 1 / 2`.
2. Under the under-estimate `σ_under = (3, 4)` (`σ_under 0 < σ 0`), `dutchSearchPolicy` earns the
   same `7 / 2 < 4` (strict `1 / 2` regret), while the non-optimistic calibration sum drops to
   `(1/2) · (2 - 7/2) + 1 · 0 = -3 / 4 < 0 < 1 / 2`, violating the optimistic bound and proving
   that optimism (`σ ≤ σ̂`) is essential. -/
theorem ehlm19_optimistic_vs_underestimate_witness :
    (∀ i : Fin 2, kwwWitnessSigma i ≤ ehlmOptimisticSigma i) ∧
    (dutchSearchPolicy kwwWitnessBoxes ehlmOptimisticSigma).expectUtility kwwWitnessBoxes = 7 / 2 ∧
    (∑ i : Fin 2, (dutchSearchPolicy kwwWitnessBoxes ehlmOptimisticSigma).probeProb
      kwwWitnessBoxes i * ((kwwWitnessBoxes i).cost -
        (kwwWitnessBoxes i).surplus (ehlmOptimisticSigma i))) = 3 / 2 ∧
    (dutchSearchPolicy kwwWitnessBoxes ehlmUnderSigma).expectUtility kwwWitnessBoxes = 7 / 2 ∧
    (∑ i : Fin 2, (dutchSearchPolicy kwwWitnessBoxes ehlmUnderSigma).probeProb
      kwwWitnessBoxes i * ((kwwWitnessBoxes i).cost -
        (kwwWitnessBoxes i).surplus (ehlmUnderSigma i))) = -(3 / 4) := by
  have hopt_le : ∀ i : Fin 2, kwwWitnessSigma i ≤ ehlmOptimisticSigma i := by
    intro i; fin_cases i <;> norm_num [kwwWitnessSigma, ehlmOptimisticSigma]
  have hexp_eval : ∀ f : (Fin 2 → Bool) → ℝ,
      (prodDist fun i => (kwwWitnessBoxes i).dist).expect f =
      (1 / 4) * f ![true, true] + (1 / 4) * f ![true, false] +
      (1 / 4) * f ![false, true] + (1 / 4) * f ![false, false] := by
    intro f
    rw [← PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_univ _ (fun _ => false)]
    have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
    rw [huniv, PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_insert _ (by decide) _,
      show (kwwWitnessBoxes 0).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl,
      ProbDist.expect_bernoulli]
    have h1 : ∀ b : Bool,
        PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect
          (fun i => (kwwWitnessBoxes i).dist) {1}
          (Function.update (fun _ : Fin 2 => false) 0 b) f =
        (1 / 2) * f ![b, true] + (1 / 2) * f ![b, false] := by
      intro b
      have hsing : ({1} : Finset (Fin 2)) = insert 1 ∅ := rfl
      rw [hsing, PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_insert _ (by decide) _,
        show (kwwWitnessBoxes 1).dist = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) from rfl,
        ProbDist.expect_bernoulli]
      simp only [PNP.KWWCappedSurrogateAndDutchSearchCore.condExpect_empty]
      have ht : Function.update (Function.update (fun _ : Fin 2 => false) 0 b) 1 true =
          ![b, true] := by ext i; fin_cases i <;> simp
      have hf : Function.update (Function.update (fun _ : Fin 2 => false) 0 b) 1 false =
          ![b, false] := by ext i; fin_cases i <;> simp
      rw [ht, hf]; ring
    rw [h1 true, h1 false]; ring
  have hsurp0_opt : (kwwWitnessBoxes 0).surplus (ehlmOptimisticSigma 0) = 2 := by
    unfold PandoraBox.surplus
    change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
      (fun b => max ((if b then (10 : ℝ) else 0) - 6) 0) = 2
    rw [ProbDist.expect_bernoulli]; norm_num
  have hsurp1_opt : (kwwWitnessBoxes 1).surplus (ehlmOptimisticSigma 1) = 1 / 2 := by
    unfold PandoraBox.surplus
    change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
      (fun b => max ((if b then (8 : ℝ) else 0) - 7) 0) = 1 / 2
    rw [ProbDist.expect_bernoulli]; norm_num
  have hsurp0_und : (kwwWitnessBoxes 0).surplus (ehlmUnderSigma 0) = 7 / 2 := by
    unfold PandoraBox.surplus
    change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
      (fun b => max ((if b then (10 : ℝ) else 0) - 3) 0) = 7 / 2
    rw [ProbDist.expect_bernoulli]; norm_num
  have hsurp1_und : (kwwWitnessBoxes 1).surplus (ehlmUnderSigma 1) = 2 := by
    unfold PandoraBox.surplus
    change (ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)).expect
      (fun b => max ((if b then (8 : ℝ) else 0) - 4) 0) = 2
    rw [ProbDist.expect_bernoulli]; norm_num
  -- Both `(6, 7)` and `(3, 4)` induce the identical search tree: open `1` first, stop if `b1`,
  -- else open `0` and stop `{0}` if `b0` else `∅`.
  let pol10 : SearchPolicy 2 (fun _ => Bool) AtMostOne :=
    .probe 1 (fun b1 => if b1 then .stop {1} (atMostOne_singleton 1)
      else .probe 0 (fun b0 => if b0 then .stop {0} (atMostOne_singleton 0)
        else .stop ∅ atMostOne_empty))
  have hpol_of_sig : ∀ (sig : Fin 2 → ℝ), 0 < sig 0 → sig 0 < sig 1 →
      sig 0 ≤ 10 → sig 1 ≤ 8 →
      dutchSearchPolicy kwwWitnessBoxes sig = pol10 := by
    intro sig hs0 h01 h0le h1le
    have harg1 : argmaxFin sig Finset.univ Finset.univ_nonempty = 1 := by
      have hge := argmaxFin_ge sig Finset.univ Finset.univ_nonempty (Finset.mem_univ (1 : Fin 2))
      generalize argmaxFin sig Finset.univ Finset.univ_nonempty = idx at hge ⊢
      fin_cases idx
      · change sig 1 ≤ sig 0 at hge; linarith
      · rfl
    have harg0 : argmaxFin sig ((Finset.univ : Finset (Fin 2)).erase 1) ⟨0, by decide⟩ = 0 := by
      have hm := argmaxFin_mem sig ((Finset.univ : Finset (Fin 2)).erase 1) ⟨0, by decide⟩
      generalize argmaxFin sig ((Finset.univ : Finset (Fin 2)).erase 1) ⟨0, by decide⟩ = idx at hm ⊢
      fin_cases idx
      · rfl
      · simp at hm
    unfold dutchSearchPolicy
    rw [PNP.KWWCappedSurrogateAndDutchSearchCore.dutchSearchAux.eq_def]
    simp only [Finset.univ_nonempty, ↓reduceDIte, harg1]
    have hns1 : ¬ sig 1 ≤ max (0 : ℝ) 0 := by norm_num; linarith
    rw [ite_eq_right_iff.mpr (fun h => absurd h hns1)]
    congr 1; funext b1
    cases b1
    · have hlt1 : ¬ sig 1 ≤ (kwwWitnessBoxes 1).val false := by
        change ¬ sig 1 ≤ (0 : ℝ); linarith
      have hng1 : ¬ (0 : ℝ) < (kwwWitnessBoxes 1).val false := by
        change ¬ (0 : ℝ) < 0; norm_num
      simp only [hlt1, hng1, Bool.false_eq_true, ↓reduceIte]
      rw [PNP.KWWCappedSurrogateAndDutchSearchCore.dutchSearchAux.eq_def]
      have hne0 : ((Finset.univ : Finset (Fin 2)).erase 1).Nonempty := ⟨0, by decide⟩
      simp only [hne0, ↓reduceDIte, harg0]
      have hns0 : ¬ sig 0 ≤ max (0 : ℝ) 0 := by norm_num; linarith
      rw [ite_eq_right_iff.mpr (fun h => absurd h hns0)]
      congr 1; funext b0
      cases b0
      · have hlt0 : ¬ sig 0 ≤ (kwwWitnessBoxes 0).val false := by
          change ¬ sig 0 ≤ (0 : ℝ); linarith
        have hng0 : ¬ (0 : ℝ) < (kwwWitnessBoxes 0).val false := by
          change ¬ (0 : ℝ) < 0; norm_num
        simp only [hlt0, hng0, Bool.false_eq_true, ↓reduceIte]
        rw [PNP.KWWCappedSurrogateAndDutchSearchCore.dutchSearchAux.eq_def]
        have hemp : ¬ (((Finset.univ : Finset (Fin 2)).erase 1).erase 0).Nonempty := by decide
        simp only [hemp, ↓reduceDIte]
      · have hge0 : sig 0 ≤ (kwwWitnessBoxes 0).val true := by
          change sig 0 ≤ 10; linarith
        simp only [hge0, ↓reduceIte]
    · have hge1 : sig 1 ≤ (kwwWitnessBoxes 1).val true := by
        change sig 1 ≤ 8; linarith
      simp only [hge1, ↓reduceIte]
  have hopt_eq : dutchSearchPolicy kwwWitnessBoxes ehlmOptimisticSigma = pol10 :=
    hpol_of_sig ehlmOptimisticSigma (by norm_num [ehlmOptimisticSigma])
      (by norm_num [ehlmOptimisticSigma]) (by norm_num [ehlmOptimisticSigma])
      (by norm_num [ehlmOptimisticSigma])
  have hund_eq : dutchSearchPolicy kwwWitnessBoxes ehlmUnderSigma = pol10 :=
    hpol_of_sig ehlmUnderSigma (by norm_num [ehlmUnderSigma])
      (by norm_num [ehlmUnderSigma]) (by norm_num [ehlmUnderSigma])
      (by norm_num [ehlmUnderSigma])
  have hpol_u : pol10.expectUtility kwwWitnessBoxes = 7 / 2 := by
    unfold SearchPolicy.expectUtility
    rw [hexp_eval]
    have h0v : (kwwWitnessBoxes 0).val true = 10 := rfl
    have h1v : (kwwWitnessBoxes 1).val true = 8 := rfl
    have h0c : (kwwWitnessBoxes 0).cost = 2 := rfl
    have h1c : (kwwWitnessBoxes 1).cost = 2 := rfl
    simp only [pol10, SearchPolicy.utility, SearchPolicy.accepted, SearchPolicy.inspected,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, Bool.false_eq_true, ite_false,
      Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_insert (by decide : (1 : Fin 2) ∉ insert (0 : Fin 2) ∅),
      Finset.sum_insert (by decide : (0 : Fin 2) ∉ (∅ : Finset (Fin 2))),
      Finset.sum_insert (by decide : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)))]
    rw [h0v, h1v, h0c, h1c]
    norm_num
  have hp0 : pol10.probeProb kwwWitnessBoxes 0 = 1 / 2 := by
    unfold SearchPolicy.probeProb
    rw [hexp_eval]
    simp [pol10, SearchPolicy.probeInd, SearchPolicy.inspected]; norm_num
  have hp1 : pol10.probeProb kwwWitnessBoxes 1 = 1 := by
    unfold SearchPolicy.probeProb
    rw [hexp_eval]
    simp [pol10, SearchPolicy.probeInd, SearchPolicy.inspected]; norm_num
  have h0c : (kwwWitnessBoxes 0).cost = 2 := rfl
  have h1c : (kwwWitnessBoxes 1).cost = 2 := rfl
  have hprob_opt : (∑ i : Fin 2, (dutchSearchPolicy kwwWitnessBoxes ehlmOptimisticSigma).probeProb
      kwwWitnessBoxes i * ((kwwWitnessBoxes i).cost -
        (kwwWitnessBoxes i).surplus (ehlmOptimisticSigma i))) = 3 / 2 := by
    rw [Fin.sum_univ_two, hopt_eq, hp0, hp1, hsurp0_opt, hsurp1_opt, h0c, h1c]
    norm_num
  have hprob_und : (∑ i : Fin 2, (dutchSearchPolicy kwwWitnessBoxes ehlmUnderSigma).probeProb
      kwwWitnessBoxes i * ((kwwWitnessBoxes i).cost -
        (kwwWitnessBoxes i).surplus (ehlmUnderSigma i))) = -(3 / 4) := by
    rw [Fin.sum_univ_two, hund_eq, hp0, hp1, hsurp0_und, hsurp1_und, h0c, h1c]
    norm_num
  exact ⟨hopt_le, hopt_eq ▸ hpol_u, hprob_opt, hund_eq ▸ hpol_u, hprob_und⟩

end EHLMOnlineBandits

end PNP.MarkovianAndOnlinePandoraPoITheorem
